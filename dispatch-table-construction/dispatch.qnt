// -*- mode: Bluespec; -*-
//
// A model of initialize()'s dispatch table construction
// (include/boost/openmethod/initialize.hpp, as of boostorg/openmethod 236495d),
// checked against declarative specs.
//
// `init` draws a random program - a class lattice, the bases each class
// record declares, and up to three methods with up to four overriders each -
// and the state never changes afterwards. Everything else is a pure function
// of that program, modelled step by step on the C++:
//
//   augment_classes      direct bases by sort-and-mark, cones (transitive_derived)
//   assign_slots         tree pass, then the lattice pass in cone-size order,
//                        with pick_slot's cost sweep
//   build_dispatch_tables groups keyed by applicability masks, strides, the
//                        cell table, select_dominant_overriders and `next`
//
// The invariants compare the result with what it is supposed to compute.
//
//   quint run dispatch.qnt --max-steps=1 --max-samples=20000 \
//       --invariant=coreInvariants --backend=rust
//
// `allInvariants` adds `nextConsistent`, which 236495d violates.
//
// Bounds: N classes (base ids lower than derived ones, so a class is
// registered after its bases), arity <= 3, <= 4 overriders, n2216 off.

module dispatch {

  // ---------------------------------------------------------------------------
  // Parameters

  pure val N = 6
  pure val CLASSES = 0.to(N - 1)
  pure val MAX_ARITY = 3
  pure val MAX_OVERRIDERS = 4

  type Method = { vp: List[int], ovs: List[List[int]] }

  // A dispatch table cell, or a `next` pointer.
  type Res = NI | Amb | Ov(int)

  // ---------------------------------------------------------------------------
  // State: the program. Drawn by init, never changed.

  var directEdges: Set[(int, int)] // (derived, base): the real hierarchy
  var declared: int -> Set[int] // what each class record lists as bases
  var methods: List[Method]

  // ---------------------------------------------------------------------------
  // Generic helpers

  pure def toList(s: Set[int]): List[int] =
    range(0, N).select(i => s.contains(i))

  pure def setMax(s: Set[int]): int =
    s.fold(-1, (a, x) => if (x > a) x else a)

  pure def setMin(s: Set[int]): int =
    s.fold(1000000, (a, x) => if (x < a) x else a)

  pure def sum(l: List[int]): int = l.foldl(0, (a, x) => a + x)

  // Insert x after every element whose key is >= its own: an insertion step of
  // a stable sort, descending on `key`.
  pure def insertDesc(l: List[int], x: int, key: int -> int): List[int] = {
    val pos = range(0, l.length()).foldl(l.length(), (p, i) =>
      if (p == l.length() and key.get(l[i]) < key.get(x)) i else p)
    l.slice(0, pos).append(x).concat(l.slice(pos, l.length()))
  }

  pure def sortDesc(l: List[int], key: int -> int): List[int] =
    l.foldl([], (acc, x) => insertDesc(acc, x, key))

  // Transitive bases from (derived, base) edges, bases having lower ids.
  pure def ancestorsOf(edges: Set[(int, int)]): int -> Set[int] =
    range(0, N).foldl(Map(), (anc, i) =>
      anc.put(i, edges.filter(e => e._1 == i).map(e => e._2)
        .fold(Set(), (s, b) => s.union(Set(b)).union(anc.get(b)))))

  // Cartesian product of class sets, as lists.
  pure def product(sets: List[Set[int]]): Set[List[int]] =
    sets.foldl(Set(List()), (acc, s) => acc.map(t => s.map(c => t.append(c))).flatten())

  // ---------------------------------------------------------------------------
  // The specification of the hierarchy

  val trueAnc: int -> Set[int] = ancestorsOf(directEdges)

  // Classes deriving from c, c included.
  val trueCone: int -> Set[int] =
    CLASSES.mapBy(c => CLASSES.filter(d => d == c or trueAnc.get(d).contains(c)))

  // The transitive reduction: a base reached through no other base.
  val trueDirect: int -> Set[int] =
    CLASSES.mapBy(c => trueAnc.get(c).filter(b =>
      not(trueAnc.get(c).exists(x => trueAnc.get(x).contains(b)))))

  // ---------------------------------------------------------------------------
  // augment_classes

  val declaredEdges: Set[(int, int)] =
    CLASSES.map(c => declared.get(c).map(b => (c, b))).flatten()

  // calculate_transitive_bases: the closure of what the records declared.
  val anc: int -> Set[int] = ancestorsOf(declaredEdges)

  // Sort the transitive bases by number of transitive bases, descending, then
  // keep each base not marked as a base of one kept before it.
  val direct: int -> Set[int] = {
    val sizes = CLASSES.mapBy(b => anc.get(b).size())
    CLASSES.mapBy(c =>
      sortDesc(toList(anc.get(c)), sizes).foldl((Set(), Set()), (acc, b) =>
        if (acc._2.contains(b)) acc
        else (acc._1.union(Set(b)), acc._2.union(anc.get(b))))._1)
  }

  // calculate_transitive_derived, through direct_derived. Derived classes have
  // higher ids, so walking the ids downwards meets them first.
  val cone: int -> Set[int] =
    range(0, N).foldl(Map(), (cones, k) => {
      val c = N - 1 - k
      cones.put(c, CLASSES.filter(d => direct.get(d).contains(c))
        .fold(Set(c), (s, d) => s.union(cones.get(d))))
    })

  // ---------------------------------------------------------------------------
  // augment_methods: every (method, parameter), and each class's used_by_vp

  val params: List[(int, int)] =
    range(0, methods.length()).foldl([], (l, m) =>
      range(0, methods[m].vp.length()).foldl(l, (l2, p) => l2.append((m, p))))

  def vpClass(mp: (int, int)): int = methods[mp._1].vp[mp._2]

  val usedBy: int -> List[(int, int)] =
    CLASSES.mapBy(c => params.select(mp => vpClass(mp) == c))

  // ---------------------------------------------------------------------------
  // assign_slots, tree pass

  val treeRoots: Set[int] = CLASSES.filter(c =>
    direct.get(c) == Set() and cone.get(c).forall(d => direct.get(d).size() <= 1))

  val treeClasses: Set[int] = treeRoots.map(r => cone.get(r)).flatten()

  // One past the last slot of each tree class: its v-table size.
  val treeEnd: int -> int =
    range(0, N).foldl(Map(), (ends, c) =>
      if (not(treeClasses.contains(c))) ends
      else {
        val start = if (direct.get(c) == Set()) 0
                    else ends.get(direct.get(c).fold(-1, (a, b) => b))
        ends.put(c, start + usedBy.get(c).length())
      })

  val treeSlots: (int, int) -> int =
    toList(treeClasses).foldl(Map(), (slots, c) => {
      val start = treeEnd.get(c) - usedBy.get(c).length()
      range(0, usedBy.get(c).length()).foldl(slots, (s, k) =>
        s.put(usedBy.get(c)[k], start + k))
    })

  // ---------------------------------------------------------------------------
  // assign_slots, lattice pass

  // The cost of a slot is the number of entries it adds to the cone's v-tables.
  pure def slotCost(used: List[Set[int]], s: int): int =
    sum(used.foldl([], (l, u) =>
      l.append(
        if (u == Set()) 1
        else if (s < setMin(u)) setMin(u) - s
        else if (s > setMax(u)) s - setMax(u)
        else 0)))

  // Specification: the cheapest free slot, the lowest on ties. Slot `bound`,
  // one past every v-table, is always free.
  pure def pickSlotSpec(used: List[Set[int]], unavailable: Set[int]): (int, int) = {
    val bound = setMax(unavailable) + 1
    range(0, bound + 1).foldl((0, 1000000), (best, s) =>
      if (not(unavailable.contains(s)) and slotCost(used, s) < best._2)
        (s, slotCost(used, s))
      else best)
  }

  // generic_compiler::pick_slot: the same thing as one sweep.
  pure def pickSlot(used: List[Set[int]], unavailable: Set[int]): (int, int) = {
    val slots = setMax(unavailable) + 1
    val nonEmpty = used.select(u => u != Set())
    val ranges = nonEmpty.length()
    val cost0 = sum(used.foldl([], (l, u) => l.append(if (u == Set()) 1 else setMin(u))))
    val r = range(0, slots + 1).foldl(
      { best: 0, bestCost: 1000000, cost: cost0, started: 0, ended: 0 },
      (st, slot) => {
        val better = not(unavailable.contains(slot)) and st.cost < st.bestCost
        val started = st.started + nonEmpty.select(u => setMin(u) == slot).length()
        val ended = st.ended + nonEmpty.select(u => setMax(u) == slot).length()
        {
          best: if (better) slot else st.best,
          bestCost: if (better) st.cost else st.bestCost,
          cost: st.cost + ended - (ranges - started),
          started: started,
          ended: ended,
        }
      })
    (r.best, r.bestCost)
  }

  // Allocation order: widest cone first, then most bases, then registration.
  val latticeOrder: List[int] =
    sortDesc(
      toList(CLASSES.exclude(treeClasses)),
      CLASSES.mapBy(c => cone.get(c).size() * (N + 1) + anc.get(c).size()))

  type Alloc = {
    used: int -> Set[int],
    slots: (int, int) -> int,
    pickOk: bool // every pick_slot agreed with its specification
  }

  val lattice: Alloc =
    latticeOrder.foldl(
      { used: CLASSES.mapBy(c => Set()), slots: Map(), pickOk: true },
      (st0, c) => {
        val unavailable0 = cone.get(c).fold(Set(), (u, d) => u.union(st0.used.get(d)))
        usedBy.get(c).foldl({ ...st0, pickOk: st0.pickOk }, (st, mp) => {
          val unavailable = cone.get(c).fold(unavailable0, (u, d) => u.union(st.used.get(d)))
          val coneUsed = toList(cone.get(c)).foldl([], (l, d) => l.append(st.used.get(d)))
          val choice = pickSlot(coneUsed, unavailable)
          {
            used: CLASSES.mapBy(d =>
              if (cone.get(c).contains(d)) st.used.get(d).union(Set(choice._1))
              else st.used.get(d)),
            slots: st.slots.put(mp, choice._1),
            pickOk: st.pickOk and choice == pickSlotSpec(coneUsed, unavailable),
          }
        })
      })

  def slotOf(mp: (int, int)): int =
    if (treeClasses.contains(vpClass(mp))) treeSlots.get(mp) else lattice.slots.get(mp)

  // The v-table of each class: its first slot, and its length.
  val vtblFirst: int -> int = CLASSES.mapBy(c =>
    if (treeClasses.contains(c) or lattice.used.get(c) == Set()) 0
    else setMin(lattice.used.get(c)))

  val vtblLen: int -> int = CLASSES.mapBy(c =>
    if (treeClasses.contains(c)) treeEnd.get(c)
    else if (lattice.used.get(c) == Set()) 0
    else setMax(lattice.used.get(c)) - setMin(lattice.used.get(c)) + 1)

  // ---------------------------------------------------------------------------
  // build_dispatch_tables

  def arity(m: int): int = methods[m].vp.length()

  def ovs(m: int): List[List[int]] = methods[m].ovs

  // is_more_specific: better in one position, not worse in any. Positions
  // where the classes are unrelated are ignored.
  def moreSpecific(a: List[int], b: List[int]): bool = {
    val r = range(0, a.length()).foldl((false, false), (st, k) =>
      if (st._2 or a[k] == b[k]) st
      else if (cone.get(b[k]).contains(a[k])) (true, false)
      else if (cone.get(a[k]).contains(b[k])) (false, true)
      else st)
    r._1 and not(r._2)
  }

  // select_dominant_overriders on the candidates `cl` (overrider indices, in
  // overrider order), as the C++ does it: pairwise elimination.
  def dominant(m: int, cl: List[int]): Res = {
    val n = cl.length()
    val r = range(0, n).foldl(
      { alive: cl.foldl([], (l, x) => l.append(true)), pick: 0, remaining: 0 },
      (st, i) => {
        val alive = range(i + 1, n).foldl(st.alive, (al, j) =>
          if (not(al[i]) or not(al[j])) al
          else if (moreSpecific(ovs(m)[cl[i]], ovs(m)[cl[j]])) al.replaceAt(j, false)
          else if (moreSpecific(ovs(m)[cl[j]], ovs(m)[cl[i]])) al.replaceAt(i, false)
          else al)
        if (alive[i]) { alive: alive, pick: i, remaining: st.remaining + 1 }
        else { ...st, alive: alive }
      })
    if (r.remaining == 0) NI else if (r.remaining > 1) Amb else Ov(cl[r.pick])
  }

  def ordered(m: int, s: Set[int]): List[int] =
    range(0, ovs(m).length()).select(i => s.contains(i))

  // A cell and its winner's `next`, from the cell's candidate set.
  def cellAndNext(m: int, cands: Set[int]): (Res, Res) = {
    val res = dominant(m, ordered(m, cands))
    match res {
      | Ov(w) =>
        if (cands.size() == 1) (res, NI)
        else (res, dominant(m, ordered(m, cands.exclude(Set(w)))))
      | _ => (res, NI)
    }
  }

  // The overriders applicable to class c in dimension d.
  def applicable(m: int, d: int, c: int): Set[int] =
    ovs(m).indices().filter(i => cone.get(ovs(m)[i][d]).contains(c))

  // A group per distinct mask, ordered by the mask's value.
  pure def maskKey(mask: Set[int]): int = mask.fold(0, (a, i) => a + 2^i)

  def masks(m: int, d: int): Set[Set[int]] =
    cone.get(methods[m].vp[d]).map(c => applicable(m, d, c))

  def groupIndex(m: int, d: int, mask: Set[int]): int =
    masks(m, d).filter(k => maskKey(k) < maskKey(mask)).size()

  def numGroups(m: int, d: int): int = masks(m, d).size()

  def stride(m: int, d: int): int =
    range(0, d).foldl(1, (p, e) => p * numGroups(m, e))

  // Every cell: its index, the group of each dimension, its candidates.
  def cells(m: int): List[(int, Set[int])] =
    range(0, arity(m)).foldl([(0, ovs(m).indices())], (acc, d) =>
      acc.foldl([], (l, cell) =>
        masks(m, d).fold(l, (l2, mask) =>
          l2.append((cell._1 + groupIndex(m, d, mask) * stride(m, d),
                     cell._2.intersect(mask))))))

  def table(m: int): int -> (Res, Res) =
    cells(m).foldl(Map(), (t, cell) => t.put(cell._1, cellAndNext(m, cell._2)))

  // The v-tables, as written for every method, dimension and class: a map from
  // (class, slot) to (method, dimension, group). A slot shared by two
  // parameters a class needs would be overwritten here.
  val vtbl: (int, int) -> (int, int, int) =
    params.foldl(Map(), (v, mp) =>
      cone.get(vpClass(mp)).fold(v, (v2, c) =>
        v2.put((c, slotOf(mp)), (mp._1, mp._2, groupIndex(mp._1, mp._2, applicable(mp._1, mp._2, c))))))

  // ---------------------------------------------------------------------------
  // The dispatch specification

  // The overriders whose every parameter is a base of (or is) the argument's.
  def specCandidates(m: int, args: List[int]): Set[int] =
    ovs(m).indices().filter(i =>
      range(0, arity(m)).foldl(true, (ok, d) => ok and trueCone.get(ovs(m)[i][d]).contains(args[d])))

  // The best viable overrider: the one more specific than every other.
  def bestViable(m: int, cands: Set[int]): Res =
    if (cands == Set()) NI
    else {
      val best = cands.filter(w =>
        cands.forall(x => x == w or moreSpecific(ovs(m)[w], ovs(m)[x])))
      if (best.size() == 1) Ov(best.fold(-1, (a, w) => w)) else Amb
    }

  def argTuples(m: int): Set[List[int]] =
    product(range(0, arity(m)).foldl([], (l, d) => l.append(trueCone.get(methods[m].vp[d]))))

  // The runtime: look up each argument's v-table, combine the groups with the
  // strides, read the cell.
  def dispatch(m: int, args: List[int]): Res = {
    val idx = range(0, arity(m)).foldl(0, (i, d) =>
      i + vtbl.get((args[d], slotOf((m, d))))._3 * stride(m, d))
    table(m).get(idx)._1
  }

  // ---------------------------------------------------------------------------
  // Invariants

  // augment_classes recovers the hierarchy from the records.
  val hierarchyOk: bool =
    anc == trueAnc and direct == trueDirect and cone == trueCone

  // Every slot a class needs lies in its v-table, and no two collide.
  val slotsOk: bool =
    CLASSES.forall(c => {
      val needed = params.select(mp => trueCone.get(vpClass(mp)).contains(c))
      val slots = needed.foldl(Set(), (s, mp) => s.union(Set(slotOf(mp))))
      slots.size() == needed.length() and
      slots.forall(s => vtblFirst.get(c) <= s and s < vtblFirst.get(c) + vtblLen.get(c))
    })

  // pick_slot's sweep finds the cheapest free slot.
  val pickSlotOk: bool = lattice.pickOk

  // The cell indices are exactly 0 .. cells-1, each once.
  val cellIndicesOk: bool =
    methods.indices().forall(m => {
      val idx = cells(m).foldl(Set(), (s, c) => s.union(Set(c._1)))
      idx.size() == cells(m).length() and idx == range(0, cells(m).length()).foldl(Set(), (s, i) => s.union(Set(i)))
    })

  // Dispatching through v-tables, groups and strides gives the cell that the
  // arguments' own candidate set gives: the compression loses nothing.
  val dispatchOk: bool =
    methods.indices().forall(m =>
      argTuples(m).forall(args =>
        0.to(arity(m) - 1).forall(d => {
          val e = vtbl.get((args[d], slotOf((m, d))))
          e._1 == m and e._2 == d
        }) and
        dispatch(m, args) == dominant(m, ordered(m, specCandidates(m, args)))))

  // Pairwise elimination finds the best viable overrider.
  val selectionOk: bool =
    methods.indices().forall(m =>
      argTuples(m).forall(args =>
        dominant(m, ordered(m, specCandidates(m, args))) == bestViable(m, specCandidates(m, args))))

  // Every cell an overrider wins computes the same `next` for it, so it does
  // not matter which one is written last.
  val nextConsistent: bool =
    methods.indices().forall(m => {
      val t = table(m)
      ovs(m).indices().forall(w => {
        val nexts = t.keys().filter(i => t.get(i)._1 == Ov(w)).map(i => t.get(i)._2)
        nexts.size() <= 1
      })
    })

  val coreInvariants: bool =
    hierarchyOk and slotsOk and pickSlotOk and cellIndicesOk and dispatchOk and
    selectionOk

  val allInvariants: bool =
    hierarchyOk and slotsOk and pickSlotOk and cellIndicesOk and dispatchOk and
    selectionOk and nextConsistent

  // ---------------------------------------------------------------------------
  // Drawing a program

  // A method of arity `ar` with its first `k` overriders, each parameter of
  // which is in the cone of the method's.
  pure def mk(ar: int, vp: List[int], k: int, os: List[List[int]]): Method =
    { vp: vp.slice(0, ar), ovs: os.slice(0, k).foldl([], (l, o) => l.append(o.slice(0, ar))) }

  action init = {
    nondet edges = CLASSES.map(i => 0.to(i - 1).map(j => (i, j))).flatten().powerset().oneOf()
    val a = ancestorsOf(edges)
    nondet extra = CLASSES.map(c => a.get(c).map(b => (c, b))).flatten().powerset().oneOf()
    val decl = CLASSES.mapBy(c =>
      edges.union(extra).filter(e => e._1 == c).map(e => e._2))
    val cones = CLASSES.mapBy(c => CLASSES.filter(d => d == c or a.get(d).contains(c)))
    val triples = product([CLASSES, CLASSES, CLASSES])

    nondet ar0 = 1.to(MAX_ARITY).oneOf()
    nondet ar1 = 1.to(MAX_ARITY).oneOf()
    nondet ar2 = 1.to(MAX_ARITY).oneOf()
    nondet vp0 = triples.oneOf()
    nondet vp1 = triples.oneOf()
    nondet vp2 = triples.oneOf()
    val c0 = product([cones.get(vp0[0]), cones.get(vp0[1]), cones.get(vp0[2])])
    val c1 = product([cones.get(vp1[0]), cones.get(vp1[1]), cones.get(vp1[2])])
    val c2 = product([cones.get(vp2[0]), cones.get(vp2[1]), cones.get(vp2[2])])
    nondet k0 = 0.to(MAX_OVERRIDERS).oneOf()
    nondet k1 = 0.to(MAX_OVERRIDERS).oneOf()
    nondet k2 = 0.to(MAX_OVERRIDERS).oneOf()
    nondet o00 = c0.oneOf()
    nondet o01 = c0.oneOf()
    nondet o02 = c0.oneOf()
    nondet o03 = c0.oneOf()
    nondet o10 = c1.oneOf()
    nondet o11 = c1.oneOf()
    nondet o12 = c1.oneOf()
    nondet o13 = c1.oneOf()
    nondet o20 = c2.oneOf()
    nondet o21 = c2.oneOf()
    nondet o22 = c2.oneOf()
    nondet o23 = c2.oneOf()
    nondet nm = 1.to(3).oneOf()
    all {
      directEdges' = edges,
      declared' = decl,
      methods' = [
        mk(ar0, vp0, k0, [o00, o01, o02, o03]),
        mk(ar1, vp1, k1, [o10, o11, o12, o13]),
        mk(ar2, vp2, k2, [o20, o21, o22, o23]),
      ].slice(0, nm),
    }
  }

  action step = all {
    directEdges' = directEdges,
    declared' = declared,
    methods' = methods,
  }
}
