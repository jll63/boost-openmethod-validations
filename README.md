# Boost.OpenMethod validations

Formal models of parts of [Boost.OpenMethod](https://github.com/boostorg/openmethod),
checked with [Quint](https://quint-lang.org) and [Lean](https://lean-lang.org).
Each subdirectory covers one part of the library and says which revision it
models.

| Directory | What | Tool |
|---|---|---|
| [dispatch-table-construction](dispatch-table-construction) | `initialize()`: class hierarchy, slot allocation, dispatch tables, overrider selection, `next` | Quint |

## Tools

- Quint: `npm install -g @informalsystems/quint`. `quint verify` also needs
  Java 17+ (for Apalache); `quint run` does not.
- Lean: install [elan](https://github.com/leanprover/elan), which fetches the
  toolchain.
