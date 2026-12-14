# Contributing

This repository is an in-progress Lean 4 formalization. Contributions should
keep the distinction between proved Lean results, explicit external inputs,
and unfinished parts of the paper visible.

## Local checks

Install the Lean version from `lean-toolchain`, then run

```sh
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

The axiom audit should report only Lean's standard axioms for each listed
result. Do not use `sorry`, `admit`, or project-defined axioms to close a proof.

## Scope and attribution

The target paper is identified in [PAPER.md](PAPER.md). Please add source
references to declarations and update [FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md)
when coverage changes. Previously proved external results, including OpenAI manuscripts, can be used with explicit, verifiable statements. Record references and outstanding applicability checks in [EXTERNAL_RESULTS.md](EXTERNAL_RESULTS.md). Proofs of internal claims require their own Lean derivations.

The source paper is licensed under CC BY 4.0. This notice does not assign a
license to the Lean formalization. A project maintainer should choose and add
a software license before accepting contributions intended for redistribution.
