# Verification record

Local verification on 15 December 2026 with Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.

The source check matched 188 module imports and scanned 190 Lean files including the library entry and the audit. It found no placeholders, unsafe declarations or custom axioms.

~~~text
Build completed successfully (4115 jobs).
Checked 6358 declarations in 189 modules. Axioms used [Quot.sound, Classical.choice, propext]
'Periods.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The output above is an excerpt from the local build and audit. See [AxiomAudit.lean](AxiomAudit.lean) for the check of every declaration and [the main statement](Periods/Theorem11.lean) for the three explicit mathematical hypotheses. The counts include automatically generated and private declarations. They do not measure mathematical coverage.

To repeat the check run the commands in [README.md](README.md). [The CI workflow](.github/workflows/lean.yml) is included for use after publication. The recorded checks ran locally.
