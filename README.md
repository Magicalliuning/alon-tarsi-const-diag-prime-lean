# Zappa's Constant-Diagonal Alon-Tarsi Extension for Prime Orders

Unconditional pure-Mathlib Lean 4 formalization of `EvenOddLatinSquares.alon_tarsi.variants.const_diag_prime` from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Other/EvenOddLatinSquares.lean).

- **Repository**: `https://github.com/Magicalliuning/alon-tarsi-const-diag-prime-lean`
- **Lean toolchain**: `leanprover/lean4:v4.35.0`
- **Mathlib revision**: `56a005855ea17e0b0958f73ec801ae140b0a1679`
- **Permitted axioms**: `propext`, `Quot.sound`, `Classical.choice`
- **Verification**: `lake build`, strict `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`, and 3-kernel `lake comparator` (`lean4 v4.35.0`, `nanoda_bin`, `con-ron`) via `./scripts/verify-comparator.sh`.
