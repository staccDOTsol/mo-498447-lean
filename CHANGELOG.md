# Changelog

## 2026-12-29

- Initial public release of `MO498447.lean` (standalone zero-import Lean `4.37.1` companion formalization for MathOverflow 498447 / `google-deepmind/formal-conjectures#12790`).
- Verified 15 headline theorems (4 with 0 axioms, 11 strictly `[propext, Classical.choice, Quot.sound]`), including enumerator length proofs, `p_eq_q_iff`, `conjecture_iff_mod`, `p_seven`/`q_seven`/`seven_counterexample` without `native_decide`, `all_0_to_7_fail`, and `mo498447_8_to_13`.
- Added MIT `LICENSE`, `.github/FUNDING.yml`, `README.md`, and `SHA256SUMS.txt`.
