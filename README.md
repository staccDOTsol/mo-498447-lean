> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# mo-498447-lean

Standalone zero-import Lean `4.37.1` companion formalization for MathOverflow 498447 (`google-deepmind/formal-conjectures#12790`: for any integer `n > 7`, `p(n)` is not congruent to `0`, `+1`, or `-1 (mod q(n))`, where `p(n)` counts partitions and `q(n)` counts partitions into distinct parts).

Author: `@staccoverflow` (https://x.com/staccoverflow)

## Verified Theorems (`namespace Mathoverflow498447`)

Zero imports, zero `sorry`, zero `native_decide`, zero `set_option`. Of the 15 headline theorems, 4 depend on **0 axioms** and 11 depend strictly on `[propext, Classical.choice, Quot.sound]`:

- Exact enumerators & structure (std-3):
  - `length_partsList` & `length_distinctPartsList`: explicit partition enumerators match `pCount` and `qCount`.
  - `qCount_le_pCount`: `qCount n k <= pCount n k` for all `n, k`.
  - `p_ge_one` & `q_ge_one`: `1 <= p n` and `1 <= q n` for all `n`.
  - `q_lt_p_of_ge_two`: `q n < p n` for all `n >= 2`.
  - `p_eq_q_iff`: `p n = q n <-> n <= 1`.
  - `q_ge_two_of_ge_three`: `2 <= q n` for all `n >= 3`.
  - `conjecture_iff_mod`: for all `n >= 3`, `~(q n | p n) /\ ~(q n | (p n - 1)) /\ ~(q n | (p n + 1))` iff `2 <= p n % q n /\ p n % q n + 2 <= q n`.
- Kernel-verified checks without `native_decide`:
  - `p_seven` (**`0` axioms**): `p 7 = 15`.
  - `q_seven` (**`0` axioms**): `q 7 = 5`.
  - `seven_counterexample` (**`0` axioms**): `q 7 | p 7`.
  - `all_0_to_7_fail` (std-3): every `0 <= n <= 7` satisfies `p n === 0, +1, or -1 (mod q n)`.
  - `mo498447_mod_8_to_13` (**`0` axioms**) & `mo498447_8_to_13` (std-3): every `8 <= n <= 13` satisfies the conjecture.

Note: `MO498447.lean` includes trailing `#print axioms` statements at lines 443-457 so running `lean` prints axiom usage directly.

## Contents

- `MO498447.lean` (`459` lines, `17,195` bytes, SHA256 `21da01f6b8d69a46c2a5f6d03c115d95599b76fa5f6bd21992db1025370b5c0b`)
- `LICENSE` (MIT)
- `CHANGELOG.md`
- `.github/FUNDING.yml`
- `SHA256SUMS.txt`

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO498447.lean
shasum -a 256 -c SHA256SUMS.txt
```

The general theorem for all `n > 7` remains open.
