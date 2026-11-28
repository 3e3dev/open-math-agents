import OMAStatements.S_oeis_a068828
import Mathlib

/-!
The arrow binds tighter than the iff, so the statement reads
`(p < q → ... → q * q ≤ p * r) ↔ 2 * q < p + r` for all `N p q r`.
At `N = p = q = r = 0` the left side holds vacuously (`0 < 0` is false)
while the right side `0 < 0` fails.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a068828.main) := by
  intro h
  have h1 : 2 * 0 < 0 + 0 :=
    (h 0 0 0 0).mp (fun h0 => absurd h0 (lt_irrefl 0))
  exact absurd h1 (by norm_num)
