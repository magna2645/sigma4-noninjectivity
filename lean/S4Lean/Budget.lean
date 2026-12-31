import S4Lean.Weights

/-!
# Converting the finite integer budget to a strict log inequality

There are two choices per root and `z j` choices per group after its parent
bit is fixed. The identity `2 * z j = b j * m j` accounts for both parent
bits, `b j` allowed central counts and `m j` patterns per count.
-/

namespace Sigma4

open Finset

private theorem sum_charge {X : Type} [Fintype X] (a : X → ℕ) :
    ∑ i, (a i : ℝ) * Real.log 2 / 256 =
      ((∑ i, a i : ℕ) : ℝ) * Real.log 2 / 256 := by
  simp only [div_eq_mul_inv, ← sum_mul, Nat.cast_sum]

/-- The integer test combines all selected groups and remaining columns.
Here `t j` is the number of child rows, so that group `j` has size `t j + 1`. -/
theorem budget {R J U : Type} [Fintype R] [Fintype J] [Fintype U]
    (t m b z c : J → ℕ) (u : U → ℕ)
    (hm : ∀ j, 0 < m j) (hb : ∀ j, 0 < b j)
    (hz : ∀ j, 2 * z j = b j * m j)
    (hc : ∀ j, 2 ^ (256 * (t j + 1)) ≤ 2 ^ c j * (m j) ^ 256)
    (h : (∑ j, c j) + (∑ i, u i) < 256 * (Fintype.card R + ∑ j, t j)) :
    (∑ j, Real.log (b j : ℝ)) + (∑ i, (u i : ℝ) * Real.log 2 / 256) <
      Real.log ((↑(2 ^ Fintype.card R * ∏ j, z j : ℕ)) : ℝ) := by
  have zp (j : J) : 0 < (z j : ℝ) := by
    have hprod : 0 < 2 * z j := (hz j).symm ▸ Nat.mul_pos (hb j) (hm j)
    exact Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left hprod)
  have charge (j : J) :
      Real.log (b j : ℝ) + (t j : ℝ) * Real.log 2 ≤
        (c j : ℝ) * Real.log 2 / 256 + Real.log (z j : ℝ) := by
    have eq : 2 * (z j : ℝ) = (b j : ℝ) * (m j : ℝ) := by exact_mod_cast hz j
    have e := congrArg Real.log eq
    rw [Real.log_mul two_ne_zero (zp j).ne',
      Real.log_mul (Nat.cast_pos.mpr (hb j)).ne' (Nat.cast_pos.mpr (hm j)).ne'] at e
    have hcost := log_group_le (hm j) (hc j)
    push_cast at hcost
    linarith only [e, hcost]
  have htotal := sum_le_sum (s := univ) fun j _ => charge j
  rw [sum_add_distrib, sum_add_distrib, sum_charge, ← sum_mul, ← Nat.cast_sum] at htotal
  have hh : ((∑ j, c j : ℕ) : ℝ) + ((∑ i, u i : ℕ) : ℝ) <
      256 * ((Fintype.card R : ℝ) + ((∑ j, t j : ℕ) : ℝ)) := by exact_mod_cast h
  have hs := mul_lt_mul_of_pos_right hh (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hp := prod_pos (s := univ) fun j _ => zp j
  rw [sum_charge, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod,
    Real.log_mul (pow_ne_zero _ two_ne_zero) hp.ne', Real.log_pow,
    Real.log_prod _ _ (fun j _ => (zp j).ne')]
  linarith only [htotal, hs]

end Sigma4
