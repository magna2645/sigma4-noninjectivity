import S4Lean.Core
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic

/-!
# Finite computations without materializing the index set

Lean's `Fin.foldr` uses a tail-recursive loop descending from `n` to zero.
The equations below connect these loops to quantification and finite sums
and products. None of the equations depend on native evaluation.
-/

namespace Sigma4

theorem every_iff (n : ℕ) (f : Fin n → Bool) :
    every n f = true ↔ ∀ i, f i = true := by
  unfold every
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldr_succ, Bool.and_eq_true, Fin.forall_fin_succ, and_comm]
    exact and_congr Iff.rfl (ih (fun i => f i.succ))

theorem total_eq (n : ℕ) (f : Fin n → ℕ) : total n f = ∑ i, f i := by
  unfold total
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldr_succ, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih (fun i => f i.succ))

theorem productN_eq (n : ℕ) (f : Fin n → ℕ) : productN n f = ∏ i, f i := by
  unfold productN
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldr_succ, Fin.prod_univ_succ]
    exact congrArg (f 0 * ·) (ih (fun i => f i.succ))

private theorem fact_eq (n : ℕ) : fact n = Nat.factorial n := by
  unfold fact
  rw [productN_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Nat.factorial_succ, Nat.mul_comm]
    exact congrArg ((n+1) * ·) ih

theorem chooseFast_eq (n k : ℕ) (h : k ≤ n) : chooseFast n k = n.choose k := by
  simp only [chooseFast, if_pos h, fact_eq, Nat.choose_eq_factorial_div_factorial h]

example : every 0 (fun _ => false) = true := by decide +kernel
example : every 5 (fun i => i.val != 2) = false := by decide +kernel
example : total 10 (fun i => i.val) = 45 := by decide +kernel
example : productN 6 (fun i => i.val + 1) = 720 := by decide +kernel
example : chooseFast 20 10 = 184756 := by decide +kernel

end Sigma4
