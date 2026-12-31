import Mathlib.NumberTheory.ArithmeticFunction

/-!
# From equal column totals to a collision of divisor fourth-power sums

Every selected row represents one distinct prime input.  The labels on
the columns may be arbitrary naturals.  No primality or unique factorization
property of those labels is assumed.
-/

namespace Sigma4

open Finset

/-- Sum of fourth powers of all positive divisors. -/
def sigma4 (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d ^ 4

variable {I : Type*} [Fintype I]

/-- Multiply the prime inputs corresponding to the selected rows. -/
def F (p : I → ℕ) (x : I → Bool) : ℕ := ∏ i, if x i then p i else 1

theorem F_pos (p : I → ℕ) (hp : ∀ i, Nat.Prime (p i)) (x : I → Bool) :
    0 < F p x := by
  rw [F, ← Finset.prod_filter]
  exact Finset.prod_pos fun i _ => (hp i).pos

theorem dvd_F_iff (p : I → ℕ) (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (x : I → Bool) (i : I) : p i ∣ F p x ↔ x i = true := by
  rw [F, ← Finset.prod_filter, (hp i).prime.dvd_finset_prod_iff]
  constructor
  · rintro ⟨j, hj, h⟩
    have hij := hinj ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp h)
    exact hij.symm ▸ (Finset.mem_filter.mp hj).2
  · exact fun hi => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, dvd_rfl⟩

theorem F_injective (p : I → ℕ) (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p) :
    Function.Injective (F p) := by
  intro x y h
  funext i
  rw [Bool.eq_iff_iff, ← dvd_F_iff p hp hinj, ← dvd_F_iff p hp hinj, h]

theorem sigma4_F (p : I → ℕ) (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (x : I → Bool) : sigma4 (F p x) = ∏ i, if x i then p i ^ 4 + 1 else 1 := by
  change ArithmeticFunction.sigma 4 (F p x) = _
  rw [F, ← Finset.prod_filter, ← Finset.prod_filter,
    ArithmeticFunction.isMultiplicative_sigma.map_prod]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [ArithmeticFunction.sigma_apply, (hp i).divisors]
    simp [Ne.symm (hp i).ne_one, Nat.add_comm]
  · exact fun i _ j _ hij => (Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hij)

variable {Q : Type*} [Fintype Q]

/-- Regroup the products by column after applying multiplicativity. -/
theorem sigma4_F_columns (p : I → ℕ) (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (q : Q → ℕ) (e : I → Q → ℕ) (hrow : ∀ i, p i ^ 4 + 1 = ∏ j, q j ^ e i j)
    (x : I → Bool) :
    sigma4 (F p x) = ∏ j, q j ^ (∑ i, if x i then e i j else 0) := by
  rw [sigma4_F p hp hinj, ← Finset.prod_filter]
  simp_rw [hrow, ← Finset.sum_filter, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_comm

/-- If two different subsets give the same column sums, the fourth-power
divisor sum is not injective on positive integers. -/
theorem collision (p : I → ℕ) (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (q : Q → ℕ) (e : I → Q → ℕ) (hrow : ∀ i, p i ^ 4 + 1 = ∏ j, q j ^ e i j)
    (x y : I → Bool) (hne : x ≠ y)
    (heq : ∀ j, (∑ i, if x i then e i j else 0) = ∑ i, if y i then e i j else 0) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m ≠ n ∧ sigma4 m = sigma4 n := by
  refine ⟨F p x, F p y, F_pos p hp x, F_pos p hp y, (F_injective p hp hinj).ne hne, ?_⟩
  rw [sigma4_F_columns p hp hinj q e hrow, sigma4_F_columns p hp hinj q e hrow]
  simp_rw [heq]

end Sigma4
