import S4Lean.Plan
import S4Lean.Concentrate
import S4Lean.Spacing

/-!
# The contribution of primitive endpoints to one block

First discard atypical inputs. For the survivors the common value has
few divisors. This permits pulling back atypical *partners*. On the
remaining pairs a large prime occurring exactly once forces a pair of
prime inputs with small cofactors. No distributional assumption on
primes, or independence of the gcd conditions, is used.
-/

namespace Sigma4
open Finset
open scoped Classical

namespace Plan
variable (b : Plan)

def excessive (X n : ℕ) : Prop :=
  (singles n).card ≤ b.K ∧ ∃ p ∈ Icc 1 X,
    (p^4+1).divisors.card ≤ b.V ∧ p*b.G < interaction (p^4+1) n

def linked (n : ℕ) : Prop := ∃ p : ℕ, p ∣ n ∧ near b.C p

theorem linked_mass (X : ℕ) :
    mass X b.linked ≤ 2*harm X / (b.C:ℝ)^8 := by
  refine (mass_multiples X (near b.C)).trans ?_
  have hs : mass X (near b.C) ≤ 2 / (b.C:ℝ)^8 := spacing b.C X b.hC
  exact (mul_le_mul_of_nonneg_left hs (zero_le_one.trans (harm_ge X))).trans
    (le_of_eq (by ring))

theorem has_large {n : ℕ} (hn : 0 < n) (hbig : b.cutoff < n)
    (hc : corePart n ≤ b.T^3) (hj : (singles n).card ≤ b.J) :
    ∃ p ∈ singles n, b.C^10 < p := by
  by_contra! h
  have hC : 0 < b.C := (show 0 < 2 by decide).trans_le b.hC
  have hTC := b.large.trans (b.AG.trans b.gle)
  apply (not_lt_of_ge _ hbig)
  calc
    n = corePart n * ∏ p ∈ singles n, p := peel n hn
    _ ≤ b.C^10 * ∏ _ ∈ singles n, b.C^10 := by
      refine Nat.mul_le_mul (hc.trans ?_) (prod_le_prod (fun _ _ => Nat.zero_le _) h)
      exact (Nat.pow_le_pow_left hTC 3).trans (Nat.pow_le_pow_right hC (by decide))
    _ ≤ b.cutoff := by
      rw [prod_const, cutoff, pow_succ' (b.C^10) b.K]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (pow_pos hC _) (hj.trans b.JK))


theorem below_limit {n X p : ℕ} (hn : (singles n).card ≤ b.K)
    (hg : ¬ b.excessive X n) (hp : p ∈ Icc 1 X)
    (hv : (p^4+1).divisors.card ≤ b.V) :
    interaction (p^4+1) n ≤ p*b.G :=
  le_of_not_gt fun h => hg ⟨hn,p,hp,hv,h⟩

end Plan
end Sigma4
