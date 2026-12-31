import S4Lean.Mass

/-!
# Finite parameters for a block of endpoints

The bounds T, A control the divisor counts of the original integer and
the partner. V bounds the divisor count of their common image. G is the
slack in the product of gcd conditions, and C bounds each cofactor.
-/

namespace Sigma4
structure Plan where
  T : ℕ
  J : ℕ
  V : ℕ
  A : ℕ
  K : ℕ
  G : ℕ
  C : ℕ
  small : 32 ≤ T
  TJ : T ≤ 2^J
  large : T ≤ A
  AK : A ≤ 2^K
  JK : J ≤ K
  AG : A ≤ G
  VC : T^(13+6*J) ≤ V
  GC : G^(3*K+20) ≤ C

namespace Plan
variable (b : Plan)

def cutoff : ℕ := (b.C^10)^(b.K+1)

noncomputable def moment (H : ℝ) :=
  H^2 * (1 + 16 * H * (b.V:ℝ)^3)^b.K / b.G

noncomputable def cost (H : ℝ) :=
  (2*H^2/b.T + 16*H^6/b.T) + (b.moment H +
    (2*H/(b.C:ℝ)^8 + 2*((b.T:ℝ)^3 * ((b.V:ℝ)+1)^b.J) * (2*H^2/b.A + b.moment H)))

theorem hT : 0 < b.T := lt_of_lt_of_le (by decide) b.small
theorem hA : 0 < b.A := b.hT.trans_le b.large
theorem hG : 2 ≤ b.G := (show 2 ≤ 32 by decide).trans (b.small.trans (b.large.trans b.AG))
theorem gle : b.G ≤ b.C :=
  (Nat.le_self_pow (show 3*b.K+20 ≠ 0 by omega) _).trans b.GC
theorem hC : 2 ≤ b.C := b.hG.trans b.gle

end Plan
end Sigma4
