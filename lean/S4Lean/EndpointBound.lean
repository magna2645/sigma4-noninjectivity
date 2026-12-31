import S4Lean.Block
import S4Lean.Typical
import S4Lean.Moment
import S4Lean.Fibers

/-!
# A finite bound for the reciprocal weight of primitive endpoints

The same cutoff for the complexity of the output is used on both
sides of a collision. An exceptional partner is charged only after
excluding atypical original arguments.
-/

namespace Sigma4
open Finset
open scoped Classical

namespace Plan
variable (b : Plan)

def partnerBad (X m : ℕ) : Prop := roughBad b.A m ∨ b.excessive X m

def pullback (X n : ℕ) : Prop :=
  corePart n ≤ b.T^3 ∧ (singles n).card ≤ b.J ∧
  ∃ m ∈ Icc 1 X, b.partnerBad X m ∧ sigma4 n = sigma4 m ∧
    (sigma4 n).divisors.card ≤ b.V

theorem single_bounds {X n p : ℕ} (hn : 0 < n) (hnX : n ≤ X)
    (hv : (sigma4 n).divisors.card ≤ b.V) (hp : p ∈ singles n) :
    p ∈ Icc 1 X ∧ (p^4+1).divisors.card ≤ b.V :=
  ⟨mem_Icc.mpr ⟨(single_prime hp).pos, (Nat.le_of_dvd hn (single_dvd hp)).trans hnX⟩,
   (tau_dvd_le (sigma4_pos hn) (sigma4_sub hn hp)).trans hv⟩

theorem classify {n X : ℕ} (hn : n ≤ X) (he : endpoint n) (hbig : b.cutoff < n) :
    initialBad b.T n ∨ b.excessive (2*X) n ∨ b.linked n ∨ b.pullback (2*X) n := by
  obtain ⟨m,h⟩ := he
  have hmX := h.bound.le.trans (Nat.mul_le_mul_left 2 hn)
  have hnX : n ≤ 2*X := by omega
  by_cases he₁ : initialBad b.T n
  · exact .inl he₁
  have hv := image_tau b h.left_pos he₁
  have hr : ¬ roughBad b.T n := fun z => he₁ (.inl z)
  obtain ⟨hc,hj⟩ := not_rough h.left_pos hr b.TJ
  right
  by_cases he₂ : b.excessive (2*X) n
  · exact .inl he₂
  right
  by_cases he₃ : b.partnerBad (2*X) m
  · exact .inr ⟨hc,hj,m,mem_Icc.mpr ⟨h.right_pos,hmX⟩,he₃,h.eq,hv⟩
  obtain ⟨hrm,hem⟩ := not_or.mp he₃
  obtain ⟨hcm,hkm⟩ := not_rough h.right_pos hrm b.AK
  obtain ⟨p,hp,hpC⟩ := b.has_large h.left_pos hbig hc hj
  obtain ⟨hpX,hpv⟩ := b.single_bounds h.left_pos hnX hv hp
  left
  refine ⟨p,single_dvd hp,concentrate h b.hG b.GC hp hpC
    (hcm.trans (Nat.pow_le_pow_left b.AG _)) hkm (b.below_limit hkm hem hpX hpv) ?_⟩
  intro q hq
  rw [h.eq] at hv
  obtain ⟨hqX,hqv⟩ := b.single_bounds h.right_pos hmX hv hq
  exact b.below_limit (hj.trans b.JK) he₂ hqX hqv


theorem excessive_mass (X : ℕ) :
    mass X (b.excessive X) ≤ b.moment (harm X) :=
  interaction_bad X b.K b.V b.G ((by decide : 0 < 2).trans_le b.hG)

theorem pullback_mass (X : ℕ) :
    mass X (b.pullback X) ≤
      2*((b.T:ℝ)^3 * ((b.V:ℝ)+1)^b.J) * (2*harm X^2/b.A + b.moment (harm X)) := by
  apply (mass_transfer X b.T b.J b.V (b.partnerBad X)).trans
  exact mul_le_mul_of_nonneg_left ((mass_or X _ _).trans
    (add_le_add (rough_mass X b.A b.hA) (b.excessive_mass X))) (by positivity)


theorem block_mass (X : ℕ) :
    mass X (fun n => endpoint n ∧ b.cutoff < n) ≤ b.cost (harm (2*X)) := by
  have h := mass_mono (P := fun n => endpoint n ∧ b.cutoff < n)
    (show X ≤ 2*X by omega) (fun _ _ hn hs => b.classify hn hs.1 hs.2)
  refine h.trans ((mass_or _ _ _).trans (add_le_add (initial_mass _ _ b.hT) ?_))
  refine (mass_or _ _ _).trans (add_le_add (b.excessive_mass _) ?_)
  exact (mass_or _ _ _).trans (add_le_add (b.linked_mass _) (b.pullback_mass _))

end Plan
end Sigma4

#print axioms Sigma4.Plan.block_mass
