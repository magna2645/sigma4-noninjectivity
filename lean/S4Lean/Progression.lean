import S4Lean.Arithmetic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Global uniqueness cannot have density one once a collision exists

The other argument in the definition of uniqueness ranges over all
positive integers independently of the counting cutoff.
-/

namespace Sigma4
open Finset Filter Topology

def uniqueAt (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, 0 < m → sigma4 m = sigma4 n → m = n

noncomputable def uniqueCount (N : ℕ) : ℕ := by
  classical
  exact ((Icc 1 N).filter uniqueAt).card

theorem progression_of_collision {a b : ℕ} (hb : 0 < b)
    (hne : a ≠ b) (he : sigma4 a = sigma4 b) (k : ℕ) :
    ¬ uniqueAt (a + a * (a * b) * k) := by
  let t := a * b * k + 1
  have ht : 0 < t := Nat.succ_pos _
  have hc : Nat.Coprime (a * b * k) t :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hab := hc.of_dvd_left (Nat.dvd_mul_right (a * b) k)
  obtain ⟨ha',hb'⟩ := Nat.coprime_mul_iff_left.mp hab
  have heq : sigma4 (b*t) = sigma4 (a*t) := by
    change ArithmeticFunction.sigma 4 (b*t) = ArithmeticFunction.sigma 4 (a*t)
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hb',
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime ha']
    exact congrArg (fun z => z * sigma4 t) he.symm
  rw [show a + a * (a * b) * k = a * t by
        rw [show t = a * b * k + 1 from rfl, Nat.mul_add, Nat.mul_one,
            ← Nat.mul_assoc a (a * b) k, Nat.add_comm]]
  intro h
  exact hne (Nat.mul_right_cancel ht (h.2 _ (Nat.mul_pos hb ht) heq).symm)

/-- In every initial interval at least ⌊N/D⌋ arguments are not unique. -/
theorem count_of_collision {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hne : a ≠ b) (he : sigma4 a = sigma4 b) :
    ∃ D : ℕ, 0 < D ∧ ∀ N, uniqueCount N + N / D ≤ N := by
  classical
  let D := a * (a * b)
  have hd := Nat.mul_pos ha hb
  have hD : 0 < D := Nat.mul_pos ha hd
  refine ⟨D, hD, fun N => ?_⟩
  have hl : #(range (N / D)) ≤ #((Icc 1 N).filter fun n => ¬ uniqueAt n) := by
    refine Finset.card_le_card_of_injOn (fun k => a + D*k) ?_ ?_
    · intro k hk
      have hk' : k + 1 ≤ N / D := Finset.mem_range.mp hk
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.le_trans ha (Nat.le_add_right _ _), ?_⟩,
        progression_of_collision hb hne he k⟩
      calc
        a + D*k ≤ D + D*k := Nat.add_le_add_right (Nat.le_mul_of_pos_right a hd) _
        _ = (k+1)*D := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k, Nat.add_comm]
        _ ≤ N := (Nat.le_div_iff_mul_le hD).mp hk'
    · intro i _ j _ hij
      exact Nat.mul_left_cancel hD (Nat.add_left_cancel hij)
  rw [card_range] at hl
  unfold uniqueCount
  refine (Nat.add_le_add_left hl _).trans ?_
  rw [Finset.filter_card_add_filter_neg_card_eq_card, Nat.card_Icc, Nat.add_sub_cancel]

theorem density_ne_one_of_bound {D : ℕ} (hD : 0 < D)
    (hcount : ∀ N, uniqueCount N + N / D ≤ N) :
    ¬ Tendsto (fun N : ℕ => (uniqueCount N : ℝ) / N) atTop (𝓝 1) := by
  intro h
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hlt : (1 : ℝ) - 1 / D < 1 := sub_lt_self _ (one_div_pos.mpr hd)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (h.eventually_const_lt hlt)
  let k := K + 1
  have hk : 0 < k := Nat.succ_pos _
  have hN : (0 : ℝ) < ↑(D*k) := by exact_mod_cast Nat.mul_pos hD hk
  have upper := hcount (D*k)
  rw [Nat.mul_div_cancel_left k hD] at upper
  have hu : (uniqueCount (D*k) : ℝ) + k ≤ ↑(D*k) := by exact_mod_cast upper
  have lower := (lt_div_iff₀ hN).mp
    (hK (D*k) ((Nat.le_succ K).trans (Nat.le_mul_of_pos_left k hD)))
  rw [sub_mul, one_mul, Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ hd.ne', one_mul] at lower
  rw [Nat.cast_mul] at hu
  exact (not_lt_of_ge (le_sub_iff_add_le.mpr hu)) lower

end Sigma4
