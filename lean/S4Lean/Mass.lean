import S4Lean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! # Reciprocal weights on finite sets of positive integers -/
noncomputable section
namespace Sigma4
open Finset
open scoped Classical

def mass (X : ℕ) (P : ℕ → Prop) : ℝ :=
  ∑ n ∈ (Icc 1 X).filter P, (n : ℝ)⁻¹

def harm (X : ℕ) : ℝ := 1 + ∑ n ∈ Icc 1 X, (n : ℝ)⁻¹

theorem harm_ge (X : ℕ) : 1 ≤ harm X := by
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => by positivity)

variable {X Y : ℕ} {P Q : ℕ → Prop}

theorem mass_nonneg (X : ℕ) (P : ℕ → Prop) : 0 ≤ mass X P :=
  sum_nonneg fun i _ => by positivity

theorem mass_mono (h : X ≤ Y) (hp : ∀ n, 0 < n → n ≤ X → P n → Q n) :
    mass X P ≤ mass Y Q := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hn,hp'⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2.trans h⟩,hp n h1 h2 hp'⟩
  · intros; positivity

theorem mass_or (X : ℕ) (P Q : ℕ → Prop) :
    mass X (fun n => P n ∨ Q n) ≤ mass X P + mass X Q := by
  unfold mass
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hp : P i <;> by_cases hq : Q i <;> simp [hp,hq]

theorem mass_ex {ι : Type*} (X : ℕ) (s : Finset ι) (R : ι → ℕ → Prop) :
    mass X (fun n => ∃ i ∈ s, R i n) ≤ ∑ i ∈ s, mass X (R i) := by
  unfold mass
  simp only [sum_filter]
  rw [sum_comm (s := s)]
  refine sum_le_sum fun n _ => ?_
  split
  · next h =>
    obtain ⟨i, hi, hR⟩ := h
    exact (le_of_eq (if_pos hR).symm).trans
      (single_le_sum (f := fun j => if R j n then (n:ℝ)⁻¹ else 0)
        (fun j _ => by dsimp; split <;> positivity) hi)
  · exact sum_nonneg fun j _ => by split <;> positivity

theorem mass_markov (X : ℕ) (P : ℕ → Prop) (w : ℕ → ℝ) (u : ℝ)
    (hw : ∀ n ∈ Icc 1 X, 0 ≤ w n)
    (h : ∀ n ∈ Icc 1 X, P n → u ≤ w n) :
    u * mass X P ≤ ∑ n ∈ Icc 1 X, w n / n := by
  unfold mass
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset P (Icc 1 X))
    (f := fun n => w n / n) (fun n hn _ => div_nonneg (hw _ hn) (by positivity)))
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hn,hp⟩ := mem_filter.mp hn
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (h _ hn hp) (by positivity)


theorem mass_dvd (X d : ℕ) : mass X (fun n => d ∣ n) ≤ harm X / d := by
  by_cases hd : d = 0
  · subst d
    have he : (Icc 1 X).filter (fun n => 0 ∣ n) = ∅ := by ext; simp; omega
    rw [mass, filter_congr_decidable _ (fun n => 0 ∣ n) _, he]; simp
  have hpos := Nat.pos_of_ne_zero hd
  have sub : (Icc 1 X).filter (fun n => d ∣ n) ⊆ (Icc 1 X).image (fun k => d*k) := by
    intro n hn
    obtain ⟨hn,k,rfl⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    exact mem_image.mpr ⟨k,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hl,
      (Nat.le_mul_of_pos_left k hpos).trans hu⟩,rfl⟩
  rw [mass, filter_congr_decidable _ (fun n => d ∣ n) _]
  refine (sum_le_sum_of_subset_of_nonneg sub
    (f := fun n : ℕ => (n:ℝ)⁻¹) (fun _ _ _ => by positivity)).trans ?_
  rw [sum_image (fun _ _ _ _ e => Nat.mul_left_cancel hpos e)]
  simp only [Nat.cast_mul, mul_inv_rev, ← sum_mul, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem mass_multiples (X : ℕ) (P : ℕ → Prop) :
    mass X (fun n => ∃ d : ℕ, d ∣ n ∧ P d) ≤ harm X * mass X P := by
  let s := (Icc 1 X).filter P
  have hm : mass X (fun n => ∃ d : ℕ, d ∣ n ∧ P d) ≤
      mass X (fun n => ∃ d ∈ s, d ∣ n) := by
    apply mass_mono le_rfl
    rintro n hn hx ⟨d,hd,hp⟩
    exact ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hn,
      (Nat.le_of_dvd hn hd).trans hx⟩,hp⟩,hd⟩
  refine hm.trans ((mass_ex X s (fun d n => d ∣ n)).trans ?_)
  rw [mass, mul_sum]
  exact sum_le_sum fun d _ => by simpa [div_eq_mul_inv] using mass_dvd X d


theorem sum_square_tail (X T : ℕ) (hT : 0 < T) :
    (∑ d ∈ (Icc 1 X).filter (fun d => T < d), ((d:ℝ)^2)⁻¹) ≤ (T:ℝ)⁻¹ := by
  suffices (∑ d ∈ (Icc 1 X).filter (fun d => T < d), ((d:ℝ)^2)⁻¹) ≤
      (T:ℝ)⁻¹ - ((max X T : ℕ) : ℝ)⁻¹ from this.trans (sub_le_self _ (by positivity))
  induction X with
  | zero => simp
  | succ X ih =>
    rw [show Icc 1 (X+1) = insert (X+1) (Icc 1 X) by ext; simp; omega, filter_insert]
    split
    · next h =>
      rw [sum_insert (by simp), max_eq_left (by omega : T ≤ X+1)]
      rw [max_eq_left (by omega : T ≤ X)] at ih
      have hX : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
      have h' : ((↑(X+1) : ℝ)^2)⁻¹ ≤ (X:ℝ)⁻¹ - (↑(X+1) : ℝ)⁻¹ := by
        push_cast
        field_simp
        linarith
      linarith
    · next h =>
      rw [max_eq_right (by omega : X+1 ≤ T)]
      rwa [max_eq_right (by omega : X ≤ T)] at ih

theorem mass_square (X T : ℕ) (hT : 0 < T) :
    mass X (fun n => ∃ d : ℕ, T < d ∧ d^2 ∣ n) ≤ harm X / T := by
  let s := (Icc 1 X).filter (fun d => T < d)
  refine le_trans (b := mass X (fun n => ∃ d ∈ s, d^2 ∣ n)) ?_ ?_
  · apply mass_mono le_rfl
    rintro n hn hx ⟨d,hd,hp⟩
    exact ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, (Nat.le_of_dvd hn
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hp)).trans hx⟩,hd⟩,hp⟩
  refine (mass_ex X s (fun d n => d^2 ∣ n)).trans ?_
  rw [div_eq_mul_inv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_square_tail X T hT)
    (zero_le_one.trans (harm_ge X)))
  rw [mul_sum]
  refine sum_le_sum fun d _ => ?_
  have h := mass_dvd X (d^2)
  rw [Nat.cast_pow, div_eq_mul_inv] at h
  exact h

end Sigma4
