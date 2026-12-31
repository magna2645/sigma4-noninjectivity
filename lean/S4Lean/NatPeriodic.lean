import S4Lean.Primitive
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring

/-!
# Periodic cutoffs and finite covers

Count positive arguments in the same window as 'uniqueCount'. Periodicity
is needed only for finite truncations, not for the set being measured.
-/

namespace Sigma4.NatDensity

open Finset Filter Topology
open scoped Classical
noncomputable section

def cnt (P : ℕ → Prop) (N : ℕ) : ℕ := #((Icc 1 N).filter P)

def freq (P : ℕ → Prop) (N : ℕ) : ℝ := (cnt P N : ℝ) / N

theorem cnt_le (P : ℕ → Prop) (N : ℕ) : cnt P N ≤ N := by
  unfold cnt
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_filter_le (Icc 1 N) P

theorem cnt_mono {P Q : ℕ → Prop} {N : ℕ} (hp : ∀ n, 0 < n → P n → Q n) :
    cnt P N ≤ cnt Q N := by
  unfold cnt
  refine Finset.card_le_card ?_
  intro n hn
  obtain ⟨hn₁,hn₂⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hn₁,hp n (mem_Icc.mp hn₁).1 hn₂⟩

/-- A finite cover by dilates of the positive integers satisfying R.
Different dilates need not be disjoint. -/
theorem cnt_cover {P Q R : ℕ → Prop} {N : ℕ} {T : Finset ℕ}
    (h : ∀ n, 0 < n → n ≤ N → P n → ¬ Q n →
        ∃ a k : ℕ, a ∈ T ∧ 0 < a ∧ n = a * k ∧ R k) :
    cnt P N ≤ cnt Q N + ∑ a ∈ T, cnt R (N / a) := by
  let K := fun a : ℕ => (Icc 1 (N / a)).filter R
  let J := fun a : ℕ => (K a).image (fun k => a*k)
  have sub : (Icc 1 N).filter P ⊆ (Icc 1 N).filter Q ∪ T.biUnion J := by
    intro n hn
    obtain ⟨hn₁,hp⟩ := mem_filter.mp hn
    obtain ⟨hn₀,hnN⟩ := mem_Icc.mp hn₁
    by_cases hq : Q n
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hn₁,hq⟩))
    obtain ⟨a,k,ha,hapos,hk,hr⟩ := h n hn₀ hnN hp hq
    have hk₀ : 0 < k := by
      by_contra! hk'
      have : k = 0 := by omega
      simp [this] at hk
      omega
    have hkN : k ≤ N / a := by
      rw [Nat.le_div_iff_mul_le hapos, Nat.mul_comm, ← hk]
      exact hnN
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨a,ha,mem_image.mpr
      ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨hk₀,hkN⟩,hr⟩,hk.symm⟩⟩))
  have hu : #(T.biUnion J) ≤ ∑ a ∈ T, cnt R (N / a) := by
    apply Finset.card_biUnion_le.trans
    exact Finset.sum_le_sum fun _ _ => Finset.card_image_le
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left hu _))

theorem cnt_range (P : ℕ → Prop) (N : ℕ) :
    cnt P N = ∑ i ∈ range N, if P (1+i) then 1 else 0 := by
  have hs := Finset.sum_boole (R := ℕ) P (Icc 1 N)
  have ic : Ico 1 N.succ = Icc 1 N := Finset.Ico_succ_right_eq_Icc 1 N
  rw [Nat.cast_id, ← ic, Finset.sum_Ico_eq_sum_range] at hs
  simpa only [ic, Nat.succ_sub_one, cnt] using hs.symm

variable {P : ℕ → Prop} {B : ℕ}

theorem cnt_split (hp : ∀ n, P (n+B) ↔ P n) (q r : ℕ) :
    cnt P (B*q+r) = q * cnt P B + cnt P r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Nat.add_comm (B*q) B, Nat.add_assoc]
    have block : ∀ m : ℕ, cnt P (B+m) = cnt P B + cnt P m := by
      intro m
      simp only [cnt_range, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Nat.add_comm B i, ← Nat.add_assoc, hp]
    rw [block, ih, Nat.succ_mul]
    omega

theorem cnt_exact (hp : ∀ n, P (n+B) ↔ P n) (hB : 0 < B) {N : ℕ} (hN : B ∣ N) :
    (cnt P N : ℝ) = freq P B * N := by
  obtain ⟨q,rfl⟩ := hN
  have h := cnt_split hp q 0
  have h0 : cnt P 0 = 0 := Nat.eq_zero_of_le_zero (cnt_le P 0)
  rw [Nat.add_zero,h0,Nat.add_zero] at h
  have bp : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  rw [h, freq, Nat.cast_mul, Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ bp, mul_comm]

theorem freq_periodic (hp : ∀ n, P (n+B) ↔ P n) (hB : 0 < B) :
    Tendsto (freq P) atTop (𝓝 (freq P B)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((tendsto_const_div_atTop_nhds_zero_nat B).eventually_lt_const hε)
  refine ⟨K+1,fun N hN => ?_⟩
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have bp : (0 : ℝ) < B := by exact_mod_cast hB
  have hloe : 0 ≤ freq P B := div_nonneg (Nat.cast_nonneg _) bp.le
  have hhie : freq P B ≤ 1 := by
    rw [freq, div_le_iff₀ bp,one_mul]
    exact_mod_cast cnt_le P B
  let r := N % B
  let q := N / B
  have hr : r < B := Nat.mod_lt _ hB
  have hqr : B*q + r = N := (Nat.add_comm _ _).trans (Nat.mod_add_div _ _)
  have hsum : (cnt P N : ℝ) = freq P B * (↑B * ↑q) + ↑(cnt P r) := by
    have h := cnt_split hp q r
    rw [hqr] at h
    rw [h, freq, Nat.cast_add, Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ bp.ne',
        mul_comm (q:ℝ)]
  have hrN : (B : ℝ) * q + ↑r = (N : ℝ) := by exact_mod_cast hqr
  have hr' : (r : ℝ) ≤ (B : ℝ) := by exact_mod_cast hr.le
  have l1 : 0 ≤ (cnt P r : ℝ) := Nat.cast_nonneg _
  have u1 : (cnt P r : ℝ) ≤ (B : ℝ) := by exact_mod_cast (cnt_le P r).trans hr.le
  have l2 := mul_nonneg hloe (Nat.cast_nonneg r)
  have u2 : freq P B * ↑r ≤ (B : ℝ) :=
    (mul_le_mul_of_nonneg_right hhie (Nat.cast_nonneg r)).trans (by rwa [one_mul])
  have hh : (cnt P N : ℝ) - freq P B * N = (cnt P r : ℝ) - freq P B * r := by
    rw [hsum, ← hrN, mul_add]
    ring
  have hsub : freq P N - freq P B = ((cnt P r : ℝ) - freq P B * r) / N := by
    rw [← hh,sub_div, mul_div_cancel_right₀ _ hNp.ne']
    rfl
  rw [Real.dist_eq, hsub, abs_div, abs_of_pos hNp]
  have hu : |(cnt P r : ℝ) - freq P B * r| ≤ (B : ℝ) :=
    abs_le.mpr ⟨by linarith only [l1,u2],by linarith only [u1,l2]⟩
  exact (div_le_div_of_nonneg_right hu hNp.le).trans_lt (hK N (by omega))

end
end Sigma4.NatDensity
