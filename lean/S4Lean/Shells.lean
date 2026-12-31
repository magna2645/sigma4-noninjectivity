import S4Lean.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic shell bounds for the endpoint reciprocal series

The cutoff exponent P need not be monotone. The contribution of the
transition from P k to P (k+1) accounts only for newly admitted terms.
-/

namespace Sigma4
open Filter Finset Topology
open scoped Classical

def polyBound (P : ℕ → ℕ) : Prop := ∃ c d : ℕ, ∀ k, P k ≤ c*(k+1)^d

namespace polyBound
variable {P Q : ℕ → ℕ}

theorem const (c : ℕ) : polyBound (fun _ => c) := ⟨c,0,fun _ => by simp⟩

theorem id : polyBound (fun k => k) := ⟨1,1,fun k => by simp⟩

theorem mono (hq : polyBound Q) (hle : ∀ k, P k ≤ Q k) : polyBound P := by
  obtain ⟨c,d,h⟩ := hq
  exact ⟨c,d,fun k => (hle k).trans (h k)⟩

theorem add (hp : polyBound P) (hq : polyBound Q) :
    polyBound (fun k => P k + Q k) := by
  obtain ⟨c,d,h⟩ := hp
  obtain ⟨e,f,g⟩ := hq
  refine ⟨c+e,d+f,fun k => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((h k).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))))
    ((g k).trans (Nat.mul_le_mul_left e (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))))

theorem mul (hp : polyBound P) (hq : polyBound Q) :
    polyBound (fun k => P k * Q k) := by
  obtain ⟨c,d,h⟩ := hp
  obtain ⟨e,f,g⟩ := hq
  refine ⟨c*e,d+f,fun k => ?_⟩
  rw [pow_add,mul_mul_mul_comm c e]
  exact Nat.mul_le_mul (h k) (g k)

theorem pow (hp : polyBound P) (m : ℕ) :
    polyBound (fun k => (P k)^m) := by
  obtain ⟨c,d,h⟩ := hp
  refine ⟨c^m,d*m,fun k => ?_⟩
  rw [pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (h k) m

theorem succ (hp : polyBound P) : polyBound (fun k => P (k+1)) := by
  obtain ⟨c,d,h⟩ := hp
  refine ⟨c*2^d,d,fun k => (h (k+1)).trans ?_⟩
  rw [Nat.mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem eventually_le_two_pow (hp : polyBound P) :
    ∀ᶠ k : ℕ in atTop, P k ≤ 2^k := by
  obtain ⟨c,d,h⟩ := hp
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt d
    (by norm_num : (1:ℝ) < 2)).const_mul (↑(c*2^d : ℕ) : ℝ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const (by norm_num : (0:ℝ) < 1),eventually_ge_atTop 1]
    with k hk hk1
  have h' : c*2^d*k^d ≤ 2^k := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hk
    exact_mod_cast hk.le
  apply (h k).trans
  apply le_trans _ h'
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end polyBound

private theorem shell_clip (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (N M : ℕ) :
    ∑ n ∈ Icc 1 M, f n ≤ ∑ n ∈ Icc 1 N, f n + ∑ n ∈ Ioc N M, f n := by
  have hd : Disjoint (Icc 1 N) (Ioc N M) := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    exact Nat.not_lt_of_ge (mem_Icc.mp hi).2 (mem_Ioc.mp hi').1
  rw [← Finset.sum_union hd]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => hf n
  intro n hn
  obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
  by_cases h : n ≤ N
  · exact mem_union.mpr (.inl (mem_Icc.mpr ⟨hn₁,h⟩))
  · exact mem_union.mpr (.inr (mem_Ioc.mpr ⟨lt_of_not_ge h,hn₂⟩))

theorem dyadic_harmonic (t : ℕ) :
    ∑ i ∈ Icc (1:ℕ) (2^t), (i:ℝ)⁻¹ ≤ (t:ℝ)+1 := by
  induction t with
  | zero => simp
  | succ t ht =>
    let n : ℕ := 2^t
    have hn : 0 < n := by unfold n; positivity
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hstep : ∑ i ∈ Ioc n (n*2), (i:ℝ)⁻¹ ≤ 1 := by
      have h := Finset.sum_le_card_nsmul (Ioc n (n*2))
        (fun i : ℕ => (i:ℝ)⁻¹) (n:ℝ)⁻¹ (by
          intro i hi
          have hs : (n:ℝ) < (i:ℝ) := by exact_mod_cast (mem_Ioc.mp hi).1
          exact (inv_le_inv₀ (hn'.trans hs) hn').mpr hs.le)
      rw [Nat.card_Ioc, show n*2-n = n by omega, nsmul_eq_mul, mul_inv_cancel₀ hn'.ne'] at h
      exact h
    rw [pow_succ, Nat.cast_succ]
    exact (shell_clip (fun i => (i:ℝ)⁻¹) (fun _ => by positivity) n (n*2)).trans
      (add_le_add ht hstep)

theorem shell_harmonic (P : ℕ → ℕ) (hp : polyBound P) :
    ∀ᶠ k : ℕ in atTop, 1 + ∑ i ∈ Icc (1:ℕ) (2*2^(P (k+1))), (i:ℝ)⁻¹ ≤ (2:ℝ)^k := by
  filter_upwards [(hp.succ.add (polyBound.const 3)).eventually_le_two_pow] with k hk
  have hu : (P (k+1):ℝ) + 3 ≤ (2:ℝ)^k := by exact_mod_cast hk
  rw [mul_comm (2:ℕ), ← pow_succ]
  have h := dyadic_harmonic (P (k+1)+1)
  rw [Nat.cast_succ] at h
  linarith only [h, hu]

/-- Exponential bounds on the mass admitted during each transition yield
summability. No estimate is required on the finitely many initial shells. -/
theorem shell_summable (P : ℕ → ℕ) (hl : ∀ k, k ≤ P k)
    (h : ∀ᶠ k : ℕ in atTop,
      ∑ n ∈ (Icc (1:ℕ) (2^(P (k+1)))).filter (fun n => endpoint n ∧ 2^(P k) < n),
        (n:ℝ)⁻¹ ≤ 10 / (2:ℝ)^k) :
    Summable (fun a : ℕ => if endpoint a then (a:ℝ)⁻¹ else 0) := by
  let f := fun a : ℕ => if endpoint a then (a:ℝ)⁻¹ else 0
  let W := fun k : ℕ => (2:ℕ)^(P k)
  let S := fun k : ℕ => ∑ n ∈ Icc 1 (W k), f n
  let G := fun k : ℕ => (10:ℝ)*(1/2)^k
  have hf : ∀ n, 0 ≤ f n := by
    intro n
    unfold f
    split <;> positivity
  have hg : ∀ n, 0 ≤ G n := by
    intro n
    unfold G
    positivity
  have hgs : Summable G := summable_geometric_two.mul_left 10
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  have step : ∀ k ≥ K, S (k+1) ≤ S k + G k := by
    intro k hk
    refine (shell_clip f hf (W k) (W (k+1))).trans (add_le_add le_rfl ?_)
    have he : (Ioc (W k) (W (k+1))).filter endpoint =
        (Icc 1 (W (k+1))).filter (fun n => endpoint n ∧ W k < n) := by
      ext n
      simp only [mem_filter,mem_Ioc,mem_Icc]
      constructor
      · rintro ⟨⟨hn,hn'⟩,ha⟩
        exact ⟨⟨(Nat.zero_le _).trans_lt hn,hn'⟩,ha,hn⟩
      · rintro ⟨⟨_,hn'⟩,ha,hn⟩
        exact ⟨⟨hn,hn'⟩,ha⟩
    unfold f G
    rw [← Finset.sum_filter, he,one_div_pow,← mul_div_assoc,mul_one]
    exact hK k hk
  have bound : ∀ k ≥ K, S k ≤ S K + ∑ j ∈ range k, G j := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (sum_nonneg fun i _ => hg i)
    | succ j hj ih =>
      rw [Finset.sum_range_succ, ← add_assoc]
      exact (step j hj).trans (add_le_add_right ih _)
  apply summable_of_sum_range_le (f:=f) (c := S K + ∑' k, G k) hf
  intro n
  let k := K+n
  have hn : n ≤ W k :=
    ((Nat.le_add_left n K).trans (hl k)).trans Nat.lt_two_pow_self.le
  have hu := (bound k (Nat.le_add_right K n)).trans
    (add_le_add le_rfl (hgs.sum_le_tsum (range k) (fun i _ => hg i)))
  have hsub : range n ⊆ insert 0 (Icc 1 (W k)) := by
    intro i hi
    have hi' := mem_range.mp hi
    by_cases hz : i = 0
    · simp [hz]
    · exact mem_insert.mpr (.inr (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hz,hi'.le.trans hn⟩))
  have hzero : f 0 = 0 := by simp [f]
  have hb := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hf i)
  rw [Finset.sum_insert (by simp),hzero,zero_add] at hb
  exact hb.trans hu

end Sigma4

#print axioms Sigma4.shell_summable
#print axioms Sigma4.shell_harmonic
