import S4Lean.EndpointBound
import S4Lean.Parameters
import S4Lean.Natural

/-!
# Existence and positivity of the density of globally unique inputs

No collision witness, data files, or asymptotic conjectures are assumed.
The optional strict upper bound using the separate collision proof is in
'StrictDensity'.
-/
namespace Sigma4
open Finset Filter Topology
open scoped Classical

theorem summable_endpoints :
    Summable (fun a : ℕ => if endpoint a then (a:ℝ)⁻¹ else 0) := by
  obtain ⟨P,hl,hP⟩ := plan_exists
  refine shell_summable P hl ?_
  filter_upwards [hP] with k hk
  obtain ⟨b,hb,hcost⟩ := hk
  have h := (b.block_mass (2^(P (k+1)))).trans hcost
  rw [hb, mass, filter_congr_decidable _ (fun n => endpoint n ∧ 2^(P k) < n) _] at h
  exact h

/-- The count is truncated at N, but the other input ranges over all
positive integers. The statement has no hypotheses. -/
theorem global_uniqueness_positive_density :
    ∃ d : ℝ, 0 < d ∧ Tendsto (fun N : ℕ => (uniqueCount N : ℝ) / N) atTop (𝓝 d) :=
  positive_density_of_summable summable_endpoints

theorem density_le_one {d : ℝ}
    (hd : Tendsto (fun N : ℕ => (uniqueCount N : ℝ) / N) atTop (𝓝 d)) :
    d ≤ 1 := by
  apply le_of_tendsto hd
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  rw [div_le_iff₀ (by exact_mod_cast hN : 0 < (N:ℝ)),one_mul]
  exact Nat.cast_le.mpr (NatDensity.cnt_le uniqueAt N)

/-- A version with the counted set and the divisor sums written out. -/
theorem sigma4_density_explicit :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ Tendsto (fun N : ℕ =>
      (((Icc 1 N).filter (fun n => ∀ m : ℕ, 0 < m →
        (∑ e ∈ m.divisors, e^4) = (∑ e ∈ n.divisors, e^4) → m = n)).card : ℝ) / N)
      atTop (𝓝 d) := by
  obtain ⟨d,hpos,hlim⟩ := global_uniqueness_positive_density
  refine ⟨d,hpos,density_le_one hlim,hlim.congr ?_⟩
  intro N
  unfold uniqueCount
  congr 3
  ext n
  simp only [mem_filter,mem_Icc,uniqueAt,sigma4]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.1,h.2⟩⟩

#print axioms summable_endpoints
#print axioms global_uniqueness_positive_density
#print axioms sigma4_density_explicit
#check sigma4_density_explicit
end Sigma4
