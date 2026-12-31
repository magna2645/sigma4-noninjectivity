import S4Lean.GlobalDensity
import S4Lean.Density

/-!
# Combining existence and positivity with the separate noninjectivity certificate

Only this corollary needs the native computation of the finite certificate.
-/

namespace Sigma4
open Filter Topology

theorem global_uniqueness_density_between :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧
      Tendsto (fun N : ℕ => (uniqueCount N : ℝ) / N) atTop (𝓝 d) := by
  obtain ⟨d,hpos,hlim⟩ := global_uniqueness_positive_density
  refine ⟨d,hpos,lt_of_le_of_ne (density_le_one hlim) ?_,hlim⟩
  rintro rfl
  exact global_uniqueness_not_density_one hlim

#print axioms global_uniqueness_positive_density
#print axioms global_uniqueness_density_between
#check global_uniqueness_density_between
end Sigma4
