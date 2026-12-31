import S4Lean.Final
import S4Lean.Progression

namespace Sigma4
open Filter Topology

theorem global_uniqueness_bound :
    ∃ D : ℕ, 0 < D ∧ ∀ N, uniqueCount N + N / D ≤ N := by
  obtain ⟨_, _, ha, hb, hne, he⟩ := exists_collision
  exact count_of_collision ha hb hne he

theorem global_uniqueness_not_density_one :
    ¬ Tendsto (fun N : ℕ => (uniqueCount N : ℝ) / N) atTop (𝓝 1) := by
  obtain ⟨_, hd, hc⟩ := global_uniqueness_bound
  exact density_ne_one_of_bound hd hc

#print axioms count_of_collision
#print axioms density_ne_one_of_bound
#print axioms global_uniqueness_not_density_one
#check global_uniqueness_bound
#check global_uniqueness_not_density_one
end Sigma4
