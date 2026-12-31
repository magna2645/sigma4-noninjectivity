import S4Lean.GlobalDensity
import Lean.Util.CollectAxioms

/-! Check the statement independently of the auxiliary notation and
fail if a proof uses an axiom outside the standard three. -/
open Filter Finset Topology
open scoped Classical

example : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
    Tendsto (fun N : ℕ =>
      (((Icc 1 N).filter fun n => ∀ m : ℕ, 0 < m →
        (∑ e ∈ m.divisors, e^4) = (∑ e ∈ n.divisors, e^4) → m = n).card : ℝ) / N)
      atTop (𝓝 d) :=
  Sigma4.sigma4_density_explicit

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Sigma4.summable_endpoints,
                ``Sigma4.global_uniqueness_positive_density,
                ``Sigma4.sigma4_density_explicit] do
    let used ← Lean.collectAxioms name
    for ax in used do
      unless allowed.contains ax do
        throwError "unexpected axiom {ax} in {name}"
    logInfo m!"{name}: {used}"
