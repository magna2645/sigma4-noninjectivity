import S4Lean.NatPeriodic

/-!
# Density and positivity from a summable set of primitive endpoints

Two finite truncations suffice. The first has reciprocal mass beyond it
less than 1/2. Among integers coprime to its factorial, each surviving
dilate has relative frequency at most 1/a. The second truncation has
error smaller than a quarter of the density of that coprime set.
This avoids any quantitative lower bound on a sieve product.
-/

namespace Sigma4
open Filter Topology Finset
open scoped Classical
noncomputable section
namespace NatDensity

def good (Y n : ℕ) : Prop :=
  ¬ ∃ a b k : ℕ, a ≤ Y ∧ Primitive a b ∧ n = a*k ∧ k.Coprime (a*b)

theorem good_periodic (Y : ℕ) :
    ∃ B : ℕ, 0 < B ∧ ∀ n, good Y (n+B) ↔ good Y n := by
  let B := (Y*(Y*(2*Y))).factorial
  have hd : ∀ a b, a ≤ Y → Primitive a b → a*(a*b) ∣ B := by
    intro a b ha hp
    have hab := Nat.mul_pos hp.left_pos hp.right_pos
    exact Nat.dvd_factorial (Nat.mul_pos hp.left_pos hab)
      (Nat.mul_le_mul ha (Nat.mul_le_mul ha
        (hp.bound.le.trans (Nat.mul_le_mul_left 2 ha))))
  refine ⟨B,Nat.factorial_pos _,fun n => not_congr ?_⟩
  constructor
  · rintro ⟨a,b,k,ha,hp,hk,hc⟩
    obtain ⟨j,hj⟩ := hd a b ha hp
    let t := (a*b)*j
    have hB : B = a*t := hj.trans (Nat.mul_assoc _ _ _)
    have ht : t ≤ k := by
      apply Nat.le_of_mul_le_mul_left _ hp.left_pos
      rw [← hB, ← hk]
      exact Nat.le_add_left _ _
    have hn : n = a*(k-t) := by
      rw [Nat.mul_sub, ← hk, ← hB, Nat.add_sub_cancel]
    have hcop : (k-t).Coprime (a*b) := by
      apply (Nat.coprime_add_mul_left_left (k-t) (a*b) j).mp
      change (k-t+t).Coprime (a*b)
      rwa [Nat.sub_add_cancel ht]
    exact ⟨a,b,k-t,ha,hp,hn,hcop⟩
  · rintro ⟨a,b,k,ha,hp,hk,hc⟩
    obtain ⟨j,hj⟩ := hd a b ha hp
    refine ⟨a,b,k+(a*b)*j,ha,hp,?_,(Nat.coprime_add_mul_left_left _ _ _).mpr hc⟩
    rw [hk,hj,Nat.mul_assoc a (a*b),Nat.mul_add]

theorem unique_le_good (Y N : ℕ) :
    freq uniqueAt N ≤ freq (good Y) N := by
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (cnt_mono ?_)) (Nat.cast_nonneg _)
  intro n _ hu
  rintro ⟨a,b,k,_,hp,rfl,hc⟩
  exact hp.not_unique hc hu

def tailSet (Y N : ℕ) : Finset ℕ := (Icc (Y+1) N).filter endpoint

def mass (Y N : ℕ) : ℝ := ∑ a ∈ tailSet Y N, (a:ℝ)⁻¹

variable (h : Summable (fun a : ℕ => if endpoint a then (a:ℝ)⁻¹ else 0))

include h in
theorem small_mass {ε : ℝ} (hε : 0 < ε) :
    ∃ Y, ∀ N, mass Y N < ε := by
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp h ε hε
  refine ⟨s.sup id,fun N => ?_⟩
  have hd : Disjoint (Icc (s.sup id + 1) N) s := by
    apply Finset.disjoint_left.mpr
    intro a ha has
    have hc : a ≤ s.sup id := Finset.le_sup (f:=id) has
    exact Nat.not_lt_of_le hc (mem_Icc.mp ha).1
  have hh := hs _ hd
  rw [Real.norm_eq_abs] at hh
  rw [mass,tailSet, Finset.sum_filter]
  exact (le_abs_self _).trans_lt hh

theorem div_bound {N a : ℕ} (ha : 0 < a) :
    (↑(N / a) : ℝ) ≤ N * (a : ℝ)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by exact_mod_cast ha : (0:ℝ) < a)]
  exact_mod_cast Nat.div_mul_le_self N a

theorem good_le_unique (Y N : ℕ) (hN : 0 < N) :
    freq (good Y) N ≤ freq uniqueAt N + mass Y N := by
  have cover : cnt (good Y) N ≤ cnt uniqueAt N +
      ∑ a ∈ tailSet Y N, cnt (fun _ => True) (N / a) := by
    apply cnt_cover
    intro n hn hnN hg hu
    obtain ⟨a,b,k,hp,hk,hc⟩ := (not_unique_iff hn).mp hu
    have hY : Y < a := lt_of_not_ge fun ha => hg ⟨a,b,k,ha,hp,hk,hc⟩
    have haN : a ≤ N := (Nat.le_of_dvd hn ⟨k,hk⟩).trans hnN
    exact ⟨a,k,mem_filter.mpr ⟨mem_Icc.mpr ⟨hY,haN⟩,⟨b,hp⟩⟩,hp.left_pos,hk,trivial⟩
  have hsum : (↑(∑ a ∈ tailSet Y N, cnt (fun _ => True) (N / a)) : ℝ) ≤
      N * mass Y N := by
    rw [Nat.cast_sum,mass,Finset.mul_sum]
    exact sum_le_sum fun a ha => (Nat.cast_le.mpr (cnt_le _ _)).trans
      (div_bound (mem_filter.mp ha).2.pos)
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  rw [freq,freq,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne',mul_comm (mass _ _)]
  exact (Nat.cast_le.mpr cover).trans (by rw [Nat.cast_add]; exact add_le_add_left hsum _)

include h in
theorem density_exists : ∃ d : ℝ, Tendsto (freq uniqueAt) atTop (𝓝 d) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨Y,hY⟩ := small_mass h (by positivity : 0 < ε / 4)
  obtain ⟨B,hB,hp⟩ := good_periodic Y
  obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp (freq_periodic hp hB) (ε/4) (by positivity)
  have bound : ∀ n ≥ K+1, |freq uniqueAt n - freq (good Y) B| < ε/2 := by
    intro n hn
    have hn' : 0 < n := by omega
    have h1 := hK n (by omega)
    rw [Real.dist_eq,abs_lt] at h1
    have h2 := good_le_unique Y n hn'
    have h3 := unique_le_good Y n
    exact abs_lt.mpr ⟨by linarith [hY n], by linarith⟩
  refine ⟨K+1,fun m hm n hn => ?_⟩
  have h1 := abs_lt.mp (bound m hm)
  have h2 := abs_lt.mp (bound n hn)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

/-- If n is coprime to Y!, a forbidden endpoint a dividing n has a > Y.
The quotient n/a is again coprime to Y!. For the finite list up to Z,
take N divisible by Z! Y! to count those quotients in complete periods. -/
theorem finite_lower (Y Z N : ℕ) (hN : 0 < N) (hm : Z.factorial * Y.factorial ∣ N) :
    let R := fun n : ℕ => n.Coprime Y.factorial
    let c := freq R Y.factorial
    c ≤ freq (good Z) N + c * mass Y Z := by
  intro R c
  have hB : 0 < Y.factorial := Nat.factorial_pos _
  have hp : ∀ n, R (n+Y.factorial) ↔ R n := fun _ => Nat.coprime_add_self_left
  have hc : 0 ≤ c := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have cover : cnt R N ≤ cnt (good Z) N + ∑ a ∈ tailSet Y Z, cnt R (N / a) := by
    apply cnt_cover
    intro n _ _ hr hg
    obtain ⟨a,b,k,ha,hp',hk,_⟩ := not_not.mp hg
    have hY : Y < a := by
      by_contra! hs
      have h1 := (Nat.Coprime.of_dvd_left (show a ∣ n from ⟨k,hk⟩) hr).eq_one_of_dvd
        (Nat.dvd_factorial hp'.left_pos hs)
      exact not_endpoint_one (h1 ▸ (show endpoint a from ⟨b,hp'⟩))
    have hkn : k ∣ n := hk.symm ▸ Nat.dvd_mul_left k a
    exact ⟨a,k,mem_filter.mpr ⟨mem_Icc.mpr ⟨hY,ha⟩,⟨b,hp'⟩⟩,
      hp'.left_pos,hk,Nat.Coprime.of_dvd_left hkn hr⟩
  have hsum : (↑(∑ a ∈ tailSet Y Z, cnt R (N / a)) : ℝ) ≤ c * N * mass Y Z := by
    rw [Nat.cast_sum,mass,Finset.mul_sum]
    refine sum_le_sum fun a ha => ?_
    have hpos := (mem_filter.mp ha).2.pos
    have hd : a ∣ Z.factorial :=
      Nat.dvd_factorial hpos (mem_Icc.mp (mem_filter.mp ha).1).2
    have hab : a * Y.factorial ∣ N := dvd_trans (Nat.mul_dvd_mul hd dvd_rfl) hm
    have han : a ∣ N := dvd_trans (Nat.dvd_mul_right _ _) hab
    have hbn : Y.factorial ∣ N / a := (Nat.dvd_div_iff_mul_dvd han).mpr hab
    rw [cnt_exact hp hB hbn, mul_assoc]
    exact mul_le_mul_of_nonneg_left (div_bound hpos) hc
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hcb : (cnt R N : ℝ) = c * N :=
    cnt_exact hp hB (dvd_trans (Nat.dvd_mul_left _ _) hm)
  rw [← mul_le_mul_iff_left₀ hn, add_mul, freq, div_mul_cancel₀ _ hn.ne',
    mul_right_comm c, ← hcb]
  exact (Nat.cast_le.mpr cover).trans
    (by rw [Nat.cast_add, hcb]; exact add_le_add_left hsum _)

private theorem cnt_pos {P : ℕ → Prop} {B : ℕ} (hB : 0 < B) (hp : P 1) : 0 < cnt P B :=
  Finset.card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hB⟩,hp⟩⟩

include h in
theorem density_pos {d : ℝ} (hd : Tendsto (freq uniqueAt) atTop (𝓝 d)) : 0 < d := by
  obtain ⟨Y,hY⟩ := small_mass h (by norm_num : (0:ℝ) < 1/2)
  let R := fun n : ℕ => n.Coprime Y.factorial
  let c := freq R Y.factorial
  have hc : 0 < c := by
    have hB : 0 < Y.factorial := Nat.factorial_pos _
    have hm : 0 < cnt R Y.factorial :=
      cnt_pos hB (Nat.coprime_one_left _)
    exact div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hB)
  obtain ⟨Z,hZ⟩ := small_mass h (by positivity : 0 < c/4)
  by_contra! hd'
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (hd.eventually_lt_const (hd'.trans_lt (by positivity : 0 < c/4)))
  let D := Z.factorial * Y.factorial
  let N := D * (K+1)
  have hD : 0 < D := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hN : 0 < N := Nat.mul_pos hD (Nat.succ_pos _)
  have hle : K ≤ N := (Nat.le_succ K).trans (Nat.le_mul_of_pos_left _ hD)
  have hb : c ≤ freq (good Z) N + c * mass Y Z := finite_lower Y Z N hN (dvd_mul_right _ _)
  have hu := good_le_unique Z N hN
  have hm := mul_lt_mul_of_pos_left (hY Z) hc
  linarith only [hK N hle,hZ N,hb,hu,hm]

end NatDensity

/-- Natural density for inputs with a singleton fiber among all positive
integers, under the summability criterion on primitive endpoints. -/
theorem positive_density_of_summable
    (h : Summable (fun a : ℕ => if endpoint a then (a:ℝ)⁻¹ else 0)) :
    ∃ d : ℝ, 0 < d ∧ Tendsto (fun N : ℕ => (uniqueCount N : ℝ) / N) atTop (𝓝 d) := by
  obtain ⟨d,hd⟩ := NatDensity.density_exists h
  exact ⟨d,NatDensity.density_pos h hd,hd⟩

end
end Sigma4
#print axioms Sigma4.positive_density_of_summable
