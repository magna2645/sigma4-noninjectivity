import S4Lean.Shells
import S4Lean.Plan

/-!
# Growing finite parameters

At scale k use R = 2^k and T = R^10.  All larger parameters are powers
of two whose exponents grow at most polynomially in k. Consequently the
harmonic factor through the next cutoff is eventually at most R.
-/

namespace Sigma4
open Filter
namespace Parameters

private theorem moment_bound (b : Plan) {H : ℝ} (hH : 0 ≤ H) (ha : H ≤ b.A)
    (hv : b.V ≤ b.A) (hg : b.A^(10*(b.K+1)) ≤ b.G) :
    b.moment H ≤ 1 / (b.A:ℝ) := by
  have h32 : 32 ≤ (b.A:ℝ) := by exact_mod_cast b.small.trans b.large
  have hA : 1 ≤ (b.A:ℝ) := by linarith
  have ha' : 0 < (b.A:ℝ) := by linarith
  have hG : 0 < (b.G:ℝ) := by exact_mod_cast b.hA.trans_le b.AG
  have hV : (b.V:ℝ) ≤ b.A := by exact_mod_cast hv
  have hbase : 1 + 16*H*(b.V:ℝ)^3 ≤ (b.A:ℝ)^5 := by
    calc
      _ ≤ (b.A:ℝ)^4 + 16*(b.A:ℝ)*(b.A:ℝ)^3 := by
        exact add_le_add (one_le_pow₀ hA) (by gcongr)
      _ = (17:ℝ)*(b.A:ℝ)^4 := by ring
      _ ≤ (b.A:ℝ)*(b.A:ℝ)^4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  rw [Plan.moment,div_le_div_iff₀ hG ha',one_mul]
  calc
    _ ≤ (b.A:ℝ)^2*((b.A:ℝ)^5)^b.K * b.A := by gcongr
    _ = (b.A:ℝ)^(2+5*b.K+1) := by rw [pow_add,pow_add,pow_mul,pow_one]
    _ ≤ (b.A:ℝ)^(10*(b.K+1)) := pow_le_pow_right₀ hA (by omega)
    _ ≤ _ := by exact_mod_cast hg

private theorem transfer_bound {B A H M R : ℝ} (hb : 0 ≤ B) (ha : 0 < A)
    (hH : 0 ≤ H) (hR : 1 ≤ R) (hle : H ≤ R)
    (hm : M ≤ 1/A) (hbudget : B*R^3 ≤ A) :
    B * (2*H^2/A + M) ≤ 3/R := by
  have hr : 0 < R := by linarith
  have h2 : 2*H^2 + 1 ≤ 3*R^2 := by
    have h := one_le_pow₀ (n:=2) hR
    have h' : H^2 ≤ R^2 := by gcongr
    linarith
  calc
    _ ≤ B * (2*H^2/A + 1/A) := mul_le_mul_of_nonneg_left (add_le_add_left hm _) hb
    _ = B * ((2*H^2+1)/A) := by rw [add_div]
    _ ≤ B * ((3*R^2)/A) := by gcongr
    _ ≤ _ := by
      rw [← mul_div_assoc,div_le_div_iff₀ ha hr]
      calc
        _ = 3*(B*R^3) := by ring
        _ ≤ _ := by gcongr

private theorem cost_bound (b : Plan) {H R : ℝ}
    (hR : 32 ≤ R) (hH : 0 ≤ H) (hle : H ≤ R) (ht : R^10 ≤ b.T)
    (hv : b.V ≤ b.A) (hg : b.A^(10*(b.K+1)) ≤ b.G)
    (hbudget : 2 * ((b.T:ℝ)^3 * ((b.V:ℝ)+1)^b.J) * R^3 ≤ b.A) :
    b.cost H ≤ 10/R := by
  have hr : 0 < R := by linarith
  have hr' : 1 ≤ R := by linarith
  have rt : R ≤ b.T := (le_self_pow₀ hr' (by decide : 10 ≠ 0)).trans ht
  have tp : 0 < (b.T:ℝ) := hr.trans_le rt
  have ra := rt.trans (Nat.cast_le.mpr b.large)
  have ap := hr.trans_le ra
  have rc := ra.trans (Nat.cast_le.mpr (b.AG.trans b.gle))
  have cp := hr.trans_le rc
  have h1 : 2*H^2/b.T ≤ 2/R := by
    rw [div_le_div_iff₀ tp hr,mul_assoc]
    have : H^2*R ≤ b.T := calc
      _ ≤ R^2*R := by gcongr
      _ = R^3 := by ring
      _ ≤ R^10 := pow_le_pow_right₀ hr' (by decide)
      _ ≤ _ := ht
    gcongr
  have h2 : 16*H^6/b.T ≤ 1/R := by
    rw [div_le_div_iff₀ tp hr,one_mul]
    calc
      _ ≤ R * R^6 * R := by gcongr; linarith
      _ = R^8 := by ring
      _ ≤ R^10 := pow_le_pow_right₀ hr' (by decide)
      _ ≤ _ := ht
  have hm := moment_bound b hH (hle.trans ra) hv hg
  have h3 : b.moment H ≤ 1/R := hm.trans (one_div_le_one_div_of_le hr ra)
  have h4 : 2*H/(b.C:ℝ)^8 ≤ 2/R := by
    rw [div_le_div_iff₀ (by positivity) hr,mul_assoc]
    have : H*R ≤ (b.C:ℝ)^8 := calc
      _ ≤ R*R := by gcongr
      _ = R^2 := by ring
      _ ≤ R^8 := pow_le_pow_right₀ hr' (by decide)
      _ ≤ _ := by gcongr
    gcongr
  have h5 := transfer_bound (by positivity) ap hH hr' hle hm hbudget
  unfold Plan.cost
  have h6 : 0 ≤ 1/R := by positivity
  simp only [div_eq_mul_inv] at h1 h2 h3 h4 h5 h6 ⊢
  linarith only [h1,h2,h3,h4,h5,h6]

/-- All cutoffs are powers of two with polynomial exponents. -/
private def J (k : ℕ) := 10*k
private def v (k : ℕ) := J k * (13+6*J k)
private def K (k : ℕ) := 3*J k + 2*v k*J k + 10*k
private def P (k : ℕ) :=
  K k * (10*(K k+1)) * (3*K k+20) * 10 * (K k+1)

private theorem polyP : polyBound P := by
  have hJ : polyBound J := (polyBound.const 10).mul polyBound.id
  have hv : polyBound v := hJ.mul ((polyBound.const 13).add ((polyBound.const 6).mul hJ))
  have hK : polyBound K := (((polyBound.const 3).mul hJ).add
    (((polyBound.const 2).mul hv).mul hJ)).add hJ
  have hK' := hK.add (polyBound.const 1)
  have h1 := hK.mul ((polyBound.const 10).mul hK')
  have h2 := h1.mul (((polyBound.const 3).mul hK).add (polyBound.const 20))
  exact (h2.mul (polyBound.const 10)).mul hK'

private theorem leP (k : ℕ) : k ≤ P k := by
  have hK : k ≤ K k := by unfold K; omega
  exact hK.trans (((((Nat.le_mul_of_pos_right (K k)
    (show 0 < 10*(K k+1) by omega))).trans
    (Nat.le_mul_of_pos_right _ (show 0 < 3*K k+20 by omega))).trans
    (Nat.le_mul_of_pos_right _ (by decide : 0 < 10))).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

private def choose (k : ℕ) (hk : 5 ≤ k) : Plan where
  T := 2^J k
  J := J k
  V := 2^v k
  A := 2^K k
  K := K k
  G := (2^K k)^(10*(K k+1))
  C := ((2^K k)^(10*(K k+1)))^(3*K k+20)
  small := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 5 ≤ J k by unfold J; omega)
  TJ := le_rfl
  large := Nat.pow_le_pow_right (by decide) (by unfold K; omega)
  AK := le_rfl
  JK := by unfold K; omega
  AG := Nat.le_self_pow (by omega) _
  VC := by rw [← pow_mul]; exact le_rfl
  GC := le_rfl

private theorem budget (k : ℕ) (hk : 5 ≤ k) :
    2 * (((2:ℕ)^J k)^3 * (2^v k+1)^J k) * (2^k)^3 ≤ 2^K k := by
  have hv : 0 < v k := by unfold v J; positivity
  have hl : 2^v k + 1 ≤ (2:ℕ)^(2*v k) := by
    have hv' := Nat.pow_pos (n:=v k) (by decide : 0 < 2)
    have hu : (2:ℕ)^(v k+1) ≤ 2^(2*v k) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hu
    omega
  calc
    _ ≤ 2 * (((2:ℕ)^J k)^3 * (2^(2*v k))^J k) * (2^k)^3 := by gcongr
    _ = 2^(1+(J k*3+(2*v k)*J k)+k*3) := by
      rw [pow_add,pow_add,pow_add,pow_one]; simp only [← pow_mul]
    _ ≤ 2^K k := Nat.pow_le_pow_right (by decide) (by unfold K; omega)

private theorem v_le_K (k : ℕ) (hk : 5 ≤ k) : v k ≤ K k := by
  have hj : 0 < J k := by unfold J; omega
  have h := Nat.le_mul_of_pos_right (2*v k) hj
  unfold K
  omega

private theorem choose_cutoff (k : ℕ) (hk : 5 ≤ k) :
    (choose k hk).cutoff = 2^P k := by
  unfold Plan.cutoff choose P
  simp only [← pow_mul]

private theorem choose_cost (k : ℕ) (hk : 5 ≤ k) {H : ℝ} (hH : 0 ≤ H)
    (hh : H ≤ (2:ℝ)^k) : (choose k hk).cost H ≤ 10/(2:ℝ)^k := by
  have hR : (32:ℝ) ≤ 2^k := by
    have h : (2:ℕ)^5 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    exact_mod_cast (show (32:ℕ) ≤ 2^k from h)
  refine cost_bound _ hR hH hh ?_ ?_ ?_ ?_
  · change ((2:ℝ)^k)^10 ≤ ↑((2:ℕ)^(10*k))
    rw [← pow_mul,Nat.mul_comm k 10]
    exact_mod_cast le_rfl
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) (v_le_K k hk)
  · exact le_rfl
  · have h := budget k hk
    push_cast at *
    change 2 * ((↑((2:ℕ)^J k) : ℝ)^3 * ((↑((2:ℕ)^v k) : ℝ)+1)^J k) * ((2:ℝ)^k)^3 ≤
      (↑((2:ℕ)^K k) : ℝ)
    exact_mod_cast h

end Parameters

open Parameters in
theorem plan_exists :
    ∃ P : ℕ → ℕ, (∀ k, k ≤ P k) ∧ ∀ᶠ k : ℕ in atTop, ∃ b : Plan,
      b.cutoff = 2^(P k) ∧ b.cost (harm (2 * 2^(P (k+1)))) ≤ 10/(2:ℝ)^k := by
  refine ⟨P,leP,?_⟩
  filter_upwards [eventually_ge_atTop 5,shell_harmonic P polyP] with k hk hh
  exact ⟨choose k hk,choose_cutoff k hk,choose_cost k hk (zero_le_one.trans (harm_ge _)) hh⟩

end Sigma4
#print axioms Sigma4.plan_exists
