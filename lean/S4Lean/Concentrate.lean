import S4Lean.Interactions

/-!
# A large common divisor forced by reciprocal interaction bounds

For a prime p occurring once on the first side, write D(q) for the
gcd of p⁴+1 and q⁴+1. If no D(q) exceeds G q, the product of all D(q)
cannot cover p⁴+1 even after multiplying by the core contribution.
For the q that does occur, the remaining interactions have product at
most G² and hence only small cofactors remain on each side.
-/

namespace Sigma4
open Finset

private theorem gcd_prod_dvd (y : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) :
    Nat.gcd y (∏ i ∈ S, f i) ∣ ∏ i ∈ S, Nat.gcd y (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [prod_insert hx,prod_insert hx]
    exact (Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans (Nat.mul_dvd_mul dvd_rfl ih)

private theorem gcd_cover {y m : ℕ} (hm : 0 < m) (hy : y ∣ sigma4 m) :
    y ≤ sigma4 (corePart m) * ∏ q ∈ singles m, Nat.gcd y (q^4+1) := by
  apply Nat.le_of_dvd
  · exact Nat.mul_pos (sigma4_pos (corePart_pos hm))
      (prod_pos fun q _ => Nat.gcd_pos_of_pos_right y (Nat.succ_pos _))
  · rw [sigma_peel m hm] at hy
    exact (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr hy).trans
      (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (gcd_prod_dvd y (singles m) (fun q => q^4+1)))

private theorem atom_le_interaction (y : ℕ) {q m : ℕ} (hq : q ∈ singles m) :
    min q (Nat.gcd y (q^4+1)) ≤ interaction y m := by
  apply Nat.le_of_dvd
  · exact prod_pos (fun r hr => lt_min (single_prime hr).pos
      (Nat.gcd_pos_of_pos_right y (Nat.succ_pos _)))
  · exact dvd_prod_of_mem (fun r => min r (Nat.gcd y (r^4+1))) hq

private theorem concentrated {p G K m : ℕ} (hG : 2 ≤ G) (hp : G^(K+14) < p)
    (hm : 0 < m) (hy : p^4+1 ∣ sigma4 m) (hs : sigma4 (corePart m) ≤ G^13)
    (hk : (singles m).card ≤ K)
    (h1 : interaction (p^4+1) m ≤ p*G) :
    ∃ q ∈ singles m, q*G < Nat.gcd (p^4+1) (q^4+1) := by
  by_contra! h
  have hc' : 0 < G := by omega
  have hp' : 0 < p := by omega
  have ht : (∏ q ∈ singles m, Nat.gcd (p^4+1) (q^4+1)) ≤ G^K*(p*G) := by
    calc
      _ ≤ ∏ q ∈ singles m, G * min q (Nat.gcd (p^4+1) (q^4+1)) := by
        refine prod_le_prod (fun _ _ => Nat.zero_le _) fun q hq => ?_
        rcases le_total q (Nat.gcd (p^4+1) (q^4+1)) with hq'|hq'
        · rw [min_eq_left hq',mul_comm]
          exact h q hq
        · rw [min_eq_right hq']
          exact Nat.le_mul_of_pos_left _ hc'
      _ = G^(singles m).card * interaction (p^4+1) m := by
        rw [prod_mul_distrib,prod_const]; rfl
      _ ≤ G^K*(p*G) := Nat.mul_le_mul (Nat.pow_le_pow_right hc' hk) h1
  have hu : p^4+1 ≤ p^4 := by
    calc
      _ ≤ _ := gcd_cover hm hy
      _ ≤ G^13 * (G^K*(p*G)) := Nat.mul_le_mul hs ht
      _ = G^(K+14)*p := by rw [pow_add]; ring
      _ ≤ p*p := Nat.mul_le_mul_right _ hp.le
      _ ≤ p^4 := by rw [← sq]; exact Nat.pow_le_pow_right hp' (by decide)
  omega

private theorem residual {p q G K m : ℕ} (hG : 2 ≤ G) (hbig : G^3 < p)
    (hk : (singles m).card ≤ K)
    (hf : interaction (p^4+1) m ≤ p*G)
    (hb : ∀ r ∈ singles m, min p (Nat.gcd (p^4+1) (r^4+1)) ≤ r*G)
    (hq : q ∈ singles m) (hg : q*G < Nat.gcd (p^4+1) (q^4+1)) :
    (∏ r ∈ (singles m).erase q, Nat.gcd (p^4+1) (r^4+1)) ≤ G^(3*K) := by
  let S := (singles m).erase q
  let d (r : ℕ) := Nat.gcd (p^4+1) (r^4+1)
  let f (r : ℕ) := min r (d r)
  have hG0 : 0 < G := by omega
  have hqe : f q = q := min_eq_left ((Nat.le_mul_of_pos_right q hG0).trans hg.le)
  have hpq : p ≤ q*G := by
    have hi := hb q hq
    omega
  have hs : (∏ r ∈ S, f r) ≤ G^2 := by
    apply Nat.le_of_mul_le_mul_left _ (single_prime hq).pos
    calc
      _ = interaction (p^4+1) m := by
        have hh := mul_prod_erase (singles m) f hq
        rw [hqe] at hh
        exact hh
      _ ≤ p*G := hf
      _ ≤ q*G*G := Nat.mul_le_mul_right _ hpq
      _ = _ := by ring
  have hsmall : ∀ r ∈ S, d r ≤ G^3 := by
    intro r hr
    have hr' := (mem_erase.mp hr).2
    have h1 : min r (d r) ≤ G^2 :=
      (Nat.le_of_dvd (prod_pos fun i hi =>
        lt_min (single_prime (mem_erase.mp hi).2).pos (Nat.gcd_pos_of_pos_right _ (Nat.succ_pos _)))
        (dvd_prod_of_mem f hr)).trans hs
    have h2 : min p (d r) ≤ r*G := hb r hr'
    have h3 : G^2 ≤ G^3 := Nat.pow_le_pow_right hG0 (by decide)
    by_contra! hd
    have hr2 : r ≤ G^2 := by omega
    have h4 := Nat.mul_le_mul_right G hr2
    rw [← pow_succ] at h4
    exact (lt_min hbig hd).not_ge (h2.trans h4)
  calc
    _ ≤ ∏ _ ∈ S, G^3 := prod_le_prod (fun _ _ => Nat.zero_le _) hsmall
    _ = G^(3*S.card) := by rw [prod_const, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right hG0 (Nat.mul_le_mul_left _ (card_erase_le.trans hk))

theorem concentrate {n m G K C p : ℕ} (h : Primitive n m) (hG : 2 ≤ G)
    (hc : G^(3*K+20) ≤ C) (hp : p ∈ singles n) (hbig : C^10 < p)
    (hcore : corePart m ≤ G^3) (hsize : (singles m).card ≤ K)
    (hf : interaction (p^4+1) m ≤ p*G)
    (hr : ∀ q ∈ singles m, interaction (q^4+1) n ≤ q*G) : near C p := by
  have hG0 : 0 < G := by omega
  have hC0 : 0 < C := (pow_pos hG0 (3*K+20)).trans_le hc
  have hCp : C < p := lt_of_le_of_lt (by
    simpa only [pow_one] using Nat.pow_le_pow_right hC0 (show 1 ≤ 10 by decide)) hbig
  have hp' : G^(K+14) < p :=
    (Nat.pow_le_pow_right hG0 (show K+14 ≤ 3*K+20 by omega)).trans_lt (hc.trans_lt hCp)
  have hgp : G^3 < p :=
    (Nat.pow_le_pow_right hG0 (show 3 ≤ K+14 by omega)).trans_lt hp'
  have hy : p^4+1 ∣ sigma4 m := by rw [←h.eq]; exact sigma4_sub h.left_pos hp
  have hs : sigma4 (corePart m) ≤ G^13 := by
    calc
      _ ≤ 2*corePart m^4 := sigma4_le_two_mul _
      _ ≤ G*(G^3)^4 := Nat.mul_le_mul hG (Nat.pow_le_pow_left hcore 4)
      _ = G^13 := by ring
  have hb : ∀ r ∈ singles m, min p (Nat.gcd (p^4+1) (r^4+1)) ≤ r*G := by
    intro r hr'
    rw [Nat.gcd_comm]
    exact (atom_le_interaction _ hp).trans (hr r hr')
  obtain ⟨q,hq,hg⟩ := concentrated hG hp' h.right_pos hy hs hsize hf
  have hq' : q ≤ p*G := by
    have hi := (atom_le_interaction _ hq).trans hf
    rw [min_eq_left ((Nat.le_mul_of_pos_right q hG0).trans hg.le)] at hi
    exact hi
  have hpq : p ≠ q := by
    rintro rfl
    exact disjoint_left.mp h.disjoint hp hq
  let d := Nat.gcd (p^4+1) (q^4+1)
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ (Nat.succ_pos _)
  have hsmall := residual hG hgp hsize hf hb hq hg
  have hu : p^4+1 ≤ d * G^(3*K+13) := by
    calc
      _ ≤ _ := gcd_cover h.right_pos hy
      _ = sigma4 (corePart m) *
          (d * ∏ r ∈ (singles m).erase q, Nat.gcd (p^4+1) (r^4+1)) := by
        rw [← mul_prod_erase (singles m) (fun r => Nat.gcd (p^4+1) (r^4+1)) hq]
      _ ≤ G^13 * (d * G^(3*K)) := Nat.mul_le_mul hs (Nat.mul_le_mul_left _ hsmall)
      _ = _ := by rw [pow_add]; ring
  have hv : q^4+1 ≤ d*C := by
    calc
      _ ≤ (p*G)^4 + G^4 := Nat.add_le_add (Nat.pow_le_pow_left hq' 4) (pow_pos hG0 4)
      _ = (p^4+1)*G^4 := by ring
      _ ≤ d * G^(3*K+13) * G^4 := Nat.mul_le_mul_right _ hu
      _ = d * G^(3*K+13+4) := by rw [mul_assoc, ← pow_add]
      _ ≤ d*C := Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_right hG0 (show 3*K+13+4 ≤ 3*K+20 by omega)).trans hc)
  have hu' := hu.trans (Nat.mul_le_mul_left d
    ((Nat.pow_le_pow_right hG0 (show 3*K+13 ≤ 3*K+20 by omega)).trans hc))
  obtain ⟨u,eu⟩ : d ∣ p^4+1 := Nat.gcd_dvd_left _ _
  obtain ⟨v,ev⟩ : d ∣ q^4+1 := Nat.gcd_dvd_right _ _
  rw [eu] at hu'
  rw [ev] at hv
  refine ⟨hbig,single_prime hp,q,u,v,single_prime hq,hpq,
    ?_,Nat.le_of_mul_le_mul_left hu' hd,?_,Nat.le_of_mul_le_mul_left hv hd,?_⟩
  · exact Nat.pos_of_mul_pos_left (show 0 < d*u by rw [← eu]; omega)
  · exact Nat.pos_of_mul_pos_left (show 0 < d*v by rw [← ev]; omega)
  · rw [eu,ev]; ring

end Sigma4
