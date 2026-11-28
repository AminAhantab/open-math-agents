import OMAReductions.Research_CubicAlgebra
import OMAReductions.Research_AbstractPotential

namespace Erdos128CubicPotential
open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R2
open Erdos128CubicAlgebra Erdos128AbstractPotential
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

def q1 (u : ℚ) : ℚ := 1/50 + 2*u/25 + 4*u^2/25 + u^3/4
def q2 (u : ℚ) : ℚ := 801/40000 + 1683*u/20000 + 31*u^2/250
def f (u : ℚ) : ℚ := if u ≤ 1/10 then q1 u else q2 u
def ell1 (u : ℚ) : ℚ := 2/25 + 4*u/25 + u^2/4 - 4*q1 u/(1/2+u)
def ell2 (u : ℚ) : ℚ := 1683/20000 + 31*u/125 - (281/125)*(2*q2 u/(1/2+u))

lemma q1_pos {u : ℚ} (hu : 0 ≤ u) : 0 < q1 u := by unfold q1; positivity
lemma q2_pos {u : ℚ} (hu : 0 ≤ u) : 0 < q2 u := by unfold q2; positivity
lemma f_pos {u : ℚ} (hu : 0 ≤ u) : 0 < f u := by
  unfold f; split <;> first | exact q1_pos hu | exact q2_pos hu

lemma low_shape {u : ℚ} (hu : 0 < u) (hu1 : u ≤ 1/10) :
    ell1 u ≤ 0 ∧ 0 ≤ 11/24 + u + 2*ell1 u ∧
    (∀ x : ℚ, 0 ≤ x → x ≤ u →
      q1 u - q1 (u-x) - x^2 ≤ ell1 u*(x-2*q1 u/(1/2+u))) ∧
    (∀ x : ℚ, u ≤ x →
      (q1 u-1/50)/u*x-x^2 ≤ ell1 u*(x-2*q1 u/(1/2+u))) := by
  have hN : 0 < (1/2:ℚ)+u := by linarith
  have hn := low_lambda u 0 hu.le hu1 (by norm_num) (by norm_num)
  have hnid : -ell1 u*((1/2:ℚ)+u) = ((1 / 25) + ((3 / 4) * (u ^ 3)) + ((4 / 25) * u) + ((71 / 200) * (u ^ 2))) := by
    dsimp [ell1,q1]; field_simp [hN.ne']; ring
  have hL : ell1 u ≤ 0 := by rw [← hnid] at hn; nlinarith
  have ho := low_order u 0 hu.le hu1 (by norm_num) (by norm_num)
  have hoid : (11/24+u+2*ell1 u)*((1/2:ℚ)+u) = ((179 / 1200) + ((-3 / 2) * (u ^ 3)) + ((29 / 100) * (u ^ 2)) + ((383 / 600) * u)) := by
    dsimp [ell1,q1]; field_simp [hN.ne']; ring
  have hO : 0 ≤ 11/24+u+2*ell1 u := by rw [← hoid] at ho; exact nonneg_of_mul_nonneg_left ho hN
  refine ⟨hL,hO,?_,?_⟩
  · intro x hx0 hxu
    have hy0 : 0 ≤ x/u := div_nonneg hx0 hu.le
    have hy1 : x/u ≤ 1 := (div_le_one hu).2 hxu
    have hp := low_cross u (x/u) hu.le hu1 hy0 hy1
    have hp' : 0 ≤ -(q1 u-q1 (u-x)-x^2-ell1 u*(x-2*q1 u/(1/2+u)))*((1/2:ℚ)+u)^2 := by
      convert hp using 1 <;> dsimp [q1,ell1] <;> field_simp [hu.ne',hN.ne'] <;> ring
    have hnn := nonneg_of_mul_nonneg_left hp' (sq_pos_of_pos hN)
    linarith
  · intro x _
    let D : ℚ := 2*q1 u/(1/2+u)
    let p : ℚ := (q1 u-1/50)/u
    have hD : 0 ≤ D := by dsimp [D]; exact div_nonneg (mul_nonneg (by norm_num) (q1_pos hu.le).le) hN.le
    have ht := low_tail u 0 hu.le hu1 (by norm_num) (by norm_num)
    have htid : (D-p)*((1/2:ℚ)+u) = (((1 / 4) * (u ^ 3)) + ((7 / 200) * (u ^ 2))) := by
      dsimp [D,p]; unfold q1; field_simp [hu.ne',hN.ne']; ring
    rw [← htid] at ht
    have hdp : p ≤ D := by have := nonneg_of_mul_nonneg_left ht hN; linarith
    have hid : p*x-x^2-ell1 u*(x-D) = -(x-D)^2+D*(p-D) := by
      dsimp [D,p]; dsimp [ell1,q1]; field_simp [hu.ne',hN.ne']; ring
    have hprod := mul_nonpos_of_nonneg_of_nonpos hD (show p-D ≤ 0 by linarith)
    change p*x-x^2 ≤ ell1 u*(x-D)
    nlinarith [sq_nonneg (x-D)]

lemma high_shape {u : ℚ} (hu : 1/10 < u) (hu1 : u ≤ 13/24) :
    ell2 u ≤ 0 ∧ 0 ≤ 11/24+u+2*ell2 u ∧
    (∀ x : ℚ, 0 ≤ x → x ≤ u →
      q2 u - f (u-x) - x^2 ≤ ell2 u*(x-2*q2 u/(1/2+u))) ∧
    (∀ x : ℚ, u ≤ x →
      (q2 u-1/50)/u*x-x^2 ≤ ell2 u*(x-2*q2 u/(1/2+u))) := by
  have hu0 : 0 < u := by linarith
  have hN : 0 < (1/2:ℚ)+u := by linarith
  have hn := high_lambda u 0 hu.le hu1 (by norm_num) (by norm_num)
  have hnid : -ell2 u*((1/2:ℚ)+u) = ((239787 / 5000000) + ((4836 / 15625) * (u ^ 2)) + ((425471 / 2500000) * u)) := by
    dsimp [ell2,q2]; field_simp [hN.ne']; ring
  have hL : ell2 u ≤ 0 := by rw [← hnid] at hn; nlinarith
  have ho := high_order u 0 hu.le hu1 (by norm_num) (by norm_num)
  have hoid : (11/24+u+2*ell2 u)*((1/2:ℚ)+u) = ((999389 / 7500000) + ((5953 / 15625) * (u ^ 2)) + ((2317337 / 3750000) * u)) := by
    dsimp [ell2,q2]; field_simp [hN.ne']; ring
  have hO : 0 ≤ 11/24+u+2*ell2 u := by rw [← hoid] at ho; exact nonneg_of_mul_nonneg_left ho hN
  refine ⟨hL,hO,?_,?_⟩
  · intro x hx0 hxu
    unfold f
    split
    · rename_i hy
      have hp := high_cross u (u-x) hu.le hu1 (by linarith) hy
      have hp' : 0 ≤ -(q2 u-q1 (u-x)-x^2-ell2 u*(x-2*q2 u/(1/2+u)))*((1/2:ℚ)+u)^2 := by
        convert hp using 1 <;> dsimp [q1,q2,ell2] <;> field_simp [hN.ne'] <;> ring
      have hnn := nonneg_of_mul_nonneg_left hp' (sq_pos_of_pos hN)
      linarith
    · have hp := high_regular u 0 hu.le hu1 (by norm_num) (by norm_num)
      let R : ℚ := 2*(281/250)*q2 u-(1/2+u)*(1683/20000+31*u/125)
      have hr : 0 ≤ R := by convert hp using 1 <;> dsimp [R,q2] <;> ring
      have hid : q2 u-q2 (u-x)-x^2-ell2 u*(x-2*q2 u/(1/2+u)) =
          -(281/250)*(x-2*q2 u/(1/2+u))^2 - 2*q2 u/((1/2:ℚ)+u)^2*R := by
        dsimp [R]; dsimp [q2,ell2]; field_simp [hN.ne']; ring
      have hcoef : 0 ≤ 2*q2 u/((1/2:ℚ)+u)^2 := by
        exact div_nonneg (by have := q2_pos hu0.le; positivity) (sq_nonneg _)
      have hprod := mul_nonneg hcoef hr
      nlinarith [sq_nonneg (x-2*q2 u/(1/2+u))]
  · intro x _
    let D : ℚ := 2*q2 u/(1/2+u)
    let p : ℚ := (q2 u-1/50)/u
    have ht := high_tail u 0 hu.le hu1 (by norm_num) (by norm_num)
    have htid : -((p-ell2 u)^2+4*ell2 u*D)*u^2*((1/2:ℚ)+u)^2 = ((-1 / 6400000000) + ((-10886706869 / 25000000000000) * (u ^ 2)) + ((-450287 / 200000000000) * u) + ((116310791 / 976562500) * (u ^ 6)) + ((2010098869 / 19531250000) * (u ^ 5)) + ((8003244099 / 3125000000000) * (u ^ 3)) + ((52463504541 / 1562500000000) * (u ^ 4))) := by
      dsimp [p,D]; dsimp [q2,ell2]; field_simp [hu0.ne',hN.ne']; ring
    rw [← htid] at ht
    have hs : 0 ≤ -((p-ell2 u)^2+4*ell2 u*D) :=
      nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ht (sq_pos_of_pos hN)) (sq_pos_of_pos hu0)
    have hid : 4*(p*x-x^2-ell2 u*(x-D)) =
        (p-ell2 u)^2+4*ell2 u*D-(2*x-p+ell2 u)^2 := by ring
    change p*x-x^2 ≤ ell2 u*(x-D)
    nlinarith [sq_nonneg (2*x-p+ell2 u)]

lemma normalized_separator {u : ℚ} (hu : 0 < u) (hu1 : u ≤ 13/24) :
    ∃ L : ℚ, L ≤ 0 ∧ 0 ≤ 11/24+u+2*L ∧
    (∀ x : ℚ, 0 ≤ x → x ≤ u → f u-f (u-x)-x^2 ≤ L*(x-2*f u/(1/2+u))) ∧
    (∀ x : ℚ, u ≤ x → (f u-1/50)/u*x-x^2 ≤ L*(x-2*f u/(1/2+u))) := by
  by_cases h : u ≤ 1/10
  · obtain ⟨hL,hO,hc,ht⟩ := low_shape hu h
    refine ⟨ell1 u,hL,hO,?_,?_⟩
    · intro x hx0 hxu
      have hyr : u-x ≤ 1/10 := by linarith
      simpa only [f,if_pos h,if_pos hyr] using hc x hx0 hxu
    · simpa only [f,if_pos h] using ht
  · obtain ⟨hL,hO,hc,ht⟩ := high_shape (by linarith) hu1
    exact ⟨ell2 u,hL,hO,by simpa only [f,if_neg h] using hc,by simpa only [f,if_neg h] using ht⟩


lemma shrink_separator {a b Q M L t r x : ℚ}
    (ha : 0 < a) (hab : a ≤ b) (hL : L ≤ 0) (hLA : 0 ≤ a+2*L)
    (hQ : 0 ≤ Q) (hM : M ≤ Q) (ht : 1 ≤ t)
    (hbase : t*Q-r-x^2 ≤ L*(x-2*Q/b)) :
    t*M-r-x^2 ≤ L*(x-2*M/a) := by
  have hb : 0 < b := ha.trans_le hab
  have htA : 0 ≤ t*a+2*L := by nlinarith
  have hprod1 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb.le htA) (show M-Q ≤ 0 by linarith)
  have hprod2 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (show 2*L ≤ 0 by linarith) hQ) (show 0 ≤ b-a by linarith)
  have hid : a*b*((t*M-r-x^2-L*(x-2*M/a))-(t*Q-r-x^2-L*(x-2*Q/b))) =
      b*(t*a+2*L)*(M-Q)+2*L*Q*(b-a) := by field_simp [ha.ne',hb.ne']; ring
  have hdiff : (t*M-r-x^2-L*(x-2*M/a))-(t*Q-r-x^2-L*(x-2*Q/b)) ≤ 0 := by
    have hp : a*b*((t*M-r-x^2-L*(x-2*M/a))-(t*Q-r-x^2-L*(x-2*Q/b))) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hp (mul_pos ha hb)
  linarith

lemma graph_separator (n N M : ℕ) (hn12 : 12 ≤ n)
    (hNk : n/2 < N) (hNn : N ≤ n) (hMgt : n^2 < 50*M)
    (hMle : (M : ℚ) ≤ (n : ℚ)^2*f (((N-n/2 : ℕ) : ℚ)/(n : ℚ))) :
    ∃ lam : ℚ, lam ≤ 0 ∧
      (∀ x : ℚ, 0 ≤ x → x ≤ ((N-n/2 : ℕ) : ℚ) →
        (M : ℚ)-(n : ℚ)^2*f ((((N-n/2 : ℕ) : ℚ)-x)/(n : ℚ))-x^2 ≤
          lam*(x-2*(M : ℚ)/(N : ℚ))) ∧
      (∀ x : ℚ, ((N-n/2 : ℕ) : ℚ) ≤ x →
        ((M : ℚ)-(n : ℚ)^2/50)/((N-n/2 : ℕ) : ℚ)*x-x^2 ≤
          lam*(x-2*(M : ℚ)/(N : ℚ))) := by
  let nq : ℚ := n
  let Nq : ℚ := N
  let un : ℚ := ((N-n/2 : ℕ) : ℚ)
  let u : ℚ := un/nq
  let a : ℚ := Nq/nq
  let mu : ℚ := (M : ℚ)/nq^2
  have hn : 0 < nq := by dsimp [nq]; exact_mod_cast (show 0 < n by omega)
  have hN : 0 < Nq := by dsimp [Nq]; exact_mod_cast (show 0 < N by omega)
  have hun : 0 < un := by dsimp [un]; exact_mod_cast (show 0 < N-n/2 by omega)
  have hhalf : 2*(n/2) ≤ n := by omega
  have hhalflo : 11*n ≤ 24*(n/2) := by omega
  have hsum : Nq = (n/2 : ℕ)+un := by
    have h := Nat.sub_add_cancel (show n/2 ≤ N by omega)
    have hq : un+((n/2 : ℕ) : ℚ)=Nq := by dsimp [un,Nq]; exact_mod_cast h
    linarith
  have hhalfq : 2*((n/2 : ℕ) : ℚ) ≤ nq := by dsimp [nq]; exact_mod_cast hhalf
  have hhalfloq : 11*nq ≤ 24*((n/2 : ℕ) : ℚ) := by dsimp [nq]; exact_mod_cast hhalflo
  have hNnq : Nq ≤ nq := by dsimp [nq,Nq]; exact_mod_cast hNn
  have hu : 0 < u := div_pos hun hn
  have hu1 : u ≤ 13/24 := by apply (div_le_iff₀ hn).2; nlinarith
  have ha : 0 < a := div_pos hN hn
  have hab : a ≤ 1/2+u := by
    have heq : 1/2+u = (nq/2+un)/nq := by dsimp [u]; field_simp [hn.ne'] <;> ring
    rw [heq]
    exact (div_le_div_iff_of_pos_right hn).2 (by linarith)
  have halo : 11/24+u ≤ a := by
    have heq : 11/24+u = (11*nq/24+un)/nq := by dsimp [u]; field_simp [hn.ne'] <;> ring
    rw [heq]
    exact (div_le_div_iff_of_pos_right hn).2 (by linarith)
  obtain ⟨L,hL,hLO,hc,ht⟩ := normalized_separator hu hu1
  have hLA : 0 ≤ a+2*L := by linarith
  have hQ : 0 ≤ f u := (f_pos hu.le).le
  have hm : mu ≤ f u := by
    apply (div_le_iff₀ (sq_pos_of_pos hn)).2
    simpa only [u,un,nq,mul_comm] using hMle
  refine ⟨nq*L,mul_nonpos_of_nonneg_of_nonpos hn.le hL,?_,?_⟩
  · intro x hx0 hxu
    have hz0 : 0 ≤ x/nq := div_nonneg hx0 hn.le
    have hzu : x/nq ≤ u := (div_le_div_iff_of_pos_right hn).2 hxu
    have hbase := hc (x/nq) hz0 hzu
    have hh := shrink_separator ha hab hL hLA hQ hm (le_refl (1:ℚ))
      (by simpa only [one_mul] using hbase)
    have hs := mul_le_mul_of_nonneg_left hh (sq_nonneg nq)
    have harg : (un-x)/nq = u-x/nq := by dsimp [u]; ring
    change (M : ℚ)-nq^2*f ((un-x)/nq)-x^2 ≤ (nq*L)*(x-2*(M : ℚ)/Nq)
    rw [harg]
    convert hs using 1 <;> (try dsimp [mu,a]) <;> (try field_simp [hn.ne',hN.ne']) <;> rfl
  · intro x hxu
    have hzu : u ≤ x/nq := (div_le_div_iff_of_pos_right hn).2 hxu
    have hrat : 1 ≤ (x/nq)/u := (one_le_div hu).2 hzu
    have hbase := ht (x/nq) hzu
    have hbase' : ((x/nq)/u)*f u-(1/50)*((x/nq)/u)-(x/nq)^2 ≤
        L*((x/nq)-2*f u/(1/2+u)) := by convert hbase using 1 <;> ring
    have hh := shrink_separator ha hab hL hLA hQ hm hrat hbase'
    have hs := mul_le_mul_of_nonneg_left hh (sq_nonneg nq)
    change ((M : ℚ)-nq^2/50)/un*x-x^2 ≤ (nq*L)*(x-2*(M : ℚ)/Nq)
    convert hs using 1 <;> (try dsimp [mu,a,u]) <;> (try field_simp [hn.ne',hN.ne',hun.ne']) <;> rfl

theorem induce_edgeSet_gt_cubic {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2*V'.ncard+1 ≥ Fintype.card V →
      50*(G.induce V').edgeSet.ncard > Fintype.card V^2)
    (S : Finset V) (hSk : Fintype.card V/2 ≤ #S) :
    (Fintype.card V : ℚ)^2*f (((#S-Fintype.card V/2 : ℕ) : ℚ)/(Fintype.card V : ℚ)) <
      ((G.induce (S : Set V)).edgeSet.ncard : ℚ) := by
  apply induce_edgeSet_gt_potential G hTF hH
    (fun t => (Fintype.card V : ℚ)^2*f (t/(Fintype.card V : ℚ)))
  · simp [f,q1]; ring_nf; rfl
  · intro N M hNk hNn hMgt hMle
    exact graph_separator (Fintype.card V) N M (twelve_le_card G hTF hH) hNk hNn hMgt hMle
  · exact hSk


end Erdos128CubicPotential
#print axioms Erdos128CubicPotential.normalized_separator

#print axioms Erdos128CubicPotential.induce_edgeSet_gt_cubic
