import OMAReductions.Research_CubicPotential

/-!
Degree-moment consequence of the cubic/quadratic potential. The independent-
neighborhood induction develops iskamag's PR #10355, credited in AbstractPotential.
This strengthens a necessary condition for a counterexample, not the conjecture.
-/

namespace Erdos128CubicDensity
open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R2
open Erdos128CubicPotential

set_option maxHeartbeats 1000000 in
theorem counterexample_density_polynomial {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    44960 * G.edgeSet.ncard ^ 2 + 931 * Fintype.card V ^ 4 <
      14163 * Fintype.card V ^ 2 * G.edgeSet.ncard := by
  classical
  let n := Fintype.card V
  let m := G.edgeSet.ncard
  let d : V → ℕ := fun v => #(Finset.univ.filter (G.Adj v))
  let Sv : V → ℕ := fun v => ∑ w ∈ Finset.univ.filter (G.Adj v), d w
  have hn12 : 12 ≤ n := twelve_le_card G hTF hH
  have hn : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : ∀ v, 5 * d v < 2 * n := by
    intro v
    have hdn : d v = (G.neighborSet v).ncard := by
      dsimp [d]
      rw [← Set.ncard_coe_finset]
      congr 1
      ext x
      simp
    rw [hdn]
    exact five_mul_deg_lt_two_mul_card G hTF hH v
  have hMuniv : (G.induce ((Finset.univ : Finset V) : Set V)).edgeSet.ncard = m := by
    have h1 := two_mul_induce_edgeSet_ncard G (Finset.univ : Finset V)
    have h2 : 2 * m = ∑ u : V, #(Finset.univ.filter (G.Adj u)) := by
      have hcard : G.edgeSet.ncard = #G.edgeFinset := by
        rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
      dsimp [m]
      rw [hcard, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
      apply Finset.sum_congr rfl
      intro u _
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
      congr 1
      ext v
      simp
    omega
  have hsum_d : ∑ v, d v = 2 * m := by
    have h := two_mul_induce_edgeSet_ncard G (Finset.univ : Finset V)
    rw [hMuniv] at h
    exact h.symm
  have hsum_Sv : ∑ v, Sv v = ∑ v, (d v) ^ 2 := by
    calc
      ∑ v, Sv v = ∑ v, ∑ w, if G.Adj v w then d w else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        exact Finset.sum_filter _ _
      _ = ∑ w, ∑ v, if G.Adj v w then d w else 0 := Finset.sum_comm
      _ = ∑ w, ∑ v, if G.Adj w v then d w else 0 := by
        apply Finset.sum_congr rfl
        intro w _
        apply Finset.sum_congr rfl
        intro v _
        simp [G.adj_comm]
      _ = ∑ w, (d w)^2 := by
        apply Finset.sum_congr rfl
        intro w _
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        change d w * d w = d w ^ 2
        ring
  have hper : ∀ v, (Sv v : ℚ) < (m : ℚ) - 931 * (n : ℚ)^2 / 10000 +
      4163 * (n : ℚ) * (d v : ℚ) / 20000 - 31 * (d v : ℚ)^2 / 250 := by
    intro v
    let J := Finset.univ.filter (G.Adj v)
    let R := (Finset.univ : Finset V) \ J
    have hJS : J ⊆ Finset.univ := Finset.subset_univ _
    have hcard : #R = n - d v := by
      dsimp [R]
      rw [Finset.card_sdiff_of_subset hJS]
      rfl
    have hdv := hd v
    have hsize : n / 2 ≤ #R := by rw [hcard]; omega
    have hbranch : n < 10 * (#R - n / 2) := by rw [hcard]; omega
    have hp := induce_edgeSet_gt_cubic G hTF hH R hsize
    have hJindep : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := by
      intro x hx y hy hxy
      exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy
        (Finset.mem_filter.mp hy).2
    have he := induce_edgeSet_ncard_sdiff_indep G hJS hJindep
    rw [hMuniv] at he
    have heq : ((G.induce (R : Set V)).edgeSet.ncard : ℚ) + (Sv v : ℚ) = m := by
      exact_mod_cast he
    let t : ℚ := ((#R - n / 2 : ℕ) : ℚ)
    have hhalf : (n : ℚ) / 2 - (d v : ℚ) ≤ t := by
      have hnat : n ≤ 2 * ((#R - n / 2) + d v) := by rw [hcard]; omega
      have hq : (n : ℚ) ≤ 2 * (t + (d v : ℚ)) := by
        dsimp [t]
        exact_mod_cast hnat
      linarith
    have hdq : 5 * (d v : ℚ) < 2 * (n : ℚ) := by exact_mod_cast hdv
    have hbase : 0 ≤ (n : ℚ) / 2 - (d v : ℚ) := by linarith
    have hpot : 801 * (n : ℚ)^2 / 40000 + 1683 * (n : ℚ) *
        ((n : ℚ) / 2 - (d v : ℚ)) / 20000 + 31 * ((n : ℚ) / 2 - (d v : ℚ))^2 / 250 ≤
        801 * (n : ℚ)^2 / 40000 + 1683 * (n : ℚ) * t / 20000 + 31 * t^2 / 250 := by
      nlinarith
    change (n : ℚ)^2*f (t/(n : ℚ)) < _ at hp
    have htbranch : (1/10 : ℚ) < t/(n : ℚ) := by
      apply (lt_div_iff₀ hn).2
      have h : (n : ℚ) < 10*t := by dsimp [t]; exact_mod_cast hbranch
      linarith
    rw [f,if_neg (not_le.mpr htbranch)] at hp
    have hscale : (n : ℚ)^2*q2 (t/(n : ℚ)) =
        801*(n : ℚ)^2/40000+1683*(n : ℚ)*t/20000+31*t^2/250 := by
      unfold q2; field_simp [hn.ne'] <;> ring
    rw [hscale] at hp
    nlinarith [hp, heq, hpot]
  have hsum_dq : (∑ v, (d v : ℚ)) = 2 * (m : ℚ) := by exact_mod_cast hsum_d
  have hsum_Svq : (∑ v, (Sv v : ℚ)) = ∑ v, (d v : ℚ)^2 := by
    exact_mod_cast hsum_Sv
  have hne : (Finset.univ : Finset V).Nonempty := by
    apply Finset.card_pos.mp
    simpa [n] using (show 0 < n by omega)
  have htotal := Finset.sum_lt_sum_of_nonempty hne (fun v _ => hper v)
  have hsumR : (∑ v, ((m : ℚ) - 931 * (n : ℚ)^2 / 10000 +
      4163 * (n : ℚ) * (d v : ℚ) / 20000 - 31 * (d v : ℚ)^2 / 250)) =
      (n : ℚ) * ((m : ℚ) - 931 * (n : ℚ)^2 / 10000) +
      4163 * (n : ℚ) * (m : ℚ) / 10000 - 31 * (∑ v, (d v : ℚ)^2) / 250 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.sum_div, ← Finset.mul_sum, hsum_dq, ← Finset.sum_div, ← Finset.mul_sum]
    dsimp [n]
    ring
  rw [hsum_Svq, hsumR] at htotal
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V))
    (f := fun v => (d v : ℚ))
  rw [hsum_dq, Finset.card_univ] at hcs
  change (2 * (m : ℚ))^2 ≤ (n : ℚ) * ∑ v, (d v : ℚ)^2 at hcs
  have hmul := mul_lt_mul_of_pos_left htotal hn
  have hfinal : 44960 * (m : ℚ)^2 + 931 * (n : ℚ)^4 <
      14163 * (n : ℚ)^2 * (m : ℚ) := by nlinarith [hcs, hmul]
  exact_mod_cast hfinal

/-- Exact lower root of the degree-moment polynomial. -/
theorem counterexample_density_sqrt {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    ((14163 - Real.sqrt 33159529) / 89920) * (Fintype.card V : ℝ)^2 < G.edgeSet.ncard := by
  let n : ℝ := Fintype.card V
  let m : ℝ := G.edgeSet.ncard
  have hp : 44960 * m^2 + 931 * n^4 < 14163 * n^2 * m := by
    dsimp [m, n]
    exact_mod_cast counterexample_density_polynomial G hTF hH
  have hs : (Real.sqrt 33159529)^2 = 33159529 := Real.sq_sqrt (by norm_num)
  have hr : 0 ≤ Real.sqrt 33159529 * n^2 := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hsprod : (Real.sqrt 33159529 * n^2)^2 = 33159529 * n^4 := by
    rw [mul_pow, hs]
    ring
  by_contra h
  have hge : Real.sqrt 33159529 * n^2 ≤ 14163 * n^2 - 89920 * m := by
    change ¬ ((14163 - Real.sqrt 33159529) / 89920) * n^2 < m at h
    push Not at h
    nlinarith
  have hprod := mul_nonneg
    (show 0 ≤ (14163 * n^2 - 89920 * m) - Real.sqrt 33159529 * n^2 by linarith)
    (show 0 ≤ (14163 * n^2 - 89920 * m) + Real.sqrt 33159529 * n^2 by linarith)
  nlinarith [hsprod, hprod]

/-- The sparse-half conclusion throughout the exact algebraic density range. -/
theorem sparse_half_of_density_le_root {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (he : (G.edgeSet.ncard : ℝ) ≤
      ((14163 - Real.sqrt 33159529) / 89920) * (Fintype.card V : ℝ)^2) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  by_contra! h
  exact (not_lt_of_ge he) (counterexample_density_sqrt G hTF h)

/-- A fully quantified sparse-half theorem for edge density at most 0.09345.
This is a subcase of Erdős 128, not the entire conjecture. -/
theorem sparse_half_of_density_le_1869_20000 {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (he : 20000 * G.edgeSet.ncard ≤ 1869 * Fintype.card V ^ 2) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  by_contra! h
  have hH : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2 := by
    intro S hS
    exact h S hS
  let n : ℚ := Fintype.card V
  let m : ℚ := G.edgeSet.ncard
  have hp : 44960 * m^2 + 931 * n^4 < 14163 * n^2 * m := by
    dsimp [m, n]
    exact_mod_cast counterexample_density_polynomial G hTF hH
  have hm : 20000 * m ≤ 1869 * n^2 := by
    dsimp [m, n]
    exact_mod_cast he
  have hA : 0 ≤ n^2 := sq_nonneg _
  have hf : 0 ≤ 14163 * n^2 - 44960 * (m + 1869 * n^2 / 20000) := by linarith
  have hprod := mul_nonneg
    (show 0 ≤ 1869 * n^2 / 20000 - m by linarith) hf
  nlinarith [hprod, sq_nonneg (n^2)]

end Erdos128CubicDensity

#print axioms Erdos128CubicDensity.counterexample_density_polynomial
#print axioms Erdos128CubicDensity.counterexample_density_sqrt
#print axioms Erdos128CubicDensity.sparse_half_of_density_le_root
#print axioms Erdos128CubicDensity.sparse_half_of_density_le_1869_20000
