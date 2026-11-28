import OMAReductions.R_Erdos128_erdos_128_R2
import Mathlib.Tactic

/-! A generic form of the independent-neighborhood induction in @iskamag's
PR #10355. The separator is an explicit hypothesis, not an axiom. -/
namespace Erdos128AbstractPotential
open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R2
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

lemma moment_step {W : Type} [DecidableEq W] (S : Finset W)
    (k M : ℕ) (F : ℚ → ℚ) (hN : k < #S) (hM : 0 < M)
    (d Sv : W → ℕ)
    (hsum_d : ∑ v ∈ S, d v = 2 * M)
    (hsum_Sv : ∑ v ∈ S, Sv v = ∑ v ∈ S, (d v) ^ 2)
    (hd0 : ∀ v ∈ S, d v = 0 → Sv v = 0)
    (T : ℚ)
    (hb1 : ∀ v ∈ S, 1 ≤ d v → d v ≤ #S - k →
      (Sv v : ℚ) - (d v : ℚ)^2 < (M : ℚ) - F ((#S-d v-k : ℕ) : ℚ) - (d v : ℚ)^2)
    (hb2 : ∀ v ∈ S, #S - k < d v →
      (Sv v : ℚ) - (d v : ℚ)^2 < ((M : ℚ)-T) / ((#S-k : ℕ) : ℚ) * (d v : ℚ) - (d v : ℚ)^2)
    (hsep : ∃ lam : ℚ, lam ≤ 0 ∧
      (∀ x : ℚ, 0 ≤ x → x ≤ ((#S-k : ℕ) : ℚ) →
        (M : ℚ) - F (((#S-k : ℕ) : ℚ)-x) - x^2 ≤ lam*(x-2*(M : ℚ)/(#S : ℚ))) ∧
      (∀ x : ℚ, ((#S-k : ℕ) : ℚ) ≤ x →
        ((M : ℚ)-T) / ((#S-k : ℕ) : ℚ) * x - x^2 ≤ lam*(x-2*(M : ℚ)/(#S : ℚ)))) : False := by
  set N : ℚ := (#S : ℚ)
  set Mq : ℚ := (M : ℚ)
  set u : ℚ := ((#S-k : ℕ) : ℚ)
  set dbar : ℚ := 2 * Mq / N
  have hN_pos : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < #S by omega)
  have hdbar_pos : 0 < dbar := by dsimp [dbar, Mq]; positivity
  obtain ⟨lam, hlam0, hP1_le, hP2_le⟩ := hsep
  have hex_pos : ∃ v0 ∈ S, 1 ≤ d v0 := by
    by_contra hall0
    push Not at hall0
    have hzero : ∑ v ∈ S, d v = 0 := Finset.sum_eq_zero (fun v hv => by have := hall0 v hv; omega)
    omega
  obtain ⟨v0, hv0S, hv0_pos⟩ := hex_pos
  have hsub_cast : ∀ x : ℕ, x ≤ #S-k → ((#S-x-k : ℕ) : ℚ) = u - (x : ℚ) := by
    intro x hx
    have hnat : (#S-x-k)+x = #S-k := by omega
    have hq : ((#S-x-k : ℕ) : ℚ)+(x : ℚ)=u := by dsimp [u]; exact_mod_cast hnat
    linarith
  have hbound_pos : ∀ v ∈ S, 1 ≤ d v → ((Sv v : ℚ) - (d v : ℚ)^2) < lam*((d v : ℚ)-dbar) := by
    intro v hv hdv1
    by_cases hdv_u : d v ≤ #S-k
    · have h1 := hb1 v hv hdv1 hdv_u
      rw [hsub_cast (d v) hdv_u] at h1
      exact h1.trans_le (hP1_le _ (Nat.cast_nonneg _) (by dsimp [u]; exact_mod_cast hdv_u))
    · exact (hb2 v hv (by omega)).trans_le (hP2_le _ (by dsimp [u]; exact_mod_cast (show #S-k ≤ d v by omega)))
  have hle_all : ∀ v ∈ S, ((Sv v : ℚ) - (d v : ℚ)^2) ≤ lam*((d v : ℚ)-dbar) := by
    intro v hv
    by_cases hdv0 : d v = 0
    · rw [hd0 v hv hdv0, hdv0]; simp
      exact mul_nonpos_of_nonpos_of_nonneg hlam0 hdbar_pos.le
    · exact (hbound_pos v hv (by omega)).le
  have hsum_lt := Finset.sum_lt_sum hle_all ⟨v0, hv0S, hbound_pos v0 hv0S hv0_pos⟩
  have hLHS0 : ∑ v ∈ S, ((Sv v : ℚ) - (d v : ℚ)^2) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ v ∈ S, (Sv v : ℚ)) = ((∑ v ∈ S, Sv v : ℕ) : ℚ) := by simp
    have h2 : (∑ v ∈ S, (d v : ℚ)^2) = ((∑ v ∈ S, (d v)^2 : ℕ) : ℚ) := by simp
    rw [h1,h2,hsum_Sv]; ring
  have hRHS0 : ∑ v ∈ S, lam*((d v : ℚ)-dbar) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have h1 : (∑ v ∈ S, (d v : ℚ)) = ((∑ v ∈ S, d v : ℕ) : ℚ) := by simp
    rw [h1,hsum_d]
    have h2 : ((2*M : ℕ) : ℚ) = 2*Mq := by push_cast; rfl
    have h3 : ((#S : ℕ) : ℚ) = N := rfl
    rw [h2,h3]
    dsimp only [dbar]
    field_simp [hN_pos.ne']
    ring
  linarith

theorem induce_edgeSet_gt_potential {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (F : ℚ → ℚ) (hF0 : F 0 ≤ (Fintype.card V : ℚ)^2 / 50)
    (hstep : ∀ N M : ℕ, Fintype.card V / 2 < N → N ≤ Fintype.card V →
      Fintype.card V^2 < 50*M → (M : ℚ) ≤ F (((N-Fintype.card V/2 : ℕ) : ℚ)) →
      ∃ lam : ℚ, lam ≤ 0 ∧
        (∀ x : ℚ, 0 ≤ x → x ≤ ((N-Fintype.card V/2 : ℕ) : ℚ) →
          (M : ℚ)-F (((N-Fintype.card V/2 : ℕ) : ℚ)-x)-x^2 ≤ lam*(x-2*(M : ℚ)/(N : ℚ))) ∧
        (∀ x : ℚ, ((N-Fintype.card V/2 : ℕ) : ℚ) ≤ x →
          ((M : ℚ)-(Fintype.card V : ℚ)^2/50) / ((N-Fintype.card V/2 : ℕ) : ℚ)*x-x^2 ≤
            lam*(x-2*(M : ℚ)/(N : ℚ))))
    (S : Finset V) (hSk : Fintype.card V / 2 ≤ #S) :
    F (((#S - Fintype.card V / 2 : ℕ) : ℚ)) <
      ((G.induce (S : Set V)).edgeSet.ncard : ℚ) := by
  classical
  set n := Fintype.card V
  set k := n / 2
  have hn12 : 12 ≤ n := twelve_le_card G hTF hH
  have hk_lo : 2 * k ≤ n := by omega
  have hk_hi : n ≤ 2 * k + 1 := by omega
  suffices hind : ∀ N : ℕ, k ≤ N → N ≤ n →
      ∀ S : Finset V, #S = N →
        F (((N - k : ℕ) : ℚ)) <
          ((G.induce (S : Set V)).edgeSet.ncard : ℚ) by
    exact hind #S hSk (by simpa [n] using Finset.card_le_univ S) S rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hNk hNn S hSN
    by_cases hbase : N = k
    · subst hbase
      have h50 : 50 * (G.induce (S : Set V)).edgeSet.ncard > n ^ 2 := by
        apply hH (S : Set V); rw [Set.ncard_coe_finset, hSN]; omega
      have h50q : (n : ℚ) ^ 2 < 50 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) := by exact_mod_cast h50
      simp only [Nat.sub_self, Nat.cast_zero]
      exact hF0.trans_lt (by linarith)
    · by_contra hle
      push Not at hle
      set M := (G.induce (S : Set V)).edgeSet.ncard
      have hM_gt : n ^ 2 < 50 * M := by
        obtain ⟨S₀, hS₀S, hS₀k⟩ := Finset.exists_subset_card_eq (by omega : k ≤ #S)
        have h50 := hH (S₀ : Set V) (by rw [Set.ncard_coe_finset, hS₀k]; omega)
        have hmono : (G.induce (S₀ : Set V)).edgeSet.ncard ≤ M := by
          have h1 := two_mul_induce_edgeSet_ncard G S₀
          have h2 := two_mul_induce_edgeSet_ncard G S
          have hle2 : ∑ u ∈ S₀, #(S₀.filter (G.Adj u)) ≤ ∑ u ∈ S, #(S.filter (G.Adj u)) :=
            (Finset.sum_le_sum (fun u _ => Finset.card_le_card (Finset.filter_subset_filter _ hS₀S))).trans
              (Finset.sum_le_sum_of_subset hS₀S)
          omega
        omega
      let d : V → ℕ := fun v => #(S.filter (G.Adj v))
      let Sv : V → ℕ := fun v => ∑ w ∈ S.filter (G.Adj v), d w
      have hsum_d : ∑ v ∈ S, d v = 2 * M := (two_mul_induce_edgeSet_ncard G S).symm
      have hsum_Sv : ∑ v ∈ S, Sv v = ∑ v ∈ S, (d v) ^ 2 := by
        calc ∑ v ∈ S, ∑ w ∈ S.filter (G.Adj v), d w
            = ∑ v ∈ S, ∑ w ∈ S, if G.Adj v w then d w else 0 := by
              apply Finset.sum_congr rfl; intro v _; rw [Finset.sum_filter]
          _ = ∑ w ∈ S, ∑ v ∈ S, if G.Adj v w then d w else 0 := Finset.sum_comm
          _ = ∑ w ∈ S, ∑ v ∈ S, if G.Adj w v then d w else 0 := by
              apply Finset.sum_congr rfl; intro w _
              apply Finset.sum_congr rfl; intro v _; simp [G.adj_comm]
          _ = ∑ w ∈ S, ∑ _v ∈ S.filter (G.Adj w), d w := by
              apply Finset.sum_congr rfl; intro w _; rw [← Finset.sum_filter]
          _ = ∑ w ∈ S, (d w) ^ 2 := by
              apply Finset.sum_congr rfl; intro w _; rw [Finset.sum_const, smul_eq_mul]; ring
      have hd0 : ∀ v ∈ S, d v = 0 → Sv v = 0 := by
        intro v _ hdv; dsimp only [Sv]; rw [Finset.card_eq_zero.mp hdv, Finset.sum_empty]
      have hNv_indep : ∀ v ∈ S, ∀ x ∈ S.filter (G.Adj v), ∀ y ∈ S.filter (G.Adj v), ¬ G.Adj x y := by
        intro v _ x hx y hy hxy
        exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2
      have hb1 : ∀ v ∈ S, 1 ≤ d v → d v ≤ #S - k →
          ((Sv v : ℚ) - (d v : ℚ) ^ 2) <
            (M : ℚ) - F (((#S - d v - k : ℕ) : ℚ)) - (d v : ℚ) ^ 2 := by
        intro v hv hdv1 hdv_u
        let J := S.filter (G.Adj v)
        have hJS : J ⊆ S := Finset.filter_subset _ _
        have hcard_sdiff : #(S \ J) = N - d v := by rw [Finset.card_sdiff_of_subset hJS, hSN]
        have hih := ih (N - d v) (by omega) (by omega) (by omega) (S \ J) hcard_sdiff
        have hedge := induce_edgeSet_ncard_sdiff_indep G hJS (hNv_indep v hv)
        have hedge_q : ((G.induce ((S \ J : Finset V) : Set V)).edgeSet.ncard : ℚ) + (Sv v : ℚ) = (M : ℚ) := by
          exact_mod_cast hedge
        rw [← hSN] at hih
        linarith
      have hb2 : ∀ v ∈ S, #S - k < d v →
          ((Sv v : ℚ) - (d v : ℚ) ^ 2) <
            (((M : ℚ) - (n : ℚ) ^ 2 / 50) / ((#S - k : ℕ) : ℚ)) * (d v : ℚ) - (d v : ℚ) ^ 2 := by
        intro v hv hdv_gt
        let Nv := S.filter (G.Adj v)
        set uN := #S - k
        have huN1 : 1 ≤ uN := by omega
        have huN_le : uN ≤ #Nv := by change #S - k ≤ d v; omega
        have hperJ : ∀ J ∈ Nv.powersetCard uN, n ^ 2 + 50 * ∑ w ∈ J, d w < 50 * M := by
          intro J hJ
          have hJsub : J ⊆ Nv := (Finset.mem_powersetCard.mp hJ).1
          have hJcard : #J = uN := (Finset.mem_powersetCard.mp hJ).2
          have hJS : J ⊆ S := hJsub.trans (Finset.filter_subset _ _)
          have hJindep : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y :=
            fun x hx y hy => hNv_indep v hv x (hJsub hx) y (hJsub hy)
          have hcard_k : #(S \ J) = k := by rw [Finset.card_sdiff_of_subset hJS, hJcard]; omega
          have h50 := hH ((S \ J : Finset V) : Set V) (by rw [Set.ncard_coe_finset, hcard_k]; omega)
          have hedge := induce_edgeSet_ncard_sdiff_indep G hJS hJindep
          change (G.induce ((S \ J : Finset V) : Set V)).edgeSet.ncard + ∑ w ∈ J, d w = M at hedge
          omega
        have hne_pow : (Nv.powersetCard uN).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have h0 : (#Nv).choose uN = 0 := by rw [← Finset.card_powersetCard, hemp, Finset.card_empty]
          have hpos := Nat.choose_pos huN_le
          omega
        have hsum_lt := Finset.sum_lt_sum_of_nonempty hne_pow hperJ
        have hsum_J : ∑ J ∈ Nv.powersetCard uN, ∑ w ∈ J, d w = (#Nv - 1).choose (uN - 1) * Sv v := by
          calc ∑ J ∈ Nv.powersetCard uN, ∑ w ∈ J, d w
              = ∑ J ∈ Nv.powersetCard uN, ∑ w ∈ Nv, if w ∈ J then d w else 0 := by
                apply Finset.sum_congr rfl; intro J hJ
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hJ).1]
            _ = ∑ w ∈ Nv, ∑ J ∈ Nv.powersetCard uN, if w ∈ J then d w else 0 := Finset.sum_comm
            _ = ∑ w ∈ Nv, #((Nv.powersetCard uN).filter (w ∈ ·)) * d w := by
                apply Finset.sum_congr rfl; intro w _
                rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
            _ = ∑ w ∈ Nv, (#Nv - 1).choose (uN - 1) * d w := by
                apply Finset.sum_congr rfl; intro w hw; rw [card_powersetCard_mem Nv hw huN1]
            _ = (#Nv - 1).choose (uN - 1) * Sv v := (Finset.mul_sum _ _ _).symm
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_J, Finset.sum_const, Finset.sum_const,
          Finset.card_powersetCard, smul_eq_mul, smul_eq_mul] at hsum_lt
        have hchoose : (#Nv).choose uN * uN = #Nv * (#Nv - 1).choose (uN - 1) := by
          have := Nat.add_one_mul_choose_eq (#Nv - 1) (uN - 1)
          rw [show #Nv - 1 + 1 = #Nv by omega, show uN - 1 + 1 = uN by omega] at this
          linarith
        have hmul_lt := Nat.mul_lt_mul_of_pos_left hsum_lt (by omega : 0 < #Nv)
        have hnat_lt : (#Nv).choose uN * (uN * (50 * Sv v) + #Nv * n ^ 2) <
            (#Nv).choose uN * (#Nv * (50 * M)) := by
          have hL : #Nv * ((#Nv).choose uN * n ^ 2 + 50 * ((#Nv - 1).choose (uN - 1) * Sv v)) =
              (#Nv).choose uN * (uN * (50 * Sv v) + #Nv * n ^ 2) := by
            calc #Nv * ((#Nv).choose uN * n ^ 2 + 50 * ((#Nv - 1).choose (uN - 1) * Sv v))
                = (#Nv).choose uN * (#Nv * n ^ 2) + (#Nv * (#Nv - 1).choose (uN - 1)) * (50 * Sv v) := by ring
              _ = (#Nv).choose uN * (#Nv * n ^ 2) + ((#Nv).choose uN * uN) * (50 * Sv v) := by rw [← hchoose]
              _ = (#Nv).choose uN * (uN * (50 * Sv v) + #Nv * n ^ 2) := by ring
          have hR : #Nv * ((#Nv).choose uN * (50 * M)) = (#Nv).choose uN * (#Nv * (50 * M)) := by ring
          omega
        have hclean : uN * (50 * Sv v) + d v * n ^ 2 < d v * (50 * M) := Nat.lt_of_mul_lt_mul_left hnat_lt
        have hq : (uN : ℚ) * (50 * (Sv v : ℚ)) + (d v : ℚ) * (n : ℚ) ^ 2 < (d v : ℚ) * (50 * (M : ℚ)) := by
          exact_mod_cast hclean
        have huq_pos : (0 : ℚ) < (uN : ℚ) := by exact_mod_cast huN1
        have hSv_lt : (Sv v : ℚ) < (((M : ℚ) - (n : ℚ) ^ 2 / 50) / (uN : ℚ)) * (d v : ℚ) := by
          have h1 : (uN : ℚ) * (Sv v : ℚ) < (uN : ℚ) * ((((M : ℚ) - (n : ℚ) ^ 2 / 50) / (uN : ℚ)) * (d v : ℚ)) := by
            have hR : (uN : ℚ) * ((((M : ℚ) - (n : ℚ) ^ 2 / 50) / (uN : ℚ)) * (d v : ℚ)) =
                ((M : ℚ) - (n : ℚ) ^ 2 / 50) * (d v : ℚ) := by field_simp [huq_pos.ne']
            linarith
          exact lt_of_mul_lt_mul_left h1 huq_pos.le
        linarith
      apply moment_step S k M F (by omega) (by omega) d Sv hsum_d hsum_Sv hd0
        ((n : ℚ)^2/50) hb1 hb2
      have hh := hstep N M (by omega) (by omega) hM_gt hle
      simpa only [hSN] using hh

end Erdos128AbstractPotential
#print axioms Erdos128AbstractPotential.induce_edgeSet_gt_potential
