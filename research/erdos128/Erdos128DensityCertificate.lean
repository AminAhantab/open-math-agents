import OMAReductions.R_Erdos128_erdos_128_R2
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
STANDALONE RESEARCH CERTIFICATE — NOT A SOLUTION OF ERDŐS 128.

The first section reproduces the two-piece potential from @iskamag's PR #10355,
commit 09fefbae5281b39bbb8a0f193b4856677bc5db02, with its original namespace.
The definitions H1/H2 from that source are unused by the final theorems.
The additional degree-moment argument is by Amin Ahantab's Codex research run.
It gives the exact sparse-half subcase e/n² ≤ (59 - sqrt 581)/375.
No priority claim has been established for this improvement.
The pinned imported reduction and its contributors retain their credit.
-/

/-!
# Reduction Erdos128.erdos_128.R2.H3.R1 of Erdos Problem 128 (R2.H3)

Elementary all-finite-n reduction of `OMA.R_Erdos128_erdos_128_R2.H3`
(zero flag algebras, zero regularity, zero blowup reductions):
1. Theorem 1 (`induce_edgeSet_gt_twoPiece`, `six_hundred_twenty_five_mul_edges_gt`):
   Two-piece quadratic potential `F(N) = min(Q1(u), Q2(u))` proving `58 * n^2 < 625 * e(G)`
   (e/n^2 > 0.0928, strictly improving `73/800 = 0.09125`).
2. Theorem 2 (`bipartite_del_gt`):
   Sharp elementary bipartite-deletion lower bound `37 * n^2 < 1250 * (e(G[A]) + e(G[A^c]))`
   for every `A : Set V` (D_2(G) > 0.0296 n^2, 98.7% of Petersen's 3/100).
3. Theorem 3 (`main`):
   Chromatic dichotomy splitting `R2.H3` into:
   - `H1`: minimal-order 3-colorable open core (`Even n`, `G.Connected`, `3*n^2 < 25*e(G)`,
     `n <= 25*d(v)`, `4*n <= 25*(d(u)+d(v)) + 3` for all `u != v`, `37*n^2 < 1250*D_2(G)`,
     and every color class satisfies `37*n < 250*|C_i|`).
   - `H2`: 4+-chromatic open core (`¬ G.Colorable 3`, `58*n^2 < 625*e(G)`, `37*n^2 < 1250*D_2(G)`).
-/

-- Reduction Erdos128.erdos_128.R2.H3.R1 of Erdos128.erdos_128.R2.H3
-- Credit: @iskamag

namespace OMA.R_Erdos128_erdos_128_R2_H3_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    12 ≤ Fintype.card V →
    Even (Fintype.card V) →
    G.Colorable 3 →
    G.Connected →
    3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ v : V, Fintype.card V ≤ 25 * (G.neighborSet v).ncard) →
    (∀ u v : V, u ≠ v →
      4 * Fintype.card V ≤ 25 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) + 3) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∀ A : Set V, 37 * Fintype.card V ^ 2 <
      1250 * ((G.induce A).edgeSet.ncard + (G.induce Aᶜ).edgeSet.ncard)) →
    (∀ (c : G.Coloring (Fin 3)) (i : Fin 3),
      37 * Fintype.card V < 250 * {v : V | c v = i}.ncard) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.CliqueFree 3

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    12 ≤ Fintype.card V →
    58 * Fintype.card V ^ 2 < 625 * G.edgeSet.ncard →
    500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    ¬ G.Colorable 3 →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∀ A : Set V, 37 * Fintype.card V ^ 2 <
      1250 * ((G.induce A).edgeSet.ncard + (G.induce Aᶜ).edgeSet.ncard)) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.CliqueFree 3

open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R2

section TwoPiecePotential

/-- Pure rational linear separator for Piece 1 Subcase 1B2 (`10*u <= n`, `dbar <= u`, `p1 < 58/25 * dbar`). -/
lemma piece1_sep_B2
    {nq kq N u Mq : ℚ}
    (hnq_ge12 : 12 ≤ nq) (hkq_lo : 2 * kq ≤ nq) (hkq_hi : nq ≤ 2 * kq + 1)
    (hu_eq : u = N - kq) (hu_pos : 0 < u) (hu_le10 : 10 * u ≤ nq) (hN_pos : 0 < N)
    (hMQ1 : Mq ≤ nq ^ 2 / 50 + 2 * nq * u / 25 + 4 * u ^ 2 / 25)
    (hdu : 2 * Mq / N ≤ u)
    (hB1 : 2 * nq / 25 + 8 * u / 25 < 58 * (2 * Mq / N) / 25) :
    ∃ lam : ℚ, lam ≤ 0 ∧
      (∀ x : ℚ, 0 ≤ x → x ≤ u →
        Mq - (nq ^ 2 / 50 + 2 * nq * (u - x) / 25 + 4 * (u - x) ^ 2 / 25) - x ^ 2 ≤
          lam * (x - 2 * Mq / N)) ∧
      (∀ x : ℚ, u ≤ x →
        ((Mq - nq ^ 2 / 50) / u) * x - x ^ 2 ≤ lam * (x - 2 * Mq / N)) := by
  set Q1 : ℚ := nq ^ 2 / 50 + 2 * nq * u / 25 + 4 * u ^ 2 / 25
  set dbar : ℚ := 2 * Mq / N
  set p1 : ℚ := 2 * nq / 25 + 8 * u / 25
  set p2 : ℚ := (Mq - nq ^ 2 / 50) / u
  set lam : ℚ := p1 - 58 * dbar / 25
  set gM : ℚ := (Mq - Q1) + dbar * (p1 - 29 * dbar / 25)
  set dbarQ : ℚ := 2 * Q1 / N
  set gQ : ℚ := dbarQ * (p1 - 29 * dbarQ / 25)
  have hQ1_pos : 0 < Q1 := by dsimp only [Q1]; nlinarith only [hnq_ge12, hu_pos]
  have hdbarQ_pos : 0 < dbarQ := div_pos (by linarith only [hQ1_pos]) hN_pos
  have hg_mono : gM ≤ gQ := by
    have hdiff : gQ - gM = (Q1 - Mq) / N ^ 2 * (N ^ 2 + 2 * N * p1 - 116 * (Q1 + Mq) / 25) := by
      dsimp only [gM, gQ, dbar, dbarQ]; field_simp [hN_pos.ne']; ring
    set rq : ℚ := nq - 2 * kq
    have hrq1 : rq ≤ 1 := by dsimp only [rq]; linarith only [hkq_hi]
    have hN_r : N = (nq - rq) / 2 + u := by dsimp only [rq]; linarith only [hu_eq]
    have hexp : N ^ 2 + 2 * N * p1 - 232 * Q1 / 25 =
        361 * nq ^ 2 / 2500 + 461 * nq * u / 625 + 97 * u ^ 2 / 625 -
          rq * (29 * nq / 50 + 33 * u / 25) + rq ^ 2 / 4 := by
      rw [hN_r]; dsimp only [p1, Q1]; ring
    have hpos1 : 0 < N ^ 2 + 2 * N * p1 - 232 * Q1 / 25 := by
      have h1 : rq * (29 * nq / 50 + 33 * u / 25) ≤ 29 * nq / 50 + 33 * u / 25 := by
        nlinarith only [hrq1, hnq_ge12, hu_pos]
      have h2 : 0 < 361 * nq ^ 2 / 2500 - 29 * nq / 50 := by nlinarith only [hnq_ge12]
      have h3 : 0 < 461 * nq * u / 625 - 33 * u / 25 := by nlinarith only [hnq_ge12, hu_pos]
      have h4 : 0 ≤ 97 * u ^ 2 / 625 + rq ^ 2 / 4 :=
        add_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num))
          (div_nonneg (sq_nonneg _) (by norm_num))
      linarith only [hexp, h1, h2, h3, h4]
    have hpos2 : 0 ≤ N ^ 2 + 2 * N * p1 - 116 * (Q1 + Mq) / 25 := by linarith only [hpos1, hMQ1]
    have hfac : 0 ≤ (Q1 - Mq) / N ^ 2 := div_nonneg (by linarith only [hMQ1]) (sq_nonneg N)
    have hge0 : 0 ≤ gQ - gM := by rw [hdiff]; exact mul_nonneg hfac hpos2
    linarith only [hge0]
  have hN_le : N ≤ 3 * nq / 5 := by linarith only [hu_eq, hkq_lo, hu_le10]
  have hgQ_le : gQ ≤ -(23 * dbarQ / (15625 * N)) * nq ^ 2 := by
    have h1 : N * p1 - 58 * Q1 / 25 =
        -(46 * nq ^ 2 + (nq - 10 * u) * (154 * nq - 160 * u)) / 31250 -
          (nq - 2 * kq) * p1 / 2 := by
      have hNku : N = kq + u := by linarith only [hu_eq]
      rw [hNku]; dsimp only [p1, Q1]; ring
    have hrem1 : 0 ≤ (nq - 10 * u) * (154 * nq - 160 * u) := by
      nlinarith only [hu_le10, hu_pos, hnq_ge12]
    have hrem2 : 0 ≤ (nq - 2 * kq) * p1 / 2 := by
      dsimp only [p1]; nlinarith only [hkq_lo, hnq_ge12, hu_pos]
    have hle_in : N * p1 - 58 * Q1 / 25 ≤ -23 * nq ^ 2 / 15625 := by
      linarith only [h1, hrem1, hrem2]
    have h2 : gQ = (dbarQ / N) * (N * p1 - 58 * Q1 / 25) := by
      dsimp only [gQ, dbarQ]; field_simp [hN_pos.ne']; ring
    have hfac : 0 ≤ dbarQ / N := div_nonneg hdbarQ_pos.le hN_pos.le
    have hmul := mul_le_mul_of_nonneg_left hle_in hfac
    have hR : (dbarQ / N) * (-23 * nq ^ 2 / 15625) = -(23 * dbarQ / (15625 * N)) * nq ^ 2 := by
      field_simp [hN_pos.ne']
    linarith only [h2, hmul, hR]
  have hgQ_neg : gQ < 0 := by
    have hpos : 0 < (23 * dbarQ / (15625 * N)) * nq ^ 2 :=
      mul_pos (div_pos (by linarith only [hdbarQ_pos]) (by linarith only [hN_pos])) (by nlinarith only [hnq_ge12])
    linarith only [hgQ_le, hpos]
  refine ⟨lam, by dsimp only [lam]; linarith only [hB1], ?_, ?_⟩
  · intro x _ _
    have hP1 : Mq - (nq ^ 2 / 50 + 2 * nq * (u - x) / 25 + 4 * (u - x) ^ 2 / 25) - x ^ 2 -
        lam * (x - dbar) = -29 / 25 * (x - dbar) ^ 2 + gM := by
      dsimp only [Q1, p1, lam, gM]; ring
    have hsq0 : 0 ≤ 29 / 25 * (x - dbar) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    linarith only [hP1, hsq0, hg_mono, hgQ_neg]
  · intro x hux
    set s : ℚ := p2 - 2 * u - lam
    have hP12_u : Mq - nq ^ 2 / 50 - u ^ 2 = p2 * u - u ^ 2 := by
      dsimp only [p2]; field_simp [hu_pos.ne']
    have hhu : p2 * u - u ^ 2 - lam * (u - dbar) = -29 / 25 * (u - dbar) ^ 2 + gM := by
      rw [← hP12_u]; dsimp only [Q1, p1, lam, gM]; ring
    have hhu_le : p2 * u - u ^ 2 - lam * (u - dbar) ≤ gQ := by
      have : 0 ≤ 29 / 25 * (u - dbar) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      linarith only [hhu, this, hg_mono]
    have hh_eq : p2 * x - x ^ 2 - lam * (x - dbar) =
        (p2 * u - u ^ 2 - lam * (u - dbar)) + s * (x - u) - (x - u) ^ 2 := by
      dsimp only [s]; ring
    by_cases hs0 : s ≤ 0
    · have h1 : s * (x - u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs0 (by linarith only [hux])
      have h2 : 0 ≤ (x - u) ^ 2 := sq_nonneg _
      linarith only [hh_eq, hhu_le, hgQ_neg, h1, h2]
    · push Not at hs0
      have hp2_le : p2 ≤ p1 - 4 * u / 25 := by
        have h1 : (Mq - nq ^ 2 / 50) / u ≤ (Q1 - nq ^ 2 / 50) / u :=
          div_le_div_of_nonneg_right (by linarith only [hMQ1]) hu_pos.le
        have h2 : (Q1 - nq ^ 2 / 50) / u = p1 - 4 * u / 25 := by
          dsimp only [Q1, p1]; field_simp [hu_pos.ne']; ring
        linarith only [h1, h2]
      have hs_le : s ≤ 4 * u / 25 := by dsimp only [s, lam]; linarith only [hp2_le, hdu]
      have hdbar_gt : 27 * u / 29 < dbar := by dsimp only [s, lam] at hs0; linarith only [hs0, hp2_le]
      have hdbar_le_Q : dbar ≤ dbarQ := div_le_div_of_nonneg_right (by linarith only [hMQ1]) hN_pos.le
      have hdQ_gt : 27 * u / 29 < dbarQ := lt_of_lt_of_le hdbar_gt hdbar_le_Q
      have hfrac_gt : 23 * (27 * u / 29) / (15625 * (3 * nq / 5)) < 23 * dbarQ / (15625 * N) := by
        have h1 : 23 * (27 * u / 29) / (15625 * (3 * nq / 5)) ≤ 23 * (27 * u / 29) / (15625 * N) :=
          div_le_div_of_nonneg_left (by linarith only [hu_pos]) (by linarith only [hN_pos]) (by linarith only [hN_le])
        have h2 : 23 * (27 * u / 29) / (15625 * N) < 23 * dbarQ / (15625 * N) :=
          div_lt_div_of_pos_right (by linarith only [hdQ_gt]) (by linarith only [hN_pos])
        linarith only [h1, h2]
      have hprod : 23 * (27 * u / 29) / (15625 * (3 * nq / 5)) * nq ^ 2 <
          23 * dbarQ / (15625 * N) * nq ^ 2 :=
        mul_lt_mul_of_pos_right hfrac_gt (by nlinarith only [hnq_ge12])
      have hsimp : 23 * (27 * u / 29) / (15625 * (3 * nq / 5)) * nq ^ 2 = 1035 * nq * u / 453125 := by
        field_simp [show nq ≠ 0 by linarith only [hnq_ge12]]; ring
      have hs2 : s ^ 2 / 4 ≤ 4 * u ^ 2 / 625 := by nlinarith only [hs0, hs_le]
      have hcomp : 4 * u ^ 2 / 625 < 1035 * nq * u / 453125 := by
        nlinarith only [hu_le10, hu_pos]
      have hquad : p2 * x - x ^ 2 - lam * (x - dbar) =
          (p2 * u - u ^ 2 - lam * (u - dbar)) + s ^ 2 / 4 - (x - u - s / 2) ^ 2 := by
        rw [hh_eq]; ring
      have hsq0 : 0 ≤ (x - u - s / 2) ^ 2 := sq_nonneg _
      linarith only [hquad, hhu_le, hgQ_le, hprod, hsimp, hs2, hcomp, hsq0]

/-- Pure rational SOS helper for Piece 2 Subcase 2B2 cross-piece bound (`P_{1,Q1}(x) <= lam*(x - dbar)` for ALL `x : ℚ`). -/
lemma piece2_cross_neg
    {nq kq N u Mq : ℚ}
    (hnq_ge12 : 12 ≤ nq) (hkq_lo : 2 * kq ≤ nq) (hkq_hi : nq ≤ 2 * kq + 1)
    (hu_eq : u = N - kq) (hu_gt10 : nq < 10 * u) (hN_pos : 0 < N)
    (hMQ2 : Mq ≤ 401 * nq ^ 2 / 20000 + 83 * nq * u / 1000 + u ^ 2 / 8) :
    ∀ x : ℚ,
      Mq - (nq ^ 2 / 50 + 2 * nq * (u - x) / 25 + 4 * (u - x) ^ 2 / 25) - x ^ 2 ≤
        (83 * nq / 1000 + u / 4 - 9 * (2 * Mq / N) / 4) * (x - 2 * Mq / N) := by
  set Q1 : ℚ := nq ^ 2 / 50 + 2 * nq * u / 25 + 4 * u ^ 2 / 25
  set Q2 : ℚ := 401 * nq ^ 2 / 20000 + 83 * nq * u / 1000 + u ^ 2 / 8
  set p1 : ℚ := 83 * nq / 1000 + u / 4
  set b0 : ℚ := -3 * nq / 1000 + 7 * u / 100
  set dbar : ℚ := 2 * Mq / N
  set lam : ℚ := p1 - 9 * dbar / 4
  set Bc : ℚ := b0 + 9 * Mq / (2 * N)
  set Cc : ℚ := Mq - Q1 + 2 * p1 * Mq / N - 9 * Mq ^ 2 / N ^ 2
  have hu_pos : 0 < u := by linarith only [hnq_ge12, hu_gt10]
  have hH_mono : 116 * Cc / 25 + Bc ^ 2 ≤
      116 * (Q2 - Q1 + 2 * p1 * Q2 / N - 9 * Q2 ^ 2 / N ^ 2) / 25 + (b0 + 9 * Q2 / (2 * N)) ^ 2 := by
    set HM : ℚ := 116 * Cc / 25 + Bc ^ 2
    set HQ : ℚ := 116 * (Q2 - Q1 + 2 * p1 * Q2 / N - 9 * Q2 ^ 2 / N ^ 2) / 25 + (b0 + 9 * Q2 / (2 * N)) ^ 2
    have hdiff : HQ - HM = (Q2 - Mq) / N ^ 2 *
        (116 * N ^ 2 / 25 + 232 * N * p1 / 25 + 9 * N * b0 - 2151 * (Q2 + Mq) / 100) := by
      dsimp only [HQ, HM, Cc, Bc]; field_simp [hN_pos.ne']; ring
    set rq : ℚ := nq - 2 * kq
    have hrq1 : rq ≤ 1 := by dsimp only [rq]; linarith only [hkq_hi]
    have hN_r : N = (nq - rq) / 2 + u := by dsimp only [rq]; linarith only [hu_eq]
    have hexp : 116 * N ^ 2 / 25 + 232 * N * p1 / 25 + 9 * N * b0 - 4302 * Q2 / 100 =
        669069 * nq ^ 2 / 1000000 + 164379 * nq * u / 50000 + 177 * u ^ 2 / 80 -
          rq * (134581 * nq / 50000 + 1223 * u / 200) + 29 * rq ^ 2 / 25 := by
      rw [hN_r]; dsimp only [p1, b0, Q2]; ring
    have hpos1 : 0 < 116 * N ^ 2 / 25 + 232 * N * p1 / 25 + 9 * N * b0 - 4302 * Q2 / 100 := by
      have h1 : rq * (134581 * nq / 50000 + 1223 * u / 200) ≤ 134581 * nq / 50000 + 1223 * u / 200 := by
        nlinarith only [hrq1, hnq_ge12, hu_pos]
      have h2 : 0 < 669069 * nq ^ 2 / 1000000 - 134581 * nq / 50000 := by nlinarith only [hnq_ge12]
      have h3 : 0 < 164379 * nq * u / 50000 - 1223 * u / 200 := by nlinarith only [hnq_ge12, hu_pos]
      have h4 : 0 ≤ 177 * u ^ 2 / 80 + 29 * rq ^ 2 / 25 :=
        add_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num))
          (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num))
      linarith only [hexp, h1, h2, h3, h4]
    have hpos2 : 0 ≤ 116 * N ^ 2 / 25 + 232 * N * p1 / 25 + 9 * N * b0 - 2151 * (Q2 + Mq) / 100 := by
      linarith only [hpos1, hMQ2]
    have hge0 : 0 ≤ HQ - HM := by
      rw [hdiff]; exact mul_nonneg (div_nonneg (by linarith only [hMQ2]) (sq_nonneg N)) hpos2
    linarith only [hge0]
  have hHQ_neg : 116 * (Q2 - Q1 + 2 * p1 * Q2 / N - 9 * Q2 ^ 2 / N ^ 2) / 25 +
      (b0 + 9 * Q2 / (2 * N)) ^ 2 < 0 := by
    set rq : ℚ := nq - 2 * kq
    set T : ℚ := 10 * u - nq
    have hrq0 : 0 ≤ rq := by dsimp only [rq]; linarith only [hkq_lo]
    have hrq1 : rq ≤ 1 := by dsimp only [rq]; linarith only [hkq_hi]
    have hT0 : 0 < T := by dsimp only [T]; linarith only [hu_gt10]
    have hN_r : N = (nq - rq) / 2 + (nq + T) / 10 := by dsimp only [rq, T]; linarith only [hu_eq]
    have hu_T : u = (nq + T) / 10 := by dsimp only [T]; ring
    set P0 : ℚ := 16051968 * nq ^ 4 - 25658880 * nq ^ 3 * T + 7949088 * nq ^ 2 * T ^ 2 +
        4725600 * nq * T ^ 3 + 499375 * T ^ 4
    set R1 : ℚ := (615022080 * nq ^ 3 - 160000 * rq * nq ^ 2) +
        (355763840 * nq ^ 2 + 18000000 * rq * nq) * T +
        (44676000 * nq + 15750000 * rq) * T ^ 2 + 1075000 * T ^ 3
    have hexp_sos : -(40000000000 * N ^ 2 *
        (116 * (Q2 - Q1 + 2 * p1 * Q2 / N - 9 * Q2 ^ 2 / N ^ 2) / 25 + (b0 + 9 * Q2 / (2 * N)) ^ 2)) =
        P0 + rq * R1 := by
      have hclear : N ^ 2 *
          (116 * (Q2 - Q1 + 2 * p1 * Q2 / N - 9 * Q2 ^ 2 / N ^ 2) / 25 + (b0 + 9 * Q2 / (2 * N)) ^ 2) =
          116 * (N ^ 2 * (Q2 - Q1) + 2 * N * p1 * Q2 - 9 * Q2 ^ 2) / 25 + (N * b0 + 9 * Q2 / 2) ^ 2 := by
        field_simp [hN_pos.ne']
      rw [mul_assoc, hclear]; dsimp only [Q1, Q2, p1, b0, P0, R1]; rw [hN_r, hu_T]; ring
    have hP0_pos : 0 < P0 := by
      have h4P0 : 4 * P0 =
          499375 * (2 * T ^ 2 + 9 * nq * T - 11 * nq ^ 2) ^ 2 +
          nq ^ 2 * (1900 * nq - 990 * T) ^ 2 +
          173497 * nq ^ 4 + 2730 * nq ^ 3 * T + 12339377 * nq ^ 2 * T ^ 2 + 924900 * nq * T ^ 3 := by
        dsimp only [P0]; ring
      have hsq1 : 0 ≤ 499375 * (2 * T ^ 2 + 9 * nq * T - 11 * nq ^ 2) ^ 2 := by positivity
      have hsq2 : 0 ≤ nq ^ 2 * (1900 * nq - 990 * T) ^ 2 := by positivity
      have hpos_t : 0 < 173497 * nq ^ 4 + 2730 * nq ^ 3 * T + 12339377 * nq ^ 2 * T ^ 2 + 924900 * nq * T ^ 3 := by
        positivity
      linarith only [h4P0, hsq1, hsq2, hpos_t]
    have hR1_nonneg : 0 ≤ R1 := by
      dsimp only [R1]
      have h0 : 0 ≤ 615022080 * nq ^ 3 - 160000 * rq * nq ^ 2 := by
        have : 160000 * rq * nq ^ 2 ≤ 160000 * nq ^ 2 := by nlinarith only [hrq1, hnq_ge12]
        nlinarith only [this, hnq_ge12]
      have h1 : 0 ≤ (355763840 * nq ^ 2 + 18000000 * rq * nq) * T := by positivity
      have h2 : 0 ≤ (44676000 * nq + 15750000 * rq) * T ^ 2 := by positivity
      have h3 : 0 ≤ 1075000 * T ^ 3 := by positivity
      linarith only [h0, h1, h2, h3]
    have hprod_neg : 40000000000 * N ^ 2 *
        (116 * (Q2 - Q1 + 2 * p1 * Q2 / N - 9 * Q2 ^ 2 / N ^ 2) / 25 + (b0 + 9 * Q2 / (2 * N)) ^ 2) < 0 := by
      have : 0 ≤ rq * R1 := mul_nonneg hrq0 hR1_nonneg
      linarith only [hexp_sos, hP0_pos, this]
    have hN2_pos : 0 < 40000000000 * N ^ 2 := by positivity
    nlinarith only [hprod_neg, hN2_pos]
  intro x
  have hcomp : Mq - (nq ^ 2 / 50 + 2 * nq * (u - x) / 25 + 4 * (u - x) ^ 2 / 25) - x ^ 2 -
      lam * (x - dbar) = -29 / 25 * (x - 25 * Bc / 58) ^ 2 + 25 / 116 * (116 * Cc / 25 + Bc ^ 2) := by
    dsimp only [Q1, p1, b0, dbar, lam, Bc, Cc]; field_simp [hN_pos.ne']; ring
  have hsq0 : 0 ≤ 29 / 25 * (x - 25 * Bc / 58) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  linarith only [hcomp, hsq0, hH_mono, hHQ_neg]

/-- Pure rational linear separator for Piece 2 Subcase 2B2 (`10*u > n`, `p1_2 < 9/4 * dbar`). -/
lemma piece2_sep_B2
    {nq kq N u Mq : ℚ}
    (hnq_ge12 : 12 ≤ nq) (hkq_lo : 2 * kq ≤ nq) (hkq_hi : nq ≤ 2 * kq + 1)
    (hu_eq : u = N - kq) (hu_gt10 : nq < 10 * u) (hN_pos : 0 < N)
    (hMQ2 : Mq ≤ 401 * nq ^ 2 / 20000 + 83 * nq * u / 1000 + u ^ 2 / 8)
    (hdu : 2 * Mq / N ≤ u)
    (hB1 : 83 * nq / 1000 + u / 4 < 9 * (2 * Mq / N) / 4) :
    ∃ lam : ℚ, lam ≤ 0 ∧
      (∀ x : ℚ, 0 ≤ x → x ≤ u →
        (10 * (u - x) ≤ nq →
          Mq - (nq ^ 2 / 50 + 2 * nq * (u - x) / 25 + 4 * (u - x) ^ 2 / 25) - x ^ 2 ≤
            lam * (x - 2 * Mq / N)) ∧
        (nq < 10 * (u - x) →
          Mq - (401 * nq ^ 2 / 20000 + 83 * nq * (u - x) / 1000 + (u - x) ^ 2 / 8) - x ^ 2 ≤
            lam * (x - 2 * Mq / N))) ∧
      (∀ x : ℚ, u ≤ x →
        ((Mq - nq ^ 2 / 50) / u) * x - x ^ 2 ≤ lam * (x - 2 * Mq / N)) := by
  set Q2 : ℚ := 401 * nq ^ 2 / 20000 + 83 * nq * u / 1000 + u ^ 2 / 8
  set dbar : ℚ := 2 * Mq / N
  set p1 : ℚ := 83 * nq / 1000 + u / 4
  set p2 : ℚ := (Mq - nq ^ 2 / 50) / u
  set lam : ℚ := p1 - 9 * dbar / 4
  set gM : ℚ := (Mq - Q2) + dbar * (p1 - 9 * dbar / 8)
  set dbarQ : ℚ := 2 * Q2 / N
  set gQ : ℚ := dbarQ * (p1 - 9 * dbarQ / 8)
  have hu_pos : 0 < u := by linarith only [hnq_ge12, hu_gt10]
  have hQ2_pos : 0 < Q2 := by dsimp only [Q2]; nlinarith only [hnq_ge12, hu_pos]
  have hdbarQ_pos : 0 < dbarQ := div_pos (by linarith only [hQ2_pos]) hN_pos
  have hg_mono : gM ≤ gQ := by
    have hdiff : gQ - gM = (Q2 - Mq) / N ^ 2 * (N ^ 2 + 2 * N * p1 - 9 * (Q2 + Mq) / 2) := by
      dsimp only [gM, gQ, dbar, dbarQ]; field_simp [hN_pos.ne']; ring
    set rq : ℚ := nq - 2 * kq
    have hrq1 : rq ≤ 1 := by dsimp only [rq]; linarith only [hkq_hi]
    have hN_r : N = (nq - rq) / 2 + u := by dsimp only [rq]; linarith only [hu_eq]
    have hexp : N ^ 2 + 2 * N * p1 - 9 * Q2 =
        3051 * nq ^ 2 / 20000 + 13380 * nq * u / 20000 + 7500 * u ^ 2 / 20000 -
          rq * (583 * nq / 1000 + 1250 * u / 1000) + rq ^ 2 / 4 := by
      rw [hN_r]; dsimp only [p1, Q2]; ring
    have hpos1 : 0 < N ^ 2 + 2 * N * p1 - 9 * Q2 := by
      have h1 : rq * (583 * nq / 1000 + 1250 * u / 1000) ≤ 583 * nq / 1000 + 1250 * u / 1000 := by
        nlinarith only [hrq1, hnq_ge12, hu_pos]
      have h2 : 0 < 3051 * nq ^ 2 / 20000 - 583 * nq / 1000 := by nlinarith only [hnq_ge12]
      have h3 : 0 < 13380 * nq * u / 20000 - 1250 * u / 1000 := by nlinarith only [hnq_ge12, hu_pos]
      have h4 : 0 ≤ 7500 * u ^ 2 / 20000 + rq ^ 2 / 4 :=
        add_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num))
          (div_nonneg (sq_nonneg _) (by norm_num))
      linarith only [hexp, h1, h2, h3, h4]
    have hpos2 : 0 ≤ N ^ 2 + 2 * N * p1 - 9 * (Q2 + Mq) / 2 := by linarith only [hpos1, hMQ2]
    have hge0 : 0 ≤ gQ - gM := by
      rw [hdiff]; exact mul_nonneg (div_nonneg (by linarith only [hMQ2]) (sq_nonneg N)) hpos2
    linarith only [hge0]
  have hgQ_le : gQ ≤ -(dbarQ / (32 * N)) * (u - 17 * nq / 50) ^ 2 := by
    have h1 : N * p1 - 9 * Q2 / 4 = -(u - 17 * nq / 50) ^ 2 / 32 - (nq - 2 * kq) * p1 / 2 := by
      have hNku : N = kq + u := by linarith only [hu_eq]
      rw [hNku]; dsimp only [p1, Q2]; ring
    have hrem : 0 ≤ (nq - 2 * kq) * p1 / 2 := by dsimp only [p1]; nlinarith only [hkq_lo, hnq_ge12, hu_pos]
    have h2 : gQ = (dbarQ / N) * (N * p1 - 9 * Q2 / 4) := by
      dsimp only [gQ, dbarQ]; field_simp [hN_pos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left (show N * p1 - 9 * Q2 / 4 ≤ -(u - 17 * nq / 50) ^ 2 / 32 by
      linarith only [h1, hrem]) (div_nonneg hdbarQ_pos.le hN_pos.le)
    have hR : (dbarQ / N) * (-(u - 17 * nq / 50) ^ 2 / 32) = -(dbarQ / (32 * N)) * (u - 17 * nq / 50) ^ 2 := by
      field_simp [hN_pos.ne']
    linarith only [h2, hmul, hR]
  have hgQ_nonpos : gQ ≤ 0 := by
    have : 0 ≤ dbarQ / (32 * N) * (u - 17 * nq / 50) ^ 2 :=
      mul_nonneg (div_nonneg hdbarQ_pos.le (by linarith only [hN_pos])) (sq_nonneg _)
    linarith only [hgQ_le, this]
  have hcross := piece2_cross_neg hnq_ge12 hkq_lo hkq_hi hu_eq hu_gt10 hN_pos hMQ2
  refine ⟨lam, by dsimp only [lam]; linarith only [hB1], ?_, ?_⟩
  · intro x _ _
    refine ⟨fun _ => hcross x, fun _ => ?_⟩
    have hP2 : Mq - (401 * nq ^ 2 / 20000 + 83 * nq * (u - x) / 1000 + (u - x) ^ 2 / 8) - x ^ 2 -
        lam * (x - dbar) = -9 / 8 * (x - dbar) ^ 2 + gM := by
      dsimp only [Q2, p1, lam, gM]; ring
    have hsq0 : 0 ≤ 9 / 8 * (x - dbar) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    linarith only [hP2, hsq0, hg_mono, hgQ_nonpos]
  · intro x hux
    set s : ℚ := p2 - 2 * u - lam
    have hP2_u_eq : p2 * u - u ^ 2 = Mq - nq ^ 2 / 50 - u ^ 2 := by
      dsimp only [p2]; field_simp [hu_pos.ne']
    have hhu_nonpos : p2 * u - u ^ 2 - lam * (u - dbar) ≤ 0 := by
      have hc := hcross u
      have hsimp : Mq - (nq ^ 2 / 50 + 2 * nq * (u - u) / 25 + 4 * (u - u) ^ 2 / 25) - u ^ 2 =
          p2 * u - u ^ 2 := by rw [hP2_u_eq]; ring
      dsimp only [lam, p1, dbar]
      linarith only [hc, hsimp]
    have hhu_gQ : p2 * u - u ^ 2 - lam * (u - dbar) ≤ gQ + nq ^ 2 / 20000 := by
      have hid : p2 * u - u ^ 2 - lam * (u - dbar) =
          -9 / 8 * (u - dbar) ^ 2 + gM + nq ^ 2 / 20000 := by
        rw [hP2_u_eq]; dsimp only [Q2, p1, lam, gM]; ring
      have hsq0 : 0 ≤ 9 / 8 * (u - dbar) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      linarith only [hid, hsq0, hg_mono]
    have hh_eq : p2 * x - x ^ 2 - lam * (x - dbar) =
        (p2 * u - u ^ 2 - lam * (u - dbar)) + s * (x - u) - (x - u) ^ 2 := by
      dsimp only [s]; ring
    by_cases hs0 : s ≤ 0
    · have h1 : s * (x - u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs0 (by linarith only [hux])
      have h2 : 0 ≤ (x - u) ^ 2 := sq_nonneg _
      linarith only [hh_eq, hhu_nonpos, h1, h2]
    · push Not at hs0
      have hp2_lt : p2 < p1 - 3 * u / 25 := by
        have h1 : (Mq - nq ^ 2 / 50) / u ≤ (Q2 - nq ^ 2 / 50) / u :=
          div_le_div_of_nonneg_right (by linarith only [hMQ2]) hu_pos.le
        have h2 : (Q2 - nq ^ 2 / 50) / u = nq ^ 2 / (20000 * u) + 83 * nq / 1000 + u / 8 := by
          dsimp only [Q2]; field_simp [hu_pos.ne']; ring
        have h3 : nq ^ 2 / (20000 * u) < u / 200 := by
          have hmul : nq ^ 2 < 100 * u ^ 2 := by nlinarith only [hu_gt10, hnq_ge12]
          have hdiv := div_lt_div_of_pos_right hmul (show (0 : ℚ) < 20000 * u by linarith only [hu_pos])
          have hR : 100 * u ^ 2 / (20000 * u) = u / 200 := by field_simp [hu_pos.ne']; ring
          linarith only [hdiv, hR]
        dsimp only [p1]; linarith only [h1, h2, h3]
      have hs_lt : s < 13 * u / 100 := by dsimp only [s, lam]; linarith only [hp2_lt, hdu]
      have hdbar_gt : 212 * u < 225 * dbar := by dsimp only [s, lam] at hs0; linarith only [hs0, hp2_lt]
      have hdbar_le_Q : dbar ≤ dbarQ := div_le_div_of_nonneg_right (by linarith only [hMQ2]) hN_pos.le
      have h212_lt : 212 * N * u < 450 * Q2 := by
        have h1 : 212 * u < 225 * (2 * Q2 / N) := by linarith only [hdbar_gt, hdbar_le_Q]
        have h2 := mul_lt_mul_of_pos_left h1 hN_pos
        have hR : N * (225 * (2 * Q2 / N)) = 450 * Q2 := by field_simp [hN_pos.ne']; ring
        linarith only [h2, hR]
      have hu_lt_325 : 25 * u < 3 * nq := by
        by_contra hge
        push Not at hge
        set t : ℚ := u - 3 * nq / 25
        have ht0 : 0 ≤ t := by dsimp only [t]; linarith only [hge]
        have h24k : 11 * nq ≤ 24 * kq := by linarith only [hnq_ge12, hkq_hi]
        have hN_lo : 11 * nq / 24 + u ≤ N := by linarith only [hu_eq, h24k]
        have hge1 : 212 * (11 * nq / 24 + u) * u - 450 * Q2 ≤ 212 * N * u - 450 * Q2 := by
          nlinarith only [hN_lo, hu_pos]
        have hexp : 212 * (11 * nq / 24 + u) * u - 450 * Q2 =
            3983 * nq ^ 2 / 10000 + 29159 * nq * t / 300 + 623 * t ^ 2 / 4 := by
          have hu_t : u = 3 * nq / 25 + t := by dsimp only [t]; ring
          dsimp only [Q2]; rw [hu_t]; ring
        have hpos : 0 < 3983 * nq ^ 2 / 10000 + 29159 * nq * t / 300 + 623 * t ^ 2 / 4 := by
          nlinarith only [hnq_ge12, ht0]
        linarith only [h212_lt, hge1, hexp, hpos]
      have hN_lt : N < 31 * nq / 50 := by linarith only [hu_eq, hkq_lo, hu_lt_325]
      have hdiff_gt : 11 * nq / 50 < 17 * nq / 50 - u := by linarith only [hu_lt_325]
      have hsq_gt : (11 * nq / 50) ^ 2 < (u - 17 * nq / 50) ^ 2 := by
        nlinarith only [hdiff_gt, hnq_ge12]
      have hdQ_gt : 212 * u / 225 < dbarQ := by linarith only [hdbar_gt, hdbar_le_Q]
      have hfrac_gt : 212 * u / (225 * 32 * (31 * nq / 50)) < dbarQ / (32 * N) := by
        have h1 : 212 * u / (225 * 32 * (31 * nq / 50)) < 212 * u / (225 * 32 * N) :=
          div_lt_div_of_pos_left (by linarith only [hu_pos]) (by linarith only [hN_pos]) (by linarith only [hN_lt])
        have h2 : 212 * u / (225 * 32 * N) < dbarQ / (32 * N) := by
          have hL : 212 * u / (225 * 32 * N) = (212 * u / 225) / (32 * N) := by ring
          rw [hL]; exact div_lt_div_of_pos_right hdQ_gt (by linarith only [hN_pos])
        linarith only [h1, h2]
      have hprod : 212 * u / (225 * 32 * (31 * nq / 50)) * (11 * nq / 50) ^ 2 <
          dbarQ / (32 * N) * (u - 17 * nq / 50) ^ 2 := by
        have hA : 0 < 212 * u / (225 * 32 * (31 * nq / 50)) :=
          div_pos (by linarith only [hu_pos]) (by linarith only [hnq_ge12])
        have hB : 0 < (11 * nq / 50) ^ 2 := sq_pos_of_pos (by linarith only [hnq_ge12])
        nlinarith only [hfrac_gt, hsq_gt, hA, hB]
      have hsimp : 212 * u / (225 * 32 * (31 * nq / 50)) * (11 * nq / 50) ^ 2 = 6413 * nq * u / 2790000 := by
        field_simp [show nq ≠ 0 by linarith only [hnq_ge12]]; ring
      have htail : nq ^ 2 / 20000 + s ^ 2 / 4 < 6413 * nq * u / 2790000 := by
        have h1 : nq ^ 2 / 20000 < nq * u / 2000 := by nlinarith only [hu_gt10, hnq_ge12]
        have h2 : s ^ 2 / 4 < 169 * u ^ 2 / 40000 := by nlinarith only [hs0, hs_lt]
        have h3 : 169 * u ^ 2 / 40000 < 507 * nq * u / 1000000 := by nlinarith only [hu_lt_325, hu_pos]
        have h4 : nq * u / 2000 + 507 * nq * u / 1000000 < 6413 * nq * u / 2790000 := by
          nlinarith only [hnq_ge12, hu_pos]
        linarith only [h1, h2, h3, h4]
      have hquad : p2 * x - x ^ 2 - lam * (x - dbar) =
          (p2 * u - u ^ 2 - lam * (u - dbar)) + s ^ 2 / 4 - (x - u - s / 2) ^ 2 := by
        rw [hh_eq]; ring
      have hsq0 : 0 ≤ (x - u - s / 2) ^ 2 := sq_nonneg _
      linarith only [hquad, hhu_gQ, hgQ_le, hprod, hsimp, htail, hsq0]

/-- Pure rational step contradiction for the 2-piece quadratic potential `F(N) = min(Q1(u), Q2(u))`. -/
lemma two_piece_step_contra
    {W : Type} [DecidableEq W] (S : Finset W)
    {n k M : ℕ} (hn12 : 12 ≤ n) (hk_lo : 2 * k ≤ n) (hk_hi : n ≤ 2 * k + 1)
    (hN_gt : k < #S) (hN_le : #S ≤ n)
    (hM_gt : n ^ 2 < 50 * M)
    (hM_le : (M : ℚ) ≤ if 10 * (#S - k) ≤ n
      then (n : ℚ) ^ 2 / 50 + 2 * (n : ℚ) * ((#S - k : ℕ) : ℚ) / 25 + 4 * (((#S - k : ℕ) : ℚ) ^ 2) / 25
      else 401 * (n : ℚ) ^ 2 / 20000 + 83 * (n : ℚ) * ((#S - k : ℕ) : ℚ) / 1000 + (((#S - k : ℕ) : ℚ) ^ 2) / 8)
    (d Sv : W → ℕ)
    (hsum_d : ∑ v ∈ S, d v = 2 * M)
    (hsum_Sv : ∑ v ∈ S, Sv v = ∑ v ∈ S, (d v) ^ 2)
    (hd0 : ∀ v ∈ S, d v = 0 → Sv v = 0)
    (hb1 : ∀ v ∈ S, 1 ≤ d v → d v ≤ #S - k →
      ((Sv v : ℚ) - (d v : ℚ) ^ 2) <
        (M : ℚ) - (if 10 * (#S - d v - k) ≤ n
          then (n : ℚ) ^ 2 / 50 + 2 * (n : ℚ) * ((#S - d v - k : ℕ) : ℚ) / 25 +
            4 * (((#S - d v - k : ℕ) : ℚ) ^ 2) / 25
          else 401 * (n : ℚ) ^ 2 / 20000 + 83 * (n : ℚ) * ((#S - d v - k : ℕ) : ℚ) / 1000 +
            (((#S - d v - k : ℕ) : ℚ) ^ 2) / 8) - (d v : ℚ) ^ 2)
    (hb2 : ∀ v ∈ S, #S - k < d v →
      ((Sv v : ℚ) - (d v : ℚ) ^ 2) <
        (((M : ℚ) - (n : ℚ) ^ 2 / 50) / ((#S - k : ℕ) : ℚ)) * (d v : ℚ) - (d v : ℚ) ^ 2) :
    False := by
  set N : ℚ := (#S : ℚ)
  set nq : ℚ := (n : ℚ)
  set kq : ℚ := (k : ℚ)
  set u : ℚ := ((#S - k : ℕ) : ℚ)
  set Mq : ℚ := (M : ℚ)
  have hu_eq : u = N - kq := by
    have h : (#S - k : ℕ) + k = #S := Nat.sub_add_cancel (by omega)
    have hz : ((#S - k : ℕ) : ℚ) + (k : ℚ) = (#S : ℚ) := by exact_mod_cast h
    linarith
  have hu_pos : (0 : ℚ) < u := by dsimp only [u]; exact Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℚ) < N := by dsimp only [N]; exact Nat.cast_pos.mpr (by omega)
  have hnq_ge12 : (12 : ℚ) ≤ nq := by dsimp only [nq]; exact_mod_cast hn12
  have hkq_lo : 2 * kq ≤ nq := by dsimp only [kq, nq]; exact_mod_cast hk_lo
  have hkq_hi : nq ≤ 2 * kq + 1 := by dsimp only [kq, nq]; exact_mod_cast hk_hi
  have hM_gt_q : nq ^ 2 / 50 < Mq := by
    have h1 : nq ^ 2 < 50 * Mq := by dsimp only [nq, Mq]; exact_mod_cast hM_gt
    linarith
  have hM_pos : (0 : ℚ) < Mq := by nlinarith only [hM_gt_q, hnq_ge12]
  set dbar : ℚ := 2 * Mq / N
  set p2 : ℚ := (Mq - nq ^ 2 / 50) / u
  have hdbar_pos : 0 < dbar := div_pos (by linarith) hN_pos
  -- Exhibit linear separator lam <= 0 for both pieces
  have hsep : ∃ lam : ℚ, lam ≤ 0 ∧
      (∀ x : ℚ, 0 ≤ x → x ≤ u →
        (10 * (u - x) ≤ nq →
          Mq - (nq ^ 2 / 50 + 2 * nq * (u - x) / 25 + 4 * (u - x) ^ 2 / 25) - x ^ 2 ≤
            lam * (x - dbar)) ∧
        (nq < 10 * (u - x) →
          Mq - (401 * nq ^ 2 / 20000 + 83 * nq * (u - x) / 1000 + (u - x) ^ 2 / 8) - x ^ 2 ≤
            lam * (x - dbar))) ∧
      (∀ x : ℚ, u ≤ x → p2 * x - x ^ 2 ≤ lam * (x - dbar)) := by
    by_cases hpiece : 10 * (#S - k) ≤ n
    · -- Branch 1: Piece 1 (10 * u <= n)
      rw [if_pos hpiece] at hM_le
      have hu_le10 : 10 * u ≤ nq := by dsimp only [u, nq]; exact_mod_cast hpiece
      set Q1 : ℚ := nq ^ 2 / 50 + 2 * nq * u / 25 + 4 * u ^ 2 / 25
      set p1 : ℚ := 2 * nq / 25 + 8 * u / 25
      have hu_lt_k : u < kq := by linarith only [hu_le10, hkq_hi, hnq_ge12]
      have hslack : 4 * u ^ 2 / (25 * N) ≤ dbar - p2 := by
        have hNu : N * u * (dbar - p2) = N * (nq ^ 2 / 50) - (kq - u) * Mq := by
          dsimp only [dbar, p2]
          have hNku : N = kq + u := by linarith
          field_simp [hN_pos.ne', hu_pos.ne']; rw [hNku]; ring
        have hgeF : N * (nq ^ 2 / 50) - (kq - u) * Q1 ≤ N * (nq ^ 2 / 50) - (kq - u) * Mq := by
          have : 0 ≤ kq - u := by linarith
          nlinarith only [this, hM_le]
        have hexp : N * (nq ^ 2 / 50) - (kq - u) * Q1 =
            4 * u ^ 3 / 25 + (nq - 2 * kq) * (2 * nq * u / 25 + 4 * u ^ 2 / 25) / 2 := by
          have hNku : N = kq + u := by linarith
          dsimp only [Q1]; rw [hNku]; ring
        have hrem : 0 ≤ (nq - 2 * kq) * (2 * nq * u / 25 + 4 * u ^ 2 / 25) / 2 :=
          div_nonneg (mul_nonneg (by linarith only [hkq_lo]) (by nlinarith only [hnq_ge12, hu_pos])) (by norm_num)
        have hNu_ge : 4 * u ^ 3 / 25 ≤ N * u * (dbar - p2) := by linarith only [hNu, hgeF, hexp, hrem]
        have hL : (N * u) * (4 * u ^ 2 / (25 * N)) = 4 * u ^ 3 / 25 := by field_simp [hN_pos.ne']
        have hNu_pos : 0 < N * u := mul_pos hN_pos hu_pos
        exact le_of_mul_le_mul_left (by linarith only [hNu_ge, hL]) hNu_pos
      have hp2_lt_dbar : p2 < dbar := by
        have hpos : 0 < 4 * u ^ 2 / (25 * N) := div_pos (by nlinarith only [hu_pos]) (by linarith only [hN_pos])
        linarith only [hslack, hpos]
      by_cases hdu : u < dbar
      · -- Subcase 1A: dbar > u
        refine ⟨p2 - 2 * dbar, by linarith only [hp2_lt_dbar, hdbar_pos], ?_, ?_⟩
        · intro x hx0 hxu
          refine ⟨fun _ => ?_, fun hbad => by linarith only [hx0, hu_le10, hbad]⟩
          have hP12 : (Mq - (nq ^ 2 / 50 + 2 * nq * (u - x) / 25 + 4 * (u - x) ^ 2 / 25) - x ^ 2) -
              (p2 * x - x ^ 2) = (u - x) * (4 * x / 25 - (Q1 - Mq) / u) := by
            dsimp only [Q1, p2]; field_simp [hu_pos.ne']; ring
          have hP12_le : (Mq - (nq ^ 2 / 50 + 2 * nq * (u - x) / 25 + 4 * (u - x) ^ 2 / 25) - x ^ 2) -
              (p2 * x - x ^ 2) ≤ 4 * x * (u - x) / 25 := by
            have h1 : 0 ≤ (u - x) * ((Q1 - Mq) / u) :=
              mul_nonneg (by linarith only [hxu]) (div_nonneg (by linarith only [hM_le]) hu_pos.le)
            nlinarith only [hP12, h1]
          have hP2_eq : p2 * x - x ^ 2 - (p2 - 2 * dbar) * (x - dbar) = -(x - dbar) ^ 2 - dbar * (dbar - p2) := by ring
          have hsq : -(x - dbar) ^ 2 + 4 * x * (u - x) / 25 =
              -29 / 25 * (x - (25 * dbar + 2 * u) / 29) ^ 2 + (4 * u ^ 2 - 100 * dbar * (dbar - u)) / 725 := by ring
          have hsq_le : -(x - dbar) ^ 2 + 4 * x * (u - x) / 25 ≤ 4 * u ^ 2 / 725 := by
            have h1 : 0 ≤ 29 / 25 * (x - (25 * dbar + 2 * u) / 29) ^ 2 := by positivity
            have h2 : 0 ≤ 100 * dbar * (dbar - u) := by nlinarith only [hdbar_pos, hdu]
            linarith only [hsq, h1, h2]
          have hN_le35 : N ≤ 3 * nq / 5 := by linarith only [hu_eq, hkq_lo, hu_le10]
          have hdbar_lb : nq ^ 2 / (25 * N) < dbar := by
            dsimp only [dbar]
            have hdiv := div_lt_div_of_pos_right (show nq ^ 2 / 25 < 2 * Mq by linarith only [hM_gt_q]) hN_pos
            have hL : (nq ^ 2 / 25) / N = nq ^ 2 / (25 * N) := by ring
            linarith only [hdiv, hL]
          have hprod : 4 * nq ^ 2 * u ^ 2 / (625 * N ^ 2) < dbar * (dbar - p2) := by
            have hA : 0 < nq ^ 2 / (25 * N) := div_pos (by nlinarith only [hnq_ge12]) (by linarith only [hN_pos])
            have hB : 0 < 4 * u ^ 2 / (25 * N) := div_pos (by nlinarith only [hu_pos]) (by linarith only [hN_pos])
            have h1 : (nq ^ 2 / (25 * N)) * (4 * u ^ 2 / (25 * N)) < dbar * (dbar - p2) := by
              nlinarith only [hdbar_lb, hslack, hA, hB]
            have hL : (nq ^ 2 / (25 * N)) * (4 * u ^ 2 / (25 * N)) = 4 * nq ^ 2 * u ^ 2 / (625 * N ^ 2) := by ring
            linarith only [h1, hL]
          have hcomp : 4 * u ^ 2 / 725 ≤ 4 * nq ^ 2 * u ^ 2 / (625 * N ^ 2) := by
            have hN2 : 25 * N ^ 2 ≤ 9 * nq ^ 2 := by nlinarith only [hN_le35, hN_pos, hnq_ge12]
            have hnum : 4 * u ^ 2 * (625 * N ^ 2) ≤ 725 * (4 * nq ^ 2 * u ^ 2) := by
              nlinarith only [hN2, hu_pos]
            have hden : (0 : ℚ) < 625 * N ^ 2 := by positivity
            have hdiv := div_le_div_of_nonneg_right hnum (show (0 : ℚ) ≤ 725 * (625 * N ^ 2) by positivity)
            have hL : 4 * u ^ 2 * (625 * N ^ 2) / (725 * (625 * N ^ 2)) = 4 * u ^ 2 / 725 := by
              field_simp [hN_pos.ne']
            have hR : 725 * (4 * nq ^ 2 * u ^ 2) / (725 * (625 * N ^ 2)) = 4 * nq ^ 2 * u ^ 2 / (625 * N ^ 2) := by
              field_simp [hN_pos.ne']
            linarith only [hdiv, hL, hR]
          linarith only [hP12_le, hP2_eq, hsq_le, hprod, hcomp]
        · intro x _
          have hP2_eq : p2 * x - x ^ 2 - (p2 - 2 * dbar) * (x - dbar) = -(x - dbar) ^ 2 - dbar * (dbar - p2) := by ring
          have h1 : 0 ≤ (x - dbar) ^ 2 := sq_nonneg _
          have h2 : 0 ≤ dbar * (dbar - p2) := by nlinarith only [hdbar_pos, hp2_lt_dbar]
          linarith only [hP2_eq, h1, h2]
      · push Not at hdu
        by_cases hB1 : 58 * dbar / 25 ≤ p1
        · -- Subcase 1B1: lam = 0
          refine ⟨0, le_refl 0, ?_, ?_⟩
          · intro x hx0 _
            refine ⟨fun _ => ?_, fun hbad => by linarith only [hx0, hu_le10, hbad]⟩
            have hM_b : Mq ≤ 25 * N * p1 / 116 := by
              dsimp only [dbar] at hB1
              have h1 := mul_le_mul_of_nonneg_left hB1 hN_pos.le
              have hL : N * (58 * (2 * Mq / N) / 25) = 116 * Mq / 25 := by field_simp [hN_pos.ne']; ring
              linarith only [h1, hL]
            have hN_half : N ≤ nq / 2 + u := by linarith only [hu_eq, hkq_lo]
            have hp1_pos : 0 < p1 := by dsimp only [p1]; linarith only [hnq_ge12, hu_pos]
            have hsq : Mq - (nq ^ 2 / 50 + 2 * nq * (u - x) / 25 + 4 * (u - x) ^ 2 / 25) - x ^ 2 =
                -29 / 25 * (x - 25 * p1 / 58) ^ 2 + (Mq - Q1) + 25 * p1 ^ 2 / 116 := by
              dsimp only [Q1, p1]; ring
            have hsq0 : 0 ≤ 29 / 25 * (x - 25 * p1 / 58) ^ 2 := by positivity
            have hcomp : 25 * p1 * (nq / 2 + u + p1) / 116 - Q1 =
                -(58 * nq ^ 2 + 100 * nq * u + 400 * u ^ 2) / 5800 := by
              dsimp only [p1, Q1]; ring
            have hneg : 25 * p1 * (nq / 2 + u + p1) / 116 - Q1 ≤ 0 := by
              have : 0 ≤ (58 * nq ^ 2 + 100 * nq * u + 400 * u ^ 2) / 5800 := by positivity
              linarith only [hcomp, this]
            have hstep : Mq - Q1 + 25 * p1 ^ 2 / 116 ≤ 25 * p1 * (nq / 2 + u + p1) / 116 - Q1 := by
              have : 25 * N * p1 / 116 ≤ 25 * (nq / 2 + u) * p1 / 116 := by nlinarith only [hN_half, hp1_pos]
              linarith only [hM_b, this]
            simp only [zero_mul]
            linarith only [hsq, hsq0, hneg, hstep]
          · intro x hux
            simp only [zero_mul]
            have h1 : p2 * x - x ^ 2 = x * (p2 - x) := by ring
            have h2 : p2 - x ≤ 0 := by linarith only [hp2_lt_dbar, hdu, hux]
            have h3 : 0 ≤ x := by linarith only [hu_pos, hux]
            nlinarith only [h1, h2, h3]
        · push Not at hB1
          obtain ⟨lam, hlam, h1, h2⟩ := piece1_sep_B2 hnq_ge12 hkq_lo hkq_hi hu_eq hu_pos hu_le10 hN_pos hM_le hdu hB1
          exact ⟨lam, hlam, fun x hx0 hxu => ⟨fun _ => h1 x hx0 hxu, fun hbad => by linarith only [hx0, hu_le10, hbad]⟩, h2⟩
    · -- Branch 2: Piece 2 (10 * u > n)
      rw [if_neg hpiece] at hM_le
      have hu_gt10 : nq < 10 * u := by dsimp only [u, nq]; exact_mod_cast (show n < 10 * (#S - k) by omega)
      have hu_ge10p1 : nq + 1 ≤ 10 * u := by dsimp only [u, nq]; exact_mod_cast (show n + 1 ≤ 10 * (#S - k) by omega)
      set Q2 : ℚ := 401 * nq ^ 2 / 20000 + 83 * nq * u / 1000 + u ^ 2 / 8
      set p1 : ℚ := 83 * nq / 1000 + u / 4
      -- Step 2.0: dbar <= u unconditionally in Piece 2
      have hdu : dbar ≤ u := by
        set rq : ℚ := nq - 2 * kq
        set T : ℚ := 10 * u - nq
        have hrq1 : rq ≤ 1 := by dsimp only [rq]; linarith only [hkq_hi]
        have hT1 : 1 ≤ T := by dsimp only [T]; linarith only [hu_ge10p1]
        have hN_r : N = (nq - rq) / 2 + (nq + T) / 10 := by dsimp only [rq, T]; linarith only [hu_eq]
        have hu_T : u = (nq + T) / 10 := by dsimp only [T]; ring
        have hexp : 20000 * (u * N - 2 * Q2) = 16 * nq ^ 2 + 968 * nq * T + 150 * T ^ 2 - 1000 * rq * (nq + T) := by
          dsimp only [Q2]; rw [hN_r, hu_T]; ring
        have hpos : 0 < 20000 * (u * N - 2 * Q2) := by
          have hr_b : 1000 * rq * (nq + T) ≤ 1000 * (nq + T) := by nlinarith only [hrq1, hnq_ge12, hT1]
          have h1 : 16 * nq ^ 2 + 968 * nq * T + 150 * T ^ 2 - 1000 * (nq + T) =
              16 * nq * (nq - 12) + (968 * T - 808) * (nq - 12) + 150 * T ^ 2 + 10616 * T - 9696 := by ring
          have h2 : 0 ≤ 16 * nq * (nq - 12) := by nlinarith only [hnq_ge12]
          have h3 : 0 ≤ (968 * T - 808) * (nq - 12) := by nlinarith only [hT1, hnq_ge12]
          have h4 : 0 < 150 * T ^ 2 + 10616 * T - 9696 := by nlinarith only [hT1]
          linarith only [hexp, hr_b, h1, h2, h3, h4]
        have h2M : 2 * Mq ≤ u * N := by linarith only [hM_le, hpos]
        dsimp only [dbar]
        exact (div_le_iff₀ hN_pos).mpr h2M
      -- Positivity of dbar - p2 in Piece 2
      have hp2_lt_dbar : p2 < dbar := by
        have hNu : N * u * (dbar - p2) = N * (nq ^ 2 / 50) - (kq - u) * Mq := by
          dsimp only [dbar, p2]
          have hNku : N = kq + u := by linarith
          field_simp [hN_pos.ne', hu_pos.ne']; rw [hNku]; ring
        have hNu_pos : 0 < N * u := mul_pos hN_pos hu_pos
        have hrhs_pos : 0 < N * (nq ^ 2 / 50) - (kq - u) * Mq := by
          by_cases huk : u < kq
          · have hgeF : N * (nq ^ 2 / 50) - (kq - u) * Q2 ≤ N * (nq ^ 2 / 50) - (kq - u) * Mq := by
              have : 0 ≤ kq - u := by linarith
              nlinarith only [this, hM_le]
            set t : ℚ := u - nq / 10
            have ht_pos : 0 < t := by dsimp only [t]; linarith only [hu_gt10]
            have hexp : N * (nq ^ 2 / 50) - (kq - u) * Q2 =
                nq ^ 3 / 6250 + 4 * nq ^ 2 * t / 625 + 29 * nq * t ^ 2 / 500 + t ^ 3 / 8 +
                  (nq - 2 * kq) * (Q2 - nq ^ 2 / 50) / 2 := by
              have hNku : N = kq + u := by linarith
              have hu_t : u = nq / 10 + t := by dsimp only [t]; ring
              rw [hNku]; dsimp only [Q2]; rw [hu_t]; ring
            have hrem : 0 ≤ (nq - 2 * kq) * (Q2 - nq ^ 2 / 50) / 2 := by
              have hQ2_gt : nq ^ 2 / 50 ≤ Q2 := by dsimp only [Q2]; nlinarith only [hnq_ge12, hu_pos]
              nlinarith only [hkq_lo, hQ2_gt]
            have hmain : 0 < nq ^ 3 / 6250 + 4 * nq ^ 2 * t / 625 + 29 * nq * t ^ 2 / 500 + t ^ 3 / 8 := by
              positivity
            linarith only [hgeF, hexp, hrem, hmain]
          · push Not at huk
            have h1 : 0 ≤ (u - kq) * Mq := mul_nonneg (by linarith only [huk]) hM_pos.le
            have h2 : 0 < N * (nq ^ 2 / 50) := mul_pos hN_pos (by nlinarith only [hnq_ge12])
            linarith only [h1, h2]
        nlinarith only [hNu, hNu_pos, hrhs_pos]
      by_cases hB1 : 9 * dbar / 4 ≤ p1
      · -- Subcase 2B1: lam = 0
        refine ⟨0, le_refl 0, ?_, ?_⟩
        · intro x _ _
          have hM_b : Mq ≤ 2 * N * p1 / 9 := by
            dsimp only [dbar] at hB1
            have h1 := mul_le_mul_of_nonneg_left hB1 hN_pos.le
            have hL : N * (9 * (2 * Mq / N) / 4) = 9 * Mq / 2 := by field_simp [hN_pos.ne']; ring
            linarith only [h1, hL]
          have hN_half : N ≤ nq / 2 + u := by linarith only [hu_eq, hkq_lo]
          have hp1_pos : 0 < p1 := by dsimp only [p1]; linarith only [hnq_ge12, hu_pos]
          have hQ2_ub : Mq - (401 * nq ^ 2 / 20000 + 83 * nq * (u - x) / 1000 + (u - x) ^ 2 / 8) - x ^ 2 ≤
              -nq ^ 2 / 108 := by
            have hsq : Mq - (401 * nq ^ 2 / 20000 + 83 * nq * (u - x) / 1000 + (u - x) ^ 2 / 8) - x ^ 2 =
                -9 / 8 * (x - 4 * p1 / 9) ^ 2 + (Mq - Q2) + 2 * p1 ^ 2 / 9 := by
              dsimp only [Q2, p1]; ring
            have hsq0 : 0 ≤ 9 / 8 * (x - 4 * p1 / 9) ^ 2 := by positivity
            have hcomp : 2 * p1 * (nq / 2 + u + p1) / 9 - Q2 =
                -(83672 * nq ^ 2 + 248000 * nq * u + 500000 * u ^ 2) / 9000000 := by
              dsimp only [p1, Q2]; ring
            have hstep : Mq - Q2 + 2 * p1 ^ 2 / 9 ≤ 2 * p1 * (nq / 2 + u + p1) / 9 - Q2 := by
              have : 2 * N * p1 / 9 ≤ 2 * (nq / 2 + u) * p1 / 9 := by nlinarith only [hN_half, hp1_pos]
              linarith only [hM_b, this]
            have hbd : -(83672 * nq ^ 2 + 248000 * nq * u + 500000 * u ^ 2) / 9000000 ≤ -nq ^ 2 / 108 := by
              nlinarith only [hnq_ge12, hu_pos]
            linarith only [hsq, hsq0, hcomp, hstep, hbd]
          refine ⟨fun h10 => ?_, fun _ => by simp only [zero_mul]; nlinarith only [hQ2_ub, hnq_ge12]⟩
          simp only [zero_mul]
          have hdiff : (401 * nq ^ 2 / 20000 + 83 * nq * (u - x) / 1000 + (u - x) ^ 2 / 8) -
              (nq ^ 2 / 50 + 2 * nq * (u - x) / 25 + 4 * (u - x) ^ 2 / 25) =
              (16 * nq ^ 2 - (70 * (u - x) - 3 * nq) ^ 2) / 140000 := by ring
          have hsq0 : 0 ≤ (70 * (u - x) - 3 * nq) ^ 2 := sq_nonneg _
          have hgap : (401 * nq ^ 2 / 20000 + 83 * nq * (u - x) / 1000 + (u - x) ^ 2 / 8) -
              (nq ^ 2 / 50 + 2 * nq * (u - x) / 25 + 4 * (u - x) ^ 2 / 25) ≤ nq ^ 2 / 8750 := by
            linarith only [hdiff, hsq0]
          nlinarith only [hQ2_ub, hgap, hnq_ge12]
        · intro x hux
          simp only [zero_mul]
          have h1 : p2 * x - x ^ 2 = x * (p2 - x) := by ring
          have h2 : p2 - x ≤ 0 := by linarith only [hp2_lt_dbar, hdu, hux]
          have h3 : 0 ≤ x := by linarith only [hu_pos, hux]
          nlinarith only [h1, h2, h3]
      · push Not at hB1
        exact piece2_sep_B2 hnq_ge12 hkq_lo hkq_hi hu_eq hu_gt10 hN_pos hM_le hdu hB1
  -- Sum over v ∈ S to derive contradiction (strict at some v0 with d v0 >= 1)
  obtain ⟨lam, hlam0, hP1_le, hP2_le⟩ := hsep
  have hex_pos : ∃ v0 ∈ S, 1 ≤ d v0 := by
    by_contra hall0
    push Not at hall0
    have hzero : ∑ v ∈ S, d v = 0 := Finset.sum_eq_zero (fun v hv => by have := hall0 v hv; omega)
    have hM0 : M = 0 := by omega
    rw [hM0] at hM_gt; omega
  obtain ⟨v0, hv0S, hv0_pos⟩ := hex_pos
  have hsub_cast : ∀ x : ℕ, x ≤ #S - k → ((#S - x - k : ℕ) : ℚ) = u - (x : ℚ) := by
    intro x hx
    have hnat : (#S - x - k) + x = #S - k := by omega
    have hq : ((#S - x - k : ℕ) : ℚ) + (x : ℚ) = u := by dsimp only [u]; exact_mod_cast hnat
    linarith
  have hbound_pos : ∀ v ∈ S, 1 ≤ d v → ((Sv v : ℚ) - (d v : ℚ) ^ 2) < lam * ((d v : ℚ) - dbar) := by
    intro v hv hdv1
    by_cases hdv_u : d v ≤ #S - k
    · have h1 := hb1 v hv hdv1 hdv_u
      have hsc := hsub_cast (d v) hdv_u
      have hsepv := hP1_le (d v : ℚ) (Nat.cast_nonneg _) (by dsimp only [u]; exact_mod_cast hdv_u)
      by_cases hp : 10 * (#S - d v - k) ≤ n
      · rw [if_pos hp] at h1
        rw [hsc] at h1
        have hpq : 10 * (u - (d v : ℚ)) ≤ nq := by
          rw [← hsc]; dsimp only [nq]; exact_mod_cast hp
        linarith only [h1, hsepv.1 hpq]
      · rw [if_neg hp] at h1
        rw [hsc] at h1
        have hpq : nq < 10 * (u - (d v : ℚ)) := by
          rw [← hsc]; dsimp only [nq]; exact_mod_cast (show n < 10 * (#S - d v - k) by omega)
        linarith only [h1, hsepv.2 hpq]
    · have h1 := hb2 v hv (by omega)
      have h2 := hP2_le (d v : ℚ) (by dsimp only [u]; exact_mod_cast (show #S - k ≤ d v by omega))
      dsimp only [p2] at h2; linarith only [h1, h2]
  have hle_all : ∀ v ∈ S, ((Sv v : ℚ) - (d v : ℚ) ^ 2) ≤ lam * ((d v : ℚ) - dbar) := by
    intro v hv
    by_cases hdv0 : d v = 0
    · rw [hd0 v hv hdv0, hdv0]; simp
      exact mul_nonpos_of_nonpos_of_nonneg hlam0 hdbar_pos.le
    · exact (hbound_pos v hv (by omega)).le
  have hsum_lt : ∑ v ∈ S, ((Sv v : ℚ) - (d v : ℚ) ^ 2) < ∑ v ∈ S, lam * ((d v : ℚ) - dbar) :=
    Finset.sum_lt_sum hle_all ⟨v0, hv0S, hbound_pos v0 hv0S hv0_pos⟩
  have hLHS0 : ∑ v ∈ S, ((Sv v : ℚ) - (d v : ℚ) ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ v ∈ S, (Sv v : ℚ)) = ((∑ v ∈ S, Sv v : ℕ) : ℚ) := by simp
    have h2 : (∑ v ∈ S, (d v : ℚ) ^ 2) = ((∑ v ∈ S, (d v) ^ 2 : ℕ) : ℚ) := by simp
    rw [h1, h2, hsum_Sv]; ring
  have hRHS0 : ∑ v ∈ S, lam * ((d v : ℚ) - dbar) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have h1 : (∑ v ∈ S, (d v : ℚ)) = ((∑ v ∈ S, d v : ℕ) : ℚ) := by simp
    rw [h1, hsum_d]
    have h2 : ((2 * M : ℕ) : ℚ) = 2 * Mq := by push_cast; rfl
    have h3 : ((#S : ℕ) : ℚ) = N := rfl
    rw [h2, h3]; dsimp only [dbar]; field_simp [hN_pos.ne']; ring
  linarith

/-- Theorem 1 (Master 2-piece potential lower bound on all induced subgraphs of size `N in [k, n]`). -/
theorem induce_edgeSet_gt_twoPiece {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (S : Finset V) (hSk : Fintype.card V / 2 ≤ #S) :
    (if 10 * (#S - Fintype.card V / 2) ≤ Fintype.card V
      then (Fintype.card V : ℚ) ^ 2 / 50 +
        2 * (Fintype.card V : ℚ) * ((#S - Fintype.card V / 2 : ℕ) : ℚ) / 25 +
        4 * (((#S - Fintype.card V / 2 : ℕ) : ℚ) ^ 2) / 25
      else 401 * (Fintype.card V : ℚ) ^ 2 / 20000 +
        83 * (Fintype.card V : ℚ) * ((#S - Fintype.card V / 2 : ℕ) : ℚ) / 1000 +
        (((#S - Fintype.card V / 2 : ℕ) : ℚ) ^ 2) / 8) <
      ((G.induce (S : Set V)).edgeSet.ncard : ℚ) := by
  classical
  set n := Fintype.card V
  set k := n / 2
  have hn12 : 12 ≤ n := twelve_le_card G hTF hH
  have hk_lo : 2 * k ≤ n := by omega
  have hk_hi : n ≤ 2 * k + 1 := by omega
  suffices hind : ∀ N : ℕ, k ≤ N → N ≤ n →
      ∀ S : Finset V, #S = N →
        (if 10 * (N - k) ≤ n
          then (n : ℚ) ^ 2 / 50 + 2 * (n : ℚ) * ((N - k : ℕ) : ℚ) / 25 + 4 * (((N - k : ℕ) : ℚ) ^ 2) / 25
          else 401 * (n : ℚ) ^ 2 / 20000 + 83 * (n : ℚ) * ((N - k : ℕ) : ℚ) / 1000 + (((N - k : ℕ) : ℚ) ^ 2) / 8) <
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
      rw [if_pos (by omega)]
      simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_div, add_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      linarith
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
            (M : ℚ) - (if 10 * (#S - d v - k) ≤ n
              then (n : ℚ) ^ 2 / 50 + 2 * (n : ℚ) * ((#S - d v - k : ℕ) : ℚ) / 25 +
                4 * (((#S - d v - k : ℕ) : ℚ) ^ 2) / 25
              else 401 * (n : ℚ) ^ 2 / 20000 + 83 * (n : ℚ) * ((#S - d v - k : ℕ) : ℚ) / 1000 +
                (((#S - d v - k : ℕ) : ℚ) ^ 2) / 8) - (d v : ℚ) ^ 2 := by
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
      exact two_piece_step_contra S hn12 hk_lo hk_hi (by omega) (by omega) hM_gt
        (by rw [hSN]; exact hle) d Sv hsum_d hsum_Sv hd0 hb1 hb2

/-- Corollary 1: Improved global edge lower bound `58 * n^2 < 625 * e(G)` (e/n^2 > 0.0928). -/
theorem six_hundred_twenty_five_mul_edges_gt {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    58 * Fintype.card V ^ 2 < 625 * G.edgeSet.ncard := by
  classical
  set n := Fintype.card V
  have hn12 : 12 ≤ n := twelve_le_card G hTF hH
  have hfull := induce_edgeSet_gt_twoPiece G hTF hH Finset.univ (by simp; omega)
  have hedge_univ : (G.induce ((Finset.univ : Finset V) : Set V)).edgeSet.ncard = G.edgeSet.ncard := by
    have h1 := two_mul_induce_edgeSet_ncard G (Finset.univ : Finset V)
    have h2 : 2 * G.edgeSet.ncard = ∑ u : V, #((Finset.univ : Finset V).filter (G.Adj u)) := by
      have hcard : G.edgeSet.ncard = #G.edgeFinset := by rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
      rw [hcard, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
      apply Finset.sum_congr rfl; intro u _
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
      congr 1; ext v; simp
    omega
  rw [hedge_univ] at hfull
  have hcard_u : (#(Finset.univ : Finset V) - n / 2) = n - n / 2 := by simp [n]
  rw [hcard_u, if_neg (by omega)] at hfull
  have hu_ge_half : (n : ℚ) / 2 ≤ ((n - n / 2 : ℕ) : ℚ) := by
    have h1 : n ≤ 2 * (n - n / 2) := by omega
    have h2 : (n : ℚ) ≤ 2 * ((n - n / 2 : ℕ) : ℚ) := by exact_mod_cast h1
    linarith
  have hQ2_ge : 58 * (n : ℚ) ^ 2 / 625 ≤
      401 * (n : ℚ) ^ 2 / 20000 + 83 * (n : ℚ) * ((n - n / 2 : ℕ) : ℚ) / 1000 +
      (((n - n / 2 : ℕ) : ℚ) ^ 2) / 8 := by
    have hnq : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    nlinarith only [hu_ge_half, hnq]
  have hq : 58 * (n : ℚ) ^ 2 < 625 * (G.edgeSet.ncard : ℚ) := by linarith
  exact_mod_cast hq

end TwoPiecePotential

end OMA.R_Erdos128_erdos_128_R2_H3_R1

/-!
An additional degree-moment consequence of iskamag's two-piece potential,
PR #10355. The potential itself is reused with its original credit.
This strengthens a necessary condition for a counterexample, not the conjecture.
-/

namespace Erdos128DensityIncrement
open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R2
open OMA.R_Erdos128_erdos_128_R2_H3_R1

set_option maxHeartbeats 1000000 in
theorem counterexample_density_polynomial {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    5625 * G.edgeSet.ncard ^ 2 + 116 * Fintype.card V ^ 4 <
      1770 * Fintype.card V ^ 2 * G.edgeSet.ncard := by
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
  have hper : ∀ v, (Sv v : ℚ) < (m : ℚ) - 58 * (n : ℚ)^2 / 625 +
      26 * (n : ℚ) * (d v : ℚ) / 125 - (d v : ℚ)^2 / 8 := by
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
    have hp := induce_edgeSet_gt_twoPiece G hTF hH R hsize
    change (if 10 * (#R - n / 2) ≤ n then _ else _) < _ at hp
    rw [if_neg (by omega)] at hp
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
    have hpot : 401 * (n : ℚ)^2 / 20000 + 83 * (n : ℚ) *
        ((n : ℚ) / 2 - (d v : ℚ)) / 1000 + ((n : ℚ) / 2 - (d v : ℚ))^2 / 8 ≤
        401 * (n : ℚ)^2 / 20000 + 83 * (n : ℚ) * t / 1000 + t^2 / 8 := by
      nlinarith
    change 401 * (n : ℚ)^2 / 20000 + 83 * (n : ℚ) * t / 1000 + t^2 / 8 < _ at hp
    nlinarith [hp, heq, hpot]
  have hsum_dq : (∑ v, (d v : ℚ)) = 2 * (m : ℚ) := by exact_mod_cast hsum_d
  have hsum_Svq : (∑ v, (Sv v : ℚ)) = ∑ v, (d v : ℚ)^2 := by
    exact_mod_cast hsum_Sv
  have hne : (Finset.univ : Finset V).Nonempty := by
    apply Finset.card_pos.mp
    simpa [n] using (show 0 < n by omega)
  have htotal := Finset.sum_lt_sum_of_nonempty hne (fun v _ => hper v)
  have hsumR : (∑ v, ((m : ℚ) - 58 * (n : ℚ)^2 / 625 +
      26 * (n : ℚ) * (d v : ℚ) / 125 - (d v : ℚ)^2 / 8)) =
      (n : ℚ) * ((m : ℚ) - 58 * (n : ℚ)^2 / 625) +
      52 * (n : ℚ) * (m : ℚ) / 125 - (∑ v, (d v : ℚ)^2) / 8 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.sum_div, ← Finset.mul_sum, hsum_dq, ← Finset.sum_div]
    dsimp [n]
    ring
  rw [hsum_Svq, hsumR] at htotal
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V))
    (f := fun v => (d v : ℚ))
  rw [hsum_dq, Finset.card_univ] at hcs
  change (2 * (m : ℚ))^2 ≤ (n : ℚ) * ∑ v, (d v : ℚ)^2 at hcs
  have hmul := mul_lt_mul_of_pos_left htotal hn
  have hfinal : 5625 * (m : ℚ)^2 + 116 * (n : ℚ)^4 <
      1770 * (n : ℚ)^2 * (m : ℚ) := by nlinarith [hcs, hmul]
  exact_mod_cast hfinal

/-- Exact lower root of the degree-moment polynomial. -/
theorem counterexample_density_sqrt {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    ((59 - Real.sqrt 581) / 375) * (Fintype.card V : ℝ)^2 < G.edgeSet.ncard := by
  let n : ℝ := Fintype.card V
  let m : ℝ := G.edgeSet.ncard
  have hp : 5625 * m^2 + 116 * n^4 < 1770 * n^2 * m := by
    dsimp [m, n]
    exact_mod_cast counterexample_density_polynomial G hTF hH
  have hs : (Real.sqrt 581)^2 = 581 := Real.sq_sqrt (by norm_num)
  have hr : 0 ≤ Real.sqrt 581 * n^2 := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hsprod : (Real.sqrt 581 * n^2)^2 = 581 * n^4 := by
    rw [mul_pow, hs]
    ring
  by_contra h
  have hge : Real.sqrt 581 * n^2 ≤ 59 * n^2 - 375 * m := by
    change ¬ ((59 - Real.sqrt 581) / 375) * n^2 < m at h
    push Not at h
    nlinarith
  have hprod := mul_nonneg
    (show 0 ≤ (59 * n^2 - 375 * m) - Real.sqrt 581 * n^2 by linarith)
    (show 0 ≤ (59 * n^2 - 375 * m) + Real.sqrt 581 * n^2 by linarith)
  nlinarith [hsprod, hprod]

/-- The sparse-half conclusion throughout the exact algebraic density range. -/
theorem sparse_half_of_density_le_root {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (he : (G.edgeSet.ncard : ℝ) ≤
      ((59 - Real.sqrt 581) / 375) * (Fintype.card V : ℝ)^2) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  by_contra! h
  exact (not_lt_of_ge he) (counterexample_density_sqrt G hTF h)

/-- A fully quantified sparse-half theorem for edge density at most 0.09305.
This is a subcase of Erdős 128, not the entire conjecture. -/
theorem sparse_half_of_density_le_1861_20000 {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (he : 20000 * G.edgeSet.ncard ≤ 1861 * Fintype.card V ^ 2) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  by_contra! h
  have hH : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2 := by
    intro S hS
    exact h S hS
  let n : ℚ := Fintype.card V
  let m : ℚ := G.edgeSet.ncard
  have hp : 5625 * m^2 + 116 * n^4 < 1770 * n^2 * m := by
    dsimp [m, n]
    exact_mod_cast counterexample_density_polynomial G hTF hH
  have hm : 20000 * m ≤ 1861 * n^2 := by
    dsimp [m, n]
    exact_mod_cast he
  have hA : 0 ≤ n^2 := sq_nonneg _
  have hf : 0 ≤ 1770 * n^2 - 5625 * (m + 1861 * n^2 / 20000) := by linarith
  have hprod := mul_nonneg
    (show 0 ≤ 1861 * n^2 / 20000 - m by linarith) hf
  nlinarith [hprod, sq_nonneg (n^2)]

end Erdos128DensityIncrement

#print axioms Erdos128DensityIncrement.counterexample_density_polynomial
#print axioms Erdos128DensityIncrement.counterexample_density_sqrt
#print axioms Erdos128DensityIncrement.sparse_half_of_density_le_root
#print axioms Erdos128DensityIncrement.sparse_half_of_density_le_1861_20000
