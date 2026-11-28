import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
An explicit ten-strategy certificate for the 13-vertex Vega graph.
This is a LOCAL sufficient condition: all five central weights are at least 1/6.
It does not prove the universal weighted Vega claim or Erdős 128.
The strategy family develops the C5-averaging idea in @alsa67's desk notes
#45474 and #42095; the exact region and certificate below were derived here.
Vertex order: Sum.inl 0..4 followed by Sum.inr 0..7 in the site's H1.
-/

namespace VegaLocal

def edgeCost (s : Fin 13 → ℝ) : ℝ :=
  s 0 * s 2 +
  s 0 * s 3 +
  s 0 * s 5 +
  s 0 * s 8 +
  s 1 * s 3 +
  s 1 * s 4 +
  s 1 * s 5 +
  s 1 * s 8 +
  s 2 * s 4 +
  s 2 * s 6 +
  s 2 * s 9 +
  s 3 * s 6 +
  s 3 * s 9 +
  s 4 * s 7 +
  s 4 * s 10 +
  s 5 * s 6 +
  s 5 * s 10 +
  s 5 * s 11 +
  s 6 * s 7 +
  s 6 * s 12 +
  s 7 * s 8 +
  s 7 * s 11 +
  s 8 * s 9 +
  s 8 * s 12 +
  s 9 * s 10 +
  s 9 * s 11 +
  s 10 * s 12 +
  s 11 * s 12

noncomputable def half (k : Fin 10) (w : Fin 13 → ℝ) : Fin 13 → ℝ :=
  ![
    ![w 0, w 1, (1 / 2 - (w 0 + w 1 + w 6 + w 7 + w 9 + w 10 + w 11 + w 12)), 0, 0, 0, w 6, w 7, 0, w 9, w 10, w 11, w 12],
    ![w 0, w 1, 0, 0, (1 / 2 - (w 0 + w 1 + w 6 + w 7 + w 9 + w 10 + w 11 + w 12)), 0, w 6, w 7, 0, w 9, w 10, w 11, w 12],
    ![w 0, (1 / 2 - (w 0 + w 4 + w 6 + w 9 + w 11 + w 12)), 0, 0, w 4, 0, w 6, 0, 0, w 9, 0, w 11, w 12],
    ![w 0, 0, 0, (1 / 2 - (w 0 + w 4 + w 6 + w 9 + w 11 + w 12)), w 4, 0, w 6, 0, 0, w 9, 0, w 11, w 12],
    ![(1 / 2 - (w 1 + w 2 + w 7 + w 10 + w 11 + w 12)), w 1, w 2, 0, 0, 0, 0, w 7, 0, 0, w 10, w 11, w 12],
    ![0, w 1, w 2, (1 / 2 - (w 1 + w 2 + w 7 + w 10 + w 11 + w 12)), 0, 0, 0, w 7, 0, 0, w 10, w 11, w 12],
    ![0, (1 / 2 - (w 2 + w 3 + w 5 + w 7 + w 8 + w 10 + w 11 + w 12)), w 2, w 3, 0, w 5, 0, w 7, w 8, 0, w 10, w 11, w 12],
    ![0, 0, w 2, w 3, (1 / 2 - (w 2 + w 3 + w 5 + w 7 + w 8 + w 10 + w 11 + w 12)), w 5, 0, w 7, w 8, 0, w 10, w 11, w 12],
    ![(1 / 2 - (w 3 + w 4 + w 5 + w 8 + w 11 + w 12)), 0, 0, w 3, w 4, w 5, 0, 0, w 8, 0, 0, w 11, w 12],
    ![0, 0, (1 / 2 - (w 3 + w 4 + w 5 + w 8 + w 11 + w 12)), w 3, w 4, w 5, 0, 0, w 8, 0, 0, w 11, w 12]
  ] k

set_option maxHeartbeats 2000000 in
theorem local_sparse_half (w : Fin 13 → ℝ)
    (hw : ∀ v, 0 ≤ w v) (hsum : ∑ v, w v = 1)
    (hc : ∀ i : Fin 5, (1 / 6 : ℝ) ≤ w (i.castAdd 8)) :
    ∃ s : Fin 13 → ℝ, (∀ v, 0 ≤ s v ∧ s v ≤ w v) ∧
      (∑ v, s v) = 1 / 2 ∧ 50 * edgeCost s ≤ 1 := by
  have hw0 := hw (0 : Fin 13)
  have hw1 := hw (1 : Fin 13)
  have hw2 := hw (2 : Fin 13)
  have hw3 := hw (3 : Fin 13)
  have hw4 := hw (4 : Fin 13)
  have hw5 := hw (5 : Fin 13)
  have hw6 := hw (6 : Fin 13)
  have hw7 := hw (7 : Fin 13)
  have hw8 := hw (8 : Fin 13)
  have hw9 := hw (9 : Fin 13)
  have hw10 := hw (10 : Fin 13)
  have hw11 := hw (11 : Fin 13)
  have hw12 := hw (12 : Fin 13)
  have hc0 : (1 / 6 : ℝ) ≤ w 0 := by simpa using hc (0 : Fin 5)
  have hc1 : (1 / 6 : ℝ) ≤ w 1 := by simpa using hc (1 : Fin 5)
  have hc2 : (1 / 6 : ℝ) ≤ w 2 := by simpa using hc (2 : Fin 5)
  have hc3 : (1 / 6 : ℝ) ≤ w 3 := by simpa using hc (3 : Fin 5)
  have hc4 : (1 / 6 : ℝ) ≤ w 4 := by simpa using hc (4 : Fin 5)
  have hs : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hsum
  have h4 : w 4 = 1 - (w 0 + w 1 + w 2 + w 3 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12) := by linarith
  have hfeasible : ∀ k v, 0 ≤ half k w v ∧ half k w v ≤ w v := by
    intro k v
    fin_cases k <;> fin_cases v <;> norm_num [half] <;> (try constructor) <;> linarith!
  have hmass : ∀ k, (∑ v, half k w v) = 1 / 2 := by
    intro k
    fin_cases k <;> norm_num [half, Fin.sum_univ_succ] <;> ring
  let B := w 7 + w 10
  let C := w 11 + w 12
  let T := w 5 + w 6 + w 8 + w 9
  let x0 := w 0 + w 6 + w 9 - (1 - B - C) / 5
  let x1 := w 1 - (1 - B - C) / 5
  let x2 := w 2 - (1 - B - C) / 5
  let x3 := w 3 + w 5 + w 8 - (1 - B - C) / 5
  let x4 := -x0 - x1 - x2 - x3
  let L := x0 / 5 + 3 * x1 / 10 + 3 * x2 / 10 + x3 / 5
  let Q := ((x0 + x1)^2 + (x0 + x4)^2 + (x1 + x2)^2 +
    (x2 + x3)^2 + (x3 + x4)^2) / 10
  let D := (w 11 - w 12)^2 / 4 +
    3 * (w 10 * w 11 + w 12 * w 7) / 5 +
    (w 10 * w 6 + w 10 * w 8 + w 5 * w 7 + w 7 * w 9) / 5 +
    2 * (w 11 * w 6 + w 11 * w 8 + w 12 * w 5 + w 12 * w 9) / 5
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hsmall : B + C + T ≤ 1 / 6 := by dsimp [B, C, T]; linarith
  have hcoefB : 0 ≤ 1 / 25 + L - T / 5 := by
    dsimp [L, x0, x1, x2, x3, B, C, T]
    linarith
  have hcoefC : 0 ≤ 7 / 50 - 16 * B / 25 - 37 * C / 100 - 2 * T / 5 := by linarith
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hid : (1 / 50 : ℝ) - (∑ k, edgeCost (half k w)) / 10 =
      Q + 2 * B^2 / 25 + B * (1 / 25 + L - T / 5) +
        C * (7 / 50 - 16 * B / 25 - 37 * C / 100 - 2 * T / 5) + D := by
    norm_num [half, edgeCost, Fin.sum_univ_succ]
    dsimp [Q, L, x4, x0, x1, x2, x3, B, C, T, D]
    rw [h4]
    ring
  have havg : (∑ k, edgeCost (half k w)) ≤ (1 / 5 : ℝ) := by
    have hnn : 0 ≤ Q + 2 * B^2 / 25 + B * (1 / 25 + L - T / 5) +
        C * (7 / 50 - 16 * B / 25 - 37 * C / 100 - 2 * T / 5) + D := by
      positivity
    linarith
  have hex : ∃ k, edgeCost (half k w) ≤ (1 / 50 : ℝ) := by
    by_contra! h
    have hlt : (1 / 5 : ℝ) < ∑ k, edgeCost (half k w) := by
      calc
        (1 / 5 : ℝ) = ∑ _k : Fin 10, (1 / 50 : ℝ) := by norm_num
        _ < ∑ k, edgeCost (half k w) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => h k)
    linarith
  obtain ⟨k, hk⟩ := hex
  exact ⟨half k w, hfeasible k, hmass k, by linarith⟩


noncomputable def quad (s : Fin 5 ⊕ Fin 8 → ℝ) : ℝ :=
  ∑ x : Fin 5 ⊕ Fin 8, ∑ y : Fin 5 ⊕ Fin 8,
        match x, y with
        | Sum.inl p, Sum.inl q =>
            if 2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3 then s x * s y else 0
        | Sum.inl p, Sum.inr t =>
            if ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
               ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
               ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val) then s x * s y else 0
        | Sum.inr t, Sum.inl p =>
            if ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
               ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
               ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val) then s x * s y else 0
        | Sum.inr t₁, Sum.inr t₂ =>
            if (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
               (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
               (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
               (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
               (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6)) then s x * s y else 0

def toFin (w : Fin 5 ⊕ Fin 8 → ℝ) : Fin 13 → ℝ :=
  ![w (.inl 0), w (.inl 1), w (.inl 2), w (.inl 3), w (.inl 4),
    w (.inr 0), w (.inr 1), w (.inr 2), w (.inr 3),
    w (.inr 4), w (.inr 5), w (.inr 6), w (.inr 7)]

def fromFin (s : Fin 13 → ℝ) : Fin 5 ⊕ Fin 8 → ℝ
  | .inl i => s (i.castAdd 8)
  | .inr j => s (j.natAdd 5)

lemma quad_eq (s : Fin 13 → ℝ) : quad (fromFin s) = 2 * edgeCost s := by
  norm_num [quad, fromFin, edgeCost, Fintype.sum_sum_type, Fin.sum_univ_succ,
    Fin.castAdd, Fin.natAdd, Fin.succ]
  ring!

/-- Exact conclusion of the site's H1, under an additional proved sufficient condition.
The four positive-pair and two independent-set assumptions in H1 are unnecessary here. -/
theorem local_weighted_target (w : Fin 5 ⊕ Fin 8 → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hsum : (∑ z, w z) = 1)
    (hc : ∀ i : Fin 5, (1 / 6 : ℝ) ≤ w (.inl i)) :
    ∃ s : Fin 5 ⊕ Fin 8 → ℝ,
      (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧
      (∑ z, s z) = 1 / 2 ∧ 25 * quad s ≤ 1 := by
  have hnonneg : ∀ v, 0 ≤ toFin w v := by
    intro v; fin_cases v <;> simpa [toFin] using hw _
  have hmass : (∑ v, toFin w v) = 1 := by
    simpa [toFin, Fintype.sum_sum_type, Fin.sum_univ_succ, add_assoc] using hsum
  have hcentral : ∀ i : Fin 5, (1 / 6 : ℝ) ≤ toFin w (i.castAdd 8) := by
    intro i; fin_cases i <;> simpa [toFin] using hc _
  obtain ⟨s, hb, hm, he⟩ := local_sparse_half (toFin w) hnonneg hmass hcentral
  refine ⟨fromFin s, ?_, ?_, ?_⟩
  · rintro (i | j)
    · have h := hb (i.castAdd 8)
      fin_cases i <;> simpa [fromFin, toFin] using h
    · have h := hb (j.natAdd 5)
      fin_cases j <;> simpa [fromFin, toFin] using h
  · simpa [fromFin, Fintype.sum_sum_type, Fin.sum_univ_succ, add_assoc] using hm
  · rw [quad_eq]; linarith

end VegaLocal

#print axioms VegaLocal.local_sparse_half
#print axioms VegaLocal.local_weighted_target
