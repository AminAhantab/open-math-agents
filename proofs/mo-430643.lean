import OMAStatements.S_mo_430643
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# Proof of Pablo Spiga's arithmetic inequality (MathOverflow 430643)

Source: https://mathoverflow.net/questions/430643/an-arithmetic-inequality
Credit: @AminAhantab, developed with Codex.

With x_p = log₂ p and S = Σ a_p x_p, multiplying the logarithmic
inequality by four gives margin = S² - Σ a_p² x_p - 4(|s|-1)S.
The margin is monotone in exponents >= 2 and logarithms >= 1.
The all-two exponent vector suffices except for prime sets {2,3}
and {2,3,5}; their five minimal nonexcluded vectors are checked exactly.
-/

open scoped BigOperators
namespace ArithmeticInequality

noncomputable def margin (s : Finset ℕ) (a x : ℕ → ℝ) : ℝ :=
  (∑ i ∈ s, a i * x i) ^ 2 - ∑ i ∈ s, a i ^ 2 * x i -
    4 * ((s.card : ℝ) - 1) * ∑ i ∈ s, a i * x i

lemma sum_lower (s : Finset ℕ) (a x : ℕ → ℝ)
    (ha : ∀ i ∈ s, 2 ≤ a i) (hx : ∀ i ∈ s, 1 ≤ x i)
    (i : ℕ) (hi : i ∈ s) :
    a i + 2 * ((s.card : ℝ) - 1) ≤ ∑ j ∈ s, a j * x j := by
  have hh := Finset.sum_le_sum (s := s) (f := fun j => (2 : ℝ) + if j = i then a i - 2 else 0)
    (g := fun j => a j * x j) (by
      intro j hj
      have h := mul_le_mul_of_nonneg_left (hx j hj) (by linarith [ha j hj])
      split_ifs with he
      · subst j; linarith
      · linarith [ha j hj])
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_ite_eq', if_pos hi] at hh
  linarith

lemma weighted_square (s : Finset ℕ) (d x : ℕ → ℝ)
    (hd : ∀ i ∈ s, 0 ≤ d i) (hx : ∀ i ∈ s, 1 ≤ x i) :
    (∑ i ∈ s, d i ^ 2 * x i) ≤ (∑ i ∈ s, d i * x i) ^ 2 := by
  calc
    _ ≤ ∑ i ∈ s, (d i * x i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have := mul_nonneg (sq_nonneg (d i)) (mul_nonneg (by linarith [hx i hi] : 0 ≤ x i) (by linarith [hx i hi] : 0 ≤ x i - 1))
      nlinarith
    _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg (fun i hi => mul_nonneg (hd i hi) (by linarith [hx i hi]))

lemma margin_mono_a (s : Finset ℕ) (a b x : ℕ → ℝ)
    (hb : ∀ i ∈ s, 2 ≤ b i) (hab : ∀ i ∈ s, b i ≤ a i)
    (hx : ∀ i ∈ s, 1 ≤ x i) : margin s b x ≤ margin s a x := by
  let d := fun i => a i - b i
  have hd : ∀ i ∈ s, 0 ≤ d i := by intro i hi; dsimp [d]; linarith [hab i hi]
  have hs := weighted_square s d x hd hx
  have ht : 0 ≤ ∑ i ∈ s, 2 * d i * x i *
      ((∑ j ∈ s, b j * x j) - b i - 2 * ((s.card : ℝ) - 1)) := by
    apply Finset.sum_nonneg
    intro i hi
    apply mul_nonneg
    · exact mul_nonneg (mul_nonneg (by norm_num) (hd i hi)) (by linarith [hx i hi])
    · linarith [sum_lower s b x hb hx i hi]
  have hsum : (∑ i ∈ s, a i*x i) = (∑ i ∈ s, b i*x i) + ∑ i ∈ s, d i*x i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi; dsimp [d]; ring
  have hquad : (∑ i ∈ s, a i^2*x i) =
      (∑ i ∈ s, b i^2*x i) + (∑ i ∈ s, 2*b i*d i*x i) + ∑ i ∈ s, d i^2*x i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi; dsimp [d]; ring
  have hterm : (∑ i ∈ s, 2*d i*x i*((∑ j ∈ s, b j*x j)-b i-2*((s.card : ℝ)-1))) =
      (2*(∑ j ∈ s, b j*x j)-4*((s.card : ℝ)-1)) * (∑ i ∈ s, d i*x i) -
      ∑ i ∈ s, 2*b i*d i*x i := by
    conv_rhs => rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi; ring
  have he : margin s a x - margin s b x =
      (∑ i ∈ s, d i*x i)^2 - (∑ i ∈ s, d i^2*x i) +
      ∑ i ∈ s, 2*d i*x i*((∑ j ∈ s, b j*x j)-b i-2*((s.card : ℝ)-1)) := by
    dsimp [margin]
    rw [hsum, hquad, hterm]
    ring
  linarith

lemma margin_mono_x (s : Finset ℕ) (a x y : ℕ → ℝ)
    (ha : ∀ i ∈ s, 2 ≤ a i) (hy : ∀ i ∈ s, 1 ≤ y i)
    (hyx : ∀ i ∈ s, y i ≤ x i) : margin s a y ≤ margin s a x := by
  let d := fun i => x i - y i
  have ht : 0 ≤ ∑ i ∈ s, a i * d i *
      (2 * (∑ j ∈ s, a j * y j) - a i - 4 * ((s.card : ℝ) - 1)) := by
    apply Finset.sum_nonneg
    intro i hi
    apply mul_nonneg
    · exact mul_nonneg (by linarith [ha i hi]) (by dsimp [d]; linarith [hyx i hi])
    · linarith [sum_lower s a y ha hy i hi, ha i hi]
  have hsum : (∑ i ∈ s, a i*x i) = (∑ i ∈ s, a i*y i) + ∑ i ∈ s, a i*d i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi; dsimp [d]; ring
  have hquad : (∑ i ∈ s, a i^2*x i) = (∑ i ∈ s, a i^2*y i) + ∑ i ∈ s, a i^2*d i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi; dsimp [d]; ring
  have hterm : (∑ i ∈ s, a i*d i*(2*(∑ j ∈ s, a j*y j)-a i-4*((s.card : ℝ)-1))) =
      (2*(∑ j ∈ s, a j*y j)-4*((s.card : ℝ)-1)) * (∑ i ∈ s, a i*d i) -
      ∑ i ∈ s, a i^2*d i := by
    conv_rhs => rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi; ring
  have he : margin s a x - margin s a y =
      (∑ i ∈ s, a i*d i)^2 +
      ∑ i ∈ s, a i*d i*(2*(∑ j ∈ s, a j*y j)-a i-4*((s.card : ℝ)-1)) := by
    dsimp [margin]
    rw [hsum, hquad, hterm]
    ring
  nlinarith [sq_nonneg (∑ i ∈ s, a i * d i)]

lemma margin_two (s : Finset ℕ) (x : ℕ → ℝ)
    (hx : ∀ i ∈ s, 1 ≤ x i)
    (hT : 2 * (s.card : ℝ) - 1 ≤ ∑ i ∈ s, x i) :
    0 ≤ margin s (fun _ => 2) x := by
  have hn : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg (fun i hi => by linarith [hx i hi])
  have hh := mul_nonneg hn (show 0 ≤ (∑ i ∈ s, x i) - 2*(s.card : ℝ)+1 by linarith)
  dsimp [margin]
  simp only [← Finset.mul_sum]
  nlinarith

noncomputable def lower (p : ℕ) : ℝ :=
  if p = 2 then 1 else if p = 3 then 19/12 else if p = 5 then 9/4 else 5/2

lemma lower_one (p : ℕ) : 1 ≤ lower p := by
  unfold lower
  split_ifs <;> norm_num

lemma lower_log (p : ℕ) (hp : Nat.Prime p) : lower p ≤ Real.logb 2 p := by
  have h2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have h3 : (19:ℝ)/12 ≤ Real.logb 2 3 := by
    have h : Real.logb 2 ((2:ℝ)^19) ≤ Real.logb 2 ((3:ℝ)^12) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    rw [Real.logb_pow, Real.logb_pow, h2] at h
    norm_num at h
    linarith
  have h5 : (9:ℝ)/4 ≤ Real.logb 2 5 := by
    have h : Real.logb 2 ((2:ℝ)^9) ≤ Real.logb 2 ((5:ℝ)^4) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    rw [Real.logb_pow, Real.logb_pow, h2] at h
    norm_num at h
    linarith
  have h7 : (5:ℝ)/2 ≤ Real.logb 2 7 := by
    have h : Real.logb 2 ((2:ℝ)^5) ≤ Real.logb 2 ((7:ℝ)^2) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    rw [Real.logb_pow, Real.logb_pow, h2] at h
    norm_num at h
    linarith
  unfold lower
  split_ifs with e2 e3 e5
  · subst p; simp
  · subst p; exact h3
  · subst p; exact h5
  · have hp7 : 7 ≤ p := by
      by_contra hn
      have hh : p ≤ 6 := by omega
      interval_cases p <;> norm_num at *
    exact h7.trans (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_cast))

lemma large_prime_sum (s : Finset ℕ) (q : ℕ) (hq : q ∈ s) (hq7 : 7 ≤ q) :
    2 * (s.card : ℝ) - 1 ≤ ∑ p ∈ s, lower p := by
  have point : ∀ p ∈ s, (2:ℝ) - (if p=2 then 1 else 0) -
      (if p=3 then 1/2 else 0) + (if p=q then 1/2 else 0) ≤ lower p := by
    intro p hp
    unfold lower
    split_ifs <;> norm_num <;> omega
  have hh := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, Finset.sum_ite_eq', if_pos hq] at hh
  split_ifs at hh <;> linarith

noncomputable def seed (u v w : ℝ) (p : ℕ) : ℝ :=
  if p=2 then u else if p=3 then v else w

lemma pair_case (a : ℕ → ℕ) (ha2 : 2 ≤ a 2) (ha3 : 2 ≤ a 3)
    (hex : (2^(a 2)*3^(a 3) : ℕ) ∉ ({36,72,900} : Finset ℕ)) :
    0 ≤ margin {2,3} (fun p => (a p : ℝ)) lower := by
  have hseed : 4 ≤ a 2 ∨ 3 ≤ a 3 := by
    by_contra hn
    have he2 : a 2 = 2 ∨ a 2 = 3 := by omega
    have he3 : a 3 = 2 := by omega
    rcases he2 with h | h <;> norm_num [h, he3] at hex
  rcases hseed with h | h
  · have hh := margin_mono_a {2,3} (fun p => (a p : ℝ)) (seed 4 2 2) lower
      (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> norm_num [seed])
      (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> norm_num [seed] <;> assumption_mod_cast)
      (fun p _ => lower_one p)
    have he : 0 ≤ margin {2,3} (seed 4 2 2) lower := by norm_num [margin, seed, lower]
    exact he.trans hh
  · have hh := margin_mono_a {2,3} (fun p => (a p : ℝ)) (seed 2 3 2) lower
      (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> norm_num [seed])
      (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> norm_num [seed] <;> assumption_mod_cast)
      (fun p _ => lower_one p)
    have he : 0 ≤ margin {2,3} (seed 2 3 2) lower := by norm_num [margin, seed, lower]
    exact he.trans hh

lemma triple_case (a : ℕ → ℕ) (ha2 : 2 ≤ a 2) (ha3 : 2 ≤ a 3) (ha5 : 2 ≤ a 5)
    (hex : (2^(a 2)* (3^(a 3)*5^(a 5)) : ℕ) ∉ ({36,72,900} : Finset ℕ)) :
    0 ≤ margin {2,3,5} (fun p => (a p : ℝ)) lower := by
  have hseed : 3 ≤ a 2 ∨ 3 ≤ a 3 ∨ 3 ≤ a 5 := by
    by_contra hn
    have he2 : a 2 = 2 := by omega
    have he3 : a 3 = 2 := by omega
    have he5 : a 5 = 2 := by omega
    norm_num [he2, he3, he5] at hex
  rcases hseed with h | h | h
  · have hh := margin_mono_a {2,3,5} (fun p => (a p : ℝ)) (seed 3 2 2) lower
      (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl <;> norm_num [seed])
      (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl <;> norm_num [seed] <;> assumption_mod_cast)
      (fun p _ => lower_one p)
    have he : 0 ≤ margin {2,3,5} (seed 3 2 2) lower := by norm_num [margin, seed, lower]
    exact he.trans hh
  · have hh := margin_mono_a {2,3,5} (fun p => (a p : ℝ)) (seed 2 3 2) lower
      (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl <;> norm_num [seed])
      (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl <;> norm_num [seed] <;> assumption_mod_cast)
      (fun p _ => lower_one p)
    have he : 0 ≤ margin {2,3,5} (seed 2 3 2) lower := by norm_num [margin, seed, lower]
    exact he.trans hh
  · have hh := margin_mono_a {2,3,5} (fun p => (a p : ℝ)) (seed 2 2 3) lower
      (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl <;> norm_num [seed])
      (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl <;> norm_num [seed] <;> assumption_mod_cast)
      (fun p _ => lower_one p)
    have he : 0 ≤ margin {2,3,5} (seed 2 2 3) lower := by norm_num [margin, seed, lower]
    exact he.trans hh

lemma prime_small (p : ℕ) (hp : Nat.Prime p) (h : p < 7) : p=2 ∨ p=3 ∨ p=5 := by
  interval_cases p <;> norm_num at *

lemma margin_nonneg (s : Finset ℕ) (a : ℕ → ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) (ha : ∀ p ∈ s, 2 ≤ a p)
    (hex : (∏ p ∈ s, p ^ a p) ∉ ({36,72,900} : Finset ℕ)) :
    0 ≤ margin s (fun p => (a p : ℝ)) (fun p => Real.logb 2 p) := by
  have har : ∀ p ∈ s, (2:ℝ) ≤ a p := by intro p hp; exact_mod_cast ha p hp
  apply le_trans (b := margin s (fun p => (a p : ℝ)) lower)
  · have general (hT : 2*(s.card : ℝ)-1 ≤ ∑ p ∈ s, lower p) :
        0 ≤ margin s (fun p => (a p : ℝ)) lower :=
      (margin_two s lower (fun p _ => lower_one p) hT).trans
        (margin_mono_a s (fun p => (a p : ℝ)) (fun _ => 2) lower
          (by intros; norm_num) har (fun p _ => lower_one p))
    by_cases hg : ∃ q ∈ s, 7 ≤ q
    · obtain ⟨q, hq, hq7⟩ := hg
      exact general (large_prime_sum s q hq hq7)
    · have hsub : s ⊆ ({2,3,5} : Finset ℕ) := by
        intro p hps
        have hh : p < 7 := by
          by_contra hn
          exact hg ⟨p, hps, by omega⟩
        simpa using prime_small p (hp p hps) hh
      have hmem := Finset.mem_powerset.mpr hsub
      have henum : ({2,3,5} : Finset ℕ).powerset =
          {∅, {2}, {3}, {5}, {2,3}, {2,5}, {3,5}, {2,3,5}} := by decide
      rw [henum] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact general (by norm_num)
      · exact general (by norm_num [lower])
      · exact general (by norm_num [lower])
      · exact general (by norm_num [lower])
      · exact pair_case a (ha 2 (by simp)) (ha 3 (by simp)) (by simpa using hex)
      · exact general (by norm_num [lower])
      · exact general (by norm_num [lower])
      · exact triple_case a (ha 2 (by simp)) (ha 3 (by simp)) (ha 5 (by simp)) (by simpa using hex)
  · exact margin_mono_x s (fun p => (a p : ℝ)) (fun p => Real.logb 2 p) lower
      har (fun p _ => lower_one p) (fun p hps => lower_log p (hp p hps))

theorem arithmetic_inequality (s : Finset ℕ) (a : ℕ → ℕ) (r : ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) (ha : ∀ p ∈ s, 2 ≤ a p)
    (hr : r = ∏ p ∈ s, p ^ a p) (hex : r ∉ ({36,72,900} : Finset ℕ)) :
    (∏ p ∈ s, (p : ℝ) ^ ((a p : ℝ) ^ 2 / 4)) ≤
      (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + 1 - (s.card : ℝ)) := by
  have hpp : ∀ p ∈ s, (0:ℝ) < p := by intro p hps; exact_mod_cast (hp p hps).pos
  have hrc : (r : ℝ) = ∏ p ∈ s, (p:ℝ)^a p := by exact_mod_cast hr
  have hrp : (0:ℝ) < r := by
    rw [hrc]
    exact Finset.prod_pos (fun p hps => pow_pos (hpp p hps) _)
  have hL : (0:ℝ) < ∏ p ∈ s, (p:ℝ)^((a p : ℝ)^2/4) :=
    Finset.prod_pos (fun p hps => Real.rpow_pos_of_pos (hpp p hps) _)
  have hlogr : Real.logb 2 (r:ℝ) = ∑ p ∈ s, (a p : ℝ)*Real.logb 2 p := by
    rw [hrc, Real.logb_prod]
    · simp only [Real.logb_pow]
    · intro p hps
      exact ne_of_gt (pow_pos (hpp p hps) _)
  have hlogL : Real.logb 2 (∏ p ∈ s, (p:ℝ)^((a p : ℝ)^2/4)) =
      (∑ p ∈ s, (a p : ℝ)^2*Real.logb 2 p) / 4 := by
    rw [Real.logb_prod]
    · rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro p hps
      rw [Real.logb_rpow_eq_mul_logb_of_pos (hpp p hps)]
      ring
    · intro p hps
      exact ne_of_gt (Real.rpow_pos_of_pos (hpp p hps) _)
  apply (Real.logb_le_logb (b := 2) (by norm_num) hL (Real.rpow_pos_of_pos hrp _)).mp
  rw [hlogL, Real.logb_rpow_eq_mul_logb_of_pos hrp, hlogr]
  have hm := margin_nonneg s a hp ha (by rwa [← hr])
  dsimp [margin] at hm
  nlinarith

end ArithmeticInequality

-- Matches the submitted statement by type, without invoking its placeholder proof.
theorem OMA.solution : type_of% @OMA.S_mo_430643.main :=
  ArithmeticInequality.arithmetic_inequality
