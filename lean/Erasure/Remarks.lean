import Challenge
import Erasure.Final

/-!
# Statements of the paper outside the proof of the theorems, in the terms of `Challenge.lean`

The best prediction (Section 1), Corollary 1.2 from the limit for majorities, constants and dictators (Section 11).
-/
namespace RandomErasures
open Finset Real Halfspace Filter Topology
noncomputable section
variable {n : ℕ}

theorem prob_sum (n : ℕ) (p : ℝ) : ∑ I : Finset (Fin n), prob p I = 1 := by
  rw [← Erasure.mu_total n p]; exact sum_congr rfl fun I _ => Erasure.prob_eq p I

theorem prob_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (I : Finset (Fin n)) : 0 ≤ prob p I := by
  have : 0 ≤ 1 - p := by linarith
  unfold prob; positivity

/-- No prediction has a larger mean product with `f` than `value p f`. -/
theorem le_value {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : (Fin n → Bool) → ℝ) (g : Finset (Fin n) → (Fin n → Bool) → ℝ)
    (hg : ∀ I x, |g I x| ≤ 1) (hd : ∀ I x y, (∀ i ∈ I, x i = y i) → g I x = g I y) :
    ∑ I, prob p I * mean (fun x => f x * g I x) ≤ value p f := by
  refine sum_le_sum fun I _ => mul_le_mul_of_nonneg_left ?_ (prob_nonneg h0 h1 I)
  have h := Erasure.mean_condMean f (I := I) (s := g I) (hd I)
  change mean (fun x => condMean f I x * g I x) = mean (fun x => f x * g I x) at h
  rw [← h]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hg I x)

/-- The prediction by a sign: `1` where the conditional mean is not negative, `-1` elsewhere. -/
def bestSign (f : (Fin n → Bool) → ℝ) (I : Finset (Fin n)) (x : Fin n → Bool) : ℝ := if 0 ≤ condMean f I x then 1 else -1

theorem bestSign_dep (f : (Fin n → Bool) → ℝ) (I : Finset (Fin n)) (x y : Fin n → Bool) (h : ∀ i ∈ I, x i = y i) : bestSign f I x = bestSign f I y := by
  have e : condMean f I x = condMean f I y := Erasure.condMean_dep f I x y h
  rw [bestSign, bestSign, e]

/-- The maximum is attained, by a prediction with values `1` and `-1`. -/
theorem value_eq (p : ℝ) (f : (Fin n → Bool) → ℝ) : ∑ I, prob p I * mean (fun x => f x * bestSign f I x) = value p f := by
  refine sum_congr rfl fun I _ => ?_
  have h := Erasure.mean_condMean f (I := I) (s := bestSign f I) (bestSign_dep f I)
  change mean (fun x => condMean f I x * bestSign f I x) = mean (fun x => f x * bestSign f I x) at h
  rw [← h]
  congr 2; funext x
  unfold bestSign
  split_ifs with hc
  · rw [abs_of_nonneg hc, mul_one]
  · rw [abs_of_neg (not_le.1 hc), mul_neg_one]

/-- The probability that the prediction `g` is right. -/
def right (p : ℝ) (f : (Fin n → Bool) → ℝ) (g : Finset (Fin n) → (Fin n → Bool) → ℝ) : ℝ :=
  ∑ I, prob p I * mean fun x => if f x = g I x then 1 else 0

theorem right_eq (p : ℝ) {f : (Fin n → Bool) → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) {g : Finset (Fin n) → (Fin n → Bool) → ℝ}
    (hg : ∀ I x, g I x = 1 ∨ g I x = -1) : right p f g = (1 + ∑ I, prob p I * mean fun x => f x * g I x) / 2 := by
  have e (I : Finset (Fin n)) : mean (fun x => if f x = g I x then 1 else 0) = 1 / 2 + mean (fun x => f x * g I x) / 2 := by
    have e1 (x : Fin n → Bool) : (if f x = g I x then (1 : ℝ) else 0) = 1 / 2 + f x * g I x / 2 := by
      rcases hf x with h | h <;> rcases hg I x with h' | h' <;> rw [h, h'] <;> norm_num
    simp only [mean, e1, sum_add_distrib, sum_const, ← sum_div]
    simp; field_simp
  simp only [right, e, mul_add, sum_add_distrib, ← sum_mul, prob_sum, mul_div_assoc', ← sum_div]
  ring

/-- For `f` with values `1` and `-1` the best prediction by a sign is right with probability `(1 + value p f) / 2`. -/
theorem best_right {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : (Fin n → Bool) → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) :
    right p f (bestSign f) = (1 + value p f) / 2 ∧
    ∀ g : Finset (Fin n) → (Fin n → Bool) → ℝ, (∀ I x, g I x = 1 ∨ g I x = -1) → (∀ I x y, (∀ i ∈ I, x i = y i) → g I x = g I y) →
      right p f g ≤ (1 + value p f) / 2 := by
  constructor
  · rw [right_eq p hf fun I x => by unfold bestSign; split_ifs <;> simp, value_eq]
  · intro g hg hd
    rw [right_eq p hf hg]
    have := le_value h0 h1 f g (fun I x => by rcases hg I x with h | h <;> rw [h] <;> simp) hd
    linarith

/-- The constant function. -/
theorem value_const (n : ℕ) (p : ℝ) : value p (fun _ : Fin n → Bool => 1) = 1 := by
  have e (I : Finset (Fin n)) (x : Fin n → Bool) : condMean (fun _ => (1 : ℝ)) I x = 1 := by
    have : (#{y : Fin n → Bool | ∀ i ∈ I, y i = x i} : ℝ) ≠ 0 := by
      rw [Nat.cast_ne_zero, card_ne_zero]; exact ⟨x, by simp⟩
    rw [condMean, sum_const, nsmul_eq_mul, mul_one, div_self this]
  simp only [value, e, abs_one]
  have : mean (fun _ : Fin n → Bool => (1 : ℝ)) = 1 := by simp [mean]
  rw [this]; simp only [mul_one, prob_sum]

/-- The balance is needed: the constant function exceeds the bound for every `p < 1`. -/
theorem const_large (n : ℕ) {p : ℝ} (h1 : p < 1) : 2 / π * arcsin √p < value p (fun _ : Fin n → Bool => 1) := by
  have hp := pi_pos
  have h2 : √p < 1 := (sqrt_lt' one_pos).2 (by simpa using h1)
  have h3 : arcsin √p < π / 2 := arcsin_lt_pi_div_two.2 h2
  rw [value_const]
  have h4 := mul_lt_mul_of_pos_left h3 (show 0 < 2 / π by positivity)
  rwa [show 2 / π * (π / 2) = 1 by field_simp] at h4

/-! ## Corollary 1.2 -/

/-- The majority of `2 m + 1` bits. -/
def maj (m : ℕ) (x : Fin (2 * m + 1) → Bool) : ℝ := Real.sign (∑ i, if x i then (1 : ℝ) else -1)

theorem maj_ne (m : ℕ) (x : Fin (2 * m + 1) → Bool) : (∑ i, if x i then (1 : ℝ) else -1) ≠ 0 := by
  have e : (∑ i, if x i then (1 : ℝ) else -1) = ((2 * (#{i | x i = true} : ℤ) - (2 * m + 1) : ℤ) : ℝ) := by
    have e1 (i : Fin (2 * m + 1)) : (if x i then (1 : ℝ) else -1) = 2 * (if x i = true then 1 else 0) - 1 := by split_ifs <;> norm_num
    simp only [e1, sum_sub_distrib, ← mul_sum, sum_boole]
    simp
  rw [e, Int.cast_ne_zero]; omega

theorem maj_sign (m : ℕ) (x : Fin (2 * m + 1) → Bool) : maj m x = 1 ∨ maj m x = -1 :=
  (Real.sign_apply_eq_of_ne_zero _ (maj_ne m x)).symm

theorem maj_mean (m : ℕ) : mean (maj m) = 0 := by
  have ho (x : Fin (2 * m + 1) → Bool) : maj m (fun i => !x i) = -maj m x := by
    have e : (∑ i, if (!x i) = true then (1 : ℝ) else -1) = -∑ i, if x i then (1 : ℝ) else -1 := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by cases x i <;> simp
    rw [maj, e, Real.sign_neg, maj]
  have h := Erasure.coeff_odd (f := maj m) ho (A := ∅) (by simp)
  rw [Erasure.coeff_empty] at h; exact h

/-- Corollary 1.2. The hypothesis is the limit for majorities, which the paper cites: with it the supremum over all balanced functions with values
`1` and `-1`, in all dimensions, is the bound of Theorem 1.1. It is not attained. -/
theorem supremum {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1 / 40000) (hlim : Tendsto (fun m => value p (maj m)) atTop (𝓝 (2 / π * arcsin √p))) :
    let V : Set ℝ := {y | ∃ (n : ℕ) (f : (Fin n → Bool) → ℝ), (∀ x, f x = 1 ∨ f x = -1) ∧ mean f = 0 ∧ value p f = y}
    IsLUB V (2 / π * arcsin √p) ∧ 2 / π * arcsin √p ∉ V := by
  intro V
  have hV : ∀ y ∈ V, y < 2 / π * arcsin √p := by
    rintro y ⟨n, f, hf, hm, rfl⟩
    exact ErasureStatement.balanced_mean n p h0 h1 f hm fun x => by rcases hf x with h | h <;> rw [h] <;> simp
  refine ⟨⟨fun y hy => (hV y hy).le, fun c hc => ?_⟩, fun h => lt_irrefl _ (hV _ h)⟩
  exact le_of_tendsto' hlim fun m => hc ⟨_, maj m, maj_sign m, maj_mean m, rfl⟩

/-! ## Proposition 11.1: dictators -/

/-- The function `x_i`. -/
def dictator (i : Fin n) (x : Fin n → Bool) : ℝ := if x i then 1 else -1

theorem abs_condMean_dictator (i : Fin n) (I : Finset (Fin n)) (x : Fin n → Bool) : |condMean (dictator i) I x| = if i ∈ I then 1 else 0 := by
  have h0 : (#{y : Fin n → Bool | ∀ j ∈ I, y j = x j} : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, card_ne_zero]; exact ⟨x, by simp⟩
  split_ifs with h
  · have e : ∑ y : Fin n → Bool with ∀ j ∈ I, y j = x j, dictator i y = ∑ y : Fin n → Bool with ∀ j ∈ I, y j = x j, dictator i x :=
      sum_congr rfl fun y hy => by rw [dictator, dictator, (mem_filter.1 hy).2 i h]
    rw [condMean, e, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ h0, dictator]
    split_ifs <;> simp
  · have e : ∑ y : Fin n → Bool with ∀ j ∈ I, y j = x j, dictator i y = 0 := by
      refine sum_involution (fun y _ => Halfspace.fl i y) (fun y _ => ?_) (fun y _ _ hy => ?_) (fun y hy => ?_) fun y _ => (Halfspace.fl i).left_inv y
      · have := Halfspace.sg_fl i i y
        rw [ite_eq_left rfl] at this
        change Halfspace.sg (y i) + Halfspace.sg (Halfspace.fl i y i) = 0
        rw [this]; ring
      · have := Halfspace.sg_fl i i y
        rw [hy, ite_eq_left rfl] at this
        cases hb : y i <;> rw [hb] at this <;> norm_num [Halfspace.sg] at this
      · simp only [mem_filter, mem_univ, true_and] at hy ⊢
        intro j hj
        have hne : j ≠ i := fun e => h (e ▸ hj)
        have := Halfspace.sg_fl i j y
        rw [ite_eq_right hne] at this
        rw [← hy j hj]
        cases h1 : Halfspace.fl i y j <;> cases h2 : y j <;> rw [h1, h2] at this <;> norm_num [Halfspace.sg] at this
    rw [condMean, e, zero_div, abs_zero]

/-- A dictator has the value `p`. -/
theorem value_dictator (i : Fin n) (p : ℝ) : value p (dictator i) = p := by
  have h := Erasure.EI_ind (n := n) p {i}
  simp only [singleton_subset_iff, card_singleton, pow_one] at h
  have e (I : Finset (Fin n)) : mean (fun _ : Fin n → Bool => if i ∈ I then (1 : ℝ) else 0) = if i ∈ I then 1 else 0 := by split_ifs <;> simp [mean]
  simp only [value, abs_condMean_dictator, e]
  refine Eq.trans (sum_congr rfl fun I _ => ?_) h
  rw [← Erasure.prob_eq]; rfl

/-- At `p = 1/2` the dictator has the value of the limit of majorities. -/
theorem dictator_half (i : Fin n) : value (1 / 2) (dictator i) = 2 / π * arcsin √(1 / 2) := by
  have h : √(1 / 2 : ℝ) = sin (π / 4) := by
    rw [sin_pi_div_four, sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    nlinarith [mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [value_dictator, h, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  field_simp; norm_num

/-- For `1/2 < p < 1` a dictator exceeds the limit of majorities. -/
theorem dictator_large (i : Fin n) {p : ℝ} (h0 : 1 / 2 < p) (h1 : p < 1) : 2 / π * arcsin √p < value p (dictator i) := by
  have hp := pi_pos
  have h2 := mul_lt_sin (x := π * (p - 1 / 2)) (mul_pos hp (by linarith)) (by nlinarith)
  have h3 : sin (π * (p - 1 / 2)) = 2 * sin (p * (π / 2)) ^ 2 - 1 := by
    rw [show π * (p - 1 / 2) = -(π / 2 - 2 * (p * (π / 2))) by ring, sin_neg, sin_pi_div_two_sub, cos_two_mul, cos_sq']; ring
  have h4 : p < sin (p * (π / 2)) ^ 2 := by
    have e : 2 / π * (π * (p - 1 / 2)) = 2 * p - 1 := by field_simp
    rw [e, h3] at h2; linarith
  have h5 : 0 < sin (p * (π / 2)) := sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  have h6 : √p < sin (p * (π / 2)) := (sqrt_lt' h5).2 h4
  have h7 : arcsin √p < p * (π / 2) := (arcsin_lt_iff_lt_sin' ⟨by nlinarith, by nlinarith⟩).2 h6
  rw [value_dictator]
  have h8 := mul_lt_mul_of_pos_left h7 (show 0 < 2 / π by positivity)
  have e : 2 / π * (p * (π / 2)) = p := by field_simp
  linarith

end
end RandomErasures
