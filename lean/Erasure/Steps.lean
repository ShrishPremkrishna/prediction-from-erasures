import Erasure.Assembly
import Erasure.Scalar.Smooth

/-!
# Displays and lemmas of the paper that the assembly has inside other proofs or in another form

The arcsine series (3.1), the equality and the two probabilities of Lemma 5.1, the identity (5.2) and the third derivative in Lemma 9.1.
-/
namespace Halfspace.Erasure
open Real Finset Noise Filter Topology
noncomputable section
variable {n : ℕ} {p : ℝ} {v : Fin n → ℝ}

theorem ser_range (M : ℕ) (t : ℝ) : ∑ i ∈ range (M + 1), aj (2 * i + 1) * t ^ (2 * i + 1) = ser M t := rfl

/-- (3.1) for `t < 1`. -/
theorem G_series_lt {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : HasSum (fun i : ℕ => aj (2 * i + 1) * t ^ (2 * i + 1)) (G t) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun i => mul_nonneg (aj_nonneg _) (by positivity), ← tendsto_add_atTop_iff_nat 1]
  have hr : Tendsto (fun M : ℕ => G t - 2 / π * (t ^ (2 * M + 3) / (1 - t ^ 2))) atTop (𝓝 (G t)) := by
    have h2 : Tendsto (fun M : ℕ => t ^ (2 * M + 3)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp (tendsto_atTop_mono (fun M => (by omega : M ≤ 2 * M + 3)) tendsto_id)
    simpa using (tendsto_const_nhds (x := G t)).sub ((h2.div_const (1 - t ^ 2)).const_mul (2 / π))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hr tendsto_const_nhds (fun M => ?_) fun M => ser_le M h0 h1.le
  have := le_ser M h0 h1
  simp only [ser_range]; linarith

/-- (3.1): the coefficients `a_j` are those of `G`, also at the end point. -/
theorem G_series {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : HasSum (fun i : ℕ => aj (2 * i + 1) * t ^ (2 * i + 1)) (G t) := by
  rcases h1.lt_or_eq with h1 | rfl
  · exact G_series_lt h0 h1
  have hs : Summable fun i : ℕ => aj (2 * i + 1) * (1 : ℝ) ^ (2 * i + 1) :=
    summable_of_sum_range_le (c := G 1) (fun i => mul_nonneg (aj_nonneg _) (by positivity)) fun M =>
      (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ M)) fun i _ _ => mul_nonneg (aj_nonneg _) (by positivity)).trans
        (ser_le M zero_le_one le_rfl)
  have hle : ∑' i : ℕ, aj (2 * i + 1) * (1 : ℝ) ^ (2 * i + 1) ≤ G 1 := hs.tsum_le_of_sum_range_le fun M =>
    (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ M)) fun i _ _ => mul_nonneg (aj_nonneg _) (by positivity)).trans
      (ser_le M zero_le_one le_rfl)
  have hc : Continuous G := by unfold G; exact continuous_const.mul continuous_arcsin
  have ht : Tendsto G (𝓝[<] 1) (𝓝 (G 1)) := hc.continuousAt.mono_left nhdsWithin_le_nhds
  have hge : G 1 ≤ ∑' i : ℕ, aj (2 * i + 1) * (1 : ℝ) ^ (2 * i + 1) := by
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t h
    rw [← (G_series_lt h.1.le h.2).tsum_eq]
    refine (G_series_lt h.1.le h.2).summable.tsum_le_tsum (fun i => ?_) hs
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1.le h.2.le _) (aj_nonneg _)
  rw [← le_antisymm hle hge]; exact hs.hasSum

/-- Lemma 5.1: the variance of `u ^ 2`. -/
theorem EI_dev_eq (hp : 0 < p) (hv : ∑ i, v i ^ 2 = 1) : EI p (fun I => (uu p v I ^ 2 - 1) ^ 2) = (1 - p) * (B4 v / p) := by
  have e : ∀ I : Finset (Fin n), (uu p v I ^ 2 - 1) ^ 2 = (0 + ∑ i, v i ^ 2 / p * ctr p i I) ^ 2 := fun I => by
    congr 1
    have h1 : msq v I = ∑ i, if i ∈ I then v i ^ 2 else 0 := by rw [msq, sum_ite_mem, univ_inter]
    rw [uu_sq hp, h1, zero_add]
    conv_lhs => rw [← hv]
    rw [sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hI : i ∈ I <;> simp [ctr, hI] <;> field_simp
  rw [EI_congr e, EI_affine_sq, B4]
  simp only [div_pow, ← pow_mul, ← sum_div]
  field_simp; ring

/-- Lemma 5.1: the masks with `M = 0`. -/
theorem prob_zero (hp : 0 < p) (hp1 : p ≤ 1) (hv : ∑ i, v i ^ 2 = 1) : EI p (fun I => if msq v I = 0 then 1 else 0) ≤ B4 v / p := by
  refine (EI_mono hp.le hp1 fun I => ?_).trans (EI_dev hp hp1 hv)
  split_ifs with h
  · rw [uu_sq hp, h]; norm_num
  · positivity

/-- Lemma 5.1: the masks with `u ^ 2 < 1 / 2`. -/
theorem prob_small (hp : 0 < p) (hp1 : p ≤ 1) (hv : ∑ i, v i ^ 2 = 1) : EI p (fun I => if uu p v I ^ 2 < 1 / 2 then 1 else 0) ≤ 4 * (B4 v / p) := by
  have h (I : Finset (Fin n)) : (if uu p v I ^ 2 < 1 / 2 then (1 : ℝ) else 0) ≤ 4 * (uu p v I ^ 2 - 1) ^ 2 := by
    split_ifs with h
    · nlinarith
    · positivity
  refine (EI_mono hp.le hp1 h).trans ?_
  rw [EI_mul_left]; exact mul_le_mul_of_nonneg_left (EI_dev hp hp1 hv) (by norm_num)

namespace Setup
variable {f : Cube n → ℝ} {g : Finset (Fin n) → Cube n → ℝ} {lam : ℝ} (s : Setup p f g v lam)
include s

/-- The identity (5.2). -/
theorem identity_eq (h0 : coeff f ∅ = 0) :
    EI p (fun I => Ex fun x => f x * g I x) = lam * (Ex fun x => f x * H (fun i => √p * v i) x) + EI p (fun I => Ex fun x => g I x * H (restr v I) x)
      - lam * (Ex fun x => H v x * H (fun i => √p * v i) x)
      + ∑ A ∈ univ.filter (fun A : Finset (Fin n) => 2 ≤ A.card), √p ^ A.card * ((coeff f A - Hc v A) * (qc p g A - lam * Hc v A)) := by
  have hp := s.hp
  have e0 (F : Cube n → ℝ) : (Ex fun x => F x * H (fun i => √p * v i) x) = ∑ A, √p ^ A.card * (coeff F A * Hc v A) := by
    rw [parseval]; exact sum_congr rfl fun A _ => by rw [coeff_H, Hc_mul]; ring
  have e2 : EI p (fun I => Ex fun x => g I x * H (restr v I) x) = ∑ A, √p ^ A.card * (Hc v A * qc p g A) := by
    simp only [parseval, coeff_H]; rw [EI_sum]
    refine sum_congr rfl fun A _ => ?_
    have h1 : ∀ I, coeff (g I) A * Hc (restr v I) A = Hc v A * coeff (g I) A := fun I => by
      rw [Hc_restr]; split_ifs with h
      · ring
      · rw [coeff_dep (s.dep I) h]; ring
    rw [EI_congr h1, EI_mul_left, ← qc_mul hp]; ring
  set R : Finset (Fin n) → ℝ := fun A => √p ^ A.card * ((coeff f A - Hc v A) * (qc p g A - lam * Hc v A)) with hR
  have e4 : ∑ A, R A = ∑ A ∈ univ.filter (fun A : Finset (Fin n) => 2 ≤ A.card), R A := by
    rw [sum_sets R, sum_eq_zero fun i _ => ?_]
    · simp [hR, h0, Hc, gam]
    · rw [hR]; simp only; rw [s.lin, Hc_single, sub_self, mul_zero, mul_zero]
  rw [corr_eq hp, e0, e0, e2, ← e4, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  rw [hR, coeff_H]; ring

end Setup

/-- Lemma 9.1: the third derivative of the solution of Stein's equation. -/
theorem _root_.Halfspace.Noise.SteinTest.third_le {q : ℝ → ℝ} {L M : ℝ} (h : SteinTest q L M) (x : ℝ) : |d3 (stein q) x| ≤ 12 * M := by
  have hM := h.hM
  let r := fun x => d2 q x + 2 * deriv (stein q) x
  have hr : Lip r (5 * M / 3) := by
    intro x y
    simp only [r]
    rw [add_sub_add_comm, ← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [h.second_lip x y, h.sol_deriv_lip x y]
  have he : d2 (stein q) = stein r :=
    stein_unique (GInt.of_bound h.sol_diff''.continuous h.curvature) (hr.gint (by positivity)) h.third_eq
  rw [d3, he]; linarith [Scalar.stein_first hr (by positivity) x]

end
end Halfspace.Erasure
