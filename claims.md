# From the paper to the Lean statements

This index goes through the paper in order. It names for each statement of ours the Lean declaration that proves it and compares hypotheses and constants. Every statement of ours is proved in Lean, and results of others that we only cite are not: the limit for majorities is a hypothesis of the Lean theorem for Corollary 1.2. Steps inside a proof are marked as inside.

All 64 files were compiled from their sources in the release folder.

Names are relative to `Halfspace.Erasure`, except those of `Challenge`, `Final` and `Erasure/Remarks`, which are relative to `RandomErasures`, those of `Erasure/Analytic/`, relative to `Halfspace.Analytic`, those of `Erasure/Scalar/`, relative to `Halfspace.Erasure.Scalar` (except `poly_close`, relative to `Halfspace.Erasure`), `SteinTest.third_le`, relative to `Halfspace.Noise`, those of `Erasure/Statement`, `Erasure/Final` and `Erasure/Main` that begin with `ErasureStatement`, and those of `Half/` and `Noise/`. The column File gives the file in the folder [lean](lean/README.md). `make check` looks up the names there.

| Comparison | Meaning |
|---|---|
| equal | same statement |
| other proof | the same statement, proved in another way in the text |
| definition | the notion itself, not a claim |
| inside | a step within the proof of the declaration named |
| cited | a result of others or of an earlier paper |

## The theorems

| Paper | Lean | File | Comparison |
|---|---|---|---|
| V_p(f) as the mean absolute value of the conditional expectation | `value`, `condMean`, `prob`, `mean` | Challenge | definition |
| Theorem 1.1 | `main`, `verifiedMain` | Challenge, Final | equal, both parts |
| The same in the statement file of the proof | `ErasureStatement.balanced_mean`, `ErasureStatement.odd_mean` | Erasure/Final | equal |
| Theorem 1.1(i) for every prediction | `mainPredictions`, `verifiedPredictions`, `ErasureStatement.balanced_family` | Challenge, Final, Erasure/Final | equal. The g_I need not be odd or balanced |
| Theorem 1.1(ii) for every prediction | `ErasureStatement.odd_family` | Erasure/Final | equal. The g_I need not be odd |
| Conjecture 2 of Kamath, Kumar and Manurangsi for p ≤ 1/40000 | `conjecture`, `verifiedConjecture`, `ErasureStatement.refined_NICD` | Challenge, Final, Erasure/Final | equal, in the words of the paper cited with p ≤ 1/40000 added. The last one is for every n, not only odd n |
| Corollary 1.3, stability | `corollary`, `verifiedCorollary`, `ErasureStatement.halfspaces` | Challenge, Final, Erasure/Final | equal, every threshold and both values at ties |
| Corollary 1.3, flips | `corollaryFlips`, `verifiedFlips`, `change_eq` | Challenge, Final | equal. The set of flipped bits is the random set |
| Corollary 1.2 | `supremum` | Erasure/Remarks | equal, with the cited limit for majorities as a hypothesis. The upper bound, and that it is not attained, are the strict inequality of Theorem 1.1(i) and do not use the hypothesis |
| V_p(f) is the maximum over all predictions, attained by the sign of the conditional mean | `le_value`, `value_eq`, `Phi_eq`, `best` | Erasure/Remarks, Erasure/Main | equal |
| For f with values ±1 the best prediction by a sign is right with probability (1 + V_p(f))/2 | `right`, `best_right` | Erasure/Remarks | equal |
| S_r(f) is the mean of f(X)f(X') | `stab_flip` | Erasure/Halfspace | equal |
| Without the mean zero the statement is false | `not_withoutBalance`, `ErasureStatement.not_unbalancedMean` | Final, Erasure/Controls | a control of the statements. See Section 11 |
| At p = .99 Theorem 1.1(ii) is false | `ErasureStatement.not_oddMean_large` | Erasure/Controls | a control. Proposition 11.1 has all p > 1/2 |

## Section 2

| Paper | Lean | File | Comparison |
|---|---|---|---|
| Orthonormal basis, inversion, Parseval | `coeff_walsh`, `synth_coeff`, `parseval` | Erasure/Walsh | equal |
| Coefficients of a function of the bits in I | `coeff_dep` | Erasure/Walsh | equal |
| T_t on coefficients | `coeff_T` | Erasure/Walsh | equal |
| The seminorm with s = 3/4 | `starSq`, `star` | Erasure/Defs | definition |
| (2.1) | `EI_subset` | Erasure/Mask | equal |
| Lemma 2.1 | `contraction` | Erasure/Setup | equal |
| (2.2) | `corr_eq`, `sum_qc_sq`, `qc_single_le` | Erasure/Setup | equal |
| The reduction, \|q\| ≥ K − p | `level_one_large` | Erasure/Main | equal |
| The situation after the reduction, (2.4) | `Setup` | Erasure/Setup | definition. (2.4) is one of its fields, supplied in `erasure` |

## Section 3

| Paper | Lean | File | Comparison |
|---|---|---|---|
| γ_j, a_j, H(v) | `gam`, `aj`, `Hc`, `H` | Erasure/Defs | definition |
| H(tv) = T_t H(v) | `H_mul` | Erasure/Walsh | equal |
| Recursion of a_j | `aj_one`, `aj_step` | Erasure/Scalar | equal |
| (3.1) | `G_series`, `ser_le`, `le_ser` | Erasure/Steps, Erasure/Scalar | equal, for 0 ≤ t ≤ 1. The last two are the partial sums with an explicit remainder |
| Lemma 3.1 | `le_Hlev`, `Hlev_le_aj`, `Hlev_weighted` | Erasure/Tuples | equal, other proof: a double count of pairs of a set and an element. The last one is multiplied by p² and holds for \|v\| ≤ 1 |
| Lemma 3.2, the two norms | `H_norm`, `H_star` | Erasure/Levels | equal, for \|v\| ≤ 1 |
| (3.2) | `J`, `le_J` | Erasure/Levels | equal, with the scalar product written in coefficients |
| (3.3) | `sum_cc` | Erasure/Star | equal, for all partial sums of a series with terms ≥ 0 |

## Section 4

| Paper | Lean | File | Comparison |
|---|---|---|---|
| The cost α(F, v) | `cost` | Erasure/Defs | definition |
| 0 ≤ α(F, v) ≤ 2 | `cost_nonneg`, `cost_le_two` | Erasure/Moments | equal |
| (4.1) | `AbsMean`, `abs_mean` | Erasure/Interfaces, Erasure/Analytic/AbsMean | equal |
| (4.2) | `SparseMean`, `sparseMean` | Erasure/Interfaces, Erasure/Scalar/Sparse | equal |
| (4.3) | `ScalarProduct`, `scalarProduct_paper` | Erasure/Interfaces, Erasure/Scalar/Product | equal, given (4.1) and a bound for small balls, which `abs_mean` and `small_ball` supply. The proof gives 10 and 1, see Section 9 |
| (4.4) | `Smoothed`, `smoothed` | Erasure/Interfaces, Erasure/Analytic/Smoothed | equal |
| (4.5) | `LevelTwo`, `level_two` | Erasure/Interfaces, Erasure/Analytic/Smoothed | equal |

## Section 5

| Paper | Lean | File | Comparison |
|---|---|---|---|
| M², u, w, α_I, C | `msq`, `uu`, `dirn`, `AI`, `CC` | Erasure/Moments | definition |
| Lemma 5.1, the identities | `EI_uu_sq`, `EI_dev_eq`, `EI_uu_B` | Erasure/Moments, Erasure/Steps | equal |
| Lemma 5.1, the bounds | `EI_B`, `EI_A`, `EI_u3B`, `EI_u3A` | Erasure/Moments | equal |
| Lemma 5.1, the two probabilities | `prob_zero`, `prob_small` | Erasure/Steps | equal |
| Lemma 5.1, a fixed set added | `EI_union_sq` | Erasure/Moments | equal |
| Lemma 5.2 | `Setup.lam_le_one`, `Setup.lam_ge` | Erasure/Setup | equal, given (4.1) and (4.2). The lower bound for κλ is a field of `Setup` |
| Lemma 5.3 | `tangent`, `slope_nonneg`, `G_ge` | Erasure/Tangent | equal, in the variables √x and √p |
| (5.1) | `scalar_mask` | Erasure/Scalars | equal, given (4.3), for M > 0. For M = 0 it is inside `Setup.scalar_masks` |
| Lemma 5.4 | `Setup.scalar_masks` | Erasure/Scalars | equal, given (4.3) with any constants l and k. 15 and 3 give 41.5 + 34d and 12. The first is at most 42 for p ≤ 1/5000, inside `Setup.contra` |
| Lemma 5.5 | `Setup.level_dev`, `Setup.masks_dev` | Erasure/Residual | equal |
| Lemma 5.6, first bound | `Setup.residual` | Erasure/Residual | equal, given (4.4) with a constant x: 2x + 20 is 70 |
| Lemma 5.6, second bound | `Setup.residual_two` | Erasure/Residual | equal, given (4.5) |
| (5.2) | `Setup.identity_eq` | Erasure/Steps | equal |
| The bounds for the last sum of (5.2) | `residual_cauchy`, `two_cauchy`, `Setup.identity` | Erasure/Assembly | equal |
| (5.3) and the table | `final_numbers` | Erasure/Assembly | equal constants: the right side of (5.3) is negative in both cases, with the numbers of the table. The inequality (5.3) is inside `Setup.contra` |
| Proof of Theorem 1.1 | `Setup.contra`, `erasure` | Erasure/Assembly, Erasure/Main | equal |

## Section 6

| Paper | Lean | File | Comparison |
|---|---|---|---|
| Biased bits, the sum W | `Eb`, `cen` | Erasure/Analytic/Bias | definition |
| Lemma 6.1, (6.1) | `stein_id` | Erasure/Analytic/Bias | equal |
| Lemma 6.2, (6.2) | `Unit.jump_sum` | Erasure/Analytic/Bias | equal, with x/r + r for every r > 0 in place of 2√x |
| Lemma 6.2, (6.3) | `Unit.conc` | Erasure/Analytic/Conc | equal |
| Lemma 6.3 | `Unit.sign_mean`, `shifted` | Erasure/Analytic/SignMean, Erasure/Analytic/Smooth | equal. The second one is the case τ = s |
| (6.4) | `mil_le`, `mul_mil_le` | Erasure/Analytic/Edge | equal for the two bounds, ≤ 1.3 and ≤ 1. The integral and √(π/2) between them are classical |
| Stein's solution | `sol`, `sol_le`, `sol_lip`, `sol_step` | Erasure/Analytic/Edge | inside |

## Section 7

| Paper | Lean | File | Comparison |
|---|---|---|---|
| (7.1), first formula | `abs_eq_int`, `moment_eq`, `one_sub_gauss_int`, `k0_eq_int` | Half/Fourier1d, Half/Moment | classical, cited in the text. Proved in Lean in the cases used: a real number, a finite sum of signs, the standard normal law |
| (7.1), second formula | `Q1_scale` | Erasure/Scalar/Poly | cited in the text, proved in Lean |
| The product of cosines, t ≤ t₀ | `prod_near` | Erasure/Analytic/AbsMean | equal |
| The product of cosines by cells | `prod_far` | Erasure/Analytic/AbsMean | equal |
| Integral over the positive cells | `bump_far` | Erasure/Analytic/Cell | equal, with 2 for the sum of 1/j² |
| The characteristic function of the revealed sum | `mask_moment`, `Pi_low` | Erasure/Scalar/Sparse | inside, integrated and with m² ≤ 2.5p inserted |

## Section 8

| Paper | Lean | File | Comparison |
|---|---|---|---|
| Lemma 8.1, (8.1) | `poly_close` | Erasure/Scalar/Poly | equal |
| (8.2) | `H_eq` | Erasure/Scalar/Poly | equal |
| (8.3) | `R_eq` | Erasure/Scalar/Poly | equal |
| (8.4) | `Dw`, `Pw`, `Dw_eq` | Erasure/Scalar/Factor | equal |
| (8.5) | `change_norm`, `Pw_norm` | Erasure/Scalar/Factor | equal |
| Proof of Proposition 4.3 | `T_close` | Erasure/Analytic/Smoothed | inside |
| Proof of Proposition 4.4 | `even_cost`, `T_even` | Erasure/Analytic/Smoothed | inside |

## Section 9

Here Γ of the text is `M` of the Lean files, and P_r is `stein`. Names in `Noise/` and `SteinTest.third_le` are relative to `Halfspace.Noise`, the others to `Halfspace.Erasure.Scalar`.

| Paper | Lean | File | Comparison |
|---|---|---|---|
| (9.1) | `stein`, `Lip.stein_deriv` | Noise/GaussSpec, Noise/SteinTail | equal |
| Lemma 9.1(a) | `Lip.stein_bound`, `Lip.stein_x_deriv`, `stein_first` | Noise/SteinSolution, Erasure/Scalar/Smooth | equal |
| Lemma 9.1(b), the hypotheses | `SteinTest` | Noise/GaussSpec | definition |
| Lemma 9.1(b), the second derivative | `SteinTest.sol_diff''`, `SteinTest.curvature` | Noise/SteinCurvature | equal |
| Lemma 9.1(b), the third derivative | `SteinTest.third_le` | Erasure/Steps | equal |
| The maximum principle | `barrier_le` | Noise/SteinBarrier | inside |
| The trapezoidal rule | `trapezoid`, `edge_trapezoid` | Erasure/Scalar/Smooth | inside |
| Lemma 9.2 | `smooth_compare` | Erasure/Scalar/Smooth | equal |
| The function q of Lemma 9.3 | `qf_test`, `cap`, `Eg_qf` | Erasure/Scalar/Smooth, Erasure/Scalar/Error | inside |
| Sheppard's formula, E\|Ψ_z(g)\| = G(z) | `sign_arcsin` | Noise/GaussConvolution | classical, cited in the text. Proved in Lean in this one-dimensional form |
| Lemma 9.3 | `scalar_smooth` | Erasure/Scalar/Error | equal, given (4.1) |
| (6.3) with τ = 0, in the weaker form | `smallBall` | Erasure/Scalar/All | equal |
| Lemma 9.4 | `Dw_signed`, `signed_error` | Erasure/Scalar/Factor, Erasure/Scalar/Product | equal, the first one for the products at one t |
| (9.2) | `sign_dist` | Erasure/Scalar/Product | equal |
| Proposition 4.2 with 10 and 1 | `scalarProduct_strong` | Erasure/Scalar/All | equal |

## Sections 10 to 12

| Paper | Lean | File | Comparison |
|---|---|---|---|
| No ties after a small change of the threshold | `threshold_shift` | Erasure/Halfspace | equal |
| The odd lift | `lift`, `stab_lift_le` | Erasure/Halfspace | equal |
| Peres' identity | `peres`, `stab_flip` | Erasure/Halfspace | equal |
| 1 − 2G(√p) = G(1 − 2p) | `G_double` | Erasure/Halfspace | equal |
| Corollary 1.3 from Theorem 1.1(ii) | `stab_strict`, `halfspaceBound_of` | Erasure/Halfspace | equal |
| Constants have V_p = 1 > G(√p) for p < 1 | `value_const`, `const_large` | Erasure/Remarks | equal |
| Proposition 11.1, V_p(f) = p | `value_dictator` | Erasure/Remarks | equal |
| Proposition 11.1, p = 1/2 | `dictator_half` | Erasure/Remarks | equal |
| Proposition 11.1, 1/2 < p < 1 | `dictator_large` | Erasure/Remarks | equal |
