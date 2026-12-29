# No balanced function is easier to predict from a small random sample than the limit of majorities

Shrish Premkrishna · December 28, 2026

[Paper (PDF)](paper/erasure.pdf) · [LaTeX source](paper/erasure.tex) · [Each statement and its Lean theorem](claims.md)

Every statement of ours in the paper is proved in Lean. Results of others that we only cite are not: the limit for majorities is a hypothesis in the Lean form of Corollary 1.2.

Each bit of a uniform point X of {−1, 1}ⁿ is revealed with probability p and erased otherwise. How well can f(X) be predicted from the revealed bits? For f with values in [−1, 1] let V_p(f) be the mean absolute value of the conditional expectation of f(X) given the revealed bits. For f with values ±1 the best prediction is right with probability (1 + V_p(f))/2. For majorities on n bits, n odd, V_p tends to (2/π) arcsin √p as n → ∞.

**Theorem 1.1.** For every n and every f : {−1, 1}ⁿ → [−1, 1]
- V_p(f) < (2/π) arcsin √p for 0 < p ≤ 1/40000, if f has mean zero,
- V_p(f) < (2/π) arcsin √p for 0 < p ≤ 1/5000, if f is odd.

There is no condition on influences, and the ranges of p do not depend on n. [A second paper](https://github.com/ShrishPremkrishna/random-erasures-wide) proves the same statements for p ≤ 1/50 (mean zero) and p ≤ 1/20 (odd). The first part proves Conjecture 2 of [Kamath, Kumar and Manurangsi](https://arxiv.org/abs/2604.06590) ("Refined NICD-E", stated for all 0 < p < 1/2) for p ≤ 1/40000.

**Corollary 1.3.** Every halfspace, with any threshold and either value at ties, has noise stability S_r(f) > (2/π) arcsin r for 1 − 1/2500 ≤ r < 1. Equivalently, for 0 < ε ≤ 1/5000 independent flips of the bits with probability ε change its value with probability less than (2/π) arcsin √ε. The first statement is [Gopi's conjecture](https://gopisivakanth.github.io/files/UndergraduateThesis_IITBombay.pdf) on an explicit interval. [Our earlier paper](https://github.com/ShrishPremkrishna/halfspace-noise-stability) has the inequality near r = 1 without a value for the interval.

**What it does not give.** This paper does not treat general balanced functions for 1/40000 < p < 1/2. The theorem does not say that majority is the best function on n bits. For fixed odd n ≥ 5 it is not, except for small p, by examples of [Ivanisvili and Xie](https://arxiv.org/abs/2510.20013) and of Kamath, Kumar and Manurangsi. The mean zero is needed: the constant function 1 has V_p = 1. At p = 1/2 a single coordinate f(x) = x_i gives equality, and for 1/2 < p < 1 it exceeds (2/π) arcsin √p (Proposition 11.1).

**What was known.** [Wen](https://github.com/LUOLINGc325/EDGE-Public/tree/31ec557648be74e08b66dc5161cf6b9b536c6875/papers/bec-greedy-prefix-instability) proved V_p(f) ≤ (2/π)√(p/(1−2p)) + 4p for all f of mean zero, and [Eriksson](https://airr.science/papers/ARR-2026-0ACVGCPEJW9V2RPB/) that the supremum over balanced sign functions is (2/π)√p + p^(3/2)/(3π) + O(p^(31/20)) as p → 0. Both name the exact inequality as open. For functions of mean zero with small influences [Mossel](https://arxiv.org/abs/math/0703683) proved it for every p up to an error. For n odd and odd functions that are invariant under permutations of the bits, it holds for all p ≤ 1/2, by a theorem of [Sakai](https://github.com/toyotakasakai/majority-most-predictable-lean/tree/bf9327d9659fe94c574217e715e2a0c8d04dc609) that majority is the best of these and a remark of Kamath, Kumar and Manurangsi that it does not exceed its limit. For a fixed odd n majority is best for small p (Ivanisvili and Xie), for n ≥ 5 at least for p < 2/((n+2)(n−1)) (Kamath, Kumar and Manurangsi). Like Wen and Eriksson we take one direction from the linear coefficients of the prediction. The difference is that the same polynomial, up to a scalar factor, is subtracted from f and from the prediction in all odd degrees, so that no error term remains. Section 1.2 of the paper has the details.

**What is formal.** [lean/Challenge.lean](lean/Challenge.lean) states the results with mathlib alone, among them the conjecture in the words of its authors with p ≤ 1/40000 added. [lean/Final.lean](lean/Final.lean) has the proofs, with the axioms `propext`, `Classical.choice` and `Quot.sound` and no others. [claims.md](claims.md) compares the statements of the paper with their Lean declarations, and [lean/README.md](lean/README.md) says how to check the proof. Corollary 1.2 (for 0 < p ≤ 1/40000 the supremum of V_p(f) over all n and all f of mean zero with values ±1 is (2/π) arcsin √p, and it is not attained) follows from Theorem 1.1 and the known limit for majorities, which is cited and is a hypothesis of the theorem `supremum` in [lean/Erasure/Remarks.lean](lean/Erasure/Remarks.lean).

AI systems (Anthropic Claude and OpenAI Codex) found the proof, formalized it, searched the literature and wrote the paper. No person has checked it. The search was not exhaustive.

`make pdf` builds the paper with latexmk and pdfLaTeX. `make check` checks the references, looks up the names of the claim index in the Lean files and compares the constants of the paper and some identities on small cubes, in Python 3.10 or later without other packages. It does not repeat the proof.

The text is under [CC BY 4.0](LICENSE-PAPER.txt), the files in `lean/` under the [MIT License](lean/LICENSE).
