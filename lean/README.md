# No balanced function is easier to predict from a small random sample than the limit of majorities: the Lean proof

[Challenge.lean](Challenge.lean) states the results from mathlib alone. All names are relative to `RandomErasures`.

| Statement | In the [paper](../paper/erasure.pdf) |
|---|---|
| `main` | Theorem 1.1, both parts |
| `mainPredictions` | Theorem 1.1(i) for every prediction from the revealed bits |
| `conjecture` | Conjecture 2 of Kamath, Kumar and Manurangsi, arXiv:2604.06590, in the words of that paper, with p ≤ 1/40000 added |
| `corollary` | Corollary 1.3 for the noise stability, with every threshold and both values at ties |
| `corollaryFlips` | Corollary 1.3 for independent flips |
| `withoutBalance` | an altered statement, without the mean zero. It is false |

[Final.lean](Final.lean) proves the first five and refutes the last. The proof itself is for the statements of [Erasure/Statement.lean](Erasure/Statement.lean), which also uses mathlib alone and has the same definitions of the mean, the conditional mean and V_p. [Erasure/Final.lean](Erasure/Final.lean) proves them (`balanced_family`, `balanced_mean`, `refined_NICD`, `odd_family`, `odd_mean`, `halfspaces`), and [Erasure/Controls.lean](Erasure/Controls.lean) refutes the second without the mean zero and the fifth at p = .99. [Erasure/Remarks.lean](Erasure/Remarks.lean) proves Corollary 1.2 (`supremum`, with the cited limit for majorities as a hypothesis), the statements on the best prediction and those of Section 11. [Erasure/Steps.lean](Erasure/Steps.lean) proves some steps of the paper in the form of the text.

| Folder | Content |
|---|---|
| `Erasure/` | the proof of this paper. [claims.md](../claims.md) maps the paper to its declarations |
| `Half/`, `Noise/` | 25 files of [halfspace-noise-stability](https://github.com/ShrishPremkrishna/halfspace-noise-stability/tree/fc1d8cf31119dade6875449fc20848c3ebf56053/lean) (commit fc1d8cf), copied unchanged. `shasum -a 256 -c unchanged.sha256` compares them. Their comments refer to the paper there |

Notation: κ is `k0`, G is `G`, B is `B4 v`, α(F, v) is `cost F v` (A in some comments), d is written `√p`.

## Check the proof

Use Bash, Python 3.10 or later, Git and [elan](https://github.com/leanprover/elan) in its default location. The toolchain and the manifest pin Lean and mathlib to v4.37.0-rc2. In this folder run

```bash
lake exe cache get
JOBS=1 python3 build.py
```

This first scans all sources, without their comments, for `sorry`, `axiom`, `native_decide` and other words that could weaken the check, and stops at a hit (`python3 build.py --scan` does only this). Then it compiles `Audit.lean` and all files it imports, which are all files here. It stops at an error, at `sorry` and at an axiom report with an axiom other than `propext`, `Classical.choice` and `Quot.sound`, and compares the report with [audit.txt](audit.txt).

On December 28, 2026 all 64 files (25 copied, 39 new with 6,073 lines) were compiled in one run into a folder that was empty at the start, two at a time, on an Apple M4 Pro under other load. The run took 744 seconds, and the compile times add up to 1398 seconds. No compilation had a peak memory footprint above 0.8 GB or a peak resident size above 3.6 GB. [ledger.txt](ledger.txt) has the SHA-256 of each source with its time and memory, and [audit.txt](audit.txt) the 29 axiom reports, with no axiom other than `propext`, `Classical.choice` and `Quot.sound`.

[second-kernel.sh](second-kernel.sh) exports the proofs of the five statements in `Final.lean` and of 16 further statements of the paper, among them Corollary 1.2 (`supremum`), Proposition 11.1 and Proposition 4.2 with 10 and 1. Two proof checkers written independently of Lean's kernel read them, and one of them compares the five statements with those of `Challenge.lean`.

On December 28, 2026, after the build above and for the sources with the hashes in `ledger.txt`, both accepted the 21 theorems with everything they use, mathlib included. The export has 504,670,356 bytes (SHA-256 `e9048c1f9eb742afc90a8fee5213244564a31e69cde026a185b6fed755c8c1a1`). `con-leche` accepted all 60,044 declarations in verified mode and matched the five statements with those of `Challenge.lean`. It refused the same proof when the second statement is replaced by `withoutBalance`, because the theorem has another type there. `nanoda` checked 62,233 declarations without a type error, with only the three standard axioms permitted. It also reported that it could not print the list of axioms, which is an error of its printer.
