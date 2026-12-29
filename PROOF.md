# Statement and proof map

Theorem 1 in [the paper](paper/peaks.pdf) corresponds to `Peaks281.sparse_bipartite_peaks : Peaks281.Goal281`. Its contract is in [Model.lean](lean/Model.lean). Each row has two positive deterministic sizes, an edge probability strictly between zero and one, and no restriction tying its total to the sequence index. The total tends to infinity. The first-side fraction converges to an interior value, the probability vanishes and their total size times the probability diverges. Every fixed positive integer palette size is allowed. The joint conclusions include positive finite-row variance, a positive limiting constant, the scaled variance limit and convergence in distribution to the standard Gaussian using each row's own mean and variance.

## Model

`Label` is an equivalence from the disjoint union of the sides to the entire label set. Zero-based labels and colours are shifted by one for the paper. The comparisons and equality tests are invariant under that shift. The law is a product of the uniform measure on equivalences, independent uniform colours and independent Bernoulli edges. The true edge value has mass p. `peak` quantifies over every vertex and accepts the empty-neighbour case. The sample space is finite. In [Positive](lean/Positive.lean) every atom has positive probability. Empty and complete edge configurations with the same monochromatic colouring and fixed labels witness distinct counts.

## Logical dependencies

| Paper | Main files and purpose |
| --- | --- |
| Sections 1–2 | [Rank](lean/Rank.lean) proves that sorting independent continuous times generates the given law. [Edge](lean/Edge.lean) proves conditional independence by disjoint edge ownership, and the mean and variance identities. [MarkBridge](lean/MarkBridge.lean) pairs times and colours on the original fixed sides. |
| (2)–(3) | [Projection](lean/Projection.lean), [Coordinates](lean/Coordinates.lean), [OrthBase](lean/OrthBase.lean) and [Orthog](lean/Orthog.lean) identify the single-input effects, average the two shores and prove orthogonality to the combined projection. |
| (4)–(9) | [Moments](lean/Moments.lean) integrates two products against one shared vector. [MarkMoments](lean/MarkMoments.lean) and [Kernel](lean/Kernel.lean) bound the first fluctuation. [Center](lean/Center.lean), [Shared](lean/Shared.lean) and [Triangle](lean/Triangle.lean) remove the linear term and bound the remainder for either sign of the covariance. [Shore](lean/Shore.lean) and [Remainder](lean/Remainder.lean) give the two-shore bound. |
| (10)–(15) | [Asym](lean/Asym.lean) handles the deterministic limits and endpoints. [Input](lean/Input.lean) computes the projection variance. [Variance](lean/Variance.lean) controls the conditional variance and combines the finite identities. |
| (16)–(17) | [CF](lean/CF.lean), Edge and [Combine](lean/Combine.lean) give the characteristic-function estimates with a non-sharp uniform constant. [Finite](lean/Finite.lean) and [Join](lean/Join.lean) connect them to the actual row law. [Normal](lean/Normal.lean) handles moving frequencies and applies the continuity theorem. |
| Theorem 1 | [Bridge](lean/Bridge.lean) combines the two limits. [Peaks](lean/Peaks.lean) supplies all remaining finite hypotheses with no further assumptions. |

The finite tests and the slow-growth centring illustration in Section 6 are explanatory. The latter is a separate pencil-and-paper example, outside the Lean theorem. The proof makes no assumption about its validity. Neither the scheduling reduction in the cited paper nor results for other graph laws are assumptions of the theorem.

The proof uses the pinned mathlib development for probability, analysis and algebra. No external numerical certificate, unproved graph hypothesis, or independence across different sequence rows is required. All named project declarations are listed in [the audit inventory](tests/declarations.tsv).
