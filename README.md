# Monochromatic peaks in sparse random bipartite graphs

Bowen Zuo and Xiaojuan Luo (corresponding author)<br>
East China University of Science and Technology

[Paper](paper/peaks.pdf) · [LaTeX source](paper/peaks.tex) · [Model](lean/Model.lean) · [Theorem](lean/Peaks.lean) · [Proof guide](PROOF.md)

Fix a positive integer k and a bipartition with deterministic positive side sizes a and b. Set n = a + b. Independently for every vertex, choose its colour uniformly from {1, …, k}. Sample a uniform bijection from the vertices to {1, …, n}. Include each cross edge independently with probability p in (0, 1) and no edges within a side. The colour choices, labelling and graph are mutually independent. Count vertices without a higher-labelled neighbour of the same colour, including isolated vertices.

Along every sequence with n tending to infinity, a/n tending to λ in (0, 1), p tending to zero and np tending to infinity, this count is asymptotically normal after subtracting its actual mean and dividing by its actual standard deviation. The variance is positive in every row. With d = (2λ−1)²/(λ(1−λ)), the variance multiplied by p tends to k(d²+6d+2)/2.

This addresses the diverging-degree part of the bipartite question in [de Panafieu et al., Sections 5.4 and 6](https://arxiv.org/abs/2611.17989v1). The coloured Cayley tree problem has a different graph law.

## Reproduction

The verification commit includes a root-level SHA256SUMS file for all other tracked files. Run `sha256sum --strict -c SHA256SUMS` there before rebuilding.

Use Lean 4.33.1 with the manifest in this repository. On a clean checkout with Elan and Git, run the following from the repository root. Mathlib caches may be used for the pinned dependencies.

```sh
python3 -IB tests/finite.py
cd lean
export LEAN_NUM_THREADS=1
lake exe cache get
bash ../tests/rebuild.sh
```

For the PDF, run pdfLaTeX twice on peaks.tex from the paper directory.
The finite test compares direct enumeration with the conditional product law. It is independent of the proof. The theorem uses no external computation certificate.

## Rights and contributions

The original Lean files, test code and verification scripts are licensed under [Apache 2.0](LICENSE). The paper and accompanying prose are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Mathlib and the other pinned dependencies retain their own licences and are obtained separately.

Bowen Zuo provided the ideas, decisions and methods and coordinated the research. Xiaojuan Luo supervised the overall direction. AI assisted with coding, drafting and verification.

The rebuild script compiles every local module in dependency order before auditing and replaying it. To check the main statement again from the lean directory, use `printf 'import Peaks\n#print axioms Peaks281.sparse_bipartite_peaks\n' | lake env lean --stdin`.
