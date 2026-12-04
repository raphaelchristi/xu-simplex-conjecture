# Statement, verification and prior work

Audit date: 2026-12-04. The claim reviewed here is the inequality that Xu identified as the missing step in Conjecture 4.4. The final sentence of his conjecture also draws approximation-theoretic consequences from earlier arguments in his article. The Lean project certifies the uniform inequality and attainment of its bound. It does not separately formalize those approximation theorems.

## Mathematical fidelity

| Xu, Experimental Mathematics 13 (2004), 103–112 | Independent statement and implementation |
|---|---|
| The closed standard simplex in d real coordinates | A function from Fin d to the reals, each coordinate nonnegative, sum at most one, including origin and boundary. |
| Elementary symmetric functions | Sum over subsets of size j of the products of coordinates over the subset. |
| Definition 4.1, base and recurrence | The four signed terms of T₃ and its constant term are explicit in Challenge. The multiplier at degree k is kᵏ times one plus the preceding polynomial at the k-coordinate barycentre. |
| Conjecture 4.4, all integer dimensions d ≥ 6 | The theorem universally quantifies d and x. The index d − 3 is the number of steps above T₃. No dimension cutoff or extra regularity assumption occurs. |
| Uniform norm at most one | A pointwise absolute-value inequality on the full domain. The companion maximum theorem supplies a point attaining one. |

Both the [journal facsimile, Definition 4.1 and Conjecture 4.4](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/EM/expmath/volumes/13/13.1/Xu.pdf) and [the author's revised manuscript](https://pages.uoregon.edu/yuan/paper/Least.pdf) were consulted.

## Proof integrity

The original development was rebuilt with Lean 4.19.0. Its kernel replay accepted all ten project modules in the dependency chain of the universal statement. The publication version uses Lean 4.35.0 and the matching pinned Mathlib release. The statement and solution elaborate independently. All proof files are free of proof placeholders and custom axiom declarations. The separate specification contains one intentional hole for Comparator. The solution has no dependency on that specification.

A transitive axiom audit of the main theorem, sharpness and seven supporting declarations found exactly `propext`, `Classical.choice` and `Quot.sound` for each. The publication build and the local copy of the toolchain Comparator passed. On macOS the local Comparator ran without Linux process isolation on this project's own source. Its statement comparison succeeded. Lean, NanoDa and con-ron accepted the solution export. Con-ron reported 27,176 verified declarations. The workflow provides the sandboxed Linux check. Palomar registration and external mathematical review are distinct from these local checks.

## Literature search and scope of originality

Searches included the paper title, “Conjecture 4.4”, “least deviation”, “simplex”, “Chebyshev”, and “Xu” in combinations, plus the coefficient sequence and literature on extrema of elementary symmetric functions. The [OpenAlex citation index](https://openalex.org/W2152077125) returned eight citing records when queried, including translated editions. This is a limited bibliographic search; no comprehensive claim of priority follows from it.

* Xu gave the polynomial and normalization and treated dimensions three through five. In 2025 Joldes still described the higher-dimensional conjecture as open. [Xu](https://doi.org/10.1080/10586458.2004.10504525), [Joldes, slide 31](https://nuscap.gitlabpages.inria.fr/diapos/mjoldes2025.pdf#page=56)
* Keilson, Eberlein and subsequent authors studied extrema of symmetric multiaffine functions under a fixed-sum constraint. The reduction to equal positive coordinates is a special case of this theory. [Kovačec, Kuhlmann and Riener](https://arxiv.org/abs/1103.0430)
* The identity for the coefficients has an earlier Lean proof. caa1982's argument cancels lower-degree polynomials by finite differences. We adapt that calculation to the indexing of Xu's polynomial and prove agreement with its barycentric definition. [Prior proof, immutable source](https://github.com/lefttosolve2/open-math-agents/blob/81378fdc2a72ea5b3f9a6823f0a4beb66267cf0a/proofs/oeis-a210627.lean)
* Dressler and coauthors compute fixed-monomial results in three variables. Their paper on diagonally determined sets addresses a minimization over homogeneous leading forms with a prescribed sum of coefficients. [Fixed monomials](https://arxiv.org/abs/2405.10438), [diagonally determined sets](https://arxiv.org/abs/2405.19219)
* The result advanced here is the bound for Xu's particular recurrence in every required dimension. The argument combines a signed-weight representation, a uniform five-term estimate for large supports and exact small-support certificates. We found no earlier proof of the complete bound in the sources reviewed. Specialist scrutiny of prior art remains valuable.

## AI contribution

Raphael Valdetaro directed the mathematical investigation and requested the universal statement and audits. OpenAI ChatGPT and Codex contributed to exploratory reasoning, candidate inequalities, exact certificates, Lean proof construction and debugging, literature checks and manuscript drafting. Model versions for each discovery-stage exchange, elapsed effort and costs were not systematically recorded. Human authorship and responsibility for release are subject to the author's approval.
