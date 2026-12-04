# A sharp uniform bound for Xu's simplex polynomials

For every integer $d\ge6$ and every $x\in\mathbb R^d$ with nonnegative coordinates and sum at most one, the polynomial $T_d$ in Yuan Xu's Definition 4.1 satisfies $|T_d(x)|\le1$. At the point with all coordinates equal to $1/d$, it attains one. This proves the uniform inequality in Conjecture 4.4. [Xu's article](https://doi.org/10.1080/10586458.2004.10504525)

[Read the manuscript (PDF)](paper/manuscript.pdf) · [LaTeX source](paper/manuscript.tex) · [Independent statement](Challenge.lean) · [Proved theorem](Solution.lean) · [Fidelity and priority audit](AUDIT.md)

## Reproduce the proof

Install [elan](https://github.com/leanprover/elan) and make its executables available on your PATH. You will also need Git, Python 3, Ruby, and Bash. From a checkout of this repository, run the following commands. The first download needs network access. Lean is pinned by `lean-toolchain` and all package revisions by `lake-manifest.json`.

```sh
bash scripts/get-cache.sh
bash scripts/verify.sh
python3 scripts/certificates.py
```

The first script fetches the imported portion of Mathlib. The second builds the independent statement and the proof, checks the transitive axioms of nine declarations and replays the solution module with Lean's kernel. The Python script reproduces the eleven Bernstein certificates and the two rational comparisons in the manuscript table.

On Linux with working bubblewrap user namespaces, run the additional comparison below. It compares the independently elaborated statement to the solution and checks the exported proof with Lean, NanoDa and con-ron. GitHub Actions runs this check on Ubuntu. Compiling the statement emits one expected warning from its deliberate specification hole. The proof never imports that file.

```sh
bash scripts/verify-comparator.sh
```

To rebuild the paper, run `tectonic paper/manuscript.tex`.

## Reading the formalization

| Question | Declaration |
|---|---|
| Does the polynomial use Xu's barycentric coefficient at each degree? | `XuDefinition.normalizedT`, `XuDefinition.agrees` |
| Why do equal nonzero coordinates suffice? | `XuExtrema.bound_iff_equal_coordinates` |
| How are supports of size at most eleven covered? | `XuFaces.xu_bound_on_face_rays` |
| How are arbitrarily large supports covered? | `XuLarge.odd_mass_large`, `XuWeights.diagonal_bound_large` |
| Do the weights have total mass one and the required signed sum? | `XuWeights.total_weight`, `XuWeights.signed_weight` |
| What is the exact maximum? | `XuDefinition.maximum_one` |

## Authorship and prior work

Raphael Valdetaro directed the investigation. ChatGPT and Codex contributed to discovery, formalization, debugging, and manuscript preparation. The coefficient identity in `XuCoefficients.lean` builds on caa1982's formalization of OEIS A210627. The extremum reduction belongs to the classical theory of symmetric multiaffine functions. The manuscript and audit identify these antecedents. See [attribution notices](NOTICE), [machine-readable credits](formalization.yaml) and [citation metadata](CITATION.cff).

The repository is distributed under the [Apache License 2.0](LICENSE). The [Palomar submission form](https://submit.palomar-registry.org/) accepts a public immutable revision for independent assessment.
