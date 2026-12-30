# Erdős Problem #585: two edge-disjoint cycles on one vertex set

Problem page: https://www.erdosproblems.com/585

Let f(n) be the largest number of edges of an n-vertex graph that does not contain two
edge-disjoint cycles with the same vertex set. **We do not determine f(n).**

This repository holds a paper, a Lean 4 proof of the lower bound
f(n) ≥ 3.2283 · n ln ln n for all large n, and a theorem on overlapping and nested
cycles that has a paper proof only. We claim no priority for the constant 3.2283: see
[Concurrent work](#concurrent-work).

**Paper:** [`paper/erdos-585.pdf`](paper/erdos-585.pdf), source
[`paper/erdos-585.tex`](paper/erdos-585.tex).

## Prior and concurrent work

### Order of magnitude

- L. Pyber, V. Rödl and E. Szemerédi (J. Combin. Theory Ser. B 63 (1995), 41–54,
  [doi:10.1006/jctb.1995.1004](https://doi.org/10.1006/jctb.1995.1004)) constructed graphs
  with order n log log n edges and no k-regular subgraph for any k ≥ 3. Two edge-disjoint
  cycles on one vertex set form a 4-regular subgraph, so f(n) ≥ c · n log log n. We have not
  read this paper. The introduction of Chakraborti et al. (next item) says that its authors
  themselves obtained this bound for two edge-disjoint cycles on one vertex set, and a
  [public record of the paper](https://github.com/plasma-ai/erdos) places the remark in its
  concluding section (p. 53).
- D. Chakraborti, O. Janzer, A. Methuku and R. Montgomery, *Edge-disjoint cycles with the
  same vertex set*, Adv. Math. 469 (2025), 110228
  ([arXiv:2404.07190](https://arxiv.org/abs/2404.07190)): f(n) ≤ n (log n)^O(1).
- X. Wang and G. Yu, [hexagon:2612.05410v1](https://hexagonmath.org/2612.05410v1)
  (21 December 2026, not refereed): claim f(n) = Θ(n log log n). We have not verified their
  proof, and no theorem here uses it.
- For graphs with no r-regular subgraph, r fixed, the order n log log n is exact
  (O. Janzer and B. Sudakov, Forum Math. Pi 11 (2023), e19). The dependence r² is in
  D. Chakraborti et al., *Regular subgraphs at every density*
  ([arXiv:2411.11785](https://arxiv.org/abs/2411.11785), November 2024). So the order k²
  for k cycles was known.

### Concurrent work

[palmentropyc/erdos-585](https://github.com/palmentropyc/erdos-585) (27 December 2026;
written by an AI system, with no human check) states our Theorem 1 for every r ≥ 3, with
the same constants, including 3.2283, and the same bound for k cycles, using the same kind
of random graph and count (of the growth γ_r = (1/2 + o(1)) r² it states the lower side).
It also gives an explicit range that we do not have: f(n) > 3 n ln ln n once ln ln n ≥ 200. We have read its proof but not audited it.
**We claim no priority for Theorem 1.**

### Explicit constants found elsewhere

Lower bounds of the form c · n ln ln n edges. We did not compile the Lean developments.

| c | Source | Date |
|---|---|---|
| about 0.217 | the 1995 construction; computed by us from the description in the public record above | 1995 |
| about 0.361 | the sketch of that construction in [arXiv:2204.12455](https://arxiv.org/abs/2204.12455), Section 2; computed by us, no constant is claimed there | April 2022 |
| 1/60 | [plby/lean-proofs](https://github.com/plby/lean-proofs), `ErdosProblems/Erdos182/Lower.lean`, Lean | 17 August 2026 |
| 1/28 | [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents), Lean | 2 December 2026 |
| 1/30 | [dumbjack/erdos-585-lower-bound-lean](https://github.com/dumbjack/erdos-585-lower-bound-lean), Lean | 27 December 2026 |
| 3.2283 | [palmentropyc/erdos-585](https://github.com/palmentropyc/erdos-585), paper proof | 27 December 2026 |

Two further statements are not in the table. arXiv:2411.11785, Proposition 5.1, has average
degree (1/400) r² log₂(log₂ n / r), for c⁻¹ ≤ r ≤ c log₂ n with c > 0 not specified. B. Janzer,
R. Steiner and B. Sudakov ([arXiv:2410.02437](https://arxiv.org/abs/2410.02437), Section 2)
reprove the 1995 theorem with (1/10) log log n classes, which gives a smaller constant than the
first two rows.

### Nested cycles

Edge-disjoint cycles C₁, C₂ are nested if V(C₁) ⊆ V(C₂). A linear number of edges forces a
nested pair (B. Bollobás 1978, as reported in arXiv:2404.07190; extensions by Chen, Erdős
and Staton 1996 and by Fernández, Kim, Kim and Liu 2022). None of these bounds the ratio of
the two lengths from below.

Every edge of C₁ is a chord of C₂. Two unrefereed preprints claim that no linear number of
edges forces a cycle C with at least c|C| chords, for any fixed c > 0:
J. Johnson ([Zenodo 25123338](https://doi.org/10.5281/zenodo.25123338), 12 December 2026)
and J. Kim ([arXiv:2612.43242](https://arxiv.org/abs/2612.43242), 27 December 2026).
Conditional on either, a linear number of edges does not force a nested pair with
|V(C₁)| ≥ θ|V(C₂)|, for any fixed θ > 0. For the case c = 1, X. Wang
([arXiv:2612.28629](https://arxiv.org/abs/2612.28629), 17 December 2026, not refereed) also
claims a superlinear lower bound. For fixed c these claims concern o(n ln ln n) edges, so
none of them gives Theorem 2.

### Small n

The bounds here are asymptotic. Related finite work: exact values in
[OEIS A402994](https://oeis.org/A402994); A. Albayrak, explicit constructions
([Zenodo 24736092](https://doi.org/10.5281/zenodo.24736092), first version 1 December 2026);
[PanoramicaSystems/erdos585-order17](https://github.com/PanoramicaSystems/erdos585-order17)
(23 December, claims f(17) = 58);
[Aleznox/erdos-585](https://github.com/Aleznox/erdos-585) (24 December, f(18) ≥ 62);
[rolottr/erdos-585-explicit-lower-bounds](https://github.com/rolottr/erdos-585-explicit-lower-bounds)
(25 December).

## Results in this repository

Logarithms are natural. For r ≥ 3 let u_r be the unique u in (0,1) with

```text
1 + u + u² + ⋯ + u^(r-1) = r(r-2)/(r-1),
```

and let γ_r = 1/ln(1/u_r). Numerically, γ_3 = 0.99497…, γ_4 = 3.22831…, γ_6 = 10.58799….

**Theorem 1** (PROVEN; checked in Lean; also stated by palmentropyc/erdos-585).
Let r ≥ 3. For every c < γ_r and all large n there is a bipartite graph on n vertices with
at least c · n ln ln n edges and no r-regular subgraph. Therefore

```text
liminf f(n)/(n ln ln n) ≥ γ_4 > 3.2283.
```

For k ≥ 2 pairwise edge-disjoint cycles with a common vertex set the same bound holds with
γ_{2k} in place of γ_4, and γ_{2k} = (2 + o(1)) k².

**Theorem 2** (PROVEN on paper, AI-checked; not formalized). For every ε > 0 there is c > 0
such that for all large n there is a bipartite graph on n vertices with at least
c · n ln ln n edges in which any two edge-disjoint cycles C₁, C₂ satisfy

- (a) |V(C₁) ∩ V(C₂)| ≤ (3/8 + ε)(|V(C₁)| + |V(C₂)|);
- (b) if V(C₁) ⊆ V(C₂), then |V(C₁)| ≤ (1/3 + ε)|V(C₂)|.

So for every θ > 1/3, c(θ) · n ln ln n edges do not force a nested pair with
|V(C₁)| ≥ θ|V(C₂)|. For θ in (1/3, 1] the largest number of edges without such a pair has
order n ln ln n, conditional on the upper bound of Wang and Yu. For θ ≤ 1/3 the order is
open.

Here PROVEN means a proof that passed an AI audit. No human mathematician has reviewed
either theorem.

**What we believe is ours:** Theorem 2, and the Lean proof of Theorem 1 with these
constants. A search on 29 December 2026 found neither elsewhere. It covered arXiv, Hexagon,
Project Diderot, GitHub, erdosproblems.com, the Plasma wiki, zbMATH Open, Zenodo, HAL,
aiXiv, OpenAlex, OEIS, community trackers, viXra and rxiv (by web search only),
TheoremSearch, Matlas, our own paper collection and the open web. It did not reach
MathSciNet or the full text of the 1995 paper. If you know of earlier work, please open an
issue.

## Lean formalization

Lean v4.37.0, Mathlib v4.37.0. The proof is in [`Erdos585/Main.lean`](Erdos585/Main.lean).
It covers Theorem 1. Theorem 2 is not formalized.

```lean
theorem Erdos585.erdos_585 :
    (∀ r : ℕ, 3 ≤ r → ∀ c : ℝ, c < gammaConst r →
      ∀ᶠ N : ℕ in atTop, ∃ G : SimpleGraph (Fin N), G.IsBipartite ∧
        ¬ HasRegularSubgraph G r ∧
        c * N * Real.log (Real.log N) ≤ (G.edgeSet.ncard : ℝ)) ∧
    (((gammaConst 4 : ℝ) : EReal) ≤ liminf (fun N : ℕ =>
        (((f N : ℝ) / (N * Real.log (Real.log N)) : ℝ) : EReal)) atTop ∧
      3.2283 < gammaConst 4) ∧
    (∀ k : ℕ, 2 ≤ k → ((gammaConst (2 * k) : ℝ) : EReal) ≤ liminf (fun N : ℕ =>
        (((maxEdges k N : ℝ) / (N * Real.log (Real.log N)) : ℝ) : EReal)) atTop) ∧
    Tendsto (fun k : ℕ => gammaConst (2 * k) / (k : ℝ) ^ 2) atTop (𝓝 2)

theorem Erdos585.erdos_585_numeric :
    ∀ᶠ N : ℕ in atTop, 3.2283 * N * Real.log (Real.log N) ≤ (f N : ℝ)
```

`Erdos585.existsUnique_isRoot` proves that u_r exists and is unique for r ≥ 3.

- **External hypotheses:** none.
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry` and no
  `native_decide` in the project library. The three `sorry` proofs in
  `comparator/Headline/Challenge.lean` are intended: that file only states the theorems.

### Build and check

With [elan](https://github.com/leanprover/elan) installed, from the root of this repository:

```bash
lake exe cache get               # Mathlib build cache
lake build                       # the library Erdos585
lake build Headline              # comparator/Headline: Challenge and Solution
comparator/check-conformance.sh  # axiom audit of the three theorems
```

To check what is claimed without reading the project, read
[`comparator/Headline/Challenge.lean`](comparator/Headline/Challenge.lean), which imports
Mathlib only and writes out every definition. The full
[leanprover/comparator](https://github.com/leanprover/comparator) run, which also checks
that the proved statements are the ones in that file, is described in
[`comparator/README.md`](comparator/README.md). The workflow
[`comparator.yml`](.github/workflows/comparator.yml) runs both.

### Paper

```bash
cd paper && latexmk -pdf erdos-585.tex
```

## Other files

- [`proof.md`](proof.md): the working note that the Lean code follows; its section and
  equation numbers are cited in the Lean comments. The paper is the reference version.
- [`checks/`](checks/): finite checks of the constants and of the identities and
  inequalities used for Theorems 1 and 2 on small random instances. They do not test the
  asymptotic statements. Run them with `uv run checks/<file>`.

## How this was produced and checked

- AI agents (Anthropic Claude models, among them claude-opus-5-6) wrote the proofs, the
  Lean code and the check programs in December 2026. The paper and this README were written
  on 29 December 2026 by an AI agent (claude-sonnet-5-6).
- Theorem 1 is checked by the Lean kernel and by the comparator.
- Theorem 2 has no formal proof. One AI referee of the same model family as the author of
  the proof checked it line by line and found no gap, and the agent that wrote the paper
  rederived each step.
- A further AI agent (claude-sonnet-5-6), which had written neither the proofs nor the paper,
  audited the paper on 29 December 2026: it rederived the proofs of both theorems, compared
  Theorem 1 with `Challenge.lean`, and checked the references against the sources it could
  open. It found no error in the theorems or proofs; it corrected statements about other work.
- No human mathematician has peer-reviewed this work.

## How to cite

DOI (all versions): [10.5281/zenodo.25786940](https://doi.org/10.5281/zenodo.25786940).

See [`CITATION.cff`](CITATION.cff). In BibTeX:

```bibtex
@misc{McKenna2026Erdos585,
  author       = {McKenna, Adam},
  title        = {Overlapping and nested edge-disjoint cycles, with a formalized lower bound
                  for {Erd\H{o}s} {Problem} 585},
  year         = {2026},
  version      = {1.0.0},
  doi          = {10.5281/zenodo.25786940},
  howpublished = {\url{https://github.com/mysticflounder/erdos-585}},
  note         = {Paper and Lean formalization}
}
```

For the constants of Theorem 1, cite palmentropyc/erdos-585 as well.

## Licence

See [`LICENSE`](LICENSE): CC BY 4.0 for text, including the paper, and data; MIT for code,
including the Lean code.
