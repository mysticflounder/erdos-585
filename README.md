# Erdős Problem #585: liminf f(n)/(n ln ln n) ≥ 3.2283 for graphs without two edge-disjoint cycles on one vertex set

Let f(n) be the largest number of edges of an n-vertex graph that does not contain two
edge-disjoint cycles with the same vertex set. We give an explicit constant in the
lower bound of order n log log n: f(n) ≥ 3.2283 · n ln ln n for all large n. This is
proved in Lean 4 with no hypotheses. A second theorem, proved on paper only, shows that
c · n ln ln n edges do not force two edge-disjoint cycles with nested vertex sets of
nearly equal size.

Problem page: https://www.erdosproblems.com/585

## The problem

What is the maximum number of edges that a graph on n vertices can have if it does not
contain two edge-disjoint cycles with the same vertex set?

**We do not determine f(n).** This repository contains lower bounds only.

## Results

Logarithms are natural. For r ≥ 3 let u_r be the unique u in (0,1) with

```text
1 + u + u² + ⋯ + u^(r-1) = r(r-2)/(r-1),
```

and let γ_r = 1/ln(1/u_r). Numerically, γ_3 = 0.99497…, γ_4 = 3.22831…, γ_6 = 10.588….

**Theorem 1** (proved in Lean). Let r ≥ 3. For every c < γ_r and all large n there is a
bipartite graph on n vertices with at least c · n ln ln n edges and no r-regular
subgraph. Therefore

```text
liminf f(n)/(n ln ln n) ≥ γ_4 > 3.2283.
```

For k ≥ 2 pairwise edge-disjoint cycles with a common vertex set the same bound holds
with γ_{2k} in place of γ_4, and γ_{2k} = (2 + o(1)) k² as k → ∞.

**Theorem 2** (in [`proof.md`](proof.md), not formalized). For every ε > 0 there is c > 0
such that for all large n there is a bipartite graph on n vertices with at least
c · n ln ln n edges in which any two edge-disjoint cycles C₁, C₂ satisfy

- (a) |V(C₁) ∩ V(C₂)| ≤ (3/8 + ε)(|V(C₁)| + |V(C₂)|);
- (b) if V(C₁) ⊆ V(C₂), then |V(C₁)| ≤ (1/3 + ε)|V(C₂)|.

Both proofs count configurations in a random bipartite graph. For Theorem 1 the link to
the problem is that the union of k edge-disjoint cycles on one vertex set is a
2k-regular subgraph.

## What is new and earlier work

**The order of the lower bound was known.**

- L. Pyber, V. Rödl and E. Szemerédi, *Dense graphs without 3-regular subgraphs*,
  J. Combin. Theory Ser. B 63 (1995), 41–54, proved f(n) ≥ c · n log log n for some
  c > 0. We could not get this paper. The papers below quote it without a value for c. A
  secondhand summary reports that the construction has (1/2) n log₁₀ log₁₀ n edges on
  fewer than 2n vertices. That would give a constant of about 0.1 for natural
  logarithms, above the 1/28 in the table and far below 3.2283. We have not checked this
  against the paper.
- D. Chakraborti, O. Janzer, A. Methuku and R. Montgomery, *Regular subgraphs at every
  density*, [arXiv:2411.11785](https://arxiv.org/abs/2411.11785) (November 2024),
  Proposition 1.6, construct graphs of average degree at least c · r² log(log n / r) with
  no r-regular subgraph, with c > 0 not specified (logarithms to
  base 2 there). So the order k² for k cycles was known
  too. Our random graph has the form of theirs, which they describe as a modification of
  the construction of Pyber, Rödl and Szemerédi.

**Explicit constants before this work**, in the sources that we read:

| Lower bound, for large n | Source | Date |
|---|---|---|
| average degree (1/400) r² log(log n / r) with no r-regular subgraph, only for r above a large constant (logarithms to base 2) | arXiv:2411.11785, Proposition 5.1 | November 2024 |
| f(n) ≥ (1/28) n ln ln n | [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents), Lean | 2 December 2026 |
| (1/60) n ln ln n edges with no q-regular subgraph for any q ≥ 3 | [Svyable/erdos-182](https://github.com/Svyable/erdos-182), Lean, on Problem 182 | 12 December 2026 |
| **f(n) ≥ 3.2283 n ln ln n** | this repository | December 2026 |

We read the statements in the two Lean repositories and did not compile them.

**Upper bounds.** D. Chakraborti, O. Janzer, A. Methuku and R. Montgomery, *Edge-disjoint
cycles with the same vertex set*, Adv. Math. 469 (2025), 110228
([arXiv:2404.07190](https://arxiv.org/abs/2404.07190)), proved f(n) ≤ n (log n)^O(1).
X. Wang and G. Yu, *A Solution to Erdős's Problem on Edge-Disjoint Cycles*,
[hexagon:2612.05410v1](https://hexagonmath.org/2612.05410v1) (21 December 2026, not
refereed), claim f(n) = Θ(n log log n), and Θ(k² n log log n) for k cycles. Their
constants are not specified. We have not verified their proof, and nothing here depends
on it. If it is right, the order of f(n) is settled, and the constant is what remains.

**Nested cycles.** B. Bollobás (1978), as cited in arXiv:2404.07190, proved that some
linear number of edges forces two edge-disjoint cycles with V(C₁) ⊆ V(C₂). J. Johnson,
*Graphs of unbounded average degree with arbitrarily small chord ratios*,
[Zenodo 25123338](https://doi.org/10.5281/zenodo.25123338) (12 December 2026, not
refereed), claims that for all D and δ > 0 there are graphs with at least D · n edges in
which every cycle C has at most δ|V(C)| chords. Every edge of C₁ is a chord of C₂, so his
theorem would give |V(C₁)| ≤ δ|V(C₂)| for all nested pairs, for every δ, at any fixed
average degree. It does not reach n ln ln n edges, which is the range of our Theorem 2.

**Ours, as far as we know.**

- The constants γ_r, and with them γ_4 > 3.2283 for the problem and
  γ_{2k} = (2 + o(1)) k² for k cycles.
- Theorem 2: the ratios 1/3 + ε and 3/8 + ε at c · n ln ln n edges. That a linear number
  of edges does not force a nested pair of comparable sizes is not claimed as ours, in
  view of Johnson's paper.
- The Lean proof of Theorem 1.

The search for earlier work (last run on 26 December 2026) covered the problem page and
its thread, arXiv, GitHub, Zenodo and the papers above. Some sources were read only as a
README, an abstract or a theorem statement. The 1995 paper and Bollobás's text were not
read, so we cannot rule out that the 1995 paper contains a larger constant than the
summary above reports. If you know of earlier work,
please open an issue.

## Lean formalization

Lean v4.37.0, Mathlib v4.37.0. The proof is in [`Erdos585/Main.lean`](Erdos585/Main.lean).
It covers Theorem 1 in full. Theorem 2 is not formalized.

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

Build:

```bash
lake exe cache get    # Mathlib build cache
lake build            # the project library
```

To check the statements without reading the project, read
[`comparator/Headline/Challenge.lean`](comparator/Headline/Challenge.lean), which imports
Mathlib only and writes out every definition. Then run

```bash
comparator/check-conformance.sh    # build and axiom audit
```

and the [leanprover/comparator](https://github.com/leanprover/comparator) as described in
[`comparator/README.md`](comparator/README.md).

## Supporting programs

The proofs do not use them. Both were written by the AI referee; run them with
`uv run <file>`.

- `ref1_checks.py`: the constants γ_r, the linear programs behind Theorems 1 and 2, the
  union bound on tiny instances, and the counting identities on random pairs of cycles.
- `ref1_nested.py`: the inequalities of Theorem 2(b) on random nested pairs.

## How this was produced and checked

- AI agents (Anthropic Claude models, among them claude-opus-5-6) wrote the proof, the
  programs and the Lean code in a sweep of the Erdős problems in December 2026.
- One AI referee of the same model family checked the proof line by line and confirmed
  it: [`referee/0585-proof1.json`](referee/0585-proof1.json). The report is unedited; its
  paths `work/0585/…` refer to the root of this repository. It predates the Lean proof
  and the wider search for earlier work.
- No human has peer-reviewed this work. Theorem 1 is checked by the Lean kernel, and by
  the comparator as described above. Theorem 2 rests on `proof.md` and the AI referee
  alone.

## Licence

See [`LICENSE`](LICENSE): CC BY 4.0 for text and data, MIT for code, including the Lean
code.
