/-
Copyright (c) 2026 mysticflounder. Released under the MIT license as described in the file LICENSE.
-/
import Mathlib

/-!
# Erdős problem 585, explicit lower constant: comparator challenge module

This file imports Mathlib only. It writes out every definition that the headline theorems use and
states the theorems with `sorry` proofs. To see what is claimed, read this file; nothing from the
project has to be trusted.

Let `f N` be the maximum number of edges of a graph on `N` vertices that does not contain two
edge-disjoint cycles with the same vertex set. The theorems give a **lower** bound for `f` with an
explicit constant. They give no upper bound.

`Solution.lean` proves the same statements from the project library.
-/

open Filter Topology Finset

namespace Headline

/-- `G` has a (nonempty) `r`-regular subgraph, not necessarily induced or spanning. -/
def HasRegularSubgraph {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ H : G.Subgraph, H.verts.Nonempty ∧ ∀ v ∈ H.verts, (H.neighborSet v).ncard = r

/-- `G` contains `k` pairwise edge-disjoint cycles that all have the same vertex set. -/
def HasEdgeDisjointCycles {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (u : Fin k → V) (p : ∀ i, G.Walk (u i) (u i)),
    (∀ i, (p i).IsCycle) ∧
    (∀ i j, i ≠ j → List.Disjoint (p i).edges (p j).edges) ∧
    (∀ i j w, w ∈ (p i).support ↔ w ∈ (p j).support)

/-- `maxEdges k N` is the maximum number of edges of a graph on `N` vertices that does not contain
`k` pairwise edge-disjoint cycles with the same vertex set. The set of edge counts is finite, so
for `k ≥ 2`, where it is not empty, the supremum in `ℕ` is a maximum. -/
noncomputable def maxEdges (k N : ℕ) : ℕ :=
  sSup {e | ∃ G : SimpleGraph (Fin N), ¬ HasEdgeDisjointCycles G k ∧ G.edgeSet.ncard = e}

/-- The function `f` of Erdős Problem 585: the case of two cycles. -/
noncomputable def f (N : ℕ) : ℕ := maxEdges 2 N

/-- `u` is a root in `(0,1)` of `1 + u + ⋯ + u^(r-1) = r (r - 2) / (r - 1)`. -/
def IsRoot (r : ℕ) (u : ℝ) : Prop :=
  u ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∑ i ∈ range r, u ^ i = (r : ℝ) * ((r : ℝ) - 2) / ((r : ℝ) - 1)

open Classical in
/-- The number `u_r`. For `r ≥ 3` it is the unique root of the equation in `IsRoot`, by
`existsUnique_isRoot` below; for other `r` the value is irrelevant. -/
noncomputable def uRoot (r : ℕ) : ℝ := if h : ∃ u, IsRoot r u then h.choose else 0

/-- `γ_r = 1 / ln (1 / u_r)`. -/
noncomputable def gammaConst (r : ℕ) : ℝ := 1 / Real.log (1 / uRoot r)

/-- For `r ≥ 3` the number `u_r` exists and is unique. -/
theorem existsUnique_isRoot {r : ℕ} (hr : 3 ≤ r) : ∃! u, IsRoot r u :=
  sorry

/-- **Erdős Problem 585, explicit lower constant.**
1. For `r ≥ 3`, `c < γ_r` and all large `N` there is a bipartite graph on `N` vertices with at
   least `c N ln ln N` edges and no `r`-regular subgraph.
2. `liminf f(N) / (N ln ln N) ≥ γ_4`, and `γ_4 > 3.2283`.
3. For `k ≥ 2`, `liminf maxEdges k N / (N ln ln N) ≥ γ_{2k}`.
4. `γ_{2k} = (2 + o(1)) k²`.

The lower limits are taken in the extended reals. -/
theorem erdos_585 :
    (∀ r : ℕ, 3 ≤ r → ∀ c : ℝ, c < gammaConst r →
      ∀ᶠ N : ℕ in atTop, ∃ G : SimpleGraph (Fin N), G.IsBipartite ∧
        ¬ HasRegularSubgraph G r ∧
        c * N * Real.log (Real.log N) ≤ (G.edgeSet.ncard : ℝ)) ∧
    (((gammaConst 4 : ℝ) : EReal) ≤ liminf (fun N : ℕ =>
        (((f N : ℝ) / (N * Real.log (Real.log N)) : ℝ) : EReal)) atTop ∧
      3.2283 < gammaConst 4) ∧
    (∀ k : ℕ, 2 ≤ k → ((gammaConst (2 * k) : ℝ) : EReal) ≤ liminf (fun N : ℕ =>
        (((maxEdges k N : ℝ) / (N * Real.log (Real.log N)) : ℝ) : EReal)) atTop) ∧
    Tendsto (fun k : ℕ => gammaConst (2 * k) / (k : ℝ) ^ 2) atTop (𝓝 2) :=
  sorry

/-- The numerical form: `f(N) ≥ 3.2283 N ln ln N` for all large `N`. -/
theorem erdos_585_numeric :
    ∀ᶠ N : ℕ in atTop, 3.2283 * N * Real.log (Real.log N) ≤ (f N : ℝ) :=
  sorry

end Headline
