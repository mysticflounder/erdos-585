import Mathlib

/-!
# Erdős Problem 585: an explicit lower constant

Let `f(N)` be the maximum number of edges of an `N`-vertex graph that does not contain two
edge-disjoint cycles with the same vertex set. This file formalizes Theorem 1 of
`paper/erdos-585.tex` (also Theorem 1 of `proof.md`, the working note whose section and equation
numbers the comments below follow):

* for `r ≥ 3` and `c < γ_r`, for all large `N` there is a bipartite graph on `N` vertices with at
  least `c N ln ln N` edges and no `r`-regular subgraph;
* `liminf f(N) / (N ln ln N) ≥ γ_4 > 3.2283`;
* the same for `k ≥ 2` pairwise edge-disjoint cycles on one vertex set, with `γ_{2k}`;
* `γ_{2k} = (2 + o(1)) k²`.

Here `γ_r = 1 / ln (1 / u_r)`, where `u_r ∈ (0,1)` is the root of
`1 + u + ⋯ + u^(r-1) = r (r - 2) / (r - 1)`.

This is a **lower** bound for `f`; no upper bound is claimed.
There is no external hypothesis: the informal proof is self-contained.
Theorem 2 of the paper (overlapping and nested cycles, parts (a) and (b)) is not stated here.

STATUS: complete; every declaration is proved, with no `sorry`, no added axiom and no external
hypothesis. In Lemma 1 the sets `E'` are counted by `2^(|I| s)` instead of `(|I|+1)^(r s)`, and the
sets `T_i` are summed directly. The paper shows that an outcome is good with probability `1 - o(1)`;
`exists_good` states only that a good outcome exists for large `n`.
-/

open Filter Topology Finset

namespace Erdos585

/-! ## Definitions -/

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
`k` pairwise edge-disjoint cycles with the same vertex set. -/
noncomputable def maxEdges (k N : ℕ) : ℕ :=
  sSup {e | ∃ G : SimpleGraph (Fin N), ¬ HasEdgeDisjointCycles G k ∧ G.edgeSet.ncard = e}

/-- The function `f` of Erdős Problem 585: the case of two cycles. -/
noncomputable def f (N : ℕ) : ℕ := maxEdges 2 N

/-- `u` is a root in `(0,1)` of equation (0) of `proof.md`. -/
def IsRoot (r : ℕ) (u : ℝ) : Prop :=
  u ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∑ i ∈ range r, u ^ i = (r : ℝ) * ((r : ℝ) - 2) / ((r : ℝ) - 1)

open Classical in
/-- The number `u_r`. For `r ≥ 3` it is the unique root of (0) in `(0,1)`, see
`existsUnique_isRoot`; for other `r` the value is irrelevant. -/
noncomputable def uRoot (r : ℕ) : ℝ := if h : ∃ u, IsRoot r u then h.choose else 0

/-- `γ_r = 1 / ln (1 / u_r)`. -/
noncomputable def gammaConst (r : ℕ) : ℝ := 1 / Real.log (1 / uRoot r)

/-! ## The constants -/

/-- Existence and uniqueness of `u_r` (remark after (0)). -/
theorem existsUnique_isRoot {r : ℕ} (hr : 3 ≤ r) : ∃! u, IsRoot r u := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hmono : ∀ x y : ℝ, 0 < x → x < y →
      ∑ i ∈ range r, x ^ i < ∑ i ∈ range r, y ^ i := by
    intro x y hx hxy
    refine Finset.sum_lt_sum (fun i _ => pow_le_pow_left₀ hx.le hxy.le i)
      ⟨1, Finset.mem_range.2 (by omega), ?_⟩
    rw [pow_one, pow_one]
    exact hxy
  have hcont : ContinuousOn (fun x : ℝ => ∑ i ∈ range r, x ^ i) (Set.Icc 0 1) :=
    (continuous_finsetSum _ fun i _ => continuous_pow i).continuousOn
  have h0 : ∑ i ∈ range r, (0 : ℝ) ^ i = 1 := by
    rw [Finset.sum_eq_single 0] <;> simp +contextual
    omega
  have hmem : (r : ℝ) * ((r : ℝ) - 2) / ((r : ℝ) - 1) ∈
      Set.Ioo (∑ i ∈ range r, (0 : ℝ) ^ i) (∑ i ∈ range r, (1 : ℝ) ^ i) := by
    rw [h0]
    constructor
    · rw [lt_div_iff₀ (by linarith)]; nlinarith
    · simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
      rw [div_lt_iff₀ (by linarith)]; nlinarith
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Ioo zero_le_one hcont hmem
  refine ⟨u, ⟨hu, hu'⟩, ?_⟩
  rintro v ⟨hv, hv'⟩
  have hu'' : ∑ i ∈ range r, u ^ i = (r : ℝ) * ((r : ℝ) - 2) / ((r : ℝ) - 1) := hu'
  rcases lt_trichotomy v u with h | h | h
  · have := hmono v u hv.1 h; linarith
  · exact h
  · have := hmono u v hu.1 h; linarith

theorem uRoot_spec {r : ℕ} (hr : 3 ≤ r) : IsRoot r (uRoot r) := by
  have h : ∃ u, IsRoot r u := (existsUnique_isRoot hr).exists
  rw [uRoot, dite_eq_left h]
  exact h.choose_spec

theorem sum_pow_lt {r : ℕ} (hr : 2 ≤ r) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    ∑ i ∈ range r, x ^ i < ∑ i ∈ range r, y ^ i := by
  refine Finset.sum_lt_sum (fun i _ => pow_le_pow_left₀ hx.le hxy.le i)
    ⟨1, Finset.mem_range.2 (by omega), ?_⟩
  rw [pow_one, pow_one]
  exact hxy

/-- A positive number whose geometric sum is below the right side of (0) is below `u_r`. -/
theorem lt_uRoot {r : ℕ} (hr : 3 ≤ r) {v : ℝ}
    (h : ∑ i ∈ range r, v ^ i < (r : ℝ) * ((r : ℝ) - 2) / ((r : ℝ) - 1)) : v < uRoot r := by
  by_contra hc
  obtain ⟨⟨h0, h1⟩, h2⟩ := uRoot_spec hr
  rcases (not_lt.1 hc).eq_or_lt with h3 | h3
  · rw [← h3, h2] at h; exact lt_irrefl _ h
  · have := sum_pow_lt (by omega : 2 ≤ r) h0 h3
    rw [h2] at this; linarith

theorem uRoot_lt {r : ℕ} (hr : 3 ≤ r) {v : ℝ} (hv : 0 < v)
    (h : (r : ℝ) * ((r : ℝ) - 2) / ((r : ℝ) - 1) < ∑ i ∈ range r, v ^ i) : uRoot r < v := by
  by_contra hc
  obtain ⟨⟨h0, h1⟩, h2⟩ := uRoot_spec hr
  rcases (not_lt.1 hc).eq_or_lt with h3 | h3
  · rw [h3, h2] at h; exact lt_irrefl _ h
  · have := sum_pow_lt (by omega : 2 ≤ r) hv h3
    rw [h2] at this; linarith

/-- Numerical value of `γ_4` (Statements: `γ_4 = 3.22832`; precisely `3.2283164…`).
Reduces to `1 + v + v² + v³ < 8/3` for `v = exp (-1/3.2283)`. -/
theorem gammaConst_four_gt : 3.2283 < gammaConst 4 := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := uRoot_spec (r := 4) (by norm_num)
  have hT := Real.sum_le_exp_of_nonneg (x := 1 / 3.2283) (by norm_num) 10
  have hE : Real.exp (-(1 / 3.2283)) < uRoot 4 := by
    have hq : Real.exp (-(1 / 3.2283)) ≤ (∑ i ∈ range 10, (1 / 3.2283 : ℝ) ^ i / (i.factorial : ℝ))⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num) hT
    refine lt_of_le_of_lt hq (lt_uRoot (by norm_num) ?_)
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  have hl : -(1 / 3.2283) < Real.log (uRoot 4) := (Real.lt_log_iff_exp_lt h0).2 hE
  have hneg : Real.log (uRoot 4) < 0 := Real.log_neg h0 h1
  rw [gammaConst, one_div (uRoot 4), Real.log_inv, lt_div_iff₀ (by linarith)]
  have : -Real.log (uRoot 4) < 1 / 3.2283 := by linarith
  calc (3.2283 : ℝ) * -Real.log (uRoot 4) < 3.2283 * (1 / 3.2283) := by gcongr
    _ = 1 := by norm_num

theorem uRoot_ge {r : ℕ} (hr : 3 ≤ r) : 2 / ((r : ℝ) - 1) ^ 2 ≤ -Real.log (uRoot r) := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := uRoot_spec hr
  set u := uRoot r
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have h3 : ∀ i : ℕ, 1 + i * Real.log u ≤ u ^ i := by
    intro i
    have := Real.add_one_le_exp (i * Real.log u)
    rw [Real.exp_natCast_mul, Real.exp_log h0] at this
    linarith
  have h4 := Finset.sum_le_sum fun i (_ : i ∈ range r) => h3 i
  rw [h2, sum_add_distrib, ← sum_mul, ← Nat.cast_sum] at h4
  have h5 : ((∑ i ∈ range r, i : ℕ) : ℝ) = r * (r - 1) / 2 := by
    have := Finset.sum_range_id_mul_two r
    have h6 : ((∑ i ∈ range r, i : ℕ) : ℝ) * 2 = r * (r - 1) := by
      rw [← Nat.cast_two, ← Nat.cast_mul, this, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  rw [h5] at h4
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at h4
  rw [le_div_iff₀ (by linarith)] at h4
  rw [div_le_iff₀ (by nlinarith)]
  have : (r : ℝ) * 2 ≤ r * (-Real.log u * (r - 1) ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left this (by linarith)

theorem uRoot_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, -Real.log (uRoot r) ≤ 2 * (1 + δ) / (r : ℝ) ^ 2 := by
  have h1 : ∀ᶠ r : ℕ in atTop, max 3 ((4 * (1 + δ) ^ 2 + 4 * (1 + δ)) / δ + 1) < (r : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [h1, eventually_ge_atTop 3] with r hr hr3
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  have hr2 : (4 * (1 + δ) ^ 2 + 4 * (1 + δ)) / δ + 1 < r := (max_lt_iff.1 hr).2
  obtain ⟨⟨h0, h1⟩, h2⟩ := uRoot_spec hr3
  set α := 2 * (1 + δ) / (r : ℝ) ^ 2 with hα
  have hα0 : 0 < α := by positivity
  suffices Real.exp (-α) < uRoot r by
    have := (Real.lt_log_iff_exp_lt h0).2 this
    linarith
  apply lt_uRoot hr3
  have h3 : ∀ i ∈ range r, Real.exp (-α) ^ i ≤ 1 - i * α + (r * α) ^ 2 / 2 := by
    intro i hi
    rw [← Real.exp_natCast_mul]
    have hi' : (i : ℝ) ≤ r := by exact_mod_cast (Finset.mem_range.1 hi).le
    have hq : Real.exp (-(i * α)) ≤ 1 - i * α + (i * α) ^ 2 / 2 := by
      have hx : 0 ≤ (i : ℝ) * α := by positivity
      have := Real.quadratic_le_exp_of_nonneg hx
      rw [Real.exp_neg]
      set x := (i : ℝ) * α
      rw [inv_le_comm₀ (Real.exp_pos _) (by nlinarith [sq_nonneg (x - 1)])]
      refine le_trans ?_ this
      rw [inv_le_iff_one_le_mul₀ (by nlinarith [sq_nonneg (x - 1)])]
      nlinarith [pow_nonneg hx 4]
    have : (i * α) ^ 2 ≤ (r * α) ^ 2 := by gcongr
    have e : (i : ℝ) * -α = -(i * α) := by ring
    rw [e]; linarith
  refine lt_of_le_of_lt (Finset.sum_le_sum h3) ?_
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← Nat.cast_sum]
  have h5 : ((∑ i ∈ range r, i : ℕ) : ℝ) = r * (r - 1) / 2 := by
    have := Finset.sum_range_id_mul_two r
    have h6 : ((∑ i ∈ range r, i : ℕ) : ℝ) * 2 = r * (r - 1) := by
      rw [← Nat.cast_two, ← Nat.cast_mul, this, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  rw [h5]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  have e1 : (r : ℝ) * (r - 1) / 2 * α = (1 + δ) - (1 + δ) / r := by
    rw [hα]; field_simp
  have e2 : (r : ℝ) * ((r * α) ^ 2 / 2) = 2 * (1 + δ) ^ 2 / r := by
    rw [hα]; field_simp
  have e3 : (r : ℝ) * (r - 2) / (r - 1) = r - 1 - 1 / (r - 1) := by
    have : (r : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [e1, e2, e3]
  have hpos : (0 : ℝ) < r - 1 := by linarith
  have e4 : 2 * (1 + δ) ^ 2 / r ≤ 2 * (1 + δ) ^ 2 / (r - 1) := by gcongr; linarith
  have e5 : (1 + δ) / r ≤ (1 + δ) / (r - 1) := by gcongr; linarith
  have e6 : (2 * (1 + δ) ^ 2 + (1 + δ) + 1) / (r - 1) < δ := by
    rw [div_lt_iff₀ hpos]
    have : (4 * (1 + δ) ^ 2 + 4 * (1 + δ)) / δ < r - 1 := by linarith
    rw [div_lt_iff₀ hδ] at this
    nlinarith
  rw [add_div, add_div] at e6
  linarith

/-- Section 3, *Growth*: `γ_{2k} = (2 + o(1)) k²`. -/
theorem tendsto_gammaConst_two_mul :
    Tendsto (fun k : ℕ => gammaConst (2 * k) / (k : ℝ) ^ 2) atTop (𝓝 2) := by
  have h2 : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num)
  have hg : ∀ r, gammaConst r = 1 / -Real.log (uRoot r) := fun r => by
    rw [gammaConst, one_div (uRoot r), Real.log_inv]
  rw [tendsto_order]
  constructor
  · intro a ha
    rcases le_or_gt a 0 with ha0 | ha0
    · filter_upwards [eventually_ge_atTop 2] with k hk
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      refine lt_of_le_of_lt ha0 ?_
      obtain ⟨⟨h0, h1⟩, -⟩ := uRoot_spec (r := 2 * k) (by omega)
      have := Real.log_neg h0 h1
      rw [hg]
      have : 0 < -Real.log (uRoot (2 * k)) := by linarith
      positivity
    · have hδ : 0 < (2 / a - 1) / 2 := by
        have : 1 < 2 / a := by rwa [lt_div_iff₀ ha0, one_mul]
        linarith
      filter_upwards [h2.eventually (uRoot_le hδ), eventually_ge_atTop 2] with k h3 hk
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      obtain ⟨⟨h0, h1⟩, -⟩ := uRoot_spec (r := 2 * k) (by omega)
      have hneg := Real.log_neg h0 h1
      rw [hg, div_div, lt_div_iff₀ (by have : 0 < -Real.log (uRoot (2 * k)) := by linarith
                                       positivity)]
      push_cast at h3
      have e : 2 * (1 + (2 / a - 1) / 2) / (2 * (k : ℝ)) ^ 2 = (1 / 2 + 1 / a) / (2 * (k : ℝ) ^ 2) := by
        field_simp; ring
      rw [e, le_div_iff₀ (by positivity)] at h3
      have h4 : (1 / 2 + 1 / a) / 2 < 1 / a := by
        have : 1 / 2 < 1 / a := by gcongr
        linarith
      have h5 : -Real.log (uRoot (2 * k)) * (k : ℝ) ^ 2 < 1 / a := by linarith
      calc a * _ < a * (1 / a) := by gcongr
        _ = 1 := by field_simp
  · intro a ha
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h3 := uRoot_ge (r := 2 * k) (by omega)
    push_cast at h3
    have hp : (0 : ℝ) < 2 * k - 1 := by linarith
    have hq : 0 < 2 / (2 * (k : ℝ) - 1) ^ 2 := by positivity
    refine lt_of_le_of_lt ?_ ha
    rw [hg, div_div, div_le_iff₀ (by have := hq.trans_le h3; positivity)]
    have : 2 / (2 * (k : ℝ) - 1) ^ 2 * (k : ℝ) ^ 2 ≥ 1 / 2 := by
      rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    have h4 : 2 / (2 * (k : ℝ) - 1) ^ 2 * (k : ℝ) ^ 2 ≤ -Real.log (uRoot (2 * k)) * (k : ℝ) ^ 2 := by
      gcongr
    linarith

/-! ## The construction (Section 1)

Levels are indexed from `0`: level `i` here is level `i + 1` of `proof.md`. -/

/-- `λ_i = λ₁ C^i`. -/
noncomputable def lam (C l₁ : ℝ) (i : ℕ) : ℝ := l₁ * C ^ i

/-- `D_i = exp λ_i`. -/
noncomputable def lev (C l₁ : ℝ) (i : ℕ) : ℝ := Real.exp (lam C l₁ i)

/-- `|B_i| = ⌈n / D_i⌉`. -/
noncomputable def bsize (C l₁ : ℝ) (n i : ℕ) : ℕ := ⌈(n : ℝ) / lev C l₁ i⌉₊

/-- The number `k` of levels: for `D_0 ≤ √n`, the levels `i < numLevels C l₁ n` are those with
`D_i ≤ √n`, see `lt_numLevels_iff`. -/
noncomputable def numLevels (C l₁ : ℝ) (n : ℕ) : ℕ :=
  ⌊Real.log (Real.log n / 2 / l₁) / Real.log C⌋₊ + 1

theorem lam_pos {C l₁ : ℝ} (hC : 1 < C) (hl : 1 ≤ l₁) (i : ℕ) : 0 < lam C l₁ i := by
  have : 0 < C := by linarith
  rw [lam]; positivity

theorem lev_pos (C l₁ : ℝ) (i : ℕ) : 0 < lev C l₁ i := Real.exp_pos _

theorem lev_zero (C l₁ : ℝ) : lev C l₁ 0 = Real.exp l₁ := by simp [lev, lam]

/-- Section 1: the choice of `k`. -/
theorem lt_numLevels_iff {C l₁ : ℝ} (hC : 1 < C) (hl : 1 ≤ l₁) {n : ℕ}
    (hn : lev C l₁ 0 ≤ √n) (i : ℕ) : i < numLevels C l₁ n ↔ lev C l₁ i ≤ √n := by
  have hs : 0 < √(n : ℝ) := (lev_pos _ _ _).trans_le hn
  have hn0 : (0 : ℝ) < n := Real.sqrt_pos.1 hs
  have key : ∀ j, lev C l₁ j ≤ √n ↔ C ^ j ≤ Real.log n / 2 / l₁ := by
    intro j
    rw [lev, ← Real.le_log_iff_exp_le hs, Real.log_sqrt hn0.le, lam,
      le_div_iff₀ (c := l₁) (by linarith), mul_comm l₁]
  have h0 : 1 ≤ Real.log n / 2 / l₁ := by simpa using (key 0).1 hn
  have hlC : 0 < Real.log C := Real.log_pos hC
  rw [key, numLevels, Nat.lt_succ_iff, Nat.le_floor_iff (div_nonneg (Real.log_nonneg h0) hlC.le),
    le_div_iff₀ hlC, ← Real.log_pow, Real.log_le_log_iff (by positivity) (by linarith)]

/-- Section 1: `k = (1 + o(1)) ln ln n / ln C`. -/
theorem tendsto_numLevels {C l₁ : ℝ} (hC : 1 < C) (hl : 1 ≤ l₁) :
    Tendsto (fun n : ℕ => (numLevels C l₁ n : ℝ) / Real.log (Real.log n)) atTop
      (𝓝 (1 / Real.log C)) := by
  have hlC : 0 < Real.log C := Real.log_pos hC
  have hL : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  have hinv := tendsto_inv_atTop_zero.comp hLL
  set c := Real.log (2 * l₁) with hc
  have lo : Tendsto (fun n : ℕ => 1 / Real.log C - c / Real.log C * (Real.log (Real.log (n : ℝ)))⁻¹)
      atTop (𝓝 (1 / Real.log C)) := by
    simpa using (hinv.const_mul (c / Real.log C)).const_sub (1 / Real.log C)
  have hi : Tendsto (fun n : ℕ => 1 / Real.log C + (1 - c / Real.log C) *
      (Real.log (Real.log (n : ℝ)))⁻¹) atTop (𝓝 (1 / Real.log C)) := by
    simpa using (hinv.const_mul (1 - c / Real.log C)).const_add (1 / Real.log C)
  have ev : ∀ᶠ n : ℕ in atTop, 0 < Real.log (Real.log (n : ℝ)) ∧ 0 < Real.log (n : ℝ) ∧
      Real.log (Real.log n / 2 / l₁) = Real.log (Real.log n) - c ∧
      c ≤ Real.log (Real.log n) := by
    filter_upwards [hLL.eventually_gt_atTop 0, hL.eventually_gt_atTop 0,
      hLL.eventually_ge_atTop c] with n h1 h2 h3
    refine ⟨h1, h2, ?_, h3⟩
    rw [div_div, Real.log_div h2.ne' (by positivity)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [ev] with n ⟨h1, h2, h3, h4⟩
    rw [le_div_iff₀ h1, numLevels, h3]
    have := (Nat.lt_floor_add_one ((Real.log (Real.log n) - c) / Real.log C)).le
    push_cast
    refine le_trans (le_of_eq ?_) this
    field_simp
  · filter_upwards [ev] with n ⟨h1, h2, h3, h4⟩
    rw [div_le_iff₀ h1, numLevels, h3]
    have := Nat.floor_le (a := (Real.log (Real.log n) - c) / Real.log C)
      (div_nonneg (by linarith) hlC.le)
    push_cast
    refine le_trans (add_le_add_left this 1) (le_of_eq ?_)
    field_simp
    ring

/-- Vertices of the random graph: `A = Fin n` and the levels `B_i`. -/
abbrev Vert (C l₁ : ℝ) (n : ℕ) : Type :=
  Fin n ⊕ (Σ i : Fin (numLevels C l₁ n), Fin (bsize C l₁ n i))

/-- The graph of an outcome `β`: `a` is joined to `β i a ∈ B_i` for every level `i`. -/
def levelGraph (C l₁ : ℝ) (n : ℕ) (β : ℕ → Fin n → ℕ) : SimpleGraph (Vert C l₁ n) :=
  SimpleGraph.fromRel fun x y =>
    ∃ a i b, x = Sum.inl a ∧ y = Sum.inr ⟨i, b⟩ ∧ β i a = b

/-- `β` takes values in the levels: `β i a ∈ B_i`. -/
def IsChoice (C l₁ : ℝ) (n : ℕ) (β : ℕ → Fin n → ℕ) : Prop :=
  ∀ i < numLevels C l₁ n, ∀ a, β i a < bsize C l₁ n i

theorem two_mul_lev_le {C l₁ : ℝ} (hC : 1 < C) (hl : 1 ≤ l₁) (hl' : Real.log 2 / (C - 1) ≤ l₁)
    (i : ℕ) : 2 * lev C l₁ i ≤ lev C l₁ (i + 1) := by
  have h1 : Real.log 2 ≤ l₁ * (C - 1) := (div_le_iff₀ (by linarith)).1 hl'
  have h2 : 1 ≤ C ^ i := one_le_pow₀ hC.le
  have h3 : l₁ * (C - 1) * 1 ≤ l₁ * (C - 1) * C ^ i := by
    have : 0 ≤ l₁ * (C - 1) := mul_nonneg (by linarith) (by linarith)
    gcongr
  rw [lev, lev, ← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_add,
    Real.exp_le_exp, lam, lam, pow_succ]
  linarith

theorem lev_strictMono {C l₁ : ℝ} (hC : 1 < C) (hl : 1 ≤ l₁) : StrictMono (lev C l₁) := by
  intro i j hij
  rw [lev, lev, Real.exp_lt_exp, lam, lam]
  have : C ^ i < C ^ j := pow_lt_pow_right₀ hC hij
  have : 0 < l₁ := by linarith
  gcongr

/-- A tail of the reciprocals of a sequence that at least doubles. -/
theorem sum_inv_tail {D : ℕ → ℝ} (hD : ∀ i, 0 < D i) (h2 : ∀ i, 2 * D i ≤ D (i + 1))
    {X : ℝ} (hX : 0 < X) (K : ℕ) : ∑ i ∈ range K with X ≤ D i, (D i)⁻¹ ≤ 2 / X := by
  have key : ∑ i ∈ range K with X ≤ D i, (D i)⁻¹ ≤ 2 / X - 2 / max (D K) X := by
    induction K with
    | zero =>
      simp only [range_zero, filter_empty, sum_empty, sub_nonneg]
      gcongr; exact le_max_right _ _
    | succ K ih =>
      rw [range_add_one, filter_insert]
      have hm : D K ≤ D (K + 1) := by linarith [h2 K, hD K]
      split_ifs with h
      · rw [sum_insert (by simp)]
        rw [max_eq_left h] at ih
        rw [max_eq_left (h.trans hm)]
        have h3 : 2 / D (K + 1) ≤ (D K)⁻¹ := by
          rw [div_le_iff₀ (hD _), inv_mul_eq_div, le_div_iff₀ (hD K)]; exact h2 K
        have h4 : 2 / D K = (D K)⁻¹ + (D K)⁻¹ := by ring
        linarith
      · refine ih.trans ?_
        gcongr
  have : 0 < 2 / max (D K) X := by have : 0 < max (D K) X := lt_max_of_lt_right hX; positivity
  linarith

theorem bsize_ge (C l₁ : ℝ) (n i : ℕ) : (n : ℝ) / lev C l₁ i ≤ bsize C l₁ n i := Nat.le_ceil _

theorem bsize_pos (C l₁ : ℝ) {n : ℕ} (hn : 0 < n) (i : ℕ) : 0 < bsize C l₁ n i :=
  Nat.ceil_pos.2 (div_pos (by exact_mod_cast hn) (lev_pos _ _ _))

theorem bsize_le {C l₁ : ℝ} {n i : ℕ} (hn : 0 < n) (h : lev C l₁ i ≤ √n) :
    (bsize C l₁ n i : ℝ) ≤ 2 * n * (lev C l₁ i)⁻¹ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 ≤ (n : ℝ) / lev C l₁ i := by
    rw [le_div_iff₀ (lev_pos _ _ _), one_mul]
    refine h.trans (Real.sqrt_le_self_iff.2 (Or.inr hn'))
  have := Nat.ceil_lt_add_one (a := (n : ℝ) / lev C l₁ i) (by linarith)
  rw [bsize, mul_assoc, ← div_eq_mul_inv]
  linarith

theorem eventually_lev_zero_le (C l₁ : ℝ) : ∀ᶠ n : ℕ in atTop, lev C l₁ 0 ≤ √(n : ℝ) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _

/-- The levels with `D_i ≥ X` have at most `4 n / X` vertices. -/
theorem sum_bsize_tail {C l₁ : ℝ} (hC : 1 < C) (hl : 1 ≤ l₁) (hl' : Real.log 2 / (C - 1) ≤ l₁)
    {n : ℕ} (hn : 0 < n) (h0 : lev C l₁ 0 ≤ √n) {X : ℝ} (hX : 0 < X) :
    ∑ i ∈ range (numLevels C l₁ n) with X ≤ lev C l₁ i, (bsize C l₁ n i : ℝ) ≤ 4 * n / X := by
  calc _ ≤ ∑ i ∈ range (numLevels C l₁ n) with X ≤ lev C l₁ i, 2 * n * (lev C l₁ i)⁻¹ := by
        refine sum_le_sum fun i hi => bsize_le hn ?_
        exact (lt_numLevels_iff hC hl h0 i).1 (mem_range.1 (mem_filter.1 hi).1)
    _ = 2 * n * ∑ i ∈ range (numLevels C l₁ n) with X ≤ lev C l₁ i, (lev C l₁ i)⁻¹ := by
        rw [mul_sum]
    _ ≤ 2 * n * (2 / X) := by
        gcongr; exact sum_inv_tail (lev_pos _ _) (two_mul_lev_le hC hl hl') hX _
    _ = _ := by ring

/-- Section 1: at most `(1 + 4/D_1) n` vertices, for large `n`. -/
theorem card_vert_le {C l₁ : ℝ} (hC : 1 < C) (hl : 1 ≤ l₁) (hl' : Real.log 2 / (C - 1) ≤ l₁) :
    ∀ᶠ n : ℕ in atTop, (Fintype.card (Vert C l₁ n) : ℝ) ≤ (1 + 4 / lev C l₁ 0) * n := by
  filter_upwards [eventually_lev_zero_le C l₁, eventually_gt_atTop 0] with n h0 hn
  have := sum_bsize_tail hC hl hl' hn h0 (lev_pos C l₁ 0)
  rw [filter_true_of_mem fun i _ => (lev_strictMono hC hl).monotone (Nat.zero_le i)] at this
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => bsize C l₁ n i)]
  push_cast
  calc _ ≤ (n : ℝ) + 4 * n / lev C l₁ 0 := by gcongr
    _ = _ := by ring

theorem levelGraph_adj_inl_inr {C l₁ : ℝ} {n : ℕ} {β : ℕ → Fin n → ℕ} {a : Fin n}
    {i : Fin (numLevels C l₁ n)} {b : Fin (bsize C l₁ n i)} :
    (levelGraph C l₁ n β).Adj (Sum.inl a) (Sum.inr ⟨i, b⟩) ↔ β i a = b := by
  rw [levelGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨a', i', b', h1, h2, h3⟩ | ⟨a', i', b', h1, h2, h3⟩⟩
    · cases h1; cases h2; exact h3
    · cases h1
  · exact fun h => ⟨by simp, Or.inl ⟨a, i, b, rfl, rfl, h⟩⟩

theorem levelGraph_not_adj_inl {C l₁ : ℝ} {n : ℕ} {β : ℕ → Fin n → ℕ} {a a' : Fin n} :
    ¬ (levelGraph C l₁ n β).Adj (Sum.inl a) (Sum.inl a') := by
  rw [levelGraph, SimpleGraph.fromRel_adj]
  rintro ⟨-, ⟨a', i', b', h1, h2, h3⟩ | ⟨a', i', b', h1, h2, h3⟩⟩ <;> cases h2

theorem levelGraph_not_adj_inr {C l₁ : ℝ} {n : ℕ} {β : ℕ → Fin n → ℕ}
    {x y : Σ i : Fin (numLevels C l₁ n), Fin (bsize C l₁ n i)} :
    ¬ (levelGraph C l₁ n β).Adj (Sum.inr x) (Sum.inr y) := by
  rw [levelGraph, SimpleGraph.fromRel_adj]
  rintro ⟨-, ⟨a', i', b', h1, h2, h3⟩ | ⟨a', i', b', h1, h2, h3⟩⟩ <;> cases h1

/-- Section 1: `G` has `k n` edges. -/
theorem ncard_edgeSet_levelGraph {C l₁ : ℝ} {n : ℕ} {β : ℕ → Fin n → ℕ}
    (hβ : IsChoice C l₁ n β) :
    (levelGraph C l₁ n β).edgeSet.ncard = numLevels C l₁ n * n := by
  let g : Fin (numLevels C l₁ n) × Fin n → Sym2 (Vert C l₁ n) := fun p =>
    s(Sum.inl p.2, Sum.inr ⟨p.1, ⟨β p.1 p.2, hβ p.1 p.1.2 p.2⟩⟩)
  have hg : Function.Injective g := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    simp only [g, Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases h1
      have := congrArg (fun x : Vert C l₁ n => x.elim (fun _ => none) (fun y => some y.1)) h2
      simp only [Sum.elim_inr, Option.some.injEq] at this
      rw [this]
    · cases h1
  have hr : (levelGraph C l₁ n β).edgeSet = Set.range g := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet, Set.mem_range]
      constructor
      · intro h
        rcases x with a | ⟨i, b⟩ <;> rcases y with a' | ⟨i', b'⟩
        · exact absurd h levelGraph_not_adj_inl
        · refine ⟨(i', a), ?_⟩
          have := levelGraph_adj_inl_inr.1 h
          simp only [g, this, Fin.eta]
        · refine ⟨(i, a'), ?_⟩
          have := levelGraph_adj_inl_inr.1 h.symm
          simp only [g, this, Fin.eta]
          exact Sym2.eq_swap
        · exact absurd h levelGraph_not_adj_inr
      · rintro ⟨⟨i, a⟩, h⟩
        rw [← SimpleGraph.mem_edgeSet, ← h, SimpleGraph.mem_edgeSet]
        exact levelGraph_adj_inl_inr.2 rfl
  rw [hr, ← Set.image_univ, Set.ncard_image_of_injective _ hg, Set.ncard_univ, Nat.card_prod,
    Nat.card_fin, Nat.card_fin]

/-- Section 1: `G` is bipartite. -/
theorem levelGraph_isBipartite (C l₁ : ℝ) (n : ℕ) (β : ℕ → Fin n → ℕ) :
    (levelGraph C l₁ n β).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => v.elim (fun _ => (0 : Fin 2)) fun _ => 1) ?_⟩
  intro x y h
  rcases x with a | b <;> rcases y with a' | b'
  · exact absurd h levelGraph_not_adj_inl
  · simp
  · simp
  · exact absurd h levelGraph_not_adj_inr

/-! ## The random lemma (Section 2) -/

/-- A configuration with bound `r` and `K` levels. An edge at `a` in level `i` is the pair
`(i, a)`; its other end is `β i a`. -/
structure IsConfig {n : ℕ} (β : ℕ → Fin n → ℕ) (K r : ℕ) (S : Finset (Fin n))
    (E : Finset (ℕ × Fin n)) : Prop where
  nonempty : E.Nonempty
  level_lt : ∀ p ∈ E, p.1 < K
  mem : ∀ p ∈ E, p.2 ∈ S
  deg_le : ∀ a ∈ S, #{p ∈ E | p.2 = a} ≤ r
  two_le : ∀ p ∈ E, ∃ q ∈ E, q ≠ p ∧ q.1 = p.1 ∧ β q.1 q.2 = β p.1 p.2

/-- `m_i`: the number of edges of `E` in level `i`. -/
def mE {n : ℕ} (E : Finset (ℕ × Fin n)) (i : ℕ) : ℕ := #{p ∈ E | p.1 = i}

/-- `t_i`: the number of vertices of `B_i` in edges of `E`. -/
def tE {n : ℕ} (β : ℕ → Fin n → ℕ) (E : Finset (ℕ × Fin n)) (i : ℕ) : ℕ :=
  #(({p ∈ E | p.1 = i} : Finset (ℕ × Fin n)).image fun p => β p.1 p.2)

/-- The conclusion of Lemma 1 for the outcome `β`: every configuration with bound `r` and
`σ = n / s ≥ σ₀` satisfies (2). -/
def Good (C l₁ : ℝ) (r : ℕ) (ε σ₀ : ℝ) (n : ℕ) (β : ℕ → Fin n → ℕ) : Prop :=
  ∀ (S : Finset (Fin n)) (E : Finset (ℕ × Fin n)), IsConfig β (numLevels C l₁ n) r S E →
    σ₀ ≤ (n : ℝ) / #S →
    ∑ i ∈ range (numLevels C l₁ n) with lev C l₁ i ≤ (n : ℝ) / #S,
      (1 - lam C l₁ i / Real.log ((n : ℝ) / #S)) * ((mE E i : ℝ) - tE β E i) ≤ (1 + ε) * #S

/-! ### Counting -/

/-- `∑_{T ⊆ [b], |T| ≤ m} (|T|/b)^|T| ≤ e^(2m)`. -/
theorem sum_subsets_le (b m : ℕ) (hb : 0 < b) :
    ∑ T ∈ (range b).powerset with #T ≤ m, ((#T : ℝ) / b) ^ #T ≤ Real.exp (2 * m) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : ∀ t : ℕ, (b.choose t : ℝ) * ((t : ℝ) / b) ^ t ≤ Real.exp t := by
    intro t
    have a1 : (b.choose t : ℝ) ≤ (b : ℝ) ^ t / t.factorial := Nat.choose_le_pow_div t b
    have a2 : (t : ℝ) ^ t / t.factorial ≤ Real.exp t :=
      Real.pow_div_factorial_le_exp (t : ℝ) (Nat.cast_nonneg t) t
    calc _ ≤ (b : ℝ) ^ t / t.factorial * ((t : ℝ) / b) ^ t := by gcongr
      _ = (t : ℝ) ^ t / t.factorial := by rw [div_pow]; field_simp
      _ ≤ _ := a2
  have h2 : ∑ T ∈ (range b).powerset with #T ≤ m, ((#T : ℝ) / b) ^ #T
      ≤ ∑ t ∈ range (m + 1), Real.exp t := by
    have hmaps : ∀ T ∈ (range b).powerset.filter (fun T => #T ≤ m), #T ∈ range (m + 1) := by
      intro T hT
      exact mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hT).2)
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_le_sum fun t _ => ?_
    calc _ = ∑ T ∈ ((range b).powerset.filter (fun T => #T ≤ m)).filter (fun T => #T = t),
          ((t : ℝ) / b) ^ t := by
          refine sum_congr rfl fun T hT => ?_
          rw [(mem_filter.1 hT).2]
      _ ≤ ∑ T ∈ powersetCard t (range b), ((t : ℝ) / b) ^ t := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro T hT
          simp only [mem_filter, mem_powerset] at hT
          exact mem_powersetCard.2 ⟨hT.1.1, hT.2⟩
      _ ≤ _ := by
          rw [sum_const, card_powersetCard, card_range, nsmul_eq_mul]
          exact h1 t
  refine h2.trans ?_
  calc _ ≤ ∑ t ∈ range (m + 1), Real.exp m := by
        refine sum_le_sum fun t ht => Real.exp_le_exp.2 ?_
        exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 ht)
    _ = (m + 1) * Real.exp m := by simp
    _ ≤ Real.exp m * Real.exp m := by gcongr; exact Real.add_one_le_exp _
    _ = _ := by rw [← Real.exp_add]; ring_nf

section Count
variable {K n : ℕ}

/-- The finite space of outcomes. -/
def outc (n : ℕ) (b : Fin K → ℕ) : Finset (Fin K × Fin n → ℕ) :=
  Fintype.piFinset fun p => range (b p.1)

theorem card_event_le (b : Fin K → ℕ) (hb : ∀ i, 0 < b i) (E : Finset (Fin K × Fin n))
    (T : Fin K → Finset ℕ) (hT : ∀ i, T i ⊆ range (b i)) :
    (#{β ∈ outc n b | ∀ p ∈ E, β p ∈ T p.1} : ℝ) =
      #(outc n b) * ∏ i, ((#(T i) : ℝ) / b i) ^ #{p ∈ E | p.1 = i} := by
  have h1 : (outc n b).filter (fun β => ∀ p ∈ E, β p ∈ T p.1) =
      Fintype.piFinset fun p => if p ∈ E then T p.1 else range (b p.1) := by
    ext β
    simp only [outc, mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ p
      split_ifs with h
      · exact h2 p h
      · exact h1 p
    · intro h
      refine ⟨fun p => ?_, fun p hp => by simpa [hp] using h p⟩
      have := h p
      split_ifs at this
      · exact hT _ this
      · exact this
  have h2 : ∏ i, ((#(T i) : ℝ) / b i) ^ #{p ∈ E | p.1 = i} = ∏ p ∈ E, ((#(T p.1) : ℝ) / b p.1) := by
    rw [← prod_fiberwise E (fun p => p.1)]
    refine prod_congr rfl fun i _ => ?_
    rw [prod_congr rfl (g := fun _ => (#(T i) : ℝ) / b i), prod_const]
    intro p hp
    rw [(mem_filter.1 hp).2]
  have h3 : ∏ p ∈ E, ((#(T p.1) : ℝ) / b p.1) =
      ∏ p : Fin K × Fin n, if p ∈ E then ((#(T p.1) : ℝ) / b p.1) else 1 := by
    rw [prod_ite_mem, univ_inter]
  rw [h1, h2, h3, Fintype.card_piFinset, outc, Fintype.card_piFinset]
  push_cast
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  have : (b p.1 : ℝ) ≠ 0 := by exact_mod_cast (hb p.1).ne'
  split_ifs
  · rw [card_range]; field_simp
  · simp

/-- The number of used vertices in level `i`. -/
def tF (β : Fin K × Fin n → ℕ) (E : Finset (Fin K × Fin n)) (i : Fin K) : ℕ :=
  #(({p ∈ E | p.1 = i} : Finset (Fin K × Fin n)).image β)

theorem card_bad_fixed (b : Fin K → ℕ) (hb : ∀ i, 0 < b i) (E : Finset (Fin K × Fin n))
    (y : Fin K → ℝ) (hyb : ∀ i, (#{p ∈ E | p.1 = i} : ℝ) ≤ y i * b i)
    {Q : ℝ} (hQ : 0 ≤ Q) :
    (#{β ∈ outc n b | ∏ i, y i ^ (#{p ∈ E | p.1 = i} - tF β E i) ≤ Q} : ℝ) ≤
      #(outc n b) * (Q * Real.exp (2 * #E)) := by
  classical
  set m : Fin K → ℕ := fun i => #{p ∈ E | p.1 = i} with hm
  let 𝒯 : Finset (Fin K → Finset ℕ) :=
    Fintype.piFinset fun i => {T ∈ (range (b i)).powerset | #T ≤ m i}
  let 𝒯' := 𝒯.filter fun T => ∏ i, y i ^ (m i - #(T i)) ≤ Q
  have hsub : (outc n b).filter (fun β => ∏ i, y i ^ (m i - tF β E i) ≤ Q) ⊆
      𝒯'.biUnion fun T => {β ∈ outc n b | ∀ p ∈ E, β p ∈ T p.1} := by
    intro β hβ
    obtain ⟨h1, h2⟩ := mem_filter.1 hβ
    refine mem_biUnion.2 ⟨fun i => ({p ∈ E | p.1 = i} : Finset (Fin K × Fin n)).image β,
      mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_powerset.2 ?_,
        card_image_le⟩, h2⟩, mem_filter.2 ⟨h1, fun p hp => ?_⟩⟩
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      obtain ⟨-, rfl⟩ := mem_filter.1 hp
      exact Fintype.mem_piFinset.1 h1 p
    · exact mem_image_of_mem β (mem_filter.2 ⟨hp, rfl⟩)
  have hstep : ∀ T ∈ 𝒯', (#{β ∈ outc n b | ∀ p ∈ E, β p ∈ T p.1} : ℝ) ≤
      #(outc n b) * (Q * ∏ i, ((#(T i) : ℝ) / b i) ^ #(T i)) := by
    intro T hT
    obtain ⟨h1, h2⟩ := mem_filter.1 hT
    have h1' := fun i => mem_filter.1 (Fintype.mem_piFinset.1 h1 i)
    rw [card_event_le b hb E T fun i => mem_powerset.1 (h1' i).1]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc _ ≤ ∏ i, (y i ^ (m i - #(T i)) * ((#(T i) : ℝ) / b i) ^ #(T i)) := by
          gcongr with i _
          have hbi : (0 : ℝ) < b i := by exact_mod_cast hb i
          have h3 : (#(T i) : ℝ) / b i ≤ y i := by
            rw [div_le_iff₀ hbi]
            refine le_trans ?_ (hyb i)
            exact_mod_cast (h1' i).2
          change ((#(T i) : ℝ) / b i) ^ m i ≤ _
          rw [← Nat.sub_add_cancel (h1' i).2, pow_add, Nat.add_sub_cancel]
          gcongr
      _ = (∏ i, y i ^ (m i - #(T i))) * ∏ i, ((#(T i) : ℝ) / b i) ^ #(T i) := prod_mul_distrib
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (prod_nonneg fun i _ => by positivity)
  calc _ ≤ (#(𝒯'.biUnion fun T => {β ∈ outc n b | ∀ p ∈ E, β p ∈ T p.1}) : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ T ∈ 𝒯', (#{β ∈ outc n b | ∀ p ∈ E, β p ∈ T p.1} : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ T ∈ 𝒯', #(outc n b) * (Q * ∏ i, ((#(T i) : ℝ) / b i) ^ #(T i)) := sum_le_sum hstep
    _ ≤ ∑ T ∈ 𝒯, #(outc n b) * (Q * ∏ i, ((#(T i) : ℝ) / b i) ^ #(T i)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hQ (prod_nonneg fun i _ => by positivity))
    _ = #(outc n b) * (Q * ∏ i, ∑ T ∈ (range (b i)).powerset with #T ≤ m i,
          ((#T : ℝ) / b i) ^ #T) := by
        rw [← mul_sum, ← mul_sum, prod_univ_sum]
    _ ≤ #(outc n b) * (Q * ∏ i, Real.exp (2 * m i)) := by
        gcongr with i _
        exact sum_subsets_le _ _ (hb i)
    _ = _ := by
        rw [← Real.exp_sum, ← mul_sum, ← Nat.cast_sum]
        congr 5
        exact (card_eq_sum_card_fiberwise fun p _ => mem_coe.2 (mem_univ p.1)).symm

end Count

/-- `C(n,s) ≤ (e n / s)^s`. -/
theorem choose_le_exp (n s : ℕ) (hs : 0 < s) (hsn : s ≤ n) :
    (n.choose s : ℝ) ≤ Real.exp (s * (1 + Real.log ((n : ℝ) / s))) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hn' : (0 : ℝ) < n := by exact_mod_cast hs.trans_le hsn
  have a1 : (n.choose s : ℝ) ≤ (n : ℝ) ^ s / s.factorial := Nat.choose_le_pow_div s n
  have a2 : (s : ℝ) ^ s / s.factorial ≤ Real.exp s :=
    Real.pow_div_factorial_le_exp (s : ℝ) hs'.le s
  rw [mul_add, mul_one, Real.exp_add, Real.exp_natCast_mul, Real.exp_log (by positivity)]
  calc _ ≤ (n : ℝ) ^ s / s.factorial := a1
    _ = (s : ℝ) ^ s / s.factorial * ((n : ℝ) / s) ^ s := by rw [div_pow]; field_simp
    _ ≤ _ := by gcongr

/-- The choice of `σ₀` in Lemma 1. -/
theorem exists_sigma (p : ℕ) (r : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ x, L₀ ≤ x →
    Real.exp (1 + 2 * r) * (2 * x ^ p) ≤ Real.exp (ε / 2 * x) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop (k := p) (half_pos hε)).bound
    (c := (Real.exp (1 + 2 * r) * 2)⁻¹) (by positivity)
  obtain ⟨L, hL⟩ := eventually_atTop.1 h
  refine ⟨max L 1, le_max_right _ _, fun x hx => ?_⟩
  have h1 := hL x ((le_max_left _ _).trans hx)
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
  linarith

/-- The sum over `s` of the failure bounds tends to `0`. -/
theorem sum_failure {q σ₀ : ℝ} (hq : 0 < q) (hσ : 1 < σ₀) :
    ∀ᶠ n : ℕ in atTop, ∑ s ∈ Icc 1 n with σ₀ ≤ (n : ℝ) / (s : ℕ),
      Real.exp (-(q * Real.log ((n : ℝ) / (s : ℕ))) * (s : ℕ)) < 1 := by
  set F : ℕ → ℕ → ℝ := fun n s => if s ∈ (Icc 1 n).filter (fun s : ℕ => σ₀ ≤ (n : ℝ) / s) then
    Real.exp (-(q * Real.log ((n : ℝ) / s)) * s) else 0 with hF
  have hl : 0 < Real.log σ₀ := Real.log_pos hσ
  have hlim : Tendsto (fun n => ∑' s, F n s) atTop (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun s : ℕ => Real.exp (-(q * Real.log σ₀)) ^ s) ?_ ?_ ?_
    · refine summable_geometric_of_lt_one (Real.exp_pos _).le (by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by have := mul_pos hq hl; linarith))
    · intro s
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · simp [hF]
      have hs' : (0 : ℝ) < s := by exact_mod_cast hs
      have h1 : Tendsto (fun n : ℕ => Real.exp (-(q * Real.log ((n : ℝ) / s)) * s)) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        refine Tendsto.atBot_mul_const hs' (tendsto_neg_atTop_atBot.comp ?_)
        exact (Real.tendsto_log_atTop.comp
          (tendsto_natCast_atTop_atTop.atTop_div_const hs')).const_mul_atTop hq
      refine squeeze_zero (fun n => ?_) (fun n => ?_) h1
      · simp only [hF]; split_ifs <;> positivity
      · simp only [hF]; split_ifs
        · exact le_rfl
        · positivity
    · refine Eventually.of_forall fun n s => ?_
      simp only [hF]
      split_ifs with h
      · rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul, Real.exp_le_exp,
          mul_comm]
        have := Real.log_le_log (by linarith) (mem_filter.1 h).2
        gcongr
      · rw [norm_zero]; positivity
  rw [tsum_zero] at hlim
  filter_upwards [hlim.eventually_lt_const one_pos] with n hn
  rwa [tsum_eq_sum (s := (Icc 1 n).filter (fun s : ℕ => σ₀ ≤ (n : ℝ) / s))
    (fun s hs => by simp only [hF]; rw [ite_eq_right hs]),
    sum_congr rfl (g := fun s : ℕ => Real.exp (-(q * Real.log ((n : ℝ) / s)) * s))
    (fun s hs => by simp only [hF]; rw [ite_eq_left hs])] at hn

theorem two_pow_card_levels {C l₁ : ℝ} (hC : 1 < C) (hl : 1 ≤ l₁) {p : ℕ} (hp : 2 ≤ C ^ p)
    {σ : ℝ} (hσ : 1 ≤ Real.log σ) (hσ0 : 0 < σ) (K : ℕ) :
    (2 : ℝ) ^ #{i : Fin K | lev C l₁ i ≤ σ} ≤ 2 * Real.log σ ^ p := by
  rcases ({i : Fin K | lev C l₁ i ≤ σ} : Finset (Fin K)).eq_empty_or_nonempty with h | h
  · rw [h, card_empty, pow_zero]
    have := one_le_pow₀ (n := p) hσ
    linarith
  · obtain ⟨j, hj, hmax⟩ := exists_max_image _ (fun i : Fin K => (i : ℕ)) h
    have h1 : #{i : Fin K | lev C l₁ i ≤ σ} ≤ j + 1 := by
      rw [← card_range (j + 1), ← card_image_of_injective _ Fin.val_injective]
      refine card_le_card fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      exact mem_range.2 (Nat.lt_succ_of_le (hmax i hi))
    have h2 : C ^ (j : ℕ) ≤ Real.log σ := by
      have h3 := (mem_filter.1 hj).2
      rw [lev, ← Real.le_log_iff_exp_le hσ0, lam] at h3
      have : 0 < C ^ (j : ℕ) := by positivity
      nlinarith
    calc (2 : ℝ) ^ #{i : Fin K | lev C l₁ i ≤ σ} ≤ 2 ^ ((j : ℕ) + 1) :=
          pow_le_pow_right₀ one_le_two h1
      _ = 2 * 2 ^ (j : ℕ) := pow_succ' _ _
      _ ≤ 2 * (C ^ p) ^ (j : ℕ) := by gcongr
      _ = 2 * (C ^ (j : ℕ)) ^ p := by rw [← pow_mul, ← pow_mul, mul_comm p]
      _ ≤ _ := by gcongr

/-- The violating outcomes of size `s` in Lemma 1. -/
noncomputable def badS (C l₁ : ℝ) (r : ℕ) (ε : ℝ) (n s : ℕ) :
    Finset (Fin (numLevels C l₁ n) × Fin n → ℕ) :=
  (powersetCard s (univ : Finset (Fin n))).biUnion fun S =>
    ({E ∈ (({i : Fin (numLevels C l₁ n) | lev C l₁ i ≤ (n : ℝ) / s} : Finset _) ×ˢ S).powerset |
        #E ≤ r * s}).biUnion fun E =>
      {β ∈ outc n (fun i : Fin (numLevels C l₁ n) => bsize C l₁ n i) |
        ∏ i : Fin (numLevels C l₁ n), (lev C l₁ i / ((n : ℝ) / s)) ^
          (#{p ∈ E | p.1 = i} - tF β E i) ≤ Real.exp (-((1 + ε) * s * Real.log ((n : ℝ) / s)))}

theorem card_badS_le {C l₁ : ℝ} (hC : 1 < C) (hl : 1 ≤ l₁) {p : ℕ} (hp : 2 ≤ C ^ p) (r : ℕ)
    {ε : ℝ} {n s : ℕ} (hs : 0 < s) (hsn : s ≤ n)
    (hσ : 1 ≤ Real.log ((n : ℝ) / s))
    (hε : Real.exp (1 + 2 * r) * (2 * Real.log ((n : ℝ) / s) ^ p) ≤
      Real.exp (ε / 2 * Real.log ((n : ℝ) / s))) :
    (#(badS C l₁ r ε n s) : ℝ) ≤
      #(outc n (fun i : Fin (numLevels C l₁ n) => bsize C l₁ n i)) *
        Real.exp (-(ε / 2 * Real.log ((n : ℝ) / s)) * s) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hn : 0 < n := hs.trans_le hsn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set Ω := outc n (fun i : Fin (numLevels C l₁ n) => bsize C l₁ n i)
  set x := Real.log ((n : ℝ) / s) with hx
  set I : Finset (Fin (numLevels C l₁ n)) := {i | lev C l₁ i ≤ (n : ℝ) / s} with hI
  set Q := Real.exp (-((1 + ε) * s * x)) with hQ
  have hfix : ∀ S ∈ powersetCard s (univ : Finset (Fin n)),
      ∀ E ∈ (I ×ˢ S).powerset.filter (fun E => #E ≤ r * s),
      (#{β ∈ Ω | ∏ i : Fin (numLevels C l₁ n), (lev C l₁ i / ((n : ℝ) / s)) ^
          (#{p ∈ E | p.1 = i} - tF β E i) ≤ Q} : ℝ) ≤ #Ω * (Q * Real.exp (2 * (r * s))) := by
    intro S hS E hE
    obtain ⟨hE1, hE2⟩ := mem_filter.1 hE
    refine (card_bad_fixed _ (fun i => bsize_pos C l₁ hn i) E _ (fun i => ?_)
      (Real.exp_pos _).le).trans ?_
    · have h1 : #{p ∈ E | p.1 = i} ≤ s := by
        rw [← (mem_powersetCard.1 hS).2]
        refine card_le_card_of_injOn Prod.snd (fun q hq => ?_) ?_
        · exact (mem_product.1 (mem_powerset.1 hE1 (mem_filter.1 hq).1)).2
        · intro q hq q' hq' h
          exact Prod.ext ((mem_filter.1 hq).2.trans (mem_filter.1 hq').2.symm) h
      have h2 := bsize_ge C l₁ n i
      have h3 := lev_pos C l₁ i
      calc (#{p ∈ E | p.1 = i} : ℝ) ≤ s := by exact_mod_cast h1
        _ = lev C l₁ i / ((n : ℝ) / s) * ((n : ℝ) / lev C l₁ i) := by field_simp
        _ ≤ _ := by gcongr
    · have : (#E : ℝ) ≤ r * s := by exact_mod_cast hE2
      gcongr
  have hcardE : ∀ S ∈ powersetCard s (univ : Finset (Fin n)),
      (#((I ×ˢ S).powerset.filter (fun E => #E ≤ r * s)) : ℝ) ≤ (2 * x ^ p) ^ s := by
    intro S hS
    calc _ ≤ (#(I ×ˢ S).powerset : ℝ) := by exact_mod_cast card_filter_le _ _
      _ = ((2 : ℝ) ^ #I) ^ s := by
          rw [card_powerset, card_product, (mem_powersetCard.1 hS).2, pow_mul]; push_cast; rfl
      _ ≤ _ := by
          gcongr
          exact two_pow_card_levels hC hl hp hσ (by positivity) _
  have hB : 0 ≤ (#Ω : ℝ) * (Q * Real.exp (2 * (r * s))) := by positivity
  calc (#(badS C l₁ r ε n s) : ℝ)
      ≤ ∑ S ∈ powersetCard s (univ : Finset (Fin n)),
        ∑ E ∈ (I ×ˢ S).powerset.filter (fun E => #E ≤ r * s),
        (#{β ∈ Ω | ∏ i : Fin (numLevels C l₁ n), (lev C l₁ i / ((n : ℝ) / s)) ^
          (#{p ∈ E | p.1 = i} - tF β E i) ≤ Q} : ℝ) := by
        have h := card_biUnion_le (s := powersetCard s (univ : Finset (Fin n))) (t := fun S =>
          ((I ×ˢ S).powerset.filter (fun E => #E ≤ r * s)).biUnion fun E =>
          {β ∈ Ω | ∏ i : Fin (numLevels C l₁ n), (lev C l₁ i / ((n : ℝ) / s)) ^
          (#{p ∈ E | p.1 = i} - tF β E i) ≤ Q})
        have h' := h.trans (sum_le_sum fun S _ => card_biUnion_le)
        exact_mod_cast h'
    _ ≤ ∑ S ∈ powersetCard s (univ : Finset (Fin n)),
        (2 * x ^ p) ^ s * (#Ω * (Q * Real.exp (2 * (r * s)))) := by
        refine sum_le_sum fun S hS => ?_
        refine (sum_le_card_nsmul _ _ _ (hfix S hS)).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hcardE S hS) hB
    _ = (n.choose s : ℝ) * ((2 * x ^ p) ^ s * (#Ω * (Q * Real.exp (2 * (r * s))))) := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ Real.exp (s * (1 + x)) * ((2 * x ^ p) ^ s * (#Ω * (Q * Real.exp (2 * (r * s))))) := by
        gcongr
        exact choose_le_exp n s hs hsn
    _ = #Ω * ((Real.exp (1 + 2 * r) * (2 * x ^ p)) ^ s * Real.exp (-(ε * x * s))) := by
        rw [mul_pow (Real.exp _), ← Real.exp_natCast_mul]
        have e : Real.exp (s * (1 + x)) * (Q * Real.exp (2 * (r * s))) =
            Real.exp (s * (1 + 2 * r)) * Real.exp (-(ε * x * s)) := by
          rw [hQ, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        linear_combination (2 * x ^ p) ^ s * #Ω * e
    _ ≤ #Ω * (Real.exp (ε / 2 * x) ^ s * Real.exp (-(ε * x * s))) := by gcongr
    _ = _ := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 2; ring

theorem mem_badS {C l₁ : ℝ} {r : ℕ} {ε : ℝ} {n : ℕ}
    {β : Fin (numLevels C l₁ n) × Fin n → ℕ}
    (hβ : β ∈ outc n (fun i : Fin (numLevels C l₁ n) => bsize C l₁ n i))
    {β' : ℕ → Fin n → ℕ} (hββ : ∀ (i : Fin (numLevels C l₁ n)) a, β' i a = β (i, a))
    {S : Finset (Fin n)} {E : Finset (ℕ × Fin n)} (hcfg : IsConfig β' (numLevels C l₁ n) r S E)
    (hσ : 0 < Real.log ((n : ℝ) / #S))
    (hviol : (1 + ε) * #S < ∑ i ∈ range (numLevels C l₁ n) with lev C l₁ i ≤ (n : ℝ) / #S,
      (1 - lam C l₁ i / Real.log ((n : ℝ) / #S)) * ((mE E i : ℝ) - tE β' E i)) :
    β ∈ badS C l₁ r ε n #S := by
  classical
  set σ := (n : ℝ) / #S with hσd
  have hσ0 : 0 < σ := by
    rcases (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg #S) : 0 ≤ σ).eq_or_lt with h | h
    · rw [hσd, ← h, Real.log_zero] at hσ; exact absurd hσ (lt_irrefl _)
    · exact h
  let φ : Fin (numLevels C l₁ n) × Fin n → ℕ × Fin n := fun p => (p.1, p.2)
  have hφ : Function.Injective φ := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    simp only [φ, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) h.2
  let E' : Finset (Fin (numLevels C l₁ n) × Fin n) := {p | φ p ∈ E ∧ lev C l₁ p.1 ≤ σ}
  have hE'E : E'.image φ ⊆ E := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    exact (mem_filter.1 hp).2.1
  have hEc : #E ≤ r * #S := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := S) fun p hp => hcfg.mem p hp]
    refine (sum_le_card_nsmul _ _ r fun a ha => hcfg.deg_le a ha).trans ?_
    rw [smul_eq_mul, mul_comm]
  have hlev : ∀ i : Fin (numLevels C l₁ n), lev C l₁ i ≤ σ →
      ({p ∈ E | p.1 = (i : ℕ)} : Finset _) = ({p ∈ E' | p.1 = i} : Finset _).image φ := by
    intro i hi
    ext ⟨j, a⟩
    simp only [mem_filter, mem_image, E', φ, mem_univ, true_and]
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨(i, a), ⟨⟨h1, hi⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨i', a'⟩, ⟨⟨h1, h2⟩, h3⟩, h4⟩
      simp only [Prod.mk.injEq] at h3 h4
      obtain ⟨rfl, rfl⟩ := h4
      exact ⟨h1, by rw [h3]⟩
  have hm : ∀ i : Fin (numLevels C l₁ n), lev C l₁ i ≤ σ → mE E i = #{p ∈ E' | p.1 = i} := by
    intro i hi
    rw [mE, hlev i hi, card_image_of_injective _ hφ]
  have ht : ∀ i : Fin (numLevels C l₁ n), lev C l₁ i ≤ σ → tE β' E i = tF β E' i := by
    intro i hi
    rw [tE, hlev i hi, image_image, tF]
    congr 1
    refine image_congr fun p _ => ?_
    exact hββ p.1 p.2
  have htm : ∀ i, tF β E' i ≤ #{p ∈ E' | p.1 = i} := fun i => card_image_le
  have h0 : ∀ i : Fin (numLevels C l₁ n), ¬ lev C l₁ i ≤ σ → #{p ∈ E' | p.1 = i} = 0 := by
    intro i hi
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro p hp rfl
    exact hi (mem_filter.1 hp).2.2
  refine mem_biUnion.2 ⟨S, mem_powersetCard.2 ⟨subset_univ _, rfl⟩, mem_biUnion.2 ⟨E',
    mem_filter.2 ⟨mem_powerset.2 fun p hp => mem_product.2 ⟨mem_filter.2 ⟨mem_univ _,
      (mem_filter.1 hp).2.2⟩, hcfg.mem _ (mem_filter.1 hp).2.1⟩, ?_⟩, mem_filter.2 ⟨hβ, ?_⟩⟩⟩
  · rw [← card_image_of_injective E' hφ]
    exact (card_le_card hE'E).trans hEc
  · have hsum : ∑ i ∈ range (numLevels C l₁ n) with lev C l₁ i ≤ σ,
        (1 - lam C l₁ i / Real.log σ) * ((mE E i : ℝ) - tE β' E i) =
        ∑ i : Fin (numLevels C l₁ n), (1 - lam C l₁ i / Real.log σ) *
          ((#{p ∈ E' | p.1 = i} - tF β E' i : ℕ) : ℝ) := by
      rw [sum_filter, ← Fin.sum_univ_eq_sum_range (fun i => if lev C l₁ i ≤ σ then
        (1 - lam C l₁ i / Real.log σ) * ((mE E i : ℝ) - tE β' E i) else 0)]
      refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [hm i h, ht i h, Nat.cast_sub (htm i)]
      · rw [h0 i h, Nat.zero_sub, Nat.cast_zero, mul_zero]
    have hy : ∀ (i : Fin (numLevels C l₁ n)) (k : ℕ), (lev C l₁ i / σ) ^ k =
        Real.exp (-(Real.log σ * ((1 - lam C l₁ i / Real.log σ) * k))) := by
      intro i k
      rw [lev]
      nth_rewrite 1 [← Real.exp_log hσ0]
      rw [← Real.exp_sub, ← Real.exp_natCast_mul]
      congr 1
      field_simp
      ring
    rw [hsum] at hviol
    rw [prod_congr rfl fun i _ => hy i _, ← Real.exp_sum, Real.exp_le_exp, sum_neg_distrib,
      ← mul_sum, neg_le_neg_iff, mul_comm (Real.log σ)]
    gcongr

/-- Lemma 1, in the form in which it is used: for large `n` some outcome is good.
The number `σ₀` does not depend on `λ₁`. -/
theorem exists_good (C : ℝ) (hC : 1 < C) (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ σ₀ : ℝ, 1 < σ₀ ∧ ∀ l₁ : ℝ, 1 ≤ l₁ → ∀ᶠ n : ℕ in atTop,
      ∃ β : ℕ → Fin n → ℕ, IsChoice C l₁ n β ∧ Good C l₁ r ε σ₀ n β := by
  obtain ⟨p, hp⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hC).eventually_ge_atTop 2).exists
  obtain ⟨L₀, hL₀, hL⟩ := exists_sigma p r hε
  have hσ₀ : 1 < Real.exp L₀ := Real.one_lt_exp_iff.2 (by linarith)
  refine ⟨Real.exp L₀, hσ₀, fun l₁ hl => ?_⟩
  filter_upwards [sum_failure (half_pos hε) hσ₀, eventually_gt_atTop 0] with n hsum hn
  set Ω := outc n (fun i : Fin (numLevels C l₁ n) => bsize C l₁ n i) with hΩ
  have hΩ0 : (0 : ℝ) < #Ω := by
    have : 0 < #Ω := by
      rw [hΩ, outc, Fintype.card_piFinset]
      exact prod_pos fun p _ => by rw [card_range]; exact bsize_pos C l₁ hn _
    exact_mod_cast this
  let J := (Icc 1 n).filter (fun s : ℕ => Real.exp L₀ ≤ (n : ℝ) / s)
  have hlogσ : ∀ s : ℕ, Real.exp L₀ ≤ (n : ℝ) / s → L₀ ≤ Real.log ((n : ℝ) / s) := fun s hs =>
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hs)).2 hs
  have hbad : #(J.biUnion fun s => badS C l₁ r ε n s) < #Ω := by
    have : (#(J.biUnion fun s => badS C l₁ r ε n s) : ℝ) < #Ω := by
      calc _ ≤ ∑ s ∈ J, (#(badS C l₁ r ε n s) : ℝ) := by exact_mod_cast card_biUnion_le
        _ ≤ ∑ s ∈ J, #Ω * Real.exp (-(ε / 2 * Real.log ((n : ℝ) / s)) * s) := by
            refine sum_le_sum fun s hs => ?_
            obtain ⟨h1, h2⟩ := mem_filter.1 hs
            obtain ⟨h3, h4⟩ := mem_Icc.1 h1
            exact card_badS_le hC hl hp r h3 h4 (hL₀.trans (hlogσ s h2)) (hL _ (hlogσ s h2))
        _ = #Ω * ∑ s ∈ J, Real.exp (-(ε / 2 * Real.log ((n : ℝ) / s)) * s) := by rw [mul_sum]
        _ < #Ω * 1 := by gcongr
        _ = _ := mul_one _
    exact_mod_cast this
  obtain ⟨β, hβ, hβb⟩ := exists_mem_notMem_of_card_lt_card hbad
  refine ⟨fun i a => if h : i < numLevels C l₁ n then β (⟨i, h⟩, a) else 0, ?_, ?_⟩
  · intro i hi a
    simp only [hi, dite_true]
    exact mem_range.1 (Fintype.mem_piFinset.1 hβ (⟨i, hi⟩, a))
  · intro S E hcfg hσ
    by_contra hv
    refine hβb (mem_biUnion.2 ⟨#S, mem_filter.2 ⟨mem_Icc.2 ⟨?_, ?_⟩, hσ⟩,
      mem_badS hβ (fun i a => by simp) hcfg ?_ (not_le.1 hv)⟩)
    · obtain ⟨p, hp⟩ := hcfg.nonempty
      exact card_pos.2 ⟨p.2, hcfg.mem p hp⟩
    · simpa using card_le_univ S
    · linarith [hlogσ _ hσ]

/-! ## Proof of Theorem 1 (Section 3) -/

/-- Section 3: the weighted sum is largest when the `r` largest weights are used fully. -/
theorem sum_weights_le {r : ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (J : Finset ℕ) (j : ℕ)
    (hJ : ∀ i ∈ J, i ≤ j) (m : ℕ → ℝ) {s : ℝ} (hs : 0 ≤ s) (hm0 : ∀ i, 0 ≤ m i)
    (hms : ∀ i, m i ≤ s) (hsum : ∑ i ∈ J, m i ≤ r * s) :
    ∑ i ∈ J, u ^ (j - i) * m i ≤ (∑ q ∈ range r, u ^ q) * s := by
  have h1 : ∑ i ∈ J, (u ^ (j - i) - u ^ r) * m i ≤ ∑ q ∈ range r, (u ^ q - u ^ r) * s := by
    calc _ ≤ ∑ i ∈ J, (if j - i < r then (u ^ (j - i) - u ^ r) * s else 0) := by
          refine sum_le_sum fun i _ => ?_
          split_ifs with h
          · have : u ^ r ≤ u ^ (j - i) := pow_le_pow_of_le_one hu0.le hu1.le h.le
            exact mul_le_mul_of_nonneg_left (hms i) (by linarith)
          · have : u ^ (j - i) ≤ u ^ r := pow_le_pow_of_le_one hu0.le hu1.le (not_lt.1 h)
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hm0 i)
      _ = ∑ q ∈ (J.filter fun i => j - i < r).image (fun i => j - i), (u ^ q - u ^ r) * s := by
          rw [← sum_filter, sum_image]
          intro a ha b hb h
          have h2 := hJ a (mem_filter.1 ha).1
          have h3 := hJ b (mem_filter.1 hb).1
          simp only at h
          omega
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun q hq _ => ?_
          · intro q hq
            obtain ⟨i, hi, rfl⟩ := mem_image.1 hq
            exact mem_range.2 (mem_filter.1 hi).2
          · have : u ^ r ≤ u ^ q := pow_le_pow_of_le_one hu0.le hu1.le (mem_range.1 hq).le
            exact mul_nonneg (by linarith) hs
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, card_range,
    nsmul_eq_mul] at h1
  have h2 : u ^ r * ∑ i ∈ J, m i ≤ u ^ r * (r * s) := by gcongr
  linarith

/-- The configuration of an `r`-regular subgraph. -/
theorem exists_config_of_regular {C l₁ : ℝ} {n r : ℕ} {β : ℕ → Fin n → ℕ} (hr : 2 ≤ r)
    (hβ : IsChoice C l₁ n β) (h : HasRegularSubgraph (levelGraph C l₁ n β) r) :
    ∃ (S : Finset (Fin n)) (E : Finset (ℕ × Fin n)), IsConfig β (numLevels C l₁ n) r S E ∧
      0 < #S ∧ (∀ i, mE E i = r * tE β E i) ∧ (∀ i, mE E i ≤ #S) ∧
      ∑ i ∈ range (numLevels C l₁ n), mE E i = r * #S ∧ ∀ i, tE β E i ≤ bsize C l₁ n i := by
  classical
  obtain ⟨H, ⟨w, hw⟩, hd⟩ := h
  set K := numLevels C l₁ n with hK
  let S : Finset (Fin n) := {a | (Sum.inl a : Vert C l₁ n) ∈ H.verts}
  let E : Finset (ℕ × Fin n) := {p ∈ range K ×ˢ (univ : Finset (Fin n)) |
    ∃ h : p.1 < K, H.Adj (Sum.inl p.2) (Sum.inr ⟨⟨p.1, h⟩, ⟨β p.1 p.2, hβ p.1 h p.2⟩⟩)}
  have hE : ∀ i a, (i, a) ∈ E ↔
      ∃ h : i < K, H.Adj (Sum.inl a) (Sum.inr ⟨⟨i, h⟩, ⟨β i a, hβ i h a⟩⟩) := by
    intro i a
    simp only [E, mem_filter, mem_product, mem_range, mem_univ, and_true]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hS : ∀ a, a ∈ S ↔ (Sum.inl a : Vert C l₁ n) ∈ H.verts := fun a => by simp [S]
  -- every edge of `H` at `a`
  have hadj : ∀ a x, H.Adj (Sum.inl a) x → ∃ (i : ℕ) (h : i < K),
      x = Sum.inr ⟨⟨i, h⟩, ⟨β i a, hβ i h a⟩⟩ := by
    intro a x hx
    rcases x with a' | ⟨⟨i, hi⟩, b⟩
    · exact absurd (H.adj_sub hx) levelGraph_not_adj_inl
    · refine ⟨i, hi, ?_⟩
      have := levelGraph_adj_inl_inr.1 (H.adj_sub hx)
      congr 2
      exact Fin.ext this.symm
  have hmem : ∀ p ∈ E, p.2 ∈ S := by
    rintro ⟨i, a⟩ hp
    obtain ⟨h, h'⟩ := (hE i a).1 hp
    exact (hS a).2 (H.edge_vert h')
  have hdeg : ∀ a ∈ S, #{p ∈ E | p.2 = a} = r := by
    intro a ha
    rw [← hd _ ((hS a).1 ha), Set.ncard_eq_toFinset_card']
    refine card_bij (fun p hp => Sum.inr ⟨⟨p.1, ((hE p.1 p.2).1 (mem_filter.1 hp).1).1⟩,
      ⟨β p.1 p.2, hβ p.1 ((hE p.1 p.2).1 (mem_filter.1 hp).1).1 p.2⟩⟩) ?_ ?_ ?_
    · rintro ⟨i, a'⟩ hp
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      simp only at h2
      subst h2
      rw [Set.mem_toFinset]
      exact ((hE _ _).1 h1).2
    · rintro ⟨i, a'⟩ hp ⟨j, b'⟩ hq h
      have h2 := (mem_filter.1 hp).2
      have h3 := (mem_filter.1 hq).2
      simp only at h2 h3
      subst h2 h3
      have := congrArg (fun x : Vert C l₁ n => x.elim (fun _ => 0) (fun y => (y.1 : ℕ))) h
      simp only [Sum.elim_inr] at this
      rw [this]
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := hadj a x (Set.mem_toFinset.1 hx)
      exact ⟨(i, a), mem_filter.2 ⟨(hE i a).2 ⟨hi, Set.mem_toFinset.1 hx⟩, rfl⟩, rfl⟩
  have hfib : ∀ p ∈ E, #{q ∈ E | q.1 = p.1 ∧ β q.1 q.2 = β p.1 p.2} = r := by
    rintro ⟨i, a⟩ hp
    obtain ⟨hi, h⟩ := (hE i a).1 hp
    rw [← hd _ (H.edge_vert h.symm), Set.ncard_eq_toFinset_card']
    refine card_bij (fun q _ => Sum.inl q.2) ?_ ?_ ?_
    · rintro ⟨j, b⟩ hq
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hq
      simp only at h2 h3
      subst h2
      rw [Set.mem_toFinset]
      obtain ⟨_, h4⟩ := (hE _ _).1 h1
      simp only [h3] at h4
      exact h4.symm
    · rintro ⟨j, b⟩ hq ⟨j', b'⟩ hq' h
      have h2 := (mem_filter.1 hq).2.1
      have h2' := (mem_filter.1 hq').2.1
      simp only at h2 h2'
      cases h
      rw [h2, h2']
    · intro x hx
      have hx' : H.Adj _ _ := Set.mem_toFinset.1 hx
      rcases x with b | y
      · have h5 := levelGraph_adj_inl_inr.1 (H.adj_sub hx'.symm)
        simp only at h5
        refine ⟨(i, b), mem_filter.2 ⟨(hE i b).2 ⟨hi, ?_⟩, rfl, h5⟩, rfl⟩
        simp only [h5]
        exact hx'.symm
      · exact absurd (H.adj_sub hx') levelGraph_not_adj_inr
  have hS0 : S.Nonempty := by
    rcases w with a | y
    · exact ⟨a, (hS a).2 hw⟩
    · have h1 := hd _ hw
      obtain ⟨x, hx⟩ : (H.neighborSet (Sum.inr y)).Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by omega)
      rcases x with a | z
      · exact ⟨a, (hS a).2 (H.edge_vert hx.symm)⟩
      · exact absurd (H.adj_sub hx) levelGraph_not_adj_inr
  have hEcard : #E = r * #S := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := S) fun p hp => hmem p hp,
      sum_congr rfl hdeg, sum_const, smul_eq_mul, mul_comm]
  refine ⟨S, E, ⟨?_, ?_, hmem, fun a ha => (hdeg a ha).le, ?_⟩, card_pos.2 hS0, ?_, ?_, ?_, ?_⟩
  · rw [← card_pos, hEcard]
    exact Nat.mul_pos (by omega) (card_pos.2 hS0)
  · rintro ⟨i, a⟩ hp
    exact ((hE i a).1 hp).1
  · intro p hp
    have h1 := hfib p hp
    obtain ⟨q, hq, hqp⟩ := exists_mem_ne
      (s := {q ∈ E | q.1 = p.1 ∧ β q.1 q.2 = β p.1 p.2}) (by rw [h1]; omega) p
    exact ⟨q, (mem_filter.1 hq).1, hqp, (mem_filter.1 hq).2⟩
  · intro i
    rw [mE, tE, mul_comm]
    rw [card_eq_sum_card_image (fun p : ℕ × Fin n => β p.1 p.2), sum_congr rfl (g := fun _ => r),
      sum_const, smul_eq_mul]
    intro b hb
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hb
    obtain ⟨h1, rfl⟩ := mem_filter.1 hp
    rw [filter_filter]
    exact hfib p h1
  · intro i
    rw [mE]
    refine card_le_card_of_injOn Prod.snd (fun p hp => hmem p (mem_filter.1 hp).1) ?_
    intro q hq q' hq' h
    exact Prod.ext ((mem_filter.1 hq).2.trans (mem_filter.1 hq').2.symm) h
  · rw [← hEcard]
    refine (card_eq_sum_card_fiberwise fun p hp => ?_).symm
    exact mem_coe.2 (mem_range.2 ((hE p.1 p.2).1 hp).1)
  · intro i
    rw [tE, ← card_range (bsize C l₁ n i)]
    refine card_le_card fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    obtain ⟨h1, rfl⟩ := mem_filter.1 hp
    exact mem_range.2 (hβ _ ((hE p.1 p.2).1 h1).1 _)

theorem Good.mono {C l₁ : ℝ} {r : ℕ} {ε σ₀ σ₁ : ℝ} {n : ℕ} {β : ℕ → Fin n → ℕ}
    (h : Good C l₁ r ε σ₀ n β) (hσ : σ₀ ≤ σ₁) : Good C l₁ r ε σ₁ n β :=
  fun S E hc h1 => h S E hc (hσ.trans h1)

/-- Section 3, first part, with (3)-(6): for `1/C < u_r`, a good outcome has no `r`-regular
subgraph, for `ε` small, and for `λ₁` large in terms of `σ₀`. -/
theorem not_hasRegularSubgraph_of_good {r : ℕ} (hr : 3 ≤ r) {C : ℝ} (hC : 1 < C)
    (hu : 1 / C < uRoot r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ σ₀ : ℝ, 1 < σ₀ → ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ l₁ : ℝ, Λ ≤ l₁ →
      ∀ᶠ n : ℕ in atTop, ∀ β : ℕ → Fin n → ℕ, IsChoice C l₁ n β → Good C l₁ r ε σ₀ n β →
        ¬ HasRegularSubgraph (levelGraph C l₁ n β) r := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hC0 : 0 < C := by linarith
  set u := 1 / C with hud
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := by rw [hud, div_lt_one hC0]; exact hC
  set G := ∑ q ∈ range r, u ^ q with hG
  have hG0 : 0 ≤ G := sum_nonneg fun _ _ => by positivity
  set ρ : ℝ := 1 - 1 / r with hρ
  have hρ1 : ρ ≤ 1 := by rw [hρ]; have : (0 : ℝ) ≤ 1 / r := by positivity
                         linarith
  have hρr : ρ * r = r - 1 := by rw [hρ]; field_simp
  have hρ0 : 0 < ρ := by
    by_contra h
    have : ρ * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by linarith)
    linarith
  have hGlt : ρ * G < r - 2 := by
    have h1 := sum_pow_lt (by omega : 2 ≤ r) hu0 hu
    rw [(uRoot_spec hr).2, lt_div_iff₀ (by linarith), ← hG] at h1
    have : r * (ρ * G) < r * (r - 2) := by
      calc r * (ρ * G) = G * (ρ * r) := by ring
        _ = G * (r - 1) := by rw [hρr]
        _ < _ := h1
    exact lt_of_mul_lt_mul_left this (by linarith)
  set δ := r - 2 - ρ * G with hδ
  have hδ0 : 0 < δ := by linarith
  have hδr : δ ≤ r := by have := mul_nonneg hρ0.le hG0; linarith
  set ε := δ / (2 * r) with hε
  have hε0 : 0 < ε := by positivity
  set L := 16 * r / δ with hL
  have hL16 : 16 ≤ L := by rw [hL, le_div_iff₀ hδ0]; linarith
  have hLδ : 4 * r / L = δ / 4 := by rw [hL]; field_simp; norm_num
  have hfinal : (1 + ε) * (ρ * G) + δ / 4 < r - 2 - ε := by
    have h1 : ε * (ρ * G) ≤ ε * (r - 2) := by gcongr
    have h2 : ε * r = δ / 2 := by rw [hε]; field_simp
    nlinarith
  refine ⟨ε, hε0, fun σ₀ hσ₀ => ?_⟩
  -- enlarge `σ₀`
  set σ₁ := max σ₀ (Real.exp (Real.log L / ε)) with hσ₁
  have hσ₁1 : 1 < σ₁ := hσ₀.trans_le (le_max_left _ _)
  have hL1 : Real.log L ≤ ε * Real.log σ₁ := by
    have : Real.log L / ε ≤ Real.log σ₁ := by
      rw [Real.le_log_iff_exp_le (by linarith)]; exact le_max_right _ _
    rw [div_le_iff₀ hε0] at this; linarith
  refine ⟨max 1 (max (Real.log 2 / (C - 1)) (Real.log (L * σ₁))), le_max_left _ _,
    fun l₁ hΛ => ?_⟩
  have hl : 1 ≤ l₁ := (le_max_left _ _).trans hΛ
  have hl' : Real.log 2 / (C - 1) ≤ l₁ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hΛ
  have hLσ₁ : 0 < L * σ₁ := by positivity
  have hl'' : L * σ₁ ≤ lev C l₁ 0 := by
    rw [lev_zero, ← Real.log_le_iff_le_exp hLσ₁]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans hΛ
  filter_upwards [eventually_lev_zero_le C l₁, eventually_gt_atTop 0] with n hn0 hn β hβ hgood hreg
  obtain ⟨S, E, hcfg, hS, hmt, hms, hsum, htb⟩ := exists_config_of_regular (by omega) hβ hreg
  have hgood' := hgood.mono (le_max_left σ₀ (Real.exp (Real.log L / ε))) S E hcfg
  set K := numLevels C l₁ n with hK
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (0 : ℝ) < #S := by exact_mod_cast hS
  set s : ℝ := (#S : ℝ) with hsd
  set σ := (n : ℝ) / s with hσd
  have hσ0 : 0 < σ := by positivity
  have hsum' : ∑ i ∈ range K, (mE E i : ℝ) = r * s := by rw [hsd]; exact_mod_cast hsum
  have hmono := lev_strictMono hC hl
  -- the large levels, (3)
  have htail : ∑ i ∈ range K with L * σ ≤ lev C l₁ i, (mE E i : ℝ) ≤ δ / 4 * s := by
    calc _ ≤ ∑ i ∈ range K with L * σ ≤ lev C l₁ i, r * (bsize C l₁ n i : ℝ) := by
          refine sum_le_sum fun i _ => ?_
          rw [hmt i]; push_cast
          gcongr
          exact htb i
      _ = r * ∑ i ∈ range K with L * σ ≤ lev C l₁ i, (bsize C l₁ n i : ℝ) := by rw [mul_sum]
      _ ≤ r * (4 * n / (L * σ)) := by
          gcongr
          exact sum_bsize_tail hC hl hl' hn hn0 (by positivity)
      _ = 4 * r / L * s := by rw [hσd]; field_simp
      _ = _ := by rw [hLδ]
  rcases lt_or_ge σ σ₁ with hlt | hge
  · -- all levels are large
    rw [filter_true_of_mem, hsum'] at htail
    · have : (r : ℝ) ≤ δ / 4 := le_of_mul_le_mul_right htail hs
      linarith
    · intro i _
      refine le_trans ?_ (hmono.monotone (Nat.zero_le i))
      refine le_trans ?_ hl''
      gcongr
  have hg := hgood' hge
  have hlσ : 0 < Real.log σ := Real.log_pos (hσ₁1.trans_le hge)
  have hL2 : Real.log L ≤ ε * Real.log σ := by
    refine hL1.trans ?_
    have := Real.log_le_log (by linarith) hge
    gcongr
  have hmt' : ∀ i, (mE E i : ℝ) - tE β E i = ρ * mE E i := by
    intro i
    rw [hmt i, hρ]; push_cast; field_simp
  set X : ℕ → ℝ := fun i => min 1 (lam C l₁ i / Real.log σ) with hX
  have hlevσ : ∀ i, lev C l₁ i ≤ σ ↔ lam C l₁ i / Real.log σ ≤ 1 := by
    intro i
    rw [div_le_one hlσ, lev, Real.le_log_iff_exp_le hσ0]
  have hX0 : ∀ i, 0 ≤ X i := fun i =>
    le_min zero_le_one (div_nonneg (lam_pos hC hl i).le hlσ.le)
  -- (4)
  have h4 : ∑ i ∈ range K, (1 - X i) * (ρ * mE E i) ≤ (1 + ε) * s := by
    refine le_trans (le_of_eq ?_) hg
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [hmt' i, hX]; simp only; rw [min_eq_right ((hlevσ i).1 h)]
    · rw [hX]; simp only
      rw [min_eq_left (le_of_not_ge fun h' => h ((hlevσ i).2 h')), sub_self, zero_mul]
  have h6 : (r - 2 - ε) * s ≤ ρ * ∑ i ∈ range K, X i * mE E i := by
    have e : ∑ i ∈ range K, (1 - X i) * (ρ * mE E i) =
        ρ * ∑ i ∈ range K, (mE E i : ℝ) - ρ * ∑ i ∈ range K, X i * mE E i := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e, hsum', ← mul_assoc, hρr] at h4
    linarith
  -- the split into large and other levels
  have hsplit := sum_filter_add_sum_filter_not (range K) (fun i => L * σ ≤ lev C l₁ i)
    (fun i => X i * (mE E i : ℝ))
  have hbig : ∑ i ∈ range K with L * σ ≤ lev C l₁ i, X i * (mE E i : ℝ) ≤ δ / 4 * s := by
    refine le_trans (sum_le_sum fun i _ => ?_) htail
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (min_le_left _ _)
  have hsmall : ∑ i ∈ range K with ¬ L * σ ≤ lev C l₁ i, X i * (mE E i : ℝ) ≤
      (1 + ε) * (G * s) := by
    set J := (range K).filter fun i => ¬ L * σ ≤ lev C l₁ i with hJ
    rcases J.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty]; positivity
    obtain ⟨j, hj, hjmax⟩ := exists_max_image J id h
    have hlamj : lam C l₁ j / Real.log σ ≤ 1 + ε := by
      have h1 := not_le.1 (mem_filter.1 hj).2
      rw [lev, ← Real.lt_log_iff_exp_lt (by positivity),
        Real.log_mul (by linarith) hσ0.ne'] at h1
      rw [div_le_iff₀ hlσ]; linarith
    -- (5)
    have h5 : ∀ i ∈ J, X i ≤ (1 + ε) * u ^ (j - i) := by
      intro i hi
      have hij : i ≤ j := hjmax i hi
      have e : lam C l₁ i = lam C l₁ j * u ^ (j - i) := by
        have e' : C ^ j = C ^ i * C ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij]
        rw [lam, lam, hud, one_div, inv_pow, e']
        field_simp
      calc X i ≤ lam C l₁ i / Real.log σ := min_le_right _ _
        _ = lam C l₁ j / Real.log σ * u ^ (j - i) := by rw [e]; ring
        _ ≤ _ := by gcongr
    calc _ ≤ ∑ i ∈ J, (1 + ε) * (u ^ (j - i) * (mE E i : ℝ)) := by
          refine sum_le_sum fun i hi => ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (h5 i hi) (Nat.cast_nonneg _)
      _ = (1 + ε) * ∑ i ∈ J, u ^ (j - i) * (mE E i : ℝ) := by rw [mul_sum]
      _ ≤ _ := by
          gcongr
          refine sum_weights_le hu0 hu1 J j hjmax (fun i => (mE E i : ℝ)) hs.le
            (fun i => Nat.cast_nonneg _) (fun i => by rw [hsd]; exact_mod_cast hms i) ?_
          rw [← hsum']
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  have h7 : (r - 2 - ε) * s ≤ ((1 + ε) * (ρ * G) + δ / 4) * s := by
    refine h6.trans ?_
    rw [← hsplit]
    calc _ ≤ ρ * (δ / 4 * s + (1 + ε) * (G * s)) := by gcongr
      _ = ρ * (δ / 4 * s) + (1 + ε) * (ρ * G) * s := by ring
      _ ≤ 1 * (δ / 4 * s) + (1 + ε) * (ρ * G) * s := by gcongr
      _ = _ := by ring
  have := le_of_mul_le_mul_right h7 hs
  linarith

/-- Section 3, *Edge count*: adding isolated vertices. -/
theorem exists_fin_graph {V : Type*} [Fintype V] (G : SimpleGraph V) {r N : ℕ} (hr : 1 ≤ r)
    (hN : Fintype.card V ≤ N) (hG : G.IsBipartite) (hreg : ¬ HasRegularSubgraph G r) :
    ∃ G' : SimpleGraph (Fin N), G'.IsBipartite ∧ ¬ HasRegularSubgraph G' r ∧
      G'.edgeSet.ncard = G.edgeSet.ncard := by
  classical
  obtain ⟨e⟩ : Nonempty (V ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hN)
  refine ⟨G.map e, ?_, ?_, ?_⟩
  · obtain ⟨c⟩ := hG
    refine ⟨SimpleGraph.Coloring.mk (fun w => if h : ∃ v, e v = w then c h.choose else 0) ?_⟩
    rintro x y h
    obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 h
    have h1 : ∃ v, e v = e a := ⟨a, rfl⟩
    have h2 : ∃ v, e v = e b := ⟨b, rfl⟩
    rw [dite_eq_left h1, dite_eq_left h2, e.injective h1.choose_spec, e.injective h2.choose_spec]
    exact c.valid hab
  · rintro ⟨H, ⟨w, hw⟩, hd⟩
    refine hreg ⟨H.comap (SimpleGraph.Embedding.map e G).toHom, ?_, ?_⟩
    · have := hd w hw
      obtain ⟨y, hy⟩ : (H.neighborSet w).Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 (H.adj_sub hy)
      exact ⟨a, hw⟩
    · intro v hv
      rw [← hd (e v) hv, ← Set.ncard_image_of_injective _ e.injective]
      congr 1
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx.2
      · intro hy
        obtain ⟨a, b, hab, h1, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 (H.adj_sub hy)
        cases e.injective h1
        exact ⟨b, ⟨hab, hy⟩, rfl⟩
  · rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ e.sym2Map.injective]

/-- **Theorem 1, first statement.** Assembled from the lemmas above (Section 3,
*Edge count*: `λ₁ → ∞` and `C → 1/u_r`). -/
theorem exists_bipartite_no_regular {r : ℕ} (hr : 3 ≤ r) {c : ℝ} (hc : c < gammaConst r) :
    ∀ᶠ N : ℕ in atTop, ∃ G : SimpleGraph (Fin N), G.IsBipartite ∧
      ¬ HasRegularSubgraph G r ∧
      c * N * Real.log (Real.log N) ≤ (G.edgeSet.ncard : ℝ) := by
  obtain ⟨⟨hu0, hu1⟩, -⟩ := uRoot_spec hr
  set α := -Real.log (uRoot r) with hα
  have hα0 : 0 < α := by have := Real.log_neg hu0 hu1; linarith
  have hγ : gammaConst r = 1 / α := by rw [gammaConst, one_div (uRoot r), Real.log_inv]
  rw [hγ] at hc
  -- a positive constant between `c` and `γ_r`
  obtain ⟨c', hc', hc'1⟩ := exists_between (max_lt hc (by positivity : 0 < 1 / α))
  have hc'0 : 0 < c' := (le_max_right _ _).trans_lt hc'
  have hcc : c ≤ c' := (le_max_left _ _).trans hc'.le
  have h1 : α < 1 / c' := by rwa [lt_one_div hα0 hc'0]
  obtain ⟨y, hy1, hy2⟩ := exists_between h1
  have hy0 : 0 < y := hα0.trans hy1
  set C := Real.exp y with hCdef
  have hC : 1 < C := Real.one_lt_exp_iff.2 hy0
  have hlC : Real.log C = y := Real.log_exp y
  have hu : 1 / C < uRoot r := by
    rw [hCdef, one_div, ← Real.exp_neg, ← Real.lt_log_iff_exp_lt hu0]; linarith
  have hcy : c' < 1 / y := by rwa [lt_one_div hc'0 hy0]
  obtain ⟨c₂, hc₂1, hc₂2⟩ := exists_between hcy
  have hc₂0 : 0 < c₂ := hc'0.trans hc₂1
  obtain ⟨c₃, hc₃1, hc₃2⟩ := exists_between hc₂1
  set η := c₃ / c' - 1 with hηdef
  have hη : 0 < η := by
    have : 1 < c₃ / c' := by rwa [lt_div_iff₀ hc'0, one_mul]
    linarith
  have hη' : c' * (1 + η) = c₃ := by rw [hηdef]; field_simp; ring
  set θ := √(c₃ / c₂) with hθdef
  have hθ0 : 0 < θ := Real.sqrt_pos.2 (div_pos (hc'0.trans hc₃1) hc₂0)
  have hθ1 : θ < 1 := by
    rw [hθdef, Real.sqrt_lt' one_pos, one_pow, div_lt_one hc₂0]; exact hc₃2
  have hθ2 : c₂ * (θ * θ) = c₃ := by
    rw [hθdef, Real.mul_self_sqrt (div_pos (hc'0.trans hc₃1) hc₂0).le]; field_simp
  obtain ⟨ε, hε, H1⟩ := not_hasRegularSubgraph_of_good hr hC hu
  obtain ⟨σ₀, hσ₀, H2⟩ := exists_good C hC r ε hε
  obtain ⟨Λ, hΛ, H3⟩ := H1 σ₀ hσ₀
  set l₁ := max Λ (max (Real.log 2 / (C - 1)) (Real.log (4 / η))) with hl₁
  have hl : 1 ≤ l₁ := hΛ.trans (le_max_left _ _)
  have hl' : Real.log 2 / (C - 1) ≤ l₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hl'' : 4 / lev C l₁ 0 ≤ η := by
    have : Real.log (4 / η) ≤ l₁ := (le_max_right _ _).trans (le_max_right _ _)
    rw [Real.log_le_iff_le_exp (by positivity)] at this
    rw [lev_zero, div_le_iff₀ (Real.exp_pos _)]
    rwa [div_le_iff₀ hη, mul_comm] at this
  have hK := (tendsto_numLevels hC hl).eventually_const_lt (hlC.symm ▸ hc₂2)
  have hLL : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hnT : Tendsto (fun N : ℕ => ⌊(N : ℝ) / (1 + η)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity))
  have hsq : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hnT.eventually (H2 l₁ hl), hnT.eventually (H3 l₁ (le_max_left _ _)),
    hnT.eventually (card_vert_le hC hl hl'), hnT.eventually hK,
    hnT.eventually (hLL.eventually_gt_atTop 0),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((1 + η) / (1 - θ)),
    hsq.eventually_ge_atTop ((1 + η) / θ), eventually_gt_atTop 1,
    hLL.eventually_ge_atTop (Real.log 2 / (1 - θ))] with N h2 h3 h4 h5 h5' h6 h7 h8 h9
  set n := ⌊(N : ℝ) / (1 + η)⌋₊ with hn
  obtain ⟨β, hβ, hgood⟩ := h2
  have hN0 : (1 : ℝ) < N := by exact_mod_cast h8
  have hη1 : 0 < 1 + η := by linarith
  have hnN : (n : ℝ) ≤ N / (1 + η) := Nat.floor_le (by positivity)
  have hcard : Fintype.card (Vert C l₁ n) ≤ N := by
    have : (Fintype.card (Vert C l₁ n) : ℝ) ≤ N := by
      refine h4.trans ?_
      calc _ ≤ (1 + η) * ((N : ℝ) / (1 + η)) := by gcongr
        _ = N := by field_simp
    exact_mod_cast this
  obtain ⟨G', hb, hreg, hE⟩ := exists_fin_graph (levelGraph C l₁ n β) (by omega : 1 ≤ r) hcard
    (levelGraph_isBipartite _ _ _ _) (h3 β hβ hgood)
  refine ⟨G', hb, hreg, ?_⟩
  rw [hE, ncard_edgeSet_levelGraph hβ]
  push_cast
  have hnlow : θ * (N / (1 + η)) ≤ n := by
    have a1 := (Nat.lt_floor_add_one ((N : ℝ) / (1 + η))).le
    rw [← hn] at a1
    have a2 : 1 ≤ (1 - θ) * (N / (1 + η)) := by
      rw [div_le_iff₀ (by linarith)] at h6
      rw [← mul_div_assoc, le_div_iff₀ hη1]; linarith
    linarith
  have hnsq : √(N : ℝ) ≤ n := by
    refine le_trans ?_ hnlow
    rw [div_le_iff₀ hθ0] at h7
    rw [← mul_div_assoc, le_div_iff₀ hη1]
    calc _ ≤ √(N : ℝ) * (√(N : ℝ) * θ) := by gcongr
      _ = θ * (√(N : ℝ) * √(N : ℝ)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (by linarith)]
  have hlN : 0 < Real.log N := Real.log_pos hN0
  have hll0 : 0 < Real.log (Real.log N) := by
    refine lt_of_lt_of_le (div_pos (Real.log_pos one_lt_two) (by linarith)) h9
  have hlln : θ * Real.log (Real.log N) ≤ Real.log (Real.log n) := by
    have b1 : Real.log N / 2 ≤ Real.log n := by
      rw [← Real.log_sqrt (by linarith)]
      exact Real.log_le_log (Real.sqrt_pos.2 (by linarith)) hnsq
    have b2 := Real.log_le_log (by positivity) b1
    rw [Real.log_div hlN.ne' two_ne_zero] at b2
    rw [div_le_iff₀ (by linarith)] at h9
    linarith
  have hKn : c₂ * Real.log (Real.log n) ≤ numLevels C l₁ n := ((lt_div_iff₀ h5').1 h5).le
  calc c * N * Real.log (Real.log N) ≤ c' * N * Real.log (Real.log N) := by gcongr
    _ = c₂ * (θ * Real.log (Real.log N)) * (θ * (N / (1 + η))) := by
        have : c₂ * (θ * Real.log (Real.log N)) * (θ * (N / (1 + η)))
          = (c₂ * (θ * θ)) * Real.log (Real.log N) * (N / (1 + η)) := by ring
        rw [this, hθ2, ← hη']; field_simp
    _ ≤ numLevels C l₁ n * n := by
        refine mul_le_mul (le_trans ?_ hKn) hnlow (by positivity) (by positivity)
        gcongr

/-- Section 3, *Cycles*: the union of `k` pairwise edge-disjoint cycles with the same vertex set
is a `2k`-regular subgraph. -/
theorem hasRegularSubgraph_of_cycles {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (h : HasEdgeDisjointCycles G k) : HasRegularSubgraph G (2 * k) := by
  classical
  obtain ⟨u, p, hc, hd, hs⟩ := h
  have i0 : Fin k := ⟨0, hk⟩
  refine ⟨⨆ i, (p i).toSubgraph, ⟨u i0, ?_⟩, ?_⟩
  · simp only [SimpleGraph.Subgraph.verts_iSup, Set.mem_iUnion]
    exact ⟨i0, (p i0).start_mem_verts_toSubgraph⟩
  · intro v hv
    simp only [SimpleGraph.Subgraph.verts_iSup, Set.mem_iUnion,
      SimpleGraph.Walk.mem_verts_toSubgraph] at hv
    obtain ⟨i1, hi1⟩ := hv
    have hv' : ∀ i, v ∈ (p i).support := fun i => (hs i1 i v).1 hi1
    rw [SimpleGraph.Subgraph.neighborSet_iSup, Set.ncard_iUnion_of_finite (fun i => Set.toFinite _),
      finsum_eq_sum_of_fintype]
    · rw [Finset.sum_congr rfl fun i _ => (hc i).ncard_neighborSet_toSubgraph_eq_two (hv' i)]
      simp [mul_comm]
    · intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro w h1 h2
      have h1' : s(v, w) ∈ (p i).edges := (p i).mem_edges_toSubgraph.1 h1
      have h2' : s(v, w) ∈ (p j).edges := (p j).mem_edges_toSubgraph.1 h2
      exact hd i j hij h1' h2'

theorem bddAbove_edges (k N : ℕ) : BddAbove
    {e | ∃ G : SimpleGraph (Fin N), ¬ HasEdgeDisjointCycles G k ∧ G.edgeSet.ncard = e} := by
  refine ((Set.finite_range fun G : SimpleGraph (Fin N) => G.edgeSet.ncard).subset ?_).bddAbove
  rintro e ⟨G, -, rfl⟩
  exact ⟨G, rfl⟩

/-- The bound for `k` cycles, for every constant below `γ_{2k}`. -/
theorem eventually_le_maxEdges {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : c < gammaConst (2 * k)) :
    ∀ᶠ N : ℕ in atTop, c * N * Real.log (Real.log N) ≤ (maxEdges k N : ℝ) := by
  filter_upwards [exists_bipartite_no_regular (by omega : 3 ≤ 2 * k) hc] with N hN
  obtain ⟨G, -, hG, hc⟩ := hN
  refine hc.trans (Nat.cast_le.2 (le_csSup (bddAbove_edges k N) ⟨G, ?_, rfl⟩))
  exact fun h => hG (hasRegularSubgraph_of_cycles (by omega) h)

/-- The bound for `k` cycles as a lower limit, in the extended reals (so that the statement does
not depend on the ratio being bounded). -/
theorem le_liminf_maxEdges {k : ℕ} (hk : 2 ≤ k) :
    ((gammaConst (2 * k) : ℝ) : EReal) ≤ liminf (fun N : ℕ =>
      (((maxEdges k N : ℝ) / (N * Real.log (Real.log N)) : ℝ) : EReal)) atTop := by
  refine EReal.ge_of_forall_gt_iff_ge.1 fun c hc => ?_
  have hc' : c < gammaConst (2 * k) := by exact_mod_cast hc
  refine le_liminf_of_le ?_ ?_
  · isBoundedDefault
  have hlog : ∀ᶠ N : ℕ in atTop, 0 < Real.log (Real.log N) :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop)).eventually_gt_atTop 0
  filter_upwards [eventually_le_maxEdges hk hc', hlog, eventually_gt_atTop 0] with N h1 h2 h3
  have h3' : (0 : ℝ) < N := by exact_mod_cast h3
  refine EReal.coe_le_coe_iff.2 ((le_div_iff₀ (by positivity)).2 ?_)
  linarith

/-- **Erdős Problem 585, explicit lower constant** (Theorem 1 of `proof.md`).
1. For `r ≥ 3`, `c < γ_r` and all large `N` there is a bipartite graph on `N` vertices with at
   least `c N ln ln N` edges and no `r`-regular subgraph.
2. `liminf f(N) / (N ln ln N) ≥ γ_4`, and `γ_4 > 3.2283`.
3. For `k ≥ 2` pairwise edge-disjoint cycles with a common vertex set the same bound holds with
   `γ_{2k}`.
4. `γ_{2k} = (2 + o(1)) k²`. -/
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
  ⟨fun _ hr _ hc => exists_bipartite_no_regular hr hc,
    ⟨le_liminf_maxEdges (k := 2) le_rfl, gammaConst_four_gt⟩,
    fun _ hk => le_liminf_maxEdges hk, tendsto_gammaConst_two_mul⟩

/-- The numerical form: `f(N) ≥ 3.2283 N ln ln N` for all large `N`. -/
theorem erdos_585_numeric :
    ∀ᶠ N : ℕ in atTop, 3.2283 * N * Real.log (Real.log N) ≤ (f N : ℝ) :=
  eventually_le_maxEdges (k := 2) le_rfl gammaConst_four_gt

end Erdos585
