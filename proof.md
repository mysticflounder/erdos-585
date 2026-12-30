# Erdős 585: explicit lower constants, and overlapping and nested cycles

This is the working note that the Lean code follows. The reference version, with the
bibliography and the discussion of other work, is [`paper/erdos-585.pdf`](paper/erdos-585.pdf).
Logarithms are natural.

The construction has the form of the one in Section 5 of Chakraborti, Janzer, Methuku and
Montgomery, *Regular subgraphs at every density* (arXiv:2411.11785), which they describe as a
modification of the construction of Pyber, Rödl and Szemerédi (J. Combin. Theory Ser. B 63
(1995), 41-54): a random bipartite graph with level sizes `n/D_i`, `ln D_i` in geometric
progression. Known from there (Proposition 1.6): for `3 <= r <= (1/2) log n` some `n`-vertex
graph with average degree at least `c r^2 log(log n / r)` has no `r`-regular subgraph, with
`c > 0` not specified; so the order `k^2` below is not new. Their Proposition 5.1 has average
degree at least `(1/400) r^2 log(log n / r)`, for `r` above a large constant.

Theorem 1, with the same constants `gamma_r`, is also stated in
https://github.com/palmentropyc/erdos-585 (27 December 2026); no priority is claimed for it
here. Theorem 2 was found in no other source (search of 29 December 2026). The 1995 paper was
not opened. The proof is self-contained.

Status: PROVEN (checked by AI agents; Theorem 1 also checked in Lean; no human review).

## Statements

For `r >= 3` let `u_r` be the unique `u` in `(0,1)` with

    1 + u + u^2 + ... + u^(r-1) = r(r-2)/(r-1).                         (0)

It exists and is unique: the left side increases from `1` to `r`, and
`1 < r(r-2)/(r-1) < r` for `r >= 3`. Put `gamma_r = 1/ln(1/u_r)`.
Numerically `u_3 = 0.36603`, `gamma_3 = 0.99497`; `u_4 = 0.73362`,
`gamma_4 = 3.22832`; `gamma_6 = 10.588`.

**Theorem 1.** Let `r >= 3`. For every `c < gamma_r` and all large `N` there is a
bipartite graph on `N` vertices with at least `c N ln ln N` edges and no
`r`-regular subgraph. So, if `f(N)` is the maximum number of edges of an `N`-vertex
graph without two edge-disjoint cycles with the same vertex set,

    liminf f(N)/(N ln ln N) >= gamma_4 > 3.228.

For `k` pairwise edge-disjoint cycles with a common vertex set the same bound
holds with `gamma_{2k}`, and `gamma_{2k} = (2+o(1)) k^2` as `k -> infinity`.

**Theorem 2.** For every `eps > 0` there is `c > 0` such that for all large `N`
there is a bipartite graph on `N` vertices with at least `c N ln ln N` edges in
which any two edge-disjoint cycles `C1`, `C2` satisfy

- (a) `|V(C1) ∩ V(C2)| <= (3/8 + eps)(|V(C1)| + |V(C2)|)`;
- (b) if `V(C1) ⊆ V(C2)`, then `|V(C1)| <= (1/3 + eps)|V(C2)|`.

Context for (b): some linear number of edges forces two edge-disjoint cycles with
`V(C1) ⊆ V(C2)` (Bollobás 1978, as cited in arXiv:2404.07190). By (b), if one also asks for
`|V(C1)| >= theta |V(C2)|` with a fixed `theta > 1/3`, a linear number of edges is
not enough.

## 1. Construction

Fix `C > 1` and `L >= 1`, and a large `lambda_1 >= 1` (chosen later). Put
`lambda_i = lambda_1 C^(i-1)`, `D_i = exp(lambda_i)`, and let `k` be the largest
index with `D_k <= sqrt(n)`. Let `A` have `n` vertices and let `B_1,...,B_k` be
disjoint sets, disjoint from `A`, with `|B_i| = ceil(n/D_i)`; so
`n/D_i <= |B_i| <= 2n/D_i`. For all `a in A` and all `i`, choose `beta_i(a) in B_i`
uniformly and independently, and join `a` to `beta_i(a)`. Call these the edges of
level `i`. Every `a` has exactly one edge in each level. This is the graph `G`.

- `G` has `kn` edges, and `k = (1+o(1)) ln ln n / ln C` as `n -> infinity`.
- `D_{i+1}/D_i = D_i^(C-1) >= 2` once `lambda_1 >= ln 2/(C-1)`. Hence
  `sum_i |B_i| <= 4n/D_1`, and `G` has at most `(1 + 4/D_1) n` vertices.

## 2. The random lemma

A *configuration* of size `s` with bound `r` is a set `S ⊆ A`, `|S| = s >= 1`, with a
nonempty set `E` of edges of `G` such that each edge of `E` has its end in `A` in `S`, each
vertex of `S` is in at most `r` edges of `E`, and each vertex of `B = B_1 ∪ ... ∪ B_k`
that is in an edge of `E` is in at least two. Let `m_i` be the number of edges
of `E` in level `i`, and `t_i` the number of vertices of `B_i` in edges of `E`. So

    2 t_i <= m_i <= s,     sum_i m_i <= r s.                             (1)

The bound `m_i <= s` holds because each `a` has one edge in level `i`. Put
`sigma = n/s >= 1`.

**Lemma 1.** For every `C > 1`, `r` and `eps > 0` there is `sigma_0 > 1`, not depending on
`lambda_1 >= 1`, such that with probability `1 - o(1)` as `n -> infinity` every
configuration with bound `r` and `sigma >= sigma_0` satisfies

    sum_{i : D_i <= sigma} (1 - lambda_i/ln sigma)(m_i - t_i) <= (1 + eps) s.   (2)

*Proof.* Fix `s` and let `I = {i : D_i <= sigma}`. Since `lambda_1 >= 1`,
`|I| <= 1 + ln ln sigma / ln C`. Only the edges of `E` in the levels of `I` matter; discard the
others. The remaining set is determined by `S`, by the set
`E' ⊆ S × I` of pairs `(a,i)` for which the level `i` edge at `a` is used, and by the sets
`T_i ⊆ B_i` of used vertices, and it requires `beta_i(a) in T_i` for `(a,i) in E'`. For given
`(S, E', (T_i))` this has probability `prod_i (t_i/|B_i|)^(m_i)`. We sum over all choices that
violate (2).

- There are at most `(e sigma)^s` sets `S`.
- There are at most `(|I|+1)^(rs)` sets `E'`, as each `a` is in at most `r` pairs.
- Given `E'`, there are at most `prod (m_i+1) <= e^(rs)` vectors `(t_i)`.
- Given `t_i >= 1`, the choice of `T_i` and the probability factor give at most
  `(e|B_i|/t_i)^(t_i) (t_i/|B_i|)^(m_i) = e^(t_i) (t_i/|B_i|)^(m_i - t_i)`. As
  `t_i <= s` and `|B_i| >= n/D_i`, we have
  `t_i/|B_i| <= D_i/sigma = sigma^(-(1 - lambda_i/ln sigma)) <= 1`. Also
  `sum t_i <= rs/2`. If `t_i = 0` then `m_i = 0` and the factor is `1`.

So the expected number of violating triples of size `s` is at most

    [ e^(1 + 3r/2) (|I|+1)^r sigma^(1 - (1+eps)) ]^s <= sigma^(-eps s/2) = (s/n)^(eps s/2)

if `sigma_0` is large in terms of `C, r, eps`. Sum over `1 <= s <= n/sigma_0`. The terms with
`s <= sqrt(n)` are at most `n^(-eps s/4)`, with sum `o(1)`. The other terms are at most
`sigma_0^(-eps sqrt(n)/2)` each, with sum `o(1)`. Markov's inequality finishes the proof. ∎

**Large levels.** For every configuration, `t_i <= |B_i| <= 2n/D_i = 2s sigma/D_i`. The `D_i`
at least double from level to level, so

    sum_{i : D_i >= L sigma} t_i <= 4s/L.                                (3)

If every vertex of `B` is in at most `r` edges of `E`, those levels contain at most
`4rs/L` edges of `E`.

**Order of the choices.** Given `C, r, eps, L`, take `sigma_0` from Lemma 1, increase it if
necessary so that `ln L <= eps ln sigma_0`, and then take `lambda_1` so large that
`D_1 >= L sigma_0` (and `lambda_1 >= 1`, `lambda_1 >= ln 2/(C-1)`). Then for a configuration
with `sigma < sigma_0` every level has `D_i >= L sigma`.

**Weights.** Let `x_i = min(1, lambda_i/ln sigma)`. When (2) holds, it says
`sum_i (1-x_i)(m_i-t_i) <= (1+eps)s`, now over all `i`, so

    sum_i x_i (m_i - t_i) >= sum_i (m_i - t_i) - (1+eps) s.               (4)

Let `j` be the largest index with `D_j < L sigma`, if there is one. If
`sigma >= sigma_0`, then for `0 <= q < j`

    x_{j-q} <= min(1, C^(-q) lambda_j/ln sigma) <= C^(-q)(1+eps),          (5)

since `lambda_j < ln sigma + ln L <= (1+eps) ln sigma`.

## 3. Proof of Theorem 1

Let `1 < C < infinity` with `u = 1/C < u_r`. Suppose an outcome of `G` that satisfies the
conclusion of Lemma 1 has an `r`-regular subgraph `H`. Let `S = V(H) ∩ A`, `s = |S|`, and
`T = V(H) ∩ B`. Counting edges from both sides gives `|T| = s`. With `E = E(H)` we have a
configuration in which `m_i = r t_i`, `sum m_i = rs`, `sum (m_i - t_i) = (r-1)s`, and
`m_i <= s`.

If `sigma < sigma_0`, all levels have `D_i >= L sigma`, so `rs = sum m_i <= 4rs/L`, false for
`L > 4`. So `sigma >= sigma_0` and (4) gives

    sum_i x_i (m_i - t_i) >= (r - 2 - eps) s.                            (6)

In (6) the levels with `D_i >= L sigma` contribute at most `4rs/L`. For the others
`m_i - t_i = (1-1/r) m_i`, and (5) bounds the weights by a decreasing sequence. As
`m_i <= s` and `sum m_i <= rs`, the sum is largest when the `r` largest weights are used
fully. So

    r - 2 - eps <= (1+eps)(1-1/r)(1 + u + ... + u^(r-1)) + 4r/L.

Since `u < u_r`, (0) gives `(1-1/r)(1+u+...+u^(r-1)) < r-2`. For `eps` small and `L` large,
depending on `C` and `r`, this is a contradiction. Hence, for these parameters, `G` has no
`r`-regular subgraph with probability `1-o(1)`.

*Edge count.* Let `eta = 4/D_1`, which can be made as small as we like by raising `lambda_1`.
Given `N`, take `n = floor(N/(1+eta))` and add isolated vertices to reach `N` vertices. The
number of edges is `kn = (1+o(1)) N ln ln N / ((1+eta) ln C)`. Letting `eta -> 0` and
`C -> 1/u_r` gives every constant below `gamma_r`.

*Cycles.* The union of `k` pairwise edge-disjoint cycles with the same vertex set is a
`2k`-regular subgraph.

*Growth.* Let `u_r = e^(-alpha)`. Then (0) reads
`sum_{i<r} (1 - e^(-alpha i)) = r/(r-1)`. From `1-e^(-y) <= y` we get
`alpha >= 2/(r-1)^2`. For the other direction use `1-e^(-y) >= y - y^2/2` with
`alpha' = 2(1+delta)/r^2`, `delta > 0` fixed: then
`sum_{i<r}(1-e^(-alpha' i)) >= alpha' r(r-1)/2 - alpha'^2 r^3/6 = 1+delta+O(1/r)`, which
exceeds `r/(r-1)` for large `r`, so `alpha < alpha'`. Therefore
`gamma_r = 1/alpha = (1/2+o(1)) r^2`, and `gamma_{2k} = (2+o(1))k^2`. ∎

## 4. Proof of Theorem 2

Take the construction with `r = 4` and a large `C`. Let `C1`, `C2` be edge-disjoint cycles in
an outcome `G` that satisfies the conclusion of Lemma 1. Put
`S = (V(C1) ∪ V(C2)) ∩ A`, `T = (V(C1) ∪ V(C2)) ∩ B`, `s = |S|`, `t = |T|`, and let `E` be the set
of edges of both cycles. Every vertex of `S ∪ T` is in 2 or 4 edges of `E`, so this is a
configuration with bound 4.

`G` is bipartite, so `V(C_h)` has the same number `s_h` of vertices in `A` and in `B`. Let
`a` and `b` be the numbers of common vertices in `A` and in `B`, and
`x = a + b = |V(C1) ∩ V(C2)|`. Then `s = s_1+s_2-a`, `t = s_1+s_2-b`, `|E| = 2s_1+2s_2`, and

    sum_i (m_i - t_i) = 2s_1 + 2s_2 - t = s_1 + s_2 + b = s + x.          (7)

If `sigma < sigma_0`, then (3) gives `2s <= |E| <= 16s/L`, false for `L > 8`. So
`sigma >= sigma_0`, and (4) and (7) give `sum_i x_i(m_i-t_i) >= x - eps s`. The levels with
`D_i >= L sigma` contribute at most `16s/L`. The levels `j-1, j-2, ...` contribute at most
`(1+eps)(C^-1 + C^-2 + ...) * 4s <= 8s/(C-1)` for `eps <= 1`. Level `j` contributes at most
`m_j - t_j`. (If there is no level with `D_i < L sigma`, read `m_j = t_j = 0`.) Hence

    x <= m_j - t_j + eps' s,     eps' = eps + 16/L + 8/(C-1).             (8)

**(a)** Each vertex of `B` is in at most 4 edges of `E`, so `t_j >= m_j/4`, and `m_j <= s`.
Thus `x <= (3/4+eps')s`. As `s <= s_1+s_2 = (|V(C1)|+|V(C2)|)/2`, (a) follows with
`eps'/2` in place of `eps`.

**(b)** Let `V(C1) ⊆ V(C2)`. Then `x = 2s_1` and `s = s_2`. Let `mu_h` be the number of
level-`j` edges of `C_h`. The cycles are edge-disjoint and each vertex of `A` has one edge in
level `j`, so `mu_1 <= s_1` and `mu_1+mu_2 = m_j <= s_2`. Each vertex of `B` is in at most two
edges of `C2`, so `t_j >= mu_2/2`. By (8)

    2s_1 <= mu_1 + mu_2/2 + eps' s_2 = (mu_1 + m_j)/2 + eps' s_2
         <= (s_1+s_2)/2 + eps' s_2.

So `s_1 <= (1/3 + 2 eps'/3) s_2`, and `|V(C_h)| = 2s_h`.

Choose `C` and `L` large and the parameter `eps` of Lemma 1 small, so that `eps'` is as small as needed,
then `sigma_0` and `lambda_1` as in Section 2. The edge count is as in
Section 3, with a constant that depends only on the parameters. ∎

## 5. Remarks (not part of the claim)

- The value of `f` is not determined here. Wang and Yu (hexagon:2612.05410v1, December 2026,
  unrefereed) claim `f(N) = O(N ln ln N)`. Conditional on their theorem, for each fixed
  `theta in (1/3, 1]` the maximum number of edges without edge-disjoint cycles
  `V(C1) ⊆ V(C2)`, `|V(C1)| >= theta|V(C2)|`, has order `N ln ln N`: the lower bound is
  Theorem 2(b), and the upper bound is the case `theta = 1`.
- Whether some fixed `theta > 0` allows a linear bound: J. Johnson
  (doi:10.5281/zenodo.25123338, 12 December 2026) claims that for all `D` and `delta > 0` there
  are graphs with at least `D N` edges in which every cycle `C` has at most `delta |V(C)|`
  chords, and J. Kim (arXiv:2612.43242, 27 December 2026) claims that for each fixed `c > 0`
  the maximum number of edges with no cycle `C` having `c |C|` or more chords is
  superlinear. Every edge of `C1` is a chord of `C2`, so both theorems, if correct, answer the
  question in the negative. Both preprints are unrefereed.
