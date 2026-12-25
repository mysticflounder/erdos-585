# Erdős Problem #585: a result from the December 2026 sweep

Problem page: https://www.erdosproblems.com/585

## The problem (as stated on the problem page)

What is the maximum number of edges that a graph on $n$ vertices can have if it does not contain two edge-disjoint cycles with the same vertex set?

## Result

PROVEN. (1) If f(n) is the maximum number of edges of an n-vertex graph without two edge-disjoint cycles with the same vertex set, then liminf f(n)/(n ln ln n) >= 1/ln(1/u) = 3.2283..., where u in (0,1) is the root of 1+u+u^2+u^3 = 8/3. (2) For every eps > 0 there is c > 0 such that for all large n some n-vertex graph with at least c n ln ln n edges has |V(C1)| <= (1/3+eps)|V(C2)| for all edge-disjoint cycles C1, C2 with V(C1) contained in V(C2), and |V(C1) ∩ V(C2)| <= (3/8+eps)(|V(C1)|+|V(C2)|) for all edge-disjoint cycles C1, C2.

Outcome type: `partial_result`. Problem status after this sweep: `SOLVED`.
Tractability grade of what remains: `resolved`.

The full proof is in [`proof.md`](proof.md). Supporting programs and certificates, if any, are in this repository.

## How this was produced and checked

- The proof was written by an AI agent (claude-opus-5-6, Anthropic) during an automated sweep of the Erdős problems on 2026-12-24.
- It was then checked line by line by independent AI referee agents (same model family), whose reports are included:
- `referee/0585-proof1.json`: verdict **confirmed**, scope `special_case_or_variant`
- No human has refereed this proof. "PROVEN" above means that every AI referee confirmed it; it is not peer review.
- The referees searched for earlier work (local library, arXiv, the web, the problem page where reachable); their reports name no earlier source for this result. Those searches were not exhaustive. If you know of earlier work, please open an issue.

## Licence

See [`LICENSE`](LICENSE): CC BY 4.0 for text and data, MIT for code.
