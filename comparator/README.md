# comparator/: checking the headline theorems without trusting the project

This directory packages the result for
[leanprover/comparator](https://github.com/leanprover/comparator). The comparator
checks that the project proves exactly the statements in a short file that imports
Mathlib only.

There is one group, [`Headline/`](Headline/):

| File | Content |
|---|---|
| `Challenge.lean` | imports Mathlib only; writes out every definition and states the theorems with `sorry` proofs |
| `Solution.lean` | imports the project; repeats the definitions and statements and proves them |
| `config.json` | the comparator configuration |
| `axiom-audit.lean` | one `#print axioms` line per theorem |
| `formalization.yaml` | metadata |

| Name | Project theorem |
|---|---|
| `Headline.existsUnique_isRoot` | `Erdos585.existsUnique_isRoot` |
| `Headline.erdos_585` | `Erdos585.erdos_585` |
| `Headline.erdos_585_numeric` | `Erdos585.erdos_585_numeric` |

A reader has to check only `Challenge.lean`: that its definitions
(`HasRegularSubgraph`, `HasEdgeDisjointCycles`, `maxEdges`, `f`, `IsRoot`, `uRoot`,
`gammaConst`) and its three statements say what the README says. The first theorem shows
that `uRoot r` is the root it is meant to be. Theorem 2 of `proof.md` (nested cycles) is
not formalized and is not in the gate.

## Quick check

```bash
comparator/check-conformance.sh
```

builds both modules and prints the axioms of each theorem. It does not compare the
statements.

## Full check

The comparator exports both modules with `lean4export`, compares the statements and
all definitions they use, checks the axioms, and replays the proof in the `nanoda`
kernel and in Lean's own kernel. A successful run ends with `Your solution is okay!`.

The comparator has no tag for Lean v4.37, so we use commit
`865edc14486c3388e9225daa971da8e157488c3e` with its toolchain set to v4.37.0. Its
dependency `lean4export` then needs a one-line patch: the internal function
`Json.Parser.anyCore` takes another argument in Lean v4.37, so
`Json.Parser.anyCore.run line` in `Export/Parse.lean` is replaced by the public
`Json.parse line`. The first `lake build` below fetches `lean4export` and is expected
to fail at that line.

```bash
TOOLS="$(mktemp -d)"
git clone https://github.com/leanprover/comparator "$TOOLS/cmp"
( cd "$TOOLS/cmp"
  git checkout 865edc14486c3388e9225daa971da8e157488c3e
  echo 'leanprover/lean4:v4.37.0' > lean-toolchain
  lake build || true
  perl -pi -e 's/Json\.Parser\.anyCore\.run line/Json.parse line/' \
    .lake/packages/lean4export/Export/Parse.lean
  lake build && lake build lean4export )
git clone https://github.com/ammkrn/nanoda_lib "$TOOLS/nanoda"
( cd "$TOOLS/nanoda"
  git checkout 7aa17cf6d5aca6a298db935f5a317076db2d1e25
  cargo build --release )

# From the root of this repository:
lake build Headline
COMPARATOR_LANDRUN="$TOOLS/cmp/scripts/fake-landrun.sh" \
COMPARATOR_LEAN4EXPORT="$TOOLS/cmp/.lake/packages/lean4export/.lake/build/bin/lean4export" \
COMPARATOR_NANODA="$TOOLS/nanoda/target/release/nanoda_bin" \
  lake env "$TOOLS/cmp/.lake/build/bin/comparator" comparator/Headline/config.json
```

On 26 December 2026 this run succeeded locally (macOS, `fake-landrun.sh`, nanoda built
from the commit above).

`fake-landrun.sh` runs without a sandbox and is meant for systems without
[landrun](https://github.com/Zouuup/landrun), such as macOS. The workflow
[`comparator.yml`](../.github/workflows/comparator.yml) uses the real `landrun` on
Linux.
