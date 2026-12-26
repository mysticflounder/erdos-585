#!/usr/bin/env bash
# Offline pre-flight for the comparator gate. It does not replace a real
# leanprover/comparator run (see comparator/README.md), which also checks that
# Challenge.lean and Solution.lean state the same theorems.
#
# For each group comparator/<Group>/:
#   1. Build the group library (the Challenge and Solution modules).
#   2. Run axiom-audit.lean: the axioms of every headline theorem must be a
#      subset of {propext, Classical.choice, Quot.sound}.
#
# Usage:
#   comparator/check-conformance.sh             # all groups
#   comparator/check-conformance.sh Headline    # only this group
set -euo pipefail

ALL_GROUPS=(Headline)

cd "$(dirname "${BASH_SOURCE[0]}")/.."
if [[ "$#" -gt 0 ]]; then SELECTED=("$@"); else SELECTED=("${ALL_GROUPS[@]}"); fi

for g in "${SELECTED[@]}"; do
  AUDIT="comparator/$g/axiom-audit.lean"
  if [[ ! -f "$AUDIT" ]]; then
    echo "unknown group: $g (there is no file $AUDIT)" >&2
    exit 2
  fi
  NAMES="$(grep -c '^#print axioms' "$AUDIT" || true)"

  echo "== $g: building Challenge / Solution =="
  lake build "$g"

  echo "== $g: axiom audit ($NAMES theorems) =="
  OUT="$(lake env lean "$AUDIT" 2>&1)" || { echo "$OUT" >&2; echo "FAIL[$g]: $AUDIT did not run" >&2; exit 1; }
  echo "$OUT"

  # One report per theorem, and no axiom outside the permitted set.
  GOT="$(grep -c 'axioms' <<<"$OUT" || true)"
  EXTRA="$(tr '\n' ' ' <<<"$OUT" | grep -o '\[[^]]*\]' | tr -d '[] ' | tr ',' '\n' \
    | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)"
  if [[ "$NAMES" -eq 0 || "$GOT" -ne "$NAMES" || -n "$EXTRA" ]]; then
    echo "FAIL[$g]: $GOT reports for $NAMES theorems; axioms outside the permitted set: ${EXTRA:-none}" >&2
    exit 1
  fi
  echo "OK[$g]: $NAMES theorems build and use only permitted axioms."
done
