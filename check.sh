#!/usr/bin/env bash
# Run inside the pinned Mathlib environment. See README.md.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
lean --version | grep -F 'version 4.8.0,'
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
files=(WBasic WDouble WSingle WPolar WFrame WDPair WSPair WCases WMinimum)
for unit in "${files[@]}"; do
  cp "$here/$unit.lean" "$tmp/"
done
cd "$tmp"
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
for unit in "${files[@]}"; do
  echo "Checking $unit"
  if grep -nE '(^|[^[:alnum:]_])(sorry|admit|sorryAx|axiom|unsafe|native_decide)([^[:alnum:]_]|$)' "$unit.lean"; then
    echo "Review required" >&2
    exit 1
  fi
  lean -j 3 -o "$unit.olean" "$unit.lean" 2>&1 | tee "$unit.log"
done
for thm in seven_le; do
  grep -Fqx "'WMin.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" WMinimum.log
done
echo "PASS. Lower bound checked."

