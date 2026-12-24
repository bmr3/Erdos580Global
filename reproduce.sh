#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
mathlib="${MATHLIB_DIR:-$here/mathlib}"
expected=8f9d9cff6bd728b17a24e163c9402775d9e6a365
if [[ ! -d "$mathlib/.git" ]]; then
  git clone --depth 1 --branch v4.28.0 https://github.com/leanprover-community/mathlib4.git "$mathlib"
fi
mathlib="$(cd "$mathlib" && pwd)"
cd "$mathlib"
[[ "$(git rev-parse HEAD)" == "$expected" ]] || { echo "Unexpected Mathlib revision"; exit 1; }
lake env lean --version
if [[ "${SKIP_CACHE:-0}" != 1 ]]; then
  lake exe cache get Mathlib.Combinatorics.Hall.Finite Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Combinatorics.SimpleGraph.Copy Mathlib.Combinatorics.SimpleGraph.Bipartite Mathlib.Logic.Equiv.Fintype Mathlib.Data.Finset.Sum Mathlib.Algebra.Group.End Mathlib.Tactic
fi
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
mkdir -p "$here/logs"
if grep -nE '\b(sorry|admit|native_decide|axiom)\b' "$here"/*.lean; then
  echo "Unexpected proof escape or axiom declaration"; exit 1
fi
for mod in Global580LinearRepair Global580ArmHall Global580CutRepair Global580MixedHall Global580MixedGraph Global580Consequences; do
  echo "Checking $mod"
  lake env bash -c 'export LEAN_PATH="$1:${LEAN_PATH:-}"; lean --root="$2" -o "$1/$3.olean" "$2/$3.lean"' _ "$out" "$here" "$mod" 2>&1 | tee "$here/logs/$mod.log"
done
cat "$here"/logs/Global580*.log > "$here/logs/axioms.log"
for t in linear_repair subdivision_high_degree arm_hall two_thirds_repair mixed_hall mixed_deficit mixed_repair_criterion mixed_repair_order mixed_repair parent_orientation mixed_tree_high_degree_union mixed_tree_25_78 mixed_tree_odd_order restore_leaves mixed_tree_with_leaves residual_example_arithmetic; do
  grep -Fx "'Global580.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" "$here/logs/axioms.log"
done
if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler|error:' "$here/logs/axioms.log"; then
  echo "Unexpected axiom or error"; exit 1
fi
echo "PASS: 16 declarations audited; no nonstandard axioms, no proof escapes; all six modules checked from source."
