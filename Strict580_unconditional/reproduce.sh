#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
: "${MATHLIB_DIR:?Set MATHLIB_DIR to a Mathlib checkout with its Lean cache}"
mathlib=$(cd "$MATHLIB_DIR" && pwd)
expected=8f9d9cff6bd728b17a24e163c9402775d9e6a365
test "$(git -C "$mathlib" rev-parse HEAD)" = "$expected"
lean --version | grep -F 'version 4.28.0'
export LEAN_PATH="$root:$(cd "$mathlib" && lake env printenv LEAN_PATH)"
cd "$root"
mkdir -p logs
find Erdos548 Erdos580 -name '*.olean' -delete
lean -o Erdos548/Resolutions/Erdos548_192usd_21h.olean Erdos548/Resolutions/Erdos548_192usd_21h.lean > logs/Erdos548.log 2>&1 &
pid=$!
for mod in Basic Normalization OddOrder LeafExtension CoreExtension EdgeCounts; do
  echo "Building $mod"
  lean -o "Erdos580/$mod.olean" "Erdos580/$mod.lean" > "logs/$mod.log" 2>&1 || { cat "logs/$mod.log"; exit 1; }
done
wait "$pid" || { cat logs/Erdos548.log; exit 1; }
for mod in Extremal548 DensityStability HighCorePeeling StrictTwoThirds StrictCore BlockAssembly BlockAllocator TreePlan LeafSensitive DanielComparison FiniteSampling FiniteMGF SamplingMGF SamplingTail SamplingMean GraphSampling ReserveExistence ResidualPaths ReserveConnectivity ConnectorPaths StrictUnconditional; do
  echo "Building $mod"
  lean -o "Erdos580/$mod.olean" "Erdos580/$mod.lean" > "logs/$mod.log" 2>&1 || { cat "logs/$mod.log"; exit 1; }
done
lean Audit.lean > logs/Audit.log 2>&1 || { cat logs/Audit.log; exit 1; }
cat logs/Audit.log
if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' logs/Audit.log; then
  echo 'Unexpected proof dependency' >&2; exit 1
fi
if grep -F 'depends on axioms:' logs/Audit.log | grep -vF '[propext, Classical.choice, Quot.sound]'; then
  echo 'Unexpected axiom set' >&2; exit 1
fi
grep -F "'Erdos580.median_tree_all_orders_strict_literal' depends on axioms: [propext, Classical.choice, Quot.sound]" logs/Audit.log >/dev/null
echo 'PASS: the printed declarations were checked with ordinary Lean kernel proofs.'
