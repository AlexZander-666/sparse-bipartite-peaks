#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../lean"
export LEAN_NUM_THREADS=1
mkdir -p .lake/build/lib/lean
export LEAN_PATH="$(pwd)/.lake/build/lib/lean"
for d in .lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$(pwd)/$d/.lake/build/lib/lean"
done
modules=(Model Positive Normal Asym Bridge CF Edge Rank Input Moments Coordinates Center Projection Kernel Triangle MarkMoments Shared MarkBridge Combine Finite Join Shore Remainder OrthBase Orthog Variance Peaks)
for m in "${modules[@]}"; do
  echo "compiling $m"
  lean -j1 -DwarningAsError=true -o ".lake/build/lib/lean/$m.olean" "$m.lean"
done
lean -j1 -DwarningAsError=true ../tests/Audit.lean
for m in "${modules[@]}"; do
  leanchecker -v "$m"
done
