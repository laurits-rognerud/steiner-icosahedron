#!/usr/bin/env bash
# Linux, Lean 4.35.0 via Elan, Python 3 and bubblewrap.
set -euo pipefail
cd "$(dirname "$0")/.."
ulimit -s 65536
sha256sum -c --quiet SHA256SUMS
python3 Review/check_geometry.py
mapfile -t deps < <(find . -name .lake -prune -o -name '*.lean' -type f -exec sed -n 's/^public import \(Mathlib\.[A-Za-z0-9_.]*\)$/\1/p' {} + | LC_ALL=C sort -u)
(( ${#deps[@]} > 0 ))
lake exe cache get "${deps[@]}"
lake build
lake build Challenge
python3 scripts/check.py
lake env leanchecker --verbose HistoricQuestion SteinerScopeAudit HistoricAnswer Solution
lake comparator --config comparator.json
