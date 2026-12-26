#!/usr/bin/env bash
# Run from the extracted project root with Lean 4.35.0 via Elan.
set -euo pipefail
ulimit -s 65536
sha256sum -c SHA256SUMS
python3 Review/check_geometry.py
lake exe cache get
lake build Mathlib.Analysis.Convex.KreinMilman Mathlib.Geometry.Euclidean.Volume.Measure Mathlib.Analysis.Convex.Measure Mathlib.Data.Set.Card
out=.lake/build/lib/lean
mkdir -p "$out"
lake env lean -o "$out/HistoricQuestion.olean" HistoricQuestion.lean
lake build SteinerRigid
lake env lean -o "$out/SteinerScopeAudit.olean" SteinerScopeAudit.lean
lake env lean -o "$out/HistoricAnswer.olean" HistoricAnswer.lean
lake env leanchecker --verbose HistoricQuestion SteinerScopeAudit HistoricAnswer
lake env leanexport SteinerScopeAudit -- SteinerScope.original SteinerBoundary.sharp SteinerBoundary.minimum SteinerScope.well_defined > "$out/Scope.export"
LEAN_NUM_THREADS=1 lake env leanchecker --from-export "$out/Scope.export"
lake env nanoda_bin Review/nanoda.json < "$out/Scope.export"
