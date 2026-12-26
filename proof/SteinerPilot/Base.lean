module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace SteinerPilot

abbrev Pt := ℝ × ℝ

/-- In the normal/tangent coordinates of a distinguished line,
the remaining signed residuals are indexed by j. -/
def sectionSet {ι : Type*} (f : ι → ℝ → ℝ → ℝ → ℝ) (R t s : ℝ) : Set ℝ :=
  {z | z ∈ Icc (-R) R ∧ ∀ j, f j t s z ≤ 0}

def chord {ι : Type*} (f : ι → ℝ → ℝ → ℝ → ℝ) (R t s : ℝ) : ℝ :=
  volume.real (sectionSet f R t s)

end SteinerPilot
