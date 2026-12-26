import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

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
