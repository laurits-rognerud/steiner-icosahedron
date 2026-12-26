module

public import SteinerSpread.Loss
public import SteinerSpread.Upper

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Classical
noncomputable section
namespace SteinerSpread

open Steiner SteinerSection

/-- The draft's original parameters and page 10 margin. -/
theorem draft_trial : Trial (11/1000) (1/50) := by
  constructor <;> norm_num

theorem draft_margin :
    V₀ * (1+2*(3/800)) * (1-1/50)^3 + 1/400 <
      lowerVol (11/1000) (1/50) := by
  unfold lowerVol H capVol
  norm_num
  linarith only [Real.pi_gt_d6,V_bounds.2]

/-- A tighter threshold indexed by the capped count of missing faces.
The three values are 0.00832, 0.00941 and 0.01050. -/
def cutoff (k : ℕ) : ℝ := (832 + 109 * (k:ℝ))/100000

def stepSize (k : ℕ) : ℝ := 11/5 * cutoff k

private theorem cases_three {k : ℕ} (hk : k ≤ 2) : k = 0 ∨ k = 1 ∨ k = 2 := by omega

theorem sharp_trial (k : ℕ) (hk : k ≤ 2) : Trial (cutoff k) (stepSize k) := by
  rcases cases_three hk with rfl|rfl|rfl <;>
    constructor <;> norm_num [stepSize,cutoff]

theorem sharp_margin (k : ℕ) (hk : k ≤ 2) :
    V₀ * (1 + (3/800) * (k:ℝ)) * (1-stepSize k)^3 + 1/50000 <
      lowerVol (cutoff k) (stepSize k) := by
  rcases cases_three hk with rfl|rfl|rfl <;>
    norm_num [lowerVol,H,capVol,stepSize,cutoff] <;>
    linarith only [Real.pi_gt_d6,V_bounds.2]

theorem cutoff_le (k : ℕ) (hk : k ≤ 2) : cutoff k ≤ 21/2000 := by
  have hh : (k:ℝ) ≤ 2 := by exact_mod_cast hk
  unfold cutoff
  linarith only [hh]

end SteinerSpread
