module

public import SteinerRadial.Rescale

public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

variable {H t b : ℝ}

theorem disk_inner_formula (ht : 0 < t) (hH : t ≤ H) (hb : 0 ≤ b) (h : b ≤ Y H t) :
    diskG H t b = 2*Real.pi*H^3/3 * (1 - t / Real.sqrt (t^2+b^2)) - Real.pi*t*b^2/3 := by
  have hp := reach_pos ht b
  have he : b^2 = reach t b ^ 2 - t^2 := by rw [reach_sq]; ring
  change diskG H t b = 2*Real.pi*H^3/3 * (1 - t / reach t b) - Real.pi*t*b^2/3
  rw [disk_rescale ht hb (reach_le ht hH hb h),SteinerSpread.capVol,he]
  field_simp
  ring

theorem disk_outer_formula (ht : 0 < t) (hH : t ≤ H) (h : Y H t ≤ b) :
    diskG H t b = SteinerSpread.capVol H t :=
  saturated ht hH (Metric.closedBall_subset_closedBall h)

/-- Closed form on page 8, with the two formulas checked at the join. -/
theorem disk_formula (ht : 0 < t) (hH : t ≤ H) (hb : 0 ≤ b) :
    diskG H t b = if b < Real.sqrt (H^2-t^2) then
      2*Real.pi*H^3/3 * (1 - t / Real.sqrt (t^2+b^2)) - Real.pi*t*b^2/3
    else Real.pi*(H-t)^2*(2*H+t)/3 := by
  split
  · next h => exact disk_inner_formula ht hH hb h.le
  · next h => exact disk_outer_formula ht hH (le_of_not_gt h)

end SteinerRadial

