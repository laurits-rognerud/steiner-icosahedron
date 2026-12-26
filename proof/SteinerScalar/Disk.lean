module

public import SteinerScalar.Clip
public import SteinerScalar.DiskLow
public import SteinerScalar.DiskMid
public import SteinerScalar.DiskHigh

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

variable {x b : ℝ}

theorem disk_polynomial (hx : 0 ≤ x) (hu : x < 5/3) (hb : 0 ≤ b) (hv : b < 63/50) :
    0 < dGap x b (discount b) := by
  rcases le_total b (3/20) with hl|hl
  · rw [discount_low hl]
    exact positiveDiskLow hx hu hb (by linarith)
  rcases le_total b (1/4) with hr|hr
  · rw [discount_mid hl hr]
    exact positiveDiskMid hx hu hl (by linarith)
  rw [discount_high hr]
  exact positiveDiskHigh hx hu hr hv

/-- The entire disk budget, including the two joins and every
saturated radius. No upper bound on the input radius is necessary. -/
theorem disk_strict (hx : 0 ≤ x) (hu : x < 5/3) (hb : 0 ≤ b) :
    diskScore x b < 3/100 := by
  have h := dist_range hx hu (discount_mem b)
  obtain ⟨ht,hr⟩ := dist_legal hx hu (discount_mem b)
  let t := distFor x (discount b)
  let u := clip 1 t b
  obtain ⟨hl,he,hm,hy,hf,hg⟩ := clipped h.1 h.2 hb (le_refl (1:ℝ)) (by norm_num)
  have hc : 0 < dGap x u (discount b) := by
    rw [← hf]
    exact disk_polynomial hx hu hl (hm.trans (by norm_num))
  rw [one_mul b] at hg
  exact score_majorant hx (discount_mem b).1 ht hr.le (by norm_num : (0:ℝ) < 1) hl he hy
    (by norm_num : (1:ℝ)^2 ≤ 1)
    (by linarith only [Real.pi_gt_d6] : (1.0471:ℝ) ≤ Real.pi/3 * 1^2)
    disk_price diskZ_pos hg.le hc

end SteinerScalar

