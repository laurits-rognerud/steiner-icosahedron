module

public import SteinerTriangle.Rows

public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

/-- Among intervals of the same length, the centered one has the largest
intersection with any centered interval. -/
theorem center_interval (l u w v : ℝ) (h : u-l = 2*w) :
    volume (Icc l u ∩ Icc (-v) v) ≤ volume (Icc (-w) w ∩ Icc (-v) v) := by
  rw [Icc_inter_Icc,Icc_inter_Icc,Real.volume_Icc,Real.volume_Icc]
  apply ENNReal.ofReal_le_ofReal
  rcases le_total w v with h'|h'
  · rw [sup_eq_left.mpr (neg_le_neg h'),inf_eq_left.mpr h']
    linarith only [h,inf_le_left (a := u) (b := v),le_sup_left (a := l) (b := -v)]
  · rw [sup_eq_right.mpr (neg_le_neg h'),inf_eq_right.mpr h']
    linarith only [inf_le_right (a := u) (b := v),le_sup_right (a := l) (b := -v)]

theorem ball2_slice {x r : ℝ} (h : 0 ≤ r^2 - x^2) :
    Prod.mk x ⁻¹' ball2 r = Icc (-Real.sqrt (r^2-x^2)) (Real.sqrt (r^2-x^2)) := by
  ext y
  change x^2+y^2 ≤ r^2 ↔ _
  rw [mem_Icc,← abs_le,← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _),sq_abs,
    Real.sq_sqrt h]
  constructor <;> intro <;> linarith

theorem centered_row {a c e l u w : ℝ} (hac : a < c) (hw : 0 < w) (he : u-l = 2*w)
    (x r : ℝ) :
    volume (Prod.mk x ⁻¹' (plate a c e l u ∩ ball2 r)) ≤
      volume (Prod.mk x ⁻¹' (iso a c w ∩ ball2 r)) := by
  have hlu : l < u := by linarith
  have hl : -w < w := by linarith
  rw [iso,preimage_inter,preimage_inter]
  by_cases hx : x ∈ Icc a c
  · by_cases hr : 0 ≤ r^2 - x^2
    · rw [row_in hac hlu hx,row_in hac hl hx,ball2_slice hr]
      have h₁ (t : ℝ) : line 0 (-w) t = -(t*w) := by unfold line; ring
      have h₂ (t : ℝ) : line 0 w t = t*w := by unfold line; ring
      rw [h₁,h₂]
      apply center_interval
      unfold line
      linear_combination ratio a c x * he
    · have hem : Prod.mk x ⁻¹' ball2 r = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y hy
        change x^2 + y^2 ≤ r^2 at hy
        linarith [sq_nonneg y]
      rw [hem,inter_empty,inter_empty]
  · rw [row_out hac hlu hx,row_out hac hl hx,empty_inter]

theorem centered_cut {a c e l u w : ℝ} (hac : a < c) (hw : 0 < w) (he : u-l = 2*w)
    (r : ℝ) :
    volume (plate a c e l u ∩ ball2 r) ≤ volume (iso a c w ∩ ball2 r) := by
  have hm : MeasurableSet (plate a c e l u ∩ ball2 r) :=
    ((shape_compact _ _ _).inter_right (ball2_closed r)).measurableSet
  have hm' : MeasurableSet (iso a c w ∩ ball2 r) :=
    ((shape_compact _ _ _).inter_right (ball2_closed r)).measurableSet
  rw [Measure.volume_eq_prod,Measure.prod_apply hm,Measure.prod_apply hm']
  exact lintegral_mono fun x => centered_row hac hw he x r

end SteinerTriangle

