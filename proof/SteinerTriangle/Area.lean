module

public import SteinerTriangle.Rows

public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

variable {a c e l u : ℝ}

theorem width_sum (hac : a < c) (l u : ℝ) :
    (∫ x in a..c, ratio a c x * (u-l)) = (c-a)*(u-l)/2 := by
  let f (x : ℝ) := ((x-a)^2/2)/(c-a)*(u-l)
  have hd (x : ℝ) : HasDerivAt f (ratio a c x * (u-l)) x := by
    have h := (((((hasDerivAt_id' x).sub_const a).fun_pow 2).div_const 2).div_const
      (c-a)).mul_const (u-l)
    convert h using 1
    unfold ratio
    norm_num
  have hc : Continuous (fun x => ratio a c x * (u-l)) := by unfold ratio; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)]
  have hp := sub_pos.mpr hac
  unfold f
  rw [sub_self]
  field_simp
  ring

theorem plate_area (hac : a < c) (hlu : l < u) (e : ℝ) :
    volume.real (plate a c e l u) = (c-a)*(u-l)/2 := by
  let T := plate a c e l u
  have hk : IsCompact T := shape_compact _ _ _
  let f : ℝ × ℝ → ℝ := T.indicator 1
  have hi : Integrable f (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  have he : (fun x => ∫ y, f (x,y)) = (Icc a c).indicator (fun x => ratio a c x * (u-l)) := by
    funext x
    have hz : (fun y => f (x,y)) = (Prod.mk x ⁻¹' T).indicator 1 := rfl
    rw [hz]
    by_cases hx : x ∈ Icc a c
    · have hpos : 0 ≤ ratio a c x := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hac.le)
      have hv : line e u (ratio a c x) - line e l (ratio a c x) = ratio a c x*(u-l) := by
        unfold line; ring
      unfold T
      rw [row_in hac hlu hx,integral_indicator_one measurableSet_Icc,Real.volume_real_Icc,hv,
        max_eq_left (mul_nonneg hpos (sub_nonneg.mpr hlu.le)),indicator_of_mem hx]
    · unfold T
      rw [row_out hac hlu hx,indicator_of_notMem hx]
      simp
  change volume.real T = _
  rw [← integral_indicator_one hk.measurableSet,Measure.volume_eq_prod,integral_prod f hi,he,
    integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hac.le,width_sum hac]

theorem iso_area (hac : a < c) {w : ℝ} (hw : 0 < w) :
    volume.real (iso a c w) = (c-a)*w := by
  rw [iso,plate_area hac (show -w < w by linarith)]
  ring

end SteinerTriangle

