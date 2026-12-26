module

public import SteinerRadial.Weight

public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

variable {t H : ℝ}

/-- The integral of the planar area scale along one ray. -/
theorem scale_integral (ht : 0 < t) (u : ℝ) :
    (∫ s in t..u, (s/t)^2) = (u^3 - t^3)/(3*t^2) := by
  let G (s : ℝ) := s^3 / (3*t^2)
  have hd (s : ℝ) : HasDerivAt G ((s/t)^2) s := by
    have h := ((hasDerivAt_id' s).fun_pow 3).div_const (3*t^2)
    convert h using 1
    norm_num
    field_simp
  have hc : Continuous (fun s : ℝ => (s/t)^2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable _ _)]
  unfold G
  exact (sub_div _ _ _).symm

/-- With positive distances, integrating over the closed interval handles
empty rays and singletons without taking a signed integral backwards. -/
theorem radial_integral (hH : 0 ≤ H) (ht : 0 < t) (y : F) :
    (∫ s in Icc t (H*t/depth t y), (s/t)^2) = J H t y := by
  have hp := depth_pos ht y
  rcases le_or_gt (depth t y) H with hy|hy
  · have hle : t ≤ H*t/depth t y :=
      (le_div_iff₀ hp).mpr (by rw [mul_comm t]; exact mul_le_mul_of_nonneg_right hy ht.le)
    have hq : 0 ≤ H^3 / depth t y^3 - 1 := sub_nonneg.mpr
      ((one_le_div (pow_pos hp 3)).mpr (pow_le_pow_left₀ hp.le hy 3))
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hle,scale_integral ht,
      J,max_eq_left hq]
    field_simp
  · have hlt : H*t/depth t y < t :=
      (div_lt_iff₀ hp).mpr (by rw [mul_comm t]; exact mul_lt_mul_of_pos_right hy ht)
    rw [Icc_eq_empty_of_lt hlt,setIntegral_empty,J_zero hH ht hy.le]

end SteinerRadial

