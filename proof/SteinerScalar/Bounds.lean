module

public import SteinerScalar.Choice
public import SteinerScalar.Polynomial

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

/-- Equal-area disk radius divided by triangle inradius. -/
def ratio : ℝ := triangleZ / diskZ

theorem ratio_pos : 0 < ratio := div_pos triangleZ_pos diskZ_pos

theorem ratio_area : Real.pi * ratio^2 = 3*Real.sqrt 3 := by
  unfold ratio triangleZ diskZ
  rw [div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp

theorem sqrt_three : 1.73205 < Real.sqrt 3 ∧ Real.sqrt 3 < 1.732051 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h0 := Real.sqrt_nonneg (3:ℝ)
  constructor <;> nlinarith

theorem ratio_sq : ratio^2 ≤ 1.654 := by
  have he := mul_le_mul_of_nonneg_right Real.pi_gt_d6.le (sq_nonneg ratio)
  linarith only [he,ratio_area,sqrt_three.2]

theorem ratio_range : 1 ≤ ratio ∧ ratio < 1.2861 := by
  have he := mul_le_mul_of_nonneg_right Real.pi_lt_d6.le (sq_nonneg ratio)
  have hl : 1 < ratio^2 := by linarith only [he,ratio_area,sqrt_three.1]
  constructor
  · nlinarith only [hl,ratio_pos]
  · nlinarith only [ratio_sq]

theorem V_lower : 5.054 < V₀ := by
  have hr : 0.381966 ≤ r := by linarith only [r_bounds.1]
  unfold V₀
  calc
    _ < 20*(1.73205:ℝ)*0.381966^2 := by norm_num
    _ ≤ _ := by gcongr; exact sqrt_three.1.le

theorem mu_lower : 3.8608 < μ₀ := by
  unfold μ₀
  have hr : 0.381966 ≤ r := by linarith only [r_bounds.1]
  calc
    _ < 2*(0.381966:ℝ)*5.054 := by norm_num
    _ ≤ _ := by gcongr; exact V_lower.le

theorem triangle_price : 0.50536 ≤ price * triangleZ := by
  have he : 20*r*(price*triangleZ) = μ₀ := by rw [← price_M,M_triangle]; ring
  apply le_of_mul_le_mul_left _ (by linarith only [r_bounds.1] : 0 < 20*r)
  linarith only [he,mu_lower,r_bounds.2]

theorem disk_price : 0.3929 ≤ price * diskZ := by
  have he : price * diskZ * ratio = price * triangleZ := by
    have hp := diskZ_pos
    unfold ratio
    field_simp
  apply le_of_mul_le_mul_right _ ratio_pos
  linarith only [he,ratio_range.2,triangle_price]

theorem half_ball : 2*Real.pi*R^3/3 ≤ 4.174 := by
  have hu : R ≤ 1.25841 := by
    have hr : r^2 ≤ 0.381966015^2 :=
      (sq_le_sq₀ (by linarith only [r_bounds.1]) (by norm_num)).mpr r_bounds.2.le
    have he : R^2 = 1+4*r^2 := Real.sq_sqrt (by positivity)
    nlinarith only [hr,he]
  have hp := R_pos
  calc
    _ ≤ 2*(3.1416:ℝ)*1.25841^3/3 := by gcongr; exact Real.pi_lt_d4.le
    _ ≤ _ := by norm_num

end SteinerScalar

