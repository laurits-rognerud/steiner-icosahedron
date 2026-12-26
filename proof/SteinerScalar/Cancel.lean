module

public import SteinerScalar.Certified
public import SteinerScalar.Cubic

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

/-- The quadratic expression in the signed coordinate displacements. -/
def formValue (x b t l K T : ℝ) :=
  quad (aa x t l K T) (ab x b t l K T) (bb b t K T) (x-1) (b-r)

def basePart (x b t : ℝ) :=
  (2*r+2*r^2)*(b/t-r) - (t*b^2-r^2) - 2*r^2*(t*b*x-r) +
    (3*r^2+4*r^3)*x^2*(t-1) + r^3*(x^2-1)

theorem distance_change (x : ℝ) : distFor x 0 = 1+linX x*(x-1) := by
  unfold distFor linX
  ring

/- Exact cancellation before applying any rational enclosures. -/
set_option maxHeartbeats 800000 in
theorem base_cancel (x b t l : ℝ) (ht : 0 < t) (he : t = 1+l*(x-1)) :
    basePart x b t =
      ((2*r+2*r^2)*r*l^2*t⁻¹-2*r^3*l+(3*r^2+4*r^3)*(x+1)*l+r^3)*(x-1)^2 +
      (-(2*r+2*r^2)*l*t⁻¹-2*r*l-2*r^2*(1+l*x))*(x-1)*(b-r) - t*(b-r)^2 := by
  have hi : 1 - l*(x-1)*t⁻¹ = t⁻¹ := by
    have h := mul_inv_cancel₀ ht.ne'
    linarith only [h,congrArg (fun z : ℝ => z*t⁻¹) he]
  have hu : b/t-r = ((b-r)-r*l*(x-1))*(1-l*(x-1)*t⁻¹) := by
    rw [hi,div_eq_mul_inv]
    have h := mul_inv_cancel₀ ht.ne'
    rw [he] at h ⊢
    linear_combination r*h
  rw [basePart,hu,he]
  ring

set_option maxHeartbeats 800000 in
theorem split_form (x b t l K T : ℝ) (ht : 0 < t) (he : t = 1+l*(x-1)) :
    formValue x b t l K T = basePart x b t +
      0.0119*(Real.sqrt 3)⁻¹*(x^2-1)^2 +
      K*((b-r)-r*l*(x-1))^2 +
      T*((t+1)*l*(x-1)+4*(b+r)*(b-r))^2 := by
  rw [base_cancel x b t l ht he]
  unfold formValue quad aa ab bb
  ring

theorem bend_cancel (x b t l : ℝ) (ht : 0 < t) (he : t = 1+l*(x-1)) :
    Real.sqrt 3 * (bend x b t l * ((b-r)-r*l*(x-1))^2) =
      1.05*(b/t-r)^2 - 2*(b/t-r)^3 := by
  have h1 : (b-r)-r*l*(x-1) = b-r*t := by rw [he]; ring
  have hs : 0 < Real.sqrt 3 := by positivity
  unfold bend
  rw [h1]
  field_simp

theorem corner_cancel (x b t l : ℝ) (ht : 0 < t) (hR : t < R) (he : t = 1+l*(x-1)) :
    Real.sqrt 3 * (adjust t b * ((t+1)*l*(x-1)+4*(b+r)*(b-r))^2) =
      cornerError t (Y R t) b := by
  have hr : R^2 = 1+4*r^2 := Real.sq_sqrt (by positivity)
  have hd : (t+1)*l*(x-1)+4*(b+r)*(b-r) = t^2+4*b^2-R^2 := by
    rw [he]
    linarith only [hr]
  have hv : 0 < R^2-t^2 := sub_pos.mpr ((sq_lt_sq₀ ht.le R_pos.le).mpr hR)
  have hY : Y R t ^2 = R^2-t^2 := Real.sq_sqrt hv.le
  rw [hd,adjust,cornerError,hY,show 4*b^2-(R^2-t^2) = t^2+4*b^2-R^2 by ring]
  rcases le_total (t^2+4*b^2-R^2) 0 with h|h
  · rw [cut,max_eq_right h]; ring
  · rw [cut,max_eq_left h]
    have h3 := R_pos
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    field_simp
    rw [hs]
    ring

end SteinerScalar

