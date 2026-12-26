module

public import SteinerScalar.Cut
public import SteinerScalar.WedgeSlice
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

open SteinerPilot

variable {q t m v y : ℝ}

theorem row_chord (hm : 0 ≤ m) (hv : 0 ≤ v) (hy : y ∈ Icc (-m) m) :
    cut (y^2-v^2) ≤ (m+v) * (cut (y-v)+cut (-y-v)) := by
  have he := mul_nonneg (add_nonneg hm hv) (add_nonneg (cut_nonneg (y-v)) (cut_nonneg (-y-v)))
  refine max_le ?_ he
  rcases le_total 0 y with h|h
  · have hf := mul_le_mul (show y-v ≤ cut (y-v) from le_max_left _ _) (show y+v ≤ m+v by linarith only [hy.2])
      (add_nonneg h hv) (cut_nonneg (y-v))
    linarith only [hf,mul_nonneg (add_nonneg hm hv) (cut_nonneg (-y-v))]
  · have hf := mul_le_mul (show -y-v ≤ cut (-y-v) from le_max_left _ _)
      (show -y+v ≤ m+v by linarith only [hy.1]) (by linarith only [h,hv]) (cut_nonneg _)
    linarith only [hf,mul_nonneg (add_nonneg hm hv) (cut_nonneg (y-v))]

theorem line_deriv (hq : 0 < q) (y : ℝ) :
    HasDerivAt (fun z : ℝ => z / Real.sqrt (q+z^2)) (q / Real.sqrt (q+y^2)^3) y := by
  have hp : 0 < q + y^2 := by positivity
  have hs := Real.sqrt_pos.mpr hp
  have hd := (((hasDerivAt_id' y).fun_pow 2).const_add q).sqrt hp.ne'
  convert (hasDerivAt_id' y).div hd hs.ne' using 1
  dsimp
  field_simp
  nlinarith only [Real.sq_sqrt hp.le]

def primitive (t q m v y : ℝ) :=
  t * (R^3 / q * (y / Real.sqrt (q+y^2)) - y +
    3/(2*R^2)*(m+v)/2 * (cut (y-v)^2 - cut (-y-v)^2))

def lineBound (t q m v y : ℝ) :=
  t * (R^3 / Real.sqrt (q+y^2)^3 - 1 +
    3/(2*R^2)*(m+v)*(cut (y-v) + cut (-y-v)))

theorem primitive_deriv (t m v : ℝ) (hq : 0 < q) (y : ℝ) :
    HasDerivAt (primitive t q m v) (lineBound t q m v y) y := by
  have h1 := (cut_deriv (y-v) 1 one_pos).comp y ((hasDerivAt_id' y).sub_const v)
  have h2 := (cut_deriv (-y-v) 1 one_pos).comp y ((hasDerivAt_id' y).neg.sub_const v)
  have h3 := ((line_deriv hq y).const_mul (R^3/q)).sub (hasDerivAt_id' y)
  have h4 := (h3.add ((h1.sub h2).const_mul (3/(2*R^2)*(m+v)/2))).const_mul t
  convert h4 using 1
  · rfl
  unfold lineBound
  norm_num
  rw [show R^3/q * (q / Real.sqrt (q+y^2)^3) = R^3 / Real.sqrt (q+y^2)^3 by
    rw [← mul_div_assoc,div_mul_cancel₀ _ hq.ne']]
  ring_nf
  simp

theorem row_bound {x : ℝ} (ht : 0 < t) (hm : 0 ≤ m) (hv : 0 ≤ v)
    (he : v^2 = R^2 - (t^2+x^2)) (hy : y ∈ Icc (-m) m) :
    3 * rowJ t x y ≤ lineBound t (t^2+x^2) m v y := by
  have hd : depth t (point (x,y)) = Real.sqrt ((t^2+x^2)+y^2) := by
    rw [depth,planar_sq,add_assoc]
    rfl
  have ha := ramp (depth_pos ht (point (x,y)))
  rw [depth_sq,planar_sq,hd] at ha
  change max (R^3 / Real.sqrt (t^2+x^2+y^2)^3 - 1) 0 ≤
    R^3 / Real.sqrt (t^2+x^2+y^2)^3 - 1 + 3/(2*R^2) * cut (t^2+(x^2+y^2)-R^2) at ha
  rw [show t^2+(x^2+y^2)-R^2 = y^2-v^2 by linarith only [he]] at ha
  have hp := mul_le_mul_of_nonneg_left (row_chord hm hv hy)
    (by positivity : 0 ≤ 3/(2*R^2))
  rw [rowJ,J,hd,lineBound]
  linarith only [mul_le_mul_of_nonneg_left ha ht.le,mul_le_mul_of_nonneg_left hp ht.le]

end SteinerScalar

