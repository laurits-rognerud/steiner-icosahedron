module

public import SteinerScalar.Algebra

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

variable {x b f t u q k p w z a g : ℝ}

/-- Compare the exact disk expression with a rational majorant. -/
theorem disk_majorant (ht : 0 < t) (hR : t ≤ R) (ha : 0 < a) (hu : 0 ≤ u)
    (hy : a*u ≤ Y R t) (hq : a^2 ≤ q) (hk : k ≤ Real.pi/3 * a^2) :
    diskG R t (a*u) ≤ 4.174 * (1-t/Real.sqrt (t^2+q*u^2)) - k*t*u^2 := by
  have hs : t ≤ Real.sqrt (t^2+(a*u)^2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have he : Real.sqrt (t^2+(a*u)^2) ≤ Real.sqrt (t^2+q*u^2) := by
    rw [mul_pow]
    exact Real.sqrt_le_sqrt (add_le_add_right (mul_le_mul_of_nonneg_right hq (sq_nonneg _)) _)
  rw [disk_inner_formula ht hR (mul_nonneg ha.le hu) hy]
  apply sub_le_sub
  · refine mul_le_mul half_ball ?_ (sub_nonneg.mpr ((div_le_one (ht.trans_le hs)).mpr hs))
      (by norm_num)
    exact sub_le_sub_left (div_le_div_of_nonneg_left ht.le (ht.trans_le hs) he) _
  · linarith only [mul_le_mul_of_nonneg_right hk (mul_nonneg ht.le (sq_nonneg u))]

/-- The price still uses the original radius b when a comparison disk
has been reduced to its saturation radius a*u. -/
theorem score_majorant (hx : 0 ≤ x) (hf : 0 ≤ f) (ht : 0 < distFor x f)
    (hR : distFor x f ≤ R) (ha : 0 < a) (hu : 0 ≤ u) (hb : u ≤ b)
    (hy : a*u ≤ Y R (distFor x f)) (hq : a^2 ≤ q) (hk : k ≤ Real.pi/3 * a^2)
    (hp : p ≤ price*z) (hz : 0 < z) (hg : g ≤ diskG R (distFor x f) (a*u))
    (hc : 0 < gap q k p w x u f) :
    phi V₀ μ₀ ball (x^2/20) f (distFor x f)
      (price * (distFor x f * x * z * b)) g < w := by
  have hu' := hg.trans (disk_majorant ht hR ha hu hy hq hk)
  have hd := radical_step ht ((sq_nonneg _).trans hq) hc
  have hp' := mul_le_mul_of_nonneg_right hp (mul_nonneg (mul_nonneg ht.le hu) hx)
  have he := mul_le_mul_of_nonneg_left hb
    (mul_nonneg (mul_nonneg (mul_nonneg price_pos.le ht.le) hx) hz.le)
  apply lt_of_le_of_lt (correction_upper x hf _ _)
  linarith only [hu',hd,hp',he]

def diskScore (x b : ℝ) :=
  let f := discount b
  let t := distFor x f
  phi V₀ μ₀ ball (x^2/20) f t (price * (t*x*diskZ*b)) (diskG R t b)

def triScore (x b : ℝ) :=
  let f := discount b
  let t := distFor x f
  phi V₀ μ₀ ball (x^2/20) f t (price * (t*x*triangleZ*b)) (triangleG R t b)

theorem triangle_to_disk (ht : 0 < t) (hb : 0 ≤ b) :
    triangleG R t b ≤ diskG R t (ratio*b) := by
  have hc := triangle_compact hb
  apply disk_max R_pos.le ht (mul_nonneg ratio_pos.le hb) hc.measurableSet hc.measure_lt_top.ne
  rw [triangle_area hb,mul_pow,← mul_assoc,ratio_area]

end SteinerScalar

