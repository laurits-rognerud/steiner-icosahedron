module

public import SteinerScalar.Wedge

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

open SteinerPilot
variable {b t : ℝ}

theorem point_cont : Continuous point := by
  unfold point
  fun_prop

theorem wedge_point (x y : ℝ) :
    point (x,y) ∈ wedge b ↔ x ∈ Icc 0 b ∧ y ∈ Icc (-(Real.sqrt 3*x)) (Real.sqrt 3*x) := by
  change x ≤ b ∧ |y| ≤ Real.sqrt 3*x ↔ _
  rw [mem_Icc,mem_Icc,← abs_le]
  constructor
  · intro h
    exact ⟨⟨nonneg_of_mul_nonneg_right ((abs_nonneg y).trans h.2) (by positivity),h.1⟩,h.2⟩
  · exact fun h => ⟨h.1.2,h.2⟩

def rowJ (t x y : ℝ) := J R t (point (x,y))

def strip (t x : ℝ) := ∫ y in (-(Real.sqrt 3*x))..(Real.sqrt 3*x), rowJ t x y

theorem wedge_integral (ht : 0 < t) (hb : 0 ≤ b) :
    flux R t (wedge b) = (∫ x in (0:ℝ)..b, strip t x) ∧
      IntegrableOn (strip t) (Icc 0 b) := by
  let W := wedge b
  let f := (W.indicator (J R t)) ∘ point
  have hm : MeasurableSet W := wedge_measurable _
  have hi : Integrable f (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact point_preserving.integrable_comp_of_integrable ((integrable_J R_pos.le ht).indicator hm)
  have he : (fun x => ∫ y, f (x,y)) = (Icc 0 b).indicator (strip t) := by
    funext x
    by_cases hx : x ∈ Icc 0 b
    · have hh : (fun y => f (x,y)) =
          (Icc (-(Real.sqrt 3*x)) (Real.sqrt 3*x)).indicator (rowJ t x) := by
        funext y
        simp only [f,Function.comp_apply,W,indicator_apply,wedge_point,hx,true_and,rowJ]
      have hp := mul_nonneg (Real.sqrt_nonneg 3) hx.1
      rw [hh,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
        indicator_of_mem hx,strip,intervalIntegral.integral_of_le (by linarith only [hp])]
    · have hh : (fun y => f (x,y)) = 0 := by
        funext y
        exact indicator_of_notMem (fun h => hx ((wedge_point x y).mp h).1) _
      rw [hh,indicator_of_notMem hx]
      simp
  constructor
  · have hem := point_cont.measurableEmbedding (show Function.Injective point from
      fun x y e => by simpa only [coords_point] using congrArg coords e)
    rw [flux,← integral_indicator hm,← point_preserving.integral_comp hem,
      Measure.volume_eq_prod]
    change (∫ p, f p ∂volume.prod volume) = _
    rw [integral_prod f hi,he,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hb]
  · rw [← integrable_indicator_iff measurableSet_Icc,← he]
    exact hi.integral_prod_left

end SteinerScalar

