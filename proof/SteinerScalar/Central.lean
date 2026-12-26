module

public import SteinerScalar.Cancel

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

def envelopeScore (x b t : ℝ) :=
  phi V₀ μ₀ ball (x^2/20) 0 t (price * (t*x*triangleZ*b))
    (cubic (b/t) - Real.sqrt 3*t*b^2 + cornerError t (Y R t) b)

theorem envelope_identity (x b t l : ℝ) (ht : 0 < t) (hR : t < R)
    (he : t = 1+l*(x-1)) :
    envelopeScore x b t =
      Real.sqrt 3 * formValue x b t l (bend x b t l) (adjust t b) := by
  rw [split_form _ _ _ _ _ _ ht he,mul_add,mul_add,corner_cancel _ _ _ _ ht hR he,
    bend_cancel _ _ _ _ ht he,mul_add]
  have hs : Real.sqrt 3 * (0.0119*(Real.sqrt 3)⁻¹*(x^2-1)^2) = 0.0119*(x^2-1)^2 := by
    field_simp
  have hp : price * (t*x*triangleZ*b) = (2*Real.sqrt 3*r^2)*t*b*x := by
    rw [← price_identity]
    ring
  rw [hs,envelopeScore,hp]
  unfold phi cubic tangentPrice basePart μ₀ V₀
  ring

theorem central_comparison {x b : ℝ} (hw : Window x b) :
    let t := distFor x 0
    let l := linX x
    centralScore x b ≤ Real.sqrt 3 * formValue x b t l (bend x b t l) (adjust t b) := by
  obtain ⟨_,hb,hy,hl,hu⟩ := in_window hw
  obtain ⟨ht,hR⟩ := dist_legal (by linarith only [hw.1] : 0 ≤ x)
    (by linarith only [hw.2.1]) (show (0:ℝ) ∈ Icc (0:ℝ) (3/50) by norm_num)
  have hY : b ≤ Y R (distFor x 0) :=
    (le_mul_of_one_le_left hb.le ratio_range.1).trans hy.le
  have h := triangle_major ht hR hb.le hY
  rw [major,angle_ratio ht] at h
  dsimp only
  rw [← envelope_identity _ _ _ _ ht hR (distance_change x)]
  unfold envelopeScore centralScore phi
  linarith only [h,angular_upper hl hu]

/-- The sole possible zero in the remaining region is the regular point. -/
theorem central_proved : Central := by
  intro x b hw
  let t := distFor x 0
  let l := linX x
  let K := bend x b t l
  let T := adjust t b
  have h : controlled x b t l K T := controlled_window hw
  have hf : formValue x b t l K T ≤ 0 := h.1
  have hu := central_comparison hw
  have hp : 0 < Real.sqrt 3 := by positivity
  have hs : Real.sqrt 3 * formValue x b t l K T ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hp.le hf
  refine ⟨hu.trans hs,fun hz => ?_⟩
  have he := le_antisymm hs (hz ▸ hu : 0 ≤ Real.sqrt 3 * formValue x b t l K T)
  obtain ⟨hx,hb⟩ := h.2 ((mul_eq_zero.mp he).resolve_left hp.ne')
  exact ⟨sub_eq_zero.mp hx,sub_eq_zero.mp hb⟩

/-- The scalar inequality with no geometric premise and no restriction
on b beyond nonnegativity. The x-range is the proved candidate range. -/
theorem scalar_inequality {x b : ℝ} (hx : 0 ≤ x) (hu : x < 5/3) (hb : 0 ≤ b) :
    diskScore x b < 3/100 ∧ triScore x b ≤ 0 ∧
    (triScore x b = 0 → x = 1 ∧ b = r) := by
  refine ⟨disk_strict hx hu hb,(triangle_scalar central_proved hx hu hb).1,fun he => ?_⟩
  by_cases hw : Window x b
  · apply (central_proved x b hw).2
    unfold triScore at he
    rw [(in_window hw).1] at he
    exact he
  exact ((triangle_outside hx hu hb hw).ne he).elim

theorem scalar_input : ScalarInput := scalar_of_central central_proved

end SteinerScalar

