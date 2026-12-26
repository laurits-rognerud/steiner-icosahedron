module

public import SteinerScalar.Clip
public import SteinerScalar.TriLow
public import SteinerScalar.TriMid
public import SteinerScalar.TriHigh

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

variable {x b : ℝ}

def roof (x : ℝ) : ℝ := if x < 47/50 then 53/100 else if x < 26/25 then 57/100 else 3/5

def Window (x b : ℝ) : Prop := 4/5 ≤ x ∧ x < 67/50 ∧ 27/100 ≤ b ∧ b < roof x

theorem roof_bounds (x : ℝ) : 53/100 ≤ roof x ∧ roof x ≤ 3/5 := by
  unfold roof
  split_ifs <;> norm_num

theorem roof_clear (hl : 4/5 ≤ x) (hr : x < 67/50) :
    roof x ≤ Y R (distFor x 0) / ratio := by
  have ht : 0 < distFor x 0 := (dist_legal (by linarith only [hl] : 0 ≤ x)
    (by linarith only [hr]) (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) (3/50))).1
  have bound (v : ℝ) (hv : 0 ≤ v) (h : v ≤ x) :
      (distFor x 0)^2 ≤ (57/50-7/50*v^2)^2 := by
    apply pow_le_pow_left₀ ht.le
    unfold distFor
    linarith only [pow_le_pow_left₀ hv h 2]
  apply top_clearance
  unfold roof
  split
  · linarith only [bound (4/5) (by norm_num) hl]
  · next h =>
    split
    · linarith only [bound (47/50) (by norm_num) (le_of_not_gt h)]
    · next h' => linarith only [bound (26/25) (by norm_num) (le_of_not_gt h')]

theorem window_of_clip (h : Window x (clip ratio (distFor x (discount b)) b)) :
    Window x b := by
  have hb := h.2.2.1.trans (min_le_right _ _)
  have he := discount_high (show 1/4 ≤ b by linarith only [hb])
  rw [he] at h
  refine ⟨h.1,h.2.1,hb,?_⟩
  rcases min_lt_iff.mp h.2.2.2 with ht|ht
  · exact ((roof_clear h.1 h.2.1).not_gt ht).elim
  · exact ht

theorem triangle_polynomial (hx : 0 ≤ x) (hu : x < 5/3) (hb : 0 ≤ b) (hv : b < 11/10)
    (hw : ¬ Window x b) : 0 < tGap x b (discount b) := by
  rcases le_total b (3/20) with hl|hl
  · rw [discount_low hl]
    exact positiveTriLow hx hu hb (by linarith)
  rcases le_total b (1/4) with hr|hr
  · rw [discount_mid hl hr]
    exact positiveTriMid hx hu hl (by linarith)
  rw [discount_high hr]
  rcases lt_or_ge x (4/5) with ha|ha
  · exact positiveTriHighLeft hx ha hr hv
  rcases lt_or_ge x (67/50) with hc|hc
  · rcases lt_or_ge b (27/100) with hd|hd
    · exact positiveTriHighBottom ha hc hr hd
    have he : roof x ≤ b := le_of_not_gt fun h => hw ⟨ha,hc,hd,h⟩
    unfold roof at he
    split at he
    · next h => exact positiveTriHighFirst ha h he hv
    · next h =>
      split at he
      · next h' => exact positiveTriHighSecond (le_of_not_gt h) h' he hv
      · next h' => exact positiveTriHighThird (le_of_not_gt h') hc he hv
  · exact positiveTriHighRight hc hu hr hv

/-- Every nonnegative radius outside the reduced region is settled
strictly, using only the equal-area disk bound. -/
theorem triangle_outside (hx : 0 ≤ x) (hu : x < 5/3) (hb : 0 ≤ b)
    (hw : ¬ Window x b) : triScore x b < 0 := by
  have h := dist_range hx hu (discount_mem b)
  obtain ⟨ht,hr⟩ := dist_legal hx hu (discount_mem b)
  let t := distFor x (discount b)
  let u := clip ratio t b
  obtain ⟨hl,he,hm,hy,hf,hg⟩ := clipped h.1 h.2 hb ratio_range.1
    (ratio_range.2.le.trans (by norm_num))
  have hc : 0 < tGap x u (discount b) := by
    rw [← hf]
    exact triangle_polynomial hx hu hl hm (fun h' => hw (window_of_clip h'))
  have hk : 1.732 ≤ Real.pi/3 * ratio^2 := by linarith only [ratio_area,sqrt_three.1]
  have hp : 0.5053 ≤ price * triangleZ := by linarith only [triangle_price]
  exact score_majorant hx (discount_mem b).1 ht hr.le ratio_pos hl he hy
    ratio_sq hk hp triangleZ_pos ((triangle_to_disk ht hb).trans hg.le) hc

end SteinerScalar

