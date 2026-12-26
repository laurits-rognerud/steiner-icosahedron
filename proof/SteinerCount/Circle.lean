module

public import SteinerTriangle

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

open SteinerTriangle

variable {s d a c e l u : ℝ}

/-- A chord of length 2s supported on x = c and an equidistant third
point on the same circle determine the circle and its offset. -/
theorem circle_three (hs : 0 < s) (h1 : a^2+e^2 = d)
    (h2 : c^2+l^2 = d) (h3 : c^2+u^2 = d)
    (h4 : (a-c)^2+(e-l)^2 = 4*s^2) (h5 : (a-c)^2+(e-u)^2 = 4*s^2)
    (h6 : (l-u)^2 = 4*s^2) (hle : a ≤ c) :
    0 < c ∧ s^2 = 3*c^2 ∧ d = 4*c^2 ∧ l^2 = s^2 ∧ u^2 = s^2 ∧ l ≠ u := by
  have hp := sq_pos_of_pos hs
  have hne : l-u ≠ 0 := by
    intro hz
    rw [hz] at h6
    linarith only [h6,hp]
  have hsum : l+u = 0 := (mul_eq_zero.mp (show (l-u)*(l+u) = 0 by
    linarith only [h2,h3])).resolve_left hne
  have he : e = 0 := (mul_eq_zero.mp (show (l-u)*e = 0 by
    linarith only [h4,h5,h2,h3])).resolve_left hne
  have hl : l^2 = s^2 := by rw [show u = -l by linarith only [hsum]] at h6; linarith only [h6]
  rw [he] at h1 h4
  have hne' : a-c ≠ 0 := by
    intro h
    rw [h] at h4
    linarith only [h4,hl,hp]
  have ha : a+2*c = 0 := (mul_eq_zero.mp (show (a-c)*(a+2*c) = 0 by
    linarith only [h1,h2,h4,hl])).resolve_left hne'
  have hc : 0 < c := by linarith only [ha,hle.lt_of_ne (sub_ne_zero.mp hne')]
  rw [show a = -2*c by linarith only [ha]] at h1
  exact ⟨hc,by linarith only [h1,h2,hl],by linarith only [h1],hl,
    by linarith only [h2,h3,hl],sub_ne_zero.mp hne⟩

theorem chord_end {p : F} (hc : 0 < c) (hs : s^2 = 3*c^2)
    (hx : p 0 = c) (hy : (p 1)^2 = s^2) : p ∈ triangle c := by
  refine ⟨hx.le,?_⟩
  rw [hx]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,sq_abs,Real.sq_sqrt (by norm_num),hy,hs]
  exact le_of_eq (by ring)

theorem chord_opposite {p : F} (hc : 0 < c) (hs : s^2 = 3*c^2)
    (hl : l^2 = s^2) (hu : u^2 = s^2) (hne : l ≠ u)
    (hr : (p 0)^2+(p 1)^2 = 4*c^2)
    (h1 : (p 0-c)^2+(p 1-l)^2 = 4*s^2)
    (h2 : (p 0-c)^2+(p 1-u)^2 = 4*s^2) : p ∈ triangle c := by
  have he : p 1 = 0 := (mul_eq_zero.mp (show (l-u)*p 1 = 0 by
    linarith only [hl,hu,h1,h2])).resolve_left (sub_ne_zero.mpr hne)
  rw [he] at h1 hr
  have hx : p 0 = -2*c := by
    apply mul_left_cancel₀ hc.ne'
    linarith only [h1,hr,hs,hl]
  unfold triangle
  rw [mem_ofPred_eq,hx,he,abs_zero]
  constructor <;> linarith

end SteinerCount

