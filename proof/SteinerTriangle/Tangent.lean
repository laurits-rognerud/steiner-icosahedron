module

public import SteinerTriangle.Chord

public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

variable {a c e l u b : ℝ}

/-- Test the outward normal of the upper side at distance b.
For the chord equality configuration this leaves 3e² ≤ 0. -/
theorem tilt_zero (hb : 0 < b) (hl : l < u) (hs : ball2 b ⊆ plate (-2*b) b e l u)
    (hu : u+e = Real.sqrt 3*b) : e = 0 := by
  have ha : -2*b < b := by linarith
  let L := Real.sqrt ((u-e)^2 + (3*b)^2)
  have hp : 0 < L := by unfold L; positivity
  have hL : L^2 = (u-e)^2 + (3*b)^2 := Real.sq_sqrt (by positivity)
  let p : Pt := (-(u-e)*b/L,3*b*b/L)
  have hx : p ∈ ball2 b := by
    change (-(u-e)*b/L)^2 + (3*b*b/L)^2 ≤ b^2
    rw [div_pow,div_pow,← add_div,div_le_iff₀ (by positivity),hL]
    exact le_of_eq (by ring)
  have h := ((row_iff ha hl).mp (hs hx)).2.2
  change 3*b*b/L ≤ line e u (ratio (-2*b) b (-(u-e)*b/L)) at h
  unfold line ratio at h
  rw [show b - -2*b = 3*b by ring] at h
  field_simp at h
  have ht : L ≤ 2*u+e := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h,hL]
  have hsquare := pow_le_pow_left₀ hp.le ht 2
  rw [hL] at hsquare
  have h3 : (u+e)^2 = 3*b^2 := by rw [hu,mul_pow,Real.sq_sqrt (by norm_num)]
  have hz : e^2 = 0 := by linarith only [hsquare,h3,sq_nonneg e]
  exact sq_eq_zero_iff.mp hz

theorem plate_rigid (hb : 0 < b) (ha : a ≤ c) (hl : l ≤ u)
    (hs : ball2 b ⊆ plate a c e l u)
    (hm : volume.real (plate a c e l u) = 3*Real.sqrt 3*b^2) :
    plate a c e l u = point ⁻¹' triangle b := by
  have hm' : 0 < volume.real (plate a c e l u) := by rw [hm]; positivity
  obtain ⟨ha',hl'⟩ := plate_strict ha hl hm'
  rw [plate_area ha' hl'] at hm
  obtain ⟨h1,h2,hd,hu⟩ := chord_rigid hb ha' hl' hs hm
  subst a c
  have he := tilt_zero hb hl' hs hu
  have hu' : u = Real.sqrt 3*b := by linarith only [he,hu]
  have hl'' : l = -(Real.sqrt 3*b) := by linarith only [hd,hu']
  rw [he,hu',hl'',← iso_model hb]
  rfl

end SteinerTriangle

