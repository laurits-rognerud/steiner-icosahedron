module

public import SteinerScalar

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRigid
open Steiner SteinerSpread SteinerCount SteinerTriangle SteinerPilot

def endA := point (-2*r,0)
def endB := point (r,Real.sqrt 3*r)
def endC := point (r,-(Real.sqrt 3*r))

theorem rp : 0 < r := by linarith only [r_bounds.1]

theorem corner_list {x : F} (hx : x ∈ triangle r) (hs : ‖x‖^2 = 4*r^2) :
    x = endA ∨ x = endB ∨ x = endC := by
  obtain ⟨h1,h2⟩ := hx
  have hh : 0 ≤ Real.sqrt 3 * |x 1| := by positivity
  have he := pow_le_pow_left₀ hh h2 2
  rw [mul_pow,Real.sq_sqrt (by norm_num),sq_abs] at he
  rw [planar_sq] at hs
  have h3 : (r-x 0)*(x 0+2*r) = 0 := le_antisymm
    (by linarith only [he,hs]) (mul_nonneg (sub_nonneg.mpr h1) (hh.trans h2))
  rcases mul_eq_zero.mp h3 with h|h
  · have hx' : x 0 = r := by linarith only [h]
    rw [hx'] at hs
    have ht : (x 1)^2 = (Real.sqrt 3*r)^2 := by
      rw [mul_pow,Real.sq_sqrt (by norm_num)]; linarith only [hs]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with hp|hp
    · exact Or.inr (Or.inl (coords_inj (Prod.ext hx' hp)))
    · exact Or.inr (Or.inr (coords_inj (Prod.ext hx' hp)))
  · have hx' : x 0 = -2*r := by linarith only [h]
    rw [hx'] at hs
    have hy : x 1 = 0 := by nlinarith only [hs]
    exact Or.inl (coords_inj (Prod.ext hx' hy))

theorem end_sum : endA + endB + endC = 0 := by
  apply coords_inj
  ext <;> simp [coords,endA,endB,endC,point]; ring

def CornerInfo (x : F) :=
  x ∈ triangle r ∧ ‖x‖^2 = 4*r^2 ∧ ∀ z ∈ triangle r, -2*r^2 ≤ inner ℝ x z

theorem end_info : CornerInfo endA ∧ CornerInfo endB ∧ CornerInfo endC := by
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hr := rp
  have he : Real.sqrt 3*(Real.sqrt 3*r) = 3*r := by rw [← mul_assoc,← sq,h3]
  have hh (z : F) (hz : z ∈ triangle r) :
      -(z 0+2*r) ≤ Real.sqrt 3*z 1 ∧ Real.sqrt 3*z 1 ≤ z 0+2*r := by
    rw [← abs_le,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hz.2
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · change -2*r ≤ r ∧ Real.sqrt 3 * |(0:ℝ)| ≤ -2*r+2*r
    rw [abs_zero,mul_zero]; constructor <;> linarith
  · rw [planar_sq]
    change (-2*r)^2+(0:ℝ)^2 = _
    ring
  · intro z hz
    rw [← proj_inner]
    change _ ≤ -2*r*z 0+0*z 1
    linarith only [mul_le_mul_of_nonneg_left hz.1 hr.le]
  · refine ⟨le_refl r,?_⟩
    change Real.sqrt 3 * |Real.sqrt 3*r| ≤ r+2*r
    rw [abs_of_pos (by positivity),he]; linarith
  · rw [planar_sq]
    change r^2+(Real.sqrt 3*r)^2 = _
    rw [mul_pow,h3]; ring
  · intro z hz
    rw [← proj_inner]
    change _ ≤ r*z 0+(Real.sqrt 3*r)*z 1
    linarith only [mul_le_mul_of_nonneg_left (hh z hz).1 hr.le]
  · refine ⟨le_refl r,?_⟩
    change Real.sqrt 3 * |-(Real.sqrt 3*r)| ≤ r+2*r
    rw [abs_neg,abs_of_pos (by positivity),he]; linarith
  · rw [planar_sq]
    change r^2+(-(Real.sqrt 3*r))^2 = _
    rw [neg_sq,mul_pow,h3]; ring
  · intro z hz
    rw [← proj_inner]
    change _ ≤ r*z 0+(-(Real.sqrt 3*r))*z 1
    linarith only [mul_le_mul_of_nonneg_left (hh z hz).2 hr.le]

theorem third_corner {x y : F} (hx : x ∈ triangle r) (hy : y ∈ triangle r)
    (hs : ‖x‖^2 = 4*r^2) (ht : ‖y‖^2 = 4*r^2) (hne : x ≠ y) :
    CornerInfo (-(x+y)) := by
  have goal (z : F) (hz : CornerInfo z) (he : x+y+z = 0) : CornerInfo (-(x+y)) := by
    rwa [show -(x+y) = z by exact neg_eq_of_add_eq_zero_right he]
  obtain ⟨ha,hb,hc⟩ := end_info
  rcases corner_list hx hs with rfl|rfl|rfl <;>
    rcases corner_list hy ht with rfl|rfl|rfl <;> try contradiction
  · exact goal _ hc end_sum
  · exact goal _ hb (by rw [add_right_comm]; exact end_sum)
  · exact goal _ hc (by rw [add_comm endB]; exact end_sum)
  · exact goal _ ha (by rw [add_comm,← add_assoc]; exact end_sum)
  · exact goal _ hb (by rw [add_comm endC,add_right_comm]; exact end_sum)
  · exact goal _ ha (by rw [add_comm,← add_assoc,add_right_comm]; exact end_sum)

end SteinerRigid

