module

public import SteinerTriangle.Plane

public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

variable {a c e l u b : ℝ}

/-- Test one chord of the inscribed disk, at x = -b/2. Its endpoints
force a lower bound on the width, before any symmetrization. -/
theorem chord (ha : a < c) (hl : l < u) (hs : ball2 b ⊆ plate a c e l u) :
    b ≤ c ∧ line e l (ratio a c (-b/2)) ≤ -(Real.sqrt 3*b/2) ∧
      Real.sqrt 3*b/2 ≤ line e u (ratio a c (-b/2)) := by
  have hr : (b,(0:ℝ)) ∈ ball2 b := by
    change b^2+(0:ℝ)^2 ≤ b^2
    simp
  have he : (-b/2)^2+(Real.sqrt 3*b/2)^2 = b^2 := by
    rw [div_pow (Real.sqrt 3*b),mul_pow,Real.sq_sqrt (by norm_num)]
    ring
  have ht : (-b/2,Real.sqrt 3*b/2) ∈ ball2 b := he.le
  have hd : (-b/2,-(Real.sqrt 3*b/2)) ∈ ball2 b := by
    change (-b/2)^2+(-(Real.sqrt 3*b/2))^2 ≤ b^2
    rw [neg_sq,he]
  exact ⟨((row_iff ha hl).mp (hs hr)).1.2,((row_iff ha hl).mp (hs hd)).2.1,
    ((row_iff ha hl).mp (hs ht)).2.2⟩

/-- Comparing this width with the area gives (c-a-3b)² + 6b(c-b) ≤ 0.
The two nonnegative terms vanish separately. -/
theorem chord_rigid (hb : 0 < b) (ha : a < c) (hl : l < u)
    (hs : ball2 b ⊆ plate a c e l u) (hm : (c-a)*(u-l)/2 = 3*Real.sqrt 3*b^2) :
    a = -2*b ∧ c = b ∧ u-l = 2*Real.sqrt 3*b ∧ u+e = Real.sqrt 3*b := by
  obtain ⟨hc,hlo,hhi⟩ := chord ha hl hs
  have hpos : 0 < c-a := sub_pos.mpr ha
  have hw : Real.sqrt 3*b ≤ ratio a c (-b/2) * (u-l) := by
    unfold line at hlo hhi
    linarith only [hlo,hhi]
  rw [ratio,div_mul_eq_mul_div] at hw
  have he := mul_le_mul_of_nonneg_right ((le_div_iff₀ hpos).mp hw) hpos.le
  have hp : 0 < Real.sqrt 3*b := by positivity
  have hsq : (c-a-3*b)^2 + 6*b*(c-b) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hp
    linarith only [he,congrArg (fun z => 2*(-b/2-a)*z) hm]
  have hc' : c = b := by
    apply le_antisymm _ hc
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_right _ (show 0 < 6*b by positivity)
    linarith only [hsq,sq_nonneg (c-a-3*b)]
  have ha' : a = -2*b := by
    rw [hc'] at hsq
    have hz : (b-a-3*b)^2 = 0 := by linarith only [hsq,sq_nonneg (b-a-3*b)]
    linarith only [sq_eq_zero_iff.mp hz]
  have hd : u-l = 2*Real.sqrt 3*b := by
    rw [ha',hc'] at hm
    apply mul_left_cancel₀ hb.ne'
    linarith only [hm]
  have ht : ratio a c (-b/2) = 1/2 := by
    rw [ratio,div_eq_iff hpos.ne',ha',hc']
    ring
  rw [ht,line] at hlo hhi
  exact ⟨ha',hc',hd,by linarith only [hlo,hhi,hd]⟩

end SteinerTriangle

