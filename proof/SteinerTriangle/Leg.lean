module

public import SteinerTriangle.Align

public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

/-- The centered configuration has energy smaller by the square of the
apex displacement plus twice the square of the base midpoint displacement. -/
theorem energy_drop (a c e l u : ℝ) :
    a^2 + e^2 + 2*c^2 + l^2 + u^2 =
      energy (a,c,(u-l)/2) + e^2 + 2*((l+u)/2)^2 := by
  simp only [energy]
  ring

theorem minimal_rigid {A B C : Pt} {S : Set Pt} {m : ℝ} (hm : 0 < m)
    (hv : volume.real (shape A B C) = m)
    (hs : ∀ r, volume (S ∩ ball2 r) ≤ volume (shape A B C ∩ ball2 r))
    (hmin : ∀ p, eligible S m p → cost A B C ≤ energy p) : rigid A B C := by
  obtain ⟨a,c,e,l,u,hac,hl,hvol,hcost,hr,hcut⟩ := align A B C
  have hv' := hvol.symm.trans hv
  obtain ⟨ha,hu⟩ := plate_strict hac hl (hv'.symm ▸ hm)
  have hw : 0 < (u-l)/2 := by linarith
  have hp : eligible S m (a,c,(u-l)/2) := by
    refine ⟨hac,hw.le,?_,fun r => ?_⟩
    · rw [← hv',plate_area ha hu]
      change (c-a)*((u-l)/2) = _
      ring
    · exact ((hs r).trans_eq (hcut r)).trans (centered_cut ha hw (by ring) r)
  have h := hmin _ hp
  rw [hcost,energy_drop] at h
  have he : e^2 = 0 := by linarith only [h,sq_nonneg e,sq_nonneg ((l+u)/2)]
  have hz : ((l+u)/2)^2 = 0 := by linarith only [h,he,sq_nonneg ((l+u)/2)]
  exact hr (sq_eq_zero_iff.mp he) (by linarith only [sq_eq_zero_iff.mp hz])

/-- Use the sloping side joining (a,0) and (c,w) as the new base. -/
theorem leg {a c w m : ℝ} {S : Set Pt} (hm : 0 < m) (hq : eligible S m (a,c,w))
    (hmin : ∀ p, eligible S m p → energy (a,c,w) ≤ energy p) :
    a = -2*c ∧ w^2 = 3*c^2 := by
  obtain ⟨ha,hw⟩ := strict_params hq hm
  change a < c at ha
  change 0 < w at hw
  have ht : shape (c,-w) (a,0) (c,w) = tent (a,c,w) := swap_apex _ _ _
  have hv : volume.real (shape (c,-w) (a,0) (c,w)) = m := by
    rw [ht]
    exact (iso_area ha hw).trans hq.2.2.1
  have he : cost (c,-w) (a,0) (c,w) = energy (a,c,w) := by
    simp only [cost,proj,energy]
    ring
  have hr := minimal_rigid (S := S) hm hv
    (fun r => by rw [ht]; exact hq.2.2.2 r)
    (fun p hp => he.trans_le (hmin p hp))
  simp only [rigid,proj] at hr
  have heq : (c-a)*(a+2*c) = 0 := by linarith only [hr.1,hr.2]
  have hzero := (mul_eq_zero.mp heq).resolve_left (sub_pos.mpr ha).ne'
  have hh : a = -2*c := by linarith
  rw [hh] at hr
  exact ⟨hh,by linarith only [hr.1]⟩

end SteinerTriangle

