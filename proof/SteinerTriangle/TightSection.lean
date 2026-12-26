module

public import SteinerTriangle.NoLoss
public import SteinerTriangle.Reduction

public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

open Steiner SteinerSpread SteinerSection

variable {ι : Type*} [Fintype ι] {n : ι → E} {b d : ι → ℝ} {i : ι}

/-- When the cutoff reaches twice the inradius, equality forces the
*actual* requested section to be a full centered equilateral triangle. -/
theorem tight_section (h : Candidate n b (slack (Fintype.card ι)))
    (hd : ∀ j, 0 < d j) (hi : Nat.card (Sides n b i) = 3)
    (heq : contribution n d R i = modelG n b d i)
    (hp : 0 < modelRadius n b d i) (hy : 2*modelRadius n b d i ≤ Y R (d i)) :
    supports n d i = d i ∧ face n d i = outerFace n b d i ∧
      Centered (face n d i) (modelRadius n b d i) := by
  have hc := triangle_comparison h.shape
  have hu : modelRadius n b d i < Y R (d i) := by linarith
  obtain ⟨_,hs,hdisk⟩ := tight_triangle h hd hc hi heq hp hu
  have hk := compact_other h.heights h.shape.compact d
  have he : (body n d).Nonempty := (origin_inside hd).nonempty
  obtain ⟨hsub,⟨z,hz⟩,ha⟩ := triangle_support h.shape hi hk he
  have hr : modelRadius n b d i = raw n b d i triangleZ := by
    have hv : modelRadius n b d i = min (Y R (d i)) (raw n b d i triangleZ) := by
      rw [modelRadius,active_radius (hd i) hs,modelZ,ite_eq_left hi]
    rw [hv] at hu ⊢
    apply min_eq_right
    by_contra! h'
    rw [min_eq_left h'.le] at hu
    exact lt_irrefl _ hu
  have hm : volume.real (outerFace n b d i) = volume.real (triangle (modelRadius n b d i)) := by
    rw [outerFace,ha,triangle_area hp.le,hr]
    exact (raw_area (h.shape.area_pos i) (by positivity : 0 < 3 * Real.sqrt 3)
      (show triangleZ^2 = 3*Real.sqrt 3/20 from Real.sq_sqrt (by positivity))).symm
  have hdom := requested_dominated h hd hc hi hu
  have hf : face n d i = outerFace n b d i := by
    rw [modelG,ite_eq_left hi] at heq
    apply tight_envelope hp R_pos.le (hd i) hy (face_compact hk i (h.shape.unit i))
      (envelope_compact h.shape _ i) (outer_convex n b d i) _ hm hdom heq
    rw [requested_eq hs]
    exact hsub
  refine ⟨hs,hf,?_⟩
  obtain ⟨A,B,C,hf'⟩ := face_filled h.shape hi
  rw [hf]
  rw [outerFace,hz,hf',homothet_filled] at hm hdisk ⊢
  exact incircle_rigid hp hm hdisk

end SteinerTriangle

