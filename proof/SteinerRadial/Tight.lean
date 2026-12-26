module

public import SteinerRadial.Models

public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

open Steiner SteinerSpread SteinerSection

variable {ι : Type*} [Fintype ι] {n : ι → E} {b d : ι → ℝ} {i : ι}

/-- At a triangular index whose model inradius has not reached the cutoff,
apply the intersection inequality directly to the actual planar section. -/
theorem requested_dominated (h : Candidate n b (slack (Fintype.card ι)))
    (hd : ∀ j, 0 < d j) (hc : TriangleComparison n b) (hi : Nat.card (Sides n b i) = 3)
    (hu : modelRadius n b d i < Y R (d i)) :
    Dominated (face n d i) (triangle (modelRadius n b d i)) := by
  have hk := compact_other h.heights h.shape.compact d
  have he : (body n d).Nonempty := (origin_inside hd).nonempty
  by_cases hs : supports n d i = d i
  · have heq : modelRadius n b d i = raw n b d i triangleZ := by
      have hv : modelRadius n b d i = min (Y R (d i)) (raw n b d i triangleZ) := by
        rw [modelRadius,active_radius (hd i) hs,modelZ,ite_eq_left hi]
      rw [hv] at hu ⊢
      apply min_eq_right
      by_contra! h'
      rw [min_eq_left h'.le] at hu
      exact lt_irrefl _ hu
    rw [heq,requested_eq hs]
    intro r hr
    apply le_trans _ (outer_dominated h hd hc hi r hr)
    exact measureReal_mono (inter_subset_inter_left _ (section_subset b (h.shape.unit i) hk he))
      ((envelope_compact h.shape _ i).inter (disk_compact r)).measure_lt_top.ne
  · rw [requested_empty (h.shape.unit i) hk he hs]
    intro r _
    rw [empty_inter,measureReal_empty]
    exact measureReal_nonneg

/-- A consequence for equality on page 8. The disk lies in the actual
section at the requested height, hence also in its outer triangle. -/
theorem tight_triangle (h : Candidate n b (slack (Fintype.card ι)))
    (hd : ∀ j, 0 < d j) (hc : TriangleComparison n b) (hi : Nat.card (Sides n b i) = 3)
    (heq : contribution n d R i = modelG n b d i)
    (hp : 0 < modelRadius n b d i) (hu : modelRadius n b d i < Y R (d i)) :
    disk (modelRadius n b d i) ⊆ face n d i ∧ supports n d i = d i ∧
      disk (modelRadius n b d i) ⊆ outerFace n b d i := by
  have hk := compact_other h.heights h.shape.compact d
  have he : (body n d).Nonempty := (origin_inside hd).nonempty
  rw [modelG,ite_eq_left hi] at heq
  have hs := (requested_dominated h hd hc hi hu).contains R_pos.le (hd i)
    (face_compact hk i (h.shape.unit i)) (triangle_compact hp.le) heq hp hu (triangle_disk hp.le)
  have ha : supports n d i = d i := by
    by_contra hn
    have hmem := hs (show (0:F) ∈ disk (modelRadius n b d i) from Metric.mem_closedBall_self hp.le)
    rw [requested_empty (h.shape.unit i) hk he hn] at hmem
    exact hmem
  refine ⟨hs,ha,hs.trans ?_⟩
  rw [requested_eq ha]
  exact section_subset b (h.shape.unit i) hk he

end SteinerRadial

