module

public import SteinerTriangle.Centered
public import SteinerTriangle.Comparison

public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

variable {A B C : F} {b H t : ℝ}

/-- The endpoint of the support is included by continuity, even though
the radial weight vanishes there. -/
theorem cuts_closed {P T : Set F} (h : Dominated P T) (hH : 0 ≤ H) (ht : 0 < t)
    (ha : IsCompact P) (hc : IsCompact T) (he : flux H t P = flux H t T)
    {s : ℝ} (hs : 0 < s) (hy : s ≤ Y H t) : cutArea P s = cutArea T s := by
  have hclosed := isClosed_Ici.isClosed_eq (cut_cont ha) (cut_cont hc)
  have hi : Ioo (0:ℝ) s ⊆ {x | x ∈ Ici 0 ∧ cutArea P x = cutArea T x} :=
    fun _ hx => ⟨hx.1.le,h.equal_cuts hH ht ha hc he hx.1 (hx.2.trans_le hy)⟩
  have hh := closure_minimal hi hclosed
  rw [closure_Ioo hs.ne] at hh
  exact (hh (show s ∈ Icc (0:ℝ) s from ⟨hs.le,le_rfl⟩)).2

theorem Centered.cuts {T : Set F} (h : Centered T b) (hb : 0 ≤ b) (s : ℝ) :
    cutArea T s = cutArea (triangle b) s := by
  obtain ⟨U,rfl⟩ := h
  have he : U ⁻¹' disk s = disk s := by ext; simp only [mem_preimage,disk_mem,U.norm_map]
  unfold cutArea
  rw [← U.measurePreserving.measureReal_preimage
    ((triangle_compact hb).inter (disk_compact s)).measurableSet.nullMeasurableSet,
    preimage_inter,he]

theorem incircle_iff (hb : 0 < b)
    (he : volume.real (filled A B C) = volume.real (triangle b)) :
    cutArea (filled A B C) b = cutArea (triangle b) b ↔ Centered (filled A B C) b := by
  refine ⟨fun h => incircle_rigid hb he (disk_subset_of_cut (filled_compact _ _ _) hb ?_),
    fun h => h.cuts hb.le b⟩
  rwa [cutArea,cutArea,inter_eq_self_of_subset_right (triangle_disk hb.le)] at h

/-- Includes the borderline case when the cutoff is the inradius. -/
theorem triangle_flux_iff (hb : 0 < b)
    (he : volume.real (filled A B C) = volume.real (triangle b))
    (hH : 0 ≤ H) (ht : 0 < t) (hy : b ≤ Y H t) :
    flux H t (filled A B C) = flux H t (triangle b) ↔ Centered (filled A B C) b := by
  have ha := filled_compact A B C
  have hc := triangle_compact hb.le
  refine ⟨fun hf => (incircle_iff hb he).mp
    (cuts_closed (triangle_max hb.le he) hH ht ha hc hf hb hy),fun h => ?_⟩
  have hr : Dominated (triangle b) (filled A B C) := fun s _ => (h.cuts hb.le s).ge
  exact le_antisymm (triangle_flux hb.le he hH ht) (hr.flux_le hH ht hc ha)

/-- Below the inradius, equality only asks that the triangle contain
the disk on which the radial weight is supported. -/
theorem triangle_saturated_iff (he : volume.real (filled A B C) = volume.real (triangle b))
    (ht : 0 < t) (hp : t < H) (hy : Y H t ≤ b) :
    flux H t (filled A B C) = flux H t (triangle b) ↔ disk (Y H t) ⊆ filled A B C := by
  have hs : 0 < Y H t := Real.sqrt_pos.mpr (sub_pos.mpr (by nlinarith))
  have hb := hs.le.trans hy
  have hsub : disk (Y H t) ⊆ triangle b :=
    (Metric.closedBall_subset_closedBall hy).trans (triangle_disk hb)
  refine ⟨fun hf => ?_,fun h => (saturated ht hp.le h).trans (saturated ht hp.le hsub).symm⟩
  apply disk_subset_of_cut (filled_compact _ _ _) hs
  rw [cuts_closed (triangle_max hb he) (ht.trans hp).le ht (filled_compact _ _ _)
    (triangle_compact hb) hf hs le_rfl,cutArea,inter_eq_self_of_subset_right hsub]

end SteinerTriangle

