module

public import SteinerRigid.Attain

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRigid
open Steiner SteinerSpread SteinerCount SteinerTriangle SteinerPilot

theorem isometric_volume (e : E ≃ᵢ E) {P : Set E} (hp : IsClosed P) :
    volume.real (e '' P) = volume.real P := by
  obtain ⟨U,hU⟩ := chart_linear e.symm.isometry e.symm.surjective
  have he : e '' P = U ⁻¹' ((fun y => e.symm 0 + y) ⁻¹' P) := by
    ext x
    rw [mem_preimage,mem_preimage,← hU]
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · exact fun h => ⟨_,h,e.apply_symm_apply x⟩
  have hcl : IsClosed ((fun y => e.symm 0 + y) ⁻¹' P) := hp.preimage (by fun_prop)
  rw [he,U.measurePreserving.measureReal_preimage hcl.measurableSet.nullMeasurableSet,
    measureReal_def,measureReal_def,measure_preimage_add]

theorem regular_scale {P : Set E} {s : ℝ} (hs : 0 < s)
    (hV : volume.real P = volume.real (hull (scaled s))) :
    Regular P ↔ ∃ e : E ≃ᵢ E, P = e '' hull (scaled s) := by
  have he (a : ℝ) (e : E ≃ᵢ E) :
      (fun x => e (a • x)) '' (convexHull ℝ icoVertices) = e '' hull (scaled a) := by
    rw [scaled_eq]
    change _ = e '' ((fun x : E => a • x) '' _)
    rw [image_image]
  constructor
  · rintro ⟨t,e,ht,rfl⟩
    rw [he,isometric_volume e (hull_compact _).isClosed,scaled_eq,scaled_eq,
      dilation _ ht.le,dilation _ hs.le] at hV
    have heq := mul_right_cancel₀ model_volume_pos.ne' hV
    have ht' : t = s := by
      exact le_antisymm ((pow_le_pow_iff_left₀ ht.le hs.le (by decide : 3 ≠ 0)).mp heq.le)
        ((pow_le_pow_iff_left₀ hs.le ht.le (by decide : 3 ≠ 0)).mp heq.ge)
    exact ⟨e,by rw [he,ht']⟩
  · rintro ⟨e,rfl⟩
    exact ⟨s,e,hs,(he s e).symm⟩

/-- At every positive volume, there is a regular twelve-point hull
attaining the minimum. Equality among competitors of that volume is
exactly congruence, allowing orientation-reversing isometries. -/
theorem fixed_volume {V : ℝ} (hV : 0 < V) :
    ∃ (X : Finset E) (S : ℝ), X.card = 12 ∧ (interior (hull X)).Nonempty ∧
      Regular (hull X) ∧ volume.real (hull X) = V ∧ HasSurface (hull X) 20 S ∧
      0 < S ∧ S^3 = c * V^2 ∧
      ∀ Y : Finset E, Y.card ≤ 12 → (interior (hull Y)).Nonempty →
        volume.real (hull Y) = V → ∀ m T, HasSurface (hull Y) m T →
          S ≤ T ∧ (T = S ↔ ∃ e : E ≃ᵢ E, hull Y = e '' hull X) := by
  obtain ⟨s,hs,hvol⟩ := attain hV
  have hi := scaled_interior hs
  have hx := scaled_count s
  have hr := scaled_regular hs
  obtain ⟨⟨m,S,hS⟩,hh⟩ := steiner _ hx hi
  obtain ⟨_,hsp,_,_,he,_⟩ := hh m S hS
  have heq := he.mpr hr
  obtain ⟨hm,h12,_⟩ := (SteinerScalar.sharp_inequality hx hi hS).2.1 heq
  change S^3 = c * volume.real (hull (scaled s))^2 at heq
  rw [hvol] at heq
  refine ⟨scaled s,S,h12,hi,hr,hvol,hm ▸ hS,hsp,heq,?_⟩
  intro Y hy hyi hyv j T hT
  obtain ⟨_,htp,_,hb,hiff,_⟩ := (steiner _ hy hyi).2 j T hT
  change c * volume.real (hull Y)^2 ≤ T^3 at hb
  change T^3 = c * volume.real (hull Y)^2 ↔ Regular (hull Y) at hiff
  rw [hyv,← heq] at hb hiff
  have hle := (pow_le_pow_iff_left₀ hsp.le htp.le (by decide : 3 ≠ 0)).mp hb
  refine ⟨hle,?_⟩
  rw [← regular_scale hs (hyv.trans hvol.symm),← hiff]
  exact ⟨fun h => congrArg (fun x : ℝ => x^3) h,fun h =>
    le_antisymm ((pow_le_pow_iff_left₀ htp.le hsp.le (by decide : 3 ≠ 0)).mp h.le) hle⟩

end SteinerRigid

