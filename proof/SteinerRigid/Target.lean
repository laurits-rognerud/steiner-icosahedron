module

public import SteinerRigid.Congruent

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRigid
open Steiner SteinerSpread SteinerCount SteinerTriangle SteinerPilot

variable {ι : Type*} [Fintype ι] {n : ι → E} {b : ι → ℝ}
  {X : Finset E} {m : ℕ} {S : ℝ}

/-- Retain the comparison body and the individual translations from
the equality argument. They are useful beyond equilateral shape alone. -/
theorem frame_of_candidate (h : Candidate n b (slack (Fintype.card ι)))
    (hk : diskCount n b ≤ 20 - Fintype.card ι) :
    FrameData n b (Real.sqrt (3*V₀)) := by
  obtain ⟨f,d,ht,hf,hs,hzero⟩ := SteinerScalar.prices_of_central SteinerScalar.central_proved h
  obtain ⟨_,_,_,hball,hall⟩ := equality_faces h f ht hf hk hs hzero
  have hd : d = 1 := funext fun i => (hall i).2.2.2.1
  subst d
  have hu : supports n 1 = 1 := funext fun i => (hall i).2.2.2.2.1
  refine ⟨h.shape,?_,hball,?_,fun i => (hall i).2.2.2.2.2.2.1,
    fun i => (hall i).2.2.2.2.2.2.2⟩
  · exact Real.sqrt_pos.mpr (by linarith only [SteinerScalar.V_lower])
  · intro i
    have he := (hall i).2.2.2.2.2.1
    rwa [outerFace,hu] at he

/-- Equality forces a single similarity to the explicit coordinate list. -/
theorem equality_regular (hx : X.card ≤ 12) (hi : (interior (hull X)).Nonempty)
    (hs : HasSurface (hull X) m S) (heq : S^3 = c * volume.real (hull X)^2) :
    Regular (hull X) := by
  obtain ⟨_,_,a,b,h,he,_⟩ := (SteinerScalar.sharp_inequality hx hi hs).2.1 heq
  have hsa : HasSurface (body a b) m S := by rw [he]; exact hs
  have hs' := (surface_match h hsa).2.symm
  obtain ⟨o,ho⟩ := h.inside
  let q := (Real.sqrt S)⁻¹
  obtain ⟨hq,hqS⟩ := unit_scale ((surface_pos h).trans_eq hs')
  let d := rebase a b o q
  let Y := moved X o q
  have hd : Original a d := rebase_original h ho hq
  have hY : body a d = hull Y := moved_hull he o hq
  have hyg : Y.card ≤ 12 := Finset.card_image_le.trans hx
  have hu : ∑ i, area a d i = 1 := by
    unfold d
    rw [rebase_surface h o hq,hs',hqS]
  have hv : volume.real (body a d) = q^3*volume.real (hull X) := by
    unfold d
    rw [rebased_volume a b o hq,he]
  have ht := scale_ratio hqS c (volume.real (hull X))
  have hratio : c * volume.real (body a d)^2 = 1 := by rw [hv,← ht.1,← heq,ht.2]
  have hc : Candidate a d (slack (Fintype.card (Fin 20))) := by
    refine ⟨hd,rebase_pos ho hq,by simp,hu,by unfold slack; positivity,?_⟩
    apply (div_le_iff₀ (pow_pos (SteinerVolume.volume_pos hd.inside hd.compact) 2)).mpr
    simpa [slack] using hratio.ge
  have hcount := (SteinerCount.twelve hd hY hyg).2
  exact regular_from_frame (frame_of_candidate hc hcount) (0 : Fin 20) hY hq hx

/-- The sharp inequality, both directions of equality, and strict
improvements for fewer facets, with the original surface definition. -/
theorem steiner : Steiner.Target := by
  intro X hx P hi
  obtain ⟨h0,h⟩ := SteinerScalar.twelve_vertices X hx hi
  refine ⟨h0,fun m S hs => ?_⟩
  obtain ⟨hv,hS,hm,hb,_,hr,hg⟩ := h m S hs
  exact ⟨hv,hS,hm,hb,⟨equality_regular hx hi hs,hr⟩,hg⟩

end SteinerRigid

