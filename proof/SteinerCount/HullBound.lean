module

public import SteinerCount.Return

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

open Steiner SteinerSpread SteinerTriangle

variable {X : Finset E} {m : ℕ} {S : ℝ}

/-- Return the normalized conclusion to the input hull, before any
translation, scaling or ordering of the supporting planes. -/
theorem system_bound (hl : ScalarInput) (hx : X.card ≤ 12) {n : Fin m → E} {b : Fin m → ℝ}
    (h : Original n b) (hX : body n b = hull X) (hs : ∑ i, area n b i = S) :
    c * (1 + slack m) * volume.real (hull X)^2 < S^3 ∨
      (m = 20 ∧ X.card = 12 ∧ c * volume.real (hull X)^2 = S^3 ∧
        EquilateralFaces (hull X) S) := by
  obtain ⟨o,ho⟩ := h.inside
  let q := (Real.sqrt S)⁻¹
  obtain ⟨hq,he⟩ := unit_scale ((surface_pos h).trans_eq hs)
  let d := rebase n b o q
  let Y := moved X o q
  have hd : Original n d := rebase_original h ho hq
  have hY : body n d = convexHull ℝ (Y : Set E) := moved_hull hX o hq
  have hyg : Y.card ≤ 12 := Finset.card_image_le.trans hx
  have hu : ∑ i, area n d i = 1 := by
    unfold d
    rw [rebase_surface h o hq,hs,he]
  have hh := normalized_twelve hd hY hyg (rebase_pos ho hq) hu (hl m n d Y hyg hY)
  have hv : volume.real (body n d) = q^3*volume.real (hull X) := by
    unfold d
    rw [rebased_volume n b o hq,hX]
  rw [hv,Fintype.card_fin] at hh
  rcases hh with hlt|⟨hm,heq,hall⟩
  · left
    have ht := scale_ratio he (c*(1+slack m)) (volume.real (hull X))
    apply lt_of_mul_lt_mul_left _ (pow_pos hq 6).le
    rw [ht.1,ht.2]
    exact hlt
  · subst m
    have ht := scale_ratio he c (volume.real (hull X))
    have hsat := saturated_count h (X := X) hX hx (Fintype.card_fin 20)
    refine Or.inr ⟨rfl,hsat.1,?_,n,b,h,hX,fun i => ?_⟩
    · apply mul_left_cancel₀ (pow_pos hq 6).ne'
      rw [ht.1,ht.2,heq]
    · obtain ⟨_,ha,hr⟩ := hall i
      exact ⟨hsat.2 i,restore_area h i (o := o) hq he ha,restore_shape h i (o := o) hq hr⟩

/-- Direct dichotomy for every surface list in the target statement.
There is no premise about incidence, normalization, or number of faces. -/
theorem hull_bound (hl : ScalarInput) (hx : X.card ≤ 12)
    (hi : (interior (hull X)).Nonempty) (hs : HasSurface (hull X) m S) :
    c * (1 + slack m) * volume.real (hull X)^2 < S^3 ∨
      (m = 20 ∧ X.card = 12 ∧ c * volume.real (hull X)^2 = S^3 ∧
        EquilateralFaces (hull X) S) := by
  obtain ⟨k,a,d,h,he⟩ := represent hi
  have hs' : HasSurface (body a d) m S := by rw [he]; exact hs
  obtain ⟨hm,hS⟩ := surface_match h hs'
  rw [Fintype.card_fin] at hm
  rw [hm]
  exact system_bound hl hx h he hS.symm

end SteinerCount

