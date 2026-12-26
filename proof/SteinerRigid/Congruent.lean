module

public import SteinerRigid.Twelve

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRigid
open Steiner SteinerSpread SteinerCount SteinerTriangle SteinerPilot

variable {ι : Type*} [Fintype ι] {n : ι → E} {b : ι → ℝ}
  {k q : ℝ} {o : E} {X : Finset E}

/-- Once the model points have been found, their number exhausts the
input. Undo the common scale and translation on the entire hull. -/
theorem fit_regular (hx : X.card ≤ 12) (hk : 0 < k) (u : E) (U : E ≃ₗᵢ[ℝ] E)
    (ha : ∀ a ∈ icoVertices, ∃ x ∈ X, u + k • x = modelMap U a) :
    Regular (hull X) := by
  let s := k⁻¹ * size
  let w := -(k⁻¹ • u)
  let f := similarity w s U
  have hs : 0 < s := mul_pos (inv_pos.mpr hk) size_pos
  have hsub : icoSet.image f ⊆ X := by
    intro x hx'
    obtain ⟨a,ha',rfl⟩ := Finset.mem_image.mp hx'
    have hm : a ∈ icoVertices := by rw [← icoSet_eq]; exact ha'
    obtain ⟨y,hy,he⟩ := ha a hm
    have hf : f a = y := by
      change -(k⁻¹ • u) + (k⁻¹ * size) • U a = y
      rw [mul_smul,← map_smul,show U (size • a) = u+k • y from he.symm,smul_add,
        inv_smul_smul₀ hk.ne']
      abel
    rw [hf]
    exact hy
  have hinj : Function.Injective f := by
    intro x y h
    change w + s • U x = w + s • U y at h
    have he := congrArg (fun p : E => s⁻¹ • p) (add_left_cancel h)
    apply U.injective
    simpa only [inv_smul_smul₀ hs.ne'] using he
  have heq : icoSet.image f = X := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injective _ hinj]
    exact hx.trans count_model
  let e := U.toIsometryEquiv.trans (IsometryEquiv.addLeft w)
  refine ⟨s,e,hs,?_⟩
  have he : (fun x : E => e (s • x)) = ⇑f := by
    funext x
    change w + U (s • x) = w + s • U x
    rw [map_smul]
  rw [he,AffineMap.image_convexHull,hull,← heq,Finset.coe_image,icoSet_eq]

theorem regular_from_frame (h : FrameData n b k) (i : ι)
    (hY : body n b = hull (moved X o q)) (hq : 0 < q) (hx : X.card ≤ 12) :
    Regular (hull X) := by
  obtain ⟨u,U,hh⟩ := all_vertices h i hY
  apply fit_regular hx (mul_pos h.scale hq) (u - (k*q) • o) U
  intro a ha
  obtain ⟨y,hy,hf⟩ := hh a ha
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  refine ⟨x,hx,?_⟩
  rw [← hf,smul_smul,smul_sub]
  abel

end SteinerRigid

