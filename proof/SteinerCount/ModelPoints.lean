module

public import SteinerCount.Spectrum
public import SteinerCount.ChartArea
public import SteinerCount.Polar

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

open Steiner

variable {X : Finset E} {o x y : E} {s : ℝ}

/-- All geometrical facts about the explicit model needed below. -/
structure ModelPoints (X : Finset E) (o : E) (s : ℝ) : Prop where
  pos : 0 < s
  radius : ∀ x ∈ X, ‖x-o‖^2 = s^2*(1+gold^2)
  distances : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ‖x-y‖^2 = 4*s^2 ∨ 4*gold^2*s^2 ≤ ‖x-y‖^2
  support : ∀ a : E, ‖a‖ = 1 → ∃ x ∈ X, s < inner ℝ a (x-o)

def similarity (o : E) (s : ℝ) (U : E ≃ₗᵢ[ℝ] E) : E →ᵃ[ℝ] E where
  toFun p := o + s • U p
  linear := s • U.toLinearEquiv.toLinearMap
  map_vadd' q p := by
    change o + s • U (p+q) = s • U p + (o + s • U q)
    rw [map_add,smul_add,add_left_comm]

theorem similarity_model (o : E) (hs : 0 < s) (U : E ≃ₗᵢ[ℝ] E) :
    ModelPoints (icoSet.image (similarity o s U)) o s := by
  have he (p : E) : p ∈ icoSet ↔ p ∈ icoVertices := by
    change p ∈ (icoSet : Set E) ↔ _
    rw [icoSet_eq]
  constructor
  · exact hs
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    change ‖o + s • U p - o‖^2 = _
    rw [add_sub_cancel_left,norm_smul,U.norm_map,Real.norm_eq_abs,abs_of_pos hs,mul_pow,
      ico_norm ((he p).mp hp)]
  · intro x hx y hy hne
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    have hn : p ≠ q := fun h => hne (congrArg _ h)
    have hd : ‖similarity o s U p - similarity o s U q‖^2 = ‖p-q‖^2 * s^2 := by
      change ‖o + s • U p - (o + s • U q)‖^2 = _
      rw [add_sub_add_left_eq_sub,← smul_sub,← map_sub,norm_smul,U.norm_map,
        Real.norm_eq_abs,abs_of_pos hs,mul_pow,mul_comm]
    rw [hd]
    rcases ico_dist ((he p).mp hp) ((he q).mp hq) hn with hh|hh
    · exact Or.inl (by rw [hh])
    · exact Or.inr (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
  · intro a ha
    obtain ⟨p,hp,hh⟩ := ico_support (w := U.symm a) (by rw [U.symm.norm_map,ha])
    refine ⟨_,Finset.mem_image.mpr ⟨p,(he p).mpr hp,rfl⟩,?_⟩
    change s < inner ℝ a (o + s • U p - o)
    rw [add_sub_cancel_left,inner_smul_right,real_inner_comm]
    rw [← U.inner_map_map p (U.symm a),U.apply_symm_apply] at hh
    exact lt_mul_of_one_lt_right hs hh

theorem regular_model {P : Set E} (hr : Regular P) :
    ∃ X o s, P = hull X ∧ ModelPoints X o s := by
  obtain ⟨s,e,hs,he⟩ := hr
  obtain ⟨U,hU⟩ := chart_linear e.isometry e.surjective
  refine ⟨_,_,_,?_,similarity_model (e 0) hs U⟩
  have hf : (fun x : E => e (s • x)) = ⇑(similarity (e 0) s U) := by
    funext x
    rw [hU,map_smul]
    rfl
  rw [he,hf,AffineMap.image_convexHull,hull,Finset.coe_image,icoSet_eq]

end SteinerCount

