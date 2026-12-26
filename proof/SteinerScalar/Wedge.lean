module

public import SteinerScalar.Bounds

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

open SteinerPilot SteinerTriangle

def wedge (b : ℝ) : Set F := {z | z 0 ≤ b ∧ |z 1| ≤ Real.sqrt 3 * z 0}

theorem wedge_measurable (b : ℝ) : MeasurableSet (wedge b) :=
  ((isClosed_le (by fun_prop : Continuous (fun z : F => z 0)) (continuous_const (y := b))).inter
    (isClosed_le (by fun_prop : Continuous (fun z : F => |z 1|))
      (by fun_prop : Continuous (fun z : F => Real.sqrt 3*z 0)))).measurableSet

theorem plus_unit : unitN (-1/2,Real.sqrt 3/2) := by
  unfold unitN
  dsimp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem minus_unit : unitN (-1/2,-Real.sqrt 3/2) := by
  unfold unitN
  dsimp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem wedge_cover (b : ℝ) :
    triangle b ⊆ wedge b ∪ rotation plus_unit ⁻¹' wedge b ∪ rotation minus_unit ⁻¹' wedge b := by
  rintro z ⟨hx,hy⟩
  by_cases h : |z 1| ≤ Real.sqrt 3*z 0
  · exact Or.inl (Or.inl ⟨hx,h⟩)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have he := congrArg (fun a : ℝ => a*z 1) hs
  dsimp at he
  rcases le_total 0 (z 1) with hp|hp
  · rw [abs_of_nonneg hp] at hy h
    apply Or.inl
    apply Or.inr
    change -1/2*z 0 + Real.sqrt 3/2*z 1 ≤ b ∧
      |-1/2*z 1 - Real.sqrt 3/2*z 0| ≤ Real.sqrt 3 * (-1/2*z 0 + Real.sqrt 3/2*z 1)
    rw [abs_le]
    constructor
    · linarith only [hy]
    · constructor <;> linarith only [h,he,hp]
  · rw [abs_of_nonpos hp] at hy h
    apply Or.inr
    change -1/2*z 0 + -Real.sqrt 3/2*z 1 ≤ b ∧
      |-1/2*z 1 - -Real.sqrt 3/2*z 0| ≤ Real.sqrt 3 * (-1/2*z 0 + -Real.sqrt 3/2*z 1)
    rw [abs_le]
    constructor
    · linarith only [hy]
    · constructor <;> linarith only [h,he,hp]

theorem flux_rotation (t : ℝ) (A : Set F) (U : F ≃ₗᵢ[ℝ] F) :
    flux R t (U ⁻¹' A) = flux R t A := by
  have h := U.measurePreserving.setIntegral_preimage_emb
    (U.continuous.measurableEmbedding U.injective) (J R t) A
  simpa only [flux,J,depth,LinearIsometryEquiv.norm_map] using h

theorem flux_union {t : ℝ} (ht : 0 < t) {A B : Set F} (ha : MeasurableSet A)
    (hb : MeasurableSet B) : flux R t (A ∪ B) ≤ flux R t A + flux R t B := by
  have hi := integrable_J R_pos.le ht
  have he : A ∪ B = A ∪ (B \ A) := by ext; simp
  rw [he,flux,setIntegral_union disjoint_sdiff_right (hb.diff ha) hi.integrableOn hi.integrableOn]
  exact add_le_add_right (setIntegral_mono_set hi.integrableOn
    (Eventually.of_forall (J_nonneg R ht)) (Eventually.of_forall fun _ hx => hx.1)) _

theorem three_wedges {t : ℝ} (ht : 0 < t) (b : ℝ) :
    triangleG R t b ≤ 3 * flux R t (wedge b) := by
  let U := rotation plus_unit
  let V := rotation minus_unit
  have hA := wedge_measurable b
  have hB := U.continuous.measurable hA
  have hC := V.continuous.measurable hA
  have h1 := flux_union ht hA hB
  have h2 := flux_union ht (hA.union hB) hC
  rw [flux_rotation t _ U] at h1
  rw [flux_rotation t _ V] at h2
  have h0 : triangleG R t b ≤ flux R t (wedge b ∪ U ⁻¹' wedge b ∪ V ⁻¹' wedge b) :=
    setIntegral_mono_set (integrable_J R_pos.le ht).integrableOn
      (Eventually.of_forall (J_nonneg R ht)) (Eventually.of_forall fun _ hx => wedge_cover b hx)
  linarith only [h0,h1,h2]

end SteinerScalar

