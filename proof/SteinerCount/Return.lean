module

public import SteinerCount.FaceScale
public import SteinerCount.Certificate

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

open Steiner SteinerSpread SteinerTriangle
variable {ι : Type*} {n : ι → E} {b : ι → ℝ} {X : Finset E} {o : E} {q : ℝ}

theorem homothet_twice (z w : F) (s t : ℝ) (P : Set F) :
    homothet z s (homothet w t P) = homothet (z + s • w) (s*t) P := by
  unfold homothet
  rw [image_image]
  simp only [smul_add,mul_smul,add_assoc]

/-- Geometric equality data in the coordinates of the original hull. -/
def EquilateralFaces (P : Set E) (S : ℝ) : Prop :=
  ∃ a : Fin 20 → E, ∃ d : Fin 20 → ℝ, Original a d ∧ body a d = P ∧
    ∀ i, Nat.card (Sides a d i) = 3 ∧ area a d i = S/20 ∧
    ∃ z : F, Centered (homothet z (Real.sqrt (3*V₀) * (Real.sqrt S)⁻¹) (face a d i)) r

theorem unit_scale {S : ℝ} (hs : 0 < S) :
    0 < (Real.sqrt S)⁻¹ ∧ ((Real.sqrt S)⁻¹)^2 * S = 1 := by
  exact ⟨by positivity,by rw [inv_pow,Real.sq_sqrt hs.le,inv_mul_cancel₀ hs.ne']⟩

theorem restore_area (h : Original n b) (i : ι) {S : ℝ}
    (hq : 0 < q) (he : q^2*S = 1) (ha : area n (rebase n b o q) i = 1/20) :
    area n b i = S/20 := by
  rw [rebase_area h i o hq] at ha
  apply mul_left_cancel₀ (pow_pos hq 2).ne'
  rw [ha,← mul_div_assoc,he]

theorem restore_shape (h : Original n b) (i : ι) (hq : 0 < q)
    (ht : ∃ z : F, Centered (homothet z (Real.sqrt (3*V₀)) (face n (rebase n b o q) i)) r) :
    ∃ z : F, Centered (homothet z (Real.sqrt (3*V₀) * q) (face n b i)) r := by
  obtain ⟨z,hz⟩ := ht
  rw [rebase_face h i o hq,homothet_twice] at hz
  exact ⟨_,hz⟩

theorem scale_ratio {S : ℝ} (he : q^2*S = 1) (C : ℝ) (V : ℝ) :
    q^6 * (C*V^2) = C*(q^3*V)^2 ∧ q^6 * S^3 = 1 := by
  exact ⟨by ring,by rw [show q^6*S^3 = (q^2*S)^3 by ring,he,one_pow]⟩

end SteinerCount

