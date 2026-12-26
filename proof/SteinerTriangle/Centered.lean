module

public import SteinerTriangle.Tangent

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

/-- Centered equilateral, up to an orthogonal change of the plane coordinates. -/
def Centered (T : Set F) (b : ℝ) : Prop :=
  ∃ U : F ≃ₗᵢ[ℝ] F, T = U ⁻¹' triangle b

theorem chart_turn {n : Pt} (hn : unitN n) (p : Pt) : chart n (turn n p) = p :=
  chart_inverse hn p

def rotation {n : Pt} (hn : unitN n) : F ≃ₗᵢ[ℝ] F where
  toFun x := point (turn n (coords x))
  invFun x := point (chart n (coords x))
  left_inv x := by simp only [coords_point,chart_turn hn,point_coords]
  right_inv x := by simp only [coords_point,turn_chart hn,point_coords]
  map_add' x y := by
    apply coords_inj
    ext <;> simp [coords,point,turn,proj,transv] <;> ring
  map_smul' s x := by
    apply coords_inj
    ext <;> simp [coords,point,turn,proj,transv] <;> ring
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [planar_sq,planar_sq]
    change (turn n (coords x)).1^2 + (turn n (coords x)).2^2 =
      (coords x).1^2 + (coords x).2^2
    simpa only [proj,pow_two] using turn_dot hn (coords x) (coords x)

theorem aligned_rigid {A B C : Pt} {b : ℝ} (hb : 0 < b)
    (hs : ball2 b ⊆ shape A B C) (hm : volume.real (shape A B C) = 3*Real.sqrt 3*b^2) :
    ∃ n, unitN n ∧ chart n ⁻¹' shape A B C = point ⁻¹' triangle b := by
  obtain ⟨n,hn,hx,hle⟩ := oriented A B C
  have he : chart n ⁻¹' shape A B C =
      plate (turn n A).1 (turn n B).1 (turn n A).2 (turn n B).2 (turn n C).2 := by
    rw [rotated_shape hn,plate]
    rw [show ((turn n B).1,(turn n C).2) = turn n C by rw [hx]]
  have hs' : ball2 b ⊆ chart n ⁻¹' shape A B C := by
    rw [← rotated_ball hn]
    exact preimage_mono hs
  have hm' : volume.real (chart n ⁻¹' shape A B C) = 3*Real.sqrt 3*b^2 := by
    rw [rotated_shape hn,← turn_area hn,hm]
  refine ⟨n,hn,?_⟩
  rw [he] at hs' hm' ⊢
  rcases le_total (turn n B).2 (turn n C).2 with h|h
  · exact plate_rigid hb hle h hs' hm'
  · rw [plate,swap_base] at hs' hm' ⊢
    exact plate_rigid hb hle h hs' hm'

/-- No other triangle of the same area contains the entire centered incircle disk. -/
theorem incircle_rigid {A B C : F} {b : ℝ} (hb : 0 < b)
    (he : volume.real (filled A B C) = volume.real (triangle b))
    (hs : disk b ⊆ filled A B C) : Centered (filled A B C) b := by
  have hs' : ball2 b ⊆ shape (coords A) (coords B) (coords C) := by
    rw [← plane_disk hb.le,← plane_shape]
    exact preimage_mono hs
  obtain ⟨n,hn,hrot⟩ := aligned_rigid hb hs' ((plane_area _ _ _).trans
    (he.trans (triangle_area hb.le)))
  refine ⟨rotation hn,?_⟩
  rw [← plane_shape] at hrot
  ext x
  have hx := Set.ext_iff.mp hrot (turn n (coords x))
  change x ∈ filled A B C ↔ point (turn n (coords x)) ∈ triangle b
  simpa only [mem_preimage,chart_turn hn,point_coords] using hx

end SteinerTriangle

