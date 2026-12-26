module

public import SteinerCount.ModelSlice
public import SteinerCount.CircleModel

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

open Steiner

variable {ι : Type*} {n : ι → E} {b : ι → ℝ} {X : Finset E} {o x y : E} {s : ℝ} {i : ι}

theorem triangle_convex (c : ℝ) : Convex ℝ (triangle c) := by
  rintro p ⟨hp,hp'⟩ q ⟨hq,hq'⟩ a d ha hd he
  unfold triangle
  simp only [mem_ofPred_eq,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  constructor
  · exact (add_le_add (mul_le_mul_of_nonneg_left hp ha)
      (mul_le_mul_of_nonneg_left hq hd)).trans_eq (by rw [← add_mul,he,one_mul])
  · have hs := mul_le_mul_of_nonneg_left (abs_add_le (a*p 1) (d*q 1)) (Real.sqrt_nonneg 3)
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hd] at hs
    linarith only [hs,mul_le_mul_of_nonneg_left hp' ha,mul_le_mul_of_nonneg_left hq' hd,
      congrArg (fun t => t*c) he]

theorem project_convex (u o : E) (U : F ≃ₗᵢ[ℝ] F) (c : ℝ) :
    Convex ℝ {p : E | U (tangent u (p-o)) ∈ triangle c} := by
  intro x hx y hy a d ha hd he
  have hh : a • x + d • y - o = a • (x-o) + d • (y-o) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul]
  have ht (p q : E) :
      tangent u (a • p + d • q) = a • tangent u p + d • tangent u q := by
    simp [tangent,SteinerVolume.split]
  rw [mem_ofPred_eq,hh,ht,map_add,map_smul,map_smul]
  exact triangle_convex c hx hy ha hd he

theorem facet_upper (h : Original n b) (hX : body n b = hull X)
    (U : F ≃ₗᵢ[ℝ] F) {c : ℝ} (hc : 0 < c)
    (hg : ∀ x ∈ onPlane X n b i, U (tangent (n i) (x-o)) ∈ triangle c) :
    area n b i ≤ 3*Real.sqrt 3*c^2 := by
  have hs : face n b i ⊆ (fun z => -(tangent (n i) o) + z) ⁻¹' (U ⁻¹' triangle c) := by
    intro z hz
    have hm := on_hull (X := X) hX (show SteinerVolume.join (n i) (b i,z) ∈ body n b from hz)
      (i := i) (self_join (h.unit i) _)
    have hm' := convexHull_min (s := (onPlane X n b i : Set E))
      (fun x hx => hg x hx) (project_convex (n i) o U c) hm
    change U (tangent (n i) (SteinerVolume.join (n i) (b i,z) - o)) ∈ triangle c at hm'
    rw [tangent_sub,tangent,split_join] at hm'
    change U (-(tangent (n i) o) + z) ∈ triangle c
    rw [add_comm,← sub_eq_add_neg]
    exact hm'
  have hh := U.measurePreserving.measure_preimage (triangle_compact hc.le).measurableSet.nullMeasurableSet
  have hf : volume ((fun z => -(tangent (n i) o) + z) ⁻¹' (U ⁻¹' triangle c)) ≠ ⊤ := by
    rw [measure_preimage_add,hh]
    exact (triangle_compact hc.le).measure_lt_top.ne
  have he := measureReal_mono hs hf
  rw [← triangle_area hc.le,area,measureReal_def,measureReal_def]
  rwa [measureReal_def,measureReal_def,measure_preimage_add,hh] at he

theorem model_facet [Fintype ι] (h : Original n b) (hX : body n b = hull X)
    (hr : ModelPoints X o s) (i : ι) :
    area n b i ≤ Real.sqrt 3*s^2 ∧
      (b i-inner ℝ (n i) o)^2 = s^2*(gold+2/3) := by
  have hc : 2 < (onPlane X n b i).card :=
    (sides_lower h i).trans (sides_upper h hX i)
  obtain ⟨u,hu,hs,hd,U,hU⟩ := circle_model (onPlane X n b i) (fun p => tangent (n i) (p-o))
    (d := s^2*(1+gold^2)-(b i-inner ℝ (n i) o)^2) hr.pos hc (fun _ hy => model_radius h hr hy)
    (fun _ hy _ hz hne => model_chord h hX hr hy hz hne)
  refine ⟨(facet_upper h hX U (o := o) hu hU).trans_eq ?_,?_⟩
  · rw [hs]; ring
  · linarith only [hd,hs,congrArg (fun t => s^2*t) gold_sq]

end SteinerCount

