module

public import SteinerRigid.Walk

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRigid
open Steiner SteinerSpread SteinerCount SteinerTriangle SteinerPilot

variable {ι : Type*} {n : ι → E} {b : ι → ℝ} {i : ι} {x y z a c d : E} {k : ℝ}

theorem reflect_fixed {v w u : E} (h : inner ℝ v u = inner ℝ w u) :
    (ℝ ∙ (v-w))ᗮ.reflection u = u :=
  Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by rw [inner_sub_left,h,sub_self]))

/-- Three successive reflections align the ordered triples, including
the orientation if it is reversed. -/
theorem gram_match (h1 : ‖a‖ = ‖x‖) (h2 : ‖c‖ = ‖y‖) (h3 : ‖d‖ = ‖z‖)
    (h21 : inner ℝ c a = inner ℝ y x) (h31 : inner ℝ d a = inner ℝ z x)
    (h32 : inner ℝ d c = inner ℝ z y) :
    ∃ U : E ≃ₗᵢ[ℝ] E, U a = x ∧ U c = y ∧ U d = z := by
  let U := (ℝ ∙ (a-x))ᗮ.reflection
  have hu : U a = x := Submodule.reflection_sub h1
  let V := (ℝ ∙ (U c-y))ᗮ.reflection
  have hv : V (U c) = y := Submodule.reflection_sub ((U.norm_map c).trans h2)
  have hx : V x = x := reflect_fixed (by rw [← hu,U.inner_map_map,h21,hu])
  let W := (ℝ ∙ (V (U d)-z))ᗮ.reflection
  have hw : W (V (U d)) = z := Submodule.reflection_sub
    (by rw [V.norm_map,U.norm_map,h3])
  have hx' : W x = x := by
    apply reflect_fixed
    calc
      _ = inner ℝ (V (U d)) (V (U a)) := by rw [hu,hx]
      _ = _ := by rw [V.inner_map_map,U.inner_map_map,h31]
  have hy' : W y = y := by
    apply reflect_fixed
    calc
      _ = inner ℝ (V (U d)) (V (U c)) := by rw [hv]
      _ = _ := by rw [V.inner_map_map,U.inner_map_map,h32]
  refine ⟨(U.trans V).trans W,?_,?_,hw⟩
  · change W (V (U a)) = x
    rw [hu,hx,hx']
  · change W (V (U c)) = y
    rw [hv,hy']

theorem initial (h : FrameData n b k) (i : ι) : ∃ x y z, Triple n i x y z := by
  obtain ⟨U,hU⟩ := h.shape i
  let g : F → E := fun p => SteinerVolume.join (n i) (1,U.symm p)
  have hg (p : F) (hp : CornerInfo p) : shell n i (g p) := by
    rw [shell_iff (h.orig.unit _),hU,mem_preimage,tangent]
    unfold g
    rw [self_join (h.orig.unit _),split_join]
    dsimp only
    rw [U.apply_symm_apply,U.symm.norm_map]
    exact ⟨rfl,hp.1,hp.2.1⟩
  have hn : g endA ≠ g endB := by
    intro he
    have ht := congrArg (fun x => U (tangent (n i) x)) he
    simp only [g,tangent,split_join,U.apply_symm_apply] at ht
    have hq : -2*r = r := congrArg (fun p : F => p 0) ht
    linarith only [hq,rp]
  exact ⟨_,_,_,(complete_pair (h.orig.unit _) (h.shape i) (hg endA end_info.1)
    (hg endB end_info.2.1) hn).1⟩

theorem shell_dot (h : FrameData n b k) (hx : shell n i x) (hy : shell n i y)
    (hne : x ≠ y) : inner ℝ x y = 1-2*r^2 := by
  have he := (complete_pair (h.orig.unit i) (h.shape i) hx hy hne).2.1
  rw [norm_add_sq_real,hx.2,hy.2] at he
  have hr : R^2 = 1+4*r^2 := Real.sq_sqrt (by positivity)
  linarith only [he,hr]

end SteinerRigid

