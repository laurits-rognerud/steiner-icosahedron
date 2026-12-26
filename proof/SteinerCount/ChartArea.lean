module

public import SteinerTriangle

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

/-- A surjective isometry of the coordinate plane, based at its value
at zero, is a linear isometry by polarization. -/
theorem chart_linear {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {g : G → G} (hg : Isometry g) (hs : Function.Surjective g) :
    ∃ U : G ≃ₗᵢ[ℝ] G, ∀ x, g x = g 0 + U x := by
  let f (x : G) := g x - g 0
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := hs (y + g 0)
    exact ⟨x,by unfold f; rw [hx,add_sub_cancel_right]⟩
  have hn (x : G) : ‖f x‖ = ‖x‖ := by
    unfold f
    rw [← dist_eq_norm,hg.dist_eq,dist_zero_right]
  have hi (x y : G) : inner ℝ (f x) (f y) = inner ℝ x y := by
    have he : ‖f x - f y‖ = ‖x-y‖ := by
      unfold f
      rw [sub_sub_sub_cancel_right,← dist_eq_norm,hg.dist_eq,dist_eq_norm]
    have h := congrArg (fun t : ℝ => t^2) he
    change ‖f x - f y‖^2 = ‖x - y‖^2 at h
    rw [norm_sub_sq_real (f x) (f y),norm_sub_sq_real x y,hn,hn] at h
    linarith only [h]
  let L : G →ₗᵢ[ℝ] G :=
    { toFun := f
      map_add' := by
        intro x y
        apply ext_inner_right ℝ
        intro z
        obtain ⟨w,rfl⟩ := hf z
        simp only [inner_add_left,hi]
      map_smul' := by
        intro t x
        apply ext_inner_right ℝ
        intro z
        obtain ⟨w,rfl⟩ := hf z
        simp only [RingHom.id_apply,real_inner_smul_left,hi]
      norm_map' := hn }
  refine ⟨LinearIsometryEquiv.ofSurjective L hf,fun x => ?_⟩
  change g x = g 0 + (g x - g 0)
  abel

theorem chart_area {P : Set E} (hp : IsClosed P) {f g : F → E} (hf : Isometry f)
    (hg : Isometry g) (he : range f = range g) :
    volume.real (f ⁻¹' P) = volume.real (g ⁻¹' P) := by
  have h (x : F) : ∃ y, g y = f x := by
    change f x ∈ range g
    rw [← he]
    exact mem_range_self x
  choose u hu using h
  have hi : Isometry u := by
    intro x y
    rw [← hg.edist_eq,hu,hu,hf.edist_eq]
  have hs : Function.Surjective u := by
    intro y
    obtain ⟨x,hx⟩ := show g y ∈ range f from he.symm ▸ (mem_range_self y : g y ∈ range g)
    exact ⟨x,hg.injective ((hu x).trans hx)⟩
  obtain ⟨U,hU⟩ := chart_linear hi hs
  have hpre : f ⁻¹' P = U ⁻¹' ((fun y => u 0 + y) ⁻¹' (g ⁻¹' P)) := by
    ext x
    simp only [mem_preimage,← hU,hu]
  have hcl : IsClosed ((fun y => u 0 + y) ⁻¹' (g ⁻¹' P)) :=
    (hp.preimage hg.continuous).preimage (by fun_prop)
  rw [hpre,U.measurePreserving.measureReal_preimage hcl.measurableSet.nullMeasurableSet,
    measureReal_def,measureReal_def,measure_preimage_add]

end SteinerCount

