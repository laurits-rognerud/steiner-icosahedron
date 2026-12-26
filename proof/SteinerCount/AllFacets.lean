module

public import SteinerCount.ChartPlane

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

variable {ι : Type*} [Fintype ι] {n : ι → E} {b : ι → ℝ} {X : Finset E}

/-- If all directions in one plane are perpendicular to a second unit
normal, the two direction spaces coincide. -/
theorem parallel_planes {a u : E} (ha : ‖a‖ = 1) (hu : ‖u‖ = 1)
    (h : ∀ w, inner ℝ a w = 0 → inner ℝ u w = 0) (w : E) :
    inner ℝ a w = 0 ↔ inner ℝ u w = 0 := by
  have he (d : E) : inner ℝ u d = inner ℝ a d * inner ℝ u a := by
    have hh := h (d - inner ℝ a d • a) (by
      rw [inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,ha]; ring)
    rw [inner_sub_right,inner_smul_right] at hh
    exact sub_eq_zero.mp hh
  have hn : inner ℝ u a ≠ 0 := by
    intro hz
    have hh := he u
    rw [real_inner_self_eq_norm_sq,hu,hz] at hh
    norm_num at hh
  rw [he w,mul_eq_zero,or_iff_left hn]

/-- At an interior point of the chart the entire supporting plane is
locally present. The isometry assumption alone suffices here. -/
theorem chart_index (h : Original n b) {g : F → E} (hg : Steiner.FacetChart (body n b) g) :
    ∃ i, range g = range (chartAt n b i) := by
  obtain ⟨hg,⟨p,hp⟩,a,c,ha,hb,he⟩ := hg
  have hx : inner ℝ a (g p) = c := by
    have hh : g p ∈ range g := mem_range_self p
    rwa [he,mem_ofPred_eq] at hh
  obtain ⟨i,hi⟩ := supporting_tight n b (x := g p) ha (show p ∈ g ⁻¹' body n b from interior_subset hp) (by
    rw [hx]; exact hb)
  obtain ⟨δ,hd,hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hdir (w : E) (hw : inner ℝ a w = 0) : inner ℝ (n i) w ≤ 0 := by
    have hc : Continuous (fun t : ℝ => g p + t • w) := by fun_prop
    have hs : ∀ᶠ t in 𝓝 (0:ℝ), g p + t • w ∈ Metric.ball (g p) δ :=
      hc.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (by
        simpa using (Metric.mem_ball_self (x := g p) hd)))
    obtain ⟨t,ht,ht'⟩ := hs.exists_gt
    have hm : g p + t • w ∈ range g := by
      rw [he,mem_ofPred_eq,inner_add_right,inner_smul_right,hx,hw,mul_zero,add_zero]
    obtain ⟨q,hq⟩ := hm
    have hq' : q ∈ Metric.ball p δ := by
      rw [Metric.mem_ball,← hg.dist_eq,hq]
      exact ht'
    have hq'' : g q ∈ body n b := hsub hq'
    rw [hq] at hq''
    have hh := hq'' i
    rw [inner_add_right,inner_smul_right,hi] at hh
    exact nonpos_of_mul_nonpos_right (by linarith only [hh]) ht
  have hboth (w : E) (hw : inner ℝ a w = 0) : inner ℝ (n i) w = 0 := by
    have hh := hdir (-w) (by rw [inner_neg_right,hw,neg_zero])
    rw [inner_neg_right] at hh
    exact le_antisymm (hdir w hw) (neg_nonpos.mp hh)
  refine ⟨i,?_⟩
  rw [he,chart_range h]
  ext y
  have hh := parallel_planes ha (h.unit i) hboth (y-g p)
  rwa [inner_sub_right,inner_sub_right,hx,hi,sub_eq_zero,sub_eq_zero] at hh

end SteinerCount

