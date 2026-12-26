module

public import SteinerRadial.Layers

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

/-- The ordinary area cut out by a centered closed disk. -/
def cutArea (D : Set F) (r : ℝ) : ℝ := volume.real (D ∩ disk r)

variable {H t r u : ℝ} {D : Set F}

theorem cut_increment (hc : IsCompact D) (hr : 0 ≤ r) (hu : r ≤ u) :
    0 ≤ cutArea D u - cutArea D r ∧
    cutArea D u - cutArea D r ≤ Real.pi*u^2 - Real.pi*r^2 := by
  have hsub : disk r ⊆ disk u := Metric.closedBall_subset_closedBall hu
  have hs : D ∩ disk r ⊆ D ∩ disk u := inter_subset_inter_right D hsub
  have hu' : volume (disk u) ≠ ⊤ := (disk_compact u).measure_lt_top.ne
  have hm := (hc.inter (disk_compact r)).measurableSet
  have hf : volume (D ∩ disk u) ≠ ⊤ := (hc.inter (disk_compact u)).measure_lt_top.ne
  unfold cutArea
  rw [← measureReal_sdiff hs hm hf,← disk_area hr,← disk_area (hr.trans hu),
    ← measureReal_sdiff hsub (disk_compact r).measurableSet hu']
  refine ⟨measureReal_nonneg,measureReal_mono ?_ (measure_ne_top_of_subset sdiff_subset hu')⟩
  exact fun _ h => ⟨h.1.2,fun h' => h.2 ⟨h.1.1,h'⟩⟩

theorem cut_dist (hc : IsCompact D) (hr : 0 ≤ r) (hu : 0 ≤ u) :
    dist (cutArea D u) (cutArea D r) ≤ dist (Real.pi*u^2) (Real.pi*r^2) := by
  rcases le_total r u with h|h
  · have he := cut_increment hc hr h
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg he.1,abs_of_nonneg (he.1.trans he.2)]
    exact he.2
  · have he := cut_increment hc hu h
    rw [dist_comm,dist_comm (Real.pi*u^2),Real.dist_eq,Real.dist_eq,
      abs_of_nonneg he.1,abs_of_nonneg (he.1.trans he.2)]
    exact he.2

theorem cut_cont (hc : IsCompact D) : ContinuousOn (cutArea D) (Ici 0) := by
  intro r hr
  have ht : Tendsto (fun u : ℝ => Real.pi*u^2) (𝓝[Ici 0] r) (𝓝 (Real.pi*r^2)) :=
    (show Continuous fun u : ℝ => Real.pi*u^2 by fun_prop).continuousWithinAt
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_iff_dist_tendsto_zero.mp ht)
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact cut_dist hc hr hu

theorem slice_cont (H : ℝ) (ht : 0 < t) (hc : IsCompact D) :
    ContinuousOn (sliceArea H t D) (Ioo t H) := by
  have h0 : ∀ s ∈ Ioo t H, s ≠ 0 := fun _ hs => (ht.trans hs.1).ne'
  have hr : ContinuousOn (fun s => Y (H*t/s) t) (Ioo t H) := by
    unfold Y
    fun_prop (disch := exact h0 _ ‹_›)
  have hg := (cut_cont hc).comp hr (fun _ _ => Real.sqrt_nonneg _)
  have hf : ContinuousOn (fun s : ℝ => (s/t)^2) (Ioo t H) := by fun_prop
  refine (hf.mul hg).congr ?_
  intro s hs
  simp only [sliceArea,row_inter H ht hs.1.le hs.2.le,Pi.mul_apply,Function.comp_apply,cutArea]

end SteinerRadial

