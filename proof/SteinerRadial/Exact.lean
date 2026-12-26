module

public import SteinerRadial.Null

public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

variable {ι : Type*} {n : ι → E} {b d : ι → ℝ} {H : ℝ}

theorem distinct_normals (hs : Exposed n b) : Function.Injective n := by
  intro i j he
  by_contra h
  obtain ⟨x,hx,hi⟩ := hs i
  obtain ⟨y,hy,hj⟩ := hs j
  have ha := hi j (Ne.symm h)
  have hb := hj i h
  rw [he] at hx hb
  exact (hx ▸ ha : b i < b j).not_ge (hy ▸ hb : b j < b i).le

variable [Fintype ι]

theorem union_patches (H : ℝ) (hn : ∀ i, ‖n i‖ = 1) (hd : ∀ i, 0 < d i) :
    body n d ∪ Metric.closedBall 0 H = body n d ∪ ⋃ i, patch n d H i := by
  apply Set.Subset.antisymm
  · rintro x (hx|hx)
    · exact Or.inl hx
    · by_cases h : x ∈ body n d
      · exact Or.inl h
      · exact Or.inr (radial_cover H hn hd ⟨hx,h⟩)
  · rintro x (hx|hx)
    · exact Or.inl hx
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact Or.inr (by simpa [Metric.mem_closedBall] using ((sector_iff (hd i)).mp hi).1)

/-- No volume is lost in the radial decomposition if the original normals
are distinct. The positive part of the weight measures the ball outside Q. -/
theorem union_volume (hH : 0 ≤ H) (hn : ∀ i, ‖n i‖ = 1) (hd : ∀ i, 0 < d i)
    (hc : IsCompact (body n d)) (hi : Function.Injective n) :
    volume.real (body n d ∪ Metric.closedBall 0 H) =
      volume.real (body n d) + ∑ i, contribution n d H i := by
  let T := patch n d H
  have hk (i : ι) : IsCompact (T i) :=
    sector_compact _ H (hd i) (face_compact hc i (hn i))
  have hu := isCompact_iUnion hk
  have hh : AEDisjoint volume (body n d) (⋃ i, T i) :=
    AEDisjoint.iUnion_right_iff.mpr fun i => body_patch_null (hn i) (hd i)
  have hsum : volume.real (⋃ i, T i) = ∑ i, volume.real (T i) := by
    have h := measureReal_biUnion_finset₀ (μ := volume) (s := Finset.univ) (f := T)
      (fun i _ j _ he => patches_null hn hd (hi.ne he))
      (fun i _ => (hk i).measurableSet.nullMeasurableSet)
      (fun i _ => (hk i).measure_lt_top.ne)
    simpa using h
  rw [union_patches H hn hd,measureReal_union₀ hu.measurableSet.nullMeasurableSet hh
    hc.measure_lt_top.ne hu.measure_lt_top.ne,hsum]
  exact congrArg (volume.real (body n d) + ·) (Finset.sum_congr rfl fun i _ =>
    sector_volume (n i) hH (hd i) (face_compact hc i (hn i)))

theorem exact_deficit (hH : 0 ≤ H) (hn : ∀ i, ‖n i‖ = 1) (hd : ∀ i, 0 < d i)
    (hc : IsCompact (body n d)) (hi : Function.Injective n) :
    4*Real.pi*H^3/3 + volume.real (body n d \ Metric.closedBall 0 H) =
      volume.real (body n d) + ∑ i, contribution n d H i := by
  rw [← union_volume hH hn hd hc hi,← SteinerSpread.ballVol hH]
  have he : (body n d ∪ Metric.closedBall 0 H) =
      Metric.closedBall 0 H ∪ (body n d \ Metric.closedBall 0 H) := by
    ext x
    simp only [mem_union,Set.mem_sdiff]
    tauto
  rw [he,measureReal_union (disjoint_left.mpr fun _ h hx => hx.2 h)
    (hc.measurableSet.diff measurableSet_closedBall)
    (isCompact_closedBall _ _).measure_lt_top.ne
    (measure_ne_top_of_subset sdiff_subset hc.measure_lt_top.ne)]

end SteinerRadial

