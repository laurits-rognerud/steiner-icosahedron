module

public import SteinerRadial.Continuity
public import SteinerRadial.Rescale

public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

variable {H t r : ℝ} {A B : Set F}

/-- Equality of the weighted integrals forces equality of the intersection
areas at every interior radius. -/
theorem Dominated.equal_cuts (h : Dominated A B) (hH : 0 ≤ H) (ht : 0 < t)
    (ha : IsCompact A) (hb : IsCompact B) (he : flux H t A = flux H t B)
    (hr : 0 < r) (hr' : r < Y H t) : cutArea A r = cutArea B r := by
  have h1 := (Real.lt_sqrt hr.le).mp hr'
  have hlo : t < reach t r := Real.lt_sqrt_of_sq_lt
    (lt_add_of_pos_right _ (sq_pos_of_pos hr))
  have hhi : reach t r < H := (Real.sqrt_lt (by positivity) hH).mpr (by linarith)
  have hp := reach_pos ht r
  let s := H*t / reach t r
  have hl : t < s := (lt_div_iff₀ hp).mpr (by
    rw [mul_comm t]; exact mul_lt_mul_of_pos_right hhi ht)
  have hH' := hp.trans hhi
  have hu : s < H := (div_lt_iff₀ hp).mpr (mul_lt_mul_of_pos_left hlo hH')
  have hs : Y (H*t/s) t = r := by
    have hv : H*t/s = reach t r := by unfold s; field_simp
    rw [hv,reach_radius t hr.le]
  have he' := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae (h.equal_ae hH ht ha hb he))
    isOpen_Ioo (slice_cont H ht ha) (slice_cont H ht hb) (show s ∈ Ioo t H from ⟨hl,hu⟩)
  simp only [sliceArea,row_inter H ht hl.le hu.le,hs] at he'
  exact mul_left_cancel₀ (pow_pos (div_pos (ht.trans hl) ht) 2).ne' he'

theorem disk_subset_of_cut (ha : IsCompact A) (hr : 0 < r)
    (he : cutArea A r = volume.real (disk r)) : disk r ⊆ A := by
  have hs : Metric.ball (0:F) r ⊆ A := by
    intro y hy
    by_contra hy'
    have ho : IsOpen (Metric.ball (0:F) r ∩ Aᶜ) :=
      Metric.isOpen_ball.inter ha.isClosed.isOpen_compl
    have hsub : Metric.ball (0:F) r ∩ Aᶜ ⊆ disk r \ (A ∩ disk r) :=
      fun _ h => ⟨Metric.ball_subset_closedBall h.1,fun h' => h.2 h'.1⟩
    have hp : 0 < volume.real (disk r \ (A ∩ disk r)) :=
      ENNReal.toReal_pos ((ho.measure_pos volume ⟨y,hy,hy'⟩).trans_le (measure_mono hsub)).ne'
        (measure_ne_top_of_subset sdiff_subset (disk_compact r).measure_lt_top.ne)
    rw [measureReal_sdiff inter_subset_right (ha.inter (disk_compact r)).measurableSet
      (disk_compact r).measure_lt_top.ne,← he,cutArea,sub_self] at hp
    exact lt_irrefl _ hp
  rw [disk,← closure_ball _ hr.ne']
  exact closure_minimal hs ha.isClosed

theorem Dominated.contains (h : Dominated A B) (hH : 0 ≤ H) (ht : 0 < t)
    (ha : IsCompact A) (hb : IsCompact B) (he : flux H t A = flux H t B)
    (hr : 0 < r) (hr' : r < Y H t) (hs : disk r ⊆ B) : disk r ⊆ A := by
  apply disk_subset_of_cut ha hr
  rw [h.equal_cuts hH ht ha hb he hr hr',cutArea,inter_eq_self_of_subset_right hs]

end SteinerRadial

