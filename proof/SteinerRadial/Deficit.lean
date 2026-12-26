module

public import SteinerRadial.Cover
public import SteinerRadial.Fubini
public import SteinerSpread.Union
public import Steiner.Constants

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

variable {ι : Type*} [Fintype ι] {n : ι → E} {d : ι → ℝ} {H : ℝ}

/-- Sum over the original list of requested planes. An inactive plane has
an empty requested section even when its true support section is nonempty. -/
def contribution (n : ι → E) (d : ι → ℝ) (H : ℝ) (i : ι) : ℝ :=
  flux H (d i) (face n d i)

/-- The estimate retains the whole volume of Q outside the ball as slack.
Repeated constraints and arbitrary positive distances are allowed. -/
theorem clipped_bound (hH : 0 ≤ H) (hn : ∀ i, ‖n i‖ = 1) (hd : ∀ i, 0 < d i)
    (hc : IsCompact (body n d)) :
    4*Real.pi*H^3/3 ≤ volume.real (body n d ∩ Metric.closedBall 0 H) +
      ∑ i, contribution n d H i := by
  let B := Metric.closedBall (0:E) H
  let T (i : ι) := sector (n i) H (d i) (face n d i)
  have hk (i : ι) : IsCompact (T i) :=
    sector_compact _ H (hd i) (face_compact hc i (hn i))
  have sub : B ⊆ (body n d ∩ B) ∪ ⋃ i, T i := by
    intro x hx
    by_cases h : x ∈ body n d
    · exact Or.inl ⟨h,hx⟩
    · exact Or.inr (radial_cover H hn hd ⟨hx,h⟩)
  have hm := measureReal_mono (μ := volume) sub
    ((hc.inter_right Metric.isClosed_closedBall).union (isCompact_iUnion hk)).measure_lt_top.ne
  rw [← SteinerSpread.ballVol hH]
  refine hm.trans ((measureReal_union_le _ _).trans (add_le_add_right ?_ _))
  refine (measureReal_iUnion_fintype_le T).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (sector_volume (n i) hH (hd i) (face_compact hc i (hn i))).le

theorem radial_bound (hH : 0 ≤ H) (hn : ∀ i, ‖n i‖ = 1) (hd : ∀ i, 0 < d i)
    (hc : IsCompact (body n d)) :
    4*Real.pi*H^3/3 ≤ volume.real (body n d) + ∑ i, contribution n d H i :=
  (clipped_bound hH hn hd hc).trans (add_le_add_left
    (measureReal_mono inter_subset_left hc.measure_lt_top.ne) _)

/-- Equation (6) for the draft's radius, with all geometric inputs explicit. -/
theorem equation_six (hn : ∀ i, ‖n i‖ = 1) (hd : ∀ i, 0 < d i)
    (hc : IsCompact (body n d)) :
    Steiner.ball - volume.real (body n d) ≤
      ∑ i, ∫ y in face n d i, J Steiner.R (d i) y := by
  rw [sub_le_iff_le_add',Steiner.ball]
  exact radial_bound (by unfold Steiner.R; positivity) hn hd hc

end SteinerRadial

