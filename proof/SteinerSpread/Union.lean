module

public import SteinerSpread.Cap
public import SteinerVolume.Body

public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Classical
noncomputable section
namespace SteinerSpread

theorem cap_nonneg {H t : ℝ} (hH : 0 ≤ H) (ht : 0 ≤ t) : 0 ≤ capVol H t := by
  unfold capVol
  positivity

/-- For a plane beyond the ball the cap is empty, and the polynomial
remains a valid upper bound. -/
theorem cap_le {n : E} (hn : ‖n‖ = 1) {H t : ℝ} (hH : 0 ≤ H) (ht : 0 ≤ t) :
    volume.real (capSet n H t) ≤ capVol H t := by
  rcases le_or_gt t H with h|h
  · exact (cap_formula hn ht h).le
  have he : capSet n H t = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨hx,htx⟩
    have h1 : ‖x‖ ≤ H := by simpa [Metric.mem_closedBall] using hx
    have h2 : inner ℝ n x ≤ ‖x‖ := by simpa [hn] using real_inner_le_norm n x
    exact h.not_ge ((show t ≤ inner ℝ n x from htx).trans (h2.trans h1))
  rw [he, measureReal_empty]
  exact cap_nonneg hH ht

variable {ι : Type*} {n : ι → E} {d : ι → ℝ}

theorem ball_cover (n : ι → E) (d : ι → ℝ) (H : ℝ) :
    Metric.closedBall (0:E) H ⊆ body n d ∪ ⋃ i, capSet (n i) H (d i) := by
  intro x hx
  by_cases h : x ∈ body n d
  · exact Or.inl h
  · have hex : ∃ i, ¬ inner ℝ (n i) x ≤ d i := not_forall.mp h
    obtain ⟨i,hi⟩ := hex
    exact Or.inr (mem_iUnion.mpr ⟨i,hx,(not_le.mp hi).le⟩)

/-- No disjointness hypothesis. Overlaps and boundary points may be
charged repeatedly, which only weakens the volume lower bound. -/
theorem cap_lower [Fintype ι] (hn : ∀ i, ‖n i‖ = 1) (hc : IsCompact (body n d))
    (hd : ∀ i, 0 ≤ d i) {H : ℝ} (hH : 0 ≤ H) :
    4 * Real.pi * H^3/3 - ∑ i, capVol H (d i) ≤ volume.real (body n d) := by
  have hu := isCompact_iUnion (fun i => cap_compact (n i) H (d i))
  have h := measureReal_mono (μ := volume) (ball_cover n d H)
    (hc.union hu).measure_lt_top.ne
  rw [ballVol hH] at h
  apply sub_le_iff_le_add.mpr
  refine h.trans ((measureReal_union_le _ _).trans (add_le_add_right ?_ _))
  exact (measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum fun i _ => cap_le (hn i) hH (hd i))

end SteinerSpread
