module

public import SteinerSection.Recovery

public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerSection

variable {ι : Type*} [Fintype ι] {n : ι → E} {b d v : ι → ℝ} {i : ι}

/-- Every envelope with the original side directions is compact.
A sufficiently small translated copy fits inside the original facet. -/
theorem envelope_compact (h : Original n b) (v : ι → ℝ) (i : ι) :
    IsCompact (envelope n b v i) := by
  have hc : IsClosed (envelope n b v i) := by
    unfold envelope
    rw [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  obtain ⟨o,ho⟩ := cut_strict h.exposed (h.unit i)
  have small : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j : Sides n b i,
      inner ℝ (conormal n i j.val) o + t * offset n v i j.val < offset n b i j.val := by
    rw [eventually_all]
    intro j
    have hco : Continuous (fun t => inner ℝ (conormal n i j.val) o +
        t * offset n v i j.val) := by fun_prop
    exact hco.continuousAt.eventually (gt_mem_nhds (by simpa using ho j.val))
  obtain ⟨t,ht,hsmall⟩ := small.exists_gt
  let expand (y : F) := t⁻¹ • (y - o)
  apply ((h.face_cp i).image (show Continuous expand by unfold expand; fun_prop)).of_isClosed_subset hc
  intro x hx
  refine ⟨o + t • x,?_,?_⟩
  · rw [← original_envelope h i]
    intro j
    rw [inner_add_right, inner_smul_right]
    have hle := mul_le_mul_of_nonneg_left (hx j) ht.le
    exact (add_le_add_right hle _).trans (hsmall j).le
  · unfold expand
    rw [add_sub_cancel_left,inv_smul_smul₀ ht.ne']

/-- The estimate from (3) holds for the entire outer polygon T, even
when the actual support section has additional sides. -/
theorem envelope_comparison (h : Original n b) (hne : (envelope n b v i).Nonempty) :
    0 ≤ mixedArea n b v i ∧
    volume.real (envelope n b v i) ≤ mixedArea n b v i ^ 2 / area n b i :=
  compact_comparison h (envelope_compact h v i) hne Subset.rfl

theorem envelope_bounds (h : Original n b) (hc : IsCompact (body n d))
    (hne : (body n d).Nonempty) (i : ι) :
    let s := supports n d
    let T := envelope n b s i
    0 ≤ mixedArea n b s i ∧ volume.real (sectionAt n d i) ≤ volume.real T ∧
      volume.real T ≤ mixedArea n b s i ^ 2 / area n b i := by
  have hsub := section_subset b (h.unit i) hc hne
  have hh := envelope_comparison h ((section_nonempty (h.unit i) hc hne).mono hsub)
  exact ⟨hh.1,measureReal_mono hsub (envelope_compact h _ i).measure_lt_top.ne,hh.2⟩

end SteinerSection
