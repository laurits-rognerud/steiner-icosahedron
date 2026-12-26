module

public import SteinerPilot.Base

public section

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace SteinerPilot

variable {ι : Type*} [Fintype ι]

theorem section_meas (f : ι → ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ j, Continuous fun p : ℝ × ℝ × ℝ => f j p.1 p.2.1 p.2.2)
    (R t s : ℝ) : MeasurableSet (sectionSet f R t s) := by
  have he : sectionSet f R t s = Icc (-R) R ∩ ⋂ j, {z | f j t s z ≤ 0} := by
    ext; simp [sectionSet]
  rw [he]
  apply measurableSet_Icc.inter
  apply MeasurableSet.iInter
  intro j
  have h : Continuous (fun z => f j t s z) :=
    (hf j).comp (show Continuous (fun z : ℝ => (t,s,z)) by fun_prop)
  exact (isClosed_le h continuous_const).measurableSet

theorem chord_cont (f : ι → ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ j, Continuous fun p : ℝ × ℝ × ℝ => f j p.1 p.2.1 p.2.2)
    (R b : ℝ) (hnull : ∀ j, ∀ᵐ z : ℝ, f j 0 b z ≠ 0) :
    ContinuousAt (fun p : Pt => chord f R p.1 p.2) (0,b) := by
  let F : Pt → ℝ → ℝ := fun p => (sectionSet f R p.1 p.2).indicator 1
  let bd : ℝ → ℝ := (Icc (-R) R).indicator 1
  have he : (fun p : Pt => chord f R p.1 p.2) =
      (fun p : Pt => ∫ z : ℝ, F p z) := by
    ext p
    exact (integral_indicator_one (μ := volume) (section_meas f hf R p.1 p.2)).symm
  rw [he]
  apply MeasureTheory.continuousAt_of_dominated (F := F) (bound := bd)
  · exact Eventually.of_forall fun p =>
      (stronglyMeasurable_const.indicator (section_meas f hf R p.1 p.2)).aestronglyMeasurable
  · refine Eventually.of_forall fun p => Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ sectionSet f R p.1 p.2
    · simp [F, bd, hz, hz.1]
    · by_cases hw : z ∈ Icc (-R) R <;> simp [F, bd, hz, hw]
  · exact (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  · filter_upwards [ae_all_iff.mpr hnull] with z hz
    have hst : ∀ᶠ p : Pt in 𝓝 ((0,b) : Pt),
        ∀ j, (f j p.1 p.2 z ≤ 0 ↔ f j 0 b z ≤ 0) := by
      rw [eventually_all]
      intro j
      have hh : ContinuousAt (fun p : Pt => f j p.1 p.2 z) (0,b) :=
        ((hf j).comp (show Continuous (fun p : Pt => (p.1,p.2,z)) by fun_prop)).continuousAt
      rcases lt_or_gt_of_ne (hz j) with hj | hj
      · filter_upwards [hh.eventually (gt_mem_nhds hj)] with p hp
        exact iff_of_true (le_of_lt hp) hj.le
      · filter_upwards [hh.eventually (lt_mem_nhds hj)] with p hp
        exact iff_of_false (not_le.mpr hp) (not_le.mpr hj)
    apply (continuousAt_const (y := F (0,b) z)).congr_of_eventuallyEq
    filter_upwards [hst] with p hp
    have hmem : z ∈ sectionSet f R p.1 p.2 ↔ z ∈ sectionSet f R 0 b := by
      simp only [sectionSet, mem_ofPred_eq, hp]
    classical
    simp only [F, Set.indicator_apply, hmem]

end SteinerPilot
