module

public import SteinerVolume.Frame

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
namespace SteinerVolume

abbrev Pt := ℝ × ℝ

/-- Slice inside a fixed disk, measured in the orthonormal plane frame. -/
def sectionSet {ι : Type*} (f : ι → ℝ → ℝ → F → ℝ) (R t s : ℝ) : Set F :=
  {z | z ∈ Metric.closedBall (0 : F) R ∧ ∀ j, f j t s z ≤ 0}

def chord {ι : Type*} (f : ι → ℝ → ℝ → F → ℝ) (R t s : ℝ) : ℝ :=
  volume.real (sectionSet f R t s)

def cap {κ : Type*} (f : κ → ℝ → ℝ → F → ℝ) (R t c : ℝ) : Set (ℝ × F) :=
  {p | p.1 ∈ Icc (-R) c ∧ p.2 ∈ sectionSet f R t p.1}

variable {ι : Type*} [Fintype ι]

theorem section_meas (f : ι → ℝ → ℝ → F → ℝ)
    (hf : ∀ j, Continuous fun p : ℝ × ℝ × F => f j p.1 p.2.1 p.2.2)
    (R t s : ℝ) : MeasurableSet (sectionSet f R t s) := by
  have he : sectionSet f R t s = Metric.closedBall (0 : F) R ∩ ⋂ j, {z | f j t s z ≤ 0} := by
    ext; simp [sectionSet]
  rw [he]
  apply measurableSet_closedBall.inter
  apply MeasurableSet.iInter
  intro j
  have h : Continuous (fun z => f j t s z) :=
    (hf j).comp (show Continuous (fun z : F => (t,s,z)) by fun_prop)
  exact (isClosed_le h continuous_const).measurableSet

theorem chord_cont (f : ι → ℝ → ℝ → F → ℝ)
    (hf : ∀ j, Continuous fun p : ℝ × ℝ × F => f j p.1 p.2.1 p.2.2)
    (R b : ℝ) (hnull : ∀ j, ∀ᵐ z : F, f j 0 b z ≠ 0) :
    ContinuousAt (fun p : Pt => chord f R p.1 p.2) (0,b) := by
  let Y : Pt → F → ℝ := fun p => (sectionSet f R p.1 p.2).indicator 1
  let bd : F → ℝ := (Metric.closedBall (0 : F) R).indicator 1
  have he : (fun p : Pt => chord f R p.1 p.2) =
      (fun p : Pt => ∫ z : F, Y p z) := by
    ext p
    exact (integral_indicator_one (μ := volume) (section_meas f hf R p.1 p.2)).symm
  rw [he]
  apply MeasureTheory.continuousAt_of_dominated (F := Y) (bound := bd)
  · exact Eventually.of_forall fun p =>
      (stronglyMeasurable_const.indicator (section_meas f hf R p.1 p.2)).aestronglyMeasurable
  · refine Eventually.of_forall fun p => Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ sectionSet f R p.1 p.2
    · simp [Y, bd, hz, hz.1]
    · by_cases hw : z ∈ Metric.closedBall (0 : F) R <;> simp [Y, bd, hz, hw]
  · exact (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall (0 : F) R).measure_lt_top.ne)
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
    apply (continuousAt_const (y := Y (0,b) z)).congr_of_eventuallyEq
    filter_upwards [hst] with p hp
    have hmem : z ∈ sectionSet f R p.1 p.2 ↔ z ∈ sectionSet f R 0 b := by
      simp only [sectionSet, mem_ofPred_eq, hp]
    classical
    simp only [Y, Set.indicator_apply, hmem]

theorem cap_integral (f : ι → ℝ → ℝ → F → ℝ)
    (hf : ∀ j, Continuous fun p : ℝ × ℝ × F => f j p.1 p.2.1 p.2.2)
    (R t c : ℝ) (hc : -R ≤ c) :
    IntervalIntegrable (chord f R t) volume (-R) c ∧
    volume.real (cap f R t c) = ∫ s in (-R)..c, chord f R t s := by
  have hm : MeasurableSet (cap f R t c) := by
    have he : cap f R t c =
        (Icc (-R) c ×ˢ Metric.closedBall (0 : F) R) ∩ ⋂ j, {p : (ℝ × F) | f j t p.1 p.2 ≤ 0} := by
      ext p; simp only [cap, sectionSet, mem_ofPred_eq, mem_prod, mem_inter_iff, mem_iInter, and_assoc]
    rw [he]
    apply (measurableSet_Icc.prod measurableSet_closedBall).inter
    apply MeasurableSet.iInter
    intro j
    have hco : Continuous (fun p : (ℝ × F) => f j t p.1 p.2) :=
      (hf j).comp (show Continuous (fun p : (ℝ × F) => (t,p.1,p.2)) by fun_prop)
    exact (isClosed_le hco continuous_const).measurableSet
  have hfin : volume (cap f R t c) ≠ ⊤ := by
    have hsub : cap f R t c ⊆ Icc (-R) c ×ˢ Metric.closedBall (0 : F) R := fun p hp => ⟨hp.1,hp.2.1⟩
    exact (lt_of_le_of_lt (measure_mono hsub)
      (isCompact_Icc.prod (isCompact_closedBall (0 : F) R)).measure_lt_top).ne
  let Y : (ℝ × F) → ℝ := (cap f R t c).indicator 1
  have hint : Integrable Y (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hm).mpr (integrableOn_const hfin)
  have heq : (fun s : ℝ => ∫ z : F, Y (s,z)) = (Icc (-R) c).indicator (chord f R t) := by
    funext s
    by_cases hs : s ∈ Icc (-R) c
    · have hz : (fun z : F => Y (s,z)) = (sectionSet f R t s).indicator 1 := by
        funext z
        classical
        simp only [Y, indicator_apply, cap, mem_ofPred_eq, hs, true_and, Pi.one_apply]
      rw [indicator_of_mem hs, hz]
      exact integral_indicator_one (section_meas f hf R t s)
    · have hz : (fun z : F => Y (s,z)) = 0 := by
        funext z
        exact indicator_of_notMem (fun h => hs h.1) _
      rw [indicator_of_notMem hs, hz]
      simp
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hc,
      ← integrable_indicator_iff measurableSet_Icc, ← heq]
    exact hint.integral_prod_left
  · rw [← integral_indicator_one hm, Measure.volume_eq_prod,
        integral_prod Y hint, heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le hc]

end SteinerVolume
