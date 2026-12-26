module

public import SteinerPilot.Bounds
public import SteinerPilot.Continuity

public section

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace SteinerPilot

variable {ι : Type*} [Fintype ι]

theorem cap_integral (f : ι → ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ j, Continuous fun p : ℝ × ℝ × ℝ => f j p.1 p.2.1 p.2.2)
    (R t c : ℝ) (hc : -R ≤ c) :
    IntervalIntegrable (chord f R t) volume (-R) c ∧
    volume.real (cap f R t c) = ∫ s in (-R)..c, chord f R t s := by
  have hm : MeasurableSet (cap f R t c) := by
    have he : cap f R t c =
        (Icc (-R) c ×ˢ Icc (-R) R) ∩ ⋂ j, {p : Pt | f j t p.1 p.2 ≤ 0} := by
      ext p; simp only [cap, sectionSet, mem_ofPred_eq, mem_prod, mem_inter_iff, mem_iInter, and_assoc]
    rw [he]
    apply (measurableSet_Icc.prod measurableSet_Icc).inter
    apply MeasurableSet.iInter
    intro j
    have hco : Continuous (fun p : Pt => f j t p.1 p.2) :=
      (hf j).comp (show Continuous (fun p : Pt => (t,p.1,p.2)) by fun_prop)
    exact (isClosed_le hco continuous_const).measurableSet
  have hfin : volume (cap f R t c) ≠ ⊤ := by
    have hsub : cap f R t c ⊆ Icc (-R) c ×ˢ Icc (-R) R := fun p hp => ⟨hp.1,hp.2.1⟩
    exact (lt_of_le_of_lt (measure_mono hsub)
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  let F : Pt → ℝ := (cap f R t c).indicator 1
  have hint : Integrable F (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hm).mpr (integrableOn_const hfin)
  have heq : (fun s : ℝ => ∫ z : ℝ, F (s,z)) = (Icc (-R) c).indicator (chord f R t) := by
    funext s
    by_cases hs : s ∈ Icc (-R) c
    · have hz : (fun z : ℝ => F (s,z)) = (sectionSet f R t s).indicator 1 := by
        funext z
        classical
        simp only [F, indicator_apply, cap, mem_ofPred_eq, hs, true_and, Pi.one_apply]
      rw [indicator_of_mem hs, hz]
      exact integral_indicator_one (section_meas f hf R t s)
    · have hz : (fun z : ℝ => F (s,z)) = 0 := by
        funext z
        exact indicator_of_notMem (fun h => hs h.1) _
      rw [indicator_of_notMem hs, hz]
      simp
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hc,
      ← integrable_indicator_iff measurableSet_Icc, ← heq]
    exact hint.integral_prod_left
  · rw [← integral_indicator_one hm, Measure.volume_eq_prod,
        integral_prod F hint, heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le hc]

end SteinerPilot
