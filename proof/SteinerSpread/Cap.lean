module

public import SteinerVolume.Frame
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Classical
noncomputable section
namespace SteinerSpread

/-- The closed spherical cap in physical three-space. -/
def capSet (n : E) (H t : ℝ) : Set E :=
  Metric.closedBall 0 H ∩ {x | t ≤ inner ℝ n x}

/-- Polynomial for the volume of a cap at signed distance t. -/
def capVol (H t : ℝ) := Real.pi * (H-t)^2 * (2*H+t) / 3

theorem cap_compact (n : E) (H t : ℝ) : IsCompact (capSet n H t) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))

theorem ballVol {H : ℝ} (hH : 0 ≤ H) :
    volume.real (Metric.closedBall (0 : E) H) = 4 * Real.pi * H^3 / 3 := by
  rw [measureReal_def,EuclideanSpace.volume_closedBall_fin_three,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hH,ENNReal.toReal_ofReal (by positivity)]
  ring

theorem diskVol {u : ℝ} (hu : 0 ≤ u) :
    volume.real (Metric.closedBall (0 : F) (Real.sqrt u)) = Real.pi * u := by
  rw [measureReal_def,EuclideanSpace.volume_closedBall_fin_two,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (Real.sqrt_nonneg u),
    Real.sq_sqrt hu,ENNReal.toReal_ofReal Real.pi_pos.le,mul_comm]

theorem norm_join (n : E) (s : ℝ) (z : F) :
    ‖SteinerVolume.join n (s,z)‖^2 = s^2 + ‖z‖^2 := by
  rw [SteinerVolume.join,LinearIsometryEquiv.norm_map,WithLp.prod_norm_sq_eq_of_L2]
  change ‖s‖^2 + ‖z‖^2 = _
  rw [Real.norm_eq_abs,sq_abs]

theorem cap_slice {n : E} (hn : ‖n‖ = 1) {t H : ℝ} (ht : 0 ≤ t) (hH : t ≤ H)
    (s : ℝ) (z : F) :
    SteinerVolume.join n (s,z) ∈ capSet n H t ↔
    s ∈ Icc t H ∧ z ∈ Metric.closedBall (0:F) (Real.sqrt (H^2-s^2)) := by
  simp only [capSet, mem_inter_iff,mem_ofPred_eq,Metric.mem_closedBall,dist_zero_right,
    self_join hn,mem_Icc]
  rw [← sq_le_sq₀ (norm_nonneg _) (ht.trans hH),norm_join]
  constructor
  · rintro ⟨h,hs⟩
    have hsH : s ≤ H := (sq_le_sq₀ (ht.trans hs) (ht.trans hH)).mp
      (by linarith [sq_nonneg ‖z‖])
    exact ⟨⟨hs,hsH⟩,Real.le_sqrt_of_sq_le (by linarith)⟩
  · rintro ⟨⟨h1,h2⟩,hz⟩
    have h : 0 ≤ H^2-s^2 :=
      sub_nonneg.mpr ((sq_le_sq₀ (ht.trans h1) (ht.trans hH)).mpr h2)
    exact ⟨by linarith [(Real.le_sqrt (norm_nonneg z) h).mp hz],h1⟩

theorem cap_integral (H t : ℝ) :
    (∫ s in t..H, Real.pi * (H^2 - s^2)) = capVol H t := by
  let G (s : ℝ) := Real.pi * (H^2 * s - s^3/3)
  have hd (s : ℝ) : HasDerivAt G (Real.pi * (H^2-s^2)) s := by
    have h := (((hasDerivAt_id' s).const_mul (H^2)).fun_sub
      (((hasDerivAt_id' s).fun_pow 3).div_const 3)).const_mul Real.pi
    convert h using 1
    norm_num
  have hc : Continuous (fun s : ℝ => Real.pi * (H^2-s^2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable _ _)]
  unfold G capVol
  ring

/-- Fubini in the normal frame followed by an exact polynomial integral. -/
theorem cap_formula {n : E} (hn : ‖n‖ = 1) {t H : ℝ} (ht : 0 ≤ t) (hH : t ≤ H) :
    volume.real (capSet n H t) = capVol H t := by
  let C := SteinerVolume.join n ⁻¹' capSet n H t
  have hm : MeasurableSet C :=
    (join_preserving n).measurable (cap_compact n H t).measurableSet
  have hfin : volume C ≠ ⊤ := by
    unfold C
    rw [(join_preserving n).measure_preimage (cap_compact n H t).measurableSet.nullMeasurableSet]
    exact (cap_compact n H t).measure_lt_top.ne
  let Y : ℝ × F → ℝ := C.indicator 1
  have hint : Integrable Y (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hm).mpr (integrableOn_const hfin)
  have he : (fun s : ℝ => ∫ z : F, Y (s,z)) =
      (Icc t H).indicator (fun s => Real.pi * (H^2 - s^2)) := by
    funext s
    by_cases hs : s ∈ Icc t H
    · have hz : (fun z : F => Y (s,z)) =
          (Metric.closedBall (0:F) (Real.sqrt (H^2-s^2))).indicator 1 := by
        funext z
        simp only [Y,C,indicator_apply,mem_preimage,cap_slice hn ht hH,hs,true_and,
          Pi.one_apply]
      have hpos : 0 ≤ H^2-s^2 :=
        sub_nonneg.mpr ((sq_le_sq₀ (ht.trans hs.1) (ht.trans hH)).mpr hs.2)
      rw [indicator_of_mem hs,hz,integral_indicator_one measurableSet_closedBall,diskVol hpos]
    · have hz : (fun z : F => Y (s,z)) = 0 := by
        funext z
        simp [Y,C,cap_slice hn ht hH,hs]
      rw [indicator_of_notMem hs,hz]
      simp
  rw [← (join_preserving n).measureReal_preimage
    (cap_compact n H t).measurableSet.nullMeasurableSet]
  change volume.real C = _
  rw [← integral_indicator_one hm, Measure.volume_eq_prod,integral_prod Y hint,he,
    integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hH,cap_integral]

end SteinerSpread
