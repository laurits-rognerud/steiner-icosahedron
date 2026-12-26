module

public import SteinerScalar.Support

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

variable {ι : Type*} [Fintype ι] {n : ι → E} {b : ι → ℝ}

/-- Only the original edge lengths are used. The comparison body's
edge graph is allowed to change. -/
theorem mixed_continuous (n : ι → E) (b : ι → ℝ) (i : ι) :
    Continuous (fun v => mixedArea n b v i) := by
  unfold mixedArea offset
  fun_prop

theorem radius_continuous (h : Candidate n b (slack (Fintype.card ι))) (i : ι) :
    ContinuousOn (fun d => modelRadius n b d i) (band ι) := by
  have hs := supports_continuous h
  have hm := (mixed_continuous n b i).comp_continuousOn hs
  have hi := (continuousOn_pi.mp hs) i
  unfold modelRadius radius
  have hm' : ContinuousOn (fun d : ι → ℝ =>
      (supports n d i * mixedArea n b (supports n d) i) /
        (d i * scaledArea (area n b i) * modelZ n b i)) (band ι) := by
    apply ContinuousOn.div
    · exact hi.mul hm
    · fun_prop
    · intro d hd
      exact (mul_pos (mul_pos (band_pos hd i) (strengthened_five h i).2.2.1)
        (modelZ_pos n b i)).ne'
  have ht : Continuous (fun d : ι → ℝ => Real.sqrt (R^2 - d i ^ 2)) := by fun_prop
  exact (show Continuous (fun p : ℝ × ℝ => min p.1 p.2) by fun_prop).comp_continuousOn
    (ht.continuousOn.prodMk hm')

/-- The three pieces in equation (9) written as a continuous clamp. -/
def discount (u : ℝ) : ℝ := min (3/50) (max 0 (3/5 * (1/4 - u)))

theorem discount_mem (u : ℝ) : discount u ∈ Icc (0:ℝ) (3/50) :=
  ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem discount_low {u : ℝ} (hu : u ≤ 3/20) : discount u = 3/50 :=
  min_eq_left ((show (3:ℝ)/50 ≤ 3/5 * (1/4-u) by linarith).trans (le_max_right _ _))

theorem discount_mid {u : ℝ} (hl : 3/20 ≤ u) (hu : u ≤ 1/4) :
    discount u = 3/5 * (1/4-u) := by
  unfold discount
  rw [max_eq_right (by linarith : (0:ℝ) ≤ 3/5 * (1/4-u)),min_eq_right (by linarith)]

theorem discount_high {u : ℝ} (hu : 1/4 ≤ u) : discount u = 0 := by
  unfold discount
  rw [max_eq_left (by linarith : 3/5 * (1/4-u) ≤ (0:ℝ)),min_eq_right (by norm_num)]

theorem discount_continuous : Continuous discount := by unfold discount; fun_prop

def request (n : ι → E) (b f : ι → ℝ) : ι → ℝ :=
  fun i => 1 - 14/5 * (area n b i - 1/20) - f i

def update (n : ι → E) (b f : ι → ℝ) : ι → ℝ :=
  fun i => discount (modelRadius n b (request n b f) i)

theorem request_band (h : Candidate n b (slack (Fintype.card ι))) :
    MapsTo (request n b) (cube ι (3/50)) (band ι) :=
  fun _ hf => distance_range h (cube_mem.mp hf) (fun _ => rfl)

theorem update_continuous (h : Candidate n b (slack (Fintype.card ι))) :
    ContinuousOn (update n b) (cube ι (3/50)) := by
  apply continuousOn_pi.mpr
  intro i
  have hc : Continuous (request n b) := by unfold request; fun_prop
  exact discount_continuous.comp_continuousOn
    ((radius_continuous h i).comp hc.continuousOn (request_band h))

/-- Equation (9) with one common vector d and the actual clipped radii.
The assertion has no scalar inequality, fixed-point or classification premise. -/
theorem simultaneous (h : Candidate n b (slack (Fintype.card ι))) :
    ∃ d : ι → ℝ, d ∈ band ι ∧
      ∀ i, d i = 1 - 14/5 * (area n b i - 1/20) - discount (modelRadius n b d i) := by
  have hs : MapsTo (update n b) (cube ι (3/50)) (cube ι (3/50)) :=
    fun _ _ => cube_mem.mpr fun _ => discount_mem _
  obtain ⟨f,hf,he⟩ := cube_fixed (by norm_num : (0:ℝ) < 3/50) (update_continuous h) hs
  refine ⟨request n b f,request_band h hf,fun i => ?_⟩
  exact congrArg (fun w => 1 - 14/5 * (area n b i - 1/20) - w) (congrFun he.symm i)

end SteinerScalar

