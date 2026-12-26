module

public import SteinerScalar.Bounds

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

def cut (x : ℝ) := max x 0

theorem cut_nonneg (x : ℝ) : 0 ≤ cut x := le_max_right _ _

theorem cut_deriv (x : ℝ) (n : ℕ) (hn : 0 < n) :
    HasDerivAt (fun u => cut u ^ (n+1)) ((n+1:ℕ) * cut x ^ n) x := by
  rcases lt_trichotomy x 0 with h|h|h
  · have he : (fun u => cut u ^ (n+1)) =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
      filter_upwards [gt_mem_nhds h] with u hu
      simp [cut,max_eq_right hu.le]
    simpa [cut,max_eq_right h.le,zero_pow hn.ne'] using
      ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq he)
  · subst x
    have h₁ : HasDerivWithinAt (fun u => cut u ^ (n+1)) (0:ℝ) (Iic 0) 0 := by
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr
      · intro u hu; simp [cut,max_eq_right (mem_Iic.mp hu)]
      · simp [cut]
    have h₂ : HasDerivWithinAt (fun u => cut u ^ (n+1)) (0:ℝ) (Ici 0) 0 := by
      have hd : HasDerivAt (fun u : ℝ => u ^ (n+1)) 0 0 := by
        simpa [zero_pow hn.ne'] using (hasDerivAt_id' (0:ℝ)).fun_pow (n+1)
      exact hd.hasDerivWithinAt.congr (fun u hu => by simp [cut,max_eq_left (mem_Ici.mp hu)])
        (by simp [cut])
    have hh := h₁.union h₂
    rw [Iic_union_Ici,hasDerivWithinAt_univ] at hh
    simpa [cut,zero_pow hn.ne'] using hh
  · have he : (fun u => cut u ^ (n+1)) =ᶠ[𝓝 x] (fun u => u ^ (n+1)) := by
      filter_upwards [lt_mem_nhds h] with u hu
      simp [cut,max_eq_left hu.le]
    simpa [cut,max_eq_left h.le] using (((hasDerivAt_id' x).fun_pow (n+1)).congr_of_eventuallyEq he)

/-- The difference between the true kernel and the signed kernel is
bounded by a ramp on the exterior. -/
theorem ramp {s : ℝ} (hs : 0 < s) :
    max (R^3/s^3-1) 0 ≤ R^3/s^3-1 + 3/(2*R^2)*cut (s^2-R^2) := by
  have hr := R_pos
  apply max_le (le_add_of_nonneg_right (mul_nonneg (by positivity) (cut_nonneg _)))
  rcases le_total s R with h|h
  · have he := (one_le_div (pow_pos hs 3)).mpr (pow_le_pow_left₀ hs.le h 3)
    exact add_nonneg (sub_nonneg.mpr he) (mul_nonneg (by positivity) (cut_nonneg _))
  · rw [cut,max_eq_left (sub_nonneg.mpr (pow_le_pow_left₀ hr.le h 2))]
    have he : 0 ≤ (s-R)^2 * (3*s^3+6*s^2*R+4*s*R^2+2*R^3) := by positivity
    field_simp
    linarith only [he]

end SteinerScalar

