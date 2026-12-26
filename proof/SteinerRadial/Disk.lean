module

public import SteinerRadial.Weight

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

/-- Radius of the positive disk and the disk model on page 5. -/
def Y (H t : ℝ) : ℝ := Real.sqrt (H^2-t^2)
def disk (b : ℝ) : Set F := Metric.closedBall 0 b
def diskG (H t b : ℝ) : ℝ := flux H t (disk b)

variable {H t b : ℝ} {y : F} {D : Set F}

theorem disk_mem : y ∈ disk b ↔ ‖y‖ ≤ b := by simp [disk,Metric.mem_closedBall]

theorem disk_compact (b : ℝ) : IsCompact (disk b) := isCompact_closedBall _ _

theorem disk_area (hb : 0 ≤ b) : volume.real (disk b) = Real.pi * b^2 := by
  simpa only [Real.sqrt_sq hb,disk] using SteinerSpread.diskVol (sq_nonneg b)

theorem positive_disk (hH : 0 ≤ H) (ht : 0 < t) (y : F) :
    0 < J H t y ↔ ‖y‖ < Y H t := by
  rw [J_pos_iff hH ht,depth,Real.sqrt_lt (by positivity) hH,Y,Real.lt_sqrt (norm_nonneg _)]
  exact ⟨fun h => by linarith,fun h => by linarith⟩

theorem zero_outside (hH : 0 ≤ H) (ht : 0 < t) (y : F) (hy : y ∉ disk (Y H t)) :
    J H t y = 0 :=
  le_antisymm (not_lt.mp (fun h => hy (disk_mem.mpr ((positive_disk hH ht y).mp h).le)))
    (J_nonneg H ht y)

theorem integrable_J (hH : 0 ≤ H) (ht : 0 < t) : Integrable (J H t) :=
  (J_cont H ht).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (disk_compact _) (zero_outside hH ht))

theorem flux_full (hH : 0 ≤ H) (ht : 0 < t) (hs : disk (Y H t) ⊆ D) :
    flux H t D = ∫ y, J H t y :=
  setIntegral_eq_integral_of_forall_compl_eq_zero
    fun y hy => zero_outside hH ht y (fun h => hy (hs h))

theorem disk_mono (H : ℝ) (ht : 0 < t) : Monotone (diskG H t) :=
  fun _ b h => flux_mono H ht (disk_compact b) (Metric.closedBall_subset_closedBall h)

theorem disk_clip (hH : 0 ≤ H) (ht : 0 < t) (b : ℝ) :
    diskG H t (min (Y H t) b) = diskG H t b := by
  rcases le_total (Y H t) b with hb|hb
  · rw [min_eq_left hb,diskG,diskG,flux_full hH ht Subset.rfl,
      flux_full (D := disk b) hH ht (Metric.closedBall_subset_closedBall hb)]
  · rw [min_eq_right hb]

/-- Radial profile, used at the boundary of a comparison disk. -/
def profile (H t r : ℝ) : ℝ := t/3 * max (H^3 / (Real.sqrt (t^2+r^2))^3 - 1) 0

theorem profile_nonneg (H : ℝ) (ht : 0 < t) (r : ℝ) : 0 ≤ profile H t r :=
  mul_nonneg (by positivity) (le_max_right _ _)

theorem profile_anti (hH : 0 ≤ H) (ht : 0 < t) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    profile H t s ≤ profile H t r := by
  have hq : Real.sqrt (t^2+r^2) ≤ Real.sqrt (t^2+s^2) :=
    Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ hr hrs 2) _)
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ t/3)
  exact max_le_max (sub_le_sub (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hq 3)) le_rfl) le_rfl

end SteinerRadial

