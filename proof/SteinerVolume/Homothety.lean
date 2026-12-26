module

public import SteinerVolume.Minkowski

public section

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
namespace SteinerVolume

open scoped Pointwise
variable {ι : Type*} {n : ι → E} {b : ι → ℝ}

theorem scale_body {r : ℝ} (hr : 0 < r) :
    body n (fun i => r * b i) = r • body n b := by
  ext x
  rw [mem_smul_set]
  constructor
  · intro hx
    refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' _⟩
    intro i
    rw [inner_smul_right, inv_mul_le_iff₀ hr]
    exact hx i
  · rintro ⟨z,hz,rfl⟩ i
    rw [inner_smul_right]
    exact mul_le_mul_of_nonneg_left (hz i) hr.le

theorem radial_volume (n : ι → E) (b : ι → ℝ) {t : ℝ} (ht : 0 < 1 + t) :
    W n b b t = (1 + t)^3 * volume.real (body n b) := by
  have he : shift b b t = fun i => (1+t) * b i := by
    ext i; unfold shift; ring
  rw [W,he,scale_body ht,dilation _ ht.le]

variable [Fintype ι]

/-- The pyramid identity follows by differentiating a homothety. -/
theorem pyramid (hn : ∀ i, ‖n i‖ = 1) (hc : IsCompact (body n b))
    (hi : InteriorPoint n b) (hs : Exposed n b) :
    weighted n b b = 3 * volume.real (body n b) := by
  have h : HasDerivAt (W n b b) (3 * volume.real (body n b)) 0 := by
    have hh := (cubic_deriv 1 1 0).mul_const (volume.real (body n b))
    norm_num at hh
    apply hh.congr_of_eventuallyEq
    have hco : Continuous fun t : ℝ => 1 + t := by fun_prop
    filter_upwards [hco.continuousAt.eventually
      (lt_mem_nhds (by norm_num : (0:ℝ) < 1 + 0))] with t ht
    exact radial_volume _ _ ht
  exact (first_variation b hn hc hi hs).unique h

theorem weighted_shift (n : ι → E) (b v : ι → ℝ) (t : ℝ) :
    weighted n b (shift b v t) = weighted n b b + t * weighted n b v := by
  simp only [weighted,shift,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

/-- The comparison polynomial is tangent at time zero. -/
theorem cubic_upper (v : ι → ℝ) (hn : ∀ i, ‖n i‖ = 1) (hc : IsCompact (body n b))
    (hi : InteriorPoint n b) (hs : Exposed n b) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      27 * volume.real (body n b)^2 * W n b v t ≤
      (3 * volume.real (body n b) + t * weighted n b v)^3 := by
  filter_upwards [regular_near hi hc v] with t ht
  have hp := volume_pos hi hc
  have hv := volume_comparison (shift b v t) hn hc hi hs ht.1 ht.2.nonempty (Subset.rfl)
  rw [weighted_shift,pyramid hn hc hi hs] at hv
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp hv

end SteinerVolume
