module

public import SteinerRadial.Threshold

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

/-- The geometric comparison remaining for triangles involves only ordinary planar areas. -/
def Dominated (A B : Set F) : Prop :=
  ∀ r : ℝ, 0 ≤ r → volume.real (A ∩ disk r) ≤ volume.real (B ∩ disk r)

variable {H t : ℝ} {D A B : Set F}

theorem slice_integrable (H : ℝ) (ht : 0 < t) (hc : IsCompact D) :
    Integrable (sliceArea H t D) := by
  have h := (density_integrable H ht hc).integral_prod_left
  simp_rw [slice_eq H t hc] at h
  exact h

theorem slice_integral (hH : 0 ≤ H) (ht : 0 < t) (hc : IsCompact D) :
    (∫ s, sliceArea H t D s) = flux H t D := by
  simp_rw [← slice_eq H t hc]
  rw [← integral_prod _ (density_integrable H ht hc),
    integral_prod_symm _ (density_integrable H ht hc)]
  simp_rw [vertical hH ht D]
  exact integral_indicator hc.measurableSet

theorem Dominated.slice (h : Dominated A B) (H : ℝ) (ht : 0 < t) :
    sliceArea H t A ≤ sliceArea H t B := by
  intro s
  unfold sliceArea
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rcases lt_or_ge s t with hs|hs
  · rw [row_empty H t s A hs,row_empty H t s B hs]
  rcases lt_or_ge H s with hu|hu
  · rw [row_high H ht hu A,row_high H ht hu B]
  rw [row_inter H ht hs hu,row_inter H ht hs hu]
  exact h _ (Real.sqrt_nonneg _)

theorem Dominated.flux_le (h : Dominated A B) (hH : 0 ≤ H) (ht : 0 < t)
    (ha : IsCompact A) (hb : IsCompact B) : flux H t A ≤ flux H t B := by
  rw [← slice_integral hH ht ha,← slice_integral hH ht hb]
  exact integral_mono (slice_integrable H ht ha) (slice_integrable H ht hb) (h.slice H ht)

theorem Dominated.equal_ae (h : Dominated A B) (hH : 0 ≤ H) (ht : 0 < t)
    (ha : IsCompact A) (hb : IsCompact B) (he : flux H t A = flux H t B) :
    sliceArea H t A =ᵐ[volume] sliceArea H t B := by
  rw [← slice_integral hH ht ha,← slice_integral hH ht hb] at he
  exact (integral_eq_iff_of_ae_le (slice_integrable H ht ha) (slice_integrable H ht hb)
    (Eventually.of_forall (h.slice H ht))).mp he

end SteinerRadial

