module

public import SteinerSpread.Faces
public import Steiner.Close

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Classical
noncomputable section
namespace SteinerSpread

open Steiner SteinerSection
/-- The two model constants used on page 6. -/
def triangleZ : ℝ := Real.sqrt (3 * Real.sqrt 3 / 20)
def diskZ : ℝ := Real.sqrt (Real.pi / 20)

theorem triangleZ_pos : 0 < triangleZ := by unfold triangleZ; positivity
theorem diskZ_pos : 0 < diskZ := by unfold diskZ; positivity

theorem M_triangle : M = 20 * r * triangleZ := by
  have hr : 0 < r := by linarith only [r_bounds.1]
  have hz := triangleZ_pos
  apply (sq_eq_sq₀ M_pos.le (by positivity)).mp
  unfold M triangleZ
  rw [div_pow,Real.sq_sqrt c_pos.le,mul_pow,Real.sq_sqrt (by positivity),← scale_eq]
  unfold V₀
  ring

def price : ℝ := 6 * Real.sqrt 3 * r^3 / ((1+r^2) * triangleZ)

theorem price_pos : 0 < price := by
  have hr : 0 < r := by linarith only [r_bounds.1]
  have hz := triangleZ_pos
  unfold price
  positivity

theorem price_M : price * M = μ₀ := by
  have hz := triangleZ_pos
  rw [M_triangle,price,← price_eq]
  field_simp
  ring

variable {ι : Type*} [Fintype ι] {n : ι → E} {b d : ι → ℝ} {ε : ℝ}

/-- The clipping operation from (7) with the true support in the
numerator. No existence of a simultaneous choice is assumed here. -/
def radius (n : ι → E) (b d Z : ι → ℝ) (i : ι) : ℝ :=
  min (Real.sqrt (R^2 - d i ^ 2))
    ((supports n d i * mixedArea n b (supports n d) i) /
      (d i * scaledArea (area n b i) * Z i))

def charge (n : ι → E) (b d Z : ι → ℝ) (i : ι) : ℝ :=
  price * (d i * scaledArea (area n b i) * Z i * radius n b d Z i)

theorem distance_range (h : Candidate n b (slack (Fintype.card ι))) {f : ι → ℝ}
    (hf : ∀ i, f i ∈ Icc (0:ℝ) (3/50))
    (ht : ∀ i, d i = 1 - 14/5 * (area n b i - 1/20) - f i) (i : ι) :
    311/450 < d i ∧ d i < 114/100 := by
  constructor
  · linarith only [area_limit h i, (hf i).2, ht i]
  · linarith only [h.shape.area_pos i, (hf i).1, ht i]

theorem weight_identity (h : Candidate n b ε) {f : ι → ℝ}
    (ht : ∀ i, d i = 1 - 14/5 * (area n b i - 1/20) - f i) :
    weighted n b d = 1 - eta (area n b) f := by
  have hw := offset_sum (area n b) f d h.surface ht
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,h.surface] at hw
  have he : weighted n b d = ∑ i, area n b i * d i :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  linarith only [hw]

/-- The mixed-area half of (8), already multiplied by the scalar price. -/
theorem charge_bound (h : Candidate n b (slack (Fintype.card ι)))
    (hd : ∀ i, 0 < d i) {Z : ι → ℝ} (hz : ∀ i, 0 < Z i) :
    ∑ i, charge n b d Z i ≤ μ₀ * Real.sqrt (1+slack (Fintype.card ι)) * weighted n b d ^ 2 := by
  let s := supports n d
  have hterm (i : ι) :
      charge n b d Z i ≤ price * (s i * mixedArea n b s i) := by
    have hden := mul_pos (mul_pos (hd i) (strengthened_five h i).2.2.1) (hz i)
    apply mul_le_mul_of_nonneg_left _ price_pos.le
    rw [mul_comm]
    exact (le_div_iff₀ hden).mp (min_le_right _ _)
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  rw [← Finset.mul_sum,← price_M,mul_assoc price M, mul_assoc price]
  exact mul_le_mul_of_nonneg_left (h.mixed_upper hd) price_pos.le

end SteinerSpread
