module

public import SteinerSpread.Padding

@[expose] public section

open Finset Steiner
open scoped Classical
noncomputable section
namespace SteinerSpread

def perturb (β x : ℝ) := -(β * (x-1/20))
def distance (β x : ℝ) := 1 + perturb β x

variable {ι : Type*} [Fintype ι] {a : ι → ℝ} {β ξ U : ℝ}

theorem perturb_max (hb : 0 ≤ β) {x : ℝ} (hx : 0 ≤ x) :
    perturb β x ≤ β/20 := by
  unfold perturb
  linarith only [mul_nonneg hb hx]

theorem tilted_weight (a : ι → ℝ) (ha : ∑ i, a i = 1) (β : ℝ) :
    ∑ i, distance β (a i) * a i = 1 - β * variance a := by
  have he (i : ι) : distance β (a i) * a i =
      a i - β * (a i ^ 2 - (1/20) * a i) := by unfold distance perturb; ring
  simp only [he,sum_sub_distrib,← mul_sum,ha,variance_eq a ha,mul_one]

theorem sum_perturb (hk : Fintype.card ι = 20) (ha : ∑ i, a i = 1) (β : ℝ) :
    ∑ i, perturb β (a i) = 0 := by
  simp only [perturb,sum_neg_distrib,← mul_sum,deviation_zero hk ha,mul_zero,neg_zero]

theorem sq_perturb (a : ι → ℝ) (β : ℝ) :
    ∑ i, perturb β (a i)^2 = β^2 * ∑ i, (a i-1/20)^2 := by
  simp only [perturb,neg_sq,mul_pow,Finset.mul_sum]

theorem sum_square_eq (hk : Fintype.card ι ≤ 20) (a : ι → ℝ)
    (hU : 0 < variance a) (ξ : ℝ) :
    ∑ j, perturb (ξ / variance a) (pad a j)^2 = ξ^2 / variance a := by
  rw [sq_perturb,padded_variance a hk]
  field_simp

theorem weight_eq (ha : ∑ i, a i = 1) (hU : 0 < variance a) (ξ : ℝ) :
    ∑ i, distance (ξ / variance a) (a i) * a i = 1 - ξ := by
  rw [tilted_weight a ha,div_mul_cancel₀ _ hU.ne']

/-- Conditions for a trial displacement. The bound on ξ/U keeps the
fictitious caps, as well as the real ones, within the fixed ball. -/
structure Trial (u ξ : ℝ) : Prop where
  pos : 0 < u
  step : 0 < ξ
  small : ξ^2 < u
  ratio : ξ/u ≤ 20/9
  lt_one : ξ < 1

variable {u : ℝ}

theorem Trial.beta (h : Trial u ξ) (hU : u ≤ U) :
    0 ≤ ξ/U ∧ ξ/U ≤ ξ/u :=
  ⟨div_nonneg h.step.le (h.pos.le.trans hU),div_le_div_of_nonneg_left h.step.le h.pos hU⟩

theorem Trial.dist_range (h : Trial u ξ) (hk : Fintype.card ι ≤ 20)
    (hn : ∀ i, 0 ≤ a i) (hU : u ≤ variance a) (j : Padded ι) :
    0 < distance (ξ/variance a) (pad a j) ∧ distance (ξ/variance a) (pad a j) ≤ 10/9 := by
  have hpos := h.pos.trans_le hU
  have hs : perturb (ξ/variance a) (pad a j)^2 ≤ ξ^2/variance a := by
    rw [← sum_square_eq hk a hpos ξ]
    exact single_le_sum (f := fun k => perturb (ξ/variance a) (pad a k)^2)
      (fun _ _ => sq_nonneg _) (mem_univ j)
  have hlt := hs.trans_lt ((div_lt_one hpos).mpr (h.small.trans_le hU))
  have hb := h.beta hU
  have hu := perturb_max hb.1 (pad_nonneg hn j)
  unfold distance
  constructor
  · linarith only [hlt,sq_nonneg (perturb (ξ/variance a) (pad a j) + 1)]
  · linarith only [hu,hb.2,h.ratio]

end SteinerSpread
