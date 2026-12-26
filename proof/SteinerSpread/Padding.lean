module

public import Steiner.Constants
public import Mathlib.Data.Fintype.Sum

@[expose] public section

open Finset Steiner
open scoped Classical
noncomputable section
namespace SteinerSpread

variable {ι : Type*} [Fintype ι]

abbrev Padded (ι : Type*) [Fintype ι] := ι ⊕ Fin (20 - Fintype.card ι)

/-- Add exactly one zero entry for each missing facet. -/
def pad (a : ι → ℝ) : Padded ι → ℝ := Sum.elim a (fun _ => 0)

theorem card_pad (hk : Fintype.card ι ≤ 20) : Fintype.card (Padded ι) = 20 := by
  simp [Padded,Nat.add_sub_of_le hk]

theorem pad_sum (a : ι → ℝ) (f : ℝ → ℝ) :
    ∑ j, f (pad a j) =
      ∑ i, f (a i) + ((20 - Fintype.card ι : ℕ) : ℝ) * f 0 := by
  rw [Fintype.sum_sum_type]
  simp [pad, nsmul_eq_mul]

theorem sum_pad (a : ι → ℝ) (ha : ∑ i, a i = 1) : ∑ j, pad a j = 1 := by
  rw [Fintype.sum_sum_type]
  simp [pad,ha]

theorem pad_nonneg {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) : ∀ j, 0 ≤ pad a j := by
  rintro (i|i)
  · exact ha i
  · exact le_rfl

theorem padded_variance (a : ι → ℝ) (hk : Fintype.card ι ≤ 20) :
    ∑ j, (pad a j - 1/20)^2 = variance a := by
  rw [pad_sum a (fun x => (x-1/20)^2),Nat.cast_sub hk,variance,missing]
  push_cast
  ring

theorem variance_eq (a : ι → ℝ) (ha : ∑ i, a i = 1) :
    variance a = ∑ i, a i ^ 2 - 1/20 := by
  have he (i : ι) : (a i - 1/20)^2 = a i ^ 2 - (1/10)*a i + 1/400 := by ring
  simp only [variance,he,sum_add_distrib,sum_sub_distrib,← mul_sum,ha,sum_const,card_univ,
    nsmul_eq_mul,missing]
  ring

theorem deviation_zero {κ : Type*} [Fintype κ] {p : κ → ℝ}
    (hk : Fintype.card κ = 20) (hp : ∑ i, p i = 1) : ∑ i, (p i - 1/20) = 0 := by
  rw [sum_sub_distrib,hp,sum_const,card_univ,hk,nsmul_eq_mul]
  norm_num

/-- The sharp coordinate estimate from the other nineteen deviations.
Completing a square avoids the need to choose an ordering of the entries. -/
theorem coordinate_sq {κ : Type*} [Fintype κ] {p : κ → ℝ} (hk : Fintype.card κ = 20)
    (hp : ∑ i, p i = 1) (i : κ) :
    (p i - 1/20)^2 ≤ 19/20 * ∑ j, (p j - 1/20)^2 := by
  let u := (p i - 1/20) / 19
  have h : (p i - 1/20 + u)^2 ≤ ∑ j, (p j - 1/20 + u)^2 :=
    single_le_sum (f := fun j => (p j - 1/20 + u)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have he (j : κ) : (p j - 1/20 + u)^2 =
      (p j - 1/20)^2 + (2*u)*(p j - 1/20) + u^2 := by ring
  have hs : ∑ j, (p j - 1/20 + u)^2 = ∑ j, (p j - 1/20)^2 + 20*u^2 := by
    simp only [he,sum_add_distrib,← mul_sum,deviation_zero hk hp,sum_const,card_univ,hk,
      nsmul_eq_mul]
    norm_num
  rw [hs] at h
  unfold u at h
  linarith only [h]

theorem face_deviation {a : ι → ℝ} (hk : Fintype.card ι ≤ 20)
    (ha : ∑ i, a i = 1) (i : ι) : (a i - 1/20)^2 ≤ 19/20 * variance a := by
  rw [← padded_variance a hk]
  exact coordinate_sq (card_pad hk) (sum_pad a ha) (Sum.inl i)

end SteinerSpread
