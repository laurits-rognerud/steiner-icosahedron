module

public import SteinerSection.Base
public import Steiner.Constants

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Classical
noncomputable section
namespace SteinerSpread

open Steiner SteinerSection

/-- The admissible excess in equation (1), as a function of the number of facets. -/
def slack (N : ℕ) : ℝ := 3/800 * (min (20-N) 2 : ℕ)

def M : ℝ := Real.sqrt c / 3

theorem c_pos : 0 < c := by unfold c; positivity
theorem M_pos : 0 < M := by
  have hc := c_pos
  unfold M; positivity

/-- The normalized hypotheses, with ε an arbitrary nonnegative allowance. -/
structure Candidate {ι : Type*} [Fintype ι] (n : ι → E) (b : ι → ℝ) (ε : ℝ) : Prop where
  shape : Original n b
  heights : ∀ i, 0 < b i
  count : Fintype.card ι ≤ 20
  surface : ∑ i, area n b i = 1
  nonneg : 0 ≤ ε
  ratio : 1 / volume.real (body n b)^2 ≤ c * (1+ε)

variable {ι : Type*} [Fintype ι] {n : ι → E} {b d : ι → ℝ} {ε : ℝ}

theorem Candidate.volume_pos (h : Candidate n b ε) : 0 < volume.real (body n b) :=
  SteinerVolume.volume_pos h.shape.inside h.shape.compact

theorem Candidate.area_nonneg (h : Candidate n b ε) (i : ι) : 0 ≤ area n b i :=
  (h.shape.area_pos i).le

theorem Candidate.weight_nonneg (h : Candidate n b ε) (hd : ∀ i, 0 < d i) :
    0 ≤ weighted n b d :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hd i).le (h.area_nonneg i)

/-- First bound of (4). The volume comparison works directly with
upper supports, including any planes that become redundant. -/
theorem Candidate.volume_upper (h : Candidate n b ε) (hd : ∀ i, 0 < d i) :
    volume.real (body n d) ≤ V₀ * (1+ε) * weighted n b d ^ 3 := by
  have hc := compact_other h.heights h.shape.compact d
  have hne : (body n d).Nonempty := (origin_inside hd).nonempty
  have hw := h.weight_nonneg hd
  have hv := h.volume_pos
  refine (volume_comparison d h.shape.unit h.shape.compact h.shape.inside h.shape.exposed
    hc hne Subset.rfl).trans ?_
  have hh := mul_le_mul_of_nonneg_right h.ratio
    (show 0 ≤ weighted n b d ^ 3 / 27 by positivity)
  rw [← scale_eq] at hh
  calc
    _ = 1 / volume.real (body n b)^2 * (weighted n b d ^ 3 / 27) := by ring
    _ ≤ _ := hh
    _ = _ := by ring

theorem Candidate.inverse_volume (h : Candidate n b ε) :
    1 / volume.real (body n b) ≤ Real.sqrt c * Real.sqrt (1+ε) := by
  rw [← Real.sqrt_mul c_pos.le]
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,one_pow]
  exact h.ratio

/-- Second bound of (4). The signed mixed areas are still evaluated
at the true supports. Only the right-hand side uses requested distances. -/
theorem Candidate.mixed_upper (h : Candidate n b ε) (hd : ∀ i, 0 < d i) :
    let s := supports n d
    ∑ i, s i * mixedArea n b s i ≤ M * Real.sqrt (1+ε) * weighted n b d ^ 2 := by
  have hc := compact_other h.heights h.shape.compact d
  have hne : (body n d).Nonempty := (origin_inside hd).nonempty
  have hs := h.weight_nonneg (supports_pos h.shape.unit hd hc)
  have hw : weighted n b (supports n d) ≤ weighted n b d :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (supports_le hc hne i) (h.area_nonneg i)
  have hw2 := (sq_le_sq₀ hs (h.weight_nonneg hd)).mpr hw
  have hv := h.volume_pos
  have hm := (support_comparison h.shape.unit h.heights h.shape.compact h.shape.exposed hd).2
  refine hm.trans ?_
  calc
    _ ≤ weighted n b d ^ 2 / (3 * volume.real (body n b)) :=
      div_le_div_of_nonneg_right hw2 (by positivity)
    _ = 1 / volume.real (body n b) * (weighted n b d ^ 2 / 3) := by ring
    _ ≤ Real.sqrt c * Real.sqrt (1+ε) * (weighted n b d ^ 2 / 3) :=
      mul_le_mul_of_nonneg_right h.inverse_volume (by positivity)
    _ = _ := by unfold M; ring

theorem equation_four (h : Candidate n b ε) (hd : ∀ i, 0 < d i) :
    let s := supports n d
    let w := weighted n b d
    volume.real (body n d) ≤ V₀ * (1+ε) * w^3 ∧
    ∑ i, s i * mixedArea n b s i ≤ M * Real.sqrt (1+ε) * w^2 :=
  ⟨h.volume_upper hd,h.mixed_upper hd⟩

end SteinerSpread
