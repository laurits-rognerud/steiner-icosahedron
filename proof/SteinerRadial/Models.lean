module

public import SteinerRadial.Compare

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

open Steiner SteinerSpread SteinerSection

variable {ι : Type*} [Fintype ι] {n : ι → E} {b d : ι → ℝ} {i : ι}

/-- Choices of Z, inradius, model integral and allowance in (7) and (8). -/
def modelZ (n : ι → E) (b : ι → ℝ) (i : ι) :=
  if Nat.card (Sides n b i) = 3 then triangleZ else diskZ

def modelRadius (n : ι → E) (b d : ι → ℝ) (i : ι) :=
  radius n b d (modelZ n b) i

def modelG (n : ι → E) (b d : ι → ℝ) (i : ι) :=
  if Nat.card (Sides n b i) = 3 then triangleG R (d i) (modelRadius n b d i)
  else diskG R (d i) (modelRadius n b d i)

def budget (n : ι → E) (b : ι → ℝ) (i : ι) : ℝ :=
  if Nat.card (Sides n b i) = 3 then 0 else 3/100

def diskCount (n : ι → E) (b : ι → ℝ) : ℕ :=
  (Finset.univ.filter (fun i => Nat.card (Sides n b i) ≠ 3)).card

omit [Fintype ι] in
theorem modelZ_pos (n : ι → E) (b : ι → ℝ) (i : ι) : 0 < modelZ n b i := by
  unfold modelZ
  split
  · exact triangleZ_pos
  · exact diskZ_pos

theorem budget_sum (n : ι → E) (b : ι → ℝ) :
    ∑ i, budget n b i = 3/100 * (diskCount n b : ℝ) := by
  unfold diskCount
  rw [← Finset.sum_boole,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [budget]

theorem budget_bound (hk : Fintype.card ι ≤ 20) (hc : diskCount n b ≤ 20 - Fintype.card ι) :
    ∑ i, budget n b i ≤ 3/100 * missing ι := by
  rw [budget_sum,missing]
  have he : (diskCount n b : ℝ) ≤ ((20 - Fintype.card ι : ℕ) : ℝ) := by exact_mod_cast hc
  rw [Nat.cast_sub hk,Nat.cast_ofNat] at he
  exact mul_le_mul_of_nonneg_left he (by norm_num)

theorem model_bound (h : Candidate n b (slack (Fintype.card ι)))
    (hd : ∀ j, 0 < d j) (hc : TriangleComparison n b) (i : ι) :
    contribution n d R i ≤ modelG n b d i := by
  by_cases hi : Nat.card (Sides n b i) = 3
  · rw [modelG,ite_eq_left hi,modelRadius]
    exact triangle_face h hd (ite_eq_left hi) hc hi
  · rw [modelG,ite_eq_right hi,modelRadius]
    exact disk_face h hd (ite_eq_right hi)

/-- The volumetric half of (8) is now conditional only on a planar intersection
comparison. The price-weighted half follows independently of that comparison. -/
theorem equation_eight (h : Candidate n b (slack (Fintype.card ι)))
    (hd : ∀ j, 0 < d j) (hc : TriangleComparison n b) :
    ball ≤ volume.real (body n d) + ∑ i, modelG n b d i ∧
    ∑ i, charge n b d (modelZ n b) i ≤
      μ₀ * Real.sqrt (1 + slack (Fintype.card ι)) * weighted n b d ^ 2 := by
  have hk := compact_other h.heights h.shape.compact d
  exact ⟨(radial_bound R_pos.le h.shape.unit hd hk).trans
    (add_le_add_right (Finset.sum_le_sum fun i _ => model_bound h hd hc i) _),
    charge_bound h hd (modelZ_pos n b)⟩

end SteinerRadial

