module

public import SteinerSection.SideCount
public import SteinerVolume.Regression

@[expose] public section

open Set MeasureTheory SteinerVolume SteinerVolume.PyramidTest
open scoped InnerProductSpace Classical
noncomputable section
namespace SteinerSection.Example

theorem original : Original N H := ⟨units,compact,origin_inside heights,exposed⟩

/-- The sixth plane truncates a base corner of the square pyramid. -/
def A := xyz (8/3) (1/2) (-1)
def B := xyz (-2/9) (8/3) (-1)
def C := xyz (10/7) (10/7) (-1/14)

theorem cornerA : A ∈ body N H ∧ inner ℝ (N 5) A = H 5 ∧
    inner ℝ (N 0) A = H 0 ∧ inner ℝ (N 4) A = H 4 := by
  constructor
  · intro i; fin_cases i <;> norm_num [N,H,dot,A] <;> norm_num [xyz]
  · norm_num [N,H,dot,A]; norm_num [xyz]

theorem cornerB : B ∈ body N H ∧ inner ℝ (N 5) B = H 5 ∧
    inner ℝ (N 2) B = H 2 ∧ inner ℝ (N 4) B = H 4 := by
  constructor
  · intro i; fin_cases i <;> norm_num [N,H,dot,B] <;> norm_num [xyz]
  · norm_num [N,H,dot,B]; norm_num [xyz]

theorem cornerC : C ∈ body N H ∧ inner ℝ (N 5) C = H 5 ∧
    inner ℝ (N 0) C = H 0 ∧ inner ℝ (N 2) C = H 2 := by
  constructor
  · intro i; fin_cases i <;> norm_num [N,H,dot,C] <;> norm_num [xyz]
  · norm_num [N,H,dot,C]; norm_num [xyz]

theorem neighbor0 : ¬ (commonFace N H 5 0).Subsingleton := by
  intro h
  have he : A = C :=
    h ⟨cornerA.1,cornerA.2.1,cornerA.2.2.1⟩ ⟨cornerC.1,cornerC.2.1,cornerC.2.2.1⟩
  have hh := congrArg (fun x : E => x 0) he
  norm_num [A,C,xyz] at hh

theorem neighbor2 : ¬ (commonFace N H 5 2).Subsingleton := by
  intro h
  have he : B = C :=
    h ⟨cornerB.1,cornerB.2.1,cornerB.2.2.1⟩ ⟨cornerC.1,cornerC.2.1,cornerC.2.2.2⟩
  have hh := congrArg (fun x : E => x 0) he
  norm_num [B,C,xyz] at hh

theorem neighbor4 : ¬ (commonFace N H 5 4).Subsingleton := by
  intro h
  have he : A = B :=
    h ⟨cornerA.1,cornerA.2.1,cornerA.2.2.2⟩ ⟨cornerB.1,cornerB.2.1,cornerB.2.2.2⟩
  have hh := congrArg (fun x : E => x 0) he
  norm_num [A,B,xyz] at hh

theorem nonneighbor (j : Fin 6) (hj : j = 1 ∨ j = 3) : (commonFace N H 5 j).Subsingleton := by
  rintro x ⟨hx,he,hj'⟩ _ _
  have h0 := hx 0
  have h2 := hx 2
  have h4 := hx 4
  rcases hj with rfl|rfl <;> norm_num [N,H,dot] at h0 h2 h4 he hj' <;> linarith

theorem neighbors (j : Fin 6) : (j ≠ 5 ∧ ¬ (commonFace N H 5 j).Subsingleton) ↔
    (j = 0 ∨ j = 2 ∨ j = 4) := by
  fin_cases j
  · exact iff_of_true ⟨by decide,neighbor0⟩ (Or.inl rfl)
  · exact iff_of_false (fun h => h.2 (nonneighbor _ (Or.inl rfl))) (by decide)
  · exact iff_of_true ⟨by decide,neighbor2⟩ (Or.inr (Or.inl rfl))
  · exact iff_of_false (fun h => h.2 (nonneighbor _ (Or.inr rfl))) (by decide)
  · exact iff_of_true ⟨by decide,neighbor4⟩ (Or.inr (Or.inr rfl))
  · exact iff_of_false (fun h => h.1 rfl) (by decide)

theorem three : Nat.card (Sides N H 5) = 3 := by
  rw [sides_card original 5 neighbors]
  decide

end SteinerSection.Example
