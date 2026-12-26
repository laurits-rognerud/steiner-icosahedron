module

public import SteinerCount.Slice

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

variable {ι : Type*} [Fintype ι] {n : ι → E} {b : ι → ℝ} {X : Finset E}

/-- Count the generators strictly between the two extreme levels on each
facet. At any fixed generator, the slice argument allows at most two. -/
theorem generator_budget (h : Original n b) (hX : body n b = convexHull ℝ (X : Set E)) :
    ∑ i, ((onPlane X n b i).card - 2) ≤ 2*(X.card-2) := by
  obtain ⟨v,hv⟩ := choose_height X
  let S := fun i => middle v (onPlane X n b i)
  have hh := incidence_bound (middle v X) S
    (fun i => middle_mono (Finset.filter_subset _ _)) (fun x _ => by
      simpa [S] using level_degree h hX v x)
  have hc (i : ι) : (S i).card = (onPlane X n b i).card - 2 :=
    middle_card (hv.mono (show (onPlane X n b i : Set E) ⊆ ↑X from
      fun _ ht => (Finset.mem_filter.mp ht).1))
  simp_rw [hc,middle_card hv] at hh
  exact hh

/-- A facet with k sides costs k-2, including all sides at nonsimple vertices. -/
theorem side_budget (h : Original n b) (hX : body n b = convexHull ℝ (X : Set E)) :
    ∑ i, (Nat.card (Sides n b i) - 2) ≤ 2*(X.card-2) :=
  (Finset.sum_le_sum fun i _ => Nat.sub_le_sub_right (sides_upper h hX i) 2).trans
    (generator_budget h hX)

/-- The two counts needed by the radial proof fit in one budget. -/
theorem disk_budget (h : Original n b) (hX : body n b = convexHull ℝ (X : Set E)) :
    Fintype.card ι + diskCount n b ≤ 2*(X.card-2) := by
  calc
    _ = ∑ i, (1 + if Nat.card (Sides n b i) ≠ 3 then 1 else 0 : ℕ) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Finset.sum_boole]
      simp [diskCount]
    _ ≤ ∑ i, (Nat.card (Sides n b i)-2) := by
      apply Finset.sum_le_sum
      intro i _
      have hh := sides_lower h i
      split <;> omega
    _ ≤ _ := side_budget h hX

theorem twelve (h : Original n b) (hX : body n b = convexHull ℝ (X : Set E))
    (hx : X.card ≤ 12) :
    Fintype.card ι ≤ 20 ∧ diskCount n b ≤ 20 - Fintype.card ι := by
  have hh := disk_budget h hX
  omega

theorem saturated_count (h : Original n b) (hX : body n b = convexHull ℝ (X : Set E))
    (hx : X.card ≤ 12) (hf : Fintype.card ι = 20) :
    X.card = 12 ∧ ∀ i, Nat.card (Sides n b i) = 3 := by
  have hh := disk_budget h hX
  refine ⟨by omega,fun i => ?_⟩
  by_contra hi
  have hp : 0 < diskCount n b := Finset.card_pos.mpr
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  omega

end SteinerCount

