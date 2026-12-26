module

public import SteinerCount.Surface

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

open Steiner SteinerSpread SteinerTriangle

variable {X : Finset E} {m : ℕ} {S : ℝ}

/-- Twenty facets leave no room for a redundant generator. -/
theorem twelve_necessary (hi : (interior (hull X)).Nonempty)
    (hs : HasSurface (hull X) 20 S) : 12 ≤ X.card := by
  by_contra! hh
  have he := (surface_count hi (by omega) hs).2.2.2
  omega

theorem twenty_irredundant (hx : X.card ≤ 12) (hi : (interior (hull X)).Nonempty)
    (hs : HasSurface (hull X) 20 S) :
    ∀ x ∈ X, x ∉ hull (X.erase x) := by
  intro x hmem hr
  have he : hull (X.erase x) = hull X := by
    apply Subset.antisymm
    · exact convexHull_mono (show (X.erase x : Set E) ⊆ ↑X from fun _ hy => Finset.mem_of_mem_erase hy)
    · apply convexHull_min _ (convex_convexHull ℝ _)
      intro y hy
      by_cases h : y = x
      · exact h.symm ▸ hr
      · exact subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨h,hy⟩)
  have hc := twelve_necessary (X := X.erase x) (S := S) (by rw [he]; exact hi)
    (by rw [he]; exact hs)
  rw [Finset.card_erase_of_mem hmem] at hc
  omega

/-- Equality in the incidence budget forces exactly three input
generators on each supporting plane, even though redundancy was allowed. -/
theorem twenty_generators {ι : Type*} [Fintype ι] {n : ι → E} {b : ι → ℝ}
    (h : Original n b) (hX : body n b = hull X) (hx : X.card ≤ 12)
    (hm : Fintype.card ι = 20) (i : ι) :
    (onPlane X n b i).card = 3 := by
  have hs := generator_budget (X := X) h hX
  have ht (j : ι) : 3 ≤ (onPlane X n b j).card :=
    (sides_lower h j).trans (sides_upper h hX j)
  have hle (j : ι) (_ : j ∈ Finset.univ) : 1 ≤ (onPlane X n b j).card - 2 := by
    have := ht j
    omega
  have he : ∑ _j : ι, 1 = ∑ j, ((onPlane X n b j).card-2) := by
    refine le_antisymm (Finset.sum_le_sum hle) ?_
    rw [Finset.sum_const,Finset.card_univ,hm,smul_eq_mul]
    omega
  have hh := (Finset.sum_eq_sum_iff_of_le hle).mp he i (Finset.mem_univ _)
  omega

end SteinerCount

