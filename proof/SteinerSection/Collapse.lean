module

public import SteinerSection.Triangle
public import SteinerSection.PyramidSides

public section

open Set MeasureTheory SteinerVolume SteinerVolume.PyramidTest
open scoped InnerProductSpace Classical
noncomputable section
namespace SteinerSection.Example

theorem comparison_compact : IsCompact (body N D) :=
  compact_other heights compact D

theorem comparison_nonempty : (body N D).Nonempty := (origin_inside distances).nonempty

/-- Only the three old adjacent planes are needed. -/
theorem lifted_le {d : Fin 6 → ℝ} (hc : IsCompact (body N d)) (hne : (body N d).Nonempty)
    {z : F} (hz : z ∈ envelope N H (supports N d) 5) (j : Fin 6)
    (hj : j = 0 ∨ j = 2 ∨ j = 4) :
    inner ℝ (N j) (SteinerVolume.join (N 5) (supports N d 5,z)) ≤ d j := by
  obtain ⟨hne',ha⟩ := (neighbors j).mpr hj
  let a : Cuts N 5 := ⟨j,hne',adjacent_cut original hne' ha⟩
  have h := (cut_le (b := supports N d) (units 5) a z).mp (hz ⟨a,ha⟩)
  exact h.trans (supports_le hc hne j)

theorem forced_corner {z : F} (hz : z ∈ envelope N H (supports N D) 5) :
    SteinerVolume.join (N 5) (supports N D 5,z) = xyz (8/3) (8/3) (-1) := by
  let p := SteinerVolume.join (N 5) (supports N D 5,z)
  have a : inner ℝ (N 0) p ≤ D 0 :=
    lifted_le comparison_compact comparison_nonempty hz 0 (Or.inl rfl)
  have c : inner ℝ (N 2) p ≤ D 2 :=
    lifted_le comparison_compact comparison_nonempty hz 2 (Or.inr (Or.inl rfl))
  have f : inner ℝ (N 4) p ≤ D 4 :=
    lifted_le comparison_compact comparison_nonempty hz 4 (Or.inr (Or.inr rfl))
  have he : inner ℝ (N 5) p = 56/15 := (self_join (units 5) (supports N D 5,z)).trans true_support
  norm_num [N,D,dot] at a c f he
  change p = xyz (8/3) (8/3) (-1)
  ext i
  fin_cases i <;> norm_num [xyz] <;> linarith only [a,c,f,he]

/-- The sixth original facet is a triangle. At the true support 56/15
its whole envelope and the comparison section collapse to one point. -/
theorem collapse :
    let s := supports N D
    supports N D 5 < D 5 ∧ mixedArea N H s 5 = 0 ∧
      ∃ z : F, envelope N H s 5 = {z} ∧ sectionAt N D 5 = {z} ∧
        SteinerVolume.join (N 5) (s 5,z) = xyz (8/3) (8/3) (-1) := by
  have hsub := section_subset H (units 5) comparison_compact comparison_nonempty
  obtain ⟨z,hz⟩ := section_nonempty (units 5) comparison_compact comparison_nonempty
  have hT : (envelope N H (supports N D) 5).Subsingleton := by
    intro x hx y hy
    exact (plane_isometry (N 5) (supports N D 5)).injective
      ((forced_corner hx).trans (forced_corner hy).symm)
  have he := (triangle_support original three comparison_compact comparison_nonempty).2.2
  have hm : mixedArea N H (supports N D) 5 = 0 := by
    rw [measureReal_def,hT.measure_zero volume,ENNReal.toReal_zero] at he
    have hh := (div_eq_zero_iff.mp he.symm).resolve_right (original.area_pos 5).ne'
    exact sq_eq_zero_iff.mp hh
  have h1 : envelope N H (supports N D) 5 = {z} :=
    Subset.antisymm (fun _ hx => hT hx (hsub hz)) (singleton_subset_iff.mpr (hsub hz))
  have h2 : sectionAt N D 5 = {z} :=
    Subset.antisymm (hsub.trans h1.le) (singleton_subset_iff.mpr hz)
  exact ⟨by rw [true_support]; norm_num [D], hm, z, h1, h2, forced_corner (hsub hz)⟩

end SteinerSection.Example
