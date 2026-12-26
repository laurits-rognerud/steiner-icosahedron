module

public import SteinerSection.Triangle

public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerSection

variable {ι : Type*} {n : ι → E} {b : ι → ℝ}

theorem Original.attained (h : Original n b) : supports n b = b := by
  funext i
  obtain ⟨x,hx,hs⟩ := h.exposed i
  have hm : x ∈ body n b := by
    intro j
    by_cases hj : j = i
    · subst j; exact hx.le
    · exact (hs j hj).le
  apply le_antisymm (supports_le h.compact h.inside.nonempty i)
  rw [← hx]
  exact (supports_max h.compact h.inside.nonempty i).2 ⟨x,hm,rfl⟩

theorem Original.self_section (h : Original n b) (i : ι) :
    sectionAt n b i = face n b i := by
  rw [section_eq h.compact h.inside.nonempty,h.attained]

/-- At Q = P the bound is exact for every original facet, whatever
the number of sides. -/
theorem sharp [Fintype ι] (h : Original n b) (i : ι) :
    0 < volume.real (sectionAt n b i) ∧ mixedArea n b (supports n b) i = area n b i ∧
      volume.real (sectionAt n b i) =
        mixedArea n b (supports n b) i ^ 2 / area n b i := by
  rw [h.self_section,h.attained,mixed_self h,pow_two,
    mul_div_cancel_right₀ _ (h.area_pos i).ne']
  exact ⟨h.area_pos i,rfl,rfl⟩

end SteinerSection
