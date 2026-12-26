module

public import SteinerTriangle.TightSection

public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

open Steiner SteinerSpread SteinerSection

variable {ι : Type*} [Fintype ι] {n : ι → E} {b d : ι → ℝ} {i : ι}

theorem Centered.area_eq {T : Set F} {s : ℝ} (h : Centered T s) (hs : 0 ≤ s) :
    volume.real T = 3*Real.sqrt 3*s^2 := by
  obtain ⟨U,rfl⟩ := h
  rw [U.measurePreserving.measureReal_preimage (triangle_compact hs).measurableSet.nullMeasurableSet,
    triangle_area hs]

/-- At the common requested distance 1, the area normalization leaves
no freedom in the original areas or the selected discounts. -/
theorem equal_areas (h : Candidate n b (slack (Fintype.card ι)))
    (h20 : Fintype.card ι = 20) (f : ι → ℝ)
    (ht : ∀ j, d j = 1 - 14/5 * (area n b j - 1/20) - f j)
    (hf : ∀ j, f j ∈ Icc (0:ℝ) (3/50)) (hd : ∀ j, d j = 1) :
    ∀ j, area n b j = 1/20 ∧ f j = 0 := by
  have hle (j : ι) (_ : j ∈ Finset.univ) : area n b j ≤ 1/20 := by
    linarith only [ht j,(hf j).1,hd j]
  have he : ∑ j, area n b j = ∑ _j : ι, (1:ℝ)/20 := by
    rw [h.surface,Finset.sum_const,Finset.card_univ,h20]
    norm_num
  intro j
  have hj := (Finset.sum_eq_sum_iff_of_le hle).mp he j (Finset.mem_univ j)
  exact ⟨hj,by linarith only [hj,hd j,ht j]⟩

/-- All the original facets have the same scale relative to their
respective centered models. The translation in the chart can depend on i. -/
theorem original_scale (h : Candidate n b (slack (Fintype.card ι)))
    (hd : ∀ j, 0 < d j) (hi : Nat.card (Sides n b i) = 3) (ha : area n b i = 1/20)
    (hf : face n d i = outerFace n b d i) (hc : Centered (face n d i) r) :
    ∃ z : F, face n d i = homothet z (Real.sqrt (3*V₀)) (face n b i) := by
  have hk := compact_other h.heights h.shape.compact d
  have he : (body n d).Nonempty := (origin_inside hd).nonempty
  obtain ⟨_,⟨z,hz⟩,_⟩ := triangle_support h.shape hi hk he
  let q := mixedArea n b (supports n d) i / area n b i
  have hq : 0 ≤ q := div_nonneg (support_section h.shape hk he i).1 (h.shape.area_pos i).le
  have hzf : face n d i = homothet z q (face n b i) := hf.trans hz
  have har := hc.area_eq (by linarith only [r_bounds.1])
  rw [hzf,homothet_area _ _ hq,← area,ha] at har
  have hval : 3*V₀ = q^2 := by unfold V₀; linarith only [har]
  exact ⟨z,by rw [hval,Real.sqrt_sq hq,hzf]⟩

end SteinerTriangle

