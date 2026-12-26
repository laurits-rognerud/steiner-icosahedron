module

public import SteinerCount.Height
public import SteinerCount.Sides

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

variable {ι : Type*} {n : ι → E} {b : ι → ℝ} {i j k : ι} {X : Finset E} {x y z v : E}

theorem mix_scalar {a c t : ℝ} (h : (c < t ∧ t ≤ a) ∨ (a ≤ t ∧ t < c)) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s*a + (1-s)*c = t := by
  refine ⟨(t-c)/(a-c),?_,?_,?_⟩
  · rcases h with h|h
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  · rcases h with h|h
    · exact (div_le_one (by linarith : 0 < a-c)).mpr (by linarith)
    · exact (div_le_iff_of_neg (by linarith : a-c < 0)).mpr (by linarith)
  · have he : a-c ≠ 0 := by rcases h with h|h <;> linarith
    linear_combination div_mul_cancel₀ (t-c) he

/-- A level strictly between two generator heights meets the relative
interior of the facet. Interpolate from its strict witness. -/
theorem level_witness (h : Original n b) (hX : body n b = convexHull ℝ (X : Set E))
    (hx : x ∈ middle v (onPlane X n b i)) :
    ∃ p : E, inner ℝ v p = inner ℝ v x ∧ inner ℝ (n i) p = b i ∧
      ∀ j, j ≠ i → inner ℝ (n j) p < b j := by
  obtain ⟨_,⟨y,hy,hl⟩,z,hz,hu⟩ := Finset.mem_filter.mp hx
  obtain ⟨o,ho,hstrict⟩ := h.exposed i
  obtain ⟨q,hq,hh⟩ : ∃ q ∈ onPlane X n b i,
      (altitude v q < altitude v x ∧ altitude v x ≤ altitude v o) ∨
      (altitude v o ≤ altitude v x ∧ altitude v x < altitude v q) := by
    rcases le_total (altitude v x) (altitude v o) with he|he
    · exact ⟨y,hy,Or.inl ⟨hl,he⟩⟩
    · exact ⟨z,hz,Or.inr ⟨he,hu⟩⟩
  obtain ⟨s,hs,hs',he⟩ := mix_scalar hh
  obtain ⟨hq,hqi⟩ := Finset.mem_filter.mp hq
  refine ⟨s • o + (1-s) • q,?_,?_,?_⟩
  · rw [inner_add_right,inner_smul_right,inner_smul_right]
    exact he
  · rw [inner_add_right,inner_smul_right,inner_smul_right,ho,hqi]
    ring
  · intro j hji
    rw [inner_add_right,inner_smul_right,inner_smul_right]
    linarith only [mul_lt_mul_of_pos_left (hstrict j hji) hs,
      mul_le_mul_of_nonneg_left (generator_le hX hq j) (sub_nonneg.mpr hs')]

theorem level_degree [Fintype ι] (h : Original n b)
    (hX : body n b = convexHull ℝ (X : Set E)) (v x : E) :
    (Finset.univ.filter fun i => x ∈ middle v (onPlane X n b i)).card ≤ 2 := by
  by_cases hv : v = 0
  · subst v
    simp [middle,altitude]
  apply at_most_two (n := n) (x := x) _ hv
  intro i hi
  have hxi := (Finset.mem_filter.mp hi).2
  obtain ⟨p,hp,hpi,hpj⟩ := level_witness h hX hxi
  have he (k : ι) (hk : x ∈ middle v (onPlane X n b k)) : inner ℝ (n k) x = b k :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
  refine ⟨p,hp,hpi.trans (he i hxi).symm,fun j hj hji => ?_⟩
  rw [he j (Finset.mem_filter.mp hj).2]
  exact hpj j hji

end SteinerCount

