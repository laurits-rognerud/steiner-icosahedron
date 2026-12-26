module

public import SteinerTriangle

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

variable {ι : Type*} {n : ι → E} {b : ι → ℝ} {i j k : ι} {X : Finset E} {x y z v : E}

/-- Generators on the indicated supporting plane. They need not be vertices. -/
def onPlane (X : Finset E) (n : ι → E) (b : ι → ℝ) (i : ι) :=
  X.filter fun x => inner ℝ (n i) x = b i

theorem generator_le (hX : body n b = convexHull ℝ (X : Set E))
    (hx : x ∈ X) (i : ι) : inner ℝ (n i) x ≤ b i := by
  have h : x ∈ body n b := hX.symm ▸ subset_convexHull ℝ (X : Set E) hx
  exact h i

/-- A convex combination at the maximum uses only maximizing points,
apart from terms with coefficient zero. -/
theorem support_hull (hle : ∀ y ∈ X, inner ℝ (n i) y ≤ b i)
    (hx : x ∈ convexHull ℝ (X : Set E)) (ht : inner ℝ (n i) x = b i) :
    x ∈ convexHull ℝ (onPlane X n b i : Set E) := by
  let T := convexHull ℝ (onPlane X n b i : Set E)
  let S := {y : E | inner ℝ (n i) y ≤ b i ∧ (inner ℝ (n i) y = b i → y ∈ T)}
  have hsub : (X : Set E) ⊆ S := fun y hy =>
    ⟨hle y hy,fun hh => subset_convexHull ℝ _ (Finset.mem_filter.mpr ⟨hy,hh⟩)⟩
  have hc : Convex ℝ S := by
    intro y hy z hz a d ha hd he
    rcases ha.eq_or_lt with rfl|hap
    · rw [zero_add] at he
      simpa [he] using hz
    rcases hd.eq_or_lt with rfl|hdp
    · rw [add_zero] at he
      simpa [he] using hy
    have h1 := mul_le_mul_of_nonneg_left hy.1 ha
    have h2 := mul_le_mul_of_nonneg_left hz.1 hd
    have h3 : a*b i + d*b i = b i := by rw [← add_mul,he,one_mul]
    unfold S
    rw [mem_ofPred_eq,inner_add_right,inner_smul_right,inner_smul_right]
    refine ⟨(add_le_add h1 h2).trans_eq h3,fun hh => ?_⟩
    have hy' : inner ℝ (n i) y = b i := by
      apply mul_left_cancel₀ hap.ne'
      linarith only [h1,h2,h3,hh]
    have hz' : inner ℝ (n i) z = b i := by
      apply mul_left_cancel₀ hdp.ne'
      linarith only [h1,h2,h3,hh]
    exact convex_convexHull ℝ _ (hy.2 hy') (hz.2 hz') ha hd he
  exact (convexHull_min hsub hc hx).2 ht

theorem on_hull (hX : body n b = convexHull ℝ (X : Set E))
    (hx : x ∈ body n b) (ht : inner ℝ (n i) x = b i) :
    x ∈ convexHull ℝ (onPlane X n b i : Set E) :=
  support_hull (fun _ hy => generator_le hX hy i) (hX ▸ hx) ht

def edgeGen (X : Finset E) (n : ι → E) (b : ι → ℝ) (i j : ι) :=
  onPlane (onPlane X n b i) n b j

theorem edge_hull (hX : body n b = convexHull ℝ (X : Set E)) :
    commonFace n b i j ⊆ convexHull ℝ (edgeGen X n b i j : Set E) :=
  fun _ hx => support_hull (fun _ hy => generator_le hX (Finset.mem_filter.mp hy).1 j)
    (on_hull hX hx.1 hx.2.1) hx.2.2

theorem edge_two (hX : body n b = convexHull ℝ (X : Set E))
    (ha : ¬ (commonFace n b i j).Subsingleton) :
    2 ≤ (edgeGen X n b i j).card := by
  by_contra! hh
  have hs : (edgeGen X n b i j : Set E).Subsingleton :=
    fun _ hp _ hq => Finset.card_le_one.mp (by omega : (edgeGen X n b i j).card ≤ 1) _ hp _ hq
  have he := edge_hull (i := i) (j := j) hX
  rw [hs.convex.convexHull_eq] at he
  exact ha (fun _ hp _ hq => hs (he hp) (he hq))

end SteinerCount

