module

public import SteinerPilot.Chart

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace SteinerPilot

variable {ι : Type*} [DecidableEq ι]
/-- A truncation imposed only when applying Fubini in a given chart. -/
def Fits (n : ι → Pt) (b v : ι → ℝ) (i : ι) (R t : ℝ) : Prop :=
  ∀ (U : Finset ι) (p : Pt), p ∈ polygon n (mixed b v U t) →
    |proj (n i) p| ≤ R ∧ |transv (n i) p| ≤ R

/-- The midpoint with a fixed strictly feasible point is feasible in the old polygon.
    This yields one local window for all mixed polygons, even at nonsimple vertices. -/
theorem local_window [Fintype ι] {n : ι → Pt} {b : ι → ℝ} (v : ι → ℝ) (i : ι)
    (hc : IsCompact (polygon n b)) (hi : ∃ o, ∀ j, proj (n j) o < b j) :
    ∃ R : ℝ, |b i| < R ∧ ∀ᶠ t in 𝓝 (0 : ℝ), Fits n b v i R t := by
  obtain ⟨o, ho⟩ := hi
  let expand : Pt → Pt := fun p => (2*p.1-o.1,2*p.2-o.2)
  let size : Pt → ℝ := fun p => max |proj (n i) (expand p)| |transv (n i) (expand p)|
  have hs : Continuous size := by
    unfold size expand proj transv
    dsimp
    fun_prop
  obtain ⟨B,hB⟩ := hc.bddAbove_image hs.continuousOn
  refine ⟨max B (|b i|+1), lt_of_lt_of_le (by linarith : |b i| < |b i|+1)
    (le_max_right _ _), ?_⟩
  have hh : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, proj (n j) o + |t * v j| < b j := by
    rw [Filter.eventually_all]
    intro j
    have hco : Continuous fun t : ℝ => proj (n j) o + |t * v j| := by fun_prop
    exact hco.continuousAt.eventually (gt_mem_nhds (by simpa using ho j))
  filter_upwards [hh] with t ht
  intro U p hp
  let q : Pt := ((p.1+o.1)/2,(p.2+o.2)/2)
  have hq : q ∈ polygon n b := by
    intro j
    have h1 : proj (n j) p ≤ b j + |t * v j| := by
      refine (hp j).trans ?_
      unfold mixed
      split
      · exact add_le_add_right (le_abs_self _) _
      · rw [mul_zero]; exact add_le_add_right (abs_nonneg _) _
    have h2 := ht j
    have hid : proj (n j) q = (proj (n j) p + proj (n j) o) / 2 := by
      unfold proj q; dsimp; ring
    linarith only [hid,h1,h2]
  have hsize : size q ≤ B := hB ⟨q, hq, rfl⟩
  have he : expand q = p := by ext <;> simp [expand, q] <;> ring
  unfold size at hsize
  rw [he] at hsize
  exact max_le_iff.mp (le_trans hsize (le_max_left _ _))

/-- Compact truncation of a normal section. -/
def cap {κ : Type*} (f : κ → ℝ → ℝ → ℝ → ℝ) (R t c : ℝ) : Set Pt :=
  {p | p.1 ∈ Icc (-R) c ∧ p.2 ∈ sectionSet f R t p.1}

theorem mixed_cap {n : ι → Pt} {b v : ι → ℝ} {i : ι} {R t : ℝ}
    (hn : unitN (n i)) (hfit : Fits n b v i R t)
    (U V : Finset ι) (hUV : ∀ j, j ≠ i → (j ∈ V ↔ j ∈ U)) :
    volume.real (polygon n (mixed b v V t)) =
      volume.real (cap (rest n b v i U) R t (mixed b v V t i)) := by
  have he : chart (n i) ⁻¹' polygon n (mixed b v V t) =
      cap (rest n b v i U) R t (mixed b v V t i) := by
    ext p
    constructor
    · intro hp
      change chart (n i) p ∈ polygon n (mixed b v V t) at hp
      obtain ⟨h₁,h₂⟩ := hfit V _ hp
      rw [proj_chart hn] at h₁
      rw [transv_chart hn] at h₂
      have h3 := hp i
      rw [proj_chart hn] at h3
      refine ⟨⟨(abs_le.mp h₁).1, h3⟩, abs_le.mp h₂, ?_⟩
      intro j
      apply sub_nonpos.mpr
      simpa only [mixed, hUV j.val j.property, Prod.mk.eta] using hp j.val
    · rintro ⟨⟨_,hi⟩,_,h⟩ j
      by_cases hj : j = i
      · subst j; rw [proj_chart hn]; exact hi
      · have hj' := h ⟨j,hj⟩
        unfold rest at hj'
        simpa only [mixed, hUV j hj, Prod.mk.eta] using sub_nonpos.mp hj'
  rw [measureReal_def, measureReal_def, ← he, chart_volume hn]

theorem chord_edge {n : ι → Pt} {b v : ι → ℝ} {i : ι} {R : ℝ}
    (hn : unitN (n i)) (hfit : Fits n b v i R 0) (U : Finset ι) :
    chord (rest n b v i U) R 0 (b i) = lengthAt n b i := by
  have he : sectionSet (rest n b v i U) R 0 (b i) = edgeSet n b i := by
    ext z
    constructor
    · rintro ⟨_,h⟩ j
      by_cases hj : j = i
      · subst j; rw [proj_chart hn]
      · have hj' := h ⟨j,hj⟩
        unfold rest at hj'
        rw [mixed_zero] at hj'
        exact sub_nonpos.mp hj'
    · intro h
      have hfit' := hfit U (chart (n i) (b i,z))
      rw [mixed_zero, transv_chart hn] at hfit'
      refine ⟨abs_le.mp (hfit' h).2, ?_⟩
      intro j
      unfold rest
      rw [mixed_zero]
      exact sub_nonpos.mpr (h j)
  unfold chord lengthAt
  rw [he]

end SteinerPilot
