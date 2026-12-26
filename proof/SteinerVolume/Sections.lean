module

public import SteinerVolume.Body
public import SteinerVolume.Slab

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
namespace SteinerVolume

variable {ι : Type*} [DecidableEq ι]

def mixed (b v : ι → ℝ) (U : Finset ι) (t : ℝ) (i : ι) : ℝ :=
  b i + t * (if i ∈ U then v i else 0)

@[simp] theorem mixed_zero (b v : ι → ℝ) (U : Finset ι) : mixed b v U 0 = b := by
  ext; simp [mixed]

def rest (n : ι → E) (b v : ι → ℝ) (i : ι) (U : Finset ι)
    (j : {j // j ≠ i}) (t s : ℝ) (z : F) : ℝ :=
  inner ℝ (n j) (join (n i) (s,z)) - mixed b v U t j

theorem rest_cont (n : ι → E) (b v : ι → ℝ) (i : ι) (U : Finset ι) :
    ∀ j, Continuous fun p : ℝ × ℝ × F => rest n b v i U j p.1 p.2.1 p.2.2 := by
  intro j
  unfold rest mixed
  dsimp
  fun_prop

theorem rest_null {n : ι → E} {b : ι → ℝ} (v : ι → ℝ) (i : ι) (U : Finset ι)
    (hn : ‖n i‖ = 1) (hs : Exposed n b) :
    ∀ j, ∀ᵐ z : F, rest n b v i U j 0 (b i) z ≠ 0 := by
  intro j
  let a := tangent (n i) (n j)
  let c := b j - inner ℝ (n i) (n j) * b i
  let S : AffineSubspace ℝ F := ⟨{z | inner ℝ a z = c}, by
    intro r p q w hp hq hw
    simp only [mem_ofPred_eq] at *
    rw [vsub_eq_sub, vadd_eq_add, inner_add_right,inner_smul_right,inner_sub_right,hp,hq,hw]
    ring⟩
  have hproper : S ≠ ⊤ := by
    obtain ⟨x,hx,hj⟩ := hs i
    intro he
    have hmem : (split (n i) x).2 ∈ S := by
      rw [he]; exact AffineSubspace.mem_top _ _ _
    change inner ℝ (tangent (n i) (n j)) (split (n i) x).2 =
      b j - inner ℝ (n i) (n j) * b i at hmem
    have h := hj j j.property
    rw [inner_split hn, hx, hmem] at h
    linarith
  apply ae_iff.mpr
  refine measure_mono_null ?_ (Measure.addHaar_affineSubspace volume S hproper)
  intro z hz
  simp only [mem_ofPred_eq, not_ne_iff, rest, mixed_zero, sub_eq_zero, inner_join hn] at hz
  change inner ℝ (tangent (n i) (n j)) z = b j - inner ℝ (n i) (n j) * b i
  linarith

def Fits (n : ι → E) (b v : ι → ℝ) (i : ι) (R t : ℝ) : Prop :=
  ∀ (U : Finset ι) (p : E), p ∈ body n (mixed b v U t) →
    |inner ℝ (n i) p| ≤ R ∧ ‖(split (n i) p).2‖ ≤ R

theorem local_window [Fintype ι] {n : ι → E} {b : ι → ℝ} (v : ι → ℝ) (i : ι)
    (hc : IsCompact (body n b)) (hi : InteriorPoint n b) :
    ∃ R : ℝ, |b i| < R ∧ ∀ᶠ t in 𝓝 (0 : ℝ), Fits n b v i R t := by
  obtain ⟨K,hK,hsub⟩ := expansion hi hc v
  let size (p : E) := max |inner ℝ (n i) p| ‖(split (n i) p).2‖
  have hs : Continuous size := by unfold size; fun_prop
  obtain ⟨D,hD⟩ := hK.bddAbove_image hs.continuousOn
  refine ⟨max D (|b i|+1), lt_of_lt_of_le (by linarith : |b i| < |b i|+1)
    (le_max_right _ _), ?_⟩
  filter_upwards [hsub] with t ht U p hp
  have hpK : p ∈ K := by
    refine ht (mixed b v U t) ?_ hp
    intro j
    unfold mixed
    split
    · exact add_le_add_right (le_abs_self _) _
    · rw [mul_zero]; exact add_le_add_right (abs_nonneg _) _
  exact max_le_iff.mp ((show size p ≤ D from hD ⟨p,hpK,rfl⟩).trans (le_max_left _ _))

theorem mixed_cap {n : ι → E} {b v : ι → ℝ} {i : ι} {R t : ℝ}
    (hn : ‖n i‖ = 1) (hfit : Fits n b v i R t)
    (U V : Finset ι) (hUV : ∀ j, j ≠ i → (j ∈ V ↔ j ∈ U)) :
    volume.real (body n (mixed b v V t)) =
      volume.real (cap (rest n b v i U) R t (mixed b v V t i)) := by
  have he : join (n i) ⁻¹' body n (mixed b v V t) =
      cap (rest n b v i U) R t (mixed b v V t i) := by
    ext p
    constructor
    · intro hp
      change join (n i) p ∈ body n (mixed b v V t) at hp
      obtain ⟨h₁,h₂⟩ := hfit V _ hp
      rw [self_join hn] at h₁
      rw [split_join] at h₂
      have h3 := hp i
      rw [self_join hn] at h3
      refine ⟨⟨(abs_le.mp h₁).1, h3⟩, by simpa [Metric.mem_closedBall] using h₂, ?_⟩
      intro j
      apply sub_nonpos.mpr
      simpa only [mixed, hUV j.val j.property, Prod.mk.eta] using hp j.val
    · rintro ⟨⟨_,hi⟩,_,h⟩ j
      by_cases hj : j = i
      · subst j; rw [self_join hn]; exact hi
      · have hj' := h ⟨j,hj⟩
        unfold rest at hj'
        simpa only [mixed, hUV j hj, Prod.mk.eta] using sub_nonpos.mp hj'
  rw [← he, (join_preserving (n i)).measureReal_preimage (body_closed _ _).measurableSet.nullMeasurableSet]

theorem chord_face {n : ι → E} {b v : ι → ℝ} {i : ι} {R : ℝ}
    (hn : ‖n i‖ = 1) (hfit : Fits n b v i R 0) (U : Finset ι) :
    chord (rest n b v i U) R 0 (b i) = area n b i := by
  have he : sectionSet (rest n b v i U) R 0 (b i) = face n b i := by
    ext z
    constructor
    · rintro ⟨_,h⟩ j
      by_cases hj : j = i
      · subst j; rw [self_join hn]
      · have hj' := h ⟨j,hj⟩
        unfold rest at hj'
        rw [mixed_zero] at hj'
        exact sub_nonpos.mp hj'
    · intro h
      have hfit' := hfit U (join (n i) (b i,z))
      rw [mixed_zero, split_join] at hfit'
      refine ⟨by simpa [Metric.mem_closedBall] using (hfit' h).2, ?_⟩
      intro j
      unfold rest
      rw [mixed_zero]
      exact sub_nonpos.mpr (h j)
  unfold chord area
  rw [he]

end SteinerVolume

