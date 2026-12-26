module

public import SteinerVolume.Sections
public import Mathlib.Analysis.Calculus.Deriv.Comp

public section

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
namespace SteinerVolume

variable {ι : Type*} [Fintype ι]

theorem insert_deriv [DecidableEq ι] {n : ι → E} {b : ι → ℝ} (v : ι → ℝ)
    (hn : ∀ i, ‖n i‖ = 1) (hc : IsCompact (body n b))
    (hi : InteriorPoint n b) (hs : Exposed n b)
    (U : Finset ι) (i : ι) (hu : i ∉ U) :
    HasDerivAt (fun t =>
        volume.real (body n (mixed b v (insert i U) t)) -
        volume.real (body n (mixed b v U t))) (v i * area n b i) 0 := by
  obtain ⟨R,hR,hfit⟩ := local_window v i hc hi
  let f := rest n b v i U
  have hf := rest_cont n b v i U
  have hcont := chord_cont f hf R (b i) (rest_null v i U (hn i) hs)
  have hbase : -R < b i := (abs_lt.mp hR).1
  have hmov : ∀ᶠ t in 𝓝 (0 : ℝ), -R < b i + t * v i := by
    have h : Continuous (fun t : ℝ => b i + t*v i) := by fun_prop
    exact h.continuousAt.eventually (lt_mem_nhds (by simpa using hbase))
  have hint : ∀ᶠ t in 𝓝 (0 : ℝ),
      IntervalIntegrable (chord f R t) volume (b i) (b i + t * v i) := by
    filter_upwards [hmov] with t ht
    exact (cap_integral f hf R t (b i) hbase.le).1.symm.trans
      (cap_integral f hf R t _ ht.le).1
  have hderiv := SteinerPilot.swept_deriv (chord f R) (b i) (v i) hcont hint
  have hf0 : Fits n b v i R 0 := hfit.self_of_nhds
  rw [← chord_face (hn i) hf0 U]
  apply hderiv.congr_of_eventuallyEq
  filter_upwards [hmov,hfit] with t ht hft
  have hsame : ∀ j, j ≠ i → (j ∈ insert i U ↔ j ∈ U) := by
    intro j hj; simp [hj]
  have hnew : mixed b v (insert i U) t i = b i + t * v i := by simp [mixed]
  have hold : mixed b v U t i = b i := by simp [mixed,hu]
  dsimp
  rw [mixed_cap (hn i) hft U (insert i U) hsame, mixed_cap (hn i) hft U U (by simp),
      hnew, hold, (cap_integral f hf R t _ ht.le).2,
      (cap_integral f hf R t _ hbase.le).2]
  exact intervalIntegral.integral_interval_sub_left (cap_integral f hf R t _ ht.le).1
    (cap_integral f hf R t _ hbase.le).1

theorem first_variation {n : ι → E} {b : ι → ℝ} (v : ι → ℝ)
    (hn : ∀ i, ‖n i‖ = 1) (hc : IsCompact (body n b))
    (hi : InteriorPoint n b) (hs : Exposed n b) :
    HasDerivAt (W n b v)
      (∑ i, v i * area n b i) 0 := by
  classical
  unfold W shift
  have h : ∀ U : Finset ι,
      HasDerivAt (fun t => volume.real (body n (mixed b v U t)))
        (∑ i ∈ U, v i * area n b i) 0 := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      have he : ∀ t, mixed b v ∅ t = b := by intro t; ext; simp [mixed]
      simpa only [he,Finset.sum_empty] using
        (hasDerivAt_const (0 : ℝ) (volume.real (body n b)))
    | @insert i U hu ih =>
      have ha := (insert_deriv v hn hc hi hs U i hu).fun_add ih
      rw [Finset.sum_insert hu]
      simpa only [sub_add_cancel] using ha
  have he : ∀ t, mixed b v Finset.univ t = (fun i => b i + t * v i) := by
    intro t; ext i; simp [mixed]
  simpa only [he] using h Finset.univ

/-- In a neighborhood of the origin, every derivative is given by the
current facet areas. No constancy of the face lattice is assumed. -/
theorem first_variation_near {n : ι → E} {b : ι → ℝ} (v : ι → ℝ)
    (hn : ∀ i, ‖n i‖ = 1) (hc : IsCompact (body n b))
    (hi : InteriorPoint n b) (hs : Exposed n b) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (W n b v)
      (∑ i, v i * area n (shift b v t) i) t := by
  filter_upwards [regular_near hi hc v, hs.near hn v] with t ht hs'
  have h := first_variation v hn ht.1 ht.2 hs'
  have hh := h.comp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  rw [mul_one] at hh
  have he : W n (shift b v t) v ∘ (fun x => x - t) = W n b v := by
    funext x
    have e : shift (shift b v t) v (x-t) = shift b v x := by
      ext i; unfold shift; ring
    simp only [Function.comp_apply, W, e]
  rwa [he] at hh

end SteinerVolume
