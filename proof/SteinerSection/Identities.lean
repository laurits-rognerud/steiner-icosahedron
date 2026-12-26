module

public import SteinerSection.Comparison

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerSection

variable {ι : Type*} {n : ι → E} {b v : ι → ℝ} {i : ι}

private theorem scale_region {κ : Type*} {a : κ → F} {l : κ → ℝ} {r : ℝ}
    (hr : 0 < r) :
    SteinerPilot.region a (fun j => r * l j) = r • SteinerPilot.region a l := by
  ext x
  rw [mem_smul_set]
  constructor
  · intro hx
    refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' _⟩
    intro j
    rw [inner_smul_right,inv_mul_le_iff₀ hr]
    exact hx j
  · rintro ⟨z,hz,rfl⟩ j
    rw [inner_smul_right]
    exact mul_le_mul_of_nonneg_left (hz j) hr.le

/-- The plane velocities induced by a translation by x in facet coordinates. -/
def translation (n : ι → E) (i : ι) (x : F) (j : ι) : ℝ :=
  inner ℝ (n j) (SteinerVolume.join (n i) (0,x))

theorem translation_offset (hu : ‖n i‖ = 1) (x : F) (j : Cuts n i) :
    offset n (translation n i x) i j = inner ℝ (conormal n i j) x := by
  rw [offset,translation,translation,self_join hu,inner_join hu,inner_conormal]
  simp

variable [Fintype ι]

/-- The signed polygon area identity from the radial derivative. -/
theorem mixed_self (h : Original n b) (i : ι) : mixedArea n b b i = area n b i := by
  have hd : HasDerivAt (fun t => area n (shift b b t) i) (2 * area n b i) 0 := by
    have h0 := (square_deriv 1 1).mul_const (area n b i)
    norm_num at h0
    apply h0.congr_of_eventuallyEq
    have hp : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 + t := by
      have hco : Continuous fun t : ℝ => 1 + t := by fun_prop
      exact hco.continuousAt.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [h.exposed.near h.unit b,hp] with t hs ht
    have he : offset n (shift b b t) i = fun j => (1+t) * offset n b i j := by
      rw [offset_shift]; funext j; ring
    rw [area,area,face_region hs (h.unit i),face_region h.exposed (h.unit i),
      he,scale_region ht,area_scale _ ht.le]
  linarith only [(facet_variation b h.unit h.compact h.exposed i).unique hd]

/-- The length-weighted conormals sum to zero, tested against an
arbitrary displacement x. This also covers signed offsets. -/
theorem balance (h : Original n b) (i : ι) (x : F) :
    ∑ j : Cuts n i, edgeLength n b i j * inner ℝ (conormal n i j) x = 0 := by
  have hp (z : F) :
      0 ≤ ∑ j : Cuts n i, edgeLength n b i j * inner ℝ (conormal n i j) z := by
    have hsub : ({z} : Set F) ⊆ envelope n b (translation n i z) i := by
      rintro _ (rfl : _ = z) j
      rw [translation_offset (h.unit i)]
    have hm := (compact_comparison h isCompact_singleton (singleton_nonempty _) hsub).1
    simp only [mixedArea,translation_offset (h.unit i)] at hm
    linarith only [hm]
  have hn := hp (-x)
  simp only [inner_neg_right,mul_neg,Finset.sum_neg_distrib] at hn
  exact le_antisymm (neg_nonneg.mp hn) (hp x)

/-- A scalar dilation and a translation on the genuine sides determine
the mixed area. Additional cuts have zero edge length. -/
theorem mixed_similarity (h : Original n b) {q : ℝ} {x : F}
    (he : ∀ j : Sides n b i, offset n v i j.val =
      q * offset n b i j.val + inner ℝ (conormal n i j.val) x) :
    mixedArea n b v i = q * area n b i := by
  have hsum : (∑ j : Cuts n i, edgeLength n b i j * offset n v i j) =
      q * (∑ j : Cuts n i, edgeLength n b i j * offset n b i j) +
        ∑ j : Cuts n i, edgeLength n b i j * inner ℝ (conormal n i j) x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : (commonFace n b i j.val).Subsingleton
    · simp [vertex_length_zero j hj]
    · rw [show offset n v i j = q * offset n b i j + inner ℝ (conormal n i j) x
            from he ⟨j,hj⟩]
      ring
  rw [balance h,add_zero] at hsum
  rw [← mixed_self h i,mixedArea,mixedArea,hsum]
  ring

end SteinerSection
