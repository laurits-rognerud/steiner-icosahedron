module

public import SteinerSection.Planar

public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerSection

variable {ι : Type*} [Fintype ι] {n : ι → E} {b d v : ι → ℝ} {i : ι}

/-- Changing the speeds of planes that miss the facet or meet it only
at a vertex leaves the signed mixed area unchanged. -/
theorem mixed_of_sides {w : ι → ℝ}
    (he : ∀ j : Sides n b i, offset n w i j.val = offset n v i j.val) :
    mixedArea n b w i = mixedArea n b v i := by
  unfold mixedArea
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : (commonFace n b i j.val).Subsingleton
  · rw [vertex_length_zero j hj, zero_mul, zero_mul]
  · rw [show offset n w i j = offset n v i j from he ⟨j,hj⟩]

/-- Extend a comparison on the old sides to *all* cuts by choosing
sufficiently large offsets on the missing constraints. -/
theorem extend_offsets (hu : ‖n i‖ = 1) {K : Set F} (hk : IsCompact K)
    (hsub : K ⊆ envelope n b v i) :
    ∃ w : ι → ℝ, mixedArea n b w i = mixedArea n b v i ∧
      K ⊆ SteinerPilot.region (conormal n i) (offset n w i) := by
  have hb (j : ι) : ∃ M : ℝ, ∀ x ∈ K,
      inner ℝ (n j) (SteinerVolume.join (n i) (v i,x)) ≤ M := by
    have hco : Continuous (fun x : F =>
        inner ℝ (n j) (SteinerVolume.join (n i) (v i,x))) := by fun_prop
    obtain ⟨M,hM⟩ := hk.bddAbove_image hco.continuousOn
    exact ⟨M,fun x hx => hM ⟨x,hx,rfl⟩⟩
  let M (j : ι) := (hb j).choose
  let w (j : ι) :=
    if j = i ∨ ¬ (commonFace n b i j).Subsingleton then v j else M j
  have hi : w i = v i := by simp [w]
  have he (j : Sides n b i) : offset n w i j.val = offset n v i j.val := by
    have hj : w j.val = v j.val := ite_eq_left (Or.inr j.property)
    rw [offset,offset,hj,hi]
  refine ⟨w,mixed_of_sides he,?_⟩
  intro x hx j
  by_cases hj : (commonFace n b i j.val).Subsingleton
  · rw [cut_le hu,hi]
    have hw : w j = M j := ite_eq_right (not_or.mpr ⟨j.property.1,not_not.mpr hj⟩)
    rw [hw]
    exact (hb j).choose_spec x hx
  · exact (he ⟨j,hj⟩).symm ▸ hsub hx ⟨j,hj⟩

/-- A comparison set inside all the moving cut lines is a valid
Minkowski summand for the displaced polygon when t is small and positive. -/
theorem face_sum_near (h : Original n b) {K : Set F}
    (hk : K ⊆ SteinerPilot.region (conormal n i) (offset n v i)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), IsCompact (face n (shift b v t) i) ∧
      face n b i + t • K ⊆ face n (shift b v t) i := by
  filter_upwards [(regular_near h.inside h.compact v).filter_mono nhdsWithin_le_nhds,
    (h.exposed.near h.unit v).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t hc hs ht
  refine ⟨face_compact hc.1 i (h.unit i),?_⟩
  rw [face_region h.exposed (h.unit i),face_region hs (h.unit i),offset_shift]
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp hz
  obtain ⟨p,hp,rfl⟩ := Set.mem_smul_set.mp hy
  intro j
  rw [inner_add_right,inner_smul_right]
  exact add_le_add (hx j) (mul_le_mul_of_nonneg_left (hk hp j) (show (0:ℝ) < t from ht).le)

/-- Any compact nonempty set inside the old side constraints obeys
the mixed-area comparison. -/
theorem compact_comparison (h : Original n b) {K : Set F}
    (hk : IsCompact K) (hne : K.Nonempty) (hsub : K ⊆ envelope n b v i) :
    0 ≤ mixedArea n b v i ∧ volume.real K ≤ mixedArea n b v i ^ 2 / area n b i := by
  obtain ⟨w,he,hk'⟩ := extend_offsets (h.unit i) hk hsub
  rw [← he]
  exact planar_comparison (R := fun t => face n (shift b w t) i)
    (h.face_cp i) (h.face_ne i) (h.area_pos i) hk hne
    (by simp) (facet_variation w h.unit h.compact h.exposed i) (face_sum_near h hk')

/-- Equation (3) for every compact nonempty comparison polyhedron.
The comparison body and the support section may have empty interior. -/
theorem support_section (h : Original n b) (hc : IsCompact (body n d))
    (hne : (body n d).Nonempty) (i : ι) :
    0 ≤ mixedArea n b (supports n d) i ∧
      volume.real (sectionAt n d i) ≤ mixedArea n b (supports n d) i ^ 2 / area n b i :=
  compact_comparison h (section_compact (h.unit i) hc hne) (section_nonempty (h.unit i) hc hne)
    (section_subset b (h.unit i) hc hne)

/-- Page 3, equation (3), with the same geometric inputs as equation (2). -/
theorem equation_three (hn : ∀ i, ‖n i‖ = 1) (hb : ∀ i, 0 < b i)
    (hc : IsCompact (body n b)) (hs : Exposed n b) (hd : ∀ i, 0 < d i) (i : ι) :
    let m := mixedArea n b (supports n d) i
    0 ≤ m ∧ volume.real (sectionAt n d i) ≤ m^2 / area n b i :=
  support_section ⟨hn,hc,origin_inside hb,hs⟩ (compact_other hb hc d)
    (origin_inside hd).nonempty i

end SteinerSection
