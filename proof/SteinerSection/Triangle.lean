module

public import SteinerSection.ThreeSides

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerSection

def homothet (z : F) (q : ℝ) (P : Set F) : Set F := (fun x => z + q • x) '' P

theorem homothet_area (P : Set F) (z : F) {q : ℝ} (hq : 0 ≤ q) :
    volume.real (homothet z q P) = q^2 * volume.real P := by
  have he : homothet z q P = (fun y => -z + y) ⁻¹' (q • P) := by
    ext y
    rw [mem_preimage,mem_smul_set]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,by simp⟩
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx,by simp [he]⟩
  rw [he,← area_scale P hq,measureReal_def,measureReal_def,measure_preimage_add]

theorem homothet_zero {P : Set F} (hp : P.Nonempty) (z : F) :
    homothet z 0 P = {z} := by
  ext y
  constructor
  · rintro ⟨x,_,rfl⟩; simp
  · rintro (rfl : y = z)
    obtain ⟨x,hx⟩ := hp
    exact ⟨x,hx,by simp⟩

variable {ι : Type*} [Fintype ι] {n : ι → E} {b d v : ι → ℝ} {i : ι}

/-- Equality of shapes, including the zero-scale case. -/
theorem envelope_similarity (h : Original n b) {q : ℝ} {z : F} (hq : 0 ≤ q)
    (he : ∀ j : Sides n b i, offset n v i j.val =
      q * offset n b i j.val + inner ℝ (conormal n i j.val) z) :
    envelope n b v i = homothet z q (face n b i) := by
  ext x
  constructor
  · intro hx
    have hle (j : Sides n b i) :
        inner ℝ (conormal n i j.val) (x-z) ≤ q * offset n b i j.val := by
      have hj := hx j
      rw [he j] at hj
      rw [inner_sub_right]
      linarith only [hj]
    rcases hq.eq_or_lt with h0|hp
    · subst q
      have hxz : x - z = 0 := by
        apply no_recession (i := i) h
        intro j
        simpa using hle j
      rw [homothet_zero (h.face_ne i),mem_singleton_iff]
      exact sub_eq_zero.mp hxz
    · refine ⟨q⁻¹ • (x-z),?_,?_⟩
      · rw [← original_envelope h i]
        intro j
        rw [inner_smul_right, inv_mul_le_iff₀ hp]
        exact hle j
      · dsimp only
        rw [smul_inv_smul₀ hp.ne',add_comm,sub_add_cancel]
  · rintro ⟨y,hy,rfl⟩ j
    have hj := face_subset b b (h.unit i) hy j
    rw [he j,inner_add_right,inner_smul_right,add_comm]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hj hq) _

/-- The triangular envelope is a translate of the old triangle scaled by
m/a. The actual support section may satisfy additional inequalities. -/
theorem triangle_envelope (h : Original n b) (hk : Nat.card (Sides n b i) = 3)
    (hne : (envelope n b v i).Nonempty) :
    (∃ z, envelope n b v i =
      homothet z (mixedArea n b v i / area n b i) (face n b i)) ∧
      volume.real (envelope n b v i) = mixedArea n b v i ^ 2 / area n b i := by
  have ha := h.area_pos i
  have hq := div_nonneg (envelope_comparison h hne).1 ha.le
  obtain ⟨z,hz⟩ := triangle_offsets h hk v
  have he := envelope_similarity h hq hz
  refine ⟨⟨z,he⟩,?_⟩
  rw [he,homothet_area _ _ hq]
  change (mixedArea n b v i / area n b i)^2 * area n b i = _
  field_simp

theorem triangle_support (h : Original n b) (hk : Nat.card (Sides n b i) = 3)
    (hc : IsCompact (body n d)) (hne : (body n d).Nonempty) :
    let s := supports n d
    let m := mixedArea n b s i
    let a := area n b i
    let T := envelope n b s i
    sectionAt n d i ⊆ T ∧ (∃ z, T = homothet z (m/a) (face n b i)) ∧
      volume.real T = m^2/a := by
  have hsub := section_subset b (h.unit i) hc hne
  exact ⟨hsub,triangle_envelope h hk ((section_nonempty (h.unit i) hc hne).mono hsub)⟩

theorem triangle_zero (h : Original n b) (hk : Nat.card (Sides n b i) = 3)
    (hne : (envelope n b v i).Nonempty) (hz : mixedArea n b v i = 0) :
    ∃ z, envelope n b v i = {z} := by
  obtain ⟨z,he⟩ := (triangle_envelope h hk hne).1
  exact ⟨z,by rw [he,hz,zero_div,homothet_zero (h.face_ne i)]⟩

end SteinerSection
