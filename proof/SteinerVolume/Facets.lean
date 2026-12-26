module

public import SteinerVolume.Separation

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
namespace SteinerVolume

variable {ι : Type*}

/-- All cut planes except the current plane and its parallels. This
index set includes planes that touch at a single vertex, or miss the face. -/
abbrev Cuts (n : ι → E) (i : ι) :=
  {j : ι // j ≠ i ∧ tangent (n i) (n j) ≠ 0}

def conormal (n : ι → E) (i : ι) (j : Cuts n i) : F :=
  ‖tangent (n i) (n j)‖⁻¹ • tangent (n i) (n j)

/-- Applied to the original heights, this gives the line offsets.
Applied to the speeds it gives the signed conormal speeds. -/
def offset (n : ι → E) (v : ι → ℝ) (i : ι) (j : Cuts n i) : ℝ :=
  (v j - inner ℝ (n i) (n j) * v i) / ‖tangent (n i) (n j)‖

variable {n : ι → E} {b : ι → ℝ} {i : ι}

theorem unit_conormal (j : Cuts n i) : ‖conormal n i j‖ = 1 := by
  rw [conormal,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr j.property.2)]

theorem inner_conormal (j : Cuts n i) (z : F) :
    inner ℝ (conormal n i j) z =
      inner ℝ (tangent (n i) (n j)) z / ‖tangent (n i) (n j)‖ := by
  rw [conormal,real_inner_smul_left,div_eq_mul_inv,mul_comm]

theorem line_eq (j : Cuts n i) (z : F) :
    inner ℝ (conormal n i j) z = offset n b i j ↔
    inner ℝ (tangent (n i) (n j)) z = b j - inner ℝ (n i) (n j) * b i := by
  rw [inner_conormal,offset,div_left_inj' (norm_ne_zero_iff.mpr j.property.2)]

theorem line_plane (hn : ‖n i‖ = 1) (j : Cuts n i) (z : F) :
    inner ℝ (conormal n i j) z = offset n b i j ↔
    inner ℝ (n j) (join (n i) (b i,z)) = b j := by
  rw [line_eq, inner_join hn]
  constructor <;> intro h <;> linarith

theorem cut_le (hn : ‖n i‖ = 1) (j : Cuts n i) (z : F) :
    inner ℝ (conormal n i j) z ≤ offset n b i j ↔
    inner ℝ (n j) (join (n i) (b i,z)) ≤ b j := by
  rw [inner_conormal, offset, div_le_div_iff_of_pos_right (norm_pos_iff.mpr j.property.2),
    inner_join hn]
  constructor <;> intro h <;> linarith

theorem cut_strict (hs : Exposed n b) (hn : ‖n i‖ = 1) :
    ∃ z : F, ∀ j : Cuts n i, inner ℝ (conormal n i j) z < offset n b i j := by
  obtain ⟨x,hx,h⟩ := hs i
  refine ⟨(split (n i) x).2, ?_⟩
  intro j
  rw [inner_conormal,offset,div_lt_div_iff_of_pos_right (norm_pos_iff.mpr j.property.2)]
  have hj := h j j.property.1
  rw [inner_split hn, hx] at hj
  linarith

theorem face_region (hs : Exposed n b) (hn : ‖n i‖ = 1) :
    face n b i = SteinerPilot.region (conormal n i) (offset n b i) := by
  ext z
  constructor
  · intro h j
    exact (cut_le hn j z).mpr (h j)
  · intro h j
    by_cases he : j = i
    · subst j; rw [self_join hn]
    by_cases hp : tangent (n i) (n j) = 0
    · obtain ⟨p,hp',hstrict⟩ := hs i
      have hj := hstrict j he
      rw [inner_split hn, hp', hp, inner_zero_left] at hj
      rw [inner_join hn, hp, inner_zero_left]
      exact hj.le
    · exact (cut_le hn ⟨j,he,hp⟩ z).mp (h ⟨j,he,hp⟩)

theorem line_separate (hs : Exposed n b) (hn : ‖n i‖ = 1)
    (j k : Cuts n i) (hkj : k ≠ j) :
    {x | inner ℝ (conormal n i j) x = offset n b i j ∧
         inner ℝ (conormal n i k) x = offset n b i k}.Subsingleton := by
  simp only [line_eq]
  exact traces_separate hs hn j.property.1 k.property.1 (fun h => hkj (Subtype.ext h))

theorem offset_shift (n : ι → E) (b v : ι → ℝ) (t : ℝ) (i : ι) :
    offset n (shift b v t) i =
      fun j => offset n b i j + t * offset n v i j := by
  funext j
  unfold offset shift
  ring

end SteinerVolume
