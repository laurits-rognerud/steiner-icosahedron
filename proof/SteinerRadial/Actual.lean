module

public import SteinerRadial.Equality
public import SteinerRadial.Formula
public import SteinerRadial.Rearrangement
public import SteinerRadial.ModelArea
public import SteinerSpread

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

open Steiner SteinerSpread SteinerSection

variable {ι : Type*} {n : ι → E} {b d : ι → ℝ} {i : ι}

/-- The proposed upper bound for a plane does not have to equal its support. -/
theorem requested_empty (hn : ‖n i‖ = 1) (hc : IsCompact (body n d))
    (hne : (body n d).Nonempty) (hs : supports n d i ≠ d i) : face n d i = ∅ := by
  apply eq_empty_of_forall_notMem
  intro y hy
  have hmax : inner ℝ (n i) (SteinerVolume.join (n i) (d i,y)) ≤ supports n d i :=
    (supports_max hc hne i).2 ⟨_,hy,rfl⟩
  rw [self_join hn] at hmax
  exact hs (le_antisymm (supports_le hc hne i) hmax)

theorem requested_eq (hs : supports n d i = d i) : face n d i = sectionAt n d i := by
  unfold face sectionAt
  rw [hs]

theorem inactive_zero (hn : ‖n i‖ = 1) (hc : IsCompact (body n d))
    (hne : (body n d).Nonempty) (hs : supports n d i ≠ d i) (H : ℝ) :
    contribution n d H i = 0 := by
  rw [contribution,requested_empty hn hc hne hs,flux,setIntegral_empty]

variable [Fintype ι]

/-- The unclipped model inradius when a requested plane is attained. -/
def raw (n : ι → E) (b d : ι → ℝ) (i : ι) (z : ℝ) : ℝ :=
  mixedArea n b (supports n d) i / (scaledArea (area n b i) * z)

def outerFace (n : ι → E) (b d : ι → ℝ) (i : ι) : Set F :=
  envelope n b (supports n d) i

theorem raw_nonneg (h : Candidate n b (slack (Fintype.card ι)))
    (hd : ∀ j, 0 < d j) (i : ι) {z : ℝ} (hz : 0 < z) : 0 ≤ raw n b d i z := by
  have hc := compact_other h.heights h.shape.compact d
  have hm := (support_section h.shape hc (origin_inside hd).nonempty i).1
  exact div_nonneg hm (mul_pos (strengthened_five h i).2.2.1 hz).le

theorem active_radius (ht : 0 < d i) (hs : supports n d i = d i) (Z : ι → ℝ) :
    radius n b d Z i = min (Y R (d i)) (raw n b d i (Z i)) := by
  rw [radius,hs,mul_assoc (d i),mul_div_mul_left _ _ ht.ne']
  rfl

theorem raw_area (ha : 0 < area n b i) {z k : ℝ} (hk : 0 < k) (hz : z^2 = k/20) :
    k * raw n b d i z ^ 2 = mixedArea n b (supports n d) i ^ 2 / area n b i := by
  rw [raw,div_pow,mul_pow,hz,scaledArea,Real.sq_sqrt (by positivity)]
  field_simp

end SteinerRadial

