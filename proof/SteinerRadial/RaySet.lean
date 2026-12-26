module

public import SteinerRadial.Weight

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

/-- Parameters for the ray segments beyond a section D, up to the sphere.
The first coordinate is physical height above the origin. -/
def rays (H t : ℝ) (D : Set F) : Set (ℝ × F) :=
  {p | p.2 ∈ D ∧ t ≤ p.1 ∧ p.1 * depth t p.2 ≤ H*t}

/-- At height s the planar coordinates undergo the dilation s/t. -/
def stretch (t : ℝ) (p : ℝ × F) : ℝ × F := (p.1, (p.1/t) • p.2)

def sector (n : E) (H t : ℝ) (D : Set F) : Set E :=
  SteinerVolume.join n '' (stretch t '' rays H t D)

variable {t H : ℝ} {D : Set F}

theorem ray_interval (H : ℝ) (ht : 0 < t) (s : ℝ) (y : F) :
    (s,y) ∈ rays H t D ↔ y ∈ D ∧ s ∈ Icc t (H*t/depth t y) := by
  simp only [rays,mem_ofPred_eq,mem_Icc,le_div_iff₀ (depth_pos ht y)]

theorem rays_compact (H : ℝ) (ht : 0 < t) (hc : IsCompact D) : IsCompact (rays H t D) := by
  have hsub : rays H t D ⊆ Icc t H ×ˢ D := by
    rintro ⟨s,y⟩ ⟨hy,hlo,hhi⟩
    change t ≤ s at hlo
    refine ⟨⟨hlo,?_⟩,hy⟩
    exact (mul_le_mul_iff_left₀ ht).mp ((mul_le_mul_of_nonneg_left (depth_ge t y)
      (ht.le.trans hlo)).trans hhi)
  apply (isCompact_Icc.prod hc).of_isClosed_subset _ hsub
  change IsClosed (Prod.snd ⁻¹' D ∩ ({p : ℝ × F | t ≤ p.1} ∩
    {p : ℝ × F | p.1 * depth t p.2 ≤ H*t}))
  exact (hc.isClosed.preimage continuous_snd).inter
    ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le (by fun_prop) continuous_const))

@[fun_prop] theorem stretch_cont (t : ℝ) : Continuous (stretch t) := by
  unfold stretch
  fun_prop

theorem sector_compact (n : E) (H : ℝ) (ht : 0 < t) (hc : IsCompact D) :
    IsCompact (sector n H t D) :=
  ((rays_compact H ht hc).image (stretch_cont t)).image (join_cont n)

theorem stretch_slice (H t s : ℝ) (D : Set F) :
    {z | (s,z) ∈ stretch t '' rays H t D} = (s/t) • {y | (s,y) ∈ rays H t D} := by
  ext z
  constructor
  · rintro ⟨⟨r,y⟩,hy,he⟩
    change (r, (r/t) • y) = (s,z) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact mem_smul_set.mpr ⟨y,hy,rfl⟩
  · intro hz
    obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hz
    exact ⟨(s,y),hy,rfl⟩

end SteinerRadial

