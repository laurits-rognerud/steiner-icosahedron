module

public import SteinerRadial.Deficit

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

theorem plane_null (a : E) (c : ℝ) (hp : ∃ x, inner ℝ a x ≠ c) :
    volume {x | inner ℝ a x = c} = 0 := by
  let S : AffineSubspace ℝ E := ⟨{x | inner ℝ a x = c}, by
    intro r p q w hp hq hw
    simp only [mem_ofPred_eq] at *
    rw [vsub_eq_sub,vadd_eq_add,inner_add_right,inner_smul_right,inner_sub_right,hp,hq,hw]
    ring⟩
  have hne : S ≠ ⊤ := by
    intro h
    obtain ⟨x,hx⟩ := hp
    apply hx
    change x ∈ S
    rw [h]
    exact AffineSubspace.mem_top _ _ _
  exact Measure.addHaar_affineSubspace volume S hne

variable {ι : Type*} {n : ι → E} {d : ι → ℝ} {H : ℝ} {i j : ι}

def patch (n : ι → E) (d : ι → ℝ) (H : ℝ) (i : ι) : Set E :=
  sector (n i) H (d i) (face n d i)

theorem patch_max (hn : ‖n i‖ = 1) (ht : 0 < d i) {x : E} (hx : x ∈ patch n d H i) :
    d i ≤ inner ℝ (n i) x ∧ ∀ j, d i * inner ℝ (n j) x ≤ d j * inner ℝ (n i) x := by
  obtain ⟨_,y,hy,r,hr,rfl⟩ := (sector_iff ht).mp hx
  have he : inner ℝ (n i) (r • SteinerVolume.join (n i) (d i,y)) = r * d i := by
    rw [inner_smul_right,self_join hn]
  rw [he]
  refine ⟨le_mul_of_one_le_left ht.le hr,?_⟩
  intro j
  rw [inner_smul_right]
  have hj := mul_le_mul_of_nonneg_left (hy j)
    (mul_nonneg ht.le (zero_le_one.trans hr))
  linarith only [hj]

theorem body_patch_null (hn : ‖n i‖ = 1) (ht : 0 < d i) :
    AEDisjoint volume (body n d) (patch n d H i) := by
  have hplane := plane_null (n i) (d i) ⟨0,by simpa using ht.ne⟩
  exact measure_mono_null (fun x hx => le_antisymm (hx.1 i)
    (patch_max hn ht hx.2).1) hplane

/-- Shared rays for distinct normalized planes lie in a proper plane through zero. -/
theorem patches_null (hn : ∀ k, ‖n k‖ = 1) (hd : ∀ k, 0 < d k)
    (hij : n i ≠ n j) : AEDisjoint volume (patch n d H i) (patch n d H j) := by
  let a := d i • n j - d j • n i
  have ha : a ≠ 0 := by
    intro he
    have he' := sub_eq_zero.mp he
    have hh := congrArg norm he'
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (hd _),hn,mul_one] at hh
    rw [hh] at he'
    exact hij ((smul_right_injective _ (hd j).ne') he').symm
  have hh : inner ℝ a a ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact (pow_pos (norm_pos_iff.mpr ha) 2).ne'
  refine measure_mono_null ?_ (plane_null a 0 ⟨a,hh⟩)
  intro x hx
  change inner ℝ (d i • n j - d j • n i) x = 0
  rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,sub_eq_zero]
  exact le_antisymm ((patch_max (hn i) (hd i) hx.1).2 j)
    ((patch_max (hn j) (hd j) hx.2).2 i)

end SteinerRadial

