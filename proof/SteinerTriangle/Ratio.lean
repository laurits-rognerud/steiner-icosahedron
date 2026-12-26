module

public import SteinerTriangle.Scale

public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

open Steiner SteinerSpread SteinerSection

variable {ι : Type*} [Fintype ι] {n : ι → E} {b d : ι → ℝ} {i : ι}

omit [Fintype ι] in
theorem unit_exposed (h : Original n b) (hd : ∀ j, d j = 1) : Exposed n d := by
  intro j
  refine ⟨n j,?_,?_⟩
  · rw [real_inner_self_eq_norm_sq,h.unit,hd,one_pow]
  · intro k hkj
    have hne := (distinct_normals h.exposed).ne hkj
    have hpos := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    rw [norm_sub_sq_real,h.unit,h.unit] at hpos
    rw [hd]
    linarith only [hpos]

theorem volume_model (h : Candidate n b (slack (Fintype.card ι)))
    (h20 : Fintype.card ι = 20) (hd : ∀ j, d j = 1)
    (hc : ∀ j, Centered (face n d j) r) : volume.real (body n d) = V₀ := by
  have hk := compact_other h.heights h.shape.compact d
  have hd' : ∀ j, 0 < d j := fun j => by rw [hd]; exact one_pos
  have hp := pyramid h.shape.unit hk (origin_inside hd') (unit_exposed h.shape hd)
  have ha (j : ι) : area n d j = 3*Real.sqrt 3*r^2 :=
    (hc j).area_eq (by linarith only [r_bounds.1])
  simp only [weighted,hd,one_mul,ha,Finset.sum_const,Finset.card_univ,h20,nsmul_eq_mul,
    Nat.cast_ofNat] at hp
  unfold V₀
  linarith only [hp]

/-- The candidate bound is forced to be exact. This uses only the
inequality in the volume comparison, with no uniqueness assumption. -/
theorem exact_ratio (h : Candidate n b (slack (Fintype.card ι)))
    (h20 : Fintype.card ι = 20) (hd : ∀ j, d j = 1)
    (hc : ∀ j, Centered (face n d j) r) :
    c * volume.real (body n b)^2 = 1 := by
  have hp := pow_pos h.volume_pos 2
  have hupper := h.ratio
  rw [h20,show slack 20 = 0 by norm_num [slack],add_zero,mul_one,div_le_iff₀ hp] at hupper
  have hk := compact_other h.heights h.shape.compact d
  have hd' : ∀ j, 0 < d j := fun j => by rw [hd]; exact one_pos
  have hl := volume_comparison d h.shape.unit h.shape.compact h.shape.inside
    h.shape.exposed hk (origin_inside hd').nonempty Subset.rfl
  have hw : weighted n b d = 1 := by simpa only [weighted,hd,one_mul] using h.surface
  rw [volume_model h h20 hd hc,hw,one_pow,le_div_iff₀ (by positivity)] at hl
  exact le_antisymm (by rw [← scale_eq]; linarith only [hl]) hupper

end SteinerTriangle

