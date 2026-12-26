module

public import SteinerRigid.Target

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRigid
open Steiner SteinerSpread SteinerCount SteinerTriangle SteinerPilot

theorem model_count : icoSet.card = 12 := by
  apply le_antisymm _ count_model
  unfold icoSet
  refine (Finset.card_biUnion_le_card_mul _ _ 6 ?_).trans (Nat.mul_le_mul_right 6 Finset.card_le_two)
  intro u _
  exact (Finset.card_biUnion_le_card_mul _ _ 3 (fun _ _ => Finset.card_le_three)).trans
    (Nat.mul_le_mul_right 3 Finset.card_le_two)

/-- A support estimate in every direction puts an open ball inside
the model, even before any use of the volume inequality. -/
theorem model_interior {X : Finset E} {o : E} {s : ℝ} (h : ModelPoints X o s) :
    o ∈ interior (hull X) := by
  obtain ⟨a,ha,_⟩ := h.support (xyz 0 0 1) (by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
    rw [← real_inner_self_eq_norm_sq,xyz_dot]
    norm_num [xyz])
  have hc : Convex ℝ (hull X) := convex_convexHull _ _
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨s,h.pos,?_⟩)
  intro y hy
  by_contra hno
  obtain ⟨p,hp,hd⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨a,subset_convexHull ℝ (X : Set E) ha⟩ (hull_compact X).isComplete hc y
  have hn := (norm_eq_iInf_iff_real_inner_le_zero hc hp).mp hd
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr (show y ≠ p from fun e => hno (e ▸ hp)))
  let v := ‖y-p‖⁻¹ • (y-p)
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hpos.ne']
  obtain ⟨x,hx,hx'⟩ := h.support v hv
  have hxp : inner ℝ v (x-p) ≤ 0 := by
    unfold v
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hpos).le
      (hn x (subset_convexHull ℝ (X : Set E) hx))
  have hyp : 0 ≤ inner ℝ v (y-p) := by
    unfold v
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    positivity
  have hh := real_inner_le_norm v (y-o)
  rw [hv,one_mul] at hh
  rw [Metric.mem_ball,dist_eq_norm] at hy
  rw [← sub_add_sub_cancel x p o,inner_add_right] at hx'
  rw [← sub_add_sub_cancel y p o,inner_add_right,sub_add_sub_cancel] at hh
  linarith only [hh,hy,hyp,hxp,hx']

def scaled (s : ℝ) := icoSet.image (fun p => s • p)

theorem scaled_count (s : ℝ) : (scaled s).card ≤ 12 :=
  Finset.card_image_le.trans model_count.le

theorem scaled_interior {s : ℝ} (hs : 0 < s) : (interior (hull (scaled s))).Nonempty := by
  have he : (fun p : E => s • p) = ⇑(similarity 0 s (LinearIsometryEquiv.refl ℝ E)) := by
    funext p
    change s • p = 0 + s • p
    rw [zero_add]
  unfold scaled
  rw [he]
  exact ⟨0,model_interior (similarity_model _ hs _)⟩

theorem scaled_eq (s : ℝ) : hull (scaled s) = s • convexHull ℝ icoVertices := by
  rw [hull,scaled,Finset.coe_image,icoSet_eq,← convexHull_smul]
  rfl

theorem scaled_regular {s : ℝ} (hs : 0 < s) : Regular (hull (scaled s)) :=
  ⟨s,IsometryEquiv.refl E,hs,scaled_eq s⟩

theorem model_volume_pos : 0 < volume.real (convexHull ℝ icoVertices) := by
  have hi := scaled_interior (show (0:ℝ) < 1 from one_pos)
  obtain ⟨m,S,hs⟩ := surface_exists hi
  have hp := (surface_count hi (scaled_count 1) hs).1
  rwa [scaled_eq,one_smul] at hp

/-- Every prescribed positive volume is attained by a scaled copy of the
listed twelve points, with the required nonempty interior. -/
theorem attain {V : ℝ} (hV : 0 < V) :
    ∃ s : ℝ, 0 < s ∧ volume.real (hull (scaled s)) = V := by
  let W := volume.real (convexHull ℝ icoVertices)
  have hw : 0 < W := model_volume_pos
  let s := (V/W) ^ ((↑(3 : ℕ) : ℝ)⁻¹)
  have hs : 0 < s := Real.rpow_pos_of_pos (div_pos hV hw) _
  have he : s^3 = V/W := Real.rpow_inv_natCast_pow (div_pos hV hw).le (by decide)
  refine ⟨s,hs,?_⟩
  rw [scaled_eq,dilation _ hs.le,he]
  exact div_mul_cancel₀ _ hw.ne'

end SteinerRigid

