module

public import SteinerRigid.Neighbor

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRigid
open Steiner SteinerSpread SteinerCount SteinerTriangle SteinerPilot

variable {ι : Type*} {n : ι → E} {b : ι → ℝ} {i j : ι}
  {x y z u v : E} {k : ℝ}

theorem face_disk (h : FrameData n b k) (i : ι) : disk r ⊆ face n 1 i := by
  obtain ⟨U,hU⟩ := h.shape i
  intro a ha
  rw [hU,mem_preimage]
  exact triangle_disk rp.le (disk_mem.mpr (by rw [U.norm_map]; exact disk_mem.mp ha))

theorem cosine (h : FrameData n b k) (j : Cuts n i) :
    (1+r^2)*inner ℝ (n i) (n j) ≤ 1-r^2 := by
  let c := inner ℝ (n i) (n j)
  have hp : 0 < ‖tangent (n i) (n j)‖ := norm_pos_iff.mpr j.property.2
  have hd := disk_offset rp.le (h.orig.unit i) (face_disk h i) j
  rw [offset,Pi.one_apply,Pi.one_apply,mul_one,le_div_iff₀ hp] at hd
  have hs : 0 < 1-c := (mul_pos rp hp).trans_le hd
  have he := pow_le_pow_left₀ (mul_pos rp hp).le hd 2
  rw [mul_pow,sine_sq (h.orig.unit _) (h.orig.unit _)] at he
  apply le_of_mul_le_mul_left _ hs
  unfold c
  linarith only [he]

theorem normal_sum (h : FrameData n b k) (j : Cuts n i)
    (hx : shell n i x) (hy : shell n i y)
    (hx' : shell n j.val x) (hy' : shell n j.val y) (hne : x ≠ y) :
    (1+r^2) • (n i+n j) = x+y := by
  have hs := (complete_pair (h.orig.unit i) (h.shape i) hx hy hne).2.1
  have ht : inner ℝ (n i+n j) (x+y) = 4 := by
    rw [inner_add_left,inner_add_right,inner_add_right,hx.1.2,hy.1.2,hx'.1.2,hy'.1.2]
    norm_num
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have he : ‖(1+r^2) • (n i+n j)-(x+y)‖^2 ≤ 0 := by
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_pow,
      norm_add_sq_real,h.orig.unit,h.orig.unit,real_inner_smul_left,ht,hs]
    linarith only [mul_le_mul_of_nonneg_left (cosine h j) (show 0 ≤ 1+r^2 by positivity)]
  nlinarith only [he]

def flip (x y z : E) := (1-r) • (x+y) - z

/-- The adjacent vertex is determined by the shared edge and the
opposite vertex, in coordinates centered at the comparison sphere. -/
theorem flip_triple (h : FrameData n b k) (j : Cuts n i) (ht : Triple n i x y z)
    (hx : shell n j.val x) (hy : shell n j.val y) :
    Triple n j.val x y (flip x y z) := by
  obtain ⟨ha,hb,_,hne,_,_,he⟩ := ht
  have hs := normal_sum h j ha hb hx hy hne
  have hf : (3-r) • (x+y) = (3:ℝ) • (n i+n j) := by
    rw [← hs,smul_smul,show (3-r)*(1+r^2) = 3 by
      rw [show 1+r^2 = 3*r by linarith only [r_eq]]; linarith only [r_eq]]
  have hz : flip x y z = (3:ℝ) • n j.val - (x+y) := by
    unfold flip
    apply add_right_cancel (b := z)
    rw [sub_add_cancel,show z = (3:ℝ) • n i - (x+y) by rw [← he]; abel]
    calc
      _ = (3-r) • (x+y) - (x+y) - (x+y) := by module
      _ = _ := by rw [hf]; module
  rw [hz]
  exact (complete_pair (h.orig.unit _) (h.shape _) hx hy hne).1

end SteinerRigid

