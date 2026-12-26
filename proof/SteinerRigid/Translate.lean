module

public import SteinerRigid.Flip

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRigid
open Steiner SteinerSpread SteinerCount SteinerTriangle SteinerPilot

variable {ι : Type*} {n : ι → E} {b : ι → ℝ} {i j : ι} {x y z u v : E} {k : ℝ}

def aligns (n : ι → E) (b : ι → ℝ) (k : ℝ) (i : ι) (v : E) :=
  (fun p => v+k • p) '' panel n b i = panel n 1 i

theorem matching (h : FrameData n b k) (i : ι) : ∃ v, aligns n b k i v := by
  obtain ⟨p,hp⟩ := h.copies i
  let v := SteinerVolume.join (n i) (1-k*b i,p)
  have hv : inner ℝ (n i) v = 1-k*b i := self_join (h.orig.unit i) _
  have ht (x : E) : tangent (n i) (v+k • x) = p+k • tangent (n i) x := by
    have h1 : tangent (n i) v = p := by rw [tangent,show v = SteinerVolume.join (n i) (1-k*b i,p) from rfl,split_join]
    rw [← h1]
    simp [tangent,SteinerVolume.split]
  have he (x : E) : inner ℝ (n i) x = b i → inner ℝ (n i) (v+k • x) = (1 : ι → ℝ) i := by
    intro hx
    rw [inner_add_right,inner_smul_right,hv,hx,Pi.one_apply]; ring
  refine ⟨v,Set.ext fun x => ?_⟩
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [panel_iff (h.orig.unit i)] at hy ⊢
    rw [hp,ht]
    exact ⟨he y hy.1,_,hy.2,rfl⟩
  · intro hx
    rw [panel_iff (h.orig.unit i),hp] at hx
    obtain ⟨h1,w,hw,hw'⟩ := hx
    let y := SteinerVolume.join (n i) (b i,w)
    have hy : y ∈ panel n b i := ⟨hw,self_join (h.orig.unit i) _⟩
    refine ⟨y,hy,coords_ext (h.orig.unit i) ((he y hy.2).trans h1.symm) ?_⟩
    rw [ht,tangent,show y = SteinerVolume.join (n i) (b i,w) from rfl,split_join]
    exact hw'

theorem shift_edge (h : FrameData n b k) (hi : aligns n b k i u)
    (hj : aligns n b k j v) (he : (commonFace n b i j).Nonempty)
    (hx : shell n i x) (hy : shell n j x) : x+(v-u) ∈ body n 1 := by
  obtain ⟨a,ha,h1,h2⟩ := he
  have hm : u+k • a ∈ panel n 1 i := by rw [← hi]; exact mem_image_of_mem _ ⟨ha,h1⟩
  have hx' := hx.1
  rw [← hi] at hx'
  obtain ⟨p,hp,hp'⟩ := hx'
  change u+k • p = x at hp'
  have hl : inner ℝ (n j) (u+k • a) ≤ inner ℝ (n j) (u+k • p) := by
    rw [hp',hy.1.2]
    exact hm.1 j
  rw [inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,h2] at hl
  have hpj : p ∈ panel n b j :=
    ⟨hp.1,le_antisymm (hp.1 _) (le_of_mul_le_mul_left (le_of_add_le_add_left hl) h.scale)⟩
  have hh : v+k • p ∈ panel n 1 j := by rw [← hj]; exact mem_image_of_mem _ hpj
  rw [← hp',show u+k • p+(v-u) = v+k • p by abel]
  exact hh.1

theorem same_shift (h : FrameData n b k) (hi : aligns n b k i u)
    (hj : aligns n b k j v) (he : (commonFace n b i j).Nonempty)
    (hx : shell n i x) (hy : shell n j x) : u = v := by
  have he' : (commonFace n b j i).Nonempty := by
    obtain ⟨a,ha,h1,h2⟩ := he
    exact ⟨a,ha,h2,h1⟩
  have hs (y : E) (hy : y ∈ body n 1) : ‖y‖^2 ≤ R^2 := by
    have hb := h.ball hy
    rw [Metric.mem_closedBall,dist_zero_right] at hb
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  have h1 := hs _ (shift_edge h hj hi he' hy hx)
  have h2 := hs _ (shift_edge h hi hj he hx hy)
  rw [← neg_sub u v,← sub_eq_add_neg,norm_sub_sq_real] at h2
  rw [norm_add_sq_real] at h1
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith only [h1,h2,hx.2]

end SteinerRigid

