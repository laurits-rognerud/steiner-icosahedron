module

public import SteinerRigid.Translate

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRigid
open Steiner SteinerSpread SteinerCount SteinerTriangle SteinerPilot

variable {ι : Type*} [Fintype ι] {n : ι → E} {b : ι → ℝ} {i j : ι}
  {x y z u v : E} {k : ℝ} {X : Finset E}

omit [Fintype ι] in
theorem shell_generator (h : FrameData n b k) (hX : body n b = hull X)
    (hu : aligns n b k i u) (hx : shell n i x) :
    ∃ p ∈ X, u+k • p = x := by
  have hx' := hx.1
  rw [← hu] at hx'
  obtain ⟨a,ha,he⟩ := hx'
  change u+k • a = x at he
  let S := {p : E | inner ℝ x (u+k • p) < R^2}
  by_contra! hn
  have hh : (onPlane X n b i : Set E) ⊆ S := by
    intro p hp
    obtain ⟨hp,h1⟩ := Finset.mem_filter.mp hp
    have hy : u+k • p ∈ panel n 1 i := by
      rw [← hu]
      apply mem_image_of_mem
      exact ⟨by rw [hX]; exact subset_convexHull ℝ _ hp,h1⟩
    have hd := h.ball hy.1
    rw [Metric.mem_closedBall,dist_zero_right] at hd
    have ht := pow_le_pow_left₀ (norm_nonneg _) hd 2
    have hne := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hn p hp).symm))
    rw [norm_sub_sq_real] at hne
    change inner ℝ x (u+k • p) < R^2
    linarith only [hne,ht,hx.2]
  have hs : Convex ℝ S := by
    intro p hp q hq c d hc hd he'
    change inner ℝ x (u+k • p) < R^2 at hp
    change inner ℝ x (u+k • q) < R^2 at hq
    change inner ℝ x (u+k • (c • p+d • q)) < R^2
    have heq : u+k • (c • p+d • q) = c • (u+k • p)+d • (u+k • q) := by
      calc
        _ = (c+d) • u+k • (c • p+d • q) := by rw [he',one_smul]
        _ = _ := by module
    rw [heq,inner_add_right,inner_smul_right,inner_smul_right]
    rcases hc.eq_or_lt with h0|h0
    · rw [← h0,zero_add] at he'
      simpa [← h0,he'] using hq
    · linarith only [mul_lt_mul_of_pos_left hp h0,mul_le_mul_of_nonneg_left hq.le hd,
        congrArg (fun w : ℝ => w * R^2) he']
  have hm : inner ℝ x (u+k • a) < R^2 :=
    convexHull_min hh hs (on_hull hX ha.1 ha.2)
  rw [he,real_inner_self_eq_norm_sq,hx.2] at hm
  exact lt_irrefl _ hm

def Step (n : ι → E) (b : ι → ℝ) (k : ℝ) (u x y z : E) : Prop :=
  ∃ i, aligns n b k i u ∧ Triple n i x y z

omit [Fintype ι] in
theorem Step.swap (hs : Step n b k u x y z) : Step n b k u y x z := by
  obtain ⟨i,ha,ht⟩ := hs
  exact ⟨i,ha,ht.swap⟩

omit [Fintype ι] in
theorem Step.turn (hs : Step n b k u x y z) : Step n b k u y z x := by
  obtain ⟨i,ha,ht⟩ := hs
  exact ⟨i,ha,ht.turn⟩

theorem Step.next (hs : Step n b k u x y z) (h : FrameData n b k) :
    Step n b k u x y (flip x y z) := by
  obtain ⟨i,ha,ht⟩ := hs
  obtain ⟨j,hx,hy⟩ := neighbor h ht.1 ht.2.1 ht.2.2.2.1
  obtain ⟨v,hv⟩ := matching h j.val.val
  have hne : (commonFace n b i j.val.val).Nonempty := by
    by_contra he
    exact j.property (not_nonempty_iff_eq_empty.mp he ▸ Set.subsingleton_empty)
  have he := same_shift h ha hv hne ht.1 hx
  exact ⟨_,he.symm ▸ hv,flip_triple h j.val ht hx hy⟩

end SteinerRigid

