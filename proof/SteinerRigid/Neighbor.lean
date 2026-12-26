module

public import SteinerRigid.Shell

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRigid
open Steiner SteinerSpread SteinerCount SteinerTriangle SteinerPilot

/-- Strong equality data before classification. -/
structure FrameData {ι : Type*} (n : ι → E) (b : ι → ℝ) (k : ℝ) : Prop where
  orig : Original n b
  scale : 0 < k
  ball : body n 1 ⊆ Metric.closedBall 0 R
  bound : ∀ i, face n 1 i = envelope n b 1 i
  shape : ∀ i, Centered (face n 1 i) r
  copies : ∀ i, ∃ p, face n 1 i = homothet p k (face n b i)

variable {ι : Type*} [Fintype ι] {n : ι → E} {b : ι → ℝ} {i j : ι}
  {x y z u v : E} {k : ℝ} {X : Finset E}

omit [Fintype ι] in
theorem projected (h : FrameData n b k) (hx : shell n i x) (j : Sides n b i) :
    inner ℝ (conormal n i j.val) (tangent (n i) x) ≤ offset n 1 i j.val := by
  have hu := ((shell_iff (h.orig.unit i)).mp hx).2.1
  rw [h.bound i] at hu
  exact hu j

/-- The two points have a common supporting constraint chosen from
the sides of the original face. This also yields an old common edge. -/
theorem neighbor (h : FrameData n b k) (hx : shell n i x) (hy : shell n i y)
    (hne : x ≠ y) :
    ∃ j : Sides n b i, shell n j.val.val x ∧ shell n j.val.val y := by
  let p := tangent (n i) x
  let q := tangent (n i) y
  obtain ⟨ht,_,hl⟩ := complete_pair (h.orig.unit i) (h.shape i) hx hy hne
  have hs : ‖p+q‖^2 = 4*r^2 := by
    have hs := ((shell_iff (h.orig.unit i)).mp ht.2.2.1).2.2
    have he : tangent (n i) ((3:ℝ) • n i - (x+y)) = -(p+q) := by
      have hsm : tangent (n i) ((3:ℝ) • n i) = (3:ℝ) • tangent (n i) (n i) := by
        simp [tangent,SteinerVolume.split]
      rw [tangent_sub,hsm,own_tangent (h.orig.unit i),smul_zero,zero_sub]
      simp [p,q,tangent,SteinerVolume.split]
    rwa [he,norm_neg] at hs
  by_contra hn
  have hstrict (j : Sides n b i) :
      inner ℝ (conormal n i j.val) ((1/2:ℝ) • (p+q)) < offset n 1 i j.val := by
    have hp := projected h hx j
    have hq := projected h hy j
    rw [inner_smul_right,inner_add_right]
    unfold p q
    by_contra! hu
    apply hn
    refine ⟨j,⟨⟨hx.1.1,?_⟩,hx.2⟩,⟨⟨hy.1.1,?_⟩,hy.2⟩⟩
    · have he := (line_eq (n := n) (b := (1 : ι → ℝ)) j.val
        (tangent (n i) x)).mp (by linarith only [hu,hp,hq])
      rw [inner_split (h.orig.unit i),hx.1.2]
      unfold tangent at he ⊢
      linarith only [he]
    · have he := (line_eq (n := n) (b := (1 : ι → ℝ)) j.val
        (tangent (n i) y)).mp (by linarith only [hu,hp,hq])
      rw [inner_split (h.orig.unit i),hy.1.2]
      unfold tangent at he ⊢
      linarith only [he]
  have hev : ∀ᶠ a : ℝ in 𝓝 (1/2), ∀ j : Sides n b i,
      inner ℝ (conormal n i j.val) (a • (p+q)) < offset n 1 i j.val := by
    rw [eventually_all]
    intro j
    exact (show Continuous (fun a : ℝ => inner ℝ (conormal n i j.val) (a • (p+q)))
      by fun_prop).continuousAt.eventually (gt_mem_nhds (hstrict j))
  obtain ⟨a,ha,he⟩ := hev.exists_gt
  have hm : a • (p+q) ∈ face n 1 i := by
    rw [h.bound i]
    exact fun j => (he j).le
  have hf : inner ℝ (p+q) (a • (p+q)) ≤ 2*r^2 := hl _ hm
  rw [inner_smul_right,real_inner_self_eq_norm_sq,hs] at hf
  linarith only [hf,mul_lt_mul_of_pos_right ha (pow_pos rp 2)]

end SteinerRigid

