module

public import SteinerCount.Gold

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

open Steiner

variable {p w : E}

theorem ico_dot (hp : p ∈ icoVertices) (hw : w ∈ icoVertices) (hne : p ≠ w) :
    inner ℝ p w = gold ∨ inner ℝ p w ≤ -gold := by
  obtain ⟨a,b,ha,hb,hp⟩ := placements hp
  obtain ⟨c,d,hc,hd,hw⟩ := placements hw
  rcases hp with rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl <;>
    rw [xyz_dot] <;> simp [xyz]
  · exact same_slot ha hb hc hd (fun h1 h2 => hne (by rw [h1,h2]))
  · exact cross_slot ha hd
  · rw [mul_comm]
    exact cross_slot hc hb
  · rw [mul_comm]
    exact cross_slot hc hb
  · exact same_slot ha hb hc hd (fun h1 h2 => hne (by rw [h1,h2]))
  · exact cross_slot ha hd
  · exact cross_slot ha hd
  · rw [mul_comm]
    exact cross_slot hc hb
  · rw [add_comm]
    exact same_slot ha hb hc hd (fun h1 h2 => hne (by rw [h1,h2]))

theorem ico_dist (hp : p ∈ icoVertices) (hw : w ∈ icoVertices) (hne : p ≠ w) :
    ‖p-w‖^2 = 4 ∨ 4*gold^2 ≤ ‖p-w‖^2 := by
  rw [norm_sub_sq_real,ico_norm hp,ico_norm hw]
  rcases ico_dot hp hw hne with h|h
  · left; linarith only [h,gold_sq]
  · right; linarith only [h,gold_sq]

theorem pair_bound {a b : ℝ}
    (h : ∀ u v, IsSign u → IsSign v → u*a+v*gold*b ≤ 1) :
    a^2 + gold^2*b^2 ≤ 1 := by
  have hp : IsSign 1 := Or.inl rfl
  have hn : IsSign (-1) := Or.inr rfl
  have h₁ : (a+gold*b)^2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one,abs_le]
    constructor <;> linarith only [h _ _ hp hp,h _ _ hn hn]
  have h₂ : (a-gold*b)^2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one,abs_le]
    constructor <;> linarith only [h _ _ hp hn,h _ _ hn hp]
  linarith only [h₁,h₂]

/-- The support of the standard model strictly exceeds one in every
unit direction. This coarse estimate suffices to identify the edges. -/
theorem ico_support (hw : ‖w‖ = 1) : ∃ p ∈ icoVertices, 1 < inner ℝ p w := by
  by_contra! hh
  have h0 : (w 1)^2 + gold^2*(w 2)^2 ≤ 1 := by
    apply pair_bound
    intro u v hu hv
    have h := hh (xyz 0 u (v*gold)) ⟨u,v,hu,hv,Or.inl rfl⟩
    simpa only [xyz_dot,zero_mul,zero_add] using h
  have h1 : (w 0)^2 + gold^2*(w 1)^2 ≤ 1 := by
    apply pair_bound
    intro u v hu hv
    have h := hh (xyz u (v*gold) 0) ⟨u,v,hu,hv,Or.inr (Or.inl rfl)⟩
    simpa only [xyz_dot,zero_mul,add_zero] using h
  have h2 : (w 2)^2 + gold^2*(w 0)^2 ≤ 1 := by
    apply pair_bound
    intro u v hu hv
    have h := hh (xyz (v*gold) 0 u) ⟨u,v,hu,hv,Or.inr (Or.inr rfl)⟩
    rw [add_comm]
    simpa only [xyz_dot,zero_mul,add_zero] using h
  have hs : (w 0)^2+(w 1)^2+(w 2)^2 = 1 := by
    simpa [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Real.norm_eq_abs] using
      (show ‖w‖^2 = 1 by rw [hw,one_pow])
  linarith only [hs,h0,h1,h2,gold_sq,gold_gt,congrArg (fun t => gold^2*t) hs]

end SteinerCount

