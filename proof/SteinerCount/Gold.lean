module

public import SteinerTriangle

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

open Steiner

variable {p w : E}

def gold : ℝ := (1 + Real.sqrt 5)/2

theorem gold_sq : gold^2 = gold+1 := by
  unfold gold
  linear_combination Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5) / 4

theorem gold_gt : 1 < gold := by
  unfold gold
  linarith only [show (1:ℝ) < Real.sqrt 5 from Real.lt_sqrt_of_sq_lt (by norm_num)]

theorem xyz_dot (a b c : ℝ) (x : E) :
    inner ℝ (Steiner.xyz a b c) x = a*x 0 + b*x 1 + c*x 2 :=
  SteinerVolume.PyramidTest.dot _ _ _ _

def IsSign (u : ℝ) := u = 1 ∨ u = -1

theorem sign_sq {u : ℝ} (hu : IsSign u) : u^2 = 1 := by
  rcases hu with rfl|rfl <;> norm_num

theorem placements (hp : p ∈ icoVertices) :
    ∃ u v, IsSign u ∧ IsSign v ∧
      (p = xyz 0 u (v*gold) ∨ p = xyz u (v*gold) 0 ∨ p = xyz (v*gold) 0 u) := hp

def icoSet : Finset E :=
  ({1,-1} : Finset ℝ).biUnion fun u =>
    ({1,-1} : Finset ℝ).biUnion fun v =>
      {xyz 0 u (v*gold),xyz u (v*gold) 0,xyz (v*gold) 0 u}

theorem icoSet_eq : (icoSet : Set E) = icoVertices := by
  ext x
  simp only [Finset.mem_coe,icoSet,Finset.mem_biUnion,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨u,hu,v,hv,h⟩
    exact ⟨u,v,hu,hv,h⟩
  · rintro ⟨u,v,hu,hv,h⟩
    exact ⟨u,hu,v,hv,h⟩

theorem ico_norm (hp : p ∈ icoVertices) : ‖p‖^2 = 1+gold^2 := by
  obtain ⟨u,v,hu,hv,hp⟩ := placements hp
  rcases hp with rfl|rfl|rfl <;>
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,xyz,Real.norm_eq_abs,
      mul_pow,sign_sq hu,sign_sq hv,add_comm]

theorem same_slot {a b c d : ℝ} (ha : IsSign a) (hb : IsSign b)
    (hc : IsSign c) (hd : IsSign d) (hne : a = c → b = d → False) :
    a*c + (b*gold)*(d*gold) = gold ∨ a*c + (b*gold)*(d*gold) ≤ -gold := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    rcases hd with rfl|rfl <;> first
    | exact (hne rfl rfl).elim
    | left; linarith only [gold_sq]
    | right; linarith only [gold_sq,gold_gt]

theorem cross_slot {a b : ℝ} (ha : IsSign a) (hb : IsSign b) :
    a*(b*gold) = gold ∨ a*(b*gold) ≤ -gold := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp

end SteinerCount

