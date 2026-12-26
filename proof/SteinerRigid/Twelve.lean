module

public import SteinerRigid.Moves

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRigid
open Steiner SteinerSpread SteinerCount SteinerTriangle SteinerPilot

/-- A finite calculation using just the coordinate sign patterns. -/
def digit (x : ℝ) : ℤ := if x < 0 then -1 else if x = 0 then 0 else 1

def codePoint (x : E) := (digit (x 0),digit (x 1),digit (x 2))

theorem count_model : 12 ≤ icoSet.card := by
  have h1 : 0 < gold := lt_trans zero_lt_one gold_gt
  have h2 : digit gold = 1 := by simp [digit,h1.not_gt,h1.ne']
  have h3 : digit (-gold) = -1 := by simp [digit,h1]
  apply le_trans _ (Finset.card_image_le (s := icoSet) (f := codePoint))
  have h0 : digit 0 = 0 := by norm_num [digit]
  have h4 : digit 1 = 1 := by norm_num [digit]
  have h5 : digit (-1) = -1 := by norm_num [digit]
  simp only [icoSet,Finset.biUnion_insert,Finset.singleton_biUnion,Finset.image_union,
    Finset.image_insert,Finset.image_singleton,one_mul,neg_one_mul]
  simp only [codePoint,xyz,WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,h0,h2,h3,h4,h5]
  decide

variable {ι : Type*} [Fintype ι] {n : ι → E} {b : ι → ℝ} {i j : ι}
  {x y z u v : E} {k : ℝ} {X : Finset E}

theorem all_vertices (h : FrameData n b k) (i : ι) (hX : body n b = hull X) :
    ∃ u U, ∀ a ∈ icoVertices, ∃ x ∈ X, u + k • x = modelMap U a := by
  obtain ⟨u,U,h0⟩ := face_fit h i
  have hABC : Listed n b k u U pA pB pC := h0
  have hABH := hABC.across h acrossABC
  have hBCI := hABC.turn.across h acrossBCA
  have hCAG := hABC.turn.turn.across h acrossCAB
  have hBHD := hABH.turn.across h acrossBHA
  have hHAF := hABH.turn.turn.across h acrossHAB
  have hCIE := hBCI.turn.across h acrossCIB
  have hHDL := hBHD.turn.across h acrossHDB
  have hIEJ := hCIE.turn.across h acrossIEC
  have hEJK := hIEJ.turn.across h acrossEJI
  refine ⟨u,U,fun a ha => ?_⟩
  obtain ⟨v,w,hv,hw,ha⟩ := placements ha
  rcases hv with rfl|rfl <;> rcases hw with rfl|rfl <;> rcases ha with rfl|rfl|rfl <;>
    simp only [one_mul,neg_one_mul]
  · exact hABC.turn.last h hX
  · exact hABC.turn.turn.last h hX
  · exact hABC.last h hX
  · exact hBHD.last h hX
  · exact hCIE.last h hX
  · exact hHAF.last h hX
  · exact hCAG.last h hX
  · exact hABH.last h hX
  · exact hBCI.last h hX
  · exact hIEJ.last h hX
  · exact hEJK.last h hX
  · exact hHDL.last h hX

end SteinerRigid

