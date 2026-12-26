module

public import SteinerRigid.Place

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRigid
open Steiner SteinerSpread SteinerCount SteinerTriangle SteinerPilot

theorem flip_map (U : E ≃ₗᵢ[ℝ] E) (x y z : E) :
    flip (modelMap U x) (modelMap U y) (modelMap U z) = modelMap U (flip x y z) := by
  unfold flip modelMap
  rw [← map_add,← map_smul,← map_sub]
  congr 1
  module

theorem acrossABC : flip pA pB pC = pH := by
  unfold flip
  rw [show 1-r = gold-1 by linarith only [gold_r]]
  ext i
  fin_cases i <;> simp [pA,pB,pC,pH,xyz] <;> linarith only [gold_sq]

theorem acrossBCA : flip pB pC pA = pI := by
  unfold flip
  rw [show 1-r = gold-1 by linarith only [gold_r]]
  ext i
  fin_cases i <;> simp [pB,pC,pA,pI,xyz] <;> linarith only [gold_sq]

theorem acrossCAB : flip pC pA pB = pG := by
  unfold flip
  rw [show 1-r = gold-1 by linarith only [gold_r]]
  ext i
  fin_cases i <;> simp [pC,pA,pB,pG,xyz] <;> linarith only [gold_sq]

theorem acrossBHA : flip pB pH pA = pD := by
  unfold flip
  rw [show 1-r = gold-1 by linarith only [gold_r]]
  ext i
  fin_cases i <;> simp [pB,pH,pA,pD,xyz]; linarith only [gold_sq]

theorem acrossHAB : flip pH pA pB = pF := by
  unfold flip
  rw [show 1-r = gold-1 by linarith only [gold_r]]
  ext i
  fin_cases i <;> simp [pH,pA,pB,pF,xyz] <;> linarith only [gold_sq]

theorem acrossCIB : flip pC pI pB = pE := by
  unfold flip
  rw [show 1-r = gold-1 by linarith only [gold_r]]
  ext i
  fin_cases i <;> simp [pC,pI,pB,pE,xyz]; linarith only [gold_sq]

theorem acrossHDB : flip pH pD pB = pL := by
  unfold flip
  rw [show 1-r = gold-1 by linarith only [gold_r]]
  ext i
  fin_cases i <;> simp [pH,pD,pB,pL,xyz] <;> linarith only [gold_sq]

theorem acrossIEC : flip pI pE pC = pJ := by
  unfold flip
  rw [show 1-r = gold-1 by linarith only [gold_r]]
  ext i
  fin_cases i <;> simp [pI,pE,pC,pJ,xyz] <;> linarith only [gold_sq]

theorem acrossEJI : flip pE pJ pI = pK := by
  unfold flip
  rw [show 1-r = gold-1 by linarith only [gold_r]]
  ext i
  fin_cases i <;> simp [pE,pJ,pI,pK,xyz] <;> linarith only [gold_sq]

variable {ι : Type*} [Fintype ι] {n : ι → E} {b : ι → ℝ} {i j : ι}
  {x y z u v : E} {k : ℝ} {X : Finset E}

def Listed (n : ι → E) (b : ι → ℝ) (k : ℝ) (u : E) (U : E ≃ₗᵢ[ℝ] E) (p q w : E) :=
  Step n b k u (modelMap U p) (modelMap U q) (modelMap U w)

variable {U : E ≃ₗᵢ[ℝ] E} {p q w a : E}

omit [Fintype ι] in
theorem Listed.turn (hs : Listed n b k u U p q w) : Listed n b k u U q w p :=
  Step.turn hs

theorem Listed.across (hs : Listed n b k u U p q w) (h : FrameData n b k)
    (he : flip p q w = a) : Listed n b k u U p q a := by
  rw [← he,Listed,← flip_map]
  exact Step.next hs h

omit [Fintype ι] in
theorem Listed.last (hs : Listed n b k u U p q w) (h : FrameData n b k)
    (hX : body n b = hull X) : ∃ x ∈ X, u + k • x = modelMap U w := by
  obtain ⟨i,hi,ht⟩ := hs
  exact shell_generator h hX hi ht.2.2.1

end SteinerRigid

