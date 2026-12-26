module

public import SteinerTriangle.Frame
public import SteinerTriangle.Flat
public import SteinerTriangle.Sym
public import SteinerTriangle.Area
public import SteinerTriangle.Minimum

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

theorem normal (B C : Pt) :
    ∃ n : Pt, unitN n ∧ (turn n B).1 = (turn n C).1 := by
  let x := B.2-C.2
  let y := C.1-B.1
  let L := Real.sqrt (x^2+y^2)
  have hs : L^2 = x^2+y^2 := Real.sq_sqrt (by positivity)
  by_cases hl : L = 0
  · have hy : y = 0 := by rw [hl] at hs; nlinarith [sq_nonneg x]
    exact ⟨(1,0),by norm_num [unitN],by simp [turn,proj]; exact (sub_eq_zero.mp hy).symm⟩
  refine ⟨(x/L,y/L),?_,?_⟩
  · change (x/L)^2+(y/L)^2=1
    rw [div_pow,div_pow,← add_div,← hs,div_self (pow_ne_zero _ hl)]
  · simp only [turn,proj]
    unfold x y
    ring

theorem oriented (A B C : Pt) :
    ∃ n : Pt, unitN n ∧ (turn n B).1 = (turn n C).1 ∧ (turn n A).1 ≤ (turn n B).1 := by
  obtain ⟨n,hn,h⟩ := normal B C
  rcases le_total (turn n A).1 (turn n B).1 with he|he
  · exact ⟨n,hn,h,he⟩
  · refine ⟨-n,flip_unit hn,?_,?_⟩
    · rw [turn_flip,turn_flip,h]
    · rw [turn_flip,turn_flip]; exact neg_le_neg he

theorem turn_dot {n : Pt} (hn : unitN n) (A B : Pt) :
    proj (turn n A) (turn n B) = proj A B := by
  simp only [turn,proj,transv]
  unfold unitN at hn
  linear_combination (A.1*B.1+A.2*B.2)*hn

def cost (A B C : Pt) := proj A A + proj B B + proj C C

def rigid (A B C : Pt) : Prop := proj B B = proj C C ∧ proj A B = proj A C

theorem turn_cost {n : Pt} (hn : unitN n) {A B C : Pt} (hx : (turn n B).1 = (turn n C).1) :
    cost A B C = (turn n A).1^2 + (turn n A).2^2 + 2*(turn n B).1^2 +
      (turn n B).2^2 + (turn n C).2^2 := by
  rw [cost,← turn_dot hn A A,← turn_dot hn B B,← turn_dot hn C C]
  unfold proj
  rw [hx]
  ring

theorem turn_rigid {n : Pt} (hn : unitN n) {A B C : Pt} (hx : (turn n B).1 = (turn n C).1)
    (he : (turn n A).2 = 0) (hs : (turn n B).2 + (turn n C).2 = 0) : rigid A B C := by
  rw [rigid,← turn_dot hn B B,← turn_dot hn C C,← turn_dot hn A B,← turn_dot hn A C]
  unfold proj
  rw [hx,he,show (turn n B).2 = -(turn n C).2 by linarith only [hs]]
  constructor <;> ring

theorem align (A B C : Pt) :
    ∃ a c e l u : ℝ, a ≤ c ∧ l ≤ u ∧
      volume.real (shape A B C) = volume.real (plate a c e l u) ∧
      cost A B C = a^2 + e^2 + 2*c^2 + l^2 + u^2 ∧
      (e = 0 → l+u = 0 → rigid A B C) ∧
      ∀ r, volume (shape A B C ∩ ball2 r) = volume (plate a c e l u ∩ ball2 r) := by
  obtain ⟨n,hn,hx,hle⟩ := oriented A B C
  have he : shape (turn n A) (turn n B) (turn n C) =
      plate (turn n A).1 (turn n B).1 (turn n A).2 (turn n B).2 (turn n C).2 := by
    unfold plate
    rw [show ((turn n B).1,(turn n C).2) = turn n C by rw [hx]]
  rcases le_total (turn n B).2 (turn n C).2 with h|h
  · refine ⟨_,_,(turn n A).2,_,_,hle,h,?_,?_,?_,fun r => ?_⟩
    · rw [turn_area hn,he]
    · exact turn_cost hn hx
    · exact turn_rigid hn hx
    · rw [turn_cut hn,he]
  · refine ⟨_,_,(turn n A).2,_,_,hle,h,?_,?_,?_,fun r => ?_⟩
    · rw [turn_area hn,he,plate,swap_base]
      rfl
    · rw [turn_cost (A := A) hn hx]; ring
    · exact fun he₁ he₂ => turn_rigid hn hx he₁ ((add_comm _ _).trans he₂)
    · rw [turn_cut hn,he,plate,swap_base]
      rfl

theorem initial (A B C : Pt) (hp : 0 < volume.real (shape A B C)) :
    ∃ p, eligible (shape A B C) (volume.real (shape A B C)) p := by
  obtain ⟨a,c,e,l,u,hac,hl,hv,_,_,he⟩ := align A B C
  have h := plate_strict hac hl (hv ▸ hp)
  let w := (u-l)/2
  have hw : 0 < w := by unfold w; linarith [h.2]
  refine ⟨(a,c,w),hac,hw.le,?_,fun r => ?_⟩
  · rw [hv,plate_area h.1 h.2]
    change (c-a)*((u-l)/2) = _
    ring
  · rw [he]
    exact centered_cut h.1 hw (by unfold w; ring) r

end SteinerTriangle

