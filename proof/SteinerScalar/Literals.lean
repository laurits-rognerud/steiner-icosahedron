module

public import SteinerScalar.Verify

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

theorem c1 : enc 1 1 := by
  change enc (tick (1*scaleI)) 1
  norm_num [enc,tick,scaleI]

theorem c2 : enc 2 2 := by
  change enc (tick (2*scaleI)) 2
  norm_num [enc,tick,scaleI]

theorem c3 : enc 3 3 := by
  change enc (tick (3*scaleI)) 3
  norm_num [enc,tick,scaleI]

theorem c4 : enc 4 4 := by
  change enc (tick (4*scaleI)) 4
  norm_num [enc,tick,scaleI]

theorem c6 : enc 6 6 := by
  change enc (tick (6*scaleI)) 6
  norm_num [enc,tick,scaleI]

theorem c8 : enc 8 8 := by
  change enc (tick (8*scaleI)) 8
  norm_num [enc,tick,scaleI]

theorem c9 : enc 9 9 := by
  change enc (tick (9*scaleI)) 9
  norm_num [enc,tick,scaleI]

theorem c12 : enc 12 12 := by
  change enc (tick (12*scaleI)) 12
  norm_num [enc,tick,scaleI]

theorem c16 : enc 16 16 := by
  change enc (tick (16*scaleI)) 16
  norm_num [enc,tick,scaleI]

theorem c24 : enc 24 24 := by
  change enc (tick (24*scaleI)) 24
  norm_num [enc,tick,scaleI]

theorem c140000000 : enc (tick 140000000) 0.14 := by norm_num [tick,enc]

theorem c1140000000 : enc (tick 1140000000) 1.14 := by norm_num [tick,enc]

theorem c2100000000 : enc (tick 2100000000) 2.1 := by norm_num [tick,enc]

theorem c1050000000 : enc (tick 1050000000) 1.05 := by norm_num [tick,enc]

theorem c11900000 : enc (tick 11900000) 0.0119 := by norm_num [tick,enc]

theorem er : enc rI r := by
  unfold enc rI
  norm_num
  constructor <;> linarith only [r_bounds.1,r_bounds.2]

theorem es : enc sI (Real.sqrt 3) := by
  unfold enc sI
  norm_num
  constructor <;> linarith only [sqrt_three.1,sqrt_three.2]

theorem eH : enc hI (R^2) := by
  rw [R,Real.sq_sqrt (by positivity)]
  exact c1.add (c4.mul er.sq)

theorem eU : enc U0 (2*r + 2*r^2) := (c2.mul er).add (c2.mul er.sq)

theorem et {X : RangeI} {x : ℝ} (hx : enc X x) : enc (tI X) (distFor x 0) := by
  rw [show distFor x 0 = 1.14-0.14*x^2 by unfold distFor; ring]
  exact c1140000000.sub (c140000000.mul hx.sq)

theorem enc_split {p : RangeI} {x : ℝ} (hp : enc p x) :
    enc (leftI p) x ∨ enc (rightI p) x := by
  rcases le_total (1000000000*x) (((p.lo+p.hi)/2:ℤ):ℝ) with h|h
  · exact Or.inl ⟨hp.1,h⟩
  · exact Or.inr ⟨h,hp.2⟩

end SteinerScalar

