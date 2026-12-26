module

public import SteinerTriangle.Shape

public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

/-- A line in the coordinate plane has zero area. -/
theorem level_zero (a b c : ℝ) (hne : ∃ x y : ℝ, a*x+b*y ≠ c) :
    volume {p : Pt | a*p.1+b*p.2 = c} = 0 := by
  let L : AffineSubspace ℝ Pt := ⟨{p | a*p.1+b*p.2 = c},by
    intro t x y z hx hy hz
    simp only [mem_ofPred_eq] at *
    simp only [vsub_eq_sub,vadd_eq_add,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination t*hx - t*hy + hz⟩
  have hn : L ≠ ⊤ := by
    obtain ⟨x,y,h⟩ := hne
    intro he
    apply h
    change (x,y) ∈ L
    rw [he]
    exact AffineSubspace.mem_top _ _ _
  let : (volume : Measure Pt).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact Measure.addHaar_affineSubspace volume L hn

theorem collinear_zero {a b c : ℝ} {A B C : Pt} (hne : ∃ x y : ℝ, a*x+b*y ≠ c)
    (ha : a*A.1 + b*A.2 = c) (hb : a*B.1 + b*B.2 = c)
    (hc : a*C.1 + b*C.2 = c) : volume.real (shape A B C) = 0 := by
  have hs : shape A B C ⊆ {p | a*p.1+b*p.2 = c} := by
    intro p hp
    obtain ⟨x,y,z,_,_,_,hs,rfl⟩ := shape_mem.mp hp
    simp only [mem_ofPred_eq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination x*ha + y*hb + z*hc + c*hs
  rw [measureReal_def,measure_mono_null hs (level_zero a b c hne),ENNReal.toReal_zero]

theorem plate_strict {a c e l u : ℝ} (hac : a ≤ c) (hl : l ≤ u)
    (hp : 0 < volume.real (plate a c e l u)) : a < c ∧ l < u := by
  have h : a < c := by
    rcases hac.eq_or_lt with h|h
    · subst c
      exfalso
      apply hp.ne'
      exact collinear_zero (a := 1) (b := 0) (c := a)
        ⟨a+1,0,by linarith⟩ (by simp) (by simp) (by simp)
    · exact h
  refine ⟨h,hl.lt_of_ne ?_⟩
  intro he
  subst u
  apply hp.ne'
  exact collinear_zero (a := e-l) (b := c-a) (c := (e-l)*a+(c-a)*e)
    ⟨a,e+1,by intro he; linarith⟩ rfl (by dsimp; ring) (by dsimp; ring)

end SteinerTriangle

