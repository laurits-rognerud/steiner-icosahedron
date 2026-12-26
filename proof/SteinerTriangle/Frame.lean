module

public import SteinerTriangle.Shape

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

def turn (n p : Pt) : Pt := (proj n p,transv n p)

theorem turn_mix (n A B C : Pt) (p : Triple) :
    turn n (mix A B C p) = mix (turn n A) (turn n B) (turn n C) p := by
  ext <;> simp [turn,mix,proj,transv] <;> ring

theorem turn_chart {n : Pt} (hn : unitN n) (p : Pt) : turn n (chart n p) = p :=
  Prod.ext (proj_chart hn p) (transv_chart hn p)

theorem rotated_shape {n : Pt} (hn : unitN n) (A B C : Pt) :
    chart n ⁻¹' shape A B C = shape (turn n A) (turn n B) (turn n C) := by
  ext q
  constructor
  · rintro ⟨p,hp,he⟩
    refine ⟨p,hp,?_⟩
    change mix A B C p = chart n q at he
    rw [← turn_mix,he,turn_chart hn]
  · rintro ⟨p,hp,rfl⟩
    refine ⟨p,hp,?_⟩
    rw [← turn_mix]
    exact (chart_inverse hn _).symm

theorem rotated_ball {n : Pt} (hn : unitN n) (r : ℝ) :
    chart n ⁻¹' ball2 r = ball2 r := by
  ext p
  have he : (chart n p).1^2 + (chart n p).2^2 = p.1^2+p.2^2 := by
    unfold unitN at hn
    simp only [chart]
    linear_combination (p.1^2+p.2^2) * hn
  simp only [mem_preimage,ball2,mem_ofPred_eq,he]

theorem turn_area {n : Pt} (hn : unitN n) (A B C : Pt) :
    volume.real (shape A B C) =
      volume.real (shape (turn n A) (turn n B) (turn n C)) := by
  rw [← rotated_shape hn,measureReal_def,measureReal_def,chart_volume hn]

theorem turn_cut {n : Pt} (hn : unitN n) (A B C : Pt) (r : ℝ) :
    volume (shape A B C ∩ ball2 r) =
      volume (shape (turn n A) (turn n B) (turn n C) ∩ ball2 r) := by
  rw [← chart_volume hn,preimage_inter,rotated_shape hn,rotated_ball hn]

theorem flip_unit {n : Pt} (hn : unitN n) : unitN (-n) := by
  simpa [unitN] using hn

theorem turn_flip (n A : Pt) : turn (-n) A = (-(turn n A).1,-(turn n A).2) := by
  ext <;> simp [turn,proj,transv] <;> ring

end SteinerTriangle

