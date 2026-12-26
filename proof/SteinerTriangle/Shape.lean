module

public import SteinerRadial.ModelArea

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

/-- Barycentric weights and planar coordinates in an orthonormal frame. -/
abbrev Triple := ℝ × ℝ × ℝ

def weights : Set Triple :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 = 1}

def mix (A B C : Pt) (p : Triple) : Pt :=
  p.1 • A + p.2.1 • B + p.2.2 • C

def shape (A B C : Pt) : Set Pt := mix A B C '' weights

def ball2 (r : ℝ) : Set Pt := {p | p.1^2 + p.2^2 ≤ r^2}

def plate (a c e l u : ℝ) : Set Pt := shape (a,e) (c,l) (c,u)
def iso (a c w : ℝ) : Set Pt := plate a c 0 (-w) w

theorem weights_compact : IsCompact weights := by
  refine (isCompact_Icc (a := ((0,0,0) : Triple)) (b := (1,1,1))).of_isClosed_subset ?_ ?_
  · change IsClosed ({p : Triple | 0 ≤ p.1} ∩ ({p | 0 ≤ p.2.1} ∩
      ({p | 0 ≤ p.2.2} ∩ {p | p.1 + p.2.1 + p.2.2 = 1})))
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const (by fun_prop)).inter
        ((isClosed_le continuous_const (by fun_prop)).inter
          (isClosed_eq (by fun_prop) continuous_const)))
  · rintro ⟨a,b,c⟩ ⟨ha,hb,hc,hs⟩
    change 0 ≤ a at ha
    change 0 ≤ b at hb
    change 0 ≤ c at hc
    change a+b+c=1 at hs
    exact ⟨⟨ha,hb,hc⟩,⟨by change a ≤ 1; linarith,
      by change b ≤ 1; linarith,by change c ≤ 1; linarith⟩⟩

theorem shape_compact (A B C : Pt) : IsCompact (shape A B C) :=
  weights_compact.image (by unfold mix; fun_prop)

theorem ball2_closed (r : ℝ) : IsClosed (ball2 r) :=
  isClosed_le (by fun_prop) continuous_const

theorem shape_mem {A B C p : Pt} :
    p ∈ shape A B C ↔ ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = 1 ∧
      x • A + y • B + z • C = p := by
  constructor
  · rintro ⟨⟨x,y,z⟩,⟨hx,hy,hz,h⟩,he⟩
    exact ⟨x,y,z,hx,hy,hz,h,he⟩
  · rintro ⟨x,y,z,hx,hy,hz,h,he⟩
    exact ⟨(x,y,z),⟨hx,hy,hz,h⟩,he⟩

theorem swap_base (A B C : Pt) : shape A B C = shape A C B := by
  ext p
  rw [shape_mem,shape_mem]
  constructor <;> rintro ⟨x,y,z,hx,hy,hz,h,he⟩ <;>
    exact ⟨x,z,y,hx,hz,hy,by linarith,by rw [add_right_comm]; exact he⟩

theorem swap_apex (A B C : Pt) : shape A B C = shape B A C := by
  ext p
  rw [shape_mem,shape_mem]
  constructor <;> rintro ⟨x,y,z,hx,hy,hz,h,he⟩ <;>
    exact ⟨y,x,z,hy,hx,hz,by linarith,by rw [add_comm (y • _)]; exact he⟩

end SteinerTriangle

