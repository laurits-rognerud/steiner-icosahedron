module

public import SteinerCount

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

/-! An integer-valued cubical boundary. Lists record orientations.
The coefficients below have no analyticity or continuity requirements. -/

variable {ι : Type*}

abbrev Grid (ι : Type*) := ι → ℕ
abbrev Form (ι : Type*) := List ι → Grid ι → ℤ

def move (x : Grid ι) (i : ι) (k : ℕ) : Grid ι :=
  fun j => x j + if j = i then k else 0

@[simp] theorem move_at (x : Grid ι) (i : ι) (k : ℕ) :
    move x i k i = x i + k := by simp [move]

theorem move_off {j i : ι} (h : j ≠ i) (x : Grid ι) (k : ℕ) :
    move x i k j = x j := by simp [move,h]

@[simp] theorem move_zero (x : Grid ι) (i : ι) : move x i 0 = x := by
  ext j
  simp [move]

theorem move_add (x : Grid ι) (i : ι) (k n : ℕ) :
    move (move x i k) i n = move x i (k+n) := by
  ext j
  by_cases h : j = i <;> simp [move,h,add_assoc]

theorem move_comm (x : Grid ι) (i j : ι) (k n : ℕ) :
    move (move x i k) j n = move (move x j n) i k := by
  ext a
  exact add_right_comm _ _ _

/-- Signed sum over pairs of opposite faces of a unit cell. -/
def delta : Form ι → Form ι
  | _, [], _ => 0
  | p, i :: l, x => p l (move x i 1) - p l x - delta (fun a => p (i :: a)) l x

theorem delta_shift (p : Form ι) (l : List ι) (x : Grid ι) (i : ι) (k : ℕ) :
    delta (fun a y => p a (move y i k)) l x = delta p l (move x i k) := by
  induction l generalizing x p with
  | nil => rfl
  | cons j l ih =>
    rw [delta,delta,move_comm x j i,ih (fun a => p (j :: a))]

theorem delta_sub (p q : Form ι) (l : List ι) (x : Grid ι) :
    delta (fun a y => p a y - q a y) l x = delta p l x - delta q l x := by
  induction l generalizing p q with
  | nil => simp [delta]
  | cons j l ih =>
    rw [delta,delta,delta,ih (fun a => p (j :: a)) (fun a => q (j :: a))]
    ring

theorem delta_scale (c : ℤ) (p : Form ι) (l : List ι) (x : Grid ι) :
    delta (fun a y => c * p a y) l x = c * delta p l x := by
  induction l generalizing p with
  | nil => simp [delta]
  | cons j l ih =>
    rw [delta,delta,ih (fun a => p (j :: a))]
    ring

theorem delta_delta (p : Form ι) (l : List ι) (x : Grid ι) :
    delta (delta p) l x = 0 := by
  induction l generalizing p with
  | nil => rfl
  | cons j l ih =>
    have h : (fun a => delta p (j :: a)) = (fun a y =>
        (p a (move y j 1) - p a y) - delta (fun b => p (j :: b)) a y) := by
      funext a y
      rw [delta]
    rw [delta,h,delta_sub _ (delta (fun b => p (j :: b))),ih,delta_sub _ p,delta_shift]
    ring

end SteinerScalar

