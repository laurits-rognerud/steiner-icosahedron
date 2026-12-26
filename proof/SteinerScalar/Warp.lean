module

public import SteinerCount

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

/-! An integer polynomial checker. The operation warp substitutes
x = (u+vz)/(d+dz), clearing denominators. -/

def plusP {α : Type} (ad : α → α → α) : List α → List α → List α
  | p, [] => p
  | [], q => q
  | a :: p, b :: q => ad a b :: plusP ad p q

def scaleP (u : ℤ) (p : List ℤ) := p.map (fun a => u*a)

structure Ops (α : Type) where
  z : α
  ad : α → α → α
  sc : ℤ → α → α

def coef : Ops ℤ := ⟨0,(· + ·),(· * ·)⟩
def row : Ops (List ℤ) := ⟨[],plusP (· + ·),scaleP⟩

def stepP {α : Type} (o : Ops α) (u v : ℤ) (p : List α) :=
  plusP o.ad (p.map (o.sc u)) (o.z :: p.map (o.sc v))

def raiseP {α : Type} (o : Ops α) (d : ℤ) (a : α) : ℕ → List α
  | 0 => [a]
  | n+1 => stepP o d d (raiseP o d a n)

def warp {α : Type} (o : Ops α) (u v d : ℤ) : List α → List α
  | [] => []
  | a :: p => plusP o.ad (raiseP o d a p.length) (stepP o u v (warp o u v d p))

def testP (p : List ℤ) := p.all (fun a => decide (0 ≤ a)) && decide (0 < p.headD 0)
def valid (l r d u v e : ℤ) (p : List (List ℤ)) :=
  (!(warp row l r d p).isEmpty) && (warp row l r d p).all (fun a => testP (warp coef u v e a))


variable {α : Type}

def atP (r : α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 0
  | a :: p => r a + x * atP r x p

def atZ := atP (fun n : ℤ => (n:ℝ))

def atBox (p : List (List ℤ)) (x y : ℝ) := atP (atZ y) x p

structure Sound (o : Ops α) (r : α → ℝ) : Prop where
  zero : r o.z = 0
  add : ∀ a b, r (o.ad a b) = r a + r b
  scale : ∀ u a, r (o.sc u a) = u * r a

theorem coef_sound : Sound coef (fun n => (n:ℝ)) := by
  constructor <;> simp [coef]

variable {o : Ops α} {r : α → ℝ}

theorem eval_plus (h : Sound o r) (x : ℝ) (p q : List α) :
    atP r x (plusP o.ad p q) = atP r x p + atP r x q := by
  induction p generalizing q with
  | nil => cases q <;> simp [plusP,atP]
  | cons a p ih =>
    cases q with
    | nil => simp [plusP,atP]
    | cons b q => rw [plusP,atP,h.add,ih,atP,atP]; ring

theorem eval_scale (h : Sound o r) (x : ℝ) (u : ℤ) (p : List α) :
    atP r x (p.map (o.sc u)) = u * atP r x p := by
  induction p with
  | nil => simp [atP]
  | cons a p ih => rw [List.map_cons,atP,h.scale,ih,atP]; ring

theorem row_sound (y : ℝ) : Sound row (atZ y) :=
  ⟨rfl,eval_plus coef_sound y,eval_scale coef_sound y⟩

theorem eval_step (h : Sound o r) (z : ℝ) (u v : ℤ) (p : List α) :
    atP r z (stepP o u v p) = (u+v*z) * atP r z p := by
  rw [stepP,eval_plus h,atP,h.zero,eval_scale h,eval_scale h]
  ring

theorem eval_raise (h : Sound o r) (z : ℝ) (d : ℤ) (a : α) (n : ℕ) :
    atP r z (raiseP o d a n) = (d+d*z)^n * r a := by
  induction n with
  | zero => simp [raiseP,atP]
  | succ n ih => rw [raiseP,eval_step h,ih,pow_succ]; ring

theorem eval_warp (h : Sound o r) (u v d : ℤ) (z x : ℝ)
    (he : u+v*z = (d+d*z)*x) (p : List α) :
    atP r z (warp o u v d p) = (d+d*z)^(p.length-1) * atP r x p := by
  induction p with
  | nil => simp [warp,atP]
  | cons a p ih =>
    rw [warp,eval_plus h,eval_raise h,eval_step h,ih,he,atP,List.length_cons,
      Nat.add_sub_cancel]
    cases p with
    | nil => simp [atP]
    | cons b p =>
      simp only [List.length_cons,Nat.add_sub_cancel,pow_succ]
      ring

end SteinerScalar

