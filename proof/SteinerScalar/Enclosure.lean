module

public import SteinerScalar.Anchor

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

/-! Directed fixed-point intervals. Every endpoint denotes an integer
multiple of 10⁻⁹. No floating point arithmetic enters the proofs. -/
structure RangeI where
  lo : ℤ
  hi : ℤ

def scaleI : ℤ := 1000000000

def enc (p : RangeI) (x : ℝ) : Prop :=
  (p.lo:ℝ) ≤ 1000000000*x ∧ 1000000000*x ≤ (p.hi:ℝ)

def tick (z : ℤ) : RangeI := ⟨z,z⟩

instance : Add RangeI where add p q := ⟨p.lo+q.lo,p.hi+q.hi⟩
instance : Neg RangeI where neg p := ⟨-p.hi,-p.lo⟩
instance : Sub RangeI where sub p q := p + -q
instance (n : ℕ) : OfNat RangeI n where ofNat := tick (n * scaleI)

def least4 (a b c d : ℤ) := min (min a b) (min c d)
def most4 (a b c d : ℤ) := max (max a b) (max c d)

def rangeMul (p q : RangeI) : RangeI :=
  ⟨least4 (p.lo*q.lo) (p.lo*q.hi) (p.hi*q.lo) (p.hi*q.hi) / scaleI,
    most4 (p.lo*q.lo) (p.lo*q.hi) (p.hi*q.lo) (p.hi*q.hi) / scaleI + 1⟩

instance : Mul RangeI where mul := rangeMul

def positiveI (p : RangeI) : RangeI := ⟨max p.lo 0, max p.hi 0⟩

def reciprocal (p : RangeI) : RangeI := if 0 < p.lo then
  ⟨scaleI^2 / p.hi,scaleI^2 / p.lo + 1⟩ else ⟨0,10*scaleI⟩

variable {p q : RangeI} {x y : ℝ}

theorem enc.nat (n : ℕ) : enc (tick (n * scaleI)) n := by
  simp [tick,scaleI,enc,mul_comm]

theorem enc.add (hp : enc p x) (hq : enc q y) : enc (p+q) (x+y) := by
  change ((p.lo+q.lo:ℤ):ℝ) ≤ _ ∧ _ ≤ ((p.hi+q.hi:ℤ):ℝ)
  push_cast
  constructor <;> linarith only [hp.1,hp.2,hq.1,hq.2]

theorem enc.neg (hp : enc p x) : enc (-p) (-x) := by
  change ((-p.hi:ℤ):ℝ) ≤ _ ∧ _ ≤ ((-p.lo:ℤ):ℝ)
  push_cast
  constructor <;> linarith only [hp.1,hp.2]

theorem enc.sub (hp : enc p x) (hq : enc q y) : enc (p-q) (x-y) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem enc.cut (hp : enc p x) : enc (positiveI p) (cut x) := by
  unfold enc positiveI
  simp only [Int.cast_max,Int.cast_zero]
  rw [SteinerScalar.cut,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1000000000),mul_zero]
  exact ⟨max_le_max hp.1 le_rfl,max_le_max hp.2 le_rfl⟩

theorem corners {a b c d X Y L H : ℝ} (hx : a ≤ X ∧ X ≤ b) (hy : c ≤ Y ∧ Y ≤ d)
    (h1 : L ≤ a*c ∧ a*c ≤ H) (h2 : L ≤ a*d ∧ a*d ≤ H)
    (h3 : L ≤ b*c ∧ b*c ≤ H) (h4 : L ≤ b*d ∧ b*d ≤ H) :
    L ≤ X*Y ∧ X*Y ≤ H := by
  have aux (z : ℝ) (hl : L ≤ z*c ∧ z*c ≤ H) (hr : L ≤ z*d ∧ z*d ≤ H) :
      L ≤ z*Y ∧ z*Y ≤ H := by
    rcases le_total 0 z with h|h
    · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_left hy.1 h),
        (mul_le_mul_of_nonneg_left hy.2 h).trans hr.2⟩
    · exact ⟨hr.1.trans (mul_le_mul_of_nonpos_left hy.2 h),
        (mul_le_mul_of_nonpos_left hy.1 h).trans hl.2⟩
  have ha := aux a h1 h2
  have hb := aux b h3 h4
  rcases le_total 0 Y with h|h
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right hx.1 h),
      (mul_le_mul_of_nonneg_right hx.2 h).trans hb.2⟩
  · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right hx.2 h),
      (mul_le_mul_of_nonpos_right hx.1 h).trans ha.2⟩

end SteinerScalar

