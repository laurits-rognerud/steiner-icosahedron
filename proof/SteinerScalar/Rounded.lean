module

public import SteinerScalar.Enclosure

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

variable {p q : RangeI} {x y : ℝ}

theorem enc.mul (hp : enc p x) (hq : enc q y) : enc (p*q) (x*y) := by
  let L := least4 (p.lo*q.lo) (p.lo*q.hi) (p.hi*q.lo) (p.hi*q.hi)
  let H := most4 (p.lo*q.lo) (p.lo*q.hi) (p.hi*q.lo) (p.hi*q.hi)
  have hh : (L:ℝ) ≤ (1000000000*x)*(1000000000*y) ∧
      (1000000000*x)*(1000000000*y) ≤ (H:ℝ) := by
    apply corners hp hq <;> unfold L H least4 most4 <;> push_cast <;>
      constructor <;> solve_by_elim [min_le_of_left_le,min_le_of_right_le,
        le_max_of_le_left,le_max_of_le_right,le_refl]
  have hl : ((L/scaleI:ℤ):ℝ) * 1000000000 ≤ (L:ℝ) := by
    exact_mod_cast Int.ediv_mul_le L (by decide : scaleI ≠ 0)
  have hu : (H:ℝ) < ((H/scaleI+1:ℤ):ℝ) * 1000000000 := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self H (by decide : 0 < scaleI)
  change ((L/scaleI:ℤ):ℝ) ≤ _ ∧ _ ≤ ((H/scaleI+1:ℤ):ℝ)
  constructor <;> linarith only [hl,hu,hh.1,hh.2]

theorem enc.inv (hp : enc p x) (hx : 1/10 ≤ x) : enc (reciprocal p) x⁻¹ := by
  have h0 : 0 < x := by linarith
  unfold reciprocal
  split
  · next h =>
    have hl : (0:ℝ) < p.lo := by exact_mod_cast h
    have hh : (0:ℝ) < p.hi := hl.trans_le (hp.1.trans hp.2)
    have hh' : 0 < p.hi := by exact_mod_cast hh
    have h1 : ((scaleI^2/p.hi:ℤ):ℝ)*p.hi ≤ 1000000000000000000 := by
      exact_mod_cast Int.ediv_mul_le (scaleI^(2:ℕ)) hh'.ne'
    have h2 : (1000000000000000000:ℝ) < ((scaleI^2/p.lo+1:ℤ):ℝ)*p.lo := by
      exact_mod_cast Int.lt_ediv_add_one_mul_self (scaleI^(2:ℕ)) h
    unfold enc
    dsimp only
    rw [← div_eq_mul_inv,le_div_iff₀ h0,div_le_iff₀ h0]
    have ha : (0:ℝ) ≤ ((scaleI^2/p.hi:ℤ):ℝ) := by
      exact_mod_cast Int.ediv_nonneg (sq_nonneg scaleI) hh'.le
    have hb : (0:ℝ) ≤ ((scaleI^2/p.lo+1:ℤ):ℝ) := by
      exact_mod_cast add_nonneg (Int.ediv_nonneg (sq_nonneg scaleI) h.le) (by norm_num : (0:ℤ) ≤ 1)
    constructor
    · linarith only [h1,mul_le_mul_of_nonneg_left hp.2 ha]
    · linarith only [h2,mul_le_mul_of_nonneg_left hp.1 hb]
  · simp only [enc,scaleI,Int.cast_zero,Int.cast_mul,Int.cast_ofNat]
    rw [← div_eq_mul_inv,le_div_iff₀ h0,div_le_iff₀ h0]
    constructor <;> linarith

def sqI (p : RangeI) := p*p
theorem enc.sq (hp : enc p x) : enc (sqI p) (x^2) := by
  rw [pow_two]
  exact hp.mul hp

theorem enc.cube (hp : enc p x) : enc (sqI p*p) (x^3) := by
  rw [pow_succ]
  exact hp.sq.mul hp

end SteinerScalar

