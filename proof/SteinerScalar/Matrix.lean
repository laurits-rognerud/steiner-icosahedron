module

public import SteinerScalar.Literals
public import SteinerScalar.Checks
public import SteinerScalar.Reduction

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

def quad (A B C a v : ℝ) := A*a^2+B*a*v+C*v^2
def safe (A B C a v : ℝ) : Prop :=
  quad A B C a v ≤ 0 ∧ (quad A B C a v = 0 → a = 0 ∧ v = 0)

theorem matrix_safe {A B C a v : ℝ} (hA : A < 0) (hC : C < 0)
    (h : B^2 - 4*A*C < 0 ∨ B*a*v ≤ 0) : safe A B C a v := by
  by_cases ha : a = 0
  · subst a
    by_cases hv : v = 0
    · simp [safe,quad,hv]
    · have hn := mul_neg_of_neg_of_pos hC (sq_pos_of_ne_zero hv)
      have hq : quad A B C 0 v < 0 := by simpa [quad] using hn
      exact ⟨hq.le,fun he => (hq.ne he).elim⟩
  suffices hq : quad A B C a v < 0 from ⟨hq.le,fun he => (hq.ne he).elim⟩
  unfold quad
  rcases h with h|h
  · by_contra! hx
    have hs := mul_nonpos_of_nonpos_of_nonneg hC.le hx
    linarith only [hs,sq_nonneg (B*a+2*C*v),mul_neg_of_neg_of_pos h (sq_pos_of_ne_zero ha)]
  · linarith only [mul_neg_of_neg_of_pos hA (sq_pos_of_ne_zero ha),h,
      mul_nonpos_of_nonpos_of_nonneg hC.le (sq_nonneg v)]

theorem enc.negative {p : RangeI} {x : ℝ} (hp : enc p x) (h : p.hi < 0) : x < 0 := by
  have he : (p.hi:ℝ) < 0 := by exact_mod_cast h
  linarith only [hp.2,he]

theorem enc.nonpos {p : RangeI} {x : ℝ} (hp : enc p x) (h : p.hi ≤ 0) : x ≤ 0 := by
  have he : (p.hi:ℝ) ≤ 0 := by exact_mod_cast h
  linarith only [hp.2,he]

theorem check_sound {X U : RangeI} {x b A B C : ℝ}
    (hx : enc X x) (hb : enc U b)
    (ha : enc (matI X U).1 A) (hw : enc (matI X U).2.1 B) (hc : enc (matI X U).2.2 C)
    (h : matrixCheck X U = true) : safe A B C (x-1) (b-r) := by
  have ha' := hx.sub c1
  have hv := hb.sub er
  have hq := (((ha.mul ha'.sq).add ((hw.mul ha').mul hv))).add (hc.mul hv.sq)
  simp only [matrixCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨h1,h2⟩,h3|h3⟩|h
  · exact matrix_safe (ha.negative h1) (hc.negative h2)
      (Or.inl ((hw.sq.sub ((c4.mul ha).mul hc)).negative h3))
  · exact matrix_safe (ha.negative h1) (hc.negative h2)
      (Or.inr (((hw.mul ha').mul hv).nonpos h3))
  · have hn := hq.negative h
    exact ⟨hn.le,fun he => (hn.ne he).elim⟩

theorem grid_point {X U : RangeI} {x b : ℝ} {k : ℕ}
    (hx : enc X x) (hb : enc U b) (hc : gridCheck k X U = true) :
    ∃ p q, enc p x ∧ enc q b ∧ matrixCheck p q = true := by
  induction k generalizing X U with
  | zero => exact ⟨_,_,hx,hb,hc⟩
  | succ k ih =>
    rw [gridCheck,Bool.or_eq_true] at hc
    rcases hc with hc|hc
    · exact ⟨_,_,hx,hb,hc⟩
    split at hc
    · rw [Bool.and_eq_true] at hc
      rcases enc_split hx with h|h
      · exact ih h hb hc.1
      · exact ih h hb hc.2
    · rw [Bool.and_eq_true] at hc
      rcases enc_split hb with h|h
      · exact ih hx h hc.1
      · exact ih hx h hc.2

end SteinerScalar

