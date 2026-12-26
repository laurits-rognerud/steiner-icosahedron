module

public import SteinerScalar.Literals

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

def testSlope (w : ℝ) :=
  (2.1-6*(w-r))*(tangentPrice+slope w)*(1+w^2)^2*(1+4*w^2) +
    tangentPrice^2*(w+r)*(6+9*(w^2+r^2)+4*((w^2)^2+w^2*r^2+(r^2)^2)) -
    12*((R^2)^2*R^2)*(w+r)

theorem enc.pos {p : RangeI} {x : ℝ} (hp : enc p x) (h : 0 < p.lo) : 0 < x := by
  have he : (0:ℝ) < p.lo := by exact_mod_cast h
  linarith only [hp.1,he]

theorem angle_sound {w : ℝ} {p : RangeI} (hw : enc p w) (h : angleCheck p = true) :
    0 < slope w ∧ 0 < testSlope w := by
  have hm := c2100000000.sub (c6.mul (hw.sub er))
  have hk : enc (sI*U0) tangentPrice := es.mul eU
  have hp : enc _ (slope w) := hk.add ((hw.sub er).mul hm)
  have h1 := ((hm.mul (hk.add hp)).mul (c1.add hw.sq).sq).mul (c1.add (c4.mul hw.sq))
  have h2 := (hk.sq.mul (hw.add er)).mul ((c6.add (c9.mul (hw.sq.add er.sq))).add
    (c4.mul ((hw.sq.sq.add (hw.sq.mul er.sq)).add er.sq.sq)))
  have h3 := (c12.mul (eH.sq.mul eH)).mul (hw.add er)
  have ht : enc _ (testSlope w) := (h1.add h2).sub h3
  exact ⟨hp.pos (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1),
    ht.pos (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2)⟩

theorem angle_grid_sound {w : ℝ} {p : RangeI} {k : ℕ} (hw : enc p w)
    (h : angleGrid k p = true) : 0 < slope w ∧ 0 < testSlope w := by
  induction k generalizing p with
  | zero => exact angle_sound hw h
  | succ k ih =>
    rw [angleGrid,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|⟨h1,h2⟩
    · exact angle_sound hw h
    rcases enc_split hw with hl|hr
    · exact ih hl h1
    · exact ih hr h2

/- The factor w-r is removed symbolically before interval evaluation. -/
set_option maxHeartbeats 800000 in
theorem slope_factor (w : ℝ) :
    (slope w * ((1+w^2)*rad 1 w))^2 - (2*Real.sqrt 3*R^3*1*w)^2 =
      (w-r)*testSlope w := by
  have h0 : tangentPrice^2*((1+r^2)^2*(1+4*r^2)) = 12*((R^2)^2*R^2)*r^2 := by
    have he := congrArg (fun y : ℝ => y^2) tangent_price_identity
    have hR : 1+4*r^2 = R^2 := (Real.sq_sqrt (by positivity)).symm
    rw [hR,← mul_pow,← mul_pow,he]
    rw [mul_pow _ r,mul_pow _ (R^3),mul_pow (2:ℝ),Real.sq_sqrt (by norm_num)]
    ring
  rw [mul_pow,mul_pow (1+w^2),rad_sq,mul_pow _ w,mul_pow _ (1:ℝ),mul_pow _ (R^3),
    mul_pow (2:ℝ),Real.sq_sqrt (by norm_num)]
  unfold testSlope slope
  linear_combination h0

end SteinerScalar

