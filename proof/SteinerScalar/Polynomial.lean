module

public import SteinerScalar.Check

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

/-- The affine distance after substituting a = x²/20 and f = discount. -/
def distFor (x f : ℝ) := 57/50 - 7/50*x^2 - f

def correction (x f : ℝ) := -0.0562 + 0.233*x^2 - 0.1482*x^4 - 1.059*f*x^2

def lhs (k p w x b f : ℝ) :=
  4.174 + correction x f - distFor x f * b * (k*b + p*x) - w

/-- A positive value suffices for the desired strict inequality.
The intermediate left side is allowed to have either sign. -/
def gap (q k p w x b f : ℝ) :=
  (4.174 * distFor x f)^2 - (lhs k p w x b f)^2 * ((distFor x f)^2 + q*b^2)

def dGap := gap 1 1.0471 0.3929 (3/100)
def tGap := gap 1.654 1.732 0.5053 0

def positiveBox (P : List (List ℤ)) (x b : ℝ) := 0 < atBox P x b

theorem positive_of_check {l r d u v e : ℤ} {x b : ℝ} {P : List (List ℤ)}
    (hc : valid l r d u v e P = true) (hd : 0 < d) (he : 0 < e)
    (hx : (l:ℝ) ≤ d*x) (hx' : d*x < (r:ℝ)) (hy : (u:ℝ) ≤ e*b) (hy' : e*b < (v:ℝ)) :
    positiveBox P x b := valid_sound hc hd he hx hx' hy hy'

end SteinerScalar

