module

public import SteinerScalar.Matrix

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

def linX (x : ℝ) := -0.14*(x+1)

def bend (x b t l : ℝ) :=
  (1.05-2*((b-r)-r*l*(x-1))*t⁻¹)*(t⁻¹)^2*(Real.sqrt 3)⁻¹

def adjust (t b : ℝ) := t*cut (t^2+4*b^2-R^2)*(24*R^2*(R^2-t^2))⁻¹

def aa (x t l K T : ℝ) :=
  (2*r+2*r^2)*r*l^2*t⁻¹-2*r^3*l+(3*r^2+4*r^3)*(x+1)*l+r^3+
    0.0119*(Real.sqrt 3)⁻¹*(x+1)^2+K*r^2*l^2+T*(t+1)^2*l^2
def ab (x b t l K T : ℝ) :=
  -(2*r+2*r^2)*l*t⁻¹-2*r*l-2*r^2*(1+l*x)-2*K*r*l+8*T*(t+1)*l*(b+r)
def bb (b t K T : ℝ) := -t+K+16*T*(b+r)^2

def controlled (x b t l K T : ℝ) :=
  safe (aa x t l K T) (ab x b t l K T) (bb b t K T) (x-1) (b-r)

theorem reciprocal_ranges {x b : ℝ} (hw : Window x b) :
    1/10 ≤ distFor x 0 ∧ 1/10 ≤ 24*R^2*(R^2-(distFor x 0)^2) := by
  have h := dist_range (by linarith only [hw.1] : 0 ≤ x)
    (by linarith only [hw.2.1]) (show (0:ℝ) ∈ Icc (0:ℝ) (3/50) by norm_num)
  have hR : 1.58 ≤ R^2 := by
    have hh : R^2 = 1+4*r^2 := Real.sq_sqrt (by positivity)
    nlinarith only [r_bounds.1,hh]
  have ht : 0 ≤ distFor x 0 := by linarith only [h.1]
  have he : 0.28 ≤ R^2-(distFor x 0)^2 := by linarith only [hR,pow_le_pow_left₀ ht h.2 2]
  constructor
  · linarith only [h.1]
  · linarith only [mul_le_mul hR he (by norm_num) (sq_nonneg _)]

theorem controlled_window {x b : ℝ} (hw : Window x b) :
    let t := distFor x 0
    let l := linX x
    controlled x b t l (bend x b t l) (adjust t b) := by
  have hx' : enc ⟨800000000,1340000000⟩ x := by
    unfold enc; norm_num; constructor <;> linarith only [hw.1,hw.2.1]
  have hb' : enc ⟨270000000,600000000⟩ b := by
    unfold enc; norm_num; constructor <;> linarith only [hw.2.2.1,hw.2.2.2,(roof_bounds x).2]
  obtain ⟨X,U,hx,hb,h⟩ := grid_point hx' hb' region_verified
  have hL : enc (lI X) (linX x) := c140000000.neg.mul (hx.add c1)
  have ht := et hx
  have hi := ht.inv (reciprocal_ranges hw).1
  have hj := es.inv (by linarith only [sqrt_three.1])
  have hv := hb.sub er
  have hd := eH.sub ht.sq
  have hD := ((c24.mul eH).mul hd).inv (reciprocal_ranges hw).2
  have hK := ((c1050000000.sub
    ((c2.mul (hv.sub ((er.mul hL).mul (hx.sub c1)))).mul hi)).mul hi.sq).mul hj
  have hT := (ht.mul ((ht.sq.add (c4.mul hb.sq)).sub eH).cut).mul hD
  have h1 := (((((eU.mul er).mul hL.sq).mul hi).sub ((c2.mul er.cube).mul hL)).add
    ((((c3.mul er.sq).add (c4.mul er.cube)).mul (hx.add c1)).mul hL)).add er.cube
  have h2 := (h1.add ((c11900000.mul hj).mul (hx.add c1).sq)).add ((hK.mul er.sq).mul hL.sq)
  have hA := h2.add ((hT.mul (ht.add c1).sq).mul hL.sq)
  have h3 := (((eU.neg.mul hL).mul hi).sub ((c2.mul er).mul hL)).sub
    ((c2.mul er.sq).mul (c1.add (hL.mul hx)))
  have hB := (h3.sub (((c2.mul hK).mul er).mul hL)).add
    ((((c8.mul hT).mul (ht.add c1)).mul hL).mul (hb.add er))
  have hC := (ht.neg.add hK).add ((c16.mul hT).mul (hb.add er).sq)
  exact check_sound hx hb hA hB hC h

end SteinerScalar

