module

public import SteinerScalar.Rounded

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

def rI : RangeI := ⟨381966010,381966015⟩
def sI : RangeI := ⟨1732050000,1732051000⟩
def hI := 1+4*sqI rI
def lI (x : RangeI) := -(tick 140000000)*(x+1)
def tI (x : RangeI) := tick 1140000000 - tick 140000000*sqI x
def U0 := 2*rI + 2*sqI rI

def angleCheck (w : RangeI) :=
  let m := tick 2100000000 - 6*(w-rI)
  let k := sI*U0
  let p := k+(w-rI)*m
  let z := sqI w
  let a := sqI rI
  let h := m*(k+p)*sqI (1+z)*(1+4*z) +
    sqI k*(w+rI)*(6+9*(z+a)+4*(sqI z+z*a+sqI a)) -
    12*(sqI hI*hI)*(w+rI)
  decide (0 < p.lo) && decide (0 < h.lo)

def matI (x b : RangeI) : RangeI × RangeI × RangeI :=
  let l := lI x
  let t := tI x
  let i := reciprocal t
  let j := reciprocal sI
  let K := (tick 1050000000-2*((b-rI)-rI*l*(x-1))*i)*sqI i*j
  let D := hI - sqI t
  let T := t*positiveI (sqI t+4*sqI b-hI)*reciprocal (24*hI*D)
  let N := sqI rI*rI
  let A := U0*rI*sqI l*i-2*N*l+(3*sqI rI+4*N)*(x+1)*l+N+
    tick 11900000*j*sqI (x+1)+K*sqI rI*sqI l+T*sqI (t+1)*sqI l
  let B := -U0*l*i-2*rI*l-2*sqI rI*(1+l*x)-2*K*rI*l+
    8*T*(t+1)*l*(b+rI)
  let C := -t+K+16*T*sqI (b+rI)
  (A,B,C)

def matrixCheck (x b : RangeI) : Bool :=
  let M := matI x b
  let A := M.1
  let B := M.2.1
  let C := M.2.2
  let a := x-1
  let v := b-rI
  (decide (A.hi < 0) && decide (C.hi < 0) &&
    (decide ((sqI B-4*A*C).hi < 0) || decide ((B*a*v).hi ≤ 0))) ||
    decide ((A*sqI a+B*a*v+C*sqI v).hi < 0)

def leftI (p : RangeI) : RangeI := ⟨p.lo,(p.lo+p.hi)/2⟩
def rightI (p : RangeI) : RangeI := ⟨(p.lo+p.hi)/2,p.hi⟩

def gridCheck : ℕ → RangeI → RangeI → Bool
  | 0, x, b => matrixCheck x b
  | k+1, x, b => matrixCheck x b ||
      if 5*(x.hi-x.lo) > 8*(b.hi-b.lo) then
        gridCheck k (leftI x) b && gridCheck k (rightI x) b
      else gridCheck k x (leftI b) && gridCheck k x (rightI b)

def angleGrid : ℕ → RangeI → Bool
  | 0, w => angleCheck w
  | n+1, w => angleCheck w || (angleGrid n (leftI w) && angleGrid n (rightI w))

end SteinerScalar

