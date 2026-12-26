module

public import SteinerScalar
public meta import SteinerScalar

@[expose] public section

open SteinerScalar

/- Diagnostic counts independent of the proof terms. -/
def count1 : ℕ → RangeI → ℕ
  | 0, _ => 1
  | k+1, w => if angleCheck w then 1 else count1 k (leftI w) + count1 k (rightI w)

def count2 : ℕ → RangeI → RangeI → ℕ
  | 0, _, _ => 1
  | k+1, x, b => if matrixCheck x b then 1 else
      if 5*(x.hi-x.lo) > 8*(b.hi-b.lo) then
        count2 k (leftI x) b + count2 k (rightI x) b
      else count2 k x (leftI b) + count2 k x (rightI b)

#eval count1 8 ⟨250000000,680000000⟩
#eval count2 12 ⟨800000000,1340000000⟩ ⟨270000000,600000000⟩
