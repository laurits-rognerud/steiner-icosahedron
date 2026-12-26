module

public import SteinerScalar.Polynomial

@[expose] public section

noncomputable section
namespace SteinerScalar

/-- Monomial coefficients in ascending powers of x, then of b. -/
def tableDiskLow : List (List ℤ) := [
  [8306717754240000, 0, -59261291555788800, 0, 77538592784542464, 0, -12788624334240000],
  [0, 40464383707468800, 0, 23497431726454272, 0, -9597269603520000],
  [-18313332712704000, 0, -53421757518525696, 0, -2218217703291648, 0, 3315569271840000],
  [0, -14058695708375040, 0, 2745504134608896, 0, 2488181008320000],
  [18126576695641600, 0, 12706251704168192, 0, -4885855238666624, 0, -214898008360000],
  [0, -79476500989440, 0, -2572785288573952, 0, -161270991280000],
  [-3262798406361600, 0, 1801410378838656, 0, 534218331096128],
  [0, 566922216913920, 0, 260574479526144],
  [-176218717249600, 0, -408162495061952, 0, -4212000963856],
  [0, -77607894992320, 0, -3160911429088],
  [76261514784000, 0, 7923261106544],
  [0, 3195540566400],
  [-4304795040000]
]

set_option maxHeartbeats 4000000 in
theorem identityDiskLow (x b : ℝ) :
    atBox tableDiskLow x b = 10000000000000000 * dGap x b (3/50) := by
  simp only [atBox,atZ,atP,tableDiskLow,dGap,gap,lhs,correction,distFor]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
theorem boxDiskLow01 : valid 0 5 3 0 151 1000 tableDiskLow = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem positiveDiskLow {x b : ℝ} (xl : 0 ≤ x) (xr : x < (5/3))
    (bl : 0 ≤ b) (br : b < (151/1000)) : 0 < dGap x b (3/50) := by
  have h : positiveBox tableDiskLow x b := by
    apply positive_of_check boxDiskLow01 <;> norm_num <;> linarith
  unfold positiveBox at h
  rw [identityDiskLow] at h
  exact pos_of_mul_pos_right h (by norm_num)

end SteinerScalar

