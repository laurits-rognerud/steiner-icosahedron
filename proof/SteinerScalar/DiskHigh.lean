module

public import SteinerScalar.Polynomial

@[expose] public section

noncomputable section
namespace SteinerScalar

/-- Monomial coefficients in ascending powers of x, then of b. -/
def tableDiskHigh : List (List ℤ) := [
  [9255324411360000, 0, -40270984395465600, 0, 79073576532194544, 0, -14249053656360000],
  [0, 47590056215625600, 0, 22722049913774112, 0, -10693254095280000],
  [-27029510315520000, 0, -61154109940067856, 0, 668072981860224, 0, 3499767564720000],
  [0, -14820598954540800, 0, 4416744838426752, 0, 2626413286560000],
  [21260797425280000, 0, 11330988650690624, 0, -5404175417267936, 0, -214898008360000],
  [0, -571514439657600, 0, -2841448025604928, 0, -161270991280000],
  [-3170057010240000, 0, 2240906629791264, 0, 541438904177024],
  [0, 670238957001600, 0, 265993184833152],
  [-279039973120000, 0, -421746706054976, 0, -4212000963856],
  [0, -83086518995200, 0, -3160911429088],
  [83642657280000, 0, 7923261106544],
  [0, 3195540566400],
  [-4304795040000]
]

set_option maxHeartbeats 4000000 in
theorem identityDiskHigh (x b : ℝ) :
    atBox tableDiskHigh x b = 10000000000000000 * dGap x b 0 := by
  simp only [atBox,atZ,atP,tableDiskHigh,dGap,gap,lhs,correction,distFor]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
theorem boxDiskHigh01 : valid 0 5 6 50 151 200 tableDiskHigh = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem boxDiskHigh02 : valid 5 10 6 100 201 400 tableDiskHigh = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem boxDiskHigh03 : valid 5 10 6 201 302 400 tableDiskHigh = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem boxDiskHigh04 : valid 0 5 6 151 252 200 tableDiskHigh = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem boxDiskHigh05 : valid 5 10 6 151 252 200 tableDiskHigh = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem positiveDiskHigh {x b : ℝ} (xl : 0 ≤ x) (xr : x < (5/3))
    (bl : (1/4) ≤ b) (br : b < (63/50)) : 0 < dGap x b 0 := by
  have h : positiveBox tableDiskHigh x b := by
    rcases lt_or_ge b (151/200) with h1s4|h1s4
    · rcases lt_or_ge x (5/6) with h1s6|h1s6
      · apply positive_of_check boxDiskHigh01 <;> norm_num <;> linarith
      · rcases lt_or_ge b (201/400) with h2s8|h2s8
        · apply positive_of_check boxDiskHigh02 <;> norm_num <;> linarith
        · apply positive_of_check boxDiskHigh03 <;> norm_num <;> linarith
    · rcases lt_or_ge x (5/6) with h4s6|h4s6
      · apply positive_of_check boxDiskHigh04 <;> norm_num <;> linarith
      · apply positive_of_check boxDiskHigh05 <;> norm_num <;> linarith
  unfold positiveBox at h
  rw [identityDiskHigh] at h
  exact pos_of_mul_pos_right h (by norm_num)

end SteinerScalar

