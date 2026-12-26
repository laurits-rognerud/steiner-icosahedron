module

public import SteinerScalar.Polynomial

@[expose] public section

noncomputable section
namespace SteinerScalar

/-- Monomial coefficients in ascending powers of x, then of b. -/
def tableTriLow : List (List ℤ) := [
  [5435414202240000, 0, -100770753504096000, 0, 213989467962009600, 0, -57873372562944000],
  [0, 52422268395801600, 0, 50523346384231680, 0, -33768377778355200],
  [-17687515567104000, 0, -89040299448152064, 0, -6307923303330240, 0, 15004207701504000],
  [0, -18229101849953280, 0, 5770646081917440, 0, 8754764609203200],
  [18212790878041600, 0, 21229183807197248, 0, -13367361451376960, 0, -972494943616000],
  [0, -82959827374080, 0, -5472892840604480, 0, -567438446892800],
  [-3291680663961600, 0, 2976821366922624, 0, 1461575786170640],
  [0, 728274198301440, 0, 554298522207360],
  [-174475885249600, 0, -675119915174528, 0, -11524123878400],
  [0, -99809797250240, 0, -6724179902720],
  [76261514784000, 0, 13105861721456],
  [0, 4109714044800],
  [-4304795040000]
]

set_option maxHeartbeats 4000000 in
theorem identityTriLow (x b : ℝ) :
    atBox tableTriLow x b = 10000000000000000 * tGap x b (3/50) := by
  simp only [atBox,atZ,atP,tableTriLow,tGap,gap,lhs,correction,distFor]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
theorem boxTriLow01 : valid 0 5 6 0 151 1000 tableTriLow = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem boxTriLow02 : valid 5 10 6 0 151 1000 tableTriLow = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem positiveTriLow {x b : ℝ} (xl : 0 ≤ x) (xr : x < (5/3))
    (bl : 0 ≤ b) (br : b < (151/1000)) : 0 < tGap x b (3/50) := by
  have h : positiveBox tableTriLow x b := by
    rcases lt_or_ge x (5/6) with h1s4|h1s4
    · apply positive_of_check boxTriLow01 <;> norm_num <;> linarith
    · apply positive_of_check boxTriLow02 <;> norm_num <;> linarith
  unfold positiveBox at h
  rw [identityTriLow] at h
  exact pos_of_mul_pos_right h (by norm_num)

end SteinerScalar

