module

public import SteinerScalar.Polynomial

@[expose] public section

noncomputable section
namespace SteinerScalar

/-- Monomial coefficients in ascending powers of x, then of b. -/
def tableTriHigh : List (List ℤ) := [
  [6056125083360000, 0, -69128505699552000, 0, 218291562421401600, 0, -64482368812416000],
  [0, 61653693231619200, 0, 48903742185713280, 0, -37624643141932800],
  [-26425426139520000, 0, -101950989912652944, 0, 1588829193377040, 0, 15837774796032000],
  [0, -19225929865305600, 0, 9325785152858880, 0, 9241140420825600],
  [21372733089280000, 0, 18958043334109376, 0, -14785447670605280, 0, -972494943616000],
  [0, -714689318563200, 0, -6044400204024320, 0, -567438446892800],
  [-3201180354240000, 0, 3703773656869536, 0, 1481331427105040],
  [0, 861147572611200, 0, 565825687754880],
  [-277297141120000, 0, -697589550895424, 0, -11524123878400],
  [0, -106855734406400, 0, -6724179902720],
  [83642657280000, 0, 13105861721456],
  [0, 4109714044800],
  [-4304795040000]
]

set_option maxHeartbeats 4000000 in
theorem identityTriHigh (x b : ℝ) :
    atBox tableTriHigh x b = 10000000000000000 * tGap x b 0 := by
  simp only [atBox,atZ,atP,tableTriHigh,tGap,gap,lhs,correction,distFor]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
theorem boxTriHigh01 : valid 0 4 5 20 37 80 tableTriHigh = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem boxTriHigh02 : valid 0 4 5 37 54 80 tableTriHigh = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem boxTriHigh03 : valid 0 4 5 27 44 40 tableTriHigh = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem positiveTriHighLeft {x b : ℝ} (xl : 0 ≤ x) (xr : x < (4/5))
    (bl : (1/4) ≤ b) (br : b < (11/10)) : 0 < tGap x b 0 := by
  have h : positiveBox tableTriHigh x b := by
    rcases lt_or_ge b (27/40) with h1s4|h1s4
    · rcases lt_or_ge b (37/80) with h1s6|h1s6
      · apply positive_of_check boxTriHigh01 <;> norm_num <;> linarith
      · apply positive_of_check boxTriHigh02 <;> norm_num <;> linarith
    · apply positive_of_check boxTriHigh03 <;> norm_num <;> linarith
  unfold positiveBox at h
  rw [identityTriHigh] at h
  exact pos_of_mul_pos_right h (by norm_num)

set_option maxHeartbeats 4000000 in
theorem boxTriHigh04 : valid 201 250 150 20 37 80 tableTriHigh = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem boxTriHigh05 : valid 201 250 150 74 91 160 tableTriHigh = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem boxTriHigh06 : valid 201 250 150 91 108 160 tableTriHigh = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem boxTriHigh07 : valid 201 250 150 27 44 40 tableTriHigh = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem positiveTriHighRight {x b : ℝ} (xl : (67/50) ≤ x) (xr : x < (5/3))
    (bl : (1/4) ≤ b) (br : b < (11/10)) : 0 < tGap x b 0 := by
  have h : positiveBox tableTriHigh x b := by
    rcases lt_or_ge b (27/40) with h4s4|h4s4
    · rcases lt_or_ge b (37/80) with h4s6|h4s6
      · apply positive_of_check boxTriHigh04 <;> norm_num <;> linarith
      · rcases lt_or_ge b (91/160) with h5s8|h5s8
        · apply positive_of_check boxTriHigh05 <;> norm_num <;> linarith
        · apply positive_of_check boxTriHigh06 <;> norm_num <;> linarith
    · apply positive_of_check boxTriHigh07 <;> norm_num <;> linarith
  unfold positiveBox at h
  rw [identityTriHigh] at h
  exact pos_of_mul_pos_right h (by norm_num)

set_option maxHeartbeats 4000000 in
theorem boxTriHigh08 : valid 160 187 200 25 27 100 tableTriHigh = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem boxTriHigh09 : valid 187 214 200 25 27 100 tableTriHigh = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem boxTriHigh10 : valid 107 134 100 25 27 100 tableTriHigh = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem positiveTriHighBottom {x b : ℝ} (xl : (4/5) ≤ x) (xr : x < (67/50))
    (bl : (1/4) ≤ b) (br : b < (27/100)) : 0 < tGap x b 0 := by
  have h : positiveBox tableTriHigh x b := by
    rcases lt_or_ge x (107/100) with h8s4|h8s4
    · rcases lt_or_ge x (187/200) with h8s6|h8s6
      · apply positive_of_check boxTriHigh08 <;> norm_num <;> linarith
      · apply positive_of_check boxTriHigh09 <;> norm_num <;> linarith
    · apply positive_of_check boxTriHigh10 <;> norm_num <;> linarith
  unfold positiveBox at h
  rw [identityTriHigh] at h
  exact pos_of_mul_pos_right h (by norm_num)

set_option maxHeartbeats 4000000 in
theorem boxTriHigh11 : valid 40 47 50 53 110 100 tableTriHigh = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem positiveTriHighFirst {x b : ℝ} (xl : (4/5) ≤ x) (xr : x < (47/50))
    (bl : (53/100) ≤ b) (br : b < (11/10)) : 0 < tGap x b 0 := by
  have h : positiveBox tableTriHigh x b := by
    apply positive_of_check boxTriHigh11 <;> norm_num <;> linarith
  unfold positiveBox at h
  rw [identityTriHigh] at h
  exact pos_of_mul_pos_right h (by norm_num)

set_option maxHeartbeats 4000000 in
theorem boxTriHigh12 : valid 47 52 50 57 110 100 tableTriHigh = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem positiveTriHighSecond {x b : ℝ} (xl : (47/50) ≤ x) (xr : x < (26/25))
    (bl : (57/100) ≤ b) (br : b < (11/10)) : 0 < tGap x b 0 := by
  have h : positiveBox tableTriHigh x b := by
    apply positive_of_check boxTriHigh12 <;> norm_num <;> linarith
  unfold positiveBox at h
  rw [identityTriHigh] at h
  exact pos_of_mul_pos_right h (by norm_num)

set_option maxHeartbeats 4000000 in
theorem boxTriHigh13 : valid 52 67 50 6 11 10 tableTriHigh = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem positiveTriHighThird {x b : ℝ} (xl : (26/25) ≤ x) (xr : x < (67/50))
    (bl : (3/5) ≤ b) (br : b < (11/10)) : 0 < tGap x b 0 := by
  have h : positiveBox tableTriHigh x b := by
    apply positive_of_check boxTriHigh13 <;> norm_num <;> linarith
  unfold positiveBox at h
  rw [identityTriHigh] at h
  exact pos_of_mul_pos_right h (by norm_num)

end SteinerScalar

