module

public import SteinerScalar.Polynomial

@[expose] public section

noncomputable section
namespace SteinerScalar

/-- Monomial coefficients in ascending powers of x, then of b. -/
def tableTriMid : List (List ℤ) := [
  [4567257767160000, 5536070020800000, -140375198180592000, 251643679594560000, 357263395091697600, 102509461915776000, -112136462941536000, -84604396250880000, -21749923929600000],
  [0, 40378494927553200, 73415445322824000, 95822386206220080, 9526023095500800, -65430201760228800, -49365590560704000, -12690804343680000],
  [-7276923793260000, -59325290352240000, -133143006113569209, -156620506276869840, -2059207814457660, 85113559037911200, 56461325822856000, 11964258055680000],
  [0, -16403167413715500, -13211326772978400, 6939204952242480, 35578456873497600, 26265073849113600, 6980992604544000],
  [13692500807837500, 29042388408960000, 31837554666123896, -18537919685621280, -34749760567881680, -17800833814363200, -2242500432256000],
  [0, 660768758595000, -4191268482496800, -9562072385157920, -6713074475913600, -1308470517804800],
  [-3272313360450000, -698726344440000, 5534532942013416, 8047938340630080, 2876576033866640, 197556409344000],
  [0, 545951597226000, 1147534165612800, 990006717598080, 115271655475200],
  [-38041428850000, -838373333040000, -1116013525753184, -224696357208960, -11524123878400],
  [0, -89240891516000, -70459371561600, -6724179902720],
  [65189801040000, 73811424960000, 13105861721456],
  [0, 4109714044800],
  [-4304795040000]
]

set_option maxHeartbeats 4000000 in
theorem identityTriMid (x b : ℝ) :
    atBox tableTriMid x b = 10000000000000000 * tGap x b (3/5 * (1/4-b)) := by
  simp only [atBox,atZ,atP,tableTriMid,tGap,gap,lhs,correction,distFor]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
theorem boxTriMid01 : valid 0 5 6 150 251 1000 tableTriMid = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem boxTriMid02 : valid 10 15 12 150 251 1000 tableTriMid = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem boxTriMid03 : valid 15 20 12 150 251 1000 tableTriMid = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem positiveTriMid {x b : ℝ} (xl : 0 ≤ x) (xr : x < (5/3))
    (bl : (3/20) ≤ b) (br : b < (251/1000)) : 0 < tGap x b (3/5 * (1/4-b)) := by
  have h : positiveBox tableTriMid x b := by
    rcases lt_or_ge x (5/6) with h1s4|h1s4
    · apply positive_of_check boxTriMid01 <;> norm_num <;> linarith
    · rcases lt_or_ge x (5/4) with h2s6|h2s6
      · apply positive_of_check boxTriMid02 <;> norm_num <;> linarith
      · apply positive_of_check boxTriMid03 <;> norm_num <;> linarith
  unfold positiveBox at h
  rw [identityTriMid] at h
  exact pos_of_mul_pos_right h (by norm_num)

end SteinerScalar

