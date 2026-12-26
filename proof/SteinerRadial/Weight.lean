module

public import SteinerSpread.Cap

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

/-- Distance from the origin to the point with planar coordinates y. -/
def depth (t : ℝ) (y : F) : ℝ := Real.sqrt (t^2 + ‖y‖^2)

/-- The weight J on page 5, with an arbitrary enclosing ball radius H. -/
def J (H t : ℝ) (y : F) : ℝ :=
  t/3 * max (H^3 / depth t y ^ 3 - 1) 0

def flux (H t : ℝ) (D : Set F) : ℝ := ∫ y in D, J H t y

variable {t H : ℝ} {D : Set F}

theorem depth_sq (t : ℝ) (y : F) : depth t y ^ 2 = t^2 + ‖y‖^2 :=
  Real.sq_sqrt (by positivity)

theorem depth_ge (t : ℝ) (y : F) : t ≤ depth t y :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

theorem depth_pos (ht : 0 < t) (y : F) : 0 < depth t y :=
  ht.trans_le (depth_ge t y)

theorem norm_eq (n : E) (t : ℝ) (y : F) :
    ‖SteinerVolume.join n (t,y)‖ = depth t y := by
  rw [depth,← SteinerSpread.norm_join,Real.sqrt_sq (norm_nonneg _)]

@[fun_prop] theorem depth_cont (t : ℝ) : Continuous (depth t) := by
  unfold depth
  fun_prop

theorem J_cont (H : ℝ) (ht : 0 < t) : Continuous (J H t) := by
  have hne : ∀ y, depth t y ^ 3 ≠ 0 := fun y => (pow_pos (depth_pos ht y) 3).ne'
  unfold J
  fun_prop (disch := exact hne _)

theorem J_nonneg (H : ℝ) (ht : 0 < t) (y : F) : 0 ≤ J H t y :=
  mul_nonneg (by positivity) (le_max_right _ _)

theorem flux_nonneg (H : ℝ) (ht : 0 < t) (D : Set F) : 0 ≤ flux H t D :=
  integral_nonneg (J_nonneg H ht)

theorem J_pos_iff (hH : 0 ≤ H) (ht : 0 < t) (y : F) :
    0 < J H t y ↔ depth t y < H := by
  have hp := depth_pos ht y
  rw [J,mul_pos_iff_of_pos_left (by positivity : 0 < t/3),lt_max_iff,
    lt_self_iff_false,or_false,sub_pos,lt_div_iff₀ (by positivity),one_mul]
  exact pow_lt_pow_iff_left₀ hp.le hH (by decide : (3:ℕ) ≠ 0)

theorem J_zero (hH : 0 ≤ H) (ht : 0 < t) {y : F} (hy : H ≤ depth t y) :
    J H t y = 0 :=
  le_antisymm (not_lt.mp (fun h => hy.not_gt ((J_pos_iff hH ht y).mp h))) (J_nonneg H ht y)

theorem flux_mono (H : ℝ) (ht : 0 < t) {A : Set F} (hD : IsCompact D) (hs : A ⊆ D) :
    flux H t A ≤ flux H t D :=
  setIntegral_mono_set ((J_cont H ht).continuousOn.integrableOn_compact hD)
    (Filter.Eventually.of_forall fun y => J_nonneg H ht y) (Filter.Eventually.of_forall fun _ h => hs h)

end SteinerRadial

