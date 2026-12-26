module

public import SteinerRadial.Disk
public import SteinerRadial.Fubini

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

variable {H t : ℝ} {D A B : Set F}

/-- The y-section at fixed height before the planar dilation. -/
def row (H t s : ℝ) (D : Set F) : Set F := {y | (s,y) ∈ rays H t D}

def sliceArea (H t : ℝ) (D : Set F) (s : ℝ) : ℝ :=
  (s/t)^2 * volume.real (row H t s D)

theorem row_compact (H t s : ℝ) (hc : IsCompact D) : IsCompact (row H t s D) := by
  apply hc.of_isClosed_subset _ (fun _ h => h.1)
  change IsClosed (D ∩ ({_y : F | t ≤ s} ∩ {y | s * depth t y ≤ H*t}))
  exact hc.isClosed.inter ((isClosed_le continuous_const continuous_const).inter
    (isClosed_le (by fun_prop) continuous_const))

theorem row_empty (H t s : ℝ) (D : Set F) (h : s < t) : row H t s D = ∅ :=
  eq_empty_of_forall_notMem fun _ hy => h.not_ge hy.2.1

theorem row_inter (H : ℝ) (ht : 0 < t) {s : ℝ} (hs : t ≤ s) (hu : s ≤ H) (D : Set F) :
    row H t s D = D ∩ disk (Y (H*t/s) t) := by
  have hp := ht.trans_le hs
  have ht' : t ≤ H*t/s :=
    (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hu ht.le)
  have hd : 0 ≤ (H*t/s)^2 - t^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ ht.le ht' 2)
  ext y
  change y ∈ D ∧ t ≤ s ∧ s * depth t y ≤ H*t ↔ y ∈ D ∧ y ∈ disk (Y (H*t/s) t)
  rw [and_iff_right hs,mul_comm s,← le_div_iff₀ hp,disk_mem,Y,
    ← sq_le_sq₀ (depth_pos ht y).le (ht.le.trans ht'),depth_sq,
    ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),Real.sq_sqrt hd]
  constructor <;> rintro ⟨h,h'⟩ <;> exact ⟨h,by linarith only [h']⟩

theorem row_high (H : ℝ) (ht : 0 < t) {s : ℝ} (h : H < s) (D : Set F) :
    row H t s D = ∅ := by
  apply eq_empty_of_forall_notMem
  intro y hy
  have hu := (mul_le_mul_of_nonneg_left (depth_ge t y)
    (ht.le.trans hy.2.1)).trans hy.2.2
  exact (mul_lt_mul_of_pos_right h ht).not_ge hu

theorem slice_eq (H t : ℝ) (hc : IsCompact D) (s : ℝ) :
    (∫ y : F, density H t D (s,y)) = sliceArea H t D s := by
  have he : (fun y => density H t D (s,y)) =
      fun y => (s/t)^2 * (row H t s D).indicator (1 : F → ℝ) y := by
    funext y
    by_cases hy : (s,y) ∈ rays H t D <;> simp [density,row,hy]
  rw [he,integral_const_mul,integral_indicator_one (row_compact H t s hc).measurableSet]
  rfl

end SteinerRadial

