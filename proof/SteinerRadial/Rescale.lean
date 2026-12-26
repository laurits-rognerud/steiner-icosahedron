module

public import SteinerRadial.FullCap

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

variable {H t b : ℝ}

/-- Choose the comparison sphere whose intersection with the plane is exactly
the prescribed disk. This allows reuse of the cap formula at the smaller radius. -/
def reach (t b : ℝ) : ℝ := Real.sqrt (t^2 + b^2)

theorem reach_pos (ht : 0 < t) (b : ℝ) : 0 < reach t b := by
  unfold reach
  positivity

theorem reach_sq (t b : ℝ) : reach t b ^ 2 = t^2 + b^2 :=
  Real.sq_sqrt (by positivity)

theorem reach_radius (t : ℝ) (hb : 0 ≤ b) : Y (reach t b) t = b := by
  rw [Y,reach_sq,add_sub_cancel_left,Real.sqrt_sq hb]

theorem reach_le (ht : 0 < t) (hH : t ≤ H) (hb : 0 ≤ b) (h : b ≤ Y H t) :
    reach t b ≤ H := by
  have hs := pow_le_pow_left₀ hb h 2
  rw [Y,Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ ht.le hH 2))] at hs
  apply le_of_sq_le_sq _ (ht.le.trans hH)
  rw [reach_sq]
  linarith

theorem J_inside (ht : 0 < t) {y : F} (hy : depth t y ≤ H) :
    J H t y = t/3 * (H^3 / depth t y^3 - 1) := by
  have hp := depth_pos ht y
  have hq : 0 ≤ H^3 / depth t y^3 - 1 := sub_nonneg.mpr
    ((one_le_div (pow_pos hp 3)).mpr (pow_le_pow_left₀ hp.le hy 3))
  rw [J,max_eq_left hq]

theorem rescale_on_disk (ht : 0 < t) (h : reach t b ≤ H) {y : F} (hy : y ∈ disk b) :
    J H t y = H^3 / reach t b^3 * J (reach t b) t y +
      (H^3 / reach t b^3 - 1) * (t/3) := by
  have hle : depth t y ≤ reach t b := Real.sqrt_le_sqrt (add_le_add_right
    (pow_le_pow_left₀ (norm_nonneg y) (disk_mem.mp hy) 2) _)
  rw [J_inside ht (hle.trans h),J_inside ht hle]
  have hp := reach_pos ht b
  have hy' := depth_pos ht y
  field_simp
  ring

theorem disk_rescale (ht : 0 < t) (hb : 0 ≤ b) (h : reach t b ≤ H) :
    diskG H t b = H^3 / reach t b^3 * SteinerSpread.capVol (reach t b) t +
      (Real.pi * b^2) * ((H^3 / reach t b^3 - 1) * (t/3)) := by
  let A := H^3 / reach t b^3
  let c := (A - 1) * (t/3)
  have hk := disk_compact b
  have hil : IntegrableOn (fun y => A * J (reach t b) t y) (disk b) :=
    ((J_cont (reach t b) ht).continuousOn.integrableOn_compact hk).const_mul A
  have hir : IntegrableOn (fun _ : F => c) (disk b) := integrableOn_const hk.measure_lt_top.ne
  have ht' : t ≤ reach t b := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have he : (∫ y in disk b, J (reach t b) t y) = SteinerSpread.capVol (reach t b) t :=
    saturated ht ht' (by rw [reach_radius t hb])
  have heq : diskG H t b = ∫ y in disk b, A * J (reach t b) t y + c :=
    setIntegral_congr_fun hk.measurableSet fun _ hy => rescale_on_disk ht h hy
  rw [heq,integral_add hil hir,integral_const_mul,he,setIntegral_const,smul_eq_mul,disk_area hb]

end SteinerRadial

