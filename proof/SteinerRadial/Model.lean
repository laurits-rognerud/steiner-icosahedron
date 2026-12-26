module

public import SteinerRadial.Rigidity
public import SteinerRadial.FullCap

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

/-- Equilateral triangle with vertices (-2b,0), (b,√3 b), (b,-√3 b). -/
def triangle (b : ℝ) : Set F := {z | z 0 ≤ b ∧ Real.sqrt 3 * |z 1| ≤ z 0 + 2*b}

def triangleG (H t b : ℝ) : ℝ := flux H t (triangle b)

variable {b H t : ℝ}

theorem planar_sq (z : F) : ‖z‖^2 = (z 0)^2 + (z 1)^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs]

theorem triangle_disk (hb : 0 ≤ b) : disk b ⊆ triangle b := by
  intro z hz
  have he := pow_le_pow_left₀ (norm_nonneg z) (disk_mem.mp hz) 2
  rw [planar_sq] at he
  have hx := le_of_sq_le_sq (by linarith only [he,sq_nonneg (z 1)] : (z 0)^2 ≤ b^2) hb
  have hm := le_of_sq_le_sq (by linarith only [he,sq_nonneg (z 1)] : (-z 0)^2 ≤ b^2) hb
  refine ⟨hx,le_of_sq_le_sq ?_ (by linarith only [hm,hb])⟩
  rw [mul_pow,Real.sq_sqrt (by norm_num),sq_abs]
  linarith only [he,sq_nonneg (2*z 0 + b)]

theorem triangle_outer (hb : 0 ≤ b) : triangle b ⊆ disk (2*b) := by
  rintro z ⟨hx,hy⟩
  have hn : 0 ≤ Real.sqrt 3 * |z 1| := by positivity
  have he := pow_le_pow_left₀ hn hy 2
  rw [mul_pow,Real.sq_sqrt (by norm_num),sq_abs] at he
  apply disk_mem.mpr
  apply le_of_sq_le_sq _ (by positivity)
  rw [planar_sq]
  linarith only [he,mul_nonneg (sub_nonneg.mpr hx) (hn.trans hy)]

theorem triangle_compact (hb : 0 ≤ b) : IsCompact (triangle b) := by
  apply (disk_compact _).of_isClosed_subset _ (triangle_outer hb)
  change IsClosed ({z : F | z 0 ≤ b} ∩ {z : F | Real.sqrt 3 * |z 1| ≤ z 0 + 2*b})
  exact (isClosed_le (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) (by fun_prop))

theorem triangle_mono (H : ℝ) (ht : 0 < t) {u : ℝ} (hb : 0 ≤ b) (hu : b ≤ u) :
    triangleG H t b ≤ triangleG H t u := by
  apply flux_mono H ht (triangle_compact (hb.trans hu))
  rintro z ⟨hx,hy⟩
  exact ⟨hx.trans hu,hy.trans (by linarith)⟩

theorem triangle_full (ht : 0 < t) (hH : t ≤ H) (h : Y H t ≤ b) :
    triangleG H t b = SteinerSpread.capVol H t :=
  saturated ht hH ((Metric.closedBall_subset_closedBall h).trans
    (triangle_disk ((Real.sqrt_nonneg _).trans h)))

theorem triangle_clip (hH : 0 ≤ H) (ht : 0 < t) (b : ℝ) :
    triangleG H t (min (Y H t) b) = triangleG H t b := by
  rcases le_total (Y H t) b with h|h
  · have hy : 0 ≤ Y H t := Real.sqrt_nonneg _
    rw [min_eq_left h,triangleG,triangleG,flux_full hH ht (triangle_disk hy),
      flux_full hH ht ((Metric.closedBall_subset_closedBall h).trans (triangle_disk (hy.trans h)))]
  · rw [min_eq_right h]

end SteinerRadial

