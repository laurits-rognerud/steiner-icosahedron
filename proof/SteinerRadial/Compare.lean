module

public import SteinerRadial.Actual

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

open Steiner SteinerSpread SteinerSection

variable {ι : Type*} [Fintype ι] {n : ι → E} {b d : ι → ℝ} {i : ι}

theorem R_pos : 0 < R := by unfold R; positivity

/-- The planar statement still needed for the triangular case. Every
translated nonnegative dilation of a triangular original face is compared
with the centered equilateral triangle of the same area on all centered disks. -/
def TriangleComparison (n : ι → E) (b : ι → ℝ) : Prop :=
  ∀ i, Nat.card (Sides n b i) = 3 → ∀ (z : F) (q u : ℝ), 0 ≤ q → 0 ≤ u →
    volume.real (homothet z q (face n b i)) = volume.real (triangle u) →
    Dominated (homothet z q (face n b i)) (triangle u)

theorem outer_dominated (h : Candidate n b (slack (Fintype.card ι)))
    (hd : ∀ j, 0 < d j) (hc : TriangleComparison n b) (hi : Nat.card (Sides n b i) = 3) :
    Dominated (outerFace n b d i) (triangle (raw n b d i triangleZ)) := by
  have hk := compact_other h.heights h.shape.compact d
  have he : (body n d).Nonempty := (origin_inside hd).nonempty
  obtain ⟨_,⟨z,hz⟩,ha⟩ := triangle_support h.shape hi hk he
  have hm := (support_section h.shape hk he i).1
  have hu := raw_nonneg h hd i triangleZ_pos
  have har := h.shape.area_pos i
  rw [outerFace,hz]
  apply hc i hi _ _ _ (div_nonneg hm har.le) hu
  rw [← hz,ha,triangle_area hu]
  exact (raw_area har (by positivity : 0 < 3 * Real.sqrt 3)
    (show triangleZ^2 = 3*Real.sqrt 3/20 from Real.sq_sqrt (by positivity))).symm

/-- Disk half of (8) for any individual face, even if it is inactive. -/
theorem disk_face (h : Candidate n b (slack (Fintype.card ι)))
    (hd : ∀ j, 0 < d j) {Z : ι → ℝ} (hz : Z i = diskZ) :
    contribution n d R i ≤ diskG R (d i) (radius n b d Z i) := by
  have hk := compact_other h.heights h.shape.compact d
  have he : (body n d).Nonempty := (origin_inside hd).nonempty
  by_cases hs : supports n d i = d i
  · rw [contribution,requested_eq hs,active_radius (hd i) hs,hz,disk_clip R_pos.le (hd i)]
    have hc := section_compact (h.shape.unit i) hk he
    apply disk_max R_pos.le (hd i) (raw_nonneg h hd i diskZ_pos) hc.measurableSet
      hc.measure_lt_top.ne
    rw [raw_area (h.shape.area_pos i) Real.pi_pos
      (show diskZ^2 = Real.pi/20 from Real.sq_sqrt (by positivity))]
    exact (support_section h.shape hk he i).2
  · rw [inactive_zero (h.shape.unit i) hk he hs]
    exact flux_nonneg R (hd i) _

theorem triangle_face (h : Candidate n b (slack (Fintype.card ι)))
    (hd : ∀ j, 0 < d j) {Z : ι → ℝ} (hz : Z i = triangleZ)
    (hc : TriangleComparison n b) (hi : Nat.card (Sides n b i) = 3) :
    contribution n d R i ≤ triangleG R (d i) (radius n b d Z i) := by
  have hk := compact_other h.heights h.shape.compact d
  have he : (body n d).Nonempty := (origin_inside hd).nonempty
  by_cases hs : supports n d i = d i
  · rw [contribution,requested_eq hs,active_radius (hd i) hs,hz,triangle_clip R_pos.le (hd i)]
    have ho := envelope_compact h.shape (supports n d) i
    have hle := flux_mono R (hd i) ho (section_subset b (h.shape.unit i) hk he)
    exact hle.trans ((outer_dominated h hd hc hi).flux_le R_pos.le (hd i) ho
      (triangle_compact (raw_nonneg h hd i triangleZ_pos)))
  · rw [inactive_zero (h.shape.unit i) hk he hs]
    exact flux_nonneg R (hd i) _

end SteinerRadial

