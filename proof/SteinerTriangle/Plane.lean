module

public import SteinerTriangle.Identify

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

/-- Closed filled triangle in the same Euclidean plane as the facet charts.
Coinciding or collinear vertices are allowed. -/
def filled (A B C : F) : Set F :=
  (fun p : Triple => p.1 • A + p.2.1 • B + p.2.2 • C) '' weights

theorem filled_mem {A B C z : F} :
    z ∈ filled A B C ↔ ∃ x y w : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ w ∧ x+y+w = 1 ∧
      x • A + y • B + w • C = z := by
  constructor
  · rintro ⟨⟨x,y,w⟩,⟨hx,hy,hw,h⟩,he⟩
    exact ⟨x,y,w,hx,hy,hw,h,he⟩
  · rintro ⟨x,y,w,hx,hy,hw,h,he⟩
    exact ⟨(x,y,w),⟨hx,hy,hw,h⟩,he⟩

theorem filled_compact (A B C : F) : IsCompact (filled A B C) :=
  weights_compact.image (by fun_prop)

theorem coords_inj : Function.Injective coords :=
  (show Function.LeftInverse point coords from point_coords).injective

theorem coords_sum (A B C : F) (x y z : ℝ) :
    coords (x • A + y • B + z • C) = x • coords A + y • coords B + z • coords C := by
  ext <;> simp [coords]

theorem plane_shape (A B C : F) :
    point ⁻¹' filled A B C = shape (coords A) (coords B) (coords C) := by
  ext p
  rw [mem_preimage,filled_mem,shape_mem]
  constructor <;> rintro ⟨x,y,z,hx,hy,hz,h,he⟩ <;> refine ⟨x,y,z,hx,hy,hz,h,?_⟩
  · rw [← coords_sum,he,coords_point]
  · apply coords_inj
    rw [coords_sum,he,coords_point]

theorem plane_disk {r : ℝ} (hr : 0 ≤ r) : point ⁻¹' disk r = ball2 r := by
  ext p
  rw [mem_preimage,disk_mem,← sq_le_sq₀ (norm_nonneg _) hr,planar_sq]
  rfl

theorem plane_area (A B C : F) :
    volume.real (shape (coords A) (coords B) (coords C)) = volume.real (filled A B C) := by
  rw [← plane_shape,point_preserving.measureReal_preimage
    (filled_compact A B C).measurableSet.nullMeasurableSet]

/-- Every centered disk cuts at least as much area out of the equilateral
model as out of any triangle with the same area. -/
theorem triangle_max {A B C : F} {b : ℝ} (hb : 0 ≤ b)
    (he : volume.real (filled A B C) = volume.real (triangle b)) :
    Dominated (filled A B C) (triangle b) := by
  intro r hr
  have hk := filled_compact A B C
  have ht := triangle_compact hb
  rcases (show 0 ≤ volume.real (filled A B C) from measureReal_nonneg).eq_or_lt with hz|hp
  · exact ((measureReal_mono inter_subset_left hk.measure_lt_top.ne).trans_eq hz.symm).trans
      measureReal_nonneg
  have hv := plane_area A B C
  have ho := optimal (hp.trans_eq hv.symm) hb ((hv.trans he).trans (triangle_area hb)) r
  apply ENNReal.toReal_mono (ht.inter (disk_compact r)).measure_lt_top.ne
  rw [← point_preserving.measure_preimage
      (hk.inter (disk_compact r)).measurableSet.nullMeasurableSet,
    ← point_preserving.measure_preimage
      (ht.inter (disk_compact r)).measurableSet.nullMeasurableSet,
    preimage_inter,preimage_inter,plane_shape,plane_disk hr]
  exact ho

end SteinerTriangle

