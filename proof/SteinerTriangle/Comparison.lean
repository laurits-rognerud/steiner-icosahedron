module

public import SteinerTriangle.Facet

public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

open SteinerSection

theorem homothet_filled (z : F) (q : ℝ) (A B C : F) :
    homothet z q (filled A B C) = filled (z + q • A) (z + q • B) (z + q • C) := by
  have equiv (a b c : ℝ) (hs : a+b+c = 1) :
      a • (z + q • A) + b • (z + q • B) + c • (z + q • C) =
        z + q • (a • A + b • B + c • C) := by
    ext k
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    linear_combination z k * hs
  ext x
  rw [filled_mem]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨a,b,c,ha,hb,hc,hs,rfl⟩ := filled_mem.mp hp
    exact ⟨a,b,c,ha,hb,hc,hs,equiv a b c hs⟩
  · rintro ⟨a,b,c,ha,hb,hc,hs,rfl⟩
    exact ⟨_,filled_mem.mpr ⟨a,b,c,ha,hb,hc,hs,rfl⟩,(equiv a b c hs).symm⟩

/-- The comparison required by the radial reduction, for every original
system, every triangular facet and every translated nonnegative scaling. -/
theorem triangle_comparison {ι : Type*} [Fintype ι] {n : ι → E} {b : ι → ℝ}
    (h : Original n b) : TriangleComparison n b := by
  intro i hi z q u _ hu he
  obtain ⟨A,B,C,hf⟩ := face_filled h hi
  rw [hf,homothet_filled] at he ⊢
  exact triangle_max hu he

/-- The radial integral is maximized by the centered equilateral triangle. -/
theorem triangle_flux {A B C : F} {b H t : ℝ} (hb : 0 ≤ b)
    (he : volume.real (filled A B C) = volume.real (triangle b))
    (hH : 0 ≤ H) (ht : 0 < t) :
    flux H t (filled A B C) ≤ flux H t (triangle b) :=
  (triangle_max hb he).flux_le hH ht (filled_compact A B C) (triangle_compact hb)

/-- In the active range, equality forces inclusion of the closed incircle disk. -/
theorem triangle_contains {A B C : F} {b H t : ℝ} (hb : 0 < b)
    (he : volume.real (filled A B C) = volume.real (triangle b))
    (hH : 0 ≤ H) (ht : 0 < t) (hy : b < Y H t)
    (hf : flux H t (filled A B C) = flux H t (triangle b)) :
    disk b ⊆ filled A B C :=
  (triangle_max hb.le he).contains hH ht (filled_compact A B C) (triangle_compact hb.le)
    hf hb hy (triangle_disk hb.le)

end SteinerTriangle

