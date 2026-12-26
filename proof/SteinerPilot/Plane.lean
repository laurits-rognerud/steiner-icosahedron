module

public import SteinerPilot.Variation
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace SteinerPilot

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def coords (x : Plane) : Pt := (x 0,x 1)
def point (p : Pt) : Plane := WithLp.toLp 2 ![p.1,p.2]

@[simp] theorem coords_point (p : Pt) : coords (point p) = p := rfl

@[simp] theorem point_coords (x : Plane) : point (coords x) = x := by
  ext i; fin_cases i <;> rfl

theorem proj_inner (a x : Plane) : proj (coords a) (coords x) = inner ℝ a x := by
  simp [proj, coords, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, mul_comm]

theorem coords_preserving : MeasurePreserving coords :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

theorem coords_cont : Continuous coords := by
  unfold coords
  exact (PiLp.continuous_apply _ _ _).prodMk (PiLp.continuous_apply _ _ _)

theorem unit_coords {a : Plane} (ha : ‖a‖ = 1) : unitN (coords a) := by
  have h := proj_inner a a
  rw [real_inner_self_eq_norm_sq, ha, one_pow] at h
  simpa only [unitN,proj,pow_two] using h

/-- The coordinates used for length really are arclength on the support line. -/
theorem arclength {a : Pt} (ha : unitN a) (s : ℝ) :
    Isometry (fun z : ℝ => point (chart a (s,z))) := by
  rw [isometry_iff_dist_eq]
  intro z w
  rw [dist_eq_norm, dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [point,chart,Real.norm_eq_abs]
  unfold unitN at ha
  linear_combination (z-w)^2 * ha

theorem chart_inverse {a : Pt} (ha : unitN a) (p : Pt) :
    chart a (proj a p, transv a p) = p := by
  unfold chart proj transv
  unfold unitN at ha
  ext <;> dsimp
  · linear_combination p.1 * ha
  · linear_combination p.2 * ha

theorem line_range {a : Plane} (ha : ‖a‖ = 1) (s : ℝ) :
    range (fun z : ℝ => point (chart (coords a) (s,z))) = {x | inner ℝ a x = s} := by
  ext x
  simp only [mem_range, mem_ofPred_eq, ← proj_inner]
  constructor
  · rintro ⟨z,rfl⟩
    rw [coords_point, proj_chart (unit_coords ha)]
  · intro hx
    exact ⟨transv (coords a) (coords x), by
      rw [← hx, chart_inverse (unit_coords ha), point_coords]⟩

variable {ι : Type*}
def region (a : ι → Plane) (b : ι → ℝ) : Set Plane :=
  {x | ∀ i, inner ℝ (a i) x ≤ b i}

theorem region_eq (a : ι → Plane) (b : ι → ℝ) :
    region a b = coords ⁻¹' polygon (fun i => coords (a i)) b := by
  ext x; simp only [region,polygon,mem_ofPred_eq,mem_preimage,proj_inner]

theorem region_area (a : ι → Plane) (b : ι → ℝ) :
    volume.real (region a b) = volume.real (polygon (fun i => coords (a i)) b) := by
  rw [region_eq]
  apply coords_preserving.measureReal_preimage
  have h : IsClosed (polygon (fun i => coords (a i)) b) := by
    unfold polygon
    rw [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (by unfold proj; fun_prop) continuous_const
  exact h.measurableSet.nullMeasurableSet

def side (a : ι → Plane) (b : ι → ℝ) (i : ι) : Set ℝ :=
  {z | point (chart (coords (a i)) (b i,z)) ∈ region a b}

theorem side_eq (a : ι → Plane) (b : ι → ℝ) (i : ι) :
    side a b i = edgeSet (fun j => coords (a j)) b i := by
  ext z
  simp only [side,region_eq,mem_ofPred_eq,mem_preimage,coords_point,edgeSet]

theorem area_deriv [Fintype ι] {a : ι → Plane} {b : ι → ℝ} (v : ι → ℝ)
    (ha : ∀ i, ‖a i‖ = 1) (hc : IsCompact (region a b))
    (hi : ∃ o, ∀ j, inner ℝ (a j) o < b j)
    (hs : ∀ i j, j ≠ i →
        {x | inner ℝ (a i) x = b i ∧ inner ℝ (a j) x = b j}.Subsingleton) :
    HasDerivAt (fun t => volume.real (region a (fun i => b i + t*v i)))
      (∑ i, v i * volume.real (side a b i)) 0 := by
  classical
  let n := fun i => coords (a i)
  have he : coords '' region a b = polygon n b := by
    rw [region_eq]
    ext p
    constructor
    · rintro ⟨x,h,rfl⟩; exact h
    · intro h
      exact ⟨point p, by simpa only [mem_preimage,coords_point] using h, coords_point p⟩
  have hcomp := hc.image coords_cont
  rw [he] at hcomp
  obtain ⟨o,ho⟩ := hi
  have hg : Separate n b := by
    intro i j hj p hp q hq
    have ht (r : Pt) : inner ℝ (a i) (point r) = proj (n i) r ∧
        inner ℝ (a j) (point r) = proj (n j) r := by
      simp only [← proj_inner, coords_point, n,and_self]
    have hxy := hs i j hj
      (show point p ∈ _ from ⟨(ht p).1.trans hp.1, (ht p).2.trans hp.2⟩)
      (show point q ∈ _ from ⟨(ht q).1.trans hq.1, (ht q).2.trans hq.2⟩)
    simpa only [coords_point] using congrArg coords hxy
  have h := polygon_deriv (n := n) (b := b) v (fun i => unit_coords (ha i)) hcomp
    ⟨coords o, by intro j; rw [show n j = coords (a j) from rfl, proj_inner]; exact ho j⟩ hg
  simp only [region_area, side_eq]
  exact h

end SteinerPilot
