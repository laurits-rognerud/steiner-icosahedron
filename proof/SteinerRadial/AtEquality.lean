module

public import SteinerRadial.Reduction

public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

open Steiner SteinerSpread SteinerSection

variable {ι : Type*} [Fintype ι] {n : ι → E} {b d : ι → ℝ} {i : ι}

theorem regular_Y : Y R 1 = 2*r := by
  have hr : 0 < r := by linarith only [r_bounds.1]
  rw [Y,R,Real.sq_sqrt (by positivity),show 1+4*r^2-(1:ℝ)^2 = (2*r)^2 by ring,
    Real.sqrt_sq (by positivity)]

omit [Fintype ι] in
theorem disk_offset {u : ℝ} (hu : 0 ≤ u) (hn : ‖n i‖ = 1)
    (hs : disk u ⊆ face n d i) (j : Cuts n i) : u ≤ offset n d i j := by
  have hy : u • conormal n i j ∈ disk u := by
    rw [disk_mem,norm_smul,Real.norm_eq_abs,abs_of_nonneg hu,unit_conormal,mul_one]
  have hh := (cut_le hn j _).mpr (hs hy j.val)
  simpa [inner_smul_right,real_inner_self_eq_norm_sq,unit_conormal] using hh

/-- Given the scalar equality outputs on page 7, the disk is contained in
the actual section. All nonparallel cuts, including the nonadjacent
ones, have offset at least the inradius. -/
theorem regular_sections (h : Candidate n b (slack (Fintype.card ι)))
    (f : ι → ℝ) (ht : ∀ i, d i = 1 - 14/5 * (area n b i - 1/20) - f i)
    (hf : ∀ i, f i ∈ Icc (0:ℝ) (3/50)) (hc : TriangleComparison n b)
    (hk : diskCount n b ≤ 20 - Fintype.card ι)
    (hface : ∀ i, score n b d f i ≤ budget n b i)
    (hzero : ∀ i, Nat.card (Sides n b i) = 3 → score n b d f i = 0 →
      d i = 1 ∧ modelRadius n b d i = r) :
    Fintype.card ι = 20 ∧ body n d ⊆ Metric.closedBall 0 R ∧
    ∀ i, Nat.card (Sides n b i) = 3 ∧ d i = 1 ∧ supports n d i = 1 ∧
      disk r ⊆ face n d i ∧ disk r ⊆ outerFace n b d i ∧
      ∀ j : Cuts n i, r ≤ offset n d i j := by
  obtain ⟨h20,hsub,hall⟩ := close_with_radial h f ht hf hc hk hface
  refine ⟨h20,hsub,fun i => ?_⟩
  obtain ⟨hi,he,_,hl⟩ := hall i
  obtain ⟨hdi,hr⟩ := hzero i hi he
  have hrp : 0 < r := by linarith only [r_bounds.1]
  have hu : modelRadius n b d i < Y R (d i) := by rw [hr,hdi,regular_Y]; linarith
  obtain ⟨hs,ha,ho⟩ := hl (hr.symm ▸ hrp) hu
  rw [hr] at hs ho
  exact ⟨hi,hdi,ha.trans hdi,hs,ho,disk_offset hrp.le (h.shape.unit i) hs⟩

open SteinerVolume.PyramidTest in
/-- The sixth plane in the regression is unused. This holds for every
sphere, including spheres large enough to pass beyond that plane. -/
theorem inactive_example (H' : ℝ) :
    supports N D 5 = 56/15 ∧ face N D 5 = ∅ ∧ contribution N D H' 5 = 0 := by
  have hc := compact_other heights compact D
  have hn : (body N D).Nonempty := (origin_inside distances).nonempty
  have hs : supports N D 5 ≠ D 5 := by rw [true_support]; norm_num [D]
  exact ⟨true_support,requested_empty (units 5) hc hn hs,inactive_zero (units 5) hc hn hs H'⟩

end SteinerRadial

