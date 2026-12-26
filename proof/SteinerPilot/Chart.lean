module

public import SteinerPilot.Base

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace SteinerPilot

/-- Signed distance to the origin along the normal when n is a unit vector. -/
def proj (n p : Pt) : ℝ := n.1 * p.1 + n.2 * p.2
def transv (n p : Pt) : ℝ := n.1 * p.2 - n.2 * p.1
def unitN (n : Pt) : Prop := n.1^2 + n.2^2 = 1

/-- Physical coordinates of a pair (normal coordinate, signed arclength). -/
def chart (n p : Pt) : Pt :=
  (n.1 * p.1 - n.2 * p.2, n.2 * p.1 + n.1 * p.2)

theorem proj_chart {n : Pt} (hn : unitN n) (p : Pt) : proj n (chart n p) = p.1 := by
  unfold proj chart
  dsimp
  unfold unitN at hn
  linear_combination p.1 * hn

theorem transv_chart {n : Pt} (hn : unitN n) (p : Pt) : transv n (chart n p) = p.2 := by
  unfold transv chart
  dsimp
  unfold unitN at hn
  linear_combination p.2 * hn

theorem chart_volume {n : Pt} (hn : unitN n) (S : Set Pt) :
    volume (chart n ⁻¹' S) = volume S := by
  let L := Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![n.1, -n.2; n.2, n.1]
  have he : chart n = ⇑L := by
    funext p
    simp [L, Matrix.toLin_finTwoProd_apply, chart, sub_eq_add_neg]
  have hd : LinearMap.det L = 1 := by
    unfold L
    rw [LinearMap.det_toLin, Matrix.det_fin_two]
    simpa [unitN, pow_two] using hn
  let : (volume : Measure Pt).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [he, Measure.addHaar_preimage_linearMap volume (by rw [hd]; norm_num), hd]
  simp

variable {ι : Type*}
def polygon (n : ι → Pt) (b : ι → ℝ) : Set Pt :=
  {p | ∀ i, proj (n i) p ≤ b i}

def edgeSet (n : ι → Pt) (b : ι → ℝ) (i : ι) : Set ℝ :=
  {z | chart (n i) (b i,z) ∈ polygon n b}

def lengthAt (n : ι → Pt) (b : ι → ℝ) (i : ι) : ℝ :=
  volume.real (edgeSet n b i)

theorem vertex_zero {n : ι → Pt} {b : ι → ℝ} {i : ι}
    (hs : (edgeSet n b i).Subsingleton) : lengthAt n b i = 0 := by
  simp [lengthAt, measureReal_def, hs.measure_zero volume]

/-- No two supporting lines have more than a single point in common.
    Parallel distinct lines are allowed. -/
def Separate (n : ι → Pt) (b : ι → ℝ) : Prop :=
  ∀ i j, j ≠ i → {p | proj (n i) p = b i ∧ proj (n j) p = b j}.Subsingleton

variable [DecidableEq ι]
def mixed (b v : ι → ℝ) (U : Finset ι) (t : ℝ) (i : ι) : ℝ :=
  b i + t * (if i ∈ U then v i else 0)

@[simp] theorem mixed_zero (b v : ι → ℝ) (U : Finset ι) : mixed b v U 0 = b := by
  ext; simp [mixed]

def rest (n : ι → Pt) (b v : ι → ℝ) (i : ι) (U : Finset ι)
    (j : {j // j ≠ i}) (t s z : ℝ) : ℝ :=
  proj (n j) (chart (n i) (s,z)) - mixed b v U t j

theorem rest_cont (n : ι → Pt) (b v : ι → ℝ) (i : ι) (U : Finset ι) :
    ∀ j, Continuous fun p : ℝ × ℝ × ℝ => rest n b v i U j p.1 p.2.1 p.2.2 := by
  intro j
  unfold rest proj chart mixed
  dsimp
  fun_prop

theorem rest_null {n : ι → Pt} {b : ι → ℝ} (v : ι → ℝ) (i : ι) (U : Finset ι)
    (hn : unitN (n i)) (hs : Separate n b) :
    ∀ j, ∀ᵐ z : ℝ, rest n b v i U j 0 (b i) z ≠ 0 := by
  intro j
  apply ae_iff.mpr
  apply Set.Subsingleton.measure_zero
  intro z hz w hw
  simp only [Set.mem_ofPred_eq, not_ne_iff, rest, mixed_zero, sub_eq_zero] at hz hw
  have he := hs i j.val j.property
    (show chart (n i) (b i,z) ∈ _ from ⟨proj_chart hn _, hz⟩)
    (show chart (n i) (b i,w) ∈ _ from ⟨proj_chart hn _, hw⟩)
  have he' := congrArg (transv (n i)) he
  simpa only [transv_chart hn] using he'

end SteinerPilot
