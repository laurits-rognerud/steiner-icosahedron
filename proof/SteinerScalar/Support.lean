module

public import SteinerScalar.FixedPoint

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

variable {ι : Type*} [Fintype ι] {n : ι → E} {b d e : ι → ℝ}

/-- Comparison by dilation works even when a requested plane is inactive. -/
theorem support_dilation (h : Candidate n b (slack (Fintype.card ι)))
    (hd : ∀ j, 0 < d j) (he : ∀ j, 0 < e j) {a : ℝ} (ha : 0 < a)
    (hle : ∀ j, d j ≤ a * e j) (i : ι) : supports n d i ≤ a * supports n e i := by
  have cd := compact_other h.heights h.shape.compact d
  have ce := compact_other h.heights h.shape.compact e
  obtain ⟨x,hx,eq⟩ := (supports_max cd (origin_inside hd).nonempty i).1
  have hmem : a⁻¹ • x ∈ body n e := by
    intro j
    rw [inner_smul_right,inv_mul_le_iff₀ ha]
    exact (hx j).trans (hle j)
  have hu : inner ℝ (n i) (a⁻¹ • x) ≤ supports n e i :=
    (supports_max ce (origin_inside he).nonempty i).2 ⟨_,hmem,rfl⟩
  change inner ℝ (n i) x = _ at eq
  rw [inner_smul_right,eq,inv_mul_le_iff₀ ha] at hu
  exact hu

def band (ι : Type*) : Set (ι → ℝ) := {d | ∀ i, 311/450 < d i ∧ d i < 114/100}

omit [Fintype ι] in
theorem band_pos (hd : d ∈ band ι) (i : ι) : 0 < d i :=
  (show (0:ℝ) < 311/450 by norm_num).trans (hd i).1

theorem support_increment (h : Candidate n b (slack (Fintype.card ι)))
    (hd : d ∈ band ι) (he : e ∈ band ι) (i : ι) :
    supports n d i - supports n e i ≤ 513/311 * dist d e := by
  have hp : 0 ≤ dist d e := dist_nonneg
  have hl (j : ι) : d j ≤ (1 + (450/311) * dist d e) * e j := by
    have h1 := dist_le_pi_dist d e j
    rw [Real.dist_eq] at h1
    have h2 := mul_le_mul_of_nonneg_left (he j).1.le hp
    linarith only [h2, (le_abs_self _).trans h1]
  have hc := compact_other h.heights h.shape.compact e
  have hs := (supports_le hc (origin_inside (band_pos he)).nonempty i).trans (he i).2.le
  have hu := support_dilation h (band_pos hd) (band_pos he) (by positivity) hl i
  linarith only [hu,mul_le_mul_of_nonneg_left hs hp]

/-- Supremum norm estimate on the entire open band. -/
theorem supports_lipschitz (h : Candidate n b (slack (Fintype.card ι)))
    (hd : d ∈ band ι) (he : e ∈ band ι) :
    dist (supports n d) (supports n e) ≤ 513/311 * dist d e := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq,abs_le]
  have hl := support_increment h he hd i
  rw [dist_comm e] at hl
  exact ⟨by linarith only [hl],support_increment h hd he i⟩

theorem supports_continuous (h : Candidate n b (slack (Fintype.card ι))) :
    ContinuousOn (supports n) (band ι) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε he
  refine ⟨ε/2,by positivity,fun y hy hd => ?_⟩
  linarith only [supports_lipschitz h hy hx,hd,he]

end SteinerScalar

