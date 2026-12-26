module

public import SteinerVolume.Second
public import Isoperimetric.BrunnMinkowski
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
namespace SteinerVolume

open scoped Pointwise

/-- The real-valued form for compact sets, valid in particular for dimensions 2 and 3. -/
theorem brunn_compact {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin (d+1)))}
    (ha : A.Nonempty) (hA : IsCompact A) (hb : B.Nonempty) (hB : IsCompact B) :
    volume.real A ^ ((d:ℝ)+1)⁻¹ + volume.real B ^ ((d:ℝ)+1)⁻¹ ≤
    volume.real (A+B) ^ ((d:ℝ)+1)⁻¹ := by
  have h := brunn_minkowski_euclideanSpace ha hA.measurableSet hb hB.measurableSet
    (hA.add hB).measurableSet
  have he : 0 ≤ ((d:ℝ)+1)⁻¹ := by positivity
  have H := ENNReal.toReal_mono
    (ENNReal.rpow_ne_top_of_nonneg he (hA.add hB).measure_lt_top.ne) h
  rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg he hA.measure_lt_top.ne)
    (ENNReal.rpow_ne_top_of_nonneg he hB.measure_lt_top.ne)] at H
  simpa only [measureReal_def, ENNReal.toReal_rpow] using H


def rootVol (S : Set E) : ℝ := volume.real S ^ ((↑(3:ℕ) : ℝ)⁻¹)

theorem rootVol_cube (S : Set E) : rootVol S ^ 3 = volume.real S :=
  Real.rpow_inv_natCast_pow measureReal_nonneg (by norm_num)

theorem cube_mono {a b : ℝ} (h : a ≤ b) : a ^ 3 ≤ b ^ 3 :=
  (show Odd 3 from ⟨1,rfl⟩).strictMono_pow.monotone h

theorem dilation (S : Set E) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (t • S) = t ^ 3 * volume.real S := by
  rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume ht,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp [E,measureReal_def]

theorem rootVol_smul (S : Set E) {t : ℝ} (ht : 0 ≤ t) :
    rootVol (t • S) = t * rootVol S := by
  unfold rootVol
  rw [dilation S ht,Real.mul_rpow (by positivity) measureReal_nonneg,
    Real.pow_rpow_inv_natCast ht (by norm_num)]

theorem cubic_deriv (a b t : ℝ) :
    HasDerivAt (fun x => (a + x*b)^3) (3*(a + t*b)^2*b) t := by
  have h := (((hasDerivAt_id' t).mul_const b).const_add a).fun_pow 3
  norm_num at h
  exact h

theorem deriv_order_right {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (h0 : f 0 = g 0) (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ g t) : a ≤ b := by
  apply le_of_tendsto_of_tendsto hf.tendsto_slope_zero_right hg.tendsto_slope_zero_right
  filter_upwards [hle, self_mem_nhdsWithin] with t ht ht'
  have hp : 0 < t := ht'
  simp only [zero_add,h0,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht _) (inv_nonneg.mpr hp.le)

variable {ι : Type*} [Fintype ι] {n : ι → E} {b : ι → ℝ}

omit [Fintype ι] in
theorem InteriorPoint.nonempty (hi : InteriorPoint n b) : (body n b).Nonempty := by
  obtain ⟨p,hp⟩ := hi
  exact ⟨p,fun j => (hp j).le⟩

theorem volume_pos (hi : InteriorPoint n b) (hc : IsCompact (body n b)) :
    0 < volume.real (body n b) := by
  let U : Set E := {x | ∀ i, inner ℝ (n i) x < b i}
  have hopen : IsOpen U := by
    unfold U
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have hsub : U ⊆ body n b := fun _ hx j => (hx j).le
  have hp : 0 < volume (body n b) :=
    lt_of_lt_of_le (hopen.measure_pos volume hi) (measure_mono hsub)
  exact ENNReal.toReal_pos hp.ne' hc.measure_lt_top.ne

omit [Fintype ι] in
theorem sum_subset (v : ι → ℝ) {Q : Set E} (hv : Q ⊆ body n v)
    {t : ℝ} (ht : 0 ≤ t) : body n b + t • Q ⊆ body n (shift b v t) := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp hz
  obtain ⟨p,hp,rfl⟩ := Set.mem_smul_set.mp hy
  intro i
  rw [inner_add_right,inner_smul_right]
  exact add_le_add (hx i) (mul_le_mul_of_nonneg_left (hv hp i) ht)

/-- Valid for any compact comparison set Q and any upper bounds on its supports. -/
theorem minkowski_deriv (v : ι → ℝ) (hn : ∀ i, ‖n i‖ = 1)
    (hc : IsCompact (body n b)) (hi : InteriorPoint n b) (hs : Exposed n b)
    {Q : Set E} (hQ : IsCompact Q) (hne : Q.Nonempty) (hv : Q ⊆ body n v) :
    3 * rootVol (body n b) ^ 2 * rootVol Q ≤ weighted n b v := by
  have hd := cubic_deriv (rootVol (body n b)) (rootVol Q) 0
  rw [zero_mul, add_zero] at hd
  refine deriv_order_right hd (first_variation v hn hc hi hs) ?_ ?_
  · simp [W,rootVol_cube]
  filter_upwards [(regular_near hi hc v).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hp
  have htp : 0 ≤ t := (show (0:ℝ) < t from hp).le
  have hb : rootVol (body n b) + rootVol (t • Q) ≤ rootVol (body n b + t • Q) := by
    have hh := brunn_compact (d := 2) hi.nonempty hc (hne.smul_set (a := t)) (hQ.smul t)
    unfold rootVol
    norm_num at hh ⊢
    exact hh
  rw [rootVol_smul Q htp] at hb
  have h := cube_mono hb
  rw [rootVol_cube] at h
  exact h.trans (measureReal_mono (sum_subset v hv htp) ht.1.measure_lt_top.ne)

theorem volume_comparison (v : ι → ℝ) (hn : ∀ i, ‖n i‖ = 1)
    (hc : IsCompact (body n b)) (hi : InteriorPoint n b) (hs : Exposed n b)
    {Q : Set E} (hQ : IsCompact Q) (hne : Q.Nonempty) (hv : Q ⊆ body n v) :
    volume.real Q ≤ weighted n b v ^ 3 / (27 * volume.real (body n b) ^ 2) := by
  have hp := volume_pos hi hc
  apply (le_div_iff₀ (by positivity)).mpr
  have hh := cube_mono (minkowski_deriv v hn hc hi hs hQ hne hv)
  calc
    _ = rootVol Q ^ 3 * (27 * (rootVol (body n b) ^ 3)^2) := by rw [rootVol_cube,rootVol_cube]
    _ = (3 * rootVol (body n b) ^ 2 * rootVol Q)^3 := by ring
    _ ≤ _ := hh

end SteinerVolume
