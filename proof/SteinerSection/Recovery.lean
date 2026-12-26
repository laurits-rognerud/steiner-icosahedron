module

public import SteinerSection.Identities

public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerSection

/-- If a compact set of positive area is already extremal among compact
subsets of a larger region, the larger region cannot contain a new open disk. -/
private theorem no_new_disk {P T : Set F} (hc : IsCompact P) (hp : P.Nonempty)
    (hsub : P ⊆ T) (hmax : ∀ K : Set F, IsCompact K → K.Nonempty → K ⊆ T →
      volume.real K ≤ volume.real P) {x : F} (hx : x ∉ P) (ht : T ∈ 𝓝 x) : False := by
  have hout : Pᶜ ∈ 𝓝 x := hc.isClosed.isOpen_compl.mem_nhds hx
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem ht hout)
  let B := Metric.closedBall x r
  have hb : IsCompact B := isCompact_closedBall x r
  have hdis : Disjoint P B := Set.disjoint_left.mpr (fun _ hz hz' => (hball hz').2 hz)
  have hpos : 0 < volume.real B := by
    have hm : 0 < volume (Metric.ball x r) :=
      Metric.isOpen_ball.measure_pos volume ⟨x,Metric.mem_ball_self hr⟩
    exact ENNReal.toReal_pos (hm.trans_le (measure_mono Metric.ball_subset_closedBall)).ne'
      hb.measure_lt_top.ne
  have hh := hmax (P ∪ B) (hc.union hb) (hp.mono subset_union_left)
    (union_subset hsub (fun _ hz => (hball hz).1))
  rw [measureReal_union hdis hb.measurableSet hc.measure_lt_top.ne hb.measure_lt_top.ne] at hh
  exact (lt_add_of_pos_right _ hpos).not_ge hh

/-- A point outside a compact set but in the interior of a larger
compact set witnesses a strict area increase. -/
theorem area_lt_of_gap {P T : Set F} (hc : IsCompact P) (hp : P.Nonempty)
    (htc : IsCompact T) (hsub : P ⊆ T) {x : F} (hx : x ∉ P) (ht : T ∈ 𝓝 x) :
    volume.real P < volume.real T := by
  by_contra! hle
  exact no_new_disk hc hp hsub (fun _ _ _ hk =>
    (measureReal_mono hk htc.measure_lt_top.ne).trans hle) hx ht

variable {ι : Type*} [Fintype ι] {n : ι → E} {b d v : ι → ℝ} {i : ι}

/-- The old side inequalities alone recover the original facet.
Proof by area comparison, so there is no extra polygon combinatorics hypothesis. -/
theorem original_envelope (h : Original n b) (i : ι) :
    envelope n b b i = face n b i := by
  have hsub := face_subset b b (h.unit i)
  have hmax (K : Set F) (hc : IsCompact K) (hne : K.Nonempty) (hk : K ⊆ envelope n b b i) :
      volume.real K ≤ volume.real (face n b i) := by
    have ha := h.area_pos i
    have hh := (compact_comparison h hc hne hk).2
    rw [mixed_self h, pow_two, mul_div_cancel_right₀ _ ha.ne'] at hh
    exact hh
  apply Subset.antisymm _ hsub
  intro x hx
  by_contra hnot
  obtain ⟨o,ho⟩ := cut_strict h.exposed (h.unit i)
  let p (t : ℝ) := (1-t) • x + t • o
  have hp : ∀ᶠ t in 𝓝 (0 : ℝ), p t ∉ face n b i := by
    have hco : Continuous p := by unfold p; fun_prop
    exact hco.continuousAt.eventually
      ((h.face_cp i).isClosed.isOpen_compl.mem_nhds (by simpa [p] using hnot))
  obtain ⟨t,ht,ht',hout⟩ :=
    ((show ∀ᶠ t in 𝓝 (0:ℝ), t < 1 from gt_mem_nhds zero_lt_one).and hp).exists_gt
  apply no_new_disk (h.face_cp i) (h.face_ne i) hsub hmax hout
  let U := {y : F | ∀ j : Sides n b i, inner ℝ (conormal n i j.val) y < offset n b i j.val}
  have hu : IsOpen U := by
    unfold U
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const
  have hm : p t ∈ U := by
    intro j
    unfold p
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left (hx j) (sub_nonneg.mpr ht'.le)
    have h2 := mul_lt_mul_of_pos_left (ho j.val) ht
    linarith only [h1,h2]
  exact mem_of_superset (hu.mem_nhds hm) (fun _ hy j => (hy j).le)

/-- A nonzero recession direction would contradict the maximum of
its own linear functional on the compact original polygon. -/
theorem no_recession (h : Original n b) {r : F}
    (hr : ∀ j : Sides n b i, inner ℝ (conormal n i j.val) r ≤ 0) : r = 0 := by
  obtain ⟨x,hx,hmax⟩ := (h.face_cp i).exists_isMaxOn (h.face_ne i)
    (show ContinuousOn (fun y => inner ℝ r y) (face n b i) by fun_prop)
  have hy : x + r ∈ face n b i := by
    rw [← original_envelope h i] at hx ⊢
    intro j
    rw [inner_add_right]
    exact (add_le_of_nonpos_right (hr j)).trans (hx j)
  have hle : inner ℝ r (x+r) ≤ inner ℝ r x := hmax hy
  rw [inner_add_right, real_inner_self_eq_norm_sq] at hle
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg r])

end SteinerSection
