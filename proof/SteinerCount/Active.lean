module

public import SteinerCount.Polar

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

variable {X : Finset E} {o v w y : E}

def contacts (X : Finset E) (o v : E) := X.filter fun x => inner ℝ v (x-o) = 1

/-- The active constraints leave no nonzero direction of perturbation. -/
def FixedByContacts (X : Finset E) (o v : E) : Prop :=
  ∀ w : E, (∀ x ∈ contacts X o v, inner ℝ w (x-o) = 0) → w = 0

theorem local_move (hv : v ∈ polar X o)
    (hw : ∀ x ∈ contacts X o v, inner ℝ w (x-o) = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), v + t • w ∈ polar X o := by
  apply (eventually_all_finite X.finite_toSet).mpr
  intro x hx
  by_cases he : inner ℝ v (x-o) = 1
  · exact Eventually.of_forall fun t => by
      rw [inner_add_left,real_inner_smul_left,hw x (Finset.mem_filter.mpr ⟨hx,he⟩),he,
        mul_zero,add_zero]
  · have h : Continuous (fun t : ℝ => inner ℝ (v + t • w) (x-o)) := by fun_prop
    have ht : ∀ᶠ t in 𝓝 (0:ℝ), inner ℝ (v + t • w) (x-o) < 1 :=
      h.continuousAt.eventually (gt_mem_nhds (by simpa using (hv x hx).lt_of_ne he))
    exact ht.mono fun _ hh => hh.le

theorem max_fixed (hv : v ∈ polar X o)
    (hm : ∀ p ∈ polar X o, inner ℝ p y ≤ inner ℝ v y)
    (hn : ∀ p ∈ polar X o, inner ℝ p y = inner ℝ v y → ‖p‖^2 ≤ ‖v‖^2) :
    FixedByContacts X o v := by
  intro w hw
  have hw' : ∀ x ∈ contacts X o v, inner ℝ (-w) (x-o) = 0 :=
    fun x hx => by rw [inner_neg_left,hw x hx,neg_zero]
  obtain ⟨t,ht,hp,hmn⟩ := ((local_move hv hw).and (local_move hv hw')).exists_gt
  rw [smul_neg,← sub_eq_add_neg] at hmn
  have h1 := hm _ hp
  have h2 := hm _ hmn
  rw [inner_add_left] at h1
  rw [inner_sub_left] at h2
  have ha := hn _ hp (by rw [inner_add_left]; linarith only [h1,h2])
  have hb := hn _ hmn (by rw [inner_sub_left]; linarith only [h1,h2])
  rw [norm_add_sq_real] at ha
  rw [norm_sub_sq_real] at hb
  by_contra hne
  have hpos := pow_pos (norm_pos_iff.mpr (smul_ne_zero ht.ne' hne)) 2
  linarith only [ha,hb,hpos]

abbrev Normal (X : Finset E) (o : E) :=
  {v : E // v ∈ polar X o ∧ FixedByContacts X o v}

/-- Among polar maximizers select one of maximal squared norm. An
opposite pair of feasible perturbations would increase that norm. -/
theorem fixed_separates (ho : o ∈ interior (hull X)) (hy : y ∉ hull X) :
    ∃ a : Normal X o, 1 < inner ℝ a.val (y-o) := by
  obtain ⟨v,hv,hh⟩ := polar_separates ho hy
  have hk := polar_compact ho
  obtain ⟨p,hp,hpm⟩ := hk.exists_isMaxOn ⟨v,hv⟩
    (show ContinuousOn (fun z => inner ℝ z (y-o)) (polar X o) by fun_prop)
  let S := {z : E | inner ℝ z (y-o) = inner ℝ p (y-o)}
  have hc : IsClosed S := isClosed_eq (by fun_prop) continuous_const
  obtain ⟨u,⟨hu,he⟩,hum⟩ := (hk.inter_right hc).exists_isMaxOn ⟨p,hp,rfl⟩
    (show ContinuousOn (fun z => ‖z‖^2) (polar X o ∩ S) by fun_prop)
  change inner ℝ u (y-o) = inner ℝ p (y-o) at he
  have hf : FixedByContacts X o u := by
    apply max_fixed (y := y-o) hu
    · intro z hz
      rw [he]
      exact hpm hz
    · exact fun z hz hz' => hum (show z ∈ polar X o ∩ S from ⟨hz,hz'.trans he⟩)
  exact ⟨⟨u,hu,hf⟩, (hh.trans_le (hpm hv)).trans_eq he.symm⟩

end SteinerCount

