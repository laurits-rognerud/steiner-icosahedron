module

public import SteinerCount.Representation

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

variable {ι : Type*} [Fintype ι] {n : ι → E} {b : ι → ℝ} {X : Finset E}

def chartAt (n : ι → E) (b : ι → ℝ) (i : ι) : F → E :=
  fun z => SteinerVolume.join (n i) (b i,z)

omit [Fintype ι] in
theorem chart_range (h : Original n b) (i : ι) :
    range (chartAt n b i) = {x | inner ℝ (n i) x = b i} :=
  plane_range (h.unit i) _

theorem chart_facet (h : Original n b) (i : ι) :
    Steiner.FacetChart (body n b) (chartAt n b i) := by
  refine ⟨plane_isometry _ _,?_,n i,b i,h.unit i,fun _ hx => hx i,chart_range h i⟩
  let U := {z : F | ∀ j : Cuts n i, inner ℝ (conormal n i j) z < offset n b i j}
  have hu : IsOpen U := by
    unfold U
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const
  have he : U.Nonempty := cut_strict h.exposed (h.unit i)
  change (interior (face n b i)).Nonempty
  rw [face_region h.exposed (h.unit i)]
  exact he.mono (hu.subset_interior_iff.mpr fun _ hz j => (hz j).le)

omit [Fintype ι] in
theorem facets_injective (h : Original n b) :
    Function.Injective (fun i => body n b ∩ range (chartAt n b i)) := by
  intro i j he
  dsimp only at he
  by_contra hij
  obtain ⟨x,hx,hh⟩ := h.exposed i
  have hx' : x ∈ body n b := by
    intro k
    by_cases hk : k = i
    · exact hk.symm ▸ hx.le
    exact (hh k hk).le
  have hs : x ∈ body n b ∩ range (chartAt n b j) := by
    rw [← he,chart_range h]
    exact ⟨hx',hx⟩
  rw [chart_range h] at hs
  exact (hh j (Ne.symm hij)).ne hs.2

theorem supporting_tight (n : ι → E) (b : ι → ℝ) {a x : E}
    (ha : ‖a‖ = 1) (hx : x ∈ body n b)
    (hmax : ∀ y ∈ body n b, inner ℝ a y ≤ inner ℝ a x) :
    ∃ i, inner ℝ (n i) x = b i := by
  by_contra! hn
  have h : ∀ᶠ t in 𝓝 (0:ℝ), x + t • a ∈ body n b := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun t : ℝ => inner ℝ (n i) (x + t • a)) := by fun_prop
    have he : ∀ᶠ t in 𝓝 (0:ℝ), inner ℝ (n i) (x + t • a) < b i :=
      hc.continuousAt.eventually (gt_mem_nhds (by simpa using (hx i).lt_of_ne (hn i)))
    exact he.mono fun _ hh => hh.le
  obtain ⟨t,ht,hw⟩ := h.exists_gt
  have hv := hmax _ hw
  rw [inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,ha] at hv
  linarith

end SteinerCount

