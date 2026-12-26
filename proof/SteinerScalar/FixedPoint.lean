module

public import SteinerScalar.Mesh

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

variable {ι : Type*} [Fintype ι] {h : ℝ} {g : (ι → ℝ) → ι → ℝ}

/-- For every positive accuracy there is a point where every coordinate
has residual strictly below that accuracy. -/
theorem approximate_zero (hh : 0 < h) (hg : BoundarySigns h g)
    (hc : ContinuousOn g (cube ι h)) {ε : ℝ} (he : 0 < ε) :
    ∃ z ∈ cube ι h, dist (g z) 0 < ε := by
  have hu := (show IsCompact (cube ι h) from isCompact_Icc).uniformContinuousOn_of_continuous hc
  obtain ⟨δ,hδ,hw⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  obtain ⟨m,hm⟩ := exists_nat_gt (h/δ)
  have h0 : 0 < m := by exact_mod_cast (div_pos hh hδ).trans hm
  have h1 : h / (m:ℝ) < δ := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ hδ).mp hm
  obtain ⟨x,hx,hcell⟩ := changing_cell (label_opposite (h := h) h0 g)
  have hxm := sample_mem hh h0 (fun i => (hx i).le)
  refine ⟨sample h m x,hxm,(dist_pi_lt_iff he).mpr ?_⟩
  intro i
  obtain ⟨y,hy,hne⟩ := hcell i
  have hym := sample_mem hh h0 (fun j => (hy j).2.trans (hx j))
  have hs := hw _ hxm _ hym ((sample_close hh h0 hy).trans_lt h1)
  exact (changing_sign h0 hg hxm hym hne).trans_lt ((dist_pi_lt_iff he).mp hs i)

/-- The weak boundary sign version of Poincaré-Miranda on a cube. -/
theorem cube_zero (hh : 0 < h) (hg : BoundarySigns h g)
    (hc : ContinuousOn g (cube ι h)) : ∃ z ∈ cube ι h, g z = 0 := by
  have hne : (cube ι h).Nonempty := ⟨0,cube_mem.mpr (fun _ => ⟨le_rfl,hh.le⟩)⟩
  obtain ⟨x,hx,hm⟩ := (show IsCompact (cube ι h) from isCompact_Icc).exists_isMinOn hne
    (show ContinuousOn (fun y => dist (g y) 0) _ by simp only [dist_zero_right]; exact hc.norm)
  refine ⟨x,hx,?_⟩
  by_contra hn
  obtain ⟨y,hy,he⟩ := approximate_zero hh hg hc (dist_pos.mpr hn)
  exact (not_lt_of_ge (hm hy)) he

/-- A continuous self-map of a finite cube has a simultaneous fixed point.
This proof also covers the empty set of indices. -/
theorem cube_fixed (hh : 0 < h) (hc : ContinuousOn g (cube ι h))
    (hs : MapsTo g (cube ι h) (cube ι h)) : ∃ z ∈ cube ι h, g z = z := by
  have hg : BoundarySigns h (fun x => x - g x) := by
    intro x hx i
    have hi := cube_mem.mp (hs hx) i
    simp only [Pi.sub_apply]
    constructor
    · intro he; exact sub_nonpos.mpr (he.le.trans hi.1)
    · intro he; exact sub_nonneg.mpr (hi.2.trans he.ge)
  obtain ⟨z,hz,he⟩ := cube_zero hh hg (continuousOn_id.sub hc)
  exact ⟨z,hz,(sub_eq_zero.mp he).symm⟩

end SteinerScalar

