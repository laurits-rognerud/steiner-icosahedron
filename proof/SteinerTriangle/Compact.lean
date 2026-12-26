module

public import SteinerTriangle.Shape

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

/-- The three parameters are the apex coordinate, the base coordinate,
and the half length of the base. The symmetry axis passes through zero. -/
def tent (p : Triple) := iso p.1 p.2.1 p.2.2

def energy (p : Triple) := p.1^2 + 2*(p.2.1^2+p.2.2^2)

def mass (p : Triple) := (p.2.1-p.1)*p.2.2

def respects (S : Set Pt) (p : Triple) : Prop :=
  ∀ r : ℝ, volume (S ∩ ball2 r) ≤ volume (tent p ∩ ball2 r)

theorem tent_compact (p : Triple) : IsCompact (tent p) := shape_compact _ _ _

/-- An open neighborhood of a clipped triangle with small area stays a
cover after a small perturbation of the three parameters. -/
theorem cut_closed (S : Set Pt) (r : ℝ) :
    IsClosed {p | volume (S ∩ ball2 r) ≤ volume (tent p ∩ ball2 r)} := by
  rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
  intro p hp
  have hlt : volume (tent p ∩ ball2 r) < volume (S ∩ ball2 r) := lt_of_not_ge hp
  obtain ⟨U,hu,ho,hm⟩ :=
    ((tent_compact p).inter_right (ball2_closed r)).exists_isOpen_lt_of_lt _ hlt
  let f (x : Triple × Triple) :=
    mix (x.1.1,0) (x.1.2.1,-x.1.2.2) (x.1.2.1,x.1.2.2) x.2
  have hf : Continuous f := by unfold f mix; fun_prop
  have hsub : ({p} : Set Triple) ×ˢ weights ⊆ f ⁻¹' ((ball2 r)ᶜ ∪ U) := by
    rintro ⟨q,y⟩ ⟨hq,hy⟩
    change q = p at hq
    subst q
    by_cases h : f (p,y) ∈ ball2 r
    · exact Or.inr (hu ⟨⟨y,hy,rfl⟩,h⟩)
    · exact Or.inl h
  obtain ⟨V,W,hV,_,hpV,hw,hvw⟩ := generalized_tube_lemma isCompact_singleton
    weights_compact (((ball2_closed r).isOpen_compl.union ho).preimage hf) hsub
  refine ⟨V,?_,hV,hpV (mem_singleton p)⟩
  intro q hq
  have hv : tent q ∩ ball2 r ⊆ U := by
    rintro x ⟨⟨y,hy,rfl⟩,hx⟩
    have hh : f (q,y) ∈ (ball2 r)ᶜ ∪ U := hvw (show (q,y) ∈ V ×ˢ W from ⟨hq,hw hy⟩)
    exact hh.resolve_left (fun h => h hx)
  exact ((measure_mono hv).trans_lt hm).not_ge

theorem respects_closed (S : Set Pt) : IsClosed {p | respects S p} := by
  unfold respects
  rw [ofPred_forall]
  exact isClosed_iInter (cut_closed S)

end SteinerTriangle

