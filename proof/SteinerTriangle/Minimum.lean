module

public import SteinerTriangle.Compact

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

def eligible (S : Set Pt) (m : ℝ) (p : Triple) : Prop :=
  p.1 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ mass p = m ∧ respects S p

theorem energy_cont : Continuous energy := by unfold energy; fun_prop

theorem bounded_coord {x M : ℝ} (h : x^2 ≤ M) : x ∈ Icc (-(M+1)) (M+1) := by
  constructor <;> linarith [sq_nonneg (x-1/2),sq_nonneg (x+1/2)]

theorem sublevel_compact (S : Set Pt) (m M : ℝ) :
    IsCompact {p | eligible S m p ∧ energy p ≤ M} := by
  let I := Icc (-(M+1)) (M+1)
  have hi : IsCompact I := isCompact_Icc
  apply (hi.prod (hi.prod hi)).of_isClosed_subset
  · have he : IsClosed {p | eligible S m p} := by
      change IsClosed ({p : Triple | p.1 ≤ p.2.1} ∩ ({p : Triple | 0 ≤ p.2.2} ∩
        ({p | mass p = m} ∩ {p | respects S p})))
      exact (isClosed_le (by fun_prop) (by fun_prop)).inter
        ((isClosed_le continuous_const (by fun_prop)).inter
          ((isClosed_eq (by unfold mass; fun_prop) continuous_const).inter (respects_closed S)))
    exact he.inter (isClosed_le energy_cont continuous_const)
  · rintro ⟨a,c,w⟩ ⟨_,h⟩
    change a^2+2*(c^2+w^2) ≤ M at h
    refine ⟨bounded_coord (x := a) ?_,bounded_coord (x := c) ?_,bounded_coord (x := w) ?_⟩
    all_goals linarith [sq_nonneg a,sq_nonneg c,sq_nonneg w]

theorem minimum {S : Set Pt} {m : ℝ} {p : Triple} (hp : eligible S m p) :
    ∃ q, eligible S m q ∧ ∀ y, eligible S m y → energy q ≤ energy y := by
  obtain ⟨q,⟨hq,hb⟩,hm⟩ := (sublevel_compact S m (energy p)).exists_isMinOn
    ⟨p,hp,le_rfl⟩ energy_cont.continuousOn
  refine ⟨q,hq,fun y hy => ?_⟩
  rcases le_total (energy y) (energy p) with h|h
  · exact hm ⟨hy,h⟩
  · exact hb.trans h

theorem strict_params {S : Set Pt} {m : ℝ} {p : Triple} (hp : eligible S m p) (hm : 0 < m) :
    p.1 < p.2.1 ∧ 0 < p.2.2 := by
  have he : 0 < (p.2.1-p.1)*p.2.2 := show 0 < mass p by rw [hp.2.2.1]; exact hm
  constructor
  · exact lt_of_le_of_ne hp.1 (fun h => by rw [h,sub_self,zero_mul] at he; exact lt_irrefl _ he)
  · exact lt_of_le_of_ne hp.2.1 (fun h => by rw [← h,mul_zero] at he; exact lt_irrefl _ he)

end SteinerTriangle

