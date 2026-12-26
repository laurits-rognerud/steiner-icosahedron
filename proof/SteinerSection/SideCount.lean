module

public import SteinerSection.Base

public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerSection

variable {ι : Type*} {n : ι → E} {b : ι → ℝ} {i j : ι}

/-- A geometrically adjacent plane is automatically a nonparallel cut. -/
theorem adjacent_cut (h : Original n b) (hne : j ≠ i)
    (ha : ¬ (commonFace n b i j).Subsingleton) :
    tangent (n i) (n j) ≠ 0 := by
  intro ht
  obtain ⟨x,hx,hs⟩ := h.exposed i
  have hxj := hs j hne
  rw [inner_split (h.unit i),ht,inner_zero_left,hx] at hxj
  apply ha
  intro p hp _ _
  have he := hp.2.2
  rw [inner_split (h.unit i),ht,inner_zero_left,hp.2.1] at he
  exact (hxj.ne he).elim

/-- Passing to cut coordinates preserves the geometric side count. -/
theorem sides_card [Fintype ι] (h : Original n b) (i : ι) {P : ι → Prop}
    [DecidablePred P] (hp : ∀ j, (j ≠ i ∧ ¬ (commonFace n b i j).Subsingleton) ↔ P j) :
    Nat.card (Sides n b i) = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card,← Fintype.card_subtype]
  let e : Sides n b i ≃ {j // P j} :=
    { toFun := fun j => ⟨j.val.val,(hp _).mp ⟨j.val.property.1,j.property⟩⟩
      invFun := fun j =>
        let hj := (hp _).mpr j.property
        ⟨⟨j.val,hj.1,adjacent_cut h hj.1 hj.2⟩,hj.2⟩
      left_inv := by intro j; rfl
      right_inv := by intro j; rfl }
  exact Fintype.card_congr e

end SteinerSection
