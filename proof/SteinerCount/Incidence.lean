module

public import SteinerCount.PlaneLimit

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

variable {ι : Type*} {n : ι → E} {b : ι → ℝ} {i j k : ι} {X : Finset E} {x y z v : E}

/-- Common counting lemma for a slice of the body and for a facet itself. -/
theorem at_most_two (S : Finset ι) (hv : v ≠ 0)
    (h : ∀ i ∈ S, ∃ y : E, inner ℝ v y = inner ℝ v x ∧
      inner ℝ (n i) y = inner ℝ (n i) x ∧
      ∀ j ∈ S, j ≠ i → inner ℝ (n j) y < inner ℝ (n j) x) :
    S.card ≤ 2 := by
  by_contra! hh
  obtain ⟨a,ha,c,hc,d,hd,hac,had,hcd⟩ := Finset.two_lt_card.mp hh
  obtain ⟨p,hp,hpa,hp'⟩ := h a ha
  obtain ⟨q,hq,hqc,hq'⟩ := h c hc
  obtain ⟨r,hr,hrd,hr'⟩ := h d hd
  apply plane_limit (x := p-x) (y := q-x) (z := r-x)
    (a := n a) (b := n c) (c := n d) hv
  all_goals rw [inner_sub_right]
  all_goals first | apply sub_eq_zero.mpr | apply sub_neg.mpr
  exact hp
  exact hq
  exact hr
  exact hpa
  exact hq' a ha hac
  exact hr' a ha had
  exact hp' c hc hac.symm
  exact hqc
  exact hr' c hc hcd
  exact hp' d hd had.symm
  exact hq' d hd hcd.symm
  exact hrd

theorem incidence_bound {α β : Type*} [Fintype α] (T : Finset β) (S : α → Finset β)
    (hs : ∀ i, S i ⊆ T)
    (hc : ∀ x ∈ T, (Finset.univ.filter fun i => x ∈ S i).card ≤ 2) :
    ∑ i, (S i).card ≤ 2*T.card := by
  have he (i : α) : (S i).card = ∑ x ∈ T, if x ∈ S i then 1 else 0 := by
    rw [Finset.sum_boole,Nat.cast_id]
    congr 1
    ext x
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨hs i h,h⟩,And.right⟩
  simp_rw [he]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _x ∈ T, 2 := Finset.sum_le_sum fun x hx => by
      rw [Finset.sum_boole,Nat.cast_id]
      exact hc x hx
    _ = _ := by simp [mul_comm]

end SteinerCount

