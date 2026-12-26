module

public import SteinerTriangle

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

variable {ι : Type*} {n : ι → E} {b : ι → ℝ} {i j k : ι} {X : Finset E} {x y z v : E}

def altitude (v x : E) : ℝ := inner ℝ v x

/-- For a finite list of generators, the bad choices of height direction lie
in a finite union of proper planes. -/
theorem choose_height (X : Finset E) : ∃ v : E, InjOn (altitude v) (X : Set E) := by
  have h : ∀ᵐ v : E ∂volume, ∀ x y : X, (x : E) ≠ (y : E) →
      altitude v x ≠ altitude v y := by
    refine ae_all_iff.mpr fun x => ae_all_iff.mpr fun y => ?_
    by_cases hxy : (x : E) = (y : E)
    · exact Eventually.of_forall fun _ hn => (hn hxy).elim
    have hv : (x : E)-y ≠ 0 := sub_ne_zero.mpr hxy
    have hh : ∀ᵐ v : E ∂volume, inner ℝ ((x : E)-y) v ≠ 0 := by
      rw [ae_iff]
      simp only [not_not]
      exact plane_null _ _ ⟨_,by rw [real_inner_self_eq_norm_sq]
                                 exact (pow_pos (norm_pos_iff.mpr hv) 2).ne'⟩
    filter_upwards [hh] with v hn _
    unfold altitude
    rw [real_inner_comm,inner_sub_right,sub_ne_zero] at hn
    exact hn
  obtain ⟨v,hv⟩ := h.exists
  exact ⟨v,fun x hx y hy he => by_contra fun hne => hv ⟨x,hx⟩ ⟨y,hy⟩ hne he⟩

/-- The generators lying strictly between the extreme levels. -/
def middle (v : E) (X : Finset E) : Finset E :=
  X.filter fun x => (∃ y ∈ X, altitude v y < altitude v x) ∧
    (∃ z ∈ X, altitude v x < altitude v z)

theorem middle_mono {Y : Finset E} (h : X ⊆ Y) : middle v X ⊆ middle v Y := by
  intro x hx
  obtain ⟨hx,⟨y,hy,hl⟩,z,hz,hu⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨h hx,⟨y,h hy,hl⟩,z,h hz,hu⟩

theorem middle_card (hv : InjOn (altitude v) (X : Set E)) :
    (middle v X).card = X.card - 2 := by
  by_cases hx : 1 < X.card
  · have hn := Finset.card_pos.mp (by omega : 0 < X.card)
    obtain ⟨a,ha,hl⟩ := X.exists_min_image (altitude v) hn
    obtain ⟨c,hc,hu⟩ := X.exists_max_image (altitude v) hn
    have hne : c ≠ a := by
      intro h
      subst c
      apply hx.not_ge
      exact Finset.card_le_one.mpr fun p hp q hq => hv hp hq
        ((hu p hp).trans (hl q hq) |>.antisymm ((hu q hq).trans (hl p hp)))
    have he : middle v X = (X.erase a).erase c := by
      ext x
      rw [middle,Finset.mem_filter,Finset.mem_erase,Finset.mem_erase]
      constructor
      · rintro ⟨h,⟨p,hp,h1⟩,q,hq,h2⟩
        exact ⟨fun he => h2.not_ge (he.symm ▸ hu q hq),fun he => h1.not_ge
          (he.symm ▸ hl p hp),h⟩
      · rintro ⟨hc',ha',h⟩
        exact ⟨h,⟨a,ha,(hl x h).lt_of_ne (fun hh => ha' (hv h ha hh.symm))⟩,
          c,hc,(hu x h).lt_of_ne (fun hh => hc' (hv h hc hh))⟩
    rw [he,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne,hc⟩),
      Finset.card_erase_of_mem ha]
    omega
  · have he : middle v X = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx'
      obtain ⟨h,⟨p,hp,h1⟩,_⟩ := Finset.mem_filter.mp hx'
      exact h1.ne (congrArg _ (Finset.card_le_one.mp (le_of_not_gt hx) p hp x h))
    rw [he,Finset.card_empty]
    omega

end SteinerCount

