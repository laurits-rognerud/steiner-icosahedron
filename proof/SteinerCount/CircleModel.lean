module

public import SteinerCount.Circle

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

open SteinerTriangle

/-- Any such finite family, with at least three points, fits in a
centered equilateral triangle with the indicated inradius. -/
theorem circle_model (T : Finset E) (Y : E → F) {s d : ℝ} (hs : 0 < s)
    (ht : 2 < T.card) (hr : ∀ p ∈ T, ‖Y p‖^2 = d)
    (he : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → ‖Y p-Y q‖^2 = 4*s^2) :
    ∃ c : ℝ, 0 < c ∧ s^2 = 3*c^2 ∧ d = 4*c^2 ∧
      ∃ U : F ≃ₗᵢ[ℝ] F, ∀ p ∈ T, U (Y p) ∈ triangle c := by
  obtain ⟨A,hA,B,hB,C,hC,hAB,hAC,hBC⟩ := Finset.two_lt_card.mp ht
  obtain ⟨n,hn,hx,hle⟩ := oriented (SteinerPilot.coords (Y A))
    (SteinerPilot.coords (Y B)) (SteinerPilot.coords (Y C))
  let U := rotation hn
  let Z := fun p => U (Y p)
  have hz : Z B 0 = Z C 0 := hx
  have hle' : Z A 0 ≤ Z B 0 := hle
  have hrad (p : E) (hp : p ∈ T) : (Z p 0)^2 + (Z p 1)^2 = d := by
    rw [← planar_sq]
    unfold Z
    rw [U.norm_map,hr p hp]
  have hdist (p : E) (hp : p ∈ T) (q : E) (hq : q ∈ T) (hne : p ≠ q) :
      (Z p 0-Z q 0)^2 + (Z p 1-Z q 1)^2 = 4*s^2 := by
    have hd := he p hp q hq hne
    rw [← U.norm_map (Y p-Y q),map_sub,planar_sq] at hd
    exact hd
  have hcr := hrad C hC
  have hac := hdist A hA C hC hAC
  have hbc := hdist B hB C hC hBC
  rw [← hz] at hcr hac hbc
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at hbc
  obtain ⟨hc,hsc,hd,hl,hu,hne⟩ := circle_three hs (hrad A hA) (hrad B hB) hcr
    (hdist A hA B hB hAB) hac hbc hle'
  refine ⟨_,hc,hsc,hd,U,fun p hp => ?_⟩
  by_cases hb : p = B
  · subst p
    exact chord_end hc hsc rfl hl
  by_cases hh : p = C
  · subst p
    exact chord_end hc hsc hz.symm hu
  have hh' := hdist p hp C hC hh
  rw [← hz] at hh'
  exact chord_opposite hc hsc hl hu hne ((hrad p hp).trans hd) (hdist p hp B hB hb) hh'

end SteinerCount

