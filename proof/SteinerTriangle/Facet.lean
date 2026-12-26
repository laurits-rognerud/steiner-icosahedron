module

public import SteinerTriangle.Vertices

public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

open SteinerSection

variable {ι : Type*} [Fintype ι] {n : ι → E} {b : ι → ℝ} {i : ι}

/-- Normalizing the three side slacks gives barycentric coordinates,
including on sides and at vertices. -/
theorem face_filled (h : Original n b) (hk : Nat.card (Sides n b i) = 3) :
    ∃ A B C : F, face n b i = filled A B C := by
  choose V hv hv0 using side_vertex h hk
  let e : Fin 3 ≃ Sides n b i := (Fintype.equivFinOfCardEq
    (show Fintype.card (Sides n b i) = 3 by rw [← Nat.card_eq_fintype_card,hk])).symm
  refine ⟨V (e 0),V (e 1),V (e 2),?_⟩
  ext x
  rw [gap_mem h,filled_mem]
  constructor
  · intro hx
    let r (j : Sides n b i) := gap n b i x j / gap n b i (V j) j
    have hn (j : Sides n b i) : 0 ≤ r j := div_nonneg (hx j) (hv j).le
    have aux (k j : Sides n b i) : r k * gap n b i (V k) j =
        if j = k then gap n b i x j else 0 := by
      by_cases hj : j = k
      · subst j
        exact (div_mul_cancel₀ _ (hv k).ne').trans (ite_eq_left rfl).symm
      · rw [hv0 k j hj,mul_zero,ite_eq_right hj]
    have hp : r (e 0) • ((1:ℝ),-(V (e 0))) + r (e 1) • ((1:ℝ),-(V (e 1))) +
        r (e 2) • ((1:ℝ),-(V (e 2))) = (1,-x) := by
      apply sideMap_injective h i
      rw [map_add,map_add,map_smul,map_smul,map_smul]
      funext j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,gap_map]
      rw [aux,aux,aux]
      obtain ⟨l,rfl⟩ := e.surjective j
      fin_cases l <;> simp
    refine ⟨r (e 0),r (e 1),r (e 2),hn _,hn _,hn _,?_,?_⟩
    · simpa only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,mul_one] using congrArg Prod.fst hp
    · simpa only [Prod.snd_add,Prod.smul_snd,smul_neg,← neg_add,neg_inj] using congrArg Prod.snd hp
  · rintro ⟨a,c,d,ha,hc,hd,hs,rfl⟩ j
    have hg (k : Sides n b i) : 0 ≤ gap n b i (V k) j := by
      by_cases hj : j = k
      · subst j
        exact (hv k).le
      · exact (hv0 k j hj).ge
    have h1 := mul_nonneg ha (hg (e 0))
    have h2 := mul_nonneg hc (hg (e 1))
    have h3 := mul_nonneg hd (hg (e 2))
    unfold gap at h1 h2 h3 ⊢
    simp only [inner_add_right,inner_smul_right]
    linarith only [h1,h2,h3,congrArg (fun s => s * offset n b i j.val) hs]

end SteinerTriangle

