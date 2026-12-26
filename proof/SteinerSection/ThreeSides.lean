module

public import SteinerSection.Envelope

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerSection

variable {ι : Type*}

/-- Change of offsets under a uniform scaling and a planar translation. -/
def sideMap (n : ι → E) (b : ι → ℝ) (i : ι) : (ℝ × F) →ₗ[ℝ] (Sides n b i → ℝ) where
  toFun p j := p.1 * offset n b i j.val + inner ℝ (conormal n i j.val) p.2
  map_add' p q := by
    funext j
    simp only [Prod.fst_add,Prod.snd_add,inner_add_right,Pi.add_apply]
    ring
  map_smul' c p := by
    funext j
    simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_right,Pi.smul_apply,
      RingHom.id_apply,smul_eq_mul]
    ring

variable [Fintype ι] {n : ι → E} {b : ι → ℝ} {i : ι}

theorem sideMap_kernel (h : Original n b) (i : ι) (p : ℝ × F)
    (hp : sideMap n b i p = 0) : p = 0 := by
  have he (j : Sides n b i) : offset n (fun _ => 0) i j.val =
      p.1 * offset n b i j.val + inner ℝ (conormal n i j.val) p.2 := by
    change offset n (fun _ => 0) i j.val = sideMap n b i p j
    rw [hp]
    simp [offset]
  have hm := mixed_similarity h he
  have hz : mixedArea n b (fun _ => 0) i = 0 := by simp [mixedArea,offset]
  rw [hz] at hm
  have hp1 : p.1 = 0 := (mul_eq_zero.mp hm.symm).resolve_right (h.area_pos i).ne'
  have hp2 : p.2 = 0 := by
    apply no_recession (i := i) h
    intro j
    have hj := he j
    rw [hp1,zero_mul,zero_add] at hj
    rw [← hj]
    simp [offset]
  exact Prod.ext hp1 hp2

theorem sideMap_injective (h : Original n b) (i : ι) : Function.Injective (sideMap n b i) := by
  intro p q hpq
  apply sub_eq_zero.mp
  exact sideMap_kernel h i _ (by rw [map_sub,hpq,sub_self])

/-- For three sides the three parameters account for every signed list
of offsets. The scale is forced by the mixed-area identity. -/
theorem triangle_offsets (h : Original n b) (hk : Nat.card (Sides n b i) = 3)
    (v : ι → ℝ) :
    ∃ z : F, ∀ j : Sides n b i, offset n v i j.val =
      (mixedArea n b v i / area n b i) * offset n b i j.val +
        inner ℝ (conormal n i j.val) z := by
  have hd : Module.finrank ℝ (ℝ × F) = Module.finrank ℝ (Sides n b i → ℝ) := by
    rw [Module.finrank_prod,Module.finrank_pi,← Nat.card_eq_fintype_card,hk]
    simp [F]
  have hsur : Function.Surjective (sideMap n b i) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp (sideMap_injective h i)
  obtain ⟨p,hp⟩ := hsur (fun j : Sides n b i => offset n v i j.val)
  have he (j : Sides n b i) : offset n v i j.val =
      p.1 * offset n b i j.val + inner ℝ (conormal n i j.val) p.2 :=
    (congrFun hp j).symm
  refine ⟨p.2,?_⟩
  rw [mixed_similarity h he,mul_div_cancel_right₀ _ (h.area_pos i).ne']
  exact he

end SteinerSection
