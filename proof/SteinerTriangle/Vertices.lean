module

public import SteinerTriangle.Plane
public import SteinerRadial

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

open SteinerSection

variable {ι : Type*} [Fintype ι] {n : ι → E} {b : ι → ℝ} {i : ι}

/-- Signed slack of an original side at a point of the facet chart. -/
def gap (n : ι → E) (b : ι → ℝ) (i : ι) (x : F) (j : Sides n b i) :=
  offset n b i j.val - inner ℝ (conormal n i j.val) x

theorem gap_mem (h : Original n b) {x : F} :
    x ∈ face n b i ↔ ∀ j, 0 ≤ gap n b i x j := by
  rw [← original_envelope h i]
  exact forall_congr' fun _ => sub_nonneg.symm

omit [Fintype ι] in
theorem gap_map (x : F) (j : Sides n b i) :
    sideMap n b i (1,-x) j = gap n b i x j := by
  change 1 * offset n b i j.val + inner ℝ (conormal n i j.val) (-x) = _
  rw [gap,one_mul,inner_neg_right,sub_eq_add_neg]

/-- The unit vector of slacks lifts to a positive homogeneous coordinate.
The possibility of a nonpositive coordinate is ruled out by boundedness. -/
theorem side_vertex (h : Original n b) (hk : Nat.card (Sides n b i) = 3)
    (j : Sides n b i) :
    ∃ V : F, 0 < gap n b i V j ∧ ∀ k, k ≠ j → gap n b i V k = 0 := by
  have hd : Module.finrank ℝ (ℝ × F) = Module.finrank ℝ (Sides n b i → ℝ) := by
    rw [Module.finrank_prod,Module.finrank_pi,← Nat.card_eq_fintype_card,hk]
    simp [F]
  have hsur : Function.Surjective (sideMap n b i) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp (sideMap_injective h i)
  obtain ⟨⟨q,y⟩,he⟩ := hsur (fun k => if k = j then (1 : ℝ) else 0)
  have hv (k : Sides n b i) : q * offset n b i k.val + inner ℝ (conormal n i k.val) y =
      if k = j then 1 else 0 := congrFun he k
  have hq : 0 < q := by
    by_contra! hn
    obtain ⟨x,hx⟩ := h.face_ne i
    let v := -y - q • x
    have heq (k : Sides n b i) : inner ℝ (conormal n i k.val) v =
        q * gap n b i x k - (if k = j then 1 else 0) := by
      unfold v gap
      rw [inner_sub_right,inner_neg_right,inner_smul_right,← hv]
      ring
    have hneg (k : Sides n b i) := mul_nonpos_of_nonpos_of_nonneg hn ((gap_mem h).mp hx k)
    have hz : v = 0 := by
      apply no_recession (i := i) h
      intro k
      rw [heq]
      exact sub_nonpos.mpr ((hneg k).trans (by split <;> norm_num))
    have h1 := heq j
    rw [hz,inner_zero_right,ite_eq_left rfl] at h1
    linarith only [h1,hneg j]
  let V := -(q⁻¹ • y)
  have hg (k : Sides n b i) : q * gap n b i V k = if k = j then 1 else 0 := by
    unfold V gap
    rw [inner_neg_right,inner_smul_right,← hv]
    field_simp
    ring
  refine ⟨V,?_,?_⟩
  · apply pos_of_mul_pos_right _ hq.le
    rw [hg,ite_eq_left rfl]
    norm_num
  · intro k hkj
    have hk' := hg k
    rw [ite_eq_right hkj] at hk'
    exact (mul_eq_zero.mp hk').resolve_left hq.ne'

end SteinerTriangle

