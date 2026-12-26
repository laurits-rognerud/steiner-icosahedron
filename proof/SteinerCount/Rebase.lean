module

public import SteinerCount.Surface

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

variable {ι : Type*} {n : ι → E} {b : ι → ℝ} {X : Finset E} {o : E} {q : ℝ}

/-- Move o to zero and scale the translated system by q. -/
def rebase (n : ι → E) (b : ι → ℝ) (o : E) (q : ℝ) (i : ι) :=
  q*(b i - inner ℝ (n i) o)

def moved (X : Finset E) (o : E) (q : ℝ) := X.image fun x => q • (x-o)

theorem rebase_body (hq : 0 < q) :
    body n (rebase n b o q) = q • ((-o) +ᵥ body n b) := by
  unfold rebase
  rw [scale_body hq]
  congr 1
  ext x
  rw [mem_vadd_set]
  constructor
  · intro hx
    refine ⟨o+x,?_,by simp⟩
    intro i
    rw [inner_add_right]
    linarith only [hx i]
  · rintro ⟨y,hy,rfl⟩ i
    rw [vadd_eq_add,inner_add_right,inner_neg_right]
    linarith only [hy i]

theorem moved_hull (hX : body n b = hull X) (o : E) (hq : 0 < q) :
    body n (rebase n b o q) = hull (moved X o q) := by
  have he : (moved X o q : Set E) = q • ((-o) +ᵥ (X : Set E)) := by
    ext x
    rw [moved,Finset.coe_image,mem_smul_set]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y-o,mem_vadd_set.mpr ⟨y,hy,by rw [vadd_eq_add]; abel⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨y,hy,rfl⟩ := mem_vadd_set.mp hz
      exact ⟨y,hy,by simp only [vadd_eq_add,sub_eq_add_neg,add_comm]⟩
  rw [rebase_body hq,hX,hull,hull,he,convexHull_smul,convexHull_vadd]

theorem rebased_volume (n : ι → E) (b : ι → ℝ) (o : E) (hq : 0 < q) :
    volume.real (body n (rebase n b o q)) = q^3 * volume.real (body n b) := by
  have he : (-o) +ᵥ body n b = (fun x => o + x) ⁻¹' body n b := by
    ext x
    rw [mem_vadd_set,mem_preimage]
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa [vadd_eq_add] using hy
    · intro hx
      exact ⟨_,hx,by simp⟩
  rw [rebase_body hq,dilation _ hq.le,he,measureReal_def,measureReal_def,measure_preimage_add]

theorem rebase_pos (ho : ∀ i, inner ℝ (n i) o < b i) (hq : 0 < q) (i : ι) :
    0 < rebase n b o q i := mul_pos hq (sub_pos.mpr (ho i))

theorem rebase_original (h : Original n b) (ho : ∀ i, inner ℝ (n i) o < b i) (hq : 0 < q) :
    Original n (rebase n b o q) := by
  refine ⟨h.unit,?_,origin_inside (rebase_pos ho hq),?_⟩
  · rw [rebase_body hq]
    exact (h.compact.image (show Continuous (fun x : E => -o +ᵥ x) by fun_prop)).image
      (show Continuous (fun x : E => q • x) by fun_prop)
  · intro i
    obtain ⟨x,hx,hh⟩ := h.exposed i
    refine ⟨q • (x-o),?_,fun j hj => ?_⟩
    · rw [rebase,inner_smul_right,inner_sub_right,hx]
    · rw [rebase,inner_smul_right,inner_sub_right]
      exact mul_lt_mul_of_pos_left (by linarith only [hh j hj]) hq

end SteinerCount

