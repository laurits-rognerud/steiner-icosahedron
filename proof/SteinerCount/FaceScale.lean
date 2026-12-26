module

public import SteinerCount.Rebase

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

variable {ι : Type*} {n : ι → E} {b : ι → ℝ} {X : Finset E} {o : E} {q : ℝ}

theorem rebase_mem (hq : 0 < q) (x : E) :
    q • (x-o) ∈ body n (rebase n b o q) ↔ x ∈ body n b := by
  unfold body rebase
  simp only [mem_ofPred_eq,inner_smul_right,inner_sub_right,mul_le_mul_iff_right₀ hq,
    sub_le_sub_iff_right]

theorem rebase_chart (h : Original n b) (i : ι) (q : ℝ) (o : E) (z : F) :
    chartAt n (rebase n b o q) i (q • (z - (SteinerVolume.split (n i) o).2)) =
      q • (chartAt n b i z - o) := by
  apply Function.LeftInverse.injective (show Function.LeftInverse
    (SteinerVolume.join (n i)) (SteinerVolume.split (n i)) from join_split (n i))
  have hs (x y : E) : SteinerVolume.split (n i) (q • (x-y)) =
      q • (SteinerVolume.split (n i) x - SteinerVolume.split (n i) y) := by
    simp [SteinerVolume.split]
  rw [hs,chartAt,chartAt,split_join,split_join]
  exact Prod.ext (by rw [Prod.smul_fst,Prod.fst_sub,normal_coord (h.unit i)]; rfl) rfl

theorem rebase_face (h : Original n b) (i : ι) (o : E) (hq : 0 < q) :
    face n (rebase n b o q) i =
      homothet (-(q • (SteinerVolume.split (n i) o).2)) q (face n b i) := by
  let w := (SteinerVolume.split (n i) o).2
  have hm (z : F) :
      -(q • w) + q • z ∈ face n (rebase n b o q) i ↔ z ∈ face n b i := by
    change chartAt n (rebase n b o q) i (-(q • w)+q • z) ∈ body n (rebase n b o q) ↔
      chartAt n b i z ∈ body n b
    rw [add_comm,← sub_eq_add_neg,← smul_sub]
    exact (rebase_chart h i q o z).symm ▸ rebase_mem hq (chartAt n b i z)
  ext y
  constructor
  · intro hy
    let z := q⁻¹ • (y + q • w)
    have hz : -(q • w) + q • z = y := by
      unfold z
      rw [smul_inv_smul₀ hq.ne']
      abel
    exact ⟨z,(hm z).mp (hz.symm ▸ hy),hz⟩
  · rintro ⟨z,hz,rfl⟩
    exact (hm z).mpr hz

theorem rebase_area (h : Original n b) (i : ι) (o : E) (hq : 0 < q) :
    area n (rebase n b o q) i = q^2 * area n b i := by
  rw [area,rebase_face h i o hq,homothet_area _ _ hq.le]
  rfl

theorem rebase_surface [Fintype ι] (h : Original n b) (o : E) (hq : 0 < q) :
    ∑ i, area n (rebase n b o q) i = q^2 * ∑ i, area n b i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => rebase_area h i o hq

end SteinerCount

