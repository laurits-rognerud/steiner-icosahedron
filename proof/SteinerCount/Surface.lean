module

public import SteinerCount.AllFacets
public import SteinerCount.ChartArea

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

open Steiner

variable {ι : Type*} [Fintype ι] {n : ι → E} {b : ι → ℝ} {X : Finset E}
variable {m : ℕ} {S : ℝ}

theorem canonical_surface {a : Fin m → E} {d : Fin m → ℝ} (h : Original a d) :
    HasSurface (body a d) m (∑ i, area a d i) := by
  refine ⟨chartAt a d,chart_facet h,facets_injective h,?_,rfl⟩
  intro g hg
  obtain ⟨i,hi⟩ := chart_index h hg
  exact ⟨i,by rw [hi]⟩

theorem surface_exists (hi : (interior (hull X)).Nonempty) :
    ∃ m S, HasSurface (hull X) m S := by
  obtain ⟨m,a,d,h,he⟩ := represent hi
  rw [← he]
  exact ⟨m,_,canonical_surface h⟩

/-- Every enumeration in the target statement has the same facet count
and total surface area as the exposed half-space description. -/
theorem surface_match (h : Original n b) (hs : HasSurface (body n b) m S) :
    m = Fintype.card ι ∧ S = ∑ i, area n b i := by
  obtain ⟨g,hg,hinj,hall,hS⟩ := hs
  choose f hf using fun j => chart_index h (hg j)
  have hbij : Function.Bijective f := by
    constructor
    · intro j k hjk
      apply hinj
      dsimp only
      rw [hf j,hf k,hjk]
    · intro i
      obtain ⟨j,hj⟩ := hall _ (chart_facet h i)
      rw [hf j] at hj
      exact ⟨j,facets_injective h hj.symm⟩
  let e := Equiv.ofBijective f hbij
  refine ⟨by simpa using Fintype.card_congr e,?_⟩
  rw [hS]
  apply Fintype.sum_equiv e
  intro j
  exact chart_area (body_closed _ _) (hg j).1 (chart_facet h (f j)).1 (hf j)

theorem surface_pos (h : Original n b) : 0 < ∑ i, area n b i := by
  have hn : Nonempty ι := by
    by_contra! hn
    have hp := pyramid h.unit h.compact h.inside h.exposed
    have hv := SteinerVolume.volume_pos h.inside h.compact
    simp [weighted] at hp
    linarith
  exact Finset.sum_pos (fun i _ => h.area_pos i) Finset.univ_nonempty

theorem surface_count (hi : (interior (hull X)).Nonempty) (hx : X.card ≤ 12)
    (hs : HasSurface (hull X) m S) :
    0 < volume.real (hull X) ∧ 0 < S ∧ m ≤ 20 ∧ m ≤ 2*(X.card-2) := by
  obtain ⟨k,a,d,h,he⟩ := represent hi
  rw [← he] at hs ⊢
  obtain ⟨hm,hS⟩ := surface_match h hs
  have hh := disk_budget (X := X) h he
  rw [hS,hm]
  exact ⟨SteinerVolume.volume_pos h.inside h.compact,surface_pos h,by omega,by omega⟩

end SteinerCount

