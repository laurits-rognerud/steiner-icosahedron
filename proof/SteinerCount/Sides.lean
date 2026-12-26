module

public import SteinerCount.Support
public import SteinerCount.Incidence

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

variable {ι : Type*} {n : ι → E} {b : ι → ℝ} {i j k : ι} {X : Finset E} {x y z v : E}

/-- Two different side constraints on a fixed facet can share at most
one point. This applies even at a vertex of high valence. -/
theorem triple_point (h : Original n b) (hj : j ≠ i) (hk : k ≠ i) (hkj : k ≠ j)
    (hx : x ∈ commonFace n b i j) (hy : y ∈ commonFace n b i j)
    (hxk : inner ℝ (n k) x = b k) (hyk : inner ℝ (n k) y = b k) : x = y := by
  have aux {p : E} {a : ι} (hp : inner ℝ (n i) p = b i) (ha : inner ℝ (n a) p = b a) :
      inner ℝ (tangent (n i) (n a)) (SteinerVolume.split (n i) p).2 =
        b a - inner ℝ (n i) (n a) * b i := by
    rw [inner_split (h.unit i),hp] at ha
    linarith only [ha]
  have he := traces_separate h.exposed (h.unit i) hj hk hkj
    (x := (SteinerVolume.split (n i) x).2) (y := (SteinerVolume.split (n i) y).2)
    ⟨aux hx.2.1 hx.2.2,aux hx.2.1 hxk⟩ ⟨aux hy.2.1 hy.2.2,aux hy.2.1 hyk⟩
  have hh : SteinerVolume.split (n i) x = SteinerVolume.split (n i) y :=
    Prod.ext (by rw [normal_coord (h.unit i),normal_coord (h.unit i),hx.2.1,hy.2.1]) he
  exact (Function.LeftInverse.injective (show Function.LeftInverse
    (SteinerVolume.join (n i)) (SteinerVolume.split (n i)) from join_split (n i))) hh

theorem edge_mem (hX : body n b = convexHull ℝ (X : Set E))
    (hx : x ∈ edgeGen X n b i j) : x ∈ commonFace n b i j := by
  obtain ⟨hx,hj⟩ := Finset.mem_filter.mp hx
  obtain ⟨hx,hi⟩ := Finset.mem_filter.mp hx
  exact ⟨fun k => generator_le hX hx k,hi,hj⟩

abbrev opposite (j : Sides n b i) : ι := j.val.val

theorem side_degree [Fintype ι] (h : Original n b)
    (hX : body n b = convexHull ℝ (X : Set E)) (i : ι) (x : E) :
    (Finset.univ.filter fun j : Sides n b i => x ∈ edgeGen X n b i (opposite j)).card ≤ 2 := by
  apply at_most_two (x := x) (v := n i) (n := fun j => n (opposite j)) _
    (norm_pos_iff.mp (by rw [h.unit]; norm_num))
  intro j hj
  have hx := edge_mem (i := i) (j := opposite j) hX (Finset.mem_filter.mp hj).2
  obtain ⟨y,hy,hne⟩ : ∃ y ∈ commonFace n b i (opposite j), x ≠ y := by
    by_contra! hall
    exact j.property (fun p hp q hq => (hall p hp).symm.trans (hall q hq))
  refine ⟨y,hy.2.1.trans hx.2.1.symm,hy.2.2.trans hx.2.2.symm,?_⟩
  intro k hk hkj
  have hxk := edge_mem (i := i) (j := opposite k) hX (Finset.mem_filter.mp hk).2
  rw [hxk.2.2]
  exact (hy.1 _).lt_of_ne fun h' => hne (triple_point h j.val.property.1 k.val.property.1
    (fun he => hkj (Subtype.ext (Subtype.ext he))) hx hy hxk.2.2 h')

theorem sides_upper [Fintype ι] (h : Original n b)
    (hX : body n b = convexHull ℝ (X : Set E)) (i : ι) :
    Nat.card (Sides n b i) ≤ (onPlane X n b i).card := by
  let S := fun j : Sides n b i => edgeGen X n b i (opposite j)
  have hcount := incidence_bound (onPlane X n b i) S
    (fun _ => Finset.filter_subset _ _) (fun x _ => by
      have hh := side_degree h hX i x
      simpa [S] using hh)
  have hlow : ∑ _j : Sides n b i, 2 ≤ ∑ j, (S j).card :=
    Finset.sum_le_sum fun j _ => edge_two hX j.property
  have hh := hlow.trans hcount
  rw [Nat.card_eq_fintype_card]
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hh
  omega

theorem sides_lower [Fintype ι] (h : Original n b) (i : ι) : 3 ≤ Nat.card (Sides n b i) := by
  have hd := LinearMap.finrank_le_finrank_of_injective (sideMap_injective h i)
  rw [Module.finrank_prod,Module.finrank_pi,← Nat.card_eq_fintype_card] at hd
  simpa [F] using hd

end SteinerCount

