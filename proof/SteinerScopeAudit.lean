module

public import SteinerRigid
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Analysis.Convex.Measure

@[expose] public section

/-!
# The icosahedral assertion in Steiner, Second Memoir, §64 II

The main statement is SteinerScope.original near the end. It uses the
Euclidean Hausdorff measure of the actual boundary, and counts extreme
points, including the infinite-cardinality case. Its only external variable
is an arbitrary positive real area. The proof applies to a larger class
than the fixed type of the icosahedron. This file supplements the original
project without changing the target or any of its sources.

From the built project root, run
  lake build Mathlib.Analysis.Convex.KreinMilman Mathlib.Geometry.Euclidean.Volume.Measure Mathlib.Analysis.Convex.Measure
  lake env lean SteinerScopeAudit.lean
-/

section
/-!
# Hausdorff area and the twelve-vertex theorem

This check uses Mathlib's normalized two-dimensional Euclidean Hausdorff
measure of the topological boundary. The final statements do not assume
a list of faces, a surface-area formula, or nonempty interior.
-/

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerCount
open scoped Topology InnerProductSpace Classical ENNReal
noncomputable section
namespace SteinerBoundary

section Facets

variable {ι : Type*} [Fintype ι] {n : ι → E} {b : ι → ℝ}

def panel (n : ι → E) (b : ι → ℝ) (i : ι) : Set E :=
  body n b ∩ range (chartAt n b i)

/-- The entire topological boundary is the union of the closed facets. -/
theorem boundary_eq (h : Original n b) :
    frontier (body n b) = ⋃ i, panel n b i := by
  rw [(body_closed n b).frontier_eq]
  ext p
  rw [Set.mem_sdiff, mem_iUnion]
  constructor
  · rintro ⟨hp,hout⟩
    by_contra hnone
    apply hout
    let U := {x : E | ∀ i, inner ℝ (n i) x < b i}
    have hu : IsOpen U := by
      unfold U
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const
    have hsub : U ⊆ body n b := fun _ hx i => (hx i).le
    apply hu.subset_interior_iff.mpr hsub
    intro i
    exact (hp i).lt_of_ne fun he => hnone ⟨i,hp,by rw [chart_range h]; exact he⟩
  · rintro ⟨i,hp,ht⟩
    rw [chart_range h] at ht
    change inner ℝ (n i) p = b i at ht
    refine ⟨hp, fun hpi => ?_⟩
    have hc : Continuous fun t : ℝ => p + t • n i := by fun_prop
    have hv : ∀ᶠ t : ℝ in 𝓝 0, p + t • n i ∈ body n b :=
      hc.continuousAt.eventually (mem_interior_iff_mem_nhds.mp (by simpa using hpi))
    obtain ⟨t,htp,htm⟩ := hv.exists_gt
    have hh := htm i
    rw [inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,h.unit,ht] at hh
    linarith

/-- A facet has exactly its planar Lebesgue area in Euclidean Hausdorff measure. -/
theorem panel_measure (h : Original n b) (i : ι) :
    μHE[2] (panel n b i) = volume (face n b i) := by
  have hf := (chart_facet h i).1
  rw [panel, ← hf.euclideanHausdorffMeasure_preimage,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  rfl

/-- A common edge or vertex contributes zero area. Distinct exposed planes
cannot cut out the same whole facet. -/
theorem panel_ae (h : Original n b) {i j : ι} (hij : i ≠ j) :
    AEDisjoint μHE[2] (panel n b i) (panel n b j) := by
  have hf := (chart_facet h i).1
  have hn := rest_null (0 : ι → ℝ) i ∅ (h.unit i) h.exposed ⟨j,hij.symm⟩
  unfold AEDisjoint
  have hsub : panel n b i ∩ panel n b j ⊆ panel n b j ∩ range (chartAt n b i) :=
    fun _ hp => ⟨hp.2,hp.1.2⟩
  apply measure_mono_null hsub
  rw [← hf.euclideanHausdorffMeasure_preimage,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  refine measure_mono_null ?_ (ae_iff.mp hn)
  intro z hz
  have he := hz.2
  rw [chart_range h] at he
  change inner ℝ (n j) (chartAt n b i z) = b j at he
  rw [mem_ofPred_eq,not_ne_iff,rest,mixed_zero,sub_eq_zero]
  exact he

theorem boundary_measure (h : Original n b) :
    μHE[2] (frontier (body n b)) = ∑ i, volume (face n b i) := by
  have hm (i : ι) : NullMeasurableSet (panel n b i) μHE[2] := by
    apply MeasurableSet.nullMeasurableSet
    rw [panel,chart_range h]
    exact ((body_closed n b).inter (isClosed_eq (by fun_prop) continuous_const)).measurableSet
  rw [boundary_eq h, measure_iUnion₀ (fun _ _ hij => panel_ae h hij) hm, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => panel_measure h i

end Facets

variable {X : Finset E} {m : ℕ} {S : ℝ}

/-- Every valid area list agrees with the intrinsic surface area. -/
theorem surface_eq (hi : (interior (hull X)).Nonempty) (hs : Steiner.HasSurface (hull X) m S) :
    μHE[2] (frontier (hull X)) < ∞ ∧ (μHE[2]).real (frontier (hull X)) = S := by
  obtain ⟨k,a,d,h,he⟩ := represent hi
  rw [← he] at hs ⊢
  have hf (i : Fin k) (_ : i ∈ Finset.univ) : volume (face a d i) ≠ ∞ :=
    (h.face_cp i).measure_lt_top.ne
  rw [measureReal_def,boundary_measure h, ENNReal.toReal_sum hf]
  exact ⟨lt_top_iff_ne_top.mpr (ENNReal.sum_ne_top.mpr hf),(surface_match h hs).2.symm⟩

theorem interior_of_positive (hv : 0 < volume (hull X)) : (interior (hull X)).Nonempty := by
  by_contra hn
  have hc : Convex ℝ (hull X) := convex_convexHull _ _
  have hz := hc.addHaar_frontier volume
  rw [(hull_compact X).isClosed.frontier_eq, not_nonempty_iff_eq_empty.mp hn, sdiff_empty] at hz
  exact hv.ne' hz

/-- Direct sharp inequality using only Mathlib definitions in the statement,
including the exact model coordinates and a positive volume hypothesis. -/
theorem sharp (X : Finset (EuclideanSpace ℝ (Fin 3))) (hx : X.card ≤ 12)
    (hv : 0 < volume (convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin 3))))) :
    let P := convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin 3)))
    let V := volume.real P
    let A := (μHE[2]).real (frontier P)
    let c := 1080 * Real.sqrt 3 / (7 + 3 * Real.sqrt 5)
    let I := {p : EuclideanSpace ℝ (Fin 3) | ∃ a b : ℝ,
      (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
      let w := b * ((1 + Real.sqrt 5)/2)
      p = WithLp.toLp 2 ![0,a,w] ∨ p = WithLp.toLp 2 ![a,w,0] ∨ p = WithLp.toLp 2 ![w,0,a]}
    volume P < ∞ ∧ μHE[2] (frontier P) < ∞ ∧ 0 < A ∧ c * V^2 ≤ A^3 ∧
      (A^3 = c * V^2 ↔ ∃ (s : ℝ) (e : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)),
        0 < s ∧ P = (fun x => e (s • x)) '' (convexHull ℝ I)) := by
  intro P V A c I
  have hi := interior_of_positive (X := X) hv
  obtain ⟨⟨m,S,hs⟩,hall⟩ := SteinerRigid.steiner X hx hi
  obtain ⟨_,hp,_,hb,he,_⟩ := hall m S hs
  obtain ⟨hfin,hA⟩ := surface_eq hi hs
  change A = S at hA
  rw [hA]
  exact ⟨(hull_compact X).measure_lt_top,hfin,hp,hb,he⟩

/-- Existence and uniqueness at a prescribed volume. The comparison uses
the actual measures of the boundaries, with no conversion to real numbers. -/
theorem minimum (V : ℝ) (hv : 0 < V) :
    ∃ X : Finset E, X.card = 12 ∧ Steiner.Regular (hull X) ∧ volume.real (hull X) = V ∧
      μHE[2] (frontier (hull X)) < ∞ ∧
      ∀ Y : Finset E, Y.card ≤ 12 → volume.real (hull Y) = V →
        μHE[2] (frontier (hull X)) ≤ μHE[2] (frontier (hull Y)) ∧
        (μHE[2] (frontier (hull Y)) = μHE[2] (frontier (hull X)) ↔
          ∃ e : E ≃ᵢ E, hull Y = e '' hull X) := by
  obtain ⟨X,A,hx,hi,hr,hvX,ha,_,_,hm⟩ := SteinerRigid.fixed_volume hv
  obtain ⟨hfin,hA⟩ := surface_eq hi ha
  refine ⟨X,hx,hr,hvX,hfin,?_⟩
  intro Y hy hyv
  have hpos : 0 < volume.real (hull Y) := hv.trans_eq hyv.symm
  have hyi := interior_of_positive (X := Y) (ENNReal.toReal_pos_iff.mp hpos).1
  obtain ⟨m,B,hb⟩ := surface_exists hyi
  obtain ⟨hfin',hB⟩ := surface_eq hyi hb
  rw [measureReal_def] at hA hB
  rw [← ENNReal.toReal_le_toReal hfin.ne hfin'.ne,
    ← ENNReal.toReal_eq_toReal_iff' hfin'.ne hfin.ne,hA,hB]
  exact hm Y hy hyi hyv m B hb

end SteinerBoundary
end
end

section
open MeasureTheory Set Steiner SteinerCount SteinerRigid
open scoped Classical Pointwise
noncomputable section

namespace SteinerScope

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Use the body's actual extreme points. Extended cardinality is infinite
on an infinite set, so a ball cannot have cardinality zero here. -/
def eligible (P : Set E) : Prop :=
  IsCompact P ∧ Convex ℝ P ∧ (interior P).Nonempty ∧
    (P.extremePoints ℝ).encard ≤ 12

theorem vertices {P : Set E} (h : eligible P) :
    ∃ X : Finset E, (X : Set E) = P.extremePoints ℝ ∧
      X.card ≤ 12 ∧ hull X = P := by
  obtain ⟨hp,hc,_,hv⟩ := h
  have hf : (P.extremePoints ℝ).Finite :=
    Set.finite_of_encard_le_coe (k := 12) (by simpa using hv)
  refine ⟨hf.toFinset,hf.coe_toFinset,?_,?_⟩
  · apply ENat.natCast_le_natCast.mp
    rw [← Set.encard_coe_eq_coe_finsetCard,hf.coe_toFinset]
    simpa using hv
  · have hk := closure_convexHull_extremePoints hp hc
    rw [(hf.isCompact_convexHull ℝ).isClosed.closure_eq] at hk
    exact (congrArg (convexHull ℝ) hf.coe_toFinset).trans hk

theorem eligible_hull (X : Finset E) (hx : X.card ≤ 12)
    (hi : (interior (hull X)).Nonempty) : eligible (hull X) := by
  refine ⟨hull_compact X,convex_convexHull _ _,hi,?_⟩
  apply le_trans (Set.encard_mono (extremePoints_convexHull_subset (𝕜 := ℝ) (A := (X : Set E))))
  rw [Set.encard_coe_eq_coe_finsetCard]
  simpa using (ENat.natCast_le_natCast.mpr hx)

theorem vertex_count {P : Set E} (h : eligible P) {A : ℝ} (hf : HasSurface P 20 A) :
    (P.extremePoints ℝ).encard = 12 := by
  obtain ⟨X,hX,h12,rfl⟩ := vertices h
  have hcnt := le_antisymm h12 (twelve_necessary h.2.2.1 hf)
  rw [← hX,Set.encard_coe_eq_coe_finsetCard,hcnt]
  norm_num

/-- All valid lists of actual supporting facets give one answer. -/
theorem well_defined {P : Set E} (h : eligible P) :
    ∃ m S, HasSurface P m S ∧ 0 < S ∧
      ∀ n T, HasSurface P n T → n = m ∧ T = S := by
  obtain ⟨X,_,h12,rfl⟩ := vertices h
  have hi := h.2.2.1
  obtain ⟨⟨m,S,hs⟩,hh⟩ := steiner X h12 hi
  refine ⟨m,S,hs,(hh m S hs).2.1,?_⟩
  intro n T ht
  obtain ⟨k,a,d,hg,he⟩ := represent hi
  have hs' : HasSurface (SteinerVolume.body a d) m S := by rw [he]; exact hs
  have ht' : HasSurface (SteinerVolume.body a d) n T := by rw [he]; exact ht
  obtain ⟨hm,hS⟩ := surface_match hg hs'
  obtain ⟨hn,hT⟩ := surface_match hg ht'
  exact ⟨hn.trans hm.symm,hT.trans hS.symm⟩

/-- The fixed-area version, over all convex bodies with at most twelve
extreme points. Existence, maximum volume and both directions of equality. -/
theorem fixed_area (A : ℝ) (hA : 0 < A) :
    ∃ P : Set E, eligible P ∧ (P.extremePoints ℝ).encard = 12 ∧ Regular P ∧
      HasSurface P 20 A ∧ volume.real P = Real.sqrt (A^3/c) ∧
      ∀ Q : Set E, eligible Q → (∃ n, HasSurface Q n A) →
        volume.real Q ≤ volume.real P ∧
        (volume.real Q = volume.real P ↔ ∃ e : E ≃ᵢ E, Q = e '' P) := by
  let V := Real.sqrt (A^3/c)
  have hc := SteinerSpread.c_pos
  have hdiv := div_pos (pow_pos hA 3) hc
  have hv : 0 < V := Real.sqrt_pos.mpr hdiv
  have hs : c*V^2 = A^3 := by
    unfold V
    rw [Real.sq_sqrt hdiv.le,mul_div_cancel₀ _ hc.ne']
  obtain ⟨X,T,hx,hi,hr,hvol,ht,hp,he,hmin⟩ := fixed_volume hv
  have heq := he.trans hs
  have he' : T = A := le_antisymm
    ((pow_le_pow_iff_left₀ hp.le hA.le (by decide : 3 ≠ 0)).mp heq.le)
    ((pow_le_pow_iff_left₀ hA.le hp.le (by decide : 3 ≠ 0)).mp heq.ge)
  subst T
  have hX := eligible_hull X hx.le hi
  refine ⟨hull X,hX,vertex_count hX ht,hr,ht,hvol,?_⟩
  rintro Q hQ ⟨n,harea⟩
  obtain ⟨Y,_,hy,rfl⟩ := vertices hQ
  have hyi := hQ.2.2.1
  obtain ⟨hyv,_,_,hb,_,_⟩ := (steiner Y hy hyi).2 n A harea
  change c * volume.real (hull Y)^2 ≤ A^3 at hb
  constructor
  · rw [hvol]
    exact (pow_le_pow_iff_left₀ hyv.le hv.le (by decide : 2 ≠ 0)).mp
      (le_of_mul_le_mul_left (hb.trans_eq hs.symm) hc)
  · constructor
    · intro hvy
      exact (hmin Y hy hyi (hvy.trans hvol) n A harea).2.mp rfl
    · rintro ⟨e,he'⟩
      rw [he',isometric_volume e (hull_compact X).isClosed]

end SteinerScope
end
end

section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace SteinerScope

/-- For prescribed positive boundary area, a regular icosahedron exists
and uniquely maximizes volume among all compact convex sets with at most
twelve extreme points. The statement uses only Mathlib objects.
Even zero-volume competitors are allowed. -/
theorem original (A : ℝ) (hA : 0 < A) :
    let F := EuclideanSpace ℝ (Fin 3)
    let I := {p : EuclideanSpace ℝ (Fin 3) | ∃ a b : ℝ,
      (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
      let w := b * ((1 + Real.sqrt 5)/2)
      p = WithLp.toLp 2 ![0,a,w] ∨ p = WithLp.toLp 2 ![a,w,0] ∨ p = WithLp.toLp 2 ![w,0,a]}
    ∃ P : Set F, IsCompact P ∧ Convex ℝ P ∧ (interior P).Nonempty ∧
      (P.extremePoints ℝ).encard = 12 ∧
      (∃ (s : ℝ) (e : F ≃ᵢ F), 0 < s ∧ P = (fun x => e (s • x)) '' (convexHull ℝ I)) ∧
      μHE[2] (frontier P) = ENNReal.ofReal A ∧
      volume P = ENNReal.ofReal (Real.sqrt (A^3/(1080*Real.sqrt 3/(7+3*Real.sqrt 5)))) ∧
      ∀ Q : Set F, IsCompact Q → Convex ℝ Q →
        (Q.extremePoints ℝ).encard ≤ 12 → μHE[2] (frontier Q) = ENNReal.ofReal A →
        volume Q ≤ volume P ∧ (volume Q = volume P ↔ ∃ e : F ≃ᵢ F, Q = e '' P) := by
  intro F I
  obtain ⟨P,hP,h12,hr,hs,hv,hmax⟩ := fixed_area A hA
  have hpfin : volume P ≠ ∞ := hP.1.measure_lt_top.ne
  have hpos : 0 < volume.real P := by
    rw [hv]
    exact Real.sqrt_pos.mpr (div_pos (pow_pos hA 3) SteinerSpread.c_pos)
  refine ⟨P,hP.1,hP.2.1,hP.2.2.1,h12,hr,?_,?_,?_⟩
  · obtain ⟨X,_,_,rfl⟩ := vertices hP
    obtain ⟨hf,hm⟩ := SteinerBoundary.surface_eq hP.2.2.1 hs
    exact (ofReal_measureReal hf.ne).symm.trans (congrArg ENNReal.ofReal hm)
  · exact (ofReal_measureReal hpfin).symm.trans (congrArg ENNReal.ofReal hv)
  intro Q hcompact hconv hn harea
  have hqfin : volume Q ≠ ∞ := hcompact.measure_lt_top.ne
  rw [← ENNReal.toReal_le_toReal hqfin hpfin,
    ← ENNReal.toReal_eq_toReal_iff' hqfin hpfin]
  change volume.real Q ≤ volume.real P ∧
    (volume.real Q = volume.real P ↔ ∃ e : E ≃ᵢ E, Q = e '' P)
  by_cases hq : 0 < volume Q
  · have hi : (interior Q).Nonempty := by
      by_contra hh
      have hf := hconv.addHaar_frontier volume
      rw [hcompact.isClosed.frontier_eq,not_nonempty_iff_eq_empty.mp hh,sdiff_empty] at hf
      exact hq.ne' hf
    have hQ : eligible Q := ⟨hcompact,hconv,hi,hn⟩
    apply hmax Q hQ
    obtain ⟨Y,_,_,rfl⟩ := vertices hQ
    obtain ⟨n,T,ht⟩ := SteinerCount.surface_exists hi
    have he := (SteinerBoundary.surface_eq hi ht).2
    rw [measureReal_def,harea,ENNReal.toReal_ofReal hA.le] at he
    exact ⟨n,he.symm ▸ ht⟩
  · have hzero : volume.real Q = 0 := by rw [measureReal_def,nonpos_iff_eq_zero.mp (le_of_not_gt hq)]; rfl
    refine ⟨hzero.trans_le hpos.le,?_,?_⟩
    · intro he
      exact (hpos.ne (hzero.symm.trans he)).elim
    · rintro ⟨e,he⟩
      rw [he,SteinerRigid.isometric_volume e hP.1.isClosed]

end SteinerScope
end
end

#check SteinerScope.original
#print axioms SteinerBoundary.surface_eq
#print axioms SteinerBoundary.sharp
#print axioms SteinerBoundary.minimum
#print axioms SteinerScope.vertices
#print axioms SteinerScope.well_defined
#print axioms SteinerScope.fixed_area
#print axioms SteinerScope.original
