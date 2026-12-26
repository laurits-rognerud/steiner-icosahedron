module

public import SteinerVolume.Comparison

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerSection

/-- The original half-space description, with precisely the hypotheses
used by the facet variation theorem and the local compactness argument. -/
structure Original {ι : Type*} (n : ι → E) (b : ι → ℝ) : Prop where
  unit : ∀ i, ‖n i‖ = 1
  compact : IsCompact (body n b)
  inside : InteriorPoint n b
  exposed : Exposed n b

variable {ι : Type*} {n : ι → E} {b d : ι → ℝ} {i : ι}

/-- Coordinates on the plane at the *attained* support of the comparison body. -/
def sectionAt (n : ι → E) (d : ι → ℝ) (i : ι) : Set F :=
  {z | SteinerVolume.join (n i) (supports n d i,z) ∈ body n d}

theorem section_eq (hc : IsCompact (body n d)) (hne : (body n d).Nonempty) (i : ι) :
    sectionAt n d i = face n (supports n d) i := by
  unfold sectionAt face
  rw [tighten hc hne]

theorem section_nonempty (hu : ‖n i‖ = 1)
    (hc : IsCompact (body n d)) (hne : (body n d).Nonempty) :
    (sectionAt n d i).Nonempty := by
  obtain ⟨x,hx,he⟩ := (supports_max hc hne i).1
  refine ⟨(SteinerVolume.split (n i) x).2, ?_⟩
  change inner ℝ (n i) x = supports n d i at he
  change SteinerVolume.join (n i) (supports n d i,_) ∈ body n d
  rw [← he, ← normal_coord hu]
  change SteinerVolume.join (n i) (SteinerVolume.split (n i) x) ∈ body n d
  rw [join_split]
  exact hx

theorem section_compact (hu : ‖n i‖ = 1)
    (hc : IsCompact (body n d)) (hne : (body n d).Nonempty) :
    IsCompact (sectionAt n d i) := by
  rw [section_eq hc hne]
  apply face_compact _ i hu
  rwa [tighten hc hne]

/-- A cut counts as a side precisely when the two original facets
share at least two distinct points. -/
abbrev Sides (n : ι → E) (b : ι → ℝ) (i : ι) :=
  {j : Cuts n i // ¬ (commonFace n b i j.val).Subsingleton}

/-- The set T formed by imposing only the old side constraints.
The signed offsets are computed using v. -/
def envelope (n : ι → E) (b v : ι → ℝ) (i : ι) : Set F :=
  {z | ∀ j : Sides n b i, inner ℝ (conormal n i j.val) z ≤ offset n v i j.val}

theorem face_subset (b v : ι → ℝ) (hu : ‖n i‖ = 1) :
    face n v i ⊆ envelope n b v i := by
  intro z hz j
  exact (cut_le hu j.val z).mpr (hz j.val)

theorem section_subset (b : ι → ℝ) (hu : ‖n i‖ = 1)
    (hc : IsCompact (body n d)) (hne : (body n d).Nonempty) :
    sectionAt n d i ⊆ envelope n b (supports n d) i := by
  rw [section_eq hc hne]
  exact face_subset _ _ hu

theorem Original.face_ne (h : Original n b) (i : ι) : (face n b i).Nonempty := by
  rw [face_region h.exposed (h.unit i)]
  obtain ⟨z,hz⟩ := cut_strict h.exposed (h.unit i)
  exact ⟨z,fun j => (hz j).le⟩

theorem Original.face_cp (h : Original n b) (i : ι) : IsCompact (face n b i) :=
  face_compact h.compact i (h.unit i)

theorem Original.area_pos [Fintype ι] (h : Original n b) (i : ι) :
    0 < area n b i := by
  let U : Set F := {z | ∀ j : Cuts n i, inner ℝ (conormal n i j) z < offset n b i j}
  have hopen : IsOpen U := by
    unfold U
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const
  have hu : U.Nonempty := cut_strict h.exposed (h.unit i)
  have hsub : U ⊆ face n b i := by
    rw [face_region h.exposed (h.unit i)]
    exact fun _ hx j => (hx j).le
  exact ENNReal.toReal_pos ((hopen.measure_pos volume hu).trans_le
    (measure_mono hsub)).ne' (h.face_cp i).measure_lt_top.ne

end SteinerSection
