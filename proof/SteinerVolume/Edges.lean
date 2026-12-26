module

public import SteinerVolume.Facets

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
namespace SteinerVolume

variable {ι : Type*} {n : ι → E} {b : ι → ℝ} {i : ι}

open SteinerPilot in
def edgePoint (n : ι → E) (b : ι → ℝ) (i : ι) (j : Cuts n i) (s : ℝ) : F :=
  point (chart (coords (conormal n i j)) (offset n b i j,s))

def edgeMap (n : ι → E) (b : ι → ℝ) (i : ι) (j : Cuts n i) (s : ℝ) : E :=
  join (n i) (b i,edgePoint n b i j s)

def commonFace (n : ι → E) (b : ι → ℝ) (i j : ι) : Set E :=
  {x | x ∈ body n b ∧ inner ℝ (n i) x = b i ∧ inner ℝ (n j) x = b j}

/-- Signed arclength coordinates on the line of intersection. -/
theorem edge_isometry (n : ι → E) (b : ι → ℝ) (i : ι) (j : Cuts n i) :
    Isometry (edgeMap n b i j) :=
  (plane_isometry (n i) (b i)).comp
    (SteinerPilot.arclength (SteinerPilot.unit_coords (unit_conormal j)) (offset n b i j))

theorem edge_range (hn : ‖n i‖ = 1) (j : Cuts n i) :
    range (edgeMap n b i j) =
      {x | inner ℝ (n i) x = b i ∧ inner ℝ (n j) x = b j} := by
  have he : range (edgePoint n b i j) =
      {z | inner ℝ (conormal n i j) z = offset n b i j} :=
    SteinerPilot.line_range (unit_conormal j) _
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    refine ⟨self_join hn _, (line_plane hn j _).mp ?_⟩
    have h : edgePoint n b i j s ∈ range (edgePoint n b i j) := ⟨s,rfl⟩
    rw [he] at h
    exact h
  · rintro ⟨hi,hj⟩
    obtain ⟨z,rfl⟩ := (show x ∈ range (fun z : F => join (n i) (b i,z)) by
      rw [plane_range hn]; exact hi)
    obtain ⟨s,rfl⟩ := (show z ∈ range (edgePoint n b i j) by
      rw [he]; exact (line_plane hn j _).mpr hj)
    exact ⟨s,rfl⟩

/-- Measured length of the actual intersection of the two facets. -/
def edgeLength (n : ι → E) (b : ι → ℝ) (i : ι) (j : Cuts n i) : ℝ :=
  volume.real (edgeMap n b i j ⁻¹' commonFace n b i j)

theorem edge_image (hn : ‖n i‖ = 1) (j : Cuts n i) :
    edgeMap n b i j '' (edgeMap n b i j ⁻¹' commonFace n b i j) = commonFace n b i j := by
  rw [image_preimage_eq_of_subset]
  rw [edge_range hn]
  exact fun _ h => h.2

theorem vertex_length_zero (j : Cuts n i) (h : (commonFace n b i j).Subsingleton) :
    edgeLength n b i j = 0 := by
  have hz : (edgeMap n b i j ⁻¹' commonFace n b i j).Subsingleton :=
    fun _ hu _ hv => (edge_isometry _ _ _ _).injective (h hu hv)
  simp [edgeLength, measureReal_def, hz.measure_zero volume]

theorem edge_length_eq (hs : Exposed n b) (hn : ‖n i‖ = 1) (j : Cuts n i) :
    edgeLength n b i j =
      volume.real (SteinerPilot.side (conormal n i) (offset n b i) j) := by
  unfold edgeLength
  congr 1
  ext s
  have h : edgeMap n b i j s ∈ range (edgeMap n b i j) := ⟨s,rfl⟩
  rw [edge_range hn] at h
  change (edgeMap n b i j s ∈ body n b ∧ inner ℝ (n i) (edgeMap n b i j s) = b i ∧
    inner ℝ (n j) (edgeMap n b i j s) = b j) ↔
    edgePoint n b i j s ∈ SteinerPilot.region (conormal n i) (offset n b i)
  rw [← face_region hs hn]
  exact ⟨fun a => a.1, fun a => ⟨a,h⟩⟩

end SteinerVolume
