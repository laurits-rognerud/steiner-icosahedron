module

public import SteinerVolume.First
public import SteinerVolume.Edges

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
namespace SteinerVolume

open scoped Classical
variable {ι : Type*} [Fintype ι] {n : ι → E} {b : ι → ℝ}

/-- The draft's signed quantity mᵢ, including zero terms for nonedges. -/
def mixedArea (n : ι → E) (b v : ι → ℝ) (i : ι) : ℝ :=
  (∑ j : Cuts n i, edgeLength n b i j * offset n v i j) / 2

def weighted (n : ι → E) (b v : ι → ℝ) : ℝ := ∑ i, v i * area n b i

/-- Moving-facet area derivative. Even cuts which are inactive at time
zero are kept in the polygon throughout the argument. -/
theorem facet_variation (v : ι → ℝ) (hn : ∀ i, ‖n i‖ = 1)
    (hc : IsCompact (body n b)) (hs : Exposed n b) (i : ι) :
    HasDerivAt (fun t => area n (shift b v t) i) (2 * mixedArea n b v i) 0 := by
  have hcomp := face_compact hc i (hn i)
  rw [face_region hs (hn i)] at hcomp
  have h := SteinerPilot.area_deriv (offset n v i) unit_conormal hcomp
    (cut_strict hs (hn i)) (line_separate hs (hn i))
  have he : 2 * mixedArea n b v i =
      ∑ j : Cuts n i, offset n v i j *
        volume.real (SteinerPilot.side (conormal n i) (offset n b i) j) := by
    rw [mixedArea, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    apply Finset.sum_congr rfl
    intro j _
    rw [edge_length_eq hs (hn i), mul_comm]
  rw [he]
  apply h.congr_of_eventuallyEq
  filter_upwards [hs.near hn v] with t ht
  rw [area,face_region ht (hn i),offset_shift]

/-- The second derivative of the actual volume function. -/
theorem second_variation (v : ι → ℝ) (hn : ∀ i, ‖n i‖ = 1)
    (hc : IsCompact (body n b)) (hi : InteriorPoint n b) (hs : Exposed n b) :
    HasDerivAt (deriv (W n b v)) (2 * ∑ i, v i * mixedArea n b v i) 0 := by
  have h : HasDerivAt (fun t => ∑ i, v i * area n (shift b v t) i)
      (∑ i, v i * (2 * mixedArea n b v i)) 0 :=
    HasDerivAt.fun_sum fun i _ => (facet_variation v hn hc hs i).const_mul (v i)
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (2 : ℝ) (v _)]
  apply h.congr_of_eventuallyEq
  filter_upwards [first_variation_near v hn hc hi hs] with t ht
  exact ht.deriv

end SteinerVolume
