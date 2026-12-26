module

public import SteinerSection.Sharp
public import SteinerSection.PyramidSides

@[expose] public section

open Set MeasureTheory SteinerVolume SteinerVolume.PyramidTest
open scoped Topology InnerProductSpace Classical
noncomputable section
namespace SteinerSection.Example

/-- Move the sixth unit plane inwards, leaving the five others fixed. -/
def small : Fin 6 → ℝ := ![4/5,4/5,4/5,4/5,1,1/5]

def smallWitness : Fin 6 → E :=
  ![xyz (4/3) (-1) 0, xyz (-4/3) 0 0, xyz (-2/5) (1/2) (5/8),
    xyz 0 (-4/3) 0, xyz 0 0 (-1), xyz (1/3) 0 0]

theorem small_pos (i : Fin 6) : 0 < small i := by fin_cases i <;> norm_num [small]

set_option maxHeartbeats 800000 in
theorem small_exposed : Exposed N small := by
  intro i
  refine ⟨smallWitness i,?_,?_⟩
  · fin_cases i <;> norm_num [N,smallWitness,small,dot,EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three] <;> norm_num [xyz,Real.norm_eq_abs]
  · intro j hj
    fin_cases i <;> fin_cases j <;> try exact (hj rfl).elim
    all_goals norm_num [N,smallWitness,small,dot]; norm_num [xyz]

theorem small_original : Original N small :=
  ⟨units,compact_other heights compact small,origin_inside small_pos,small_exposed⟩

/-- This point satisfies all three old side inequalities strictly
and violates the additional plane numbered 1. -/
def gap : E := xyz (-11/5) (19/10) (-1/2)

theorem gap_on : inner ℝ (N 5) gap = small 5 := by
  norm_num [N,gap,small,dot]; norm_num [xyz]

theorem gap_out : small 1 < inner ℝ (N 1) gap := by
  norm_num [N,gap,small,dot]; norm_num [xyz]

theorem gap_strict (j : Sides N H 5) : inner ℝ (N j.val.val) gap < small j.val.val := by
  have h := (neighbors j.val.val).mp ⟨j.val.property.1,j.property⟩
  rcases h with h|h|h <;> rw [h] <;> norm_num [N,gap,small,dot] <;> norm_num [xyz]

theorem gap_exists : ∃ z : F, z ∉ face N small 5 ∧ envelope N H small 5 ∈ 𝓝 z := by
  let f (z : F) := SteinerVolume.join (N 5) (small 5,z)
  have hmem : gap ∈ range f := by
    unfold f
    rw [plane_range (units 5)]
    exact gap_on
  obtain ⟨z,hz⟩ := hmem
  refine ⟨z,?_,?_⟩
  · intro hm
    have hle : inner ℝ (N 1) (f z) ≤ small 1 := hm 1
    rw [hz] at hle
    exact gap_out.not_ge hle
  · let U := {y : F | ∀ j : Sides N H 5, inner ℝ (N j.val.val) (f y) < small j.val.val}
    have hu : IsOpen U := by
      unfold U f
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const
    have hin : z ∈ U := by
      intro j
      rw [hz]
      exact gap_strict j
    exact Filter.mem_of_superset (hu.mem_nhds hin) (fun y hy j =>
      (cut_le (units 5) j.val y).mpr (hy j).le)

/-- The triangle formula is exact for the envelope, while equation (3)
is strict for this positive-area support section. -/
theorem strict_example :
    let s := supports N small
    let a := area N H 5
    let m := mixedArea N H s 5
    let T := envelope N H s 5
    0 < volume.real (sectionAt N small 5) ∧
    volume.real (sectionAt N small 5) < volume.real T ∧ volume.real T = m^2/a := by
  obtain ⟨z,hout,hin⟩ := gap_exists
  have hsub := face_subset H small (units 5)
  have hne := small_original.face_ne 5
  have hlt := area_lt_of_gap (small_original.face_cp 5) hne
    (envelope_compact original small 5) hsub hout hin
  dsimp only
  rw [small_original.attained,small_original.self_section]
  exact ⟨small_original.area_pos 5,hlt,(triangle_envelope original three (hne.mono hsub)).2⟩

end SteinerSection.Example
