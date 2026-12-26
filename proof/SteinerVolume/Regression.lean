module

public import SteinerVolume.PyramidTest

public section

open Set MeasureTheory
noncomputable section
namespace SteinerVolume.PyramidTest

/-- Four genuine faces meet at the apex. Faces 0 and 1 have a
one-point intersection at zero, a segment on the left and no intersection
on the right. -/
theorem opposite_faces (t : ℝ) :
    commonFace N (shift H speed t) 0 1 =
      {x : E | x 0 = 0 ∧ x 2 = 1 + t ∧ 4/3*t ≤ x 1 ∧ x 1 ≤ -(4/3)*t ∧
        -2 ≤ t ∧ x 1 ≤ 5/2} := by
  ext x
  constructor
  · rintro ⟨hx,a,b⟩
    have c := hx 2
    have d := hx 3
    have e := hx 4
    have f := hx 5
    norm_num [shift,H,speed,N,dot] at a b c d e f ⊢
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c,d,e,f⟩
    refine ⟨?_,?_,?_⟩
    · intro i
      fin_cases i <;> norm_num [shift,H,speed,N,dot] <;> linarith
    · norm_num [shift,H,speed,N,dot]; linarith
    · norm_num [shift,H,speed,N,dot]; linarith

theorem apex : commonFace N H 0 1 = {xyz 0 0 1} := by
  have h := opposite_faces 0
  rw [shift_zero] at h
  rw [h]
  ext x
  constructor
  · rintro ⟨a,b,c,d,_,_⟩
    change x = xyz 0 0 1
    ext i
    fin_cases i <;> norm_num [xyz] <;> linarith
  · rintro (rfl : x = xyz 0 0 1)
    norm_num [xyz]

theorem opens_left {t : ℝ} (hl : -1 ≤ t) (hr : t < 0) :
    ¬ (commonFace N (shift H speed t) 0 1).Subsingleton := by
  rw [opposite_faces]
  intro h
  have he := h (x := xyz 0 0 (1+t)) (y := xyz 0 t (1+t))
    (by norm_num [xyz]; constructor <;> linarith)
    (by norm_num [xyz]; exact ⟨by linarith,by linarith,by linarith,by linarith⟩)
  have he' := congrArg (fun x : E => x 1) he
  norm_num [xyz] at he'
  linarith

theorem empty_right {t : ℝ} (ht : 0 < t) : commonFace N (shift H speed t) 0 1 = ∅ := by
  rw [opposite_faces]
  apply eq_empty_of_forall_notMem
  rintro x ⟨_,_,a,b,_,_⟩
  linarith

theorem upper_sixth (x : E) (hx : x ∈ body N D) : inner ℝ (N 5) x ≤ 56/15 := by
  have a := hx 0
  have c := hx 2
  have f := hx 4
  norm_num [N,D,dot] at a c f ⊢
  linarith

theorem attain_sixth :
    ∃ p ∈ body N D, inner ℝ (N 5) p = 56/15 := by
  refine ⟨xyz (8/3) (8/3) (-1),?_,?_⟩
  · intro i; fin_cases i <;> norm_num [N,D,dot] <;> norm_num [xyz]
  · norm_num [N,dot]; norm_num [xyz]

theorem true_support : supports N D 5 = 56/15 := by
  have hg : IsGreatest ((fun x => inner ℝ (N 5) x) '' body N D) (56/15 : ℝ) := by
    refine ⟨attain_sixth,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact upper_sixth x hx
  exact hg.csSup_eq

theorem actual_variations :
    HasDerivAt (W N H speed) (weighted N H speed) 0 ∧
    HasDerivAt (deriv (W N H speed)) (2 * ∑ i, speed i * mixedArea N H speed i) 0 :=
  ⟨first_variation _ units compact (origin_inside heights) exposed,
   second_variation _ units compact (origin_inside heights) exposed⟩

theorem comparison :
    let s := supports N D
    let V := volume.real (body N H)
    let w := weighted N H s
    s 5 < D 5 ∧ volume.real (body N D) ≤ w^3/(27*V^2) ∧
      ∑ i, s i * mixedArea N H s i ≤ w^2/(3*V) :=
  ⟨by rw [true_support]; norm_num [D], support_comparison units heights compact exposed distances⟩

end SteinerVolume.PyramidTest
