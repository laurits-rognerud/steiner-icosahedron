module

public import SteinerVolume.Comparison

@[expose] public section

open Set MeasureTheory
noncomputable section
namespace SteinerVolume.PyramidTest

def xyz (a b c : ℝ) : E := WithLp.toLp 2 ![a,b,c]

def N : Fin 6 → E :=
  ![xyz (3/5) 0 (4/5), xyz (-3/5) 0 (4/5), xyz 0 (3/5) (4/5),
    xyz 0 (-3/5) (4/5), xyz 0 0 (-1), xyz (3/5) (4/5) 0]

def H : Fin 6 → ℝ := ![4/5,4/5,4/5,4/5,1,2]
def D : Fin 6 → ℝ := ![4/5,4/5,4/5,4/5,1,4]
def speed : Fin 6 → ℝ := ![4/5,4/5,0,0,0,0]

def witness : Fin 6 → E :=
  ![xyz (4/3) 0 0, xyz (-4/3) 0 0, xyz 0 (4/3) 0,
    xyz 0 (-4/3) 0, xyz 0 0 (-1), xyz 2 1 (-3/4)]

theorem dot (a b c : ℝ) (x : E) :
    inner ℝ (xyz a b c) x = a*x 0 + b*x 1 + c*x 2 := by
  simp [xyz,PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,mul_comm]

theorem units (i : Fin 6) : ‖N i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  fin_cases i <;> norm_num [N,xyz,Real.norm_eq_abs]

theorem heights (i : Fin 6) : 0 < H i := by fin_cases i <;> norm_num [H]
theorem distances (i : Fin 6) : 0 < D i := by fin_cases i <;> norm_num [D]

set_option maxHeartbeats 800000 in
theorem exposed : Exposed N H := by
  intro i
  refine ⟨witness i, ?_, ?_⟩
  · fin_cases i <;> norm_num [N,witness,H,dot,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three] <;>
      norm_num [xyz, Real.norm_eq_abs]
  · intro j hj
    fin_cases i <;> fin_cases j <;> try exact (hj rfl).elim
    all_goals norm_num [N,witness,H,dot]; norm_num [xyz]

theorem bounds {b : Fin 6 → ℝ} (h : ∀ i, i ≠ 5 → b i = H i)
    {x : E} (hx : x ∈ body N b) :
    |x 0| ≤ 3 ∧ |x 1| ≤ 3 ∧ |x 2| ≤ 1 ∧ inner ℝ (N 5) x ≤ 56/15 := by
  have a := hx 0
  have a' := hx 1
  have c := hx 2
  have c' := hx 3
  have f := hx 4
  norm_num [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide),N,H,dot] at a a' c c' f ⊢
  rw [abs_le,abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,by linarith⟩

theorem compact : IsCompact (body N H) := by
  apply (isCompact_closedBall (0 : E) 5).of_isClosed_subset (body_closed _ _)
  intro x hx
  obtain ⟨a,b,c,_⟩ := bounds (fun i _ => rfl) hx
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 5)).mp
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  linarith [(sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3)).mpr a,
    (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3)).mpr b,
    (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr c]

end SteinerVolume.PyramidTest
