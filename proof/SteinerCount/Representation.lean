module

public import SteinerCount.Contact
public import SteinerCount.Count

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

variable {X : Finset E} {o v w y : E}

def axisOf (a : Normal X o) := ‖a.val‖⁻¹ • a.val
def heightOf (a : Normal X o) := (1 + inner ℝ a.val o) / ‖a.val‖

theorem axis_unit (a : Normal X o) : ‖axisOf a‖ = 1 := by
  rw [axisOf,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (normal_pos a)),
    inv_mul_cancel₀ (normal_pos a).ne']

theorem axis_le (a : Normal X o) (x : E) :
    inner ℝ (axisOf a) x ≤ heightOf a ↔ inner ℝ a.val (x-o) ≤ 1 := by
  rw [axisOf,heightOf,real_inner_smul_left,← div_eq_inv_mul,
    div_le_div_iff_of_pos_right (normal_pos a),inner_sub_right,sub_le_iff_le_add]

theorem axis_lt (a : Normal X o) (x : E) :
    inner ℝ (axisOf a) x < heightOf a ↔ inner ℝ a.val (x-o) < 1 := by
  rw [axisOf,heightOf,real_inner_smul_left,← div_eq_inv_mul,
    div_lt_div_iff_of_pos_right (normal_pos a),inner_sub_right,sub_lt_iff_lt_add]

/-- Finite exposed half-space representation of a full-dimensional hull.
The generators can be redundant, and the origin need not be inside. -/
theorem represent (hi : (interior (hull X)).Nonempty) :
    ∃ m : ℕ, ∃ n : Fin m → E, ∃ b : Fin m → ℝ, Original n b ∧ body n b = hull X := by
  obtain ⟨o,ho⟩ := hi
  let _ := normalFintype X o
  let m := Fintype.card (Normal X o)
  let e : Fin m ≃ Normal X o := (Fintype.equivFin (Normal X o)).symm
  let n := fun i => axisOf (e i)
  let b := fun i => heightOf (e i)
  have he : body n b = hull X := by
    ext y
    constructor
    · intro hy
      by_contra hn
      obtain ⟨a,ha⟩ := fixed_separates ho hn
      obtain ⟨i,rfl⟩ := e.surjective a
      exact ha.not_ge ((axis_le (e i) y).mp (hy i))
    · exact fun hy i => (axis_le (e i) y).mpr (polar_hull (e i).property.1 hy)
  refine ⟨m,n,b,⟨fun i => axis_unit (e i),by rw [he]; exact hull_compact X,⟨o,?_⟩,?_⟩,he⟩
  · intro i
    exact (axis_lt (e i) o).mpr (by simp)
  · intro i
    refine ⟨contactMean (e i),?_,fun j hj =>
      (axis_lt (e j) _).mpr (mean_strict _ _ (e.injective.ne hj))⟩
    exact le_antisymm ((axis_le (e i) _).mpr (mean_tight _).le)
      (le_of_not_gt (fun h => (mean_tight (e i)).not_lt ((axis_lt (e i) _).mp h)))

theorem represent_twelve (hi : (interior (hull X)).Nonempty) (hx : X.card ≤ 12) :
    ∃ m : ℕ, ∃ n : Fin m → E, ∃ b : Fin m → ℝ, Original n b ∧ body n b = hull X ∧
      m + diskCount n b ≤ 20 := by
  obtain ⟨m,n,b,h,he⟩ := represent hi
  have hcount := disk_budget h (X := X) he
  rw [Fintype.card_fin] at hcount
  exact ⟨m,n,b,h,he,by omega⟩

end SteinerCount

