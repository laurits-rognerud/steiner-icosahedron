module

public import SteinerScalar.Warp

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

variable {α : Type} {r : α → ℝ} {o : Ops α} {x : ℝ} {p : List α}

theorem eval_nonneg (hx : 0 ≤ x) (hp : ∀ a ∈ p, 0 ≤ r a) : 0 ≤ atP r x p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    rw [atP]
    exact add_nonneg (hp a (by simp)) (mul_nonneg hx (ih (fun b hb => hp b (by simp [hb]))))

theorem eval_positive (hx : 0 ≤ x) (hne : p.isEmpty = false)
    (hp : ∀ a ∈ p, 0 < r a) : 0 < atP r x p := by
  cases p with
  | nil => contradiction
  | cons a p =>
    rw [atP]
    exact add_pos_of_pos_of_nonneg (hp a (by simp))
      (mul_nonneg hx (eval_nonneg hx (fun b hb => (hp b (by simp [hb])).le)))

theorem testP_sound {a : List ℤ} (ha : testP a = true) (hx : 0 ≤ x) :
    0 < atZ x a := by
  cases a with
  | nil => simp [testP] at ha
  | cons k l =>
    simp only [testP,List.headD_cons,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ha
    unfold atZ
    rw [atP]
    apply add_pos_of_pos_of_nonneg (by exact_mod_cast of_decide_eq_true ha.2)
    apply mul_nonneg hx
    apply eval_nonneg hx
    intro j hj
    exact_mod_cast ha.1 j (List.mem_cons_of_mem k hj)

/-- The right endpoint is open. Neighboring regions own their left
endpoint and the last region can extend past the desired interval. -/
theorem unwarp (h : Sound o r) {u v d : ℤ} (hd : 0 < d)
    (hl : (u:ℝ) ≤ d*x) (hr : d*x < (v:ℝ))
    (hp : ∀ z : ℝ, 0 ≤ z → 0 < atP r z (warp o u v d p)) :
    0 < atP r x p := by
  let z := (d*x-u)/(v-d*x)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr hr).le
  have he : (u:ℝ)+v*z = (d+d*z)*x := by
    have ht : z * (v-d*x) = d*x-u := div_mul_cancel₀ _ (sub_pos.mpr hr).ne'
    linarith only [ht]
  have hn := hp z hz
  rw [eval_warp h u v d z x he] at hn
  have h0 : 0 < (d:ℝ) := by exact_mod_cast hd
  exact pos_of_mul_pos_right hn (by positivity)

/-- A boolean calculation on integers proves strict positivity on a
whole rectangle. The check includes nonemptiness and constant terms. -/
theorem valid_sound {l r d u v e : ℤ} {y : ℝ} {P : List (List ℤ)}
    (hc : valid l r d u v e P = true) (hd : 0 < d) (he : 0 < e)
    (hx : (l:ℝ) ≤ d*x) (hx' : d*x < (r:ℝ)) (hy : (u:ℝ) ≤ e*y) (hy' : e*y < (v:ℝ)) :
    0 < atBox P x y := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at hc
  have hn : (warp row l r d P).isEmpty = false := by simpa using hc.1
  apply unwarp (row_sound y) hd hx hx'
  intro z hz
  refine eval_positive hz hn ?_
  intro a ha
  exact unwarp coef_sound he hy hy' (fun w hw => testP_sound (hc.2 _ ha) hw)

end SteinerScalar

