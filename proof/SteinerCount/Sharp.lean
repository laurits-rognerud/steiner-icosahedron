module

public import SteinerCount.Regular

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

open Steiner SteinerSpread SteinerTriangle

variable {X : Finset E} {m : ℕ} {S : ℝ}

theorem lower_factor (m : ℕ) (V : ℝ) :
    c*V^2 ≤ c*(1+slack m)*V^2 := by
  have hc := c_pos
  have hh : 0 ≤ slack m := by unfold slack; positivity
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le (le_add_of_nonneg_right hh))
    (sq_nonneg _)

/-- In particular no upper-bound proof with a strict gap can include a
regular model. This result uses the explicit vertex set in Steiner.Regular. -/
theorem regular_rigidity (hl : ScalarInput) (hx : X.card ≤ 12)
    (hi : (interior (hull X)).Nonempty) (hs : HasSurface (hull X) m S)
    (hr : Regular (hull X)) :
    m = 20 ∧ X.card = 12 ∧ c * volume.real (hull X)^2 = S^3 ∧
      EquilateralFaces (hull X) S := by
  rcases hull_bound hl hx hi hs with hlt|he
  · have hh := regular_reverse hi hs (surface_count hi hx hs).2.2.1 hr
    exact ((hh.trans (lower_factor m _)).not_gt hlt).elim
  · exact he

/-- Both inequalities and necessary face geometry at equality,
with only the simultaneous scalar requirement left as a premise. -/
theorem sharp_hull (hl : ScalarInput) (hx : X.card ≤ 12)
    (hi : (interior (hull X)).Nonempty) (hs : HasSurface (hull X) m S) :
    c * volume.real (hull X)^2 ≤ S^3 ∧
    (S^3 = c * volume.real (hull X)^2 →
      m = 20 ∧ X.card = 12 ∧ EquilateralFaces (hull X) S) ∧
    (Regular (hull X) → S^3 = c * volume.real (hull X)^2) ∧
    (m < 20 → c * (1+slack m) * volume.real (hull X)^2 < S^3) := by
  have hreg : Regular (hull X) → S^3 = c * volume.real (hull X)^2 :=
    fun hr => (regular_rigidity hl hx hi hs hr).2.2.1.symm
  rcases hull_bound hl hx hi hs with hlt|⟨hm,hx',he,hh⟩
  · have hh := (lower_factor m _).trans_lt hlt
    exact ⟨hh.le,fun he => (hh.ne he.symm).elim,hreg,fun _ => hlt⟩
  · exact ⟨he.le,fun _ => ⟨hm,hx',hh⟩,hreg,fun ht => (ht.ne hm).elim⟩

/-- A missing generator forces at least two missing facets. -/
theorem eleven_gap (hl : ScalarInput) (hx : X.card ≤ 11)
    (hi : (interior (hull X)).Nonempty) (hs : HasSurface (hull X) m S) :
    m ≤ 18 ∧ c * (1+3/400) * volume.real (hull X)^2 < S^3 := by
  have h12 : X.card ≤ 12 := by omega
  have h1 := (surface_count hi h12 hs).2.2.2
  have h2 := (sharp_hull hl h12 hi hs).2.2.2 (by omega)
  have he : slack m = 3/400 := by
    rw [slack,min_eq_right (by omega : 2 ≤ 20-m)]
    norm_num
  rw [he] at h2
  exact ⟨by omega,h2⟩

end SteinerCount

