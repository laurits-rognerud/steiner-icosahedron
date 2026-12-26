module

public import SteinerScalar.Window
public import SteinerScalar.Disk

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

variable {ι : Type*} [Fintype ι] {n : ι → E} {b d : ι → ℝ}

/-- No clamp or saturation in the remaining region. -/
theorem in_window {x u : ℝ} (h : Window x u) :
    discount u = 0 ∧ 0 < u ∧ ratio*u < Y R (distFor x 0) ∧
      1/4 ≤ u / distFor x 0 ∧ u / distFor x 0 ≤ 17/25 := by
  have hd : 1/4 ≤ u := by linarith only [h.2.2.1]
  have hl := h.1
  have hu := h.2.1
  have h1 := h.2.2.2.trans_le (roof_bounds x).2
  have ht := (dist_legal (by linarith only [hl] : 0 ≤ x) (by linarith only [hu])
    (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) (3/50))).1
  have hx1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4/5) hl 2
  have hx2 := pow_le_pow_left₀ (by linarith only [hl] : 0 ≤ x) hu.le 2
  refine ⟨discount_high hd,by linarith only [hd],?_,(le_div_iff₀ ht).mpr ?_,
    (div_le_iff₀ ht).mpr ?_⟩
  · rw [mul_comm]
    exact (lt_div_iff₀ ratio_pos).mp (h.2.2.2.trans_le (roof_clear hl hu))
  · unfold distFor
    linarith only [hx1,h.2.2.1]
  · unfold distFor
    linarith only [hx2,h1]

def centralScore (x u : ℝ) :=
  let t := distFor x 0
  phi V₀ μ₀ ball (x^2/20) 0 t (price * (t*x*triangleZ*u)) (triangleG R t u)

/-- Only a two-variable triangular inequality. -/
def Central : Prop :=
  ∀ x u : ℝ, Window x u → centralScore x u ≤ 0 ∧
    (centralScore x u = 0 → x = 1 ∧ u = r)

theorem triangle_scalar (hc : Central) {x u : ℝ} (hx : 0 ≤ x) (hu : x < 5/3) (hb : 0 ≤ u) :
    triScore x u ≤ 0 ∧ (triScore x u = 0 → distFor x (discount u) = 1 ∧ u = r) := by
  by_cases hw : Window x u
  · have he : triScore x u = centralScore x u := by
      unfold triScore
      rw [(in_window hw).1]
      rfl
    rw [he,(in_window hw).1]
    refine ⟨(hc x u hw).1,fun hz => ?_⟩
    obtain ⟨hx',hr⟩ := (hc x u hw).2 hz
    exact ⟨by rw [hx']; norm_num [distFor],hr⟩
  have hs := triangle_outside hx hu hb hw
  exact ⟨hs.le,fun he => (hs.ne he).elim⟩

theorem translate_score (h : Candidate n b (slack (Fintype.card ι)))
    (i : ι) (hd : d i = 1 - 14/5 * (area n b i - 1/20) - discount (modelRadius n b d i)) :
    let x := scaledArea (area n b i)
    let u := modelRadius n b d i
    d i = distFor x (discount u) ∧
    score n b d (fun j => discount (modelRadius n b d j)) i =
      if Nat.card (Sides n b i) = 3 then triScore x u else diskScore x u := by
  let x := scaledArea (area n b i)
  let u := modelRadius n b d i
  have ha : x^2/20 = area n b i := by
    have hp := h.shape.area_pos i
    rw [show x = Real.sqrt (20 * area n b i) from rfl,Real.sq_sqrt (by positivity)]
    ring
  have he : d i = distFor x (discount u) := by rw [dist_eq,ha]; exact hd
  refine ⟨he,?_⟩
  change phi V₀ μ₀ ball (area n b i) (discount u) (d i)
    (price * (d i * x * modelZ n b i * u)) (modelG n b d i) = _
  unfold modelG
  rw [he]
  by_cases hi : Nat.card (Sides n b i) = 3
  · have hz : modelZ n b i = triangleZ := ite_eq_left hi
    simp only [ite_eq_left hi,hz,triScore,ha,x,u]
  · have hz : modelZ n b i = diskZ := ite_eq_right hi
    simp only [ite_eq_right hi,hz,diskScore,ha,x,u]

theorem prices_of_central (hc : Central) (h : Candidate n b (slack (Fintype.card ι))) :
    Prices n b := by
  obtain ⟨d,hd,he⟩ := simultaneous h
  let f := fun j => discount (modelRadius n b d j)
  have hm (i : ι) : score n b d f i ≤ budget n b i ∧
      (Nat.card (Sides n b i) = 3 → score n b d f i = 0 →
        d i = 1 ∧ modelRadius n b d i = r) := by
    obtain ⟨ht,hs⟩ := translate_score h i (he i)
    obtain ⟨hx,hu⟩ := (strengthened_five h i).2.2
    have hr : 0 ≤ modelRadius n b d i := (radius_range h (band_pos hd) (modelZ_pos n b) i).1
    unfold f
    rw [hs,budget]
    split
    · next hi =>
      have ha := triangle_scalar hc hx.le hu hr
      exact ⟨ha.1,fun _ hz => ⟨ht.trans (ha.2 hz).1,(ha.2 hz).2⟩⟩
    · next hi => exact ⟨(disk_strict hx.le hu hr).le,fun h' => (hi h').elim⟩
  exact ⟨f,d,he,fun _ => discount_mem _,fun i => (hm i).1,fun i => (hm i).2⟩

theorem scalar_of_central (hc : Central) : ScalarInput :=
  fun _ _ _ _ _ _ h => prices_of_central hc h

theorem target_of_central (hc : Central) (hg : Classification) : Steiner.Target :=
  target_of_inputs (scalar_of_central hc) hg

end SteinerScalar

