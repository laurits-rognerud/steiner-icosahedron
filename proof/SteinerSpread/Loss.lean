module

public import SteinerSpread.Moments
public import SteinerSpread.Union

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Classical
noncomputable section
namespace SteinerSpread

open Steiner Finset

/-- The draft's comparison ball has fixed radius 10/9. -/
def H : ℝ := 10/9

def lowerVol (u ξ : ℝ) : ℝ :=
  4 * Real.pi * H^3 / 3 - 20 * capVol H 1 - Real.pi * (1 + (ξ/u)/60) * (ξ^2/u)

theorem cap_growth (r e B : ℝ) (he : e ≤ B/20) :
    capVol r (1+e) ≤ capVol r 1 + Real.pi * (1-r^2) * e +
      Real.pi * (1 + B/60) * e^2 := by
  have h := mul_le_mul_of_nonneg_left he
    (show 0 ≤ Real.pi * e^2 / 3 by positivity)
  unfold capVol
  linarith only [h]

theorem sum_growth {κ : Type*} [Fintype κ] (hk : Fintype.card κ = 20)
    {e : κ → ℝ} (hs : ∑ i, e i = 0) {B : ℝ} (he : ∀ i, e i ≤ B/20) :
    ∑ i, capVol H (1 + e i) ≤
      20 * capVol H 1 + Real.pi * (1+B/60) * ∑ i, e i ^ 2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => cap_growth H (e i) B (he i)
  simp only [sum_add_distrib,← mul_sum,hs,sum_const,card_univ,hk,nsmul_eq_mul] at h
  norm_num at h
  exact h

variable {ι : Type*} [Fintype ι] {a : ι → ℝ} {u ξ : ℝ}

theorem Trial.cap_sum (h : Trial u ξ) (hk : Fintype.card ι ≤ 20)
    (hn : ∀ i, 0 ≤ a i) (ha : ∑ i, a i = 1) (hU : u ≤ variance a) :
    ∑ i, capVol H (distance (ξ/variance a) (a i)) ≤
      20 * capVol H 1 + Real.pi * (1+(ξ/u)/60) * (ξ^2/u) := by
  let β := ξ/variance a
  have hb : 0 ≤ β ∧ β ≤ ξ/u := h.beta hU
  have hstep (j : Padded ι) : perturb β (pad a j) ≤ (ξ/u)/20 :=
    (perturb_max hb.1 (pad_nonneg hn j)).trans (by linarith only [hb.2])
  have hpad : (∑ i, capVol H (distance β (a i))) ≤
      ∑ j, capVol H (distance β (pad a j)) := by
    rw [pad_sum a (fun x => capVol H (distance β x))]
    apply le_add_of_nonneg_right
    have ht : 0 ≤ distance β 0 := by
      unfold distance perturb
      linarith only [hb.1]
    exact mul_nonneg (by positivity) (cap_nonneg (by unfold H; norm_num) ht)
  have hbound := sum_growth (card_pad hk) (sum_perturb (card_pad hk) (sum_pad a ha) β) hstep
  have h2 : ∑ j, perturb β (pad a j)^2 ≤ ξ^2/u := by
    rw [show β = ξ/variance a from rfl,sum_square_eq hk a (h.pos.trans_le hU)]
    exact div_le_div_of_nonneg_left (sq_nonneg _) h.pos hU
  have hcoeff : 0 ≤ Real.pi * (1+(ξ/u)/60) := by
    have hx := h.step
    have hu := h.pos
    positivity
  exact hpad.trans (hbound.trans (add_le_add_right (mul_le_mul_of_nonneg_left h2 hcoeff) _))

theorem Trial.volume_lower (h : Trial u ξ) {n : ι → E} (hu : ∀ i, ‖n i‖ = 1)
    (hk : Fintype.card ι ≤ 20) (hn : ∀ i, 0 ≤ a i) (ha : ∑ i, a i = 1)
    (hU : u ≤ variance a)
    (hc : IsCompact (body n (fun i => distance (ξ/variance a) (a i)))) :
    lowerVol u ξ ≤ volume.real (body n (fun i => distance (ξ/variance a) (a i))) := by
  have hd (i : ι) : 0 ≤ distance (ξ/variance a) (a i) :=
    (h.dist_range hk hn hU (Sum.inl i)).1.le
  have hball := cap_lower hu hc hd (show 0 ≤ H by unfold H; norm_num)
  unfold lowerVol
  linarith only [hball,h.cap_sum hk hn ha hU]

end SteinerSpread
