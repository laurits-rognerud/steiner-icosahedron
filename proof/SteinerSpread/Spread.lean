module

public import SteinerSpread.Margins

public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Classical
noncomputable section
namespace SteinerSpread

open Steiner SteinerSection
variable {ι : Type*} [Fintype ι] {n : ι → E} {b d : ι → ℝ} {ε : ℝ}

/-- Combined comparison for one fixed trial. The changed distances
are introduced only under the contrary assumption U ≥ u, so U is positive. -/
theorem Candidate.spread_of_trial (h : Candidate n b ε) {u ξ : ℝ} (ht : Trial u ξ)
    (hgap : V₀ * (1+ε) * (1-ξ)^3 < lowerVol u ξ) :
    variance (area n b) < u := by
  by_contra! hU
  let a := area n b
  let d (i : ι) := distance (ξ/variance a) (a i)
  have hd (i : ι) : 0 < d i :=
    (ht.dist_range h.count h.area_nonneg hU (Sum.inl i)).1
  have hcompact := compact_other h.heights h.shape.compact d
  have hlo : lowerVol u ξ ≤ volume.real (body n d) :=
    ht.volume_lower h.shape.unit h.count h.area_nonneg h.surface hU hcompact
  have hw : weighted n b d = 1-ξ :=
    weight_eq h.surface (ht.pos.trans_le hU) ξ
  have hhi := h.volume_upper hd
  rw [hw] at hhi
  exact hgap.not_ge (hlo.trans hhi)

/-- The original choice ξ = 1/50, with the entire 0.0025 margin checked. -/
theorem draft_spread (h : Candidate n b ε) (he : ε ≤ 2*(3/800)) :
    variance (area n b) < 11/1000 := by
  apply h.spread_of_trial draft_trial
  have hv := V_bounds.1
  have hle : V₀ * (1+ε) * (1-1/50)^3 ≤ V₀ * (1+2*(3/800)) * (1-1/50)^3 := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hv)
      (by norm_num)
  linarith only [hle,draft_margin]

/-- The face-count dependent improvement. Here and below a missing
facet contributes a zero to the twenty-term spread. -/
theorem sharp_spread (h : Candidate n b (slack (Fintype.card ι))) :
    variance (area n b) < cutoff (min (20 - Fintype.card ι) 2) := by
  let k := min (20 - Fintype.card ι) 2
  have hk : k ≤ 2 := min_le_right _ _
  apply h.spread_of_trial (sharp_trial k hk)
  change V₀ * (1 + 3/800 * (k:ℝ)) * (1-stepSize k)^3 < lowerVol (cutoff k) (stepSize k)
  linarith only [sharp_margin k hk]

theorem uniform_spread (h : Candidate n b (slack (Fintype.card ι))) :
    variance (area n b) < 21/2000 :=
  (sharp_spread h).trans_le (cutoff_le _ (min_le_right _ _))

theorem slack_bounds (N : ℕ) : 0 ≤ slack N ∧ slack N ≤ 2*(3/800) := by
  have h : (↑(min (20-N) 2) : ℝ) ≤ 2 := by
    exact_mod_cast (min_le_right (20-N) 2)
  unfold slack
  exact ⟨by positivity,by linarith only [h]⟩

/-- Statement with all geometric inputs explicit. The last hypothesis
is the normalized isoperimetric assumption (1). -/
theorem spread (hn : ∀ i, ‖n i‖ = 1) (hb : ∀ i, 0 < b i)
    (hc : IsCompact (body n b)) (hs : Exposed n b) (hk : Fintype.card ι ≤ 20)
    (ha : ∑ i, area n b i = 1)
    (hI : 1 / volume.real (body n b)^2 ≤ c * (1 + slack (Fintype.card ι))) :
    (∑ j, (pad (area n b) j - 1/20)^2) = (∑ i, area n b i ^ 2) - 1/20 ∧
    variance (area n b) < 11/1000 ∧
    variance (area n b) < cutoff (min (20-Fintype.card ι) 2) := by
  have h : Candidate n b (slack (Fintype.card ι)) :=
    ⟨⟨hn,hc,origin_inside hb,hs⟩,hb,hk,ha,(slack_bounds _).1,hI⟩
  exact ⟨(padded_variance _ hk).trans (variance_eq _ ha),
    draft_spread h (slack_bounds _).2,sharp_spread h⟩

end SteinerSpread
