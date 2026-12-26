module

public import SteinerSpread.Cauchy

@[expose] public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Classical
noncomputable section
namespace SteinerSpread

open Steiner SteinerSection
variable {ι : Type*} [Fintype ι] {n : ι → E} {b d : ι → ℝ} {ε : ℝ}

/-- Explicit bounds by the number of genuine facets. -/
theorem seventeen_faces (h : Candidate n b (slack (Fintype.card ι))) (hc : Fintype.card ι = 17)
    (i : ι) : 191/10000 < area n b i ∧ area n b i < 1971/20000 := by
  have hs := remaining_sq h.surface i
  rw [hc] at hs
  push_cast at hs
  have hu := uniform_spread h
  constructor
  · by_contra! hle
    linarith only [hs,hu,hle,sq_nonneg (area n b i - 191/10000)]
  · by_contra! hge
    linarith only [hs,hu,hge,sq_nonneg (area n b i - 1971/20000)]

theorem eighteen_faces (h : Candidate n b (slack (Fintype.card ι))) (hc : Fintype.card ι = 18)
    (i : ι) : area n b i < 1239/10000 := by
  have hs := remaining_sq h.surface i
  rw [hc] at hs
  push_cast at hs
  have hu := uniform_spread h
  by_contra! hge
  linarith only [hs,hu,hge,sq_nonneg (area n b i - 1239/10000)]

theorem nineteen_faces (h : Candidate n b (slack (Fintype.card ι))) (hc : Fintype.card ι = 19)
    (i : ι) : area n b i < 13277/100000 := by
  have hs := remaining_sq h.surface i
  rw [hc] at hs
  push_cast at hs
  have hu : variance (area n b) < 941/100000 := by
    apply (sharp_spread h).trans_le
    rw [hc]
    norm_num [cutoff]
  by_contra! hge
  linarith only [hs,hu,hge,sq_nonneg (area n b i - 13277/100000)]

theorem twenty_faces (h : Candidate n b (slack (Fintype.card ι))) (hc : Fintype.card ι = 20)
    (i : ι) : area n b i < 5/36 := by
  have hs := face_deviation h.count h.surface i
  have h' : Candidate n b 0 := by simpa [slack,hc] using h
  have hu := twenty_spread h'
  by_contra! hge
  linarith only [hs,hu,hge,sq_nonneg (area n b i - 5/36)]

theorem area_limit (h : Candidate n b (slack (Fintype.card ι))) (i : ι) :
    area n b i < 5/36 := by
  have hlo := facet_count h
  have hhi := h.count
  have hh : Fintype.card ι = 17 ∨ Fintype.card ι = 18 ∨ Fintype.card ι = 19 ∨
      Fintype.card ι = 20 := by omega
  rcases hh with h17|h18|h19|h20
  · exact (seventeen_faces h h17 i).2.trans (by norm_num)
  · exact (eighteen_faces h h18 i).trans (by norm_num)
  · exact (nineteen_faces h h19 i).trans (by norm_num)
  · exact twenty_faces h h20 i

def scaledArea (a : ℝ) : ℝ := Real.sqrt (20*a)

/-- A tighter domain for the later scalar estimates. -/
theorem strengthened_five (h : Candidate n b (slack (Fintype.card ι))) (i : ι) :
    0 < area n b i ∧ area n b i < 5/36 ∧
    0 < scaledArea (area n b i) ∧ scaledArea (area n b i) < 5/3 := by
  have ha := h.shape.area_pos i
  have hu := area_limit h i
  unfold scaledArea
  refine ⟨ha,hu,by positivity,?_⟩
  have hs := Real.sq_sqrt (show 0 ≤ 20 * area n b i by positivity)
  by_contra! hge
  linarith only [hs,hu,hge,sq_nonneg (Real.sqrt (20*area n b i) - 5/3)]

theorem equation_five (h : Candidate n b (slack (Fintype.card ι))) (i : ι) :
    0 < area n b i ∧ area n b i < 49/320 ∧ scaledArea (area n b i) < 7/4 := by
  obtain ⟨ha,hh,_,hx⟩ := strengthened_five h i
  exact ⟨ha,hh.trans (by norm_num),hx.trans (by norm_num)⟩

end SteinerSpread
