module

public import HistoricQuestion
public import SteinerScopeAudit

public section

open MeasureTheory
theorem answerToIcosahedralQuestion : IcosahedralQuestion := by
  intro a ha
  obtain ⟨P,hc,hv,hi,hn,hr,hA,hV,hq⟩ := SteinerScope.original a ha
  have hf : (Set.extremePoints ℝ P).Finite :=
    Set.finite_of_encard_le_coe (k := 12) (by rw [hn]; norm_num)
  have h12 : (Set.extremePoints ℝ P).ncard = 12 := by
    apply (Nat.cast_injective (R := ENat))
    rw [hf.cast_ncard_eq,hn]
    norm_num
  refine ⟨P,hc,hv,hi,hf,h12,hr,hA,?_,hc.measure_lt_top,?_⟩
  · rw [hV]
    apply ENNReal.ofReal_pos.mpr
    exact Real.sqrt_pos.mpr (div_pos (pow_pos ha 3) SteinerSpread.c_pos)
  intro Q hcomp hconv hfin hnQ he
  apply hq Q hcomp hconv _ (he.trans hA)
  rw [← hfin.cast_ncard_eq]
  simpa using (ENat.natCast_le_natCast.mpr hnQ)

#print IcosahedralQuestion
#print axioms answerToIcosahedralQuestion
