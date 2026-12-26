module

public import SteinerCount.ModelArea

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

open Steiner

variable {ι : Type*} {n : ι → E} {b : ι → ℝ} {X : Finset E} {o x y : E} {s : ℝ} {i : ι}

/-- The exact constant from the target is compatible with the height
and area of a triangular face in the standard coordinates. -/
theorem gold_constant : c*(gold+2/3) = 180*Real.sqrt 3 := by
  unfold c gold
  have he : 0 < 7+3*Real.sqrt 5 := by positivity
  field_simp
  ring

theorem model_pyramid [Fintype ι] (h : Original n b) (hX : body n b = hull X)
    (hr : ModelPoints X o s) :
    9 * volume.real (body n b)^2 =
      s^2*(gold+2/3)*(∑ i, area n b i)^2 := by
  have ho (j : ι) : inner ℝ (n j) o < b j :=
    sub_pos.mp (hr.pos.trans (model_depth h hX hr j))
  have hh := rebase_original h ho (show (0:ℝ) < 1 from one_pos)
  let t := Real.sqrt (s^2*(gold+2/3))
  have ht (j : ι) : rebase n b o 1 j = t := by
    unfold rebase t
    rw [one_mul,← (model_facet h hX hr j).2,Real.sqrt_sq (sub_pos.mpr (ho j)).le]
  have he (j : ι) : area n (rebase n b o 1) j = area n b j := by
    rw [rebase_area h j o one_pos,one_pow,one_mul]
  have hp := pyramid hh.unit hh.compact hh.inside hh.exposed
  rw [weighted,rebased_volume _ _ o one_pos,one_pow,one_mul] at hp
  simp only [ht,he,← Finset.mul_sum] at hp
  have ht' : t^2 = s^2*(gold+2/3) := Real.sq_sqrt (by unfold gold; positivity)
  rw [← ht',← mul_pow,hp,mul_pow]
  norm_num

/-- The reverse direction of the sharp inequality at the explicit
regular model. This bound is independent of the scalar certificate. -/
theorem model_reverse [Fintype ι] (h : Original n b) (hX : body n b = hull X)
    (hr : ModelPoints X o s) (hc : Fintype.card ι ≤ 20) :
    (∑ i, area n b i)^3 ≤ c * volume.real (body n b)^2 := by
  have ha : ∑ i, area n b i ≤ 20*(Real.sqrt 3*s^2) := by
    have ht : (Fintype.card ι : ℝ) ≤ 20 := by exact_mod_cast hc
    calc
      _ ≤ ∑ _i : ι, Real.sqrt 3*s^2 := Finset.sum_le_sum fun i _ => (model_facet h hX hr i).1
      _ = (Fintype.card ι : ℝ)*(Real.sqrt 3*s^2) := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right ht (by positivity)
  have hp := model_pyramid h hX hr
  let S := ∑ i, area n b i
  have he : 9*(c * volume.real (body n b)^2) = 180*Real.sqrt 3*s^2*S^2 := by
    calc
      _ = c * (9 * volume.real (body n b)^2) := by ring
      _ = c*(gold+2/3)*s^2*S^2 := by rw [hp]; unfold S; ring
      _ = _ := by rw [gold_constant]
  change S ≤ _ at ha
  change S^3 ≤ _
  linarith only [he,mul_le_mul_of_nonneg_right ha (sq_nonneg S)]

theorem regular_reverse {P : Set E} {m : ℕ} {S : ℝ} (hi : (interior P).Nonempty)
    (hs : HasSurface P m S) (hc : m ≤ 20) (hr : Regular P) :
    S^3 ≤ c * volume.real P^2 := by
  obtain ⟨Y,o,t,he,hp⟩ := regular_model hr
  obtain ⟨k,a,d,h,ha⟩ := represent (X := Y) (by rw [← he]; exact hi)
  have hP := ha.trans he.symm
  rw [← hP] at hs ⊢
  obtain ⟨hm,hS⟩ := surface_match h hs
  rw [hS]
  exact model_reverse h ha hp (hm ▸ hc)

end SteinerCount

