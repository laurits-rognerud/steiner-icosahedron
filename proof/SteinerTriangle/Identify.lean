module

public import SteinerTriangle.Leg

public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

theorem iso_model {b : ℝ} (hb : 0 < b) :
    iso (-2*b) b (Real.sqrt 3*b) = point ⁻¹' triangle b := by
  have hp : 0 < Real.sqrt 3 := by positivity
  have h₁ : -2*b < b := by linarith
  have h₂ : -(Real.sqrt 3*b) < Real.sqrt 3*b := by linarith [mul_pos hp hb]
  ext ⟨x,y⟩
  have hs : ratio (-2*b) b x * (Real.sqrt 3*b) = (x+2*b)/Real.sqrt 3 := by
    unfold ratio
    rw [show b - -2*b = 3*b by ring]
    field_simp
    linear_combination (x+2*b) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [mem_preimage,model_slice,iso,row_iff h₁ h₂]
  simp only [line,mul_zero,zero_add,mul_neg,hs]

theorem identify {a c w b m : ℝ} {S : Set Pt}
    (hp : 0 < m) (hb : 0 ≤ b) (hm : m = 3*Real.sqrt 3*b^2)
    (hq : eligible S m (a,c,w)) (hmin : ∀ p, eligible S m p → energy (a,c,w) ≤ energy p) :
    tent (a,c,w) = point ⁻¹' triangle b := by
  obtain ⟨h1,h2⟩ := leg hp hq hmin
  have ht := strict_params hq hp
  change a < c ∧ 0 < w at ht
  have hc : 0 < c := by linarith only [h1,ht.1]
  have hw : w = Real.sqrt 3*c := by
    apply (sq_eq_sq₀ ht.2.le (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by norm_num),h2]
  have hmass : (c-a)*w = 3*Real.sqrt 3*b^2 := hq.2.2.1.trans hm
  rw [h1,hw] at hmass
  have heq : c = b := by
    apply (sq_eq_sq₀ hc.le hb).mp
    apply mul_left_cancel₀ (show (3:ℝ)*Real.sqrt 3 ≠ 0 by positivity)
    linarith only [hmass]
  change iso a c w = _
  rw [h1,hw,heq,iso_model (heq ▸ hc)]

theorem optimal {A B C : Pt} {b : ℝ} (hp : 0 < volume.real (shape A B C))
    (hb : 0 ≤ b) (hm : volume.real (shape A B C) = 3*Real.sqrt 3*b^2) :
    ∀ r, volume (shape A B C ∩ ball2 r) ≤ volume ((point ⁻¹' triangle b) ∩ ball2 r) := by
  obtain ⟨p,hp'⟩ := initial A B C hp
  obtain ⟨⟨a,c,w⟩,hq,hmin⟩ := minimum hp'
  rw [← identify hp hb hm hq hmin]
  exact hq.2.2.2

end SteinerTriangle

