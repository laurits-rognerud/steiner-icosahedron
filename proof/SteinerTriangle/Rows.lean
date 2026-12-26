module

public import SteinerTriangle.Shape

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

def ratio (a c x : ℝ) := (x-a)/(c-a)
def line (e l t : ℝ) := (1-t)*e+t*l

theorem row_iff {a c e l u x y : ℝ} (hac : a < c) (hlu : l < u) :
    (x,y) ∈ plate a c e l u ↔ x ∈ Icc a c ∧
    y ∈ Icc (line e l (ratio a c x)) (line e u (ratio a c x)) := by
  rw [plate,shape_mem]
  have hp := sub_pos.mpr hac
  have hq := sub_pos.mpr hlu
  constructor
  · rintro ⟨i,j,k,hi,hj,hk,hs,he⟩
    change (i*a+j*c+k*c,i*e+j*l+k*u) = (x,y) at he
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    have h : ratio a c x = j+k := by
      rw [ratio,div_eq_iff hp.ne']
      linear_combination -he₁ + a*hs
    rw [h,mem_Icc,mem_Icc,line,line]
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · linarith only [he₁,mul_nonneg (add_nonneg hj hk) hp.le,congrArg (fun p => p*a) hs]
    · linarith only [he₁,mul_nonneg hi hp.le,congrArg (fun p => p*c) hs]
    · linarith only [he₂,mul_nonneg hk hq.le,congrArg (fun p => p*e) hs]
    · linarith only [he₂,mul_nonneg hj hq.le,congrArg (fun p => p*e) hs]
  · rintro ⟨⟨hx,hx'⟩,hy,hy'⟩
    let t := ratio a c x
    let k := (y-line e l t)/(u-l)
    have ht : t ≤ 1 := (div_le_one hp).mpr (by linarith)
    have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr hy) hq.le
    have he : k*(u-l) = y-((1-t)*e+t*l) := div_mul_cancel₀ _ hq.ne'
    have hle : k ≤ t := by
      change y ≤ (1-t)*e+t*u at hy'
      exact (div_le_iff₀ hq).mpr (by unfold line; linarith only [hy'])
    refine ⟨1-t,t-k,k,sub_nonneg.mpr ht,sub_nonneg.mpr hle,hk,by ring,?_⟩
    have ht' : t*(c-a) = x-a := div_mul_cancel₀ _ hp.ne'
    change ((1-t)*a+(t-k)*c+k*c,(1-t)*e+(t-k)*l+k*u) = (x,y)
    exact Prod.ext (by dsimp; linarith only [ht']) (by dsimp; linarith only [he])

theorem row_out {a c e l u : ℝ} (hac : a < c) (hlu : l < u)
    {x : ℝ} (hx : x ∉ Icc a c) : Prod.mk x ⁻¹' plate a c e l u = ∅ :=
  eq_empty_of_forall_notMem fun _ hy => hx ((row_iff hac hlu).mp hy).1

theorem row_in {a c e l u : ℝ} (hac : a < c) (hlu : l < u)
    {x : ℝ} (hx : x ∈ Icc a c) :
    Prod.mk x ⁻¹' plate a c e l u =
      Icc (line e l (ratio a c x)) (line e u (ratio a c x)) := by
  ext y
  rw [mem_preimage,row_iff hac hlu,and_iff_right hx]

end SteinerTriangle

