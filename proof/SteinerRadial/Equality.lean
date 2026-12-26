module

public import SteinerRadial.Exact

public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

variable {ι : Type*} [Fintype ι] {n : ι → E} {d : ι → ℝ} {H : ℝ}

/-- A protruding point yields a positive volume protrusion. Move slightly
toward zero to make all constraints strict while staying outside the ball. -/
theorem outside_pos (hH : 0 ≤ H) (hd : ∀ i, 0 < d i) (hc : IsCompact (body n d))
    (hout : ¬ body n d ⊆ Metric.closedBall 0 H) :
    0 < volume.real (body n d \ Metric.closedBall 0 H) := by
  obtain ⟨x,hx,hxb⟩ := Set.not_subset.mp hout
  have hg : H < ‖x‖ := by simpa [Metric.mem_closedBall] using hxb
  obtain ⟨u,hu,hu'⟩ := exists_between hg
  let r := u / ‖x‖
  have hp := hH.trans_lt hg
  have hr : 0 < r := div_pos (hH.trans_lt hu) hp
  have hr1 : r < 1 := (div_lt_one hp).mpr hu'
  let U := {z : E | ∀ i, inner ℝ (n i) z < d i} ∩ {z : E | H < ‖z‖}
  have ho : IsOpen U := by
    refine IsOpen.inter ?_ (isOpen_lt continuous_const continuous_norm)
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const
  have hm : r • x ∈ U := by
    constructor
    · intro i
      rw [inner_smul_right]
      exact (mul_le_mul_of_nonneg_left (hx i) hr.le).trans_lt
        (mul_lt_of_lt_one_left (hd i) hr1)
    · change H < ‖r • x‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,show r = u / ‖x‖ from rfl,
        div_mul_cancel₀ _ hp.ne']
      exact hu
  have hsub : U ⊆ body n d \ Metric.closedBall 0 H := by
    intro z hz
    refine ⟨fun i => (hz.1 i).le,?_⟩
    simpa [Metric.mem_closedBall] using hz.2
  exact ENNReal.toReal_pos ((ho.measure_pos volume ⟨_,hm⟩).trans_le (measure_mono hsub)).ne'
    (measure_ne_top_of_subset sdiff_subset hc.measure_lt_top.ne)

/-- For distinct normals, equality in the deficit inequality is precisely
containment of the whole comparison polyhedron in the closed ball. -/
theorem equality_iff (hH : 0 ≤ H) (hn : ∀ i, ‖n i‖ = 1) (hd : ∀ i, 0 < d i)
    (hc : IsCompact (body n d)) (hi : Function.Injective n) :
    4*Real.pi*H^3/3 = volume.real (body n d) + ∑ i, contribution n d H i ↔
      body n d ⊆ Metric.closedBall 0 H := by
  rw [← exact_deficit hH hn hd hc hi]
  constructor
  · intro he
    by_contra hout
    exact (lt_add_of_pos_right _ (outside_pos hH hd hc hout)).ne he
  · intro hs
    rw [Set.sdiff_eq_empty.mpr hs,measureReal_empty,add_zero]

end SteinerRadial

