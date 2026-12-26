module

public import SteinerRadial.Geometry
public import SteinerVolume.Body

public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

variable {ι : Type*} [Fintype ι] {n : ι → E} {d : ι → ℝ} {x : E}

/-- Choose any maximizer of the normalized linear constraints. This
works even when the ray meets several planes at its first contact. -/
theorem first_hit (hd : ∀ i, 0 < d i) (hx : x ∉ body n d) :
    ∃ i, ∃ r : ℝ, 1 < r ∧ r⁻¹ • x ∈ body n d ∧
      inner ℝ (n i) (r⁻¹ • x) = d i := by
  obtain ⟨j,hj⟩ := not_forall.mp hx
  let f (i : ι) := inner ℝ (n i) x / d i
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ f ⟨j,Finset.mem_univ j⟩
  have hr : 1 < f i := ((one_lt_div (hd j)).mpr (not_le.mp hj)).trans_le
    (hi j (Finset.mem_univ _))
  have hp := zero_lt_one.trans hr
  refine ⟨i,f i,hr,?_,?_⟩
  · intro k
    rw [inner_smul_right,inv_mul_le_iff₀ hp]
    exact (div_le_iff₀ (hd k)).mp (hi k (Finset.mem_univ _))
  · rw [inner_smul_right,inv_mul_eq_div,div_eq_iff hp.ne',mul_comm (d i)]
    exact (div_mul_cancel₀ (inner ℝ (n i) x) (hd i).ne').symm

theorem radial_cover (H : ℝ) (hn : ∀ i, ‖n i‖ = 1) (hd : ∀ i, 0 < d i) :
    Metric.closedBall (0:E) H \ body n d ⊆
      ⋃ i, sector (n i) H (d i) (face n d i) := by
  intro x hx
  obtain ⟨i,r,hr,hm,he⟩ := first_hit hd hx.2
  have hplane : r⁻¹ • x ∈ range (fun y => SteinerVolume.join (n i) (d i,y)) := by
    rw [plane_range (hn i)]
    exact he
  obtain ⟨y,hy⟩ := hplane
  change SteinerVolume.join (n i) (d i,y) = r⁻¹ • x at hy
  have hface : y ∈ face n d i := by
    change SteinerVolume.join (n i) (d i,y) ∈ body n d
    rwa [hy]
  have hr0 : 0 < r := zero_lt_one.trans hr
  refine mem_iUnion.mpr ⟨i,in_sector (hd i) hface hr.le ?_ ?_⟩
  · rw [hy,smul_inv_smul₀ hr0.ne']
  · simpa [Metric.mem_closedBall] using hx.1

end SteinerRadial

