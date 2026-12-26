module

public import SteinerRadial.Disk
public import SteinerRadial.Geometry
public import SteinerRadial.Fubini

public section

open Set Filter MeasureTheory SteinerVolume
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRadial

variable {H t : ℝ} {n : E} {D : Set F}

/-- Rays from the whole disk reaching the sphere form the ordinary spherical cap. -/
theorem disk_sector (hn : ‖n‖ = 1) (ht : 0 < t) (H : ℝ) :
    sector n H t (disk (Y H t)) = SteinerSpread.capSet n H t := by
  ext x
  rw [sector_iff ht]
  constructor
  · rintro ⟨hx,y,_,r,hr,rfl⟩
    refine ⟨by simpa [Metric.mem_closedBall] using hx,?_⟩
    change t ≤ inner ℝ n (r • SteinerVolume.join n (t,y))
    rw [inner_smul_right,self_join hn]
    exact le_mul_of_one_le_left ht.le hr
  · rintro ⟨hx,h⟩
    have hx' : ‖x‖ ≤ H := by simpa [Metric.mem_closedBall] using hx
    change t ≤ inner ℝ n x at h
    let r := inner ℝ n x / t
    have hr : 1 ≤ r := (one_le_div ht).mpr h
    have hp := zero_lt_one.trans_le hr
    have hp' : r⁻¹ • x ∈ range (fun y => SteinerVolume.join n (t,y)) := by
      rw [plane_range hn]
      change inner ℝ n (r⁻¹ • x) = t
      rw [inner_smul_right,inv_mul_eq_div,div_eq_iff hp.ne',mul_comm t]
      exact (div_mul_cancel₀ _ ht.ne').symm
    obtain ⟨y,hy⟩ := hp'
    change SteinerVolume.join n (t,y) = r⁻¹ • x at hy
    have he : x = r • SteinerVolume.join n (t,y) := by
      rw [hy,smul_inv_smul₀ hp.ne']
    refine ⟨hx',y,disk_mem.mpr ?_,r,hr,he⟩
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hp,norm_eq] at hx'
    have hy' := (le_mul_of_one_le_left (depth_pos ht y).le hr).trans hx'
    have hs := pow_le_pow_left₀ (depth_pos ht y).le hy' 2
    rw [depth_sq] at hs
    exact Real.le_sqrt_of_sq_le (by linarith)

theorem full_disk_value (ht : 0 < t) (hH : t ≤ H) :
    diskG H t (Y H t) = SteinerSpread.capVol H t := by
  let n : E := EuclideanSpace.single (0 : Fin 3) (1:ℝ)
  have hn : ‖n‖ = 1 := by simp [n]
  rw [diskG,← sector_volume n (ht.le.trans hH) ht (disk_compact _),disk_sector hn ht,
    SteinerSpread.cap_formula hn ht.le hH]

theorem saturated (ht : 0 < t) (hH : t ≤ H) (hD : disk (Y H t) ⊆ D) :
    flux H t D = SteinerSpread.capVol H t := by
  have h0 := ht.le.trans hH
  rw [← full_disk_value ht hH,diskG,flux_full h0 ht hD,flux_full h0 ht Subset.rfl]

end SteinerRadial

