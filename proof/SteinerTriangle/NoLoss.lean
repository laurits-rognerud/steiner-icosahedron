module

public import SteinerTriangle.Sharp

public section

open Set Filter MeasureTheory SteinerVolume SteinerPilot SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerTriangle

open SteinerSection

/-- A compact subset that meets the interior and has the entire area of a
convex compact region cannot omit even a boundary point. -/
theorem no_loss {P T : Set F} {b : ℝ} (hb : 0 < b) (hs : disk b ⊆ P)
    (hp : IsCompact P) (hc : IsCompact T) (hv : Convex ℝ T)
    (hsub : P ⊆ T) (hm : volume.real T ≤ volume.real P) : P = T := by
  have hne : P.Nonempty := ⟨0,hs (Metric.mem_closedBall_self hb.le)⟩
  have hin : (interior T).Nonempty := by
    have h : Metric.ball (0:F) b ⊆ T := Metric.ball_subset_closedBall.trans (hs.trans hsub)
    exact ⟨0,(Metric.isOpen_ball.subset_interior_iff.mpr h) (Metric.mem_ball_self hb)⟩
  have hlo : interior T ⊆ P := by
    intro x hx
    by_contra hh
    exact hm.not_gt (area_lt_of_gap hp hne hc hsub hh (mem_interior_iff_mem_nhds.mp hx))
  have h := closure_minimal hlo hp.isClosed
  rw [hv.closure_interior_eq_closure_of_nonempty_interior hin,hc.isClosed.closure_eq] at h
  exact Subset.antisymm hsub h

/-- A closed section within a triangle may in principle have extra cuts.
If the active radius reaches the circumradius, equality precludes any loss. -/
theorem tight_envelope {P T : Set F} {b H t : ℝ}
    (hb : 0 < b) (hH : 0 ≤ H) (ht : 0 < t) (hy : 2*b ≤ Y H t)
    (hp : IsCompact P) (hc : IsCompact T) (hv : Convex ℝ T)
    (hsub : P ⊆ T) (hm : volume.real T = volume.real (triangle b))
    (hdom : Dominated P (triangle b)) (hf : flux H t P = flux H t (triangle b)) :
    P = T := by
  have htri := triangle_compact hb.le
  have hs := hdom.contains hH ht hp htri hf hb (by linarith) (triangle_disk hb.le)
  apply no_loss hb hs hp hc hv hsub
  have hcut := cuts_closed hdom hH ht hp htri hf (by positivity : 0 < 2*b) hy
  rw [cutArea,cutArea,inter_eq_self_of_subset_left (triangle_outer hb.le)] at hcut
  rw [hm,← hcut]
  exact measureReal_mono inter_subset_left hp.measure_lt_top.ne

theorem outer_convex {ι : Type*} (n : ι → E) (b d : ι → ℝ) (i : ι) :
    Convex ℝ (outerFace n b d i) := by
  intro x hx y hy a c ha hc he j
  rw [inner_add_right,inner_smul_right,inner_smul_right]
  have hm := add_le_add (mul_le_mul_of_nonneg_left (hx j) ha)
    (mul_le_mul_of_nonneg_left (hy j) hc)
  rwa [← add_mul,he,one_mul] at hm

end SteinerTriangle

