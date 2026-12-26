module

public import SteinerCount.ModelPoints
public import SteinerCount.HullBound

public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

open Steiner

variable {ι : Type*} {n : ι → E} {b : ι → ℝ} {X : Finset E} {o x y : E} {s : ℝ} {i : ι}

theorem tangent_sub (a x y : E) : tangent a (x-y) = tangent a x - tangent a y := by
  simp [tangent,SteinerVolume.split]

theorem tangent_sq {a : E} (ha : ‖a‖ = 1) (x : E) :
    ‖tangent a x‖^2 = ‖x‖^2 - (inner ℝ a x)^2 := by
  have hh := inner_split ha x x
  change inner ℝ x x = _ + inner ℝ (tangent a x) (tangent a x) at hh
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
  linarith only [hh]

theorem model_depth (h : Original n b) (hX : body n b = hull X) (hr : ModelPoints X o s)
    (i : ι) : s < b i - inner ℝ (n i) o := by
  obtain ⟨p,hp,hh⟩ := hr.support _ (h.unit i)
  rw [inner_sub_right] at hh
  linarith only [hh,generator_le (X := X) hX hp i]

theorem model_radius (h : Original n b) (hr : ModelPoints X o s)
    (hx : x ∈ onPlane X n b i) :
    ‖tangent (n i) (x-o)‖^2 = s^2*(1+gold^2) - (b i - inner ℝ (n i) o)^2 := by
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
  rw [tangent_sq (h.unit i),hr.radius _ hx,inner_sub_right,he]

/-- The long distances are impossible in a supporting plane. The
projection of the sphere onto the plane has radius less than s times gold. -/
theorem model_chord (h : Original n b) (hX : body n b = hull X) (hr : ModelPoints X o s)
    (hx : x ∈ onPlane X n b i) (hy : y ∈ onPlane X n b i) (hne : x ≠ y) :
    ‖tangent (n i) (x-o) - tangent (n i) (y-o)‖^2 = 4*s^2 := by
  have he : ‖tangent (n i) (x-o) - tangent (n i) (y-o)‖^2 = ‖x-y‖^2 := by
    rw [← tangent_sub,sub_sub_sub_cancel_right,tangent_sq (h.unit i),
      inner_sub_right,(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2]
    simp
  rw [he]
  rcases hr.distances x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne with ha|ha
  · exact ha
  have hs := (sq_lt_sq₀ hr.pos.le (hr.pos.trans (model_depth h hX hr i)).le).mpr
    (model_depth h hX hr i)
  have hp := sq_nonneg ‖tangent (n i) (x-o) + tangent (n i) (y-o)‖
  rw [norm_add_sq_real] at hp
  rw [norm_sub_sq_real] at he
  linarith only [hp,he,ha,hs,model_radius h hr hx,model_radius h hr hy]

end SteinerCount

