module

public import SteinerPilot.Plane
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
namespace SteinerVolume

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev F := EuclideanSpace ℝ (Fin 2)
abbrev B := WithLp 2 (ℝ × F)


open scoped RealInnerProductSpace

def baseFrame : E ≃ₗᵢ[ℝ] B :=
  let hd : Module.finrank ℝ B = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × F)).finrank_eq, Module.finrank_prod]
    simp [F]
  ((stdOrthonormalBasis ℝ B).reindex (finCongr hd)).repr.symm

def axis : B := WithLp.toLp 2 ((1:ℝ),(0:F))

/-- Choose an orthonormal coordinate system with normal as first axis. -/
def rot (n : E) : E ≃ₗᵢ[ℝ] B :=
  baseFrame.trans (ℝ ∙ (baseFrame n - axis))ᗮ.reflection

private theorem rot_normal {n : E} (hn : ‖n‖ = 1) : rot n n = axis := by
  apply Submodule.reflection_sub
  rw [baseFrame.norm_map, hn]
  simp [axis, WithLp.norm_toLp_fst]

def split (n x : E) : ℝ × F := (rot n x).ofLp
def join (n : E) (p : ℝ × F) : E := (rot n).symm (WithLp.toLp 2 p)
def tangent (n m : E) : F := (split n m).2

@[simp] theorem split_join (n : E) (p : ℝ × F) : split n (join n p) = p := by
  simp [split,join]

@[simp] theorem join_split (n x : E) : join n (split n x) = x := by
  simp [split,join]

@[fun_prop] theorem split_cont (n : E) : Continuous (split n) :=
  (WithLp.prod_continuous_ofLp 2 ℝ F).comp (rot n).continuous

@[fun_prop] theorem join_cont (n : E) : Continuous (join n) :=
  (rot n).symm.continuous.comp (WithLp.prod_continuous_toLp 2 ℝ F)

theorem join_preserving (n : E) : MeasurePreserving (join n) :=
  (rot n).symm.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ F)

theorem normal_coord {n : E} (hn : ‖n‖ = 1) (x : E) :
    (split n x).1 = inner ℝ n x := by
  rw [← (rot n).inner_map_map, rot_normal hn, WithLp.prod_inner_apply]
  simp [axis,split]

theorem self_join {n : E} (hn : ‖n‖ = 1) (p : ℝ × F) :
    inner ℝ n (join n p) = p.1 := by
  rw [← normal_coord hn, split_join]

theorem inner_split {n : E} (hn : ‖n‖ = 1) (m x : E) :
    inner ℝ m x = inner ℝ n m * inner ℝ n x + inner ℝ (tangent n m) (split n x).2 := by
  rw [← normal_coord hn, ← normal_coord hn, ← (rot n).inner_map_map m x,
    WithLp.prod_inner_apply,Real.inner_apply]
  rfl

theorem inner_join {n : E} (hn : ‖n‖ = 1) (m : E) (s : ℝ) (z : F) :
    inner ℝ m (join n (s,z)) = inner ℝ n m * s + inner ℝ (tangent n m) z := by
  rw [inner_split hn m, self_join hn, split_join]

theorem sine_sq {n m : E} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) :
    ‖tangent n m‖ ^ 2 = 1 - (inner ℝ n m) ^ 2 := by
  have h := inner_split hn m m
  change inner ℝ m m = _ + inner ℝ (tangent n m) (tangent n m) at h
  rw [real_inner_self_eq_norm_sq, hm, real_inner_self_eq_norm_sq] at h
  linarith

theorem plane_isometry (n : E) (s : ℝ) : Isometry (fun z : F => join n (s,z)) := by
  rw [isometry_iff_dist_eq]
  intro z w
  dsimp only [join]
  rw [(rot n).symm.isometry.dist_eq, dist_eq_norm, dist_eq_norm]
  change ‖WithLp.toLp 2 ((s,z) - (s,w))‖ = ‖z - w‖
  simp [Prod.mk_sub_mk, WithLp.norm_toLp_snd]

theorem plane_range {n : E} (hn : ‖n‖ = 1) (s : ℝ) :
    range (fun z : F => join n (s,z)) = {x | inner ℝ n x = s} := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact self_join hn (s,z)
  · intro hx
    exact ⟨(split n x).2, by
      rw [← (show inner ℝ n x = s from hx), ← normal_coord hn]
      exact join_split n x⟩

end SteinerVolume
