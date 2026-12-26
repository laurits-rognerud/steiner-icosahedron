module

public import SteinerRigid.Align

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRigid
open Steiner SteinerSpread SteinerCount SteinerTriangle SteinerPilot

def pA := xyz 0 1 gold
def pB := xyz 1 gold 0
def pC := xyz gold 0 1
def pD := xyz 0 1 (-gold)
def pE := xyz 1 (-gold) 0
def pF := xyz (-gold) 0 1
def pG := xyz 0 (-1) gold
def pH := xyz (-1) gold 0
def pI := xyz gold 0 (-1)
def pJ := xyz 0 (-1) (-gold)
def pK := xyz (-1) (-gold) 0
def pL := xyz (-gold) 0 (-1)

def size : ℝ := Real.sqrt 3*r
theorem size_pos : 0 < size := mul_pos (by positivity) rp
theorem gold_r : gold = 2-r := by unfold gold r; ring
theorem size_sq : size^2 = 3*r^2 := by rw [size,mul_pow,Real.sq_sqrt (by norm_num)]

theorem model_size {a x : E} (ha : a ∈ icoVertices) (hx : ‖x‖^2 = R^2) :
    ‖size • a‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_smul,Real.norm_eq_abs]
  rw [mul_pow,sq_abs,size_sq,ico_norm ha,hx,gold_sq,gold_r]
  have hr : R^2 = 1+4*r^2 := Real.sq_sqrt (by positivity)
  rw [hr]
  linear_combination (-3*r-1)*r_eq

theorem model_dot {x y : E} (h : inner ℝ x y = gold) :
    inner ℝ (size • x) (size • y) = 1-2*r^2 := by
  rw [real_inner_smul_left,inner_smul_right,h,← mul_assoc,← sq,size_sq,gold_r]
  linear_combination (-3*r-1)*r_eq

def modelMap (U : E ≃ₗᵢ[ℝ] E) (p : E) := U (size • p)

theorem face_fit {ι : Type*} {n : ι → E} {b : ι → ℝ} {k : ℝ} (h : FrameData n b k)
    (i : ι) : ∃ u U, Step n b k u (modelMap U pA) (modelMap U pB) (modelMap U pC) := by
  obtain ⟨x,y,z,ht⟩ := initial h i
  have ha : pA ∈ icoVertices := ⟨1,1,Or.inl rfl,Or.inl rfl,Or.inl (by rw [one_mul];rfl)⟩
  have hb : pB ∈ icoVertices := ⟨1,1,Or.inl rfl,Or.inl rfl,Or.inr (Or.inl (by rw [one_mul];rfl))⟩
  have hc : pC ∈ icoVertices := ⟨1,1,Or.inl rfl,Or.inl rfl,Or.inr (Or.inr (by rw [one_mul];rfl))⟩
  have h1 : inner ℝ pB pA = gold := by rw [pB,xyz_dot];simp [pA,xyz]
  have h2 : inner ℝ pC pA = gold := by rw [pC,xyz_dot];simp [pA,xyz]
  have h3 : inner ℝ pC pB = gold := by rw [pC,xyz_dot];simp [pB,xyz]
  obtain ⟨hx,hy,hz,hxy,hyz,hzx,hsum⟩ := ht
  obtain ⟨U,ha',hb',hc'⟩ := gram_match (model_size ha hx.2) (model_size hb hy.2)
    (model_size hc hz.2) ((model_dot h1).trans (shell_dot h hy hx hxy.symm).symm)
    ((model_dot h2).trans (shell_dot h hz hx hzx).symm)
    ((model_dot h3).trans (shell_dot h hz hy hyz.symm).symm)
  obtain ⟨u,hu⟩ := matching h i
  refine ⟨u,U,i,hu,?_⟩
  unfold modelMap
  rw [ha',hb',hc']
  exact ⟨hx,hy,hz,hxy,hyz,hzx,hsum⟩

end SteinerRigid

