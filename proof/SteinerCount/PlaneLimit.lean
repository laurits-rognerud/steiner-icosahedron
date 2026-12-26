module

public import SteinerTriangle

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

/-- Zero diagonal and strictly negative off-diagonal entries force a
three by three matrix to be nonsingular. -/
theorem matrix_three {a b c d e f s t u : ℝ}
    (ha : a < 0) (hb : b < 0) (hc : c < 0) (hd : d < 0) (he : e < 0) (hf : f < 0)
    (h1 : t*a + u*b = 0) (h2 : s*c + u*d = 0) (h3 : s*e + t*f = 0) :
    s = 0 ∧ t = 0 ∧ u = 0 := by
  have hdet : b*c*f+a*d*e < 0 := add_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hb hc) hf)
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg ha hd) he)
  have hs : s = 0 := by
    apply (mul_eq_zero.mp (show s*(b*c*f+a*d*e) = 0 by
      linear_combination -(d*f)*h1 + b*f*h2 + a*d*h3)).resolve_right hdet.ne
  rw [hs,zero_mul,zero_add] at h2 h3
  exact ⟨hs,(mul_eq_zero.mp h3).resolve_right hf.ne,(mul_eq_zero.mp h2).resolve_right hd.ne⟩

def combine (x y z : E) : (ℝ × ℝ × ℝ) →ₗ[ℝ] E where
  toFun p := p.1 • x + p.2.1 • y + p.2.2 • z
  map_add' p q := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' a p := by simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_smul,
    RingHom.id_apply,smul_add]

/-- In one level plane, three directions cannot each be tangent to one
constraint while pointing strictly inside both others. -/
theorem plane_limit {v x y z a b c : E} (hv : v ≠ 0)
    (hx : inner ℝ v x = 0) (hy : inner ℝ v y = 0) (hz : inner ℝ v z = 0)
    (hax : inner ℝ a x = 0) (hay : inner ℝ a y < 0) (haz : inner ℝ a z < 0)
    (hbx : inner ℝ b x < 0) (hby : inner ℝ b y = 0) (hbz : inner ℝ b z < 0)
    (hcx : inner ℝ c x < 0) (hcy : inner ℝ c y < 0) (hcz : inner ℝ c z = 0) : False := by
  have hker (p : ℝ × ℝ × ℝ) (hp : combine x y z p = 0) : p = 0 := by
    have h (w : E) : p.1 * inner ℝ w x + p.2.1 * inner ℝ w y + p.2.2 * inner ℝ w z = 0 := by
      rw [← inner_smul_right,← inner_smul_right,← inner_smul_right,← inner_add_right,
        ← inner_add_right]
      change inner ℝ w (combine x y z p) = 0
      rw [hp,inner_zero_right]
    have hh := matrix_three hay haz hbx hbz hcx hcy
      (by simpa only [hax,mul_zero,zero_add] using h a)
      (by simpa only [hby,mul_zero,add_zero] using h b)
      (by simpa only [hcz,mul_zero,add_zero] using h c)
    exact Prod.ext hh.1 (Prod.ext hh.2.1 hh.2.2)
  have hinj : Function.Injective (combine x y z) := by
    intro p q he
    exact sub_eq_zero.mp (hker (p-q) (by rw [map_sub,he,sub_self]))
  have hd : Module.finrank ℝ (ℝ × ℝ × ℝ) = Module.finrank ℝ E := by
    simp [Module.finrank_prod,E]
  obtain ⟨p,hp⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj v
  have hh : inner ℝ v (combine x y z p) = 0 := by
    change inner ℝ v (p.1 • x + p.2.1 • y + p.2.2 • z) = 0
    simp only [inner_add_right,inner_smul_right,hx,hy,hz,mul_zero,add_zero]
  rw [hp,real_inner_self_eq_norm_sq] at hh
  exact (pow_pos (norm_pos_iff.mpr hv) 2).ne' hh

end SteinerCount

