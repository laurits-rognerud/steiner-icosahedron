module

public import SteinerRigid.Tips

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerRigid
open Steiner SteinerSpread SteinerCount SteinerTriangle SteinerPilot

variable {ι : Type*} {n : ι → E} {b : ι → ℝ} {i j : ι} {x y z : E}

def panel (n : ι → E) (b : ι → ℝ) (i : ι) : Set E :=
  {u | u ∈ body n b ∧ inner ℝ (n i) u = b i}

def shell (n : ι → E) (i : ι) (x : E) : Prop :=
  x ∈ panel n 1 i ∧ ‖x‖^2 = R^2

def Triple (n : ι → E) (i : ι) (x y z : E) : Prop :=
  shell n i x ∧ shell n i y ∧ shell n i z ∧
    x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ x + y + z = (3:ℝ) • n i

theorem Triple.swap (h : Triple n i x y z) : Triple n i y x z := by
  obtain ⟨hx,hy,hz,h1,h2,h3,h4⟩ := h
  exact ⟨hy,hx,hz,h1.symm,h3.symm,h2.symm,by rw [add_comm y,h4]⟩

theorem Triple.turn (h : Triple n i x y z) : Triple n i y z x := by
  obtain ⟨hx,hy,hz,h1,h2,h3,h4⟩ := h
  exact ⟨hy,hz,hx,h2,h3,h1,by rw [add_comm,← add_assoc,h4]⟩

theorem coords_ext (hn : ‖n i‖ = 1) (hh : inner ℝ (n i) x = inner ℝ (n i) y)
    (ht : tangent (n i) x = tangent (n i) y) : x = y := by
  have he : SteinerVolume.split (n i) x = SteinerVolume.split (n i) y :=
    Prod.ext (by rw [normal_coord hn,normal_coord hn,hh]) ht
  simpa only [join_split] using congrArg (SteinerVolume.join (n i)) he

theorem own_tangent {a : E} (ha : ‖a‖ = 1) : tangent a a = 0 := by
  have hh := sine_sq ha ha
  rw [real_inner_self_eq_norm_sq,ha] at hh
  exact norm_eq_zero.mp (by nlinarith only [hh])

theorem from_chart (hn : ‖n i‖ = 1) (hs : inner ℝ (n i) x = b i) :
    SteinerVolume.join (n i) (b i,tangent (n i) x) = x := by
  rw [← hs,← normal_coord hn,tangent]
  exact join_split _ _

theorem panel_iff (hn : ‖n i‖ = 1) :
    x ∈ panel n b i ↔ inner ℝ (n i) x = b i ∧ tangent (n i) x ∈ face n b i := by
  unfold panel face
  simp only [mem_ofPred_eq]
  exact ⟨fun h => ⟨h.2,by rw [from_chart hn h.2]; exact h.1⟩,
    fun h => ⟨by rw [← from_chart hn h.1]; exact h.2,h.1⟩⟩

theorem shell_iff (hn : ‖n i‖ = 1) :
    shell n i x ↔ inner ℝ (n i) x = 1 ∧ tangent (n i) x ∈ face n 1 i ∧
      ‖tangent (n i) x‖^2 = 4*r^2 := by
  have he : R^2 = 1+4*r^2 := Real.sq_sqrt (by positivity)
  rw [shell,panel_iff hn,tangent_sq hn,Pi.one_apply]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩
    exact ⟨h1,h2,by rw [h1,h3,he]; ring⟩
  · rintro ⟨h1,h2,h3⟩
    rw [h1] at h3
    exact ⟨⟨h1,h2⟩,by linarith only [he,h3]⟩

theorem complete_pair (hn : ‖n i‖ = 1) (hc : Centered (face n 1 i) r)
    (hx : shell n i x) (hy : shell n i y) (hne : x ≠ y) :
    Triple n i x y ((3:ℝ) • n i - (x+y)) ∧
    ‖x+y‖^2 = 4*(1+r^2) ∧
    ∀ u ∈ face n 1 i, inner ℝ (tangent (n i) x+tangent (n i) y) u ≤ 2*r^2 := by
  obtain ⟨h1,h2,h3⟩ := (shell_iff hn).mp hx
  obtain ⟨k1,k2,k3⟩ := (shell_iff hn).mp hy
  obtain ⟨U,hU⟩ := hc
  rw [hU] at h2 k2
  let v := tangent (n i) x + tangent (n i) y
  have ht := third_corner (x := U (tangent (n i) x)) (y := U (tangent (n i) y))
    h2 k2 (by rw [U.norm_map,h3]) (by rw [U.norm_map,k3])
    (fun he => hne (coords_ext hn (h1.trans k1.symm) (U.injective he)))
  let z := (3:ℝ) • n i - (x+y)
  have hz : tangent (n i) z = -v := by
    rw [show z = (3:ℝ) • n i - (x+y) from rfl,tangent_sub]
    have hsm : tangent (n i) ((3:ℝ) • n i) = (3:ℝ) • tangent (n i) (n i) := by
      simp [tangent,SteinerVolume.split]
    rw [hsm,own_tangent hn,smul_zero,zero_sub]
    simp [v,tangent,SteinerVolume.split]
  have hs : ‖v‖^2 = 4*r^2 := by
    have hh := ht.2.1
    rw [norm_neg,← map_add,U.norm_map] at hh
    exact hh
  have htx : inner ℝ (n i) z = 1 := by
    rw [show z = (3:ℝ) • n i - (x+y) from rfl,inner_sub_right,inner_smul_right,
      inner_add_right,h1,k1,real_inner_self_eq_norm_sq,hn]; norm_num
  have hsh : shell n i z := by
    apply (shell_iff hn).mpr
    rw [hU,hz,mem_preimage,map_neg,show U v = _ from map_add U _ _,norm_neg]
    exact ⟨htx,ht.1,hs⟩
  have hnz (a c : F) (ha : ‖a‖^2 = 4*r^2) (hc : ‖c‖^2 = 4*r^2)
      (he : a+c = -a) : False := by
    have hcc : c = -(2:ℝ) • a := by
      rw [neg_smul,two_smul]
      calc
        c = (a+c)-a := by abel
        _ = _ := by rw [he]; abel
    rw [hcc,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num),mul_pow,ha] at hc
    nlinarith only [hc,rp]
  have hg : ‖x+y‖^2 = 4*(1+r^2) := by
    have hh := tangent_sq hn (x+y)
    rw [inner_add_right,h1,k1] at hh
    rw [show tangent (n i) (x+y) = v by simp [v,tangent,SteinerVolume.split]] at hh
    linarith only [hh,hs]
  refine ⟨⟨hx,hy,hsh,hne,?_,?_,by abel⟩,hg,?_⟩
  · intro he
    apply hnz _ _ k3 h3
    rw [add_comm]
    change v = -tangent (n i) y
    rw [he,hz,neg_neg]
  · intro he
    apply hnz _ _ h3 k3
    change v = -tangent (n i) x
    rw [← he,hz,neg_neg]
  · intro u hu
    rw [hU] at hu
    have he := ht.2.2 (U u) hu
    rw [inner_neg_left,← map_add,U.inner_map_map] at he
    linarith only [he]

end SteinerRigid

