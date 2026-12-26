module

public import SteinerPilot.Variation

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace SteinerPilot.CornerTest

def N : Fin 5 → Pt := ![(1,0), (0,1), (-1,0), (0,-1), (3/5,4/5)]
def B : Fin 5 → ℝ := ![1, 1, 1, 1, 7/5]

theorem unit_normals : ∀ i, unitN (N i) := by
  intro i; fin_cases i <;> norm_num [unitN, N]

theorem square : polygon N B = Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  ext p
  simp only [polygon, mem_ofPred_eq, mem_prod, mem_Icc]
  constructor
  · intro h
    have hr := h 0
    have hu := h 1
    have hl := h 2
    have hd := h 3
    norm_num [proj, N, B] at hr hu hl hd
    exact ⟨⟨by linarith, hr⟩, by linarith, hu⟩
  · rintro ⟨⟨hl,hr⟩,hd,hu⟩ i
    fin_cases i <;> norm_num [N, B, proj] <;> linarith

theorem distinct : Separate N B := by
  intro i j hij p hp q hq
  obtain ⟨hp₁,hp₂⟩ := hp
  obtain ⟨hq₁,hq₂⟩ := hq
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals
    norm_num [N,B,proj] at hp₁ hp₂ hq₁ hq₂
    ext <;> linarith

theorem edge (i : Fin 5) (hi : i ≠ 4) :
    edgeSet N B i = Icc (-1 : ℝ) 1 := by
  ext z
  simp only [edgeSet, mem_ofPred_eq, square, mem_prod, mem_Icc]
  fin_cases i <;> try exact (hi rfl).elim
  all_goals
    norm_num [N,B,chart]
  all_goals constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

theorem vertex : edgeSet N B 4 = {(-1/5 : ℝ)} := by
  ext z
  simp only [edgeSet, mem_ofPred_eq, square, mem_prod, mem_Icc, mem_singleton_iff]
  norm_num [N,B,chart]
  constructor
  · rintro ⟨⟨_,h⟩,_,k⟩; linarith
  · rintro rfl; norm_num

theorem corner_deriv (v : Fin 5 → ℝ) :
    HasDerivAt (fun t => volume.real (polygon N (fun i => B i + t * v i)))
      (2 * (v 0 + v 1 + v 2 + v 3)) 0 := by
  have hc : IsCompact (polygon N B) := by
    rw [square]
    exact isCompact_Icc.prod isCompact_Icc
  have hi : ∃ o, ∀ j, proj (N j) o < B j := by
    refine ⟨(0,0), ?_⟩
    intro j; fin_cases j <;> norm_num [proj,N,B]
  have len (j : Fin 5) (hj : j ≠ 4) : lengthAt N B j = 2 := by
    rw [lengthAt, edge j hj, Real.volume_real_Icc]; norm_num
  have h0 : lengthAt N B 4 = 0 := vertex_zero (by rw [vertex]; exact subsingleton_singleton)
  have hd := polygon_deriv v unit_normals hc hi distinct
  have he : ∑ i, v i * lengthAt N B i = 2 * (v 0 + v 1 + v 2 + v 3) := by
    simp [Fin.sum_univ_succ, len 0 (by decide), len 1 (by decide), len 2 (by decide),
      len 3 (by decide), h0]
    ring
  rwa [he] at hd

/-- At positive times the diagonal really removes the old vertex. -/
theorem switches (t : ℝ) :
    ((1,1) : Pt) ∈ polygon N (fun i => B i + t * (if i = 4 then -1 else 0)) ↔ t ≤ 0 := by
  constructor
  · intro h
    have ha := h 4
    norm_num [N,B,proj] at ha
    linarith
  · intro h i
    fin_cases i <;> norm_num [N,B,proj] 
    linarith

end SteinerPilot.CornerTest
