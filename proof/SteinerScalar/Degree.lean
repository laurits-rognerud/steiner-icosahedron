module

public import SteinerScalar.Cell

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

variable {ι : Type*} {m : ℕ}

/-- A coordinate is labelled 0 on the low side and 1 on the high side. -/
def Opposite (m : ℕ) (f : ι → Grid ι → ℤ) : Prop :=
  ∀ i x, (x i = 0 → f i x = 0) ∧ (x i = m → f i x = 1)

/-- The full oriented sum is exactly one in every dimension. -/
theorem degree_one {f : ι → Grid ι → ℤ} (hf : Opposite m f)
    (l : List ι) (hd : l.Nodup) (x : Grid ι) (hx : ∀ j ∈ l, x j = 0) :
    total m l x (weight f l l) = 1 := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hd
    have h0 := hx i (by simp)
    have hm : move x i m i = m := by simp [h0]
    let p : Form ι := fun a y => f i y * weight f l a y
    have hu : total m l (move x i m) (p l) = 1 := by
      rw [total_face m l (move x i m) i hi (p l) (weight f l l) (fun z hz => by
        dsimp only [p]
        rw [(hf i z).2 (hz.trans hm), one_mul])]
      refine ih hl _ ?_
      intro j hj
      have hn : j ≠ i := by rintro rfl; contradiction
      rw [move_off hn]
      exact hx j (by simp [hj])
    have hb : total m l x (p l) = 0 := by
      rw [total_face m l x i hi (p l) (fun _ => 0) (fun z hz => by
        dsimp only [p]
        rw [(hf i z).1 (hz.trans h0),zero_mul]),total_zero]
    have hs : (∑ k ∈ Finset.range m,
        total m l (move x i k) (delta (fun a => p (i :: a)) l)) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      refine total_closed _ _ _ _ hl ?_ ?_
      · intro j hj
        have hn : j ≠ i := by rintro rfl; contradiction
        rw [move_off hn]
        exact hx j (by simp [hj])
      intro j hj a ha hn y hy
      have hne : j ≠ i := by rintro rfl; contradiction
      have had := hd.sublist (List.Sublist.cons_cons i ha)
      have hw : weight f l (i :: a) y = 0 := by
        apply weight_constant f had hj (f j y)
        intro z hz
        have he := (hz j).2.2 (by simp [hne,hn])
        rcases hy with hy|hy
        · rw [(hf j z).1 (he.trans hy),(hf j y).1 hy]
        · rw [(hf j z).2 (he.trans hy),(hf j y).2 hy]
      exact mul_eq_zero_of_right _ hw
    change total m (i :: l) x (delta p (i :: l)) = 1
    rw [total_delta,hu,hb,hs]
    norm_num

theorem total_witness (m : ℕ) (l : List ι) (hd : l.Nodup) (x : Grid ι)
    (hx : ∀ i ∈ l, x i = 0) (f : Grid ι → ℤ) (hne : total m l x f ≠ 0) :
    ∃ y, f y ≠ 0 ∧ (∀ i ∈ l, y i < m) ∧ ∀ i ∉ l, y i = x i := by
  induction l generalizing x with
  | nil => exact ⟨x,hne,by simp,by simp⟩
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hd
    rw [total] at hne
    obtain ⟨k,hk,hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨y,hy,hyl,hyn⟩ := ih hl (move x i k) (by
      intro j hj
      have hn : j ≠ i := by rintro rfl; contradiction
      rw [move_off hn]
      exact hx _ (by simp [hj])) hne'
    refine ⟨y,hy,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · rw [hyn _ hi,move_at,hx _ (by simp),zero_add]
        exact Finset.mem_range.mp hk
      · exact hyl _ hj
    · intro j hj
      simp only [List.mem_cons,not_or] at hj
      exact (hyn _ hj.2).trans (move_off hj.1 _ _)

/-- Discrete cube lemma, with no need to pick a triangulation. -/
theorem changing_cell [Fintype ι] {f : ι → Grid ι → ℤ} (hf : Opposite m f) :
    ∃ x : Grid ι, (∀ i, x i < m) ∧ ∀ j, ∃ y : Grid ι,
      (∀ i, x i ≤ y i ∧ y i ≤ x i + 1) ∧ f j y ≠ f j x := by
  let l := (Finset.univ : Finset ι).toList
  have hl : ∀ i, i ∈ l := by simp [l]
  have hd : l.Nodup := Finset.nodup_toList _
  have h0 : ∀ j ∈ l, (0 : Grid ι) j = 0 := by simp
  obtain ⟨x,hx,hm,_⟩ := total_witness m l hd 0 h0 (weight f l l)
    (by rw [degree_one hf l hd 0 h0]; norm_num)
  refine ⟨x,fun i => hm i (hl i),fun j => ?_⟩
  by_contra! hn
  exact hx (weight_constant f hd (hl j) (f j x) (fun y hy =>
    hn y fun i => ⟨(hy i).1,(hy i).2.1⟩))

end SteinerScalar

