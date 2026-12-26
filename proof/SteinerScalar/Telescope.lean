module

public import SteinerScalar.Boundary

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

variable {ι : Type*}

/-- Sum a function of the lower corner over the elementary cells of
a box with side length m in exactly the listed directions. -/
def total (m : ℕ) : List ι → Grid ι → (Grid ι → ℤ) → ℤ
  | [], x, f => f x
  | i :: l, x, f => ∑ k ∈ Finset.range m, total m l (move x i k) f

theorem total_shift (m : ℕ) (l : List ι) (x : Grid ι) (i : ι) (k : ℕ) (f : Grid ι → ℤ) :
    total m l x (fun y => f (move y i k)) = total m l (move x i k) f := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    rw [total,total]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih,move_comm x j i]

theorem total_sub (m : ℕ) (l : List ι) (x : Grid ι) (f g : Grid ι → ℤ) :
    total m l x (fun y => f y - g y) = total m l x f - total m l x g := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    simp only [total,ih,Finset.sum_sub_distrib]

/-- The first pair of opposite faces telescopes. The remaining
directions retain their relative order, with the opposite sign. -/
theorem total_delta (m : ℕ) (i : ι) (l : List ι) (x : Grid ι) (p : Form ι) :
    total m (i :: l) x (delta p (i :: l)) =
      total m l (move x i m) (p l) - total m l x (p l) -
        ∑ k ∈ Finset.range m, total m l (move x i k) (delta (fun a => p (i :: a)) l) := by
  have h : delta p (i :: l) = fun y =>
      (p l (move y i 1) - p l y) - delta (fun a => p (i :: a)) l y := by
    funext y
    rw [delta]
  rw [h,total]
  simp only [total_sub,total_shift,move_add,Finset.sum_sub_distrib
    (f := fun k => total m l (move x i (k+1)) (p l) - total m l (move x i k) (p l))]
  have ht := Finset.sum_range_sub (fun k => total m l (move x i k) (p l)) m
  simp only [move_zero] at ht
  rw [ht]

theorem total_face (m : ℕ) (l : List ι) (x : Grid ι) (i : ι)
    (hi : i ∉ l) (f g : Grid ι → ℤ) (h : ∀ y, y i = x i → f y = g y) :
    total m l x f = total m l x g := by
  induction l generalizing x with
  | nil => exact h x rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at hi
    rw [total,total]
    apply Finset.sum_congr rfl
    intro k _
    exact ih _ hi.2 fun y hy => h _ (hy.trans (move_off hi.1 _ _))

@[simp] theorem total_zero (m : ℕ) (l : List ι) (x : Grid ι) :
    total m l x (fun _ => 0) = 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih => simp [total,ih]

/-- If the lower-dimensional coefficients vanish on every outside
face, the sum of their signed differences vanishes on the box. -/
theorem total_closed (m : ℕ) (l : List ι) (x : Grid ι) (p : Form ι)
    (hd : l.Nodup) (hx : ∀ j ∈ l, x j = 0)
    (hz : ∀ j ∈ l, ∀ a : List ι, a.Sublist l → j ∉ a → ∀ y : Grid ι, y j = 0 ∨ y j = m → p a y = 0) :
    total m l x (delta p l) = 0 := by
  induction l generalizing x p with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hd
    have h0 := hx i (by simp)
    have edge (y : Grid ι) (hy : y i = 0 ∨ y i = m) : total m l y (p l) = 0 := by
      rw [total_face m l y i hi (p l) (fun _ => 0) (fun z he =>
        hz i (by simp) l (List.Sublist.cons i (List.Sublist.refl _)) hi z (by rw [he]; exact hy)),total_zero]
    rw [total_delta,edge _ (Or.inr (by simp [h0])),edge _ (Or.inl h0)]
    suffices hs : (∑ k ∈ Finset.range m, total m l (move x i k)
        (delta (fun a => p (i :: a)) l)) = 0 by rw [hs]; norm_num
    apply Finset.sum_eq_zero
    intro k _
    refine ih _ _ hl ?_ ?_
    · intro j hj
      have hn : j ≠ i := by rintro rfl; exact hi hj
      rw [move_off hn]
      exact hx _ (by simp [hj])
    · intro j hj a hsub ha y hy
      have hn : j ≠ i := by rintro rfl; exact hi hj
      exact hz j (by simp [hj]) (i :: a) (List.Sublist.cons_cons _ hsub) (by simp [hn,ha]) y hy

end SteinerScalar

