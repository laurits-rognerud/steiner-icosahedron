module

public import SteinerScalar.Telescope

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

variable {ι : Type*}

/-- Vertices accessible from x in this unit face. -/
def vertex (l : List ι) (x y : Grid ι) : Prop :=
  ∀ j, x j ≤ y j ∧ y j ≤ x j + 1 ∧ (j ∉ l → y j = x j)

theorem vertex_self (l : List ι) (x : Grid ι) : vertex l x x := by
  intro j
  simp

theorem vertex_face {i : ι} {l a : List ι} {x y z : Grid ι}
    (ha : a ⊆ l) (hi : i ∈ l) (hn : i ∉ a)
    (hy : y = x ∨ y = move x i 1) (hz : vertex a y z) : vertex l x z := by
  intro j
  obtain ⟨h1,h2,h3⟩ := hz j
  have he : j ∉ l → z j = y j := fun h => h3 (fun hj => h (ha hj))
  rcases hy with rfl|rfl
  · exact ⟨h1,h2,he⟩
  by_cases hj : j = i
  · subst j
    simp [h3 hn,hi]
  · rw [move_off hj] at h1 h2 he
    exact ⟨h1,h2,he⟩

/-- Only the two faces for each omitted direction are consulted. -/
theorem delta_congr {l : List ι} (hd : l.Nodup) (p q : Form ι) (x : Grid ι)
    (h : ∀ i ∈ l, ∀ a : List ι, a.Sublist l → i ∉ a →
      ∀ y, y = x ∨ y = move x i 1 → p a y = q a y) :
    delta p l x = delta q l x := by
  induction l generalizing p q with
  | nil => rfl
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hd
    have e := h j (by simp) l (List.Sublist.cons j (List.Sublist.refl _)) hj
    rw [delta,delta,e _ (Or.inr rfl),e _ (Or.inl rfl)]
    congr 1
    refine ih hl _ _ ?_
    intro i hi a ha hn y hy
    have hne : i ≠ j := by rintro rfl; contradiction
    exact h i (by simp [hi]) (j :: a) (List.Sublist.cons_cons _ ha) (by simp [hne,hn]) y hy

/-- A recursive signed count for a list of coordinate labels. -/
def weight (f : ι → Grid ι → ℤ) : List ι → Form ι
  | [] => fun _ _ => 1
  | i :: c => delta (fun a y => f i y * weight f c a y)

theorem weight_closed (f : ι → Grid ι → ℤ) (c l : List ι) (x : Grid ι) :
    delta (weight f c) l x = 0 := by
  cases c with
  | nil =>
    induction l with
    | nil => rfl
    | cons j l ih =>
      change delta (fun _ _ => 1) l x = 0 at ih
      rw [weight,delta]
      rw [ih]
      norm_num
  | cons j c => rw [weight,delta_delta]

/-- A nonzero cell must change each label somewhere on its vertices. -/
theorem weight_constant (f : ι → Grid ι → ℤ) {c l : List ι} {j : ι} {x : Grid ι}
    (hd : l.Nodup) (hj : j ∈ c) (k : ℤ) (hk : ∀ y, vertex l x y → f j y = k) :
    weight f c l x = 0 := by
  induction c generalizing l x with
  | nil => simp at hj
  | cons i c ih =>
    rw [weight]
    rcases List.mem_cons.mp hj with rfl|hj
    · refine (delta_congr hd _ (fun a y => k * weight f c a y) x ?_).trans ?_
      · intro u hu a ha hn y hy
        rw [hk y (vertex_face ha.subset hu hn hy (vertex_self a y))]
      · rw [delta_scale,weight_closed,mul_zero]
    · refine (delta_congr hd _ (fun a y => (0:ℤ) * weight f c a y) x ?_).trans ?_
      · intro u hu a ha hn y hy
        have hsub : a.Nodup := hd.sublist ha
        rw [ih hsub hj (fun z hz => hk z (vertex_face ha.subset hu hn hy hz)),mul_zero,mul_zero]
      · rw [delta_scale,zero_mul]

end SteinerScalar

