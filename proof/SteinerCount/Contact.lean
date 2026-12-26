module

public import SteinerCount.Active

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

variable {X : Finset E} {o v w y : E}

theorem contact_unique {i j : Normal X o} (h : contacts X o i.val ⊆ contacts X o j.val) :
    i = j := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply i.property.2
  intro x hx
  rw [inner_sub_left,(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp (h hx)).2,sub_self]

def contactCode (i : Normal X o) : Finset X :=
  Finset.univ.filter fun a => (a : E) ∈ contacts X o i.val

theorem code_injective (X : Finset E) (o : E) :
    Function.Injective (contactCode (X := X) (o := o)) := by
  intro i j he
  apply contact_unique
  intro x hx
  let p : X := ⟨x,(Finset.mem_filter.mp hx).1⟩
  have hp : p ∈ contactCode i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
  rw [he] at hp
  exact (Finset.mem_filter.mp hp).2

abbrev normalFintype (X : Finset E) (o : E) : Fintype (Normal X o) :=
  Fintype.ofInjective contactCode (code_injective X o)

theorem contact_ne (i : Normal X o) : (contacts X o i.val).Nonempty := by
  by_contra he
  obtain ⟨u,hu⟩ := exists_ne (0:E)
  exact hu (i.property.2 u (fun x hx => (he ⟨x,hx⟩).elim))

theorem normal_pos (i : Normal X o) : 0 < ‖i.val‖ := by
  apply norm_pos_iff.mpr
  intro h
  obtain ⟨x,hx⟩ := contact_ne i
  have he := (Finset.mem_filter.mp hx).2
  rw [h,inner_zero_left] at he
  exact zero_ne_one he

/-- The average of all contacts of i is tight on i and strict for every
other selected support. This also removes any redundant planes. -/
def contactMean (i : Normal X o) : E :=
  o + ((contacts X o i.val).card : ℝ)⁻¹ • ∑ x ∈ contacts X o i.val, (x-o)

theorem mean_tight (i : Normal X o) : inner ℝ i.val (contactMean i - o) = 1 := by
  have hp : 0 < ((contacts X o i.val).card : ℝ) := by exact_mod_cast
    (Finset.card_pos.mpr (contact_ne i))
  rw [contactMean,add_sub_cancel_left,inner_smul_right,inner_sum]
  rw [Finset.sum_congr (s₂ := contacts X o i.val) (g := fun _ => (1:ℝ)) rfl
    (fun _ hx => (Finset.mem_filter.mp hx).2)]
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,inv_mul_cancel₀ hp.ne']

theorem mean_strict (i j : Normal X o) (hne : j ≠ i) :
    inner ℝ j.val (contactMean i - o) < 1 := by
  have hp : 0 < ((contacts X o i.val).card : ℝ) := by exact_mod_cast
    (Finset.card_pos.mpr (contact_ne i))
  rw [contactMean,add_sub_cancel_left,inner_smul_right,inner_sum,inv_mul_lt_iff₀ hp,mul_one]
  have hle (x : E) (hx : x ∈ contacts X o i.val) : inner ℝ j.val (x-o) ≤ 1 :=
    j.property.1 x (Finset.mem_filter.mp hx).1
  have hs : ∃ x ∈ contacts X o i.val, inner ℝ j.val (x-o) < 1 := by
    by_contra! hh
    exact hne (contact_unique (i := i) (j := j) fun x hx => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).1,le_antisymm (hle x hx) (hh x hx)⟩).symm
  simpa using (Finset.sum_lt_sum hle hs)

end SteinerCount

