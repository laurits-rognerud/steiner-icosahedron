module

public import SteinerScalar.Degree

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerScalar
open Steiner SteinerSpread SteinerCount

variable {ι : Type*} {m : ℕ} {h : ℝ}

def cube (ι : Type*) (h : ℝ) : Set (ι → ℝ) := Icc 0 (fun _ => h)

theorem cube_mem {x : ι → ℝ} : x ∈ cube ι h ↔ ∀ i, x i ∈ Icc (0:ℝ) h :=
  ⟨fun hx i => ⟨hx.1 i,hx.2 i⟩,fun hx => ⟨fun i => (hx i).1,fun i => (hx i).2⟩⟩

def sample (h : ℝ) (m : ℕ) (x : Grid ι) : ι → ℝ := fun i => (h / (m:ℝ)) * x i

theorem sample_mem (hh : 0 < h) (hm : 0 < m) {x : Grid ι} (hx : ∀ i, x i ≤ m) :
    sample h m x ∈ cube ι h := by
  apply cube_mem.mpr
  intro i
  have h0 : 0 < (m:ℝ) := by positivity
  have h1 : (x i:ℝ) ≤ m := by exact_mod_cast hx i
  unfold sample
  refine ⟨by positivity,?_⟩
  exact (mul_le_mul_of_nonneg_left h1 (div_nonneg hh.le h0.le)).trans
    (div_mul_cancel₀ _ h0.ne').le

theorem sample_close [Fintype ι] (hh : 0 < h) (hm : 0 < m)
    {x y : Grid ι} (hy : ∀ i, x i ≤ y i ∧ y i ≤ x i + 1) :
    dist (sample h m x) (sample h m y) ≤ h / m := by
  have hd : 0 < h / m := by positivity
  apply (dist_pi_le_iff hd.le).mpr
  intro i
  have h1 : (x i:ℝ) ≤ y i := by exact_mod_cast (hy i).1
  have h2 : (y i:ℝ) ≤ x i + 1 := by exact_mod_cast (hy i).2
  rw [Real.dist_eq,sample,sample,abs_of_nonpos
    (sub_nonpos.mpr (mul_le_mul_of_nonneg_left h1 hd.le))]
  linarith only [mul_le_mul_of_nonneg_left h2 hd.le]

/-- Boundary conventions also handle vanishing residuals at grid vertices. -/
def label (h : ℝ) (m : ℕ) (g : (ι → ℝ) → ι → ℝ) (i : ι) (x : Grid ι) : ℤ :=
  if x i = 0 then 0 else if x i = m ∨ 0 < g (sample h m x) i then 1 else 0

theorem label_opposite (hm : 0 < m) (g : (ι → ℝ) → ι → ℝ) :
    Opposite m (label h m g) := by
  intro i x
  constructor
  · intro he; simp [label,he]
  · intro he; simp [label,he,hm.ne']

def BoundarySigns (h : ℝ) (g : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ x ∈ cube ι h, ∀ i, (x i = 0 → g x i ≤ 0) ∧ (x i = h → 0 ≤ g x i)

theorem label_sign (hm : 0 < m) {g : (ι → ℝ) → ι → ℝ} (hg : BoundarySigns h g)
    {x : Grid ι} (hx : sample h m x ∈ cube ι h) (i : ι) :
    (label h m g i x = 0 ∧ g (sample h m x) i ≤ 0) ∨
    (label h m g i x = 1 ∧ 0 ≤ g (sample h m x) i) := by
  have hi := hg _ hx i
  unfold label
  split
  · next he => exact Or.inl ⟨rfl,hi.1 (by simp [sample,he])⟩
  · split
    · next he =>
      refine Or.inr ⟨rfl,?_⟩
      rcases he with he|he
      · exact hi.2 (by simp [sample,he,div_mul_cancel₀ _ (show (m:ℝ) ≠ 0 by positivity)])
      · exact he.le
    · next he => exact Or.inl ⟨rfl,le_of_not_gt (fun hp => he (Or.inr hp))⟩

theorem changing_sign (hm : 0 < m) {g : (ι → ℝ) → ι → ℝ} (hg : BoundarySigns h g)
    {x y : Grid ι} (hx : sample h m x ∈ cube ι h) (hy : sample h m y ∈ cube ι h)
    {i : ι} (hne : label h m g i y ≠ label h m g i x) :
    dist (g (sample h m x) i) 0 ≤ dist (g (sample h m x) i) (g (sample h m y) i) := by
  rw [Real.dist_eq,Real.dist_eq,sub_zero]
  rcases label_sign hm hg hx i with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
    rcases label_sign hm hg hy i with ⟨h3,h4⟩|⟨h3,h4⟩
  · exact (hne (h3.trans h1.symm)).elim
  · rw [abs_of_nonpos h2,abs_of_nonpos (sub_nonpos.mpr (h2.trans h4))]
    linarith
  · rw [abs_of_nonneg h2,abs_of_nonneg (sub_nonneg.mpr (h4.trans h2))]
    linarith
  · exact (hne (h3.trans h1.symm)).elim

end SteinerScalar

