module

public import SteinerVolume.Frame

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
namespace SteinerVolume

variable {ι : Type*}

/-- Intersection of all closed supporting half-spaces. -/
def body (n : ι → E) (b : ι → ℝ) : Set E :=
  {p | ∀ i, inner ℝ (n i) p ≤ b i}

/-- The actual section in Euclidean, orthonormal coordinates. -/
def face (n : ι → E) (b : ι → ℝ) (i : ι) : Set F :=
  {z | join (n i) (b i,z) ∈ body n b}

def area (n : ι → E) (b : ι → ℝ) (i : ι) : ℝ :=
  volume.real (face n b i)

/-- Each listed plane has a point strictly inside every other half-space. -/
def Exposed (n : ι → E) (b : ι → ℝ) : Prop :=
  ∀ i, ∃ x, inner ℝ (n i) x = b i ∧ ∀ j, j ≠ i → inner ℝ (n j) x < b j

def InteriorPoint (n : ι → E) (b : ι → ℝ) : Prop :=
  ∃ o, ∀ j, inner ℝ (n j) o < b j

theorem origin_inside {n : ι → E} {b : ι → ℝ} (hb : ∀ i, 0 < b i) :
    InteriorPoint n b := ⟨0, fun i => by simpa using hb i⟩

def shift (b v : ι → ℝ) (t : ℝ) (i : ι) : ℝ := b i + t * v i

@[simp] theorem shift_zero (b v : ι → ℝ) : shift b v 0 = b := by
  ext; simp [shift]

def W (n : ι → E) (b v : ι → ℝ) (t : ℝ) : ℝ :=
  volume.real (body n (shift b v t))

theorem body_closed (n : ι → E) (b : ι → ℝ) : IsClosed (body n b) := by
  unfold body
  rw [ofPred_forall]
  exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const

theorem face_compact {n : ι → E} {b : ι → ℝ} (hc : IsCompact (body n b))
    (i : ι) (hn : ‖n i‖ = 1) : IsCompact (face n b i) := by
  have he : face n b i = (fun p => (split (n i) p).2) ''
      (body n b ∩ {p | inner ℝ (n i) p = b i}) := by
    ext z
    constructor
    · intro hz
      exact ⟨join (n i) (b i,z), ⟨hz,self_join hn _⟩, by simp⟩
    · rintro ⟨p,⟨hp,hi⟩,rfl⟩
      change join (n i) (b i,(split (n i) p).2) ∈ body n b
      change inner ℝ (n i) p = b i at hi
      rw [← hi, ← normal_coord hn]
      simpa using (show join (n i) (split (n i) p) ∈ body n b by simpa)
  rw [he]
  exact (hc.inter_right (isClosed_eq (by fun_prop) continuous_const)).image
    (split_cont _).snd

variable [Fintype ι] {n : ι → E} {b : ι → ℝ}

theorem Exposed.near (hs : Exposed n b) (hn : ∀ i, ‖n i‖ = 1) (v : ι → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Exposed n (shift b v t) := by
  unfold Exposed
  rw [eventually_all]
  intro i
  obtain ⟨x, hx, hstrict⟩ := hs i
  let y (t : ℝ) := x + (t * v i) • n i
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, j ≠ i → inner ℝ (n j) (y t) < shift b v t j := by
    rw [eventually_all]
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => (h hj).elim
    have hco : Continuous fun t => inner ℝ (n j) (y t) - shift b v t j := by
      unfold y shift; fun_prop
    have h0 : inner ℝ (n j) (y 0) - shift b v 0 j < 0 := by
      simpa [y] using sub_neg.mpr (hstrict j hj)
    filter_upwards [hco.continuousAt.eventually (gt_mem_nhds h0)] with t ht
    exact fun _ => sub_neg.mp ht
  filter_upwards [he] with t ht
  refine ⟨y t, ?_, ht⟩
  simp [y, inner_add_right,inner_smul_right,hn,hx,shift]

/-- A single compact expansion contains all small perturbations, including
partial shifts of any subset of the planes. -/
theorem expansion (hi : InteriorPoint n b) (hc : IsCompact (body n b)) (v : ι → ℝ) :
    ∃ K : Set E, IsCompact K ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
      ∀ d : ι → ℝ, (∀ j, d j ≤ b j + |t * v j|) → body n d ⊆ K := by
  obtain ⟨o,ho⟩ := hi
  let expand (p : E) := (2 : ℝ) • p - o
  refine ⟨expand '' body n b, hc.image (by unfold expand; fun_prop), ?_⟩
  have hh : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, inner ℝ (n j) o + |t * v j| < b j := by
    rw [eventually_all]
    intro j
    have hco : Continuous fun t : ℝ => inner ℝ (n j) o + |t * v j| := by fun_prop
    exact hco.continuousAt.eventually (gt_mem_nhds (by simpa using ho j))
  filter_upwards [hh] with t ht d hd p hp
  refine ⟨(2 : ℝ)⁻¹ • (p + o), ?_, ?_⟩
  · intro j
    rw [inner_smul_right, inner_add_right]
    linarith only [ht j, hp j, hd j]
  · unfold expand
    rw [smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0), add_sub_cancel_right]

theorem regular_near (hi : InteriorPoint n b) (hc : IsCompact (body n b)) (v : ι → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), IsCompact (body n (shift b v t)) ∧
      InteriorPoint n (shift b v t) := by
  obtain ⟨K,hK,hsub⟩ := expansion hi hc v
  obtain ⟨o,ho⟩ := hi
  have hi' : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, inner ℝ (n j) o < shift b v t j := by
    rw [eventually_all]
    intro j
    have hco : Continuous fun t => shift b v t j := by unfold shift; fun_prop
    exact hco.continuousAt.eventually (lt_mem_nhds (by simpa using ho j))
  filter_upwards [hi', hsub] with t ht hsub'
  exact ⟨hK.of_isClosed_subset (body_closed _ _) (hsub' _ fun j =>
    add_le_add_right (le_abs_self _) _), o, ht⟩

end SteinerVolume
