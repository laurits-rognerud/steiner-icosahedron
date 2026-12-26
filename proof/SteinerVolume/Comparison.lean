module

public import SteinerVolume.Homothety
public import SteinerVolume.Curvature

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
namespace SteinerVolume

open scoped Pointwise
variable {ι : Type*} {n : ι → E} {b : ι → ℝ}

/-- Actual supports of the comparison body, not the right-hand sides. -/
def supports (n : ι → E) (d : ι → ℝ) (i : ι) : ℝ :=
  sSup ((fun x => inner ℝ (n i) x) '' body n d)

theorem supports_max {d : ι → ℝ} (hc : IsCompact (body n d))
    (hne : (body n d).Nonempty) (i : ι) :
    IsGreatest ((fun x => inner ℝ (n i) x) '' body n d) (supports n d i) := by
  obtain ⟨p,hp,hm⟩ := hc.exists_isMaxOn hne
    (show ContinuousOn (fun x => inner ℝ (n i) x) (body n d) by fun_prop)
  have hg : IsGreatest ((fun x => inner ℝ (n i) x) '' body n d) (inner ℝ (n i) p) := by
    refine ⟨⟨p,hp,rfl⟩, ?_⟩
    rintro _ ⟨q,hq,rfl⟩
    exact hm hq
  rw [supports,hg.csSup_eq]
  exact hg

theorem supports_le {d : ι → ℝ} (hc : IsCompact (body n d)) (hne : (body n d).Nonempty)
    (i : ι) : supports n d i ≤ d i := by
  obtain ⟨x,hx,he⟩ := (supports_max hc hne i).1
  rw [← he]
  exact hx i

theorem tighten {d : ι → ℝ} (hc : IsCompact (body n d)) (hne : (body n d).Nonempty) :
    body n (supports n d) = body n d := by
  exact Subset.antisymm (fun _ hx i => (hx i).trans (supports_le hc hne i))
    (fun x hx i => (supports_max hc hne i).2 ⟨x,hx,rfl⟩)

variable [Fintype ι]

/-- Boundedness transfers to every list of distances on the same normals. -/
theorem compact_other (hb : ∀ i, 0 < b i) (hc : IsCompact (body n b)) (d : ι → ℝ) :
    IsCompact (body n d) := by
  obtain ⟨t,ht,ht'⟩ := (regular_near (origin_inside hb) hc d).exists_gt
  apply (ht'.1.smul t⁻¹).of_isClosed_subset (body_closed _ _)
  intro x hx
  refine mem_smul_set.mpr ⟨t • x, ?_, inv_smul_smul₀ ht.ne' _⟩
  intro j
  rw [inner_smul_right]
  exact (mul_le_mul_of_nonneg_left (hx j) ht.le).trans (le_add_of_nonneg_left (hb j).le)

theorem supports_pos {d : ι → ℝ} (hn : ∀ i, ‖n i‖ = 1)
    (hd : ∀ i, 0 < d i) (hc : IsCompact (body n d)) (i : ι) : 0 < supports n d i := by
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, inner ℝ (n j) (t • n i) < d j := by
    rw [eventually_all]
    intro j
    have hco : Continuous fun t : ℝ => inner ℝ (n j) (t • n i) := by fun_prop
    exact hco.continuousAt.eventually (gt_mem_nhds (by simpa using hd j))
  obtain ⟨t,ht,h⟩ := he.exists_gt
  have hm : t • n i ∈ body n d := fun j => (h j).le
  apply lt_of_lt_of_le _ ((supports_max hc ⟨_,hm⟩ i).2 ⟨_,hm,rfl⟩)
  simpa [inner_smul_right,hn] using ht

/-- Second inequality in (2), in fact for arbitrary signed plane speeds. -/
theorem mixed_comparison (v : ι → ℝ) (hn : ∀ i, ‖n i‖ = 1) (hc : IsCompact (body n b))
    (hi : InteriorPoint n b) (hs : Exposed n b) :
    ∑ i, v i * mixedArea n b v i ≤ weighted n b v ^ 2 / (3 * volume.real (body n b)) := by
  refine cubic_curvature (volume_pos hi hc) (by simp [W]) (first_variation v hn hc hi hs)
    (second_variation v hn hc hi hs) ?_ (cubic_upper v hn hc hi hs)
  filter_upwards [first_variation_near v hn hc hi hs] with t ht
  exact ht.differentiableAt

/-- Equation (2) for the true supports s of the polyhedron cut out at
positive distances d. No exposure hypothesis is imposed on the comparison body. -/
theorem support_comparison (hn : ∀ i, ‖n i‖ = 1) (hb : ∀ i, 0 < b i)
    (hc : IsCompact (body n b)) (hs : Exposed n b) {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    let s := supports n d
    let V := volume.real (body n b)
    let w := weighted n b s
    volume.real (body n d) ≤ w^3 / (27 * V^2) ∧
      ∑ i, s i * mixedArea n b s i ≤ w^2 / (3 * V) := by
  have hQ := compact_other hb hc d
  have hne : (body n d).Nonempty := (origin_inside hd).nonempty
  exact ⟨volume_comparison _ hn hc (origin_inside hb) hs hQ hne
    (tighten hQ hne).ge, mixed_comparison _ hn hc (origin_inside hb) hs⟩

end SteinerVolume
