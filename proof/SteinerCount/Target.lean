module

public import SteinerCount.Sharp
public import SteinerCount.Twenty

@[expose] public section

open Set Filter MeasureTheory SteinerVolume SteinerSection SteinerRadial
open scoped Topology InnerProductSpace Pointwise Classical
noncomputable section
namespace SteinerCount

open Steiner SteinerSpread SteinerTriangle

variable {X : Finset E} {m : ℕ} {S : ℝ}

/-- The unconditional part of the conjecture in its original point-set
and chart formulation. This is independent of both remaining inputs. -/
theorem combinatorial_reduction (X : Finset Space) (hx : X.card ≤ 12)
    (hi : (interior (convexHull ℝ (X : Set Space))).Nonempty) :
    let P := convexHull ℝ (X : Set Space)
    (∃ m S, HasSurface P m S) ∧
      ∀ m S, HasSurface P m S →
        0 < volume.real P ∧ 0 < S ∧ m ≤ 20 ∧
        ∃ a : Fin m → E, ∃ d : Fin m → ℝ, Original a d ∧ body a d = P ∧
          S = ∑ i, area a d i ∧
          (∑ i, (Nat.card (Sides a d i) - 2)) ≤ 2*(X.card-2) ∧
          m + diskCount a d ≤ 2*(X.card-2) ∧ diskCount a d ≤ 20-m ∧
          (m = 20 → X.card = 12 ∧ (∀ x ∈ X, x ∉ hull (X.erase x)) ∧
            ∀ i, Nat.card (Sides a d i) = 3 ∧ (onPlane X a d i).card = 3) := by
  refine ⟨surface_exists (X := X) hi,fun m S hs => ?_⟩
  obtain ⟨hv,hS,h20,_⟩ := surface_count (X := X) hi hx hs
  obtain ⟨k,a,d,h,he⟩ := represent (X := X) hi
  have hs' : HasSurface (body a d) m S := by rw [he]; exact hs
  obtain ⟨hm,ha⟩ := surface_match h hs'
  rw [Fintype.card_fin] at hm
  subst k
  have hc := disk_budget (X := X) h he
  rw [Fintype.card_fin] at hc
  refine ⟨hv,hS,h20,a,d,h,he,ha,side_budget (X := X) h he,hc,by omega,fun h20' => ?_⟩
  have hcard := (Fintype.card_fin m).trans h20'
  obtain ⟨hx',hh⟩ := saturated_count (X := X) h he hx hcard
  have hfull : HasSurface (hull X) 20 S := h20' ▸ hs
  exact ⟨hx',twenty_irredundant hx hi hfull,fun i =>
    ⟨hh i,twenty_generators h he hx hcard i⟩⟩

/-- Remaining global geometry. The area and the count here specify
twenty congruent equilateral faces. No extremality of the volume is assumed. -/
def Classification : Prop :=
  ∀ (X : Finset Space) (S : ℝ), X.card = 12 → (interior (hull X)).Nonempty →
    (∀ x ∈ X, x ∉ hull (X.erase x)) → 0 < S →
    EquilateralFaces (hull X) S → Regular (hull X)

/-- The exact target follows from two explicit propositions. Neither
one is assumed globally or proved in this file. -/
theorem target_of_inputs (hl : ScalarInput) (hg : Classification) : Steiner.Target := by
  intro X hx
  dsimp only
  intro hi
  refine ⟨surface_exists (X := X) hi,fun m S hs => ?_⟩
  obtain ⟨hv,hS,hm,_⟩ := surface_count (X := X) hi hx hs
  obtain ⟨hb,hface,hreg,hlt⟩ := sharp_hull (X := X) hl hx hi hs
  refine ⟨hv,hS,hm,hb,⟨fun he => ?_,hreg⟩,hlt⟩
  obtain ⟨h20,h12,heq⟩ := hface he
  have hfull : HasSurface (hull X) 20 S := h20 ▸ hs
  exact hg X S h12 hi (twenty_irredundant hx hi hfull) hS heq

end SteinerCount

