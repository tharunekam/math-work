import TenProfileSignature
import TenStarCounts
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Nodup

namespace Erdos132.TenPhysicalProfile
open Finset
open Erdos132.PlanarGram (Plane)
open Erdos132.ElevenAxialCharts (Hue)
open Erdos132.ElevenTemplateBudget
open Erdos132.TenStarCounts (row)
noncomputable section
open scoped Classical

theorem add_counts (f g : Hue → ℕ) :
    add (counts f) (counts g)=counts (fun h => f h+g h) := rfl

theorem insert_counts (f : Hue → ℕ) (k : Hue) :
    insertColour (counts f) k.val=counts (fun h => f h+(if k=h then 1 else 0)) := by
  fin_cases k <;> rfl

theorem delete_counts (f g : Hue → ℕ) (k : Hue) :
    deleted (counts f) (counts g) k.val=counts (fun h => f h-g h-(if k=h then 1 else 0)) := by
  fin_cases k <;> rfl

theorem all_two {f : Hue → ℕ} (eq : counts f=twos) (h : Hue) : f h=2 := by
  have same := congrArg (fun q => entry q h.val) eq
  fin_cases h <;> exact same

/-- A numbering by ten sites lists the given geometric set once. -/
theorem enumerate_ten {B : Finset Plane} (p : Fin 10 ≃ B) :
    let sites := List.ofFn (fun i => (p i).val)
    sites.Nodup ∧ sites.toFinset=B := by
  classical
  dsimp only
  constructor
  · have distinct : (List.ofFn (fun i : Fin 10 => i)).Nodup := by decide
    have mapped := List.Nodup.map (Subtype.val_injective.comp p.injective) distinct
    simpa [List.map_ofFn,Function.comp_def] using mapped
  · ext x
    simp only [List.mem_toFinset,List.mem_ofFn]
    constructor
    · rintro ⟨i,rfl⟩
      exact (p i).property
    · intro hx
      exact ⟨p.symm ⟨x,hx⟩,congrArg Subtype.val (p.apply_symm_apply ⟨x,hx⟩)⟩

def spokeAssignment (sites : List Plane) (oldRow : Plane → Counts) (colour : Plane → Hue) :
    Assignment := sites.map (fun x => (oldRow x,(colour x).val))

/-- The five incoming edge frequencies equal the actual distance degrees
at the newly inserted site. -/
theorem measure_assignment {B : Finset Plane} {sites : List Plane} (nodup : sites.Nodup)
    (enumerates : sites.toFinset=B) (z : Plane) (d : Hue → ℝ) (oldRow : Plane → Counts)
    (colour : Plane → Hue) (iff_edge : ∀ x∈B,∀ h, colour x=h ↔ dist z x=d h) :
    assigned (spokeAssignment sites oldRow colour)=counts (fun h => row B z (d h)) := by
  classical
  let xs := spokeAssignment sites oldRow colour
  have measured (h : Hue) : receiving xs h.val=row B z (d h) := by
    unfold receiving
    rw [← List.countP_eq_length_filter]
    change List.countP (fun p : Counts × Nat => p.2 == h.val)
      (sites.map (fun x => (oldRow x,(colour x).val)))=_
    rw [List.countP_map]
    unfold row
    rw [←enumerates,nodup.card_eq_countP]
    apply List.countP_congr
    intro x hx
    have xb : x∈B := enumerates ▸ List.mem_toFinset.mpr hx
    change ((colour x).val == h.val) = true ↔ decide (dist z x=d h)=true
    simp only [beq_iff_eq,decide_eq_true_eq]
    exact ⟨fun eq => (iff_edge x xb h).mp (Fin.ext eq),
      fun eq => congrArg Fin.val ((iff_edge x xb h).mpr eq)⟩
  change assigned xs=_
  unfold assigned counts
  rw [measured 0,measured 1,measured 2,measured 3,measured 4]

end
end Erdos132.TenPhysicalProfile

#print axioms Erdos132.TenPhysicalProfile.measure_assignment
