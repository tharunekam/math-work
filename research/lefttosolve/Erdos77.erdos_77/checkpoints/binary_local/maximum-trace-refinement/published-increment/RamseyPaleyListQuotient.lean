prelude
import RamseyPaleyCompression
import Init.Data.Nat.Lemmas
import Init.Data.Fin.Lemmas

namespace Erdos77PaleyQuotient

open Erdos77PaleyBase Erdos77PaleyCompression

def smallRows : List (List Nat) := [[0,1],[1,2],[2,3],[3,4],[4,0],[5],[6]]
def small (j : Fin 7) (x : Nat) : Prop := x ∈ (smallRows[j.val]?.getD [])
def old (p : Fin 10) (x : Nat) : Prop := x ∈ (actualRows[p.val]?.getD [])

def oldCover (j : Fin 7) : Fin 10 :=
  ⟨([9,1,3,4,6,2,7][j.val]?.getD 0)%10, Nat.mod_lt _ (by decide)⟩
def smallCover (p : Fin 10) : Fin 7 :=
  ⟨([0,1,5,2,3,5,4,6,6,0][p.val]?.getD 0)%7, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 32768 in
theorem cover_preimage : ∀ (j : Fin 7) (x : Fin 17), x.val ∈ outside →
    small j (project x.val) → old (oldCover j) x.val := by
  unfold old small
  rw [exact_actual_rows]
  decide +kernel

set_option maxRecDepth 32768 in
theorem cover_section : ∀ (p : Fin 10) (j : Fin 7),
    old p (point j.val) → small (smallCover p) j.val := by
  unfold old small
  rw [exact_actual_rows]
  decide +kernel

theorem valid_section : ∀ j : Fin 7, point j.val ∈ outside ∧ project (point j.val) = j.val := by
  decide +kernel

/-- Indexed messages allow multiplicity. The list bound forbids any K+1 distinct
indices lying together in a single product of witness rows. -/
def Cap {r s n : Nat} (row : Fin r → Nat → Prop) (W : Fin n → Fin s → Nat) (K : Nat) : Prop :=
  ∀ I : Fin s → Fin r, ∀ f : Fin (K+1) → Fin n,
    (∀ a b, f a=f b → a=b) → ¬ (∀ a i, row (I i) (W (f a) i))

theorem cap_project {s n K : Nat} (W : Fin n → Fin s → Fin 17)
    (good : ∀ a i, (W a i).val ∈ outside) (cap : Cap old (fun a i => (W a i).val) K) :
    Cap small (fun a i => project (W a i).val) K := by
  intro I f hf hbox
  apply cap (fun i => oldCover (I i)) f hf
  intro a i
  exact cover_preimage _ _ (good (f a) i) (hbox a i)

theorem cap_section {s n K : Nat} (U : Fin n → Fin s → Fin 7)
    (cap : Cap small (fun a i => (U a i).val) K) :
    Cap old (fun a i => point (U a i).val) K := by
  intro I f hf hbox
  apply cap (fun i => smallCover (I i)) f hf
  intro a i
  exact cover_section _ _ (hbox a i)

private theorem valid_project : ∀ x : Fin 17, x.val ∈ outside → project x.val < 7 := by
  decide +kernel
private theorem section_lt : ∀ j : Fin 7, point j.val < 17 := by decide +kernel

/-- Exact equality of the feasible message cardinalities at every tensor length
and every list budget, including zero. -/
theorem weighted_feasible_iff (s n K : Nat) :
    (∃ W : Fin n → Fin s → Fin 17, (∀ a i, (W a i).val ∈ outside) ∧
      Cap old (fun a i => (W a i).val) K) ↔
    (∃ U : Fin n → Fin s → Fin 7, Cap small (fun a i => (U a i).val) K) := by
  constructor
  · rintro ⟨W,good,h⟩
    exact ⟨fun a i => ⟨project (W a i).val,valid_project _ (good a i)⟩,cap_project W good h⟩
  · rintro ⟨U,h⟩
    exact ⟨fun a i => ⟨point (U a i).val,section_lt _⟩,fun a i => (valid_section _).1,
      cap_section U h⟩

end Erdos77PaleyQuotient

#print axioms Erdos77PaleyQuotient.cover_preimage
#print axioms Erdos77PaleyQuotient.cover_section
#print axioms Erdos77PaleyQuotient.cap_project
#print axioms Erdos77PaleyQuotient.cap_section
#print axioms Erdos77PaleyQuotient.weighted_feasible_iff
