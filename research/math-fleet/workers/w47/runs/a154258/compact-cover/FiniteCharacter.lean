module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace A154258.Compact

variable {α β : Type*}

def Covers (H : β → α → Prop) (D : Finset β) (S : Set α) : Prop :=
  ∀ x ∈ S, ∃ b ∈ D, H b x

/-- A bounded family of permitted covers has finite character if only finitely many
classes can contain any two distinct points. The set of permitted configurations
is arbitrary, so it can enforce at most one residue per prime. -/
theorem finite_character (H : β → α → Prop) (edges : α → α → Finset β)
    (pair_mem : ∀ {x y b}, x ≠ y → H b x → H b y → b ∈ edges x y)
    (k : Nat) (A : Set (Finset β)) (S : Set α)
    (bound : ∀ D ∈ A, D.card ≤ k)
    (localCover : ∀ W : Finset α, (W : Set α) ⊆ S → ∃ D ∈ A, Covers H D W) :
    ∃ D ∈ A, Covers H D S := by
  classical
  induction k generalizing A S with
  | zero =>
    obtain ⟨D,hD,_⟩ := localCover ∅ (by simp)
    refine ⟨D,hD,?_⟩
    intro x hx
    obtain ⟨E,hE,hcover⟩ := localCover {x} (by simpa using hx)
    have he : E=∅ := Finset.card_eq_zero.mp (by have h := bound E hE; omega)
    have hh := hcover x (by simp)
    simp [he] at hh
  | succ k ih =>
    by_cases fs : S.Finite
    · obtain ⟨D,hD,hcov⟩ := localCover fs.toFinset (by simp)
      exact ⟨D,hD,by simpa using hcov⟩
    obtain ⟨U,hUS,hcard⟩ := Set.Infinite.exists_subset_card_eq fs (k+2)
    let B := U.biUnion fun x => U.biUnion fun y => edges x y
    have collision (D : Finset β) (hD : D ∈ A) (covers : Covers H D U) :
        ∃ b ∈ B, b ∈ D := by
      choose f hf1 hf2 using fun x : U => covers x x.property
      let g : U → D := fun x => ⟨f x,hf1 x⟩
      have hlt : D.card < U.card := by have h := bound D hD; omega
      obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simpa using hlt)
      have hxy : x.val ≠ y.val := fun h => hne (Subtype.ext h)
      have eq : f x = f y := congrArg Subtype.val he
      refine ⟨f x,Finset.mem_biUnion.mpr ⟨x,x.property,Finset.mem_biUnion.mpr
        ⟨y,y.property,pair_mem hxy (hf2 x) (eq ▸ hf2 y)⟩⟩,hf1 x⟩
    by_contra noFull
    let R (b : β) : Set α := {x | x ∈ S ∧ ¬H b x}
    let child (b : β) : Set (Finset β) := {E | ∃ D ∈ A, b∈D ∧ E=D.erase b}
    have missing (b : β) :
        ∃ W : Finset α, (W : Set α) ⊆ R b ∧ ¬∃ E ∈ child b, Covers H E W := by
      by_contra! all
      have hb (E : Finset β) (hE : E ∈ child b) : E.card ≤ k := by
        obtain ⟨D,hD,hb,rfl⟩ := hE
        rw [Finset.card_erase_of_mem hb]
        have h := bound D hD
        omega
      have hloc (W : Finset α) (hW : (W:Set α) ⊆ R b) :
          ∃ E ∈ child b, Covers H E W := all W hW
      obtain ⟨E,hE,ok⟩ := ih (child b) (R b) hb hloc
      obtain ⟨D,hD,hbD,rfl⟩ := hE
      apply noFull
      refine ⟨D,hD,?_⟩
      intro x hx
      by_cases hit : H b x
      · exact ⟨b,hbD,hit⟩
      · obtain ⟨e,he,hx'⟩ := ok x ⟨hx,hit⟩
        exact ⟨e,(Finset.mem_erase.mp he).2,hx'⟩
    choose W incl bad using missing
    let V := U ∪ B.biUnion W
    have vsub : (V : Set α) ⊆ S := by
      intro x hx
      obtain h | h := Finset.mem_union.mp hx
      · exact hUS h
      · obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp h
        exact (incl b hb).1
    obtain ⟨D,hD,hcov⟩ := localCover V vsub
    obtain ⟨b,hb,hbD⟩ := collision D hD (fun x hx => hcov x (Finset.mem_union_left _ hx))
    apply bad b
    refine ⟨D.erase b,⟨D,hD,hbD,rfl⟩,?_⟩
    intro x hx
    obtain ⟨e,he,hit⟩ := hcov x (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,hb,hx⟩))
    have hne : e≠b := fun eq => (incl b hx).2 (eq ▸ hit)
    exact ⟨e,Finset.mem_erase.mpr ⟨hne,he⟩,hit⟩

end A154258.Compact

#print axioms A154258.Compact.finite_character
