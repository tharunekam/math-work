prelude
import CubeData
set_option Elab.async false
namespace W247.Cube

def holdsOnWord (P : Nat → Prop) (word : Nat) : Prop :=
  let a := word % 256
  let b := word / 256 % 256
  let c := word / 65536
  (P a → P b → P c) ∧ (P a → P c → P b) ∧ (P b → P c → P a)

def holdsOnRow (P : Nat → Prop) : Option Nat → Prop
  | none => True
  | some word => holdsOnWord P word

def ClosedInTable (P : Nat → Prop) : Prop :=
  ∀ (j : Nat), j < 141 → ∀ (k : Nat), k < 16 →
    holdsOnRow P (lookupLine (16*j+k))

def goodSection (s : List Nat) : Option Nat → Bool
  | none => true
  | some word =>
    let a := word % 256
    let b := word / 256 % 256
    let c := word / 65536
    decide ((a ∈ s → b ∈ s → c ∈ s) ∧ (a ∈ s → c ∈ s → b ∈ s) ∧ (b ∈ s → c ∈ s → a ∈ s))

theorem validSectionRow {s : List Nat} (r : Option Nat) (h : goodSection s r = true) :
    holdsOnRow (fun x => x ∈ s) r := by
  cases r with
  | none => trivial
  | some word =>
    let a := word % 256
    let b := word / 256 % 256
    let c := word / 65536
    change decide ((a ∈ s → b ∈ s → c ∈ s) ∧ (a ∈ s → c ∈ s → b ∈ s) ∧ (b ∈ s → c ∈ s → a ∈ s)) = true at h
    change (a ∈ s → b ∈ s → c ∈ s) ∧ (a ∈ s → c ∈ s → b ∈ s) ∧ (b ∈ s → c ∈ s → a ∈ s)
    exact of_decide_eq_true h

def checkPrefix (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => checkPrefix f n && f n

theorem checkPrefixEntry (f : Nat → Bool) : ∀ (n : Nat), checkPrefix f n = true →
    ∀ (i : Nat), i < n → f i = true
  | 0, _, i, hi => False.elim (Nat.not_lt_zero i hi)
  | n+1, h, i, hi => by
    have both : checkPrefix f n = true ∧ f n = true := by
      change (checkPrefix f n && f n) = true at h
      cases hp : checkPrefix f n <;> cases hf : f n <;> simp_all
    have h' := Nat.le_of_lt_succ hi
    rcases Nat.lt_or_eq_of_le h' with lt | eq
    · exact checkPrefixEntry f n both.1 i lt
    · subst i
      exact both.2

def SectionCertificate (s : List Nat) : Nat → Prop
  | 0 => True
  | n+1 => SectionCertificate s n ∧ checkPrefix (fun k => goodSection s (lookupLine (16*n+k))) 16 = true

theorem certificateChunk (s : List Nat) : ∀ (n : Nat), SectionCertificate s n →
    ∀ (j : Nat), j < n → checkPrefix (fun k => goodSection s (lookupLine (16*j+k))) 16 = true
  | 0, _, j, hj => False.elim (Nat.not_lt_zero j hj)
  | n+1, h, j, hj => by
    have h' := Nat.le_of_lt_succ hj
    rcases Nat.lt_or_eq_of_le h' with lt | eq
    · exact certificateChunk s n h.1 j lt
    · subst j
      exact h.2

theorem closedInTableOfCertificate {s : List Nat} (cert : SectionCertificate s 141) :
    ClosedInTable (fun x => x ∈ s) := by
  intro j hj k hk
  apply validSectionRow
  exact checkPrefixEntry _ 16 (certificateChunk s 141 cert j hj) k hk

#print axioms closedInTableOfCertificate
end W247.Cube
