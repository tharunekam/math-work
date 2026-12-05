module

prelude
public import PrefixTransplant

@[expose] public section

namespace Erdos41.TripleRowCertificate

/-- Check a proposed sum decoder on all ordered triples. A successful check
costs three nested traversals and implies uniqueness for arbitrary lists of
length three. -/
def decoderCheck (row : List Nat) (decode : Nat → List Nat) : Bool :=
  row.all (fun a => row.all (fun b => row.all (fun c => (decode (a+b+c)).isPerm [a,b,c])))

private theorem three_form (u : List Nat) (hu : u.length=3) :
    ∃ a b c, u=[a,b,c] := by
  cases u with
  | nil => simp at hu
  | cons a tail =>
    cases tail with
    | nil => simp at hu
    | cons b tail =>
      cases tail with
      | nil => simp at hu
      | cons c tail =>
        cases tail with
        | nil => exact ⟨a,b,c,rfl⟩
        | cons d rest =>
          simp only [List.length_cons] at hu
          omega

theorem b3_of_decoder (row : List Nat) (decode : Nat → List Nat)
    (checked : decoderCheck row decode=true) : PrefixTransplant.B3 (fun x => x ∈ row) := by
  have decoded (u : List Nat) (hu : PrefixTransplant.Supported (fun x => x ∈ row) u)
      (hl : u.length=3) : (decode u.sum).Perm u := by
    obtain ⟨a,b,c,rfl⟩ := three_form u hl
    have h₁ := List.all_eq_true.mp checked a (hu a (by simp))
    have h₂ := List.all_eq_true.mp h₁ b (hu b (by simp))
    have h₃ := List.isPerm_iff.mp (List.all_eq_true.mp h₂ c (hu c (by simp)))
    simpa [Nat.add_assoc] using h₃
  intro u v hu hv hlu hlv hs
  have hu' := (decoded u hu hlu).symm
  rw [hs] at hu'
  exact hu'.trans (decoded v hv hlv)

end Erdos41.TripleRowCertificate
#print axioms Erdos41.TripleRowCertificate.b3_of_decoder
