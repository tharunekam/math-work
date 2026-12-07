module
prelude
public import Init.Data.Array.Lemmas
public import Init.Data.List.Lemmas
public import Init.Data.Fin.Lemmas
public import Init.Data.Bool
public import Init.Data.Prod
public import Init.RCases
public import Init.Omega
public import Init.ByCases
public section

namespace Erdos132.StarTrie

abbrev Literal := Nat × Nat
abbrev Rule := List Literal

inductive Certificate where
  | leaf (rule : Nat)
  | split (zero one two three four : Certificate)

@[expose] def verify (rules : Array Rule) (depth : Nat) (contextRows : Rule) : Certificate → Bool
  | .leaf i =>
      match rules[i]? with
      | none => false
      | some r => r.all (fun l => decide (l∈contextRows))
  | .split a b c d e =>
      verify rules (depth+1) ((depth,0)::contextRows) a &&
      (verify rules (depth+1) ((depth,1)::contextRows) b &&
      (verify rules (depth+1) ((depth,2)::contextRows) c &&
      (verify rules (depth+1) ((depth,3)::contextRows) d &&
       verify rules (depth+1) ((depth,4)::contextRows) e)))

/-- A verified certificate covers every five-colour assignment extending
the fixed prefix by at least one of the explicitly indexed rules. -/
theorem sound (rules : Array Rule) (cert : Certificate) (f : Nat → Nat)
    (range : ∀ i, f i<5) (depth : Nat) (contextRows : Rule)
    (pass : verify rules depth contextRows cert=true)
    (agrees : ∀ l ∈ contextRows, f l.1=l.2) :
    ∃ (i : Nat) (r : Rule), rules[i]?=some r ∧ ∀ (l : Literal), l ∈ r → f l.1=l.2 := by
  induction cert generalizing depth contextRows with
  | leaf i =>
    cases eq : rules[i]? with
    | none => simp [verify,eq] at pass
    | some r =>
      have accept : r.all (fun l => decide (l∈contextRows))=true := by simpa [verify,eq] using pass
      exact ⟨i,r,eq,fun l hl => agrees l (of_decide_eq_true (List.all_eq_true.mp accept l hl))⟩
  | split a b c d e za zb zc zd ze =>
    simp only [verify,Bool.and_eq_true] at pass
    obtain ⟨ha,hb,hc,hd,he⟩ := pass
    have more (c : Nat) (eq : f depth=c) :
        ∀ l ∈ (depth,c)::contextRows, f l.1=l.2 := by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact eq
      · exact agrees l hl
    have choices : f depth=0 ∨ f depth=1 ∨ f depth=2 ∨ f depth=3 ∨ f depth=4 := by
      have := range depth
      omega
    rcases choices with h|h|h|h|h
    · exact za _ _ ha (more 0 h)
    · exact zb _ _ hb (more 1 h)
    · exact zc _ _ hc (more 2 h)
    · exact zd _ _ hd (more 3 h)
    · exact ze _ _ he (more 4 h)

end Erdos132.StarTrie
#print axioms Erdos132.StarTrie.sound
