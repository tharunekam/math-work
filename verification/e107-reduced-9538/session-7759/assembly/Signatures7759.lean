import lemmas.E107SemanticAssembly7759.Complete

/-!
# Independent contracts for the E107 completion

Session sess-20261211-2243-7759. The first contract expands the actual original
Refuted predicate for every Fin 990 case. The second restates the unchanged
literal registered H2 in full, rather than inferring its type from the result.
All original proof and evidence attribution is retained in Complete.lean.

These contracts use the existing Init-only literal projection. They assert no
genuine canonical import, official stock verdict or upstream publication.
-/

namespace E107AssemblySignatures7759

/-- All 990 original case databases are semantically inconsistent. -/
theorem exact_all990 :
    ∀ i : Fin 990, ∀ v : Nat → Bool,
      ¬ Fleet107.Valid v
        (OMA.E107TraceSolver.caseDB OMA.E107CompactProof.selectedBase
          (E107Copy91.unitsAt i.val)) :=
  E107SemanticAssembly7759.all990_refuted

local notation "ℕ" => Nat

/-- Independent, complete statement copied from the immutable literal parent. -/
theorem exact_literal_H2 :
  let I := Fin 15
  let E := I × I
  ∀ h : I → I → I → Bool,
  let C (s : Bool) (n : ℕ) (a : I) (p : E) := ∃ f : ℕ → I,
    f 0 = a ∧ f (n-2) = p.1 ∧ f (n-1) = p.2 ∧
    (∀ i, i+1 < n → f i < f (i+1)) ∧ ∀ i, i+2 < n → h (f i) (f (i+1)) (f (i+2)) = s
  let K := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let M (n m : ℕ) := ∀ a p q, C true n a p → C false m a q → p.2 ≠ q.2
  let L (p q : E) :=
    (∃ a b c, a < b ∧ b < c ∧
      if h a b c then (p=(b,c) ∧ q=(a,c)) ∨ (p=(a,c) ∧ q=(a,b))
      else (p=(a,b) ∧ q=(a,c)) ∨ (p=(a,c) ∧ q=(b,c))) ∨
    (∃ a, C true 3 a p ∧ C false 3 a q) ∨ (∃ a, C true 2 a p ∧ C false 4 a q)
  K → h 6 7 8=true → h 6 7 9=true → h 6 8 9=false → h 7 8 9=false →
  (¬ ∃ a p, C true 5 a p) → (¬ ∃ a p, C false 6 a p) → M 4 4 → M 3 5 →
  (∃ a p, C false 5 a p) →
  ∃ a b p q, C false 5 a p ∧ Relation.ReflTransGen L p q ∧ C true 4 b q :=
  E107SemanticAssembly7759.literal_registered_H2

#print axioms exact_all990
#print axioms exact_literal_H2

end E107AssemblySignatures7759

