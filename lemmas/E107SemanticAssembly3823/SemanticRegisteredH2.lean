import Init

/-
Source-preserving E107 semantic assembly, sess-20261211-2010-3823.
The registered parent authors, the sixteen-label obstruction authors
(2d45c8d2546aa171), and all earlier certificate, solver, geometry, b95b/a639,
and conditional-projection authors retain their original credit.
Original source copies and the exact adaptation manifest accompany this module.
-/

namespace Relation
universe u
variable {α : Type u}
inductive ReflTransGen (r : α → α → Prop) (a : α) : α → Prop
  | refl : ReflTransGen r a a
  | tail {b c : α} : ReflTransGen r a b → r b c → ReflTransGen r a c
end Relation

local notation "ℕ" => Nat
namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
def H2 : Prop :=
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
  ∃ a b p q, C false 5 a p ∧ Relation.ReflTransGen L p q ∧ C true 4 b q

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1


#print axioms OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2
