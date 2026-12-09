prelude
import DepthTwo
namespace E107DepthTwo
open E107Boundary15
local notation "ℕ" => Nat

private theorem chain6Data {h : Table} {s : Bool} {a : Point} {p : Pair} (w : Chain h s 6 a p) :
    Six h s a p.1 p.2 := by
  obtain ⟨f,h0,hx,hy,inc,sgn⟩ := w
  change f 4 = p.1 at hx
  change f 5 = p.2 at hy
  rw [← h0, ← hx, ← hy]
  exact ⟨f 1, f 2, f 3, inc 0 (by decide), inc 1 (by decide), inc 2 (by decide),
    inc 3 (by decide), inc 4 (by decide), sgn 0 (by decide), sgn 1 (by decide),
    sgn 2 (by decide), sgn 3 (by decide)⟩

theorem registeredShortestTwo :
  let I := Fin 15
  let E := I × I
  ∃ h : I → I → I → Bool,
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
  K ∧ h 6 7 8=true ∧ h 6 7 9=true ∧ h 6 8 9=false ∧ h 7 8 9=false ∧
  (¬ ∃ a p, C true 5 a p) ∧ (¬ ∃ a p, C false 6 a p) ∧ M 4 4 ∧ M 3 5 ∧
  (∃ a p, C false 5 a p) ∧
  (∀ a b p q, C false 5 a p → C true 4 b q → ¬ (p=q ∨ L p q)) ∧
  ∃ a b p m q, C false 5 a p ∧ L p m ∧ L m q ∧ C true 4 b q := by
  dsimp only
  obtain ⟨s1,s2,s3,s4⟩ := tableLaws.central
  refine ⟨table, ?_, s1, s2, s3, s4, ?_, ?_, ?_, ?_, ⟨0, (3,14), explicitPath.1⟩,
    noShortPath, 0, 0, (3,14), (9,13), (11,12), explicitPath⟩
  · intro a b c d ab bc cd
    exact tableLaws.packet ab bc cd
  · intro w
    obtain ⟨a,p,w⟩ := w
    exact tableLaws.noPos (chain5Data w)
  · intro w
    obtain ⟨a,p,w⟩ := w
    exact tableLaws.noNeg (chain6Data w)
  · intro a p q pos neg equal
    have n := chain4Data neg
    rw [← equal] at n
    exact tableLaws.apart44 (chain4Data pos) n
  · intro a p q pos neg equal
    have n := chain5Data neg
    rw [← equal] at n
    obtain ⟨ap,pp,sp⟩ := chain3Data pos
    exact tableLaws.apart35 ap pp sp n
#print axioms registeredShortestTwo
end E107DepthTwo
