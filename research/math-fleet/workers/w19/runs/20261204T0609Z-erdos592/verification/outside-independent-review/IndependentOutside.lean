import W19OutsideTriangle
open W19CursorTransfer W19PlainFinish W19ControlShape W19OutsideTriangle
theorem outsideLiteral {d : ℕ} (f : ℕ → ℕ) (hf : StrictMono f)
    (P : Option (Value (d+1) × Value (d+1) × Bool) → Prop)
    (hb : ¬ P none) (side : ∀ x y b, P (some (x,y,b)) → b=false)
    (floor : ℕ) (w : PairTurn f P true (root d) (root d) floor) :
    ∃ x y z,P (some (x,y,false)) ∧ P (some (x,z,false)) ∧ P (some (y,z,false)) :=
  outsideTriangle ⟨f,hf,P,hb,side⟩ floor w
#print axioms outsideLiteral
#print axioms W19OutsideTermination.fromShared
