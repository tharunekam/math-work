import Std
namespace W163.TwoPencil

theorem crossPatterns (x y a b c d t : Bool) :
    (((x ^^ a ^^ c) = t) ∧ ((x ^^ b ^^ d) = t) ∧
     ((y ^^ a ^^ b) = t) ∧ ((y ^^ c ^^ d) = t)) ↔
    (b = (a ^^ y ^^ t) ∧ c = (a ^^ x ^^ t) ∧ d = (a ^^ x ^^ y)) := by
  cases x <;> cases y <;> cases a <;> cases b <;> cases c <;> cases d <;> cases t <;> decide

theorem complementaryPattern (a x y t : Bool) :
    ((!a ^^ y ^^ t) = !(a ^^ y ^^ t)) ∧
    ((!a ^^ x ^^ t) = !(a ^^ x ^^ t)) ∧
    ((!a ^^ x ^^ y) = !(a ^^ x ^^ y)) := by
  cases a <;> cases x <;> cases y <;> cases t <;> decide

abbrev Lift := (Bool × Bool) × (Bool × Bool)
def row (z : Lift) : Bool × Bool := (z.1.2, z.2.2)
def column (z : Lift) : Bool × Bool := (z.1.1, z.2.1)

theorem transversalExists (r c : Bool × Bool) :
    ∃ z : Lift, row z = r ∧ column z = c := by
  exact ⟨((c.1, r.1), (c.2, r.2)), by cases r; rfl, by cases c; rfl⟩

theorem transversalUnique (z w : Lift) (hr : row z = row w)
    (hc : column z = column w) : z = w := by
  rcases z with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases w with ⟨⟨e,f⟩,⟨g,h⟩⟩
  have hbf : b = f := congrArg Prod.fst hr
  have hdh : d = h := congrArg Prod.snd hr
  have hae : a = e := congrArg Prod.fst hc
  have hcg : c = g := congrArg Prod.snd hc
  subst f
  subst h
  subst e
  subst g
  rfl

def weight (a : Bool) : Nat := if a then 9 else 23

theorem cornerLower (a b c d : Bool) :
    85698 ≤ weight a * weight b * weight c * weight d +
      weight (!a) * weight (!b) * weight (!c) * weight (!d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem exactCorner : 85698 = 2 * 9^2 * 23^2 := by decide
theorem marginalCertificate : 9 * 896 ≤ 32 * 254 := by decide

#print axioms crossPatterns
#print axioms complementaryPattern
#print axioms transversalExists
#print axioms transversalUnique
#print axioms cornerLower
#print axioms exactCorner
#print axioms marginalCertificate

end W163.TwoPencil
