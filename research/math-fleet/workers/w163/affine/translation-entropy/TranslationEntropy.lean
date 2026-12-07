import Std

namespace W163.TranslationEntropy

def tri (a b c : Bool) : Bool := (a ^^ b) ^^ c

theorem differenceTriangle (a b c a' b' c' : Bool) :
    tri a b c = tri a' b' c' →
    tri (a ^^ a') (b ^^ b') (c ^^ c') = false := by
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> decide

theorem anchorCut (ab ao bo : Bool) :
    tri ab ao bo = false → ab = (ao ^^ bo) := by
  cases ab <;> cases ao <;> cases bo <;> decide

theorem propagate (a b c d : Bool) :
    (a ^^ b) = (c ^^ d) → a = c → b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem interchange (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

inductive Reach {α : Type u} (adj : α → α → Prop) (root : α) : α → Prop where
  | base : Reach adj root root
  | step {x y : α} : Reach adj root x → adj x y → Reach adj root y

theorem equalAlongPath {α : Type u} {adj : α → α → Prop}
    {root x : α} (g h : α → Bool)
    (hroot : g root = h root)
    (hedge : ∀ a b, adj a b → (g a ^^ g b) = (h a ^^ h b))
    (path : Reach adj root x) : g x = h x := by
  induction path with
  | base => exact hroot
  | step p hxy ih => exact propagate _ _ _ _ (hedge _ _ hxy) ih

#print axioms differenceTriangle
#print axioms anchorCut
#print axioms propagate
#print axioms interchange
#print axioms equalAlongPath
end W163.TranslationEntropy
