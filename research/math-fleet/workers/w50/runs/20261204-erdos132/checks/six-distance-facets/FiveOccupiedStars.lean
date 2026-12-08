import SixPinClique

namespace Erdos132.SixPinClique

def fill (a b c d e : Nat) (hue : Nat → Nat → Nat) : State :=
  ⟨[a,b,c,d,e],[hue a b,hue a c,hue b c,hue a d,hue b d,hue c d,
    hue a e,hue b e,hue c e,hue d e]⟩

theorem five_reachable (p : Bank) (a b c d e : Nat) (hue : Nat → Nat → Nat)
    (order : a<b ∧ b<c ∧ c<d ∧ d<e)
    (single : ∀x∈[a,b,c,d,e],x∈p.stars)
    (pair : ∀x∈[a,b,c,d,e],∀y∈[a,b,c,d,e],x<y → hue x y∈colors p x y) :
    Reachable p 5 (fill a b c d e hue) := by
  have one : Reachable p 1 ⟨[a],[]⟩ :=
    Reachable.next Reachable.start (single a (by simp)) (by simp) Fits.empty
  have two : Reachable p 2 ⟨[a,b],[hue a b]⟩ := by
    apply Reachable.next one (single b (by simp)) (by simpa using order.1)
    exact .more (pair a (by simp) b (by simp) (by omega)) .empty
  have three : Reachable p 3 ⟨[a,b,c],[hue a b,hue a c,hue b c]⟩ := by
    apply Reachable.next two (single c (by simp)) (by simp;omega)
    exact .more (pair a (by simp) c (by simp) (by omega))
      (.more (pair b (by simp) c (by simp) (by omega)) .empty)
  have four : Reachable p 4 ⟨[a,b,c,d],[hue a b,hue a c,hue b c,hue a d,hue b d,hue c d]⟩ := by
    apply Reachable.next three (single d (by simp)) (by simp;omega)
    exact .more (pair a (by simp) d (by simp) (by omega))
      (.more (pair b (by simp) d (by simp) (by omega))
      (.more (pair c (by simp) d (by simp) (by omega)) .empty))
  apply Reachable.next four (single e (by simp)) (by simp;omega)
  exact .more (pair a (by simp) e (by simp) (by omega))
    (.more (pair b (by simp) e (by simp) (by omega))
    (.more (pair c (by simp) e (by simp) (by omega))
    (.more (pair d (by simp) e (by simp) (by omega)) .empty)))

end Erdos132.SixPinClique
#print axioms Erdos132.SixPinClique.five_reachable
