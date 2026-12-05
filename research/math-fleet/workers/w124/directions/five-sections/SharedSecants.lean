import Std
/-!
If two projected sets induce complementary direction triples on two distinct
blocks, the total number of signed planes above the two sets is at most two.
The arithmetic hypotheses are the multiplicity and agreement counts proved in
the accompanying geometric argument. The final lemmas apply the edge bound
to the three concrete cycles found by complete projection enumeration.
-/
namespace MO460505.SharedSecants

theorem twoSharedBlocks (a b savedA savedB : Nat)
    (maxA : a ≤ 2) (maxB : b ≤ 2)
    (onceA : savedA ≤ a-1) (onceB : savedB ≤ b-1)
    (seats : 2*(a+b) ≤ 4+savedA+savedB) :
    a+b ≤ 2 := by omega

theorem triangle (a b c d e : Nat) (ab : a+b≤2) (bc : b+c≤2)
    (ca : c+a≤2) (md : d≤2) (me : e≤2) : a+b+c+d+e≤7 := by omega

theorem quadrilateral (a b c d e : Nat) (ab : a+b≤2) (cd : c+d≤2)
    (me : e≤2) : a+b+c+d+e≤6 := by omega

theorem pentagon (a b c d e : Nat) (ab : a+b≤2) (bc : b+c≤2)
    (cd : c+d≤2) (de : d+e≤2) (ea : e+a≤2) : a+b+c+d+e≤5 := by omega

#print axioms twoSharedBlocks
#print axioms triangle
#print axioms quadrilateral
#print axioms pentagon
end MO460505.SharedSecants
