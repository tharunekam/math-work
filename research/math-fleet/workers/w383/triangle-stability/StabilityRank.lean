import FourStrip

namespace Rule30TriangleStability

def potential (b c d : Bool) : Nat :=
  if d then (if b then 0 else if c then 1 else 2)
  else (if b then (if c then 0 else 3) else (if c then 3 else 6))

def pack6 (a b c d e f : Bool) : Nat :=
  a.toNat+2*(b.toNat+2*(c.toNat+2*(d.toNat+2*(e.toNat+2*f.toNat))))

private def ranks : Array Nat := #[0,0,2,0,8,8,0,10,0,14,0,4,0,0,6,8,0,4,2,10,0,0,0,0,0,10,0,4,6,4,4,0,0,0,0,0,8,8,0,6,0,14,0,4,14,4,0,0,0,4,2,6,0,0,0,0,0,6,0,4,10,4,4,0]

def rawRank (a b c d e f : Bool) := ranks.getD (pack6 a b c d e f) 0

def bad (a b c d e f g : Bool) : Nat :=
  let u:=pack6 a b c d e f+64*g.toNat
  if u=103 ∨ u=115 ∨ u=57 ∨ u=28 ∨ u=78 then 0 else 1

def slack (a b c d e : Bool) : Int :=
  (potential (FourStrip.rule a b c) (FourStrip.rule b c d) (FourStrip.rule c d e):Int)-
    (potential b c d:Int)+4*(FourStrip.mass a b c d:Int)-(FourStrip.white a:Int)-6

theorem potential_cap : ∀ b c d, potential b c d≤6 := by decide
theorem rank_cap : ∀ a b c d e f, rawRank a b c d e f≤14 := by decide
theorem slack_range : ∀ a b c d e, 0≤slack a b c d e ∧ slack a b c d e≤9 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem seven_certificate : ∀ a b c d e f g : Bool,
    4*(bad a b c d e f g:Int)+(rawRank a b c d e f:Int) ≤
      5*(slack b c d e f+slack (FourStrip.rule a b c) (FourStrip.rule b c d)
        (FourStrip.rule c d e) (FourStrip.rule d e f) (FourStrip.rule e f g))+
      (rawRank b c d e f g:Int) := by decide

def rowBad (f : Int → Bool) (z : Int) :=
  bad (f (z-1)) (f z) (f (z+1)) (f (z+2)) (f (z+3)) (f (z+4)) (f (z+5))

def rowRank (f : Int → Bool) (z : Int) :=
  rawRank (f (z-1)) (f z) (f (z+1)) (f (z+2)) (f (z+3)) (f (z+4))

def rowSlack (f : Int → Bool) (z : Int) :=
  slack (f z) (f (z+1)) (f (z+2)) (f (z+3)) (f (z+4))

def rowPotential (f : Int → Bool) (z : Int) :=
  potential (f (z+1)) (f (z+2)) (f (z+3))

theorem rowSlack_coboundary (x : Nat → Int → Bool)
    (law : ∀ t z, x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (t : Nat) (z : Int) :
    rowSlack (x t) z=(rowPotential (x (t+1)) z:Int)-(rowPotential (x t) z:Int)+
      4*(FourStrip.stripe (x t) z:Int)-(FourStrip.white (x t z):Int)-6 := by
  unfold rowSlack slack rowPotential FourStrip.stripe
  simp only [law,show z+1-1=z by omega,show z+2-1=z+1 by omega,
    show z+3-1=z+2 by omega,show z+1+1=z+2 by omega,show z+2+1=z+3 by omega,
    show z+3+1=z+4 by omega]

theorem row_charge (x : Nat → Int → Bool)
    (law : ∀ t z, x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (t : Nat) (z : Int) :
    4*(rowBad (x t) z:Int)+(rowRank (x t) z:Int) ≤
      5*(rowSlack (x t) z+rowSlack (x (t+1)) z)+(rowRank (x t) (z+1):Int) := by
  unfold rowBad rowRank rowSlack
  simp only [law,show z+1-1=z by omega,show z+2-1=z+1 by omega,
    show z+3-1=z+2 by omega,show z+4-1=z+3 by omega,
    show z+1+1=z+2 by omega,show z+2+1=z+3 by omega,show z+3+1=z+4 by omega,
    show z+4+1=z+5 by omega,show z+1+2=z+3 by omega,show z+1+3=z+4 by omega,
    show z+1+4=z+5 by omega]
  exact seven_certificate _ _ _ _ _ _ _

end Rule30TriangleStability
#print axioms Rule30TriangleStability.slack_range
#print axioms Rule30TriangleStability.seven_certificate
#print axioms Rule30TriangleStability.rowSlack_coboundary
#print axioms Rule30TriangleStability.row_charge
