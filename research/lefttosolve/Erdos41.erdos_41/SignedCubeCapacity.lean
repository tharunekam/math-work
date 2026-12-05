module
prelude
public import Init

@[expose] public section
namespace Erdos41.SignedCubeCapacity

def hit (candidate target : Int) : Nat := if candidate=target then 1 else 0

private theorem two {x y : Int} (xy : x<y) (s : Int) : hit x s+hit y s≤1 := by
  by_cases a : x=s <;> by_cases b : y=s <;> simp [hit,a,b] <;> omega

private theorem four {x y z w : Int} (xy : x<y) (yz : y<z) (zw : z<w) (s : Int) :
    hit x s+hit y s+hit z s+hit w s≤1 := by
  by_cases a : x=s <;> by_cases b : y=s <;> by_cases c : z=s <;>
    by_cases d : w=s <;> simp [hit,a,b,c,d] <;> omega

/-- Three increasing two-point coordinates have at most three choices at
one prescribed sum. A partition into chains of sizes four, two, two gives
the bound even when positive increments happen to agree. -/
theorem at_most_three (z a b c target : Int) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    hit z target + hit (z+a) target + hit (z+b) target + hit (z+c) target +
    hit (z+a+b) target + hit (z+a+c) target + hit (z+b+c) target +
    hit (z+a+b+c) target ≤ 3 := by
  have h₁ := four (x:=z) (y:=z+a) (z:=z+a+b) (w:=z+a+b+c)
    (by omega) (by omega) (by omega) target
  have h₂ := two (x:=z+b) (y:=z+b+c) (by omega) target
  have h₃ := two (x:=z+c) (y:=z+a+c) (by omega) target
  omega

/-- Integer form of the scalar comparison for the finite one-half cubic
deadline. The positive separation holds at every rational U=p/q≥300. -/
theorem horizon_separation (p q : Int) (hq : 0<q) (scale : 300*q≤p) :
    0 < 302*p^2-81625*(p*q)+124375*q^2 := by
  have id : 302*p^2-81625*(p*q)+124375*q^2 =
      302*(p-300*q)^2 + 99575*(q*(p-300*q)) + 2816875*q^2 := by grind
  have a := Int.sq_nonneg (p-300*q)
  have b := Int.mul_nonneg (show 0≤q by omega) (show 0≤p-300*q by omega)
  have c : 0<q^2 := by
    have t := Int.mul_pos hq hq
    simpa [Int.pow_succ] using t
  rw [id]
  omega

end Erdos41.SignedCubeCapacity

#print axioms Erdos41.SignedCubeCapacity.at_most_three
#print axioms Erdos41.SignedCubeCapacity.horizon_separation
