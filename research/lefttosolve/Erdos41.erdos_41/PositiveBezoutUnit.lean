module
prelude
public import Init.Data.Nat.Coprime
public import Init.Data.Int.OfNat
public import Init.Grind
public import Init.GrindInstances.Ring.Int
public import Init.Omega

@[expose] public section
namespace Erdos41.PositiveBezoutUnit

private theorem bezout (a b : Nat) : ∃s t : Int,(a:Int)*s+(b:Int)*t=(Nat.gcd a b:Int) := by
  induction a,b using Nat.gcd.induction with
  | H0 n => exact ⟨0,1,by simp⟩
  | H1 m n _ ih =>
    obtain ⟨x,y,eq⟩ := ih
    refine ⟨y-(n/m:Nat)*x,x,?_⟩
    rw [Nat.gcd_rec]
    have div := congrArg Int.ofNat (Nat.div_add_mod n m)
    change ((m*(n/m)+n%m:Nat):Int)=(n:Int) at div
    rw [Int.natCast_add,Int.natCast_mul] at div
    calc
      _ = (m:Int)*y+((n:Int)-(m:Int)*(n/m:Nat))*x := by grind
      _ = _ := by rw [show (n:Int)-(m:Int)*(n/m:Nat)=(n%m:Nat) by omega]; grind

/-- A positive reduced numerator has a nonnegative modular reciprocal,
with a nonnegative quotient witness. -/
theorem unit (p q : Nat) (ppos : 0<p) (qpos : 0<q) (coprime : Nat.Coprime p q) :
    ∃u v : Nat,p*u=q*v+1 := by
  obtain ⟨s,t,st⟩ := bezout p q
  rw [coprime.gcd_eq_one] at st
  let k := s.natAbs+t.natAbs+1
  have sk : -s≤(k:Int) := by dsimp only [k]; omega
  have tk : t≤(k:Int) := by dsimp only [k]; omega
  have pk : k≤p*k := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right k ppos
  have qk : k≤q*k := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right k qpos
  let U := s+(q*k:Nat)
  let V := (p*k:Nat)-t
  have up : 0≤U := by dsimp only [U]; omega
  have vp : 0≤V := by dsimp only [V]; omega
  refine ⟨U.toNat,V.toNat,?_⟩
  apply Int.ofNat_inj.mp
  change ((p*U.toNat:Nat):Int)=((q*V.toNat+1:Nat):Int)
  rw [Int.natCast_add,Int.natCast_mul,Int.natCast_mul,Int.toNat_of_nonneg up,Int.toNat_of_nonneg vp]
  dsimp only [U,V]
  rw [Int.natCast_mul,Int.natCast_mul]
  grind

end Erdos41.PositiveBezoutUnit
#print axioms Erdos41.PositiveBezoutUnit.unit
