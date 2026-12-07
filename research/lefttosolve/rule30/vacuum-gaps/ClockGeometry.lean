import AdaptiveClocks
import TwoJumpMarks

/-! Moving-edge clock geometry for the genuine single seed. -/
namespace Rule30AdaptiveRun
open Rule30LeftClocks Rule30PairSeparation Rule30SettledRun

/-- The first two coordinates are immediately outside the moving edge. -/
def site (x : Nat → Int → Bool) (j t : Nat) := x t ((j:Int)-2-(t:Int))

theorem site_base (x : Nat → Int → Bool) (seed : Rule30WhiteGap.single x) (law : RuleLaw x)
    (t : Nat) : site x 0 t=false ∧ site x 1 t=false := by
  constructor <;> apply Rule30WhiteGap.outside x law seed t _ <;> omega

theorem site_chain (x : Nat → Int → Bool) (law : RuleLaw x) : Chain (site x) := by
  intro j t
  unfold site
  rw [law]
  rw [show ((j+2:Nat):Int)-2-((t+1:Nat):Int)-1=(j:Int)-2-(t:Int) by omega,
      show ((j+2:Nat):Int)-2-((t+1:Nat):Int)=((j+1:Nat):Int)-2-(t:Int) by omega,
      show ((j+1:Nat):Int)-2-(t:Int)+1=((j+2:Nat):Int)-2-(t:Int) by omega]

theorem pair_shape (x : Nat → Int → Bool) (j t : Nat) :
    orbitPair x j t=(site x j t,site x (j+1) t) := by
  unfold site orbitPair
  rw [show ((j+1:Nat):Int)-2=(j:Int)-1 by omega]

theorem pair_clock (x : Nat → Int → Bool) (h T p a j : Nat)
    (pref : Prefix (site x) h T p) (settled : T≤a) (inside : j+1≤h) (t : Nat) :
    orbitPair x j (a+t+p)=orbitPair x j (a+t) := by
  rw [pair_shape,pair_shape,pref j (by omega) (a+t) (by omega),
    pref (j+1) inside (a+t) (by omega)]

theorem actual_mark (x : Nat → Int → Bool) (a i : Nat) (lo : 2≤i)
    (off : site x i a=false) (on : site x (i+2) a=true) : Mark x a (i-2) := by
  unfold Mark
  unfold site at off on
  rw [show ((i-2:Nat):Int)-(a:Int)=(i:Int)-2-(a:Int) by omega,
    show ((i-2:Nat):Int)+2-(a:Int)=((i+2:Nat):Int)-2-(a:Int) by omega]
  exact ⟨off,on⟩

theorem age_covers {P h a : Nat} (pos : 0<P) (outer : 8*P*(h+2)≤a) : h+2≤a := by
  have t := Nat.mul_le_mul_right (h+2) (show 1≤8*P by omega)
  simp only [Nat.one_mul] at t
  omega

end Rule30AdaptiveRun
#print axioms Rule30AdaptiveRun.site_base
#print axioms Rule30AdaptiveRun.site_chain
#print axioms Rule30AdaptiveRun.pair_clock
#print axioms Rule30AdaptiveRun.actual_mark
#print axioms Rule30AdaptiveRun.age_covers
