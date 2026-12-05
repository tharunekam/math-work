import BlackHealing
import ClockGeometry

namespace Rule30BlackSlope
open Rule30BlackHealing Rule30AdaptiveRun Rule30LeftClocks Rule30PairSeparation Rule30SettledRun

theorem earlier (x : Nat→Int→Bool) (law : RuleLaw x) (a n s : Nat) (sa : s≤a)
    (run : ∀k<n,x (a+k) 0=true) (z : Int)
    (lo : -((n:Int)+(s:Int))<z) (hi : z≤ -4*(s:Int)) :
    x (a-s) z=checker z := by
  refine backward_strip x law s (a-s) n ?_ z lo hi
  intro k hk
  rw [show a-s+s=a by omega]
  exact run k hk

theorem marker_retreat (x : Nat→Int→Bool) (law : RuleLaw x) (a K n r : Nat)
    (kr : K≤r) (room : r+2≤a)
    (mark : Mark x (a-(a-(r+2))/5) r)
    (run : ∀k<n,x (a+k) 0=true) : 5*n+3*K≤3*a+12 := by
  let s:=(a-(r+2))/5
  have sa : s≤a := by dsimp [s]; omega
  have above : r+2≤a-5*s := by dsimp [s]; omega
  have below : a-5*s≤r+6 := by dsimp [s]; omega
  by_contra no
  have start : a<n+r+2*s := by omega
  have first := earlier x law a n s sa run ((r:Int)-((a-s:Nat):Int)) (by omega) (by omega)
  have second := earlier x law a n s sa run ((r:Int)+2-((a-s:Nat):Int)) (by omega) (by omega)
  have off : x (a-s) ((r:Int)-((a-s:Nat):Int))=false := mark.1
  have on : x (a-s) ((r:Int)+2-((a-s:Nat):Int))=true := mark.2
  rw [off] at first
  rw [on,show (r:Int)+2-((a-s:Nat):Int)=((r:Int)-((a-s:Nat):Int))+2 by omega,shift2] at second
  have bad : false=true := first.trans second.symm
  cases bad

theorem patch_retreat (x : Nat→Int→Bool) (seed : Rule30WhiteGap.single x)
    (law : RuleLaw x) (a K n B p : Nat) (positive : 0<p) (room : B≤a)
    (wide : 2*(p+1)≤B) (scale : 3*K+10*(p+1)≤3*B+4)
    (clock : ∀i, i≤B → ∀q, orbitPair x i (a-(a-B)/5+q+p)=orbitPair x i (a-(a-B)/5+q))
    (run : ∀k<n,x (a+k) 0=true) : 5*n+3*K≤3*a+12 := by
  let s:=(a-B)/5
  let L:=B-2*(p+1)
  have sa : s≤a := by dsimp [s]; omega
  have up : B≤a-5*s := by dsimp [s]; omega
  have down : a-5*s≤B+4 := by dsimp [s]; omega
  by_contra no
  have left : a<n+L+2*s := by dsimp [L]; omega
  have exclude := no_periodic_patch x (fun _ j=>checker j) seed law checker_law
    (a-s) L (B-1) p 1 positive (by decide) (by dsimp [L]; omega)
    (fun i hi=>clock i (by omega)) (fun _ _=>rfl)
  apply exclude
  intro z lo hi
  exact earlier x law a n s sa run z (by omega) (by omega)

end Rule30BlackSlope
#print axioms Rule30BlackSlope.earlier
#print axioms Rule30BlackSlope.marker_retreat
#print axioms Rule30BlackSlope.patch_retreat
