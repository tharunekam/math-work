import WhiteGap

/-! An alternating interval at one time determines a narrower interval one
step earlier. The four-output inverse implication is the one used in sponsor
record R30-20261025-0554f7 by Jean-Pierre Goux and Claude. -/
namespace Rule30WhitePopulation
open Rule30WhiteProfile Rule30WhiteGap

private theorem four : ∀v a b c d e f : Bool,
    rule a b c=(!v) → rule b c d=v → rule c d e=(!v) → rule d e f=v → a=v := by decide

theorem backward_interval (x : Nat→Int→Bool) (law : correct x) (phase : Int→Bool)
    (alt : ∀i, phase (i+1)= !(phase i)) (s A : Nat) (L H : Int)
    (start : ∀z, L<z → z<H → x (A+s) z=phase z)
    (z : Int) (lo : L-(s:Int)<z) (hi : z<H-4*(s:Int)) : x A z=phase z := by
  induction s generalizing A z with
  | zero => exact start z (by omega) (by omega)
  | succ s ih =>
    have later (i : Int) (il : L-(s:Int)<i) (iu : i<H-4*(s:Int)) :
        x (A+1) i=phase i := by
      apply ih
      · intro j jl jh
        rw [show A+1+s=A+(s+1) by omega]
        exact start j jl jh
      · exact il
      · exact iu
    have two (i : Int) : phase (i+2)=phase i := by
      rw [show i+2=(i+1)+1 by omega,alt,alt,Bool.not_not]
    have three : phase (z+3)= !(phase z) := by
      rw [show z+3=(z+1)+2 by omega,two,alt]
    have four' : phase (z+4)=phase z := by
      rw [show z+4=(z+2)+2 by omega,two,two]
    have e1 := (law A (z+1)).symm.trans ((later (z+1) (by omega) (by omega)).trans (alt z))
    have e2 := (law A (z+2)).symm.trans ((later (z+2) (by omega) (by omega)).trans (two z))
    have e3 := (law A (z+3)).symm.trans ((later (z+3) (by omega) (by omega)).trans three)
    have e4 := (law A (z+4)).symm.trans ((later (z+4) (by omega) (by omega)).trans four')
    rw [show z+1-1=z by omega,show z+1+1=z+2 by omega] at e1
    rw [show z+2-1=z+1 by omega,show z+2+1=z+3 by omega] at e2
    rw [show z+3-1=z+2 by omega,show z+3+1=z+4 by omega] at e3
    rw [show z+4-1=z+3 by omega,show z+4+1=z+5 by omega] at e4
    exact four (phase z) _ _ _ _ _ _ e1 e2 e3 e4

def oddPhase (i : Int) : Bool := decide (i%2=1)

theorem odd_alt (i : Int) : oddPhase (i+1)= !(oddPhase i) := by
  by_cases e : i%2=1
  · simp [oddPhase,e,show (i+1)%2≠1 by omega]
  · simp [oddPhase,e,show (i+1)%2=1 by omega]

theorem front_run_bound (x : Nat→Int→Bool) (law : correct x) (seed : single x)
    (a d n : Nat) (hd : 0<d) (start : FrontState (fun j : Nat=>x a (j:Int)) d)
    (run : ∀k<n, x (a+k) 0=false) : 5*n≤3*a+2*d+12 := by
  have na : n≤a := by have h:=single_seed_bound x law seed a n run; omega
  by_cases room : d+2≤a
  · let s:=(a-d-2)/5
    have lower : d+2≤a-5*s := by dsimp [s]; omega
    have upper : a-5*s≤d+6 := by dsimp [s]; omega
    have age : 0<a-s := by dsimp [s]; omega
    have earlier (z : Int) (lo : -((n:Int)+(s:Int))<z) (hi : z< -(d:Int)-4*(s:Int)) :
        x (a-s) z=oddPhase z := by
      apply backward_interval x law oddPhase odd_alt s (a-s) (-(n:Int)) (-(d:Int))
      · intro j jl jh
        have age' : a-s+s=a := by dsimp [s]; omega
        rw [age']
        let m:=(-j).toNat
        have jrep : -(m:Int)=j := by dsimp [m]; omega
        have he:=forced_initial x law hd start run m (by dsimp [m]; omega)
        rw [jrep] at he
        have above : d<m := by dsimp [m]; omega
        have eq : (m%2=1) ↔ j%2=1 := by dsimp [m]; omega
        simpa [pattern,oddPhase,show m≠d by omega,above,eq] using he
      · omega
      · exact hi
    by_contra no
    have reach : a<n+2*s := by omega
    let z : Int := -((a-s:Nat):Int)
    have e0 := earlier z (by dsimp [z]; omega) (by dsimp [z]; omega)
    have e1 := earlier (z+1) (by dsimp [z]; omega) (by dsimp [z]; omega)
    have on0 : x (a-s) z=true := (edges x law seed (a-s)).1
    have on1 : x (a-s) (z+1)=true := by
      have h:=left_inner x law seed (a-s-1)
      rwa [show a-s-1+1=a-s by omega, show -((a-s-1:Nat):Int)=z+1 by dsimp [z]; omega] at h
    rw [on0] at e0
    rw [on1,odd_alt,←e0] at e1
    cases e1
  · omega
end Rule30WhitePopulation
#print axioms Rule30WhitePopulation.backward_interval
#print axioms Rule30WhitePopulation.front_run_bound
