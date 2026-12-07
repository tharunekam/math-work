prelude
import HorizontalCaps

namespace Rule30CapSeparation
open Rule30BlackWitness (Orbit Law)
open Rule30HorizontalCaps (White Cap)

/-- A backward cone of white sites forces a white output. -/
private theorem cone_off (x : Orbit) (law : Law x) (a p : Nat) (z : Int)
    (blank : ∀i : Int,z-(p:Int)≤i → i≤z+(p:Int) → x a i=false) :
    x (a+p) z=false := by
  cases bit : x (a+p) z with
  | false => rfl
  | true =>
    obtain ⟨i,lo,hi,hit⟩:=Rule30BlackWitness.past x law a p z bit
    exact False.elim (Bool.noConfusion (hit.symm.trans (blank i lo hi)))

/-- Through a vacuum cone, the rightmost input is copied to the output. -/
theorem edge_bit (x : Orbit) (law : Law x) (a p : Nat) (z : Int)
    (blank : ∀i : Int,z-(p:Int)≤i → i<z+(p:Int) → x a i=false) :
    x (a+p) z=x a (z+(p:Int)) := by
  induction p generalizing z with
  | zero => simp
  | succ p ih =>
    have west:=cone_off x law a p (z-1) (fun i lo hi=>blank i (by omega) (by omega))
    have mid:=cone_off x law a p z (fun i lo hi=>blank i (by omega) (by omega))
    have east:=ih (z+1) (fun i lo hi=>blank i (by omega) (by omega))
    rw [Nat.add_succ,law,west,mid,east,
      show z+1+(p:Int)=z+((p+1:Nat):Int) by omega] <;> rfl

private theorem third_tick (x : Orbit) (law : Law x) (a : Nat) (z : Int)
    (l : x a (z-2)=false) (m : x a (z-1)=false) (r : x a z=true) :
    x (a+2) z=false := by
  have west : x (a+1) (z-1)=true := by
    rw [law,show z-1-1=z-2 by omega,show z-1+1=z by omega,l,m,r] <;> rfl
  have mid : x (a+1) z=true := by
    rw [law,m,r] <;> rfl
  rw [show a+2=(a+1)+1 by omega,law,west,mid] <;> rfl

/-- After a capped vacuum prefix crosses the cone for p ticks, the third
cell of the left-moving front is forced white two ticks later. -/
theorem front_third (x : Orbit) (law : Law x) (a p : Nat) (r : Int)
    (blank : ∀i : Int,r-2*(p:Int)-2≤i → i<r → x a i=false)
    (hit : x a r=true) : x (a+p+2) (r-(p:Int))=false := by
  let z:=r-(p:Int)
  have l:=cone_off x law a p (z-2) (fun i lo hi=>blank i (by dsimp [z] at *; omega)
    (by dsimp [z] at *; omega))
  have m:=cone_off x law a p (z-1) (fun i lo hi=>blank i (by dsimp [z] at *; omega)
    (by dsimp [z] at *; omega))
  have v:=edge_bit x law a p z (fun i lo hi=>blank i (by dsimp [z] at *; omega)
    (by dsimp [z] at *; omega))
  rw [show z+(p:Int)=r by dsimp [z]; omega,hit] at v
  exact third_tick x law (a+p) z l m v

/-- Here the first physical cap height is p+2 and the second is k+1.
At the first possible black-center return age a+p+3, the later height is at most four. -/
theorem immediate (x : Orbit) (law : Law x) (a p k : Nat)
    (first : Cap x a 0 (p+1)) (later : Cap x (a+p+3) 0 k) : k≤3 := by
  apply Classical.byContradiction
  intro no
  have white : White x (a+1) 0 (p+1) :=
    (Rule30HorizontalCaps.one_step x law a 0 (p+1)).2 (Or.inr first)
  have dark (i : Int) (lo : 1≤i) (hi : i≤3) : x (a+p+3) i=true :=
    later.1 i (by omega) (by omega)
  let r:=(p:Int)+2
  cases b : x (a+1) r with
  | true =>
    have off:=front_third x law (a+1) p r
      (fun i lo hi=>white i (by dsimp [r] at *; omega) (by dsimp [r] at *; omega)) b
    rw [show a+1+p+2=a+p+3 by omega,show r-(p:Int)=2 by dsimp [r]; omega] at off
    exact Bool.noConfusion ((dark 2 (by decide) (by decide)).symm.trans off)
  | false =>
    have wider (i : Int) (lo : -((p:Int)+1)≤i) (hi : i≤r) : x (a+1) i=false := by
      by_cases eq : i=r
      · rwa [eq]
      · exact white i (by omega) (by dsimp [r] at *; omega)
    cases c : x (a+1) (r+1) with
    | true =>
      have off:=front_third x law (a+1) p (r+1)
        (fun i lo hi=>wider i (by dsimp [r] at *; omega) (by omega)) c
      rw [show a+1+p+2=a+p+3 by omega,
        show r+1-(p:Int)=3 by dsimp [r]; omega] at off
      exact Bool.noConfusion ((dark 3 (by decide) (by decide)).symm.trans off)
    | false =>
      have off:=cone_off x law (a+1) (p+2) 1 (fun i lo hi=>by
        by_cases eq : i=r+1
        · rwa [eq]
        · exact wider i (by omega) (by dsimp [r] at *; omega))
      rw [show a+1+(p+2)=a+p+3 by omega] at off
      exact Bool.noConfusion ((dark 1 (by decide) (by decide)).symm.trans off)

end Rule30CapSeparation
#print axioms Rule30CapSeparation.edge_bit
#print axioms Rule30CapSeparation.front_third
#print axioms Rule30CapSeparation.immediate
