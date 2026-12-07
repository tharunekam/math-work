prelude
import EasternBoundary
import FixedWindowRecovery

namespace Rule30WhiteWall
open Rule30SharpFlipTransfer (Orbit Law)
open Rule30WindowRecovery (white_front white_latch)
open Rule30EasternBoundary (eastern_checker)

def white (x : Orbit) (a h : Nat) (z : Int) := ∀i, i<h → x (a+i) z=false
def arrival (x : Orbit) (a h : Nat) (z : Int) := white x a h z ∧ x (a+h) z=true

private theorem first (b : Nat→Bool) (d : Nat) (has : ∃j,j<d ∧ b j=true) :
    ∃m,m<d ∧ b m=true ∧ ∀j,j<m → b j=false := by
  induction d with
  | zero => obtain ⟨j,hj,_⟩:=has; omega
  | succ d ih =>
    by_cases old : ∃j,j<d ∧ b j=true
    · obtain ⟨m,hm,hit,empty⟩:=ih old
      exact ⟨m,by omega,hit,empty⟩
    · obtain ⟨j,hj,hit⟩:=has
      have last : j=d := by
        by_cases lt : j<d
        · exact False.elim (old ⟨j,lt,hit⟩)
        · omega
      subst j
      refine ⟨d,by omega,hit,?_⟩
      intro i hi
      cases val : b i with
      | false => rfl
      | true => exact False.elim (old ⟨i,hi,val⟩)

/-- A white left boundary and an arriving right wall, held white for six
times their separation, force the initial segment between them to be white. -/
theorem initial_blank (x : Orbit) (law : Law x) (a h d : Nat) (z : Int)
    (hd : 2≤d) (long : 6*d≤h) (left : white x a h z)
    (right : arrival x a h (z+(d:Int))) :
    ∀j,j<d → x a (z+(j:Int))=false := by
  intro j hj
  cases v : x a (z+(j:Int)) with
  | false => rfl
  | true =>
    obtain ⟨m,hm,hit,empty⟩:=first (fun i=>x a (z+(i:Int))) d ⟨j,hj,v⟩
    have pos : 0<m := by
      cases m with
      | zero =>
        have l:=left 0 (by omega)
        simpa using (Bool.noConfusion (hit.symm.trans (by simpa using l)) : False)
      | succ m => omega
    let u:=m-1
    have arrival1 := (white_front x law a m z empty hit (fun i hi=>left i (by omega)) u
      (by dsimp [u];omega)).2
    have loc : z+((m-u:Nat):Int)=z+1 := by dsimp [u];omega
    rw [loc] at arrival1
    have keep (s : Nat) (hs : u+s≤h) : x ((a+u)+s) (z+1)=true := by
      apply white_latch x law (a+u) s z _ arrival1
      intro i hi
      rw [Nat.add_assoc]
      exact left _ (by omega)
    let k:=(d-2)/2
    have enough : 9*(k+1)≤h-1-u := by dsimp [k,u];omega
    have hold (s : Nat) (hs : s≤h-u) : x ((a+u)+s) (z+1)=true := keep s (by dsimp [u] at *;omega)
    have u_le : u+1≤h := by dsimp [u];omega
    by_cases even : d=2*k+2
    · have bad:=(eastern_checker x law (a+u) k (h-u) (z+1) (by omega) hold).1
      rw [show (a+u)+(h-u)=a+h by omega,
        show z+1+Int.ofNat (2*k)+1=z+(d:Int) by change z+1+((2*k:Nat):Int)+1=z+(d:Int); omega] at bad
      exact False.elim (Bool.noConfusion (right.2.symm.trans bad))
    · have odd : d=2*k+3 := by dsimp [k] at *;omega
      have bad:=(eastern_checker x law (a+u) k (h-1-u) (z+1) enough
        (fun i hi=>hold i (by omega))).2
      rw [show (a+u)+(h-1-u)=a+(h-1) by omega,
        show z+1+Int.ofNat (2*k)+2=z+(d:Int) by change z+1+((2*k:Nat):Int)+2=z+(d:Int); omega] at bad
      exact False.elim (Bool.noConfusion (bad.symm.trans (right.1 (h-1) (by omega))))

/-- Every interior cell stays white through the terminal row, even though
one or both boundary cells may turn black on that last tick. -/
theorem blank_strip (x : Orbit) (law : Law x) (a h d : Nat) (z : Int)
    (hd : 2≤d) (long : 6*d≤h) (left : white x a h z)
    (right : arrival x a h (z+(d:Int))) (i : Nat) (hi : i≤h) :
    ∀j,0<j → j<d → x (a+i) (z+(j:Int))=false := by
  induction i with
  | zero =>
    intro j _ hj
    simpa using initial_blank x law a h d z hd long left right j hj
  | succ i ih =>
    have before : i<h := by omega
    have region (j : Nat) (hj : j≤d) : x (a+i) (z+(j:Int))=false := by
      by_cases b : j=0
      · subst j;simpa using left i before
      by_cases e : j=d
      · subst j;exact right.1 i before
      exact ih (by omega) j (by omega) (by omega)
    intro j pos lt
    rw [show a+(i+1)=a+i+1 by omega,law,
      show z+(j:Int)-1=z+((j-1:Nat):Int) by omega,
      show z+(j:Int)+1=z+((j+1:Nat):Int) by omega,
      region (j-1) (by omega),region j (by omega),region (j+1) (by omega)]
    rfl

theorem three_arrivals (x : Orbit) (law : Law x) (a h d j : Nat) (z : Int)
    (left : white x a h z) (right : arrival x a h (z+(d:Int)))
    (inside : 0<j ∧ j<d) (middle_black : x (a+h) (z+(j:Int))=true) : h<6*d := by
  by_cases long : 6*d≤h
  · have bad:=blank_strip x law a h d z (by omega) long left right h (Nat.le_refl _) j inside.1 inside.2
    exact False.elim (Bool.noConfusion (middle_black.symm.trans bad))
  · omega

end Rule30WhiteWall
#print axioms Rule30WhiteWall.initial_blank
#print axioms Rule30WhiteWall.blank_strip
#print axioms Rule30WhiteWall.three_arrivals
