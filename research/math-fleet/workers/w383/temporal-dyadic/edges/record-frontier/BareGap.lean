prelude
import Init.Omega
import Init.Data.Int.Pow

namespace Rule30BareGap

abbrev Orbit := Nat → Int → Bool
def Law (x : Orbit) := ∀t z,x (t+1) z=(x t (z-1) ^^ (x t z || x t (z+1)))

private theorem shrink (x : Orbit) (law : Law x) (p k : Nat) (z : Int)
    (white : ∀v,z-(k:Int)≤v → v≤z+(k:Int) → x p v=false) : x (p+k) z=false := by
  induction k generalizing z with
  | zero => simpa only [Nat.add_zero] using white z (by omega) (by omega)
  | succ k ih =>
    rw [Nat.add_succ,law,
      ih (z-1) (fun v l h=>white v (by omega) (by omega)),
      ih z (fun v l h=>white v (by omega) (by omega)),
      ih (z+1) (fun v l h=>white v (by omega) (by omega))] <;> rfl

private theorem lead (x : Orbit) (law : Law x) (p : Nat) (l b : Int)
    (edge : x p l=true) (white : ∀z,l<z → z≤b → x p z=false)
    (u : Nat) (room : l+2*(u:Int)≤b) :
    x (p+u) (l+(u:Int))=true ∧
      ∀z,l+(u:Int)<z → z≤b-(u:Int) → x (p+u) z=false := by
  induction u with
  | zero => simpa using And.intro edge white
  | succ u ih =>
    have old:=ih (by omega)
    constructor
    · rw [Nat.add_succ,law,show l+((u+1:Nat):Int)-1=l+(u:Int) by omega,
        old.1,old.2 _ (by omega) (by omega),old.2 _ (by omega) (by omega)] <;> rfl
    · intro z lo hi
      rw [Nat.add_succ,law,old.2 _ (by omega) (by omega),
        old.2 _ (by omega) (by omega),old.2 _ (by omega) (by omega)] <;> rfl

/-- A white spatial gap with a black left endpoint gives an exact next stationary hit. -/
theorem next_hit (x : Orbit) (law : Law x) (p e : Nat) (lo : p≤e) (hi : e<2*p)
    (edge : x p ((p:Int)-(e:Int))=true)
    (white : ∀z,(p:Int)-(e:Int)<z → z<(p:Int) → x p z=false) :
    x e 0=true ∧ ∀t,p≤t → t<e → x t 0=false := by
  have v:=(lead x law p ((p:Int)-(e:Int)) ((p:Int)-1) edge
    (fun z l h=>white z l (by omega)) (e-p) (by omega)).1
  rw [show p+(e-p)=e by omega,show (p:Int)-(e:Int)+((e-p:Nat):Int)=0 by omega] at v
  refine ⟨v,?_⟩
  intro t lower upper
  have g:=shrink x law p (t-p) 0 (fun z l h=>white z (by omega) (by omega))
  rwa [show p+(t-p)=t by omega] at g

def HalfCounts (B : Nat → Nat) := ∀q : Nat,∃N,∀n,N≤n →
    q*n≤2*q*B n+n ∧ 2*q*B n≤q*n+n

/-- The exact half-density count inequalities force every late constant-count
interval to have length o(p), with integer error precision k. -/
theorem bound_plateaus (B : Nat → Nat) (half : HalfCounts B) (k : Nat) :
    ∃N,∀p e,N≤p → p≤e → B e=B p → k*(e-p)≤p := by
  obtain ⟨N,h⟩:=half (2*k+1)
  refine ⟨N,?_⟩
  intro p e size large eq
  have atE:=(h e (by omega)).1
  have atP:=(h p size).2
  rw [eq] at atE
  have c : (2*k+1)*e≤(2*k+1)*p+p+e:=by omega
  have normal (v : Nat) : (2*k+1)*v=k*v+k*v+v := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.two_mul]
  rw [normal e,normal p] at c
  have split : k*e=k*p+k*(e-p) := by rw [←Nat.mul_add]; congr 1; omega
  omega

end Rule30BareGap
#print axioms Rule30BareGap.next_hit
#print axioms Rule30BareGap.bound_plateaus
