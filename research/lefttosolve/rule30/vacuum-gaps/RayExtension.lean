import PeriodicRay
import VacuumGap

namespace Rule30Ray
open Rule30PairSeparation Rule30VacuumGap

private def distance (L i : Int) := (L-i).toNat
private def pos (L : Int) (p : Nat) (i : Int) := i+((distance L i*p:Nat):Int)

private theorem far (L i : Int) (p : Nat) (hp : 0<p) : L≤pos L p i := by
  have le : distance L i≤distance L i*p := by
    have z:=Nat.mul_le_mul_left (distance L i) (show 1≤p by omega)
    simpa only [Nat.mul_one] using z
  unfold pos
  have clipped : L-i≤((distance L i:Nat):Int) := by unfold distance; omega
  omega

private theorem many {row : Int→Bool} {L : Int} {p : Nat} (per : Ray row L p)
    (i : Int) (hi : L≤i) (k : Nat) : row (i+((k*p:Nat):Int))=row i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have shifted : L≤i+((k*p:Nat):Int) := by omega
    rw [Nat.succ_mul,Int.natCast_add,←Int.add_assoc,per _ shifted,ih]

private theorem agree_shifts {row : Int→Bool} {L : Int} {p : Nat} (per : Ray row L p)
    (i : Int) (k n : Nat) (a : L≤i+((k*p:Nat):Int)) (b : L≤i+((n*p:Nat):Int)) :
    row (i+((k*p:Nat):Int))=row (i+((n*p:Nat):Int)) := by
  have first:=many per _ a n
  have second:=many per _ b k
  have pos' : i+((k*p:Nat):Int)+((n*p:Nat):Int)=i+((n*p:Nat):Int)+((k*p:Nat):Int) := by omega
  rw [pos'] at first
  exact first.symm.trans second

def filled (row : Int→Bool) (L : Int) (p : Nat) (i : Int) := row (pos L p i)

theorem filled_agrees (row : Int→Bool) (L : Int) (p : Nat) (per : Ray row L p) (i : Int)
    (hi : L≤i) : filled row L p i=row i := many per i hi (distance L i)

theorem filled_period (row : Int→Bool) (L : Int) (p : Nat) (hp : 0<p) (per : Ray row L p)
    (i : Int) : filled row L p (i+(p:Int))=filled row L p i := by
  let j:=i+(p:Int)
  have e : pos L p j=i+(((distance L j+1)*p:Nat):Int) := by
    change i+(p:Int)+((distance L j*p:Nat):Int)=i+(((distance L j+1)*p:Nat):Int)
    rw [Nat.succ_mul,Int.natCast_add]
    omega
  have left:=far L j p hp
  rw [e] at left
  change row (pos L p j)=row (pos L p i)
  rw [e]
  exact agree_shifts per i _ _ left (far L i p hp)

private theorem propagate (u : Nat→Int→Bool) (law : RuleLaw u) (p : Nat)
    (per : ∀i, u 0 (i+(p:Int))=u 0 i) (t : Nat) (i : Int) : u t (i+(p:Int))=u t i := by
  induction t generalizing i with
  | zero => exact per i
  | succ t ih =>
    rw [law t (i+(p:Int)),law t i,show i+(p:Int)-1=i-1+(p:Int) by omega,
      show i+(p:Int)+1=i+1+(p:Int) by omega,ih (i-1),ih i,ih (i+1)]

private theorem all_white (v : Int→Bool) (p : Nat) (hp : 0<p)
    (per : ∀i,v (i+(p:Int))=v i) (R : Int) (off : ∀i,R≤i → v i=false) (j : Int) :
    v j=false := by
  have e:=many (row:=v) (L:=j) (p:=p) (fun i _=>per i) j (by omega) (distance R j)
  exact e.symm.trans (off _ (far R j p hp))

/-- A whole white output ray has an exact, spatially periodic inverse
continuation on its entire right light-cone ray. -/
theorem extend_vacuum (x : Nat→Int→Bool) (law : RuleLaw x) (t : Nat) (R : Int)
    (off : ∀j, R≤j → x t j=false) :
    ∃u : Nat→Int→Bool, RuleLaw u ∧ (∀j, u t j=false) ∧
      (∀j, R-(t:Int)≤j → u 0 j=x 0 j) ∧
      (∀i, u 0 (i+((12^t:Nat):Int))=u 0 i) := by
  let L:=R-(t:Int)
  let p:=12^t
  have hp : 0<p := Nat.pow_pos (by decide : 0<12)
  have top : Ray (x (0+t)) R 1 := by
    intro i hi
    simp only [Nat.zero_add]
    rw [off _ (by omega),off _ hi]
  have per : Ray (x 0) L p := by
    simpa only [Nat.one_mul] using pull x law t 0 R 1 top
  let u:=evolution (filled (x 0) L p)
  have ul : RuleLaw u := evolution_law _
  have init (i : Int) (li : L≤i) : u 0 i=x 0 i := filled_agrees _ _ _ per i li
  have periodic (i : Int) : u 0 (i+(p:Int))=u 0 i := filled_period _ _ _ hp per i
  refine ⟨u,ul,?_,init,periodic⟩
  intro j
  apply all_white (u t) p hp (propagate u ul p periodic t) R
  intro k rk
  have e:=right_cone u x ul law L init t k (by dsimp [L]; omega)
  exact e.trans (off k rk)

end Rule30Ray
#print axioms Rule30Ray.filled_agrees
#print axioms Rule30Ray.filled_period
#print axioms Rule30Ray.extend_vacuum
