prelude
import RingFirstHit
import PeriodicFibers

namespace Rule30RingCount
open Rule30WhiteProfile (FrontState)
open Rule30RingOverlap (compatible exceptional finalIndex oddBefore)

private theorem append_end (w s:List Bool) (j:Nat) :
    letter (w++s) (w.length+j)=letter s j := by
  induction w with
  | nil => simp
  | cons b w ih => simpa [letter,Nat.succ_add] using ih

private theorem off_tail (m j:Nat) : letter (List.replicate m false) j=false := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => cases j with
    | zero=>rfl
    | succ j=>exact ih j

private theorem once (m j:Nat) : letter (true::List.replicate m false) j=decide (j=0) := by
  cases j with
  | zero => rfl
  | succ j => simp [letter,off_tail]

private theorem east_of_code (n d:Nat) (w:List Bool) (dp:0<d) (dn:d<n) (width:w.length=n-d-1)
    (i:Nat) (ip:0<i) (id:i≤d) :
    ringRow (encode d w) 0 (i:Int)=decide (i=d) := by
  have len:(encode d w).length=n := by simp [encode,width];omega
  have lo : 0≤((n-i:Nat):Int) := by omega
  have hi : ((n-i:Nat):Int)<(n:Int) := by omega
  have ind : (-(i:Int)%(n:Int)).toNat=n-i := by
    rw [show -(i:Int)=((n-i:Nat):Int)-(n:Int) by omega,Int.sub_emod_right,Int.emod_eq_of_lt lo hi]
    rfl
  simp only [ringRow,len,ind]
  rw [show n-i=(w.length+(d-i))+1 by omega]
  change letter (w++true::List.replicate (d-1) false) (w.length+(d-i))=_
  rw [append_end,once]
  simp [show (d-i=0) ↔ i=d by omega]

theorem code_front (n d:Nat) (w:List Bool) (dp:0<d) (dn:d<n) (width:w.length=n-d-1) :
    FrontState (fun i:Nat=>ringRow (encode d w) 0 (i:Int)) d := by
  constructor
  · intro i hi
    by_cases eq:i=0
    · subst i;simp [ringRow,encode,letter]
    · change ringRow (encode d w) 0 (i:Int)=false
      rw [east_of_code n d w dp dn width i (by omega) (by omega)]
      simp [show i≠d by omega]
  · change ringRow (encode d w) 0 (d:Int)=true
    rw [east_of_code n d w dp dn width d dp (Nat.le_refl d)]
    simp

theorem ring_wrap (w:List Bool) (i:Nat) :
    ringRow w 0 (-((i+w.length:Nat):Int))=ringRow w 0 (-(i:Int)) := by
  simp [ringRow]

theorem code_odd_ends (n d:Nat) (w:List Bool) (odd:n%2=1) (dp:0<d) (dn:d<n)
    (width:w.length=n-d-1) : ¬white (n+1) (encode d w) := by
  have len:(encode d w).length=n := by simp [encode,width];omega
  have wrap:=ring_wrap (encode d w) 0
  rw [len,Nat.zero_add] at wrap
  have result:=Rule30PeriodicFibers.odd_run_ends (ringRow (encode d w)) (fun _ _=>rfl)
    0 n d odd dp dn (code_front n d w dp dn width) (by simpa using wrap)
  simpa [white] using result

theorem code_even_continues (n d:Nat) (w:List Bool) (even:n%2=0) (dp:0<d) (dn:d<n)
    (width:w.length=n-d-1) (streak:white n (encode d w)) :
    ∀k:Nat,white k (encode d w) := by
  have np:0<n := by omega
  have cls:=(white_encode n n d w np (Nat.le_refl _) dp dn width).mp streak
  have comp:compatible n n d:=cls.2 (by omega)
  have form:=((Rule30RingOverlap.unique_overlap n n d np np (Nat.le_refl _)).mp comp).2
  have one:d=1 := by
    unfold finalIndex at form
    simp only [even,true_and] at form
    unfold oddBefore at form
    split at form <;> omega
  clear form
  subst d
  have len:(encode 1 w).length=n := by simp [encode,width];omega
  have full:=Rule30PeriodicFibers.even_run_forever (ringRow (encode 1 w)) (fun _ _=>rfl)
    0 n np even (code_front n 1 w dp dn width) (fun i=>by simpa [len] using ring_wrap (encode 1 w) i)
    (by simpa [white] using streak)
  intro k t _
  simpa using full t

theorem white_vac (m k:Nat) : white k (List.replicate m false) := by
  have rows (t:Nat) (z:Int) : ringRow (List.replicate m false) t z=false := by
    induction t generalizing z with
    | zero => exact off_tail _ _
    | succ t ih => simp [ringRow,ih]
  exact fun t _=>rows t 0

end Rule30RingCount
#print axioms Rule30RingCount.code_front
#print axioms Rule30RingCount.ring_wrap
#print axioms Rule30RingCount.code_odd_ends
#print axioms Rule30RingCount.code_even_continues
