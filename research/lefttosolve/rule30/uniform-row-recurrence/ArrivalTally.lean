prelude
import FirstArrival
import CoreWindowCharging

namespace Rule30ArrivalTally
open Rule30FirstArrival
open Rule30PairSeparation (RuleLaw)
open Rule30WindowSum (total)

private theorem monotone (f g : Nat→Nat) (n : Nat) (h : ∀i,i<n→f i≤g i) :
    total f n≤total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih (fun i hi=>h i (by omega))) (h n (by omega))

private theorem distribute (f g : Nat→Nat) (n : Nat) :
    total (fun i=>f i+g i) n=total f n+total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih];omega

private theorem singleton_tally (k n : Nat) :
    total (fun i=>if i=k then 1 else 0) n=(if k<n then 1 else 0) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih];split <;> split <;> split <;> omega

/-- In a single initially white gap of arbitrary size, at most three sites can
have their very first black observation at the same future time. The tally
covers the full half-open interval from the black left endpoint. -/
theorem one_gap (x : Nat → Int → Bool) (law : RuleLaw x) (a h g : Nat) (c : Int)
    (left : x a c=true) (right : x a (c+(g:Int))=true)
    (gap : ∀w:Int,c<w→w<c+(g:Int)→x a w=false)
    (P : Nat→Bool)
    (fresh : ∀i,i<g→P i=true →
      (∀k<h,x (a+k) (c+(i:Int))=false) ∧ x (a+h) (c+(i:Int))=true) :
    total (fun i=>if P i then 1 else 0) g≤3 := by
  let point (k i : Nat) := if i=k then 1 else 0
  have cover (i : Nat) (ig : i<g) :
      (if P i then 1 else 0) ≤ point h i+point (g-h) i+point (g/2) i := by
    cases marked : P i with
    | false => simp
    | true =>
      obtain ⟨past,now⟩:=fresh i ig marked
      have l : c+(i:Int)-(i:Int)=c := by omega
      have r : c+(i:Int)+((g-i:Nat):Int)=c+(g:Int) := by omega
      have tr:=gap_trichotomy x law a h i (g-i) (c+(i:Int))
        (by simpa only [l] using left) (by simpa only [r] using right)
        (fun w lo hi=>gap w (by omega) (by omega)) past now
      dsimp [point]
      split <;> split <;> split <;> omega
  have n:=monotone _ _ g cover
  simp only [distribute,point,singleton_tally] at n
  split at n <;> split at n <;> split at n <;> omega

end Rule30ArrivalTally
#print axioms Rule30ArrivalTally.one_gap
