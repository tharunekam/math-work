prelude
import RingSpectrum

namespace Rule30RingCount
open Rule30RingOverlap (exceptional)

def firstBlack (h:Nat) (w:List Bool) := white h w ∧ ringRow w h 0=true

private theorem white_step (h:Nat) (w:List Bool) :
    white (h+1) w ↔ white h w ∧ ringRow w h 0=false := by
  constructor
  · intro e
    exact ⟨fun t ht=>e t (by omega),e h (by omega)⟩
  · rintro ⟨a,b⟩ t ht
    by_cases eq:t=h
    · rwa [eq]
    · exact a t (by omega)

private theorem score_step (h:Nat) (w:List Bool) :
    indicator (firstBlack h w)+indicator (white (h+1) w)=indicator (white h w) := by
  classical
  by_cases wh:white h w <;> cases hit:ringRow w h 0 <;>
    simp [firstBlack,white_step,wh,hit,indicator]

private theorem count_add (n:Nat) (f g:List Bool→Nat) :
    countWords n f+countWords n g=countWords n (fun w=>f w+g w) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have l:=ih (fun w=>f (false::w)) (fun w=>g (false::w))
    have r:=ih (fun w=>f (true::w)) (fun w=>g (true::w))
    simp only [countWords]
    omega

theorem first_add_next (n h:Nat) :
    countWords n (fun w=>indicator (firstBlack h w))+
      countWords n (fun w=>indicator (white (h+1) w))=
        countWords n (fun w=>indicator (white h w)) := by
  rw [count_add]
  exact congr_words _ _ _ (fun w _=>score_step h w)

/-- For positive h<n there are exactly 2^(n−1−h) rows with first
black at time h, with a one-row deficit exactly at the exceptional time. -/
theorem trajectory_first_count (n h:Nat) (hp:0<h) (hn:h<n) :
    countWords n (fun w=>indicator (firstBlack h w)) =
      2^(n-1-h)-indicator (h=exceptional n) := by
  have card:=first_add_next n h
  rw [trajectory_white_count n (h+1) (by omega) (by omega),
      trajectory_white_count n h hp (by omega)] at card
  have double:2^(n-h)=2^(n-1-h)*2 := by
    rw [show n-h=(n-1-h)+1 by omega,Nat.pow_succ]
  rw [double,show n-(h+1)=n-1-h by omega] at card
  by_cases lt:exceptional n<h
  · simp [indicator,lt,show exceptional n<h+1 by omega,show h≠exceptional n by omega] at *
    omega
  · by_cases eq:h=exceptional n
    · simp [indicator,eq] at *
      omega
    · simp [indicator,lt,eq,show ¬exceptional n<h+1 by omega] at *
      omega

end Rule30RingCount
#print axioms Rule30RingCount.first_add_next
#print axioms Rule30RingCount.trajectory_first_count
