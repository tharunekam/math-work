import W51SponsorGapDeadline

/-! A finite observational exclusion for the actual singleton. The
center needs to alternate only on the displayed finite interval. -/
namespace W51.SponsorCodedSingleton

open Ruliology.CellularAutomata
open Rule30Jen (cell)
open Rule30Ether (drv drv_col0 cell_eq_drv)
open Rule30PeriodTwoCoupled (altCol)
open Rule30PeriodTwoSideways (u)
open Rule30GapRepetitions (freeRight BlockEq singleton_mask_window)
open W51.SponsorGapDeadline (Prefix deadline)

def observed (T j : Nat) := cell (T+(2*j+1)) 1

private theorem driver_prefix (a b x : Nat → Bool) :
    ∀ t p, (∀ j, j≤t → a j=b j) → drv a x t p=drv b x t p
  | 0,0,h => by rw [drv_col0,drv_col0]; exact h 0 (Nat.le_refl 0)
  | 0,_+1,_ => rfl
  | t+1,0,h => by rw [drv_col0,drv_col0]; exact h _ (Nat.le_refl _)
  | t+1,p+1,h => by
    change (drv a x t p ^^ (drv a x t (p+1) || drv a x t (p+2)))=
      (drv b x t p ^^ (drv b x t (p+1) || drv b x t (p+2)))
    have earlier : ∀ j, j≤t → a j=b j := fun j hj => h j (by omega)
    rw [driver_prefix a b x t p earlier,driver_prefix a b x t (p+1) earlier,
      driver_prefix a b x t (p+2) earlier]

theorem sampled_driver (T H j : Nat) (clock : ∀ t, t≤H → cell (T+t) 0=altCol t)
    (inside : 2*j+1≤H) : observed T j=u (fun p => cell T (p : Int)) j := by
  unfold observed u
  rw [cell_eq_drv T (2*j+1) 1]
  exact driver_prefix _ _ _ _ _ fun _ hj => clock _ (by omega)

private theorem edge (T H s t w : Nat) (clock : ∀ j, j≤H → cell (T+j) 0=altCol j)
    (endBy : 2*(t+w)+1≤H) (order : s<t) (copies : BlockEq (observed T) s t w) :
    2*w+1<T+2+2*t := by
  let time (i : Nat) := T+(2*i+1)
  have color (i k : Nat) (before : i≤t) (inside : k≤2*w) :
      cell (time i+k) 0=altCol (1+k) := by
    change cell (T+(2*i+1)+k) 0=_
    rw [Nat.add_assoc,clock _ (by omega)]
    unfold altCol
    rw [show (2*i+1+k)%2=(1+k)%2 by omega]
  have large := singleton_mask_window (s:=time s) (t:=time t) (w:=2*w)
    (by dsimp only [time]; omega) (by dsimp only [time]; omega)
    (fun k inside => (color s k (by omega) inside).trans (color t k (by omega) inside).symm) (by
      intro k inside
      have a := color s k (by omega) (by omega)
      have b := color t k (by omega) (by omega)
      unfold freeRight
      rw [a,b]
      by_cases even : k%2=0
      · have white : altCol (1+k)=false := by
          unfold altCol; rw [show (1+k)%2=1 by omega] <;> rfl
        rw [white]
        change cell (time s+k) 1=cell (time t+k) 1
        rw [show time s+k=T+(2*(s+k/2)+1) by dsimp only [time]; omega,
          show time t+k=T+(2*(t+k/2)+1) by dsimp only [time]; omega]
        exact copies (k/2) (by omega)
      · have black : altCol (1+k)=true := by
          unfold altCol; rw [show (1+k)%2=0 by omega] <;> rfl
        rw [black] <;> rfl)
  dsimp only [time] at large
  omega

theorem finite_alternating_deadline (T S N : Nat) (a : Nat → Bool)
    (clock : ∀ j, j≤2*(S+18*N)+1 → cell (T+j) 0=altCol j)
    (sampled : Prefix (observed T) a S N) : 12*N≤T+2*S+120 := by
  let R (p : Nat) := cell T (p : Int)
  have causal : Prefix (u R) a S N := by
    intro i small
    rw [←sampled_driver T (2*(S+18*N)+1) (S+i) clock (by omega)]
    exact sampled i small
  have h := deadline R (observed T) a S N (T+2) causal sampled
    (fun s t w _ late order copies => edge T (2*(S+18*N)+1) s t w clock (by omega) order copies)
  omega

#print axioms sampled_driver
#print axioms finite_alternating_deadline
end W51.SponsorCodedSingleton
