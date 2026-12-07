import GeneralDefect
import PeriodicDefect

/-! Length-seven residue classes and the complete necessary list of reduced ratios. -/
namespace JSP550Seven
open Finset JSP550Defect JSP550General JSP550Periodic

def centerDefect (x : ℕ) : ℕ :=
  (if x % 4 = 0 then 4 else if x % 4 = 2 then 8 else 16) *
  (if x % 3 = 0 then 9 else 3) *
  (if x % 5 = 2 ∨ x % 5 = 3 then 5 else 1)

private theorem shift_seven (n : ℕ) : blockDefect (n+60) 7 = blockDefect n 7 := by
  have h60 : lcmInterval 0 6 = 60 := by decide +kernel
  have h6 := defect_periodic n 6
  rw [h60] at h6
  change (n+60+6+1).gcd (lcmInterval 0 6) * blockDefect (n+60) 6 =
    (n+6+1).gcd (lcmInterval 0 6) * blockDefect n 6
  rw [h60,h6,show n+60+6+1 = n+6+1+60 by omega,Nat.gcd_add_self_left]

/-- A single 60-residue formula gives the exact defect at every start. -/
theorem seven_defect_by_center (n : ℕ) : blockDefect n 7 = centerDefect (n+4) := by
  have small : ∀ i : Fin 60, blockDefect i.val 7 = centerDefect (i.val+4) := by
    decide +kernel
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 60
    · exact small ⟨n,hn⟩
    · have hs : n-60+60 = n := by omega
      calc
        blockDefect n 7 = blockDefect (n-60) 7 := by
          simpa only [hs] using shift_seven (n-60)
        _ = centerDefect (n-60+4) := ih _ (by omega)
        _ = centerDefect (n+4) := by
          unfold centerDefect
          rw [show (n-60+4)%4 = (n+4)%4 by omega,
              show (n-60+4)%3 = (n+4)%3 by omega,
              show (n-60+4)%5 = (n+4)%5 by omega]

def ratioPairs : List (ℕ × ℕ) :=
  [(5,6),(4,5),(3,4),(2,3),(3,5),(1,2),(5,12),(2,5),(1,3),(3,10),(4,15),
   (1,4),(1,5),(1,6),(3,20),(2,15),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60)]

theorem seven_ratios {n m : ℕ} (hnm : n < m) (heq : lcmInterval m 7 = lcmInterval n 7) :
    ∃ a b : ℕ, (a,b) ∈ ratioPairs ∧ a*blockProduct m 7 = b*blockProduct n 7 := by
  obtain ⟨a,b,ha,hab,hcop,hd,he⟩ := collision_coefficients (by decide : 0 < 7) hnm heq
  rw [show lcmInterval 0 7 / 7 = 60 by decide +kernel] at hd
  have hp := Nat.le_of_dvd (by decide : 0 < 60) hd
  have hprod := Nat.mul_pos ha (ha.trans hab)
  have hb : b ≤ a*b := Nat.le_of_dvd hprod (Nat.dvd_mul_left b a)
  have all : ∀ i j : Fin 61, 0 < i.val → i.val < j.val → i.val.Coprime j.val →
      i.val*j.val ∣ 60 → (i.val,j.val) ∈ ratioPairs := by decide +kernel
  exact ⟨a,b,all ⟨a,by omega⟩ ⟨b,by omega⟩ ha hab hcop hd,he⟩

#print axioms seven_defect_by_center
#print axioms seven_ratios
end JSP550Seven
