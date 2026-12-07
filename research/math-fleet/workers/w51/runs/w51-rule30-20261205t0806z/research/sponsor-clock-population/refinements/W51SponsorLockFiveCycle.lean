import W51SponsorSpatialTable
import W51SponsorPureLockGates
import W51SponsorCyclePopulation
import W51SponsorLockTranslation

/-! Exact spatial cycle of the forced western initial row for the sponsor's
period-5 lock family. The finite table checks each two-dimensional local
equation, including the white western-half boundary at depth zero. -/
namespace W51.SponsorLockFiveCycle

open Ruliology.CellularAutomata
open Rule30ZeroBoundary (alt recon)
open Rule30PeriodTwoSideways (u Psi)
open W51.SponsorPureLockGates (five five_family)
open W51.SponsorSpatialTable (sheet Valid sound)

private def rows : Nat → Nat
  | 0 => 0x58a37dd5e59786ab9d1bf58e680dabef525e3b5
  | 1 => 0x15b641151d744caa71b20559cc192a085fd1625
  | 2 => 0x7525e3b5b146fbabcb2f0d573a37eb1cd01b57d
  | 3 => 0x5fd16252b6c822a3ae89954e3640ab39832541
  | 4 => 0x4d01b57dea4bc76b628df757965e1aae746fd63
  | 5 => 0x398325410bfa2c4a56d9045475d132a9c6c8156
  | 6 => 0x6746fd639a036afbd4978ed6c51beeaf2cbc355
  | 7 => 0x1c6c815673064a8217f45894adb208a8eba2655
  | 8 => 0x72cbc355ce8dfac73406d5f7a92f1dad8a37dd5
  | 9 => 0xeba265538d902ace60c95042fe8b1295b64115
  | _ => 0

def westernWord := rows 0

private def wall := alt fun s => !five s

private theorem clock (t : Nat) : wall t=wall (t%10) := by
  have parity : t%10%2=t%2 := by omega
  have index : (t%10)/2%5=(t/2)%5 := by omega
  simp only [wall,alt,five,parity,index]

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem certificate : Valid 155 10 rows wall := by
  constructor <;> decide +kernel

theorem forced_row (R : Nat → Bool) (prefixBits : ∀ i, i<49 → R (i+1)=(28998 : Nat).testBit i) (k : Nat) :
    Psi R (k+1)=westernWord.testBit (k%155) := by
  have whole : u R=five := funext fun s => five_family R prefixBits s
  change recon (alt fun s => !u R s) (k+1) 0=_
  rw [whole]
  exact sound (by decide) (by decide) clock certificate (k+1) 0

theorem period (R : Nat → Bool) (prefixBits : ∀ i, i<49 → R (i+1)=(28998 : Nat).testBit i) (k : Nat) :
    Psi R (k+155+1)=Psi R (k+1) := by
  rw [forced_row R prefixBits,forced_row R prefixBits,Nat.add_mod_right]

set_option maxRecDepth 32768 in
private theorem count : W51.SponsorEtherCost.pop (fun j => sheet 155 10 rows j 0) 155=88 := by decide +kernel

theorem period_mass (R : Nat → Bool) (prefixBits : ∀ i, i<49 → R (i+1)=(28998 : Nat).testBit i) :
    W51.SponsorEtherCost.pop (Psi R) 155=88 := by
  have eq (k : Nat) : W51.SponsorEtherCost.pop (Psi R) k=
      W51.SponsorEtherCost.pop (fun j => sheet 155 10 rows j 0) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [W51.SponsorEtherCost.pop,W51.SponsorEtherCost.pop,ih,forced_row R prefixBits]; rfl
  exact (eq 155).trans count

theorem exact_population (R : Nat → Bool) (prefixBits : ∀ i, i<49 → R (i+1)=(28998 : Nat).testBit i) (h : Nat) :
    W51.SponsorEtherCost.pop (Psi R) h=(h/155)*88+W51.SponsorEtherCost.pop (Psi R) (h%155) := by
  rw [W51.SponsorCyclePopulation.exact_population (Psi R) 155 (period R prefixBits) h,period_mass R prefixBits]

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem distinguish : ∀ r : Fin 155, 0<r.val → ∃ i : Fin 10,
    westernWord.testBit ((i.val+r.val)%155)≠westernWord.testBit i.val := by decide +kernel

theorem least_period (R : Nat → Bool) (prefixBits : ∀ i, i<49 → R (i+1)=(28998 : Nat).testBit i)
    (p : Nat) (positive : 0<p) (periodic : ∀ j, Psi R (j+p+1)=Psi R (j+1)) : 155≤p := by
  apply Nat.le_of_not_lt
  intro small
  obtain ⟨i,different⟩ := distinguish ⟨p,small⟩ positive
  have equal := periodic i.val
  rw [forced_row R prefixBits,forced_row R prefixBits,Nat.mod_eq_of_lt (show i.val<155 by have := i.isLt; omega)] at equal
  exact different equal

#print axioms least_period
#print axioms exact_population
#print axioms forced_row
#print axioms period
#print axioms period_mass

/-- The two parity representatives suffice for the complete western carpet. -/
def phaseWord (parity : Nat) : Nat := rows parity

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem shifted : ∀ t : Fin 10, ∀ k : Fin 155,
    (rows t.val).testBit k.val=(phaseWord (t.val%2)).testBit ((k.val+31*(t.val/2))%155) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem separate_phases : ∀ p q : Fin 2, ∀ r : Fin 155, p.val≠q.val ∨ 0<r.val →
    ∃ i : Fin 10, (phaseWord p.val).testBit ((i.val+r.val)%155)≠(phaseWord q.val).testBit (i.val%155) := by
  decide +kernel

theorem space_time (R : Nat → Bool) (gate : u R=five) (t k : Nat) :
    Rule30ZeroBoundary.zrow (Psi R) t (k+1)=
      (phaseWord (t%2)).testBit ((k+31*(t/2))%155) := by
  change Rule30ZeroBoundary.zrow (Rule30ZeroBoundary.lam (alt fun s => !u R s)) t (k+1)=_
  rw [Rule30ZeroBoundary.zrow_lam,gate,sound (by decide) (by decide) clock certificate]
  have sample := shifted ⟨t%10,Nat.mod_lt _ (by decide)⟩ ⟨k%155,Nat.mod_lt _ (by decide)⟩
  change (rows (t%10)).testBit (k%155)=_
  have parity : t%10%2=t%2 := by omega
  have address : (k%155+31*((t%10)/2))%155=(k+31*(t/2))%155 := by omega
  simpa only [parity,address] using sample

theorem all_translations (R : Nat → Bool) (gate : u R=five) (i j d : Nat) :
    (∀ k, Rule30ZeroBoundary.zrow (Psi R) i (k+d+1)=Rule30ZeroBoundary.zrow (Psi R) j (k+1)) ↔
      i%2=j%2 ∧ (d+31*(i/2))%155=(31*(j/2))%155 := by
  simp only [space_time R gate,Nat.add_assoc]
  exact W51.SponsorLockTranslation.offsets_iff 155 10 (by decide) phaseWord separate_phases
    ⟨i%2,Nat.mod_lt _ (by decide)⟩ ⟨j%2,Nat.mod_lt _ (by decide)⟩ _ _

#print axioms space_time
#print axioms all_translations
end W51.SponsorLockFiveCycle
