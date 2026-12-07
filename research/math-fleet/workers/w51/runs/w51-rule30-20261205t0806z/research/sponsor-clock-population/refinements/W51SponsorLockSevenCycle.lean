import W51SponsorSpatialTable
import W51SponsorPureLockGates
import W51SponsorCyclePopulation
import W51SponsorLockTranslation

/-! Exact spatial cycle of the forced western initial row for the sponsor's
period-7 lock family. The finite table checks each two-dimensional local
equation, including the white western-half boundary at depth zero. -/
namespace W51.SponsorLockSevenCycle

open Ruliology.CellularAutomata
open Rule30ZeroBoundary (alt recon)
open Rule30PeriodTwoSideways (u Psi)
open W51.SponsorPureLockGates (seven seven_family)
open W51.SponsorSpatialTable (sheet Valid sound)

private def rows : Nat → Nat
  | 0 => 0xe3b9335cfb72b89a0af275a6fdfd6730bb0a0d3375a8f6cfb57dedd1d59fd8bff09f984460a355c868bd42dd0c69f12ad10e81b5b57c09de47f8bd0eb2d82de3c383538f36f2b709ede94fa47d639fb2b54835301f08c7889b25d5
  | 1 => 0x1627ee53824ea5f31a8fc53c81015ce9a29b19ee452d84b82541091b157015a009f074eed1b6553ccda166919acf0bea9b98c32525421f11ec05a198ae94691626465e58e48ea49f090f783ec156702ea57c65e8309dac5df2fd15
  | 2 => 0xb57c09de47f8bd0eb2d82de3c383538f36f2b709ede94fa47d639fb2b54835301f08c7889b25d5e3b9335cfb72b89a0af275a6fdfd6730bb0a0d3375a8f6cfb57dedd1d59fd8bff09f984460a355c868bd42dd0c69f12ad10e81b5
  | 3 => 0x25421f11ec05a198ae94691626465e58e48ea49f090f783ec156702ea57c65e8309dac5df2fd151627ee53824ea5f31a8fc53c81015ce9a29b19ee452d84b82541091b157015a009f074eed1b6553ccda166919acf0bea9b98c325
  | 4 => 0xfd6730bb0a0d3375a8f6cfb57dedd1d59fd8bff09f984460a355c868bd42dd0c69f12ad10e81b5b57c09de47f8bd0eb2d82de3c383538f36f2b709ede94fa47d639fb2b54835301f08c7889b25d5e3b9335cfb72b89a0af275a6fd
  | 5 => 0x15ce9a29b19ee452d84b82541091b157015a009f074eed1b6553ccda166919acf0bea9b98c32525421f11ec05a198ae94691626465e58e48ea49f090f783ec156702ea57c65e8309dac5df2fd151627ee53824ea5f31a8fc53c81
  | 6 => 0x83538f36f2b709ede94fa47d639fb2b54835301f08c7889b25d5e3b9335cfb72b89a0af275a6fdfd6730bb0a0d3375a8f6cfb57dedd1d59fd8bff09f984460a355c868bd42dd0c69f12ad10e81b5b57c09de47f8bd0eb2d82de3c3
  | 7 => 0x465e58e48ea49f090f783ec156702ea57c65e8309dac5df2fd151627ee53824ea5f31a8fc53c81015ce9a29b19ee452d84b82541091b157015a009f074eed1b6553ccda166919acf0bea9b98c32525421f11ec05a198ae94691626
  | 8 => 0xedd1d59fd8bff09f984460a355c868bd42dd0c69f12ad10e81b5b57c09de47f8bd0eb2d82de3c383538f36f2b709ede94fa47d639fb2b54835301f08c7889b25d5e3b9335cfb72b89a0af275a6fdfd6730bb0a0d3375a8f6cfb57d
  | 9 => 0x91b157015a009f074eed1b6553ccda166919acf0bea9b98c32525421f11ec05a198ae94691626465e58e48ea49f090f783ec156702ea57c65e8309dac5df2fd151627ee53824ea5f31a8fc53c81015ce9a29b19ee452d84b82541
  | 10 => 0x9fb2b54835301f08c7889b25d5e3b9335cfb72b89a0af275a6fdfd6730bb0a0d3375a8f6cfb57dedd1d59fd8bff09f984460a355c868bd42dd0c69f12ad10e81b5b57c09de47f8bd0eb2d82de3c383538f36f2b709ede94fa47d63
  | 11 => 0x702ea57c65e8309dac5df2fd151627ee53824ea5f31a8fc53c81015ce9a29b19ee452d84b82541091b157015a009f074eed1b6553ccda166919acf0bea9b98c32525421f11ec05a198ae94691626465e58e48ea49f090f783ec156
  | 12 => 0xc868bd42dd0c69f12ad10e81b5b57c09de47f8bd0eb2d82de3c383538f36f2b709ede94fa47d639fb2b54835301f08c7889b25d5e3b9335cfb72b89a0af275a6fdfd6730bb0a0d3375a8f6cfb57dedd1d59fd8bff09f984460a355
  | 13 => 0x3ccda166919acf0bea9b98c32525421f11ec05a198ae94691626465e58e48ea49f090f783ec156702ea57c65e8309dac5df2fd151627ee53824ea5f31a8fc53c81015ce9a29b19ee452d84b82541091b157015a009f074eed1b655
  | _ => 0

def westernWord := rows 0

private def wall := alt fun s => !seven s

private theorem clock (t : Nat) : wall t=wall (t%14) := by
  have parity : t%14%2=t%2 := by omega
  have index : (t%14)/2%7=(t/2)%7 := by omega
  simp only [wall,alt,seven,parity,index]

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem certificate : Valid 728 14 rows wall := by
  constructor <;> decide +kernel

theorem forced_row (R : Nat → Bool) (prefixBits : ∀ i, i<57 → R (i+1)=(1891 : Nat).testBit i) (k : Nat) :
    Psi R (k+1)=westernWord.testBit (k%728) := by
  have whole : u R=seven := funext fun s => seven_family R prefixBits s
  change recon (alt fun s => !u R s) (k+1) 0=_
  rw [whole]
  exact sound (by decide) (by decide) clock certificate (k+1) 0

theorem period (R : Nat → Bool) (prefixBits : ∀ i, i<57 → R (i+1)=(1891 : Nat).testBit i) (k : Nat) :
    Psi R (k+728+1)=Psi R (k+1) := by
  rw [forced_row R prefixBits,forced_row R prefixBits,Nat.add_mod_right]

set_option maxRecDepth 32768 in
private theorem count : W51.SponsorEtherCost.pop (fun j => sheet 728 14 rows j 0) 728=389 := by decide +kernel

theorem period_mass (R : Nat → Bool) (prefixBits : ∀ i, i<57 → R (i+1)=(1891 : Nat).testBit i) :
    W51.SponsorEtherCost.pop (Psi R) 728=389 := by
  have eq (k : Nat) : W51.SponsorEtherCost.pop (Psi R) k=
      W51.SponsorEtherCost.pop (fun j => sheet 728 14 rows j 0) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [W51.SponsorEtherCost.pop,W51.SponsorEtherCost.pop,ih,forced_row R prefixBits]; rfl
  exact (eq 728).trans count

theorem exact_population (R : Nat → Bool) (prefixBits : ∀ i, i<57 → R (i+1)=(1891 : Nat).testBit i) (h : Nat) :
    W51.SponsorEtherCost.pop (Psi R) h=(h/728)*389+W51.SponsorEtherCost.pop (Psi R) (h%728) := by
  rw [W51.SponsorCyclePopulation.exact_population (Psi R) 728 (period R prefixBits) h,period_mass R prefixBits]

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem distinguish : ∀ r : Fin 728, 0<r.val → ∃ i : Fin 11,
    westernWord.testBit ((i.val+r.val)%728)≠westernWord.testBit i.val := by decide +kernel

theorem least_period (R : Nat → Bool) (prefixBits : ∀ i, i<57 → R (i+1)=(1891 : Nat).testBit i)
    (p : Nat) (positive : 0<p) (periodic : ∀ j, Psi R (j+p+1)=Psi R (j+1)) : 728≤p := by
  apply Nat.le_of_not_lt
  intro small
  obtain ⟨i,different⟩ := distinguish ⟨p,small⟩ positive
  have equal := periodic i.val
  rw [forced_row R prefixBits,forced_row R prefixBits,Nat.mod_eq_of_lt (show i.val<728 by have := i.isLt; omega)] at equal
  exact different equal

theorem second_family_population (R : Nat → Bool)
    (prefixBits : ∀ i, i<74 → R (i+1)=(3793493 : Nat).testBit i) (h : Nat) :
    W51.SponsorEtherCost.pop (Psi R) h=(h/728)*389+W51.SponsorEtherCost.pop (Psi R) (h%728) := by
  let S := Rule30SidewaysLocks.rh 1891
  have prefixS : ∀ i, i<57 → S (i+1)=(1891 : Nat).testBit i := Rule30SidewaysLocks.rh_prefix _ _
  have same := W51.SponsorPureLockGates.identical_west S R prefixS prefixBits
  rw [←same]
  exact exact_population S prefixS h

#print axioms second_family_population
#print axioms least_period
#print axioms exact_population
#print axioms forced_row
#print axioms period
#print axioms period_mass

/-- The two parity representatives suffice for the complete western carpet. -/
def phaseWord (parity : Nat) : Nat := rows parity

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem shifted : ∀ t : Fin 14, ∀ k : Fin 728,
    (rows t.val).testBit k.val=(phaseWord (t.val%2)).testBit ((k.val+312*(t.val/2))%728) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem separate_phases : ∀ p q : Fin 2, ∀ r : Fin 728, p.val≠q.val ∨ 0<r.val →
    ∃ i : Fin 11, (phaseWord p.val).testBit ((i.val+r.val)%728)≠(phaseWord q.val).testBit (i.val%728) := by
  decide +kernel

theorem space_time (R : Nat → Bool) (gate : u R=seven) (t k : Nat) :
    Rule30ZeroBoundary.zrow (Psi R) t (k+1)=
      (phaseWord (t%2)).testBit ((k+312*(t/2))%728) := by
  change Rule30ZeroBoundary.zrow (Rule30ZeroBoundary.lam (alt fun s => !u R s)) t (k+1)=_
  rw [Rule30ZeroBoundary.zrow_lam,gate,sound (by decide) (by decide) clock certificate]
  have sample := shifted ⟨t%14,Nat.mod_lt _ (by decide)⟩ ⟨k%728,Nat.mod_lt _ (by decide)⟩
  change (rows (t%14)).testBit (k%728)=_
  have parity : t%14%2=t%2 := by omega
  have address : (k%728+312*((t%14)/2))%728=(k+312*(t/2))%728 := by omega
  simpa only [parity,address] using sample

theorem all_translations (R : Nat → Bool) (gate : u R=seven) (i j d : Nat) :
    (∀ k, Rule30ZeroBoundary.zrow (Psi R) i (k+d+1)=Rule30ZeroBoundary.zrow (Psi R) j (k+1)) ↔
      i%2=j%2 ∧ (d+312*(i/2))%728=(312*(j/2))%728 := by
  simp only [space_time R gate,Nat.add_assoc]
  exact W51.SponsorLockTranslation.offsets_iff 728 11 (by decide) phaseWord separate_phases
    ⟨i%2,Nat.mod_lt _ (by decide)⟩ ⟨j%2,Nat.mod_lt _ (by decide)⟩ _ _

#print axioms space_time
#print axioms all_translations
end W51.SponsorLockSevenCycle
