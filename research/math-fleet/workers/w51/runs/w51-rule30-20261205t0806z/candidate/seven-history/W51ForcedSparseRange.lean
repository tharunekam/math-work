import W51ForcedSparseBank00
import W51ForcedSparseBank01
import W51ForcedSparseBank02
import W51ForcedSparseBank03
import W51ForcedSparseBank04
import W51ForcedSparseBank05
import W51ForcedSparseBank06
import W51ForcedSparseBank07
import W51ForcedSparseBank08
import W51ForcedSparseBank09
import W51ForcedSparseBank10
import W51ForcedSparseBank11
import W51ForcedSparseBank12
import W51ForcedSparseBank13
import W51ForcedSparseBank14
import W51ForcedSparseBank15
import W51ForcedSparseBank16
import W51ForcedSparseBank17
import W51ForcedSparseBank18
import W51ForcedSparseBank19
import W51ForcedSparseBank20
import W51ForcedSparseBank21
import W51ForcedSparseBank22
import W51ForcedSparseBank23
import W51ForcedSparseBank24
import W51ForcedSparseBank25
import W51ForcedSparseBank26

namespace W51.ForcedSparseRange
open W51.ForcedSparseSeed W51.ForcedSparseLedger W51.ForcedWordTree W51.ForcedWordReduction

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def batches : List Batch :=
  W51.ForcedSparseBank00.entries ++
  W51.ForcedSparseBank01.entries ++
  W51.ForcedSparseBank02.entries ++
  W51.ForcedSparseBank03.entries ++
  W51.ForcedSparseBank04.entries ++
  W51.ForcedSparseBank05.entries ++
  W51.ForcedSparseBank06.entries ++
  W51.ForcedSparseBank07.entries ++
  W51.ForcedSparseBank08.entries ++
  W51.ForcedSparseBank09.entries ++
  W51.ForcedSparseBank10.entries ++
  W51.ForcedSparseBank11.entries ++
  W51.ForcedSparseBank12.entries ++
  W51.ForcedSparseBank13.entries ++
  W51.ForcedSparseBank14.entries ++
  W51.ForcedSparseBank15.entries ++
  W51.ForcedSparseBank16.entries ++
  W51.ForcedSparseBank17.entries ++
  W51.ForcedSparseBank18.entries ++
  W51.ForcedSparseBank19.entries ++
  W51.ForcedSparseBank20.entries ++
  W51.ForcedSparseBank21.entries ++
  W51.ForcedSparseBank22.entries ++
  W51.ForcedSparseBank23.entries ++
  W51.ForcedSparseBank24.entries ++
  W51.ForcedSparseBank25.entries ++
  W51.ForcedSparseBank26.entries

private theorem tested : allTested batches=true := by
  simp only [batches,append_tested,W51.ForcedSparseBank00.tested_entries,
    W51.ForcedSparseBank01.tested_entries,
    W51.ForcedSparseBank02.tested_entries,
    W51.ForcedSparseBank03.tested_entries,
    W51.ForcedSparseBank04.tested_entries,
    W51.ForcedSparseBank05.tested_entries,
    W51.ForcedSparseBank06.tested_entries,
    W51.ForcedSparseBank07.tested_entries,
    W51.ForcedSparseBank08.tested_entries,
    W51.ForcedSparseBank09.tested_entries,
    W51.ForcedSparseBank10.tested_entries,
    W51.ForcedSparseBank11.tested_entries,
    W51.ForcedSparseBank12.tested_entries,
    W51.ForcedSparseBank13.tested_entries,
    W51.ForcedSparseBank14.tested_entries,
    W51.ForcedSparseBank15.tested_entries,
    W51.ForcedSparseBank16.tested_entries,
    W51.ForcedSparseBank17.tested_entries,
    W51.ForcedSparseBank18.tested_entries,
    W51.ForcedSparseBank19.tested_entries,
    W51.ForcedSparseBank20.tested_entries,
    W51.ForcedSparseBank21.tested_entries,
    W51.ForcedSparseBank22.tested_entries,
    W51.ForcedSparseBank23.tested_entries,
    W51.ForcedSparseBank24.tested_entries,
    W51.ForcedSparseBank25.tested_entries,
    W51.ForcedSparseBank26.tested_entries,Bool.true_and]

private theorem covered : ∀ p : Fin 10, ∀ z : Fin 512, 0<p.val → 0<z.val → z.val<2^p.val →
    covers p.val z.val batches=true := by decide +kernel

/-- The 187-tick bound has no restriction on the largest occupied
position: only the number of marked positions is restricted. -/
theorem physical (p : Nat) (xs : List Nat) (order : Ordered 0 xs) (few : xs.length≤3)
    (pos : 0<p) (limit : p≤9) (w : Nat → Bool) (per : ∀ t, w (t+p)=w t) (black : ∃ t, w t=true)
    (X : Nat → Nat → Bool) (dynamics : W51.ForcedHalf.Evolves w X)
    (initial : ∀ j, X 0 j=(place 0 xs).testBit j) :
    ∃ t, t≤187 ∧ w t=true ∧ X t 0=w (t+1) := by
  obtain ⟨z,alive,fit,repr⟩ := encoded_nonwhite w p pos per black
  have small : z<512 := Nat.lt_of_lt_of_le fit
    (show 2^p≤2^9 from Nat.pow_le_pow_of_le (by decide) limit)
  have coverage := covered ⟨p,by omega⟩ ⟨z,small⟩ pos alive fit
  obtain ⟨cap,capBound,cert⟩ := lookup batches p z tested coverage
  obtain ⟨t,before,hit⟩ := sound p z cap 3 0 0 xs order (by decide) few cert
  obtain ⟨on,reading⟩ := hit
  rw [repr] at on reading
  have same := from_initial w X (place 0 xs) dynamics initial t 0
  exact ⟨t,by omega,on,same.trans reading⟩

private def exampleSeed := place 0 [2,67,128]

private theorem last_hit : tail 9 128 1 187
    (W51.ForcedPacked.rows (digit 9 128) exampleSeed 187)=true := by decide +kernel

private theorem none_earlier : tail 9 128 187 0 exampleSeed=false := by decide +kernel

/-- The maximum is attained by the period-nine pulse at phase seven
and the three black cells at positions 2, 67, and 128. -/
theorem sharp : WitnessAt 9 128 (place 0 [2,67,128]) 187 ∧
    ∀ t, t<187 → ¬WitnessAt 9 128 (place 0 [2,67,128]) t := by
  obtain ⟨j,lo,hi,found⟩ := (tail_iff 9 128 exampleSeed 1 187).mp last_hit
  have eq : j=187 := by omega
  subst j
  refine ⟨found,?_⟩
  intro t early witness
  have bad := (tail_iff 9 128 exampleSeed 187 0).mpr ⟨t,Nat.zero_le _,by omega,witness⟩
  change tail 9 128 187 0 exampleSeed=true at bad
  rw [none_earlier] at bad
  contradiction

#print axioms physical
#print axioms sharp
end W51.ForcedSparseRange
