import AxisWitness00
import AxisWitness01
import AxisWitness02
import AxisWitness03
import AxisWitness04
import AxisWitness05
import AxisWitness06
import AxisWitness07
import AxisWitness08
import AxisWitness09
import AxisWitness10
import AxisWitness11
import AxisWitness12
import AxisWitness13
import AxisWitness14
import AxisWitness15
import AxisWitness16
import AxisWitness17
import AxisWitness18
import AxisWitness19
import AxisWitness20
import AxisWitness21
import AxisWitness22
import CappedAxisWords

namespace Erdos132.CappedAxisWords
open Erdos132.CappedSparseRows

private def bank : Nat → { rows : Array Certificate // rows.all verify = true }
  | 0 => ⟨AxisWitness00.certificates,AxisWitness00.checked⟩
  | 1 => ⟨AxisWitness01.certificates,AxisWitness01.checked⟩
  | 2 => ⟨AxisWitness02.certificates,AxisWitness02.checked⟩
  | 3 => ⟨AxisWitness03.certificates,AxisWitness03.checked⟩
  | 4 => ⟨AxisWitness04.certificates,AxisWitness04.checked⟩
  | 5 => ⟨AxisWitness05.certificates,AxisWitness05.checked⟩
  | 6 => ⟨AxisWitness06.certificates,AxisWitness06.checked⟩
  | 7 => ⟨AxisWitness07.certificates,AxisWitness07.checked⟩
  | 8 => ⟨AxisWitness08.certificates,AxisWitness08.checked⟩
  | 9 => ⟨AxisWitness09.certificates,AxisWitness09.checked⟩
  | 10 => ⟨AxisWitness10.certificates,AxisWitness10.checked⟩
  | 11 => ⟨AxisWitness11.certificates,AxisWitness11.checked⟩
  | 12 => ⟨AxisWitness12.certificates,AxisWitness12.checked⟩
  | 13 => ⟨AxisWitness13.certificates,AxisWitness13.checked⟩
  | 14 => ⟨AxisWitness14.certificates,AxisWitness14.checked⟩
  | 15 => ⟨AxisWitness15.certificates,AxisWitness15.checked⟩
  | 16 => ⟨AxisWitness16.certificates,AxisWitness16.checked⟩
  | 17 => ⟨AxisWitness17.certificates,AxisWitness17.checked⟩
  | 18 => ⟨AxisWitness18.certificates,AxisWitness18.checked⟩
  | 19 => ⟨AxisWitness19.certificates,AxisWitness19.checked⟩
  | 20 => ⟨AxisWitness20.certificates,AxisWitness20.checked⟩
  | 21 => ⟨AxisWitness21.certificates,AxisWitness21.checked⟩
  | _ => ⟨AxisWitness22.certificates,AxisWitness22.checked⟩

private def ordinal (c : Shape) (i : Nat) := match c with | .hex => i | .hept => 87+i

private def lookup (c : Shape) (i : Nat) : Option Certificate :=
  ((bank (ordinal c i / 8)).val)[ordinal c i % 8]?

private def key (c : Shape) (i : Nat) : Prop :=
  (lookup c i).map (fun p => (p.chart,p.observer)) = some (c,representative c i)

private instance (c : Shape) (i : Nat) : Decidable (key c i) := by
  unfold key
  infer_instance

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem hex_keys : ∀ i : Fin 87, key .hex i.val := by decide +kernel
private theorem hept_keys : ∀ i : Fin 96, key .hept i.val := by decide +kernel

/-- The residual word selected by the geometric classifier has an actual
kernel-checked sparse algebra certificate with that exact chart and word. -/
theorem representative_witness (c : Shape) (i : Nat) (bound : i < (representatives c).size) :
    ∃ p : Certificate, p.chart = c ∧ p.observer = representative c i ∧ verify p = true := by
  have keys : key c i := by
    cases c with
    | hex => exact hex_keys ⟨i,bound⟩
    | hept => exact hept_keys ⟨i,bound⟩
  cases h : lookup c i with
  | none =>
    simp [key,h] at keys
  | some p =>
    have labels : (p.chart,p.observer) = (c,representative c i) := by
      simpa only [key,h,Option.map_some,Option.some.injEq] using keys
    have present : p ∈ (bank (ordinal c i / 8)).val :=
      Array.mem_iff_getElem?.mpr ⟨ordinal c i % 8,h⟩
    exact ⟨p,congrArg Prod.fst labels,congrArg Prod.snd labels,
      Array.all_eq_true_iff_forall_mem.mp (bank (ordinal c i / 8)).property p present⟩

end Erdos132.CappedAxisWords
#print axioms Erdos132.CappedAxisWords.representative_witness
