import PackingCheck
import Extrema

namespace Erdos142Interval90.Fibers

open FourTermInterval FourTermInterval.Extrema

abbrev Bound (yes no : List Nat) := ∀ s : Nat → Bool, Free s 90 →
  (∀ i ∈ yes, s i = true) → (∀ i ∈ no, i < 90 ∧ s i = false) → count s 0 90 ≤ 39

theorem packed {yes no : List Nat} (t : Packing.Certificate)
    (valid : Packing.check 90 39 t yes no = true) : Bound yes no :=
  fun _ hf hy hn => Packing.sound hf t yes no hy hn valid

theorem split_bound {yes no : List Nat} (i : Nat) (hi : i < 90)
    (on : Bound (i :: yes) no) (off : Bound yes (i :: no)) : Bound yes no := by
  intro s hf hy hn
  cases e : s i with
  | true => exact on s hf (by simpa [e] using hy) hn
  | false => exact off s hf hy (by simpa [hi, e] using hn)

def indices (m : Nat) (b : Bool) : List Nat :=
  ((List.range 45).filter (fun j => m.testBit j == b)).map (fun j => 2*j)

theorem index_value {s : Nat → Bool} {m : Nat} (hm : mask (fun j => s (2*j)) 0 45 = m)
    (b : Bool) {i : Nat} (hi : i ∈ indices m b) : i < 90 ∧ s i = b := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  obtain ⟨inside, matchBit⟩ := List.mem_filter.mp hj
  have small : j < 45 := List.mem_range.mp inside
  have agree := mask_testBit (fun j => s (2*j)) 0 45 j small
  rw [hm, Nat.zero_add] at agree
  exact ⟨by omega, agree.symm.trans (beq_iff_eq.mp matchBit)⟩

theorem from_indices {s : Nat → Bool} {m : Nat} (hf : Free s 90)
    (hm : mask (fun j => s (2*j)) 0 45 = m) (proof : Bound (indices m true) (indices m false)) :
    count s 0 90 ≤ 39 :=
  proof s hf (fun _ hi => (index_value hm true hi).2) (fun _ hi => index_value hm false hi)

end Erdos142Interval90.Fibers
