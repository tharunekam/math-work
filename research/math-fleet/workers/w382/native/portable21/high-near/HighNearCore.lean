import NearHypergraph
import PackedFree

namespace FourTermInterval.HighNear
open FourTermInterval.Extrema
open FourTermInterval.OuterTwenty (fourteen_covers fourteen_weight count_equal split_count)
open FourTermInterval.NearHypergraph (Avoids)
open Erdos142Interval90

inductive Rule
  | ap (start step : Nat)
  | positive (near word : Nat)
  deriving DecidableEq, Inhabited

def Rule.mask : Rule → Nat
  | .ap a d => ((2^a ||| 2^(a+d)) ||| 2^(a+2*d)) ||| 2^(a+3*d)
  | .positive p _ => p

def Rule.valid : Rule → Bool
  | .ap a d => decide (0 < d ∧ a+3*d < 22)
  | .positive p w => PackedFree.check 45 w &&
      decide (w < 2^45 ∧ w % 2^22 = p ∧ count w.testBit 0 45 = 20)

def Contains (s : Nat → Bool) (w : Nat) : Prop :=
  ∀ j, j < 22 → w.testBit j = true → s j = true

theorem progression_avoided {s : Nat → Bool} (free : Free s 22) (a d : Nat)
    (pos : 0 < d) (room : a+3*d < 22) : Avoids s (Rule.ap a d).mask := by
  by_contra no
  have yes (j : Nat) (inside : j < 22) (bit : (Rule.ap a d).mask.testBit j = true) : s j = true := by
    cases h : s j with
    | true => rfl
    | false => exact False.elim (no ⟨j,inside,bit,h⟩)
  apply free a d pos room
  · exact yes _ (by omega) (by simp [Rule.mask,Nat.testBit_or,Nat.testBit_two_pow])
  · exact yes _ (by omega) (by simp [Rule.mask,Nat.testBit_or,Nat.testBit_two_pow])
  · exact yes _ (by omega) (by simp [Rule.mask,Nat.testBit_or,Nat.testBit_two_pow])
  · exact yes _ room (by simp [Rule.mask,Nat.testBit_or,Nat.testBit_two_pow])

theorem not_contains {s : Nat → Bool} {w : Nat} (h : ¬ Contains s w) : Avoids s w := by
  by_contra no
  apply h
  intro j inside bit
  cases eq : s j with
  | true => rfl
  | false => exact False.elim (no ⟨j,inside,bit,eq⟩)

theorem far23_upper {s : Nat → Bool} (free : Free s 23) : count s 0 23 ≤ 14 := by
  by_contra! many
  have member := fourteen_covers free (by omega)
  have weight := fourteen_weight member
  have eq := count_equal (s := s) (t := (mask s 0 23).testBit) 0 23
    (fun i _ hi => by simpa only [Nat.zero_add] using (mask_testBit s 0 23 i (by omega)).symm)
  omega

theorem twenty_needs_six {s : Nat → Bool} (free : Free s 45) (large : 20 ≤ count s 0 45) :
    6 ≤ count s 0 22 := by
  have far := far23_upper (free_translate free (by decide : 22+23 ≤ 45))
  have tr := count_translate s 22 0 23
  change count (fun i => s (22+i)) 0 23 = count s 22 23 at tr
  have total := split_count s 0 22 23
  change count s 0 45 = count s 0 22 + count s 22 23 at total
  omega

#print axioms twenty_needs_six
end FourTermInterval.HighNear
