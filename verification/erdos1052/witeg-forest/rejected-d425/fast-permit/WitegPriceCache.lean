module
public import WitegOneShot
@[expose] public section
namespace WitegPriceCache
open WitegForest WitegStrictPools
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def build (price : Nat → Fraction) (first count : Nat) : List Fraction :=
  (List.range count).map (fun i => price (2^(first+i)))

def read (price : Nat → Fraction) (table : List Fraction) (first L : Nat) : Fraction :=
  let i := L.log2
  if first ≤ i ∧ 2^i=L then table[i-first]?.getD (price L) else price L

theorem read_eq (price : Nat → Fraction) (first count : Nat) :
    read price (build price first count) first = price := by
  funext L
  unfold read
  dsimp only
  split
  · rename_i h
    by_cases hi : L.log2-first<count
    · rw [build,List.getElem?_map,List.getElem?_range hi]
      simp only [Option.map_some,Option.getD_some]
      rw [Nat.add_sub_of_le h.1,h.2]
    · have out : count ≤ L.log2-first := by omega
      rw [build,List.getElem?_map,List.getElem?_eq_none (by simpa using out)]
      rfl
  · rfl

def force {α : Type} : List Fraction → (List Fraction → α) → α
  | [], k => k []
  | x::xs, k => forceFraction x fun y => force xs fun ys => k (y::ys)

theorem force_eq {α : Type} (xs : List Fraction) (k : List Fraction → α) : force xs k=k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [force,forceFraction_eq,ih]

def withTable {α : Type} (price : Nat → Fraction) (first count : Nat) (f : (Nat → Fraction) → α) :=
  force (build price first count) fun xs => f (read price xs first)

theorem withTable_eq {α : Type} (price : Nat → Fraction) (first count : Nat) (f : (Nat → Fraction) → α) :
    withTable price first count f = f price := by rw [withTable,force_eq,read_eq]

#print axioms withTable_eq
end WitegPriceCache
