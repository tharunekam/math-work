import RankedTails

namespace Erdos142Interval90.TailDictionary
open Erdos142Interval90.RankedTails Erdos142Interval90.TruthColumns

structure Entry where
  truth : Nat
  members : Pool
  covers : ∀ w, truth.testBit w = true → Occurs members w

def emptyEntry : Entry where
  truth := 0
  members := RankedTails.empty
  covers := by intro w h; simp at h

def zeroEntry : Entry where
  truth := 1
  members := single 0
  covers := by
    intro w h
    change (2^0 : Nat).testBit w = true at h
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at h
    subst w
    exact ⟨0,by decide,rfl⟩

def combine (n : Nat) (a b : Entry) : Entry where
  truth := TruthColumns.append a.truth (b.truth % 2^(2^n)) (2^n)
  members := RankedTails.append a.members (raise n b.members)
  covers := by
    intro w hit
    rw [TruthColumns.append_get] at hit
    by_cases low : w < 2^n
    · rw [if_pos low] at hit
      exact occurs_left _ (a.covers w hit)
    · rw [if_neg low] at hit
      simp only [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq] at hit
      have included := occurs_right a.members (occurs_raise n (b.covers (w-2^n) hit.2))
      have original : (w-2^n) ||| 2^n = w := by
        rw [Nat.or_two_pow_eq_add_of_lt hit.1]
        omega
      simpa only [original] using included

def unpack (n : Nat) : Nat → Nat → Array Entry → Array Entry
  | 0, _, bank => bank
  | count+1, codes, bank =>
    let low := bank[codes % 65536]?.getD emptyEntry
    let high := bank[(codes >>> 16) % 65536]?.getD emptyEntry
    unpack n count (codes >>> 32) (bank.push (combine n low high))

def compile (pages : List (Nat × Nat × Nat)) : Array Entry :=
  pages.foldl (fun bank page => unpack page.1 page.2.1 page.2.2 bank) #[emptyEntry,zeroEntry]

end Erdos142Interval90.TailDictionary
