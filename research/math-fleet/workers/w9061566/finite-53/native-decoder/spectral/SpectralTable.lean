import Mathlib.Tactic

namespace Erdos28.SpectralTable

/-- Offset binary encoding of a finite sequence of signed integers. -/
def digit (bits offset packed i : Nat) : Int :=
  Int.ofNat ((packed >>> (bits*i)) % (2^bits)) - Int.ofNat offset

structure Data where
  a : Nat
  c : Nat
  v : Nat
  slack : Int

def Data.feature (d : Data) := digit 22 (2^20) d.a
def Data.sumWeight (d : Data) := digit 42 (2^40) d.c
def Data.diffWeight (d : Data) := digit 42 (2^40) d.v

def validPair (d : Data) (a b : Nat) : Bool :=
  decide (2*d.feature a*d.feature b ≤ d.sumWeight (a+b) + d.diffWeight (a-b) + d.slack)

def below (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && below f n

theorem below_sound (f : Nat → Bool) (n : Nat) (h : below f n = true) :
    ∀ i < n, f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have e : f n = true ∧ below f n = true := by
      simpa only [below, Bool.and_eq_true] using h
    intro i hi
    by_cases eq : i=n
    · simpa [eq] using e.1
    · exact ih e.2 i (by omega)

def rows (d : Data) (start len : Nat) : Bool :=
  below (fun step => below (validPair d (start+step)) (start+step+1)) len

theorem from_rows (d : Data) (start len a b : Nat)
    (ok : rows d start len = true) (lo : start ≤ a) (hi : a < start+len) (hb : b ≤ a) :
    2*d.feature a*d.feature b ≤ d.sumWeight (a+b) + d.diffWeight (a-b) + d.slack := by
  have ha := below_sound _ len ok (a-start) (by omega)
  have e : start+(a-start)=a := by omega
  change below (validPair d (start+(a-start))) (start+(a-start)+1)=true at ha
  rw [e] at ha
  exact of_decide_eq_true (below_sound _ _ ha b (by omega))

end Erdos28.SpectralTable

#print axioms Erdos28.SpectralTable.from_rows
