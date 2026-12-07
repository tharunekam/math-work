import W51SponsorStripTorus
import Ruliology.CellularAutomata.Rule30EtherThree

/-! The sponsor's period-three ether supplies two incompatible right neighbors
for every nonconstant three-letter wall word. The independent enumeration
was translated nine spatial cells, giving exactly ether3 (x+9) t. The
published rule, period, and alignment theorem are used directly below. -/
namespace W51.SponsorStripThreeWall

open Ruliology.CellularAutomata
open Rule30Jen Rule30StripCertificates Rule30EtherThree
open W51.SponsorStripTorus

/-- The three successive wall letters, from low to high bits. -/
def word (q : Nat) : List Bool := [q.testBit 0,q.testBit 1,q.testBit 2]

private def background (x q : Nat) (matching : aligned3 (word q) (x+9) 0 = true) :
    Background (word q) where
  bit t i := ether3 ((x+9)+i) t
  step t i := by
    have orbit := ether3_rule ((x+9)+(i+1)) t
    have left : ether3 (((x+9)+(i+1))+11) t = ether3 ((x+9)+i) t := ether3_congr (by omega) rfl
    rw [left] at orbit
    exact orbit
  period t i := ether3_period ((x+9)+i) t
  wall t ht := by
    change ether3 (x+9) t = (word q).getD t false
    simpa only [Nat.add_zero,wordAt3,Nat.mod_eq_of_lt (show t<3 from ht)] using aligned3_spec matching t

private def first : Nat → Nat
  | 1 => 0 | 2 => 7 | 3 => 6 | 4 => 3 | 5 => 1 | 6 => 2 | _ => 0

private def second : Nat → Nat
  | 1 => 11 | 2 => 8 | 3 => 9 | 4 => 4 | 5 => 10 | 6 => 5 | _ => 0

private def phase : Nat → Nat
  | 1 => 2 | 2 => 0 | 3 => 2 | 4 => 1 | 5 => 1 | 6 => 0 | _ => 0

private theorem collisions :
    ∀ v : Fin 8, 0<v.val → v.val<7 →
      aligned3 (word v.val) (first v.val+9) 0 = true ∧
      aligned3 (word v.val) (second v.val+9) 0 = true ∧
      phase v.val < 3 ∧ (word v.val).getD (phase v.val) false = false ∧
      ether3 ((first v.val+9)+1) (phase v.val) ≠ ether3 ((second v.val+9)+1) (phase v.val) :=
  by decide +kernel

theorem no_certificate_at_code (q : Nat) (nonzero : 0<q) (notSeven : q<7)
    (K m : Nat) (positive : 0<K) : stripCert (word q) K m = false := by
  obtain ⟨left,right,inside,white,different⟩ :=
    collisions (⟨q,by omega⟩ : Fin 8) nonzero notSeven
  exact two_backgrounds_obstruct (background (first q) q left) (background (second q) q right)
    (phase q) inside white different K m positive

private def code (a b c : Bool) := a.toNat+2*b.toNat+4*c.toNat

private theorem code_ok : ∀ a b c : Bool, (a ≠ b ∨ b ≠ c) →
    0 < code a b c ∧ code a b c < 7 ∧ word (code a b c) = [a,b,c] := by decide +kernel

/-- No positive width and no transient cycle count makes the sponsor's
cyclic strip test pass for a nonconstant three-letter wall word. -/
theorem no_nonconstant_three_certificate (a b c : Bool) (different : a ≠ b ∨ b ≠ c)
    (K m : Nat) (positive : 0<K) : stripCert [a,b,c] K m = false := by
  obtain ⟨lo,hi,w⟩ := code_ok a b c different
  rw [←w]
  exact no_certificate_at_code (code a b c) lo hi K m positive


/-- All positive powers fail as well. This covers every period word
obtained by changing the chosen size of a nonconstant three-cycle. -/
theorem no_power_of_nonconstant_three (a b c : Bool) (different : a ≠ b ∨ b ≠ c)
    (n K m : Nat) (positive : 0<K) : stripCert (repeatWord [a,b,c] (n+1)) K m = false := by
  obtain ⟨lo,hi,w⟩ := code_ok a b c different
  let q := code a b c
  obtain ⟨left,right,inside,white,changed⟩ :=
    collisions (⟨q,Nat.lt_trans hi (by decide)⟩ : Fin 8) lo hi
  rw [←w]
  exact two_backgrounds_all_powers (background (first q) q left) (background (second q) q right)
    (phase q) inside white changed n K m positive

#print axioms no_power_of_nonconstant_three
#print axioms no_certificate_at_code
#print axioms no_nonconstant_three_certificate
end W51.SponsorStripThreeWall
