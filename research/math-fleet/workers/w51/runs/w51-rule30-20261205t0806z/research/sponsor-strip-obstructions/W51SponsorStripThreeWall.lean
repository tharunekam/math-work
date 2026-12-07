import W51SponsorStripTorus

/-! A three-time, twelve-space Rule 30 torus supplies two incompatible
right neighbors for every nonconstant three-letter wall word. -/
namespace W51.SponsorStripThreeWall

open Ruliology.CellularAutomata
open Rule30Jen Rule30StripCertificates
open W51.SponsorStripTorus

private def col : Nat → Nat
  | 0 => 1 | 1 => 5 | 2 => 6 | 3 => 4 | 4 => 4 | 5 => 6
  | 6 => 3 | 7 => 2 | 8 => 2 | 9 => 3 | 10 => 5 | 11 => 1
  | _ => 0

private def torus (t x : Nat) := (col (x%12)).testBit (t%3)

private theorem table :
    ∀ t : Fin 3, ∀ x : Fin 12,
      torus (t.val+1) (x.val+1) =
        rule (torus t.val x.val) (torus t.val (x.val+1)) (torus t.val (x.val+2)) :=
  by decide +kernel

private theorem torus_step (t x : Nat) :
    torus (t+1) (x+1) = rule (torus t x) (torus t (x+1)) (torus t (x+2)) := by
  have law := table ⟨t%3,by omega⟩ ⟨x%12,by omega⟩
  change torus (t%3+1) (x%12+1) =
    rule (torus (t%3) (x%12)) (torus (t%3) (x%12+1)) (torus (t%3) (x%12+2)) at law
  simpa only [torus,Nat.mod_mod,show (t%3+1)%3=(t+1)%3 by omega,
    show (x%12+1)%12=(x+1)%12 by omega,show (x%12+2)%12=(x+2)%12 by omega] using law

/-- The three successive wall letters, from low to high bits. -/
def word (q : Nat) : List Bool := [q.testBit 0,q.testBit 1,q.testBit 2]

private def background (x q : Nat) (matching : col (x%12) = q) : Background (word q) where
  bit t i := torus t (x+i)
  step t i := by
    simpa only [Nat.add_assoc] using torus_step t (x+i)
  period t i := by
    change torus (t+3) (x+i) = torus t (x+i)
    unfold torus
    rw [show (t+3)%3=t%3 by omega]
  wall t ht := by
    change t<3 at ht
    change (col (x%12)).testBit (t%3) = (word q).getD t false
    rw [matching]
    rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with h|h|h <;> subst t <;> rfl

private def first : Nat → Nat
  | 1 => 0 | 2 => 7 | 3 => 6 | 4 => 3 | 5 => 1 | 6 => 2 | _ => 0

private def second : Nat → Nat
  | 1 => 11 | 2 => 8 | 3 => 9 | 4 => 4 | 5 => 10 | 6 => 5 | _ => 0

private def phase : Nat → Nat
  | 1 => 2 | 2 => 0 | 3 => 2 | 4 => 1 | 5 => 1 | 6 => 0 | _ => 0

private theorem collisions :
    ∀ v : Fin 8, 0<v.val → v.val<7 →
      col (first v.val % 12) = v.val ∧ col (second v.val % 12) = v.val ∧
      phase v.val < 3 ∧ (word v.val).getD (phase v.val) false = false ∧
      torus (phase v.val) (first v.val + 1) ≠ torus (phase v.val) (second v.val + 1) :=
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
