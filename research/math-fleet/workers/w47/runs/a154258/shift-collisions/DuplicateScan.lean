module
prelude
public import DuplicateProfiles
import Init.RCases
import Init.Omega

@[expose] public section
namespace A154258.DuplicateProfiles
open A154258.FiftyCore A154258.SquareProgression

structure Window where
  short : Nat × Nat
  long : Nat × Nat
  phase : Nat

def window (m k : Nat) : Window :=
  ⟨residues m (k+6), residues m (2*k+9), k%3⟩

def advanceWindow (m : Nat) (w : Window) : Window :=
  ⟨advance m w.short, advance m (advance m w.long), (w.phase+1)%3⟩

theorem window_next (m k : Nat) : window m (k+1) = advanceWindow m (window m k) := by
  unfold window advanceWindow
  rw [show k+1+6=(k+6)+1 by omega, show 2*(k+1)+9=((2*k+9)+1)+1 by omega,
    advance_residues m (k+6), advance_residues m ((2*k+9)+1), advance_residues m (2*k+9)]
  rw [Nat.mod_add_mod]

def test (m r : Nat) (qs : List Nat) (w : Window) :=
  badShift m r ((w.long.1+w.long.2)+w.short.1^2) qs &&
  (w.phase != 1 || badShift m r (w.long.1+w.short.1^2) qs)

def scan (m r : Nat) (qs : List Nat) : Nat → Window → Bool
  | 0,_ => true
  | n+1,w => test m r qs w && scan m r qs n (advanceWindow m w)

theorem scan_sound {m r : Nat} {qs : List Nat} (n k : Nat)
    (ok : scan m r qs n (window m k) = true) :
    ∀ i < n, test m r qs (window m (k+i)) = true := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    simp only [scan, Bool.and_eq_true, ← window_next] at ok
    intro i hi
    cases i with
    | zero => exact ok.1
    | succ i =>
      have h := ih (k+1) ok.2 i (by omega)
      simpa only [show k+1+i=k+(i+1) by omega] using h

theorem short_residue (m k : Nat) :
    (fibPair (k+6)).1 % m = (window m k).short.1 := rfl

theorem long_residue (m k : Nat) :
    (fibPair (2*k+11)).1 % m =
    ((window m k).long.1+(window m k).long.2)%m := by
  change (fibPair (2*k+11)).1%m =
    ((fibPair (2*k+9)).1%m+(fibPair (2*k+9)).2%m)%m
  rw [show 2*k+11=(2*k+9)+2 by omega]
  exact Nat.add_mod _ _ _

theorem test_sound {m r k : Nat} {qs : List Nat}
    (ok : test m r qs (window m k) = true) :
    badShift m r (shift 11 k) qs = true ∧
    (k%3 = 1 → badShift m r (shift 9 k) qs = true) := by
  simp only [test, Bool.and_eq_true] at ok
  have hA : shift 11 k % m =
      ((window m k).long.1+(window m k).long.2+(window m k).short.1^2)%m := by
    unfold shift
    rw [Nat.add_mod,Nat.add_mod ((window m k).long.1+(window m k).long.2),
        Nat.pow_mod ((fibPair (k+6)).1),short_residue m k,long_residue m k]
  have hB : shift 9 k % m =
      ((window m k).long.1+(window m k).short.1^2)%m := by
    unfold shift
    rw [Nat.add_mod,Nat.add_mod ((window m k).long.1), Nat.pow_mod,short_residue]
    simp only [window,residues,Nat.pow_mod,Nat.mod_mod]
  constructor
  · unfold badShift at *
    rw [hA]
    exact ok.1
  · intro hk
    have condition : (window m k).phase = 1 := hk
    have hz : ((1:Nat) != 1) = false := rfl
    simpa only [badShift,hB,condition,hz,Bool.false_or] using ok.2

end A154258.DuplicateProfiles
#print axioms A154258.DuplicateProfiles.scan_sound
#print axioms A154258.DuplicateProfiles.test_sound
