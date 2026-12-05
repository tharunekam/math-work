import FleetHelpers.Deletion
import Mathlib.Tactic.Ring

namespace FleetHelpers.RoundedFifteen

/-- The cubic envelope over one arithmetic progression. -/
def poly (q a b c : ℕ) : ℕ := ((100*q+a)*q+b)*q+c

private theorem next {f : ℕ → ℕ}
    (delete : ∀ n : ℕ, 15 ≤ n → f (n+1)*(n-2) ≤ (n+1)*f n)
    {n u v : ℕ} (hn : 15 ≤ n) (old : f n ≤ u)
    (strict : (n+1)*u < (v+1)*(n-2)) : f (n+1) ≤ v := by
  by_contra! large
  have step := Nat.mul_le_mul_right (n-2) (show v+1 ≤ f (n+1) by omega)
  exact (Nat.not_lt_of_ge (step.trans ((delete n hn).trans (Nat.mul_le_mul_left _ old)))) strict

/-- Integral rounding over all ten consecutive residues gives a cubic
upper bound on the infinite progression 15,25,35,… . -/
theorem integer_envelope (f : ℕ → ℕ) (start : f 15 ≤ 275)
    (delete : ∀ n : ℕ, 15 ≤ n → f (n+1)*(n-2) ≤ (n+1)*f n) (q : ℕ) :
    f (10*q+15) ≤ poly q 420 589 275 := by
  induction q with
  | zero => simpa [poly] using start
  | succ q ih =>
    have s16 : f (10*q+16) ≤ poly q 450 676 338 := by
      apply next delete (n := 10*q+15) (by omega) ih
      change (10*q+16)*(poly q 420 589 275) < (poly q 450 676 338+1)*(10*q+13)
      unfold poly
      ring_nf
      omega
    have s17 : f (10*q+17) ≤ poly q 480 769 410 := by
      apply next delete (n := 10*q+16) (by omega) s16
      change (10*q+17)*(poly q 450 676 338) < (poly q 480 769 410+1)*(10*q+14)
      unfold poly
      ring_nf
      omega
    have s18 : f (10*q+18) ≤ poly q 510 868 492 := by
      apply next delete (n := 10*q+17) (by omega) s17
      change (10*q+18)*(poly q 480 769 410) < (poly q 510 868 492+1)*(10*q+15)
      unfold poly
      ring_nf
      omega
    have s19 : f (10*q+19) ≤ poly q 540 973 584 := by
      apply next delete (n := 10*q+18) (by omega) s18
      change (10*q+19)*(poly q 510 868 492) < (poly q 540 973 584+1)*(10*q+16)
      unfold poly
      ring_nf
      omega
    have s20 : f (10*q+20) ≤ poly q 570 1084 687 := by
      apply next delete (n := 10*q+19) (by omega) s19
      change (10*q+20)*(poly q 540 973 584) < (poly q 570 1084 687+1)*(10*q+17)
      unfold poly
      ring_nf
      omega
    have s21 : f (10*q+21) ≤ poly q 600 1201 801 := by
      apply next delete (n := 10*q+20) (by omega) s20
      change (10*q+21)*(poly q 570 1084 687) < (poly q 600 1201 801+1)*(10*q+18)
      unfold poly
      ring_nf
      omega
    have s22 : f (10*q+22) ≤ poly q 630 1324 927 := by
      apply next delete (n := 10*q+21) (by omega) s21
      change (10*q+22)*(poly q 600 1201 801) < (poly q 630 1324 927+1)*(10*q+19)
      unfold poly
      ring_nf
      omega
    have s23 : f (10*q+23) ≤ poly q 660 1453 1066 := by
      apply next delete (n := 10*q+22) (by omega) s22
      change (10*q+23)*(poly q 630 1324 927) < (poly q 660 1453 1066+1)*(10*q+20)
      unfold poly
      ring_nf
      omega
    have s24 : f (10*q+24) ≤ poly q 690 1588 1218 := by
      apply next delete (n := 10*q+23) (by omega) s23
      change (10*q+24)*(poly q 660 1453 1066) < (poly q 690 1588 1218+1)*(10*q+21)
      unfold poly
      ring_nf
      omega
    have s25 : f (10*q+25) ≤ poly (q+1) 420 589 275 := by
      apply next delete (n := 10*q+24) (by omega) s24
      change (10*q+25)*(poly q 690 1588 1218) < (poly (q+1) 420 589 275+1)*(10*q+22)
      unfold poly
      ring_nf
      omega
    rw [show 10*(q+1)+15 = 10*q+25 by omega]
    exact s25

theorem extremal_envelope (small : Hypergraph.cliqueExtremalNumber 15 3 4 ≤ 275) (q : ℕ) :
    Hypergraph.cliqueExtremalNumber (10*q+15) 3 4 ≤ poly q 420 589 275 := by
  apply integer_envelope (fun n => Hypergraph.cliqueExtremalNumber n 3 4) small _ q
  intro n hn
  simpa only [show n+1-3 = n-2 by omega] using Deletion.deletion_count n 3 4 (by omega)

#print axioms integer_envelope
#print axioms extremal_envelope
end FleetHelpers.RoundedFifteen
