import FixedSixPaletteCensus
import PlanarGram
import Mathlib.Tactic

namespace Erdos132.FixedSixPalette
open Erdos132.PlanarGram (Plane sqDist gramPolynomial gram_eq_zero)

private def atLabel (xs : List Int) (c : Nat) : Int := (xs[c]?).getD 0

theorem normalized_gram_zero (p q r s : Plane) (L : ℝ) (nz : L ≠ 0)
    (a b c d e f : Int)
    (pq : sqDist p q=L*(a:ℝ)) (pr : sqDist p r=L*(b:ℝ)) (ps : sqDist p s=L*(c:ℝ))
    (qr : sqDist q r=L*(d:ℝ)) (qs : sqDist q s=L*(e:ℝ)) (rs : sqDist r s=L*(f:ℝ)) :
    gram a b c d e f=0 := by
  have planar := gram_eq_zero p q r s
  rw [pq,pr,ps,qr,qs,rs] at planar
  have hom : gramPolynomial (L*a) (L*b) (L*c) (L*d) (L*e) (L*f) =
      L^3*(gram a b c d e f : ℝ) := by
    simp only [gramPolynomial,gram]
    push_cast
    ring
  rw [hom] at planar
  have zero := (mul_eq_zero.mp planar).resolve_left (pow_ne_zero _ nz)
  exact_mod_cast zero

private theorem probe_of_tuple (row : Row) (v : List Int) (p : Nat → Plane) (L : ℝ) (nz : L ≠ 0)
    (physical : ∀ i j, i<j → j<row.n → sqDist (p i) (p j)=L*(atLabel v (digit row i j):ℝ))
    (a b c d : Nat) (ab : a<b) (bc : b<c) (cd : c<d) (under : d<row.n)
    (colors : List Nat) (listed : colors =
      [digit row a b,digit row a c,digit row a d,digit row b c,digit row b d,digit row c d]) :
    passes v ⟨[a,b,c,d],colors⟩ = true := by
  subst colors
  have cert := normalized_gram_zero (p a) (p b) (p c) (p d) L nz
    _ _ _ _ _ _ (physical a b ab (by omega)) (physical a c (by omega) (by omega))
    (physical a d (by omega) under) (physical b c bc (by omega)) (physical b d (by omega) under)
    (physical c d cd under)
  exact beq_iff_eq.mpr cert

private theorem probe_from_ground (row : Row) (v : List Int) (p : Nat → Plane) (L : ℝ) (nz : L ≠ 0)
    (physical : ∀ i j, i<j → j<row.n → sqDist (p i) (p j)=L*(atLabel v (digit row i j):ℝ))
    (query : Probe) (valid : grounded row query=true) : passes v query=true := by
  obtain ⟨sites,colors⟩ := query
  match sites with
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp [grounded] at valid
  | [a,b,c,d] =>
    have facts : a<b ∧ b<c ∧ c<d ∧ d<row.n ∧ colors =
        [digit row a b,digit row a c,digit row a d,digit row b c,digit row b d,digit row c d] := by
      simpa only [grounded,decide_eq_true_eq] using valid
    exact probe_of_tuple row v p L nz physical a b c d facts.1 facts.2.1 facts.2.2.1
      facts.2.2.2.1 colors facts.2.2.2.2

/-- For an actual planar point array whose squared-distance labels are a scaled
permutation of 1,3,4,7,9,12, the 32 checked four-point minors enforce exactly
the finite lists of surviving assignments. -/
theorem physical_assignment (row : Row) (inCatalogue : row ∈ rows) (v : List Int)
    (palette : v.Perm fixed) (p : Nat → Plane) (L : ℝ) (nz : L≠0)
    (physical : ∀ i j, i<j → j<row.n →
      sqDist (p i) (p j)=L*(((v[digit row i j]?).getD 0):ℝ)) :
    v ∈ row.accepted := by
  apply forced_assignment row inCatalogue v palette
  apply List.all_eq_true.mpr
  intro query hq
  exact probe_from_ground row v p L nz physical query
    (List.all_eq_true.mp (rows_closed row inCatalogue).1 query hq)

end Erdos132.FixedSixPalette
#print axioms Erdos132.FixedSixPalette.normalized_gram_zero
#print axioms Erdos132.FixedSixPalette.physical_assignment
