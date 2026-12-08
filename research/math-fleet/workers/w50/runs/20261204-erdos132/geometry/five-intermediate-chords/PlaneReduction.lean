prelude
import PlaneTrilateration
import FivePinCoverage
import OneMissingReduction

namespace Erdos132.PlaneReduction

open Lean.Grind
open Erdos132.PlaneTrilateration
open Erdos132.FivePinCoverage

/-- A planar distance configuration embeds on its sites after specialization
when the residue palette separates all but one realized positive color.
Five marked sites are required; every three form a noncollinear frame. -/
theorem injective_reduction {X K R V : Type} [Field K]
    (coord : X → K × K) (coord_inj : ∀ x y, coord x = coord y → x = y)
    (k : K) (two : (2:K) ≠ 0) (weight : k ≠ 0)
    (pin : Pin → X) (pin_inj : ∀ i j, pin i = pin j → i = j)
    (frame : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      det (coord (pin i)) (coord (pin j)) (coord (pin l)) ≠ 0)
    (loc : X → V) (reduce : K → R) (zero : R)
    (named realized : K → Prop)
    (positive : ∀ x y, x ≠ y → realized (squared k (coord x) (coord y)))
    (nonzero : ∀ c, named c → reduce c ≠ zero)
    (separate : ∀ c d, named c → named d → reduce c = reduce d → c = d)
    (missing : ∀ c d, realized c → realized d → ¬ named c → ¬ named d → c = d)
    (diagonal : ∀ x y, loc x = loc y → reduce (squared k (coord x) (coord y)) = zero)
    (compatible : ∀ x y, loc x = loc y → ∀ i,
      reduce (squared k (coord x) (coord (pin i))) =
      reduce (squared k (coord y) (coord (pin i)))) :
    ∀ x y, loc x = loc y → x = y := by
  apply Erdos132.OneMissingReduction.sites_separated
    (fun x y => squared k (coord x) (coord y)) loc reduce zero pin named realized
    positive nonzero separate missing diagonal compatible
  intro x y same
  apply coord_inj
  have available := three_unaffected pin pin_inj x y
  exact match available with
  | ⟨i,j,l,ij,il,jl,hi,hj,hl⟩ =>
    three_spokes two weight (frame i j l ij il jl)
      (same i (fun e => hi.1 e.symm) (fun e => hi.2 e.symm))
      (same j (fun e => hj.1 e.symm) (fun e => hj.2 e.symm))
      (same l (fun e => hl.1 e.symm) (fun e => hl.2 e.symm))

#print axioms injective_reduction
end Erdos132.PlaneReduction
