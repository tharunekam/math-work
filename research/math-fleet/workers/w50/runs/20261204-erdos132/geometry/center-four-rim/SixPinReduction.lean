prelude
import PlaneTrilateration
import OneMissingReduction
import SixPinCoverage

namespace Erdos132.SixPinCoverage
open Lean.Grind Erdos132.PlaneTrilateration

/-- Six planar references without four collinear pins preserve distinct sites
when the reduced positive palette has at most one unnamed value. -/
theorem injective_reduction {A K R V : Type} [Field K]
    (coord : A → K × K) (cinj : ∀ a b, coord a = coord b → a = b)
    (k : K) (two : (2:K) ≠ 0) (weight : k ≠ 0)
    (pin : Pin → A) (inj : ∀ i j, pin i = pin j → i = j)
    (nf : NoFourOnLine (fun i j l => det (coord (pin i)) (coord (pin j)) (coord (pin l)) ≠ 0))
    (loc : A → V) (reduce : K → R) (zero : R) (named realized : K → Prop)
    (positive : ∀ x y, x ≠ y → realized (squared k (coord x) (coord y)))
    (nz : ∀ c, named c → reduce c ≠ zero)
    (sep : ∀ c d, named c → named d → reduce c = reduce d → c = d)
    (one : ∀ c d, realized c → realized d → ¬named c → ¬named d → c = d)
    (diag : ∀ x y, loc x = loc y → reduce (squared k (coord x) (coord y)) = zero)
    (comp : ∀ x y, loc x = loc y → ∀ i, reduce (squared k (coord x) (coord (pin i))) =
        reduce (squared k (coord y) (coord (pin i)))) :
    ∀ x y, loc x = loc y → x = y := by
  apply Erdos132.OneMissingReduction.sites_separated
    (fun x y => squared k (coord x) (coord y)) loc reduce zero pin named realized
    positive nz sep one diag comp
  intro x y same
  apply cinj
  exact match unaffected_frame pin inj x y _ nf with
  | ⟨i,j,l,fr,hi,hj,hl⟩ => three_spokes two weight fr
    (same i (fun e => hi.1 e.symm) (fun e => hi.2 e.symm))
    (same j (fun e => hj.1 e.symm) (fun e => hj.2 e.symm))
    (same l (fun e => hl.1 e.symm) (fun e => hl.2 e.symm))

#print axioms injective_reduction
end Erdos132.SixPinCoverage
