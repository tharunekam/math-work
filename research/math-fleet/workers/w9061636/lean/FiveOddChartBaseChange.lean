import FiveOddChart

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.IntegralTower
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_affineBranch (f : R →+* S) (A lambda : R) (E : Fin 5 → R) :
    (affineBranch A lambda E).map f = affineBranch (f A) (f lambda) (fun j => f (E j)) := by
  simp [affineBranch]

theorem map_infinityBranch (f : R →+* S) (A lambda : R) (E : Fin 5 → R) :
    (infinityBranch A lambda E).map f = infinityBranch (f A) (f lambda) (fun j => f (E j)) := by
  simp [infinityBranch]

theorem map_oddScale (f : R →+* S) (A : Rˣ) (V : Fin 4 → Rˣ) :
    f (oddScale A V : R) =
      (oddScale (Units.map f A) (fun j => Units.map f (V j)) : S) := by
  simp [oddScale]

theorem map_oddRoots (f : R →+* S) (lambda : R) (A : Rˣ) (V : Fin 4 → Rˣ)
    (j : Fin 5) :
    f (oddRoots lambda A V j) =
      oddRoots (f lambda) (Units.map f A) (fun i => Units.map f (V i)) j := by
  refine Fin.cases ?_ (fun i => ?_) j <;>
    simp [oddRoots, reciprocalRoots, oddScale]

theorem map_oddBranch (f : R →+* S) (lambda : R) (A : Rˣ) (V : Fin 4 → Rˣ) :
    (oddBranch lambda A V).map f =
      oddBranch (f lambda) (Units.map f A) (fun j => Units.map f (V j)) := by
  simp only [oddBranch, map_prod, Polynomial.map_sub, map_X, map_C, map_oddRoots]

#print axioms map_oddBranch
end
end BealCM.FiveFibre.IntegralTower
