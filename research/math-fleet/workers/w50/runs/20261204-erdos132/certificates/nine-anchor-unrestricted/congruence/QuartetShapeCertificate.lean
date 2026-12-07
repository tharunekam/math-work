import NineQuartetCensus
import IntegralAnchor
import TriangularWordModels

namespace Erdos132.QuartetShapeCertificate

open Erdos132.IntegralAnchor (Coeff scale)
open Erdos132.NineQuartetCensus (Table digit)
open Erdos132.TriangularWordModels (Model point)
open Erdos132.TriangularModels (distSq)

structure MapRow where
  first : Nat
  second : Nat
  third : Nat
  fourth : Nat
  permutation : Nat

def source (w : MapRow) (a : Fin 13) : Nat :=
  if a.val<9 then a.val else
  if a.val=9 then 9+w.first else if a.val=10 then 9+w.second else
  if a.val=11 then 9+w.third else 9+w.fourth

def target (w : MapRow) (a : Fin 13) : Fin 13 :=
  ⟨digit w.permutation a.val%13,Nat.mod_lt _ (by decide)⟩

def coefficient (d : Table) (L : List Coeff) (w : MapRow) (a b : Fin 13) : Coeff :=
  L.getD (d.pair (source w a) (source w b)) (0,0)

def lattice (m : Model) (w : MapRow) (a b : Fin 13) : Int :=
  distSq (point m (target w a)) (point m (target w b))

/-- Every physical edge must satisfy the same projective equality in the two
integer coefficients, with the edge numbered 0,1 serving as the baseline. -/
def Valid (d : Table) (L : List Coeff) (m : Model) (w : MapRow) : Prop :=
  (w.first<w.second ∧ w.second<w.third ∧ w.third<w.fourth ∧ w.fourth<d.newSites) ∧
  (∀ a : Fin 13,digit w.permutation a.val<13) ∧
  (∀ a b : Fin 13,target w a=target w b → a=b) ∧
  (∀ a b : Fin 13,a<b →
    scale (lattice m w 0 1) (coefficient d L w a b)=
    scale (lattice m w a b) (coefficient d L w 0 1))

instance (d : Table) (L : List Coeff) (m : Model) (w : MapRow) : Decidable (Valid d L m w) := by
  unfold Valid
  infer_instance

def checked (d : Table) (L : List Coeff) (m : Model) (w : MapRow) : Bool :=
  decide (Valid d L m w)

theorem verified {d : Table} {L : List Coeff} {m : Model} {w : MapRow}
    (accepted : checked d L m w=true) : Valid d L m w := of_decide_eq_true accepted

end Erdos132.QuartetShapeCertificate
#print axioms Erdos132.QuartetShapeCertificate.verified
