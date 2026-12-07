import EuclideanCarrier
import TriangularWordModels

namespace Erdos132.EuclideanCarrier.Positive

open Erdos132.TriangularWordModels (Model)

structure Placement where
  reflected : Bool
  turns : Nat
  shift : Point
  deriving DecidableEq

def turn (p : Point) : Point := (-p.2,p.1+p.2)

def rotate : Nat → Point → Point
  | 0,p => p
  | n+1,p => rotate n (turn p)

def Placement.act (w : Placement) (p : Point) : Point :=
  plus w.shift (rotate w.turns (if w.reflected then conjugate p else p))

def fitsInside (m : Model) (host : List Point) (w : Placement) : Bool :=
  m.points.all fun p => host.contains (w.act p)

def emptyModel : Model := ⟨0,0,0,[],[]⟩
def identity : Placement := ⟨false,0,(0,0)⟩

def covered (bank : List Model) (host : List Point) (directions : List Placement) (rareOnly : Bool) : Bool :=
  (directions.length==bank.length) &&
  (List.range bank.length).all fun j =>
    let m := bank.getD j emptyModel
    (rareOnly && !(m.rare==3)) || fitsInside m host (directions.getD j identity)

theorem placement {bank : List Model} {host : List Point} {directions : List Placement} {rareOnly : Bool}
    (ok : covered bank host directions rareOnly=true) {j : Nat} (bound : j<bank.length)
    (requested : rareOnly=true → (bank.getD j emptyModel).rare=3) :
    ∀ p∈(bank.getD j emptyModel).points,(directions.getD j identity).act p∈host := by
  have member := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 j (List.mem_range.mpr bound)
  have h : fitsInside (bank.getD j emptyModel) host (directions.getD j identity)=true := by
    cases rareOnly with
    | false => simpa only [Bool.false_and,Bool.false_or] using member
    | true => simpa [requested rfl] using member
  intro p hp
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h p hp)

end Erdos132.EuclideanCarrier.Positive
#print axioms Erdos132.EuclideanCarrier.Positive.placement
