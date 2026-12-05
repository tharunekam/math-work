import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin

namespace Erdos132.AnchorCovers

open Finset

structure Triple (n : ℕ) where
  a : Fin n
  b : Fin n
  c : Fin n
  deriving DecidableEq, Repr

def present {n : ℕ} (s : Finset (Fin n)) (t : Triple n) : Bool :=
  decide (t.a∈s ∧ t.b∈s ∧ t.c∈s)

def covers {n : ℕ} (need : ℕ) (triangles : List (Triple n)) : Bool :=
  decide (∀ s : Finset (Fin n), need≤s.card → triangles.any (present s)=true)

theorem select {n need : ℕ} {triangles : List (Triple n)}
    (certificate : covers need triangles=true) (s : Finset (Fin n)) (large : need≤s.card) :
    ∃ t ∈ triangles, t.a∈s ∧ t.b∈s ∧ t.c∈s := by
  have all : ∀ s : Finset (Fin n), need≤s.card → triangles.any (present s)=true :=
    of_decide_eq_true certificate
  obtain ⟨t,ht,inS⟩ := List.any_eq_true.mp (all s large)
  exact ⟨t,ht,of_decide_eq_true inS⟩

end Erdos132.AnchorCovers
#print axioms Erdos132.AnchorCovers.select
