import PhysicalGraphOccurrence
import PhysicalCensusSchema
import Init.Data.List.Nat.Pairwise
import Init.Data.List.Nat.Range

namespace Erdos132.PhysicalCensusSelections
open Erdos132.PhysicalMinorCertificate Erdos132.PhysicalGraphOccurrence Erdos132.PhysicalCensusLaws

structure Pick (n k : Nat) (u : List Nat) where
  idx : Fin k→Nat
  bound : ∀i,idx i<n
  mem : ∀i,idx i∈u
  one : Function.Injective idx

def save {n k : Nat} {u : List Nat} (len : u.length=k) (clean : u.Nodup)
    (inside : ∀i∈u,i<n) : Pick n k u where
  idx i := u.get (i.cast len.symm)
  mem i := List.get_mem _ _
  bound i := inside _ (List.get_mem _ _)
  one := by
    intro i j eq
    apply Fin.ext
    exact (List.getElem_inj clean).mp eq

def pick (mask n k : Nat) (len : (selected mask n).length=k) : Pick n k (selected mask n) :=
  save len (List.Pairwise.filter _ List.nodup_range)
    (fun _ h => List.mem_range.mp (List.mem_filter.mp h).1)

theorem pair_true {l : List Nat} {P : Nat→Nat→Bool} (h : pairTest l P=true)
    {i j : Nat} (a : i∈l) (b : j∈l) (ne : i≠j) : P i j=true := by
  have hi := List.all_eq_true.mp h i a
  have hj := List.all_eq_true.mp hi j b
  simpa [ne] using hj

theorem cross_true {u v : List Nat} {P : Nat→Nat→Bool} (h : crossTest u v P=true)
    {i j : Nat} (a : i∈u) (b : j∈v) : P i j=true :=
  List.all_eq_true.mp (List.all_eq_true.mp h i a) j b

def atPoint {E : V→V→Bool} {n k : Nat} {g : Graph} {u : List Nat}
    (L : Labelling E n g) (P : Pick n k u) (i : Fin k) := L.point (P.idx i)

theorem point_injective {E : V→V→Bool} {n k : Nat} {g : Graph} {u : List Nat}
    (L : Labelling E n g) (P : Pick n k u) : Function.Injective (atPoint L P) :=
  fun i j eq => P.one (L.one _ (P.bound i) _ (P.bound j) eq)

theorem pair_marked {E : V→V→Bool} {n k : Nat} {g : Graph} {u : List Nat}
    (L : Labelling E n g) (P : Pick n k u) (h : pairTest u (adjacent g)=true)
    {i j : Fin k} (ne : i≠j) : E (atPoint L P i) (atPoint L P j)=true :=
  (L.edge _ (P.bound i) _ (P.bound j)).symm.trans (pair_true h (P.mem i) (P.mem j) (P.one.ne ne))

theorem pair_frozen {E : V→V→Bool} {n k : Nat} {g : Graph} {u : List Nat}
    (L : Labelling E n g) (P : Pick n k u) (h : pairTest u (fun i j => !(adjacent g i j))=true)
    {i j : Fin k} (ne : i≠j) : E (atPoint L P i) (atPoint L P j)=false := by
  change E (L.point (P.idx i)) (L.point (P.idx j))=false
  rw [←L.edge _ (P.bound i) _ (P.bound j)]
  simpa using pair_true h (P.mem i) (P.mem j) (P.one.ne ne)

theorem cross_marked {E : V→V→Bool} {n k t : Nat} {g : Graph} {u v : List Nat}
    (L : Labelling E n g) (P : Pick n k u) (Q : Pick n t v) (h : crossTest u v (adjacent g)=true)
    (i : Fin k) (j : Fin t) : E (atPoint L P i) (atPoint L Q j)=true :=
  (L.edge _ (P.bound i) _ (Q.bound j)).symm.trans (cross_true h (P.mem i) (Q.mem j))

theorem cross_frozen {E : V→V→Bool} {n k t : Nat} {g : Graph} {u v : List Nat}
    (L : Labelling E n g) (P : Pick n k u) (Q : Pick n t v)
    (h : crossTest u v (fun i j => !(adjacent g i j))=true)
    (i : Fin k) (j : Fin t) : E (atPoint L P i) (atPoint L Q j)=false := by
  change E (L.point (P.idx i)) (L.point (Q.idx j))=false
  rw [←L.edge _ (P.bound i) _ (Q.bound j)]
  simpa using cross_true h (P.mem i) (Q.mem j)

theorem no_clique {E : V→V→Bool} {n : Nat} {g : Graph} {u : List Nat}
    (C : Laws E) (L : Labelling E n g) (P : Pick n 4 u) (h : pairTest u (adjacent g)=true) : False :=
  C.four (atPoint L P 0) (atPoint L P 1) (atPoint L P 2) (atPoint L P 3)
    (pair_marked L P h (by decide)) (pair_marked L P h (by decide)) (pair_marked L P h (by decide))
    (pair_marked L P h (by decide)) (pair_marked L P h (by decide)) (pair_marked L P h (by decide))

theorem no_two {E : V→V→Bool} {n : Nat} {g : Graph} {u v : List Nat} (C : Laws E)
    (L : Labelling E n g) (P : Pick n 2 u) (Q : Pick n 3 v)
    (inside : pairTest v (fun i j => !(adjacent g i j))=true)
    (cross : crossTest u v (adjacent g)=true) : False := by
  apply C.two (atPoint L Q 0) (atPoint L Q 1) (atPoint L Q 2) (atPoint L P 0) (atPoint L P 1)
    ((point_injective L Q).ne (by decide)) ((point_injective L Q).ne (by decide))
    ((point_injective L Q).ne (by decide)) ((point_injective L P).ne (by decide))
    (pair_frozen L Q inside (by decide)) (pair_frozen L Q inside (by decide))
    (pair_frozen L Q inside (by decide))
  intro a ha b hb
  rw [C.sym a b]
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl <;> exact cross_marked L P Q cross _ _

theorem no_triangle {E : V→V→Bool} {n : Nat} {g : Graph} {u v : List Nat} (C : Laws E)
    (L : Labelling E n g) (P : Pick n 2 u) (Q : Pick n 3 v)
    (base : pairTest u (fun i j => !(adjacent g i j))=true)
    (inside : pairTest v (adjacent g)=true) (cross : crossTest u v (fun i j => !(adjacent g i j))=true) :
    False := by
  let p := atPoint L P 0
  let q := atPoint L P 1
  let t : Fin 3→Common E p q := fun i => ⟨atPoint L Q i,cross_frozen L P Q cross 0 i,cross_frozen L P Q cross 1 i⟩
  have rule := (C.common p q ((point_injective L P).ne (by decide)) (pair_frozen L P base (by decide))).1
  exact rule (t 0) (t 1) (t 2) (pair_marked L Q inside (by decide))
    (pair_marked L Q inside (by decide)) (pair_marked L Q inside (by decide))

end Erdos132.PhysicalCensusSelections
#print axioms Erdos132.PhysicalCensusSelections.no_clique
#print axioms Erdos132.PhysicalCensusSelections.no_two
#print axioms Erdos132.PhysicalCensusSelections.no_triangle
