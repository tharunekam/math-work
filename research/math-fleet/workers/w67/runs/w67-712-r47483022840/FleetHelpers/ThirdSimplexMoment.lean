import FleetHelpers.SymmetricRowGap
import FleetHelpers.OddSimplexAverage

namespace FleetHelpers.ThirdSimplexMoment

open Finset FleetHelpers.OddSimplexFaces FleetHelpers.OddRowGap

variable {V : Type*} [DecidableEq V]

def deficiency (F : Finset (Finset V)) (r : ℕ) (Q : Finset V) (i j : V) :=
  if i=j then 0 else r-(edgesOn F r ((Q.erase i).erase j)).card

private theorem omit_diagonal (F : Finset (Finset V)) (r : ℕ) (Q : Finset V) {i : V}
    (hi : i∈Q) (g : ℕ→ℕ) (zero : g 0=0) :
    (∑ j∈Q,g (deficiency F r Q i j)) =
    ∑ j∈Q.erase i,g (r-(edgesOn F r ((Q.erase i).erase j)).card) := by
  classical
  rw [← Finset.sum_erase_add Q (fun j => g (deficiency F r Q i j)) hi]
  simp only [deficiency,if_pos rfl,zero,Nat.add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [if_neg (Finset.mem_erase.mp hj).1.symm]

theorem row_incidence (F : Finset (Finset V)) (r : ℕ) (Q : Finset V) (card : Q.card=r+3)
    (safe : ¬F.ContainsCompleteHypergraph r (r+1)) {i : V} (hi : i∈Q) :
    2*(edgesOn F r (Q.erase i)).card+(∑ j∈Q,deficiency F r Q i j)=r*(r+2) := by
  classical
  let P := Q.erase i
  let b := fun j => (edgesOn F r (P.erase j)).card
  have size : P.card=r+2 := by dsimp [P]; rw [Finset.card_erase_of_mem hi,card]; omega
  have cap (j) (hj : j∈P) : b j≤r := by
    apply degree_cap F r (P.erase j) _ safe
    rw [Finset.card_erase_of_mem hj,size]; omega
  have idrow := omit_diagonal F r Q hi id rfl
  change (∑ j∈Q,deficiency F r Q i j)=∑ j∈P,(r-b j) at idrow
  have incid : (∑ j∈P,b j)=2*(edgesOn F r P).card := degree_sum F r P size
  rw [idrow,← incid,← Finset.sum_add_distrib]
  calc
    _ = ∑ _j∈P,r := Finset.sum_congr rfl fun j hj => by have bound := cap j hj; omega
    _ = _ := by simp [size,nsmul_eq_mul,Nat.mul_comm]

/-- Physical two-deletion incidence, with both endpoints of every interior
deficiency retained. The bound is sharp at each admissible residue-one rank. -/
theorem local_bound (F : Finset (Finset V)) (r : ℕ) (rank : r%6=1) (large : 7≤r)
    (safe : ¬F.ContainsCompleteHypergraph r (r+1)) (Q : Finset V) (card : Q.card=r+3) :
    (r+3)*r+2*r ≤ ∑ i∈Q,∑ j∈Q.erase i,
      weight r (r-(edgesOn F r ((Q.erase i).erase j)).card) := by
  classical
  let e := fun i => (edgesOn F r (Q.erase i)).card
  have sy (i) (_ : i∈Q) (j) (_ : j∈Q) : deficiency F r Q i j = deficiency F r Q j i := by
    by_cases eq : i=j
    · subst j; rfl
    · simp only [deficiency,if_neg eq,if_neg eq.symm]
      rw [Finset.erase_comm]
  have diag (i) (_ : i∈Q) : deficiency F r Q i i=0 := by simp [deficiency]
  have cap (i) (_ : i∈Q) (j) (_ : j∈Q) : deficiency F r Q i j≤r := by
    by_cases eq : i=j <;> simp [deficiency,eq]
  have total : (∑ i∈Q,e i)=3*(edgesOn F r Q).card := by
    simpa only [card,show r+3-r=3 by omega] using erase_sum F r Q
  have bound := SymmetricRowGap.symmetric_gap Q (deficiency F r Q) e (edgesOn F r Q).card r
    rank large card sy diag cap total (fun i hi => row_incidence F r Q card safe hi)
  rw [card] at bound
  apply bound.trans_eq
  apply Finset.sum_congr rfl
  intro i hi
  exact omit_diagonal F r Q hi (weight r) (by simp [weight])

theorem aggregate [Fintype V] (F : Finset (Finset V)) (r : ℕ) (rank : r%6=1) (large : 7≤r)
    (safe : ¬F.ContainsCompleteHypergraph r (r+1)) :
    (Fintype.card V).choose (r+3)*((r+3)*r+2*r) ≤
      (Fintype.card V-(r+2))*((Fintype.card V-(r+1))*
        ∑ P∈(univ : Finset V).powersetCard (r+1),weight r (r-(edgesOn F r P).card)) := by
  classical
  let g := fun P : Finset V => weight r (r-(edgesOn F r P).card)
  let f := fun P : Finset V => ∑ j∈P,g (P.erase j)
  let U := (univ : Finset V).powersetCard (r+3)
  have bound := Finset.sum_le_sum (s:=U) fun Q hQ =>
    local_bound F r rank large safe Q (Finset.mem_powersetCard.mp hQ).2
  have first := OddSimplexAverage.sum_faces (r+2) f
  have second := OddSimplexAverage.sum_faces (r+1) g
  change (∑ _Q∈U,((r+3)*r+2*r)) ≤ ∑ Q∈U,∑ i∈Q,f (Q.erase i) at bound
  dsimp only [U] at bound
  rw [first] at bound
  change _ ≤ _*(∑ P∈(univ : Finset V).powersetCard (r+2),∑ j∈P,g (P.erase j)) at bound
  rw [second] at bound
  simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard,Finset.card_univ,g] using bound

end FleetHelpers.ThirdSimplexMoment
