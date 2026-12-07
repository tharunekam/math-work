import CappedMatchings
import ShallowLinearObstruction

namespace PinnedPencils.Linear
open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)

/-- The two popular upper-ranked rows require a linear-size vertex cover. -/
theorem frequent_pair_vertex_cover (A W : Finset Plane) (wa : W⊆A) (K : ℕ) (pos : 0<K)
    {d e : ℝ} (ne : d≠e) (dtop : d∈top K (lengths A)) (etop : e∈top K (lengths A))
    (dp : A.card<pairMultiplicity A d) (ep : A.card<pairMultiplicity A e)
    (cover : ∀p∈A.offDiag,(dist p.1 p.2=d ∨ dist p.1 p.2=e)→p.1∈W ∨ p.2∈W) :
    A.card+2≤(256*K^2+32*K)*W.card := by
  classical
  have h := Erdos132.RobustPencilIncidence.two_frequent_of_centre_excess A ∅ W ne dp ep
    ((256*K^2+32*K)*W.card) 0 (two_upper_centre_cost A W wa K pos ne dtop etop)
    (by simp [Erdos132.RobustPencilIncidence.edges])
    (by simp [Erdos132.RobustPencilIncidence.edges]) (by
      intro x hx y hy xy nx ny hit
      exact False.elim ((cover (x,y) (mem_offDiag.mpr ⟨hx,hy,xy⟩) hit).elim nx ny))
  simpa only [Nat.mul_zero,Nat.add_zero] using h

/-- A single matching saturates the prescribed number of disjoint edges for
all but at most one of the selected globally frequent upper-ranked lengths. -/
theorem frequent_palette_matching (A : Finset Plane) (K : ℕ) (pos : 0<K)
    (P : Finset ℝ) (rank : P⊆top K (lengths A)) (popular : ∀d∈P,A.card<pairMultiplicity A d)
    (m : ℕ) (room : (256*K^2+32*K)*(2*(m*P.card))<A.card+2) :
    ∃S⊆A.offDiag, Erdos132.CappedMatchings.separated S ∧
      (∀p∈S,dist p.1 p.2∈P) ∧
      (∀d∈P,(S.filter (fun p=>dist p.1 p.2=d)).card≤m) ∧
      (P.filter (fun d=>(S.filter (fun p=>dist p.1 p.2=d)).card<m)).card≤1 := by
  refine Erdos132.CappedMatchings.capped_matching A P (fun p=>dist p.1 p.2) m (A.card+2)
    (256*K^2+32*K) ?_ room
  intro W wa d hd e he diff cut
  exact frequent_pair_vertex_cover A W wa K pos diff (rank hd) (rank he)
    (popular d hd) (popular e he) cut

end PinnedPencils.Linear
#print axioms PinnedPencils.Linear.frequent_pair_vertex_cover
#print axioms PinnedPencils.Linear.frequent_palette_matching
