import FleetHelpers.SimplexResidueHost
import FleetHelpers.SimplexBoundaryMoment

namespace FleetHelpers.SimplexResidueAverage
open Finset FleetHelpers.OddSimplexFaces FleetHelpers.SimplexResidueHost

theorem aggregate {n r t c : ℕ} (F : Finset (Finset (Fin n))) (hn : r+t≤n) (ht : 0<t)
    (safe : ¬F.ContainsCompleteHypergraph r (r+1)) (hc : c≤(r*((r+t).choose (r+1)))%t) :
    n.choose (r+1)*(c*r) ≤ (r+t).choose (r+1)*
      ∑ Q∈univ.powersetCard (r+1),
        (c*(r-(edgesOn F r Q).card)+(edgesOn F r Q).card*(r-(edgesOn F r Q).card)) := by
  classical
  let w := fun Q : Finset (Fin n) =>
    c*(r-(edgesOn F r Q).card)+(edgesOn F r Q).card*(r-(edgesOn F r Q).card)
  let S := ∑ Q∈univ.powersetCard (r+1),w Q
  let B := (r+t).choose (r+1)
  let G := n.choose (r+t)
  let A := n.choose (r+1)
  let K := (n-(r+1)).choose ((r+t)-(r+1))
  have step : r+1≤r+t := by omega
  have pos : 0<K := Nat.choose_pos (by omega)
  have proj : G*B=A*K := Nat.choose_mul step
  have count (X : Finset (Fin n)) (hX : X∈univ.powersetCard (r+t)) :
      c*r≤∑ Q∈X.powersetCard (r+1),w Q :=
    local_bound F r t c X (mem_powersetCard.mp hX).2 ht safe hc
  have total := sum_le_sum count
  rw [weighted _ _ _ step w] at total
  have small : G*(c*r)≤K*S := by
    simpa only [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin,G,K,S] using total
  have large : K*(A*(c*r))≤K*(B*S) := calc
    _ = (A*K)*(c*r) := by ring
    _ = B*(G*(c*r)) := by rw [← proj]; ring
    _ ≤ B*(K*S) := Nat.mul_le_mul_left _ small
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left large pos

/-- Rewrite all linear terms against the actual edge count, keeping natural-number arithmetic. -/
theorem split {n r c : ℕ} (F : Finset (Finset (Fin n))) (hu : F.IsUniform r)
    (safe : ¬F.ContainsCompleteHypergraph r (r+1)) :
    (∑ Q∈univ.powersetCard (r+1),
      (c*(r-(edgesOn F r Q).card)+(edgesOn F r Q).card*(r-(edgesOn F r Q).card)))+
      c*(F.card*(n-r)) =
    c*(n.choose (r+1)*r)+(∑ Q∈univ.powersetCard (r+1),
      (edgesOn F r Q).card*(r-(edgesOn F r Q).card)) := by
  classical
  let I := (univ : Finset (Fin n)).powersetCard (r+1)
  let i := fun Q : Finset (Fin n) => (edgesOn F r Q).card
  have total : (∑ Q∈I,i Q)=F.card*(n-r) := by
    dsimp [i]
    simp_rw [FleetHelpers.OddSimplexAverage.inside_eq F r hu]
    simpa [I] using FleetHelpers.SubsetSampling.incidence F r (r+1) (by omega) hu
  have line : (∑ Q∈I,c*(r-i Q)) + c*(F.card*(n-r)) = c*(n.choose (r+1)*r) := by
    rw [← total,mul_sum,← sum_add_distrib]
    calc
      _ = ∑ _Q∈I,c*r := by
        apply sum_congr rfl
        intro Q hQ
        rw [← Nat.mul_add,Nat.sub_add_cancel (degree_cap F r Q (mem_powersetCard.mp hQ).2 safe)]
      _ = _ := by simp [I,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [sum_add_distrib]
  change ((∑ Q∈I,c*(r-i Q)) + (∑ Q∈I,i Q*(r-i Q)))+_ = _ + _
  omega

end FleetHelpers.SimplexResidueAverage
