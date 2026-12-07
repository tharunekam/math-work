import FleetHelpers.ThirdSimplexMoment
import FleetHelpers.OddSimplexDensity

namespace FleetHelpers.ThirdSimplexMoment

open Finset FleetHelpers.OddSimplexFaces FleetHelpers.OddRowGap

def W {n : ℕ} (F : Finset (Finset (Fin n))) (r : ℕ) :=
  ∑ P∈(univ : Finset (Fin n)).powersetCard (r+1),weight r (r-(edgesOn F r P).card)

theorem normalized_weight {n : ℕ} (F : Finset (Finset (Fin n))) (r : ℕ) (rank : r%6=1)
    (large : 7≤r) (order : r+3≤n) (safe : ¬F.ContainsCompleteHypergraph r (r+1)) :
    n.choose (r+1)*(r*(r+5)) ≤ ((r+2)*(r+3))*W F r := by
  let K := n-(r+1)
  let J := n-(r+2)
  have kth : n.choose (r+2)*(r+2)=n.choose (r+1)*K := OddSimplexDensity.choose_step n (r+1)
  have jth : n.choose (r+3)*(r+3)=n.choose (r+2)*J := OddSimplexDensity.choose_step n (r+2)
  have fact : (n.choose (r+3))*((r+2)*(r+3))=n.choose (r+1)*(K*J) := calc
    _ = (n.choose (r+3)*(r+3))*(r+2) := by ring
    _ = (n.choose (r+2)*(r+2))*J := by rw [jth]; ring
    _ = _ := by rw [kth]; ring
  have h := aggregate F r rank large safe
  simp only [Fintype.card_fin] at h
  change n.choose (r+3)*((r+3)*r+2*r) ≤ J*(K*W F r) at h
  have positive : 0<K*J := Nat.mul_pos (by dsimp [K]; omega) (by dsimp [J]; omega)
  apply Nat.le_of_mul_le_mul_right _ positive
  calc
    (n.choose (r+1)*(r*(r+5)))*(K*J) = (n.choose (r+1)*(K*J))*(r*(r+5)) := by ring
    _ = (n.choose (r+3)*((r+3)*r+2*r))*((r+2)*(r+3)) := by rw [← fact]; ring
    _ ≤ (J*(K*W F r))*((r+2)*(r+3)) := Nat.mul_le_mul_right _ h
    _ = _ := by ring

theorem accounts {n : ℕ} (F : Finset (Finset (Fin n))) (r : ℕ) (uniform : F.IsUniform r)
    (safe : ¬F.ContainsCompleteHypergraph r (r+1)) :
    W F r + F.card*(n-r) =
    (∑ P∈(univ : Finset (Fin n)).powersetCard (r+1),
      (edgesOn F r P).card*(r-(edgesOn F r P).card)) + n.choose (r+1)*r := by
  classical
  let U := (univ : Finset (Fin n)).powersetCard (r+1)
  let b := fun P : Finset (Fin n) => (edgesOn F r P).card
  have count : (∑ P∈U,b P)=F.card*(n-r) := by
    dsimp [b]
    simp_rw [OddSimplexAverage.inside_eq F r uniform]
    simpa [U] using SubsetSampling.incidence F r (r+1) (by omega) uniform
  have allr : (∑ _P∈U,r)=n.choose (r+1)*r := by simp [U,nsmul_eq_mul]
  change (∑ P∈U,weight r (r-b P))+F.card*(n-r)=(∑ P∈U,b P*(r-b P))+n.choose (r+1)*r
  rw [← count,← allr,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro P hP
  have cap : b P≤r := degree_cap F r P (Finset.mem_powersetCard.mp hP).2 safe
  have diff : r+1-(r-b P)=b P+1 := by omega
  have sum := Nat.sub_add_cancel cap
  unfold weight
  rw [diff]
  nlinarith

/-- A finite moment inequality on the actual physical extremal family.
The rank is a+1 and the simplex has a+2 vertices. -/
theorem combined {n : ℕ} (F : Finset (Finset (Fin n))) (a : ℕ)
    (rank : (a+1)%6=1) (large : 7≤a+1) (order : a+4≤n) (uniform : F.IsUniform (a+1))
    (safe : ¬F.ContainsCompleteHypergraph (a+1) (a+2)) :
    let r := a+1
    let Z := (r+2)*(r+3)
    n.choose a*(n.choose (r+1)*(r*(r+5))+2*(Z*(F.card*(n-r)))) ≤
      Z*((r*F.card)*(n.choose a*(n-a)-r*F.card) + n.choose a*(n.choose (r+1)*r)) := by
  let r := a+1
  let Z := (r+2)*(r+3)
  let loss := ∑ P∈(univ : Finset (Fin n)).powersetCard (r+1),
    (edgesOn F r P).card*(r-(edgesOn F r P).card)
  have o := SimplexBoundaryMoment.opposite_bound F a uniform
  rw [SimplexBoundaryMoment.split_loss F (a+1) uniform safe] at o
  change n.choose a*(F.card*(n-r)+loss) ≤ (r*F.card)*(n.choose a*(n-a)-r*F.card) at o
  have w := normalized_weight F r rank large order safe
  change n.choose (r+1)*(r*(r+5)) ≤ Z*W F r at w
  have balance : W F r+F.card*(n-r)=loss+n.choose (r+1)*r := accounts F r uniform safe
  have wo := Nat.mul_le_mul_left (n.choose a) w
  have oo := Nat.mul_le_mul_left Z o
  have bo := congrArg (fun v : ℕ => n.choose a*Z*v) balance
  change n.choose a*(n.choose (r+1)*(r*(r+5))+2*(Z*(F.card*(n-r)))) ≤
    Z*((r*F.card)*(n.choose a*(n-a)-r*F.card)+n.choose a*(n.choose (r+1)*r))
  nlinarith only [wo,oo,bo]

end FleetHelpers.ThirdSimplexMoment
