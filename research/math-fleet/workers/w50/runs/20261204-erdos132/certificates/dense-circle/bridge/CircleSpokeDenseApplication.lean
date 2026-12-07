import CircleSpokeDenseCriterion
import CircleSpokeCertifiedOrders

namespace Erdos132.CircleSpokeDenseApplication

export Erdos132.CircleSpokeDenseCriterion (real_fiber)
open scoped Classical

theorem impossible {n t : ℕ} (nlarge : 11≤n) (lo : 4≤t) (hi : t≤51)
    (tn : t≤n) {z : ℂ} (hz : IsPrimitiveRoot z t) (A : Finset (Fin t))
    (observer : A.card<n) (majority : 2*n<3*A.card)
    (x : ℂ) (nc : x≠0) (oc : ‖x‖≠1) (L : Finset ℝ) (few : L.card≤n/2)
    (chords : ∀ i∈A, ∀ j∈A, i≠j → dist (z^i.val) (z^j.val) ∈ L)
    (spokes : ∀ i∈A, dist x (z^i.val) ∈ L) : False :=
  Erdos132.CircleSpokeDenseCriterion.impossible_from_rows
    Erdos132.CircleSpokeOrders.certified_and_primitive nlarge lo hi tn hz A observer majority x nc oc L few chords spokes

#print axioms Erdos132.CircleSpokeDenseApplication.impossible

end Erdos132.CircleSpokeDenseApplication
