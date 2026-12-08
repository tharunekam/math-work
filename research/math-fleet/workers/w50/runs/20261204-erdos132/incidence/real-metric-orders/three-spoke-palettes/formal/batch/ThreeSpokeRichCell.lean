import ThreeSpokeTwoRare
import ThreeSpokeDensity

namespace Erdos132.ThreeSpokeBatch
open Erdos132.PlanarGram OMA.S_erdos_132

theorem two_rare_of_rich_four {ι : Type*} (A S : Finset Plane) (sub : S⊆A)
    (region : Plane→ι) (g : Plane→Fin 4) (c : ℝ) (pc : 0<c)
    (bound : ∀x∈A,∀y∈A,c^2*sqDist x y≤3) {a b : Plane}
    (ha : a∈A) (hb : b∈A) (ab : a≠b) (diam : c^2*sqDist a b=3) (outa : a∉S) (outb : b∉S)
    (small : ∀k,(S.filter (fun x=>g x=k)).card≤3)
    (P : Finset ℝ) (separates : ∀x∈S,∀y∈S,x≠y→dist x y∈P→g x≠g y)
    (rich : 3*S.card<∑z∈P,pairMultiplicity S z)
    {l m u : ℝ} (lm : l<m) (mu : m<u)
    (inside : ∀x∈S,∀y∈S,x≠y→g x=g y→c^2*sqDist x y=1 ∨ c^2*sqDist x y=3)
    (outside : ∀x∈S,∀y∈S,g x≠g y→c^2*sqDist x y∈([l,m,u]:List ℝ))
    (same : ∀x∈A,∀y∈A,c^2*sqDist x y∈([l,m,u]:List ℝ)→region x=region y)
    (within : ∀x∈A,∀y∈A,x≠y→region x=region y→c^2*sqDist x y∈([1,3,l,m,u]:List ℝ))
    (attained : ∀z∈([l,m,u]:List ℝ),∃x∈A,∃y∈A,x≠y ∧ c^2*sqDist x y=z) :
    2≤(rareDistances A).card := by
  obtain ⟨many,occ⟩ := ThreeSpokeDensity.rich_multiplicities S g P small separates rich
  exact two_rare_of_four_cell A S sub region g c pc bound ha hb ab diam outa outb many small occ
    lm mu inside outside same within attained

#print axioms two_rare_of_rich_four
end Erdos132.ThreeSpokeBatch
