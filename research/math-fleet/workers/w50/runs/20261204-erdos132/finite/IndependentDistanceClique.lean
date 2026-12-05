import PlanarGram
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos132.IndependentDistanceClique

open Finset MvPolynomial
open Erdos132.PlanarGram (Plane sqDist)
open scoped Classical

/-- Determinant of the doubled Gram matrix in the six edge variables. -/
def gram {K : Type*} [CommRing K] (a b c d e f : K) : K :=
  (2*a)*(2*b)*(2*c)+2*(a+b-d)*(a+c-e)*(b+c-f)
    -(2*a)*(b+c-f)^2-(2*b)*(a+c-e)^2-(2*c)*(a+b-d)^2

/-- Any identifications among the six distance labels leave a nonzero
polynomial. Setting all labels to one gives the regular tetrahedron's
Gram determinant 4, whereas a planar quadruple gives zero. -/
theorem no_four {ι : Type*} (v : ι → ℝ) (ind : AlgebraicIndependent ℚ v)
    (a b c d : Plane) (ab : sqDist a b ∈ Set.range v) (ac : sqDist a c ∈ Set.range v)
    (ad : sqDist a d ∈ Set.range v) (bc : sqDist b c ∈ Set.range v)
    (bd : sqDist b d ∈ Set.range v) (cd : sqDist c d ∈ Set.range v) : False := by
  classical
  obtain ⟨i,hi⟩ := ab
  obtain ⟨j,hj⟩ := ac
  obtain ⟨k,hk⟩ := ad
  obtain ⟨l,hl⟩ := bc
  obtain ⟨m,hm⟩ := bd
  obtain ⟨n,hn⟩ := cd
  let P : MvPolynomial ι ℚ := gram (X i) (X j) (X k) (X l) (X m) (X n)
  have geo : MvPolynomial.aeval v P = 0 := calc
    _ = gram (v i) (v j) (v k) (v l) (v m) (v n) := by simp [P,gram]
    _ = PlanarGram.gramPolynomial (sqDist a b) (sqDist a c) (sqDist a d)
          (sqDist b c) (sqDist b d) (sqDist c d) := by rw [hi,hj,hk,hl,hm,hn]; rfl
    _ = 0 := PlanarGram.gram_eq_zero a b c d
  have vanishes := ind.eq_zero_of_aeval_eq_zero P geo
  have equilateral : MvPolynomial.eval (fun _ : ι => (1 : ℚ)) P = 4 := by norm_num [P,gram]
  rw [vanishes,map_zero] at equilateral
  norm_num at equilateral

/-- On any finite configuration, edges whose squared lengths belong to an
algebraically independent palette form a graph with clique number at most 3. -/
theorem clique_card_le_three {ι : Type*} (v : ι → ℝ) (ind : AlgebraicIndependent ℚ v)
    (A : Finset Plane) (covers : ∀ a∈A, ∀ b∈A, a≠b → sqDist a b ∈ Set.range v) :
    A.card ≤ 3 := by
  classical
  by_contra! many
  obtain ⟨S,sub,four⟩ := exists_subset_card_eq (show 4≤A.card by omega)
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,shape⟩ := card_eq_four.mp four
  have ha : a∈A := sub (by simp [shape])
  have hb : b∈A := sub (by simp [shape])
  have hc : c∈A := sub (by simp [shape])
  have hd : d∈A := sub (by simp [shape])
  exact no_four v ind a b c d (covers a ha b hb ab) (covers a ha c hc ac)
    (covers a ha d hd ad) (covers b hb c hc bc) (covers b hb d hd bd) (covers c hc d hd cd)

end Erdos132.IndependentDistanceClique
#print axioms Erdos132.IndependentDistanceClique.no_four
#print axioms Erdos132.IndependentDistanceClique.clique_card_le_three
