import SignedCanonical
import SignedOddSquared

open Finset
open scoped Classical BigOperators
namespace Erdos132.SignedOldChild
open SignedCanonical SignedKrullLevel SignedValuationLevel
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- Every actual residue child has at most four sites when the physical
squared distances below its value lie in one common odd-integral scale. -/
theorem cap {G : Type*} [LinearOrderedCommGroupWithZero G] (v : Valuation ℂ G)
    (S : Finset ℂ) (e : ℂ) (ne : e≠0) (s : ℝ) (nz : s≠0)
    (odd : ∀x∈S,∀y∈S,x≠y→v (y-x)<v e→∃t:ℤ,(dist x y)^2=s*(2*(t:ℝ)+1))
    (p : Set ℂ) (t : Residue v) : (child S (parent v e) (digit v e ne) p t).card≤4 := by
  classical
  apply SignedOddSquared.card_le_four _ chart s nz
  intro x hx y hy xy
  obtain ⟨mx,px,dx⟩ := mem_filter.mp hx
  obtain ⟨my,py,dy⟩ := mem_filter.mp hy
  have deep := (same_child v e ne x y).mp ⟨py.trans px.symm,dy.trans dx.symm⟩
  simpa only [PlanarGram.sqDist,chart.dist_map] using odd x mx y my xy deep

theorem two_cap {G : Type*} [LinearOrderedCommGroupWithZero G] (v : Valuation ℂ G)
    (S : Finset ℂ) (e : ℂ) (ne : e≠0) (s : ℝ) (nz : s≠0)
    (old : ∀x∈S,∀y∈S,x≠y→v (y-x)<v e→(dist x y)^2=s ∨ (dist x y)^2=3*s)
    (p : Set ℂ) (t : Residue v) : (child S (parent v e) (digit v e ne) p t).card≤4 := by
  apply cap v S e ne s nz
  intro x mx y my xy h
  rcases old x mx y my xy h with one|three
  · exact ⟨0,by simpa using one⟩
  · refine ⟨1,?_⟩
    rw [three]
    norm_num <;> ring

/-- Once the two lower measured squares are s and 3s, the strict physical
surplus has a parent of size at most twelve and at most three colors.
There is no separate capacity or cardinality assumption on any child. -/
theorem rich_physical {G : Type*} [LinearOrderedCommGroupWithZero G]
    (v : Valuation ℂ G) (A : Finset Plane) {a b u t : Plane}
    (ma : a∈A) (mb : b∈A) (duo : b≠a) (mu : u∈A) (mt : t∈A) (apart : t≠u)
    (diam : pairMultiplicity A (dist a b)≤A.card) (one : (rareDistances A).card≤1)
    (different : v (chart.symm t-chart.symm u)≠v (chart.symm b-chart.symm a))
    (char : (3:Residue v)=0) (s : ℝ) (nz : s≠0)
    (old : ∀x∈sites A,∀y∈sites A,x≠y→v (y-x)<v (chart.symm t-chart.symm u)→
      (dist x y)^2=s ∨ (dist x y)^2=3*s)
    (signed : ∀x∈sites A,∀y∈sites A,y≠x→∀z∈sites A,∀w∈sites A,w≠z→
      dist z w=dist x y→SignedRatio v (w-z) (y-x)) :
    ∃C : Finset ℝ,∃T : Finset Plane,T⊆A ∧ 0<C.card ∧ C.card≤3 ∧
      3*C.card<T.card ∧ T.card≤12 ∧ C.card*T.card<∑d∈C,pairMultiplicity T d :=
  SignedCanonical.rich_physical v A ma mb duo mu mt apart diam one different char
    (two_cap v (sites A) (chart.symm t-chart.symm u)
      (sub_ne_zero.mpr (chart.symm.injective.ne apart)) s nz old) signed

end Erdos132.SignedOldChild
#print axioms Erdos132.SignedOldChild.cap
#print axioms Erdos132.SignedOldChild.two_cap
#print axioms Erdos132.SignedOldChild.rich_physical
