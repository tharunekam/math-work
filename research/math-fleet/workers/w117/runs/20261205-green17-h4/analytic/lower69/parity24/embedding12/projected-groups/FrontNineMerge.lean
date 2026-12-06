import FrontNineTwentyFive
import MergeCatalogueRegions

/-! Every source CNF is indexed by the actual first two reds; the first original progression only requires initial index below nine. -/
namespace Green17Projected.Registry
open Green17Embed12 Green17Embed12.Catalogue Green17FirstZero.Region

private theorem counts_agree (g : Nat → Bool) (n : Nat) :
    Green17FirstZero.population g n=Green17Embed12.Catalogue.population g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Green17FirstZero.population,Green17Embed12.Catalogue.population,ih]

theorem front_nine_from_leading_pairs
    (pairs : ∀i j : Nat,i<9 → i<j → j≤i+17 → CoversRegion profiles [i,j]) :
    FrontNineComplete := by
  classical
  intro g loc size tail front
  let picked:=Nat.find front
  obtain ⟨within,red⟩:=Nat.find_spec front
  have region : CoversRegion profiles [picked] := by
    apply merge_next profiles [picked] picked (by simp) (by omega)
    · intro i hi
      have same : i=picked:=by simpa using hi
      omega
    · intro j lo hi
      exact pairs picked j within lo hi
  apply region g loc (by simpa only [counts_agree] using size) tail
  intro i limit
  have bound : i≤picked := by simpa using limit
  by_cases chosen : i=picked
  · subst i
    simpa using red
  have zero : g i=false := by
    cases e:g i with
    | false => rfl
    | true =>
      have minimal:=Nat.find_min' front (m:=i) ⟨by omega,e⟩
      change picked≤i at minimal
      omega
  simp [chosen,zero]

#print axioms front_nine_from_leading_pairs
end Green17Projected.Registry
