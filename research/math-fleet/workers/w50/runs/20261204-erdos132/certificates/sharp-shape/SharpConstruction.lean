import ShapeConstruction
import SharpSpokeCounts
import SharpBudget

namespace Erdos132.SharpConstruction

open ShapeField
open ShapeConstruction (coordinates squaredPalette coordinates_mono palette_mono palette_in_field palette_increase)
open ShapeBisectors (Unique)
open scoped Classical

/-- B contains precisely the two fixed anchors and the sites for which
at least one coordinate had to be adjoined. Every site of A is known. -/
def Certified (A : Finset Site) : Prop := ∃ (B : Finset Site) (T : Finset ℝ) (a b : ℕ),
  B⊆A ∧ T⊆coordinates A ∧ T.card≤2*a+b ∧
  (∀p∈A,rationalOver (constructed T) p) ∧ Unique B ∧
  SharpBudget.Budget B.card a b (squaredPalette B).card

private theorem insert_new {A : Finset Site} {x : Site}
    (fresh : x∉A) (prior : Certified A) : Certified (insert x A) := by
  classical
  obtain ⟨B,T,a,b,sub,Tin,count,sites,unique,budget⟩ := prior
  let K := constructed T
  let D := squaredPalette B
  let N := B.image (lengthSq x) \ D
  have known : ∀p∈B,rationalOver K p := fun p hp => sites p (sub hp)
  have labels : ∀d∈D,d∈K := fun _ hd => palette_in_field known hd
  have newB : x∉B := fun hb => fresh (sub hb)
  have enlarge : A⊆insert x A := Finset.subset_insert _ _
  have keep : T⊆coordinates (insert x A) := fun ⦃r⦄ hr => coordinates_mono enlarge (Tin hr)
  have allSites {U : Finset ℝ} (tu : T⊆U) (xp : rationalOver (constructed U) x) :
      ∀p∈insert x A,rationalOver (constructed U) p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with eq | old
    · rwa [eq]
    · exact ⟨constructed_mono tu (sites p old).1,constructed_mono tu (sites p old).2⟩
  by_cases infield : rationalOver K x
  · exact ⟨B,T,a,b,fun ⦃p⦄ hp => enlarge (sub hp),keep,count,
      allSites (fun ⦃r⦄ h => h) infield,unique,budget⟩
  have newUnique := ShapeBisectors.preserve (closed_constructed T) known infield unique
  have newSub : insert x B⊆insert x A := by
    intro p hp
    rcases Finset.mem_insert.mp hp with eq | old
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · exact enlarge (sub old)
  have mx : x.1∈coordinates (insert x A) :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
  have my : x.2∈coordinates (insert x A) :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
  have inc : D.card+N.card≤(squaredPalette (insert x B)).card := palette_increase B x newB
  have almost : B.card≤N.card+1 := ShapeBisectors.almost_all_new (closed_constructed T)
    B D x known labels infield unique
  have step1 : SharpBudget.Budget (insert x B).card a (b+1) (squaredPalette (insert x B)).card := by
    rw [Finset.card_insert_of_notMem newB]
    exact SharpBudget.one budget (by change D.card+B.card≤_;omega)
  by_cases first : x.1∈K
  · let U := insert x.2 T
    have tu : T⊆U := Finset.subset_insert _ _
    have uc : U.card≤T.card+1 := Finset.card_insert_le _ _
    exact ⟨insert x B,U,a,b+1,newSub,Finset.insert_subset my keep,by omega,
      allSites tu ⟨constructed_mono tu first,seed (Finset.mem_insert_self _ _)⟩,newUnique,step1⟩
  let S := insert x.1 T
  have ts : T⊆S := Finset.subset_insert _ _
  have ss : S⊆coordinates (insert x A) := Finset.insert_subset mx keep
  have sc : S.card≤T.card+1 := Finset.card_insert_le _ _
  have xa : x.1∈constructed S := seed (Finset.mem_insert_self _ _)
  by_cases second : x.2∈constructed S
  · exact ⟨insert x B,S,a,b+1,newSub,ss,by omega,allSites ts ⟨xa,second⟩,newUnique,step1⟩
  let U := insert x.2 S
  have su : S⊆U := Finset.subset_insert _ _
  have uc : U.card≤S.card+1 := Finset.card_insert_le _ _
  have tu : T⊆U := fun ⦃r⦄ h => su (ts h)
  have allNew : N.card=B.card := all_new_spokes (closed_constructed S) (constructed_mono ts)
    B D x known labels first xa second
  refine ⟨insert x B,U,a+1,b,newSub,Finset.insert_subset my ss,by omega,allSites tu
    ⟨constructed_mono su xa,seed (Finset.mem_insert_self _ _)⟩,newUnique,?_⟩
  rw [Finset.card_insert_of_notMem newB]
  apply SharpBudget.two budget
  change D.card+B.card≤_
  rwa [allNew] at inc

private noncomputable def anchors : Finset Site := {(0,0),(1,0)}

private theorem base : Certified anchors := by
  classical
  have two : anchors.card=2 := by norm_num [anchors]
  have used : lengthSq (0,0) (1,0)∈squaredPalette anchors := Finset.mem_image.mpr
    ⟨((0,0),(1,0)),Finset.mem_offDiag.mpr ⟨by simp [anchors],by simp [anchors],by norm_num⟩,rfl⟩
  refine ⟨anchors,∅,0,0,fun ⦃p⦄ hp => hp,Finset.empty_subset _,by simp,?_,
    ShapeBisectors.pair_unique _ _,?_⟩
  · intro p hp
    simp only [anchors,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨(constructed ∅).zero_mem,(constructed ∅).zero_mem⟩
    · exact ⟨(constructed ∅).one_mem,(constructed ∅).zero_mem⟩
  · rw [two]
    exact SharpBudget.base (Finset.card_pos.mpr ⟨_,used⟩)

private theorem anchored (A : Finset Site) : Certified (anchors∪A) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using base
  | @insert x A hx ih =>
    have shuffle : anchors∪insert x A=insert x (anchors∪A) := by ext p;simp [or_assoc,or_left_comm,or_comm]
    rw [shuffle]
    by_cases mem : x∈anchors∪A
    · simpa only [Finset.insert_eq_of_mem mem] using ih
    · exact insert_new mem ih

theorem sparse_own_coordinates (A : Finset Site) (zero : (0,0)∈A) (one : (1,0)∈A) :
    ∃ T⊆coordinates A, SharpBudget.minimum2 T.card≤2*(squaredPalette A).card ∧
      ∀p∈A,rationalOver (constructed T) p := by
  have sub : anchors⊆A := by
    intro p hp
    simp only [anchors,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact zero
    · exact one
  have result := anchored A
  rw [Finset.union_eq_right.mpr sub] at result
  obtain ⟨B,T,a,b,BA,Tin,count,sites,_unique,budget⟩ := result
  refine ⟨T,Tin,?_,sites⟩
  calc
    _ ≤ SharpBudget.minimum2 (2*a+b) := SharpBudget.mono count
    _ ≤ 2*(squaredPalette B).card := SharpBudget.exact_bound budget
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card (palette_mono BA))

#print axioms sparse_own_coordinates

end Erdos132.SharpConstruction
