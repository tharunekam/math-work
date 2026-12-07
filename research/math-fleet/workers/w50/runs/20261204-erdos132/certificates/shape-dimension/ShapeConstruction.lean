import ShapeTwoParameters
import ShapeDimensionBudget

namespace Erdos132.ShapeConstruction

open Finset
open ShapeField
open ShapeDimension (Budget)
open scoped Classical

noncomputable def coordinates (A : Finset Site) : Finset ℝ :=
  A.image Prod.fst ∪ A.image Prod.snd

noncomputable def squaredPalette (A : Finset Site) : Finset ℝ :=
  A.offDiag.image (fun z => lengthSq z.1 z.2)

theorem coordinates_mono {A B : Finset Site} (sub : A⊆B) : coordinates A⊆coordinates B := by
  intro r hr
  rcases Finset.mem_union.mp hr with left | right
  · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp left
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (sub hp))
  · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp right
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (sub hp))

theorem palette_mono {A B : Finset Site} (sub : A⊆B) : squaredPalette A⊆squaredPalette B := by
  intro r hr
  obtain ⟨⟨p,q⟩,h,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨hp,hq,ne⟩ := Finset.mem_offDiag.mp h
  exact Finset.mem_image.mpr ⟨(p,q),Finset.mem_offDiag.mpr ⟨sub hp,sub hq,ne⟩,rfl⟩

theorem palette_in_field {K : Subfield ℝ} {A : Finset Site}
    (sites : ∀p∈A,rationalOver K p) {r : ℝ} (hr : r∈squaredPalette A) : r∈K := by
  obtain ⟨⟨p,q⟩,on,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨pA,qA,_⟩ := Finset.mem_offDiag.mp on
  exact K.add_mem (K.pow_mem (K.sub_mem (sites _ pA).1 (sites _ qA).1) 2)
    (K.pow_mem (K.sub_mem (sites _ pA).2 (sites _ qA).2) 2)

theorem palette_increase (A : Finset Site) (x : Site) (fresh : x∉A) :
    (squaredPalette A).card + (A.image (lengthSq x) \ squaredPalette A).card ≤
      (squaredPalette (insert x A)).card := by
  classical
  let D := squaredPalette A
  let N := A.image (lengthSq x) \ D
  have dis : Disjoint D N := by
    apply Finset.disjoint_left.mpr
    intro d old h
    exact (Finset.mem_sdiff.mp h).2 old
  have contain : D ∪ N ⊆ squaredPalette (insert x A) := by
    intro d hd
    rcases Finset.mem_union.mp hd with old | new
    · exact palette_mono (Finset.subset_insert _ _) old
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp new).1
    have neq : x≠p := by rintro rfl; exact fresh hp
    exact Finset.mem_image.mpr ⟨(x,p),Finset.mem_offDiag.mpr
      ⟨Finset.mem_insert_self _ _,Finset.mem_insert_of_mem hp,neq⟩,rfl⟩
  have le := Finset.card_le_card contain
  rwa [Finset.card_union_of_disjoint dis] at le

def Certified (A : Finset Site) : Prop := ∃ T : Finset ℝ, ∃ e : ℕ,
  T⊆coordinates A ∧ T.card≤e ∧ (∀p∈A,rationalOver (constructed T) p) ∧
  Budget A.card e (squaredPalette A).card

private theorem insert_new {A : Finset Site} {x : Site}
    (fresh : x∉A) (prior : Certified A) : Certified (insert x A) := by
  classical
  obtain ⟨T,e,sub,count,sites,old⟩ := prior
  let K := constructed T
  let D := squaredPalette A
  let N := A.image (lengthSq x) \ D
  have nk : ∀d∈D,d∈K := fun d hd => palette_in_field sites hd
  have mx : x.1∈coordinates (insert x A) :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
  have my : x.2∈coordinates (insert x A) :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
  have Tsub : T⊆coordinates (insert x A) := fun ⦃r⦄ hr => coordinates_mono (Finset.subset_insert _ _) (sub hr)
  have inc : D.card+N.card≤(squaredPalette (insert x A)).card := palette_increase A x fresh
  have card := Finset.card_insert_of_notMem fresh
  have build (U : Finset ℝ) (w : ℕ) (tu : T⊆U) (su : U⊆coordinates (insert x A))
      (uc : U.card≤w) (known : rationalOver (constructed U) x)
      (budget : Budget (A.card+1) w (D.card+N.card)) : Certified (insert x A) := by
    refine ⟨U,w,su,uc,?_,?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | previous
      · exact known
      · exact ⟨constructed_mono tu (sites _ previous).1,constructed_mono tu (sites _ previous).2⟩
    · rw [card]
      exact ⟨budget.anchors,budget.capacity,by have sq := budget.spectrum;omega⟩
  by_cases present : rationalOver K x
  · have same : Budget (A.card+1) e (D.card+N.card) := by
      obtain ⟨a,b,c⟩ := old
      exact ⟨by omega,by omega,by change (e+3)^2≤8*(D.card+N.card)+1; change (e+3)^2≤8*D.card+1 at c;omega⟩
    exact build T e (fun ⦃r⦄ h => h) Tsub count present same
  have half : A.card≤2*N.card := half_new_spokes K (closed_constructed T) A D x sites nk present old.anchors
  have halfBudget := ShapeDimension.one_parameter old half
  by_cases first : x.1∈K
  · let U := insert x.2 T
    have tu : T⊆U := Finset.subset_insert _ _
    have su : U⊆coordinates (insert x A) := Finset.insert_subset my Tsub
    have nc := Finset.card_insert_le x.2 T
    exact build U (e+1) tu su (by dsimp [U];omega)
      ⟨constructed_mono tu first,seed (Finset.mem_insert_self _ _)⟩ halfBudget
  let S := insert x.1 T
  have ts : T⊆S := Finset.subset_insert _ _
  have sc : S⊆coordinates (insert x A) := Finset.insert_subset mx Tsub
  have xa : x.1∈constructed S := seed (Finset.mem_insert_self _ _)
  have sizeS : S.card≤T.card+1 := Finset.card_insert_le _ _
  by_cases second : x.2∈constructed S
  · exact build S (e+1) ts sc (by omega) ⟨xa,second⟩ halfBudget
  have allNew : N.card=A.card :=
    all_new_spokes (closed_constructed S) (constructed_mono ts) A D x sites nk first xa second
  let U := insert x.2 S
  have su : S⊆U := Finset.subset_insert _ _
  have sizeU : U.card≤S.card+1 := Finset.card_insert_le _ _
  apply build U (e+2) (fun ⦃r⦄ h => su (ts h)) (Finset.insert_subset my sc) (by omega)
    ⟨constructed_mono su xa,seed (Finset.mem_insert_self _ _)⟩
  rw [allNew]
  exact ShapeDimension.two_parameters old

private noncomputable def anchors : Finset Site := {(0,0),(1,0)}

private theorem base : Certified anchors := by
  classical
  have two : anchors.card=2 := by norm_num [anchors]
  have used : lengthSq (0,0) (1,0) ∈ squaredPalette anchors := Finset.mem_image.mpr
    ⟨((0,0),(1,0)),Finset.mem_offDiag.mpr ⟨by simp [anchors],by simp [anchors],by norm_num⟩,rfl⟩
  have positive := Finset.card_pos.mpr ⟨_,used⟩
  refine ⟨∅,0,Finset.empty_subset _,by simp,?_,?_⟩
  · intro p hp
    simp only [anchors,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨(constructed ∅).zero_mem,(constructed ∅).zero_mem⟩
    · exact ⟨(constructed ∅).one_mem,(constructed ∅).zero_mem⟩
  · rw [two]
    exact ⟨by decide,by decide,by change 9≤8*(squaredPalette anchors).card+1;omega⟩

theorem with_anchors (A : Finset Site) : Certified (anchors∪A) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using base
  | @insert x A hx ih =>
    have shuffle : anchors∪insert x A=insert x (anchors∪A) := by ext p; simp [or_assoc,or_comm,or_left_comm]
    rw [shuffle]
    by_cases mem : x∈anchors∪A
    · simpa only [Finset.insert_eq_of_mem mem] using ih
    · exact insert_new mem ih

/-- The parameter set consists of coordinates actually present in the normalized
input. Its generated field uses field operations and extraction of real square roots. -/
theorem sparse_own_coordinates (A : Finset Site) (zero : (0,0)∈A) (one : (1,0)∈A) :
    ∃ T⊆coordinates A, (T.card+3)^2≤8*(squaredPalette A).card+1 ∧
      ∀p∈A,rationalOver (constructed T) p := by
  classical
  have sub : anchors⊆A := by
    intro p hp
    simp only [anchors,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact zero
    · exact one
  have result := with_anchors A
  rw [Finset.union_eq_right.mpr sub] at result
  obtain ⟨T,e,s,t,sites,budget⟩ := result
  refine ⟨T,s,?_,sites⟩
  calc
    (T.card+3)^2 ≤ (e+3)^2 := by gcongr
    _ ≤ _ := budget.spectrum

#print axioms sparse_own_coordinates

end Erdos132.ShapeConstruction
