import DiameterIndependentHalf
import TwelveDoubleRegular
import EvenDeletionTransfer

namespace Erdos132.TwelveCappedDeletion
open Finset
open Erdos132.PlanarGram (Plane)
open Erdos132.NineTenReduction
open Erdos132.EvenDeletionTransfer (DiameterEnd survives_heavy)
open Erdos132.DiameterIndependentHalf (Upper nbr odd_tight)
open Erdos132.FieldTables (avoids)
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

private theorem avoids_subset {B C : Finset Plane} {d : ℝ} (sub : B⊆C) (free : avoids C d) :
    avoids B d := fun x hx y hy ne => free x (sub hx) y (sub hy) ne

/-- If two distinct sites extend a common (2m−2)-set and the same d is an
upper bound on each extension, at least one extension admits m sites avoiding d. -/
theorem alternative {S : Finset Plane} {m : Nat} {o u : Plane} {d : ℝ}
    (large : 3≤m) (size : S.card=2*m-2) (ou : o≠u) (oS : o∉S) (uS : u∉S)
    (positive : 0<d) (upperO : Upper (insert o S) d) (upperU : Upper (insert u S) d) :
    (∃ B⊆insert o S,B.card=m ∧ avoids B d) ∨ (∃ B⊆insert u S,B.card=m ∧ avoids B d) := by
  classical
  by_cases O : ∃ B⊆insert o S,B.card=m ∧ avoids B d
  · exact Or.inl O
  by_cases U : ∃ B⊆insert u S,B.card=m ∧ avoids B d
  · exact Or.inr U
  have tight (E : Finset Plane) (no : ¬∃ B⊆E,B.card=m ∧ avoids B d) :
      ∀ C⊆E,avoids C d → C.card≤m-1 := by
    intro C sub free
    by_contra! big
    obtain ⟨B,bC,count⟩ := Finset.exists_subset_card_eq (show m≤C.card by omega)
    exact no ⟨B,bC.trans sub,count,avoids_subset bC free⟩
  have so : (insert o S).card=2*(m-1)+1 := by rw [Finset.card_insert_of_notMem oS,size]; omega
  have su : (insert u S).card=2*(m-1)+1 := by rw [Finset.card_insert_of_notMem uS,size]; omega
  exact (two_regular_impossible positive (by omega) ou oS uS upperO upperU
    (odd_tight positive upperO so (tight _ O)) (odd_tight positive upperU su (tight _ U))).elim

/-- Every saturated even one-rare obstruction has an endpoint deletion with
all of its pair counts capped, and a half-cardinality core avoiding both the
old and new diameter. In particular, twelve sites and six true distances imply
a capped eleven-site five-distance set with a six-site four-distance subchart. -/
theorem capped_core {A : Finset Plane} {m : Nat} (large : 3≤m) (size : A.card=2*m)
    (levels : (spectrum A).card=m) (few : (rareDistances A).card≤1) :
    ∃ v∈A,DiameterEnd A v ∧ (spectrum (A.erase v)).card=m-1 ∧
      (∀ d∈spectrum (A.erase v),pairMultiplicity (A.erase v) d≤2*m+1) ∧
      ∃ B⊆A.erase v,B.card=m ∧ (spectrum B).card≤m-2 := by
  classical
  have ne : (spectrum A).Nonempty := Finset.card_pos.mp (by omega)
  let D := (spectrum A).max' ne
  have memD : D∈spectrum A := Finset.max'_mem _ _
  obtain ⟨⟨o,u⟩,off,measured⟩ := Finset.mem_image.mp memD
  obtain ⟨oA,uA,ou⟩ := Finset.mem_offDiag.mp off
  change dist o u=D at measured
  have posD : 0<D := measured ▸ dist_pos.mpr ou
  have biggest : Upper A D := by
    intro x hx y hy
    by_cases eq : x=y
    · simpa only [eq,dist_self] using posD.le
    · exact Finset.le_max' _ _ (Finset.mem_image.mpr
        ⟨(x,y),Finset.mem_offDiag.mpr ⟨hx,hy,eq⟩,rfl⟩)
  have rare : D∈rareDistances A := Finset.mem_filter.mpr
    ⟨memD,Erdos132.CollinearRare.realized_pos memD,
      Nat.div_le_of_le_mul (Erdos132.DiameterArc.diameter_edges A D posD biggest)⟩
  obtain ⟨single,heavy⟩ := Erdos132.FrequencyBudget.even_saturated_counts A m (by omega)
    size levels D rare few
  let T := (spectrum A).erase D
  have cT : T.card=m-1 := by
    change ((spectrum A).erase D).card=m-1
    rw [Finset.card_erase_of_mem memD,levels]
  have cut (v : Plane) (hv : v∈A) (endpt : v=o ∨ v=u) : spectrum (A.erase v)=T := by
    apply Subset.antisymm
    · intro d hd
      refine Finset.mem_erase.mpr ⟨?_,spectrum_mono (Finset.erase_subset v A) hd⟩
      rintro rfl
      obtain ⟨⟨x,y⟩,hl,xy⟩ := Finset.mem_image.mp hd
      obtain ⟨hx,hy,neq⟩ := Finset.mem_offDiag.mp hl
      obtain ⟨xv,xa⟩ := Finset.mem_erase.mp hx
      obtain ⟨yv,ya⟩ := Finset.mem_erase.mp hy
      have uniq := Erdos132.DiameterSeparation.unique_pair A single o u oA uA ou measured
        x y xa ya neq xy
      rcases uniq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases endpt with rfl|rfl <;> contradiction
    · intro d hd
      apply survives_heavy A v d
      rw [heavy d (Finset.mem_erase.mp hd).2 (Finset.mem_erase.mp hd).1,size]
      omega
  have cutO := cut o oA (Or.inl rfl)
  have cutU := cut u uA (Or.inr rfl)
  have tpos : T.Nonempty := Finset.card_pos.mp (by omega)
  let d := T.max' tpos
  have hd : d∈T := Finset.max'_mem _ _
  have pos : 0<d := by
    obtain ⟨⟨x,y⟩,xy,eq⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hd).2
    exact eq ▸ dist_pos.mpr (Finset.mem_offDiag.mp xy).2.2
  have bound {E : Finset Plane} (spec : spectrum E=T) : Upper E d := by
    intro x hx y hy
    by_cases same : x=y
    · simpa only [same,dist_self] using pos.le
    · apply Finset.le_max'
      rw [←spec]
      exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_offDiag.mpr ⟨hx,hy,same⟩,rfl⟩
  let S := (A.erase o).erase u
  have um : u∈A.erase o := Finset.mem_erase.mpr ⟨ou.symm,uA⟩
  have om : o∈A.erase u := Finset.mem_erase.mpr ⟨ou,oA⟩
  have sizeS : S.card=2*m-2 := by
    change ((A.erase o).erase u).card=2*m-2
    rw [Finset.card_erase_of_mem um,Finset.card_erase_of_mem oA,size]
    omega
  have iU : insert u S=A.erase o := Finset.insert_erase um
  have iO : insert o S=A.erase u := by
    change insert o ((A.erase o).erase u)=A.erase u
    rw [Finset.erase_right_comm,Finset.insert_erase om]
  have oS : o∉S := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
  have uS : u∉S := fun h => (Finset.mem_erase.mp h).1 rfl
  have witness := alternative large sizeS ou oS uS pos
    (iO.symm ▸ bound cutU) (iU.symm ▸ bound cutO)
  have endpoint (v : Plane) (hv : v∈A) (ends : DiameterEnd A v) (spec : spectrum (A.erase v)=T)
      (root : ∃ B⊆A.erase v,B.card=m ∧ avoids B d) :
      ∃ z∈A,DiameterEnd A z ∧ (spectrum (A.erase z)).card=m-1 ∧
        (∀ d∈spectrum (A.erase z),pairMultiplicity (A.erase z) d≤2*m+1) ∧
        ∃ B⊆A.erase z,B.card=m ∧ (spectrum B).card≤m-2 := by
    obtain ⟨B,sub,count,safe⟩ := root
    refine ⟨v,hv,ends,spec.symm ▸ cT,?_,B,sub,count,?_⟩
    · intro t ht
      have tT : t∈T := spec ▸ ht
      have h := heavy t (Finset.mem_erase.mp tT).2 (Finset.mem_erase.mp tT).1
      have le := Erdos132.DiameterSeparation.multiplicity_mono (Finset.erase_subset v A) t
      omega
    · have include : spectrum B⊆T.erase d := by
        intro y hy
        refine Finset.mem_erase.mpr ⟨?_,spec ▸ spectrum_mono sub hy⟩
        rintro rfl
        obtain ⟨⟨a,b⟩,ab,eq⟩ := Finset.mem_image.mp hy
        have both := Finset.mem_offDiag.mp ab
        exact safe a both.1 b both.2.1 both.2.2 eq
      have le := Finset.card_le_card include
      rw [Finset.card_erase_of_mem hd,cT] at le
      omega
  rcases witness with ho|hu
  · apply endpoint u uA ⟨o,oA,ou.symm,?_⟩ cutU (iO ▸ ho)
    simpa only [dist_comm u o,measured] using biggest
  · apply endpoint o oA ⟨u,uA,ou,?_⟩ cutO (iU ▸ hu)
    simpa only [measured] using biggest

end Erdos132.TwelveCappedDeletion
#print axioms Erdos132.TwelveCappedDeletion.alternative
#print axioms Erdos132.TwelveCappedDeletion.capped_core
