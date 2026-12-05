import SevenCircleOrTwelve
import CircleMultiplicity

namespace Erdos132.DiameterSeparation
open Erdos132.PlanarGram Finset EuclideanGeometry
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

private theorem multiplicity_mono {A B : Finset Plane} (h : A⊆B) (d : ℝ) :
    pairMultiplicity A d ≤ pairMultiplicity B d := by
  unfold pairMultiplicity
  apply Nat.div_le_div_right
  apply card_le_card
  intro p hp
  obtain ⟨hpair,he⟩ := mem_filter.mp hp
  obtain ⟨h1,h2,ne⟩ := mem_offDiag.mp hpair
  exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨h h1,h h2,ne⟩,he⟩

/-- An unordered distance class with multiplicity one has exactly one edge.
Four directed pairs would already force multiplicity at least two. -/
private theorem unique_pair (A : Finset Plane) {d : ℝ} (h : pairMultiplicity A d=1)
    (o u : Plane) (ho : o∈A) (hu : u∈A) (ne : o≠u) (edge : dist o u=d)
    (x y : Plane) (hx : x∈A) (hy : y∈A) (xy : x≠y) (he : dist x y=d) :
    (x=o ∧ y=u) ∨ (x=u ∧ y=o) := by
  classical
  let E := A.offDiag.filter (fun p => dist p.1 p.2=d)
  have used (p q : Plane) (hp : p∈A) (hq : q∈A) (pq : p≠q) (v : dist p q=d) :
      (p,q)∈E := mem_filter.mpr ⟨mem_offDiag.mpr ⟨hp,hq,pq⟩,v⟩
  by_contra bad
  have A1 : (o,u)≠(u,o) := fun h => ne (congrArg Prod.fst h)
  have A2 : (o,u)≠(x,y) := fun h => bad (Or.inl ⟨(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩)
  have A3 : (o,u)≠(y,x) := fun h => bad (Or.inr ⟨(congrArg Prod.snd h).symm,(congrArg Prod.fst h).symm⟩)
  have B2 : (u,o)≠(x,y) := fun h => bad (Or.inr ⟨(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩)
  have B3 : (u,o)≠(y,x) := fun h => bad (Or.inl ⟨(congrArg Prod.snd h).symm,(congrArg Prod.fst h).symm⟩)
  have C3 : (x,y)≠(y,x) := fun h => xy (congrArg Prod.fst h)
  let F : Finset (Plane×Plane) := {(o,u),(u,o),(x,y),(y,x)}
  have c : F.card=4 := by simp [F,A1,A2,A3,B2,B3,C3]
  have sub : F⊆E := by
    intro p hp
    simp only [F,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact used _ _ ho hu ne edge
    · exact used _ _ hu ho ne.symm ((dist_comm _ _).trans edge)
    · exact used _ _ hx hy xy he
    · exact used _ _ hy hx xy.symm ((dist_comm _ _).trans he)
  have le := card_le_card sub
  change E.card/2=1 at h
  omega

/-- A saturated four-distance spectrum at eight sites is impossible.
Deleting either endpoint of its unique largest edge gives two seven-site
sets on circles. Six shared sites determine their common circle. -/
theorem eight_saturated_impossible (A : Finset Plane) (hn : A.card=8)
    {a b c D : ℝ} (ha : 0<a) (hab : a<b) (hbc : b<c) (hcD : c<D)
    (spec : ∀ x ∈ A, ∀ y ∈ A, x≠y →
      dist x y=a ∨ dist x y=b ∨ dist x y=c ∨ dist x y=D)
    (short : pairMultiplicity A a=9) (single : pairMultiplicity A D=1)
    (attain : ∃ x ∈ A, ∃ y ∈ A, x≠y ∧ dist x y=D) : False := by
  classical
  obtain ⟨o,ho,u,hu,ou,edge⟩ := attain
  have cut (v : Plane) (hv : v∈A) (hend : v=o ∨ v=u) :
      ∃ C : Sphere Plane, ∀ x ∈ A.erase v, x∈C := by
    have n7 : (A.erase v).card=7 := by rw [card_erase_of_mem hv,hn]
    have spec7 (x : Plane) (hx : x∈A.erase v) (y : Plane) (hy : y∈A.erase v) (ne : x≠y) :
        dist x y=a ∨ dist x y=b ∨ dist x y=c := by
      obtain ⟨xv,xA⟩ := mem_erase.mp hx
      obtain ⟨yv,yA⟩ := mem_erase.mp hy
      rcases spec x xA y yA ne with h|h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · obtain h' := unique_pair A single o u ho hu ou edge x y xA yA ne h
        rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hend with rfl|rfl <;> contradiction
    rcases seven_circle_or_twelve _ n7 ha hab hbc spec7 with h|h
    · exact h
    · have lower := h.trans (multiplicity_mono (erase_subset v A) a)
      omega
  obtain ⟨C,hC⟩ := cut o ho (Or.inl rfl)
  obtain ⟨K,hK⟩ := cut u hu (Or.inr rfl)
  let I := (A.erase o).erase u
  have urem : u∈A.erase o := mem_erase.mpr ⟨ou.symm,hu⟩
  have Ic : I.card=6 := by
    change ((A.erase o).erase u).card=6
    rw [card_erase_of_mem urem,card_erase_of_mem ho,hn]
  have CK : C=K := by
    apply Erdos132.DistanceRows.circle_eq_of_common_set I (by omega)
    · intro x hx
      exact hC _ (mem_of_mem_erase hx)
    · intro x hx
      obtain ⟨xu,xo⟩ := mem_erase.mp hx
      exact hK _ (mem_erase.mpr ⟨xu,mem_of_mem_erase xo⟩)
  have onC (x : Plane) (hx : x∈A) : x∈C := by
    by_cases h : x=o
    · subst x
      rw [CK]
      exact hK _ (mem_erase.mpr ⟨ou,ho⟩)
    · exact hC _ (mem_erase.mpr ⟨h,hx⟩)
  have le := Erdos132.CircleMultiplicity.multiplicity_le_card A C onC a
  omega

end Erdos132.DiameterSeparation
#print axioms Erdos132.DiameterSeparation.eight_saturated_impossible
