import FleetHelpers.TwoColourCompletion

namespace FleetHelpers.CyclicFullStar
open Finset FleetHelpers.TwoColourCompletion

abbrev Label := Fin 3

def allowed (a b c : Label) : Bool :=
  (a != b && b != c && c != a) ||
  (a == b && a+1 == c) || (b == c && b+1 == a) || (c == a && c+1 == b)

def pairColour (a b : Label) : Bool :=
  if a=b then a==2 else a==1 || b==1

private theorem symmColour : ∀ a b : Label,pairColour a b=pairColour b a := by decide
private theorem noMonochromatic : ∀ a b c : Label, allowed a b c=true →
    ∀ t : Bool,pairColour a b ≠ t ∨ pairColour a c ≠ t ∨ pairColour b c ≠ t := by decide
private theorem noFour : ∀ a b c d : Label,
    ¬(allowed a b c=true ∧ allowed a b d=true ∧ allowed a c d=true ∧ allowed b c d=true) := by decide

variable {V : Type*} [Fintype V] [DecidableEq V]

def fits (part : V→Label) (T : Finset V) : Prop :=
  ∀ x∈T, ∀ y∈T, ∀ z∈T,x≠y → x≠z → y≠z → allowed (part x) (part y) (part z)=true

noncomputable def family (part : V→Label) : Finset (Finset V) := by
  classical
  exact ((univ : Finset V).powersetCard 3).filter (fits part)

omit [DecidableEq V] in
theorem uniform (part : V→Label) : (family part).IsUniform 3 := by
  classical
  intro T ht
  exact (mem_powersetCard.mp (mem_filter.mp ht).1).2

noncomputable def paint (part : V→Label) (P : Finset V) : Bool := by
  classical
  exact decide (∃ x∈P,∃ y∈P,x≠y ∧ pairColour (part x) (part y)=true)

omit [Fintype V] in
theorem onPair (part : V→Label) (x y : V) (xy : x≠y) :
    paint part {x,y}=pairColour (part x) (part y) := by
  classical
  have e : (∃ a∈({x,y}:Finset V),∃ b∈({x,y}:Finset V),a≠b ∧ pairColour (part a) (part b)=true)
      ↔ pairColour (part x) (part y)=true := by
    constructor
    · rintro ⟨a,ha,b,hb,hab,col⟩
      simp only [mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact False.elim (hab rfl)
      · exact col
      · rwa [symmColour] at col
      · exact False.elim (hab rfl)
    · intro h
      exact ⟨x,by simp,y,by simp,xy,h⟩
  unfold paint
  simp only [e]
  cases pairColour (part x) (part y) <;> decide

theorem coloured (part : V→Label) : bichromatic (family part) (paint part) := by
  classical
  intro T ht d
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := card_eq_three.mp (uniform part T ht)
  have included := (mem_filter.mp ht).2
  have isOrdinary : allowed (part x) (part y) (part z)=true :=
    included x (by simp [eq]) y (by simp [eq]) z (by simp [eq]) xy xz yz
  rcases noMonochromatic _ _ _ isOrdinary d with ab|ac|bc
  · refine ⟨{x,y},mem_powersetCard.mpr ⟨by simp [eq],by simp [xy]⟩,?_⟩
    simpa only [onPair part x y xy] using ab
  · refine ⟨{x,z},mem_powersetCard.mpr ⟨by simp [eq],by simp [xz]⟩,?_⟩
    simpa only [onPair part x z xz] using ac
  · refine ⟨{y,z},mem_powersetCard.mpr ⟨by simp [eq],by simp [yz]⟩,?_⟩
    simpa only [onPair part y z yz] using bc

theorem safe (part : V→Label) : ¬(family part).ContainsCompleteHypergraph 3 4 := by
  classical
  rintro ⟨Q,size,cl⟩
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,eq⟩ := card_eq_four.mp size
  have inQ {x y z : V} (hx : x∈Q) (hy : y∈Q) (hz : z∈Q)
      (xy : x≠y) (xz : x≠z) (yz : y≠z) : allowed (part x) (part y) (part z)=true := by
    have tr : ({x,y,z} : Finset V)∈Q.powersetCard 3 :=
      mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hx,insert_subset_iff.mpr ⟨hy,singleton_subset_iff.mpr hz⟩⟩,by simp [xy,xz,yz]⟩
    exact ((mem_filter.mp (cl tr)).2 : fits part {x,y,z}) x (by simp) y (by simp) z (by simp) xy xz yz
  exact noFour _ _ _ _ ⟨inQ (by simp [eq]) (by simp [eq]) (by simp [eq]) ab ac bc,
    inQ (by simp [eq]) (by simp [eq]) (by simp [eq]) ab ad bd,
    inQ (by simp [eq]) (by simp [eq]) (by simp [eq]) ac ad cd,
    inQ (by simp [eq]) (by simp [eq]) (by simp [eq]) bc bd cd⟩

#print axioms uniform
#print axioms onPair
#print axioms coloured
#print axioms safe
end FleetHelpers.CyclicFullStar
