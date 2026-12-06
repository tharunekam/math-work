module
prelude
public import GapPathOnly

@[expose] public section
namespace Erdos41.LocalGapIntervals

def Gap (P : Nat → Prop) (h : Nat) : Prop :=
  ∃ a b, P a ∧ P b ∧ a<b ∧ a+h=b

/-- A single split seen only in the unlabelled set of positive lengths. -/
def EndPart (D : Nat → Prop) (u h : Nat) : Prop :=
  D u ∧ (u=h ∨ ∃ v, D v ∧ u+v=h)

private theorem arc {P : Nat → Prop} {a b : Nat} (ha : P a) (hb : P b)
    (hab : a<b) : Gap P (b-a) := ⟨a,b,ha,hb,hab,by omega⟩

/-- One gap split picks exactly an initial or a terminal subinterval. -/
theorem end_iff {P : Nat → Prop} (uniq : ListTripleBridge.Unique P)
    {a b c d : Nat} (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (hab : a<b) (hcd : c<d) :
    EndPart (Gap P) (d-c) (b-a) ↔ (a=c ∧ d≤b) ∨ (a≤c ∧ d=b) := by
  constructor
  · rintro ⟨_, eq | ⟨v,⟨e,f,he,hf,hef,hv⟩,split⟩⟩
    · have pin := PositiveGapGeometry.gap_unique uniq hb ha hd hc (by omega) (by omega)
      exact Or.inl ⟨pin.2,by omega⟩
    · have h := PositiveGapGeometry.schur_chain uniq hc hd he hf ha hb hcd hef hab (by omega)
      omega
  · intro h
    refine ⟨arc hc hd hcd,?_⟩
    rcases h with ⟨ac,db⟩ | ⟨ac,db⟩
    · by_cases eq : d=b
      · exact Or.inl (by omega)
      · exact Or.inr ⟨b-d,arc hd hb (by omega),by omega⟩
    · by_cases eq : a=c
      · exact Or.inl (by omega)
      · exact Or.inr ⟨c-a,arc ha hc (by omega),by omega⟩

/-- Two successive endpoint splits, allowing equality, recover arbitrary
interval inclusion using only positive gap labels at most the outer length. -/
theorem two_splits {P : Nat → Prop} (uniq : ListTripleBridge.Unique P)
    {a b c d : Nat} (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (hab : a<b) (hcd : c<d) :
    (∃ w, EndPart (Gap P) (d-c) w ∧ EndPart (Gap P) w (b-a)) ↔
    a≤c ∧ d≤b := by
  constructor
  · rintro ⟨w,inner,outer⟩
    obtain ⟨s,t,hs,ht,hst,hw⟩ := outer.1
    have eq : w=t-s := by omega
    rw [eq] at inner outer
    have i := (end_iff uniq hs ht hc hd hst hcd).mp inner
    have o := (end_iff uniq ha hb hs ht hab hst).mp outer
    omega
  · rintro ⟨ac,db⟩
    have cb : c<b := by omega
    exact ⟨b-c,(end_iff uniq hc hb hc hd cb hcd).mpr (Or.inl ⟨rfl,db⟩),
      (end_iff uniq ha hb hc hb hab cb).mpr (Or.inr ⟨ac,rfl⟩)⟩

def Atom (D : Nat → Prop) (h : Nat) : Prop :=
  D h ∧ ¬∃ u v, D u ∧ D v ∧ u+v=h

/-- Indecomposable positive gaps are exactly consecutive pairs of sites. -/
theorem atom_iff {P : Nat → Prop} (uniq : ListTripleBridge.Unique P)
    {a b : Nat} (ha : P a) (hb : P b) (hab : a<b) :
    Atom (Gap P) (b-a) ↔ ¬∃ z, P z ∧ a<z ∧ z<b := by
  constructor
  · rintro ⟨_,atom⟩ ⟨z,hz,az,zb⟩
    exact atom ⟨z-a,b-z,arc ha hz az,arc hz hb zb,by omega⟩
  · intro empty
    refine ⟨arc ha hb hab,?_⟩
    rintro ⟨u,v,⟨c,d,hc,hd,hcd,hu⟩,⟨e,f,he,hf,hef,hv⟩,sum⟩
    have chain := PositiveGapGeometry.schur_chain uniq hc hd he hf ha hb hcd hef hab (by omega)
    rcases chain with ⟨_,_,_⟩|⟨_,_,_⟩
    · exact empty ⟨d,hd,by omega,by omega⟩
    · exact empty ⟨f,hf,by omega,by omega⟩

/-- On any two positive gaps, addition is again a gap precisely when
their underlying intervals touch at opposite ends. -/
theorem join_iff {P : Nat → Prop} (uniq : ListTripleBridge.Unique P)
    {a b c d : Nat} (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (hab : a<b) (hcd : c<d) :
    Gap P ((b-a)+(d-c)) ↔ b=c ∨ d=a := by
  constructor
  · rintro ⟨e,f,he,hf,hef,eq⟩
    have h := PositiveGapGeometry.schur_chain uniq ha hb hc hd he hf hab hcd hef (by omega)
    omega
  · rintro (h|h)
    · exact ⟨a,d,ha,hd,by omega,by omega⟩
    · exact ⟨c,b,hc,hb,by omega,by omega⟩

end Erdos41.LocalGapIntervals
#print axioms Erdos41.LocalGapIntervals.end_iff
#print axioms Erdos41.LocalGapIntervals.two_splits
#print axioms Erdos41.LocalGapIntervals.atom_iff
#print axioms Erdos41.LocalGapIntervals.join_iff
