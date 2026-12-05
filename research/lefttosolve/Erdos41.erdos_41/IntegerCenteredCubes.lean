module
prelude
public import Init.Omega
public import Init.RCases

@[expose] public section
namespace Erdos41.IntegerCenteredCubes

def Cube (S : Int → Prop) (x h d g : Int) : Prop :=
  S x ∧ S (x+h) ∧ S (x+d) ∧ S (x+g) ∧ S (x+h+d) ∧
    S (x+h+g) ∧ S (x+d+g) ∧ S (x+h+d+g)

def Centered (S : Int → Prop) (t : Int) : Prop :=
  ∃ x h d g, h≠0 ∧ d≠0 ∧ g≠0 ∧ 2*x+h+d+g=t ∧ Cube S x h d g

def PairCollision (S : Int → Prop) (t : Int) : Prop :=
  ∃ a b c d, S a ∧ S b ∧ S c ∧ S d ∧ a+b=c+d ∧ a+b≠t ∧ a≠c ∧ a≠d

/-- On every reflection-invariant integer set, a centered cube with
nonzero directions is equivalent to a collision of unordered pair sums
away from the reflection center sum. Points and directions may repeat. -/
theorem centered_iff {S : Int → Prop} {t : Int}
    (reflS : ∀ x, S x → S (t-x)) : Centered S t ↔ PairCollision S t := by
  constructor
  · rintro ⟨x,h,d,g,hn,dn,gn,ct,p,ph,pd,pg,_,_,_,_⟩
    exact ⟨x,t-(x+h),x+d,x+g,p,reflS _ ph,pd,pg,by omega,by omega,by omega,by omega⟩
  · rintro ⟨a,b,c,d,pa,pb,pc,pd,eq,nt,ac,ad⟩
    refine ⟨a,t-(a+b),c-a,d-a,by omega,by omega,by omega,by omega,pa,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [show a+(t-(a+b))=t-b by omega]; exact reflS _ pb
    · rwa [show a+(c-a)=c by omega]
    · rwa [show a+(d-a)=d by omega]
    · rw [show a+(t-(a+b))+(c-a)=t-d by omega]; exact reflS _ pd
    · rw [show a+(t-(a+b))+(d-a)=t-c by omega]; exact reflS _ pc
    · rwa [show a+(c-a)+(d-a)=b by omega]
    · rw [show a+(t-(a+b))+(c-a)+(d-a)=t-a by omega]; exact reflS _ pa

/-- A symmetric slice of an arbitrary set satisfies the same equivalence. -/
theorem reflection_slice (S : Int → Prop) (t : Int) :
    Centered (fun x => S x ∧ S (t-x)) t ↔ PairCollision (fun x => S x ∧ S (t-x)) t := by
  apply centered_iff
  intro x h
  exact ⟨h.2,by change S (t-(t-x)); rw [show t-(t-x)=x by omega]; exact h.1⟩

end Erdos41.IntegerCenteredCubes
#print axioms Erdos41.IntegerCenteredCubes.centered_iff
#print axioms Erdos41.IntegerCenteredCubes.reflection_slice
