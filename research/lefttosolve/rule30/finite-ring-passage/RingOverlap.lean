prelude
import Init.Omega

/-! Complete arithmetic classification of the overlapping east/west
constraints in a cyclic Rule 30 zero-prefix. The time-to-space theorem
is Rule30WhiteFiber.white_iff. -/
namespace Rule30RingOverlap

def black (d i : Nat) : Prop := i=d ∨ (d<i ∧ i%2=1)

def compatible (n k d : Nat) : Prop :=
  0<d ∧ d<n ∧ n<d+k ∧ black d (n-d) ∧
    ∀i:Nat,n-d<i→i<k→¬black d i

def oddBefore (k : Nat) := 2*((k-2)/2)+1

def exceptional (n : Nat) := if n%2=0 then n/2 else 2*((n+1)/4)+1

def finalIndex (n k : Nat) :=
  if n%2=0 ∧ oddBefore k≤n/2 then n/2 else oddBefore k

private theorem odd_last (k : Nat) (kp:2≤k) :
    oddBefore k<k ∧ (oddBefore k)%2=1 ∧ ∀i:Nat,i<k→i%2=1→i≤oddBefore k := by
  unfold oddBefore
  refine ⟨by omega, by omega,?_⟩
  intro i hi par
  omega

theorem linear_form (n k d : Nat) (kp:2≤k) :
    compatible n k d ↔ 0<d ∧ d<n ∧ n-d<k ∧ d≤n-d ∧
      (n-d=d ∨ (n-d)%2=1) ∧ oddBefore k≤n-d := by
  have odd:=odd_last k kp
  constructor
  · rintro ⟨dp,dn,over,mark,tail⟩
    have lo:d≤n-d := by rcases mark with h|h <;> omega
    have color : n-d=d ∨ (n-d)%2=1 := by rcases mark with h|h;exact Or.inl h;exact Or.inr h.2
    refine ⟨dp,dn,by omega,lo,color,?_⟩
    by_cases good:oddBefore k≤n-d
    · exact good
    · exact False.elim ((tail (oddBefore k) (by omega) odd.1) (Or.inr ⟨by omega,odd.2.1⟩))
  · rintro ⟨dp,dn,over,lo,col,last⟩
    have mark:black d (n-d) := by
      rcases col with e|mod
      · exact Or.inl e
      · by_cases eq:n-d=d
        · exact Or.inl eq
        · exact Or.inr ⟨by omega,mod⟩
    refine ⟨dp,dn,by omega,mark,?_⟩
    intro i left right
    rintro (eq|⟨_,par⟩)
    · omega
    · have e:=odd.2.2 i right par
      omega

theorem unique_overlap (n k d : Nat) (np:0<n) (kp:0<k) (kn:k≤n) :
    compatible n k d ↔ exceptional n<k ∧ d=n-finalIndex n k := by
  by_cases small:k<2
  · have one:k=1 := by omega
    subst k
    constructor
    · rintro ⟨dp,dn,over,mark,_⟩
      omega
    · intro ⟨start,_⟩
      unfold exceptional at start
      split at start <;> omega
  have kk:2≤k := by omega
  rw [linear_form n k d kk]
  have odd:=odd_last k kk
  constructor
  · rintro ⟨dp,dn,over,lo,col,last⟩
    have pos:n-d=d ∨ n-d=oddBefore k := by
      rcases col with eq|par
      · exact Or.inl eq
      · have e:=odd.2.2 (n-d) over par
        exact Or.inr (by omega)
    have le:=odd.1
    have oc:=odd.2.1
    by_cases ev:n%2=0
    · by_cases cmp:oddBefore k≤n/2 <;> simp [exceptional,finalIndex,ev,cmp] <;> omega
    · simp [exceptional,finalIndex,ev]
      dsimp [oddBefore] at *
      omega
  · rintro ⟨start,eq⟩
    have le:=odd.1
    have oc:=odd.2.1
    by_cases ev:n%2=0
    · by_cases cmp:oddBefore k≤n/2 <;> simp [exceptional,finalIndex,ev,cmp] at start eq <;> omega
    · simp [exceptional,finalIndex,ev] at start eq
      dsimp [oddBefore] at *
      omega

theorem has_overlap (n k : Nat) (np:0<n) (kp:0<k) (kn:k≤n) :
    (∃d,compatible n k d) ↔ exceptional n<k := by
  constructor
  · rintro ⟨d,m⟩
    exact ((unique_overlap n k d np kp kn).mp m).1
  · intro h
    exact ⟨n-finalIndex n k,(unique_overlap n k _ np kp kn).mpr ⟨h,rfl⟩⟩

end Rule30RingOverlap
#print axioms Rule30RingOverlap.linear_form
#print axioms Rule30RingOverlap.unique_overlap
#print axioms Rule30RingOverlap.has_overlap
