import Init

namespace Sierpinski.NestedWeighted

def Weighted (p : Nat) : Prop :=
  ∃ x : Nat, p < 5*x ∧ 5*x ≤ 3*p ∧ ∃ a b : Nat,
    a ∣ x ∧ b ∣ x ∧ ((5*x-p) ∣ a+b ∨ (5*x-p) ∣ a+p*b)

/-- A complementary divisor directly supplies the first weighted alternative. -/
theorem from_complement {p F q s v : Nat} (Fpos : 0<F) (qpos : 0<q)
    (spos : 0<s) (vpos : 0<v) (factor : q+1=s*F) (offset : p+F=5*(q*v)) :
    Weighted p := by
  have smallF : F ≤ q+1 := by
    rw [factor]
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right F (show 1≤s from spos)
  have lower : q ≤ q*v := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left q (show 1≤v from vpos)
  have gap : 5*(q*v)-p=F := by omega
  refine ⟨q*v,by omega,by omega,q,1,⟨v,rfl⟩,Nat.one_dvd _,Or.inl ?_⟩
  rw [gap]
  exact ⟨s,factor.trans (Nat.mul_comm s F)⟩

/-- A bounded second nested divisor supplies the second weighted alternative. -/
theorem from_second {p s d v : Nat} (positive : 0<d) (bound : d≤2*p)
    (divides : d∣s*p+1) (offset : p+d=5*(s*v)) : Weighted p := by
  have gap : 5*(s*v)-p=d := by omega
  refine ⟨s*v,by omega,by omega,1,s,Nat.one_dvd _,⟨v,rfl⟩,Or.inr ?_⟩
  simpa only [gap,Nat.mul_comm p s,Nat.add_comm 1] using divides

/-- Only primitive positive integer witnesses for the first nested divisibility
are needed. The weighted conclusion uses the two divisors q and 1 of q*v. -/
theorem from_first {p s d : Nat} (spos : 0<s)
    (ordinary : d ∣ s*p+1) (successor : 5*s ∣ d+1) :
    ∃ x a : Nat, p<5*x ∧ 5*x≤3*p ∧ a∣x ∧ (5*x-p)∣a+1 := by
  obtain ⟨q,hq⟩:=ordinary
  obtain ⟨v,hv⟩:=successor
  have qp : 0<q := by
    by_contra h
    have qz : q=0 := by omega
    simp [qz] at hq
  have vp : 0<v := by
    by_contra h
    have vz : v=0 := by omega
    simp [vz] at hv
  have affine : s*(5*(q*v))=s*p+(q+1) := calc
    s*(5*(q*v)) = ((5*s)*v)*q := by ac_rfl
    _=(d+1)*q := by rw [hv]
    _=s*p+(q+1) := by rw [Nat.add_mul,Nat.one_mul,←hq]; omega
  have up : p<5*(q*v) := by
    by_contra h
    have m := Nat.mul_le_mul_left s (Nat.le_of_not_gt h)
    omega
  let F := 5*(q*v)-p
  have off : p+F=5*(q*v) := by dsimp [F]; omega
  have prod := congrArg (fun n : Nat => s*n) off
  change s*(p+F)=s*(5*(q*v)) at prod
  rw [Nat.mul_add,affine] at prod
  have fac : q+1=s*F := by omega
  have sm : F≤q+1 := by
    rw [fac]
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right F (show 1≤s from spos)
  have lower : q≤q*v := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left q (show 1≤v from vp)
  exact ⟨q*v,q,up,by omega,⟨v,rfl⟩,⟨s,fac.trans (Nat.mul_comm s F)⟩⟩

theorem weighted_of_first {p s d : Nat} (hs : 0<s) (hd : d∣s*p+1) (hm : 5*s∣d+1) :
    Weighted p := by
  obtain ⟨x,a,lo,hi,divisor,finish⟩ := from_first hs hd hm
  exact ⟨x,lo,hi,a,1,divisor,Nat.one_dvd _,Or.inl finish⟩

end Sierpinski.NestedWeighted
#print axioms Sierpinski.NestedWeighted.from_complement
#print axioms Sierpinski.NestedWeighted.from_second
#print axioms Sierpinski.NestedWeighted.from_first
#print axioms Sierpinski.NestedWeighted.weighted_of_first
