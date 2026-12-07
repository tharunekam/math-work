import Init

namespace Rule30NewtonMasks

/-- Binary incidence function, the mod-two Newton/binomial basis. -/
def basis (index time : Nat) := decide (index &&& time = index)

private theorem truth (a b : Bool) (h : (a=true ↔ b=true)) : a=b := by
  cases a <;> cases b <;> simp_all

private theorem and_iff (a b : Bool) : (a && b)=true ↔ a=true ∧ b=true := by
  cases a <;> cases b <;> decide

private theorem bits (n t : Nat) :
    basis n t=true ↔ ∀j, n.testBit j=true → t.testBit j=true := by
  simp only [basis,decide_eq_true_eq]
  constructor
  · intro h j hj
    have e:=congrArg (fun v : Nat=>v.testBit j) h
    change (n &&& t).testBit j=n.testBit j at e
    simpa [Nat.testBit_and,hj] using e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases p : n.testBit j with
    | false => rfl
    | true => rw [h j p]; rfl

theorem product (i j t : Nat) :
    (basis i t && basis j t)=basis (i ||| j) t := by
  apply truth
  rw [and_iff,bits,bits,bits]
  constructor
  · rintro ⟨a,b⟩ z h
    rw [Nat.testBit_or] at h
    cases x : i.testBit z <;> cases y : j.testBit z <;> simp_all
  · intro h
    constructor
    · intro z a
      apply h z
      simp [Nat.testBit_or,a]
    · intro z a
      apply h z
      simp [Nat.testBit_or,a]

private theorem split (n t : Nat) :
    basis n t=(decide (n%2≤t%2) && basis (n/2) (t/2)) := by
  apply truth
  simp only [basis,and_iff,decide_eq_true_eq]
  have div:=Nat.and_div_two (a:=n) (b:=t)
  have low:=Nat.and_mod_two_eq_one (a:=n) (b:=t)
  omega

private theorem digit (n t e f : Nat) (he : e<2) (hf : f<2) :
    basis (2*n+e) (2*t+f)=(decide (e≤f) && basis n t) := by
  rw [split,show (2*n+e)%2=e by omega,show (2*t+f)%2=f by omega,
    show (2*n+e)/2=n by omega,show (2*t+f)/2=t by omega]

private theorem ee (n t : Nat) : basis (2*n) (2*t)=basis n t := by
  simpa using digit n t 0 0 (by decide) (by decide)
private theorem eo (n t : Nat) : basis (2*n) (2*t+1)=basis n t := by
  simpa using digit n t 0 1 (by decide) (by decide)
private theorem oe (n t : Nat) : basis (2*n+1) (2*t)=false := by
  simpa using digit n t 1 0 (by decide) (by decide)
private theorem oo (n t : Nat) : basis (2*n+1) (2*t+1)=basis n t := by
  simpa using digit n t 1 1 (by decide) (by decide)

/-- One discrete antiderivative raises a binary mask by exactly one index. -/
theorem pascal (n t : Nat) :
    basis (n+1) (t+1)=(basis (n+1) t ^^ basis n t) := by
  rcases (show (∃q,n=2*q) ∨ (∃q,n=2*q+1) from by
    by_cases h : n%2=0
    · exact Or.inl ⟨n/2,by omega⟩
    · exact Or.inr ⟨n/2,by omega⟩) with ⟨q,hq⟩|⟨q,hq⟩
  · rcases (show (∃u,t=2*u) ∨ (∃u,t=2*u+1) from by
      by_cases h : t%2=0
      · exact Or.inl ⟨t/2,by omega⟩
      · exact Or.inr ⟨t/2,by omega⟩) with ⟨u,hu⟩|⟨u,hu⟩
    · rw [hq,hu,oo,oe,ee] <;> simp
    · rw [hq,hu,show 2*u+1+1=2*(u+1) by omega,oe,oo,eo] <;> simp
  · rcases (show (∃u,t=2*u) ∨ (∃u,t=2*u+1) from by
      by_cases h : t%2=0
      · exact Or.inl ⟨t/2,by omega⟩
      · exact Or.inr ⟨t/2,by omega⟩) with ⟨u,hu⟩|⟨u,hu⟩
    · rw [hq,hu,show 2*q+1+1=2*(q+1) by omega,eo,ee,oe] <;> simp
    · rw [hq,hu,show 2*q+1+1=2*(q+1) by omega,
        show 2*u+1+1=2*(u+1) by omega,ee,eo,oo]
      exact pascal q u
termination_by n
decreasing_by omega

private theorem truncate (i t r : Nat) (h : i<2^r) :
    i &&& t = i &&& (t%2^r) := by
  have eq:=Nat.and_mod_two_pow (a:=i) (b:=t) (n:=r)
  have bound : i &&& t<2^r := Nat.lt_of_le_of_lt Nat.and_le_left h
  rwa [Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt h] at eq

theorem periodic (i t r : Nat) (h : i<2^r) : basis i (t+2^r)=basis i t := by
  unfold basis
  rw [truncate i (t+2^r) r h,truncate i t r h,Nat.add_mod_right]

end Rule30NewtonMasks
#print axioms Rule30NewtonMasks.product
#print axioms Rule30NewtonMasks.pascal
#print axioms Rule30NewtonMasks.periodic
