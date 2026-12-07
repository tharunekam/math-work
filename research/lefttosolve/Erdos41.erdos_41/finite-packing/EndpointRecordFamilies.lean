module
prelude
public import EndpointSignedLabels
public import EndpointUnorderedPairs

@[expose] public section
namespace Erdos41.EndpointRecordFamilies
open CubicWindowPacking PairWindowBudget

def Hit (r : Row) (a : Nat) := a=r.x ∨ a=r.y ∨ a=r.z
def Carrier (z : Nat) (p : Nat×Nat) (r : Row) :=
  ∀a,Hit r a ↔ a=z ∨ a=p.1 ∨ a=p.2

def middle (z : Nat) (p : Nat×Nat) : Row :=
  if z<p.1 then ⟨z,p.2,p.1⟩ else if p.2<z then ⟨p.1,z,p.2⟩ else ⟨p.1,p.2,z⟩

def companion (z : Nat) (p : Nat×Nat) : Row :=
  if p.2<z then ⟨p.2,z,p.1⟩ else ⟨z,p.1,p.2⟩

def repeated (z a : Nat) : Row := ⟨z,z,a⟩

theorem middle_support (z : Nat) (p : Nat×Nat) : Carrier z p (middle z p) := by
  intro a
  by_cases h : z<p.1
  · simp [Hit,middle,h,or_comm,or_left_comm,or_assoc]
  · by_cases g : p.2<z <;> simp [Hit,middle,h,g,or_comm,or_left_comm,or_assoc]

theorem companion_support (z : Nat) (p : Nat×Nat) : Carrier z p (companion z p) := by
  intro a
  by_cases h : p.2<z <;> simp [Hit,companion,h,or_comm,or_left_comm,or_assoc]

/-- Two records with the same three sites recover the older ordered pair. -/
theorem recover {r s : Row} {z : Nat} {p q : Nat×Nat}
    (left : Carrier z p r) (right : Carrier z q s)
    (po : p.1<p.2) (qo : q.1<q.2)
    (p₁ : p.1≠z) (p₂ : p.2≠z) (q₁ : q.1≠z) (q₂ : q.2≠z)
    (eq : r=s) : p=q := by
  subst s
  have same a := (left a).symm.trans (right a)
  have a := (same p.1).mp (Or.inr (Or.inl rfl))
  have b := (same p.2).mp (Or.inr (Or.inr rfl))
  have c := (same q.1).mpr (Or.inr (Or.inl rfl))
  have d := (same q.2).mpr (Or.inr (Or.inr rfl))
  exact Prod.ext (by omega) (by omega)

theorem middle_properties {P : Nat → Prop} {H z : Nat} {p : Nat×Nat}
    (hp : P p.1) (hq : P p.2) (hz : P z) (ord : p.1<p.2)
    (np : z≠p.1) (nq : z≠p.2) (top : p.2≤H) (topz : z≤H) :
    let r := middle z p
    Valid P r ∧ r.x<r.z ∧ r.z<r.y ∧ 0≤r.signedValue ∧ r.signedValue≤(H:Int) := by
  by_cases h : z<p.1
  · simp only [middle,if_pos h,Valid,Row.signedValue]
    exact ⟨⟨hz,hq,hp,by omega,by omega,by omega⟩,h,ord,by omega,by omega⟩
  · by_cases g : p.2<z
    · simp only [middle,if_neg h,if_pos g,Valid,Row.signedValue]
      exact ⟨⟨hp,hz,hq,by omega,by omega,by omega⟩,ord,g,by omega,by omega⟩
    · simp only [middle,if_neg h,if_neg g,Valid,Row.signedValue]
      exact ⟨⟨hp,hq,hz,by omega,by omega,by omega⟩,by omega,by omega,by omega,by omega⟩

theorem companion_left {P : Nat → Prop} {H z : Nat} {p : Nat×Nat}
    (hp : P p.1) (hq : P p.2) (hz : P z) (ord : p.1<p.2)
    (before : p.2<z) (fits : p.2≤H-z) (top : z≤H) :
    let r := companion z p
    Valid P r ∧ r.x<r.y ∧ (r.z<r.x ∨ r.y<r.z) ∧
      0≤r.signedValue ∧ r.signedValue≤(H:Int) := by
  have ⟨v,lo,hi⟩ := EndpointSignedLabels.lower_extra hp hq hz ord before fits top
  simp only [companion,if_pos before]
  exact ⟨v,before,Or.inl ord,lo,hi⟩

theorem companion_right {P : Nat → Prop} {H z : Nat} {p : Nat×Nat}
    (hp : P p.1) (hq : P p.2) (hz : P z) (ord : p.1<p.2)
    (before : z<p.1) (fits : H-p.1≤z) (top : p.2≤H) :
    let r := companion z p
    Valid P r ∧ r.x<r.y ∧ (r.z<r.x ∨ r.y<r.z) ∧
      0≤r.signedValue ∧ r.signedValue≤(H:Int) := by
  have ⟨v,lo,hi⟩ := EndpointSignedLabels.upper_extra hp hq hz ord before fits top
  have h : ¬p.2<z := by omega
  simp only [companion,if_neg h]
  exact ⟨v,before,Or.inr ord,lo,hi⟩

theorem repeated_properties {P : Nat → Prop} {H z a : Nat}
    (hz : P z) (ha : P a) (ne : a≠z) (top : a≤H)
    (side : (a≤z ∧ 2*z≤H) ∨ (z≤a ∧ H≤2*z)) :
    let r := repeated z a
    Valid P r ∧ 0≤r.signedValue ∧ r.signedValue≤(H:Int) := by
  simp only [repeated,Valid,Row.signedValue]
  exact ⟨⟨hz,hz,ha,Nat.le_refl _,ne,ne⟩,by omega,by omega⟩

end Erdos41.EndpointRecordFamilies
#print axioms Erdos41.EndpointRecordFamilies.recover
#print axioms Erdos41.EndpointRecordFamilies.middle_properties
#print axioms Erdos41.EndpointRecordFamilies.companion_left
#print axioms Erdos41.EndpointRecordFamilies.companion_right
#print axioms Erdos41.EndpointRecordFamilies.repeated_properties
