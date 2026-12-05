module
prelude
public import FrontierPrimitiveRelation

@[expose] public section
namespace Erdos41.FrontierPrimitiveScales
open FrontierPrimitiveRelation FrontierSaturatedWitness

def high (Y : Nat) (l : List Nat) : List Nat := l.filter (fun a => decide (Y<a))

def low (Y : Nat) (l : List Nat) : List Nat := l.filter (fun a => decide (a≤Y))

theorem parts (Y : Nat) (l : List Nat) :
    (high Y l).length+(low Y l).length=l.length ∧ (high Y l).sum+(low Y l).sum=l.sum := by
  induction l with
  | nil => simp [high,low]
  | cons a l ih =>
    by_cases lit : Y<a
    · have n : ¬a≤Y := by omega
      simp only [high,low,List.filter_cons,lit,n,decide_true,decide_false,↓reduceIte,Bool.false_eq_true,
        List.length_cons,List.sum_cons] at *
      constructor <;> omega
    · have le : a≤Y := by omega
      simp only [high,low,List.filter_cons,lit,le,decide_true,decide_false,↓reduceIte,Bool.false_eq_true,
        List.length_cons,List.sum_cons] at *
      constructor <;> omega

theorem sum_bound (l : List Nat) (Y : Nat) (cap : ∀a∈l,a≤Y) : l.sum≤l.length*Y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := cap a (List.mem_cons_self)
    have rest := ih (fun z hz => cap z (List.mem_cons_of_mem _ hz))
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem low_bound (Y : Nat) (l : List Nat) : (low Y l).sum≤(low Y l).length*Y :=
  sum_bound _ _ (fun _ ha => of_decide_eq_true (List.mem_filter.mp ha).2)

theorem entry_bound {a : Nat} {l : List Nat} (h : a∈l) : a≤l.sum := by
  induction l with
  | nil => simp at h
  | cons z l ih =>
    rcases List.mem_cons.mp h with rfl|old
    · simp
    · have := ih old
      simp only [List.sum_cons]; omega

theorem single {l : List Nat} (h : l.length=1) : ∃a,l=[a] := by
  cases l with
  | nil => simp at h
  | cons a t => cases t <;> simp_all

theorem positive_high (Y : Nat) {l : List Nat} (many : l.sum>l.length*Y) : 0<(high Y l).length := by
  apply Classical.byContradiction
  intro zero
  have h : high Y l=[] := List.length_eq_zero_iff.mp (by omega)
  have pp := parts Y l
  have low := low_bound Y l
  simp only [h,List.length_nil,List.sum_nil,Nat.zero_add] at pp
  rw [pp.1,pp.2] at low
  omega

def ClosePair (Y : Nat) (u v : List Nat) : Prop :=
  ∃a∈u,∃b∈v,Y<a ∧ Y<b ∧ a≠b ∧ a≤b+2*Y ∧ b≤a+2*Y

/-- Far old entries occur on both sides. Their total sums differ by at
most 2Y after discarding all terms no larger than Y. -/
theorem high_balance {P : Nat → Prop} {Y x k : Nat} {u v : List Nat} (hx : x≤Y)
    (h : Relation P x k u v) (distant : (∃a∈u,3*Y<a) ∨ (∃a∈v,3*Y<a)) :
    0<(high Y u).length ∧ 0<(high Y v).length ∧
    (high Y u).sum≤(high Y v).sum+2*Y ∧ (high Y v).sum≤(high Y u).sum+2*Y := by
  obtain ⟨pos,len,cap,eq,_,_⟩ := h
  have total : 3*Y<v.sum := by
    rcases distant with ⟨a,ha,big⟩|⟨a,ha,big⟩
    · have hh := entry_bound ha; omega
    · exact Nat.lt_of_lt_of_le big (entry_bound ha)
  have multi := Nat.mul_le_mul_left k hx
  have count_total : (k+u.length)*Y≤3*Y := Nat.mul_le_mul_right Y (by omega)
  have count_v : v.length*Y≤3*Y := Nat.mul_le_mul_right Y cap
  rw [Nat.add_mul] at count_total
  have hu := positive_high Y (l:=u) (by omega)
  have hv := positive_high Y (l:=v) (by omega)
  have pa := parts Y u
  have pb := parts Y v
  have lc : (k+(low Y u).length)*Y≤2*Y := Nat.mul_le_mul_right Y (by omega)
  have rc : (low Y v).length*Y≤2*Y := Nat.mul_le_mul_right Y (by omega)
  rw [Nat.add_mul] at lc
  have ux := low_bound Y u
  have vx := low_bound Y v
  exact ⟨hu,hv,by omega,by omega⟩

/-- If a reduced relation for x≤Y contains any member larger than 3Y,
it either contains three high old occurrences or gives a positive short
difference from distinct high members on opposite sides. -/
theorem scale {P : Nat → Prop} {Y x k : Nat} {u v : List Nat} (hx : x≤Y)
    (h : Relation P x k u v) (disjoint : Disjoint u v)
    (distant : (∃a∈u,3*Y<a) ∨ (∃a∈v,3*Y<a)) :
    3≤(high Y u).length+(high Y v).length ∨ ClosePair Y u v := by
  obtain ⟨hu,hv,upper,lower⟩ := high_balance hx h distant
  by_cases large : 3≤(high Y u).length+(high Y v).length
  · exact Or.inl large
  obtain ⟨a,one⟩ := single (l:=high Y u) (by omega)
  obtain ⟨b,two⟩ := single (l:=high Y v) (by omega)
  simp only [one,two,List.sum_cons,List.sum_nil,Nat.add_zero] at upper lower
  have ma : a∈high Y u := by rw [one]; simp
  have mb : b∈high Y v := by rw [two]; simp
  obtain ⟨ua,ha⟩ := List.mem_filter.mp ma
  obtain ⟨vb,hb⟩ := List.mem_filter.mp mb
  refine Or.inr ⟨a,ua,b,vb,of_decide_eq_true ha,of_decide_eq_true hb,?_,by omega,by omega⟩
  exact fun same => disjoint a ua (same ▸ vb)

theorem certificate {P : Nat → Prop} {x Y : Nat} (hx : x≤Y) (hit : Obstructs P x) :
    ∃k u v,Relation P x k u v ∧ Disjoint u v ∧
      ((∀a∈u,a≤3*Y) ∧ (∀a∈v,a≤3*Y) ∨
       3≤(high Y u).length+(high Y v).length ∨ ClosePair Y u v) := by
  obtain ⟨k,u,v,rel,disj⟩ := reduced hit
  refine ⟨k,u,v,rel,disj,?_⟩
  by_cases distant : (∃a∈u,3*Y<a) ∨ (∃a∈v,3*Y<a)
  · exact Or.inr (scale hx rel disj distant)
  · apply Or.inl
    exact ⟨fun a ha => Nat.le_of_not_gt (fun gt => distant (Or.inl ⟨a,ha,gt⟩)),
      fun a ha => Nat.le_of_not_gt (fun gt => distant (Or.inr ⟨a,ha,gt⟩))⟩

end Erdos41.FrontierPrimitiveScales
#print axioms Erdos41.FrontierPrimitiveScales.high_balance
#print axioms Erdos41.FrontierPrimitiveScales.scale
#print axioms Erdos41.FrontierPrimitiveScales.certificate

