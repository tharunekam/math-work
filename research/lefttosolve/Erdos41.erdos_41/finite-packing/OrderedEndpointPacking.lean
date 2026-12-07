module
prelude
public import EndpointFreshRecords
public import EndpointColourCount

@[expose] public section
namespace Erdos41.OrderedEndpointPacking
open CubicWindowPacking PairWindowBudget EndpointUnorderedPairs EndpointRecordFamilies EndpointFreshRecords

def margin (H x : Nat) := min x (H-x)
def lower (H : Nat) (s : List Nat) := s.filter (fun x => decide (2*x≤H))
def upper (H : Nat) (s : List Nat) := s.filter (fun x => decide (H<2*x))

theorem sizes (H : Nat) (s : List Nat) :
    (lower H s).length+(upper H s).length=s.length := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    by_cases side : 2*x≤H
    · have other : ¬H<2*x := by omega
      simpa [lower,upper,side,other,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        congrArg (fun n => n+1) ih
    · have other : H<2*x := by omega
      simpa [lower,upper,side,other,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        congrArg (fun n => n+1) ih

private theorem counted (s : List Nat) :
    2*((choices s).length:Int)+(s.length:Int)=(s.length:Int)^2 := by
  have h := congrArg (fun n : Nat => (n:Int)) (count s)
  simpa using h

structure Packing (P : Nat → Prop) (H : Nat) (s : List Nat) where
  rows : List Row
  distinct : rows.Nodup
  data : ∀r∈rows,Valid P r ∧ 0≤r.signedValue ∧ r.signedValue≤(H:Int) ∧
    ∀a,Hit r a → a∈s
  energy : Int
  counts : EndpointColourCount.Counts ((lower H s).length:Int) ((upper H s).length:Int)
    (2*((s.length:Int)+(rows.length:Int))) energy

private theorem old_data {P : Nat → Prop} {H z : Nat} {s : List Nat}
    (pack : Packing P H s) (batch : Batch P H z s k) (fresh : z∉s) :
    (batch.rows++pack.rows).Nodup ∧
    ∀r∈batch.rows++pack.rows,Valid P r ∧ 0≤r.signedValue ∧ r.signedValue≤(H:Int) ∧
      ∀a,Hit r a → a∈z::s := by
  constructor
  · apply List.nodup_append.mpr
    refine ⟨batch.distinct,pack.distinct,?_⟩
    intro r hr t ht eq
    subst t
    exact fresh ((pack.data r ht).2.2.2 z (batch.data r hr).fresh)
  · intro r hr
    rcases List.mem_append.mp hr with hn|ho
    · have b := batch.data r hn
      exact ⟨b.valid,b.low,b.high,fun a ha => List.mem_cons.mpr (b.support a ha)⟩
    · obtain ⟨v,l,h,inside⟩ := pack.data r ho
      exact ⟨v,l,h,fun a ha => List.mem_cons_of_mem z (inside a ha)⟩

theorem ordered (P : Nat → Prop) (H : Nat) (s : List Nat)
    (nd : s.Nodup) (support : ∀a∈s,P a ∧ a≤H)
    (byMargin : s.Pairwise (fun x y => margin H y≤margin H x)) :
    Nonempty (Packing P H s) := by
  induction s with
  | nil =>
    exact ⟨⟨[],by simp,by simp,0,EndpointColourCount.Counts.empty⟩⟩
  | cons z s ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨latest,orderedTail⟩ := List.pairwise_cons.mp byMargin
    have old a (ha : a∈s) := support a (List.mem_cons_of_mem z ha)
    have top := support z List.mem_cons_self
    obtain ⟨pack⟩ := ih tail old orderedTail
    let l := lower H s
    let r := upper H s
    have nl : l.Nodup := tail.filter _
    have nr : r.Nodup := tail.filter _
    have low a (ha : a∈l) : a∈s ∧ a<z ∧ a≤H-z := by
      have xs := List.mem_filter.mp ha
      have colour : 2*a≤H := of_decide_eq_true xs.2
      have after := latest a xs.1
      have fit : a≤H-a := by omega
      change min a (H-a)≤min z (H-z) at after
      rw [Nat.min_eq_left fit] at after
      have az := Nat.le_trans after (Nat.min_le_left _ _)
      have ne : a≠z := by intro eq; exact fresh (eq ▸ xs.1)
      exact ⟨xs.1,by omega,Nat.le_trans after (Nat.min_le_right _ _)⟩
    have high a (ha : a∈r) : a∈s ∧ z<a ∧ H-a≤z := by
      have xs := List.mem_filter.mp ha
      have colour : H<2*a := of_decide_eq_true xs.2
      have after := latest a xs.1
      have fit : H-a≤a := by omega
      change min a (H-a)≤min z (H-z) at after
      rw [Nat.min_eq_right fit] at after
      have rr := Nat.le_trans after (Nat.min_le_right _ _)
      have aa := (old a xs.1).2
      have ne : a≠z := by intro eq; exact fresh (eq ▸ xs.1)
      exact ⟨xs.1,by omega,Nat.le_trans after (Nat.min_le_left _ _)⟩
    have nsum : (l.length:Int)+(r.length:Int)=(s.length:Int) := by
      have h := congrArg (fun n : Nat => (n:Int)) (sizes H s)
      simpa [l,r] using h
    have sc := counted s
    have lc := counted l
    have rc := counted r
    by_cases side : 2*z≤H
    · have other : ¬H<2*z := by omega
      obtain ⟨batch⟩ := exists_batch P H z s l r l tail nl nr nl fresh top.1 top.2 old low high
        (fun a ha => ⟨(low a ha).1,Or.inl ⟨Nat.le_of_lt (low a ha).2.1,side⟩⟩)
      have bs := congrArg (fun n : Nat => (n:Int)) batch.size
      simp at bs
      have data := old_data pack batch fresh
      let E := pack.energy+((l.length:Int)+1-(r.length:Int))^2
      refine ⟨⟨batch.rows++pack.rows,data.1,data.2,E,?_⟩⟩
      have step := EndpointColourCount.Counts.left pack.counts
      have lhs : (lower H (z::s)).length=l.length+1 := by simp [lower,l,side]
      have rhs : (upper H (z::s)).length=r.length := by simp [upper,r,other]
      rw [lhs,rhs,List.length_cons,List.length_append]
      change EndpointColourCount.Counts _ _ _ E
      change EndpointColourCount.Counts ((l.length:Int)+1) (r.length:Int)
        (2*((s.length:Int)+(pack.rows.length:Int))+2+((l.length:Int)+r.length)*((l.length:Int)+r.length-1)+
          (l.length:Int)*((l.length:Int)-1)+(r.length:Int)*((r.length:Int)-1)+2*l.length) E at step
      have total :
          (2:Int)*(((s.length+1:Nat):Int)+((batch.rows.length+pack.rows.length:Nat):Int)) =
          2*((s.length:Int)+(pack.rows.length:Int))+2+((l.length:Int)+r.length)*((l.length:Int)+r.length-1)+
            (l.length:Int)*((l.length:Int)-1)+(r.length:Int)*((r.length:Int)-1)+2*(l.length:Int) := by
        simp <;> grind only
      rw [total]
      simpa using step
    · have other : H<2*z := by omega
      obtain ⟨batch⟩ := exists_batch P H z s l r r tail nl nr nr fresh top.1 top.2 old low high
        (fun a ha => ⟨(high a ha).1,Or.inr ⟨Nat.le_of_lt (high a ha).2.1,Nat.le_of_lt other⟩⟩)
      have bs := congrArg (fun n : Nat => (n:Int)) batch.size
      simp at bs
      have data := old_data pack batch fresh
      let E := pack.energy+((l.length:Int)-(r.length:Int)-1)^2
      refine ⟨⟨batch.rows++pack.rows,data.1,data.2,E,?_⟩⟩
      have step := EndpointColourCount.Counts.right pack.counts
      have lhs : (lower H (z::s)).length=l.length := by simp [lower,l,side]
      have rhs : (upper H (z::s)).length=r.length+1 := by simp [upper,r,other]
      rw [lhs,rhs,List.length_cons,List.length_append]
      change EndpointColourCount.Counts _ _ _ E
      change EndpointColourCount.Counts (l.length:Int) ((r.length:Int)+1)
        (2*((s.length:Int)+(pack.rows.length:Int))+2+((l.length:Int)+r.length)*((l.length:Int)+r.length-1)+
          (l.length:Int)*((l.length:Int)-1)+(r.length:Int)*((r.length:Int)-1)+2*r.length) E at step
      have total :
          (2:Int)*(((s.length+1:Nat):Int)+((batch.rows.length+pack.rows.length:Nat):Int)) =
          2*((s.length:Int)+(pack.rows.length:Int))+2+((l.length:Int)+r.length)*((l.length:Int)+r.length-1)+
            (l.length:Int)*((l.length:Int)-1)+(r.length:Int)*((r.length:Int)-1)+2*(r.length:Int) := by
        simp <;> grind only
      rw [total]
      simpa using step

end Erdos41.OrderedEndpointPacking
#print axioms Erdos41.OrderedEndpointPacking.ordered
