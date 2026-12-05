module
prelude
public import FrontierCoefficients

@[expose] public section
namespace Erdos41.FrontierSignedTable

/-- Bitset for i ordinary and j reflected choices with repetition from the row. -/
def table (cap : Nat) : List Nat → Nat → Nat → Nat
  | [] => fun i j => if i=0 ∧ j=0 then 1 else 0
  | x::r => FrontierCoefficients.insertPair (table cap r) x (cap-x)

private theorem split (x : Nat) (r l : List Nat) (w : Nat → Nat)
    (h : ∀a∈l, a∈x::r) : ∃ k : Nat, ∃ v : List Nat, (∀a∈v, a∈r) ∧
      l.length=k+v.length ∧ (l.map w).sum=k*w x+(v.map w).sum := by
  induction l with
  | nil => exact ⟨0,[],by simp,by simp,by simp⟩
  | cons a l ih =>
    obtain ⟨k,v,sv,len,sum⟩ := ih (fun z hz => h z (by simp [hz]))
    by_cases eq : a=x
    · subst a
      exact ⟨k+1,v,sv,by simp [len,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm],
        by simp only [List.map_cons,List.sum_cons,sum,Nat.succ_mul]; omega⟩
    · have ar : a∈r := (List.mem_cons.mp (h a (by simp))).resolve_left eq
      refine ⟨k,a::v,?_,by simp [len,Nat.add_assoc],?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | h
        · exact ar
        · exact sv z h
      · simp only [List.map_cons,List.sum_cons,sum]
        omega

private theorem extend_support (r l : List Nat) (x k : Nat) (h : ∀a∈l, a∈r) :
    ∀a∈List.replicate k x ++ l, a∈x::r := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact List.mem_cons.mpr (Or.inl (List.eq_of_mem_replicate hz))
  · exact List.mem_cons.mpr (Or.inr (h z hz))

private theorem sum_rep (k x : Nat) : (List.replicate k x).sum=k*x := by
  induction k with
  | zero => simp
  | succ k ih => simp only [List.replicate_succ,List.sum_cons,ih,Nat.succ_mul]; omega

/-- Every grid coefficient has an exact combinatorial meaning, for arbitrary
row size and either chosen number of summands. -/
theorem table_iff (cap : Nat) (r : List Nat) (i j t : Nat) :
    (table cap r i j).testBit t=true ↔
      ∃ u v : List Nat, (∀a∈u, a∈r) ∧ (∀a∈v, a∈r) ∧
        u.length=i ∧ v.length=j ∧ t=u.sum+(v.map (cap-·)).sum := by
  induction r generalizing i j t with
  | nil =>
    constructor
    · intro h
      by_cases z : i=0 ∧ j=0
      · obtain ⟨rfl,rfl⟩ := z
        have tt : t=0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp (by simpa [table] using h)
        exact ⟨[],[],by simp,by simp,rfl,rfl,by simp [tt]⟩
      · simp [table,z] at h
    · rintro ⟨u,v,hu,hv,hl,hm,he⟩
      have empty (l : List Nat) (hs : ∀a∈l, a∈([] : List Nat)) : l=[] := by
        cases l with
        | nil => rfl
        | cons a l => exact False.elim (by simpa using hs a (by simp))
      have eu := empty u hu
      have ev := empty v hv
      subst u
      subst v
      subst i
      subst j
      subst t
      change (1 : Nat).testBit 0=true
      decide
  | cons x r ih =>
    rw [table,FrontierCoefficients.insertPair_iff]
    constructor
    · rintro ⟨a,ha,b,hb,s,hs,he⟩
      obtain ⟨u,v,hu,hv,hl,hm,sum⟩ := (ih _ _ _).mp hs
      refine ⟨List.replicate a x++u,List.replicate b x++v,
        extend_support _ _ _ _ hu,extend_support _ _ _ _ hv,?_,?_,?_⟩
      · simp only [List.length_append,List.length_replicate,hl]
        omega
      · simp only [List.length_append,List.length_replicate,hm]
        omega
      · simp only [List.sum_append,sum_rep,List.map_append,List.map_replicate]
        omega
    · rintro ⟨u,v,hu,hv,hl,hm,sum⟩
      obtain ⟨a,us,su,alu,au⟩ := split x r u id hu
      obtain ⟨b,vs,sv,blv,bv⟩ := split x r v (cap-·) hv
      simp only [List.map_id_fun,id_eq] at au
      refine ⟨a,by omega,b,by omega,us.sum+(vs.map (cap-·)).sum,?_,by omega⟩
      exact (ih _ _ _).mpr ⟨us,vs,su,sv,by omega,by omega,rfl⟩

private theorem reflected_sum (cap : Nat) (v : List Nat) (bound : ∀a∈v, a≤cap) :
    (v.map (cap-·)).sum+v.sum=v.length*cap := by
  induction v with
  | nil => simp
  | cons a v ih =>
    have h := ih (fun b hb => bound b (by simp [hb]))
    have ha := bound a (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- After shifting by j times the ceiling, the grid records precisely the
nonnegative differences of an i-term sum and a j-term sum. -/
theorem difference_iff (cap : Nat) (r : List Nat) (i j x : Nat)
    (bound : ∀a∈r, a≤cap) :
    (table cap r i j).testBit (x+j*cap)=true ↔
      ∃ u v : List Nat, (∀a∈u, a∈r) ∧ (∀a∈v, a∈r) ∧
        u.length=i ∧ v.length=j ∧ x+v.sum=u.sum := by
  rw [table_iff]
  constructor <;> rintro ⟨u,v,hu,hv,hl,hm,he⟩ <;> refine ⟨u,v,hu,hv,hl,hm,?_⟩
  all_goals
    have h := reflected_sum cap v (fun a ha => bound a (hv a ha))
    rw [hm] at h
    omega

end Erdos41.FrontierSignedTable
#print axioms Erdos41.FrontierSignedTable.table_iff
#print axioms Erdos41.FrontierSignedTable.difference_iff
