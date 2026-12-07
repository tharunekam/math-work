import SevenPairClassification
import SignedDisplacementLookup

namespace Erdos41.SevenPairLedger
open SevenPairObstructions SignedDisplacementLookup

/-- All seven pair collisions are read from the signed table of the old row. -/
def blocked (row : List Nat) (M x y : Nat) : Bool :=
  hit row M 3 1 (x+y) (0) ||
  (hit row M 2 2 (y) (x) ||
  (hit row M 2 1 (2*x) (y) ||
  (hit row M 2 0 (3*x) (y) ||
  (hit row M 2 1 (2*y) (x) ||
  (hit row M 1 1 (2*y) (2*x) ||
  (hit row M 1 0 (3*x) (2*y)))))))

private theorem shape0 (l : List Nat) (n : l.length=0) : l=[] := by
  cases l with
  | nil => rfl
  | cons a l => simp only [List.length_cons] at n; omega

private theorem shape1 (l : List Nat) (n : l.length=1) :
    ∃ a : Nat, l=[a] := by
  cases l with
  | nil => simp at n
  | cons a l =>
    simp only [List.length_cons] at n
    have h := shape0 l (by omega)
    subst l
    exact ⟨a,rfl⟩

private theorem shape2 (l : List Nat) (n : l.length=2) :
    ∃ a b : Nat, l=[a,b] := by
  cases l with
  | nil => simp at n
  | cons a l =>
    simp only [List.length_cons] at n
    obtain ⟨b,rfl⟩ := shape1 l (by omega)
    exact ⟨a,b,rfl⟩

private theorem shape3 (l : List Nat) (n : l.length=3) :
    ∃ a b c : Nat, l=[a,b,c] := by
  cases l with
  | nil => simp at n
  | cons a l =>
    simp only [List.length_cons] at n
    obtain ⟨b,c,rfl⟩ := shape2 l (by omega)
    exact ⟨a,b,c,rfl⟩

private theorem support1 {row : List Nat} {a : Nat} (ha : a∈row) :
    ∀ z∈[a],z∈row := by
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl <;> assumption

private theorem support2 {row : List Nat} {a b : Nat} (ha : a∈row) (hb : b∈row) :
    ∀ z∈[a,b],z∈row := by
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl <;> assumption

private theorem support3 {row : List Nat} {a b c : Nat} (ha : a∈row) (hb : b∈row) (hc : c∈row) :
    ∀ z∈[a,b,c],z∈row := by
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl <;> assumption

theorem reports (row : List Nat) (M x y : Nat) (bound : ∀ z∈row,z≤M) :
    blocked row M x y=true ↔ Obstruction (fun z => z∈row) x y := by
  simp only [blocked,Bool.or_eq_true,hit_iff row M _ _ _ _ bound]
  constructor
  · intro h
    rcases h with h|h|h|h|h|h|h
    · obtain ⟨u,v,hu,hv,su,sv,eq⟩ := h
      obtain ⟨b,c,d,rfl⟩ := shape3 u hu
      obtain ⟨a,rfl⟩ := shape1 v hv
      apply Obstruction.together a b c d (sv a (by simp)) (su b (by simp)) (su c (by simp)) (su d (by simp))
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at eq
      omega
    · obtain ⟨u,v,hu,hv,su,sv,eq⟩ := h
      obtain ⟨a,b,rfl⟩ := shape2 u hu
      obtain ⟨c,d,rfl⟩ := shape2 v hv
      apply Obstruction.unit a b c d (su a (by simp)) (su b (by simp)) (sv c (by simp)) (sv d (by simp))
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at eq
      omega
    · obtain ⟨u,v,hu,hv,su,sv,eq⟩ := h
      obtain ⟨a,b,rfl⟩ := shape2 u hu
      obtain ⟨c,rfl⟩ := shape1 v hv
      apply Obstruction.twoOne a b c (su a (by simp)) (su b (by simp)) (sv c (by simp))
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at eq
      omega
    · obtain ⟨u,v,hu,hv,su,sv,eq⟩ := h
      obtain ⟨a,b,rfl⟩ := shape2 u hu
      have hn := shape0 v hv
      subst v
      apply Obstruction.threeOne a b (su a (by simp)) (su b (by simp))
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at eq
      omega
    · obtain ⟨u,v,hu,hv,su,sv,eq⟩ := h
      obtain ⟨a,b,rfl⟩ := shape2 u hu
      obtain ⟨c,rfl⟩ := shape1 v hv
      apply Obstruction.oneTwo a b c (su a (by simp)) (su b (by simp)) (sv c (by simp))
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at eq
      omega
    · obtain ⟨u,v,hu,hv,su,sv,eq⟩ := h
      obtain ⟨a,rfl⟩ := shape1 u hu
      obtain ⟨b,rfl⟩ := shape1 v hv
      apply Obstruction.twoTwo a b (su a (by simp)) (sv b (by simp))
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at eq
      omega
    · obtain ⟨u,v,hu,hv,su,sv,eq⟩ := h
      obtain ⟨a,rfl⟩ := shape1 u hu
      have hn := shape0 v hv
      subst v
      apply Obstruction.threeTwo a (su a (by simp))
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at eq
      omega
  · intro h
    cases h with
    | together a b c d ha hb hc hd eq =>
      left
      refine ⟨[b,c,d],[a],rfl,rfl,support3 hb hc hd,support1 ha,?_⟩
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
      omega
    | unit a b c d ha hb hc hd eq =>
      right
      left
      refine ⟨[a,b],[c,d],rfl,rfl,support2 ha hb,support2 hc hd,?_⟩
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
      omega
    | twoOne a b c ha hb hc eq =>
      right
      right
      left
      refine ⟨[a,b],[c],rfl,rfl,support2 ha hb,support1 hc,?_⟩
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
      omega
    | threeOne a b ha hb eq =>
      right
      right
      right
      left
      refine ⟨[a,b],[],rfl,rfl,support2 ha hb,by simp,?_⟩
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
      omega
    | oneTwo a b c ha hb hc eq =>
      right
      right
      right
      right
      left
      refine ⟨[a,b],[c],rfl,rfl,support2 ha hb,support1 hc,?_⟩
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
      omega
    | twoTwo a b ha hb eq =>
      right
      right
      right
      right
      right
      left
      refine ⟨[a],[b],rfl,rfl,support1 ha,support1 hb,?_⟩
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
      omega
    | threeTwo a ha eq =>
      right
      right
      right
      right
      right
      right
      refine ⟨[a],[],rfl,rfl,support1 ha,by simp,?_⟩
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
      omega

/-- The prepared seven-entry lookup decides simultaneous insertion of two
individually legal fresh integers greater than the old row. -/
theorem pair_iff (row : List Nat) (M s x y : Nat) (bound : ∀ z∈row,z≤M)
    (hs : s∈row) (above : ∀ z∈row,z<x) (xy : x<y)
    (one : PrefixTransplant.B3 (fun z => z∈x::row))
    (two : PrefixTransplant.B3 (fun z => z∈y::row)) :
    PrefixTransplant.B3 (fun z => z∈y::x::row) ↔ blocked row M x y=false := by
  rw [SevenPairClassification.iff_no_obstruction row s x y hs above xy one two,
    ←reports row M x y bound]
  cases blocked row M x y <;> decide

end Erdos41.SevenPairLedger

#print axioms Erdos41.SevenPairLedger.reports
#print axioms Erdos41.SevenPairLedger.pair_iff
