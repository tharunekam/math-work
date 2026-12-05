module

prelude
public import CollisionFreeInsertion
public import FrontierExactBitset

@[expose] public section

namespace Erdos41.FrontierInsertionIff

open FrontierBitset

private theorem left_hit (s : Nat) (row : List Nat) {a j : Nat} (ha : a∈row) (hb : s.testBit j=true) :
    (leftShiftUnion s row).testBit (j+a)=true := by
  induction row with
  | nil => simp at ha
  | cons b r ih =>
    rw [leftShiftUnion,Nat.testBit_or]
    rcases List.mem_cons.mp ha with hab | hr
    · subst b
      have hit : (s <<< a).testBit (j+a)=true := by simp [Nat.testBit_shiftLeft,hb]
      simp [hit]
    · simp [ih hr]

private theorem right_hit (s : Nat) (row : List Nat) {a x : Nat} (ha : a∈row)
    (hb : s.testBit (a+x)=true) : (rightShiftUnion s row).testBit x=true := by
  induction row with
  | nil => simp at ha
  | cons b r ih =>
    rw [rightShiftUnion,Nat.testBit_or]
    rcases List.mem_cons.mp ha with rfl | hr
    · simp [Nat.testBit_shiftRight,hb]
    · simp [ih hr]

private theorem triple_hit (row : List Nat) {c d e : Nat} (hc : c∈row) (hd : d∈row) (he : e∈row) :
    (old3 row).testBit (c+d+e)=true := by
  have first := left_hit 1 row hc (j:=0) (by decide : (1 : Nat).testBit 0=true)
  exact left_hit _ row he (left_hit _ row hd (by simpa using first))

theorem single_hit (row : List Nat) (x : Nat) {a b c d e : Nat}
    (ha : a∈row) (hb : b∈row) (hc : c∈row) (hd : d∈row) (he : e∈row)
    (eq : x+a+b=c+d+e) : (blocked row).testBit x=true := by
  apply right_hit _ _ ha
  apply right_hit _ _ hb
  simpa [show b+(a+x)=c+d+e by omega] using triple_hit row hc hd he

theorem double_hit (row : List Nat) (x : Nat) {a c d e : Nat}
    (ha : a∈row) (hc : c∈row) (hd : d∈row) (he : e∈row)
    (eq : 2*x+a=c+d+e) : (FrontierExactBitset.twiceMask row).testBit (2*x)=true := by
  apply right_hit _ _ ha
  simpa [show a+2*x=c+d+e by omega] using triple_hit row hc hd he

private theorem two (u : List Nat) (h : u.length=2) : ∃a b, u=[a,b] :=
  ⟨_,_,List.eq_getElem_of_length_eq_two u h⟩

private theorem three (u : List Nat) (h : u.length=3) : ∃a b c, u=[a,b,c] :=
  ⟨_,_,_,List.eq_getElem_of_length_eq_three u h⟩

private theorem separated (row : List Nat) (x : Nat)
    (h₁ : (blocked row).testBit x=false) (h₂ : (FrontierExactBitset.twiceMask row).testBit (2*x)=false)
    (h₃ : (old3 row).testBit (3*x)=false) :
    CollisionFreeInsertion.Separated (fun a => a∈row) x := by
  intro k u v hk hl hv hu hvv eq
  obtain ⟨c,d,e,rfl⟩ := three v hv
  have hc := hvv c (by simp)
  have hd := hvv d (by simp)
  have he := hvv e (by simp)
  by_cases one : k=1
  · subst k
    obtain ⟨a,b,rfl⟩ := two u (by omega)
    have hit := single_hit row x (hu a (by simp)) (hu b (by simp)) hc hd he
      (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero,Nat.one_mul] at eq; omega)
    simp [h₁] at hit
  by_cases two' : k=2
  · subst k
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show u.length=1 by omega)
    have hit := double_hit row x (hu a (by simp)) hc hd he
      (by simpa [Nat.add_assoc] using eq)
    simp [h₂] at hit
  have k3 : k=3 := by omega
  have un : u=[] := List.length_eq_zero_iff.mp (by omega)
  subst k u
  have hit := triple_hit row hc hd he
  have equal : 3*x=c+d+e := by
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at eq
    omega
  rw [← equal,h₃] at hit
  contradiction

/-- A new value is forbidden if three copies already give an old triple sum. -/
theorem three_excludes {P : Nat → Prop} (hp : PrefixTransplant.B3 P)
    (row : List Nat) (sub : PrefixTransplant.Supported P row) (x : Nat)
    (fresh : x∉row) (hit : (old3 row).testBit (3*x)=true) : ¬P x := by
  intro existsX
  obtain ⟨a,ha,b,hb,c,hc,e⟩ := old3_witness row (3*x) hit
  have lhs : PrefixTransplant.Supported P [x,x,x] := by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hy
    exact hy ▸ existsX
  have rhs : PrefixTransplant.Supported P [a,b,c] := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact sub _ ha
    rcases List.mem_cons.mp hy with rfl|hy
    · exact sub _ hb
    simpa only [List.mem_singleton.mp hy] using sub _ hc
  have perm := hp [x,x,x] [a,b,c] lhs rhs rfl rfl (by
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
    omega)
  have contains := perm.mem_iff.mp (show x∈[x,x,x] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at contains
  rcases contains with rfl|rfl|rfl <;> exact fresh (by assumption)

/-- For a nonempty old B₃ row, a fresh value can be inserted at any position
exactly when the one-, two-, and three-copy collision bits are all clear. -/
theorem insert_any_iff (row : List Nat) (x s : Nat) (hs : s∈row)
    (hp : PrefixTransplant.B3 (fun a => a∈row)) (fresh : x∉row) :
    PrefixTransplant.B3 (fun a => a∈x::row) ↔
      (blocked row).testBit x=false ∧ (FrontierExactBitset.twiceMask row).testBit (2*x)=false ∧
        (old3 row).testBit (3*x)=false := by
  constructor
  · intro h
    have old : PrefixTransplant.Supported (fun a => a∈x::row) row :=
      fun a ha => List.mem_cons_of_mem _ ha
    have hnew : x∈x::row := by simp
    refine ⟨?_,?_,?_⟩
    · cases hb : (blocked row).testBit x with
      | false => rfl
      | true => exact False.elim (blocked_excludes h row old x fresh hb hnew)
    · cases hb : (FrontierExactBitset.twiceMask row).testBit (2*x) with
      | false => rfl
      | true => exact False.elim (FrontierExactBitset.twice_excludes h row old x fresh hb hnew)
    · cases hb : (old3 row).testBit (3*x) with
      | false => rfl
      | true => exact False.elim (three_excludes h row old x fresh hb hnew)
  · rintro ⟨h₁,h₂,h₃⟩
    simpa only [List.mem_cons] using CollisionFreeInsertion.b3_insert hp hs (separated row x h₁ h₂ h₃)

/-- For a nonempty old B₃ row, inserting a strictly greater element preserves
B₃ exactly when both the single-copy and double-copy collision bits are clear. -/
theorem insert_iff (row : List Nat) (x s : Nat) (hs : s∈row)
    (hp : PrefixTransplant.B3 (fun a => a∈row)) (above : ∀ a∈row, a<x) :
    PrefixTransplant.B3 (fun a => a∈x::row) ↔
      (blocked row).testBit x=false ∧ (FrontierExactBitset.twiceMask row).testBit (2*x)=false := by
  have fresh : x∉row := fun h => Nat.lt_irrefl _ (above x h)
  have triple : (old3 row).testBit (3*x)=false := by
    cases bit : (old3 row).testBit (3*x) with
    | false => rfl
    | true =>
      obtain ⟨a,ha,b,hb,c,hc,e⟩ := old3_witness row (3*x) bit
      have i := above a ha
      have j := above b hb
      have k := above c hc
      omega
  simpa [triple] using insert_any_iff row x s hs hp fresh

end Erdos41.FrontierInsertionIff
#print axioms Erdos41.FrontierInsertionIff.insert_iff
#print axioms Erdos41.FrontierInsertionIff.insert_any_iff
