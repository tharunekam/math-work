module
prelude
public import FrontierMaximalPath
public import FrontierInsertionIff
public import FrontierMindChanges

@[expose] public section
namespace Erdos41.FrontierSaturatedWitness

/-- The three multiplicities on the side of an equation containing the
new point after all common occurrences of that point have been cancelled. -/
def Obstructs (P : Nat → Prop) (x : Nat) : Prop :=
  (∃a b c d e,P a ∧ P b ∧ P c ∧ P d ∧ P e ∧ x+a+b=c+d+e) ∨
  (∃a c d e,P a ∧ P c ∧ P d ∧ P e ∧ 2*x+a=c+d+e) ∨
  (∃c d e,P c ∧ P d ∧ P e ∧ 3*x=c+d+e)

/-- Failure of B₃ after adjoining one natural is witnessed on a finite
subrow of the original set which can be required to include a chosen seed. -/
theorem finite_collision {P : Nat → Prop} {s x : Nat} (seed : P s)
    (collision : ¬PrefixTransplant.B3 (fun a => a=x ∨ P a)) :
    ∃r : List Nat,s∈r ∧ PrefixTransplant.Supported P r ∧ ¬PrefixTransplant.B3 (fun a => a∈x::r) := by
  apply Classical.byContradiction
  intro none
  apply collision
  intro u v hu hv
  let r := s::(u++v).filter (fun a => decide (a≠x))
  have contains : s∈r := List.mem_cons_self
  have before (a : Nat) (ha : a∈u++v) : a=x ∨ P a :=
    (List.mem_append.mp ha).elim (hu a) (hv a)
  have old : PrefixTransplant.Supported P r := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact seed
    · obtain ⟨inBoth,ne⟩ := List.mem_filter.mp ha
      exact (before a inBoth).resolve_left (of_decide_eq_true ne)
  have freshOld (a : Nat) (ha : a∈u++v) : a∈x::r := by
    by_cases same : a=x
    · simpa [same]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨ha,decide_eq_true same⟩))
  have valid : PrefixTransplant.B3 (fun a => a∈x::r) :=
    Classical.byContradiction (fun invalid => none ⟨r,contains,old,invalid⟩)
  exact valid u v (fun a ha => freshOld a (List.mem_append_left _ ha))
    (fun a ha => freshOld a (List.mem_append_right _ ha))

/-- Every forbidden insertion into any nonempty infinite or finite B₃ set
has an equation with at most five entries from the original set. -/
theorem obstructs {P : Nat → Prop} {s x : Nat} (seed : P s) (valid : PrefixTransplant.B3 P)
    (missing : ¬P x) (collision : ¬PrefixTransplant.B3 (fun a => a=x ∨ P a)) : Obstructs P x := by
  obtain ⟨r,hs,old,bad⟩ := finite_collision seed collision
  have rowValid : PrefixTransplant.B3 (fun a => a∈r) :=
    fun u v hu hv => valid u v (fun a ha => old a (hu a ha)) (fun a ha => old a (hv a ha))
  have fresh : x∉r := fun member => missing (old x member)
  cases one : (FrontierBitset.blocked r).testBit x with
  | true =>
    obtain ⟨a,ha,b,hb,c,hc,d,hd,e,he,eq⟩ := FrontierBitset.blocked_witness r x one
    exact Or.inl ⟨a,b,c,d,e,old _ ha,old _ hb,old _ hc,old _ hd,old _ he,eq⟩
  | false =>
    cases two : (FrontierExactBitset.twiceMask r).testBit (2*x) with
    | true =>
      obtain ⟨a,ha,hit⟩ := FrontierBitset.right_witness _ r (2*x) two
      obtain ⟨c,hc,d,hd,e,he,eq⟩ := FrontierBitset.old3_witness r (a+2*x) hit
      exact Or.inr (Or.inl ⟨a,c,d,e,old _ ha,old _ hc,old _ hd,old _ he,by omega⟩)
    | false =>
      cases three : (FrontierBitset.old3 r).testBit (3*x) with
      | true =>
        obtain ⟨c,hc,d,hd,e,he,eq⟩ := FrontierBitset.old3_witness r (3*x) three
        exact Or.inr (Or.inr ⟨c,d,e,old _ hc,old _ hd,old _ he,eq⟩)
      | false => exact False.elim (bad ((FrontierInsertionIff.insert_any_iff r x s hs rowValid fresh).mpr ⟨one,two,three⟩))

/-- The least viable empty-rooted path starts at zero, since subtracting
the first element preserves feasibility at every finite rank. -/
theorem first_zero {d : Nat → Nat} (s : FrontierCanonicalPath.Node d)
    (depth : s.depth=0) (empty : s.row=[]) : FrontierCanonicalPath.seq s 0=0 := by
  have live : FrontierViability.Viable d 0 [] := by simpa only [depth,empty] using s.viable
  have zeroLive : FrontierViability.Viable d 1 [0] := by
    intro k
    cases v : FrontierCandidates.empty d k 1 [0] with
    | false => rfl
    | true =>
      have bad := (FrontierNormalization.empty_iff_zero_seed d k).mpr v
      have good := live (k+1)
      simp [bad] at good
  have elig : FrontierViability.Eligible d 0 [] 0 :=
    ⟨by simp,Nat.zero_le _,FrontierFeasible.valid 1⟩
  have le := FrontierCanonicalPath.least_next s 0 0
    (by simpa only [depth,empty,FrontierCanonicalPath.orbit,Nat.zero_add] using elig)
    (by simpa only [depth,empty,FrontierCanonicalPath.orbit,Nat.zero_add] using zeroLive)
  omega

/-- A bounded finite cubic minimax produces an inclusion-maximal cubic
B₃ counterexample with the canonical computably bounded membership changes.
Every omitted natural has one of the three explicit finite collision equations. -/
theorem cubic_witness
    (bounded : ∃D : Nat,∀n,FrontierMinimax.numerator (FrontierRationalMinimax.common n) n≤
      D*FrontierRationalMinimax.common n) :
    ∃(D : Nat) (f : Nat → Nat), f 0=0 ∧ (∀i j,i<j → f i<f j) ∧ (∀i,f i≤D*(i+1)^3) ∧
      PrefixTransplant.B3 (fun a => ∃i,f i=a) ∧
      (∀x,(¬∃i,f i=x) → ¬PrefixTransplant.B3 (fun a => a=x ∨ ∃i,f i=a)) ∧
      (∀x,(¬∃i,f i=x) → Obstructs (fun a => ∃i,f i=a) x) ∧
      (∀N,∃H,∀h,H≤h → ∀x,x≤N → (CubicLimitMembership.memberGuess D h x=true ↔ ∃i,f i=x)) ∧
      ∀x H,FrontierMindChanges.changes (fun h => CubicLimitMembership.memberGuess D h x) H<
        FrontierMindChanges.capacity (fun t => D*t^3) 0 (x+1) := by
  obtain ⟨D,g,inc,caps,b3,_⟩ := CubicLimitCounterexample.bounded_minimax_iff.mp bounded
  let d := fun t : Nat => D*t^3
  have live := (FrontierCanonicalCounterexample.exact d).mpr ⟨g,inc,caps,b3⟩
  have emptyB : PrefixTransplant.B3 (fun a => a∈([] : List Nat)) := FrontierFeasible.valid 0
  let s : FrontierCanonicalPath.Node d := ⟨0,[],by simp,emptyB,live⟩
  let f := FrontierCanonicalPath.seq s
  have data := FrontierCanonicalPath.infinite s
  have mono (i j : Nat) (le : i≤j) : d i≤d j := Nat.mul_le_mul_left D (Nat.pow_le_pow_left le _)
  have full (x : Nat) (miss : ¬∃i,f i=x) : ¬PrefixTransplant.B3 (fun a => a=x ∨ ∃i,f i=a) :=
    FrontierMaximalPath.maximal mono s rfl x miss
  refine ⟨D,f,first_zero s rfl rfl,data.1,fun i => by simpa only [s,Nat.zero_add] using data.2.1 i,data.2.2,full,?_,?_,
    FrontierMindChanges.member_bound D⟩
  · exact fun x miss => obstructs (s:=f 0) ⟨0,rfl⟩ data.2.2 miss (full x miss)
  · exact CubicLimitMembership.stable D f data.1 (FrontierLimitPath.coordinate_stabilizes s)

end Erdos41.FrontierSaturatedWitness
#print axioms Erdos41.FrontierSaturatedWitness.first_zero
#print axioms Erdos41.FrontierSaturatedWitness.finite_collision
#print axioms Erdos41.FrontierSaturatedWitness.obstructs
#print axioms Erdos41.FrontierSaturatedWitness.cubic_witness
