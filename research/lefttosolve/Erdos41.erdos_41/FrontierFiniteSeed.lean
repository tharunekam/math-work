module
prelude
public import FrontierBackwardGreedy

@[expose] public section
namespace Erdos41.FrontierFiniteSeed
open FrontierBackwardGreedy

/-- Boolean test for either of the two obstructions supported on earlier points. -/
def hit (r : List Nat) (x : Nat) : Bool :=
  (FrontierBitset.blocked r).testBit x || (FrontierExactBitset.twiceMask r).testBit (2*x)

theorem hit_iff (r : List Nat) (x : Nat) : hit r x=true ↔ FirstTwo (fun a => a∈r) x := by
  constructor
  · intro h
    rcases Bool.or_eq_true_iff.mp h with one|two
    · obtain ⟨a,ha,b,hb,c,hc,d,hd,e,he,eq⟩ := FrontierBitset.blocked_witness r x one
      exact Or.inl ⟨a,b,c,d,e,ha,hb,hc,hd,he,eq⟩
    · obtain ⟨a,ha,ht⟩ := FrontierBitset.right_witness _ _ (2*x) two
      obtain ⟨c,hc,d,hd,e,he,eq⟩ := FrontierBitset.old3_witness r (a+2*x) ht
      exact Or.inr ⟨a,c,d,e,ha,hc,hd,he,by omega⟩
  · intro h
    apply Bool.or_eq_true_iff.mpr
    rcases h with ⟨a,b,c,d,e,ha,hb,hc,hd,he,eq⟩|⟨a,c,d,e,ha,hc,hd,he,eq⟩
    · exact Or.inl (FrontierInsertionIff.single_hit r x ha hb hc hd he eq)
    · exact Or.inr (FrontierInsertionIff.double_hit r x ha hc hd he eq)

/-- Start at a finite prescribed prefix, then greedily scan from threshold t. -/
def scan (t : Nat) (seed : List Nat) : Nat → List Nat
  | 0 => seed
  | k+1 =>
    let r := scan t seed k
    if hit r (t+k) then r else (t+k)::r

def answer (t : Nat) (seed : List Nat) (x : Nat) : Bool :=
  decide (x∈scan t seed (x+1-t))

def Exact (r : List Nat) (P : Nat → Prop) (t : Nat) : Prop := ∀a,a∈r ↔ P a ∧ a<t

theorem scan_exact {t : Nat} {seed : List Nat} {P : Nat → Prop} (initial : Exact seed P t)
    (rule : ∀x,t≤x → (¬P x ↔ ByEarlier P x)) (k : Nat) : Exact (scan t seed k) P (t+k) := by
  induction k with
  | zero => simpa [scan] using initial
  | succ k ih =>
    have same : (fun a => a∈scan t seed k)=(fun a => P a ∧ a<t+k) := by
      funext a; exact propext (ih a)
    have decision : hit (scan t seed k) (t+k)=true ↔ ¬P (t+k) := by
      rw [hit_iff,same]
      exact (rule _ (by omega)).symm
    cases test : hit (scan t seed k) (t+k) with
    | true =>
      have no := decision.mp test
      intro a
      simp only [scan,test,↓reduceIte]
      rw [ih]
      constructor
      · exact fun h => ⟨h.1,by omega⟩
      · rintro ⟨p,sm⟩
        have different : a≠t+k := fun eq => no (eq ▸ p)
        exact ⟨p,by omega⟩
    | false =>
      have yes : P (t+k) := Classical.byContradiction (fun no => by
        have h := decision.mpr no; rw [test] at h; contradiction)
      intro a
      simp only [scan,test,Bool.false_eq_true,↓reduceIte,List.mem_cons]
      rw [ih]
      constructor
      · rintro (rfl|⟨p,sm⟩)
        · exact ⟨yes,by omega⟩
        · exact ⟨p,by omega⟩
      · rintro ⟨p,sm⟩
        by_cases e : a=t+k
        · exact Or.inl e
        · exact Or.inr ⟨p,by omega⟩

theorem answer_iff {t : Nat} {seed : List Nat} {P : Nat → Prop} (initial : Exact seed P t)
    (rule : ∀x,t≤x → (¬P x ↔ ByEarlier P x)) (x : Nat) : answer t seed x=true ↔ P x := by
  simp only [answer,decide_eq_true_eq]
  rw [scan_exact initial rule (x+1-t) x]
  exact ⟨And.left,fun p => ⟨p,by omega⟩⟩

private theorem backward_excludes {P : Nat → Prop} (valid : PrefixTransplant.B3 P) (x : Nat)
    (h : ByEarlier P x) : ¬P x := by
  apply FrontierPositiveObstructions.sound valid
  have z := firstTwo_mono (P:=fun a => P a ∧ a<x) (Q:=fun a => P a ∧ a≠x)
    (fun a pa => ⟨pa.1,Nat.ne_of_lt pa.2⟩) h
  exact z.elim Or.inl (fun e => Or.inr (Or.inl e))

/-- A B₃ set either has its membership computed by a finite-seed greedy
continuation, or arbitrarily late omitted inputs have no backward obstruction. -/
theorem dichotomy (P : Nat → Prop) (valid : PrefixTransplant.B3 P) :
    (∃t seed,Exact seed P t ∧ ∀x,answer t seed x=true ↔ P x) ∨
    ∀t,∃x,t≤x ∧ ¬P x ∧ ¬ByEarlier P x := by
  classical
  by_cases event : ∃t,∀x,t≤x → ¬P x → ByEarlier P x
  · obtain ⟨t,event⟩ := event
    let seed := (List.range t).filter (fun a => decide (P a))
    have initial : Exact seed P t := by
      intro a
      simp only [seed,List.mem_filter,List.mem_range,decide_eq_true_eq]
      exact And.comm
    exact Or.inl ⟨t,seed,initial,answer_iff initial (fun x ge => ⟨event x ge,backward_excludes valid x⟩)⟩
  · refine Or.inr (fun t => Classical.byContradiction (fun none => event ⟨t,?_⟩))
    intro x ge missing
    exact Classical.byContradiction (fun no => none ⟨x,ge,missing,no⟩)

end Erdos41.FrontierFiniteSeed
#print axioms Erdos41.FrontierFiniteSeed.hit_iff
#print axioms Erdos41.FrontierFiniteSeed.answer_iff
#print axioms Erdos41.FrontierFiniteSeed.dichotomy

