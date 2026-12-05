module
prelude
public import FrontierGreedyGrowth
public import FrontierPositiveObstructions

@[expose] public section
namespace Erdos41.FrontierBackwardGreedy
open FrontierGreedyGrowth

def Member (x : Nat) : Prop := ∃i,value i=x

def FirstTwo (P : Nat → Prop) (x : Nat) : Prop :=
  (∃a b c d e,P a ∧ P b ∧ P c ∧ P d ∧ P e ∧ x+a+b=c+d+e) ∨
  (∃a c d e,P a ∧ P c ∧ P d ∧ P e ∧ 2*x+a=c+d+e)

def ByEarlier (P : Nat → Prop) (x : Nat) : Prop := FirstTwo (fun a => P a ∧ a<x) x

theorem firstTwo_mono {P Q : Nat → Prop} {x : Nat} (sub : ∀a,P a → Q a)
    (hit : FirstTwo P x) : FirstTwo Q x := by
  rcases hit with ⟨a,b,c,d,e,ha,hb,hc,hd,he,eq⟩|⟨a,c,d,e,ha,hc,hd,he,eq⟩
  · exact Or.inl ⟨a,b,c,d,e,sub _ ha,sub _ hb,sub _ hc,sub _ hd,sub _ he,eq⟩
  · exact Or.inr ⟨a,c,d,e,sub _ ha,sub _ hc,sub _ hd,sub _ he,eq⟩

private theorem full {P : Nat → Prop} {x : Nat} (h : FirstTwo P x) :
    FrontierSaturatedWitness.Obstructs P x := h.elim Or.inl (fun t => Or.inr (Or.inl t))

theorem mem_prefix (n x : Nat) : x∈row n ↔ ∃j,j≤n ∧ value j=x := by
  induction n with
  | zero =>
    constructor
    · intro h
      exact ⟨0,Nat.le_refl _,(List.mem_singleton.mp h).symm⟩
    · rintro ⟨j,le,eq⟩
      have j0 : j=0 := by omega
      simpa [j0,row,value] using eq.symm
  | succ n ih =>
    change x∈value (n+1)::row n ↔ _
    rw [List.mem_cons,ih]
    constructor
    · rintro (e|⟨j,le,eq⟩)
      · exact ⟨n+1,Nat.le_refl _,e.symm⟩
      · exact ⟨j,by omega,eq⟩
    · rintro ⟨j,le,eq⟩
      by_cases last : j=n+1
      · exact Or.inl (by simpa [last] using eq.symm)
      · exact Or.inr ⟨j,by omega,eq⟩

/-- All witnesses needed to explain a gap in the greedy set lie strictly
below that gap. In particular, the three-copy case cannot occur. -/
theorem prior_masks (x : Nat) (missing : ¬Member x) :
    ∃n,(∀a∈row n,a<x) ∧ ((FrontierBitset.blocked (row n)).testBit x=true ∨
      (FrontierExactBitset.twiceMask (row n)).testBit (2*x)=true) := by
  have lower (i : Nat) : i≤value i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => have step := strict i (i+1) (by omega); omega
  obtain ⟨i,aboveX,first⟩ := FrontierViability.minimum
    (show ∃j,x<value j from ⟨x+1,by have e := lower (x+1); omega⟩)
  cases i with
  | zero => simp [value] at aboveX
  | succ n =>
    have prior (a : Nat) (ha : a∈row n) : a<x := by
      obtain ⟨j,le,eq⟩ := (mem_prefix n a).mp ha
      have different : a≠x := fun e => missing ⟨j,eq.trans e⟩
      have smaller : ¬x<a := fun h => (Nat.not_succ_le_self n) (Nat.le_trans (first j (by rw [eq]; exact h)) le)
      omega
    refine ⟨n,prior,?_⟩
    cases one : (FrontierBitset.blocked (row n)).testBit x with
    | true => exact Or.inl rfl
    | false =>
      cases two : (FrontierExactBitset.twiceMask (row n)).testBit (2*x) with
      | true => exact Or.inr rfl
      | false =>
        have seed := (mem_prefix n 0).mpr ⟨0,Nat.zero_le _,rfl⟩
        have admissible := (FrontierInsertionIff.insert_iff (row n) x 0 seed (valid n) prior).mpr ⟨one,two⟩
        have fresh : x∉row n := fun h => Nat.lt_irrefl x (prior x h)
        have le := (pick_spec seed (valid n)).2.2 x fresh admissible
        change x<pick (row n) at aboveX
        omega

theorem backward_iff (x : Nat) : ¬Member x ↔ ByEarlier Member x := by
  constructor
  · intro missing
    obtain ⟨n,prior,hit⟩ := prior_masks x missing
    have old (a : Nat) (h : a∈row n) : Member a ∧ a<x := by
      obtain ⟨j,_,eq⟩ := (mem_prefix n a).mp h
      exact ⟨⟨j,eq⟩,prior a h⟩
    rcases hit with one|two
    · obtain ⟨a,ha,b,hb,c,hc,d,hd,e,he,eq⟩ := FrontierBitset.blocked_witness _ x one
      exact Or.inl ⟨a,b,c,d,e,old _ ha,old _ hb,old _ hc,old _ hd,old _ he,eq⟩
    · obtain ⟨a,ha,ht⟩ := FrontierBitset.right_witness _ _ (2*x) two
      obtain ⟨c,hc,d,hd,e,he,eq⟩ := FrontierBitset.old3_witness _ (a+2*x) ht
      exact Or.inr ⟨a,c,d,e,old _ ha,old _ hc,old _ hd,old _ he,by omega⟩
  · intro cert
    apply FrontierPositiveObstructions.sound infinite_b3
    exact full (firstTwo_mono (P:=fun a => Member a ∧ a<x)
      (fun a h => ⟨h.1,Nat.ne_of_lt h.2⟩) cert)

/-- Any set characterized by these two strictly backward equations is
the greedy B₃ set, point by point. -/
theorem characterizes {P : Nat → Prop} (rule : ∀x,¬P x ↔ ByEarlier P x) (x : Nat) :
    P x ↔ Member x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have same : (fun a => P a ∧ a<x)=(fun a => Member a ∧ a<x) := by
      funext a
      apply propext
      exact ⟨fun h => ⟨(ih a h.2).mp h.1,h.2⟩,fun h => ⟨(ih a h.2).mpr h.1,h.2⟩⟩
    have forward : ByEarlier P x ↔ ByEarlier Member x := by unfold ByEarlier; rw [same]
    have neg := (rule x).trans (forward.trans (backward_iff x).symm)
    exact Classical.not_not.symm.trans ((not_congr neg).trans Classical.not_not)

theorem maximal (x : Nat) (missing : ¬Member x) :
    ¬PrefixTransplant.B3 (fun a => a=x ∨ Member a) := by
  intro inserted
  have cert := (backward_iff x).mp missing
  have enlarged : FrontierSaturatedWitness.Obstructs (fun a => (a=x ∨ Member a) ∧ a≠x) x :=
    full (firstTwo_mono (P:=fun a => Member a ∧ a<x)
      (fun a h => ⟨Or.inr h.1,Nat.ne_of_lt h.2⟩) cert)
  exact FrontierPositiveObstructions.sound inserted enlarged (Or.inl rfl)

end Erdos41.FrontierBackwardGreedy
#print axioms Erdos41.FrontierBackwardGreedy.prior_masks
#print axioms Erdos41.FrontierBackwardGreedy.backward_iff
#print axioms Erdos41.FrontierBackwardGreedy.characterizes
#print axioms Erdos41.FrontierBackwardGreedy.maximal
