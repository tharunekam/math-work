module
prelude
public import FrontierBitset
public import Init.Data.List.Pairwise

@[expose] public section
namespace Erdos41.ThreeInsertionWitnesses

structure Planes where
  one : Nat
  two : Nat
  three : Nat

def planes (T : Nat) : List Nat → Planes
  | [] => ⟨0,0,0⟩
  | p::ps =>
    let a := planes T ps
    let m := T >>> p
    ⟨a.one ||| m,a.two ||| (a.one &&& m),a.three ||| (a.two &&& m)⟩

def hits (T x : Nat) (ps : List Nat) := ps.filter (fun p => T.testBit (p+x))

theorem semantics (T x : Nat) (ps : List Nat) :
    ((planes T ps).one.testBit x=true ↔ 1≤(hits T x ps).length) ∧
    ((planes T ps).two.testBit x=true ↔ 2≤(hits T x ps).length) ∧
    ((planes T ps).three.testBit x=true ↔ 3≤(hits T x ps).length) := by
  induction ps with
  | nil => simp [planes,hits]
  | cons p ps ih =>
    simp only [planes,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight]
    unfold hits at ih ⊢
    cases h : T.testBit (p+x) <;>
      cases h1 : (planes T ps).one.testBit x <;>
      cases h2 : (planes T ps).two.testBit x <;>
      cases h3 : (planes T ps).three.testBit x <;>
      simp_all <;> omega

def pairSums : List Nat → List Nat
  | [] => []
  | a::as => (a::as).map (fun b => a+b) ++ pairSums as

theorem pair_witness (row : List Nat) (s : Nat) (hs : s∈pairSums row) :
    ∃a∈row,∃b∈row,s=a+b := by
  induction row with
  | nil => simp [pairSums] at hs
  | cons a row ih =>
    rcases List.mem_append.mp hs with here|later
    · obtain ⟨b,hb,eq⟩ := List.mem_map.mp here
      exact ⟨a,by simp,b,hb,eq.symm⟩
    · obtain ⟨b,hb,c,hc,eq⟩ := ih later
      exact ⟨b,List.mem_cons_of_mem _ hb,c,List.mem_cons_of_mem _ hc,eq⟩

abbrev covered (row : List Nat) (n : Nat) : Prop :=
  (planes (FrontierBitset.old3 row) (pairSums row)).three &&& (2^n-1)=2^n-1

theorem at_site (row : List Nat) (n x : Nat) (bound : x<n)
    (unique : (pairSums row).Nodup) (cover : covered row n) :
    ∃ss : List Nat,ss.Nodup ∧ 3≤ss.length ∧
      ∀s∈ss,∃a∈row,∃b∈row,∃c∈row,∃d∈row,∃e∈row,
        s=a+b ∧ x+s=c+d+e := by
  let T := FrontierBitset.old3 row
  let ps := pairSums row
  have mask : (2^n-1).testBit x=true := by simp [bound]
  have flag := congrArg (fun m : Nat => m.testBit x) cover
  change (((planes T ps).three &&& (2^n-1)).testBit x)=(2^n-1).testBit x at flag
  rw [Nat.testBit_and,mask] at flag
  have three := (semantics T x ps).2.2.mp (by simpa using flag)
  refine ⟨hits T x ps,?_,three,?_⟩
  · apply List.Nodup.sublist _ unique
    apply List.filter_sublist
  · intro s hs
    obtain ⟨pair,bit⟩ := List.mem_filter.mp hs
    obtain ⟨a,ha,b,hb,eq⟩ := pair_witness row s pair
    obtain ⟨c,hc,d,hd,e,he,sum⟩ := FrontierBitset.old3_witness row (s+x) bit
    exact ⟨a,ha,b,hb,c,hc,d,hd,e,he,eq,by omega⟩

end Erdos41.ThreeInsertionWitnesses
#print axioms Erdos41.ThreeInsertionWitnesses.semantics
#print axioms Erdos41.ThreeInsertionWitnesses.at_site
