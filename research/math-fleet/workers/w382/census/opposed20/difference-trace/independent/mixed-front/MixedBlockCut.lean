import OpposedDifferencePacking

namespace Erdos142Interval90.MixedBlockCut
open Erdos142Interval90.OpposedDifferences

set_option maxHeartbeats 0
set_option maxRecDepth 65536

abbrev Row := Nat × Nat

def positions (r : Row) : List Nat :=
  [r.1,r.1+r.2,r.1+2*r.2,r.1+3*r.2]

def included (w : Nat) (ps : List Nat) : Prop :=
  ∀ p ∈ ps, w.testBit p = true

def conflict (rows : List Row) (sites : List Nat) : Bool :=
  rows.any fun r => decide (0 < r.2 ∧ r.1+3*r.2 < 90) &&
    (positions r).all (fun x => sites.contains x)

private theorem conflict_false {w : Nat} (free : ∀ a d, ¬Window w a d)
    {sites : List Nat} (inside : included w sites) (rows : List Row) :
    conflict rows sites = false := by
  cases h : conflict rows sites with
  | false => rfl
  | true =>
    obtain ⟨⟨a,d⟩,_,hit⟩ := List.any_eq_true.mp h
    have both := Bool.and_eq_true_iff.mp hit
    have room : 0 < d ∧ a+3*d < 90 := of_decide_eq_true both.1
    apply False.elim
    apply free a d
    refine ⟨room.1,room.2,List.all_eq_true.mpr ?_⟩
    intro p hp
    exact inside p (List.contains_iff_mem.mp (List.all_eq_true.mp both.2 p hp))

def canPick (forbidden : List Nat) (localRows : List Row) :
    List Nat → Nat → List Nat → Bool
  | [], k, _ => decide (k = 0)
  | _ :: _, 0, _ => true
  | p :: ps, k+1, picked =>
    if k+1 ≤ (p::ps).length then
      canPick forbidden localRows ps (k+1) picked ||
        (!forbidden.contains p && !conflict localRows (p::picked) &&
          canPick forbidden localRows ps k (p::picked))
    else false

private theorem included_cons {w p : Nat} {ps : List Nat}
    (hit : w.testBit p = true) (rest : included w ps) : included w (p::ps) := by
  intro x hx
  rcases List.mem_cons.mp hx with h | h
  · simpa only [h] using hit
  · exact rest x h

private theorem count_slots_le (f : Nat → Bool) (ps : List Nat) : ps.countP f ≤ ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih => cases h : f p <;> simp [List.countP_cons,h] <;> omega

private theorem canPick_sound {w : Nat} (free : ∀ a d, ¬Window w a d)
    {forbidden : List Nat} (absent : ∀ p ∈ forbidden, w.testBit p = false)
    (localRows : List Row) (ps : List Nat) (k : Nat) (picked : List Nat)
    (inside : included w picked) (enough : k ≤ ps.countP w.testBit) :
    canPick forbidden localRows ps k picked = true := by
  induction ps generalizing k picked with
  | nil =>
    have eq : k = 0 := by simpa using enough
    subst k
    rfl
  | cons p ps ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have fits := Nat.le_trans enough (count_slots_le w.testBit (p::ps))
      cases hp : w.testBit p with
      | false =>
        have e : k+1 ≤ ps.countP w.testBit := by simpa [List.countP_cons,hp] using enough
        have x := ih (k+1) picked inside e
        simp [canPick,fits,x]
      | true =>
        have e : k ≤ ps.countP w.testBit := by simpa [List.countP_cons,hp] using enough
        have kept := included_cons hp inside
        have clear := conflict_false free kept localRows
        have f : forbidden.contains p = false := by
          cases b : forbidden.contains p with
          | false => rfl
          | true =>
            have h := absent p (List.contains_iff_mem.mp b)
            exact False.elim (Bool.noConfusion (h.symm.trans hp))
        have x := ih k (p::picked) kept e
        simp [canPick,fits,f,clear,x]

structure Block where
  slots : List Nat
  forbidden : List Nat
  unitRows : List Row
  localRows : List Row
  limit : Nat

def Block.validWith (seed missing : List Nat) (b : Block) : Bool :=
  b.forbidden.all (fun p => missing.contains p || conflict b.unitRows (p::seed)) &&
    !canPick b.forbidden b.localRows b.slots (b.limit+1) []

theorem block_bound_with {w : Nat} (free : ∀ a d, ¬Window w a d)
    {seed missing : List Nat} (known : included w seed)
    (empty : ∀ p ∈ missing, w.testBit p = false) (b : Block) (check : b.validWith seed missing = true) :
    b.slots.countP w.testBit ≤ b.limit := by
  have both := Bool.and_eq_true_iff.mp check
  have absent (p : Nat) (hp : p ∈ b.forbidden) : w.testBit p = false := by
    cases site : w.testBit p with
    | false => rfl
    | true =>
      have contradict := conflict_false free (included_cons site known) b.unitRows
      have hit := List.all_eq_true.mp both.1 p hp
      cases e : missing.contains p with
      | false =>
        have witness : conflict b.unitRows (p::seed) = true := by simpa [e] using hit
        exact False.elim (Bool.noConfusion (contradict.symm.trans witness))
      | true =>
        exact False.elim (Bool.noConfusion ((empty p (List.contains_iff_mem.mp e)).symm.trans site))
  by_contra tooMany
  have succeeds := canPick_sound free absent b.localRows b.slots (b.limit+1) []
    (by intro p h; simp at h) (by omega)
  simpa [succeeds] using both.2

def Block.valid (seed : List Nat) (b : Block) : Bool := b.validWith seed []

theorem block_bound {w : Nat} (free : ∀ a d, ¬Window w a d) {seed : List Nat}
    (known : included w seed) (b : Block) (check : b.valid seed = true) :
    b.slots.countP w.testBit ≤ b.limit :=
  block_bound_with free known (missing := []) (by intro p h; simp at h) b check

theorem paired_bound {w : Nat} (free : ∀ a d, ¬Window w a d)
    {seed : List Nat} (known : included w seed) (n f : Block)
    (partition : n.slots ++ f.slots = (List.range 45).map (fun i => 45+i))
    (nearOK : n.valid seed = true) (farOK : f.valid seed = true) :
    rightCount w ≤ n.limit+f.limit := by
  have a := block_bound free known n nearOK
  have b := block_bound free known f farOK
  have sum : rightCount w = n.slots.countP w.testBit + f.slots.countP w.testBit := by
    calc
      rightCount w = ((List.range 45).map (fun i => 45+i)).countP w.testBit := by
        simpa only [rightCount,List.countP_map]
      _ = n.slots.countP w.testBit + f.slots.countP w.testBit := by
        rw [← partition,List.countP_append]
  omega

#print axioms block_bound
#print axioms paired_bound

end Erdos142Interval90.MixedBlockCut
