module
prelude
public import FrontierCandidates

@[expose] public section
namespace Erdos41.FrontierHorizon

/-- An empty rooted frontier stays empty when more coordinates are required. -/
theorem extend (d : Nat → Nat) (k extra depth : Nat) (r : List Nat)
    (dead : FrontierCandidates.empty d k depth r=true) :
    FrontierCandidates.empty d (k+extra) depth r=true := by
  induction k generalizing depth r with
  | zero => simp [FrontierCandidates.empty] at dead
  | succ k ih =>
    rw [Nat.succ_add]
    apply FrontierSplitting.mono
      (fun x => (FrontierExactBitset.twiceMask r).testBit (2*x) ||
        FrontierCandidates.empty d k (depth+1) (x::r)) _ _ _ _ _ dead
    intro x hx
    cases bit : (FrontierExactBitset.twiceMask r).testBit (2*x) with
    | true => simp
    | false =>
      have h := ih (depth+1) (x::r) (by simpa [bit] using hx)
      simpa [bit] using h

theorem monotone (d : Nat → Nat) {k m : Nat} (le : k≤m) (depth : Nat) (r : List Nat)
    (dead : FrontierCandidates.empty d k depth r=true) :
    FrontierCandidates.empty d m depth r=true := by
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
  exact extend d k extra depth r dead

/-- Separate certificates may choose different horizons for different
candidate children. Their maximum provides one uniform parent horizon. -/
theorem recombine (d : Nat → Nat) (depth : Nat) (r kids : List Nat)
    (cover : FrontierSearch.allBits
      (fun x => (FrontierExactBitset.twiceMask r).testBit (2*x) || kids.contains x)
      ((d (depth+1)).log2+1) 0 (FrontierSearch.available FrontierBitset.blocked (d (depth+1)) r)=true)
    (each : ∀x∈kids, ∃ k, FrontierCandidates.empty d k (depth+1) (x::r)=true) :
    ∃n, FrontierCandidates.empty d n depth r=true := by
  have uniform : ∀ ys : List Nat, (∀x∈ys, ∃k, FrontierCandidates.empty d k (depth+1) (x::r)=true) →
      ∃k, ∀x∈ys, FrontierCandidates.empty d k (depth+1) (x::r)=true := by
    intro ys
    induction ys with
    | nil => exact fun _ => ⟨0,by simp⟩
    | cons x xs ih =>
      intro h
      obtain ⟨a,ha⟩ := h x (by simp)
      obtain ⟨b,hb⟩ := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      refine ⟨max a b,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact monotone d (Nat.le_max_left _ _) _ _ ha
      · exact monotone d (Nat.le_max_right _ _) _ _ (hb y hy)
  obtain ⟨k,hk⟩ := uniform kids each
  exact ⟨k+1,FrontierCandidates.children_empty d k depth r kids cover (List.all_eq_true.mpr hk)⟩

/-- A surviving admissible child of a finitely refuted parent has its own
finite refutation, with exactly one fewer required coordinate. -/
theorem child (d : Nat → Nat) (k depth : Nat) (r : List Nat) (x : Nat)
    (above : ∀a∈r,a<x) (cap : x≤d (depth+1))
    (one : (FrontierBitset.blocked r).testBit x=false)
    (two : (FrontierExactBitset.twiceMask r).testBit (2*x)=false)
    (dead : FrontierCandidates.empty d (k+1) depth r=true) :
    FrontierCandidates.empty d k (depth+1) (x::r)=true := by
  have check := FrontierSearch.at_bit
    (fun y => (FrontierExactBitset.twiceMask r).testBit (2*y) ||
      FrontierCandidates.empty d k (depth+1) (y::r))
    ((d (depth+1)).log2+1) 0 _ x (Nat.lt_of_le_of_lt cap Nat.lt_log2_self)
    (FrontierSearch.available_hit _ _ r x cap above one) dead
  simpa [two] using check

end Erdos41.FrontierHorizon
#print axioms Erdos41.FrontierHorizon.extend
#print axioms Erdos41.FrontierHorizon.recombine
#print axioms Erdos41.FrontierHorizon.child
