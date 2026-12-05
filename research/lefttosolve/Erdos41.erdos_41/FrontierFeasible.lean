module
prelude
public import FrontierIndex

@[expose] public section
namespace Erdos41.FrontierFeasible

/-- An entry larger than every old three-term sum preserves the B₃ property. -/
theorem extend_above (r : List Nat) (s M x : Nat) (seed : s∈r)
    (hb : PrefixTransplant.B3 (fun a => a∈r)) (bound : ∀a∈r,a≤M)
    (far : 3*M<x) : PrefixTransplant.B3 (fun a => a∈x::r) := by
  apply (FrontierInsertionIff.insert_iff r x s seed hb (fun a ha => by
    have := bound a ha; omega)).mpr
  constructor
  · cases h : (FrontierBitset.blocked r).testBit x with
    | false => rfl
    | true =>
      obtain ⟨a,_,b,_,c,hc,d,hd,e,he,eq⟩ := FrontierBitset.blocked_witness r x h
      have := bound c hc; have := bound d hd; have := bound e he
      omega
  · cases h : (FrontierExactBitset.twiceMask r).testBit (2*x) with
    | false => rfl
    | true =>
      obtain ⟨a,_,h'⟩ := FrontierBitset.right_witness (FrontierBitset.old3 r) r (2*x) h
      obtain ⟨c,hc,d,hd,e,he,eq⟩ := FrontierBitset.old3_witness r (a+2*x) h'
      have := bound c hc; have := bound d hd; have := bound e he
      omega

/-- The normalized sequence 0,1,4,13,40,... . -/
def value : Nat → Nat
  | 0 => 0
  | n+1 => 3*value n+1

def row : Nat → List Nat
  | 0 => []
  | n+1 => value n :: row n

private theorem step (n : Nat) : value n<value (n+1) := by simp only [value]; omega

theorem strict (i j : Nat) (h : i<j) : value i<value j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i=j
    · exact e ▸ step j
    · exact Nat.lt_trans (ih (by omega)) (step j)

private theorem member (n a : Nat) : a∈row n ↔ ∃i, i<n ∧ value i=a := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    simp only [row,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨i,hi,he⟩)
      · exact ⟨n,Nat.lt_succ_self _,rfl⟩
      · exact ⟨i,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      by_cases eq : i=n
      · exact Or.inl (by subst i; exact he.symm)
      · exact Or.inr ⟨i,by omega,he⟩

private theorem row_bound (n : Nat) : ∀a∈row (n+1), a≤value n := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := (member _ _).mp ha
  by_cases h : i=n
  · simp [h]
  · exact Nat.le_of_lt (strict i n (by omega))

theorem valid (n : Nat) : PrefixTransplant.B3 (fun a => a∈row n) := by
  induction n with
  | zero =>
    intro l r hl _ hlen
    cases l with
    | nil => simp at hlen
    | cons a l => exact False.elim (by simpa [row] using hl a (by simp))
  | succ n ih =>
    cases n with
    | zero =>
      intro l r hl hr hls hrs _
      have left : l=List.replicate 3 0 := List.eq_replicate_iff.mpr
        ⟨hls,fun a ha => by simpa [value,row] using hl a ha⟩
      have right : r=List.replicate 3 0 := List.eq_replicate_iff.mpr
        ⟨hrs,fun a ha => by simpa [value,row] using hr a ha⟩
      rw [left,right]
    | succ m =>
      exact extend_above _ (value m) (value m) (value (m+1)) (by simp [row]) ih
        (row_bound m) (by simp [value])

theorem value_bound (n : Nat) : value n<3^n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [value,Nat.pow_succ]; omega

/-- A computable bound on an integer cubic coefficient for every finite rank.
This supplies an a priori finite search interval for the minimax coefficient. -/
theorem feasible (n : Nat) : FrontierIndex.ExistsRow (fun i => 3^n*i^3) n := by
  have cap (i : Fin n) : value i.val≤3^n*(i.val+1)^3 := by
    have base := Nat.le_trans (Nat.le_of_lt (value_bound i.val))
      (Nat.pow_le_pow_right (by decide : 0<3) (Nat.le_of_lt i.isLt))
    exact Nat.le_trans base (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  let f : (i : Fin n) → Fin (3^n*(i.val+1)^3+1) := fun i => ⟨value i.val,Nat.lt_succ_of_le (cap i)⟩
  refine ⟨f,fun i j h => strict _ _ h,?_⟩
  have inside (x : Nat) (h : ∃i, (f i).val=x) : x∈row n := by
    obtain ⟨i,he⟩ := h
    exact (member _ _).mpr ⟨i.val,i.isLt,he⟩
  intro l r hl hr
  exact valid n l r (fun a ha => inside a (hl a ha)) (fun a ha => inside a (hr a ha))

end Erdos41.FrontierFeasible
#print axioms Erdos41.FrontierFeasible.valid
#print axioms Erdos41.FrontierFeasible.feasible
