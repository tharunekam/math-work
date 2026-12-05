import UnitHints
import Init.Data.Array.Lemmas

namespace Green14Unit

def tautology : Clause := [⟨0,false⟩,⟨0,true⟩]

theorem tautology_true (b : Nat → Bool) : TrueClause b tautology := by
  cases e : b 0
  · exact ⟨⟨0,false⟩, by simp [tautology], e⟩
  · exact ⟨⟨0,true⟩, by simp [tautology], e⟩

def Pick (pool : Array Clause) (i : Nat) : Clause :=
  if h : i < pool.size then pool[i] else tautology

def ValidPool (b : Nat → Bool) (pool : Array Clause) : Prop :=
  ∀ cl ∈ pool, TrueClause b cl

theorem pick_true {b : Nat → Bool} {pool : Array Clause} (good : ValidPool b pool) (i : Nat) :
    TrueClause b (Pick pool i) := by
  by_cases h : i < pool.size
  · exact (show TrueClause b (Pick pool i) from by
      rw [Pick,dif_pos h]
      exact good _ (Array.getElem_mem h))
  · rw [Pick,dif_neg h]
    exact tautology_true b

structure Entry where
  claim : Clause
  unitHints : List (Nat × Literal)
  conflict : Nat

def assemble (pool : Array Clause) (conflict : Nat) : List (Nat × Literal) → Hints
  | [] => .conflict (Pick pool conflict)
  | (idx,l) :: hs => .unit (Pick pool idx) l (assemble pool conflict hs)

theorem assemble_supported {b : Nat → Bool} {pool : Array Clause} (good : ValidPool b pool)
    (conflict : Nat) (hs : List (Nat × Literal)) : (assemble pool conflict hs).Supported b := by
  induction hs with
  | nil => exact pick_true good conflict
  | cons h hs ih => exact ⟨pick_true good h.1, ih⟩

def archive (pool : Array Clause) : List Entry → Bool
  | [] => false
  | e :: es => (assemble pool e.conflict e.unitHints).check (e.claim.map Literal.flip) &&
      (if e.claim.isEmpty then true else archive (pool.push e.claim) es)

theorem archive_reject {b : Nat → Bool} {pool : Array Clause} (good : ValidPool b pool)
    (es : List Entry) (passed : archive pool es = true) : False := by
  induction es generalizing pool with
  | nil => cases passed
  | cons e es ih =>
    simp only [archive,Bool.and_eq_true] at passed
    have yes := learned e.claim _ (assemble_supported good e.conflict e.unitHints) passed.1
    cases eq : e.claim with
    | nil =>
      obtain ⟨q,h,_⟩ := yes
      simp [eq] at h
    | cons l ls =>
      apply ih (pool := pool.push e.claim) _ (by simpa [eq] using passed.2)
      intro cl mem
      rcases Array.mem_push.mp mem with old | last
      · exact good cl old
      · exact last ▸ yes

#print axioms archive_reject
end Green14Unit
