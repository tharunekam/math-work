import Std.Sat.CNF

namespace FleetHelpers.CardinalityCNF

open Std.Sat

def tally (a : Nat → Bool) : List Nat → Nat
  | [] => 0
  | i :: xs => (if a i then 1 else 0) + tally a xs

/-- Counter variables name a threshold in a specified sublist of inputs. -/
inductive Wire where
  | bit (i : Nat)
  | threshold (xs : List Nat) (k : Nat)
  deriving DecidableEq, Repr, Inhabited

def value (a : Nat → Bool) : Wire → Bool
  | .bit i => a i
  | .threshold xs k => decide (k ≤ tally a xs)

/-- Each axiom defines a counter output on the empty list or on one more input. -/
inductive Gate where
  | zero (xs : List Nat)
  | empty (k : Nat)
  | step (i : Nat) (xs : List Nat) (k : Nat)
  deriving DecidableEq, Repr

def gateClauses : Gate → List (CNF.Clause Wire)
  | .zero xs => [[(.threshold xs 0, true)]]
  | .empty k => [[(.threshold [] (k+1), false)]]
  | .step i xs k =>
    let y := Wire.threshold (i::xs) (k+1)
    let s := Wire.threshold xs (k+1)
    let t := Wire.threshold xs k
    let x := Wire.bit i
    [[(s,false),(y,true)], [(x,false),(t,false),(y,true)],
     [(y,false),(s,true),(x,true)], [(y,false),(s,true),(t,true)]]

theorem gate_sound (a : Nat → Bool) (g : Gate) :
    ∀ c ∈ gateClauses g, c.eval (value a) = true := by
  cases g with
  | zero xs => simp [gateClauses, CNF.Clause.eval, value]
  | empty k => simp [gateClauses, CNF.Clause.eval, value, tally]
  | step i xs k =>
    intro c hc
    simp only [gateClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      cases hi : a i <;> by_cases h₁ : k+1 ≤ tally a xs <;> by_cases h₂ : k ≤ tally a xs <;>
      simp_all [CNF.Clause.eval, value, tally] <;> omega

inductive Requirement where
  | someMissing (xs : List Nat)
  | atLeast (xs : List Nat) (k : Nat)
  | atMost (xs : List Nat) (k : Nat)
  deriving DecidableEq, Repr

def Satisfies (a : Nat → Bool) : Requirement → Prop
  | .someMissing xs => ∃ i ∈ xs, a i = false
  | .atLeast xs k => k ≤ tally a xs
  | .atMost xs k => tally a xs ≤ k

def requirementClause : Requirement → CNF.Clause Wire
  | .someMissing xs => xs.map (fun i => (.bit i, false))
  | .atLeast xs k => [(.threshold xs k,true)]
  | .atMost xs k => [(.threshold xs (k+1),false)]

theorem requirement_sound (a : Nat → Bool) (r : Requirement) (h : Satisfies a r) :
    (requirementClause r).eval (value a) = true := by
  cases r with
  | someMissing xs =>
    obtain ⟨i,hi,hb⟩ := h
    apply List.any_eq_true.mpr
    exact ⟨(.bit i,false),List.mem_map.mpr ⟨i,hi,rfl⟩,by simp [value,hb]⟩
  | atLeast xs k => simpa [Satisfies,requirementClause,CNF.Clause.eval,value] using h
  | atMost xs k =>
    have hn : ¬ k+1 ≤ tally a xs := by change tally a xs ≤ k at h; omega
    simp [requirementClause,CNF.Clause.eval,value,hn]

def formula (gates : List Gate) (rs : List Requirement) : CNF Wire :=
  ⟨((gates.flatMap gateClauses) ++ rs.map requirementClause).toArray⟩

theorem formula_sound (a : Nat → Bool) (gates : List Gate) (rs : List Requirement)
    (h : ∀ r ∈ rs, Satisfies a r) : (formula gates rs).Sat (value a) := by
  change (((gates.flatMap gateClauses) ++ rs.map requirementClause).toArray.all _) = true
  rw [List.all_toArray, List.all_eq_true]
  intro c hl
  rcases List.mem_append.mp hl with left | right
  · obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp left
    exact gate_sound a g c hg
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp right
    exact requirement_sound a r (h r hr)

/-- Renaming the variables of an unsatisfiable numerical CNF into the
input and threshold dictionary lets its certificate rule out the requirements. -/
theorem impossible (indexed : CNF Nat) (decode : Nat → Wire)
    (gates : List Gate) (rs : List Requirement)
    (shape : indexed.relabel decode = formula gates rs)
    (refuted : indexed.Unsat) (a : Nat → Bool)
    (h : ∀ r ∈ rs, Satisfies a r) : False := by
  have no := CNF.unsat_relabel decode refuted
  rw [shape] at no
  have yes := formula_sound a gates rs h
  have neg := no (value a)
  change (formula gates rs).eval (value a) = true at yes
  simp_all

#print axioms gate_sound
#print axioms impossible
end FleetHelpers.CardinalityCNF
