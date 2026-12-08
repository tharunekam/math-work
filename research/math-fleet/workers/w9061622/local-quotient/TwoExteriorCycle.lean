module

public import Init

public section

namespace Erdos552.TwoExterior

/-- Multiplicities of one exterior vertex in two four-cycle components.
The three possible counts are zero, a singleton, and an opposite pair. -/
abbrev Column := Fin 3 × Fin 3

def overlap : List Column → Nat
  | [] => 0
  | c :: cs => c.1.val * c.2.val + overlap cs

def leftNorm : List Column → Nat
  | [] => 0
  | c :: cs => c.1.val * c.1.val + leftNorm cs

def rightNorm : List Column → Nat
  | [] => 0
  | c :: cs => c.2.val * c.2.val + rightNorm cs

private theorem pointwise : ∀ a b : Fin 3,
    2 * (a.val * b.val) ≤ a.val * a.val + b.val * b.val ∧
    (2 * (a.val * b.val) = a.val * a.val + b.val * b.val → a = b) := by
  decide

/-- The elementary squared-distance bound, including its equality case. -/
theorem overlap_bound (columns : List Column) :
    2 * overlap columns ≤ leftNorm columns + rightNorm columns ∧
    (2 * overlap columns = leftNorm columns + rightNorm columns →
      ∀ c ∈ columns, c.1 = c.2) := by
  induction columns with
  | nil => simp [overlap, leftNorm, rightNorm]
  | cons ab t ih =>
    obtain ⟨hp, he⟩ := pointwise ab.1 ab.2
    have h₁ : overlap (ab :: t) = ab.1.val * ab.2.val + overlap t := rfl
    have h₂ : leftNorm (ab :: t) = ab.1.val * ab.1.val + leftNorm t := rfl
    have h₃ : rightNorm (ab :: t) = ab.2.val * ab.2.val + rightNorm t := rfl
    rw [h₁, h₂, h₃]
    obtain ⟨ht, hte⟩ := ih
    constructor
    · omega
    · intro h c hc
      rcases List.mem_cons.mp hc with hhead | htail
      · subst c
        exact he (by omega)
      · exact hte (by omega) c htail

/-- When both components expose two hubs and four singletons, the sum of
squared exterior multiplicities is 12 on either side. For nonadjacent
components the exact two-walk count then prohibits quotient codegree zero,
and codegree one forces equal exterior neighborhoods with multiplicity. -/
theorem nonadjacent_codegree (columns : List Column) (c : Nat)
    (hl : leftNorm columns = 12) (hr : rightNorm columns = 12)
    (walks : 16 = 4*c + overlap columns) :
    1 ≤ c ∧ (c = 1 → ∀ x ∈ columns, x.1 = x.2) := by
  obtain ⟨h, he⟩ := overlap_bound columns
  constructor
  · omega
  · intro hc
    exact he (by omega)

/-- A common singleton has one neighbor in each component with the same
exterior multiplicities. That neighbor also sees one of the same two hubs.
No three components can use different common neighbors per hub. -/
theorem no_three_equal_footprints (h₀ h₁ h₂ : Bool)
    (h01 : h₀ ≠ h₁) (h02 : h₀ ≠ h₂) (h12 : h₁ ≠ h₂) : False := by
  cases h₀ <;> cases h₁ <;> cases h₂ <;> simp_all

/-- For each opposite pair, a vertex outside the quotient neighborhood must
see either its hub or both of its singleton witnesses. The four signatures
index the two choices. -/
def sharedOnPair (left right : Bool) : Nat :=
  if left = right then (if left then 2 else 1) else 0

def shared (u v : Fin 4) : Nat :=
  sharedOnPair (u.val ≥ 2) (v.val ≥ 2) +
    sharedOnPair (u.val % 2 = 1) (v.val % 2 = 1)

private theorem four_signatures : ∀ a b c d : Fin 4,
    ¬ (shared a b ≤ 1 ∧ shared a c ≤ 1 ∧ shared a d ≤ 1 ∧
       shared b c ≤ 1 ∧ shared b d ≤ 1 ∧ shared c d ≤ 1) := by
  decide

/-- A C4-free local covering admits at most three different exterior
vertices silent throughout the component's closed quotient neighborhood. -/
theorem no_four_silent {V : Type} (signature : V → Fin 4)
    (codegree : ∀ a b : V, a ≠ b → shared (signature a) (signature b) ≤ 1)
    (a b c d : V) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False :=
  four_signatures (signature a) (signature b) (signature c) (signature d)
    ⟨codegree a b hab, codegree a c hac, codegree a d had,
     codegree b c hbc, codegree b d hbd, codegree c d hcd⟩

/-- Number of nonneighbors joined by a unique quotient two-walk. -/
def exceptions : List Nat → Nat
  | [] => 0
  | c :: cs => (if c = 1 then 1 else 0) + exceptions cs

private theorem total_codegree (cs : List Nat) (positive : ∀ c ∈ cs, 1 ≤ c) :
    2 * cs.length ≤ cs.sum + exceptions cs := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    have hc := positive c (List.mem_cons_self ..)
    have ht := ih (fun k hk => positive k (List.mem_cons_of_mem c hk))
    simp only [List.length_cons, List.sum_cons, exceptions]
    by_cases h : c = 1 <;> simp [h] <;> omega

/-- Summing quotient codegrees over the nonneighbors of one vertex gives
this bound on the order p of an even q-regular quotient. -/
theorem quotient_order (p q k : Nat) (cs : List Nat)
    (order : p = 1 + q + cs.length) (evenDegree : q = 2*k)
    (positive : ∀ c ∈ cs, 1 ≤ c) (matching : exceptions cs ≤ 1)
    (walks : cs.sum ≤ q*(q-1)) : 2*p ≤ q*(q+1)+2 := by
  have lower := total_codegree cs positive
  have evenWalks : q*(q-1) = 2*(k*(q-1)) := by
    calc q*(q-1) = (2*k)*(q-1) := congrArg (fun t => t*(q-1)) evenDegree
         _ = _ := Nat.mul_assoc ..
  have shift : q*(q+1) = q*(q-1) + 2*q := by
    cases q with
    | zero => rfl
    | succ a =>
      have h : a+1+1 = (a+1-1)+2 := by omega
      calc (a+1)*(a+1+1) = (a+1)*((a+1-1)+2) := congrArg (fun t => (a+1)*t) h
           _ = _ := by rw [Nat.mul_add, Nat.mul_comm (a+1) 2]
  omega

end Erdos552.TwoExterior

#print axioms Erdos552.TwoExterior.overlap_bound
#print axioms Erdos552.TwoExterior.nonadjacent_codegree
#print axioms Erdos552.TwoExterior.no_three_equal_footprints
#print axioms Erdos552.TwoExterior.no_four_silent

#print axioms Erdos552.TwoExterior.quotient_order
