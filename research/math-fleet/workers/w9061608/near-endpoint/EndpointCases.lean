import GraphAudit

/-! Disjoint endpoint-chord cases, with graph witnesses and explicit case assumptions. -/
namespace W9061608.GraphResolution.EndpointCases
open SimpleGraph W402.LongestPath W402.LongestPath.Fixed ExtendedGeometry

def Pattern (σ : Nat → Bool) : List Nat → Nat → Prop
  | [], k => k = 0
  | x :: _, 0 => σ x = true
  | x :: xs, k+1 => σ x = false ∧ Pattern σ xs k

def units : List Nat → Nat → List Literal
  | [], _ => []
  | x :: _, 0 => [⟨x,true⟩]
  | x :: xs, k+1 => ⟨x,false⟩ :: units xs k

theorem exists_pattern (σ : Nat → Bool) (xs : List Nat) :
    ∃ k, k ≤ xs.length ∧ Pattern σ xs k := by
  induction xs with
  | nil => exact ⟨0,Nat.zero_le _,rfl⟩
  | cons x xs ih =>
    cases hx : σ x with
    | true => exact ⟨0,Nat.zero_le _,hx⟩
    | false =>
      obtain ⟨k,le,tail⟩ := ih
      exact ⟨k+1,Nat.succ_le_succ le,hx,tail⟩

theorem units_true (σ : Nat → Bool) (xs : List Nat) (k : Nat) (chosen : Pattern σ xs k) :
    ∀ l ∈ units xs k,Holds σ l := by
  induction xs generalizing k with
  | nil => intro l mem; simp [units] at mem
  | cons x xs ih =>
    cases k with
    | zero =>
      intro l mem
      have same : l = ⟨x,true⟩ := by simpa only [units,List.mem_singleton] using mem
      subst l
      exact chosen
    | succ k =>
      obtain ⟨hx,tail⟩ := chosen
      intro l mem
      rcases List.mem_cons.mp mem with same | rest
      · subst l
        exact hx
      · exact ih k tail l rest

inductive Justification (n : Nat) where
  | graph (r : Reason n)
  | assumption (l : Literal)

def Justification.check {n : Nat} (chosen : List Literal) (f : Data) : Justification n → Bool
  | .graph r => r.check f
  | .assumption l => decide (l ∈ chosen ∧ l ∈ f.clause)

def NoBranch (n : Nat) (decode : Nat → Feature) (xs : List Nat) (k : Nat) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (real : (pathDiagram n).Real G.Adj (fun v => G.degree v)) (z : V) {a b : V},
    LocalHypotheses G a b → (∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ n) →
    ¬ Pattern (fun i => observe G real z (decode i)) xs k

theorem branch_from_blocks {n : Nat} (decode : Nat → Feature) (xs : List Nat) (k : Nat)
    (db : Nat → Clause) (steps : Nat → List Masks.Step) (why : Nat → Justification n) (base stop : Nat)
    (empty : Masks.pack (db stop) = ⟨0,0⟩)
    (valid : Masks.RangeTrue (fun i => (why i).check (units xs k) ⟨decode,db i⟩) 0 base)
    (derived : Masks.RangeTrue (fun i => Masks.checkRow (fun j => Masks.pack (db j)) i (steps i)) base (stop+1)) :
    NoBranch n decode xs k := by
  intro V _ G _ real z a b rules maximal chosen
  let σ := fun i => observe G real z (decode i)
  apply Masks.refutation (fun i => Masks.pack (db i)) steps base stop empty _ σ
  · intro i lo hi
    exact derived i lo (by omega)
  · intro i small
    apply Masks.pack_sound
    have checked := valid i (Nat.zero_le _) small
    cases h : why i with
    | graph r =>
      rw [h] at checked
      exact reason_sound G real z rules maximal ⟨decode,db i⟩ r checked
    | assumption l =>
      rw [h] at checked
      obtain ⟨assumed,member⟩ := of_decide_eq_true checked
      exact ⟨l,member,units_true σ xs k chosen l assumed⟩

theorem combine {n : Nat} (decode : Nat → Feature) (xs : List Nat)
    (casesClosed : ∀ k, k ≤ xs.length → NoBranch n decode xs k) : LongestObstruction n := by
  intro V _ G _ real z a b rules maximal
  obtain ⟨k,bound,chosen⟩ := exists_pattern (fun i => observe G real z (decode i)) xs
  exact casesClosed k bound G real z rules maximal chosen

end W9061608.GraphResolution.EndpointCases
