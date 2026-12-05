module
prelude
public import FrontierCanonicalPath
public import FrontierLimitPath

@[expose] public section
namespace Erdos41.FrontierMaximalPath

private theorem follows (d : Nat → Nat) (k depth : Nat) (r : List Nat) (f : Nat → Nat)
    (above : ∀a∈r,a<f 0) (strict : ∀i j,i<j → f i<f j)
    (cap : ∀i,f i≤d (depth+i+1)) :
    RootedFrontier.Follows d depth r (List.ofFn (fun i : Fin k => f i.val)) := by
  induction k generalizing depth r f with
  | zero => simp [RootedFrontier.Follows]
  | succ k ih =>
    rw [List.ofFn_succ]
    refine ⟨above,by simpa using cap 0,?_⟩
    change RootedFrontier.Follows d (depth+1) (f 0::r)
      (List.ofFn (fun i : Fin k => f (i.val+1)))
    apply ih (depth+1) (f 0::r) (fun i => f (i+1))
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact strict 0 1 (by decide)
      · exact Nat.lt_trans (above a ha) (strict 0 1 (by decide))
    · intro i j lt
      exact strict (i+1) (j+1) (by omega)
    · intro i
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using cap (i+1)

/-- A supported infinite tail with the right deadlines preserves every
finite-horizon viability test at its given prefix. -/
theorem tail_viable {P : Nat → Prop} (hp : PrefixTransplant.B3 P)
    (d : Nat → Nat) (depth : Nat) (r : List Nat) (f : Nat → Nat)
    (old : PrefixTransplant.Supported P r) (points : ∀i,P (f i))
    (above : ∀a∈r,a<f 0) (strict : ∀i j,i<j → f i<f j)
    (cap : ∀i,f i≤d (depth+i+1)) : FrontierViability.Viable d depth r := by
  intro k
  cases bit : FrontierCandidates.empty d k depth r with
  | false => rfl
  | true =>
    apply False.elim
    let xs := List.ofFn (fun i : Fin k => f i.val)
    have sub : PrefixTransplant.Supported P xs := by
      intro a ha
      obtain ⟨i,eq⟩ := List.mem_ofFn.mp ha
      exact eq ▸ points i.val
    exact FrontierCandidates.refutes hp d k depth r xs bit old sub (by simp [xs])
      (follows d k depth r f above strict cap)

private theorem prior {d : Nat → Nat} (s : FrontierCanonicalPath.Node d) (empty : s.row=[])
    (i a : Nat) (h : a∈(FrontierCanonicalPath.orbit s i).row) :
    ∃j,j<i ∧ FrontierCanonicalPath.seq s j=a := by
  induction i with
  | zero => simp [FrontierCanonicalPath.orbit,empty] at h
  | succ i ih =>
    change a∈FrontierCanonicalPath.seq s i::(FrontierCanonicalPath.orbit s i).row at h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨i,Nat.lt_succ_self _,rfl⟩
    · obtain ⟨j,lt,eq⟩ := ih h
      exact ⟨j,by omega,eq⟩

/-- For a nondecreasing deadline every omitted point produces a B₃
collision with the very same canonical infinite sequence. -/
theorem maximal {d : Nat → Nat} (monotone : ∀i j,i≤j → d i≤d j)
    (s : FrontierCanonicalPath.Node d) (empty : s.row=[]) (x : Nat)
    (missing : ¬∃i,FrontierCanonicalPath.seq s i=x) :
    ¬PrefixTransplant.B3 (fun a => a=x ∨ ∃i,FrontierCanonicalPath.seq s i=a) := by
  intro inserted
  let f := FrontierCanonicalPath.seq s
  obtain ⟨strict,cap,_⟩ := FrontierCanonicalPath.infinite s
  have lower (j : Nat) : j≤f j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => have inc : f j<f (j+1) := strict _ _ (by omega); omega
  have existsIdx : ∃i,x<f i := ⟨x+1,by have e := lower (x+1); omega⟩
  obtain ⟨i,large,first⟩ := FrontierViability.minimum existsIdx
  let r := (FrontierCanonicalPath.orbit s i).row
  have before (a : Nat) (ha : a∈r) : a<x := by
    obtain ⟨j,ji,eq⟩ := prior s empty i a ha
    have neq : a≠x := fun same => missing ⟨j,eq.trans same⟩
    have notLarge : ¬x<a := fun gt => Nat.not_le_of_lt ji (first j (by change x<FrontierCanonicalPath.seq s j; rw [eq]; exact gt))
    omega
  let P := fun a => a=x ∨ ∃j,f j=a
  have old (a : Nat) (ha : a∈x::r) : P a := by
    rcases List.mem_cons.mp ha with rfl|ha
    · exact Or.inl rfl
    · obtain ⟨j,_,eq⟩ := prior s empty i a ha
      exact Or.inr ⟨j,eq⟩
  have eligible : FrontierViability.Eligible d (s.depth+i) r x := by
    refine ⟨before,Nat.le_trans (Nat.le_of_lt large) (cap i),?_⟩
    exact fun u v hu hv => inserted u v (fun z hz => old z (hu z hz)) (fun z hz => old z (hv z hz))
  have alive : FrontierViability.Viable d (s.depth+i+1) (x::r) := by
    apply tail_viable (P:=P) inserted d _ (x::r) (fun j => f (i+j)) old
    · intro j
      exact Or.inr ⟨i+j,rfl⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact large
      · exact Nat.lt_trans (before a ha) large
    · intro j k lt
      exact strict _ _ (by omega)
    · intro j
      exact Nat.le_trans (cap (i+j)) (monotone _ _ (by omega))
  exact Nat.not_le_of_lt large (FrontierCanonicalPath.least_next s i x eligible alive)

end Erdos41.FrontierMaximalPath
#print axioms Erdos41.FrontierMaximalPath.tail_viable
#print axioms Erdos41.FrontierMaximalPath.maximal
