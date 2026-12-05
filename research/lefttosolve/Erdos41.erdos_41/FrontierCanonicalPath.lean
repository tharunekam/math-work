module
prelude
public import FrontierViability

@[expose] public section
namespace Erdos41.FrontierCanonicalPath

/-- The current row is written in reverse order and its search survives
every finite horizon. -/
structure Node (d : Nat → Nat) where
  depth : Nat
  row : List Nat
  ordered : row.Pairwise (· > ·)
  b3 : PrefixTransplant.B3 (fun a => a∈row)
  viable : FrontierViability.Viable d depth row

noncomputable def value {d : Nat → Nat} (s : Node d) : Nat :=
  FrontierViability.least d s.depth s.row s.ordered s.b3 s.viable

theorem spec {d : Nat → Nat} (s : Node d) :
    FrontierViability.Eligible d s.depth s.row (value s) ∧
    FrontierViability.Viable d (s.depth+1) (value s::s.row) ∧
    ∀y, FrontierViability.Eligible d s.depth s.row y →
      FrontierViability.Viable d (s.depth+1) (y::s.row) → value s≤y :=
  FrontierViability.least_spec d s.depth s.row s.ordered s.b3 s.viable

noncomputable def step {d : Nat → Nat} (s : Node d) : Node d where
  depth := s.depth+1
  row := value s::s.row
  ordered := List.pairwise_cons.mpr ⟨(spec s).1.1,s.ordered⟩
  b3 := (spec s).1.2.2
  viable := (spec s).2.1

noncomputable def orbit {d : Nat → Nat} (s : Node d) : Nat → Node d
  | 0 => s
  | k+1 => step (orbit s k)

noncomputable def seq {d : Nat → Nat} (s : Node d) (i : Nat) : Nat := value (orbit s i)

private theorem depth_eq {d : Nat → Nat} (s : Node d) (i : Nat) :
    (orbit s i).depth=s.depth+i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [orbit,step,ih,Nat.add_assoc]

private theorem old_mem {d : Nat → Nat} (s : Node d) (i extra a : Nat)
    (mem : a∈(orbit s i).row) : a∈(orbit s (i+extra)).row := by
  induction extra with
  | zero => exact mem
  | succ extra ih => exact List.mem_cons_of_mem _ ih

private theorem seen {d : Nat → Nat} (s : Node d) {i j : Nat} (lt : i<j) :
    seq s i∈(orbit s j).row := by
  have first : seq s i∈(orbit s (i+1)).row := List.mem_cons_self
  have inLast := old_mem s (i+1) (j-(i+1)) _ first
  simpa only [Nat.add_sub_of_le lt] using inLast

private theorem cover {d : Nat → Nat} (s : Node d) (l : List Nat)
    (supported : ∀a∈l, ∃i,seq s i=a) : ∃n,∀a∈l,a∈(orbit s n).row := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨i,e⟩ := supported a (by simp)
    obtain ⟨n,hn⟩ := ih (fun x hx => supported x (List.mem_cons_of_mem a hx))
    refine ⟨n+i+1,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · rw [← e]
      exact seen s (by omega)
    · simpa only [Nat.add_assoc] using old_mem s n (i+1) x (hn x h)

/-- Following the least viable child of an arbitrary viable rooted row gives
one infinite, strictly increasing B₃ sequence meeting all later deadlines. -/
theorem infinite {d : Nat → Nat} (s : Node d) :
    (∀i j,i<j → seq s i<seq s j) ∧
    (∀i,seq s i≤d (s.depth+i+1)) ∧
    PrefixTransplant.B3 (fun a => ∃i,seq s i=a) := by
  refine ⟨fun i j lt => (spec (orbit s j)).1.1 _ (seen s lt),?_,?_⟩
  · intro i
    simpa only [seq,depth_eq] using (spec (orbit s i)).1.2.1
  · intro u v hu hv
    obtain ⟨n,hn⟩ := cover s (u++v) (fun a ha => (List.mem_append.mp ha).elim (hu a) (hv a))
    exact (orbit s n).b3 u v (fun a ha => hn a (List.mem_append_left _ ha))
      (fun a ha => hn a (List.mem_append_right _ ha))

/-- The constructed next coordinate is least among all admissible choices
which permit arbitrarily long remaining prefixes. -/
theorem least_next {d : Nat → Nat} (s : Node d) (i x : Nat)
    (eligible : FrontierViability.Eligible d (s.depth+i) (orbit s i).row x)
    (viable : FrontierViability.Viable d (s.depth+i+1) (x::(orbit s i).row)) :
    seq s i≤x :=
  (spec (orbit s i)).2.2 x (by simpa only [depth_eq] using eligible)
    (by simpa only [depth_eq] using viable)

end Erdos41.FrontierCanonicalPath
#print axioms Erdos41.FrontierCanonicalPath.infinite
#print axioms Erdos41.FrontierCanonicalPath.least_next
