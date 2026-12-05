import NoConflict

/-! Bit labels certify routing and copying uniformly for every Boolean valuation. -/
namespace W40BitRoute

def signature (ps : List Nat) (i : Nat) := ps.map fun p => p.testBit i
def moved (xs : List Stage) (ps : List Nat) := ps.map (forward xs)

theorem read_forward (xs : List Stage) (ok : ∀ s ∈ xs, legal s) (x i : Nat) :
    (forward xs x).testBit i = x.testBit (xs.foldr wire i) := by
  induction xs generalizing x with
  | nil => rfl
  | cons s tail ih =>
    change (forward tail (switch x s)).testBit i = _
    rw [ih (fun t h => ok t (List.mem_cons_of_mem _ h)), switch_at (ok s (List.mem_cons_self ..))]
    rfl

theorem read_labels (xs : List Stage) (ok : ∀ s ∈ xs, legal s) (ps : List Nat) (i : Nat) :
    signature (moved xs ps) i = signature ps (xs.foldr wire i) := by
  induction ps with
  | nil => rfl
  | cons p tail ih =>
    change (forward xs p).testBit i :: signature (moved xs tail) i = p.testBit _ :: _
    rw [read_forward xs ok,ih]
    rfl

theorem transfer {meaning : List Bool → Prop} (ps : List Nat) (xs : List Stage)
    (ok : ∀ s ∈ xs, legal s) {x : Nat} (v : Valid (fun i => meaning (signature ps i)) x) :
    Valid (fun i => meaning (signature (moved xs ps) i)) (forward xs x) := by
  intro i h
  rw [read_labels xs ok]
  exact v _ ((read_forward xs ok x i) ▸ h)

theorem moved_back (xs : List Stage) (ok : ∀ s ∈ xs, legal s) (ps : List Nat) :
    moved xs.reverse (moved xs ps) = ps := by
  induction ps with
  | nil => rfl
  | cons p tail ih =>
    change forward xs.reverse (forward xs p) :: moved xs.reverse (moved xs tail) = p :: tail
    rw [network_inverse xs ok,ih]

def copyTest (ps : List Nat) (s : Stage) :=
  ps.all fun p => s.2 &&& (p ^^^ (p <<< s.1)) == 0

theorem copy_links (ps : List Nat) (s : Stage) (ok : copyTest ps s = true) (meaning : List Bool → Prop) :
    Links (fun i => meaning (signature ps i)) s := by
  intro i le active
  have equals : signature ps (i-s.1) = signature ps i := by
    induction ps with
    | nil => rfl
    | cons p tail ih =>
      obtain ⟨bit,rest⟩ := Bool.and_eq_true_iff.mp ok
      have zero : s.2 &&& (p ^^^ (p <<< s.1)) = 0 := eq_of_beq bit
      have atBit := congrArg (fun n : Nat => n.testBit i) zero
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft, active,
        le, decide_true, Bool.true_and, Nat.zero_testBit] at atBit
      have same : p.testBit (i-s.1) = p.testBit i := by
        cases lo : p.testBit (i-s.1) <;> cases hi : p.testBit i <;> simp_all
      change p.testBit (i-s.1) :: signature tail (i-s.1) = p.testBit i :: signature tail i
      rw [same,ih rest]
  change meaning (signature ps (i-s.1)) ↔ meaning (signature ps i)
  rw [equals]

theorem swap_eq {m : Nat} (h : legal (1,m)) (x : Nat) :
    swapSigns x m = switch x (1,m) := by
  let q := (x ^^^ (x >>> 1)) &&& m
  have sep : q ||| (q <<< 1) = q ^^^ (q <<< 1) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, Nat.testBit_xor]
    cases a : q.testBit i <;> cases b : (q <<< 1).testBit i <;> try rfl
    have hi := (Bool.and_eq_true_iff.mp ((Nat.testBit_and _ m i) ▸ a)).2
    simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at b
    have prev := (Bool.and_eq_true_iff.mp ((Nat.testBit_and _ m _) ▸ b.2)).2
    have disjoint := no_next h (i := i-1) prev
    change m.testBit (i-1+1) = false at disjoint
    rw [Nat.sub_add_cancel b.1,hi] at disjoint
    contradiction
  change (x ^^^ q) ^^^ (q <<< 1) = x ^^^ (q ||| (q <<< 1))
  rw [Nat.xor_assoc,sep]

end W40BitRoute

#print axioms W40BitRoute.transfer
#print axioms W40BitRoute.copy_links
#print axioms W40BitRoute.swap_eq
