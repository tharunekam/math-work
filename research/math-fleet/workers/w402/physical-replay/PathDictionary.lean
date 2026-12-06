import EndpointMasks

/-! A reusable simple-path certificate needs one mask-inclusion test per graph where it is used. -/

namespace W402.EndpointMasks

def undirectedSlot (u v : Nat) : Nat := 22 * min u v + max u v

def pathBits (start : Nat) : List Nat → Nat
  | [] => 0
  | next :: rest => 2^(undirectedSlot start next) ||| pathBits next rest

def endOf (start : Nat) : List Nat → Nat
  | [] => start
  | next :: rest => endOf next rest

def listed (limit start last length bits : Nat) (tail : List Nat) : Bool :=
  decide (start < limit ∧ (∀ z ∈ tail, z < limit) ∧ (start :: tail).Nodup ∧
    endOf start tail = last ∧ tail.length = length ∧ pathBits start tail = bits)

def includes (graph needed : Nat) : Bool := (needed &&& graph) == needed

theorem includes_bit {graph needed : Nat} (inside : includes graph needed = true)
    {j : Nat} (hit : needed.testBit j = true) : graph.testBit j = true := by
  have eq : needed &&& graph = needed := (beq_iff_eq).mp inside
  have bit := congrArg (fun m : Nat => m.testBit j) eq
  simp only [Nat.testBit_and, hit, Bool.true_and] at bit
  exact bit

private theorem coverage_route (neighbors : Nat → List Nat) (limit graph start : Nat) (tail : List Nat)
    (sound : ∀ u v, u < limit → v < limit → graph.testBit (undirectedSlot u v) = true → v ∈ neighbors u)
    (first : start < limit) (bounded : ∀ z ∈ tail, z < limit)
    (containsBits : ∀ j, (pathBits start tail).testBit j = true → graph.testBit j = true) :
    Route neighbors start tail (endOf start tail) := by
  induction tail generalizing start with
  | nil => exact .stop _
  | cons v rest ih =>
    have hv := bounded v List.mem_cons_self
    apply Route.step (sound start v first hv (containsBits _ ?_))
    · exact ih v hv (fun z hz => bounded z (List.mem_cons_of_mem _ hz)) (by
        intro j hit
        apply containsBits j
        rw [pathBits, Nat.testBit_or, Bool.or_eq_true_iff]
        exact Or.inr hit)
    · rw [pathBits, Nat.testBit_or, Bool.or_eq_true_iff, Nat.testBit_two_pow]
      exact Or.inl (decide_eq_true rfl)

theorem listed_sound (neighbors : Nat → List Nat) {limit graph start last length bits : Nat} {tail : List Nat}
    (sound : ∀ u v, u < limit → v < limit → graph.testBit (undirectedSlot u v) = true → v ∈ neighbors u)
    (checked : listed limit start last length bits tail = true) (present : includes graph bits = true) :
    (endpoints neighbors length start (2^start)).testBit last = true := by
  obtain ⟨first,bounded,nodup,terminal,size,mask⟩ := of_decide_eq_true checked
  refine (endpoints_iff _ _ _ _ _).mpr ⟨tail,size,(List.nodup_cons.mp nodup).2,?_,?_⟩
  · intro v member
    rw [Nat.testBit_two_pow]
    apply decide_eq_false
    intro same
    exact (List.nodup_cons.mp nodup).1 (same.symm ▸ member)
  · rw [← terminal]
    apply coverage_route _ _ _ _ _ sound first bounded
    intro j hit
    rw [mask] at hit
    exact includes_bit present hit

end W402.EndpointMasks

#print axioms W402.EndpointMasks.includes_bit
#print axioms W402.EndpointMasks.listed_sound
