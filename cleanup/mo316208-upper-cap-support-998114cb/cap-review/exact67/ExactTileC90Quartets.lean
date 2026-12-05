import ExactTileC90Geometry

namespace ExactTileC90All

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def oddSums : List Int := (List.range 100).map fun (i : Nat) => 2 * Int.ofNat i + 1
def evenTails : List Int := (List.range 50).map fun (i : Nat) => 2 * Int.ofNat i

def vertices (S : Int) : List Int :=
  evenTails.filter fun a => free [] true a && free [] false (S-a)

def after (xs : List Int) (a : Int) : List Int := xs.filter fun b => decide (a < b)

def crossing (S a b c d : Int) : List Edge :=
  [(a,S-a), (b,S-b), (c,S-c), (d,S-d)]

/-- Multiplying the exact sum of four reciprocals by the product of the four
nonzero signed differences gives this numerator. Odd S excludes zero differences. -/
def neutral (S a b c d : Int) : Bool :=
  let A := S-2*a
  let B := S-2*b
  let C := S-2*c
  let D := S-2*d
  decide (A*B*C + A*B*D + A*C*D + B*C*D = 0)

def quartetsAt (S : Int) : List (List Edge) :=
  let xs := vertices S
  xs.flatMap fun a => (after xs a).flatMap fun b => (after xs b).flatMap fun c =>
    ((after xs c).filter fun d => neutral S a b c d).map fun d => crossing S a b c d

/-- Canonical tail-sorted representation of four distinct neutral crossing arcs. -/
structure Eligible (S a b c d : Int) : Prop where
  odd : S % 2 = 1
  parity : ∀ x, x ∈ [a,b,c,d] → x % 2 = 0
  openSlots : ∀ x, x ∈ [a,b,c,d] → free [] true x = true ∧ free [] false (S-x) = true
  ordered : a < b ∧ b < c ∧ c < d
  cancels : neutral S a b c d = true

private theorem vertex_mem {S u : Int} (_hem : u % 2 = 0)
    (hf : free [] true u = true ∧ free [] false (S-u) = true) : u ∈ vertices S := by
  have hw := free_window hf.1
  have hc : Int.ofNat (u / 2).toNat = u / 2 := Int.toNat_of_nonneg (by omega)
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(u/2).toNat, List.mem_range.mpr ?_, ?_⟩, ?_⟩
  · omega
  · change 2 * Int.ofNat (u / 2).toNat = u
    rw [hc]
    omega
  · simp [hf.1, hf.2]

private theorem after_mem {xs : List Int} {a b : Int} (hb : b ∈ xs) (hab : a < b) :
    b ∈ after xs a := List.mem_filter.mpr ⟨hb, decide_eq_true hab⟩

theorem quartet_complete {S a b c d : Int} (h : Eligible S a b c d) :
    S ∈ oddSums ∧ crossing S a b c d ∈ quartetsAt S := by
  have ha : a ∈ [a,b,c,d] := by simp
  have hi := h.openSlots a ha
  have hw₁ := free_window hi.1
  have hw₂ := free_window hi.2
  have hodd := h.odd
  have hc : Int.ofNat (S / 2).toNat = S / 2 := Int.toNat_of_nonneg (by omega)
  constructor
  · refine List.mem_map.mpr ⟨(S/2).toNat, List.mem_range.mpr ?_, ?_⟩
    · omega
    · change 2 * Int.ofNat (S / 2).toNat + 1 = S
      rw [hc]
      omega
  · have hv : ∀ x, x ∈ [a,b,c,d] → x ∈ vertices S :=
      fun x hx => vertex_mem (h.parity x hx) (h.openSlots x hx)
    have hb := after_mem (hv b (by simp)) h.ordered.1
    have hc := after_mem (hv c (by simp)) h.ordered.2.1
    have hd := after_mem (hv d (by simp)) h.ordered.2.2
    exact List.mem_flatMap.mpr ⟨a, hv a ha, List.mem_flatMap.mpr ⟨b, hb,
      List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨d,
        List.mem_filter.mpr ⟨hd, h.cancels⟩, rfl⟩⟩⟩⟩

end ExactTileC90All
