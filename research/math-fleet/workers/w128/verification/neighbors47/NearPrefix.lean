import NeighborPacking
import ExtremaData

namespace FourTermInterval.NeighborPacking

theorem mask_append (s : Nat → Bool) (i head tail : Nat) :
    Extrema.mask s i (head+tail) =
      Extrema.mask s i head + 2^head * Extrema.mask s (i+head) tail := by
  induction head generalizing i with
  | zero => simp [Extrema.mask]
  | succ head ih =>
    rw [Nat.succ_add, Extrema.mask, Extrema.mask, ih]
    rw [Nat.mul_add, Nat.pow_succ]
    simp only [Nat.add_assoc, Nat.add_comm 1 head, Nat.mul_assoc,
      Nat.mul_comm]

/-- A finite classification at a fixed prefix only searches its own list of
candidate masks. The suffix cap prunes candidates below the required weight. -/
theorem prefix_member {s : Nat → Bool} {codes prior : List Nat}
    {i rest code need : Nat} (h : Free s 32) (width : i+rest=32)
    (prefix_eq : Extrema.mask s 0 i = code)
    (yes : ∀ j ∈ prior, s j = true) (enough : need ≤ count s i rest)
    (checked : Extrema.classify Extrema.caps codes rest i prior code need = true) :
    Extrema.mask s 0 32 ∈ codes := by
  have m := Extrema.classify_sound h (Extrema.caps_sound h) rest i prior code need
    (by omega) yes enough checked
  rw [← width, mask_append, prefix_eq, Nat.zero_add]
  exact m

structure OneWitness where
  code : Nat
  proof : Packing.Certificate

def oneOK (width start total limit : Nat) (w : OneWitness) : Bool :=
  Packing.check total limit w.proof (fixed width start w.code true) (fixed width start w.code false)

theorem fromOne {width start total limit code : Nat} {table : List OneWitness}
    (covered : code ∈ table.map OneWitness.code) (checked : table.all (oneOK width start total limit) = true)
    (inside : start+width ≤ total) {s : Nat → Bool} (h : Free s total)
    (bits : ∀ j < width, code.testBit j = s (start+j)) : count s 0 total ≤ limit := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp covered
  have ok := List.all_eq_true.mp checked w hw
  apply Packing.sound h w.proof (fixed width start w.code true) (fixed width start w.code false) _ _ ok
  · exact fun _ hx => (fixed_bits bits hx).2.2
  · intro x hx
    obtain ⟨_,lt,val⟩ := fixed_bits bits hx
    exact ⟨by omega,val⟩

#print axioms prefix_member
#print axioms fromOne
end FourTermInterval.NeighborPacking
