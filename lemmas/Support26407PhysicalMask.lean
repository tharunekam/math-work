prelude
import Support26407MaskModel

namespace Support26407PhysicalMask
open Support26407DirectMasks Repeated41TailEulerOvershoot

/-- Encode the truth values in low-to-high bit order. -/
def encode (f : Nat → Bool) : List Nat → Nat
  | [] => 0
  | n :: ns => 2 * encode f ns + (if f n then 1 else 0)

theorem encode_bounded (f : Nat → Bool) (ns : List Nat) :
    encode f ns < 2 ^ ns.length := by
  induction ns with
  | nil => exact Nat.zero_lt_succ 0
  | cons n ns ih =>
    by_cases h : f n = true
    · simp only [encode, List.length_cons, Nat.pow_succ, if_pos h]
      omega
    · simp only [encode, List.length_cons, Nat.pow_succ, if_neg h]
      omega

theorem choose_encode (f : Nat → Bool) (ns : List Nat) :
    choose (encode f ns) ns = ns.filter f := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    by_cases h : f n = true
    · have parity : (2 * encode f ns + 1) % 2 = 1 := by omega
      have half : (2 * encode f ns + 1) / 2 = encode f ns := by omega
      simp only [encode, choose, List.filter_cons, if_pos h, if_pos parity, half, ih]
    · have parity : (2 * encode f ns) % 2 ≠ 1 := by omega
      have half : (2 * encode f ns) / 2 = encode f ns := by omega
      simp only [encode, choose, List.filter_cons, if_neg h, Nat.add_zero, if_neg parity, half, ih]

/-- Every balanced support determines a bounded mask in the remaining rows,
with exactly its actual named primes. -/
theorem physical_row (a : Arm) {u v : Nat} (hu : 0 < u) (hv : 0 < v)
    (V : List Nat) (pos : ∀ q ∈ V, 0 < q) (base : anchors a ⊆ V)
    (child : ∀ p ∈ V, ∀ q, Repeated41TailRows.PrimeDivisors q →
      q ≠ 2 → q ≠ 41 → q ∣ p+1 → q ∈ V)
    (balance : (u+1)*(v+1)*numerator V = 2*u*v*V.prod) :
    let m := encode (fun p => V.contains p) (names a)
    m ∈ rows a .remaining ∧ selected a m = (names a).filter (fun p => V.contains p) := by
  let pred := fun p => V.contains p
  let m := encode pred (names a)
  have eq : selected a m = (names a).filter pred := choose_encode pred (names a)
  have present : selected a m ⊆ V := by
    intro p hp
    exact List.contains_iff_mem.mp (List.mem_filter.mp (eq ▸ hp)).2
  have complete (p : Nat) (name : p ∈ names a) (hp : p ∈ V) : p ∈ selected a m := by
    rw [eq]
    exact List.mem_filter.mpr ⟨name, List.contains_iff_mem.mpr hp⟩
  have passes := support_passes a m hu hv V pos base present complete child balance
  exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (encode_bounded pred (names a)), decide_eq_true passes⟩, eq⟩

#print axioms physical_row
end Support26407PhysicalMask
