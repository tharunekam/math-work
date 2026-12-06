import OMAReductions.W844PackedCount

/-! The five rounds share the same finite all-ones word. -/
namespace W844.PackedCount

def sharedStep (full base z : ℕ) : ℕ :=
  let m := full / (base+1)
  (z &&& m) + ((z / base) &&& m)

def shared32 (k z : ℕ) : ℕ :=
  let full := 2^(32*k)-1
  let a := sharedStep full 2 z
  let b := sharedStep full 4 a
  let c := sharedStep full 16 b
  let d := sharedStep full 256 c
  sharedStep full 65536 d

theorem shared_eq (k z : ℕ) : shared32 k z = packed32 k z := by
  have equiv (w n v : ℕ) (hw : (w+w)*n = 32*k) :
      fastPair w n v = sharedStep (2^(32*k)-1) (2^w) v := by
    unfold fastPair sharedStep
    rw [← pow_mul, hw]
  unfold packed32 shared32
  rw [equiv 16 k _ (by omega), equiv 8 (2*k) _ (by omega),
    equiv 4 (4*k) _ (by omega), equiv 2 (8*k) _ (by omega),
    equiv 1 (16*k) _ (by omega)] <;> rfl

theorem shared_count (k z : ℕ) (size : 32*k < 4294967295) :
    shared32 k z % 4294967295 = ∑ i ∈ Finset.range (32*k), (z.testBit i).toNat := by
  rw [shared_eq]
  exact count_eq k z size

end W844.PackedCount
