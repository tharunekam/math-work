import BytePrefix

namespace A257926Finite.CoarsePrefix

/-- Count within a 64-bit block, expressed using the established byte population table. -/
def sumBytes (bits block : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumBytes bits block n + BytePrefix.pop (BytePrefix.byteAt bits (8*block+n))

def base (coarse : ℕ → ℕ) (bits q : ℕ) : ℕ :=
  coarse (q/8) + sumBytes bits (q/8) (q%8)

theorem edge (coarse : ℕ → ℕ) (bits q : ℕ)
    (h : coarse (q/8+1) = coarse (q/8) + sumBytes bits (q/8) 8) :
    base coarse bits (q+1) = base coarse bits q + BytePrefix.pop (BytePrefix.byteAt bits q) := by
  by_cases last : q%8=7
  · have he : (q+1)/8=q/8+1 := by omega
    have hz : (q+1)%8=0 := by omega
    have hf : 8*(q/8)+7 = q := by omega
    unfold base
    rw [he,hz,last]
    change coarse (q/8+1) =
      (coarse (q/8) + sumBytes bits (q/8) 7) + BytePrefix.pop (BytePrefix.byteAt bits q)
    rw [h]
    change coarse (q/8) +
      (sumBytes bits (q/8) 7 + BytePrefix.pop (BytePrefix.byteAt bits (8*(q/8)+7))) = _
    rw [hf,Nat.add_assoc]
  · have he : (q+1)/8 = q/8 := by omega
    have hr : (q+1)%8 = q%8+1 := by omega
    have hf : 8*(q/8)+q%8 = q := by omega
    unfold base
    rw [he,hr]
    change coarse (q/8) +
      (sumBytes bits (q/8) (q%8) + BytePrefix.pop (BytePrefix.byteAt bits (8*(q/8)+q%8))) = _
    rw [hf,Nat.add_assoc]

end A257926Finite.CoarsePrefix
