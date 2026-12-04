import Rule30WestInverse

/-! Exact dependence of the western trace decoder on its final two inputs. -/

namespace W51.WestInverse

private theorem xor_square (a b u v : Bool) :
    xor (xor a u) (xor b v) = xor (xor a b) (xor u v) := by
  cases a <;> cases b <;> cases u <;> cases v <;> rfl

private theorem xor_both_right (a b z : Bool) :
    xor (xor a z) (xor b z) = xor a b := by
  cases a <;> cases b <;> cases z <;> rfl

/-- With all earlier samples fixed, the latest center bit enters with
coefficient one. The latest eastern bit enters through its OR with the
preceding center bit. Depth is d+1 and the latest eastern tick is s+d. -/
theorem decoder_endpoint_xor (c e c' e' : ℕ → Bool) (d s : ℕ)
    (hc : ∀ i ≤ s + d, c i = c' i)
    (he : ∀ i < s + d, e i = e' i) :
    xor (decode c e (d + 1) s) (decode c' e' (d + 1) s) =
      xor (xor (c (s + d + 1)) (c' (s + d + 1)))
        (xor (c (s + d) || e (s + d)) (c' (s + d) || e' (s + d))) := by
  induction d generalizing s with
  | zero =>
    change xor (xor (c (s + 1)) (c s || e s)) (xor (c' (s + 1)) (c' s || e' s)) = _
    exact xor_square _ _ _ _
  | succ d ih =>
    have prev : decode c e (d + 1) s = decode c' e' (d + 1) s :=
      decode_local c e c' e' (s + (d + 1)) (d + 1) s hc he (Nat.le_refl _)
    have prev' : decode c e d s = decode c' e' d s :=
      decode_local c e c' e' (s + (d + 1)) d s hc he (by omega)
    have bound (i : ℕ) (hi : i ≤ (s + 1) + d) : c i = c' i := hc i (by omega)
    have bound' (i : ℕ) (hi : i < (s + 1) + d) : e i = e' i := he i (by omega)
    change xor
      (xor (decode c e (d + 1) (s + 1)) (decode c e (d + 1) s || decode c e d s))
      (xor (decode c' e' (d + 1) (s + 1)) (decode c' e' (d + 1) s || decode c' e' d s)) = _
    rw [prev, prev', xor_both_right]
    have result := ih (s + 1) bound bound'
    simpa only [show s + 1 + d = s + (d + 1) by omega] using result

#print axioms decoder_endpoint_xor

end W51.WestInverse
