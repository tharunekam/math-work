import W69Compact

/-! Truncation and monotonicity of dyadic finite Sidon certificates. -/

namespace W96FiniteOrder

/-- A bounded tuple can be truncated at any earlier rank and its caps enlarged. -/
theorem prefix_of_shorter {r c c' : ℕ → ℕ} {h H : ℕ} (hr : Monotone r)
    (short : h ≤ H) (enlarge : ∀ j ≤ h, c j ≤ c' j)
    (witness : W69Compact.Prefix r c H) : W69Compact.Prefix r c' h := by
  obtain ⟨p, hstrict, sums, caps⟩ := witness
  let lift : Fin (r h+1) → Fin (r H+1) :=
    fun i => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_succ (hr short))⟩
  let last : Fin (r h+1) := ⟨r h, Nat.lt_succ_self _⟩
  have hp : StrictMono (fun i => (p i).val) := fun _ _ hij => hstrict _ _ hij
  have bound (i : Fin (r h+1)) : (p (lift i)).val ≤ c' h := by
    have hi : lift i ≤ lift last := Nat.le_of_lt_succ i.isLt
    exact (hp.monotone hi).trans ((caps ⟨h, Nat.lt_succ_of_le short⟩ (lift last) rfl).trans
      (enlarge h le_rfl))
  let t : Fin (r h+1) → Fin (c' h+1) := fun i => ⟨(p (lift i)).val, Nat.lt_succ_of_le (bound i)⟩
  refine ⟨t, ?_, ?_, ?_⟩
  · intro i j hij
    exact hp (show lift i < lift j from hij)
  · intro i j u v eqn
    exact sums (lift i) (lift j) (lift u) (lift v) eqn
  · intro k i hi
    have le : k.val ≤ h := Nat.le_of_lt_succ k.isLt
    exact (caps ⟨k.val, Nat.lt_succ_of_le (le.trans short)⟩ (lift i) hi).trans
      (enlarge k.val le)

/-- When a horizon admits coefficient one, the integer feasibility threshold
at that horizon and every earlier horizon is exactly one. -/
theorem feasible_iff_positive_of_witness {H J D : ℕ} (hH : H ≤ J)
    (certificate : W69Compact.Prefix (fun k => 2^k) (fun k => 1*(k+1)*(2^k)^2) J) :
    W69Compact.Prefix (fun k => 2^k) (fun k => D*(k+1)*(2^k)^2) H ↔ 0 < D := by
  have mono : Monotone (fun k : ℕ => (2 : ℕ)^k) :=
    fun _ _ h => Nat.pow_le_pow_right (by decide) h
  constructor
  · intro w
    obtain ⟨p, inc, _, cap⟩ := prefix_of_shorter mono (Nat.zero_le H)
      (fun _ _ => le_rfl) w
    have h₁ := inc 0 1 (by decide)
    have h₂ := cap 0 1 rfl
    change (p 1).val ≤ D*(0+1)*(2^0)^2 at h₂
    simp only [zero_add, pow_zero, one_pow, mul_one] at h₂
    omega
  · intro hd
    apply prefix_of_shorter mono hH _ certificate
    intro k _
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (k+1) hd)

end W96FiniteOrder
