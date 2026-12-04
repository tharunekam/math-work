import W21Rule30.DiagonalProfileObstruction

/-!
Period profiles in the left-edge frame. The backward finite-state
argument is due to Nersissian and is also formalized for the single seed
in Rule30PrizeKit/Rule30LeftUnbounded. This port uses eventual samples
at common multiples, without any bound on the transient of an individual
diagonal. The scope is diagonal periods, not the center column.
-/
namespace MathFleetW21Rule30

/-- A common eventual temporal period at all depths is incompatible
with an all-white western exterior and a persistent black edge. -/
theorem no_common_period_for_left_edge
    (d : ℤ → ℕ → Bool) (P : ℕ) (hp : 0 < P)
    (west : ∀ j : ℤ, j < 0 → ∀ t, d j t = false)
    (edge : ∀ t, d 0 t = true)
    (step : ∀ j t, d j (t+1) =
      xor (d (j-2) t) (d (j-1) t || d j t))
    (periods : ∀ j : ℤ, ∃ N : ℕ, ∀ t ≥ N, d j (t+P) = d j t) : False := by
  classical
  choose N clock using periods
  have mul_ge (k : ℕ) : k ≤ k * P := by
    calc
      k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * P := Nat.mul_le_mul_left k hp
  have sample (j : ℤ) (k r : ℕ) (hk : N j ≤ k) :
      d j (k*P+r) = d j (N j*P+r) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show (N j + (n+1))*P+r = ((N j+n)*P+r)+P by ring]
      exact (clock j _ (by have h := mul_ge (N j+n); omega)).trans (ih (by omega))
  let w (j : ℤ) (r : Fin P) := d j (N j * P + r.val)
  let next (r : Fin P) : Fin P := ⟨(r.val+1)%P, Nat.mod_lt _ hp⟩
  let G (a b : Fin P → Bool) (r : Fin P) := xor (b (next r)) (a r || b r)
  have advance (j : ℤ) (k : ℕ) (r : Fin P) (hk : N j ≤ k) :
      d j (k*P+r.val+1) = w j (next r) := by
    change d j (k*P+r.val+1) = d j (N j*P+(r.val+1)%P)
    by_cases h : r.val+1 < P
    · rw [Nat.add_assoc, Nat.mod_eq_of_lt h]
      exact sample j k (r.val+1) hk
    · have he : r.val+1 = P := by have hr := r.isLt; omega
      rw [Nat.add_assoc, he, Nat.mod_self, Nat.add_zero]
      simpa only [Nat.succ_mul, Nat.add_zero] using sample j (k+1) 0 (by omega)
  have undo (a b c : Bool) : a = xor (xor a (b || c)) (b || c) := by
    cases a <;> cases b <;> cases c <;> rfl
  apply no_finite_left_edge_profile (fun _ : Fin P => false) w G
  · intro j hj
    funext r
    exact west j hj _
  · intro hz
    have h := congrFun hz (⟨0, hp⟩ : Fin P)
    change d 0 (N 0*P+0) = false at h
    rw [edge] at h
    contradiction
  · intro j
    funext r
    let k := max (max (N (j-2)) (N (j-1))) (N j)
    have h₂ : N (j-2) ≤ k :=
      (Nat.le_max_left _ _).trans (Nat.le_max_left _ _)
    have h₁ : N (j-1) ≤ k :=
      (Nat.le_max_right _ _).trans (Nat.le_max_left _ _)
    have h₀ : N j ≤ k := Nat.le_max_right _ _
    have e := step j (k*P+r.val)
    rw [advance j k r h₀, sample (j-2) k r.val h₂,
      sample (j-1) k r.val h₁, sample j k r.val h₀] at e
    change w j (next r) = xor (w (j-2) r) (w (j-1) r || w j r) at e
    change w (j-2) r = xor (w j (next r)) (w (j-1) r || w j r)
    rw [e]
    exact undo _ _ _

end MathFleetW21Rule30
