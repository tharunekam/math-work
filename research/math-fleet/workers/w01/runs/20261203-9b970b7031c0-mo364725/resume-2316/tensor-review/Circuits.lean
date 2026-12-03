import Split

namespace W01Tensor
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def onlyRow (i : Fin 4) (x : Fin 4 → ℤ) : Box := fun a b => if a = i then x b else 0
def onlyCol (j : Fin 4) (y : Fin 4 → ℤ) : Box := fun a b => if b = j then y a else 0

private theorem pair_entry (i j a b : Fin 4) (x y : Fin 4 → ℤ) :
    A (onlyRow i x, onlyCol j y) a b = P a i * x b + y a * Q b j := by
  simp [A, onlyRow, onlyCol, Matrix.mul_apply, Matrix.transpose_apply, mul_ite, ite_mul]

private theorem Pfirst : ∀ i, P 0 i = 1 := by decide
private theorem Qdiag : ∀ j, Q j j = 1 := by decide

theorem circuit_coordinates (i j : Fin 4) :
    C (delta (i,j)) = (onlyRow i (fun b => Q b j), onlyCol j (fun a => -P a i)) := by
  have hr : ∀ k r : Cell,
      (C (delta k)).1 r.1 r.2 = onlyRow k.1 (fun y => Q y k.2) r.1 r.2 := by decide
  have hb : ∀ k r : Cell,
      (C (delta k)).2 r.1 r.2 = onlyCol k.2 (fun x => -P x k.1) r.1 r.2 := by decide
  exact Prod.ext (funext fun a => funext fun b => hr (i,j) (a,b))
    (funext fun a => funext fun b => hb (i,j) (a,b))

/-- Every integral dependence on the two supporting fibers is a scalar multiple of the circuit. -/
theorem supported_dependence (i j : Fin 4) (x y : Fin 4 → ℤ)
    (h : A (onlyRow i x, onlyCol j y) = 0) :
    ∃ n : ℤ, (∀ b, x b = n * Q b j) ∧ (∀ a, y a = n * (-P a i)) := by
  have eqn (a b : Fin 4) : P a i * x b + y a * Q b j = 0 := by
    rw [← pair_entry]
    exact congrFun (congrFun h a) b
  have hx (b : Fin 4) : x b = -y 0 * Q b j := by
    have := eqn 0 b
    rw [Pfirst, one_mul] at this
    linarith only [this]
  refine ⟨-y 0, hx, ?_⟩
  intro a
  have hh := eqn a j
  rw [hx j, Qdiag, mul_one, mul_one] at hh
  nlinarith only [hh]

/-- A choice of signed circuit terms is given by independent keep bits on the two fibers. -/
theorem subset_bound (i j : Fin 4) (keepR keepB : Fin 4 → Bool) (a b : Fin 4) :
    (A (onlyRow i (fun v => if keepR v then Q v j else 0),
        onlyCol j (fun u => if keepB u then -P u i else 0)) a b).natAbs ≤ 1 := by
  rw [pair_entry]
  have cert : ∀ (i j a b : Fin 4) (s t : Bool),
      (P a i * (if s then Q b j else 0) + (if t then -P a i else 0) * Q b j).natAbs ≤ 1 := by decide
  exact cert i j a b (keepR b) (keepB a)


/-- Removing any nonzero position of the seven-element signed support eliminates every dependence. -/
theorem circuit_minimal (i j : Fin 4) (x y : Fin 4 → ℤ)
    (h : A (onlyRow i x, onlyCol j y) = 0)
    (missing : (∃ b, Q b j ≠ 0 ∧ x b = 0) ∨ (∃ a, P a i ≠ 0 ∧ y a = 0)) :
    x = 0 ∧ y = 0 := by
  obtain ⟨n, hx, hy⟩ := supported_dependence i j x y h
  have hn : n = 0 := by
    rcases missing with ⟨b, hq, hb⟩ | ⟨a, hp, ha⟩
    · rw [hx b] at hb
      exact (mul_eq_zero.mp hb).resolve_right hq
    · rw [hy a] at ha
      exact (mul_eq_zero.mp ha).resolve_right (neg_ne_zero.mpr hp)
  constructor
  · funext b; simp [hx b, hn]
  · funext a; simp [hy a, hn]

theorem size_seven : ∀ (i j : Fin 4),
    (Finset.univ.filter (fun b => Q b j ≠ 0)).card +
      (Finset.univ.filter (fun a => P a i ≠ 0)).card = 7 := by decide

theorem signed_entries : ∀ (i j : Fin 4), (P i j).natAbs ≤ 1 ∧ (Q i j).natAbs ≤ 1 := by decide

/-- Two distinct red columns share four distinct row positions. -/
theorem repeated_rows : ∀ a : Fin 4, red (0,0) (a,0) ≠ 0 ∧ red (1,0) (a,0) ≠ 0 := by decide

#print axioms circuit_minimal
#print axioms size_seven
#print axioms signed_entries
#print axioms repeated_rows

#print axioms circuit_coordinates
#print axioms supported_dependence
#print axioms subset_bound
end W01Tensor
