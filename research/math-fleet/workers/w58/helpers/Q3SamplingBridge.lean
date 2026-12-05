import Mathlib

/-! Finite re-rooting for a labelled three-dimensional coordinate cube.
All sums use counting measure. The local score hypothesis in `transfer`
is explicit; the proof of uniform re-rooting does not assume a probability law. -/

open scoped BigOperators Classical

namespace MathFleet.W58.Q3Sampling

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev Frame (n : ℕ) := Cube n × (Fin 3 ↪ Fin n)

variable {n : ℕ}

def toggle (s : Finset (Fin n)) (x : Cube n) : Cube n :=
  fun k => if k ∈ s then !x k else x k

lemma toggle_invol (s : Finset (Fin n)) (x : Cube n) : toggle s (toggle s x) = x := by
  funext k
  by_cases h : k ∈ s <;> simp [toggle, h]

/-- Shift a frame's root by the chosen local coordinate subset. -/
def shift (u : Finset (Fin 3)) : Equiv.Perm (Frame n) where
  toFun s := (toggle (u.map s.2) s.1, s.2)
  invFun s := (toggle (u.map s.2) s.1, s.2)
  left_inv s := by
    rcases s with ⟨x, a⟩
    exact Prod.ext (toggle_invol (u.map a) x) rfl
  right_inv s := by
    rcases s with ⟨x, a⟩
    exact Prod.ext (toggle_invol (u.map a) x) rfl

/-- Change the ordering of the three distinct local axes. -/
def reorder (p : Equiv.Perm (Fin 3)) : Equiv.Perm (Frame n) where
  toFun s := (s.1, p.toEmbedding.trans s.2)
  invFun s := (s.1, p.symm.toEmbedding.trans s.2)
  left_inv s := by
    rcases s with ⟨x, a⟩
    apply Prod.ext
    · rfl
    · apply DFunLike.ext
      intro i
      change a (p (p.symm i)) = a i
      rw [p.apply_symm_apply]
  right_inv s := by
    rcases s with ⟨x, a⟩
    apply Prod.ext
    · rfl
    · apply DFunLike.ext
      intro i
      change a (p.symm (p i)) = a i
      rw [p.symm_apply_apply]

def reroot (u : Finset (Fin 3)) (p : Equiv.Perm (Fin 3)) : Equiv.Perm (Frame n) :=
  (shift u).trans (reorder p)

/-- A flag has one fixed edge and two ordered transverse axes. -/
noncomputable def edgeValue (H : SimpleGraph (Cube n)) (s : Frame n) : ℤ :=
  if H.Adj s.1 (toggle {s.2 0} s.1) then 1 else 0

noncomputable def faceState (H : SimpleGraph (Cube n)) (s : Frame n) (j : Fin 3) : ℕ := by
  classical
  let x := s.1
  let y := toggle {s.2 0} x
  let x' := toggle {s.2 j} x
  let y' := toggle {s.2 j} y
  exact 4 * (if H.Adj x' y' then 1 else 0) + 2 * (if H.Adj x x' then 1 else 0) +
    (if H.Adj y y' then 1 else 0)

noncomputable def gramValue (H : SimpleGraph (Cube n)) (G : ℕ → ℕ → ℕ → ℤ)
    (s : Frame n) : ℤ :=
  G (edgeValue H s).toNat (faceState H s 1) (faceState H s 2)

/-- Uniform re-rooting for the twelve base-edge positions of a three-cube.
The caller chooses one orientation and one ordering of the remaining axes per slot. -/
theorem sum_slots (u : Fin 12 → Finset (Fin 3)) (p : Fin 12 → Equiv.Perm (Fin 3))
    (statistic : Frame n → ℤ) :
    (∑ s : Frame n, ∑ e : Fin 12, statistic (reroot (u e) (p e) s)) =
      12 * ∑ s : Frame n, statistic s := by
  classical
  rw [Finset.sum_comm]
  have fixed (e : Fin 12) :
      (∑ s : Frame n, statistic (reroot (u e) (p e) s)) = ∑ s : Frame n, statistic s :=
    Equiv.sum_comp (reroot (u e) (p e)) statistic
  simp [fixed]

/-- Transfer an explicit local unshifted numerator bound to the whole cube.
The local certificate contributes 74400 per frame (the shifted version uses
170400). No exchangeability assumption is imposed on H. -/
theorem transfer (H : SimpleGraph (Cube n)) (G : ℕ → ℕ → ℕ → ℤ)
    (u : Fin 12 → Finset (Fin 3)) (p : Fin 12 → Equiv.Perm (Fin 3))
    (hlocal : ∀ s : Frame n,
      (∑ e : Fin 12, (10000 * edgeValue H (reroot (u e) (p e) s) +
        gramValue H G (reroot (u e) (p e) s))) ≤ 74400) :
    12 * (10000 * (∑ s : Frame n, edgeValue H s) + ∑ s : Frame n, gramValue H G s) ≤
      (Fintype.card (Frame n) : ℤ) * 74400 := by
  classical
  have combined := sum_slots u p (fun s : Frame n => 10000 * edgeValue H s + gramValue H G s)
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Frame n))) (fun s _ => hlocal s)
  rw [combined] at h
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] using h

end MathFleet.W58.Q3Sampling

#print axioms MathFleet.W58.Q3Sampling.sum_slots
#print axioms MathFleet.W58.Q3Sampling.transfer
