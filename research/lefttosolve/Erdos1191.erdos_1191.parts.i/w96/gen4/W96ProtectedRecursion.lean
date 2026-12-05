import W96PermanentLimit

/-! Iterating local gap repairs while protecting previously recorded endpoints. -/

namespace W96ProtectedRecursion

open W96PermanentLimit

/-- One repair increases the fixed part, decreases the tail, agrees below the
old protection cutoff, and places a witness for its gap below the new cutoff. -/
structure Advance {σ : Type*} (H T : σ → Set ℕ) (cutoff : σ → ℕ) (g : ℕ) (s v : σ) : Prop where
  fixed : H s ⊆ H v
  tail : T v ⊆ T s
  level : cutoff s ≤ cutoff v
  agree : ∀ x ≤ cutoff s, x ∈ H s ∪ T s ↔ x ∈ H v ∪ T v
  witness : ∃ a, a+g ≤ cutoff v ∧ a ∈ H v ∪ T v ∧ a+g ∈ H v ∪ T v

/-- Choose one available repair at each step; additional quantitative
conditions on the chosen repairs are retained in the resulting schedule. -/
theorem build_schedule {σ : Type*} {H T : σ → Set ℕ} {cutoff : σ → ℕ}
    (audit : ℕ → σ → σ → Prop) (initial : σ)
    (step : ∀ g : ℕ, 0 < g → ∀ s, ∃ v, Advance H T cutoff g s v ∧ audit g s v) :
    ∃ u : ℕ → σ, u 0 = initial ∧ ∀ n,
      Advance H T cutoff (n+1) (u n) (u (n+1)) ∧ audit (n+1) (u n) (u (n+1)) := by
  classical
  let choose (n : ℕ) (s : σ) := Classical.choose (step (n+1) (by omega) s)
  let u : ℕ → σ := Nat.rec initial choose
  refine ⟨u,rfl,fun n => ?_⟩
  exact Classical.choose_spec (step (n+1) (by omega) (u n))

/-- The surviving marks of a schedule form a perfect difference set and agree
with the initial set throughout the initial protected segment. -/
theorem perfect_of_schedule {σ : Type*} {H T : σ → Set ℕ} {cutoff : σ → ℕ} (u : ℕ → σ)
    (stages : ∀ n, IsSidon (H (u n) ∪ T (u n)))
    (hstep : ∀ n, Advance H T cutoff (n+1) (u n) (u (n+1))) :
    let A := survivors (fun n => H (u n)) (fun n => T (u n))
    IsSidon A ∧ (∀ g : ℕ, 0 < g → ∃! a, a ∈ A ∧ a+g ∈ A) ∧
      ∀ x ≤ cutoff (u 0), x ∈ A ↔ x ∈ H (u 0) ∪ T (u 0) := by
  let A := survivors (fun n => H (u n)) (fun n => T (u n))
  have inc : Monotone (fun n => H (u n)) := monotone_nat_of_le_succ (fun n => (hstep n).fixed)
  have dec : Antitone (fun n => T (u n)) := antitone_nat_of_succ_le (fun n => (hstep n).tail)
  have grow : Monotone (fun n => cutoff (u n)) := monotone_nat_of_le_succ (fun n => (hstep n).level)
  have stable (i d x : ℕ) (hx : x ≤ cutoff (u i)) :
      x ∈ H (u i) ∪ T (u i) ↔ x ∈ H (u (i+d)) ∪ T (u (i+d)) := by
    induction d with
    | zero => exact Iff.rfl
    | succ d ih =>
      exact ih.trans ((hstep (i+d)).agree x (hx.trans (grow (Nat.le_add_right i d))))
  have agree (i j x : ℕ) (hij : i ≤ j) (hx : x ≤ cutoff (u i)) :
      x ∈ H (u i) ∪ T (u i) ↔ x ∈ H (u j) ∪ T (u j) := by
    have hej : i+(j-i) = j := by omega
    simpa only [hej] using stable i (j-i) x hx
  have recorded (g : ℕ) (hg : 0 < g) :
      ∃ a i, ∀ j ≥ i, a ∈ H (u j) ∪ T (u j) ∧ a+g ∈ H (u j) ∪ T (u j) := by
    obtain ⟨a,hcut,ha,hg'⟩ := (hstep (g-1)).witness
    have he : g-1+1 = g := by omega
    rw [he] at hcut ha hg'
    exact ⟨a,g,fun j hj => ⟨(agree g j a hj (by omega)).mp ha, (agree g j (a+g) hj hcut).mp hg'⟩⟩
  obtain ⟨hs, perfect⟩ := perfect_survivors inc dec stages recorded
  refine ⟨hs,perfect,?_⟩
  intro x hx
  rw [mem_survivors_iff inc dec]
  constructor
  · rintro ⟨i,hi⟩
    exact (agree 0 i x (Nat.zero_le _) hx).mpr (hi i le_rfl)
  · intro h
    exact ⟨0,fun j hj => (agree 0 j x hj hx).mp h⟩

end W96ProtectedRecursion
