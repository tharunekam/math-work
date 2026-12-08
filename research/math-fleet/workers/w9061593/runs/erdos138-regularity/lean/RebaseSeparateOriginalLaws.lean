import IntervalFreimanPrimeRebase

namespace E138Regularity.Higher

/-- Rebasing a short ordinary box to a larger prime preserves every
coordinate Freiman law of its original map, on the true arbitrary
marked domain. Other coordinates of the slice need not be marked. -/
theorem rebase_separate_original_laws {I G V : Type*} [DecidableEq I]
    [AddCommGroup G] [AddCommGroup V] {p : ℕ} [NeZero p] {m : ℕ}
    (A : Set (I → G)) (F : (I → G) → V)
    (laws : ∀ (i : I) (x : I → G), IsAddFreimanHom m
      {u : G | Function.update x i u ∈ A} Set.univ (fun u => F (Function.update x i u)))
    (D : Set (I → ZMod p)) (a q : I → G) (M : I → ℕ)
    (size : ∀ i, m*M i < p) (short : ∀ x ∈ D, ∀ i, (x i).val ≤ M i)
    (inside : ∀ x ∈ D, (fun i => a i+(x i).val • q i) ∈ A) :
    let physical := fun x : I → ZMod p => fun i => a i+(x i).val • q i
    ∀ (i : I) (w : I → ZMod p), IsAddFreimanHom m
      {u : ZMod p | Function.update w i u ∈ D} Set.univ
      (fun u => F (physical (Function.update w i u))) := by
  classical
  intro physical i w
  let patch : Set (ZMod p) := {u | Function.update w i u ∈ D}
  let original : Set G := {v | Function.update (physical w) i v ∈ A}
  have commutes (u : ZMod p) : physical (Function.update w i u) =
      Function.update (physical w) i (a i+u.val • q i) := by
    funext j
    by_cases h : j=i
    · subst j
      simp [physical]
    · simp [physical,Function.update_of_ne h]
  have bounded (u : ZMod p) (hu : u ∈ patch) : u.val ≤ M i := by
    simpa only [Function.update_self] using short (Function.update w i u) hu i
  have inOriginal (u : ZMod p) (hu : u ∈ patch) : a i+u.val • q i ∈ original := by
    change Function.update (physical w) i (a i+u.val • q i) ∈ A
    rw [← commutes]
    exact inside (Function.update w i u) hu
  have rebased := interval_freiman_prime_rebase patch original (a i) (q i) m (M i)
    (size i) bounded inOriginal
  have combined := (laws i (physical w)).comp rebased
  simpa only [patch,Function.comp_apply,commutes] using combined

end E138Regularity.Higher
