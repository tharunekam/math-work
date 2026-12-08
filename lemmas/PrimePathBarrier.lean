import BranchMultiplierInterval

/-! On an edge of factor two the parent is `2 * p - 1`. When a vertex on
this minimal trajectory is forbidden, any admissible path that reaches the
same depth must have taken a larger edge at or before that vertex. -/
namespace PrimePathBarrier

open BranchPathGain BranchMultiplierInterval

/-- `P` holds at every vertex, including the start and the final endpoint. -/
def AllVertices (P : Nat → Prop) (p : Nat) : List Step → Prop
  | [] => P p
  | s :: ss => P p ∧ AllVertices P (next s p) ss

private theorem start_mem {P : Nat → Prop} {p : Nat} {path : List Step}
    (h : AllVertices P p path) : P p := by
  cases path with
  | nil => exact h
  | cons s ss => exact h.1

private theorem shift_two {p : Nat} {s : Step} (hp : 1 < p) (hs : factor s = 2) :
    1 < next s p ∧ next s p - 1 = 2 * (p - 1) := by
  change 1 < factor s * p - 1 ∧ factor s * p - 1 - 1 = 2 * (p - 1)
  rw [hs]
  omega

/-- If every factor is minimal, the endpoint is fixed by the start and length. -/
theorem endpoint_of_factors_two (path : List Step) {p : Nat} (hp : 1 < p)
    (h : ∀ t ∈ path, factor t = 2) :
    endpoint p path = 2 ^ path.length * (p - 1) + 1 := by
  induction path generalizing p with
  | nil => simpa [endpoint] using (show p = p - 1 + 1 by omega)
  | cons s ss ih =>
    obtain ⟨hp', heq⟩ := shift_two hp (h s (by simp))
    have htail : ∀ t ∈ ss, factor t = 2 := fun t ht => h t (List.mem_cons_of_mem _ ht)
    simp only [endpoint, List.length_cons, Nat.pow_succ, Nat.mul_assoc]
    rw [ih hp' htail, heq]

/-- `pre` is an initial run of minimal edges; the next edge is the first
strict departure. It occurs in the first `k` steps of every admissible path. -/
theorem first_departure {P : Nat → Prop} {p k : Nat} {path : List Step}
    (hp : 1 < p) (hlen : k ≤ path.length) (hpath : AllVertices P p path)
    (hbad : ¬ P (2 ^ k * (p - 1) + 1)) :
    ∃ (pre : List Step) (s : Step) (post : List Step), path = pre ++ s :: post ∧
      pre.length < k ∧ (∀ t ∈ pre, factor t = 2) ∧ 2 < factor s := by
  induction k generalizing p path with
  | zero =>
    have eqn : 2 ^ 0 * (p - 1) + 1 = p := by simp; omega
    rw [eqn] at hbad
    exact False.elim (hbad (start_mem hpath))
  | succ k ih =>
    cases path with
    | nil => simp at hlen
    | cons s ss =>
      by_cases hs : factor s = 2
      · obtain ⟨hp', heq⟩ := shift_two hp hs
        have hbad' : ¬ P (2 ^ k * (next s p - 1) + 1) := by
          simpa only [heq, Nat.pow_succ, Nat.mul_assoc] using hbad
        obtain ⟨pre, t, post, he, hk, hpre, ht⟩ :=
          ih hp' (by simpa using hlen) hpath.2 hbad'
        refine ⟨s :: pre, t, post, by simp [he], by simpa using hk, ?_, ht⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hs
        · exact hpre u hu
      · refine ⟨[], s, ss, rfl, by simp, by simp, ?_⟩
        have := two_le_factor s
        omega

end PrimePathBarrier
