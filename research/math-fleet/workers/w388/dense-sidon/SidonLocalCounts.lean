prelude
import SidonPrefixCompactness

namespace DenseSidon.LocalCounts

def Sidon (A : Nat → Prop) : Prop :=
  ∀ a, A a → ∀ b, A b → ∀ c, A c → ∀ d, A d → a+c=b+d →
    (a=b ∧ c=d) ∨ (a=d ∧ c=b)

/-- Compactness for prefix counting functions whose values depend on membership
through N. The resulting limit has unbounded counting function, in addition to
all the specified eventual power bounds. -/
theorem choose_sidon (C T : Nat → Nat) (count : (Nat → Prop) → Nat → Nat)
    (local_count : ∀ A B N, (∀ t, t ≤ N → (A t ↔ B t)) → count A N = count B N)
    (finite : ∀ m : Nat, ∃ S : Nat → Prop, Sidon S ∧
      ∀ k N : Nat, 2 < k → k ≤ m → T k ≤ N → N ≤ m →
        N^(k-2) ≤ C k^(2*k) * (count S N)^(2*k)) :
    ∃ A : Nat → Prop, Sidon A ∧ (∀ B, ∃ N, B < count A N) ∧
      ∀ k N : Nat, 2 < k → T k ≤ N → N^(k-2) ≤ C k^(2*k) * (count A N)^(2*k) := by
  let S := fun m => Classical.choose (finite m)
  let f := fun m t => @decide (S m t) (Classical.propDecidable _)
  obtain ⟨a, agree⟩ := cofinal_prefix_limit f
  let A := fun t => a t = true
  have same (m t) (h : f m t = a t) : S m t ↔ A t := by
    change S m t ↔ a t = true
    rw [← h]
    simp [f]
  have sid : Sidon A := by
    intro i hi j hj k hk l hl e
    let width := i+j+k+l+1
    obtain ⟨m, _, hm⟩ := agree width 0
    exact (Classical.choose_spec (finite m)).1 i ((same m i (hm i (by dsimp [width]; omega))).2 hi)
      j ((same m j (hm j (by dsimp [width]; omega))).2 hj)
      k ((same m k (hm k (by dsimp [width]; omega))).2 hk)
      l ((same m l (hm l (by dsimp [width]; omega))).2 hl) e
  have bounds (k N) (hk : 2 < k) (hN : T k ≤ N) :
      N^(k-2) ≤ C k^(2*k) * (count A N)^(2*k) := by
    obtain ⟨m, hm, he⟩ := agree (N+1) (max k N)
    have same_count := local_count (S m) A N (fun t h => same m t (he t (by omega)))
    have h : N^(k-2) ≤ C k^(2*k) * (count (S m) N)^(2*k) :=
      (Classical.choose_spec (finite m)).2 k N hk (Nat.le_trans (Nat.le_max_left _ _) hm) hN
        (Nat.le_trans (Nat.le_max_right _ _) hm)
    rwa [same_count] at h
  refine ⟨A, sid, ?_, bounds⟩
  intro B
  let M := C 3^6 * B^6
  let N := max (T 3) (M+1)
  have hN := Nat.le_max_right (T 3) (M+1)
  have h := bounds 3 N (by decide) (Nat.le_max_left _ _)
  have hh : N ≤ C 3^6 * (count A N)^6 := by simpa using h
  refine ⟨N, Classical.byContradiction (fun neg => ?_)⟩
  have hsmall : count A N ≤ B := by omega
  have hu : C 3^6 * (count A N)^6 ≤ M := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsmall 6)
  change M+1 ≤ N at hN
  omega

#print axioms choose_sidon
end DenseSidon.LocalCounts
