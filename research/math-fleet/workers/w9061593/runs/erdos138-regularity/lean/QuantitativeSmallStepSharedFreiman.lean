import SmallPositiveSharedFreimanStep

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators

/-- Given an ordinary integer horizon H with C H² ≤ p, the common
Freiman charts have a single genuine positive step of drift at most
p/C, and a quantitative power length in H. Every original translate
retains its own affine intercept and all of its original marked sites. -/
theorem quantitative_small_step_shared_freiman {p : ℕ} [Fact p.Prime]
    {I : Type*} [Fintype I] {V : I → Type*} [∀ i, AddCommGroup (V i)]
    (A : I → Finset (ZMod p)) (nonempty : ∀ i, (A i).Nonempty)
    (f : ∀ i, ZMod p → V i)
    (laws : ∀ i, IsAddFreimanHom 6 (A i : Set (ZMod p)) Set.univ (f i))
    (r : I → ℕ) (rankPos : ∀ i, 1 ≤ r i)
    (dense : ∀ i, 1 ≤ density (A i)*(4:ℝ)^(r i)) :
    ∃ sets : I → Finset (AddChar (ZMod p) ℂ),
      (∀ i, (sets i).card ≤ ⌈128*(Real.log 2+
        ((4096*(r i)^2*(r i+2)^2 : ℕ) : ℝ)*Real.log (1/density (A i)))⌉₊) ∧
      ∀ (C H : ℕ) (R ρ : ℝ), 1 < H → H < p → C*H^2 ≤ p → 1 ≤ R →
        ((∑ i, (sets i).card : ℕ) : ℝ) ≤ R → 0 < ρ → ρ ≤ 1 →
        (∀ i, ρ ≤ density (A i)/(8*max 1 ((sets i).card : ℝ))) →
        16*R*Real.log (64/ρ) ≤ Real.log (H:ℝ) →
        ∃ (q L : ℕ) (slope : ∀ i, V i),
          0 < q ∧ 0 < L ∧ (q:ZMod p) ≠ 0 ∧ C*(q*L) ≤ p ∧
          Real.exp (Real.log (H:ℝ)/(16*R)) ≤ (L:ℝ) ∧
          ∀ i (a : ZMod p), ∃ b : V i, ∀ j < L, a+j • (q:ZMod p) ∈ A i →
            f i (a+j • (q:ZMod p)) = b+j • slope i := by
  obtain ⟨sets, joint, rank, total, step⟩ :=
    shared_freiman_small_step_all_translates A nonempty f laws r rankPos dense
  refine ⟨sets, rank, ?_⟩
  intro C H R ρ Hlarge Hp window Rlarge Rall ρpos ρone radius logBudget
  have rankReal : (joint.card : ℝ) ≤ R :=
    (show (joint.card : ℝ) ≤ ((∑ i, (sets i).card : ℕ) : ℝ) by exact_mod_cast total).trans Rall
  obtain ⟨m, L, mp, lp, bins, size, scale, length⟩ :=
    exists_quantitative_bohr_parameters (H:ℝ) R ρ joint.card (by exact_mod_cast Hlarge)
      Rlarge rankReal ρpos ρone logBudget
  have slots : (m+1)^(2*joint.card) ≤ H := (by exact_mod_cast bins : (m+1)^(2*joint.card) < H).le
  have smallL : L ≤ H := by
    exact_mod_cast (by linarith [show (0:ℝ) ≤ L by positivity] : (L:ℝ) ≤ H)
  obtain ⟨q, slope, qp, qb, nz, affine⟩ :=
    step m L H mp Hp slots (fun i => scale.trans (radius i))
  have drift : C*(q*L) ≤ p := by
    calc
      C*(q*L) ≤ C*(H*H) := Nat.mul_le_mul_left C (Nat.mul_le_mul qb smallL)
      _ = C*H^2 := by ring
      _ ≤ p := window
  exact ⟨q, L, slope, qp, lp, nz, drift, length, affine⟩

end E138Regularity.Higher
