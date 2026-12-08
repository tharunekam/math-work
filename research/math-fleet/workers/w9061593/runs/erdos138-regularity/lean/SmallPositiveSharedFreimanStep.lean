import SharedStepAllTranslates

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators

/-- Pigeonhole only among the first H+1 *ordinary* residues. The
resulting step has a positive ordinary representative at most H and
simultaneously satisfies every prescribed character constraint. -/
theorem small_positive_original_bohr_step {p H m : ℕ} [Fact p.Prime]
    (S : Finset (AddChar (ZMod p) ℂ)) (mp : 0 < m) (hp : H < p)
    (slots : (m+1)^(2*S.card) ≤ H) :
    ∃ q : ℕ, 0 < q ∧ q ≤ H ∧ (q : ZMod p) ≠ 0 ∧
      (q : ZMod p) ∈ complexBohr S (4/(m:ℝ)) := by
  classical
  let col (i : Fin (H+1)) := phaseColor S m (i.val : ZMod p)
  have collision : ∃ i j : Fin (H+1), i < j ∧ col i = col j := by
    by_contra! no
    have injection : Function.Injective col := by
      intro i j same
      rcases lt_trichotomy i j with small | eq | large
      · exact (no i j small same).elim
      · exact eq
      · exact (no j i large same.symm).elim
    have card := Fintype.card_le_of_injective _ injection
    rw [Fintype.card_fin, phaseColorSpace_card] at card
    omega
  obtain ⟨i, j, ij, equal⟩ := collision
  let q := j.val-i.val
  have qp : 0 < q := Nat.sub_pos_of_lt ij
  have bound : q ≤ H := by have hj := j.isLt; dsimp [q]; omega
  have nz : (q : ZMod p) ≠ 0 := by
    intro zero
    have val := congrArg ZMod.val zero
    rw [ZMod.val_natCast_of_lt (bound.trans_lt hp), ZMod.val_zero] at val
    omega
  refine ⟨q, qp, bound, nz, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  intro χ hχ
  have h := same_phaseColor_bohr S m mp (j.val : ZMod p) (i.val : ZMod p) equal.symm χ hχ
  simpa only [q, Nat.cast_sub (le_of_lt ij : i.val ≤ j.val)] using h.le

/-- All sparse original rows are straightened on every translate by a
single *positive ordinary* step inside the prescribed geometric drift budget. -/
theorem shared_freiman_small_step_all_translates {p:ℕ} [Fact p.Prime]
    {I:Type*} [Fintype I] {H:I→Type*} [∀ i,AddCommGroup (H i)]
    (A:I→Finset (ZMod p)) (non:∀ i,(A i).Nonempty)
    (F:∀ i,ZMod p→H i) (laws:∀ i,IsAddFreimanHom 6 (A i:Set (ZMod p)) Set.univ (F i))
    (r:I→ℕ) (rpos:∀ i,1≤r i) (dense:∀ i,1≤density (A i)*(4:ℝ)^(r i)) :
    ∃ (sets:I→Finset (AddChar (ZMod p) ℂ)) (joint:Finset (AddChar (ZMod p) ℂ)),
      (∀ i,(sets i).card≤⌈128*(Real.log 2+
        ((4096*(r i)^2*(r i+2)^2:ℕ):ℝ)*Real.log (1/density (A i)))⌉₊) ∧
      joint.card≤∑ i,(sets i).card ∧
      ∀ m L bound : ℕ, 0 < m → bound<p → (m+1)^(2*joint.card)≤bound →
        (∀ i,2*(L:ℝ)*(4/(m:ℝ))≤density (A i)/(8*max 1 ((sets i).card:ℝ))) →
        ∃ (q:ℕ) (slope:∀ i,H i), 0<q ∧ q≤bound ∧ (q:ZMod p)≠0 ∧
          ∀ i (a:ZMod p), ∃ b:H i, ∀ j<L, a+j • (q:ZMod p)∈A i →
            F i (a+j • (q:ZMod p))=b+j • slope i := by
  classical
  choose sets ψ rank zero add diff using (fun i=>
    freiman_dyadic_bohr_extension (A i) (non i) (F i) (laws i) (r i) (rpos i) (dense i))
  let joint := (univ:Finset I).biUnion sets
  have count : joint.card≤∑ i,(sets i).card := Finset.card_biUnion_le
  refine ⟨sets,joint,rank,count,?_⟩
  intro m L bound hm fits size scale
  obtain ⟨q,qp,smallQ,nz,hq⟩ := small_positive_original_bohr_step joint hm fits size
  have small (i:I) : (q:ZMod p)∈complexBohr (sets i) (4/(m:ℝ)) := by
    apply Finset.mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro χ hχ
    exact (Finset.mem_filter.mp hq).2 χ (Finset.mem_biUnion.mpr ⟨i,mem_univ _,hχ⟩)
  refine ⟨q,fun i=>ψ i (q:ZMod p),qp,smallQ,nz,?_⟩
  intro i a
  exact affine_on_translated_intersection (A i:Set (ZMod p)) (F i) (ψ i) (diff i) (q:ZMod p) L
    (locally_additive_differences_on_progression (sets i) _ _ (by positivity)
      (ψ i) (zero i) (add i) (q:ZMod p) (small i) L (scale i)) a

end E138Regularity.Higher