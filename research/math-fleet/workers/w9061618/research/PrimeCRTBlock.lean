import ExponentialBlock
import GreedyProfile
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Data.Finset.Card

/-! Positive Ruzsa CRT representatives form a full finite Sidon block for every prime. -/

namespace DenseSidon.ExponentialBlock

/-- The unmasked CRT block for any prime has exactly p-1 positive representatives
strictly below p*(p-1). The two Sidon predicates use different binder orders. -/
theorem exists_positive_prime_block (p : ℕ) (hp : p.Prime) :
    ∃ Q : Finset ℕ, Q.card = p-1 ∧
      (∀ x ∈ Q, 0 < x ∧ x < p*(p-1)) ∧
      IsSidon (Q : Set ℕ) ∧ DenseSidon.Greedy.Sidon (fun x => x ∈ Q) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let q := p-1
  have pp := hp.two_le
  have qpos : 0 < q := by dsimp only [q]; omega
  have succQ : q+1 = p := by dsimp only [q]; omega
  have cp : q.Coprime (q+1) := by
    change Nat.gcd q (q+1) = 1
    rw [Nat.gcd_self_add_right, Nat.gcd_one_right]
  have cop : q.Coprime p := by simpa only [succQ] using cp
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  let g : ZMod p := u
  have gne : g ≠ 0 := Units.ne_zero u
  have order : orderOf g = q := by
    change orderOf (u : ZMod p) = p-1
    rw [orderOf_units, hu, Nat.card_eq_fintype_card, ZMod.card_units]
  let raw (i : ℕ) := (Nat.chineseRemainder cop i (g^i).val).val
  have index (i : ℕ) : Nat.ModEq q (raw i) i :=
    (Nat.chineseRemainder cop i (g^i).val).property.1
  have fieldValue (i : ℕ) : (raw i : ZMod p) = g^i := by
    have h := (Nat.chineseRemainder cop i (g^i).val).property.2
    exact ((ZMod.natCast_eq_natCast_iff (raw i) (g^i).val p).2 h).trans (ZMod.natCast_zmod_val _)
  have positive (i : ℕ) : 0 < raw i := by
    apply Nat.pos_of_ne_zero
    intro z
    have h := fieldValue i
    rw [z, Nat.cast_zero] at h
    exact (pow_ne_zero i gne) h.symm
  have bound (i : ℕ) : raw i < p*q := by
    have h := Nat.chineseRemainder_lt_mul cop i (g^i).val (Nat.ne_of_gt qpos) hp.ne_zero
    simpa only [Nat.mul_comm q p] using h
  let Q := (Finset.range q).image raw
  have inj : Set.InjOn raw ((Finset.range q : Finset ℕ) : Set ℕ) := by
    intro i hi j hj eq
    have left := index i
    rw [eq] at left
    have m := left.symm.trans (index j)
    change i%q = j%q at m
    rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hi), Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] at m
  have card : Q.card = q := (Finset.card_image_of_injOn inj).trans (Finset.card_range q)
  have mem {x : ℕ} : x ∈ Q ↔ ∃ i < q, x = raw i := by
    constructor
    · intro hx
      obtain ⟨i, hi, e⟩ := Finset.mem_image.mp hx
      exact ⟨i, Finset.mem_range.mp hi, e.symm⟩
    · rintro ⟨i, hi, e⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, e.symm⟩
  have normalized (i : ℕ) : 0 + (1*raw i+0)%(p*q) = raw i := by
    simp only [Nat.one_mul, Nat.add_zero, Nat.zero_add, Nat.mod_eq_of_lt (bound i)]
  have template := affine_crt_sidon (p := p) (q := q) (f := 1) (t := 0) (B := 0)
    g order cop (Nat.gcd_one_right _) (fun _ => True)
  change IsSidon {x : ℕ | ∃ i < q, True ∧ x = 0 + (1*raw i+0)%(p*q)} at template
  have target : IsSidon {x : ℕ | ∃ i < q, x = raw i} := by
    simpa only [normalized, true_and] using template
  have setEq : (Q : Set ℕ) = {x : ℕ | ∃ i < q, x = raw i} := Set.ext (fun _ => mem)
  have releaseSidon : IsSidon (Q : Set ℕ) := setEq.symm ▸ target
  refine ⟨Q, card, ?_, releaseSidon, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem.mp hx
    exact ⟨positive i, bound i⟩
  · intro a b c d ha hb hc hd eq
    exact releaseSidon a ha c hc b hb d hd eq

end DenseSidon.ExponentialBlock

#print axioms DenseSidon.ExponentialBlock.exists_positive_prime_block
