import W69Circuit
import W69ContextFree
import Mathlib.Computability.DFA
import Mathlib.Data.Finset.Sum

/-! # Linear counting for Sidon sets recognized by finite digit automata -/

namespace W69Automaton

open W69CNF (value)

/-- Values of the words a DFA accepts at any of the selected lengths. -/
def values {σ : Type*} {b n : ℕ} (M : DFA (Fin b) σ) (I : Finset (Fin (n+1))) : Set ℕ :=
  {x | ∃ i ∈ I, ∃ w, w ∈ M.accepts ∧ w.length = i.val ∧ value w = x}

private inductive Node (σ : Type*)
  | entry (s : σ) (len : ℕ)
  | output

private def support {σ b n} (M : DFA (Fin b) σ) (I : Finset (Fin (n+1))) :
    Node σ → Set ℕ
  | .entry s k => {x | k ≤ n ∧ ∃ w, w.length = k ∧ M.evalFrom s w ∈ M.accept ∧ value w = x}
  | .output => values M I

private abbrev Edge (σ : Type*) (b n : ℕ) := (σ × Fin b × Fin n) ⊕ Fin (n+1)

private def src {σ b n} (M : DFA (Fin b) σ) : Edge σ b n → Node σ
  | .inl (s,d,k) => .entry (M.step s d) k.val
  | .inr i => .entry M.start i.val

private def dest {σ b n} : Edge σ b n → Node σ
  | .inl (s,_,k) => .entry s (k.val+1)
  | .inr _ => .output

private def weight {σ b n} : Edge σ b n → ℕ
  | .inl (_,d,k) => d.val * b^k.val
  | .inr _ => 0

private def rank {σ} (n : ℕ) : Node σ → ℕ
  | .entry _ k => k
  | .output => n+1

private theorem empty_word_entry {σ b n} (M : DFA (Fin b) σ) (I : Finset (Fin (n+1))) (s : σ) :
    (support M I (.entry s 0)).Subsingleton := by
  rintro _ ⟨_,u,hu,_,rfl⟩ _ ⟨_,v,hv,_,rfl⟩
  rw [List.length_eq_zero_iff.mp hu, List.length_eq_zero_iff.mp hv]

/-- The transition graph has one wire per state, digit, and suffix length,
plus one output wire per allowed word length. The Sidon hypothesis is local
to the selected lengths. -/
theorem cardinal_bound {σ : Type*} [Fintype σ] {b n : ℕ} (M : DFA (Fin b) σ)
    (I : Finset (Fin (n+1))) (hs : IsSidon (values M I)) :
    (values M I).Finite ∧ (values M I).ncard ≤ Fintype.card σ * b * n + I.card := by
  classical
  by_cases hi : I = ∅
  · subst I
    simp [values]
  by_cases small : (values M I).Subsingleton
  · have hc := (Set.ncard_le_one small.finite).2 (fun _ hx _ hy => small hx hy)
    have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hi)
    exact ⟨small.finite, hc.trans (by omega)⟩
  let E : Finset (Edge σ b n) := Finset.univ.disjSum I
  obtain ⟨hf,hc⟩ := W69Circuit.ncard_le_wires E (src M) dest weight (rank n)
      (support M I) .output hs small (by
    intro e _
    rcases e with ⟨s,d,k⟩ | i
    · exact Nat.lt_succ_self _
    · exact i.isLt) (by
    intro e he x hx
    rcases e with ⟨s,d,k⟩ | i
    · obtain ⟨_,w,hl,hw,rfl⟩ := hx
      refine ⟨k.isLt, d::w, by simp [hl], hw, ?_⟩
      simp only [value, weight, hl, Nat.add_comm]
    · obtain ⟨_,w,hl,hw,rfl⟩ := hx
      exact ⟨i, Finset.inr_mem_disjSum.mp he, w, hw, hl, (Nat.add_zero _).symm⟩) (by
    intro g hg x hx
    cases g with
    | output =>
      obtain ⟨i,hi,w,hw,hl,rfl⟩ := hx
      refine ⟨Sum.inr i, Finset.inr_mem_disjSum.mpr hi, rfl, value w, ?_, Nat.add_zero _⟩
      exact ⟨by have := i.isLt; omega, w, hl, hw, rfl⟩
    | entry s k =>
      obtain ⟨hk,w,hl,hw,rfl⟩ := hx
      cases w with
      | nil =>
        have he : 0 = k := hl
        subst k
        exact (hg (empty_word_entry M I s)).elim
      | cons d w =>
        have hlen : w.length+1 = k := hl
        let j : Fin n := ⟨w.length, by omega⟩
        let e : Edge σ b n := .inl (s,d,j)
        refine ⟨e, Finset.inl_mem_disjSum.mpr (Finset.mem_univ _),
          congrArg (fun l => Node.entry s l) hlen, value w, ?_, ?_⟩
        · exact ⟨by change w.length ≤ n; omega, w, rfl, hw, rfl⟩
        · exact Nat.add_comm _ _)
  refine ⟨hf, hc.trans_eq ?_⟩
  simp only [E, Finset.card_disjSum, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Nat.mul_assoc]

/-- Among positive integers below `b^n`, a Sidon set with a regular canonical
digit language has at most linearly many elements in the digit bound `n`.
Taking all lengths is equivalent to padding shorter words with leading zeros. -/
theorem canonical_regular_sidon {b : ℕ} (hb : 2 ≤ b) {A : Set ℕ} (hs : IsSidon A)
    (hreg : (W69ContextFree.digitsOf b hb A).IsRegular) :
    ∃ K : ℕ, ∀ n : ℕ, (A ∩ Set.Icc 1 (b^n-1)).ncard ≤ K*n+1 := by
  classical
  obtain ⟨σ, _, M, hM⟩ := hreg
  refine ⟨Fintype.card σ * b + 1, fun n => ?_⟩
  let I := (Finset.univ : Finset (Fin (n+1)))
  have same : values M I = A ∩ Set.Icc 1 (b^n-1) := by
    ext x
    constructor
    · rintro ⟨i,_,w,hw,hl,rfl⟩
      rw [hM] at hw
      obtain ⟨x,hx,hpos,rfl⟩ := hw
      rw [W69Padded.canonical_value]
      rw [W69Padded.canonical_length] at hl
      have hi := i.isLt
      have hlt := (Nat.digits_length_le_iff (b := b) (k := n) (by omega) x).mp (by omega)
      exact ⟨hx,hpos,by omega⟩
    · rintro ⟨hx,hpos,hbound⟩
      let w := W69Padded.canonical b hb x
      have hpow : 0 < b^n := pow_pos (by omega) _
      have hl : w.length ≤ n := by
        rw [show w = W69Padded.canonical b hb x by rfl, W69Padded.canonical_length]
        exact (Nat.digits_length_le_iff (by omega) _).mpr (by omega)
      let i : Fin (n+1) := ⟨w.length,by omega⟩
      refine ⟨i, Finset.mem_univ _, w, ?_, rfl, W69Padded.canonical_value _ _ _⟩
      rw [hM]
      exact ⟨x,hx,hpos,rfl⟩
  have sid : IsSidon (values M I) := same.symm ▸ Set.IsSidon.subset hs Set.inter_subset_left
  rw [← same]
  apply (cardinal_bound M I sid).2.trans
  simp only [I, Finset.card_univ, Fintype.card_fin, Nat.add_mul, one_mul, Nat.add_assoc, le_refl]

end W69Automaton
