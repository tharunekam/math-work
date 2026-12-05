import EmptyArcLift
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

/-! Count empty starting positions by the two neighboring cyclic marks. -/

namespace W91.PhaseCount

private theorem brackets {M : ℕ} [NeZero M] (S : Finset (ZMod M)) (L K : ℕ)
    (cover : ∀ u : ZMod M, ∃ i : ℕ, i < L+K ∧ u+(i : ZMod M) ∈ S)
    (t : ZMod M) (empty : ∀ i : ℕ, i < L → t+(i : ZMod M) ∉ S) :
    ∃ a b : ℕ, a+b < K ∧ t-(a : ZMod M)-1 ∈ S ∧ t+(L : ZMod M)+(b : ZMod M) ∈ S := by
  classical
  have left : ∃ a : ℕ, t-(a : ZMod M)-1 ∈ S := by
    obtain ⟨i,hi,hs⟩ := cover (t-((L+K : ℕ) : ZMod M))
    let a := L+K-i-1
    have he : L+K=i+a+1 := by dsimp [a]; omega
    refine ⟨a,?_⟩
    have hz : t-((L+K : ℕ) : ZMod M)+(i : ZMod M)=t-(a : ZMod M)-1 := by
      rw [he]
      push_cast
      abel
    rwa [← hz]
  have right : ∃ b : ℕ, t+(L : ZMod M)+(b : ZMod M) ∈ S := by
    obtain ⟨b,_,hb⟩ := cover (t+(L : ZMod M))
    exact ⟨b,hb⟩
  let a := Nat.find left
  let b := Nat.find right
  refine ⟨a,b,?_,Nat.find_spec left,Nat.find_spec right⟩
  by_contra! bad
  obtain ⟨i,hi,hs⟩ := cover (t-(a : ZMod M))
  by_cases h₁ : i<a
  · let j := a-i-1
    have hj : j<a := by dsimp [j]; omega
    have ha : a=i+j+1 := by dsimp [j]; omega
    have hz : t-(a : ZMod M)+(i : ZMod M)=t-(j : ZMod M)-1 := by
      rw [ha]
      push_cast
      abel
    exact (Nat.find_min left hj) (hz ▸ hs)
  by_cases h₂ : i<a+L
  · let j := i-a
    have hj : j<L := by dsimp [j]; omega
    have hi' : i=a+j := by dsimp [j]; omega
    have hz : t-(a : ZMod M)+(i : ZMod M)=t+(j : ZMod M) := by
      rw [hi',Nat.cast_add]
      abel
    exact empty j hj (hz ▸ hs)
  · let j := i-a-L
    have hj : j<b := by dsimp [j]; omega
    have hi' : i=a+L+j := by dsimp [j]; omega
    have hz : t-(a : ZMod M)+(i : ZMod M)=t+(L : ZMod M)+(j : ZMod M) := by
      rw [hi']
      push_cast
      abel
    exact (Nat.find_min right hj) (hz ▸ hs)

private theorem twice_triangle (K : ℕ) :
    2*(∑ i ∈ Finset.range K, (i+1))=K*(K+1) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,Nat.mul_add,ih]
    ring

/-- If every length-(L+K) arc meets a cyclic Sidon set, the starting points of
length-L empty arcs number at most K(K+1)/2. Length L may be zero. The
strict bound on L+K ensures the neighboring directed difference is nonzero. -/
theorem empty_starts_le_triangle {M : ℕ} [NeZero M] (S T : Finset (ZMod M))
    (sidon : IsSidon (S : Set (ZMod M))) (L K : ℕ) (short : L+K<M)
    (cover : ∀ u : ZMod M, ∃ i : ℕ, i<L+K ∧ u+(i : ZMod M) ∈ S)
    (empty : ∀ t ∈ T, ∀ i : ℕ, i<L → t+(i : ZMod M) ∉ S) :
    T.card ≤ K*(K+1)/2 := by
  classical
  choose a b hab hleft hright using
    (fun t : ↥T => brackets S L K cover t.val (empty t.val t.property))
  let U : Finset (Σ _ : ℕ, ℕ) := (Finset.range K).sigma (fun i => Finset.range (i+1))
  let encode (t : ↥T) : ↥U :=
    ⟨⟨a t+b t,a t⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr (hab t), Finset.mem_range.mpr (by
        change a t < a t + b t + 1
        omega)⟩⟩
  have inj : Function.Injective encode := by
    intro t s he
    have hpair := congrArg Subtype.val he
    have hsum : a t+b t=a s+b s := congrArg Sigma.fst hpair
    have ha : a t=a s := congrArg (fun v : Σ _ : ℕ, ℕ => v.2) hpair
    have hb : b t=b s := by omega
    have eq : (t.val-(a t : ZMod M)-1)+(s.val+(L : ZMod M)+(b s : ZMod M)) =
        (s.val-(a s : ZMod M)-1)+(t.val+(L : ZMod M)+(b t : ZMod M)) := by
      rw [ha,hb]
      abel
    rcases sidon _ (hleft t) _ (hleft s) _ (hright s) _ (hright t) eq with h | h
    · apply Subtype.ext
      have e := congrArg (fun z : ZMod M => z+1+(a s : ZMod M)) h.1
      simpa only [ha,sub_add_cancel] using e
    · have hbound := hab t
      have small : a t+b t+L+1<M := by omega
      have zz : ((a t+b t+L+1 : ℕ) : ZMod M)=0 := by
        calc
          _ = (t.val+(L : ZMod M)+(b t : ZMod M))-(t.val-(a t : ZMod M)-1) := by
            push_cast
            abel
          _ = 0 := sub_eq_zero.mpr h.1.symm
      have en := congrArg ZMod.val zz
      rw [ZMod.val_natCast_of_lt small,ZMod.val_zero] at en
      omega
  have hcard : T.card ≤ U.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective encode inj
  have cardU : U.card=∑ i ∈ Finset.range K, (i+1) := by simp [U,Finset.card_sigma]
  rw [cardU] at hcard
  have eq := twice_triangle K
  omega

/-- Enough distinct short empty starts force a longer empty arc. -/
theorem longer_arc_of_many_starts {M : ℕ} [NeZero M] (S T : Finset (ZMod M))
    (sidon : IsSidon (S : Set (ZMod M))) (L K : ℕ) (short : L+K<M)
    (empty : ∀ t ∈ T, ∀ i : ℕ, i<L → t+(i : ZMod M) ∉ S)
    (many : K*(K+1)/2 < T.card) :
    ∃ t : ZMod M, ∀ i : ℕ, i<L+K → t+(i : ZMod M) ∉ S := by
  classical
  by_contra! cover
  exact (Nat.not_lt_of_ge (empty_starts_le_triangle S T sidon L K short cover empty)) many

/-- The complement of the forced longer arc contains the complete integer ruler. -/
theorem integer_bound_of_many_starts {M : ℕ} [NeZero M] (S T : Finset (ZMod M))
    (sidon : IsSidon (S : Set (ZMod M))) (L K : ℕ) (short : L+K<M)
    (empty : ∀ t ∈ T, ∀ i : ℕ, i<L → t+(i : ZMod M) ∉ S)
    (many : K*(K+1)/2 < T.card) :
    S.card ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (M-(L+K))) := by
  obtain ⟨t,ht⟩ := longer_arc_of_many_starts S T sidon L K short empty many
  exact W38.SingerWindows.full_ruler_from_empty_arc S sidon (L+K) short.le t ht

end W91.PhaseCount
