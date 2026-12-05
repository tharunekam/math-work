import W96TwoStrideEndpoint
import Mathlib.Data.Nat.Prime.Infinite

/-! A single infinite Sidon set containing matched blocks at steps one and p.
The nested finite-stage argument follows the classical Erdős–Krückeberg
construction and the canonical proof of Erdős 329. -/

namespace W96TwoStrideInfinite

open Finset W96AffineSlope W96TwoStrideEndpoint

/-- Two separated p²-term progressions contain copies of the same set of indices.
The integer estimate controls the relative loss as the scale parameter grows. -/
def Matched (A : Set ℕ) (j : ℕ) : Prop :=
  ∃ (p u c : ℕ) (E : Finset ℕ), p.Prime ∧ j < p ∧ j < u ∧ 2*p^2 < c ∧
    E ⊆ range (p^2) ∧ E.Nonempty ∧ j * (p-E.card) ≤ p ∧
    ∀ x ∈ E, u+x ∈ A ∧ u+aff p c x ∈ A

private theorem enlarge {A B : Set ℕ} {j : ℕ} (sub : A ⊆ B) (h : Matched A j) :
    Matched B j := by
  obtain ⟨p, u, c, E, prime, jp, ju, gap, box, pos, size, marks⟩ := h
  exact ⟨p, u, c, E, prime, jp, ju, gap, box, pos, size,
    fun x hx => ⟨sub (marks x hx).1, sub (marks x hx).2⟩⟩

/-- Extend any finite Sidon prefix by matched blocks with prescribed relative loss. -/
theorem extend (F : Finset ℕ) (sidF : IsSidon (F : Set ℕ)) (j : ℕ) :
    ∃ T : Finset ℕ, F ⊆ T ∧ IsSidon (T : Set ℕ) ∧ Matched (T : Set ℕ) j := by
  classical
  let K := F.card.choose 2
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes ((j+1)*(2*K+1)+j+3)
  have hlarge : j*(2*K+1)+(2*K+1)+j+3 ≤ p := by
    simpa only [Nat.add_mul, one_mul] using hp
  obtain ⟨B, c, box, count, gap, _, _, sidG⟩ := prime_endpoint p prime
  let G := B ∪ B.image (aff p c)
  let m := F.sup id
  let w := G.sup id
  let u := 2*m+w+j+1
  obtain ⟨R, _, size, joined⟩ := attach_after_deletion F G sidF sidG
    (B := m) (W := w) (u := u)
    (fun _ hx => le_sup (f := id) hx) (fun _ hx => le_sup (f := id) hx)
    (by dsimp [u]; omega) (by dsimp [u]; omega)
  change R.card ≤ K at size
  let T := F ∪ (G \ R).image (fun x => u+x)
  have sidT : IsSidon (T : Set ℕ) := by
    simpa only [T, coe_union, coe_image, coe_sdiff] using joined
  let first := B.filter fun x => x ∈ R
  let second := B.filter fun x => aff p c x ∈ R
  let E := B \ (first ∪ second)
  have lim1 : first.card ≤ R.card := card_le_card (fun _ hx => (mem_filter.mp hx).2)
  have lim2 : second.card ≤ R.card := by
    apply card_le_card_of_injOn (aff p c)
    · exact fun _ hx => (mem_filter.mp hx).2
    · intro x _ y _ e
      change p*x+c = p*y+c at e
      exact Nat.eq_of_mul_eq_mul_left prime.pos (Nat.add_right_cancel e)
  have cover : B ⊆ E ∪ (first ∪ second) := by
    intro x hx
    by_cases removed : x ∈ first ∪ second
    · exact mem_union_right _ removed
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, removed⟩)
  have cardB : B.card ≤ E.card + 2*R.card := by
    have h := (card_le_card cover).trans (card_union_le E (first ∪ second))
    have hu := card_union_le first second
    omega
  have loss : p-E.card ≤ 2*K+1 := by omega
  have survives {x : ℕ} (hx : x ∈ E) : x ∈ B ∧ x ∉ R ∧ aff p c x ∉ R := by
    obtain ⟨b, h⟩ := mem_sdiff.mp hx
    exact ⟨b, fun r => h (mem_union_left _ (show x ∈ first from mem_filter.mpr ⟨b,r⟩)),
      fun r => h (mem_union_right _ (show x ∈ second from mem_filter.mpr ⟨b,r⟩))⟩
  refine ⟨T, subset_union_left, sidT, p, u, c, E, prime, by omega,
    by dsimp [u]; omega, gap, fun _ hx => box (survives hx).1,
    card_pos.mp (by omega), (Nat.mul_le_mul_left j loss).trans (by omega), ?_⟩
  intro x hx
  obtain ⟨bx, rx, ax⟩ := survives hx
  have one : x ∈ G \ R := mem_sdiff.mpr ⟨mem_union_left _ bx, rx⟩
  have two : aff p c x ∈ G \ R := mem_sdiff.mpr
    ⟨mem_union_right _ (mem_image.mpr ⟨x,bx,rfl⟩), ax⟩
  exact ⟨mem_union_right _ (mem_image.mpr ⟨_,one,rfl⟩),
    mem_union_right _ (mem_image.mpr ⟨_,two,rfl⟩)⟩

private abbrev Stage := {F : Finset ℕ // IsSidon (F : Set ℕ)}

private noncomputable def stage (start : Stage) : ℕ → Stage
  | 0 => start
  | j+1 =>
    let e := extend (stage start j).1 (stage start j).2 j
    ⟨e.choose, e.choose_spec.2.1⟩

/-- Every finite Sidon set belongs to a single infinite Sidon set containing the
paired near-full blocks at arbitrarily large prime-square scales. -/
theorem infinite_matched (F : Finset ℕ) (sidF : IsSidon (F : Set ℕ)) :
    ∃ A : Set ℕ, (F : Set ℕ) ⊆ A ∧ A.Infinite ∧ IsSidon A ∧ ∀ j, Matched A j := by
  let s := stage ⟨F,sidF⟩
  let A : Set ℕ := ⋃ j, ((s j).1 : Set ℕ)
  have step (j : ℕ) : (s j).1 ⊆ (s (j+1)).1 ∧ Matched ((s (j+1)).1 : Set ℕ) j :=
    ⟨(extend (s j).1 (s j).2 j).choose_spec.1, (extend (s j).1 (s j).2 j).choose_spec.2.2⟩
  have mono : Monotone (fun j => (s j).1) := monotone_nat_of_le_succ fun j => (step j).1
  have into (j : ℕ) : ((s j).1 : Set ℕ) ⊆ A := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨j, hx⟩
  have locate {x : ℕ} (hx : x ∈ A) : ∃ j, x ∈ (s j).1 := by
    change x ∈ ⋃ j : ℕ, ((s j).1 : Set ℕ) at hx
    exact Set.mem_iUnion.mp hx
  have hpeak (j : ℕ) : Matched A j := enlarge (into (j+1)) (step j).2
  refine ⟨A, into 0, ?_, ?_, hpeak⟩
  · intro finite
    obtain ⟨m, bound⟩ := finite.bddAbove
    obtain ⟨_, u, _, E, _, _, high, _, _, nonempty, _, marks⟩ := hpeak m
    obtain ⟨x, hx⟩ := nonempty
    have small : u+x ≤ m := bound (marks x hx).1
    omega
  · intro a ha b hb c hc d hd eqn
    obtain ⟨i, hi⟩ := locate ha
    obtain ⟨j, hj⟩ := locate hb
    obtain ⟨k, hk⟩ := locate hc
    obtain ⟨l, hl⟩ := locate hd
    let m := max (max i j) (max k l)
    exact (s m).2 a (mono (by dsimp [m]; omega : i ≤ m) hi)
      b (mono (by dsimp [m]; omega : j ≤ m) hj)
      c (mono (by dsimp [m]; omega : k ≤ m) hk)
      d (mono (by dsimp [m]; omega : l ≤ m) hl) eqn

end W96TwoStrideInfinite
