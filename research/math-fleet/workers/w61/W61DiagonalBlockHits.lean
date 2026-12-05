/- SPDX-License-Identifier: Apache-2.0 -/
import W19PrincipalResidual

namespace W61DiagonalBlockHits

open Ordinal Set W19PrincipalResidual W19NeighborhoodPruning

universe u

variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

/-- Remove the first `n` exceptional sets. -/
def prune (T : Set V) (D : ℕ → Set V) : ℕ → Set V
  | 0 => T
  | n + 1 => prune T D n \ D n

omit [LinearOrder V] [WellFoundedLT V] in
theorem mem_prune (T : Set V) (D : ℕ → Set V) (n : ℕ) (x : V) :
    x ∈ prune T D n ↔ x ∈ T ∧ ∀ i < n, x ∉ D i := by
  induction n with
  | zero => simp [prune]
  | succ n ih =>
    simp only [prune, Set.mem_sdiff, ih]
    constructor
    · rintro ⟨⟨hx,h⟩,hn⟩
      refine ⟨hx,fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact h i hlt
      · exact hn
    · rintro ⟨hx,h⟩
      exact ⟨⟨hx,fun i hi => h i (Nat.lt_succ_of_lt hi)⟩,h n (Nat.lt_succ_self n)⟩

/-- Every countable family of sets of smaller order type can be made bounded
simultaneously on a single full copy, with a separate bound for each set. -/
theorem bounded_on_full_copy [Countable V] [Nonempty V] [NoMaxOrder V]
    {a : Ordinal.{u}} (hV : typeLT V = ω ^ a)
    (T : Set V) (full : typeLT T = typeLT V)
    (D : ℕ → Set V) (small : ∀ i, typeLT (D i) < typeLT V) :
    ∃ W ⊆ T, typeLT W = typeLT V ∧
      ∀ i, ∃ z : V, ∀ y ∈ W, z < y → y ∉ D i := by
  classical
  obtain ⟨e, onto⟩ := exists_surjective_nat V
  have prefixFull (n : ℕ) : typeLT (prune T D n) = ω ^ a := by
    induction n with
    | zero => exact full.trans hV
    | succ n ih => exact delete_small hV _ ih _ ((small n).trans_eq hV)
  let T' (n : ℕ) (z : V) := prune T D n \ Set.Iic z
  have tailFull (n : ℕ) (z : V) : typeLT (T' n z) = ω ^ a :=
    delete_small hV _ (prefixFull n) _ ((bounded_prefix_small z).trans_eq hV)
  have next (n : ℕ) (z : V) :
      ∃ w : V, z < w ∧ typeLT (Set.Iic (e n)) ≤ typeLT (T' n z ∩ Set.Iio w : Set V) := by
    have mass : typeLT (Set.Iic (e n)) < typeLT (T' n z) := by
      rw [tailFull, ← hV]
      exact bounded_prefix_small _
    obtain ⟨w,hw,cutMass⟩ := block_cut (T' n z) mass
    exact ⟨w,lt_of_not_ge hw.2,cutMass⟩
  choose rise asc mass using next
  let cut : ℕ → V := Nat.rec (e 0) (fun n z => rise n z)
  have increasing : StrictMono cut := strictMono_nat_of_lt_succ (fun n => asc n (cut n))
  let block (n : ℕ) := T' n (cut n) ∩ Set.Iio (cut (n+1))
  let W := ⋃ n, block n
  refine ⟨W,?_,le_antisymm (type_set_le W) (prefixes_cofinal e onto _ ?_),?_⟩
  · intro y hy
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hy
    exact ((mem_prune T D n y).mp hn.1.1).1
  · intro n
    have hm : typeLT (Set.Iic (e n)) ≤ typeLT (block n) := mass n (cut n)
    let incl (x : block n) : W := ⟨x.val,Set.mem_iUnion.mpr ⟨n,x.property⟩⟩
    exact hm.trans (monoBound incl (fun _ _ h => h))
  · intro i
    refine ⟨cut (i+1),?_⟩
    intro y hy after
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hy
    have hi : i < n := by
      by_contra! h
      have upper : y < cut (n+1) := hn.2
      have bound : cut (n+1) ≤ cut (i+1) := increasing.monotone (Nat.succ_le_succ h)
      exact lt_irrefl _ ((after.trans upper).trans_le bound)
    exact ((mem_prune T D n y).mp hn.1.1).2 i hi

/-- On a triangle-free localized reservoir, every countable list of sufficiently
large independent blocks has one full copy whose tail hits each block.
At the same time every fixed vertex has boundedly many neighbors in the
order-theoretic sense on that copy. Thus hits persist beyond each cutoff,
while the intermediate neighbor may vary with the endpoint. -/
theorem eventually_hits_blocks [Countable V] [Nonempty V] {γ : Ordinal.{u}}
    (hV : typeLT V = ω ^ (ω ^ γ)) (G : SimpleGraph V) (free : G.CliqueFree 3)
    (S : Set V) (full : typeLT S = typeLT V)
    (no : ∀ I ⊆ S, G.IsIndepSet I → typeLT I ≠ typeLT V) :
    ∃ R ⊆ S, typeLT R = typeLT V ∧ ∃ θ < typeLT V,
      ∀ B : ℕ → Set V, (∀ i, B i ⊆ R ∧ G.IsIndepSet (B i) ∧ θ ≤ typeLT (B i)) →
      ∀ T ⊆ R, typeLT T = typeLT V →
      ∃ W ⊆ T, typeLT W = typeLT V ∧
        (∀ i, ∃ z : V, ∀ y ∈ W, z < y → ∃ x ∈ B i, G.Adj x y) ∧
        (∀ v : V, ∃ z : V, ∀ y ∈ W, z < y → ¬ G.Adj v y) := by
  classical
  letI : NoMaxOrder V := isSuccPrelimit_type_lt_iff.mp (hV ▸
    (isSuccLimit_opow_left isSuccLimit_omega0 (opow_ne_zero _ omega0_ne_zero)).isSuccPrelimit)
  obtain ⟨R,sub,rank,θ,hθ,stop⟩ := localize hV G S full no
  refine ⟨R,sub,rank,θ,hθ,?_⟩
  intro B good T hTR hT
  obtain ⟨U,hUT,hU,bounded⟩ := bounded_on_full_copy hV T hT
    (fun i => residual G R (B i)) (fun i => stop _ (good i).1 (good i).2.1 (good i).2.2)
  obtain ⟨e,onto⟩ := exists_surjective_nat V
  let D (i : ℕ) := R ∩ G.neighborSet (e i)
  have small (i : ℕ) : typeLT (D i) < typeLT V := by
    apply lt_of_le_of_ne (type_set_le _)
    apply no _ (fun _ hx => sub hx.1)
    intro x hx y hy hne
    exact G.isIndepSet_neighborSet_of_triangleFree free (e i) hx.2 hy.2 hne
  obtain ⟨W,hWU,hW,avoid⟩ := bounded_on_full_copy hV U hU D small
  refine ⟨W,hWU.trans hUT,hW,?_,?_⟩
  · intro i
    obtain ⟨z,hz⟩ := bounded i
    refine ⟨z,?_⟩
    intro y hy after
    by_contra! miss
    exact hz y (hWU hy) after ⟨hTR (hUT (hWU hy)),miss⟩
  · intro v
    obtain ⟨i,rfl⟩ := onto v
    obtain ⟨z,hz⟩ := avoid i
    exact ⟨z,fun y hy after adj => hz y hy after ⟨hTR (hUT (hWU hy)),adj⟩⟩

end W61DiagonalBlockHits
