import Mathlib

namespace Erdos601
universe u
open Ordinal SimpleGraph
def HasPathOrIndepSetOfType (α : Ordinal.{u}) : Prop :=
  ∀ G : SimpleGraph α.ToType,
    (∃ f : ℕ → α.ToType, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))) ∨
    (∃ s : Set α.ToType, G.IsIndepSet s ∧ typeLT s = α)
end Erdos601

section SourceFiniteColorObservations

namespace OrdinalRay

open Set Cardinal
open scoped Cardinal

/-- A selection principle for disjoint infinite sets of arbitrary sizes preserves
the size of every infinite union of fibers of a single finite coloring, all at once. -/
theorem preserve_finite_color_observations {V L : Type} [Finite L] (good : Set V → Prop)
    (select : ∀ (J : Type) [Fintype J] (D : J → Set V),
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) → (∀ i, ℵ₀ ≤ #(D i)) →
      ∃ S : Set V, good S ∧ ∀ i, #(D i) ≤ #(S ∩ D i : Set V))
    (c : V → L) :
    ∃ S : Set V, good S ∧ ∀ T : Set L, ℵ₀ ≤ #(c ⁻¹' T) →
      #(c ⁻¹' T) ≤ #(S ∩ c ⁻¹' T : Set V) := by
  classical
  let D (l : L) : Set V := c ⁻¹' {l}
  let J := {l : L // ℵ₀ ≤ #(D l)}
  let _ : Fintype J := Fintype.ofFinite J
  have dis (i j : J) (ne : i ≠ j) : Disjoint (D i.val) (D j.val) := by
    apply Set.disjoint_left.mpr
    intro x xi xj
    exact ne (Subtype.ext ((show c x = i.val from xi).symm.trans xj))
  obtain ⟨S,ok,hit⟩ := select J (fun l => D l.val) dis (fun l => l.property)
  refine ⟨S,ok,?_⟩
  intro T inf
  let A := c ⁻¹' T
  have cof : ℵ₀ ≤ (#A).ord.cof := Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr (Cardinal.isSuccLimit_ord inf))
  have few : #L < (#A).ord.cof := (Cardinal.lt_aleph0_iff_finite.mpr inferInstance).trans_le cof
  obtain ⟨l,B,sub,big,constant⟩ := Cardinal.infinite_pigeonhole_set (fun x : A => c x.val)
    (#A) le_rfl inf few
  have contained : B ⊆ D l := fun _ h => constant h
  have size : #A ≤ #(D l) := big.trans (Cardinal.mk_le_mk_of_subset contained)
  let j : J := ⟨l,inf.trans size⟩
  have nonempty : Nonempty B := Cardinal.mk_ne_zero_iff.mp (ne_of_gt (Cardinal.aleph0_pos.trans_le (inf.trans big)))
  let b := Classical.choice nonempty
  have belongs : l ∈ T := (constant b.property) ▸ (sub b.property)
  refine size.trans ((hit j).trans (Cardinal.mk_le_mk_of_subset ?_))
  rintro x ⟨hx,hl⟩
  refine ⟨hx,?_⟩
  change c x ∈ T
  rw [show c x = l from hl]
  exact belongs

/-- Transfer disjoint full-cardinality selection to arbitrary finite families,
allowing arbitrary overlaps and a different infinite size in every row. -/
theorem preserve_overlapping_finite_family {V I : Type} [Finite I] (good : Set V → Prop)
    (select : ∀ (J : Type) [Fintype J] (D : J → Set V),
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) → (∀ i, ℵ₀ ≤ #(D i)) →
      ∃ S : Set V, good S ∧ ∀ i, #(D i) ≤ #(S ∩ D i : Set V))
    (A : I → Set V) :
    ∃ S : Set V, good S ∧ ∀ i, ℵ₀ ≤ #(A i) → #(A i) ≤ #(S ∩ A i : Set V) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let c (x : V) (i : I) : Bool := decide (x ∈ A i)
  obtain ⟨S,ok,hit⟩ := preserve_finite_color_observations good select c
  refine ⟨S,ok,?_⟩
  intro i
  let T : Set (I → Bool) := {p | p i = true}
  have eq : c ⁻¹' T = A i := by ext x; simp [c,T]
  simpa only [eq] using hit T

end OrdinalRay


end SourceFiniteColorObservations

section SourceHomogeneousPairs

namespace OrdinalRay

universe u

/-- One cell of a finite colouring of an infinite subset of the natural numbers is infinite. -/
theorem infinite_colour_cell {C : Type u} [Finite C] (S : Set ℕ) (large : S.Infinite)
    (colour : ℕ → C) : ∃ c : C, {n : ℕ | n ∈ S ∧ colour n = c}.Infinite := by
  classical
  by_contra h
  have small (c : C) : {n : ℕ | n ∈ S ∧ colour n = c}.Finite := by
    by_contra hc
    exact h ⟨c, hc⟩
  apply large
  apply (Set.finite_iUnion small).subset
  intro n hn
  exact Set.mem_iUnion.mpr ⟨colour n, hn, rfl⟩

/-- Infinite Ramsey for pairs with an arbitrary finite palette. The entries of each pair
are read in subsequence order, so no symmetry assumption on the array is needed. -/
theorem homogeneous_pairs {C : Type u} [Finite C] (colour : ℕ → ℕ → C) :
    ∃ (f : ℕ → ℕ) (c : C), Function.Injective f ∧
      ∀ i j, i < j → colour (f i) (f j) = c := by
  classical
  let Reservoir := {S : Set ℕ // S.Infinite}
  let point (S : Reservoir) := S.property.nonempty.choose
  have mem (S : Reservoir) : point S ∈ S.val := S.property.nonempty.choose_spec
  let tail (S : Reservoir) := S.val \ {point S}
  have large (S : Reservoir) : (tail S).Infinite :=
    S.property.sdiff (Set.finite_singleton _)
  let key (S : Reservoir) := (infinite_colour_cell (tail S) (large S) (colour (point S))).choose
  let next (S : Reservoir) : Reservoir :=
    ⟨{n | n ∈ tail S ∧ colour (point S) n = key S},
      (infinite_colour_cell (tail S) (large S) (colour (point S))).choose_spec⟩
  let seq : ℕ → Reservoir := Nat.rec ⟨Set.univ, Set.infinite_univ⟩ (fun _ S => next S)
  have nested : Antitone (fun i => (seq i).val) := by
    apply antitone_nat_of_succ_le
    intro i n hn
    change n ∈ (next (seq i)).val at hn
    exact hn.1.1
  have later (i j : ℕ) (ij : i < j) : point (seq j) ∈ (next (seq i)).val :=
    nested (Nat.succ_le_of_lt ij) (mem (seq j))
  have apart (i j : ℕ) (ij : i < j) : point (seq i) ≠ point (seq j) := by
    intro eq
    exact (later i j ij).1.2 (Set.mem_singleton_iff.mpr eq.symm)
  obtain ⟨c, hc⟩ := infinite_colour_cell Set.univ Set.infinite_univ (fun i => key (seq i))
  let inds := Nat.nth (fun i => i ∈ (Set.univ : Set ℕ) ∧ key (seq i) = c)
  have inc : StrictMono inds := Nat.nth_strictMono hc
  have same (i : ℕ) : key (seq (inds i)) = c := (Nat.nth_mem_of_infinite hc i).2
  refine ⟨fun i => point (seq (inds i)), c, ?_, ?_⟩
  · intro i j eq
    rcases lt_trichotomy i j with h | h | h
    · exact (apart _ _ (inc h) eq).elim
    · exact h
    · exact (apart _ _ (inc h) eq.symm).elim
  · intro i j h
    exact (later _ _ (inc h)).2.trans (same i)

end OrdinalRay


end SourceHomogeneousPairs

section SourceRay

namespace OrdinalRay

universe u

def HasRay {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))

end OrdinalRay


end SourceRay

section SourceFiniteRayColumns

namespace OrdinalRay

open SimpleGraph

/-- A half-graph, with arbitrary diagonal and arbitrary edges in the opposite
direction, contains a simple ray. The two column labels may coincide. -/
theorem ray_of_upper_triangle {J : Type*} (G : SimpleGraph (J × ℕ))
    (i j : J) (f : ℕ → ℕ) (inject : Function.Injective f)
    (up : ∀ a b, a < b → G.Adj (i,f a) (j,f b)) : HasRay G := by
  let level (n : ℕ) := if n % 2 = 0 then n else n + 2
  have hlevel : Function.Injective level := by
    intro a b eq
    dsimp [level] at eq
    split_ifs at eq <;> omega
  let walk (n : ℕ) : J × ℕ := (if n % 2 = 0 then i else j, f (level n))
  refine ⟨walk, (fun _ _ eq => hlevel (inject (congrArg Prod.snd eq))), ?_⟩
  intro n
  by_cases hn : n % 2 = 0
  · have hn' : (n+1) % 2 ≠ 0 := by omega
    simpa only [walk, level, if_pos hn, if_neg hn'] using
      up n (n+1+2) (by omega)
  · have hn' : (n+1) % 2 = 0 := by omega
    simpa only [walk, level, if_neg hn, if_pos hn'] using
      (up (n+1) (n+2) (by omega)).symm

/-- For an arbitrary graph on finitely many countably infinite columns there
is a simple ray or one independent set with infinitely many vertices in each column. -/
theorem ray_or_finite_columns (k : ℕ) (G : SimpleGraph (Fin k × ℕ)) :
    HasRay G ∨ ∃ S : Set (Fin k × ℕ), G.IsIndepSet S ∧
        ∀ i : Fin k, {n : ℕ | (i,n) ∈ S}.Infinite := by
  classical
  let colour (a b : ℕ) (i j : Fin k) : Bool := decide (G.Adj (i,a) (j,b))
  obtain ⟨f, c, inject, homogeneous⟩ := homogeneous_pairs colour
  have entry (a b : ℕ) (ab : a < b) (i j : Fin k) :
      decide (G.Adj (i,f a) (j,f b)) = c i j :=
    congrFun (congrFun (homogeneous a b ab) i) j
  by_cases yes : ∃ i j, c i j = true
  · obtain ⟨i,j,h⟩ := yes
    exact Or.inl (ray_of_upper_triangle G i j f inject (fun a b ab =>
      of_decide_eq_true ((entry a b ab i j).trans h)))
  right
  have noedge (i j : Fin k) (a b : ℕ) (ab : a < b) : ¬ G.Adj (i,f a) (j,f b) := by
    intro edge
    apply yes
    exact ⟨i, j, (entry a b ab i j).symm.trans (decide_eq_true edge)⟩
  let number (x : Fin k × ℕ) := Nat.pair x.1.val x.2
  have number_inj : Function.Injective number := by
    rintro ⟨i,n⟩ ⟨j,m⟩ eq
    obtain ⟨ij,nm⟩ := Nat.pair_eq_pair.mp eq
    exact Prod.ext (Fin.ext ij) nm
  let pick (x : Fin k × ℕ) : Fin k × ℕ := (x.1, f (number x))
  refine ⟨Set.range pick, (isIndepSet_iff G).2 ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ ne adj
    rcases lt_trichotomy (number x) (number y) with lt | eq | gt
    · exact noedge x.1 y.1 _ _ lt adj
    · exact ne (congrArg pick (number_inj eq))
    · exact noedge y.1 x.1 _ _ gt adj.symm
  · intro i
    let times (n : ℕ) := f (number (i,n))
    have ti : Function.Injective times := by
      intro m n eq
      exact congrArg Prod.snd (number_inj (inject eq))
    apply (Set.infinite_range_of_injective ti).mono
    rintro _ ⟨n,rfl⟩
    exact ⟨(i,n),rfl⟩

end OrdinalRay


end SourceFiniteRayColumns

section SourceWeightedRaylessRepresentatives

/-! In a ray-free graph, countably many left representatives and right vertices
give an infinite empty rectangle. Exact neighborhood buckets can be expanded. -/

namespace OrdinalRay

open SimpleGraph Set Cardinal
open scoped Cardinal

universe u

/-- Every infinite subsequence of buckets with cardinalities tending to the
ambient cardinal has a union of the ambient size. -/
theorem large_union_from_cofinal_bucket_sizes {X : Type u} (bucket : ℕ → Set X)
    (grows : ∀ c < #X, ∃ N : ℕ, ∀ n ≥ N, c < #(bucket n))
    (I : Set ℕ) (infinite : I.Infinite) : #X ≤ #(⋃ n ∈ I, bucket n) := by
  classical
  by_contra h
  have small : #(⋃ n ∈ I, bucket n) < #X := lt_of_not_ge h
  obtain ⟨N, later⟩ := grows _ small
  obtain ⟨n, hn, outside⟩ := infinite.exists_notMem_finset (Finset.range N)
  have large : N ≤ n := Nat.le_of_not_gt (fun h => outside (Finset.mem_range.mpr h))
  have subset : bucket n ⊆ ⋃ i ∈ I, bucket i :=
    fun x hx => Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hn, hx⟩⟩
  exact (later n large).not_ge (Cardinal.mk_le_mk_of_subset subset)

/-- If every infinite set of representatives accounts for a full-size set
of left vertices, selecting an independent subsequence on each side gives
a full-size left side and an infinite right side with no crossing edge. -/
theorem rectangle_from_weighted_representatives {X Y : Type u}
    (G : SimpleGraph (X ⊕ Y)) (rayless : ¬ HasRay G)
    (left : ℕ ↪ X) (right : ℕ ↪ Y) (bucket : ℕ → Set X)
    (same : ∀ n, ∀ x ∈ bucket n, ∀ y,
      G.Adj (Sum.inl x) (Sum.inr y) ↔ G.Adj (Sum.inl (left n)) (Sum.inr y))
    (heavy : ∀ I : Set ℕ, I.Infinite → #X ≤ #(⋃ n ∈ I, bucket n)) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ B.Infinite ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj (Sum.inl x) (Sum.inr y) := by
  classical
  let put (p : Fin 2 × ℕ) : X ⊕ Y :=
    if p.1 = 0 then Sum.inl (left p.2) else Sum.inr (right p.2)
  have inj : Function.Injective put := by
    rintro ⟨i, n⟩ ⟨j, m⟩
    fin_cases i <;> fin_cases j <;> simp [put, left.injective.eq_iff, right.injective.eq_iff]
  have none : ¬ HasRay (G.comap put) := by
    rintro ⟨g, gi, ge⟩
    exact rayless ⟨fun n => put (g n), inj.comp gi, ge⟩
  obtain ⟨S, indep, infinitely⟩ := (ray_or_finite_columns 2 (G.comap put)).resolve_left none
  let I : Set ℕ := {n | ((0 : Fin 2), n) ∈ S}
  let J : Set ℕ := {n | ((1 : Fin 2), n) ∈ S}
  have iInf : I.Infinite := infinitely 0
  have jInf : J.Infinite := infinitely 1
  refine ⟨⋃ n ∈ I, bucket n, right '' J, heavy I iInf, jInf.image right.injective.injOn, ?_⟩
  intro x hx y hy edge
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hnI, hxb⟩ := Set.mem_iUnion.mp hn
  obtain ⟨m, hmJ, rfl⟩ := hy
  have ne : ((0 : Fin 2), n) ≠ (1, m) := by simp
  have noEdge := (isIndepSet_iff _).mp indep hnI hmJ ne
  apply noEdge
  change G.Adj (put (0,n)) (put (1,m))
  simpa [put] using (same n x hxb (right m)).mp edge

end OrdinalRay


end SourceWeightedRaylessRepresentatives

section SourceCofinalBucketSequence

set_option autoImplicit false

/-! Extract increasingly heavy, distinct terms of a countable family. -/

namespace OrdinalRay

universe u

/-- In a countably indexed family with no maximal weight, ordered so any two
weights admit a strictly larger term, one sequence strictly increases and
eventually dominates every original weight. No regularity assumption is used. -/
theorem cofinal_sequence_of_joint_upper_terms {C : Type u}
    (lt : C → C → Prop) (trans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (irr : ∀ a, ¬ lt a a) (weight : Nat → C)
    (joint : ∀ i j, ∃ k, lt (weight i) (weight k) ∧ lt (weight j) (weight k)) :
    ∃ pick : Nat → Nat, (∀ n m, n < m → lt (weight (pick n)) (weight (pick m))) ∧
      (∀ i n, i ≤ n → lt (weight i) (weight (pick n))) ∧
      ∀ i j, pick i = pick j → i = j := by
  let next (i j : Nat) := (joint i j).choose
  let pick (n : Nat) := Nat.rec (motive := fun _ => Nat) (next 0 0) (fun i old => next old (i + 1)) n
  have step (n : Nat) : lt (weight (pick n)) (weight (pick (n+1))) :=
    (joint (pick n) (n+1)).choose_spec.1
  have diag (i : Nat) : lt (weight i) (weight (pick i)) := by
    cases i with
    | zero => exact (joint 0 0).choose_spec.1
    | succ k => exact (joint (pick k) (k+1)).choose_spec.2
  have strict (n m : Nat) (h : n < m) : lt (weight (pick n)) (weight (pick m)) := by
    induction m with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ m ih =>
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
      | inl eq => cases eq; exact step n
      | inr less => exact trans (ih less) (step m)
  refine ⟨pick, strict, ?_, ?_⟩
  · intro i n h
    cases Nat.eq_or_lt_of_le h with
    | inl eq => cases eq; exact diag i
    | inr less => exact trans (diag i) (strict i n less)
  · intro i j eq
    cases Nat.lt_trichotomy i j with
    | inl less =>
      have h := strict i j less
      rw [eq] at h
      exact False.elim (irr _ h)
    | inr h =>
      cases h with
      | inl same => exact same
      | inr less =>
        have h := strict j i less
        rw [eq] at h
        exact False.elim (irr _ h)

end OrdinalRay


end SourceCofinalBucketSequence

section SourceCountableBucketCover

/-! A countable cover of an uncountable set yields a full piece or a sequence
of distinct, nonempty pieces which stays cofinal along any infinite subsequence. -/

namespace OrdinalRay

open Cardinal Set
open scoped Cardinal

/-- No cardinal strictly below an uncountable union can bound all the
members of a countable cover. The inequality in the conclusion is strict. -/
theorem unbounded_sizes_of_countable_cover {X : Type} (large : ℵ₀ < #X)
    (S : ℕ → Set X) (cover : ∀ x, ∃ n, x ∈ S n) :
    ∀ c < #X, ∃ n, c < #(S n) := by
  classical
  intro c hc
  by_contra none
  have small (n : ℕ) : #(S n) ≤ c := le_of_not_gt (fun h => none ⟨n, h⟩)
  have all : (Set.univ : Set X) ⊆ ⋃ n, S n := fun x _ => Set.mem_iUnion.mpr (cover x)
  have bound : #(⋃ n, S n) ≤ max ℵ₀ c := (Cardinal.mk_iUnion_le _).trans
    (Cardinal.mul_le_of_le (le_max_left _ _) (by simp)
      (ciSup_le' fun n => (small n).trans (le_max_right _ _)))
  have total : #X ≤ max ℵ₀ c := by
    simpa only [Cardinal.mk_univ] using (Cardinal.mk_le_mk_of_subset all).trans bound
  exact (max_lt large hc).not_ge total

/-- In the absence of a full piece, choose distinct nonempty pieces of
strictly increasing sizes which eventually exceed every smaller cardinal. -/
theorem full_piece_or_increasing_cover {X : Type} (large : ℵ₀ < #X)
    (S : ℕ → Set X) (cover : ∀ x, ∃ n, x ∈ S n) :
    (∃ n, #X ≤ #(S n)) ∨ ∃ pick : ℕ ↪ ℕ,
      (∀ n, (S (pick n)).Nonempty) ∧
      (∀ i j, i < j → #(S (pick i)) < #(S (pick j))) ∧
      ∀ c < #X, ∃ N : ℕ, ∀ n ≥ N, c < #(S (pick n)) := by
  classical
  by_cases full : ∃ n, #X ≤ #(S n)
  · exact Or.inl full
  right
  have small (n : ℕ) : #(S n) < #X := lt_of_not_ge (fun hn => full ⟨n, hn⟩)
  have unbounded := unbounded_sizes_of_countable_cover large S cover
  have joint (i j : ℕ) : ∃ k, #(S i) < #(S k) ∧ #(S j) < #(S k) := by
    obtain ⟨k, bigger⟩ := unbounded (max #(S i) #(S j)) (max_lt (small i) (small j))
    exact ⟨k, lt_of_le_of_lt (le_max_left _ _) bigger, lt_of_le_of_lt (le_max_right _ _) bigger⟩
  obtain ⟨pick, strict, dominates, inj⟩ :=
    cofinal_sequence_of_joint_upper_terms (· < ·) (fun h k => lt_trans h k)
      (fun a => lt_irrefl a) (fun n => #(S n)) joint
  refine ⟨⟨pick, fun {_ _} h => inj _ _ h⟩, ?_, strict, ?_⟩
  · intro n
    have positive : 0 < #(S (pick n)) := lt_of_le_of_lt (show (0 : Cardinal) ≤ #(S n) from bot_le) (dominates n n le_rfl)
    obtain ⟨x⟩ := Cardinal.mk_ne_zero_iff.mp positive.ne'
    exact ⟨x.val, x.property⟩
  · intro c hc
    obtain ⟨N, big⟩ := unbounded c hc
    exact ⟨N, fun n hn => big.trans (dominates N n hn)⟩

end OrdinalRay


end SourceCountableBucketCover

section SourceCountableCrossNeighbors

/-! A rayless graph with an uncountable left side and countable right side
has a full empty rectangle as soon as its left cross-neighborhoods are finite. -/

namespace OrdinalRay

open SimpleGraph Set Cardinal
open scoped Cardinal

/-- Classify left vertices by their actual neighbors on the countable side.
A full class can be used immediately. Otherwise, an infinite independent
subsequence of representatives can be inflated back into a full set. -/
theorem rectangle_from_countable_neighborhood_types {X : Type}
    (G : SimpleGraph (X ⊕ ℕ)) (rayless : ¬ HasRay G) (large : ℵ₀ < #X)
    (tag : X → ℕ) (same : ∀ x z, tag x = tag z → ∀ y,
      G.Adj (Sum.inl x) (Sum.inr y) ↔ G.Adj (Sum.inl z) (Sum.inr y))
    (finite : ∀ x : X, {y : ℕ | G.Adj (Sum.inl x) (Sum.inr y)}.Finite) :
    ∃ A : Set X, ∃ B : Set ℕ, #X ≤ #A ∧ B.Infinite ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj (Sum.inl x) (Sum.inr y) := by
  classical
  let S (n : ℕ) : Set X := {x | tag x = n}
  have cover (x : X) : ∃ n, x ∈ S n := ⟨tag x, rfl⟩
  rcases full_piece_or_increasing_cover large S cover with full | sequence
  · obtain ⟨i, big⟩ := full
    have pos : 0 < #(S i) := lt_of_le_of_lt (show (0 : Cardinal) ≤ ℵ₀ from bot_le) (large.trans_le big)
    obtain ⟨z⟩ := Cardinal.mk_ne_zero_iff.mp pos.ne'
    let B := {y : ℕ | G.Adj (Sum.inl z.val) (Sum.inr y)}ᶜ
    exact ⟨S i, B, big, (finite z.val).infinite_compl, fun x hx y hy h =>
      hy ((same x z.val (Eq.trans (show tag x = i from hx) (show tag z.val = i from z.property).symm) y).mp h)⟩
  · obtain ⟨pick, occupied, _, cofinal⟩ := sequence
    let rep (n : ℕ) := (occupied n).choose
    have member (n : ℕ) : tag (rep n) = pick n := (occupied n).choose_spec
    let emb : ℕ ↪ X := ⟨rep, fun {i j} eq =>
      pick.injective ((member i).symm.trans ((congrArg tag eq).trans (member j)))⟩
    exact rectangle_from_weighted_representatives G rayless emb (Function.Embedding.refl ℕ)
      (fun n => S (pick n))
      (fun n x hx y => same x (rep n) (Eq.trans hx (member n).symm) y)
      (fun I hi => large_union_from_cofinal_bucket_sizes (fun n => S (pick n)) cofinal I hi)

/-- There are only countably many finite subsets of the right side. The
tag hypothesis above can therefore be discharged for every finite-neighborhood
rayless graph on an uncountable set and the natural numbers. -/
theorem rectangle_of_finite_left_cross_neighbors {X : Type}
    (G : SimpleGraph (X ⊕ ℕ)) (rayless : ¬ HasRay G) (large : ℵ₀ < #X)
    (finite : ∀ x : X, {y : ℕ | G.Adj (Sum.inl x) (Sum.inr y)}.Finite) :
    ∃ A : Set X, ∃ B : Set ℕ, #X ≤ #A ∧ B.Infinite ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj (Sum.inl x) (Sum.inr y) := by
  classical
  obtain ⟨code, inj⟩ := Countable.exists_injective_nat (Finset ℕ)
  let neighbors (x : X) := (finite x).toFinset
  have mem (x : X) (y : ℕ) : y ∈ neighbors x ↔ G.Adj (Sum.inl x) (Sum.inr y) :=
    (finite x).mem_toFinset
  apply rectangle_from_countable_neighborhood_types G rayless large
    (fun x => code (neighbors x)) _ finite
  intro x z eq y
  have equal : neighbors x = neighbors z := inj eq
  calc
    G.Adj (Sum.inl x) (Sum.inr y) ↔ y ∈ neighbors x := (mem x y).symm
    _ ↔ y ∈ neighbors z := by rw [equal]
    _ ↔ G.Adj (Sum.inl z) (Sum.inr y) := mem z y

end OrdinalRay


end SourceCountableCrossNeighbors

section SourceCanonicalFiniteOrientation

/-!
A reduction of the Erdős–Hajnal–Milner graph theorem.
Source: Set mappings and polarized partition relations (1970), Theorem 5 and pp. 358–362.
Credit: @HudZah
-/

namespace OMA.R_Erdos601_erdos_601_variants_erdos_hajnal_milner_1970_R1

open Ordinal Cardinal SimpleGraph Erdos601

-- Following a fresh neighbour at each step gives an infinite path.
private theorem finite_relative_degree {V : Type} (G : SimpleGraph V)
    (noPath : ¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1)))
    (s : Set V) (hs : s.Nonempty) :
    ∃ x ∈ s, {y | y ∈ s ∧ G.Adj x y}.Finite := by
  classical
  by_contra! h
  obtain ⟨x, hx⟩ := hs
  have extend (v : s) (t : Finset V) : ∃ w : s, G.Adj v.val w.val ∧ w.val ∉ t := by
    obtain ⟨w, ⟨hws, haw⟩, hw⟩ := (h v.val v.property).exists_notMem_finset t
    exact ⟨⟨w, hws⟩, haw, hw⟩
  choose next nextAdj nextNew using extend
  let step (p : s × Finset V) : s × Finset V :=
    (next p.1 p.2, insert (next p.1 p.2).val p.2)
  let walk : ℕ → s × Finset V := Nat.rec (⟨x, hx⟩, {x}) (fun _ p => step p)
  have mem (n : ℕ) : (walk n).1.val ∈ (walk n).2 := by
    cases n <;> simp [walk, step]
  have mono : Monotone (fun n => (walk n).2) := by
    apply monotone_nat_of_le_succ
    intro n
    exact Finset.subset_insert _ _
  have distinct {i j : ℕ} (hij : i < j) : (walk i).1.val ≠ (walk j).1.val := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    intro heq
    have hold := mono (show i ≤ j by omega) (mem i)
    exact nextNew (walk j).1 (walk j).2 (heq ▸ hold)
  apply noPath
  refine ⟨fun n => (walk n).1.val, ?_, fun n => nextAdj (walk n).1 (walk n).2⟩
  intro i j hij
  rcases lt_trichotomy i j with hlt | hEq | hgt
  · exact (distinct hlt hij).elim
  · exact hEq
  · exact (distinct hgt hij.symm).elim

-- Extend a partial orientation at a vertex with finitely many remaining neighbours.
theorem finiteOrientation (V : Type) (G : SimpleGraph V)
    (noPath : ¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))) :
    ∃ F : V → Finset V, (∀ x, x ∉ F x) ∧
      ∀ x y, G.Adj x y → y ∈ F x ∨ x ∈ F y := by
  classical
  let good : Set (Set (V × Finset V)) := {D |
    (∀ x A B, (x, A) ∈ D → (x, B) ∈ D → A = B) ∧
    (∀ x A, (x, A) ∈ D → x ∉ A) ∧
    ∀ x A, (x, A) ∈ D → ∀ y, G.Adj x y → y ∈ A ∨ ∃ B, (y, B) ∈ D ∧ x ∈ B}
  obtain ⟨D, hD⟩ := zorn_subset good (by
    intro c hc chain
    refine ⟨⋃₀ c, ?_, fun t ht => Set.subset_sUnion_of_mem ht⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro x A B ⟨t, ht, hA⟩ ⟨u, hu, hB⟩
      rcases chain.total ht hu with h | h
      · exact (hc hu).1 x A B (h hA) hB
      · exact (hc ht).1 x A B hA (h hB)
    · rintro x A ⟨t, ht, hA⟩
      exact (hc ht).2.1 x A hA
    · rintro x A ⟨t, ht, hA⟩ y hadj
      rcases (hc ht).2.2 x A hA y hadj with h | ⟨B, hB, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨B, ⟨t, ht, hB⟩, h⟩)
  let rest : Set V := {x | ¬ ∃ A, (x, A) ∈ D}
  have total (x : V) : ∃ A, (x, A) ∈ D := by
    by_contra hx
    obtain ⟨v, hv, hfin⟩ := finite_relative_degree G noPath rest ⟨x, hx⟩
    let N := hfin.toFinset
    have hN (y : V) : y ∈ N ↔ y ∈ rest ∧ G.Adj v y := Set.Finite.mem_toFinset _
    have added : insert (v, N) D ∈ good := by
      refine ⟨?_, ?_, ?_⟩
      · intro a A B hA hB
        rcases hA with hA | hA <;> rcases hB with hB | hB
        · exact congrArg Prod.snd (hA.trans hB.symm)
        · cases hA
          exact (hv ⟨B, hB⟩).elim
        · cases hB
          exact (hv ⟨A, hA⟩).elim
        · exact hD.1.1 a A B hA hB
      · rintro a A (h | h)
        · cases h
          exact fun ha => (hN _ |>.mp ha).2.ne rfl
        · exact hD.1.2.1 a A h
      · rintro a A (h | h) y hadj
        · cases h
          by_cases hy : y ∈ rest
          · exact Or.inl ((hN y).mpr ⟨hy, hadj⟩)
          have hy' : ∃ B, (y, B) ∈ D := Classical.not_not.mp hy
          obtain ⟨B, hB⟩ := hy'
          rcases hD.1.2.2 y B hB v hadj.symm with h | ⟨C, hC, _⟩
          · exact Or.inr ⟨B, Or.inr hB, h⟩
          · exact (hv ⟨C, hC⟩).elim
        · rcases hD.1.2.2 a A h y hadj with hy | ⟨B, hB, hy⟩
          · exact Or.inl hy
          · exact Or.inr ⟨B, Or.inr hB, hy⟩
    have back := hD.2 added (Set.subset_insert _ _)
    exact hv ⟨N, back (Set.mem_insert _ _)⟩
  choose F hF using total
  refine ⟨F, fun x => hD.1.2.1 x (F x) (hF x), ?_⟩
  intro x y hadj
  rcases hD.1.2.2 x (F x) (hF x) y hadj with h | ⟨B, hB, h⟩
  · exact Or.inl h
  · exact Or.inr ((hD.1.1 y B (F y) hB (hF y)) ▸ h)


end OMA.R_Erdos601_erdos_601_variants_erdos_hajnal_milner_1970_R1

end SourceCanonicalFiniteOrientation

section SourceRaylessCountableRectangle

/-! Full empty rectangles in rayless graphs on an uncountable set and ℕ.
The argument uses the finite orientation in the registered EHM reduction. -/

namespace OrdinalRay

open SimpleGraph Set Cardinal
open scoped Cardinal

/-- A countable side has only countably many outgoing neighbors in any
finite orientation. Removing all of them makes every remaining left vertex
have an actually finite cross-neighborhood. This works at singular cardinals. -/
theorem rayless_rectangle_with_countable_side {X : Type} (G : SimpleGraph (X ⊕ ℕ))
    (rayless : ¬ HasRay G) (large : ℵ₀ < #X) :
    ∃ A : Set X, ∃ B : Set ℕ, #X ≤ #A ∧ B.Infinite ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj (Sum.inl x) (Sum.inr y) := by
  classical
  obtain ⟨F, _, orient⟩ :=
    OMA.R_Erdos601_erdos_601_variants_erdos_hajnal_milner_1970_R1.finiteOrientation _ G rayless
  let deleted : Set (X ⊕ ℕ) := ⋃ n : ℕ, (F (Sum.inr n) : Set (X ⊕ ℕ))
  have count : deleted.Countable := Set.countable_iUnion fun n =>
    (F (Sum.inr n)).finite_toSet.countable
  let bad : Set X := Sum.inl ⁻¹' deleted
  have few : #bad ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr (count.preimage Sum.inl_injective)
  let good := badᶜ
  let : Infinite X := Cardinal.aleph0_le_mk_iff.mp large.le
  have full : #good = #X := Cardinal.mk_compl_of_infinite bad (few.trans_lt large)
  let insertVertex : good ⊕ ℕ → X ⊕ ℕ := Sum.map Subtype.val id
  have inj : Function.Injective insertVertex := Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩
  have noRay : ¬ HasRay (G.comap insertVertex) := by
    rintro ⟨f, one, consecutive⟩
    exact rayless ⟨fun n => insertVertex (f n), inj.comp one, consecutive⟩
  have finite (x : good) :
      {y : ℕ | (G.comap insertVertex).Adj (Sum.inl x) (Sum.inr y)}.Finite := by
    let candidates : Set ℕ := Sum.inr ⁻¹' (F (Sum.inl x.val) : Set (X ⊕ ℕ))
    have small : candidates.Finite :=
      (F (Sum.inl x.val)).finite_toSet.preimage Sum.inr_injective.injOn
    apply small.subset
    intro y hy
    rcases orient (Sum.inl x.val) (Sum.inr y) hy with forward | reverse
    · exact forward
    · exact False.elim (x.property (Set.mem_iUnion.mpr ⟨y, reverse⟩))
  obtain ⟨C, B, hC, hB, apart⟩ := rectangle_of_finite_left_cross_neighbors
    (G.comap insertVertex) noRay (large.trans_eq full.symm) finite
  refine ⟨Subtype.val '' C, B, ?_, hB, ?_⟩
  · exact (full.ge.trans hC).trans_eq (Cardinal.mk_image_eq Subtype.val_injective).symm
  · rintro _ ⟨x, hx, rfl⟩ y hy
    exact apart x hx y hy

end OrdinalRay


end SourceRaylessCountableRectangle

section SourceLabeledFiniteRectangles

/-! Missing one of many disjoint right pieces when every left vertex has finite degree. -/

namespace OrdinalRay

open Set Cardinal
open scoped Cardinal

universe u

/-- Every finite set of right neighbors misses a label from any given injective
sequence of labels. This remains true for each subsequence. -/
theorem finite_neighbors_miss_label {X Y J : Type u} (nbr : X → Finset Y)
    (label : Y → J) (seq : ℕ ↪ J) (x : X) :
    ∃ n, ∀ y ∈ nbr x, label y ≠ seq n := by
  classical
  have inf := Set.infinite_range_of_injective seq.injective
  obtain ⟨j, ⟨n, rfl⟩, outside⟩ := inf.exists_notMem_finset ((nbr x).image label)
  exact ⟨n, fun y hy eq => outside (Finset.mem_image.mpr ⟨y, hy, eq⟩)⟩

/-- At uncountable left cofinality, countably many full pairwise disjoint right
pieces suffice. There is no upper bound on the cardinality of the right side
in this one-sided finite-neighborhood statement. -/
theorem full_rectangle_of_labeled_right {X Y J : Type} (nbr : X → Finset Y)
    (label : Y → J) (seq : ℕ ↪ J)
    (full : ∀ n, #Y ≤ #(label ⁻¹' {seq n}))
    (cof : ℵ₀ < (#X).ord.cof) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ #Y ≤ #B ∧
      ∀ x ∈ A, ∀ y ∈ B, y ∉ nbr x := by
  classical
  let missing (x : X) := (finite_neighbors_miss_label nbr label seq x).choose
  have avoids (x : X) : ∀ y ∈ nbr x, label y ≠ seq (missing x) :=
    (finite_neighbors_miss_label nbr label seq x).choose_spec
  have inf : ℵ₀ ≤ #X := cof.le.trans (Ordinal.cof_ord_le _)
  obtain ⟨n, big⟩ := Cardinal.infinite_pigeonhole missing inf (by simpa using cof)
  refine ⟨missing ⁻¹' {n}, label ⁻¹' {seq n}, big.ge, full n, ?_⟩
  intro x hx y hy hit
  change missing x = n at hx
  change label y = seq n at hy
  exact avoids x y hit (hy.trans (congrArg seq hx).symm)

/-- At countable left cofinality, use a right index set of uncountable
cofinality. A single cardinal bound then controls infinitely many missing
pieces if every missing piece is too small. -/
theorem full_rectangle_of_countably_bounded_left {X Y J : Type}
    (nbr : X → Finset Y) (label : Y → J) (full : ∀ j, #Y ≤ #(label ⁻¹' {j}))
    (leftLarge : ℵ₀ < #X) (indexLarge : ℵ₀ < (#J).ord.cof)
    (bounds : ℕ → Cardinal) (below : ∀ n, bounds n < #X)
    (cofinal : ∀ c < #X, ∃ n, c ≤ bounds n) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ #Y ≤ #B ∧
      ∀ x ∈ A, ∀ y ∈ B, y ∉ nbr x := by
  classical
  let A (j : J) : Set X := {x | ∀ y ∈ nbr x, label y ≠ j}
  suffices big : ∃ j, #X ≤ #(A j) by
    obtain ⟨j, size⟩ := big
    exact ⟨A j, label ⁻¹' {j}, size, full j,
      fun x hx y hy hit => hx y hit hy⟩
  by_contra no
  have small (j : J) : #(A j) < #X := lt_of_not_ge (fun h => no ⟨j, h⟩)
  let level (j : J) := (cofinal _ (small j)).choose
  have levelBound (j : J) : #(A j) ≤ bounds (level j) :=
    (cofinal _ (small j)).choose_spec
  have infJ : ℵ₀ ≤ #J := indexLarge.le.trans (Ordinal.cof_ord_le _)
  obtain ⟨m, eqJ⟩ := Cardinal.infinite_pigeonhole level infJ (by simpa using indexLarge)
  let T := level ⁻¹' ({m} : Set ℕ)
  have infT : ℵ₀ ≤ #T := by change ℵ₀ ≤ #(level ⁻¹' {m}); rwa [eqJ]
  let : Infinite T := Cardinal.aleph0_le_mk_iff.mp infT
  let seqT := Infinite.natEmbedding T
  let seq : ℕ ↪ J := ⟨fun n => (seqT n).val, fun {_ _} h => seqT.injective (Subtype.ext h)⟩
  have sizes (n : ℕ) : #(A (seq n)) ≤ bounds m := by
    have eq : level (seq n) = m := (seqT n).property
    simpa only [eq] using levelBound (seq n)
  have cover : (Set.univ : Set X) ⊆ ⋃ n, A (seq n) := by
    intro x _
    obtain ⟨n, missing⟩ := finite_neighbors_miss_label nbr label seq x
    exact Set.mem_iUnion.mpr ⟨n, missing⟩
  let μ := max ℵ₀ (bounds m)
  have boundUnion : #(⋃ n, A (seq n)) ≤ μ := (Cardinal.mk_iUnion_le _).trans
    (Cardinal.mul_le_of_le (le_max_left _ _) (by simp [μ])
      (ciSup_le' fun n => (sizes n).trans (le_max_right _ _)))
  have total : #X ≤ μ := by
    simpa only [Cardinal.mk_univ] using (Cardinal.mk_le_mk_of_subset cover).trans boundUnion
  exact (max_lt leftLarge (below m)).not_ge total

end OrdinalRay



end SourceLabeledFiniteRectangles

section SourceFiniteRightPartitions

/-! Full-size fibers for an arbitrary index set no larger than the right vertex set. -/

namespace OrdinalRay

open Cardinal Set
open scoped Cardinal

universe u

/-- Every infinite right side admits a partition into |J| pieces of its own
cardinality when J is nonempty and has cardinality at most the right side. -/
theorem label_with_full_fibers {Y J : Type u} (j₀ : J) (inf : ℵ₀ ≤ #Y) (few : #J ≤ #Y) :
    ∃ label : Y → J, ∀ j, #Y ≤ #(label ⁻¹' {j}) := by
  classical
  let put (y : Y) := (j₀, y)
  have inj : Function.Injective put := fun _ _ h => congrArg Prod.snd h
  have down : #(J × Y) ≤ #Y := by
    simpa only [Cardinal.mk_prod, Cardinal.lift_id] using Cardinal.mul_le_of_le inf few le_rfl
  let e := (Cardinal.eq.mp (le_antisymm (Cardinal.mk_le_of_injective inj) down)).some
  let label (y : Y) := (e y).1
  refine ⟨label, ?_⟩
  intro j
  let fiber (y : Y) : label ⁻¹' ({j} : Set J) :=
    ⟨e.symm (j,y), by change (e (e.symm (j,y))).1 = j; rw [e.apply_symm_apply]⟩
  have injection : Function.Injective fiber := by
    intro x y h
    have eq : e.symm (j,x) = e.symm (j,y) := congrArg Subtype.val h
    exact congrArg Prod.snd (e.symm.injective eq)
  exact Cardinal.mk_le_of_injective injection

/-- Every finite-valued one-sided map from an uncountable-cofinality left side
has a full empty rectangle with any infinite right side, even a larger one. -/
theorem one_sided_rectangle_at_uncountable_cofinality {X Y : Type}
    (nbr : X → Finset Y) (cof : ℵ₀ < (#X).ord.cof) (inf : ℵ₀ ≤ #Y) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ #Y ≤ #B ∧
      ∀ x ∈ A, ∀ y ∈ B, y ∉ nbr x := by
  obtain ⟨tag, size⟩ := label_with_full_fibers (Y := Y) (J := ℕ) 0 inf (by simpa using inf)
  exact full_rectangle_of_labeled_right nbr tag (Function.Embedding.refl ℕ) size cof

/-- An uncountable right side also gives a full rectangle with a left side
having only a countable sequence of cardinal bounds. -/
theorem one_sided_rectangle_at_countable_cofinality {X Y : Type}
    (nbr : X → Finset Y) (left : ℵ₀ < #X) (right : ℵ₀ < #Y)
    (bounds : ℕ → Cardinal) (below : ∀ n, bounds n < #X)
    (cofinal : ∀ c < #X, ∃ n, c ≤ bounds n) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ #Y ≤ #B ∧
      ∀ x ∈ A, ∀ y ∈ B, y ∉ nbr x := by
  classical
  let J := (ℵ₁ : Cardinal.{0}).ord.ToType
  have size : #J = ℵ₁ := by simp [J]
  have infJ : ℵ₀ ≤ #J := by rw [size]; exact Cardinal.aleph0_lt_aleph_one.le
  let : Infinite J := Cardinal.aleph0_le_mk_iff.mp infJ
  have few : #J ≤ #Y := by rw [size]; exact Cardinal.aleph_one_le_iff.mpr right
  have reg : ℵ₀ < (#J).ord.cof := by
    rw [size, Cardinal.isRegular_aleph_one.cof_ord]
    exact Cardinal.aleph0_lt_aleph_one
  obtain ⟨tag, full⟩ := label_with_full_fibers (Y := Y) (Classical.arbitrary J) right.le few
  exact full_rectangle_of_countably_bounded_left nbr tag full left reg bounds below cofinal

/-- In a countable cover of an uncountable set, the sizes of the pieces
meet or exceed every cardinal strictly below the ambient size. -/
theorem cofinal_sizes_of_countable_cover {X : Type} (large : ℵ₀ < #X)
    (S : ℕ → Set X) (cover : ∀ x, ∃ n, x ∈ S n) :
    ∀ c < #X, ∃ n, c ≤ #(S n) := by
  intro c hc
  obtain ⟨n, h⟩ := unbounded_sizes_of_countable_cover large S cover c hc
  exact ⟨n, h.le⟩

/-- Any finite-valued one-sided map between uncountable sets has a
full-cardinality empty rectangle, with no cofinality or relative size premise. -/
theorem one_sided_rectangle_between_uncountable_sets {X Y : Type}
    (nbr : X → Finset Y) (left : ℵ₀ < #X) (right : ℵ₀ < #Y) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ #Y ≤ #B ∧
      ∀ x ∈ A, ∀ y ∈ B, y ∉ nbr x := by
  classical
  obtain ⟨tag, full⟩ := label_with_full_fibers (Y := Y) (J := ℕ) 0 right.le
    (by simpa using right.le)
  let S (n : ℕ) : Set X := {x | ∀ y ∈ nbr x, tag y ≠ n}
  by_cases big : ∃ n, #X ≤ #(S n)
  · obtain ⟨n, size⟩ := big
    exact ⟨S n, tag ⁻¹' {n}, size, full n, fun _ hx _ hy hit => hx _ hit hy⟩
  · have below (n : ℕ) : #(S n) < #X := lt_of_not_ge (fun hn => big ⟨n, hn⟩)
    have cover (x : X) : ∃ n, x ∈ S n := finite_neighbors_miss_label nbr tag
      (Function.Embedding.refl ℕ) x
    exact one_sided_rectangle_at_countable_cofinality nbr left right
      (fun n => #(S n)) below (cofinal_sizes_of_countable_cover left S cover)

end OrdinalRay



end SourceFiniteRightPartitions

section SourceTwoSidedRectangle

/-! Obtaining a full two-sided rectangle by two applications of one-sided thinning. -/

namespace OrdinalRay

open Set Cardinal
open scoped Cardinal

/-- Thin first in one direction, then inside the surviving two sets in the
other direction. Full cardinality and all earlier exclusions are preserved. -/
theorem two_sided_rectangle_of_one_sided
    (thin : ∀ {U W : Type} (nbr : U → Finset W), ℵ₀ < #U → ℵ₀ < #W →
      ∃ A : Set U, ∃ B : Set W, #U ≤ #A ∧ #W ≤ #B ∧
        ∀ u ∈ A, ∀ w ∈ B, w ∉ nbr u)
    {X Y : Type}
    (right : X → Finset Y) (left : Y → Finset X) (hx : ℵ₀ < #X) (hy : ℵ₀ < #Y) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ #Y ≤ #B ∧
      ∀ x ∈ A, ∀ y ∈ B, y ∉ right x ∧ x ∉ left y := by
  classical
  obtain ⟨A, B, hA, hB, avoids⟩ := thin right hx hy
  let rev (y : B) : Finset A := (left y.val).subtype (· ∈ A)
  obtain ⟨C, D, hC, hD, revAvoids⟩ :=
    thin rev (hy.trans_le hB) (hx.trans_le hA)
  let Ax : Set X := Subtype.val '' D
  let By : Set Y := Subtype.val '' C
  have sizeX : #X ≤ #Ax := (hA.trans hD).trans_eq (Cardinal.mk_image_eq Subtype.val_injective).symm
  have sizeY : #Y ≤ #By := (hB.trans hC).trans_eq (Cardinal.mk_image_eq Subtype.val_injective).symm
  refine ⟨Ax, By, sizeX, sizeY, ?_⟩
  rintro _ ⟨x, hxd, rfl⟩ _ ⟨y, hyc, rfl⟩
  exact ⟨avoids x.val x.property y.val y.property,
    fun hit => revAvoids y hyc x hxd (Finset.mem_subtype.mpr hit)⟩

end OrdinalRay


end SourceTwoSidedRectangle

section SourceUncountableCrossMaps

namespace OrdinalRay

open Set Cardinal
open scoped Cardinal

/-- Finite maps in both directions admit a full-cardinality empty rectangle. -/
theorem rectangle_between_uncountable_finite_maps {X Y : Type}
    (right : X → Finset Y) (left : Y → Finset X) (hx : ℵ₀ < #X) (hy : ℵ₀ < #Y) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ #Y ≤ #B ∧
      ∀ x ∈ A, ∀ y ∈ B, y ∉ right x ∧ x ∉ left y :=
  two_sided_rectangle_of_one_sided (fun nbr => one_sided_rectangle_between_uncountable_sets nbr)
    right left hx hy

end OrdinalRay


end SourceUncountableCrossMaps

section SourceRaylessBlockRectangles

/-! Full empty cross rectangles for two infinite blocks as soon as one is uncountable. -/

namespace OrdinalRay

open SimpleGraph Set Cardinal
open scoped Cardinal

/-- Between two uncountable sides the finite orientation itself suffices. -/
theorem rayless_uncountable_rectangle {X Y : Type} (G : SimpleGraph (X ⊕ Y))
    (none : ¬ HasRay G) (hx : ℵ₀ < #X) (hy : ℵ₀ < #Y) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ #Y ≤ #B ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj (Sum.inl x) (Sum.inr y) := by
  classical
  obtain ⟨F, _, covers⟩ :=
    OMA.R_Erdos601_erdos_601_variants_erdos_hajnal_milner_1970_R1.finiteOrientation _ G none
  obtain ⟨A, B, a, b, apart⟩ := rectangle_between_uncountable_finite_maps
    (fun x : X => (F (Sum.inl x)).toRight) (fun y : Y => (F (Sum.inr y)).toLeft) hx hy
  refine ⟨A, B, a, b, ?_⟩
  intro x hA y hB edge
  rcases covers (Sum.inl x) (Sum.inr y) edge with f | g
  · exact (apart x hA y hB).1 (Finset.mem_toRight.mpr f)
  · exact (apart x hA y hB).2 (Finset.mem_toLeft.mpr g)

/-- Relabel the natural-number side by any countably infinite type. -/
theorem rayless_rectangle_at_aleph0 {X Y : Type} (G : SimpleGraph (X ⊕ Y))
    (none : ¬ HasRay G) (hx : ℵ₀ < #X) (hy : #Y = ℵ₀) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ #Y ≤ #B ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj (Sum.inl x) (Sum.inr y) := by
  classical
  have eq : #ℕ = #Y := by simpa only [Cardinal.mk_nat] using hy.symm
  let e : ℕ ≃ Y := (Cardinal.eq.mp eq).some
  let put : X ⊕ ℕ → X ⊕ Y := Sum.map id e
  have inj : Function.Injective put := Sum.map_injective.mpr ⟨Function.injective_id, e.injective⟩
  have nr : ¬ HasRay (G.comap put) := by
    rintro ⟨f, fi, fe⟩
    exact none ⟨fun n => put (f n), inj.comp fi, fe⟩
  obtain ⟨A, B, a, b, apart⟩ := rayless_rectangle_with_countable_side (G.comap put) nr hx
  have many : ℵ₀ ≤ #B := Cardinal.aleph0_le_mk_iff.mpr b.to_subtype
  refine ⟨A, e '' B, a, (hy.le.trans many).trans_eq (Cardinal.mk_image_eq e.injective).symm, ?_⟩
  rintro x hA _ ⟨y, hyB, rfl⟩
  exact apart x hA y hyB

/-- If at least one side is uncountable, every rayless graph on their
disjoint union has a full-cardinality rectangle without an edge across it. -/
theorem rayless_rectangle_for_unequal_or_uncountable_blocks {X Y : Type}
    (G : SimpleGraph (X ⊕ Y)) (none : ¬ HasRay G)
    (hx : ℵ₀ ≤ #X) (hy : ℵ₀ ≤ #Y) (large : ℵ₀ < #X ∨ ℵ₀ < #Y) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ #Y ≤ #B ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj (Sum.inl x) (Sum.inr y) := by
  classical
  by_cases ux : ℵ₀ < #X
  · by_cases uy : ℵ₀ < #Y
    · exact rayless_uncountable_rectangle G none ux uy
    · exact rayless_rectangle_at_aleph0 G none ux (le_antisymm (le_of_not_gt uy) hy)
  have uy := large.resolve_left ux
  let flip : Y ⊕ X ≃ X ⊕ Y := Equiv.sumComm Y X
  have noFlip : ¬ HasRay (G.comap flip) := by
    rintro ⟨f, fi, fe⟩
    exact none ⟨fun n => flip (f n), flip.injective.comp fi, fe⟩
  obtain ⟨B, A, b, a, apart⟩ := rayless_rectangle_at_aleph0 (G.comap flip) noFlip uy
    (le_antisymm (le_of_not_gt ux) hx)
  exact ⟨A, B, a, b, fun x hA y hB edge => apart y hB x hA edge.symm⟩

/-- When both sides are countable, choose a countable sequence on each side
and assign each left representative the singleton consisting of itself. -/
theorem rayless_rectangle_at_two_countable_sides {X Y : Type} (G : SimpleGraph (X ⊕ Y))
    (none : ¬ HasRay G) (hx : #X = ℵ₀) (hy : #Y = ℵ₀) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ #Y ≤ #B ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj (Sum.inl x) (Sum.inr y) := by
  classical
  let : Infinite X := Cardinal.aleph0_le_mk_iff.mp hx.ge
  let : Infinite Y := Cardinal.aleph0_le_mk_iff.mp hy.ge
  let left := Infinite.natEmbedding X
  let right := Infinite.natEmbedding Y
  let bucket (n : ℕ) : Set X := {left n}
  have heavy (I : Set ℕ) (hi : I.Infinite) : #X ≤ #(⋃ n ∈ I, bucket n) := by
    have sub : left '' I ⊆ ⋃ n ∈ I, bucket n := by
      rintro _ ⟨n, hn, rfl⟩
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hn, rfl⟩⟩
    have inf := (hi.image left.injective.injOn).mono sub
    exact hx.le.trans (Cardinal.aleph0_le_mk_iff.mpr inf.to_subtype)
  obtain ⟨A, B, a, big, apart⟩ := rectangle_from_weighted_representatives G none left right bucket
    (fun n x hx _ => by
      have eq : x = left n := hx
      rw [eq]) heavy
  exact ⟨A, B, a, hy.le.trans (Cardinal.aleph0_le_mk_iff.mpr big.to_subtype), apart⟩

/-- Every rayless graph on the disjoint union of any two infinite sets
contains a full-cardinality empty cross rectangle. -/
theorem rayless_rectangle_between_infinite_sets {X Y : Type} (G : SimpleGraph (X ⊕ Y))
    (none : ¬ HasRay G) (hx : ℵ₀ ≤ #X) (hy : ℵ₀ ≤ #Y) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ #Y ≤ #B ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj (Sum.inl x) (Sum.inr y) := by
  by_cases large : ℵ₀ < #X ∨ ℵ₀ < #Y
  · exact rayless_rectangle_for_unequal_or_uncountable_blocks G none hx hy large
  · exact rayless_rectangle_at_two_countable_sides G none
      (le_antisymm (le_of_not_gt (fun h => large (Or.inl h))) hx)
      (le_antisymm (le_of_not_gt (fun h => large (Or.inr h))) hy)

end OrdinalRay



end SourceRaylessBlockRectangles

section SourceFiniteSimultaneousRectangles

/-! Successive selection of full subsets in finitely many pairs of columns. -/

namespace OrdinalRay

universe u v

def SeparatedColumns {X : Type u} (edge : X → X → Prop) (A B : X → Prop) : Prop :=
  ∀ x, A x → ∀ y, B y → ¬ edge x y

/-- Restrictions made later preserve exclusions already established. -/
theorem separated_columns_restrict {X : Type u} {edge : X → X → Prop}
    {A B A' B' : X → Prop} (apart : SeparatedColumns edge A B)
    (a : ∀ x, A' x → A x) (b : ∀ y, B' y → B y) : SeparatedColumns edge A' B' :=
  fun x hx y hy => apart x (a x hx) y (b y hy)

/-- A rectangle for two different columns extends to a restriction of the
whole family; any other column keeps its current full subset. -/
theorem restrict_two_columns {I : Type v} {X : Type u}
    (large : I → (X → Prop) → Prop) (edge : X → X → Prop)
    (D : I → X → Prop) (full : ∀ i, large i (D i))
    (i j : I) (ne : i ≠ j) (A B : X → Prop)
    (aFull : large i A) (bFull : large j B)
    (aSub : ∀ x, A x → D i x) (bSub : ∀ x, B x → D j x) (apart : SeparatedColumns edge A B) :
    ∃ E : I → X → Prop, (∀ k, large k (E k)) ∧
      (∀ k x, E k x → D k x) ∧ SeparatedColumns edge (E i) (E j) := by
  classical
  let E (k : I) := if k = i then A else if k = j then B else D k
  have ai : E i = A := by simp [E]
  have bj : E j = B := by simp [E, ne.symm]
  refine ⟨E, ?_, ?_, ?_⟩
  · intro k
    by_cases hi : k = i
    · cases hi
      exact ai.symm ▸ aFull
    · by_cases hj : k = j
      · cases hj
        exact bj.symm ▸ bFull
      · simpa [E, hi, hj] using full k
  · intro k x
    by_cases hi : k = i
    · cases hi
      simpa only [ai] using aSub x
    · by_cases hj : k = j
      · cases hj
        simpa only [bj] using bSub x
      · simp [E, hi, hj]
  · simpa only [ai, bj] using apart

/-- A finite list of rectangle conditions can be imposed simultaneously on
one set of full subsets. The ambient graph can have edges within each column. -/
theorem finite_simultaneous_rectangles {I : Type v} {X : Type u}
    (large : I → (X → Prop) → Prop) (edge : X → X → Prop)
    (rectangle : ∀ i j, i ≠ j → ∀ A B, large i A → large j B →
      ∃ A' B', large i A' ∧ large j B' ∧
        (∀ x, A' x → A x) ∧ (∀ y, B' y → B y) ∧ SeparatedColumns edge A' B')
    (pairs : List (I × I)) (distinct : ∀ p, p ∈ pairs → p.1 ≠ p.2)
    (D : I → X → Prop) (full : ∀ i, large i (D i)) :
    ∃ E : I → X → Prop, (∀ i, large i (E i)) ∧ (∀ i x, E i x → D i x) ∧
      ∀ p, p ∈ pairs → SeparatedColumns edge (E p.1) (E p.2) := by
  induction pairs generalizing D with
  | nil => exact ⟨D, full, fun _ _ h => h, fun _ h => nomatch h⟩
  | cons p tail ih =>
    have ne := distinct p (.head _)
    obtain ⟨A, B, a, b, ba, bb, sep⟩ := rectangle p.1 p.2 ne _ _ (full _) (full _)
    obtain ⟨T, tFull, tSub, ts⟩ := restrict_two_columns large edge D full p.1 p.2 ne A B a b ba bb sep
    obtain ⟨E, eFull, eSub, es⟩ := ih (fun q h => distinct q (.tail _ h)) T tFull
    refine ⟨E, eFull, fun i x h => tSub i x (eSub i x h), ?_⟩
    intro q h
    cases h with
    | head => exact separated_columns_restrict ts (eSub _) (eSub _)
    | tail _ h => exact es q h

end OrdinalRay


end SourceFiniteSimultaneousRectangles

section SourceFiniteGraphSelection

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- Full independent subsets and full empty rectangles between pairs suffice
to select one independent set of full size in every member of a finite family. -/
theorem full_independent_selection_from_rectangles {I V : Type} [Fintype I]
    (G : SimpleGraph V) (D : I → Set V)
    (dis : ∀ i j, i ≠ j → Disjoint (D i) (D j)) (inf : ∀ i, ℵ₀ ≤ #(D i))
    (rectangle : ∀ A B : Set V, Disjoint A B → ℵ₀ ≤ #A → ℵ₀ ≤ #B →
      ∃ S T : Set V, #A ≤ #S ∧ #B ≤ #T ∧ S ⊆ A ∧ T ⊆ B ∧ SeparatedColumns G.Adj (fun x => x ∈ S) (fun x => x ∈ T))
    (insideSet : ∀ A : Set V, ℵ₀ ≤ #A → ∃ B : Set V, #A ≤ #B ∧ B ⊆ A ∧ G.IsIndepSet B) :
    ∃ P : Set V, G.IsIndepSet P ∧ ∀ i, #(D i) ≤ #(P ∩ D i : Set V) := by
  classical
  let large (i : I) (S : V → Prop) := {x | S x} ⊆ D i ∧ #(D i) ≤ #({x | S x} : Set V)
  let ps : Finset (I × I) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have mem (i j : I) : (i,j) ∈ ps.toList ↔ i ≠ j := by simp [ps]
  have pair : ∀ i j, i ≠ j → ∀ A B, large i A → large j B →
      ∃ A' B', large i A' ∧ large j B' ∧
        (∀ x, A' x → A x) ∧ (∀ y, B' y → B y) ∧ SeparatedColumns G.Adj A' B' := by
    intro i j ne A B ha hb
    have d : Disjoint {x | A x} {x | B x} := (dis i j ne).mono ha.1 hb.1
    obtain ⟨S,T,s,t,sa,tb,apart⟩ := rectangle {x | A x} {x | B x} d
      ((inf i).trans ha.2) ((inf j).trans hb.2)
    exact ⟨(fun x => x ∈ S),(fun x => x ∈ T),⟨sa.trans ha.1,ha.2.trans s⟩,⟨tb.trans hb.1,hb.2.trans t⟩,
      fun _ h => sa h, fun _ h => tb h,apart⟩
  obtain ⟨E, big, _, cross⟩ := finite_simultaneous_rectangles large G.Adj pair ps.toList
    (fun p h => (mem p.1 p.2).mp h) (fun i x => x ∈ D i) (fun _ => ⟨Set.Subset.rfl, le_rfl⟩)
  have inside (i : I) := insideSet {x | E i x} ((inf i).trans (big i).2)
  choose S size sub indep using inside
  refine ⟨⋃ i, S i, (isIndepSet_iff G).2 ?_, ?_⟩
  · intro x hx y hy ne
    obtain ⟨i,xi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,yj⟩ := Set.mem_iUnion.mp hy
    by_cases ij : i = j
    · subst j
      exact (isIndepSet_iff G).mp (indep i) xi yj ne
    · exact cross (i,j) ((mem i j).mpr ij) x (sub i xi) y (sub j yj)
  · intro i
    apply ((big i).2.trans (size i)).trans
    apply Cardinal.mk_le_mk_of_subset
    exact fun x hx => ⟨Set.mem_iUnion.mpr ⟨i,hx⟩, (big i).1 (sub i hx)⟩

end OrdinalRay


end SourceFiniteGraphSelection

section SourceIndependentOrderCopyOnEmbedding

/-! Restrict a rayless graph along an embedding of a positive ordinal. -/

namespace OrdinalRay

open Set Cardinal Ordinal SimpleGraph

/-- Pull a ray-free graph back along an injection. A positive ordinal supplies a
full order copy in the parameter space whose image is independent in the graph. -/
theorem independent_order_copy_on_injection (α : Ordinal.{0})
    (good : Erdos601.HasPathOrIndepSetOfType α) {V : Type} (G : SimpleGraph V)
    (noRay : ¬ HasRay G) (put : α.ToType ↪ V) :
    ∃ f : (fun x y : α.ToType => x < y) ↪r (fun x y : α.ToType => x < y),
      ∀ x y, x ≠ y → ¬ G.Adj (put (f x)) (put (f y)) := by
  classical
  rcases good (G.comap put) with ⟨g, inj, path⟩ | ⟨S, independent, value⟩
  · exact (noRay ⟨fun n => put (g n), put.injective.comp inj, path⟩).elim
  · let q := (Ordinal.type_eq.mp ((Ordinal.type_toType α).trans value.symm)).some
    let f := q.toRelEmbedding.trans (Subtype.relEmbedding (fun x y : α.ToType => x < y) (· ∈ S))
    refine ⟨f, ?_⟩
    intro x y ne
    exact (isIndepSet_iff _).mp independent (q x).property (q y).property
      (fun h => ne (f.injective h))

end OrdinalRay


end SourceIndependentOrderCopyOnEmbedding

section SourceGraphSubsetTransport

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- Pull back a rayless graph to the disjoint union of two disjoint sets, then
map a full empty rectangle in the pullback back into the original vertex set. -/
theorem full_rectangle_in_disjoint_sets_of_sum {V : Type} (G : SimpleGraph V) (nr : ¬ HasRay G)
    (A B : Set V) (separate : Disjoint A B)
    (sumRectangle : ∀ H : SimpleGraph (A ⊕ B), ¬ HasRay H →
      ∃ S : Set A, ∃ T : Set B, #A ≤ #S ∧ #B ≤ #T ∧
        ∀ x ∈ S, ∀ y ∈ T, ¬ H.Adj (Sum.inl x) (Sum.inr y)) :
    ∃ S T : Set V, #A ≤ #S ∧ #B ≤ #T ∧ S ⊆ A ∧ T ⊆ B ∧
      SeparatedColumns G.Adj (fun x => x ∈ S) (fun x => x ∈ T) := by
  classical
  let put : A ⊕ B → V := Sum.elim Subtype.val Subtype.val
  have inj : Function.Injective put := by
    intro x y eq
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext eq)
      | inr y =>
        have same : (x : V) = (y : V) := eq
        exact False.elim (Set.disjoint_left.mp separate x.property (same.symm ▸ y.property))
    | inr x =>
      cases y with
      | inl y =>
        have same : (x : V) = (y : V) := eq
        exact False.elim (Set.disjoint_left.mp separate y.property (same ▸ x.property))
      | inr y => exact congrArg Sum.inr (Subtype.ext eq)
  have nr' : ¬ HasRay (G.comap put) := by
    rintro ⟨f, fi, fe⟩
    exact nr ⟨fun n => put (f n), inj.comp fi, fe⟩
  obtain ⟨S, T, s, t, apart⟩ := sumRectangle (G.comap put) nr'
  refine ⟨Subtype.val '' S, Subtype.val '' T, s.trans_eq (Cardinal.mk_image_eq Subtype.val_injective).symm,
    t.trans_eq (Cardinal.mk_image_eq Subtype.val_injective).symm, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · rintro _ ⟨y, _, rfl⟩
    exact y.property
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact apart x hx y hy

/-- In a rayless graph every infinite subset has an independent subset of the
same cardinality, by the initial-ordinal partition theorem. -/
theorem full_independent_subset_of_positive_initial {V : Type} (G : SimpleGraph V) (nr : ¬ HasRay G)
    (A : Set V) (positive : Erdos601.HasPathOrIndepSetOfType (#A).ord) :
    ∃ B : Set V, #A ≤ #B ∧ B ⊆ A ∧ G.IsIndepSet B := by
  classical
  let κ := #A
  have card : #(κ.ord.ToType) = #A := by simp [κ]
  let e : κ.ord.ToType ≃ A := (Cardinal.eq.mp card).some
  let put : κ.ord.ToType ↪ V := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  obtain ⟨f, apart⟩ := independent_order_copy_on_injection κ.ord positive G nr put
  let sel (x : κ.ord.ToType) : V := put (f x)
  have inj : Function.Injective sel := put.injective.comp f.injective
  have size : #(Set.range sel) = #A := calc
    #(Set.range sel) = #κ.ord.ToType := Cardinal.mk_range_eq _ inj
    _ = #A := card
  refine ⟨Set.range sel, size.ge, ?_, (isIndepSet_iff G).2 ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (e (f x)).property
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ne
    exact apart x y (fun eq => ne (congrArg sel eq))


end OrdinalRay


end SourceGraphSubsetTransport

section SourceFiniteNeighbors

namespace OrdinalRay

universe u

private structure Prefix (V : Type u) (U : Set V) where
  tip : U
  visited : Finset V
  tip_mem : tip.val ∈ visited

/-- When every vertex has infinitely many remaining neighbours inside a nonempty set,
one can start at any chosen vertex and extend a self-avoiding path forever. -/
theorem ray_inside_of_infinite_neighbors {V : Type u} (G : SimpleGraph V)
    (U : Set V) (v : U) (h : ∀ x ∈ U, (U ∩ G.neighborSet x).Infinite) :
    ∃ f : ℕ → V, f 0 = v.val ∧ (∀ n, f n ∈ U) ∧
      Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1)) := by
  classical
  let next (s : Prefix V U) := ((h s.tip.val s.tip.property).exists_notMem_finset s.visited).choose
  have spec (s : Prefix V U) : next s ∈ U ∩ G.neighborSet s.tip.val ∧ next s ∉ s.visited :=
    ((h s.tip.val s.tip.property).exists_notMem_finset s.visited).choose_spec
  let extend (s : Prefix V U) : Prefix V U :=
    ⟨⟨next s, (spec s).1.1⟩, insert (next s) s.visited, Finset.mem_insert_self _ _⟩
  let state : ℕ → Prefix V U := Nat.rec ⟨v, {v.val}, Finset.mem_singleton_self _⟩
    (fun _ s => extend s)
  have step (n : ℕ) : state (n + 1) = extend (state n) := rfl
  have mono : Monotone (fun n => (state n).visited) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [step]
    exact Finset.subset_insert _ _
  have apart (i j : ℕ) (hij : i < j) : (state i).tip.val ≠ (state j).tip.val := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt i.zero_le hij))
    have hold := mono (Nat.le_of_lt_succ hij) (state i).tip_mem
    have hfresh := (spec (state j)).2
    intro heq
    change (state i).tip.val = next (state j) at heq
    apply hfresh
    rw [← heq]
    exact hold
  refine ⟨fun n => (state n).tip.val, rfl, fun n => (state n).tip.property, ?_, ?_⟩
  · intro i j e
    rcases lt_trichotomy i j with less | equal | greater
    · exact (apart i j less e).elim
    · exact equal
    · exact (apart j i greater e.symm).elim
  · intro n
    exact (spec (state n)).1.2

/-- In every nonempty induced part of a rayless graph one may remove a vertex
together with only finitely many neighbours that still belong to that part. -/
theorem finite_neighbors_in_every_part {V : Type u} (G : SimpleGraph V)
    (hr : ¬ HasRay G) (U : Set V) (hne : U.Nonempty) :
    ∃ v ∈ U, (U ∩ G.neighborSet v).Finite := by
  classical
  by_contra! h
  obtain ⟨v, hv⟩ := hne
  obtain ⟨f, _, _, hi, ha⟩ := ray_inside_of_infinite_neighbors G U ⟨v, hv⟩ (by
    intro x hx
    exact h x hx)
  exact hr ⟨f, hi, ha⟩

end OrdinalRay


end SourceFiniteNeighbors

section SourceTransfiniteSelection

namespace OrdinalRay

universe u v

/-- Earlier finite sets cannot exhaust the available vertices at any stage. -/
def CanAvoidFiniteBlocks (I : Type u) [LT I] (V : Type v) : Prop :=
  ∀ i : I, ∀ blocks : {j : I // j < i} → Finset V, ∃ x : V, ∀ j, x ∉ blocks j

private structure Removed (V : Type v) where
  center : V
  block : Finset V

/-- Removing a finite closed residual neighbourhood at each stage selects
a family of distinct pairwise non-adjacent vertices. -/
theorem independent_family_of_avoidance {I : Type u} [LinearOrder I] [WellFoundedLT I]
    {V : Type v} (G : SimpleGraph V) (hr : ¬ HasRay G)
    (available : CanAvoidFiniteBlocks I V) :
    ∃ f : I → V, Function.Injective f ∧ ∀ i j, i < j → ¬ G.Adj (f i) (f j) := by
  classical
  let residual (i : I) (prev : ∀ j, j < i → Removed V) : Set V :=
    {x | ∀ j hj, x ∉ (prev j hj).block}
  have chooseBlock (i : I) (prev : ∀ j, j < i → Removed V) :
      ∃ d : Removed V, d.center ∈ residual i prev ∧ d.center ∈ d.block ∧
        ∀ x ∈ residual i prev, G.Adj d.center x → x ∈ d.block := by
    obtain ⟨x, hx⟩ := available i (fun j => (prev j.val j.property).block)
    have hne : (residual i prev).Nonempty := ⟨x, fun j hj => hx ⟨j, hj⟩⟩
    obtain ⟨v, hv, hfin⟩ := finite_neighbors_in_every_part G hr (residual i prev) hne
    refine ⟨⟨v, insert v hfin.toFinset⟩, hv, Finset.mem_insert_self _ _, ?_⟩
    intro y hy hadj
    exact Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr ⟨hy, hadj⟩)
  let pick (i : I) (prev : ∀ j, j < i → Removed V) := (chooseBlock i prev).choose
  let stage : I → Removed V := wellFounded_lt.fix pick
  have eqn (i : I) : stage i = pick i (fun j _ => stage j) :=
    WellFounded.fix_eq _ _ _
  have spec (i : I) : (stage i).center ∈ residual i (fun j _ => stage j) ∧
      (stage i).center ∈ (stage i).block ∧ ∀ x ∈ residual i (fun j _ => stage j),
      G.Adj (stage i).center x → x ∈ (stage i).block := by
    let P (d : Removed V) := d.center ∈ residual i (fun j _ => stage j) ∧
      d.center ∈ d.block ∧ ∀ x ∈ residual i (fun j _ => stage j),
        G.Adj d.center x → x ∈ d.block
    change P (stage i)
    exact (congrArg P (eqn i)).mpr (chooseBlock i (fun j _ => stage j)).choose_spec
  have distinct (i j : I) (hij : i < j) : (stage i).center ≠ (stage j).center := by
    intro he
    apply (spec j).1 i hij
    rw [← he]
    exact (spec i).2.1
  refine ⟨fun i => (stage i).center, ?_, ?_⟩
  · intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact (distinct i j h he).elim
    · exact h
    · exact (distinct j i h he.symm).elim
  · intro i j hij hadj
    have hj : (stage j).center ∈ residual i (fun k _ => stage k) :=
      fun k hk => (spec j).1 k (hk.trans hij)
    exact (spec j).1 i hij ((spec i).2.2 _ hj hadj)

end OrdinalRay


end SourceTransfiniteSelection

section SourceInitialOrdinal

/-! The ray partition property at infinite initial ordinals. -/

namespace OrdinalRay

open Cardinal Ordinal SimpleGraph
open scoped Cardinal

universe u

/-- Strictly fewer than κ finite sets do not cover a set of infinite cardinality κ.
The index cardinal need not have uncountable cofinality. -/
theorem outside_finite_family {I V : Type u} (hinf : ℵ₀ ≤ #V) (hsize : #I < #V)
    (B : I → Finset V) : ∃ x : V, ∀ i, x ∉ B i := by
  classical
  let U : Set V := ⋃ i, (B i : Set V)
  by_contra! h
  have eqU : U = Set.univ := Set.eq_univ_of_forall (fun x => by
    obtain ⟨j, hj⟩ := h x
    exact Set.mem_iUnion.2 ⟨j, hj⟩)
  have cardU : #U = #V := by simp [eqU]
  by_cases hf : #I < ℵ₀
  · let : Finite I := Cardinal.lt_aleph0_iff_finite.mp hf
    have hfin : U.Finite := Set.finite_iUnion (fun i => (B i).finite_toSet)
    let : Finite U := hfin
    exact (not_lt_of_ge hinf) (cardU ▸ Cardinal.lt_aleph0_of_finite U)
  · have unbound : (⨆ i : I, #((B i : Set V))) ≤ ℵ₀ :=
      ciSup_le' (fun i => (Cardinal.finset_card_lt_aleph0 (B i)).le)
    have hu : #U ≤ #I := calc
      #U ≤ #I * ⨆ i : I, #((B i : Set V)) := Cardinal.mk_iUnion_le _
      _ ≤ #I * ℵ₀ := by gcongr
      _ ≤ max (#I) ℵ₀ := Cardinal.mul_le_max_of_aleph0_le_left (le_of_not_gt hf)
      _ = #I := max_eq_left (le_of_not_gt hf)
    exact hsize.not_ge (cardU ▸ hu)

/-- The initial-ordinal case is valid at singular as well as regular infinite cardinals. -/
theorem at_initial_ordinal (c : Cardinal.{u}) (hc : ℵ₀ ≤ c) :
    Erdos601.HasPathOrIndepSetOfType c.ord := by
  classical
  intro G
  by_cases hr : HasRay G
  · exact Or.inl hr
  right
  have hsize : #(c.ord.ToType) = c := by simp
  have hav : CanAvoidFiniteBlocks c.ord.ToType c.ord.ToType := by
    intro i B
    apply outside_finite_family (hsize.symm ▸ hc) _ B
    exact Cardinal.mk_Iio_lt i (by simp)
  obtain ⟨f, hinj, hfree⟩ := independent_family_of_avoidance G hr hav
  refine ⟨Set.range f, (isIndepSet_iff G).2 ?_, le_antisymm ?_ ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    rcases lt_trichotomy i j with h | h | h
    · exact hfree i j h
    · exact (hne (congrArg f h)).elim
    · exact fun ha => hfree j i h ha.symm
  · exact (Ordinal.type_set_le _).trans (Ordinal.type_toType _).le
  · apply Cardinal.ord_le.mpr
    change c ≤ #(Set.range f)
    have he : #(Set.range f) = #(c.ord.ToType) := by
      simpa using Cardinal.mk_range_eq_of_injective hinj
    exact (he.trans hsize).symm.le

end OrdinalRay


end SourceInitialOrdinal

section SourceFiniteFullIndependentSelection

/-! Simultaneous full-size independent selections in finitely many disjoint infinite sets. -/

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- Pull back a rayless graph to the disjoint union of two disjoint sets, then
map a full empty rectangle in the pullback back into the original vertex set. -/
theorem full_rectangle_in_disjoint_sets {V : Type} (G : SimpleGraph V) (nr : ¬ HasRay G)
    (A B : Set V) (separate : Disjoint A B) (a : ℵ₀ ≤ #A) (b : ℵ₀ ≤ #B) :
    ∃ S T : Set V, #A ≤ #S ∧ #B ≤ #T ∧ S ⊆ A ∧ T ⊆ B ∧
      SeparatedColumns G.Adj (fun x => x ∈ S) (fun x => x ∈ T) :=
  full_rectangle_in_disjoint_sets_of_sum G nr A B separate
    (fun H noRay => rayless_rectangle_between_infinite_sets H noRay a b)

/-- In a rayless graph every infinite subset has an independent subset of the
same cardinality, by the initial-ordinal partition theorem. -/
theorem full_independent_subset {V : Type} (G : SimpleGraph V) (nr : ¬ HasRay G)
    (A : Set V) (inf : ℵ₀ ≤ #A) :
    ∃ B : Set V, #A ≤ #B ∧ B ⊆ A ∧ G.IsIndepSet B :=
  full_independent_subset_of_positive_initial G nr A (at_initial_ordinal (#A) inf)

/-- A finite family of disjoint infinite sets in a rayless graph has a single
independent set meeting each original set in its full cardinality. The sets
may have different sizes, including singular cardinals of countable cofinality. -/
theorem full_independent_selection_in_finite_family {I V : Type} [Fintype I]
    (G : SimpleGraph V) (nr : ¬ HasRay G) (D : I → Set V)
    (dis : ∀ i j, i ≠ j → Disjoint (D i) (D j)) (inf : ∀ i, ℵ₀ ≤ #(D i)) :
    ∃ P : Set V, G.IsIndepSet P ∧ ∀ i, #(D i) ≤ #(P ∩ D i : Set V) :=
  full_independent_selection_from_rectangles G D dis inf
    (full_rectangle_in_disjoint_sets G nr) (full_independent_subset G nr)

end OrdinalRay


end SourceFiniteFullIndependentSelection

section SourceMixedOverlappingReservoirs

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- In a rayless graph, one independent set preserves the cardinality of every
infinite union of colors of any prescribed finite coloring. -/
theorem rayless_preserves_finite_color_observations {V L : Type} [Finite L]
    (G : SimpleGraph V) (nr : ¬ HasRay G) (c : V → L) :
    ∃ S : Set V, G.IsIndepSet S ∧ ∀ T : Set L, ℵ₀ ≤ #(c ⁻¹' T) →
      #(c ⁻¹' T) ≤ #(S ∩ c ⁻¹' T : Set V) :=
  preserve_finite_color_observations G.IsIndepSet
    (fun _ _ D => full_independent_selection_in_finite_family G nr D) c

/-- One independent set simultaneously preserves each infinite size in a finite
family of arbitrary vertex sets. The sets may overlap and their sizes may differ. -/
theorem independent_full_size_in_finite_overlapping_family {V I : Type} [Finite I]
    (G : SimpleGraph V) (nr : ¬ HasRay G) (A : I → Set V) :
    ∃ S : Set V, G.IsIndepSet S ∧ ∀ i, ℵ₀ ≤ #(A i) → #(A i) ≤ #(S ∩ A i : Set V) :=
  preserve_overlapping_finite_family G.IsIndepSet
    (fun _ _ D => full_independent_selection_in_finite_family G nr D) A

end OrdinalRay


end SourceMixedOverlappingReservoirs

#print axioms OrdinalRay.preserve_finite_color_observations
#print axioms OrdinalRay.preserve_overlapping_finite_family
#print axioms OrdinalRay.rayless_preserves_finite_color_observations
#print axioms OrdinalRay.independent_full_size_in_finite_overlapping_family
#eval Lean.versionString
