import PrescribedHorizons
import PruningRealization

/-! A rayless forest realizing a prescribed cardinal profile at its root. -/

namespace DegreePruning

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

private def lifetimeLabel : Option ℕ → Ordinal
  | none => ω
  | some n => n

private def branchWord {B : Type} (z : ℕ × B) : List (Option ℕ × B) := [(some z.1,z.2)]

private theorem branchWord_injective {B : Type} :
    Function.Injective (branchWord (B := B)) := by
  rintro ⟨n,b⟩ ⟨m,c⟩ eq
  have pair : ((some n,b) : Option ℕ × B) = (some m,c) := (List.cons.inj eq).1
  exact Prod.ext (Option.some.inj (congrArg Prod.fst pair)) (congrArg Prod.snd pair)

private theorem lifetime_fills (j : Option ℕ) (a : Ordinal) (h : a < lifetimeLabel j) :
    ∃ i, lifetimeLabel i = a := by
  have finite : a < ω := by
    cases j with
    | none => exact h
    | some n => exact h.trans (Ordinal.natCast_lt_omega0 n)
  obtain ⟨n,eq⟩ := Ordinal.lt_omega0.mp finite
  exact ⟨some n,eq.symm⟩

/-- If every tail of a family of labeled sets contains at least κ labels,
there is a rayless graph with the prescribed exact neighbor multiplicities
at a single root. Every individual neighbor has finite lifetime. -/
theorem rayless_realizes_horizon_cardinals {B : Type} {κ : Cardinal}
    (inf : ℵ₀ ≤ κ) (copies : κ ≤ #B) (S : ℕ → Set B)
    (tails : ∀ n : ℕ, κ ≤ #({z : ℕ × B | n ≤ z.1 ∧ z.2 ∈ S z.1} : Set (ℕ × B))) :
    ∃ (V : Type) (H : SimpleGraph V) (r : V), ¬ OrdinalRay.HasRay H ∧
      (∀ n : ℕ, wins κ H.neighborSet n r) ∧
      (∀ n : ℕ, #(exactHorizonNeighbors κ H.neighborSet r n) = #(S n)) ∧
      ∀ w ∈ H.neighborSet r, ∃ n : ℕ, ¬ wins κ H.neighborSet n w := by
  let V := List (Option ℕ × B)
  let G : SimpleGraph V := word_graph lifetimeLabel none
  let r : V := []
  let T (n : ℕ) : Set (ℕ × B) := {z | n ≤ z.1 ∧ z.2 ∈ S z.1}
  let F (n : ℕ) : Set V := Set.range (fun b : S n => branchWord (n,b.val))
  let keep : Set V := ⋃ n : ℕ, F n
  let H := thinAtRoot G r keep
  have lifespan (z : ℕ × B) (k : ℕ) : wins κ G.neighborSet k (branchWord z) ↔ k ≤ z.1 := by
    rw [wins_iff_layer]
    change branchWord z ∈ layer κ (wordNeighbors (B := B) lifetimeLabel none) Set.univ (k : Ordinal) ↔ _
    rw [word_profile κ inf copies lifetimeLabel none lifetime_fills]
    change (k : Ordinal) ≤ (z.1 : Ordinal) ↔ k ≤ z.1
    simp
  have adjacent (z : ℕ × B) : branchWord z ∈ G.neighborSet r :=
    Or.inl ⟨some z.1,z.2,rfl,Ordinal.natCast_lt_omega0 z.1⟩
  have in_fiber (n : ℕ) : F n ⊆ exactHorizonNeighbors κ G.neighborSet r n := by
    rintro w ⟨b,rfl⟩
    exact ⟨adjacent (n,b.val),(lifespan (n,b.val) n).mpr le_rfl,
      fun win => Nat.not_succ_le_self n ((lifespan (n,b.val) (n+1)).mp win)⟩
  have cardinal (n : ℕ) : #(F n) = #(S n) := by
    let f (b : S n) : F n := ⟨branchWord (n,b.val),⟨b,rfl⟩⟩
    have inj : Function.Injective f := by
      intro b c eq
      have p : (n,b.val) = (n,c.val) := branchWord_injective (congrArg Subtype.val eq)
      exact Subtype.ext (congrArg Prod.snd p)
    have onto : Function.Surjective f := by
      rintro ⟨_,b,rfl⟩
      exact ⟨b,rfl⟩
    exact (Cardinal.mk_congr (Equiv.ofBijective f ⟨inj,onto⟩)).symm
  refine ⟨V,H,r,thinAtRoot_rayless G r keep (word_rayless lifetimeLabel none),?_,?_,?_⟩
  · intro k
    cases k with
    | zero => trivial
    | succ n =>
      apply (thinAtRoot_wins_succ inf G r keep n).mpr
      let ins (z : T n) : (G.neighborSet r ∩ keep) ∩ {w | wins κ G.neighborSet n w} :=
        ⟨branchWord z.val,⟨adjacent z.val,Set.mem_iUnion.mpr
          ⟨z.val.1,⟨⟨z.val.2,z.property.2⟩,rfl⟩⟩⟩,(lifespan z.val n).mpr z.property.1⟩
      have inj : Function.Injective ins := by
        intro x y eq
        exact Subtype.ext (branchWord_injective (congrArg Subtype.val eq))
      exact (tails n).trans (Cardinal.mk_le_of_injective inj)
  · intro n
    have same : exactHorizonNeighbors κ H.neighborSet r n = F n := by
      rw [show H = thinAtRoot G r keep from rfl,exact_horizon_after_root_thinning inf]
      ext w
      constructor
      · rintro ⟨found,selected⟩
        obtain ⟨i,b,rfl⟩ := Set.mem_iUnion.mp selected
        have lower := (lifespan (i,b.val) n).mp found.2.1
        have upper : ¬ n+1 ≤ i := fun le => found.2.2 ((lifespan (i,b.val) (n+1)).mpr le)
        have eq : i = n := by omega
        subst i
        exact ⟨b,rfl⟩
      · intro mem
        exact ⟨in_fiber n mem, Set.mem_iUnion.mpr ⟨n,mem⟩⟩
    rw [same]
    exact cardinal n
  · intro w adj
    change w ∈ (thinAtRoot G r keep).neighborSet r at adj
    rw [thinAtRoot_neighbors] at adj
    obtain ⟨n,b,rfl⟩ := Set.mem_iUnion.mp adj.2
    have off : branchWord (n,b.val) ≠ r := by simp [branchWord,r]
    refine ⟨n+1,fun win => (Nat.not_succ_le_self n) ?_⟩
    exact (lifespan (n,b.val) (n+1)).mp ((thinAtRoot_wins_off_root inf G r keep (n+1) off).mp win)

end DegreePruning

#print axioms DegreePruning.rayless_realizes_horizon_cardinals
