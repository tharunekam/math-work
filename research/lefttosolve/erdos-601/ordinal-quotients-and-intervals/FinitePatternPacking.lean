import FiniteRowIndependentFamilies

/-! # Packing finite patterns of fixed cardinality -/

namespace OrdinalRay

open Set SimpleGraph Cardinal
open scoped Cardinal

/-- A family of finite patterns of a fixed positive size in a rayless graph
avoids every finite set exactly when it contains countably many disjoint
copies with no edges between different copies. The property of one copy
may depend on its individual ordered vertices. -/
theorem finite_pattern_packing_iff {I : Type} (G : SimpleGraph I) (ray : ¬ HasRay G)
    (k : ℕ) (P : (Fin (k+1) ↪ I) → Prop) :
    (∀ C : Finset I, ∃ e, P e ∧ ∀ a, e a ∉ C) ↔
      ∃ e : ℕ → (Fin (k+1) ↪ I), (∀ i, P (e i)) ∧
        ∀ i j, i ≠ j → ∀ a b, e i a ≠ e j b ∧ ¬ G.Adj (e i a) (e j b) := by
  classical
  constructor
  · intro free
    choose pick good outside using free
    let pool : ℕ → Finset I := Nat.rec ∅ (fun _ C => C ∪ Finset.univ.image (pick C))
    let e (n : ℕ) := pick (pool n)
    have mono : Monotone pool := monotone_nat_of_le_succ (fun _ => Finset.subset_union_left)
    have sep {n m : ℕ} (lt : n < m) (a b : Fin (k+1)) : e n a ≠ e m b := by
      have mem : e n a ∈ pool (n+1) := Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨a,Finset.mem_univ a,rfl⟩)
      intro eq
      exact outside (pool m) b (eq ▸ mono (Nat.succ_le_of_lt lt) mem)
    have apart {n m : ℕ} (ne : n ≠ m) (a b : Fin (k+1)) : e n a ≠ e m b := by
      rcases lt_or_gt_of_ne ne with h | h
      · exact sep h a b
      · exact (sep h b a).symm
    let v (z : Σ _ : ℕ, Fin (k+1)) := e z.1 z.2
    have inj : Function.Injective v := by
      rintro ⟨n,a⟩ ⟨m,b⟩ eq
      have nm : n = m := by by_contra ne; exact apart ne a b eq
      subst m
      exact congrArg (Sigma.mk n) ((e n).injective eq)
    let K := G.comap v
    have rayK : ¬ HasRay K := by
      rintro ⟨f,distinct,edge⟩
      exact ray ⟨v ∘ f,inj.comp distinct,edge⟩
    obtain ⟨S,_,many,ind⟩ := infinite_independent_rows_of_finite_width
      (V := fun _ : ℕ => Fin (k+1)) k Set.univ Set.infinite_univ (by intros; simp) K rayK
    let _ : Infinite S := Set.infinite_coe_iff.mpr many
    let t := Infinite.natEmbedding S
    refine ⟨fun n => e (t n).val,fun n => good _,?_⟩
    intro i j ne a b
    have ij : (t i).val ≠ (t j).val := fun h => ne (t.injective (Subtype.ext h))
    exact ⟨apart ij a b,fun edge => ind (t i).property (t j).property ij ⟨ij,a,b,edge⟩⟩
  · rintro ⟨e,good,apart⟩ C
    by_contra no
    have meets (n : ℕ) : ∃ a, e n a ∈ C := by
      by_contra h
      exact no ⟨e n,good n,fun a ha => h ⟨a,ha⟩⟩
    choose a hit using meets
    let f : ℕ → (C : Set I) := fun n => ⟨e n (a n),hit n⟩
    have inj : Function.Injective f := by
      intro i j eq
      by_contra ne
      exact (apart i j ne (a i) (a j)).1 (congrArg (fun x : (C : Set I) => x.val) eq)
    exact (Cardinal.lt_aleph0_iff_set_finite.mpr C.finite_toSet).not_ge
      (by simpa using Cardinal.mk_le_of_injective inj)

end OrdinalRay

#print axioms OrdinalRay.finite_pattern_packing_iff
