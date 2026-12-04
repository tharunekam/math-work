module

public import FormalConjectures.ErdosProblems.«41»
public import Mathlib.Order.KonigLemma
public import Mathlib.Data.Fintype.Pi

/-!
# Finite prefixes of an infinite B₃ sequence

A deadline is an inclusive upper bound on each individual term. The same deadlines
are used at every depth. This makes prefix restriction a finite inverse system.
-/

@[expose] public section

namespace Erdos41.PrefixSearch

theorem b3_of_subset {A B : Set ℕ} (h : NtupleCondition B 3) (hAB : A ⊆ B) :
    NtupleCondition A 3 := by
  intro I J hI hJ
  exact h I J (fun x hx => hAB (hI x hx)) (fun x hx => hAB (hJ x hx))

/-- A compatible finite prefix must meet every individual deadline and every
triple-sum constraint inside the prefix. -/
def Prefix (cap : ℕ → ℕ) (n : ℕ) :=
  {f : (i : Fin n) → Fin (cap i + 1) //
    StrictMono (fun i => (f i).val) ∧
    NtupleCondition (Set.range fun i => (f i).val) 3}

instance (cap : ℕ → ℕ) (n : ℕ) : Finite (Prefix cap n) := by
  classical
  exact Finite.of_injective (fun f : Prefix cap n => f.val) Subtype.val_injective

def restrict {cap : ℕ → ℕ} {i j : ℕ} (h : i ≤ j) (p : Prefix cap j) : Prefix cap i := by
  refine ⟨fun a => p.val (Fin.castLE h a), fun a b hab => p.property.1 hab, ?_⟩
  apply b3_of_subset p.property.2
  rintro _ ⟨a, rfl⟩
  exact ⟨Fin.castLE h a, rfl⟩

/-- Finite obstructions are complete for each fixed sequence of deadlines. -/
theorem infinite_iff_all_prefixes (cap : ℕ → ℕ) :
    (∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, f i ≤ cap i) ∧ NtupleCondition (Set.range f) 3) ↔
      ∀ n, Nonempty (Prefix cap n) := by
  constructor
  · rintro ⟨f, hf, hc, hB⟩ n
    refine ⟨⟨fun i => ⟨f i, Nat.lt_succ_of_le (hc i)⟩, fun i j hij => hf hij, ?_⟩⟩
    apply b3_of_subset hB
    rintro _ ⟨i, rfl⟩
    exact ⟨i.val, rfl⟩
  · intro hn
    let : ∀ n, Nonempty (Prefix cap n) := hn
    obtain ⟨p, hcompat⟩ := exists_seq_forall_proj_of_forall_finite
      (α := Prefix cap) (fun h q => restrict h q) (by intro i q; rfl)
      (by intro i j k hij hjk q; rfl) (fun _ _ => Set.toFinite _)
    let f (a : ℕ) := ((p (a+1)).val (Fin.last a)).val
    have hval (n : ℕ) (a : Fin n) : ((p n).val a).val = f a.val := by
      have h : a.val + 1 ≤ n := a.isLt
      exact congrArg (fun q : Prefix cap (a.val+1) => (q.val (Fin.last a.val)).val) (hcompat h)
    have hf : StrictMono f := by
      intro a b hab
      let i : Fin (b+1) := ⟨a, by omega⟩
      let j : Fin (b+1) := Fin.last b
      have hlt := (p (b+1)).property.1 (show i < j from hab)
      change ((p (b+1)).val i).val < ((p (b+1)).val j).val at hlt
      rw [hval _ i, hval _ j] at hlt
      exact hlt
    refine ⟨f, hf, fun i => Nat.le_of_lt_succ ((p (i+1)).val (Fin.last i)).isLt, ?_⟩
    let S (n : ℕ) : Set ℕ := Set.range fun i : Fin n => ((p n).val i).val
    have hmono : Monotone S := by
      intro i j hij x hx
      obtain ⟨a, rfl⟩ := hx
      exact ⟨Fin.castLE hij a, (hval j _).trans (hval i a).symm⟩
    have hcovered : Set.range f ⊆ ⋃ n, S n := by
      rintro _ ⟨i, rfl⟩
      exact Set.mem_iUnion.mpr ⟨i+1, Fin.last i, rfl⟩
    intro I J hI hJ hIc hJc heq
    let T := I.toFinset ∪ J.toFinset
    have hT : (T : Set ℕ) ⊆ ⋃ n, S n := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hcovered (hI x (Multiset.mem_toFinset.mp hx))
      · exact hcovered (hJ x (Multiset.mem_toFinset.mp hx))
    obtain ⟨n, hsub⟩ := hmono.directed_le.exists_mem_subset_of_finset_subset_biUnion hT
    exact (p n).property.2 I J
      (fun _ hx => hsub (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hx)))
      (fun _ hx => hsub (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hx))) hIc hJc heq

end Erdos41.PrefixSearch
