import MixedUnion
import XLinearRows

/-! Boolean linear rows for a fixed finite donor and a disjoint pool of new
points above half the horizon. The original donor may itself contain high
points. Each new membership bit accounts for both orders of a mixed pair. -/

open AdditiveCombinatorics Finset
open scoped Classical

namespace Erdos66Certificates.HighInsertions

private theorem mixed_first_coordinates (T B : Finset ℕ) (n : ℕ) :
    mixed (T : Set ℕ) (B : Set ℕ) n = (T.filter fun t => t ≤ n ∧ n-t ∈ B).card := by
  classical
  unfold mixed
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hd, ht, hb⟩ := Finset.mem_filter.mp hp
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hd
    have he : n-p.1 = p.2 := by omega
    exact Finset.mem_filter.mpr ⟨ht, by omega, he.symm ▸ hb⟩
  · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
    have h₁ : a+b=n := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
    have h₂ : c+d=n := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hq).1
    change a=c at he
    exact Prod.ext he (by change b=d; omega)
  · intro t ht
    obtain ⟨hm,hle,hb⟩ := Finset.mem_filter.mp ht
    refine ⟨(t,n-t), Finset.mem_filter.mpr ⟨?_, hm, hb⟩, rfl⟩
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by change t+(n-t)=n; omega)

/-- New-new pairs cannot occur if every new point is above half the row. -/
theorem ordered_count (B T : Finset ℕ) (n : ℕ)
    (apart : ∀ x ∈ B, x ∉ T) (high : ∀ t ∈ T, n < 2*t) :
    sumRep ((B : Set ℕ) ∪ (T : Set ℕ)) n =
      sumRep (B : Set ℕ) n + 2 * (T.filter fun t => t ≤ n ∧ n-t ∈ B).card := by
  classical
  have hi : (B : Set ℕ) ∩ (T : Set ℕ) = ∅ := by
    ext x
    constructor
    · rintro ⟨hb, ht⟩
      exact (apart x hb ht).elim
    · intro hx
      exact False.elim hx
  have hb : (B : Set ℕ) \ (T : Set ℕ) = (B : Set ℕ) := by
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, apart x h⟩⟩
  have ht : (T : Set ℕ) \ (B : Set ℕ) = (T : Set ℕ) := by
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, fun hx => apart x hx h⟩⟩
  have ht0 : sumRep (T : Set ℕ) n = 0 := by
    rw [sumRep_finset_row]
    by_contra hn
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨hxT, hxn, hyT⟩ := Finset.mem_filter.mp hx
    have h₁ := high x hxT
    have h₂ := high (n-x) hyT
    omega
  have h0 : sumRep (∅ : Set ℕ) n = 0 := by simp [sumRep_def]
  have h := sumRep_union_identity (B : Set ℕ) (T : Set ℕ) n
  rw [hi, hb, ht, h0, ht0, mixed_comm (B : Set ℕ) (T : Set ℕ) n,
    mixed_first_coordinates] at h
  omega

private theorem hits_dot (B P T : Finset ℕ) (n : ℕ) (inside : T ⊆ P) :
    ((T.filter fun t => t ≤ n ∧ n-t ∈ B).card : ℤ) =
      BooleanRowDual.dot (fun j : ↥P => FrozenRows.coefficient B n j.val)
        (fun j : ↥P => decide (j.val ∈ T)) := by
  classical
  let J := (univ : Finset ↥P).filter fun j => (j.val ≤ n ∧ n-j.val ∈ B) ∧ j.val ∈ T
  have he : (T.filter fun t => t ≤ n ∧ n-t ∈ B).card = J.card := by
    refine Finset.card_bij (fun t ht => (⟨t, inside (Finset.mem_filter.mp ht).1⟩ : ↥P)) ?_ ?_ ?_
    · intro t ht
      obtain ⟨hm, hp⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hm⟩
    · intro t ht u hu h
      exact congrArg Subtype.val h
    · intro j hj
      obtain ⟨_, hp, hm⟩ := Finset.mem_filter.mp hj
      refine ⟨j.val, Finset.mem_filter.mpr ⟨hm,hp⟩, ?_⟩
      exact Subtype.ext rfl
  rw [he]
  unfold BooleanRowDual.dot
  unfold J
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases ht : j.val ∈ T <;> by_cases hp : j.val ≤ n ∧ n-j.val ∈ B <;>
    simp [FrozenRows.coefficient, BooleanRowDual.bit, ht, hp]

/-- Any feasible repair induces a single Boolean assignment on its whole pool. -/
theorem feasible (B P T R : Finset ℕ) (inside : T ⊆ P) (apart : ∀ x ∈ B, x ∉ T)
    (high : ∀ n ∈ R, ∀ t ∈ T, n < 2*t)
    (rows : ∀ n ∈ R, dyadicRow n (sumRep ((B : Set ℕ) ∪ (T : Set ℕ)) n)) :
    BooleanRowDual.Feasible
      (fun (i : ↥R) (j : ↥P) => FrozenRows.coefficient B i.val j.val)
      (fun i : ↥R => FrozenRows.lower i.val (FrozenRows.oldCount B i.val))
      (fun i : ↥R => FrozenRows.upper i.val (FrozenRows.oldCount B i.val))
      (fun j : ↥P => decide (j.val ∈ T)) := by
  intro i
  refine FrozenRows.bounds_of_row ?_ (rows i.val i.property)
  have hn : sumRep ((B : Set ℕ) ∪ (T : Set ℕ)) i.val =
      FrozenRows.oldCount B i.val + 2 * (T.filter fun t => t ≤ i.val ∧ i.val-t ∈ B).card := by
    simpa only [sumRep_finset_row, FrozenRows.oldCount] using
      ordered_count B T i.val apart (high i.val i.property)
  calc
    _ = (FrozenRows.oldCount B i.val : ℤ) +
        2 * ((T.filter fun t => t ≤ i.val ∧ i.val-t ∈ B).card : ℤ) := by exact_mod_cast hn
    _ = _ := by rw [hits_dot B P T i.val inside]

end Erdos66Certificates.HighInsertions

#print axioms Erdos66Certificates.HighInsertions.ordered_count
#print axioms Erdos66Certificates.HighInsertions.feasible
