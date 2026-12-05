module
prelude
public import FrontierIndex
public import FrontierNormalization

@[expose] public section
namespace Erdos41.FrontierCofinal

/-- Shorter rows with weaker inclusive deadlines are inherited by restriction. -/
theorem restrict_row (d e : Nat → Nat) {n m : Nat} (nm : n≤m)
    (bounds : ∀i, d i≤e i) (existsRow : FrontierIndex.ExistsRow d m) :
    FrontierIndex.ExistsRow e n := by
  obtain ⟨f,strict,hb⟩ := existsRow
  let cast (i : Fin n) : Fin m := ⟨i.val,Nat.lt_of_lt_of_le i.isLt nm⟩
  let g : (i : Fin n) → Fin (e (i.val+1)+1) := fun i => ⟨(f (cast i)).val,
    Nat.lt_of_lt_of_le (f (cast i)).isLt (Nat.succ_le_succ (bounds _))⟩
  refine ⟨g,(fun i j h => strict (cast i) (cast j) h),?_⟩
  have sub (a : Nat) (h : ∃i, (g i).val=a) : ∃j, (f j).val=a := by
    obtain ⟨i,rfl⟩ := h
    exact ⟨cast i,rfl⟩
  intro l r hl hr
  exact hb l r (fun a ha => sub a (hl a ha)) (fun a ha => sub a (hr a ha))

/-- Failure at a given rank persists at larger ranks and tighter deadlines. -/
theorem propagate (d e : Nat → Nat) {n m : Nat} (nm : n≤m)
    (bounds : ∀i, d i≤e i) (fail : FrontierCandidates.empty e n 0 []=true) :
    FrontierCandidates.empty d m 0 []=true := by
  rw [FrontierIndex.empty_iff] at fail ⊢
  exact fun h => fail (restrict_row d e nm bounds h)

/-- Both the coefficient search and the rank search may be restricted to powers
of two, while preserving the complete unbounded cubic obstruction. -/
theorem dyadic_iff :
    (∀ D : Nat, ∃ n : Nat, FrontierCandidates.empty (fun i => D*i^3) n 0 []=true) ↔
    (∀ k : Nat, ∃ j : Nat, FrontierCandidates.empty (fun i => 2^k*i^3) (2^j) 0 []=true) := by
  constructor
  · intro h k
    obtain ⟨n,hn⟩ := h (2^k)
    exact ⟨n,propagate _ _ (Nat.le_of_lt Nat.lt_two_pow_self) (fun i => Nat.le_refl _) hn⟩
  · intro h D
    obtain ⟨j,hj⟩ := h D
    exact ⟨2^j,propagate _ _ (Nat.le_refl _) (fun i =>
      Nat.mul_le_mul_right (i^3) (Nat.le_of_lt Nat.lt_two_pow_self)) hj⟩

/-- The full obstruction is exactly one zero-rooted search at some dyadic
rank for each dyadic coefficient. -/
theorem zero_seed_dyadic_iff :
    (∀ D : Nat, ∃ n : Nat, FrontierCandidates.empty (fun i => D*i^3) n 0 []=true) ↔
    (∀ k : Nat, ∃ j : Nat, FrontierCandidates.empty (fun i => 2^k*i^3) (2^j-1) 1 [0]=true) := by
  rw [dyadic_iff]
  constructor
  · intro h k
    obtain ⟨j,off⟩ := h k
    refine ⟨j,(FrontierNormalization.empty_iff_zero_seed _ _).mp ?_⟩
    simpa only [Nat.sub_add_cancel (Nat.two_pow_pos j)] using off
  · intro h k
    obtain ⟨j,off⟩ := h k
    refine ⟨j,?_⟩
    simpa only [Nat.sub_add_cancel (Nat.two_pow_pos j)] using
      (FrontierNormalization.empty_iff_zero_seed _ _).mpr off

end Erdos41.FrontierCofinal
#print axioms Erdos41.FrontierCofinal.propagate
#print axioms Erdos41.FrontierCofinal.dyadic_iff
#print axioms Erdos41.FrontierCofinal.zero_seed_dyadic_iff
