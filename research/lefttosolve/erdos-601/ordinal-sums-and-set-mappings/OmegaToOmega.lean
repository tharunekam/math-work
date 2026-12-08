import CofinalRequests
import FinitePowerOrdinal
import Mathlib.SetTheory.Ordinal.Exponential

/-! Infinitely many positive finite-power boards give the registered property at omega to omega. -/

namespace OrdinalRay.FinitePowers

open Ordinal SimpleGraph

private noncomputable abbrev limitOrd : Ordinal.{0} := ω ^ (ω : Ordinal.{0})

private theorem power_le_limit (n : ℕ) : ω ^ (n+1) ≤ limitOrd := by
  rw [← Ordinal.opow_natCast]
  exact Ordinal.opow_le_opow_right Ordinal.omega0_pos (Ordinal.natCast_lt_omega0 _).le

private theorem cofinal_powers (A : Set ℕ) (largeA : A.Infinite) (β : Ordinal.{0})
    (bounds : ∀ n ∈ A, ω ^ (n+1) ≤ β) : limitOrd ≤ β := by
  by_contra! h
  obtain ⟨c,hc,m,hm⟩ := (Ordinal.lt_omega0_opow Ordinal.omega0_ne_zero).mp h
  obtain ⟨j,rfl⟩ := Ordinal.lt_omega0.mp hc
  obtain ⟨n,hn,far⟩ := largeA.exists_notMem_finset (Finset.range j)
  have jn : j < n+1 := by
    have hnj : ¬ n < j := fun lt => far (Finset.mem_range.mpr lt)
    omega
  have hcast : (j : Ordinal.{0}) < ((n + 1 : ℕ) : Ordinal.{0}) := by exact_mod_cast jn
  have smaller : (ω : Ordinal.{0}) ^ (j : Ordinal.{0}) * (m : Ordinal.{0}) <
      (ω : Ordinal.{0}) ^ (n + 1) := by
    rw [← Ordinal.opow_natCast (ω : Ordinal.{0}) (n + 1)]
    exact Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 m) hcast
  exact (bounds n hn).not_gt (hm.trans smaller)

/-- One infinite-rank request selects an independent set containing independent
ordered boards at unbounded finite heights. Disjointness of the original
embedded boards is unnecessary. -/
theorem at_omega_pow_omega : Erdos601.HasPathOrIndepSetOfType.{0} limitOrd := by
  classical
  intro G
  by_cases hr : HasRay G
  · exact Or.inl hr
  have emb (n : ℕ) : Nonempty (order n ↪r (fun a b : limitOrd.ToType => a < b)) := by
    apply Ordinal.type_le_iff'.mp
    rw [order_type, Ordinal.type_toType]
    exact power_le_limit n
  let e (n : ℕ) := (emb n).some
  let f (n : ℕ) : RankTree.Task limitOrd.ToType :=
    ⟨shape n, (pack n).toEmbedding.trans (e n).toEmbedding, [n]⟩
  have inject : Function.Injective f := by
    intro i j eq
    exact (List.cons.inj (congrArg RankTree.Task.address eq)).1
  let D := RankTree.Task.requests limitOrd.ToType
  have pos : {n : ℕ | D.positive (f n) Set.univ}.Infinite := by
    apply (Set.infinite_univ : (Set.univ : Set ℕ).Infinite).mono
    exact fun n _ => (shape n).positive_univ
  obtain ⟨S, independent, many⟩ := D.independent_positive_infinitely_often f inject G hr pos
  refine Or.inr ⟨S, independent, le_antisymm
    ((Ordinal.type_set_le _).trans (Ordinal.type_toType _).le) ?_⟩
  apply cofinal_powers _ many _
  intro n good
  let B : Set (board n) := e n ⁻¹' S
  have rich : large n B := (positive_pack n B).mp good
  obtain ⟨g, inside⟩ := full_copy n B rich
  let intoS : order n ↪r (fun a b : S => a < b) :=
    { toEmbedding :=
        { toFun := fun x => ⟨e n (g x), inside x⟩
          inj' := fun _ _ eq => g.injective ((e n).injective (congrArg Subtype.val eq)) }
      map_rel_iff' := by
        intro x y
        change (e n (g x) < e n (g y)) ↔ order n x y
        exact (e n).map_rel_iff.trans g.map_rel_iff }
  simpa only [order_type] using intoS.ordinal_type_le

end OrdinalRay.FinitePowers

#print axioms OrdinalRay.FinitePowers.at_omega_pow_omega
