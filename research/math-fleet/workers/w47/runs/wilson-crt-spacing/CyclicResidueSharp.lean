import CyclicResidueRank
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin

namespace WilsonCRT

/-- Omitting the final residue makes every allowed step weakly increasing. -/
theorem castSucc_le_of_cyclic_step {n : ℕ} (x y : Fin n)
    (step : y.castSucc=x.castSucc ∨ y.castSucc=x.castSucc+1) : x.val≤y.val := by
  rcases step with same | next
  · exact Nat.le_of_eq (congrArg Fin.val same).symm
  · have bound := x.isLt
    have one : 1<n+1 := by omega
    have stays : x.val+1<n+1 := by omega
    have number := congrArg Fin.val next
    change y.val=(x.val+1%(n+1))%(n+1) at number
    rw [Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt stays] at number
    omega

/-- The product bound is attained. Enumerate the tuples omitting each last
residue in decreasing order of their digit sum, breaking ties injectively. -/
theorem avoiding_cyclic_order {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) :
    ∃ v : Fin (∏ i, k i) → (i : ι) → Fin (k i+1),
      ∀ a b, a<b → ¬∀ i, v b i=v a i ∨ v b i=v a i+1 := by
  classical
  let G := (i : ι) → Fin (k i)
  let N := Fintype.card G
  let code : G ≃ Fin N := Fintype.equivFin G
  let height (f : G) := ∑ i, (f i).val
  let key (f : G) := (code f).val + N * height f
  have recover (f : G) : key f % N = (code f).val := by
    simp [key,Nat.add_mod,Nat.mod_eq_of_lt (code f).isLt]
  have unique : Function.Injective key := by
    intro f g h
    apply code.injective
    apply Fin.ext
    exact (recover f).symm.trans ((congrArg (fun t => t%N) h).trans (recover g))
  letI : LinearOrder G := LinearOrder.lift' (fun f : G => OrderDual.toDual (key f))
    (fun _ _ h => unique h)
  have size : (Finset.univ : Finset G).card=∏ i, k i := by
    simp [G,Fintype.card_pi]
  let e := (Finset.univ : Finset G).orderEmbOfFin size
  refine ⟨fun a i => (e a i).castSucc,?_⟩
  intro a b hab good
  have backwards : key (e b)<key (e a) := e.strictMono hab
  have different : e a≠e b := fun h => (ne_of_lt hab) (e.injective h)
  have weak (i : ι) : (e a i).val≤(e b i).val :=
    castSucc_le_of_cyclic_step _ _ (good i)
  have strict : ∃ i, (e a i).val<(e b i).val := by
    by_contra! all
    apply different
    funext i
    exact Fin.ext (Nat.le_antisymm (weak i) (all i))
  obtain ⟨t,ht⟩ := strict
  have increase : height (e a)<height (e b) :=
    Finset.sum_lt_sum (fun i _ => weak i) ⟨t,Finset.mem_univ t,ht⟩
  have forwards : key (e a)<key (e b) := calc
    (code (e a)).val + N*height (e a) < N+N*height (e a) :=
      Nat.add_lt_add_right (code (e a)).isLt _
    _ = N*(height (e a)+1) := by ring
    _ ≤ N*height (e b) := Nat.mul_le_mul_left _ increase
    _ ≤ (code (e b)).val + N*height (e b) := by omega
  exact (Nat.lt_asymm forwards backwards)

/-- An exact criterion for every ordering of every m-tuple to contain the
directed equal-or-successor pair required by the CRT record argument. -/
theorem forces_cyclic_pair_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ)
    (pos : ∀ i, 0<k i) (m : ℕ) :
    (∀ v : Fin m → (i : ι) → Fin (k i+1),
      ∃ a b : Fin m, a<b ∧ ∀ i, v b i=v a i ∨ v b i=v a i+1) ↔
      (∏ i, k i)<m := by
  constructor
  · intro force
    by_contra! short
    obtain ⟨v,avoid⟩ := avoiding_cyclic_order k
    let includeIndex (a : Fin m) : Fin (∏ i, k i) := ⟨a.val,a.isLt.trans_le short⟩
    obtain ⟨a,b,hab,good⟩ := force (fun i => v (includeIndex i))
    exact avoid (includeIndex a) (includeIndex b) hab good
  · intro long v
    exact forward_cyclic_residues k pos v long

#print axioms castSucc_le_of_cyclic_step
#print axioms avoiding_cyclic_order
#print axioms forces_cyclic_pair_iff
end WilsonCRT
