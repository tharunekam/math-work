/-
SPDX-License-Identifier: Apache-2.0

At the bottom natural alphabet the actual full branching type ω can be
recovered, because a rich first-symbol set of smaller type is finite.
This extends bounded freedom at the other word levels; there is no
claim about any designated pair pattern or an ordinal Ramsey verdict.
-/
import W19BoundedFreedom

namespace W19NaturalFreedom
open Ordinal Set W19FreedomBounds W19BoundedFreedom

/-- The order on a fixed first-symbol fiber in a tuple subset is exactly
the inherited lexicographic order on its suffixes. -/
def fiberIso {I A : Type} [LinearOrder I] [LinearOrder A]
    (S : Set (I ×ₗ A)) (i : I) : {x : S | (ofLex x.1).1 = i} ≃o
      W19PinningLimit.fiber S i where
  toFun x := ⟨(ofLex x.1.1).2, by
    obtain ⟨⟨⟨j,u⟩,hu⟩,hj⟩ := x
    change j = i at hj
    subst j
    exact hu⟩
  invFun v := ⟨⟨toLex (i,v.1),v.2⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨⟨j,u⟩,hu⟩,hj⟩
    change j = i at hj
    subst j
    rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨⟨⟨j,u⟩,hu⟩,hj⟩ ⟨⟨⟨j',v⟩,hv⟩,hj'⟩
    change j = i at hj
    change j' = i at hj'
    subst j
    subst j'
    change u ≤ v ↔ toLex (i,u) ≤ toLex (i,v)
    simp [Prod.Lex.toLex_le_toLex]

theorem nat_product_small {A : Type} [LinearOrder A] [WellFoundedLT A]
    (S : Set (ℕ ×ₗ A)) (θ : Ordinal.{0}) (hp : 0 < θ) (hpr : IsPrincipal (· + ·) θ)
    (hf : ∀ n, typeLT (W19PinningLimit.fiber S n) < θ) : typeLT S ≤ θ := by
  apply W19PinningSuccessor.type_le_of_monotone_small_fibers θ hp hpr
    (fun x : S => (ofLex x.1).1) (fun x y h => Prod.Lex.monotone_fst x.1 y.1 h)
  exact fun n => (fiberIso S n).ordinalType_congr.trans_lt (hf n)

/-- If the permitted first keys have finite order type and the individual
fibers are below one fixed positive omega power, the whole subset is
strictly below that power. -/
theorem finite_keys_lt {I A : Type} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder A] [WellFoundedLT A] (S : Set (I ×ₗ A)) (J : Set I)
    (c : Ordinal.{0}) (hc : 0 < c) (hJ : typeLT J < ω)
    (hfirst : ∀ p ∈ S, (ofLex p).1 ∈ J)
    (hf : ∀ i ∈ J, typeLT (W19PinningLimit.fiber S i) < ω ^ c) : typeLT S < ω ^ c := by
  classical
  have hcard := Ordinal.card_lt_aleph0.mpr hJ
  rw [Ordinal.card_type] at hcard
  have hfin := Cardinal.lt_aleph0_iff_set_finite.mp hcard
  let F := hfin.toFinset
  let θ := F.sup (fun i => typeLT (W19PinningLimit.fiber S i))
  have hθ : θ < ω ^ c := by
    apply (Finset.sup_lt_iff (Ordinal.opow_pos c Ordinal.omega0_pos)).mpr
    exact fun i hi => hf i (hfin.mem_toFinset.mp hi)
  have hb : typeLT S ≤ θ * typeLT J := type_restricted_product_le S J θ hfirst
    (fun i hi => Finset.le_sup (f := fun j => typeLT (W19PinningLimit.fiber S j))
      (hfin.mem_toFinset.mpr hi))
  exact hb.trans_lt (Ordinal.mul_lt_omega0_opow hc hθ hJ)

/-- Over ℕ, absence of k+1 full levels bounds a fixed-length slice by
strictly less than ω^(k+1), independently of the word length. -/
theorem nat_slice_bound (n : ℕ) : ∀ (k : ℕ) (S : Set (Tuple ℕ n)),
    ¬ Free ω n (k+1) S → typeLT S < (ω : Ordinal.{0}) ^ ((k+1 : ℕ) : Ordinal.{0}) := by
  induction n with
  | zero =>
    intro k S _
    have ht : typeLT (Tuple ℕ 0) = 1 := Ordinal.type_eq_one_of_unique (α := PUnit.{1}) _
    have hk : (0 : Ordinal.{0}) < ((k+1 : ℕ) : Ordinal.{0}) := by exact_mod_cast Nat.zero_lt_succ k
    exact ((Ordinal.type_set_le S).trans ht.le).trans_lt
      ((Ordinal.one_lt_opow).mpr ⟨Ordinal.one_lt_omega0,hk.ne'⟩)
  | succ n ih =>
    intro k S hn
    let J : Set ℕ := {i | Free ω n k (row S i)}
    have hskip (i : ℕ) : ¬ Free ω n (k+1) (row S i) := fun h => hn (Or.inl ⟨i,h⟩)
    have hJ : typeLT J < ω := lt_of_not_ge fun h => hn (Or.inr h)
    let Good : Set (ℕ ×ₗ Tuple ℕ n) := {p | p ∈ S ∧ (ofLex p).1 ∈ J}
    let Bad : Set (ℕ ×ₗ Tuple ℕ n) := {p | p ∈ S ∧ (ofLex p).1 ∉ J}
    have hc : (0 : Ordinal.{0}) < ((k+1 : ℕ) : Ordinal.{0}) := by exact_mod_cast Nat.zero_lt_succ k
    have hg (i : ℕ) : W19PinningLimit.fiber Good i ⊆ row S i := fun _ hx => hx.1
    have hb (i : ℕ) : W19PinningLimit.fiber Bad i ⊆ row S i := fun _ hx => hx.1
    have good : typeLT Good < (ω : Ordinal.{0}) ^ ((k+1 : ℕ) : Ordinal.{0}) :=
      finite_keys_lt Good J _ hc hJ (fun _ h => h.2)
        (fun i _ => (Ordinal.type_mono (hg i)).trans_lt (ih k (row S i) (hskip i)))
    have bad : typeLT Bad < (ω : Ordinal.{0}) ^ ((k+1 : ℕ) : Ordinal.{0}) := by
      cases k with
      | zero =>
        have he : Bad = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro p hp
          exact hp.2 ((free_zero ω n (row S (ofLex p).1)).mpr ⟨(ofLex p).2,hp.1⟩)
        rw [he,Ordinal.type_eq_zero_of_empty]
        exact Ordinal.opow_pos _ Ordinal.omega0_pos
      | succ j =>
        let θ : Ordinal.{0} := ω ^ ((j+1 : ℕ) : Ordinal.{0})
        have hθ : 0 < θ := Ordinal.opow_pos _ Ordinal.omega0_pos
        have hr (i : ℕ) : typeLT (W19PinningLimit.fiber Bad i) < θ := by
          by_cases hi : i ∈ J
          · have he : W19PinningLimit.fiber Bad i = ∅ := by
              apply Set.eq_empty_iff_forall_notMem.mpr
              intro x hx
              exact hx.2 hi
            rw [he,Ordinal.type_eq_zero_of_empty]
            exact hθ
          · exact (Ordinal.type_mono (hb i)).trans_lt (ih j (row S i) hi)
        apply (nat_product_small Bad θ hθ (Ordinal.isPrincipal_add_omega0_opow _) hr).trans_lt
        apply (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr
        exact Nat.cast_lt.mpr (by omega)
    exact type_lt_of_two_parts S (fun p => (ofLex p).1 ∈ J) _ good bad

/-- Full infinite natural branching in a true shortlex slice, with no
prespecified word length and no use of an edge-partition theorem. -/
theorem exists_nat_free_slice {V : Type} [LinearOrder V] [WellFoundedLT V]
    (len : V → ℕ) (hlen : Monotone len) (slices : (n : ℕ) → Set (Tuple ℕ n))
    (hfit : ∀ n, typeLT {x : V | len x = n} ≤ typeLT (slices n)) (k : ℕ)
    (hlarge : (ω : Ordinal.{0}) ^ ((k+1 : ℕ) : Ordinal.{0}) < typeLT V) :
    ∃ n, Free ω n (k+1) (slices n) := by
  by_contra! hn
  apply (not_le_of_gt hlarge)
  apply W19PinningSuccessor.type_le_of_monotone_small_fibers _
    (Ordinal.opow_pos _ Ordinal.omega0_pos) (Ordinal.isPrincipal_add_omega0_opow _) len hlen
  exact fun n => (hfit n).trans_lt (nat_slice_bound n k (slices n) (hn n))

end W19NaturalFreedom
