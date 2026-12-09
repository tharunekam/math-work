prelude
import Support26407FactorSupport
import Support26407PackingPhysical

namespace Support26407FactorSupport
open Support26407PackingLedger Support26407ForestPhysical Repeated41TailRows
open Support26407DirectMasks Support26407PackingPhysical Support26407PackingPrices

theorem unused_nodup {K : List Nat} (nd : K.Nodup) : (unusedAnchors K).Nodup := by
  change ((K.filter _).mergeSort _).Nodup
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (List.filter_sublist.nodup nd)

theorem unused_fields {V K out : List Nat} (laws : Laws V K out)
    (ordinary : ∀ t ∈ V, PrimeDivisors t ∧ t≠2 ∧ t≠41) :
    (unusedAnchors K).Nodup ∧ ∀ t ∈ unusedAnchors K, PrimeDivisors t ∧ t≠2 ∧ t≠41 := by
  refine ⟨unused_nodup (List.nodup_append.mp (laws.parts.nodup_iff.mp laws.nodup)).1, ?_⟩
  intro t ht
  exact ordinary t (core_mem laws (mem_unused.mp ht).1)

theorem row_anchor_fields (a : Arm) (r : PriceRow) (hr : r ∈ data a)
    {V out : List Nat} (laws : Laws V (Support26407PackingRows.core a r.mask) out)
    (ordinary : ∀ t ∈ V, PrimeDivisors t ∧ t≠2 ∧ t≠41) :
    r.anchors.Nodup ∧ ∀ t ∈ r.anchors, PrimeDivisors t ∧ t≠2 ∧ t≠41 := by
  rw [anchors_agree a r hr]
  exact unused_fields laws ordinary

/-- Every nonempty chain contributes its actual head to the head list. -/
theorem mem_heads {q : Nat} {later : List Nat} (cs : List (List Nat))
    (hc : q::later ∈ cs) : q ∈ heads cs := by
  induction cs with
  | nil => simp at hc
  | cons c cs ih =>
    rcases List.mem_cons.mp hc with eq | tail
    · cases eq
      exact List.mem_cons_self ..
    · cases c with
      | nil => exact ih tail
      | cons _ _ => exact List.mem_cons_of_mem _ (ih tail)

theorem tagged_leaf {V K out : List Nat} (laws : Laws V K out)
    {free : List (List Nat)} {paid : List (Nat × List Nat)}
    (physical : PhysicalChains out (unusedAnchors K) free paid)
    {s : Nat} {c : List Nat} (hc : (s,c) ∈ paid) :
    ∃ q later, c=q::later ∧ q ∈ out ∧ s=Support26407ForestAnchors.mask (unusedAnchors K) q ∧
      ∀ t, PrimeDivisors t → t ∣ q+1 → t≠2 → t≠41 → t ∈ unusedAnchors K := by
  obtain ⟨q,later,shape,mask,leaf,_⟩ := physical.labelledPaths (s,c) hc
  have inside : q ∈ out := by
    apply physical.cover.mem_iff.mpr
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨(s,c),hc,shape ▸ List.mem_cons_self ..⟩
  exact ⟨q,later,shape,inside,mask,leaf_anchor laws inside leaf⟩

theorem row_tagged_leaf (a : Arm) (r : PriceRow) (hr : r ∈ data a)
    {V out : List Nat} (laws : Laws V (Support26407PackingRows.core a r.mask) out)
    {free : List (List Nat)} {paid : List (Nat × List Nat)}
    (physical : PhysicalChains out r.anchors free paid)
    {s : Nat} {c : List Nat} (hc : (s,c) ∈ paid) :
    ∃ q later, c=q::later ∧ q ∈ out ∧ s=Support26407ForestAnchors.mask r.anchors q ∧
      ∀ t, PrimeDivisors t → t ∣ q+1 → t≠2 → t≠41 → t ∈ r.anchors := by
  rw [anchors_agree a r hr] at physical ⊢
  exact tagged_leaf laws physical hc

theorem seed_five {a : Nat} (ha : a%4=2) : 5 ∣ 2^a+1 := by
  have periodic (k : Nat) : (2^(4*k+2))%5 = 4 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 4*(k+1)+2 = (4*k+2)+4 by omega, Nat.pow_add, Nat.mul_mod, ih]
  have h := periodic (a/4)
  rw [show 4*(a/4)+2 = a by omega] at h
  exact Nat.dvd_of_mod_eq_zero (by omega)

theorem five_prime : PrimeDivisors 5 :=
  trialPrime_sound (by decide +kernel)

/-- Form the partition and the no-five law from the actual core and the
canonical unique-supplier and exclusive-seed conclusions. -/
theorem laws_of_seed {V K : List Nat} {a : Nat} (nd : V.Nodup) (nk : K.Nodup) (inc : K ⊆ V)
    (child : ∀ p ∈ V, ∀ t, PrimeDivisors t → t≠2 → t≠41 → t ∣ p+1 → t ∈ V)
    (unique : ∀ t ∈ V, ∀ p ∈ V, ∀ r ∈ V, t ∣ p+1 → t ∣ r+1 → p=r)
    (seedExclusive : ∀ t ∈ V, t ∣ 2^a+1 → ∀ p ∈ V, ¬ t ∣ p+1)
    (ha : a%4=2) : Laws V K (remainder V K) := by
  refine ⟨nd,Support26407PackingPhysical.split V K nk inc,child,unique,?_⟩
  intro p hp dvd
  have h5 := child p hp 5 five_prime (by decide) (by decide) dvd
  exact seedExclusive 5 h5 (seed_five ha) p hp dvd

theorem actual_row_laws (arm : Arm) (r : PriceRow) {V : List Nat} {a : Nat}
    (nd : V.Nodup) (base : Support26407DirectMasks.anchors arm ⊆ V)
    (row : r.mask = actual arm V)
    (child : ∀ p ∈ V, ∀ t, PrimeDivisors t → t≠2 → t≠41 → t ∣ p+1 → t ∈ V)
    (unique : ∀ t ∈ V, ∀ p ∈ V, ∀ w ∈ V, t ∣ p+1 → t ∣ w+1 → p=w)
    (seedExclusive : ∀ t ∈ V, t ∣ 2^a+1 → ∀ p ∈ V, ¬ t ∣ p+1)
    (ha : a%4=2) :
    Laws V (Support26407PackingRows.core arm r.mask)
      (remainder V (Support26407PackingRows.core arm r.mask)) := by
  rw [row]
  obtain ⟨nk,inc⟩ := actual_fields arm V base
  exact laws_of_seed nd nk inc child unique seedExclusive ha

#print axioms row_anchor_fields
#print axioms mem_heads
#print axioms tagged_leaf
#print axioms row_tagged_leaf
#print axioms actual_row_laws
end Support26407FactorSupport
