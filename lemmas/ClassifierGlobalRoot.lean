import ClassifierDistanceBudget
import ClassifierRootDistance
import ClassifierMaxRoot

/-!
# From a maximal normalized tail to a genuine global distance bound

Uses the prescribed-center version of Normal35 produced by the inherited
centered_normal.py. The linked/distant relabeling lemmas are from W878
excess/Transport.lean. Session sess-20261210-0059-a615.
-/
namespace Cage70.Geometry.GlobalRoot
open Erdos64Cage35 Finset Cage70.MaxRoot Cage70.Geometry.RootDistance

theorem linked_relabel {n : ℕ} (R : Fin n → Fin n → Bool) (p l : Equiv.Perm (Fin n)) (x y : Fin n) :
    linked (fun a b => R (p a) (l b)) x y ↔ linked R (p x) (p y) := by
  constructor
  · rintro ⟨ne,z,hx,hy⟩
    exact ⟨fun h => ne (p.injective h), l z, hx, hy⟩
  · rintro ⟨ne,z,hx,hy⟩
    refine ⟨fun h => ne (congrArg p h), l.symm z, ?_, ?_⟩
    · simpa using hx
    · simpa using hy

theorem distant_relabel {n : ℕ} (R : Fin n → Fin n → Bool) (p l : Equiv.Perm (Fin n)) (x y : Fin n) :
    distant (fun a b => R (p a) (l b)) x y ↔ distant R (p x) (p y) := by
  constructor
  · rintro ⟨hne,hn,hnw⟩
    refine ⟨fun h => hne (p.injective h), fun h => hn ((linked_relabel _ _ _ _ _).mpr h), ?_⟩
    intro w hw
    apply hnw (p.symm w)
    exact ⟨(linked_relabel _ _ _ _ _).mpr (by simpa using hw.1),
      (linked_relabel _ _ _ _ _).mpr (by simpa using hw.2)⟩
  · rintro ⟨hne,hn,hnw⟩
    exact ⟨fun h => hne (congrArg p h), fun h => hn ((linked_relabel _ _ _ _ _).mp h),
      fun w hw => hnw (p w) ⟨(linked_relabel _ _ _ _ _).mp hw.1, (linked_relabel _ _ _ _ _).mp hw.2⟩⟩


private theorem filter_map_perm (p : Equiv.Perm V) {P Q : V → Prop}
    [DecidablePred P] [DecidablePred Q] (f : ∀ u, P u ↔ Q (p u)) :
    (univ.filter P).map p.toEmbedding = univ.filter Q := by
  ext u
  constructor
  · intro hu
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hu
    exact mem_filter.mpr ⟨mem_univ _, (f v).mp (mem_filter.mp hv).2⟩
  · intro hu
    refine mem_map.mpr ⟨p.symm u, mem_filter.mpr ⟨mem_univ _, (f _).mpr ?_⟩,
      p.apply_symm_apply u⟩
    rw [p.apply_symm_apply]
    exact (mem_filter.mp hu).2

theorem pointCount_relabel (R : Inc) (p q : Equiv.Perm V) (x z : V) :
    pointCount (relabel R p q) x z = pointCount R (p x) (q z) := by
  have eq := filter_map_perm p
    (P := fun u => distant (relabel R p q) x u ∧ relabel R p q u z = true)
    (Q := fun u => distant R (p x) u ∧ R u (q z) = true)
    (fun u => and_congr (distant_relabel R p q x u) Iff.rfl)
  have he := congrArg Finset.card eq
  rw [Finset.card_map] at he
  exact he

theorem rootEdges_relabel (R : Inc) (p q : Equiv.Perm V) (x l : V) :
    rootEdges (relabel R p q) x l = rootEdges R (p x) (q l) := by
  have eq := filter_map_perm q
    (P := fun z => distant (fun a b => relabel R p q b a) l z)
    (Q := fun z => distant (fun a b => R b a) (q l) z)
    (fun z => distant_relabel (fun a b => R b a) q p l z)
  unfold rootEdges
  rw [← eq, Finset.sum_map]
  exact Finset.sum_congr rfl (fun z _ => pointCount_relabel R p q x z)

theorem rootEdges_dual (R : Inc) (x l : V) :
    rootEdges (fun a b => R b a) l x = rootEdges R x l := by
  have form (S : Inc) (y z : V) :
      pointCount S y z = ∑ u ∈ univ.filter (fun u => distant S y u),
        if S u z = true then (1 : ℕ) else 0 := by
    unfold pointCount
    rw [← Finset.filter_filter, Finset.card_filter]
  unfold rootEdges
  simp only [form]
  exact Finset.sum_comm

theorem global_bound {R : Inc} (h : ValidInc 35 R)
    (hm : IsMaximal tailEdges R) (x l : V) (edge : R x l = true) :
    rootEdges R x l ≤ tailEdges R := by
  obtain ⟨p,q,hp,hq,ht⟩ := normalized_at h x l edge
  have norm := root_eq_tail (h.perm p q) ht
  have eq : rootEdges (relabel R p q) 20 26 = tailEdges (relabel R p q) := norm
  rw [rootEdges_relabel, hp, hq] at eq
  exact eq.le.trans (hm p q ht)

theorem dual_bound {R : Inc} (h : ValidInc 35 R)
    (hm : IsMaximal tailEdges R) (l x : V) (edge : R x l = true) :
    rootEdges (fun a b => R b a) l x ≤ tailEdges R := by
  rw [rootEdges_dual]
  exact global_bound h hm x l edge

theorem max_support {R : Inc} (h : ValidInc 35 R)
    (hm : IsMaximal tailEdges R) (x : V) :
    36 ≤ 2 * (Balance.witnessSupport R x).card + 3 * tailEdges R :=
  Balance.support_budget h (distant_card h x) (global_bound h hm x)

theorem max_support_dual {R : Inc} (h : ValidInc 35 R)
    (hm : IsMaximal tailEdges R) (l : V) :
    36 ≤ 2 * (Balance.witnessSupport (fun a b => R b a) l).card + 3 * tailEdges R :=
  Balance.support_budget h.transpose (distant_card h.transpose l) (dual_bound h hm l)

theorem maximal_four {R : Inc} (h : ValidInc 35 R)
    (hm : IsMaximal tailEdges R) (four : tailEdges R ≤ 4) (x z : V) :
    (Balance.P R x z).card ≤ 1 :=
  Balance.cap_four h (distant_card h x) (fun l he => (global_bound h hm x l he).trans four) z

theorem maximal_five {R : Inc} (h : ValidInc 35 R)
    (hm : IsMaximal tailEdges R) (five : tailEdges R ≤ 5) (x z : V) :
    (Balance.P R x z).card ≤ 2 :=
  Balance.cap_five h (distant_card h x) (fun l he => (global_bound h hm x l he).trans five) z

end Cage70.Geometry.GlobalRoot
#print axioms Cage70.Geometry.GlobalRoot.rootEdges_dual
#print axioms Cage70.Geometry.GlobalRoot.global_bound
#print axioms Cage70.Geometry.GlobalRoot.dual_bound
#print axioms Cage70.Geometry.GlobalRoot.max_support
#print axioms Cage70.Geometry.GlobalRoot.max_support_dual
#print axioms Cage70.Geometry.GlobalRoot.maximal_four
#print axioms Cage70.Geometry.GlobalRoot.maximal_five

#print axioms Cage70.Geometry.GlobalRoot.pointCount_relabel
#print axioms Cage70.Geometry.GlobalRoot.rootEdges_relabel
