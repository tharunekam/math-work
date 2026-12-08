import Mathlib

namespace MO364725.Resume.RankTwelveJoint

abbrev OrderedPair (C : Type*) [LinearOrder C] :=
  {p : C × C // p.1 < p.2}

abbrev RowPair {R C : Type*} [LinearOrder C] (S : R → Finset C) (r : R) :=
  {p : C × C // p.1 < p.2 ∧ p.1 ∈ S r ∧ p.2 ∈ S r}

def pairOwner {R C : Type*} [LinearOrder C] (S : R → Finset C) :
    (Σ r, RowPair S r) → OrderedPair C :=
  fun x => ⟨x.2.val, x.2.property.1⟩

theorem pair_owner_injective {R C : Type*} [LinearOrder C] (S : R → Finset C)
    (h : ∀ r s, r ≠ s → ∀ j k, j ∈ S r → k ∈ S r →
      j ∈ S s → k ∈ S s → j = k) :
    Function.Injective (pairOwner S) := by
  rintro ⟨r, ⟨p, hp⟩⟩ ⟨s, ⟨q, hq⟩⟩ he
  have hpq : p = q := congrArg Subtype.val he
  subst q
  have hrs : r = s := by
    by_contra hn
    exact (ne_of_lt hp.1) (h r s hn p.1 p.2 hp.2.1 hp.2.2 hq.2.1 hq.2.2)
  subst s
  rfl

theorem pair_budget {R C : Type*} [Fintype R] [Fintype C] [LinearOrder C]
    (S : R → Finset C)
    (h : ∀ r s, r ≠ s → ∀ j k, j ∈ S r → k ∈ S r →
      j ∈ S s → k ∈ S s → j = k) :
    Fintype.card (Σ r, RowPair S r) ≤ Fintype.card (OrderedPair C) :=
  Fintype.card_le_of_injective (pairOwner S) (pair_owner_injective S h)

def compatible {R C : Type*} [DecidableEq C] (S : R → Finset C) (r t : R) : Prop :=
  t = r ∨ ∀ j k, j ∈ S r → k ∈ S r → j ∈ S t → k ∈ S t → j = k

theorem all_rows_compatible {R C : Type*} [DecidableEq C] (S : R → Finset C)
    (h : ∀ r s, r ≠ s → ∀ j k, j ∈ S r → k ∈ S r →
      j ∈ S s → k ∈ S s → j = k) (r t : R) : compatible S r t := by
  classical
  by_cases he : t = r
  · exact Or.inl he
  · exact Or.inr (h r t (Ne.symm he))

theorem conditioned_double_cover {R C : Type*} [DecidableEq C]
    (S : R → Finset C)
    (h : ∀ r s, r ≠ s → ∀ j k, j ∈ S r → k ∈ S r →
      j ∈ S s → k ∈ S s → j = k)
    (hits : ∀ j : C, ∃ u v, u ≠ v ∧ j ∈ S u ∧ j ∈ S v)
    (r s : R) (j : C) :
    ∃ u v, u ≠ v ∧ j ∈ S u ∧ j ∈ S v ∧
      compatible S r u ∧ compatible S s u ∧
      compatible S r v ∧ compatible S s v := by
  obtain ⟨u, v, huv, hu, hv⟩ := hits j
  exact ⟨u, v, huv, hu, hv, all_rows_compatible S h r u,
    all_rows_compatible S h s u, all_rows_compatible S h r v,
    all_rows_compatible S h s v⟩

end MO364725.Resume.RankTwelveJoint
