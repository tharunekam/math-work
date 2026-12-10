import FleetHelpers.PhysicalPairCount

/-! Canonical physical-link membership for arbitrary repeated-fibre
patterns, and a cardinality refinement for unequal multiplicities.
These lemmas are independent of the number of type pools. Candidate
source awaiting the official Lean compiler and axiom replay. -/

namespace FleetHelpers.PhysicalMultiplicityLink

open Finset FleetHelpers.Blowup

variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]

/-- It suffices to inspect the canonical full fibre and its complement
for each colour. In particular this criterion handles any number of
repeated colours, and singleton tails. -/
theorem mem_iff_full_fibres (f : V → W) (H : Finset (Finset W))
    (L : W → ℕ → Finset (Finset V)) (I : W → Finset (Finset V))
    (r : ℕ) (e : Finset V) :
    e ∈ family f H L I r ↔
      e.card = r ∧ (Set.InjOn f (e : Set V) → e.image f ∈ H) ∧
      ∀ i, 2 ≤ (e.filter (fun x => f x = i)).card →
        ((e.filter (fun x => f x ≠ i)) = ∅ ∧ e ∈ I i) ∨
        (2 ≤ (e.filter (fun x => f x ≠ i)).card ∧
          e.filter (fun x => f x ≠ i) ∈
            L i (e.filter (fun x => f x = i)).card) := by
  classical
  constructor
  · intro he
    obtain ⟨hc, hi, hall⟩ := mem_filter.mp he
    refine ⟨(mem_powersetCard.mp hc).2, hi, ?_⟩
    intro i hs
    have split : e.filter (fun x => f x = i) ∪
        e.filter (fun x => f x ≠ i) = e := by
      ext x
      by_cases h : f x = i <;> simp [h]
    exact hall i _ _ split
      (fun x hx => (mem_filter.mp hx).2)
      (fun x hx => (mem_filter.mp hx).2) hs
  · rintro ⟨hc, hi, hall⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,hi,?_⟩
    intro i A T eq ha ht hs
    have hA : e.filter (fun x => f x = i) = A := by
      rw [← eq]
      exact recover_union_fibre f i A T ha ht
    have hT : e.filter (fun x => f x ≠ i) = T := by
      ext x
      rw [mem_filter, ← eq, mem_union]
      constructor
      · rintro ⟨hx,hn⟩
        rcases hx with hx | hx
        · exact (hn (ha x hx)).elim
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, ht x hx⟩
    have out := hall i (show 2 ≤ (e.filter (fun x => f x = i)).card by rwa [hA])
    rwa [hA,hT] at out

/- For distinct multiplicities, the cardinalities of the recovered
fibres determine the orientation, even when both ordered colour pairs
are present. Thus no artificial orientation restriction is necessary
for a pure (a,b) contribution with a≠b. -/
omit [Fintype V] in
theorem pairEncode_injective_of_ne_sizes (f : V → W)
    (J : Finset (W × W)) (P Q : W × W → Finset (Finset V))
    {a b : ℕ} (different : a ≠ b) (pa : 0 < a) (pb : 0 < b)
    (distinct : ∀ p ∈ J, p.1 ≠ p.2)
    (left : ∀ p ∈ J, ∀ A ∈ P p, A.card = a ∧ ∀ x ∈ A, f x = p.1)
    (right : ∀ p ∈ J, ∀ T ∈ Q p, T.card = b ∧ ∀ x ∈ T, f x = p.2) :
    Function.Injective (pairEncode J P Q) := by
  classical
  rintro ⟨p,A,T⟩ ⟨q,B,U⟩ eq
  change A.val ∪ T.val = B.val ∪ U.val at eq
  obtain ⟨ca,ha⟩ := left p.val p.property A.val A.property
  obtain ⟨ct,ht⟩ := right p.val p.property T.val T.property
  obtain ⟨cb,hb⟩ := left q.val q.property B.val B.property
  obtain ⟨cu,hu⟩ := right q.val q.property U.val U.property
  have na : A.val.Nonempty := card_pos.mp (by omega)
  have nt : T.val.Nonempty := card_pos.mp (by omega)
  have nb : B.val.Nonempty := card_pos.mp (by omega)
  have nu : U.val.Nonempty := card_pos.mp (by omega)
  have cpq : ({p.val.1,p.val.2} : Finset W) = {q.val.1,q.val.2} := by
    rw [← image_two_fibres f ha ht na nt, ← image_two_fibres f hb hu nb nu, eq]
  have pne := distinct p.val p.property
  have qne := distinct q.val q.property
  have pleft : ∀ x ∈ T.val, f x ≠ p.val.1 :=
    fun x hx h => pne (h.symm.trans (ht x hx))
  have pright : ∀ x ∈ A.val, f x ≠ p.val.2 :=
    fun x hx h => pne ((ha x hx).symm.trans h)
  have qleft : ∀ x ∈ U.val, f x ≠ q.val.1 :=
    fun x hx h => qne (h.symm.trans (hu x hx))
  have qright : ∀ x ∈ B.val, f x ≠ q.val.2 :=
    fun x hx h => qne ((hb x hx).symm.trans h)
  have hm : p.val.1 ∈ ({q.val.1,q.val.2} : Finset W) := by
    rw [← cpq]
    simp
  have sameLeft : p.val.1 = q.val.1 := by
    rcases (show p.val.1 = q.val.1 ∨ p.val.1 = q.val.2 by simpa using hm)
      with h | h
    · exact h
    · have e1 := recover_union_fibre f p.val.1 A.val T.val ha pleft
      have e2 : (B.val ∪ U.val).filter (fun x => f x = p.val.1) = U.val := by
        rw [h, union_comm]
        exact recover_union_fibre f q.val.2 U.val B.val hu qright
      have eu : A.val = U.val :=
        e1.symm.trans ((congrArg (fun S : Finset V =>
          S.filter (fun x => f x = p.val.1)) eq).trans e2)
      exact (different (ca.symm.trans ((congrArg Finset.card eu).trans cu))).elim
  have hn : p.val.2 ∈ ({q.val.1,q.val.2} : Finset W) := by
    rw [← cpq]
    simp
  have sameRight : p.val.2 = q.val.2 := by
    rcases (show p.val.2 = q.val.1 ∨ p.val.2 = q.val.2 by simpa using hn)
      with h | h
    · exact (pne (sameLeft.trans h.symm)).elim
    · exact h
  have pq : p = q := Subtype.ext (Prod.ext sameLeft sameRight)
  subst q
  have ab : A = B := by
    apply Subtype.ext
    have e := congrArg (fun S : Finset V => S.filter (fun x => f x = p.val.1)) eq
    rw [recover_union_fibre f _ _ _ ha pleft, recover_union_fibre f _ _ _ hb qleft] at e
    exact e
  have tu : T = U := by
    apply Subtype.ext
    have swapped : T.val ∪ A.val = U.val ∪ B.val := by
      rw [union_comm T.val A.val, union_comm U.val B.val, eq]
    have e := congrArg (fun S : Finset V => S.filter (fun x => f x = p.val.2)) swapped
    rw [recover_union_fibre f _ _ _ ht pright, recover_union_fibre f _ _ _ hu qright] at e
    exact e
  subst B
  subst U
  rfl

omit [Fintype V] in
theorem pairFamily_card_of_ne_sizes (f : V → W)
    (J : Finset (W × W)) (P Q : W × W → Finset (Finset V))
    {a b : ℕ} (different : a ≠ b) (pa : 0 < a) (pb : 0 < b)
    (distinct : ∀ p ∈ J, p.1 ≠ p.2)
    (left : ∀ p ∈ J, ∀ A ∈ P p, A.card = a ∧ ∀ x ∈ A, f x = p.1)
    (right : ∀ p ∈ J, ∀ T ∈ Q p, T.card = b ∧ ∀ x ∈ T, f x = p.2) :
    (pairFamily J P Q).card = ∑ p : ↥J, (P p.val).card * (Q p.val).card := by
  classical
  rw [pairFamily, card_image_of_injective _
    (pairEncode_injective_of_ne_sizes f J P Q different pa pb distinct left right), card_univ]
  simp only [PairCodes, Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe]

end FleetHelpers.PhysicalMultiplicityLink
