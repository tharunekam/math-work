import FleetHelpers.PhysicalMultiplicityLink
import FleetHelpers.BlowupCount

/-! Disjoint counting of the two-repeat contribution in physical links.
The index set contains one orientation of each unordered colour pair;
it need not be a matching. Each side can have its own admissible clone
subsets and multiplicity. This separates the combinatorial accounting
from the construction of balanced split types. Candidate for pinned
Lean replay, not a compiler receipt. -/

namespace FleetHelpers.PhysicalMultiplicityLink

open Finset FleetHelpers.Blowup

variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]

/- Recover a full fibre from the union of that fibre and its complement. -/
omit [Fintype V] in
theorem recover_union_fibre (f : V → W) (i : W) (A T : Finset V)
    (ha : ∀ x ∈ A, f x = i) (ht : ∀ x ∈ T, f x ≠ i) :
    (A ∪ T).filter (fun x => f x = i) = A := by
  classical
  ext x
  constructor
  · intro h
    obtain ⟨hu, hc⟩ := mem_filter.mp h
    rcases mem_union.mp hu with hA | hT
    · exact hA
    · exact (ht x hT hc).elim
  · intro hx
    exact mem_filter.mpr ⟨mem_union.mpr (Or.inl hx), ha x hx⟩

/- Recover the two colours without a choice of orientation. -/
omit [Fintype V] in
theorem image_two_fibres (f : V → W) {i j : W} {A T : Finset V}
    (ha : ∀ x ∈ A, f x = i) (ht : ∀ x ∈ T, f x = j)
    (na : A.Nonempty) (nt : T.Nonempty) :
    (A ∪ T).image f = {i,j} := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,hxy⟩ := mem_image.mp hy
    rcases mem_union.mp hx with hx | hx
    · have : y = i := hxy.symm.trans (ha x hx)
      simp [this]
    · have : y = j := hxy.symm.trans (ht x hx)
      simp [this]
  · intro hy
    rcases (show y = i ∨ y = j by simpa using hy) with rfl | rfl
    · obtain ⟨x,hx⟩ := na
      exact mem_image.mpr ⟨x,mem_union.mpr (Or.inl hx),ha x hx⟩
    · obtain ⟨x,hx⟩ := nt
      exact mem_image.mpr ⟨x,mem_union.mpr (Or.inr hx),ht x hx⟩

/-- A code chooses an oriented pair and a permitted subset in each fibre. -/
abbrev PairCodes (J : Finset (W × W))
    (P Q : W × W → Finset (Finset V)) :=
  (p : ↥J) × (↥(P p.val) × ↥(Q p.val))

noncomputable def pairEncode (J : Finset (W × W))
    (P Q : W × W → Finset (Finset V)) (c : PairCodes J P Q) : Finset V :=
  c.2.1.val ∪ c.2.2.val

noncomputable def pairFamily (J : Finset (W × W))
    (P Q : W × W → Finset (Finset V)) : Finset (Finset V) := by
  classical
  exact (univ : Finset (PairCodes J P Q)).image (pairEncode J P Q)

/- The two-colour code is unique. No disjointness of different clone
subsets in one colour is required: the output recovers the subsets. -/
omit [Fintype V] in
theorem pairEncode_injective (f : V → W) (J : Finset (W × W))
    (P Q : W × W → Finset (Finset V))
    (distinct : ∀ p ∈ J, p.1 ≠ p.2)
    (oriented : ∀ p ∈ J, ∀ q ∈ J,
      ({p.1,p.2} : Finset W) = {q.1,q.2} → p = q)
    (left : ∀ p ∈ J, ∀ A ∈ P p, A.Nonempty ∧ ∀ x ∈ A, f x = p.1)
    (right : ∀ p ∈ J, ∀ T ∈ Q p, T.Nonempty ∧ ∀ x ∈ T, f x = p.2) :
    Function.Injective (pairEncode J P Q) := by
  classical
  rintro ⟨p,A,T⟩ ⟨q,B,U⟩ eq
  change A.val ∪ T.val = B.val ∪ U.val at eq
  obtain ⟨na,ha⟩ := left p.val p.property A.val A.property
  obtain ⟨nt,ht⟩ := right p.val p.property T.val T.property
  obtain ⟨nb,hb⟩ := left q.val q.property B.val B.property
  obtain ⟨nu,hu⟩ := right q.val q.property U.val U.property
  have cpq : ({p.val.1,p.val.2} : Finset W) = {q.val.1,q.val.2} := by
    rw [← image_two_fibres f ha ht na nt, ← image_two_fibres f hb hu nb nu, eq]
  have pq : p = q := Subtype.ext (oriented p.val p.property q.val q.property cpq)
  subst q
  have ne := distinct p.val p.property
  have naT : ∀ x ∈ T.val, f x ≠ p.val.1 :=
    fun x hx h => ne (h.symm.trans (ht x hx))
  have nbU : ∀ x ∈ U.val, f x ≠ p.val.1 :=
    fun x hx h => ne (h.symm.trans (hu x hx))
  have ntA : ∀ x ∈ A.val, f x ≠ p.val.2 :=
    fun x hx h => ne ((ha x hx).symm.trans h)
  have nuB : ∀ x ∈ B.val, f x ≠ p.val.2 :=
    fun x hx h => ne ((hb x hx).symm.trans h)
  have ab : A = B := by
    apply Subtype.ext
    have e := congrArg (fun S : Finset V => S.filter (fun x => f x = p.val.1)) eq
    rw [recover_union_fibre f _ _ _ ha naT, recover_union_fibre f _ _ _ hb nbU] at e
    exact e
  have tu : T = U := by
    apply Subtype.ext
    have swapped : T.val ∪ A.val = U.val ∪ B.val := by
      rw [union_comm T.val A.val, union_comm U.val B.val, eq]
    have e := congrArg (fun S : Finset V => S.filter (fun x => f x = p.val.2)) swapped
    rw [recover_union_fibre f _ _ _ ht ntA, recover_union_fibre f _ _ _ hu nuB] at e
    exact e
  subst B
  subst U
  rfl

omit [Fintype V] in
theorem pairFamily_card (f : V → W) (J : Finset (W × W))
    (P Q : W × W → Finset (Finset V))
    (distinct : ∀ p ∈ J, p.1 ≠ p.2)
    (oriented : ∀ p ∈ J, ∀ q ∈ J,
      ({p.1,p.2} : Finset W) = {q.1,q.2} → p = q)
    (left : ∀ p ∈ J, ∀ A ∈ P p, A.Nonempty ∧ ∀ x ∈ A, f x = p.1)
    (right : ∀ p ∈ J, ∀ T ∈ Q p, T.Nonempty ∧ ∀ x ∈ T, f x = p.2) :
    (pairFamily J P Q).card = ∑ p : ↥J, (P p.val).card * (Q p.val).card := by
  classical
  rw [pairFamily, card_image_of_injective _
    (pairEncode_injective f J P Q distinct oriented left right), card_univ]
  simp only [PairCodes, Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe]

/-- Identify all repeated colours, including a monochromatic edge. -/
noncomputable def repeatColours (f : V → W) (e : Finset V) : Finset W := by
  classical
  exact (e.image f).filter (fun i => 2 ≤ (e.filter (fun x => f x = i)).card)

omit [Fintype V] in
theorem two_fibres_repeat (f : V → W) {i j : W} (ij : i ≠ j)
    {A T : Finset V} (ha : ∀ x ∈ A, f x = i) (ht : ∀ x ∈ T, f x = j)
    (ca : 2 ≤ A.card) (ct : 2 ≤ T.card) :
    (repeatColours f (A ∪ T)).card = 2 := by
  classical
  have na : A.Nonempty := card_pos.mp (by omega)
  have nt : T.Nonempty := card_pos.mp (by omega)
  have hT : ∀ x ∈ T, f x ≠ i := fun x hx h => ij (h.symm.trans (ht x hx))
  have hA : ∀ x ∈ A, f x ≠ j := fun x hx h => ij ((ha x hx).symm.trans h)
  have recover_i := recover_union_fibre f i A T ha hT
  have recover_j : (A ∪ T).filter (fun x => f x = j) = T := by
    rw [union_comm, recover_union_fibre f j T A ht hA]
  have eq : repeatColours f (A ∪ T) = {i,j} := by
    unfold repeatColours
    rw [image_two_fibres f ha ht na nt]
    ext x
    constructor
    · intro h
      exact (mem_filter.mp h).1
    · intro h
      refine mem_filter.mpr ⟨h,?_⟩
      rcases (show x = i ∨ x = j by simpa using h) with rfl | rfl
      · rwa [recover_i]
      · rwa [recover_j]
  rw [eq]
  simp [ij]

/-- Add the entire two-repeat contribution to any previously counted
subfamily having at most one repeated colour per edge. This provides a
registered extremal inequality, not a formula for the extremal number. -/
theorem add_pair_bound {N r k : ℕ} (lab : V ≃ Fin N) (f : V → W)
    (H : Finset (Finset W)) (L : W → ℕ → Finset (Finset V))
    (I : W → Finset (Finset V)) (G : Finset (Finset V))
    (J : Finset (W × W)) (P Q : W × W → Finset (Finset V))
    (hr : 4 ≤ r) (hk : r ≤ k)
    (base : ¬ H.ContainsCompleteHypergraph r k)
    (links : ∀ i s, 2 ≤ s → s ≤ r-2 →
      ¬ (L i s).ContainsCompleteHypergraph (r-s) (k-s))
    (inside : ∀ i, ¬ (I i).ContainsCompleteHypergraph r k)
    (gsub : G ⊆ family f H L I r)
    (gone : ∀ e ∈ G, (repeatColours f e).card ≤ 1)
    (distinct : ∀ p ∈ J, p.1 ≠ p.2)
    (oriented : ∀ p ∈ J, ∀ q ∈ J,
      ({p.1,p.2} : Finset W) = {q.1,q.2} → p = q)
    (left : ∀ p ∈ J, ∀ A ∈ P p, 2 ≤ A.card ∧ ∀ x ∈ A, f x = p.1)
    (right : ∀ p ∈ J, ∀ T ∈ Q p, 2 ≤ T.card ∧ ∀ x ∈ T, f x = p.2)
    (legal : ∀ p ∈ J, ∀ A ∈ P p, ∀ T ∈ Q p,
      A.card + T.card = r ∧ T ∈ L p.1 A.card ∧ A ∈ L p.2 T.card) :
    G.card + (∑ p : ↥J, (P p.val).card * (Q p.val).card)
      ≤ Hypergraph.cliqueExtremalNumber N r k := by
  classical
  have lne : ∀ p ∈ J, ∀ A ∈ P p, A.Nonempty ∧ ∀ x ∈ A, f x = p.1 := by
    intro p hp A hA
    obtain ⟨c,h⟩ := left p hp A hA
    exact ⟨card_pos.mp (by omega),h⟩
  have rne : ∀ p ∈ J, ∀ T ∈ Q p, T.Nonempty ∧ ∀ x ∈ T, f x = p.2 := by
    intro p hp T hT
    obtain ⟨c,h⟩ := right p hp T hT
    exact ⟨card_pos.mp (by omega),h⟩
  have sub : pairFamily J P Q ⊆ family f H L I r := by
    intro e he
    obtain ⟨⟨p,A,T⟩,_,rfl⟩ := mem_image.mp he
    obtain ⟨ca,ha⟩ := left p.val p.property A.val A.property
    obtain ⟨ct,ht⟩ := right p.val p.property T.val T.property
    obtain ⟨sz,lt,la⟩ := legal p.val p.property A.val A.property T.val T.property
    have ne := distinct p.val p.property
    have disj : Disjoint A.val T.val :=
      disjoint_left.mpr fun x hx hy => ne ((ha x hx).symm.trans (ht x hy))
    exact two_fibre_mem f H L I ne (by rw [card_union_of_disjoint disj, sz])
      ha ht ca ct lt la
  have sep : Disjoint G (pairFamily J P Q) := by
    apply disjoint_left.mpr
    intro e hg he
    obtain ⟨⟨p,A,T⟩,_,rfl⟩ := mem_image.mp he
    obtain ⟨ca,ha⟩ := left p.val p.property A.val A.property
    obtain ⟨ct,ht⟩ := right p.val p.property T.val T.property
    have h := gone _ hg
    change (repeatColours f (A.val ∪ T.val)).card ≤ 1 at h
    rw [two_fibres_repeat f (distinct p.val p.property) ha ht ca ct] at h
    omega
  calc
    _ = G.card + (pairFamily J P Q).card := by
      rw [pairFamily_card f J P Q distinct oriented lne rne]
    _ = (G ∪ pairFamily J P Q).card := (card_union_of_disjoint sep).symm
    _ ≤ (family f H L I r).card := card_le_card (union_subset gsub sub)
    _ ≤ _ := card_le_extremal_of_equiv lab _ (uniform f H L I r)
      (clique_free f H L I hr hk base links inside)

end FleetHelpers.PhysicalMultiplicityLink
