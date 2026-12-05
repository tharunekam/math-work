import CutRidgeSimplex

/-! Signed order-two minors of a masked composition of consecutive simplex boundaries. -/
namespace W112.TransferTwoMinors

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.CutRidgeExactness

private theorem sum_values {J : Type*} (f : J → ℤ) (h : twoTerm f) (u : Finset J) :
    (∑ i ∈ u, f i) = 0 ∨ (∑ i ∈ u, f i) = 1 ∨ (∑ i ∈ u, f i) = -1 := by
  classical
  let incl : (↥u) ↪ J := ⟨Subtype.val, Subtype.val_injective⟩
  have hs := side_eval_of_two_term f incl h
  change (∑ i : u, f i.val) = 0 ∨ (∑ i : u, f i.val) = 1 ∨ (∑ i : u, f i.val) = -1 at hs
  simpa only [Finset.sum_coe_sort] using hs

/-- A nonzero partial sum is signed by membership of any fixed nonzero term. -/
theorem signed_by_membership {J : Type*} [DecidableEq J] (f : J → ℤ) (h : twoTerm f)
    (u : Finset J) (j : J) (hj : f j ≠ 0) (nz : (∑ i ∈ u, f i) ≠ 0) :
    (∑ i ∈ u, f i) = (if j ∈ u then (1 : ℤ) else -1) * f j := by
  have totals := sum_values f h u
  have atom := sum_values f h {j}
  simp only [Finset.sum_singleton] at atom
  by_cases mem : j ∈ u
  · rw [if_pos mem,one_mul]
    have rest := sum_values f h (u.erase j)
    have combine := Finset.sum_erase_add u f mem
    omega
  · rw [if_neg mem,neg_one_mul]
    have total := sum_values f h (insert j u)
    rw [Finset.sum_insert mem] at total
    omega

variable {m : ℕ}

/-- The intermediate faces kept on one side of a partition. -/
noncomputable def transfer (u : Finset (PhysicalFace m)) (s h : PhysicalFace m) : ℤ :=
  ∑ t ∈ u, simplexEntry s t * simplexEntry t h

private theorem transfer_values (u : Finset (PhysicalFace m)) (s h : PhysicalFace m) :
    transfer u s h = 0 ∨ transfer u s h = 1 ∨ transfer u s h = -1 := by
  exact sum_values _ (simplex_boundary_two_term (Function.Embedding.refl _) s h) u

private theorem reaches {u : Finset (PhysicalFace m)} {s h : PhysicalFace m}
    (nonzero : transfer u s h ≠ 0) : s ⊆ h := by
  classical
  by_contra no
  apply nonzero
  apply Finset.sum_eq_zero
  intro j _
  by_contra nz
  obtain ⟨hs,hh⟩ := mul_ne_zero_iff.mp nz
  exact no ((bd_unit_support hs).1.trans (bd_unit_support hh).1)

private theorem adjacent_entry {s t : PhysicalFace m} (incl : s ⊆ t)
    (size : s.card+1=t.card) : simplexEntry s t ≠ 0 := by
  classical
  obtain ⟨v,hv,eq⟩ := Finset.exists_eq_insert_iff.mpr ⟨incl,size⟩
  subst t
  unfold simplexEntry
  rw [bd_unit_insert s hv]
  intro zero
  have sq := sgn_square (insert v s) v
  rw [zero] at sq
  norm_num at sq

private theorem det_of_entries (a b c d : ℤ)
    (ha : a=0 ∨ a=1 ∨ a= -1) (hb : b=0 ∨ b=1 ∨ b= -1)
    (hc : c=0 ∨ c=1 ∨ c= -1) (hd : d=0 ∨ d=1 ∨ d= -1)
    (rect : a≠0 → b≠0 → c≠0 → d≠0 → a*d=b*c) :
    -1 ≤ a*d-b*c ∧ a*d-b*c ≤ 1 := by
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;> norm_num at *

/-- On a complete nonzero rectangle both columns factor through the union of its two ridges. -/
theorem rectangle_factors (u : Finset (PhysicalFace m)) (s t h g : PhysicalFace m)
    {k : ℕ} (ss : s.card=k) (ts : t.card=k) (hs : h.card=k+2) (gs : g.card=k+2)
    (st : s≠t) (hg : h≠g)
    (a : transfer u s h ≠ 0) (b : transfer u s g ≠ 0)
    (c : transfer u t h ≠ 0) (d : transfer u t g ≠ 0) :
    transfer u s h * transfer u t g = transfer u s g * transfer u t h := by
  classical
  let mid := s ∪ t
  have sm : s ⊆ mid := Finset.subset_union_left
  have tm : t ⊆ mid := Finset.subset_union_right
  have mh : mid ⊆ h := Finset.union_subset (reaches a) (reaches c)
  have mg : mid ⊆ g := Finset.union_subset (reaches b) (reaches d)
  have lower : k < mid.card := by
    by_contra! bad
    exact st ((Finset.eq_of_subset_of_card_le sm (by omega)).trans
      (Finset.eq_of_subset_of_card_le tm (by omega)).symm)
  have upper : mid.card < k+2 := by
    by_contra! bad
    exact hg ((Finset.eq_of_subset_of_card_le mh (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le mg (by omega)))
  have sz : mid.card=k+1 := by omega
  have fact (r T : PhysicalFace m) (rm : r⊆mid) (mT : mid⊆T) (sr : r.card=k)
      (sT : T.card=k+2) (nz : transfer u r T ≠ 0) :
      transfer u r T = (if mid∈u then (1:ℤ) else -1) *
        (simplexEntry r mid * simplexEntry mid T) := by
    have left : simplexEntry r mid ≠ 0 := adjacent_entry rm (by omega)
    have right : simplexEntry mid T ≠ 0 := adjacent_entry mT (by omega)
    exact signed_by_membership _ (simplex_boundary_two_term (Function.Embedding.refl _) r T)
      u mid (mul_ne_zero left right) nz
  rw [fact s h sm mh ss hs a,fact t g tm mg ts gs d,
    fact s g sm mg ss gs b,fact t h tm mh ts hs c]
  ring

theorem all_two_minors_small (u : Finset (PhysicalFace m)) (s t h g : PhysicalFace m)
    {k : ℕ} (ss : s.card=k) (ts : t.card=k) (hs : h.card=k+2) (gs : g.card=k+2)
    (st : s≠t) (hg : h≠g) :
    -1 ≤ transfer u s h * transfer u t g - transfer u s g * transfer u t h ∧
      transfer u s h * transfer u t g - transfer u s g * transfer u t h ≤ 1 :=
  det_of_entries _ _ _ _ (transfer_values u s h) (transfer_values u s g)
    (transfer_values u t h) (transfer_values u t g) (rectangle_factors u s t h g ss ts hs gs st hg)

end W112.TransferTwoMinors
