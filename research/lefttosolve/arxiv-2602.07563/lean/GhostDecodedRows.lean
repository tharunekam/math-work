import GhostCloneCost
import GhostThreshold

noncomputable section
open Set
open scoped BigOperators

namespace WastlundGhostDecodedRows
open WastlundGhostEdge WastlundGhostDeletion WastlundGhostPhysical WastlundGhostCloneCost
open WastlundGhostSwitch WastlundGhostStatistic

variable {R C K : Type*} [DecidableEq R] [DecidableEq C] [Fintype K]

theorem allowedRows (s : Finset (Option R × C)) (hl : Legal s) (S : Set C) (hs : enabled S s) :
    ∀ j, allowed S (rows s hl j) (cols s hl j) := by
  rintro ⟨⟨o,c⟩,hc⟩ b he
  cases o with
  | none =>
    have h : c=b := Sum.inr.inj he
    exact ⟨h.symm,h ▸ hs c hc⟩
  | some r => cases he

theorem scoreRows (s : Finset (Option R × C)) (hl : Legal s) (S : Set C) (hs : enabled S s)
    (w : R → C → ℝ) (x : C → ℝ) (B : ℝ) :
    (∑ j, cost w x S B (rows s hl j) (cols s hl j)) = amount w x s := by
  rw [physicalScore S _ _ (allowedRows s hl S hs),roundtrip]

theorem idEmbed (r : K ↪ R ⊕ C) (c : K ↪ C) (hr : respects r c) (i : K) :
    rowId (physical (r i) (c i)) = r i := by
  cases e : r i with
  | inl s => rfl
  | inr b =>
    change Sum.inr (c i) = Sum.inr b
    exact congrArg Sum.inr (hr i b e).symm

theorem rowMember (r : K ↪ R ⊕ C) (c : K ↪ C) (hr : respects r c) {a : Option R × C}
    (ha : a ∈ edges r c) : rowId a ∈ range r := by
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp ha
  exact ⟨i,(idEmbed r c hr i).symm.trans (congrArg rowId hi)⟩

theorem fullCertificate (k : ℕ) (S : Set C) (r : K ↪ R ⊕ C) (c : K ↪ C)
    (hc : Fintype.card K=k) (w : R → C → ℝ) (x : C → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ r c, 0 ≤ w r c) (hx : ∀ c, 0 ≤ x c) (v : Finset (Option R × C))
    (hv : best (family k S) w x v) (hsmall : amount w x v ≤ B) :
    amount w x v ≤ ∑ j,cost w x S B (r j) (c j) := by
  classical
  by_cases hs : (∑ j,cost w x S B (r j) (c j)) ≤ B
  · obtain ⟨legal,en,hp⟩ := decodeBelow S r c w x B hB hw hx hs
    rw [hp]
    exact hv.2 _ ⟨legal,(edgesCard r c).trans hc,en⟩
  · exact hsmall.trans (lt_of_not_ge hs).le

theorem smallCertificate [Fintype R] [Fintype C]
    (k : ℕ) (S : Set C) (b : C) (r : K ↪ R ⊕ C) (c : K ↪ C) (havoid : ∀ i,c i ≠ b)
    (hc : Fintype.card K=k) (w : R → C → ℝ) (x : C → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ r c,0 ≤ w r c) (hx : ∀ c, 0 ≤ x c) (p : Finset (Option R × C))
    (hp : uniqueBest (small k S b) w x p) (hcheap : amount w x p ≤ B)
    (hl : (∑ j,cost w x S B (r j) (c j)) ≤ amount w x p) :
    ∀ a ∈ p,rowId a ∈ range r := by
  classical
  have ha : ∀ i, allowed S (r i) (c i) := by
    by_contra hn
    exact (not_lt_of_ge (hl.trans hcheap)) (penaltyExceeds S r c w x B hB hw hx hn)
  have good := respectsEnabled S r c ha
  have hav : ∀ e∈edges r c,e.2 ≠ b := by
    intro e he
    obtain ⟨j,_,h⟩ := Finset.mem_map.mp he
    exact (congrArg Prod.snd h) ▸ havoid j
  have hE : edges r c ∈ small k S b :=
    ⟨⟨edges_legal r c good.1,(edgesCard r c).trans hc,good.2⟩,hav⟩
  rw [physicalScore S _ _ ha] at hl
  have hopt : best (small k S b) w x (edges r c) := ⟨hE,fun t ht => hl.trans (hp.1.2 t ht)⟩
  have he := hp.2 _ hopt
  intro a hmem
  exact rowMember r c good.1 (he ▸ hmem)

end WastlundGhostDecodedRows
