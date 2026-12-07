import GhostPrivateRow
import GhostDecodedRows

noncomputable section
open Set
open scoped BigOperators

namespace WastlundGhostPhysicalNesting
open WastlundGhostPrivateRow WastlundGhostDecodedRows WastlundGhostPhysical
open WastlundGhostEdge WastlundGhostCloneCost WastlundGhostDeletion WastlundGhostStatistic WastlundGhostSwitch

variable {R C K : Type*} [DecidableEq R] [DecidableEq C]

private theorem someAt (r : K ↪ Option R) (hn : none ∉ range r) (i : K) :
    ∃ a, r i = some a := by
  cases he : r i with
  | none => exact (hn ⟨i,he⟩).elim
  | some a => exact ⟨a,rfl⟩

def fromSome (r : K ↪ Option R) (hn : none ∉ range r) : K ↪ R where
  toFun := fun i => (someAt r hn i).choose
  inj' := by
    intro i j e
    exact r.injective ((someAt r hn i).choose_spec.trans
      ((congrArg some e).trans (someAt r hn j).choose_spec.symm))

theorem fromSome_eq (r : K ↪ Option R) (hn : none ∉ range r) (i : K) :
    r i = some (fromSome r hn i) := (someAt r hn i).choose_spec

/-- The unique smaller physical matching avoids b. Every augmented row it
uses, including each ghost clone, is retained by the full physical optimum. -/
theorem physicalNested [Fintype R] [Fintype C]
    (k : ℕ) (S : Set C) (b : C) (w : R → C → ℝ) (x : C → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ r c, 0 ≤ w r c) (hx : ∀ c, 0 ≤ x c) (p v : Finset (Edge R C))
    (hp : uniqueBest (small k S b) w x p) (hv : best (family (k+1) S) w x v)
    (hc : amount w x v ≤ B) :
    range (rows p hp.1.1.1.1) ⊆ range (rows v hv.1.1) := by
  classical
  let A := R ⊕ C
  let J := Option (↥p)
  let old := rows p hp.1.1.1.1
  let oldC := cols p hp.1.1.1.1
  have avoid (i : p) : oldC i ≠ b := hp.1.1.2 i.val i.property
  have cardP : p.card = k := hp.1.1.1.2.1
  have cardV : v.card = k+1 := hv.1.2.1
  have cardJ : Fintype.card J = k+1 := by simp [J,cardP]
  let E : J ≃ (↥v) := Fintype.equivOfCardEq (by rw [cardJ,Fintype.card_coe,cardV])
  let new := E.toEmbedding.trans (rows v hv.1.1)
  let c₁ := E.toEmbedding.trans (cols v hv.1.1)
  let r₁ : J ↪ Option A := new.trans ⟨some,Option.some_injective _⟩
  let r₀ : J ↪ Option A := extendRows old
  let c₀ : J ↪ C := extendCols oldC b avoid
  let σ := cost w x S B
  let W (r : Option A) (c : C) := r.elim 0 (fun s => σ s c)
  have hpScore : (∑ i, W (r₀ i) (c₀ i))=amount w x p := by
    exact (extendScore old oldC b avoid σ).trans (scoreRows p _ S hp.1.1.1.2.2 w x B)
  have hvScore : (∑ i, W (r₁ i) (c₁ i))=amount w x v := by
    exact (Equiv.sum_comp E (fun j : v => σ (rows v hv.1.1 j) (cols v hv.1.1 j))).trans
      (scoreRows v _ S hv.1.2.2 w x B)
  have hpCheap := (WastlundGhostThreshold.smallerLe k S b w x hw hx p v hp.1 hv.1).trans hc
  have newNo : r₀ none ∉ range r₁ := by rintro ⟨i,hi⟩; cases hi
  have H := WastlundPartialNesting.partialNested r₀ r₁ c₀ c₁ none W newNo
  have nest : range r₀ ⊆ insert (r₀ none) (range r₁) := by
    apply H
    · intro r c hfixed hle
      obtain ⟨j,hcol,hrow⟩ := hfixed
      change c j=b at hcol
      change r j=none at hrow
      let r' := removeRows r j hrow
      let c' := removeCols c j
      have hcard : Fintype.card {i : J // i≠j}=k := by
        rw [Fintype.card_subtype_compl]
        simp [cardJ]
      have hlow : (∑ i,σ (r' i) (c' i)) ≤ amount w x p :=
        (removeScore r c j hrow σ).symm.trans_le (hle.trans_eq hpScore)
      have lab := smallCertificate k S b r' c' (fun i => hcol ▸ avoidsRemoved c j i)
        hcard w x B hB hw hx p hp hpCheap hlow
      rintro y ⟨i,rfl⟩
      cases i with
      | none => exact ⟨j,hrow⟩
      | some i =>
        obtain ⟨l,hl⟩ := lab i.val i.property
        exact ⟨l.val,(fillRemoved r j hrow l).trans (congrArg some hl)⟩
    · intro r c hnod
      change none ∉ range r at hnod
      let r' := fromSome r hnod
      have sc : (∑ i, W (r i) (c i)) = ∑ i,σ (r' i) (c i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [fromSome_eq r hnod i]
        rfl
      rw [hvScore,sc]
      exact fullCertificate (k+1) S r' c cardJ w x B hB hw hx v hv hc
  intro a ha
  obtain ⟨i,hi⟩ := ha
  have hmem : some a ∈ range r₀ := ⟨some i,congrArg some hi⟩
  rcases nest hmem with hn | ⟨j,hj⟩
  · cases hn
  · exact ⟨E j,Option.some.inj hj⟩

end WastlundGhostPhysicalNesting
