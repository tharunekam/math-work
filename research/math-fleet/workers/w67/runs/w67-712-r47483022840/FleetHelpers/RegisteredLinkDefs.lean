import FleetHelpers.LinkGeometry
import FleetHelpers.MaskFamilies

namespace FleetHelpers.RegisteredLinks
open FleetHelpers.LinkCases FleetHelpers.LinkGeometry FleetHelpers.LinkCertificate
open FleetHelpers.MaskFamilies

def pairRows (n : Nat) := (pairs n).map (asEdge n)
def tripleRows (n : Nat) := (triples n).map (asEdge n)

def family (n mask : Nat) := selected ∅ (tripleRows n) mask
def pairFamily (n mask : Nat) := selected ∅ (pairRows n) mask

def pairMask {n : Nat} (P : Finset (Finset (Fin n))) : Nat :=
  encode (pairRows n) (fun s => decide (s ∈ P))

def pairAt (n i : Nat) := (pairRows n)[i]?.getD ∅

def corner (n : Nat) (q : List Nat) : Finset (Fin n) :=
  (q.map (pairAt n)).foldr (· ∪ ·) ∅

def permFn (n : Nat) (p : List Nat) (i : Fin (n+1)) : Fin (n+1) :=
  Fin.ofNat (n+1) (p[i.val]?.getD 0)

def Registered (s : Stage) : Prop :=
  (pairRows s.vertices).Nodup ∧
  (pairRows s.vertices).toFinset = (Finset.univ : Finset (Fin s.vertices)).powersetCard 2 ∧
  (∀ q ∈ triangleClauses s.vertices s.base,
    corner s.vertices q ∈ family s.vertices s.base ∧
    ∀ e ∈ (corner s.vertices q).powersetCard 2,
      ∃ i ∈ q, i < (pairRows s.vertices).length ∧ pairAt s.vertices i = e) ∧
  ∀ r ∈ s.maps, Function.Bijective (permFn s.vertices r.permutation) ∧
    relabel (permFn s.vertices r.permutation)
      (extend (family s.vertices s.base) (pairFamily s.vertices r.link)) =
      family (s.vertices+1) r.target

instance (s : Stage) : Decidable (Registered s) := by
  unfold Registered
  infer_instance

private theorem pair_at_mem {n : Nat} (P : Finset (Finset (Fin n))) (i : Nat)
    (hi : i < (pairRows n).length) :
    (pairMask P).testBit i = decide (pairAt n i ∈ P) := by
  unfold pairMask
  rw [encode_at _ _ i hi]
  simp [pairAt,hi]

private theorem safe_legal (registered : ∀ k, Registered (stage k)) (id : CaseID) (P : Finset (Finset (Fin (stage id).vertices)))
    (safe : ∀ E ∈ family (stage id).vertices (stage id).base, ¬ E.powersetCard 2 ⊆ P) :
    Legal (stage id).vertices (stage id).base (pairMask P) := by
  intro q hq
  obtain ⟨_,_,table,_⟩ := registered id
  obtain ⟨edge,pairs_eq⟩ := table q hq
  have hn := safe _ edge
  obtain ⟨e,he,hp⟩ : ∃ e ∈ (corner (stage id).vertices q).powersetCard 2, e ∉ P := by
    apply Classical.byContradiction
    intro h
    apply hn
    intro e he
    apply Classical.byContradiction
    intro hp
    exact h ⟨e,he,hp⟩
  obtain ⟨i,hi,bound,equal⟩ := pairs_eq e he
  exact ⟨i,hi,by simpa [pairRows] using bound,
    by rw [pair_at_mem P i bound,equal]; simp [hp]⟩

/-- Every canonical old three-family with an arbitrary uniform legal link of
the required size has an explicitly identified next representative. -/
theorem canonical_of_registered (registered : ∀ k, Registered (stage k)) (id : CaseID) (P : Finset (Finset (Fin (stage id).vertices)))
    (uniform : P.IsUniform 2) (card : P.card = (stage id).need)
    (safe : ∀ E ∈ family (stage id).vertices (stage id).base, ¬ E.powersetCard 2 ⊆ P) :
    ∃ r ∈ (stage id).maps, ∃ π : Equiv.Perm (Fin ((stage id).vertices+1)),
      relabel π (extend (family (stage id).vertices (stage id).base) P) =
        family ((stage id).vertices+1) r.target := by
  obtain ⟨distinct,table,_,maps⟩ := registered id
  have subset : P ⊆ (pairRows (stage id).vertices).toFinset := by
    intro e he
    rw [table]
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,uniform e he⟩
  have cnt := (encoded_card ∅ _ P subset distinct).trans card
  have size : (present (pairs (stage id).vertices).length (pairMask P)).length =
      (stage id).need := by simpa only [pairRows,List.length_map,pairMask] using cnt
  obtain ⟨r,hr,eqr,_⟩ := classify id (pairMask P) size (safe_legal registered id P safe)
  have peq : pairFamily (stage id).vertices r.link = P := by
    have same : pairFamily (stage id).vertices r.link =
        pairFamily (stage id).vertices (pairMask P) := by
      unfold pairFamily selected
      simp only [pairRows, List.length_map]
      rw [eqr]
    exact same.trans (selected_encode ∅ _ P subset)
  obtain ⟨bij,result⟩ := maps r hr
  refine ⟨r,hr,Equiv.ofBijective _ bij,?_⟩
  rw [← peq]
  exact result

/-- A different distinguished vertex, or a different labelling of its deletion,
can be absorbed into the output permutation. -/
theorem labelled_of_registered (registered : ∀ k, Registered (stage k)) (id : CaseID) (v : Fin ((stage id).vertices+1))
    (A P : Finset (Finset (Fin (stage id).vertices))) (π : Equiv.Perm (Fin (stage id).vertices))
    (base : relabel π A = family (stage id).vertices (stage id).base)
    (uniform : P.IsUniform 2) (card : P.card = (stage id).need)
    (safe : ∀ E ∈ A, ¬ E.powersetCard 2 ⊆ P) :
    ∃ r ∈ (stage id).maps, ∃ σ : Equiv.Perm (Fin ((stage id).vertices+1)),
      relabel σ (extendAt v A P) = family ((stage id).vertices+1) r.target := by
  have hf := relabel_safe π A P safe
  rw [base] at hf
  obtain ⟨r,hr,e,he⟩ := canonical_of_registered registered id (relabel π P)
    (relabel_uniform π _ _ uniform) ((relabel_card π _).trans card) hf
  refine ⟨r,hr,(place v π).trans e,?_⟩
  change relabel (e ∘ (place v π)) (extendAt v A P) = _
  rw [← relabel_comp, place_extend, base, he]

#print axioms labelled_of_registered
end FleetHelpers.RegisteredLinks
