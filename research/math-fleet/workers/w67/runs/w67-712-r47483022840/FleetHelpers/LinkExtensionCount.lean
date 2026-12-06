import FleetHelpers.DoubleFiber

namespace FleetHelpers.LinkExtension

open Finset FleetHelpers.Blowup

variable {n r k t : ℕ}

private abbrev Pairs (t : ℕ) := ↥((univ : Finset (Fin t)).powersetCard 2)

private abbrev Codes (L : Fin n → Finset (Finset (Fin n))) (t : ℕ) :=
  (i : Fin n) × (Pairs t × ((e : ↥(L i)) × (↥e.val → Fin t)))

private noncomputable def encode (L : Fin n → Finset (Finset (Fin n))) (t : ℕ)
    (c : Codes L t) := doubleEdge c.1 c.2.1.val c.2.2.1.val c.2.2.2

private theorem two (J : Pairs t) : J.val.card=2 := (mem_powersetCard.mp J.property).2

private theorem unique_code {L : Fin n → Finset (Finset (Fin n))}
    (avoid : ∀ i, ∀ e ∈ L i, i∉e) : Function.Injective (encode L t) := by
  classical
  rintro ⟨i,J,⟨e,he⟩,g⟩ ⟨i',J',⟨e',he'⟩,g'⟩ eq
  change doubleEdge i J.val e g = doubleEdge i' J'.val e' g' at eq
  have ii : i=i' := by
    by_contra diff
    have small := other_fiber J'.val g' diff
    rw [←eq,source_fiber J.val g (avoid i e he),two] at small
    omega
  subst i'
  have a := congrArg (fun G => fiber G i) eq
  rw [source_fiber J.val g (avoid i e he),source_fiber J'.val g' (avoid i e' he')] at a
  have jj : J=J' := Subtype.ext a
  subst J'
  have b := congrArg (fun G : Finset (Fin n × Fin t) => G.filter (fun v => v.1 ≠ i)) eq
  rw [recover_section J.val g (avoid i e he),recover_section J.val g' (avoid i e' he')] at b
  have ee : e=e' := by simpa only [image_sectionEdge] using congrArg (Finset.image Prod.fst) b
  subst e'
  have gg : g=g' := by
    funext x
    have mem : (x.val,g x)∈sectionEdge e g := mem_sectionEdge.mpr ⟨x.property,rfl⟩
    rw [b] at mem
    exact (mem_sectionEdge.mp mem).choose_spec.symm
  subst g'
  rfl

private theorem codes_card {L : Fin n → Finset (Finset (Fin n))}
    (u : ∀ i, (L i).IsUniform (r-2)) :
    Fintype.card (Codes L t) = ∑ i, (t.choose 2 * (L i).card * t^(r-2)) := by
  classical
  have pairs : Fintype.card (Pairs t)=t.choose 2 := by simp [Pairs,card_powersetCard]
  change Fintype.card ((i : Fin n) × (Pairs t × ((e : ↥(L i)) × (↥e.val → Fin t)))) = _
  rw [Fintype.card_sigma]
  apply sum_congr rfl
  intro i _
  simp only [Fintype.card_prod,Fintype.card_sigma,Fintype.card_fun,Fintype.card_fin,
    pairs,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
  have same : (∑ e : ↥(L i), t^e.val.card) = (L i).card * t^(r-2) := by
    calc
      _ = ∑ _e : ↥(L i), t^(r-2) := sum_congr rfl fun e _ => by rw [u i e.val e.property]
      _ = _ := by simp
  rw [same,Nat.mul_assoc]

/-- Weighted by the actual separate sizes of every lower-rank family.
The bound holds for all fibre sizes including zero and one. -/
theorem finite_bound (H : Finset (Finset (Fin n))) (L : Fin n → Finset (Finset (Fin n)))
    (hr : 4 ≤ r) (hk : r ≤ k) (hu : H.IsUniform r) (hf : ¬ H.ContainsCompleteHypergraph r k)
    (lu : ∀ i, (L i).IsUniform (r-2))
    (lf : ∀ i, ¬ (L i).ContainsCompleteHypergraph (r-2) (k-2))
    (avoid : ∀ i, ∀ e ∈ L i, i∉e) (t : ℕ) :
    H.card*t^r + ∑ i, (t.choose 2*(L i).card*t^(r-2)) ≤
      Hypergraph.cliqueExtremalNumber (n*t) r k := by
  classical
  let G := liftFamily (Prod.fst : Fin n × Fin t → Fin n) H r
  let B := (univ : Finset (Codes L t)).image (encode L t)
  let A := family (Prod.fst : Fin n × Fin t → Fin n) H L r
  have bb : B.card = ∑ i, (t.choose 2*(L i).card*t^(r-2)) := by
    rw [B,card_image_of_injective _ (unique_code avoid),card_univ]
    exact codes_card lu
  have inner : B ⊆ A := by
    intro e he
    obtain ⟨⟨i,J,⟨T,hT⟩,g⟩,_,rfl⟩ := mem_image.mp he
    exact double_in_family H (by omega) i (two J) hT (lu i T hT) (avoid i T hT) g
  have separate : Disjoint G B := by
    apply disjoint_left.mpr
    intro e he hb
    obtain ⟨⟨i,J,⟨T,hT⟩,g⟩,_,rfl⟩ := mem_image.mp hb
    have inj := (mem_filter.mp he).2.1
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1<J.val.card by rw [two]; decide)
    have aIn : (i,a) ∈ doubleEdge i J.val T g := double_mem_iff.mpr (Or.inl ⟨rfl,ha⟩)
    have bIn : (i,b) ∈ doubleEdge i J.val T g := double_mem_iff.mpr (Or.inl ⟨rfl,hb⟩)
    exact ab (congrArg Prod.snd (inj aIn bIn rfl))
  have sub : G ∪ B ⊆ A := union_subset (lift_subset _ H L r) inner
  calc
    _ ≤ G.card+B.card := Nat.add_le_add (card_mul_pow_le_liftFamily H hu t) bb.ge
    _ = (G ∪ B).card := (card_union_of_disjoint separate).symm
    _ ≤ A.card := card_le_card sub
    _ ≤ _ := card_le_extremal_of_equiv finProdFinEquiv A (uniform _ H L r) (clique_free _ H L hr hk hf lf)

end FleetHelpers.LinkExtension
