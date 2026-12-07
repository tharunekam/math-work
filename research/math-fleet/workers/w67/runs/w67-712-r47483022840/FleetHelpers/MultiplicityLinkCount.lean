import FleetHelpers.MultiplicityLink
import FleetHelpers.DoubleFiber

/-! Count the simultaneous multiplicity construction using the existing
section and fibre recovery maps. This is candidate source, not a receipt. -/

namespace FleetHelpers.MultiplicityLink

open Finset FleetHelpers.Blowup
open FleetHelpers.LinkExtension (doubleEdge double_mem_iff fiber source_fiber other_fiber recover_section)

variable {n r k t : ℕ}

private abbrev Choices (s t : ℕ) := ↥((univ : Finset (Fin t)).powersetCard s)

private abbrev Codes (S : Finset ℕ) (L : Fin n → ℕ → Finset (Finset (Fin n))) (t : ℕ) :=
  (s : ↥S) × (i : Fin n) × (Choices s.val t ×
    ((e : ↥(L i s.val)) × (↥e.val → Fin t)))

private noncomputable def encode (S : Finset ℕ)
    (L : Fin n → ℕ → Finset (Finset (Fin n))) (t : ℕ)
    (c : Codes S L t) :=
  doubleEdge c.2.1 c.2.2.1.val c.2.2.2.1.val c.2.2.2.2

private theorem size_choice {s t : ℕ} (J : Choices s t) : J.val.card = s :=
  (mem_powersetCard.mp J.property).2

/-- Distinct multiplicities cannot give the same mixed edge: recover the
unique repeated colour, its entire fibre, the companion edge and section. -/
private theorem unique_code {S : Finset ℕ} {L : Fin n → ℕ → Finset (Finset (Fin n))}
    (allowed : ∀ s ∈ S, 2 ≤ s)
    (avoid : ∀ s ∈ S, ∀ i, ∀ e ∈ L i s, i ∉ e) :
    Function.Injective (encode S L t) := by
  classical
  rintro ⟨s,i,J,⟨e,he⟩,g⟩ ⟨s',i',J',⟨e',he'⟩,g'⟩ eq
  change doubleEdge i J.val e g = doubleEdge i' J'.val e' g' at eq
  have ii : i = i' := by
    by_contra diff
    have small := other_fiber J'.val g' diff
    rw [← eq, source_fiber J.val g (avoid s.val s.property i e he), size_choice] at small
    have lower := allowed s.val s.property
    omega
  subst i'
  have a := congrArg (fun G => fiber G i) eq
  rw [source_fiber J.val g (avoid s.val s.property i e he),
    source_fiber J'.val g' (avoid s'.val s'.property i e' he')] at a
  have ss : s = s' := by
    apply Subtype.ext
    simpa only [size_choice] using congrArg Finset.card a
  subst s'
  have jj : J = J' := Subtype.ext a
  subst J'
  have b := congrArg (fun G : Finset (Fin n × Fin t) => G.filter (fun v => v.1 ≠ i)) eq
  rw [recover_section J.val g (avoid s.val s.property i e he),
    recover_section J.val g' (avoid s.val s.property i e' he')] at b
  have ee : e = e' := by
    simpa only [image_sectionEdge] using congrArg (Finset.image Prod.fst) b
  subst e'
  have gg : g = g' := by
    funext x
    have mem : (x.val,g x) ∈ sectionEdge e g :=
      mem_sectionEdge.mpr ⟨x.property,rfl⟩
    rw [b] at mem
    exact (mem_sectionEdge.mp mem).choose_spec.symm
  subst g'
  rfl

private theorem codes_card {S : Finset ℕ} {L : Fin n → ℕ → Finset (Finset (Fin n))}
    (u : ∀ s ∈ S, ∀ i, (L i s).IsUniform (r-s)) :
    Fintype.card (Codes S L t) =
      ∑ s : ↥S, ∑ i : Fin n, t.choose s.val * (L i s.val).card * t^(r-s.val) := by
  classical
  change Fintype.card ((s : ↥S) × (i : Fin n) × (Choices s.val t ×
    ((e : ↥(L i s.val)) × (↥e.val → Fin t)))) = _
  rw [Fintype.card_sigma]
  apply sum_congr rfl
  intro s _
  rw [Fintype.card_sigma]
  apply sum_congr rfl
  intro i _
  have choices : Fintype.card (Choices s.val t) = t.choose s.val := by
    simp [Choices,card_powersetCard]
  simp only [Fintype.card_prod,Fintype.card_sigma,Fintype.card_fun,Fintype.card_fin,
    choices,Fintype.card_coe]
  have same : (∑ e : ↥(L i s.val), t^e.val.card) =
      (L i s.val).card * t^(r-s.val) := by
    calc
      _ = ∑ _e : ↥(L i s.val), t^(r-s.val) :=
        sum_congr rfl fun e _ => by rw [u s.val s.property i e.val e.property]
      _ = _ := by simp
  rw [same,Nat.mul_assoc]

private theorem code_mem (H : Finset (Finset (Fin n)))
    (I : Fin n → Finset (Finset (Fin n × Fin t)))
    {S : Finset ℕ} {L : Fin n → ℕ → Finset (Finset (Fin n))}
    (allowed : ∀ s ∈ S, 2 ≤ s ∧ s ≤ r-2)
    (hr : 4 ≤ r)
    (u : ∀ s ∈ S, ∀ i, (L i s).IsUniform (r-s))
    (avoid : ∀ s ∈ S, ∀ i, ∀ e ∈ L i s, i ∉ e)
    (c : Codes S L t) :
    encode S L t c ∈ family Prod.fst H L I r := by
  classical
  rcases c with ⟨s,i,J,⟨e,he⟩,g⟩
  let A := J.val.image (Prod.mk i)
  let T := sectionEdge e g
  have ac : A.card = s.val := by
    rw [A,card_image_of_injective _ (fun x y h => congrArg Prod.snd h),size_choice]
  have tc : T.card = r-s.val := (card_sectionEdge e g).trans (u s.val s.property i e he)
  have ca : ∀ v ∈ A, v.1 = i := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    rfl
  have ct : ∀ v ∈ T, v.1 ≠ i := by
    rintro ⟨j,b⟩ hj eq
    exact avoid s.val s.property i e he (eq ▸ (mem_sectionEdge.mp hj).choose)
  have sep : Disjoint A T := disjoint_left.mpr fun v hv hw => ct v hw (ca v hv)
  have sizes := allowed s.val s.property
  have ec : (A ∪ T).card = r := by
    rw [card_union_of_disjoint sep,ac,tc]
    omega
  change A ∪ T ∈ family Prod.fst H L I r
  apply mixed_mem Prod.fst H L I ec ca ct (by omega) (by omega)
  rw [ac]
  exact sectionEdge_mem_liftFamily he (u s.val s.property i e he) g

/-- All admissible monochromatic internal edges, with no assumption that
the supplied internal families are supported entirely on their fibres. -/
noncomputable def monoFamily (I : Fin n → Finset (Finset (Fin n × Fin t)))
    (r : ℕ) : Finset (Finset (Fin n × Fin t)) := by
  classical
  exact (univ.powersetCard r).filter fun e => ∃ i, e ∈ I i ∧ ∀ v ∈ e, v.1 = i

/-- Finite simultaneous-multiplicity inequality. The final term counts the
actual internal edges. A separate balanced internal transport realizes
n times the t-vertex extremal number. -/
theorem finite_bound (H : Finset (Finset (Fin n)))
    (L : Fin n → ℕ → Finset (Finset (Fin n)))
    (I : Fin n → Finset (Finset (Fin n × Fin t)))
    (S : Finset ℕ) (hr : 4 ≤ r) (hk : r ≤ k)
    (allowed : ∀ s ∈ S, 2 ≤ s ∧ s ≤ r-2)
    (hu : H.IsUniform r) (hf : ¬ H.ContainsCompleteHypergraph r k)
    (lu : ∀ s ∈ S, ∀ i, (L i s).IsUniform (r-s))
    (lf : ∀ i s, 2 ≤ s → s ≤ r-2 →
      ¬ (L i s).ContainsCompleteHypergraph (r-s) (k-s))
    (avoid : ∀ s ∈ S, ∀ i, ∀ e ∈ L i s, i ∉ e)
    (inside : ∀ i, ¬ (I i).ContainsCompleteHypergraph r k) :
    H.card*t^r + (∑ s : ↥S, ∑ i : Fin n, t.choose s.val*(L i s.val).card*t^(r-s.val)) +
      (monoFamily I r).card ≤ Hypergraph.cliqueExtremalNumber (n*t) r k := by
  classical
  let G := liftFamily (Prod.fst : Fin n × Fin t → Fin n) H r
  let B := (univ : Finset (Codes S L t)).image (encode S L t)
  let C := monoFamily I r
  let D := family Prod.fst H L I r
  have bb : B.card = ∑ s : ↥S, ∑ i : Fin n, t.choose s.val*(L i s.val).card*t^(r-s.val) := by
    rw [B,card_image_of_injective _ (unique_code (fun s hs => (allowed s hs).1) avoid),card_univ]
    exact codes_card lu
  have inner : B ⊆ D := by
    intro e he
    obtain ⟨c,_,rfl⟩ := mem_image.mp he
    exact code_mem H I allowed hr lu avoid c
  have csub : C ⊆ D := by
    intro e he
    obtain ⟨sz,i,hi,mono⟩ := mem_filter.mp he
    exact internal_mem Prod.fst H L I (by omega) (mem_powersetCard.mp sz).2 hi mono
  have sepGB : Disjoint G B := by
    apply disjoint_left.mpr
    intro e he hb
    obtain ⟨⟨s,i,J,⟨T,hT⟩,g⟩,_,rfl⟩ := mem_image.mp hb
    have inj := (mem_filter.mp he).2.1
    have lower := (allowed s.val s.property).1
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1<J.val.card by rw [size_choice]; omega)
    have aIn : (i,a) ∈ doubleEdge i J.val T g := double_mem_iff.mpr (Or.inl ⟨rfl,ha⟩)
    have bIn : (i,b) ∈ doubleEdge i J.val T g := double_mem_iff.mpr (Or.inl ⟨rfl,hb⟩)
    exact ab (congrArg Prod.snd (inj aIn bIn rfl))
  have sepC : Disjoint (G ∪ B) C := by
    apply disjoint_left.mpr
    intro e he hc
    obtain ⟨sz,j,_,mono⟩ := mem_filter.mp hc
    rcases mem_union.mp he with hg | hb
    · have inj := (mem_filter.mp hg).2.1
      have ec := (mem_powersetCard.mp sz).2
      obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < e.card by omega)
      exact ab (inj ha hb ((mono a ha).trans (mono b hb).symm))
    · obtain ⟨⟨s,i,J,⟨T,hT⟩,g⟩,_,rfl⟩ := mem_image.mp hb
      have lower := (allowed s.val s.property).1
      have upper := (allowed s.val s.property).2
      have tc := lu s.val s.property i T hT
      obtain ⟨a,ha,_,_,_⟩ := one_lt_card.mp (show 1<J.val.card by rw [size_choice]; omega)
      obtain ⟨b,hb,_,_,_⟩ := one_lt_card.mp (show 1<T.card by omega)
      have aIn : (i,a) ∈ doubleEdge i J.val T g := double_mem_iff.mpr (Or.inl ⟨rfl,ha⟩)
      have bIn : (b,g ⟨b,hb⟩) ∈ doubleEdge i J.val T g :=
        double_mem_iff.mpr (Or.inr ⟨hb,rfl⟩)
      have bi : b = i := (mono _ bIn).trans (mono _ aIn).symm
      exact avoid s.val s.property i T hT (bi ▸ hb)
  have sub : (G ∪ B) ∪ C ⊆ D := union_subset
    (union_subset (lift_subset _ H L I r) inner) csub
  calc
    _ ≤ G.card+B.card+C.card :=
      Nat.add_le_add_right (Nat.add_le_add (card_mul_pow_le_liftFamily H hu t) bb.ge) _
    _ = ((G ∪ B) ∪ C).card := by
      rw [card_union_of_disjoint sepC, card_union_of_disjoint sepGB]
    _ ≤ D.card := card_le_card sub
    _ ≤ _ := card_le_extremal_of_equiv finProdFinEquiv D (uniform _ H L I r)
      (clique_free _ H L I hr hk hf lf inside)

end FleetHelpers.MultiplicityLink
