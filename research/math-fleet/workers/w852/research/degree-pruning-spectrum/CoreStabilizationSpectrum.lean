import OrdinalSparseCoreRank

/-!
Every transfinite degree-pruning process on a set reaches its greatest stable core
strictly before the successor cardinal of the vertex set. Each ordinal below the
first fixed stage occurs as the last surviving stage of an actually removed vertex.
-/

namespace DegreePruning
open Cardinal Ordinal Set
open scoped Cardinal

variable {V : Type}

private theorem removed_of_change (κ : Cardinal) (N : V → Set V) (a : Ordinal)
    (changed : layer κ N Set.univ a ≠ layer κ N Set.univ (a+1)) :
    ∃ v ∈ layer κ N Set.univ a, v ∉ layer κ N Set.univ (a+1) := by
  classical
  by_contra! none
  exact changed (Set.Subset.antisymm (fun v hv => none v hv)
    (antitone_layer κ N Set.univ (Order.le_succ a)))

/-- Choosing one loss at each strict stage injects the entire stage ordinal
into the complement of the final layer, including for a nonempty core. -/
theorem strict_stages_le_removed (κ : Cardinal) (N : V → Set V) (δ : Ordinal)
    (strict : ∀ a<δ, layer κ N Set.univ a ≠ layer κ N Set.univ (a+1)) :
    δ.card ≤ #((layer κ N Set.univ δ)ᶜ : Set V) := by
  classical
  let r : δ.ToType → Ordinal := Ordinal.typein (· < ·)
  have below (i : δ.ToType) : r i < δ :=
    (Ordinal.typein_lt_type (· < ·) i).trans_eq (Ordinal.type_toType δ)
  have lost (i : δ.ToType) := removed_of_change κ N (r i) (strict _ (below i))
  choose f alive gone using lost
  have outside (i : δ.ToType) : f i ∉ layer κ N Set.univ δ :=
    fun h => gone i (antitone_layer κ N Set.univ (Order.succ_le_of_lt (below i)) h)
  let code (i : δ.ToType) : ↥((layer κ N Set.univ δ)ᶜ : Set V) := ⟨f i,outside i⟩
  have sep {i j : δ.ToType} (ij : i<j) : f i ≠ f j := by
    intro eq
    apply gone i
    rw [eq]
    exact antitone_layer κ N Set.univ
      (Order.succ_le_of_lt ((Ordinal.typein_lt_typein (· < ·)).mpr ij)) (alive j)
  have inj : Function.Injective code := by
    intro i j eq
    have same : f i = f j := congrArg Subtype.val eq
    rcases lt_trichotomy i j with lt | equal | gt
    · exact (sep lt same).elim
    · exact equal
    · exact (sep gt same.symm).elim
  simpa only [Cardinal.mk_toType] using Cardinal.mk_le_of_injective inj

/-- A fixed stage exists without restrictions on κ, degrees, or symmetry. -/
theorem fixed_before_successor_card (κ : Cardinal) (N : V → Set V) :
    ∃ a < (Order.succ (#V)).ord, layer κ N Set.univ a = layer κ N Set.univ (a+1) := by
  classical
  let t := (Order.succ (#V)).ord
  by_contra! bad
  have big := strict_stages_le_removed κ N t bad
  have le : t.card ≤ #V := big.trans (Cardinal.mk_set_le _)
  have impossible : Order.succ (#V) ≤ #V := by simpa only [t,Cardinal.card_ord] using le
  exact (not_le_of_gt (Order.lt_succ (#V))) impossible

/-- The first stable layer, greatest stable core, and complete spectrum of
least removal ranks exist simultaneously on every neighborhood system. -/
theorem canonical_core_rank_spectrum (κ : Cardinal) (N : V → Set V) :
    ∃ (δ : Ordinal) (C : Set V) (f : V → Ordinal),
      δ < (Order.succ (#V)).ord ∧ C = layer κ N Set.univ δ ∧
      (∀ a < δ, layer κ N Set.univ a ≠ layer κ N Set.univ (a+1)) ∧
      CoreStable κ N C ∧ (∀ S, CoreStable κ N S → S ⊆ C) ∧
      CoreSparse κ N C f ∧
      (∀ a v, v ∈ layer κ N Set.univ a ↔ v ∈ C ∨ a ≤ f v) ∧
      (∀ g, CoreSparse κ N C g → ∀ v ∉ C, f v ≤ g v) ∧
      Set.range (fun v : ↥(Cᶜ : Set V) => f v.val) = Set.Iio δ ∧
      δ.card ≤ #(Cᶜ : Set V) := by
  classical
  let L := layer κ N (Set.univ : Set V)
  let Z := {a : Ordinal | L a = L (a+1)}
  obtain ⟨t,ht,tf⟩ := fixed_before_successor_card κ N
  have tz : t ∈ Z := tf
  obtain ⟨δ,hδ,least⟩ := wellFounded_lt.has_min Z ⟨t,tz⟩
  have fix : L δ = L (δ+1) := hδ
  have first (a : Ordinal) (ad : a < δ) : L a ≠ L (a+1) := fun he => least a he ad
  have under : δ ≤ t := le_of_not_gt (fun lt => least t tz lt)
  let C := L δ
  have st : CoreStable κ N C := by
    intro v hv
    have old : v ∈ L δ := hv
    have later : v ∈ layer κ N Set.univ (δ+1) := (congrArg (fun U : Set V => v ∈ U) fix).mp old
    rw [successor_layer] at later
    exact later.2
  obtain ⟨f,sparse,profile,minimal⟩ := least_core_sparse_rank st δ rfl
  refine ⟨δ,C,f,under.trans_lt ht,rfl,first,st,(fun S stable => core_in_all_layers stable δ),
    sparse,profile,minimal,?_,strict_stages_le_removed κ N δ first⟩
  ext a
  constructor
  · rintro ⟨v,rfl⟩
    change f v.val < δ
    by_contra! high
    exact v.property ((profile δ v.val).2 (Or.inr high))
  · intro ha
    obtain ⟨v,alive,gone⟩ := removed_of_change κ N a (first a ha)
    have vc : v ∉ C := fun mem => gone
      (antitone_layer κ N Set.univ (Order.succ_le_of_lt ha) mem)
    have lo : a ≤ f v := ((profile a v).1 alive).resolve_left vc
    have hi : f v ≤ a := by
      by_contra! above
      exact gone ((profile (a+1) v).2 (Or.inr (Order.succ_le_of_lt above)))
    exact ⟨⟨v,vc⟩,le_antisymm hi lo⟩

end DegreePruning
#print axioms DegreePruning.strict_stages_le_removed
#print axioms DegreePruning.fixed_before_successor_card
#print axioms DegreePruning.canonical_core_rank_spectrum
