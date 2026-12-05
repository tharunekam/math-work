import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset

/-! A finite counting lemma for signed block colorings of triples.  The type E may
be the triples of a vertex set K and C the blocks of a partition of all triples.
An orientation supplies one fair bit per block. The counting identities are
deterministic and do not assert any improvement of a Ramsey bound. -/
open scoped BigOperators

namespace W163.SignedTriples

variable {E C : Type*}

/-- The triples in one block occurring in the restriction have the same sign. -/
def Consistent (block : E → C) (sign : E → Bool) : Prop :=
  ∀ e f, block e = block f → sign e = sign f

/-- The signed coloring is constant on the restricted family of triples. -/
def Mono (block : E → C) (sign : E → Bool) (o : C → Bool) : Prop :=
  ∃ b : Bool, ∀ e, (o (block e) ^^ sign e) = b

abbrev Missed (block : E → C) := {c : C // ¬ ∃ e : E, block e = c}

private theorem xor_cancel (a b c : Bool) (h : (a ^^ b) = (a ^^ c)) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem xor_solve (a s b : Bool) (h : (a ^^ s) = b) : (b ^^ s) = a := by
  cases a <;> cases s <;> cases b <;> simp_all

theorem mono_consistent {block : E → C} {sign : E → Bool} {o : C → Bool}
    (h : Mono block sign o) : Consistent block sign := by
  cases h with
  | intro b hb =>
    intro e f he
    apply xor_cancel (o (block e))
    rw [hb e, he, hb f]

/-- Recover the orientation on a hit block from the common color and its sign.
An arbitrary free bit is supplied on each missed block. -/
noncomputable def extend (block : E → C) (sign : E → Bool) (b : Bool)
    (free : Missed block → Bool) (c : C) : Bool := by
  classical
  exact if h : ∃ e, block e = c then b ^^ sign h.choose else free ⟨c, h⟩

theorem extend_at (block : E → C) (sign : E → Bool) (h : Consistent block sign)
    (b : Bool) (free : Missed block → Bool) (e : E) :
    extend block sign b free (block e) = (b ^^ sign e) := by
  classical
  have hit : ∃ f, block f = block e := ⟨e, rfl⟩
  simp only [extend, dif_pos hit]
  rw [h _ _ hit.choose_spec]

theorem extend_mono (block : E → C) (sign : E → Bool) (h : Consistent block sign)
    (b : Bool) (free : Missed block → Bool) :
    Mono block sign (extend block sign b free) := by
  refine ⟨b, fun e => ?_⟩
  rw [extend_at block sign h]
  cases b <;> cases sign e <;> rfl

theorem exists_mono_iff (block : E → C) (sign : E → Bool) :
    (∃ o, Mono block sign o) ↔ Consistent block sign :=
  ⟨fun ⟨_, h⟩ => mono_consistent h,
   fun h => ⟨_, extend_mono block sign h false (fun _ => false)⟩⟩

/-- For a consistent, nonempty restriction the two monochromatic colors are
distinct choices. The remaining choices are precisely the orientations of missed blocks. -/
noncomputable def monoEquiv (block : E → C) (sign : E → Bool)
    (e₀ : E) (h : Consistent block sign) :
    {o : C → Bool // Mono block sign o} ≃ Bool × (Missed block → Bool) where
  toFun o := (o.val (block e₀) ^^ sign e₀, fun c => o.val c.val)
  invFun p := ⟨extend block sign p.1 p.2, extend_mono block sign h p.1 p.2⟩
  left_inv o := by
    classical
    obtain ⟨b, hb⟩ := o.property
    apply Subtype.ext
    funext c
    change extend block sign (o.val (block e₀) ^^ sign e₀) (fun c => o.val c.val) c = o.val c
    by_cases hc : ∃ e, block e = c
    · obtain ⟨e, rfl⟩ := hc
      rw [extend_at block sign h, hb e₀]
      exact xor_solve _ _ _ (hb e)
    · simp [extend, hc]
  right_inv p := by
    classical
    obtain ⟨b, free⟩ := p
    apply Prod.ext
    · change (extend block sign b free (block e₀) ^^ sign e₀) = b
      rw [extend_at block sign h]
      cases b <;> cases sign e₀ <;> rfl
    · funext c
      simp [extend, c.property]

/-- Exact cardinality of the monochromatic orientations. -/
theorem orientation_count [Fintype C] (block : E → C) (sign : E → Bool) (e₀ : E) :
    (by classical exact Fintype.card {o : C → Bool // Mono block sign o}) =
    (by classical exact if Consistent block sign then
       2 * 2 ^ Fintype.card (Missed block) else 0) := by
  classical
  by_cases h : Consistent block sign
  · rw [if_pos h, Fintype.card_congr (monoEquiv block sign e₀ h)]
    simp
  · rw [if_neg h]
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun o => h (mono_consistent o.property)⟩

/-- Restrict the triple coloring to triples entirely inside K. -/
abbrev TriplesIn {V : Type*} (K : Finset V) := {t : Finset V // t ⊆ K ∧ t.card = 3}

/-- Double count all pairs of an orientation and a tested vertex subset. Multiplying
the expected number of monochromatic subsets by the number of orientations
gives the following integer identity. The index family can be all k-sets. -/
theorem first_moment {I : Type*} [Fintype I] [Fintype C] {T : I → Type*}
    (block : (i : I) → T i → C) (sign : (i : I) → T i → Bool)
    (point : (i : I) → T i) :
    (by classical exact ∑ o : C → Bool, Fintype.card {i : I // Mono (block i) (sign i) o}) =
    (by classical exact ∑ i : I, if Consistent (block i) (sign i) then
       2 * 2 ^ Fintype.card (Missed (block i)) else 0) := by
  classical
  let flip :
      (Σ o : C → Bool, {i : I // Mono (block i) (sign i) o}) ≃
      (Σ i : I, {o : C → Bool // Mono (block i) (sign i) o}) :=
    { toFun := fun ⟨o, i, proof⟩ => ⟨i, o, proof⟩
      invFun := fun ⟨i, o, proof⟩ => ⟨o, i, proof⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ i : I, Fintype.card {o : C → Bool // Mono (block i) (sign i) o} := by
      simpa only [Fintype.card_sigma] using Fintype.card_congr flip
    _ = _ := Finset.sum_congr rfl (fun i _ => orientation_count (block i) (sign i) (point i))

/-- A strict finite certificate suffices to choose a single orientation avoiding
every tested restriction. -/
theorem choose_avoiding_orientation {I : Type*} [Fintype I] [Fintype C]
    {T : I → Type*} (block : (i : I) → T i → C) (sign : (i : I) → T i → Bool)
    (point : (i : I) → T i)
    (low : (by classical exact ∑ i : I, if Consistent (block i) (sign i) then
      2 * 2 ^ Fintype.card (Missed (block i)) else 0) < 2 ^ Fintype.card C) :
    ∃ o : C → Bool, ∀ i, ¬ Mono (block i) (sign i) o := by
  classical
  rw [← first_moment block sign point] at low
  by_contra hn
  have hpos (o : C → Bool) : 1 ≤ Fintype.card {i : I // Mono (block i) (sign i) o} := by
    have found : ∃ i, Mono (block i) (sign i) o := by
      by_contra absent
      exact hn ⟨o, fun i hi => absent ⟨i, hi⟩⟩
    obtain ⟨i, hi⟩ := found
    exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset (C → Bool)))
    (fun o _ => hpos o)
  apply (Nat.not_le_of_lt low)
  simpa using total

#print axioms choose_avoiding_orientation

/-- The finite first-moment count specialized to all k-subsets of a ground set
and all triples in each subset, with the same global block and sign functions. -/
theorem triples_first_moment {V : Type*} [DecidableEq V] [Fintype C]
    (ground : Finset V) (k : ℕ) (hk : 3 ≤ k)
    (block : Finset V → C) (sign : Finset V → Bool) :
    (by classical exact ∑ o : C → Bool, Fintype.card {K : ground.powersetCard k //
      Mono (fun t : TriplesIn K.val => block t.val) (fun t => sign t.val) o}) =
    (by classical exact ∑ K : ground.powersetCard k,
      if Consistent (fun t : TriplesIn K.val => block t.val) (fun t => sign t.val)
      then 2 * 2 ^ Fintype.card (Missed (fun t : TriplesIn K.val => block t.val)) else 0) := by
  classical
  apply first_moment (T := fun K : ground.powersetCard k => TriplesIn K.val)
  intro K
  have hcard : 3 ≤ K.val.card := (Finset.mem_powersetCard.mp K.property).2.symm ▸ hk
  exact Classical.choice (show Nonempty (TriplesIn K.val) from by
    obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨⟨t, ht, htc⟩⟩)

/-- Each index specifies a conflicting pair of triples; its vertex footprint is
their union. Different pairs can cover the same k-set, hence the inequality. -/
theorem collision_cover_bound {V J : Type*} [DecidableEq V]
    (ground : Finset V) (k : ℕ) (pairs : Finset J)
    (left right : J → Finset V)
    (hground : ∀ j ∈ pairs, left j ∪ right j ⊆ ground)
    (hk : ∀ j ∈ pairs, (left j ∪ right j).card ≤ k) :
    (pairs.biUnion (fun j => (ground.powersetCard k).filter (left j ∪ right j ⊆ ·))).card ≤
      ∑ j ∈ pairs, Nat.choose (ground.card - (left j ∪ right j).card)
                            (k - (left j ∪ right j).card) := by
  classical
  exact Finset.card_biUnion_le.trans (le_of_eq (Finset.sum_congr rfl (fun j hj =>
    Finset.card_filter_powersetCard_subset _ _ _ (hground j hj) (hk j hj))))

#print axioms triples_first_moment
#print axioms collision_cover_bound

#print axioms first_moment

#print axioms mono_consistent
#print axioms extend_at
#print axioms extend_mono
#print axioms exists_mono_iff
#print axioms monoEquiv
#print axioms orientation_count

end W163.SignedTriples
