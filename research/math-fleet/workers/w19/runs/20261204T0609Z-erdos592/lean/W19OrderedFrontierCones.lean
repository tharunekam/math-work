/- SPDX-License-Identifier: Apache-2.0
Abstract induction for height-three staged completion cones. The separated
branch construction adapts orderedBranches in the accepted Erdos 591 proof
by @aliuyar1234, upstream 618a8ba165fb9d0097808c5bf546444d1790f289.
-/
import W19RootFrontierWeight
namespace W19OrderedFrontierCones
open Ordinal Set W19FrontierWeight W19RootFrontierWeight
noncomputable section
variable {X : Type} [LinearOrder X] [WellFoundedLT X]

theorem inclusion_bound {a b : Set X} (h : a⊆b) : typeLT a≤typeLT b := by
  have mono : StrictMono (Set.inclusion h) := fun _ _ hxy => hxy
  exact (RelEmbedding.ofMonotone _ mono).ordinal_type_le

/-- Each child embeds into a separate increasing block. The factor omega
counts blocks and appears on the right of the child ordinal. -/
theorem separated (a : Ordinal.{0}) {S : Set X} {T : ℕ → Set X}
    (sub : ∀ i,T i⊆S) (sep : ∀ i j,i<j → ∀ x∈T i,∀ y∈T j,x<y)
    (large : ∀ i,a≤typeLT (T i)) : a*ω≤typeLT S := by
  have chooseMap (i : ℕ) : ∃ g : a.ToType → T i, StrictMono g := by
    obtain ⟨g⟩ := Ordinal.type_le_iff'.mp ((type_toType a).le.trans (large i))
    exact ⟨g,fun _ _ h => g.map_rel_iff.mpr h⟩
  choose g hg using chooseMap
  let j (v : W19PinningSuccessor.NatProduct a.ToType) : S :=
    ⟨(g (ofLex v).1.down (ofLex v).2).1,sub _ (g _ _).2⟩
  have hj : StrictMono j := by
    rintro ⟨i,u⟩ ⟨k,v⟩ hv
    rcases Prod.Lex.lt_iff.mp hv with hl|⟨rfl,hl⟩
    · exact sep _ _ hl _ (g i.down u).2 _ (g k.down v).2
    · exact hg i.down hl
  simpa only [W19PinningSuccessor.type_natProduct,type_toType] using
    (RelEmbedding.ofMonotone j hj).ordinal_type_le

/-- The relation may distinguish arbitrarily many copies of the same
frontier. The hypotheses are about their actual ambient subsets. -/
structure Rules (C : Frontier → Set X → Prop) : Prop where
  done : ∀ S,C [] S → S.Nonempty
  leaf : ∀ F S,C (0::F) S → ∃ T : ℕ → Set X,
    (∀ i,T i⊆S) ∧ (∀ i j,i<j → ∀ x∈T i,∀ y∈T j,x<y) ∧ ∀ i,C F (T i)
  branch : ∀ h F S,C ((h+1)::F) S → ∀ k : ℕ, ∃ r≥k,∃ T⊆S,C (batch (h+1) r++F) T

theorem cone_lower {C : Frontier → Set X → Prop} (rules : Rules C)
    (F : Frontier) : ∀ S,C F S → coneBound F≤typeLT S := by
  induction F using W19FrontierWeight.wellFounded.induction with
  | h F ih =>
    intro S live
    cases F with
    | nil =>
      change (ω : Ordinal.{0})^(0 : Ordinal)≤_
      rw [opow_zero]
      apply Order.one_le_iff_pos.mpr
      apply pos_iff_ne_zero.mpr
      exact type_ne_zero_iff_nonempty.mpr (rules.done S live).to_subtype
    | cons h tail =>
      cases h with
      | zero =>
        obtain ⟨T,sub,sep,stay⟩ := rules.leaf tail S live
        rw [leaf_cone]
        apply separated _ sub sep
        exact fun i => ih tail ⟨0,0,tail,rfl,rfl⟩ (T i) (stay i)
      | succ h =>
        apply positive_cone
        intro k
        obtain ⟨r,kr,T,sub,stay⟩ := rules.branch h tail S live k
        exact ⟨r,kr,(ih _ ⟨h+1,r,tail,rfl,rfl⟩ T stay).trans (inclusion_bound sub)⟩

theorem root_lower {C : Frontier → Set X → Prop} (rules : Rules C) {S : Set X}
    (starts : ∀ k : ℕ, ∃ r≥k,∃ T⊆S,C (initialPositive r) T) :
    (ω : Ordinal.{0})^(unitWeight 3)≤typeLT S := by
  apply root_cone
  intro k
  obtain ⟨r,kr,T,sub,live⟩ := starts k
  exact ⟨r,kr,(cone_lower rules _ T live).trans (inclusion_bound sub)⟩

theorem full_type {C : Frontier → Set X → Prop} (rules : Rules C) {S : Set X}
    (ambient : typeLT X=(ω : Ordinal.{0})^(unitWeight 3))
    (starts : ∀ k : ℕ, ∃ r≥k,∃ T⊆S,C (initialPositive r) T) :
    typeLT S=(ω : Ordinal.{0})^(unitWeight 3) :=
  le_antisymm ((Ordinal.type_set_le _).trans_eq ambient) (root_lower rules starts)

end
end W19OrderedFrontierCones
