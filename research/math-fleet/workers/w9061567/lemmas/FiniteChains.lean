import Mathlib

namespace OrderedFiniteChains

variable {α β : Type*} [LinearOrder α]

def Packet (g : α → α → α → β) : Prop :=
  ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

/-- This is the consecutive-triple predicate in the canonical H3 statement. -/
def Chain (g : α → α → α → β) (s : Finset α) (t : β) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a < b → b < c →
    (∀ x ∈ s, a < x → x < c → x = b) → g a b c = t

def Mono (g : α → α → α → β) (s : Finset α) (t : β) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a < b → b < c → g a b c = t

private def interior (s : Finset α) (a c : α) : Finset α :=
  s.filter fun x => a < x ∧ x < c

private theorem shrink (s : Finset α) {a b c : α} (hb : b ∈ s) (ab : a < b) (bc : b < c) :
    (interior s a b).card < (interior s a c).card ∧
    (interior s b c).card < (interior s a c).card := by
  have inside : b ∈ interior s a c := Finset.mem_filter.mpr ⟨hb,ab,bc⟩
  constructor
  · apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset ?_).mpr
    · exact ⟨b,inside,fun h => (lt_irrefl b) (Finset.mem_filter.mp h).2.2⟩
    · intro x hx
      obtain ⟨hs,ax,xb⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hs,ax,xb.trans bc⟩
  · apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset ?_).mpr
    · exact ⟨b,inside,fun h => (lt_irrefl b) (Finset.mem_filter.mp h).2.1⟩
    · intro x hx
      obtain ⟨hs,bx,xc⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hs,ab.trans bx,xc⟩

private theorem middle {g : α → α → α → β} (hp : Packet g) {t : β} {a b c d : α}
    (ab : a < b) (bc : b < c) (cd : c < d)
    (h₁ : g a b c = t) (h₂ : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  rcases hp a b c d ab bc cd with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩
  · exact ⟨p.symm.trans h₁,q.symm.trans (p.symm.trans h₁)⟩
  · exact ⟨p.symm.trans h₁,q.trans h₂⟩
  · exact ⟨p.trans (q.trans h₂),q.trans h₂⟩

theorem chain_iff_mono {g : α → α → α → β} (hp : Packet g) (s : Finset α) (t : β) :
    Chain g s t ↔ Mono g s t := by
  constructor
  · intro h
    have aux : ∀ n a b c, (interior s a c).card = n →
        a ∈ s → b ∈ s → c ∈ s → a < b → b < c → g a b c = t := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro a b c hn ha hb hc ab bc
        by_cases alone : ∀ x ∈ s, a < x → x < c → x = b
        · exact h a ha b hb c hc ab bc alone
        · push Not at alone
          obtain ⟨x,hx,ax,xc,ne⟩ := alone
          have recur (l m r : α) (hl : l ∈ s) (hm : m ∈ s) (hr : r ∈ s)
              (lm : l < m) (mr : m < r)
              (smaller : (interior s l r).card < (interior s a c).card) : g l m r = t :=
            ih _ (smaller.trans_eq hn) l m r rfl hl hm hr lm mr
          rcases lt_or_gt_of_ne ne with xb | bx
          · exact (middle hp ax xb bc
              (recur a x b ha hx hb ax xb (shrink s hb ab bc).1)
              (recur x b c hx hb hc xb bc (shrink s hx ax xc).2)).2
          · exact (middle hp ab bx xc
              (recur a b x ha hb hx ab bx (shrink s hx ax xc).1)
              (recur b x c hb hx hc bx xc (shrink s hb ab bc).2)).1
    exact fun a ha b hb c hc ab bc => aux _ a b c rfl ha hb hc ab bc
  · intro h a ha b hb c hc ab bc _
    exact h a ha b hb c hc ab bc

/-- Opposite chains cannot share an interior point between two common endpoints. -/
theorem disjoint_between {g : α → α → α → β} (hp : Packet g) {A B : Finset α}
    {u v : β} (different : u ≠ v) (hu : Chain g A u) (hv : Chain g B v)
    {lo hi x : α} (al : lo ∈ A) (bl : lo ∈ B) (ah : hi ∈ A) (bh : hi ∈ B)
    (lx : lo < x) (xh : x < hi) : ¬ (x ∈ A ∧ x ∈ B) := by
  rintro ⟨xa,xb⟩
  have left := (chain_iff_mono hp A u).mp hu lo al x xa hi ah lx xh
  have right := (chain_iff_mono hp B v).mp hv lo bl x xb hi bh lx xh
  exact different (left.symm.trans right)

/-- With the endpoint bounds in H3, two distinct-colored chains intersect
exactly at the common endpoints. -/
theorem intersection_eq_endpoints {g : α → α → α → β} (hp : Packet g) {A B : Finset α}
    {u v : β} (uv : u ≠ v) (hu : Chain g A u) (hv : Chain g B v)
    {lo hi : α} (al : lo ∈ A) (bl : lo ∈ B) (ah : hi ∈ A) (bh : hi ∈ B)
    (bounds : ∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) : A ∩ B = {lo,hi} := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨xa,xb⟩
    by_cases xl : x = lo
    · exact Or.inl xl
    by_cases xh : x = hi
    · exact Or.inr xh
    obtain ⟨lower,upper⟩ := bounds x (Finset.mem_union_left B xa)
    exact False.elim (disjoint_between hp uv hu hv al bl ah bh
      (lt_of_le_of_ne lower (Ne.symm xl)) (lt_of_le_of_ne upper xh) ⟨xa,xb⟩)
  · rintro (rfl | rfl)
    · exact ⟨al,bl⟩
    · exact ⟨ah,bh⟩

/-- Either of the two witness types in H3 gives exactly six distinct vertices. -/
theorem joined_has_six_points {g : α → α → α → β} (hp : Packet g) {A B : Finset α}
    {u v : β} (uv : u ≠ v) (hu : Chain g A u) (hv : Chain g B v)
    {lo hi : α} (lh : lo < hi) (al : lo ∈ A) (bl : lo ∈ B) (ah : hi ∈ A) (bh : hi ∈ B)
    (bounds : ∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi)
    (sizes : (A.card = 4 ∧ B.card = 4) ∨ (A.card = 5 ∧ B.card = 3)) :
    (A ∪ B).card = 6 := by
  have card := Finset.card_union_add_card_inter A B
  rw [intersection_eq_endpoints hp uv hu hv al bl ah bh bounds] at card
  have endpoints : ({lo,hi} : Finset α).card = 2 := by
    simp [Finset.card_insert_of_notMem, lh.ne]
  rw [endpoints] at card
  rcases sizes with ⟨_,_⟩ | ⟨_,_⟩ <;> omega

#print axioms chain_iff_mono
#print axioms disjoint_between
#print axioms intersection_eq_endpoints
#print axioms joined_has_six_points

end OrderedFiniteChains
