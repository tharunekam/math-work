import Mathlib

/-! A parity-switched perfect matching over four independently chosen layers.
The old graphs may be any square-free graphs with a common proper two-coloring. -/

open SimpleGraph Finset
open scoped Classical

namespace MathFleet.W58.PairPadding

abbrev Rail := Bool × Bool

def partner (phase : Bool) (y : Rail) : Rail :=
  if phase then (y.1, !y.2) else (!y.1, y.2)

@[simp] theorem partner_invol (phase : Bool) (y : Rail) :
    partner phase (partner phase y) = y := by
  obtain ⟨a,b⟩ := y
  cases phase <;> simp [partner]

theorem partner_ne (phase : Bool) (y : Rail) : partner phase y ≠ y := by
  obtain ⟨a,b⟩ := y
  cases phase <;> cases a <;> cases b <;> decide

theorem phase_of_partner {p q : Bool} (y : Rail) (h : partner p y = partner q y) : p = q := by
  obtain ⟨a,b⟩ := y
  cases p <;> cases q <;> cases a <;> cases b <;> simp_all [partner]

variable {α : Type*}

def Horizontal (H : Rail → SimpleGraph α) (u v : α × Rail) : Prop :=
  u.2 = v.2 ∧ (H u.2).Adj u.1 v.1

def Vertical (color : α → Bool) (u v : α × Rail) : Prop :=
  u.1 = v.1 ∧ v.2 = partner (color u.1) u.2

private theorem vertical_back {color : α → Bool} {u v w : α × Rail}
    (h : Vertical color u v) (g : Vertical color v w) : u = w := by
  apply Prod.ext (h.1.trans g.1)
  rw [g.2, ← h.1, h.2, partner_invol]

def graph (H : Rail → SimpleGraph α) (color : α → Bool) : SimpleGraph (α × Rail) where
  Adj u v := Horizontal H u v ∨ Vertical color u v
  symm := ⟨by
    rintro u v (h | h)
    · exact Or.inl ⟨h.1.symm, h.1 ▸ h.2.symm⟩
    · exact Or.inr ⟨h.1.symm, by rw [← h.1, h.2, partner_invol]⟩⟩
  loopless := ⟨by
    rintro u (h | h)
    · exact (H u.2).irrefl h.2
    · exact partner_ne _ _ h.2.symm⟩

/-- Four edges with both diagonals nondegenerate are forbidden. -/
def SquareFree {β : Type*} (G : SimpleGraph β) : Prop :=
  ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False

private theorem no_cycle_from_vertical {H : Rail → SimpleGraph α} {color : α → Bool}
    (hc : ∀ y x z, (H y).Adj x z → color x ≠ color z)
    {a b c d : α × Rail} (hac : a ≠ c) (hbd : b ≠ d)
    (ab : Vertical color a b) (bc : (graph H color).Adj b c)
    (cd : (graph H color).Adj c d) (da : (graph H color).Adj d a) : False := by
  have hbc : Horizontal H b c := by
    rcases bc with h | h
    · exact h
    · exact (hac (vertical_back ab h)).elim
  have hda : Horizontal H d a := by
    rcases da with h | h
    · exact h
    · exact (hbd (vertical_back h ab).symm).elim
  rcases cd with hcd | hcd
  · have he : b.2 = a.2 := (hbc.1.trans hcd.1).trans hda.1
    exact partner_ne _ _ (ab.2.symm.trans he)
  · have h₁ : partner (color b.1) b.2 = a.2 := by
      rw [← ab.1, ab.2, partner_invol]
    have h₂ : partner (color c.1) b.2 = a.2 := by
      rw [hbc.1, ← hcd.2, hda.1]
    exact hc b.2 b.1 c.1 hbc.2 (phase_of_partner _ (h₁.trans h₂.symm))

theorem graph_square_free (H : Rail → SimpleGraph α) (color : α → Bool)
    (hH : ∀ y, SquareFree (H y)) (hc : ∀ y x z, (H y).Adj x z → color x ≠ color z) :
    SquareFree (graph H color) := by
  intro a b c d hac hbd ab bc cd da
  by_cases ha : Vertical color a b
  · exact no_cycle_from_vertical hc hac hbd ha bc cd da
  by_cases hb : Vertical color b c
  · exact no_cycle_from_vertical hc hbd hac.symm hb cd da ab
  by_cases he : Vertical color c d
  · exact no_cycle_from_vertical hc hac.symm hbd.symm he da ab bc
  by_cases hd : Vertical color d a
  · exact no_cycle_from_vertical hc hbd.symm hac hd ab bc cd
  have hab : Horizontal H a b := Or.resolve_right ab ha
  have hbc : Horizontal H b c := Or.resolve_right bc hb
  have hcd : Horizontal H c d := Or.resolve_right cd he
  have hda : Horizontal H d a := Or.resolve_right da hd
  have h₁ : a.1 ≠ c.1 := fun h => hac (Prod.ext h (hab.1.trans hbc.1))
  have h₂ : b.1 ≠ d.1 := fun h => hbd (Prod.ext h (hbc.1.trans hcd.1))
  apply hH a.2 a.1 b.1 c.1 d.1 h₁ h₂ hab.2
  · rw [hab.1]
    exact hbc.2
  · rw [hab.1, hbc.1]
    exact hcd.2
  · rw [← hda.1]
    exact hda.2

theorem graph_degree [Fintype α] (H : Rail → SimpleGraph α) (color : α → Bool)
    (x : α) (y : Rail) : (graph H color).degree (x,y) = (H y).degree x + 1 := by
  classical
  let emb : α ↪ α × Rail := ⟨fun z => (z,y), fun _ _ e => congrArg Prod.fst e⟩
  let old := ((H y).neighborFinset x).map emb
  have fresh : (x, partner (color x) y) ∉ old := by
    intro h
    obtain ⟨z, _, he⟩ := Finset.mem_map.mp h
    exact partner_ne _ _ (congrArg Prod.snd he).symm
  have hn : (graph H color).neighborFinset (x,y) = insert (x, partner (color x) y) old := by
    ext w
    obtain ⟨z,v⟩ := w
    rw [mem_neighborFinset, mem_insert]
    constructor
    · rintro (⟨h,e⟩ | ⟨h,e⟩)
      · exact Or.inr (Finset.mem_map.mpr ⟨z, ((H y).mem_neighborFinset x z).mpr e, Prod.ext rfl h⟩)
      · exact Or.inl (Prod.ext h.symm e)
    · rintro (h | h)
      · exact Or.inr ⟨(congrArg Prod.fst h).symm, congrArg Prod.snd h⟩
      · obtain ⟨t, ht, he⟩ := Finset.mem_map.mp h
        have hvertex := congrArg Prod.fst he
        have hlayer := congrArg Prod.snd he
        change t = z at hvertex
        change y = v at hlayer
        have hadj : (H y).Adj x t := ((H y).mem_neighborFinset x t).mp ht
        exact Or.inl ⟨hlayer, hvertex ▸ hadj⟩
  rw [← card_neighborFinset_eq_degree, hn, Finset.card_insert_of_notMem fresh]
  simp [old, card_neighborFinset_eq_degree]

end MathFleet.W58.PairPadding

#print axioms MathFleet.W58.PairPadding.graph_square_free
#print axioms MathFleet.W58.PairPadding.graph_degree
