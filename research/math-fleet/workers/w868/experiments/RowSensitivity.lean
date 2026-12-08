import W868Draft.OnlineHistories

/-! # Sensitivity of online edge-colour histories to changes in an earlier row. -/

set_option autoImplicit false
set_option warningAsError true

namespace W868.OnlineHistories
open SimpleGraph W868.TracePrecolouring

variable {I : Type*} [LinearOrder I]

/-- Only the two centres receive nonempty rows, each joined to all earlier vertices. -/
def twoCentres (u v : I) : SimpleGraph I where
  Adj x y := (x < y ∧ (y = u ∨ y = v)) ∨ (y < x ∧ (x = u ∨ x = v))
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun e => e.1.false) (fun e => e.1.false)⟩

theorem twoCentres_free (u v : I) : (twoCentres u v).CliqueFree 4 := by
  let d (x : I) : Fin 3 := if x = u then 0 else if x = v then 1 else 2
  have different {x y : I} (e : (twoCentres u v).Adj x y) : d x ≠ d y := by
    change (x < y ∧ (y = u ∨ y = v)) ∨ (y < x ∧ (x = u ∨ x = v)) at e
    dsimp only [d]
    split_ifs <;> grind
  by_contra no
  obtain ⟨f⟩ := (SimpleGraph.not_cliqueFree_iff_top_isContained 4).mp no
  have inj : Function.Injective (d ∘ f) := by
    intro i j eq
    by_contra ne
    exact different (f.toHom.map_rel ne) eq
  have small := Fintype.card_le_of_injective _ inj
  simp at small

def oneRow (v : I) := point (twoCentres v v) (twoCentres_free v v) v
def extraRow (u v : I) := point (twoCentres u v) (twoCentres_free u v) v

private theorem early_history {u v : I} (uv : u < v) :
    point (twoCentres u v) (twoCentres_free u v) u = oneRow u := by
  apply Stage.ext
  · rfl
  ext x y
  change (((x < y ∧ (y = u ∨ y = v)) ∨ (y < x ∧ (x = u ∨ x = v))) ∧ x ≤ u ∧ y ≤ u) ↔
    (((x < y ∧ (y = u ∨ y = u)) ∨ (y < x ∧ (x = u ∨ x = u))) ∧ x ≤ u ∧ y ≤ u)
  grind

def winsTwo (r : Stage I → I → ℕ) : Prop :=
  ∀ u v, Good (twoCentres u v) (fun x y =>
    paint r (point _ (twoCentres_free u v) x) (point _ (twoCentres_free u v) y))

private theorem read_later (r : Stage I → I → ℕ) {u v : Stage I} (h : u.last < v.last) :
    paint r u v = r v u.last := by simp [paint,h]

/-- A monochromatic baseline triangle forces a change at one of two named entries
when precisely the middle vertex's earlier row is switched on. -/
theorem sensitive_pair (r : Stage I → I → ℕ) (win : winsTwo r)
    {a b c : I} (ab : a < b) (bc : b < c) {k : ℕ}
    (p : r (oneRow b) a = k) (q : r (oneRow c) a = k) (s : r (oneRow c) b = k) :
    r (extraRow b c) a ≠ r (oneRow c) a ∨ r (extraRow b c) b ≠ r (oneRow c) b := by
  by_contra! both
  apply (win b c).noTri a b c k (Or.inl ⟨ab,Or.inl rfl⟩)
    (Or.inl ⟨ab.trans bc,Or.inr rfl⟩) (Or.inl ⟨bc,Or.inr rfl⟩)
  · rw [read_later r (show a < b from ab),early_history bc]
    exact p
  · rw [read_later r (show a < c from ab.trans bc)]
    exact both.1.trans q
  · rw [read_later r (show b < c from bc)]
    exact both.2.trans s

/-- Activating the earlier endpoint's row changes some output entry at or before it. -/
def affected (r : Stage I → I → ℕ) (u v : I) : Prop :=
  ∃ i ≤ u, r (extraRow u v) i ≠ r (oneRow v) i

def dependency (r : Stage I → I → ℕ) : SimpleGraph I where
  Adj u v := (u < v ∧ affected r u v) ∨ (v < u ∧ affected r v u)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun e => e.1.false) (fun e => e.1.false)⟩

/-- The complement of the row-sensitivity graph always has a safe countable cover.
Only the two-centre plays are needed. -/
theorem insensitive_covered (r : Stage I → I → ℕ) (win : winsTwo r) :
    Covered (dependency r)ᶜ := by
  let col (x y : I) := paint r (oneRow x) (oneRow y)
  have sym (x y : I) : col x y = col y x := by
    change (if x < y then _ else if y < x then _ else _) = (if y < x then _ else if x < y then _ else _)
    rcases lt_trichotomy x y with h|h|h
    · simp [h,h.not_gt]
    · subst y
      rfl
    · simp [h,h.not_gt]
  refine ⟨col,sym,?_⟩
  intro x y z k xy xz yz p q s
  have inc {a b c : I} (ab : a < b) (bc : b < c) (edge : (dependency r)ᶜ.Adj b c)
      (p : col a b = k) (q : col a c = k) (s : col b c = k) : False := by
    have base {i j : I} (h : i < j) : col i j = r (oneRow j) i :=
      read_later r (show (oneRow i).last < (oneRow j).last from h)
    obtain l|m := sensitive_pair r win ab bc ((base ab).symm.trans p)
      ((base (ab.trans bc)).symm.trans q) ((base bc).symm.trans s)
    · exact edge.2 (Or.inl ⟨bc,a,ab.le,l⟩)
    · exact edge.2 (Or.inl ⟨bc,b,le_rfl,m⟩)
  have p' := (sym y x).trans p
  have q' := (sym z x).trans q
  have s' := (sym z y).trans s
  rcases lt_or_gt_of_ne xy.ne with a|a <;> rcases lt_or_gt_of_ne xz.ne with b|b <;>
    rcases lt_or_gt_of_ne yz.ne with c|c <;> first
    | exact inc a c yz p q s
    | exact inc b c yz.symm q p s'
    | exact inc a b xz p' s q
    | exact inc c b xz.symm s p' q'
    | exact inc b a xy q' s' p
    | exact inc c a xy.symm s' q' p'

end W868.OnlineHistories

#print axioms W868.OnlineHistories.twoCentres_free
#print axioms W868.OnlineHistories.sensitive_pair
#print axioms W868.OnlineHistories.insensitive_covered
