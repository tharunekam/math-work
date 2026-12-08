import W868Draft.RootedAtlas
import W868Draft.OnlineHistories

/-! # The two-closed-neighbourhood atlas and its exact online colouring criterion. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000

namespace W868.TwoClosedLinks
open SimpleGraph W868.RootedAtlas W868.OnlineHistories W868.TracePrecolouring

def Entry (I : Type*) := {p : Chart I // p.G.CliqueFree 4}

variable {I : Type*} [LinearOrder I]

/-- The recorded indices are the root and precisely its adjacent predecessors. -/
def leftDom (G : SimpleGraph I) (x : I) : Set I :=
  {a | a = x ∨ a < x ∧ G.Adj a x}

/-- Edges outside the displayed set are erased rather than passed to the rule. -/
def mask (G : SimpleGraph I) (S : Set I) : SimpleGraph I where
  Adj a b := a ∈ S ∧ b ∈ S ∧ G.Adj a b
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

def shape (G : SimpleGraph I) (x : I) : Chart I :=
  ⟨x,leftDom G x,Or.inl rfl,mask G (leftDom G x)⟩

omit [LinearOrder I] in
private theorem mask_free (G : SimpleGraph I) (free : G.CliqueFree 4) (S : Set I) :
    (mask G S).CliqueFree 4 := by
  by_contra bad
  obtain ⟨f⟩ := (not_cliqueFree_iff_top_isContained 4).mp bad
  apply (not_cliqueFree_iff_top_isContained 4).mpr _ free
  exact ⟨⟨⟨f,fun e => (f.toHom.map_rel e).2.2⟩,f.injective⟩⟩

def entry (G : SimpleGraph I) (free : G.CliqueFree 4) (x : I) : Entry I :=
  ⟨shape G x,mask_free G free (leftDom G x)⟩

def linkHost (I : Type*) [LinearOrder I] : SimpleGraph (Entry I) :=
  atlas (fun p : Entry I => p.val)

theorem host_free : (linkHost I).CliqueFree 4 :=
  atlas_cliqueFree (fun p : Entry I => p.val) 3 (fun p => p.property)

theorem entry_adj (G : SimpleGraph I) (free : G.CliqueFree 4) {x y : I}
    (xy : G.Adj x y) : (linkHost I).Adj (entry G free x) (entry G free y) := by
  have agr : Agree (shape G x) (shape G y) := by
    intro a b ax bx ay byy
    exact ⟨fun e => ⟨ay,byy,e.2.2⟩,fun e => ⟨ax,bx,e.2.2⟩⟩
  have forward {a b : I} (lt : a < b) (e : G.Adj a b) :
      Forward (shape G a) (shape G b) :=
    ⟨lt,Or.inr ⟨lt,e⟩,Or.inr ⟨lt,e⟩,Or.inl rfl,e⟩
  refine ⟨agr,?_⟩
  rcases lt_or_gt_of_ne xy.ne with h|h
  · exact Or.inl (forward h xy)
  · exact Or.inr (forward h xy.symm)

def WinsLinks (r : Entry I → Entry I → ℕ) : Prop :=
  ∀ (G : SimpleGraph I) (free : G.CliqueFree 4),
    Good G (fun x y => r (entry G free x) (entry G free y))

theorem links_of_covered (h : Covered (linkHost I)) :
    ∃ r : Entry I → Entry I → ℕ, WinsLinks r := by
  obtain ⟨r,safe⟩ := h
  refine ⟨r,fun G free => ⟨fun _ _ => safe.sym _ _,?_⟩⟩
  intro x y z n xy xz yz a b c
  exact safe.noTri _ _ _ n (entry_adj G free xy) (entry_adj G free xz)
    (entry_adj G free yz) a b c

private theorem left_le {G : SimpleGraph I} {x a : I} (h : a ∈ leftDom G x) : a ≤ x :=
  h.elim (fun e => e.le) (fun e => e.1.le)

theorem shape_prefix (G : SimpleGraph I) {x y : I} (h : x ≤ y) :
    shape (initialGraph G y) x = shape G x := by
  have doms : leftDom (initialGraph G y) x = leftDom G x := by
    ext a
    constructor
    · rintro (eq|⟨lt,e⟩)
      · exact Or.inl eq
      · exact Or.inr ⟨lt,e.1⟩
    · rintro (eq|⟨lt,e⟩)
      · exact Or.inl eq
      · exact Or.inr ⟨lt,e,lt.le.trans h,h⟩
  have masks : mask (initialGraph G y) (leftDom G x) = mask G (leftDom G x) := by
    ext a b
    exact ⟨fun e => ⟨e.1,e.2.1,e.2.2.1⟩, fun e => ⟨e.1,e.2.1,e.2.2,
      (left_le e.1).trans h,(left_le e.2.1).trans h⟩⟩
  simp only [shape,doms,masks]

private theorem entry_prefix (G : SimpleGraph I) (free : G.CliqueFree 4)
    {x y : I} (h : x ≤ y) :
    entry (point G free y).graph (point G free y).free x = entry G free x :=
  Subtype.ext (shape_prefix G h)

/-- Evaluation on a prefix uses precisely two masked charts. -/
def toOnline (r : Entry I → Entry I → ℕ) (v : Stage I) (x : I) : ℕ :=
  r (entry v.graph v.free x) (entry v.graph v.free v.last)

theorem wins_online {r : Entry I → Entry I → ℕ} (win : WinsLinks r) :
    Wins (toOnline r) := by
  intro G free
  let c (x y : I) := paint (toOnline r) (point G free x) (point G free y)
  have cyclic (x y : I) : c x y = c y x := by
    change (if x < y then _ else if y < x then _ else _) = (if y < x then _ else if x < y then _ else _)
    rcases lt_trichotomy x y with h|h|h
    · simp [h,h.not_gt]
    · subst y
      rfl
    · simp [h,h.not_gt]
  have eqc (x y : I) (xy : G.Adj x y) :
      c x y = r (entry G free x) (entry G free y) := by
    have ordered (a b : I) (h : a < b) :
        c a b = r (entry G free a) (entry G free b) := by
      change (if a < b then _ else _) = _
      rw [if_pos h]
      change r (entry (point G free b).graph (point G free b).free a)
        (entry (point G free b).graph (point G free b).free b) = _
      rw [entry_prefix G free h.le,entry_prefix G free (le_rfl : b ≤ b)]
    rcases lt_or_gt_of_ne xy.ne with h|h
    · exact ordered x y h
    · exact ((cyclic x y).trans (ordered y x h)).trans ((win G free).sym y x)
  refine ⟨cyclic,?_⟩
  intro x y z n xy xz yz a b d
  exact (win G free).noTri x y z n xy xz yz ((eqc _ _ xy).symm.trans a)
    ((eqc _ _ xz).symm.trans b) ((eqc _ _ yz).symm.trans d)

/-- The registered existence assertion is equivalent to failure of a rule
whose only inputs on each edge are the two induced closed backward links. -/
theorem original_iff_some_order_has_no_link_rule.{u} :
    (∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V),
      G.CliqueFree 4 ∧ ¬ Erdos595.IsCountableUnionOfTriangleFree G) ↔
    ∃ (A : Type u) (_ : Infinite A) (order : LinearOrder A),
      letI : LinearOrder A := order
      WellFoundedLT A ∧ ¬ ∃ r : Entry A → Entry A → ℕ, WinsLinks r := by
  constructor
  · intro original
    obtain ⟨A,inf,order,wf,noRule⟩ := original_iff_some_order_has_no_rule.mp original
    let : LinearOrder A := order
    refine ⟨A,inf,order,wf,?_⟩
    rintro ⟨r,win⟩
    exact noRule ⟨toOnline r,wins_online win⟩
  · rintro ⟨A,inf,order,_,noLinks⟩
    let : LinearOrder A := order
    let : Infinite A := inf
    have botFree : (⊥ : SimpleGraph A).CliqueFree 4 := by simp
    have infEntry : Infinite (Entry A) := Infinite.of_injective
      (entry (⊥ : SimpleGraph A) botFree)
      (fun _ _ eq => congrArg (fun p : Entry A => p.val.root) eq)
    refine ⟨Entry A,infEntry,linkHost A,host_free,?_⟩
    rintro ⟨L,safe,rflG⟩
    apply noLinks
    apply links_of_covered
    apply covered_of_layers _ L safe
    intro x y xy
    rw [rflG] at xy
    exact iSup_adj.mp xy

end W868.TwoClosedLinks

#print axioms W868.TwoClosedLinks.host_free
#print axioms W868.TwoClosedLinks.links_of_covered
#print axioms W868.TwoClosedLinks.shape_prefix
#print axioms W868.TwoClosedLinks.wins_online
#print axioms W868.TwoClosedLinks.original_iff_some_order_has_no_link_rule
