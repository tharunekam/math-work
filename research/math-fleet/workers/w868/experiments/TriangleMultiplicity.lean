import W868Draft.TriangleBlocks
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace W868.TriangleBlocks

open SimpleGraph

private abbrev Words := ℕ → Bool

/-- A walk in a locally indexed graph can be recovered from its starting
point and the finite list of indices used for successive steps. -/
private theorem component_words {A B : Type*} (Q : SimpleGraph A)
    (step : A → B → A) (hit : ∀ x y, Q.Adj x y → ∃ i, step x i = y)
    (C : Q.ConnectedComponent) : Nonempty (C.supp ↪ List B) := by
  classical
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h seed =>
    have encode {x y : A} (w : Q.Walk x y) : ∃ l : List B, l.foldl step x = y := by
      induction w with
      | nil => exact ⟨[],rfl⟩
      | cons edge _ ih =>
        obtain ⟨i,hi⟩ := hit _ _ edge
        obtain ⟨l,hl⟩ := ih
        exact ⟨i :: l, by simpa only [List.foldl_cons, hi] using hl⟩
    have reach (v : (Q.connectedComponentMk seed).supp) :
        ∃ l : List B, l.foldl step seed = v.val := by
      have eq : Q.connectedComponentMk seed = Q.connectedComponentMk v.val := v.property.symm
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact eq
      exact encode w
    choose word back using reach
    exact ⟨⟨word, fun {a b} e => Subtype.ext
      ((back a).symm.trans ((congrArg (fun l : List B => l.foldl step seed) e).trans (back b)))⟩⟩

private def moves {V : Type*} (G : SimpleGraph V) : SimpleGraph (V × V) where
  Adj p q := (p.1 ≠ p.2 ∧ q = p.swap) ∨
    (q.1 = p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.1 q.2 ∧ G.Adj p.2 q.2)
  symm := ⟨by
    rintro ⟨a,b⟩ ⟨c,d⟩ (⟨ne,eq⟩ | ⟨eq,ab,ad,bd⟩)
    · cases eq
      exact Or.inl ⟨ne.symm,rfl⟩
    · change c = a at eq
      subst c
      exact Or.inr ⟨rfl,ad,ab,bd.symm⟩⟩
  loopless := ⟨by
    rintro ⟨a,b⟩ (⟨ne,eq⟩ | ⟨_,_,_,bad⟩)
    · exact ne (congrArg Prod.fst eq)
    · exact bad.ne rfl⟩

/-- A graph in which every edge occurs in at most continuum many triangles
has a countable triangle-free edge cover. Only adjacent endpoint pairs
require a bound on their set of common neighbours. -/
theorem cover_of_few_triangles {V : Type*} (G : SimpleGraph V)
    (small : ∀ x y, G.Adj x y → Nonempty (G.commonNeighbors x y ↪ Words)) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  let Q := moves G
  let index (x y : V) (h : G.Adj x y) : G.commonNeighbors x y ↪ Words := Classical.choice (small x y h)
  let step (p : V × V) (a : Option Words) : V × V :=
    match a with
    | none => p.swap
    | some t => if h : G.Adj p.1 p.2 then
        (p.1, Function.extend (index p.1 p.2 h) Subtype.val (fun _ => p.2) t)
      else p
  have hit (p q : V × V) (e : Q.Adj p q) : ∃ i, step p i = q := by
    rcases p with ⟨x,y⟩
    rcases q with ⟨u,v⟩
    rcases e with ⟨_,eq⟩ | ⟨eq,xy,xv,yv⟩
    · exact ⟨none,eq.symm⟩
    · change u = x at eq
      subst u
      let z : G.commonNeighbors x y := ⟨v,xv,yv⟩
      let code := index x y xy
      refine ⟨some (code z), ?_⟩
      change (if h : G.Adj x y then
        (x, Function.extend (index x y h) Subtype.val (fun _ => y) (code z))
        else (x,y)) = (x,v)
      simpa [xy] using congrArg (Prod.mk x)
        (code.injective.extend_apply (f := code) Subtype.val (fun _ => y) z)
  let M (x y : V) := Q.connectedComponentMk (x,y)
  have flip (x y : V) : M x y = M y x := by
    by_cases same : x = y
    · subst y
      rfl
    · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        (G := Q) (Or.inl ⟨same,rfl⟩)
  let block : Sym2 V → Q.ConnectedComponent := Sym2.lift ⟨M,flip⟩
  have turn {x y z : V} (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
      M x y = M x z := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        (G := Q) (Or.inr ⟨rfl,xy,xz,yz⟩)
  let WordList := List (Option Words)
  have sameCard : Cardinal.mk WordList = Cardinal.mk Words := by
    rw [Cardinal.mk_list_eq_mk, Cardinal.mk_option]
    exact Cardinal.add_one_eq (Cardinal.aleph0_le_mk _)
  let pack : WordList ≃ Words := Classical.choice (Cardinal.eq.mp sameCard)
  let present (C : Q.ConnectedComponent) (x : V) := ∃ y, M x y = C
  let rep (C : Q.ConnectedComponent) (x : V) (h : present C x) : C.supp :=
    ⟨(x,h.choose), h.choose_spec⟩
  let words (C : Q.ConnectedComponent) := Classical.choice (component_words Q step hit C)
  let code (C : Q.ConnectedComponent) (x : V) : Words :=
    if hx : present C x then pack (words C (rep C x hx)) else fun _ => false
  apply cover_of_block_codes G block code
  · intro x y xy
    change code (M x y) x ≠ code (M x y) y
    have hx : present (M x y) x := ⟨y,rfl⟩
    have hy : present (M x y) y := ⟨x,flip y x⟩
    have vx : code (M x y) x = pack (words _ (rep _ x hx)) := by simp [code,hx]
    have vy : code (M x y) y = pack (words _ (rep _ y hy)) := by simp [code,hy]
    intro eq
    have reps := (words _).injective (pack.injective (vx.symm.trans (eq.trans vy)))
    exact xy.ne (congrArg (fun p : (M x y).supp => p.val.1) reps)
  · intro x y z xy xz yz
    exact ⟨turn xy xz yz, (flip x y).trans (turn xy.symm yz xz)⟩

end W868.TriangleBlocks

#print axioms W868.TriangleBlocks.cover_of_few_triangles
