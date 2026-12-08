import Mathlib
import W868Draft.TracePrecolouring
import FormalConjectures.ErdosProblems.«595»

/-! # Online histories and exact coverability
The definitions and strategy equivalence use the original graph-cover target. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace W868.OnlineHistories
open SimpleGraph W868.TracePrecolouring

variable {I : Type*} [LinearOrder I]

/-- The graph revealed up to and including the current index, with later vertices isolated. -/
def initialGraph (G : SimpleGraph I) (i : I) : SimpleGraph I where
  Adj a b := G.Adj a b ∧ a ≤ i ∧ b ≤ i
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem prefix_prefix (G : SimpleGraph I) {i j : I} (h : i ≤ j) :
    initialGraph (initialGraph G j) i = initialGraph G i := by
  ext a b
  exact ⟨fun q => ⟨q.1.1,q.2⟩,fun q => ⟨⟨q.1,q.2.1.trans h,q.2.2.trans h⟩,q.2⟩⟩

omit [LinearOrder I] in
private theorem restrict_free {G H : SimpleGraph I} (sub : H ≤ G) (free : G.CliqueFree 4) :
    H.CliqueFree 4 := by
  by_contra no
  obtain ⟨f⟩ := (SimpleGraph.not_cliqueFree_iff_top_isContained 4).mp no
  apply (SimpleGraph.not_cliqueFree_iff_top_isContained 4).mpr _ free
  exact ⟨⟨⟨f,fun e => sub (f.toHom.map_rel e)⟩,f.injective⟩⟩

/-- One possible fully revealed initial graph, including the index just presented. -/
@[ext] structure Stage (I : Type*) [LinearOrder I] where
  last : I
  graph : SimpleGraph I
  free : graph.CliqueFree 4
  fixed : initialGraph graph last = graph

def point (G : SimpleGraph I) (h : G.CliqueFree 4) (i : I) : Stage I :=
  ⟨i, initialGraph G i, restrict_free (fun _ _ e => e.1) h, prefix_prefix G le_rfl⟩

private theorem point_self (u : Stage I) : point u.graph u.free u.last = u :=
  Stage.ext rfl u.fixed

private theorem point_prefix (G : SimpleGraph I) (h : G.CliqueFree 4) {i j : I}
    (hij : i ≤ j) : point (point G h j).graph (point G h j).free i = point G h i :=
  Stage.ext rfl (prefix_prefix G hij)

private def before (u v : Stage I) : Prop :=
  u.last < v.last ∧ point v.graph v.free u.last = u ∧ v.graph.Adj u.last v.last

/-- Only comparable histories are joined, according to their shared revealed graph. -/
def host (I : Type*) [LinearOrder I] : SimpleGraph (Stage I) where
  Adj u v := before u v ∨ before v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun q => q.1.false) (fun q => q.1.false)⟩

private theorem upper_history {u v : Stage I} (e : (host I).Adj u v) (h : u.last ≤ v.last) :
    point v.graph v.free u.last = u :=
  (e.resolve_right (fun q => q.1.not_ge h)).2.1

/-- A complete play embeds as an induced subgraph of the single history graph. -/
theorem point_adj (G : SimpleGraph I) (h : G.CliqueFree 4) (i j : I) :
    (host I).Adj (point G h i) (point G h j) ↔ G.Adj i j := by
  constructor
  · intro q
    exact q.elim (fun b => b.2.2.1) (fun b => b.2.2.1.symm)
  · intro e
    rcases lt_or_gt_of_ne e.ne with l|r
    · exact Or.inl ⟨l,point_prefix G h l.le,⟨e,l.le,le_rfl⟩⟩
    · exact Or.inr ⟨r,point_prefix G h r.le,⟨e.symm,r.le,le_rfl⟩⟩

private theorem clique_history {n : ℕ} (f : Fin (n+1) → Stage I)
    (hf : ∀ i j, i ≠ j → (host I).Adj (f i) (f j)) :
    ∃ m, ∀ i, point (f m).graph (f m).free (f i).last = f i := by
  classical
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n+1)))
    (Stage.last ∘ f) Finset.univ_nonempty
  refine ⟨m,fun i => ?_⟩
  by_cases eq : i = m
  · subst i
    exact point_self _
  · exact upper_history (hf i m eq) (hm _ (Finset.mem_univ _))

theorem host_free : (host I).CliqueFree 4 := by
  by_contra no
  obtain ⟨f⟩ := (SimpleGraph.not_cliqueFree_iff_top_isContained 4).mp no
  have edge (i j : Fin 4) (ne : i ≠ j) := f.toHom.map_rel ne
  obtain ⟨m,hm⟩ := clique_history (n := 3) f edge
  have adj (i j : Fin 4) (ne : i ≠ j) : (f m).graph.Adj (f i).last (f j).last := by
    apply (point_adj _ (f m).free _ _).1
    rw [hm,hm]
    exact edge i j ne
  apply (SimpleGraph.not_cliqueFree_iff_top_isContained 4).mpr _ (f m).free
  exact ⟨⟨⟨fun i => (f i).last,fun ne => adj _ _ ne⟩,
    fun _ _ eq => not_not.mp (fun ne => (adj _ _ ne).ne eq)⟩⟩

/-- A rule sees only the later endpoint's revealed history and the earlier endpoint index. -/
def paint (rule : Stage I → I → ℕ) (u v : Stage I) : ℕ :=
  if u.last < v.last then rule v u.last else if v.last < u.last then rule u v.last else 0

private theorem paint_sym (rule : Stage I → I → ℕ) (u v : Stage I) :
    paint rule u v = paint rule v u := by
  rcases lt_trichotomy u.last v.last with h|h|h
  · simp [paint,h,h.not_gt]
  · simp [paint,h]
  · simp [paint,h,h.not_gt]

def Wins (rule : Stage I → I → ℕ) : Prop :=
  ∀ (G : SimpleGraph I) (h : G.CliqueFree 4),
    Good G (fun i j => paint rule (point G h i) (point G h j))

/-- Covering one fixed K4-free host is exactly the existence of a uniform online rule. -/
theorem covered_iff_winning_rule : Covered (host I) ↔ ∃ rule : Stage I → I → ℕ, Wins rule := by
  constructor
  · rintro ⟨c,safe⟩
    let rule (u : Stage I) (i : I) := c (point u.graph u.free i) u
    refine ⟨rule, fun G h => ⟨fun _ _ => paint_sym _ _ _, ?_⟩⟩
    have agree (i j : I) (e : G.Adj i j) :
        paint rule (point G h i) (point G h j) = c (point G h i) (point G h j) := by
      rcases lt_or_gt_of_ne e.ne with l|r
      · change (if i < j then _ else if j < i then _ else _) = _
        rw [if_pos l]
        exact congrArg (fun u => c u (point G h j)) (point_prefix G h l.le)
      · change (if i < j then _ else if j < i then _ else _) = _
        rw [if_neg r.not_gt,if_pos r]
        exact (congrArg (fun u => c u (point G h i)) (point_prefix G h r.le)).trans (safe.sym _ _)
    intro i j k a ij ik jk p q r
    exact safe.noTri _ _ _ a ((point_adj G h _ _).2 ij) ((point_adj G h _ _).2 ik)
      ((point_adj G h _ _).2 jk) ((agree _ _ ij).symm.trans p)
      ((agree _ _ ik).symm.trans q) ((agree _ _ jk).symm.trans r)
  · rintro ⟨rule,win⟩
    refine ⟨paint rule,paint_sym rule,?_⟩
    intro u v w k uv uw vw a b c
    let f : Fin 3 → Stage I := ![u,v,w]
    have edge (i j : Fin 3) (h : i ≠ j) : (host I).Adj (f i) (f j) := by
      fin_cases i <;> fin_cases j <;> first
        | exact (h rfl).elim | exact uv | exact uw | exact vw
        | exact uv.symm | exact uw.symm | exact vw.symm
    obtain ⟨m,hm⟩ := clique_history (n := 2) f edge
    let G := (f m).graph
    have hu : point G (f m).free u.last = u := hm 0
    have hv : point G (f m).free v.last = v := hm 1
    have hw : point G (f m).free w.last = w := hm 2
    apply (win G (f m).free).noTri u.last v.last w.last k
    · apply (point_adj G _ _ _).1
      rwa [hu,hv]
    · apply (point_adj G _ _ _).1
      rwa [hu,hw]
    · apply (point_adj G _ _ _).1
      rwa [hv,hw]
    · simpa only [hu,hv] using a
    · simpa only [hu,hw] using b
    · simpa only [hv,hw] using c

theorem covers_iff {V : Type*} (G : SimpleGraph V) :
    Covered G ↔ Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  constructor
  · rintro ⟨c,good⟩
    let L (i : ℕ) : SimpleGraph V := {
      Adj := fun x y => G.Adj x y ∧ c x y = i
      symm := ⟨fun x y h => ⟨h.1.symm,(good.sym y x).trans h.2⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
    refine ⟨L,?_,?_⟩
    · intro i t clique
      obtain ⟨x,y,z,xy,xz,yz,_⟩ := SimpleGraph.is3Clique_iff.mp clique
      exact good.noTri x y z i xy.1 xz.1 yz.1 xy.2 xz.2 yz.2
    · ext x y
      rw [SimpleGraph.iSup_adj]
      exact ⟨fun e => ⟨c x y,e,rfl⟩,fun ⟨_,e⟩ => e.1⟩
  · rintro ⟨L,free,rfl⟩
    exact covered_of_layers _ L free (fun _ _ e => SimpleGraph.iSup_adj.mp e)

/-- For the exact original assertion, the history graph can be chosen canonically
once its infinite well-ordered index is specified. A rule depends only on the
revealed initial graph, even when the index has uncountable cofinality. -/
theorem original_iff_some_order_has_no_rule.{u} :
    (∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V),
      G.CliqueFree 4 ∧ ¬ Erdos595.IsCountableUnionOfTriangleFree G) ↔
    ∃ (A : Type u) (_ : Infinite A) (order : LinearOrder A),
      letI : LinearOrder A := order
      WellFoundedLT A ∧ ¬ ∃ rule : Stage A → A → ℕ, Wins rule := by
  constructor
  · rintro ⟨V,inf,G,free,bad⟩
    let O := (Cardinal.mk V).ord.ToType
    obtain ⟨e : V ≃ O⟩ := Cardinal.eq.mp (Cardinal.mk_ord_toType (Cardinal.mk V)).symm
    let : LinearOrder V := LinearOrder.lift' e e.injective
    have pull := InvImage.wf e (wellFounded_lt : WellFounded ((· < ·) : O → O → Prop))
    have wf : WellFoundedLT V := ⟨by solve_by_elim [pull.apply]⟩
    refine ⟨V,inf,inferInstance,wf,?_⟩
    rintro ⟨rule,win⟩
    exact bad ((covers_iff G).1 ⟨_,win G free⟩)
  · rintro ⟨A,inf,order,_,noRule⟩
    let : LinearOrder A := order
    let : Infinite A := inf
    have botFree : (⊥ : SimpleGraph A).CliqueFree 4 := by simp
    have infiniteStages : Infinite (Stage A) := Infinite.of_injective
      (point (⊥ : SimpleGraph A) botFree) (fun _ _ e => congrArg Stage.last e)
    refine ⟨Stage A,infiniteStages,host A,host_free,?_⟩
    exact fun h => noRule (covered_iff_winning_rule.1 ((covers_iff _).2 h))

end W868.OnlineHistories

#print axioms W868.OnlineHistories.prefix_prefix
#print axioms W868.OnlineHistories.point_adj
#print axioms W868.OnlineHistories.host_free
#print axioms W868.OnlineHistories.covered_iff_winning_rule

#print axioms W868.OnlineHistories.original_iff_some_order_has_no_rule
