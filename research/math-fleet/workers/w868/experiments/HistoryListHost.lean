import W868Draft.HistoryEdgeLists

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000

namespace W868.HistoryEdgeLists

open SimpleGraph W868.TracePrecolouring

variable {V T : Type*}

abbrev GuardSpace (T : Type*) := (ℕ × ℕ) → T

structure Site (V : Type*) where
  left : V
  right : V
  number : ℕ

structure PrivateRim (V T : Type*) where
  site : Site V
  rightEnd : Bool
  excluded : ℕ
  place : T ↪ GuardSpace T

inductive Past (V T : Type*) where
  | guard (s : Site V) (g : GuardSpace T)
  | cell (p : PrivateRim V T) (t : T)

private def endpoint (s : Site V) (rightEnd : Bool) : V :=
  if rightEnd then s.right else s.left

private def active (B : SimpleGraph V) (forbid : V → V → ℕ → Prop) (s : Site V) : Prop :=
  B.Adj s.left s.right ∧ forbid s.left s.right s.number

private def matched (s : Site V) (g : GuardSpace T) (p : PrivateRim V T) (t : T) : Prop :=
  s = p.site ∧ g = p.place t ∧ p.excluded ≠ s.number

private def oldAdj (G : SimpleGraph T) : Past V T → Past V T → Prop
  | .guard _ _, .guard _ _ => False
  | .guard s g, .cell p t => matched s g p t
  | .cell p t, .guard s g => matched s g p t
  | .cell p t, .cell r u => p = r ∧ G.Adj t u

def oldGraph (G : SimpleGraph T) : SimpleGraph (Past V T) where
  Adj := oldAdj G
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨by
    intro x h
    cases x with
    | guard _ _ => exact h
    | cell _ t => exact G.irrefl h.2⟩

private def incident (B : SimpleGraph V) (F : V → V → ℕ → Prop) : Past V T → V → Prop
  | .guard s _, v => active B F s ∧ (v = s.left ∨ v = s.right)
  | .cell p _, v => active B F p.site ∧ v = endpoint p.site p.rightEnd

def listHost (G : SimpleGraph T) (B : SimpleGraph V) (F : V → V → ℕ → Prop) :
    SimpleGraph (Past V T ⊕ V) where
  Adj
    | .inl w, .inl z => (oldGraph G).Adj w z
    | .inl w, .inr v => incident B F w v
    | .inr v, .inl w => incident B F w v
    | .inr u, .inr v => B.Adj u v
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact ((oldGraph G).adj_comm _ _).mp h
    · exact h
    · exact h
    · exact (B.adj_comm _ _).mp h⟩
  loopless := ⟨by
    intro x
    cases x with
    | inl w => exact (oldGraph G).irrefl
    | inr v => exact B.irrefl⟩

def historyLabel (q : T → T → ℕ) : Past V T → Past V T → ℕ
  | .guard _ _, .guard _ _ => 0
  | .guard _ _, .cell p _ => p.excluded
  | .cell p _, .guard _ _ => p.excluded
  | .cell p t, .cell r u => skip (min p.excluded r.excluded) (q t u)

private def boundaryColour : Past V T → ℕ
  | .guard s _ => s.number
  | .cell p _ => p.excluded

private theorem match_common (G : SimpleGraph T) {s : Site V} {g : GuardSpace T}
    {p r : PrivateRim V T} {t u : T} (left : matched s g p t)
    (right : matched s g r u) (edge : oldAdj G (.cell p t) (.cell r u)) : False := by
  obtain ⟨eq,tu⟩ := edge
  subst r
  exact tu.ne (p.place.injective (left.2.1.symm.trans right.2.1))

theorem history_triangle_free (G : SimpleGraph T) (free : G.CliqueFree 3) :
    (oldGraph (V := V) G).CliqueFree 3 := by
  classical
  intro k clique
  obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp clique
  cases a with
  | guard s g =>
    cases b with
    | guard _ _ => exact ab
    | cell p t =>
      cases c with
      | guard _ _ => exact ac
      | cell r u => exact match_common G ab ac bc
  | cell p t =>
    cases b with
    | guard s g =>
      cases c with
      | guard _ _ => exact bc
      | cell r u => exact match_common G ab bc ac
    | cell r u =>
      cases c with
      | guard _ _ => exact match_common G ac bc ab
      | cell k v => exact free {t,u,v} (is3Clique_triple_iff.mpr ⟨ab.2,ac.2,bc.2⟩)

private theorem history_good (G : SimpleGraph T) (free : G.CliqueFree 3)
    (B : SimpleGraph V) (F : V → V → ℕ → Prop) (q : T → T → ℕ)
    (sym : ∀ x y, q x y = q y x) :
    Good ((listHost G B F).comap Sum.inl) (historyLabel q) := by
  classical
  constructor
  · intro x y
    cases x <;> cases y
    · rfl
    · rfl
    · rfl
    · simp only [historyLabel, min_comm, sym]
  · intro x y z _ xy xz yz _ _ _
    exact (history_triangle_free (V := V) G free) {x,y,z}
      (is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩)

private theorem boundary_adapted (G : SimpleGraph T) (q : T → T → ℕ) :
    Adapted (oldGraph (V := V) G) (historyLabel q) boundaryColour := by
  intro w z edge left right
  cases w with
  | guard s g =>
    cases z with
    | guard _ _ => exact edge
    | cell p t => exact edge.2.2 left.symm
  | cell p t =>
    cases z with
    | guard s g => exact edge.2.2 right.symm
    | cell r u =>
      obtain ⟨eq,_⟩ := edge
      subst r
      have eq : p.excluded = skip p.excluded (q t u) := by simpa only [boundaryColour,historyLabel,min_self] using left
      exact skip_ne _ _ eq.symm

private theorem end_pin (G : SimpleGraph T) (B : SimpleGraph V) (F : V → V → ℕ → Prop)
    (q : T → T → ℕ) (a : Past V T → V → ℕ) (ends : EndOK (listHost G B F) (historyLabel q) a)
    (s : Site V) (live : active B F s) (side : Bool) :
    Pin G q s.number (fun g => a (.guard s g) (endpoint s side)) := by
  intro j ne e
  let p : PrivateRim V T := ⟨s,side,j,e⟩
  let x := endpoint s side
  have wguard (g) : incident B F (.guard (T := T) s g) x := by
    refine ⟨live,?_⟩
    cases side <;> simp [x,endpoint]
  have wprivate (t : T) : incident B F (.cell p t) x := ⟨live,rfl⟩
  refine ⟨fun t => a (.cell p t) x, ?_, ?_⟩
  · intro t u tu left right
    apply ends (.cell p t) (.cell p u) x ⟨rfl,tu⟩ (wprivate t) (wprivate u)
    · simpa only [historyLabel,min_self] using left
    · simpa only [historyLabel,min_self] using right
  · intro t atGuard atPrivate
    exact ends (.guard s (e t)) (.cell p t) x ⟨rfl,rfl,ne⟩ (wguard _) (wprivate t) atGuard atPrivate

private theorem boundary_forbids (G : SimpleGraph T) (B : SimpleGraph V)
    (F : V → V → ℕ → Prop) (fs : ∀ u v n, F u v n → F v u n)
    (u v : V) (w : Past V T) (uv : B.Adj u v)
    (wu : incident B F w u) (wv : incident B F w v) : F u v (boundaryColour w) := by
  cases w with
  | guard s _ =>
    rcases wu with ⟨live, left | right⟩ <;> rcases wv.2 with first | second
    · exact (uv.ne (left.trans first.symm)).elim
    · simpa only [left,second,boundaryColour] using live.2
    · simpa only [right,first,boundaryColour] using fs s.left s.right s.number live.2
    · exact (uv.ne (right.trans second.symm)).elim
  | cell p _ => exact (uv.ne (wu.2.trans wv.2.symm)).elim

theorem list_host_exact (G : SimpleGraph T) (free : G.CliqueFree 3) (q : T → T → ℕ)
    (sym : ∀ x y, q x y = q y x) (hard : ∀ a, ¬ Adapted G q a) (t₀ : T)
    (B : SimpleGraph V) (F : V → V → ℕ → Prop) (fs : ∀ u v n, F u v n → F v u n)
    (b : V → V → ℕ) :
    (∃ a, Good (listHost G B F) (combine (historyLabel q) b a)) ↔ Good B b ∧
      ∀ u v, B.Adj u v → ¬ F u v (b u v) := by
  apply exact_lists (listHost G B F) (historyLabel q) (history_good G free B F q sym) F
  · intro a ends u v n uv forbid
    let s : Site V := ⟨u,v,n⟩
    have live : active B F s := ⟨uv,forbid⟩
    obtain ⟨g,ug,vg⟩ := shared_guard G q hard (end_pin G B F q a ends s live false)
      (end_pin G B F q a ends s live true) t₀
    exact ⟨.guard s g,⟨live,Or.inl rfl⟩,⟨live,Or.inr rfl⟩,ug,vg⟩
  · refine ⟨fun w _ => boundaryColour w,?_,?_⟩
    · intro w z _ wz _ _ equalW equalZ
      exact boundary_adapted G q w z wz equalW equalZ
    · intro u v w uv wu wv _
      exact boundary_forbids G B F fs u v w uv wu wv

end W868.HistoryEdgeLists

#print axioms W868.HistoryEdgeLists.history_triangle_free
#print axioms W868.HistoryEdgeLists.list_host_exact
