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

theorem history_good (G : SimpleGraph T) (free : G.CliqueFree 3)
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
    exact ends (.guard s (e t)) (.cell p t) x ⟨rfl,rfl,ne⟩ (wguard (e t)) (wprivate t) atGuard atPrivate

private theorem boundary_forbids (_G : SimpleGraph T) (B : SimpleGraph V)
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

theorem list_host_ends (G : SimpleGraph T) (B : SimpleGraph V) (F : V → V → ℕ → Prop)
    (q : T → T → ℕ) : ∃ a, EndOK (listHost G B F) (historyLabel q) a := by
  refine ⟨fun w _ => boundaryColour w,?_⟩
  intro w z _ wz _ _ eqW eqZ
  exact boundary_adapted G q w z wz eqW eqZ

private theorem four_iff (B : SimpleGraph V) : B.CliqueFree 4 ↔
    ∀ a b c d, B.Adj a b → B.Adj a c → B.Adj a d → B.Adj b c → B.Adj b d → B.Adj c d → False := by
  classical
  constructor
  · intro free a b c d ab ac ad bc bd cd
    let t : Finset V := {a,b,c,d}
    apply free t
    refine ⟨?_,?_⟩
    · intro p hp r hr ne
      simp only [t,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hp hr
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl <;>
        first | exact (ne rfl).elim | assumption | exact Adj.symm (by assumption)
    · simp [t,ab.ne,ac.ne,ad.ne,bc.ne,bd.ne,cd.ne]
  · intro no
    by_contra bad
    obtain ⟨e⟩ := (not_cliqueFree_iff_top_isContained 4).mp bad
    have pair (i j : Fin 4) (ij : i ≠ j) : B.Adj (e i) (e j) := e.toHom.map_rel ij
    exact no (e 0) (e 1) (e 2) (e 3) (pair 0 1 (by decide)) (pair 0 2 (by decide))
      (pair 0 3 (by decide)) (pair 1 2 (by decide)) (pair 1 3 (by decide)) (pair 2 3 (by decide))

private theorem two_past (G : SimpleGraph T) (B : SimpleGraph V) (F : V → V → ℕ → Prop)
    (w k : Past V T) (u v : V) (wk : (oldGraph G).Adj w k) (uv : B.Adj u v)
    (wu : incident B F w u) (wv : incident B F w v) (ku : incident B F k u)
    (kv : incident B F k v) : False := by
  cases w with
  | cell p t => exact uv.ne (wu.2.trans wv.2.symm)
  | guard s g =>
    cases k with
    | cell p t => exact uv.ne (ku.2.trans kv.2.symm)
    | guard r h => exact wk

private theorem one_past (B : SimpleGraph V) (F : V → V → ℕ → Prop) (w : Past V T)
    (u v z : V) (uv : B.Adj u v) (uz : B.Adj u z) (vz : B.Adj v z)
    (wu : incident B F w u) (wv : incident B F w v) (wz : incident B F w z) : False := by
  cases w with
  | cell p t => exact uv.ne (wu.2.trans wv.2.symm)
  | guard s g =>
    have hu := wu.2
    have hv := wv.2
    have hz := wz.2
    have un := uv.ne
    have zn := uz.ne
    have vn := vz.ne
    grind

theorem list_host_four_iff (G : SimpleGraph T) (free : G.CliqueFree 3)
    (B : SimpleGraph V) (F : V → V → ℕ → Prop) :
    (listHost G B F).CliqueFree 4 ↔ B.CliqueFree 4 := by
  classical
  simp only [four_iff]
  constructor
  · intro clear u v w z
    exact clear (.inr u) (.inr v) (.inr w) (.inr z)
  · intro clear
    have old (a b c : Past V T) (ab : (oldGraph G).Adj a b) (ac : (oldGraph G).Adj a c)
        (bc : (oldGraph G).Adj b c) : False :=
      history_triangle_free G free {a,b,c} (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
    rintro (a|a) (b|b) (c|c) (d|d) ab ac ad bc bd cd
    · exact old a b c ab ac bc
    · exact old a b c ab ac bc
    · exact old a b d ab ad bd
    · exact two_past G B F a b c d ab cd ac ad bc bd
    · exact old a c d ac ad cd
    · exact two_past G B F a c b d ac bd ab ad bc cd
    · exact two_past G B F a d b c ad bc ab ac bd cd
    · exact one_past B F a b c d bc bd cd ab ac ad
    · exact old b c d bc bd cd
    · exact two_past G B F b c a d bc ad ab bd ac cd
    · exact two_past G B F b d a c bd ac ab bc ad cd
    · exact one_past B F b a c d ac ad cd ab bc bd
    · exact two_past G B F c d a b cd ab ac bc ad bd
    · exact one_past B F c a b d ab ad bd ac bc cd
    · exact one_past B F d a b c ab ac bc ad bd cd
    · exact clear a b c d ab ac ad bc bd cd

theorem list_host_covered_iff (G : SimpleGraph T) (free : G.CliqueFree 3)
    (B : SimpleGraph V) (F : V → V → ℕ → Prop) :
    Covered (listHost G B F) ↔ Covered B := by
  classical
  constructor
  · rintro ⟨c,safe⟩
    refine ⟨fun u v => c (.inr u) (.inr v),⟨fun u v => safe.sym (.inr u) (.inr v),?_⟩⟩
    intro x y z n
    exact safe.noTri (.inr x) (.inr y) (.inr z) n
  · rintro ⟨c,safe⟩
    let d (_ _ : Past V T) := 0
    let b (u v : V) := 2 + c u v
    let a (_ : Past V T) (_ : V) := 1
    refine ⟨combine d b a, (good_combine_iff (listHost G B F) d b a).mpr ⟨?_,?_,?_,?_⟩⟩
    · refine ⟨fun _ _ => rfl,?_⟩
      intro x y z _ xy xz yz _ _ _
      exact history_triangle_free (V := V) G free {x,y,z} (is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩)
    · refine ⟨fun u v => congrArg (2 + ·) (safe.sym u v),?_⟩
      intro x y z _ xy xz yz p q r
      exact safe.noTri x y z (c x y) xy xz yz rfl (Nat.add_left_cancel (q.trans p.symm))
        (Nat.add_left_cancel (r.trans p.symm))
    · intro _ _ _ _ _ _ impossible _
      exact Nat.one_ne_zero impossible
    · intro u v _ _ _ _ impossible _
      change 1 = 2 + c u v at impossible
      omega

end W868.HistoryEdgeLists

#print axioms W868.HistoryEdgeLists.history_triangle_free
#print axioms W868.HistoryEdgeLists.list_host_exact

#print axioms W868.HistoryEdgeLists.list_host_ends
#print axioms W868.HistoryEdgeLists.list_host_four_iff
#print axioms W868.HistoryEdgeLists.list_host_covered_iff
