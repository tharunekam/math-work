import lemmas.E107SemanticAssembly3823.SemanticRegisteredH2
import ChunkCore

/-
Source-preserving E107 semantic assembly, sess-20261211-2010-3823.
The registered parent authors, the sixteen-label obstruction authors
(2d45c8d2546aa171), and all earlier certificate, solver, geometry, b95b/a639,
and conditional-projection authors retain their original credit.
Original source copies and the exact adaptation manifest accompany this module.
-/

namespace OMA.E107ReachBridge


abbrev Small := Fin 15
abbrev Table := Point → Point → Point → Bool
abbrev Prefix := Small → Small → Small → Bool
abbrev Pair := Small × Small

def Packet (x y z w : Bool) : Prop :=
  (x = y ∧ y = z) ∨ (x = y ∧ z = w) ∨ (y = z ∧ z = w)

def Chain (h : Prefix) (s : Bool) (n : Nat) (a : Small) (p : Pair) : Prop :=
  ∃ f : Nat → Small, f 0 = a ∧ f (n - 2) = p.1 ∧ f (n - 1) = p.2 ∧
    (∀ i, i + 1 < n → f i < f (i + 1)) ∧
    ∀ i, i + 2 < n → h (f i) (f (i+1)) (f (i+2)) = s

def Edge (h : Prefix) (p q : Pair) : Prop :=
  (∃ a b c, a < b ∧ b < c ∧
    if h a b c then (p=(b,c) ∧ q=(a,c)) ∨ (p=(a,c) ∧ q=(a,b))
    else (p=(a,b) ∧ q=(a,c)) ∨ (p=(a,c) ∧ q=(b,c))) ∨
  (∃ a, Chain h true 3 a p ∧ Chain h false 3 a q) ∨
  (∃ a, Chain h true 2 a p ∧ Chain h false 4 a q)

def Target (h : Prefix) : Prop :=
  ∃ a b p q, Chain h false 5 a p ∧ Relation.ReflTransGen (Edge h) p q ∧ Chain h true 4 b q

def Separate (h : Prefix) (j k : Nat) : Prop :=
  ∀ a p q, Chain h true j a p → Chain h false k a q → p.2 ≠ q.2

def Quad (h : Table) (s : Bool) (a c d : Point) : Prop :=
  ∃ b, a < b ∧ b < c ∧ c < d ∧ h a b c = s ∧ h b c d = s

def Five (h : Table) (s : Bool) (a d e : Point) : Prop :=
  ∃ b c, a < b ∧ b < c ∧ c < d ∧ d < e ∧ h a b c = s ∧ h b c d = s ∧ h c d e = s

def Six (h : Table) (s : Bool) (a e f : Point) : Prop :=
  ∃ b c d, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    h a b c = s ∧ h b c d = s ∧ h c d e = s ∧ h d e f = s

structure Laws (h : Table) : Prop where
  packet {a b c d : Point} : a < b → b < c → c < d →
    Packet (h a b c) (h a b d) (h a c d) (h b c d)
  noPos {a d e : Point} : Five h true a d e → False
  noNeg {a e f : Point} : Six h false a e f → False
  apart44 {a c d z : Point} : Quad h true a c z → Quad h false a d z → False
  apart35 {a b d z : Point} : a < b → b < z → h a b z = true → Five h false a d z → False
  central : h 6 7 8 = true ∧ h 6 7 9 = true ∧ h 6 8 9 = false ∧ h 7 8 9 = false

private def old (i : Point) : Small := ⟨i.val % 15, Nat.mod_lt _ (by decide)⟩

private theorem old_lt {a b : Point} (ab : a < b) (hb : b.val < 15) : old a < old b := by
  have ab' : a.val < b.val := ab
  change a.val % 15 < b.val % 15
  simpa only [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.lt_trans ab' hb)] using ab'

private def FromSeed (h : Prefix) (p : Pair) : Prop :=
  ∃ a q, Chain h false 5 a q ∧ Relation.ReflTransGen (Edge h) q p

private noncomputable def mark (h : Prefix) (p : Pair) : Bool := by
  classical
  exact decide (FromSeed h p)

private theorem mark_iff {h : Prefix} {p : Pair} : mark h p = true ↔ FromSeed h p := by
  classical
  simp [mark]

private theorem follow {h : Prefix} {p q : Pair} (edge : Edge h p q)
    (hp : mark h p = true) : mark h q = true := by
  obtain ⟨a, u, hs, path⟩ := mark_iff.mp hp
  exact mark_iff.mpr ⟨a, u, hs, path.tail edge⟩

private noncomputable def extend (h : Prefix) (a b c : Point) : Bool :=
  if c.val < 15 then h (old a) (old b) (old c) else mark h (old a, old b)

private theorem packet_top (x y z w : Bool)
    (law : if x then (w = true → z = true) ∧ (z = true → y = true)
      else (y = true → z = true) ∧ (z = true → w = true)) : Packet x y z w := by
  cases x <;> cases y <;> cases z <;> cases w <;> simp_all [Packet]

private theorem triple_edges {h : Prefix} {a b c : Small} (ab : a < b) (bc : b < c) :
    if h a b c then
      (mark h (b,c) = true → mark h (a,c) = true) ∧
      (mark h (a,c) = true → mark h (a,b) = true)
    else (mark h (a,b) = true → mark h (a,c) = true) ∧
      (mark h (a,c) = true → mark h (b,c) = true) := by
  cases eq : h a b c <;> simp only [Bool.false_eq_true, if_false, if_true]
  all_goals constructor
  all_goals apply follow
  all_goals refine Or.inl ⟨a,b,c,ab,bc,?_⟩
  all_goals simp [eq]

private theorem chain2 {h : Prefix} {s : Bool} {a b : Small}
    (ab : a < b) :
    Chain h s 2 a (a, b) := by
  refine ⟨(fun | 0 => a | _ => b), rfl, rfl, rfl, ?_, ?_⟩
  · intro i hi
    match i with
    | 0 => exact ab
    | i + 1 => omega
  · intro i hi
    omega

private theorem chain3 {h : Prefix} {s : Bool} {a b c : Small}
    (ab : a < b) (bc : b < c)
    (t0 : h a b c = s) :
    Chain h s 3 a (b, c) := by
  refine ⟨(fun | 0 => a | 1 => b | _ => c), rfl, rfl, rfl, ?_, ?_⟩
  · intro i hi
    match i with
    | 0 => exact ab
    | 1 => exact bc
    | i + 2 => omega
  · intro i hi
    match i with
    | 0 => exact t0
    | i + 1 => omega

private theorem chain4 {h : Prefix} {s : Bool} {a b c d : Small}
    (ab : a < b) (bc : b < c) (cd : c < d)
    (t0 : h a b c = s) (t1 : h b c d = s) :
    Chain h s 4 a (c, d) := by
  refine ⟨(fun | 0 => a | 1 => b | 2 => c | _ => d), rfl, rfl, rfl, ?_, ?_⟩
  · intro i hi
    match i with
    | 0 => exact ab
    | 1 => exact bc
    | 2 => exact cd
    | i + 3 => omega
  · intro i hi
    match i with
    | 0 => exact t0
    | 1 => exact t1
    | i + 2 => omega

private theorem chain5 {h : Prefix} {s : Bool} {a b c d e : Small}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (t0 : h a b c = s) (t1 : h b c d = s) (t2 : h c d e = s) :
    Chain h s 5 a (d, e) := by
  refine ⟨(fun | 0 => a | 1 => b | 2 => c | 3 => d | _ => e), rfl, rfl, rfl, ?_, ?_⟩
  · intro i hi
    match i with
    | 0 => exact ab
    | 1 => exact bc
    | 2 => exact cd
    | 3 => exact de
    | i + 4 => omega
  · intro i hi
    match i with
    | 0 => exact t0
    | 1 => exact t1
    | 2 => exact t2
    | i + 3 => omega

private theorem chain6 {h : Prefix} {s : Bool} {a b c d e f : Small}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (t0 : h a b c = s) (t1 : h b c d = s) (t2 : h c d e = s) (t3 : h d e f = s) :
    Chain h s 6 a (e, f) := by
  refine ⟨(fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f), rfl, rfl, rfl, ?_, ?_⟩
  · intro i hi
    match i with
    | 0 => exact ab
    | 1 => exact bc
    | 2 => exact cd
    | 3 => exact de
    | 4 => exact ef
    | i + 5 => omega
  · intro i hi
    match i with
    | 0 => exact t0
    | 1 => exact t1
    | 2 => exact t2
    | 3 => exact t3
    | i + 4 => omega

def NonAlternating (x y z : Bool) : Prop :=
  (x = false ∨ y = true ∨ z = false) ∧ (x = true ∨ y = false ∨ z = true)

structure RowLaws (h : Table) : Prop where
  packet {a b c d : Point} : a < b → b < c → c < d →
    NonAlternating (h a b d) (h a c d) (h b c d) ∧
    NonAlternating (h a b c) (h a c d) (h b c d) ∧
    NonAlternating (h a b c) (h a b d) (h b c d) ∧
    NonAlternating (h a b c) (h a b d) (h a c d)
  uIntro {a b c d : Point} : a < b → b < c → c < d →
    h a b c = true → h b c d = true → Quad h true a c d
  vIntro {a b c d : Point} : a < b → b < c → c < d →
    h a b c = false → h b c d = false → Quad h false a c d
  uFlag {a c d : Point} : Quad h true a c d → ∃ i, Quad h true a i d
  vNoFlag {a c d : Point} : Quad h false a c d → ¬ ∃ i, Quad h true a i d
  uTurn {a c d : Point} : Quad h true a c d → h a c d = true
  vTurn {a c d : Point} : Quad h false a c d → h a c d = false
  uStop {a c d e : Point} : Quad h true a c d → d < e → h c d e = false
  vGrow {a c d e : Point} : Quad h false a c d → d < e → h c d e = false → Five h false a d e
  zNoTurn {a b d e : Point} : Five h false a d e → a < b → b < e → h a b e = false
  zStop {a d e f : Point} : Five h false a d e → e < f → h d e f = true
  central : h 6 7 8 = true ∧ h 6 7 9 = true ∧ h 6 8 9 = false ∧ h 7 8 9 = false

private theorem sign_middle {x y z w s : Bool} (hs : Packet x y z w)
    (hx : x = s) (hw : w = s) : z = s := by
  rcases hs with ⟨h₁,h₂⟩ | ⟨_,h₂⟩ | ⟨_,h₂⟩
  · exact (h₁.trans h₂).symm.trans hx
  · exact h₂.trans hw
  · exact h₂.trans hw

private theorem packet_rows (x y z w : Bool) : Packet x y z w →
    NonAlternating y z w ∧ NonAlternating x z w ∧ NonAlternating x y w ∧
    NonAlternating x y z := by
  cases x <;> cases y <;> cases z <;> cases w <;> simp [Packet, NonAlternating]

theorem Laws.toRows {h : Table} (H : Laws h) : RowLaws h := by
  constructor
  · intro a b c d ab bc cd
    exact packet_rows _ _ _ _ (H.packet ab bc cd)
  · intro a b c d ab bc cd t u
    exact ⟨b, ab, bc, cd, t, u⟩
  · intro a b c d ab bc cd t u
    exact ⟨b, ab, bc, cd, t, u⟩
  · intro a c d p
    exact ⟨c, p⟩
  · rintro a c d p ⟨i, u⟩
    exact H.apart44 u p
  · rintro a c d ⟨b, ab, bc, cd, p, q⟩
    exact sign_middle (H.packet ab bc cd) p q
  · rintro a c d ⟨b, ab, bc, cd, p, q⟩
    exact sign_middle (H.packet ab bc cd) p q
  · rintro a c d e ⟨b, ab, bc, cd, p, q⟩ de
    cases eq : h c d e
    · rfl
    · exact (H.noPos ⟨b,c,ab,bc,cd,de,p,q,eq⟩).elim
  · rintro a c d e ⟨b, ab, bc, cd, p, q⟩ de t
    exact ⟨b,c,ab,bc,cd,de,p,q,t⟩
  · intro a b d e p ab be
    cases eq : h a b e
    · rfl
    · exact (H.apart35 ab be eq p).elim
  · rintro a d e f ⟨b,c,ab,bc,cd,de,p,q,r⟩ ef
    cases eq : h d e f
    · exact (H.noNeg ⟨b,c,d,ab,bc,cd,de,ef,p,q,r,eq⟩).elim
    · rfl
  · exact H.central

theorem target_of_unsat (refute : ∀ h : Table, Laws h → False) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  classical
  change ∀ h : Prefix,
    (∀ a b c d : Small, a < b → b < c → c < d →
      Packet (h a b c) (h a b d) (h a c d) (h b c d)) →
    h 6 7 8 = true → h 6 7 9 = true → h 6 8 9 = false → h 7 8 9 = false →
    (¬ ∃ a p, Chain h true 5 a p) → (¬ ∃ a p, Chain h false 6 a p) →
    Separate h 4 4 → Separate h 3 5 → (∃ a p, Chain h false 5 a p) → Target h
  intro h hk h678 h679 h689 h789 noP noN sep44 sep35 _seed
  apply Classical.byContradiction
  intro bad
  apply refute (extend h)
  have bound {x y : Point} (xy : x < y) : x.val < 15 := by
    have hxy : x.val < y.val := xy
    have hy := y.isLt
    omega
  constructor
  · intro a b c d ab bc cd
    by_cases hd : d.val < 15
    · simp only [extend, if_pos (bound cd), if_pos hd]
      exact hk _ _ _ _ (old_lt ab (bound bc)) (old_lt bc (bound cd)) (old_lt cd hd)
    · simp only [extend, if_pos (bound cd), if_neg hd]
      exact packet_top _ _ _ _ (triple_edges (h := h) (old_lt ab (bound bc)) (old_lt bc (bound cd)))
  · rintro a d e ⟨b, c, ab, bc, cd, de, t0, t1, t2⟩
    have hab := old_lt ab (bound bc)
    have hbc := old_lt bc (bound cd)
    have hcd := old_lt cd (bound de)
    simp only [extend, if_pos (bound cd), if_pos (bound de)] at t0 t1
    by_cases hlast : e.val < 15
    · simp only [extend, if_pos hlast] at t2
      exact noP ⟨_, _, chain5 hab hbc hcd (old_lt de hlast) t0 t1 t2⟩
    · simp only [extend, if_neg hlast] at t2
      obtain ⟨start, src, source, path⟩ := mark_iff.mp t2
      exact bad ⟨start, _, src, _, source, path, chain4 hab hbc hcd t0 t1⟩
  · rintro a e f ⟨b, c, d, ab, bc, cd, de, ef, t0, t1, t2, t3⟩
    have hab := old_lt ab (bound bc)
    have hbc := old_lt bc (bound cd)
    have hcd := old_lt cd (bound de)
    have hde := old_lt de (bound ef)
    simp only [extend, if_pos (bound cd), if_pos (bound de), if_pos (bound ef)] at t0 t1 t2
    by_cases hlast : f.val < 15
    · simp only [extend, if_pos hlast] at t3
      exact noN ⟨_, _, chain6 hab hbc hcd hde (old_lt ef hlast) t0 t1 t2 t3⟩
    · simp only [extend, if_neg hlast] at t3
      have inSet : mark h (old d, old e) = true :=
        mark_iff.mpr ⟨old a, _, chain5 hab hbc hcd hde t0 t1 t2, .refl⟩
      simp [t3] at inSet
  · rintro a c d z ⟨b, ab, bc, cz, t₁, t₂⟩ ⟨w, aw, wd, dz, s₁, s₂⟩
    have ab' := old_lt ab (bound bc)
    have bc' := old_lt bc (bound cz)
    have aw' := old_lt aw (bound wd)
    have wd' := old_lt wd (bound dz)
    simp only [extend, if_pos (bound cz)] at t₁
    simp only [extend, if_pos (bound dz)] at s₁
    by_cases hz : z.val < 15
    · simp only [extend, if_pos hz] at t₂ s₂
      exact sep44 _ _ _ (chain4 ab' bc' (old_lt cz hz) t₁ t₂)
        (chain4 aw' wd' (old_lt dz hz) s₁ s₂) rfl
    · simp only [extend, if_neg hz] at t₂ s₂
      have step : Edge h (old b, old c) (old w, old d) :=
        Or.inr (Or.inl ⟨old a, chain3 ab' bc' t₁, chain3 aw' wd' s₁⟩)
      have conflict := follow step t₂
      simp [s₂] at conflict
  · rintro a b d z ab bz t ⟨x,y,ax,xy,yd,dz,s₁,s₂,s₃⟩
    have ab' := old_lt ab (bound bz)
    have ax' := old_lt ax (bound xy)
    have xy' := old_lt xy (bound yd)
    have yd' := old_lt yd (bound dz)
    simp only [extend, if_pos (bound yd)] at s₁
    simp only [extend, if_pos (bound dz)] at s₂
    by_cases hz : z.val < 15
    · simp only [extend, if_pos hz] at t s₃
      exact sep35 _ _ _ (chain3 ab' (old_lt bz hz) t)
        (chain5 ax' xy' yd' (old_lt dz hz) s₁ s₂ s₃) rfl
    · simp only [extend, if_neg hz] at t s₃
      have step : Edge h (old a, old b) (old y, old d) :=
        Or.inr (Or.inr ⟨old a, chain2 ab', chain4 ax' xy' yd' s₁ s₂⟩)
      have conflict := follow step t
      simp [s₃] at conflict
  · exact ⟨h678, h679, h689, h789⟩

theorem target_of_rows (refute : ∀ h : Table, RowLaws h → False) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := target_of_unsat (fun h laws => refute h laws.toRows)

end OMA.E107ReachBridge

#print axioms OMA.E107ReachBridge.target_of_rows

#print axioms OMA.E107ReachBridge.Laws.toRows
