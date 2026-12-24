import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
import E107Direct.CoreTraceAndFleet
import E107Direct.PackedDefinitions
import E107Direct.E107IntegratedReadIndex
import E107Direct.RupTree

/-! Bridge connecting the canonical Erdős 107 H2 statement to the packed 9,538-clause
direct resolution tree interface over all 990 valid sign words. -/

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
  simpa only [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (ab'.trans hb)] using ab'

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
  by_contra bad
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

namespace OMA.E107ReachCNF
open OMA.E107ReachBridge Fleet107

private def entries : Array Atom := #[
  .unused, .orient 0 1 2, .orient 0 1 3, .orient 0 1 4, .orient 0 1 5, .orient 0 1 6, .orient 0 1 7, .orient 0 1 8,
  .orient 0 1 9, .orient 0 1 10, .orient 0 1 11, .orient 0 1 12, .orient 0 1 13, .orient 0 1 14, .orient 0 1 15, .orient 0 2 3,
  .orient 0 2 4, .orient 0 2 5, .orient 0 2 6, .orient 0 2 7, .orient 0 2 8, .orient 0 2 9, .orient 0 2 10, .orient 0 2 11,
  .orient 0 2 12, .orient 0 2 13, .orient 0 2 14, .orient 0 2 15, .orient 0 3 4, .orient 0 3 5, .orient 0 3 6, .orient 0 3 7,
  .orient 0 3 8, .orient 0 3 9, .orient 0 3 10, .orient 0 3 11, .orient 0 3 12, .orient 0 3 13, .orient 0 3 14, .orient 0 3 15,
  .orient 0 4 5, .orient 0 4 6, .orient 0 4 7, .orient 0 4 8, .orient 0 4 9, .orient 0 4 10, .orient 0 4 11, .orient 0 4 12,
  .orient 0 4 13, .orient 0 4 14, .orient 0 4 15, .orient 0 5 6, .orient 0 5 7, .orient 0 5 8, .orient 0 5 9, .orient 0 5 10,
  .orient 0 5 11, .orient 0 5 12, .orient 0 5 13, .orient 0 5 14, .orient 0 5 15, .orient 0 6 7, .orient 0 6 8, .orient 0 6 9,
  .orient 0 6 10, .orient 0 6 11, .orient 0 6 12, .orient 0 6 13, .orient 0 6 14, .orient 0 6 15, .orient 0 7 8, .orient 0 7 9,
  .orient 0 7 10, .orient 0 7 11, .orient 0 7 12, .orient 0 7 13, .orient 0 7 14, .orient 0 7 15, .orient 0 8 9, .orient 0 8 10,
  .orient 0 8 11, .orient 0 8 12, .orient 0 8 13, .orient 0 8 14, .orient 0 8 15, .orient 0 9 10, .orient 0 9 11, .orient 0 9 12,
  .orient 0 9 13, .orient 0 9 14, .orient 0 9 15, .orient 0 10 11, .orient 0 10 12, .orient 0 10 13, .orient 0 10 14, .orient 0 10 15,
  .orient 0 11 12, .orient 0 11 13, .orient 0 11 14, .orient 0 11 15, .orient 0 12 13, .orient 0 12 14, .orient 0 12 15, .orient 0 13 14,
  .orient 0 13 15, .orient 0 14 15, .orient 1 2 3, .orient 1 2 4, .orient 1 2 5, .orient 1 2 6, .orient 1 2 7, .orient 1 2 8,
  .orient 1 2 9, .orient 1 2 10, .orient 1 2 11, .orient 1 2 12, .orient 1 2 13, .orient 1 2 14, .orient 1 2 15, .orient 1 3 4,
  .orient 1 3 5, .orient 1 3 6, .orient 1 3 7, .orient 1 3 8, .orient 1 3 9, .orient 1 3 10, .orient 1 3 11, .orient 1 3 12,
  .orient 1 3 13, .orient 1 3 14, .orient 1 3 15, .orient 1 4 5, .orient 1 4 6, .orient 1 4 7, .orient 1 4 8, .orient 1 4 9,
  .orient 1 4 10, .orient 1 4 11, .orient 1 4 12, .orient 1 4 13, .orient 1 4 14, .orient 1 4 15, .orient 1 5 6, .orient 1 5 7,
  .orient 1 5 8, .orient 1 5 9, .orient 1 5 10, .orient 1 5 11, .orient 1 5 12, .orient 1 5 13, .orient 1 5 14, .orient 1 5 15,
  .orient 1 6 7, .orient 1 6 8, .orient 1 6 9, .orient 1 6 10, .orient 1 6 11, .orient 1 6 12, .orient 1 6 13, .orient 1 6 14,
  .orient 1 6 15, .orient 1 7 8, .orient 1 7 9, .orient 1 7 10, .orient 1 7 11, .orient 1 7 12, .orient 1 7 13, .orient 1 7 14,
  .orient 1 7 15, .orient 1 8 9, .orient 1 8 10, .orient 1 8 11, .orient 1 8 12, .orient 1 8 13, .orient 1 8 14, .orient 1 8 15,
  .orient 1 9 10, .orient 1 9 11, .orient 1 9 12, .orient 1 9 13, .orient 1 9 14, .orient 1 9 15, .orient 1 10 11, .orient 1 10 12,
  .orient 1 10 13, .orient 1 10 14, .orient 1 10 15, .orient 1 11 12, .orient 1 11 13, .orient 1 11 14, .orient 1 11 15, .orient 1 12 13,
  .orient 1 12 14, .orient 1 12 15, .orient 1 13 14, .orient 1 13 15, .orient 1 14 15, .orient 2 3 4, .orient 2 3 5, .orient 2 3 6,
  .orient 2 3 7, .orient 2 3 8, .orient 2 3 9, .orient 2 3 10, .orient 2 3 11, .orient 2 3 12, .orient 2 3 13, .orient 2 3 14,
  .orient 2 3 15, .orient 2 4 5, .orient 2 4 6, .orient 2 4 7, .orient 2 4 8, .orient 2 4 9, .orient 2 4 10, .orient 2 4 11,
  .orient 2 4 12, .orient 2 4 13, .orient 2 4 14, .orient 2 4 15, .orient 2 5 6, .orient 2 5 7, .orient 2 5 8, .orient 2 5 9,
  .orient 2 5 10, .orient 2 5 11, .orient 2 5 12, .orient 2 5 13, .orient 2 5 14, .orient 2 5 15, .orient 2 6 7, .orient 2 6 8,
  .orient 2 6 9, .orient 2 6 10, .orient 2 6 11, .orient 2 6 12, .orient 2 6 13, .orient 2 6 14, .orient 2 6 15, .orient 2 7 8,
  .orient 2 7 9, .orient 2 7 10, .orient 2 7 11, .orient 2 7 12, .orient 2 7 13, .orient 2 7 14, .orient 2 7 15, .orient 2 8 9,
  .orient 2 8 10, .orient 2 8 11, .orient 2 8 12, .orient 2 8 13, .orient 2 8 14, .orient 2 8 15, .orient 2 9 10, .orient 2 9 11,
  .orient 2 9 12, .orient 2 9 13, .orient 2 9 14, .orient 2 9 15, .orient 2 10 11, .orient 2 10 12, .orient 2 10 13, .orient 2 10 14,
  .orient 2 10 15, .orient 2 11 12, .orient 2 11 13, .orient 2 11 14, .orient 2 11 15, .orient 2 12 13, .orient 2 12 14, .orient 2 12 15,
  .orient 2 13 14, .orient 2 13 15, .orient 2 14 15, .orient 3 4 5, .orient 3 4 6, .orient 3 4 7, .orient 3 4 8, .orient 3 4 9,
  .orient 3 4 10, .orient 3 4 11, .orient 3 4 12, .orient 3 4 13, .orient 3 4 14, .orient 3 4 15, .orient 3 5 6, .orient 3 5 7,
  .orient 3 5 8, .orient 3 5 9, .orient 3 5 10, .orient 3 5 11, .orient 3 5 12, .orient 3 5 13, .orient 3 5 14, .orient 3 5 15,
  .orient 3 6 7, .orient 3 6 8, .orient 3 6 9, .orient 3 6 10, .orient 3 6 11, .orient 3 6 12, .orient 3 6 13, .orient 3 6 14,
  .orient 3 6 15, .orient 3 7 8, .orient 3 7 9, .orient 3 7 10, .orient 3 7 11, .orient 3 7 12, .orient 3 7 13, .orient 3 7 14,
  .orient 3 7 15, .orient 3 8 9, .orient 3 8 10, .orient 3 8 11, .orient 3 8 12, .orient 3 8 13, .orient 3 8 14, .orient 3 8 15,
  .orient 3 9 10, .orient 3 9 11, .orient 3 9 12, .orient 3 9 13, .orient 3 9 14, .orient 3 9 15, .orient 3 10 11, .orient 3 10 12,
  .orient 3 10 13, .orient 3 10 14, .orient 3 10 15, .orient 3 11 12, .orient 3 11 13, .orient 3 11 14, .orient 3 11 15, .orient 3 12 13,
  .orient 3 12 14, .orient 3 12 15, .orient 3 13 14, .orient 3 13 15, .orient 3 14 15, .orient 4 5 6, .orient 4 5 7, .orient 4 5 8,
  .orient 4 5 9, .orient 4 5 10, .orient 4 5 11, .orient 4 5 12, .orient 4 5 13, .orient 4 5 14, .orient 4 5 15, .orient 4 6 7,
  .orient 4 6 8, .orient 4 6 9, .orient 4 6 10, .orient 4 6 11, .orient 4 6 12, .orient 4 6 13, .orient 4 6 14, .orient 4 6 15,
  .orient 4 7 8, .orient 4 7 9, .orient 4 7 10, .orient 4 7 11, .orient 4 7 12, .orient 4 7 13, .orient 4 7 14, .orient 4 7 15,
  .orient 4 8 9, .orient 4 8 10, .orient 4 8 11, .orient 4 8 12, .orient 4 8 13, .orient 4 8 14, .orient 4 8 15, .orient 4 9 10,
  .orient 4 9 11, .orient 4 9 12, .orient 4 9 13, .orient 4 9 14, .orient 4 9 15, .orient 4 10 11, .orient 4 10 12, .orient 4 10 13,
  .orient 4 10 14, .orient 4 10 15, .orient 4 11 12, .orient 4 11 13, .orient 4 11 14, .orient 4 11 15, .orient 4 12 13, .orient 4 12 14,
  .orient 4 12 15, .orient 4 13 14, .orient 4 13 15, .orient 4 14 15, .orient 5 6 7, .orient 5 6 8, .orient 5 6 9, .orient 5 6 10,
  .orient 5 6 11, .orient 5 6 12, .orient 5 6 13, .orient 5 6 14, .orient 5 6 15, .orient 5 7 8, .orient 5 7 9, .orient 5 7 10,
  .orient 5 7 11, .orient 5 7 12, .orient 5 7 13, .orient 5 7 14, .orient 5 7 15, .orient 5 8 9, .orient 5 8 10, .orient 5 8 11,
  .orient 5 8 12, .orient 5 8 13, .orient 5 8 14, .orient 5 8 15, .orient 5 9 10, .orient 5 9 11, .orient 5 9 12, .orient 5 9 13,
  .orient 5 9 14, .orient 5 9 15, .orient 5 10 11, .orient 5 10 12, .orient 5 10 13, .orient 5 10 14, .orient 5 10 15, .orient 5 11 12,
  .orient 5 11 13, .orient 5 11 14, .orient 5 11 15, .orient 5 12 13, .orient 5 12 14, .orient 5 12 15, .orient 5 13 14, .orient 5 13 15,
  .orient 5 14 15, .orient 6 7 8, .orient 6 7 9, .orient 6 7 10, .orient 6 7 11, .orient 6 7 12, .orient 6 7 13, .orient 6 7 14,
  .orient 6 7 15, .orient 6 8 9, .orient 6 8 10, .orient 6 8 11, .orient 6 8 12, .orient 6 8 13, .orient 6 8 14, .orient 6 8 15,
  .orient 6 9 10, .orient 6 9 11, .orient 6 9 12, .orient 6 9 13, .orient 6 9 14, .orient 6 9 15, .orient 6 10 11, .orient 6 10 12,
  .orient 6 10 13, .orient 6 10 14, .orient 6 10 15, .orient 6 11 12, .orient 6 11 13, .orient 6 11 14, .orient 6 11 15, .orient 6 12 13,
  .orient 6 12 14, .orient 6 12 15, .orient 6 13 14, .orient 6 13 15, .orient 6 14 15, .orient 7 8 9, .orient 7 8 10, .orient 7 8 11,
  .orient 7 8 12, .orient 7 8 13, .orient 7 8 14, .orient 7 8 15, .orient 7 9 10, .orient 7 9 11, .orient 7 9 12, .orient 7 9 13,
  .orient 7 9 14, .orient 7 9 15, .orient 7 10 11, .orient 7 10 12, .orient 7 10 13, .orient 7 10 14, .orient 7 10 15, .orient 7 11 12,
  .orient 7 11 13, .orient 7 11 14, .orient 7 11 15, .orient 7 12 13, .orient 7 12 14, .orient 7 12 15, .orient 7 13 14, .orient 7 13 15,
  .orient 7 14 15, .orient 8 9 10, .orient 8 9 11, .orient 8 9 12, .orient 8 9 13, .orient 8 9 14, .orient 8 9 15, .orient 8 10 11,
  .orient 8 10 12, .orient 8 10 13, .orient 8 10 14, .orient 8 10 15, .orient 8 11 12, .orient 8 11 13, .orient 8 11 14, .orient 8 11 15,
  .orient 8 12 13, .orient 8 12 14, .orient 8 12 15, .orient 8 13 14, .orient 8 13 15, .orient 8 14 15, .orient 9 10 11, .orient 9 10 12,
  .orient 9 10 13, .orient 9 10 14, .orient 9 10 15, .orient 9 11 12, .orient 9 11 13, .orient 9 11 14, .orient 9 11 15, .orient 9 12 13,
  .orient 9 12 14, .orient 9 12 15, .orient 9 13 14, .orient 9 13 15, .orient 9 14 15, .orient 10 11 12, .orient 10 11 13, .orient 10 11 14,
  .orient 10 11 15, .orient 10 12 13, .orient 10 12 14, .orient 10 12 15, .orient 10 13 14, .orient 10 13 15, .orient 10 14 15, .orient 11 12 13,
  .orient 11 12 14, .orient 11 12 15, .orient 11 13 14, .orient 11 13 15, .orient 11 14 15, .orient 12 13 14, .orient 12 13 15, .orient 12 14 15,
  .orient 13 14 15, .upper 0 2 3, .lower 0 2 3, .upper 0 2 4, .lower 0 2 4, .upper 0 2 5, .lower 0 2 5, .upper 0 2 6,
  .lower 0 2 6, .upper 0 2 7, .lower 0 2 7, .upper 0 2 8, .lower 0 2 8, .upper 0 2 9, .lower 0 2 9, .upper 0 2 10,
  .lower 0 2 10, .upper 0 2 11, .lower 0 2 11, .upper 0 2 12, .lower 0 2 12, .upper 0 2 13, .lower 0 2 13, .upper 0 2 14,
  .lower 0 2 14, .upper 0 2 15, .lower 0 2 15, .upper 0 3 4, .lower 0 3 4, .upper 0 3 5, .lower 0 3 5, .upper 0 3 6,
  .lower 0 3 6, .upper 0 3 7, .lower 0 3 7, .upper 0 3 8, .lower 0 3 8, .upper 0 3 9, .lower 0 3 9, .upper 0 3 10,
  .lower 0 3 10, .upper 0 3 11, .lower 0 3 11, .upper 0 3 12, .lower 0 3 12, .upper 0 3 13, .lower 0 3 13, .upper 0 3 14,
  .lower 0 3 14, .upper 0 3 15, .lower 0 3 15, .upper 0 4 5, .lower 0 4 5, .upper 0 4 6, .lower 0 4 6, .upper 0 4 7,
  .lower 0 4 7, .upper 0 4 8, .lower 0 4 8, .upper 0 4 9, .lower 0 4 9, .upper 0 4 10, .lower 0 4 10, .upper 0 4 11,
  .lower 0 4 11, .upper 0 4 12, .lower 0 4 12, .upper 0 4 13, .lower 0 4 13, .upper 0 4 14, .lower 0 4 14, .upper 0 4 15,
  .lower 0 4 15, .upper 0 5 6, .lower 0 5 6, .upper 0 5 7, .lower 0 5 7, .upper 0 5 8, .lower 0 5 8, .upper 0 5 9,
  .lower 0 5 9, .upper 0 5 10, .lower 0 5 10, .upper 0 5 11, .lower 0 5 11, .upper 0 5 12, .lower 0 5 12, .upper 0 5 13,
  .lower 0 5 13, .upper 0 5 14, .lower 0 5 14, .upper 0 5 15, .lower 0 5 15, .upper 0 6 7, .lower 0 6 7, .upper 0 6 8,
  .lower 0 6 8, .upper 0 6 9, .lower 0 6 9, .upper 0 6 10, .lower 0 6 10, .upper 0 6 11, .lower 0 6 11, .upper 0 6 12,
  .lower 0 6 12, .upper 0 6 13, .lower 0 6 13, .upper 0 6 14, .lower 0 6 14, .upper 0 6 15, .lower 0 6 15, .upper 0 7 8,
  .lower 0 7 8, .upper 0 7 9, .lower 0 7 9, .upper 0 7 10, .lower 0 7 10, .upper 0 7 11, .lower 0 7 11, .upper 0 7 12,
  .lower 0 7 12, .upper 0 7 13, .lower 0 7 13, .upper 0 7 14, .lower 0 7 14, .upper 0 7 15, .lower 0 7 15, .upper 0 8 9,
  .lower 0 8 9, .upper 0 8 10, .lower 0 8 10, .upper 0 8 11, .lower 0 8 11, .upper 0 8 12, .lower 0 8 12, .upper 0 8 13,
  .lower 0 8 13, .upper 0 8 14, .lower 0 8 14, .upper 0 8 15, .lower 0 8 15, .upper 0 9 10, .lower 0 9 10, .upper 0 9 11,
  .lower 0 9 11, .upper 0 9 12, .lower 0 9 12, .upper 0 9 13, .lower 0 9 13, .upper 0 9 14, .lower 0 9 14, .upper 0 9 15,
  .lower 0 9 15, .upper 0 10 11, .lower 0 10 11, .upper 0 10 12, .lower 0 10 12, .upper 0 10 13, .lower 0 10 13, .upper 0 10 14,
  .lower 0 10 14, .upper 0 10 15, .lower 0 10 15, .upper 0 11 12, .lower 0 11 12, .upper 0 11 13, .lower 0 11 13, .upper 0 11 14,
  .lower 0 11 14, .upper 0 11 15, .lower 0 11 15, .upper 0 12 13, .lower 0 12 13, .upper 0 12 14, .lower 0 12 14, .upper 0 12 15,
  .lower 0 12 15, .upper 0 13 14, .lower 0 13 14, .upper 0 13 15, .lower 0 13 15, .upper 0 14 15, .lower 0 14 15, .upper 1 3 4,
  .lower 1 3 4, .upper 1 3 5, .lower 1 3 5, .upper 1 3 6, .lower 1 3 6, .upper 1 3 7, .lower 1 3 7, .upper 1 3 8,
  .lower 1 3 8, .upper 1 3 9, .lower 1 3 9, .upper 1 3 10, .lower 1 3 10, .upper 1 3 11, .lower 1 3 11, .upper 1 3 12,
  .lower 1 3 12, .upper 1 3 13, .lower 1 3 13, .upper 1 3 14, .lower 1 3 14, .upper 1 3 15, .lower 1 3 15, .upper 1 4 5,
  .lower 1 4 5, .upper 1 4 6, .lower 1 4 6, .upper 1 4 7, .lower 1 4 7, .upper 1 4 8, .lower 1 4 8, .upper 1 4 9,
  .lower 1 4 9, .upper 1 4 10, .lower 1 4 10, .upper 1 4 11, .lower 1 4 11, .upper 1 4 12, .lower 1 4 12, .upper 1 4 13,
  .lower 1 4 13, .upper 1 4 14, .lower 1 4 14, .upper 1 4 15, .lower 1 4 15, .upper 1 5 6, .lower 1 5 6, .upper 1 5 7,
  .lower 1 5 7, .upper 1 5 8, .lower 1 5 8, .upper 1 5 9, .lower 1 5 9, .upper 1 5 10, .lower 1 5 10, .upper 1 5 11,
  .lower 1 5 11, .upper 1 5 12, .lower 1 5 12, .upper 1 5 13, .lower 1 5 13, .upper 1 5 14, .lower 1 5 14, .upper 1 5 15,
  .lower 1 5 15, .upper 1 6 7, .lower 1 6 7, .upper 1 6 8, .lower 1 6 8, .upper 1 6 9, .lower 1 6 9, .upper 1 6 10,
  .lower 1 6 10, .upper 1 6 11, .lower 1 6 11, .upper 1 6 12, .lower 1 6 12, .upper 1 6 13, .lower 1 6 13, .upper 1 6 14,
  .lower 1 6 14, .upper 1 6 15, .lower 1 6 15, .upper 1 7 8, .lower 1 7 8, .upper 1 7 9, .lower 1 7 9, .upper 1 7 10,
  .lower 1 7 10, .upper 1 7 11, .lower 1 7 11, .upper 1 7 12, .lower 1 7 12, .upper 1 7 13, .lower 1 7 13, .upper 1 7 14,
  .lower 1 7 14, .upper 1 7 15, .lower 1 7 15, .upper 1 8 9, .lower 1 8 9, .upper 1 8 10, .lower 1 8 10, .upper 1 8 11,
  .lower 1 8 11, .upper 1 8 12, .lower 1 8 12, .upper 1 8 13, .lower 1 8 13, .upper 1 8 14, .lower 1 8 14, .upper 1 8 15,
  .lower 1 8 15, .upper 1 9 10, .lower 1 9 10, .upper 1 9 11, .lower 1 9 11, .upper 1 9 12, .lower 1 9 12, .upper 1 9 13,
  .lower 1 9 13, .upper 1 9 14, .lower 1 9 14, .upper 1 9 15, .lower 1 9 15, .upper 1 10 11, .lower 1 10 11, .upper 1 10 12,
  .lower 1 10 12, .upper 1 10 13, .lower 1 10 13, .upper 1 10 14, .lower 1 10 14, .upper 1 10 15, .lower 1 10 15, .upper 1 11 12,
  .lower 1 11 12, .upper 1 11 13, .lower 1 11 13, .upper 1 11 14, .lower 1 11 14, .upper 1 11 15, .lower 1 11 15, .upper 1 12 13,
  .lower 1 12 13, .upper 1 12 14, .lower 1 12 14, .upper 1 12 15, .lower 1 12 15, .upper 1 13 14, .lower 1 13 14, .upper 1 13 15,
  .lower 1 13 15, .upper 1 14 15, .lower 1 14 15, .upper 2 4 5, .lower 2 4 5, .upper 2 4 6, .lower 2 4 6, .upper 2 4 7,
  .lower 2 4 7, .upper 2 4 8, .lower 2 4 8, .upper 2 4 9, .lower 2 4 9, .upper 2 4 10, .lower 2 4 10, .upper 2 4 11,
  .lower 2 4 11, .upper 2 4 12, .lower 2 4 12, .upper 2 4 13, .lower 2 4 13, .upper 2 4 14, .lower 2 4 14, .upper 2 4 15,
  .lower 2 4 15, .upper 2 5 6, .lower 2 5 6, .upper 2 5 7, .lower 2 5 7, .upper 2 5 8, .lower 2 5 8, .upper 2 5 9,
  .lower 2 5 9, .upper 2 5 10, .lower 2 5 10, .upper 2 5 11, .lower 2 5 11, .upper 2 5 12, .lower 2 5 12, .upper 2 5 13,
  .lower 2 5 13, .upper 2 5 14, .lower 2 5 14, .upper 2 5 15, .lower 2 5 15, .upper 2 6 7, .lower 2 6 7, .upper 2 6 8,
  .lower 2 6 8, .upper 2 6 9, .lower 2 6 9, .upper 2 6 10, .lower 2 6 10, .upper 2 6 11, .lower 2 6 11, .upper 2 6 12,
  .lower 2 6 12, .upper 2 6 13, .lower 2 6 13, .upper 2 6 14, .lower 2 6 14, .upper 2 6 15, .lower 2 6 15, .upper 2 7 8,
  .lower 2 7 8, .upper 2 7 9, .lower 2 7 9, .upper 2 7 10, .lower 2 7 10, .upper 2 7 11, .lower 2 7 11, .upper 2 7 12,
  .lower 2 7 12, .upper 2 7 13, .lower 2 7 13, .upper 2 7 14, .lower 2 7 14, .upper 2 7 15, .lower 2 7 15, .upper 2 8 9,
  .lower 2 8 9, .upper 2 8 10, .lower 2 8 10, .upper 2 8 11, .lower 2 8 11, .upper 2 8 12, .lower 2 8 12, .upper 2 8 13,
  .lower 2 8 13, .upper 2 8 14, .lower 2 8 14, .upper 2 8 15, .lower 2 8 15, .upper 2 9 10, .lower 2 9 10, .upper 2 9 11,
  .lower 2 9 11, .upper 2 9 12, .lower 2 9 12, .upper 2 9 13, .lower 2 9 13, .upper 2 9 14, .lower 2 9 14, .upper 2 9 15,
  .lower 2 9 15, .upper 2 10 11, .lower 2 10 11, .upper 2 10 12, .lower 2 10 12, .upper 2 10 13, .lower 2 10 13, .upper 2 10 14,
  .lower 2 10 14, .upper 2 10 15, .lower 2 10 15, .upper 2 11 12, .lower 2 11 12, .upper 2 11 13, .lower 2 11 13, .upper 2 11 14,
  .lower 2 11 14, .upper 2 11 15, .lower 2 11 15, .upper 2 12 13, .lower 2 12 13, .upper 2 12 14, .lower 2 12 14, .upper 2 12 15,
  .lower 2 12 15, .upper 2 13 14, .lower 2 13 14, .upper 2 13 15, .lower 2 13 15, .upper 2 14 15, .lower 2 14 15, .upper 3 5 6,
  .lower 3 5 6, .upper 3 5 7, .lower 3 5 7, .upper 3 5 8, .lower 3 5 8, .upper 3 5 9, .lower 3 5 9, .upper 3 5 10,
  .lower 3 5 10, .upper 3 5 11, .lower 3 5 11, .upper 3 5 12, .lower 3 5 12, .upper 3 5 13, .lower 3 5 13, .upper 3 5 14,
  .lower 3 5 14, .upper 3 5 15, .lower 3 5 15, .upper 3 6 7, .lower 3 6 7, .upper 3 6 8, .lower 3 6 8, .upper 3 6 9,
  .lower 3 6 9, .upper 3 6 10, .lower 3 6 10, .upper 3 6 11, .lower 3 6 11, .upper 3 6 12, .lower 3 6 12, .upper 3 6 13,
  .lower 3 6 13, .upper 3 6 14, .lower 3 6 14, .upper 3 6 15, .lower 3 6 15, .upper 3 7 8, .lower 3 7 8, .upper 3 7 9,
  .lower 3 7 9, .upper 3 7 10, .lower 3 7 10, .upper 3 7 11, .lower 3 7 11, .upper 3 7 12, .lower 3 7 12, .upper 3 7 13,
  .lower 3 7 13, .upper 3 7 14, .lower 3 7 14, .upper 3 7 15, .lower 3 7 15, .upper 3 8 9, .lower 3 8 9, .upper 3 8 10,
  .lower 3 8 10, .upper 3 8 11, .lower 3 8 11, .upper 3 8 12, .lower 3 8 12, .upper 3 8 13, .lower 3 8 13, .upper 3 8 14,
  .lower 3 8 14, .upper 3 8 15, .lower 3 8 15, .upper 3 9 10, .lower 3 9 10, .upper 3 9 11, .lower 3 9 11, .upper 3 9 12,
  .lower 3 9 12, .upper 3 9 13, .lower 3 9 13, .upper 3 9 14, .lower 3 9 14, .upper 3 9 15, .lower 3 9 15, .upper 3 10 11,
  .lower 3 10 11, .upper 3 10 12, .lower 3 10 12, .upper 3 10 13, .lower 3 10 13, .upper 3 10 14, .lower 3 10 14, .upper 3 10 15,
  .lower 3 10 15, .upper 3 11 12, .lower 3 11 12, .upper 3 11 13, .lower 3 11 13, .upper 3 11 14, .lower 3 11 14, .upper 3 11 15,
  .lower 3 11 15, .upper 3 12 13, .lower 3 12 13, .upper 3 12 14, .lower 3 12 14, .upper 3 12 15, .lower 3 12 15, .upper 3 13 14,
  .lower 3 13 14, .upper 3 13 15, .lower 3 13 15, .upper 3 14 15, .lower 3 14 15, .upper 4 6 7, .lower 4 6 7, .upper 4 6 8,
  .lower 4 6 8, .upper 4 6 9, .lower 4 6 9, .upper 4 6 10, .lower 4 6 10, .upper 4 6 11, .lower 4 6 11, .upper 4 6 12,
  .lower 4 6 12, .upper 4 6 13, .lower 4 6 13, .upper 4 6 14, .lower 4 6 14, .upper 4 6 15, .lower 4 6 15, .upper 4 7 8,
  .lower 4 7 8, .upper 4 7 9, .lower 4 7 9, .upper 4 7 10, .lower 4 7 10, .upper 4 7 11, .lower 4 7 11, .upper 4 7 12,
  .lower 4 7 12, .upper 4 7 13, .lower 4 7 13, .upper 4 7 14, .lower 4 7 14, .upper 4 7 15, .lower 4 7 15, .upper 4 8 9,
  .lower 4 8 9, .upper 4 8 10, .lower 4 8 10, .upper 4 8 11, .lower 4 8 11, .upper 4 8 12, .lower 4 8 12, .upper 4 8 13,
  .lower 4 8 13, .upper 4 8 14, .lower 4 8 14, .upper 4 8 15, .lower 4 8 15, .upper 4 9 10, .lower 4 9 10, .upper 4 9 11,
  .lower 4 9 11, .upper 4 9 12, .lower 4 9 12, .upper 4 9 13, .lower 4 9 13, .upper 4 9 14, .lower 4 9 14, .upper 4 9 15,
  .lower 4 9 15, .upper 4 10 11, .lower 4 10 11, .upper 4 10 12, .lower 4 10 12, .upper 4 10 13, .lower 4 10 13, .upper 4 10 14,
  .lower 4 10 14, .upper 4 10 15, .lower 4 10 15, .upper 4 11 12, .lower 4 11 12, .upper 4 11 13, .lower 4 11 13, .upper 4 11 14,
  .lower 4 11 14, .upper 4 11 15, .lower 4 11 15, .upper 4 12 13, .lower 4 12 13, .upper 4 12 14, .lower 4 12 14, .upper 4 12 15,
  .lower 4 12 15, .upper 4 13 14, .lower 4 13 14, .upper 4 13 15, .lower 4 13 15, .upper 4 14 15, .lower 4 14 15, .upper 5 7 8,
  .lower 5 7 8, .upper 5 7 9, .lower 5 7 9, .upper 5 7 10, .lower 5 7 10, .upper 5 7 11, .lower 5 7 11, .upper 5 7 12,
  .lower 5 7 12, .upper 5 7 13, .lower 5 7 13, .upper 5 7 14, .lower 5 7 14, .upper 5 7 15, .lower 5 7 15, .upper 5 8 9,
  .lower 5 8 9, .upper 5 8 10, .lower 5 8 10, .upper 5 8 11, .lower 5 8 11, .upper 5 8 12, .lower 5 8 12, .upper 5 8 13,
  .lower 5 8 13, .upper 5 8 14, .lower 5 8 14, .upper 5 8 15, .lower 5 8 15, .upper 5 9 10, .lower 5 9 10, .upper 5 9 11,
  .lower 5 9 11, .upper 5 9 12, .lower 5 9 12, .upper 5 9 13, .lower 5 9 13, .upper 5 9 14, .lower 5 9 14, .upper 5 9 15,
  .lower 5 9 15, .upper 5 10 11, .lower 5 10 11, .upper 5 10 12, .lower 5 10 12, .upper 5 10 13, .lower 5 10 13, .upper 5 10 14,
  .lower 5 10 14, .upper 5 10 15, .lower 5 10 15, .upper 5 11 12, .lower 5 11 12, .upper 5 11 13, .lower 5 11 13, .upper 5 11 14,
  .lower 5 11 14, .upper 5 11 15, .lower 5 11 15, .upper 5 12 13, .lower 5 12 13, .upper 5 12 14, .lower 5 12 14, .upper 5 12 15,
  .lower 5 12 15, .upper 5 13 14, .lower 5 13 14, .upper 5 13 15, .lower 5 13 15, .upper 5 14 15, .lower 5 14 15, .upper 6 8 9,
  .lower 6 8 9, .upper 6 8 10, .lower 6 8 10, .upper 6 8 11, .lower 6 8 11, .upper 6 8 12, .lower 6 8 12, .upper 6 8 13,
  .lower 6 8 13, .upper 6 8 14, .lower 6 8 14, .upper 6 8 15, .lower 6 8 15, .upper 6 9 10, .lower 6 9 10, .upper 6 9 11,
  .lower 6 9 11, .upper 6 9 12, .lower 6 9 12, .upper 6 9 13, .lower 6 9 13, .upper 6 9 14, .lower 6 9 14, .upper 6 9 15,
  .lower 6 9 15, .upper 6 10 11, .lower 6 10 11, .upper 6 10 12, .lower 6 10 12, .upper 6 10 13, .lower 6 10 13, .upper 6 10 14,
  .lower 6 10 14, .upper 6 10 15, .lower 6 10 15, .upper 6 11 12, .lower 6 11 12, .upper 6 11 13, .lower 6 11 13, .upper 6 11 14,
  .lower 6 11 14, .upper 6 11 15, .lower 6 11 15, .upper 6 12 13, .lower 6 12 13, .upper 6 12 14, .lower 6 12 14, .upper 6 12 15,
  .lower 6 12 15, .upper 6 13 14, .lower 6 13 14, .upper 6 13 15, .lower 6 13 15, .upper 6 14 15, .lower 6 14 15, .upper 7 9 10,
  .lower 7 9 10, .upper 7 9 11, .lower 7 9 11, .upper 7 9 12, .lower 7 9 12, .upper 7 9 13, .lower 7 9 13, .upper 7 9 14,
  .lower 7 9 14, .upper 7 9 15, .lower 7 9 15, .upper 7 10 11, .lower 7 10 11, .upper 7 10 12, .lower 7 10 12, .upper 7 10 13,
  .lower 7 10 13, .upper 7 10 14, .lower 7 10 14, .upper 7 10 15, .lower 7 10 15, .upper 7 11 12, .lower 7 11 12, .upper 7 11 13,
  .lower 7 11 13, .upper 7 11 14, .lower 7 11 14, .upper 7 11 15, .lower 7 11 15, .upper 7 12 13, .lower 7 12 13, .upper 7 12 14,
  .lower 7 12 14, .upper 7 12 15, .lower 7 12 15, .upper 7 13 14, .lower 7 13 14, .upper 7 13 15, .lower 7 13 15, .upper 7 14 15,
  .lower 7 14 15, .upper 8 10 11, .lower 8 10 11, .upper 8 10 12, .lower 8 10 12, .upper 8 10 13, .lower 8 10 13, .upper 8 10 14,
  .lower 8 10 14, .upper 8 10 15, .lower 8 10 15, .upper 8 11 12, .lower 8 11 12, .upper 8 11 13, .lower 8 11 13, .upper 8 11 14,
  .lower 8 11 14, .upper 8 11 15, .lower 8 11 15, .upper 8 12 13, .lower 8 12 13, .upper 8 12 14, .lower 8 12 14, .upper 8 12 15,
  .lower 8 12 15, .upper 8 13 14, .lower 8 13 14, .upper 8 13 15, .lower 8 13 15, .upper 8 14 15, .lower 8 14 15, .upper 9 11 12,
  .lower 9 11 12, .upper 9 11 13, .lower 9 11 13, .upper 9 11 14, .lower 9 11 14, .upper 9 11 15, .lower 9 11 15, .upper 9 12 13,
  .lower 9 12 13, .upper 9 12 14, .lower 9 12 14, .upper 9 12 15, .lower 9 12 15, .upper 9 13 14, .lower 9 13 14, .upper 9 13 15,
  .lower 9 13 15, .upper 9 14 15, .lower 9 14 15, .upper 10 12 13, .lower 10 12 13, .upper 10 12 14, .lower 10 12 14, .upper 10 12 15,
  .lower 10 12 15, .upper 10 13 14, .lower 10 13 14, .upper 10 13 15, .lower 10 13 15, .upper 10 14 15, .lower 10 14 15, .upper 11 13 14,
  .lower 11 13 14, .upper 11 13 15, .lower 11 13 15, .upper 11 14 15, .lower 11 14 15, .upper 12 14 15, .lower 12 14 15, .endpoint 0 3,
  .five 0 3 4, .five 0 3 5, .five 0 3 6, .five 0 3 7, .five 0 3 8, .five 0 3 9, .five 0 3 10, .five 0 3 11,
  .five 0 3 12, .five 0 3 13, .five 0 3 14, .five 0 3 15, .endpoint 0 4, .five 0 4 5, .five 0 4 6, .five 0 4 7,
  .five 0 4 8, .five 0 4 9, .five 0 4 10, .five 0 4 11, .five 0 4 12, .five 0 4 13, .five 0 4 14, .five 0 4 15,
  .endpoint 0 5, .five 0 5 6, .five 0 5 7, .five 0 5 8, .five 0 5 9, .five 0 5 10, .five 0 5 11, .five 0 5 12,
  .five 0 5 13, .five 0 5 14, .five 0 5 15, .endpoint 0 6, .five 0 6 7, .five 0 6 8, .five 0 6 9, .five 0 6 10,
  .five 0 6 11, .five 0 6 12, .five 0 6 13, .five 0 6 14, .five 0 6 15, .endpoint 0 7, .five 0 7 8, .five 0 7 9,
  .five 0 7 10, .five 0 7 11, .five 0 7 12, .five 0 7 13, .five 0 7 14, .five 0 7 15, .endpoint 0 8, .five 0 8 9,
  .five 0 8 10, .five 0 8 11, .five 0 8 12, .five 0 8 13, .five 0 8 14, .five 0 8 15, .endpoint 0 9, .five 0 9 10,
  .five 0 9 11, .five 0 9 12, .five 0 9 13, .five 0 9 14, .five 0 9 15, .endpoint 0 10, .five 0 10 11, .five 0 10 12,
  .five 0 10 13, .five 0 10 14, .five 0 10 15, .endpoint 0 11, .five 0 11 12, .five 0 11 13, .five 0 11 14, .five 0 11 15,
  .endpoint 0 12, .five 0 12 13, .five 0 12 14, .five 0 12 15, .endpoint 0 13, .five 0 13 14, .five 0 13 15, .endpoint 0 14,
  .five 0 14 15, .endpoint 0 15, .endpoint 1 4, .five 1 4 5, .five 1 4 6, .five 1 4 7, .five 1 4 8, .five 1 4 9,
  .five 1 4 10, .five 1 4 11, .five 1 4 12, .five 1 4 13, .five 1 4 14, .five 1 4 15, .endpoint 1 5, .five 1 5 6,
  .five 1 5 7, .five 1 5 8, .five 1 5 9, .five 1 5 10, .five 1 5 11, .five 1 5 12, .five 1 5 13, .five 1 5 14,
  .five 1 5 15, .endpoint 1 6, .five 1 6 7, .five 1 6 8, .five 1 6 9, .five 1 6 10, .five 1 6 11, .five 1 6 12,
  .five 1 6 13, .five 1 6 14, .five 1 6 15, .endpoint 1 7, .five 1 7 8, .five 1 7 9, .five 1 7 10, .five 1 7 11,
  .five 1 7 12, .five 1 7 13, .five 1 7 14, .five 1 7 15, .endpoint 1 8, .five 1 8 9, .five 1 8 10, .five 1 8 11,
  .five 1 8 12, .five 1 8 13, .five 1 8 14, .five 1 8 15, .endpoint 1 9, .five 1 9 10, .five 1 9 11, .five 1 9 12,
  .five 1 9 13, .five 1 9 14, .five 1 9 15, .endpoint 1 10, .five 1 10 11, .five 1 10 12, .five 1 10 13, .five 1 10 14,
  .five 1 10 15, .endpoint 1 11, .five 1 11 12, .five 1 11 13, .five 1 11 14, .five 1 11 15, .endpoint 1 12, .five 1 12 13,
  .five 1 12 14, .five 1 12 15, .endpoint 1 13, .five 1 13 14, .five 1 13 15, .endpoint 1 14, .five 1 14 15, .endpoint 1 15,
  .endpoint 2 5, .five 2 5 6, .five 2 5 7, .five 2 5 8, .five 2 5 9, .five 2 5 10, .five 2 5 11, .five 2 5 12,
  .five 2 5 13, .five 2 5 14, .five 2 5 15, .endpoint 2 6, .five 2 6 7, .five 2 6 8, .five 2 6 9, .five 2 6 10,
  .five 2 6 11, .five 2 6 12, .five 2 6 13, .five 2 6 14, .five 2 6 15, .endpoint 2 7, .five 2 7 8, .five 2 7 9,
  .five 2 7 10, .five 2 7 11, .five 2 7 12, .five 2 7 13, .five 2 7 14, .five 2 7 15, .endpoint 2 8, .five 2 8 9,
  .five 2 8 10, .five 2 8 11, .five 2 8 12, .five 2 8 13, .five 2 8 14, .five 2 8 15, .endpoint 2 9, .five 2 9 10,
  .five 2 9 11, .five 2 9 12, .five 2 9 13, .five 2 9 14, .five 2 9 15, .endpoint 2 10, .five 2 10 11, .five 2 10 12,
  .five 2 10 13, .five 2 10 14, .five 2 10 15, .endpoint 2 11, .five 2 11 12, .five 2 11 13, .five 2 11 14, .five 2 11 15,
  .endpoint 2 12, .five 2 12 13, .five 2 12 14, .five 2 12 15, .endpoint 2 13, .five 2 13 14, .five 2 13 15, .endpoint 2 14,
  .five 2 14 15, .endpoint 2 15, .endpoint 3 6, .five 3 6 7, .five 3 6 8, .five 3 6 9, .five 3 6 10, .five 3 6 11,
  .five 3 6 12, .five 3 6 13, .five 3 6 14, .five 3 6 15, .endpoint 3 7, .five 3 7 8, .five 3 7 9, .five 3 7 10,
  .five 3 7 11, .five 3 7 12, .five 3 7 13, .five 3 7 14, .five 3 7 15, .endpoint 3 8, .five 3 8 9, .five 3 8 10,
  .five 3 8 11, .five 3 8 12, .five 3 8 13, .five 3 8 14, .five 3 8 15, .endpoint 3 9, .five 3 9 10, .five 3 9 11,
  .five 3 9 12, .five 3 9 13, .five 3 9 14, .five 3 9 15, .endpoint 3 10, .five 3 10 11, .five 3 10 12, .five 3 10 13,
  .five 3 10 14, .five 3 10 15, .endpoint 3 11, .five 3 11 12, .five 3 11 13, .five 3 11 14, .five 3 11 15, .endpoint 3 12,
  .five 3 12 13, .five 3 12 14, .five 3 12 15, .endpoint 3 13, .five 3 13 14, .five 3 13 15, .endpoint 3 14, .five 3 14 15,
  .endpoint 3 15, .endpoint 4 7, .five 4 7 8, .five 4 7 9, .five 4 7 10, .five 4 7 11, .five 4 7 12, .five 4 7 13,
  .five 4 7 14, .five 4 7 15, .endpoint 4 8, .five 4 8 9, .five 4 8 10, .five 4 8 11, .five 4 8 12, .five 4 8 13,
  .five 4 8 14, .five 4 8 15, .endpoint 4 9, .five 4 9 10, .five 4 9 11, .five 4 9 12, .five 4 9 13, .five 4 9 14,
  .five 4 9 15, .endpoint 4 10, .five 4 10 11, .five 4 10 12, .five 4 10 13, .five 4 10 14, .five 4 10 15, .endpoint 4 11,
  .five 4 11 12, .five 4 11 13, .five 4 11 14, .five 4 11 15, .endpoint 4 12, .five 4 12 13, .five 4 12 14, .five 4 12 15,
  .endpoint 4 13, .five 4 13 14, .five 4 13 15, .endpoint 4 14, .five 4 14 15, .endpoint 4 15, .endpoint 5 8, .five 5 8 9,
  .five 5 8 10, .five 5 8 11, .five 5 8 12, .five 5 8 13, .five 5 8 14, .five 5 8 15, .endpoint 5 9, .five 5 9 10,
  .five 5 9 11, .five 5 9 12, .five 5 9 13, .five 5 9 14, .five 5 9 15, .endpoint 5 10, .five 5 10 11, .five 5 10 12,
  .five 5 10 13, .five 5 10 14, .five 5 10 15, .endpoint 5 11, .five 5 11 12, .five 5 11 13, .five 5 11 14, .five 5 11 15,
  .endpoint 5 12, .five 5 12 13, .five 5 12 14, .five 5 12 15, .endpoint 5 13, .five 5 13 14, .five 5 13 15, .endpoint 5 14,
  .five 5 14 15, .endpoint 5 15, .endpoint 6 9, .five 6 9 10, .five 6 9 11, .five 6 9 12, .five 6 9 13, .five 6 9 14,
  .five 6 9 15, .endpoint 6 10, .five 6 10 11, .five 6 10 12, .five 6 10 13, .five 6 10 14, .five 6 10 15, .endpoint 6 11,
  .five 6 11 12, .five 6 11 13, .five 6 11 14, .five 6 11 15, .endpoint 6 12, .five 6 12 13, .five 6 12 14, .five 6 12 15,
  .endpoint 6 13, .five 6 13 14, .five 6 13 15, .endpoint 6 14, .five 6 14 15, .endpoint 6 15, .endpoint 7 10, .five 7 10 11,
  .five 7 10 12, .five 7 10 13, .five 7 10 14, .five 7 10 15, .endpoint 7 11, .five 7 11 12, .five 7 11 13, .five 7 11 14,
  .five 7 11 15, .endpoint 7 12, .five 7 12 13, .five 7 12 14, .five 7 12 15, .endpoint 7 13, .five 7 13 14, .five 7 13 15,
  .endpoint 7 14, .five 7 14 15, .endpoint 7 15, .endpoint 8 11, .five 8 11 12, .five 8 11 13, .five 8 11 14, .five 8 11 15,
  .endpoint 8 12, .five 8 12 13, .five 8 12 14, .five 8 12 15, .endpoint 8 13, .five 8 13 14, .five 8 13 15, .endpoint 8 14,
  .five 8 14 15, .endpoint 8 15, .endpoint 9 12, .five 9 12 13, .five 9 12 14, .five 9 12 15, .endpoint 9 13, .five 9 13 14,
  .five 9 13 15, .endpoint 9 14, .five 9 14 15, .endpoint 9 15, .endpoint 10 13, .five 10 13 14, .five 10 13 15, .endpoint 10 14,
  .five 10 14 15, .endpoint 10 15, .endpoint 11 14, .five 11 14 15, .endpoint 11 15, .endpoint 12 15]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem readIndex (x : Atom) (hx : x.OK = true) :
    entries[x.index]? = some x := by
  change tabRead x = some x
  cases x with
  | unused => exact (tabRead_eq_fastTab _).trans rfl
  | orient a b c => exact orientCompactOriginal a b c hx
  | upper a b c => exact upperCompactOriginal a b c hx
  | lower a b c => exact lowerCompactOriginal a b c hx
  | endpoint a d => exact endpointCompactOriginal a d hx
  | five a b c => exact fiveCompactOriginal a b c hx

noncomputable def Atom.value (h : Table) (x : Atom) : Bool := by
  classical
  exact match x with
    | .unused => false
    | .orient a b c => h a b c
    | .upper a c d => decide (Quad h true a c d)
    | .lower a c d => decide (Quad h false a c d)
    | .endpoint a d => decide (∃ c : Point, Quad h true a c d)
    | .five a d e => decide (Five h false a d e)

noncomputable def valuation (h : Table) (i : Nat) : Bool :=
  (entries[i]?.getD .unused).value h

theorem lookup_value (h : Table) {x : Atom} (hx : x.OK = true) :
    valuation h x.index = x.value h := by
  simp [valuation, readIndex x hx]

end OMA.E107ReachCNF


namespace OMA.E107ReachCNF
open OMA.E107ReachBridge
open Fleet107

private inductive Row where
  | packet (a b c d : Point) («omit» : Fin 4) (s : Bool)
  | start (a b c d : Point) (s : Bool)
  | flag (a c d : Point) (s : Bool)
  | turn (a c d : Point) (s : Bool)
  | extend (a c d e : Point) (s : Bool)
  | avoid (a d e b : Point)
  | stop (a d e f : Point)
  | central (i : Fin 4)

private abbrev Lit := Atom × Bool
private def chainAtom (s : Bool) (a c d : Point) : Atom :=
  if s then .upper a c d else .lower a c d

private def Row.lits : Row → List Lit
  | .packet a b c d «omit» s =>
    let x := Atom.orient a b c
    let y := Atom.orient a b d
    let z := Atom.orient a c d
    let w := Atom.orient b c d
    match «omit».val with
    | 0 => [(y,s),(z,!s),(w,s)]
    | 1 => [(x,s),(z,!s),(w,s)]
    | 2 => [(x,s),(y,!s),(w,s)]
    | _ => [(x,s),(y,!s),(z,s)]
  | .start a b c d s =>
    [(.orient a b c,!s),(.orient b c d,!s),(chainAtom s a c d,true)]
  | .flag a c d s => [(chainAtom s a c d,false),(.endpoint a d,s)]
  | .turn a c d s => [(chainAtom s a c d,false),(.orient a c d,s)]
  | .extend a c d e true => [(.upper a c d,false),(.orient c d e,false)]
  | .extend a c d e false => [(.lower a c d,false),(.orient c d e,true),(.five a d e,true)]
  | .avoid a d e b => [(.five a d e,false),(.orient a b e,false)]
  | .stop a d e f => [(.five a d e,false),(.orient d e f,true)]
  | .central i => match i.val with
    | 0 => [(.orient 6 7 8,true)]
    | 1 => [(.orient 6 7 9,true)]
    | 2 => [(.orient 6 8 9,false)]
    | _ => [(.orient 7 8 9,false)]

private def Row.ready : Row → Bool
  | .packet a b c d _ _ | .start a b c d _ => decide (a < b ∧ b < c ∧ c < d)
  | .extend _ _ d e _ => decide (d < e)
  | .avoid a _ e b => decide (a < b ∧ b < e)
  | .stop _ _ e f => decide (e < f)
  | _ => true

private def Satisfied (h : Table) : List Lit → Prop
  | [] => False
  | (x,b) :: xs => x.value h = b ∨ Satisfied h xs

private theorem row_satisfied (h : Table) (L : RowLaws h) (r : Row)
    (hr : r.ready = true) : Satisfied h r.lits := by
  classical
  cases r with
  | packet a b c d «omit» s =>
    obtain ⟨ab,bc,cd⟩ : a < b ∧ b < c ∧ c < d := of_decide_eq_true hr
    obtain ⟨w₀,w₁,w₂,w₃⟩ := L.packet ab bc cd
    fin_cases «omit» <;> cases s <;>
      simp [Row.lits, Satisfied, Atom.value] <;>
      first | exact w₀.1 | exact w₀.2 | exact w₁.1 | exact w₁.2 |
            exact w₂.1 | exact w₂.2 | exact w₃.1 | exact w₃.2
  | start a b c d s =>
    obtain ⟨ab,bc,cd⟩ : a < b ∧ b < c ∧ c < d := of_decide_eq_true hr
    have hu := L.uIntro ab bc cd
    have hv := L.vIntro ab bc cd
    cases s <;> cases e₁ : h a b c <;> cases e₂ : h b c d <;>
      simp_all [Row.lits, chainAtom, Satisfied, Atom.value]
  | flag a c d s =>
    have u := L.uFlag (a:=a) (c:=c) (d:=d)
    have v := L.vNoFlag (a:=a) (c:=c) (d:=d)
    cases s <;> simp [Row.lits, chainAtom, Satisfied, Atom.value] <;> tauto
  | turn a c d s =>
    have u := L.uTurn (a:=a) (c:=c) (d:=d)
    have v := L.vTurn (a:=a) (c:=c) (d:=d)
    cases s <;> simp [Row.lits, chainAtom, Satisfied, Atom.value] <;> tauto
  | extend a c d e s =>
    have de : d < e := of_decide_eq_true hr
    have u := L.uStop (a:=a) (c:=c) (d:=d) (e:=e)
    have v := L.vGrow (a:=a) (c:=c) (d:=d) (e:=e)
    cases s <;> cases e₁ : h c d e <;> (simp_all [Row.lits, Satisfied, Atom.value]; try tauto)
  | avoid a d e b =>
    obtain ⟨ab,be⟩ : a < b ∧ b < e := of_decide_eq_true hr
    have z := L.zNoTurn (d:=d) (a:=a) (b:=b) (e:=e)
    simp [Row.lits, Satisfied, Atom.value]
    tauto
  | stop a d e f =>
    have ef : e < f := of_decide_eq_true hr
    have z := L.zStop (a:=a) (d:=d) (e:=e) (f:=f)
    simp [Row.lits, Satisfied, Atom.value]
    tauto
  | central i =>
    obtain ⟨p,q,r,s⟩ := L.central
    fin_cases i <;> simp [Row.lits, Satisfied, Atom.value, p, q, r, s]

private def points := List.finRange 16
private def afterP (a : Point) := points.filter (fun b => decide (a < b))
private def gap (a : Point) (k : Nat) := points.filter (fun b => decide (a.val+k ≤ b.val))

private def quadRows : List Row :=
  points.flatMap fun a => (afterP a).flatMap fun b => (afterP b).flatMap fun c =>
    (afterP c).flatMap fun d =>
      ((List.finRange 4).flatMap fun i => [Row.packet a b c d i false, .packet a b c d i true]) ++
        [.start a b c d true, .start a b c d false]

private def chainRows : List Row :=
  points.flatMap fun a => (gap a 2).flatMap fun c => (afterP c).flatMap fun d =>
    [Row.flag a c d true, .flag a c d false, .turn a c d true, .turn a c d false] ++
      ((afterP d).flatMap fun e => [.extend a c d e true, .extend a c d e false])

private def fiveRows : List Row :=
  points.flatMap fun a => (gap a 3).flatMap fun d => (afterP d).flatMap fun e =>
    ((points.filter (fun b => decide (a < b ∧ b < e))).map fun b => Row.avoid a d e b) ++
      ((afterP e).map fun f => Row.stop a d e f)

private def rows : List Row :=
  ((quadRows ++ chainRows) ++ fiveRows) ++ (List.finRange 4).map Row.central

private def Row.bounds : Row → Prop
  | .packet a b c d _ _ | .start a b c d _ => a < b ∧ b < c ∧ c < d
  | .flag a c d _ | .turn a c d _ => a.val + 2 ≤ c.val ∧ c < d
  | .extend a c d e _ => a.val + 2 ≤ c.val ∧ c < d ∧ d < e
  | .avoid a d e b => a.val + 3 ≤ d.val ∧ d < e ∧ a < b ∧ b < e
  | .stop a d e f => a.val + 3 ≤ d.val ∧ d < e ∧ e < f
  | .central _ => True

private theorem row_ok (r : Row) (hb : r.bounds) :
    (r.ready && r.lits.all (fun p => p.1.OK)) = true := by
  cases r with
  | packet a b c d i s =>
    change a < b ∧ b < c ∧ c < d at hb
    simp only [Row.ready, Row.lits]
    split <;> simp [Atom.OK, List.all] <;> simp only [Fin.lt_def] at * <;> (repeat' constructor) <;> omega
  | start a b c d s =>
    change a < b ∧ b < c ∧ c < d at hb
    cases s <;> simp [Row.ready, Row.lits, chainAtom, Atom.OK, List.all] <;> simp only [Fin.lt_def] at * <;> (repeat' constructor) <;> omega
  | flag a c d s =>
    change a.val + 2 ≤ c.val ∧ c < d at hb
    cases s <;> simp [Row.ready, Row.lits, chainAtom, Atom.OK, List.all] <;> simp only [Fin.lt_def] at * <;> (repeat' constructor) <;> omega
  | turn a c d s =>
    change a.val + 2 ≤ c.val ∧ c < d at hb
    cases s <;> simp [Row.ready, Row.lits, chainAtom, Atom.OK, List.all] <;> simp only [Fin.lt_def] at * <;> (repeat' constructor) <;> omega
  | extend a c d e s =>
    change a.val + 2 ≤ c.val ∧ c < d ∧ d < e at hb
    cases s <;> (simp [Row.ready, Row.lits, Atom.OK, List.all]; simp only [Fin.lt_def] at *; (repeat' constructor) <;> omega)
  | avoid a d e b =>
    change a.val + 3 ≤ d.val ∧ d < e ∧ a < b ∧ b < e at hb
    simp [Row.ready, Row.lits, Atom.OK, List.all]; simp only [Fin.lt_def] at *; (repeat' constructor) <;> omega
  | stop a d e f =>
    change a.val + 3 ≤ d.val ∧ d < e ∧ e < f at hb
    simp [Row.ready, Row.lits, Atom.OK, List.all]; simp only [Fin.lt_def] at *; (repeat' constructor) <;> omega
  | central i =>
    exact (by decide +kernel : ∀ i : Fin 4, ((Row.central i).ready &&
      (Row.central i).lits.all (fun p => p.1.OK)) = true) i

private theorem from_after {a b : Point} (h : b ∈ afterP a) : a < b :=
  of_decide_eq_true (List.mem_filter.mp h).2

private theorem from_gap {a b : Point} {k : Nat} (h : b ∈ gap a k) : a.val+k ≤ b.val :=
  of_decide_eq_true (List.mem_filter.mp h).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem rows_checked :
    rows.all (fun r => r.ready && r.lits.all (fun p => p.1.OK)) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  apply row_ok r
  simp only [rows, quadRows, chainRows, fiveRows, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ((quad | chain) | five) | central
  · rcases quad with ⟨a, _, b, hb, c, hc, d, hd, rows⟩
    have valid := And.intro (from_after hb) (And.intro (from_after hc) (from_after hd))
    rcases rows with packet | start
    · rcases packet with ⟨i, _, rfl | rfl⟩ <;> exact valid
    · rcases start with rfl | rfl <;> exact valid
  · rcases chain with ⟨a, _, c, hc, d, hd, rows⟩
    have valid := And.intro (from_gap hc) (from_after hd)
    rcases rows with fixed | extended
    · rcases fixed with rfl | rfl | rfl | rfl <;> exact valid
    · rcases extended with ⟨e, he, rfl | rfl⟩ <;>
        exact ⟨valid.1, valid.2, from_after he⟩
  · rcases five with ⟨a, _, d, hd, e, he, rows⟩
    rcases rows with avoided | stopped
    · rcases avoided with ⟨b, hb, rfl⟩
      have hab : a < b ∧ b < e := of_decide_eq_true (List.mem_filter.mp hb).2
      exact ⟨from_gap hd, from_after he, hab⟩
    · rcases stopped with ⟨f, hf, rfl⟩
      exact ⟨from_gap hd, from_after he, from_after hf⟩
  · rcases central with ⟨i, _, rfl⟩
    trivial

private def literalMask (x : Atom) (s : Bool) : Clause :=
  if s then ⟨2^x.index, 0⟩ else ⟨0, 2^x.index⟩

private def encode : List Lit → Clause
  | [] => ⟨0,0⟩
  | (x,s) :: rest => (literalMask x s).both (encode rest)

private theorem literal_hold (x : Atom) (b : Bool) (h : Table)
    (ok : x.OK = true) (hb : x.value h = b) :
    (literalMask x b).Holds (valuation h) := by
  have hv := (lookup_value h ok).trans hb
  cases b with
  | false => exact ⟨x.index, Or.inr ⟨by simp [literalMask], hv⟩⟩
  | true => exact ⟨x.index, Or.inl ⟨by simp [literalMask], hv⟩⟩

private theorem both_right {c d : Clause} {v} (hd : d.Holds v) : (c.both d).Holds v := by
  have eq : c.both d = d.both c := by
    cases c
    cases d
    simp [Clause.both, Nat.or_comm]
  rw [eq]
  exact Clause.holds_both_left c hd

private theorem encode_hold (h : Table) (xs : List Lit)
    (ok : xs.all (fun p => p.1.OK) = true) (sat : Satisfied h xs) :
    (encode xs).Holds (valuation h) := by
  induction xs with
  | nil => exact False.elim sat
  | cons p ps ih =>
    rcases p with ⟨x,b⟩
    have hx : x.OK = true ∧ ps.all (fun p => p.1.OK) = true := by
      simpa using ok
    rcases sat with hp | hp
    · exact Clause.holds_both_left _ (literal_hold x b h hx.1 hp)
    · exact both_right (ih hx.2 hp)

def base : Array Clause := (rows.map fun r => encode r.lits).toArray

def raw : Array (Array Nat) :=
  (rows.map fun r => (r.lits.map fun p => 2*p.1.index + (if p.2 then 0 else 1)).toArray).toArray

theorem valid_of_rows (h : Table) (L : RowLaws h) : Valid (valuation h) base := by
  intro c hc
  simp only [base, List.mem_toArray, List.mem_map] at hc
  obtain ⟨r,hr,rfl⟩ := hc
  have test := List.all_eq_true.mp rows_checked r hr
  have ok : r.ready = true ∧ r.lits.all (fun p => p.1.OK) = true := by simpa using test
  exact encode_hold h _ ok.2 (row_satisfied h L r ok.1)


theorem target_of_invalid_base (unsat : ∀ v, Valid v base → False) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  apply target_of_rows
  intro h L
  apply unsat (valuation h)
  intro c hc
  simp only [base, List.mem_toArray, List.mem_map] at hc
  obtain ⟨r,hr,rfl⟩ := hc
  have test := List.all_eq_true.mp rows_checked r hr
  have ok : r.ready = true ∧ r.lits.all (fun p => p.1.OK) = true := by simpa using test
  exact encode_hold h _ ok.2 (row_satisfied h L r ok.1)


private def selectedMask : Nat := 0x1e3fe3ffffff83403cd3c1000000fdfbf7efdfbf7efdfbf3efdf807cfcfcfcfcfcfcfcfcfcfcbc9c8cf88000000000007eff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfcfe7f3f9fc80000000000000007effbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfcffbfeffbfee00000fbbeefbbeffa7effbfeffbfeff0000007effdffbff7feffdffbff7feffdffbff7feffdffbff7fcffdff3ff7fef000fbdf7bef7defbff5feffdffbff7feffdff80087ef7dffbff7feffdffac087e0000000fdf000fdffdf000fdffdffdf000fdffdffdffdf000fdffdffdffdffdf0000007df7df7df7dffd7000fdffdffdffdffdffd70200007dffdffdffdffdffd7020fcf000800fdffdffdffdffd71f0feffc800000020000008007efc001000fdffefc001000fdffefff7e0008007efff7ffbffdf8000000fbf7dfbefdf7ffaf0004003f7ffbffdffefff5e0400004003f7ffbffdffefff5e040fcf8002001fbffdffefff7ffaf1f07f7ff2e0008006003f7ffbffdffebc7c1fdffcc7f6000000020000002000c0000008003000fdfc0008003000fdfff7f0002000c003f7ffdfff7f00000004001f7f7dfdf7ffd7c0008003000fdfff7ffdfff5f02000008003000fdfff7ffdfff5f0203f3f0002000c003f7ffdfff7ffd7c7c0fefff2f0002000c003f7ffdfff7ffd7c7c0fefff37fefc0008003000fdfff7ffdfff5f0f03fbffceffbffee0301cfbf0f0fcfffcfbfc3cff3fc77fdff7f7fdfffe14d4d5155cbfffefffbaebffd2aaaaa8aa828a8aa2aa0aa02ffffffffffffffcfffffffffeffffffffffffc011515455455500002efffffffffffffefffffffffcfffffffffffff219fdfb7ff7feaaa80d1f3fcffefff955501550263f8fffebfffffebffffffffcbffffffffffff219ffff7ff7fffffe831ffffffffffdfffd1ff8002777cdfcdff33ff05ffb2aa86223b8fffe3fffffe3ffffffffe3ffffffffffff059ddff7ff7ffffffa2fffffffffffffffd1ffb40e7f7fdffdfff3ffb7ffbaaa86809b3fcdfceff3fff35ffceffec6ffeec00741c7f061fdfb061fdff7ff069fdff7ff7ffc10777ddffdfff7ffe021fdff7ff7ffdfffc7fed021fdff7ff7ffcfffd7fef2aa1a020edfb7ff3ffdfffd7ffb3ffbf3ffbb000232ecfccffb7ffb1ffccbfec4bfee02ffff40000002000081ff001c1ff7ff001e1ff7fb7fec00505cd7ed7ff7ffa00081ff7ff7ffdfffc7fef001c1f37fb7ffc7ffd7fef2aa1a000c1f97fb3ffdfffd7fff3ffbf1ffbbc00202ccfccffb7ffb1ffecbfefcbfeef2ffffc00080a12f33fccbfcc5ff32ffb32ffb8cbffff0bffffc0000002000080a000080a02aa001c1f07fa7fec00505417c15f357f200080aa7fb7fedfffc7fe100081f07f37fcc7fcd5fe52aa1a00081f07f13fedffed7ff73ffbb3ffbbc0020280fc4ffb7ffb17fdcbfefcbfeef2fffff00080a02f13fecbfcc5ff72ffbf0ffbbcbffffcbffffe00080a12b12fccbfcc1ff32ffb32ffb8caffeecaffefd2bffffc26e93d0433f03c0e0311f0333ccf61c8f33f0300c0311f0311c03c0ccf33f0311c0361c0713d8723c0fc0f0300c0300c0300c0340c0300f0300c0301c4740f0311d03c0f01204034048311f0120c4761d8521c47334cfc0c0300c03c0c0300f0300c87c0c0b00e0300c8bc0c0b23f03c08020088a22882c088a229868288a229862388c00802008020088a0080280a02008022188e2380280a0280a0280c0300c0300c0300e0300c03c0c0300c0300c03c0c0300f03c0c0300c0300c0380c0300f03c0c4700f03c0f02008030080300d8600c0361f0200c0332ccf3380200a0280a0280c0300e0b00e0bc148b22ccf3348b32ccf33f0100501405014050000401004010040000c0300c0380c0300c0300c03c0c0300e0300c03c0c0300f03c0c0300e0300c03c0c0300f03c0c0302f03c0f00000030080300f0200c03c0f0200c0340d8761c4700d0741f03c0c0300e0302c03c088b02f03c088b22d8761f0322c8b23d8761f000080360d87c08cc20c0300c0300c03c0c0300d83c080300c8733ccc00c0310e4b61cce00c0320ccf33cce22c8922ccf33f136544501c02000038080000c0000c03c080000e0000c03c080300f03c080000c0000c03c080300f03c080300f03c0f00000030000300f0000c0340f0000c0340f03c004700f03c0f03c080200e0200c038080302e03c080322f03c0e0222c8321f03c0f000080300c83c0f002000000c0000c03c000300d036080300c87c0ccc00c0310e4b92e4a00c0312d8361f022208b22ccb32d87c04450100200e0200c0b2080300c872380300c8b21ccc00c0320ccf31cce0080300cc733f039608922ccf33ccf61f033300a02c0b33ccf33ccfc0d840080000e02000030000300f00000030000300f0000c03c0f02000030000300f0000c0380f0000c03c0f03c000000c0000c034000300d03c000100f0340f000040340f03c0f00008030080300e0200c0382f0200c0320c87c080300c83c0f03c000000c0380e0b82082000030000300c0000c0300e0000c0300d079200200c03c0e4b9200300d03c0f03c08882288320d8761d8511406000030000300c8200c0320e0a00c0360e0b9380200c8390d873300300c0332ccfc0f0200c0322cc333d8761ccc08c0300ccf31ccf33f032300000c0000c032200300e032100200c8b22cc400c0320c8332cc40000300c0331ccf9080300c8322dcf33e4b3300200c0322c8733ccf33c8c00c0322ccf33ccf33ccf33f000000000c00000020000000e00000020000000e000000380e00000020000000e000000380e000000300c038000000000004030000100c030000100c0300d000040300c43c0f00000020000200e000000380e000000380e038000200e0380f03c000000c0300c0340080000010000000c000040300e000040300c036100000c0320d873300100c4310f03c09800080320c83c0f0111404000020000200e000080380e000000380e03c000200c0360f03c000000c0330ccbc0ccc0080320c8330f0392ccc0000300c8330ccf33f038200000c00008038000200c8bc000200c8322f000080320e0330f000000300c8330e433300200cc330ccb33e4b6100000c0330cc733cc761e080080322ccf31ccf33ccf33e48000020000300e000084320c880080382e032000210c8b80c873300000c0310c4330d840080330cc392f03c0c4c0080320c8331cc332d87c000000c8331ccf33ccf33e4b3300000c8b33ccf33ccf33ccf33d8c00000000000000000000008000000000000008000000200c0000000000000080000002008000000300c038000000000000000000000000000000040300c000000100c0300c000000000000008000000200e0000002008038000000a0380e03800000000200c030008000000000000080000002008000000300c03000000000200c03000000040100c03408000000200e0380e01114040000000000008000000200c000000200e03800000080380e03800000040300c0380e000000200e0380f03c0d000000100c0380f03c0d038000000000000020000000802800000080300c000000200c0380f000000100c0300d03000000088380e03c0f03c00000000300c03c0f0340f000000300c0380f03c0f03c0f000000000000008800000200e000000200e03800000080300e03800000000200c03c0e000000200e0380f03c0c400000200c0380f03c0d038000000c0380e03c0f0390f03c00000080320c8b40f0390f03c0f000000000000008800000200e400000230cc3300000088330cc3900000000310e4390e000000220e4330ccb32d000000320cc330cc330cc7820000088330cc332cc331ccf610000088332cc332ccb31ccf33f000000220ccb32ccb22ccf33ccf61d8400000000000000000000008000000000000008000000200800000000000000800000020080000002008828000000000000000000000000000000000000000000010040300c0000000000000080000002008000000200802800000080200a03800000000000802000800000000000008000000200800000020080200000000000000000000004010040300800000020080380e01004040000000000008000000200800000020080200000008020080200000004010040300c00000020080380e0380c400000000c0300c0300d038000000000000020000000802000000080200800000020088200c80000000040100c03000000080280a0380f03100000000300c0300c0340e000000200c0300e0320d03c0f000000000000008000000200800000020080200000008020080320000000000040300c00000020088380e0380c40000000040300c0300d03800000080320c0380e0340f03c00000080200c8300c0340f03c0f000000000000008000000200800000020080220000008020088300000000000040100c00000020088280e0380c00000020080300c0300d03800000080200c8320e0340f03c00000080220c8380e0300f03c0f00000020088300c8320d0360d8360f000000000000008000000200880000020088280000008022088320000000000000100c00000020088220c8b82c00000020080200c8300c4380000008022088320c8310e0361000008022088322c8300e0361d84000020088320c8322c4333cc360d840000200c0320c8b22c4333ccb92e4bc0

private def packLit (p : Lit) : Nat := 2 * p.1.index + (if p.2 then 0 else 1)

private def packTriple : List Nat → Nat
  | [] => 0
  | [a] => a
  | [a, b] => a + 4096 * b
  | a :: b :: c :: _ => a + 4096 * b + 16777216 * c

private def packRow (r : Row) : Nat := packTriple (r.lits.map packLit)


private theorem atom_index_bounds {x : Atom} (hok : x.OK = true) (hne : x ≠ .unused) :
    1 ≤ x.index ∧ x.index < 1926 := by
  have hr : entries[x.index]? = some x := readIndex x hok
  have hlt : x.index < entries.size := by
    by_cases h : x.index < entries.size
    · exact h
    · rw [Array.getElem?_eq_none (by omega)] at hr; cases hr
  have hsz : entries.size = 1926 := by decide +kernel
  have hne0 : x.index ≠ 0 := by
    intro hz
    rw [hz] at hr
    have h0 : entries[0]? = some .unused := by decide +kernel
    rw [h0] at hr
    cases hr
    exact hne rfl
  omega

private theorem row_no_unused (r : Row) (q : Lit) (hq : q ∈ r.lits) : q.1 ≠ .unused := by
  cases r with
  | packet _ _ _ _ i _ =>
    rcases i with ⟨iv, hi⟩
    have hc : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> simp [Row.lits] at hq <;> rcases hq with rfl | rfl | rfl <;> simp
  | start _ _ _ _ s => cases s <;> simp [Row.lits, chainAtom] at hq <;> rcases hq with rfl | rfl | rfl <;> simp
  | flag _ _ _ s => cases s <;> simp [Row.lits, chainAtom] at hq <;> rcases hq with rfl | rfl <;> simp
  | turn _ _ _ s => cases s <;> simp [Row.lits, chainAtom] at hq <;> rcases hq with rfl | rfl <;> simp
  | extend _ _ _ _ s => cases s <;> simp [Row.lits] at hq <;> rcases hq with rfl | rfl | rfl <;> simp
  | avoid _ _ _ _ => simp [Row.lits] at hq; rcases hq with rfl | rfl <;> simp
  | stop _ _ _ _ => simp [Row.lits] at hq; rcases hq with rfl | rfl <;> simp
  | central i =>
    rcases i with ⟨iv, hi⟩
    have hc : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> simp [Row.lits] at hq <;> subst hq <;> simp

private theorem litHolds_of_sat (h : Table) (q : Lit) (hok : q.1.OK = true) (hne : q.1 ≠ .unused)
    (hsat : q.1.value h = q.2) :
    2 ≤ packLit q ∧ packLit q < 4096 ∧ E107.RupTree.litHolds (valuation h) (packLit q) := by
  have hb := atom_index_bounds hok hne
  have hv := (lookup_value h hok).trans hsat
  rcases q with ⟨x, b⟩
  dsimp only at hb
  cases b
  · have hdiv : (2 * x.index + 1) / 2 = x.index := by omega
    have hmod : (2 * x.index + 1) % 2 = 1 := by omega
    refine ⟨by simp [packLit]; omega, by simp [packLit]; omega, ?_⟩
    simp [packLit, E107.RupTree.litHolds, hdiv, hmod, hv]
  · have hdiv : (2 * x.index) / 2 = x.index := by omega
    have hmod : (2 * x.index) % 2 = 0 := by omega
    refine ⟨by simp [packLit]; omega, by simp [packLit]; omega, ?_⟩
    simp [packLit, E107.RupTree.litHolds, hdiv, hmod, hv]

private theorem packRow_holds (h : Table) (L : RowLaws h) (r : Row) (hr : r ∈ rows) :
    E107.RupTree.PackedHolds (valuation h) (packRow r) := by
  have test := List.all_eq_true.mp rows_checked r hr
  have ok : r.ready = true ∧ r.lits.all (fun p => p.1.OK) = true := by simpa using test
  have hlen : r.lits.length ≤ 3 := by
    cases r with
    | packet _ _ _ _ i _ =>
      rcases i with ⟨iv, hi⟩
      have hc : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;> simp [Row.lits]
    | start _ _ _ _ _ => simp [Row.lits]
    | flag _ _ _ _ => simp [Row.lits]
    | turn _ _ _ _ => simp [Row.lits]
    | extend _ _ _ _ s => cases s <;> simp [Row.lits]
    | avoid _ _ _ _ => simp [Row.lits]
    | stop _ _ _ _ => simp [Row.lits]
    | central i =>
      rcases i with ⟨iv, hi⟩
      have hc : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;> simp [Row.lits]
  have hok : ∀ q ∈ r.lits, q.1.OK = true := fun q hq => List.all_eq_true.mp ok.2 q hq
  have hsat := row_satisfied h L r ok.1
  have hbnd (q : Lit) (hq : q ∈ r.lits) : 2 ≤ packLit q ∧ packLit q < 4096 := by
    have hb := atom_index_bounds (hok q hq) (row_no_unused r q hq)
    rcases q with ⟨x, b⟩
    dsimp only at hb
    cases b <;> simp [packLit] <;> omega
  unfold packRow E107.RupTree.PackedHolds
  match hl : r.lits with
  | [] => rw [hl] at hsat; exact False.elim hsat
  | [a] =>
    rw [hl] at hsat hok
    have ha : a.1.value h = a.2 := by simpa [Satisfied] using hsat
    have ⟨hge, hlt, hlh⟩ := litHolds_of_sat h a (hok a (by simp)) (row_no_unused r a (by rw [hl]; simp)) ha
    left
    have : packTriple ([a].map packLit) % 4096 = packLit a := by
      simp [packTriple]; omega
    rw [this]; exact ⟨hge, hlh⟩
  | [a, b] =>
    rw [hl] at hsat hok hbnd
    have ha_b := hbnd a (by simp)
    have hb_b := hbnd b (by simp)
    have hm1 : packTriple ([a, b].map packLit) % 4096 = packLit a := by simp [packTriple]; omega
    have hm2 : (packTriple ([a, b].map packLit) / 4096) % 4096 = packLit b := by simp [packTriple]; omega
    rcases (by simpa [Satisfied] using hsat : a.1.value h = a.2 ∨ b.1.value h = b.2) with h1 | h2
    · left; rw [hm1]; exact (litHolds_of_sat h a (hok a (by simp)) (row_no_unused r a (by rw [hl]; simp)) h1).imp_right And.right
    · right; left; rw [hm2]; exact (litHolds_of_sat h b (hok b (by simp)) (row_no_unused r b (by rw [hl]; simp)) h2).imp_right And.right
  | [a, b, c] =>
    rw [hl] at hsat hok hbnd
    have ha_b := hbnd a (by simp)
    have hb_b := hbnd b (by simp)
    have hc_b := hbnd c (by simp)
    have hm1 : packTriple ([a, b, c].map packLit) % 4096 = packLit a := by simp [packTriple]; omega
    have hm2 : (packTriple ([a, b, c].map packLit) / 4096) % 4096 = packLit b := by simp [packTriple]; omega
    have hm3 : (packTriple ([a, b, c].map packLit) / 16777216) % 4096 = packLit c := by simp [packTriple]; omega
    rcases (by simpa [Satisfied] using hsat : a.1.value h = a.2 ∨ b.1.value h = b.2 ∨ c.1.value h = c.2) with h1 | h2 | h3
    · left; rw [hm1]; exact (litHolds_of_sat h a (hok a (by simp)) (row_no_unused r a (by rw [hl]; simp)) h1).imp_right And.right
    · right; left; rw [hm2]; exact (litHolds_of_sat h b (hok b (by simp)) (row_no_unused r b (by rw [hl]; simp)) h2).imp_right And.right
    · right; right; rw [hm3]; exact (litHolds_of_sat h c (hok c (by simp)) (row_no_unused r c (by rw [hl]; simp)) h3).imp_right And.right
  | _ :: _ :: _ :: _ :: _ =>
    rw [hl] at hlen; simp [List.length_cons] at hlen; omega

private def packedSelected : List Nat :=
  E107VerifiedSelection.chooseFrom selectedMask.testBit 0 (rows.map packRow)

private theorem chooseFrom_mem' (keep : Nat → Bool) {x : Nat} (xs : List Nat) :
    ∀ i, x ∈ E107VerifiedSelection.chooseFrom keep i xs → x ∈ xs := by
  induction xs with
  | nil => simp [E107VerifiedSelection.chooseFrom]
  | cons y ys ih =>
    intro i h
    unfold E107VerifiedSelection.chooseFrom at h
    split at h
    · rcases List.mem_cons.mp h with e | rest
      · exact List.mem_cons.mpr (Or.inl e)
      · exact List.mem_cons_of_mem _ (ih _ rest)
    · exact List.mem_cons_of_mem _ (ih _ h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem packedSelected_eq :
    packedSelected = (List.range 9538).map E107.PackedUnitCases.packedRow := by
  decide +kernel

theorem packedHolds_of_row (h : Table) (L : RowLaws h) (i : Nat) (hi : i < 9538) :
    E107.RupTree.PackedHolds (valuation h) (E107.PackedUnitCases.packedRow i) := by
  have hmem1 : E107.PackedUnitCases.packedRow i ∈ (List.range 9538).map E107.PackedUnitCases.packedRow :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  rw [← packedSelected_eq] at hmem1
  have hmem2 := chooseFrom_mem' selectedMask.testBit (rows.map packRow) 0 hmem1
  obtain ⟨r, hr, hreq⟩ := List.mem_map.mp hmem2
  simpa only [hreq] using packRow_holds h L r hr

end OMA.E107ReachCNF

namespace OMA.E107CompactProof
open OMA.E107ReachBridge OMA.E107ReachCNF OMA.E107TraceSolver Fleet107

private structure Signs where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  b9 : Bool
  b10 : Bool
  b11 : Bool
  b12 : Bool
  b13 : Bool

private def fromTable (h : Table) : Signs :=
  ⟨h 0 1 2, h 1 2 3, h 2 3 4, h 3 4 5, h 4 5 6, h 5 6 7, h 6 7 8, h 7 8 9, h 8 9 10, h 9 10 11, h 10 11 12, h 11 12 13, h 12 13 14, h 13 14 15⟩

private def Allowed (b : Signs) : Prop :=
  b.b6 = true ∧
  b.b7 = false ∧
  ¬ (b.b0 = true ∧ b.b1 = true ∧ b.b2 = true) ∧
  ¬ (b.b1 = true ∧ b.b2 = true ∧ b.b3 = true) ∧
  ¬ (b.b2 = true ∧ b.b3 = true ∧ b.b4 = true) ∧
  ¬ (b.b3 = true ∧ b.b4 = true ∧ b.b5 = true) ∧
  ¬ (b.b4 = true ∧ b.b5 = true ∧ b.b6 = true) ∧
  ¬ (b.b5 = true ∧ b.b6 = true ∧ b.b7 = true) ∧
  ¬ (b.b6 = true ∧ b.b7 = true ∧ b.b8 = true) ∧
  ¬ (b.b7 = true ∧ b.b8 = true ∧ b.b9 = true) ∧
  ¬ (b.b8 = true ∧ b.b9 = true ∧ b.b10 = true) ∧
  ¬ (b.b9 = true ∧ b.b10 = true ∧ b.b11 = true) ∧
  ¬ (b.b10 = true ∧ b.b11 = true ∧ b.b12 = true) ∧
  ¬ (b.b11 = true ∧ b.b12 = true ∧ b.b13 = true) ∧
  ¬ (b.b0 = false ∧ b.b1 = false ∧ b.b2 = false ∧ b.b3 = false) ∧
  ¬ (b.b1 = false ∧ b.b2 = false ∧ b.b3 = false ∧ b.b4 = false) ∧
  ¬ (b.b2 = false ∧ b.b3 = false ∧ b.b4 = false ∧ b.b5 = false) ∧
  ¬ (b.b3 = false ∧ b.b4 = false ∧ b.b5 = false ∧ b.b6 = false) ∧
  ¬ (b.b4 = false ∧ b.b5 = false ∧ b.b6 = false ∧ b.b7 = false) ∧
  ¬ (b.b5 = false ∧ b.b6 = false ∧ b.b7 = false ∧ b.b8 = false) ∧
  ¬ (b.b6 = false ∧ b.b7 = false ∧ b.b8 = false ∧ b.b9 = false) ∧
  ¬ (b.b7 = false ∧ b.b8 = false ∧ b.b9 = false ∧ b.b10 = false) ∧
  ¬ (b.b8 = false ∧ b.b9 = false ∧ b.b10 = false ∧ b.b11 = false) ∧
  ¬ (b.b9 = false ∧ b.b10 = false ∧ b.b11 = false ∧ b.b12 = false) ∧
  ¬ (b.b10 = false ∧ b.b11 = false ∧ b.b12 = false ∧ b.b13 = false)

set_option synthInstance.maxSize 2048 in
private instance (b : Signs) : Decidable (Allowed b) := by
  unfold Allowed
  infer_instance

private def numericWord (b : Signs) : Nat :=
  (if b.b0 then 1 else 0) + (if b.b1 then 2 else 0) + (if b.b2 then 4 else 0) + (if b.b3 then 8 else 0) + (if b.b4 then 16 else 0) + (if b.b5 then 32 else 0) + (if b.b6 then 64 else 0) + (if b.b7 then 128 else 0) + (if b.b8 then 256 else 0) + (if b.b9 then 512 else 0) + (if b.b10 then 1024 else 0) + (if b.b11 then 2048 else 0) + (if b.b12 then 4096 else 0) + (if b.b13 then 8192 else 0)

private abbrev validWords : Array Nat := E107.PackedUnitCases.validWords

private def choicesFor (b : Signs) := validWords.toList.idxOf (numericWord b)

private def unitsAt (j : Nat) : List Nat :=
  let w := validWords[j]?.getD 0
  [if w.testBit 0 then 2 else 3,
   if w.testBit 1 then 212 else 213,
   if w.testBit 2 then 394 else 395,
   if w.testBit 3 then 550 else 551,
   if w.testBit 4 then 682 else 683,
   if w.testBit 5 then 792 else 793,
   if w.testBit 6 then 882 else 883,
   if w.testBit 7 then 954 else 955,
   if w.testBit 8 then 1010 else 1011,
   if w.testBit 9 then 1052 else 1053,
   if w.testBit 10 then 1082 else 1083,
   if w.testBit 11 then 1102 else 1103,
   if w.testBit 12 then 1114 else 1115,
   if w.testBit 13 then 1120 else 1121]

private def declared (b : Signs) : List (Nat × Bool) :=
  [(1,b.b0),(106,b.b1),(197,b.b2),(275,b.b3),(341,b.b4),(396,b.b5),(441,b.b6),(477,b.b7),(505,b.b8),(526,b.b9),(541,b.b10),(551,b.b11),(557,b.b12),(560,b.b13)]

private def unitsOf (b : Signs) : List Nat :=
  (declared b).map (fun p => code p.1 p.2)

private def signsFromWord (w : Nat) : Signs :=
  ⟨w.testBit 0, w.testBit 1, w.testBit 2, w.testBit 3, w.testBit 4, w.testBit 5,
   w.testBit 6, w.testBit 7, w.testBit 8, w.testBit 9, w.testBit 10, w.testBit 11,
   w.testBit 12, w.testBit 13⟩

private def wordAllowed (w : Nat) : Bool := decide (Allowed (signsFromWord w))

private def lowHalfAllowed (w : Nat) : Prop :=
  ¬ (w.testBit 0 = true ∧ w.testBit 1 = true ∧ w.testBit 2 = true) ∧
  ¬ (w.testBit 1 = true ∧ w.testBit 2 = true ∧ w.testBit 3 = true) ∧
  ¬ (w.testBit 2 = true ∧ w.testBit 3 = true ∧ w.testBit 4 = true) ∧
  ¬ (w.testBit 3 = true ∧ w.testBit 4 = true ∧ w.testBit 5 = true) ∧
  ¬ (w.testBit 4 = true ∧ w.testBit 5 = true) ∧
  ¬ (w.testBit 0 = false ∧ w.testBit 1 = false ∧ w.testBit 2 = false ∧ w.testBit 3 = false) ∧
  ¬ (w.testBit 1 = false ∧ w.testBit 2 = false ∧ w.testBit 3 = false ∧ w.testBit 4 = false) ∧
  ¬ (w.testBit 2 = false ∧ w.testBit 3 = false ∧ w.testBit 4 = false ∧ w.testBit 5 = false)

private instance (w : Nat) : Decidable (lowHalfAllowed w) := by
  unfold lowHalfAllowed
  infer_instance

def lowWords : List Nat := [4,5,6,8,9,10,11,12,13,17,18,19,20,21,22,24,25,26,27,34,35,36,37,38,40,41,42,43,44,45]

private def highHalfAllowed (w : Nat) : Prop :=
  ¬ (w.testBit 0 = true ∧ w.testBit 1 = true ∧ w.testBit 2 = true) ∧
  ¬ (w.testBit 1 = true ∧ w.testBit 2 = true ∧ w.testBit 3 = true) ∧
  ¬ (w.testBit 2 = true ∧ w.testBit 3 = true ∧ w.testBit 4 = true) ∧
  ¬ (w.testBit 3 = true ∧ w.testBit 4 = true ∧ w.testBit 5 = true) ∧
  ¬ (w.testBit 0 = false ∧ w.testBit 1 = false ∧ w.testBit 2 = false) ∧
  ¬ (w.testBit 0 = false ∧ w.testBit 1 = false ∧ w.testBit 2 = false ∧ w.testBit 3 = false) ∧
  ¬ (w.testBit 1 = false ∧ w.testBit 2 = false ∧ w.testBit 3 = false ∧ w.testBit 4 = false) ∧
  ¬ (w.testBit 2 = false ∧ w.testBit 3 = false ∧ w.testBit 4 = false ∧ w.testBit 5 = false)

private instance (w : Nat) : Decidable (highHalfAllowed w) := by
  unfold highHalfAllowed
  infer_instance

def highWords : List Nat := [4,5,6,9,10,11,12,13,17,18,19,20,21,22,25,26,27,34,35,36,37,38,41,42,43,44,45,49,50,51,52,53,54]

private theorem low_checked :
    (List.range 64).filter (fun w => decide (lowHalfAllowed w)) = lowWords := by decide +kernel

private theorem high_checked :
    (List.range 64).filter (fun w => decide (highHalfAllowed w)) = highWords := by decide +kernel

private theorem low_bit (w i : Nat) (h : i < 6) : (w%64).testBit i = w.testBit i := by
  change (w%2^6).testBit i = _
  rw [Nat.testBit_mod_two_pow]
  simp [h]

private theorem high_bit (w i : Nat) : (w/256).testBit i = w.testBit (i+8) :=
  Nat.testBit_div_two_pow (n := 8) w i

private theorem word_parts {w : Nat} (ok : Allowed (signsFromWord w)) :
    w = 256*(w/256) + 64 + w%64 := by
  have b6 : w.testBit 6 = true := ok.1
  have b7 : w.testBit 7 = false := ok.2.1
  rw [Nat.testBit_eq_decide_div_mod_eq] at b6 b7
  have d6 : w / 64 % 2 = 1 := of_decide_eq_true b6
  have not1 : ¬ w / 128 % 2 = 1 := of_decide_eq_false b7
  have d7 : w / 128 % 2 = 0 := (Nat.mod_two_eq_zero_or_one _).resolve_right not1
  have cut6 : w/64/2 = w/128 := by rw [Nat.div_div_eq_div_mul]
  have cut7 : w/128/2 = w/256 := by rw [Nat.div_div_eq_div_mul]
  have q6 := Nat.mod_add_div (w/64) 2
  have q7 := Nat.mod_add_div (w/128) 2
  rw [d6,cut6] at q6
  rw [d7,cut7] at q7
  calc
    w = w%64 + 64*(w/64) := (Nat.mod_add_div w 64).symm
    _ = 256*(w/256) + 64 + w%64 := by rw [← q6, ← q7]; omega

private theorem allowed_halves {w : Nat} (ok : Allowed (signsFromWord w)) :
    lowHalfAllowed (w%64) ∧ highHalfAllowed (w/256) := by
  obtain ⟨b6,b7,t0,t1,t2,t3,t4,_,_,_,t8,t9,t10,t11,f0,f1,f2,_,_,_,_,f7,f8,f9,f10⟩ := ok
  constructor
  · unfold lowHalfAllowed
    rw [low_bit w 0 (by decide),low_bit w 1 (by decide),low_bit w 2 (by decide),
        low_bit w 3 (by decide),low_bit w 4 (by decide),low_bit w 5 (by decide)]
    exact ⟨t0,t1,t2,t3,fun pair => t4 ⟨pair.1,pair.2,b6⟩,f0,f1,f2⟩
  · unfold highHalfAllowed
    rw [high_bit w 0,high_bit w 1,high_bit w 2,high_bit w 3,high_bit w 4,high_bit w 5]
    exact ⟨t8,t9,t10,t11,fun triple => f7 ⟨b7,triple⟩,f8,f9,f10⟩

/- The original 990 entries, in order, as 33 blocks with the same 30 low digits. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem validWords_ordered_product :
    highWords.length = 33 ∧ lowWords.length = 30 ∧ validWords.size = 990 ∧
    validWords.toList = highWords.flatMap (fun hi => lowWords.map (fun lo => 256*hi + 64 + lo)) := by
  decide +kernel

theorem word_mem_of_allowed {w : Nat} (hw : w < 16384) (ha : wordAllowed w = true) :
    w ∈ validWords.toList := by
  have ok : Allowed (signsFromWord w) := of_decide_eq_true ha
  obtain ⟨lo,hi⟩ := allowed_halves ok
  have lowmem : w%64 ∈ lowWords := by
    rw [← low_checked]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)), decide_eq_true lo⟩
  have highmem : w/256 ∈ highWords := by
    rw [← high_checked]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true hi⟩
  rw [validWords_ordered_product.2.2.2]
  exact List.mem_flatMap.mpr ⟨w/256,highmem,List.mem_map.mpr ⟨w%64,lowmem,(word_parts ok).symm⟩⟩

private def pushSign (b : Bool) (n : Nat) : Nat := b.toNat + 2*n
private theorem sign_weight (b : Bool) (k : Nat) : (if b then k else 0) = k * b.toNat := by
  cases b <;> simp

private theorem pushSign_zero (b : Bool) (n : Nat) : (pushSign b n).testBit 0 = b := by
  cases b <;> simp [pushSign, Nat.testBit_zero, Nat.add_mod]

private theorem pushSign_succ (b : Bool) (n i : Nat) :
    (pushSign b n).testBit (i + 1) = n.testBit i := by
  have hd : pushSign b n / 2 = n := by
    cases b <;> simp only [pushSign, Bool.toNat_false, Bool.toNat_true] <;> omega
  rw [Nat.testBit_succ, hd]

private theorem pushSign_lt (b : Bool) {n k : Nat} (hn : n < k) : pushSign b n < 2*k := by
  cases b <;> simp only [pushSign, Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem numericWord_pack (b : Signs) : numericWord b = pushSign b.b0 (pushSign b.b1 (pushSign b.b2 (pushSign b.b3 (pushSign b.b4 (pushSign b.b5 (pushSign b.b6 (pushSign b.b7 (pushSign b.b8 (pushSign b.b9 (pushSign b.b10 (pushSign b.b11 (pushSign b.b12 (pushSign b.b13 (0)))))))))))))) := by
  simp only [numericWord, pushSign, sign_weight]
  omega

private theorem numericWord_bound (b : Signs) : numericWord b < 16384 := by
  rw [numericWord_pack]
  exact pushSign_lt b.b0 (pushSign_lt b.b1 (pushSign_lt b.b2 (pushSign_lt b.b3 (pushSign_lt b.b4 (pushSign_lt b.b5 (pushSign_lt b.b6 (pushSign_lt b.b7 (pushSign_lt b.b8 (pushSign_lt b.b9 (pushSign_lt b.b10 (pushSign_lt b.b11 (pushSign_lt b.b12 (pushSign_lt b.b13 (by decide : 0 < 1))))))))))))))

private theorem signs_numericWord (b : Signs) : signsFromWord (numericWord b) = b := by
  have h0 : (numericWord b).testBit 0 = b.b0 := by
    rw [numericWord_pack]
    exact pushSign_zero _ _
  have h1 : (numericWord b).testBit 1 = b.b1 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 0).trans (pushSign_zero _ _)
  have h2 : (numericWord b).testBit 2 = b.b2 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _))
  have h3 : (numericWord b).testBit 3 = b.b3 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _)))
  have h4 : (numericWord b).testBit 4 = b.b4 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _))))
  have h5 : (numericWord b).testBit 5 = b.b5 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _)))))
  have h6 : (numericWord b).testBit 6 = b.b6 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 5).trans ((pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _))))))
  have h7 : (numericWord b).testBit 7 = b.b7 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 6).trans ((pushSign_succ _ _ 5).trans ((pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _)))))))
  have h8 : (numericWord b).testBit 8 = b.b8 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 7).trans ((pushSign_succ _ _ 6).trans ((pushSign_succ _ _ 5).trans ((pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _))))))))
  have h9 : (numericWord b).testBit 9 = b.b9 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 8).trans ((pushSign_succ _ _ 7).trans ((pushSign_succ _ _ 6).trans ((pushSign_succ _ _ 5).trans ((pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _)))))))))
  have h10 : (numericWord b).testBit 10 = b.b10 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 9).trans ((pushSign_succ _ _ 8).trans ((pushSign_succ _ _ 7).trans ((pushSign_succ _ _ 6).trans ((pushSign_succ _ _ 5).trans ((pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _))))))))))
  have h11 : (numericWord b).testBit 11 = b.b11 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 10).trans ((pushSign_succ _ _ 9).trans ((pushSign_succ _ _ 8).trans ((pushSign_succ _ _ 7).trans ((pushSign_succ _ _ 6).trans ((pushSign_succ _ _ 5).trans ((pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _)))))))))))
  have h12 : (numericWord b).testBit 12 = b.b12 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 11).trans ((pushSign_succ _ _ 10).trans ((pushSign_succ _ _ 9).trans ((pushSign_succ _ _ 8).trans ((pushSign_succ _ _ 7).trans ((pushSign_succ _ _ 6).trans ((pushSign_succ _ _ 5).trans ((pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _))))))))))))
  have h13 : (numericWord b).testBit 13 = b.b13 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 12).trans ((pushSign_succ _ _ 11).trans ((pushSign_succ _ _ 10).trans ((pushSign_succ _ _ 9).trans ((pushSign_succ _ _ 8).trans ((pushSign_succ _ _ 7).trans ((pushSign_succ _ _ 6).trans ((pushSign_succ _ _ 5).trans ((pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _)))))))))))))
  unfold signsFromWord
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private theorem classify_of_mem (b : Signs) (hm : numericWord b ∈ validWords.toList) :
    choicesFor b < 990 ∧ unitsAt (choicesFor b) = unitsOf b := by
  have hi := List.idxOf_lt_length_of_mem hm
  have hn : validWords.size = 990 := by decide +kernel
  have hj : choicesFor b < validWords.size := by simpa [choicesFor] using hi
  have hv : validWords[choicesFor b] = numericWord b := by
    exact List.getElem_idxOf hi
  have hw : validWords[choicesFor b]?.getD 0 = numericWord b := by
    rw [Array.getElem?_eq_getElem hj, Option.getD_some, hv]
  refine ⟨hn ▸ hj, ?_⟩
  have e0 : (numericWord b).testBit 0 = b.b0 := congrArg Signs.b0 (signs_numericWord b)
  have e1 : (numericWord b).testBit 1 = b.b1 := congrArg Signs.b1 (signs_numericWord b)
  have e2 : (numericWord b).testBit 2 = b.b2 := congrArg Signs.b2 (signs_numericWord b)
  have e3 : (numericWord b).testBit 3 = b.b3 := congrArg Signs.b3 (signs_numericWord b)
  have e4 : (numericWord b).testBit 4 = b.b4 := congrArg Signs.b4 (signs_numericWord b)
  have e5 : (numericWord b).testBit 5 = b.b5 := congrArg Signs.b5 (signs_numericWord b)
  have e6 : (numericWord b).testBit 6 = b.b6 := congrArg Signs.b6 (signs_numericWord b)
  have e7 : (numericWord b).testBit 7 = b.b7 := congrArg Signs.b7 (signs_numericWord b)
  have e8 : (numericWord b).testBit 8 = b.b8 := congrArg Signs.b8 (signs_numericWord b)
  have e9 : (numericWord b).testBit 9 = b.b9 := congrArg Signs.b9 (signs_numericWord b)
  have e10 : (numericWord b).testBit 10 = b.b10 := congrArg Signs.b10 (signs_numericWord b)
  have e11 : (numericWord b).testBit 11 = b.b11 := congrArg Signs.b11 (signs_numericWord b)
  have e12 : (numericWord b).testBit 12 = b.b12 := congrArg Signs.b12 (signs_numericWord b)
  have e13 : (numericWord b).testBit 13 = b.b13 := congrArg Signs.b13 (signs_numericWord b)
  simp only [unitsAt, hw, unitsOf, declared, List.map_cons, List.map_nil, code, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]

private theorem classify_given_table (mem : ∀ {w : Nat}, w < 16384 → wordAllowed w = true → w ∈ validWords.toList)
    (b : Signs) (ok : Allowed b) : choicesFor b < 990 ∧ unitsAt (choicesFor b) = unitsOf b := by
  apply classify_of_mem b
  apply mem (numericWord_bound b)
  simpa [wordAllowed, signs_numericWord] using ok

private theorem classify (b : Signs) (ok : Allowed b) :
    choicesFor b < 990 ∧ unitsAt (choicesFor b) = unitsOf b :=
  classify_given_table word_mem_of_allowed b ok

private theorem noThree {h : Table} (L : RowLaws h) {a b c d e : Point}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) :
    ¬ (h a b c = true ∧ h b c d = true ∧ h c d e = true) := by
  rintro ⟨p,q,r⟩
  have z := L.uStop (L.uIntro ab bc cd p q) de
  simp [r] at z

private theorem noFour {h : Table} (L : RowLaws h) {a b c d e f : Point}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f) :
    ¬ (h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) := by
  rintro ⟨p,q,r,t⟩
  have z := L.zStop (L.vGrow (L.vIntro ab bc cd p q) de r) ef
  simp [t] at z

private theorem allowed (h : Table) (L : RowLaws h) : Allowed (fromTable h) := by
  obtain ⟨p,_,_,q⟩ := L.central
  exact ⟨p,q,
noThree L (by decide : (0 : Point) < 1) (by decide : (1 : Point) < 2) (by decide : (2 : Point) < 3) (by decide : (3 : Point) < 4),
    noThree L (by decide : (1 : Point) < 2) (by decide : (2 : Point) < 3) (by decide : (3 : Point) < 4) (by decide : (4 : Point) < 5),
    noThree L (by decide : (2 : Point) < 3) (by decide : (3 : Point) < 4) (by decide : (4 : Point) < 5) (by decide : (5 : Point) < 6),
    noThree L (by decide : (3 : Point) < 4) (by decide : (4 : Point) < 5) (by decide : (5 : Point) < 6) (by decide : (6 : Point) < 7),
    noThree L (by decide : (4 : Point) < 5) (by decide : (5 : Point) < 6) (by decide : (6 : Point) < 7) (by decide : (7 : Point) < 8),
    noThree L (by decide : (5 : Point) < 6) (by decide : (6 : Point) < 7) (by decide : (7 : Point) < 8) (by decide : (8 : Point) < 9),
    noThree L (by decide : (6 : Point) < 7) (by decide : (7 : Point) < 8) (by decide : (8 : Point) < 9) (by decide : (9 : Point) < 10),
    noThree L (by decide : (7 : Point) < 8) (by decide : (8 : Point) < 9) (by decide : (9 : Point) < 10) (by decide : (10 : Point) < 11),
    noThree L (by decide : (8 : Point) < 9) (by decide : (9 : Point) < 10) (by decide : (10 : Point) < 11) (by decide : (11 : Point) < 12),
    noThree L (by decide : (9 : Point) < 10) (by decide : (10 : Point) < 11) (by decide : (11 : Point) < 12) (by decide : (12 : Point) < 13),
    noThree L (by decide : (10 : Point) < 11) (by decide : (11 : Point) < 12) (by decide : (12 : Point) < 13) (by decide : (13 : Point) < 14),
    noThree L (by decide : (11 : Point) < 12) (by decide : (12 : Point) < 13) (by decide : (13 : Point) < 14) (by decide : (14 : Point) < 15),
    noFour L (by decide : (0 : Point) < 1) (by decide : (1 : Point) < 2) (by decide : (2 : Point) < 3) (by decide : (3 : Point) < 4) (by decide : (4 : Point) < 5),
    noFour L (by decide : (1 : Point) < 2) (by decide : (2 : Point) < 3) (by decide : (3 : Point) < 4) (by decide : (4 : Point) < 5) (by decide : (5 : Point) < 6),
    noFour L (by decide : (2 : Point) < 3) (by decide : (3 : Point) < 4) (by decide : (4 : Point) < 5) (by decide : (5 : Point) < 6) (by decide : (6 : Point) < 7),
    noFour L (by decide : (3 : Point) < 4) (by decide : (4 : Point) < 5) (by decide : (5 : Point) < 6) (by decide : (6 : Point) < 7) (by decide : (7 : Point) < 8),
    noFour L (by decide : (4 : Point) < 5) (by decide : (5 : Point) < 6) (by decide : (6 : Point) < 7) (by decide : (7 : Point) < 8) (by decide : (8 : Point) < 9),
    noFour L (by decide : (5 : Point) < 6) (by decide : (6 : Point) < 7) (by decide : (7 : Point) < 8) (by decide : (8 : Point) < 9) (by decide : (9 : Point) < 10),
    noFour L (by decide : (6 : Point) < 7) (by decide : (7 : Point) < 8) (by decide : (8 : Point) < 9) (by decide : (9 : Point) < 10) (by decide : (10 : Point) < 11),
    noFour L (by decide : (7 : Point) < 8) (by decide : (8 : Point) < 9) (by decide : (9 : Point) < 10) (by decide : (10 : Point) < 11) (by decide : (11 : Point) < 12),
    noFour L (by decide : (8 : Point) < 9) (by decide : (9 : Point) < 10) (by decide : (10 : Point) < 11) (by decide : (11 : Point) < 12) (by decide : (12 : Point) < 13),
    noFour L (by decide : (9 : Point) < 10) (by decide : (10 : Point) < 11) (by decide : (11 : Point) < 12) (by decide : (12 : Point) < 13) (by decide : (13 : Point) < 14),
    noFour L (by decide : (10 : Point) < 11) (by decide : (11 : Point) < 12) (by decide : (12 : Point) < 13) (by decide : (13 : Point) < 14) (by decide : (14 : Point) < 15)⟩


private theorem valid_bits_of_table (h : Table) (L : RowLaws h) :
    ∃ i : Fin 990, ∀ j, j < 14 →
      valuation h (E107.PackedUnitCases.unitIndex j) = (validWords[i.val]?.getD 0).testBit j := by
  let b := fromTable h
  obtain ⟨bound, _⟩ := classify b (allowed h L)
  have hm : numericWord b ∈ validWords.toList :=
    word_mem_of_allowed (numericWord_bound b) (by simpa [wordAllowed, signs_numericWord] using allowed h L)
  have hi := List.idxOf_lt_length_of_mem hm
  have hn : validWords.size = 990 := by decide +kernel
  have hj : choicesFor b < validWords.size := by simpa [choicesFor] using hi
  have hv : validWords[choicesFor b] = numericWord b := List.getElem_idxOf hi
  have hw : validWords[choicesFor b]?.getD 0 = numericWord b := by
    rw [Array.getElem?_eq_getElem hj, Option.getD_some, hv]
  refine ⟨⟨choicesFor b, hn ▸ hj⟩, ?_⟩
  intro j hjlt
  rw [hw]
  have e0 : (numericWord b).testBit 0 = b.b0 := congrArg Signs.b0 (signs_numericWord b)
  have e1 : (numericWord b).testBit 1 = b.b1 := congrArg Signs.b1 (signs_numericWord b)
  have e2 : (numericWord b).testBit 2 = b.b2 := congrArg Signs.b2 (signs_numericWord b)
  have e3 : (numericWord b).testBit 3 = b.b3 := congrArg Signs.b3 (signs_numericWord b)
  have e4 : (numericWord b).testBit 4 = b.b4 := congrArg Signs.b4 (signs_numericWord b)
  have e5 : (numericWord b).testBit 5 = b.b5 := congrArg Signs.b5 (signs_numericWord b)
  have e6 : (numericWord b).testBit 6 = b.b6 := congrArg Signs.b6 (signs_numericWord b)
  have e7 : (numericWord b).testBit 7 = b.b7 := congrArg Signs.b7 (signs_numericWord b)
  have e8 : (numericWord b).testBit 8 = b.b8 := congrArg Signs.b8 (signs_numericWord b)
  have e9 : (numericWord b).testBit 9 = b.b9 := congrArg Signs.b9 (signs_numericWord b)
  have e10 : (numericWord b).testBit 10 = b.b10 := congrArg Signs.b10 (signs_numericWord b)
  have e11 : (numericWord b).testBit 11 = b.b11 := congrArg Signs.b11 (signs_numericWord b)
  have e12 : (numericWord b).testBit 12 = b.b12 := congrArg Signs.b12 (signs_numericWord b)
  have e13 : (numericWord b).testBit 13 = b.b13 := congrArg Signs.b13 (signs_numericWord b)
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨
                j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [e0]; exact lookup_value h (x := .orient 0 1 2) (by decide)
  · rw [e1]; exact lookup_value h (x := .orient 1 2 3) (by decide)
  · rw [e2]; exact lookup_value h (x := .orient 2 3 4) (by decide)
  · rw [e3]; exact lookup_value h (x := .orient 3 4 5) (by decide)
  · rw [e4]; exact lookup_value h (x := .orient 4 5 6) (by decide)
  · rw [e5]; exact lookup_value h (x := .orient 5 6 7) (by decide)
  · rw [e6]; exact lookup_value h (x := .orient 6 7 8) (by decide)
  · rw [e7]; exact lookup_value h (x := .orient 7 8 9) (by decide)
  · rw [e8]; exact lookup_value h (x := .orient 8 9 10) (by decide)
  · rw [e9]; exact lookup_value h (x := .orient 9 10 11) (by decide)
  · rw [e10]; exact lookup_value h (x := .orient 10 11 12) (by decide)
  · rw [e11]; exact lookup_value h (x := .orient 11 12 13) (by decide)
  · rw [e12]; exact lookup_value h (x := .orient 12 13 14) (by decide)
  · rw [e13]; exact lookup_value h (x := .orient 13 14 15) (by decide)

theorem target_from_direct
    (allExcluded : ∀ (i : Fin 990) (v : Nat → Bool),
      (∀ r, r < 9538 → E107.RupTree.PackedHolds v (E107.PackedUnitCases.packedRow r)) →
      (∀ j, j < 14 → v (E107.PackedUnitCases.unitIndex j) = (validWords[i.val]?.getD 0).testBit j) →
      False) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  apply target_of_rows
  intro h L
  obtain ⟨i, hbits⟩ := valid_bits_of_table h L
  exact allExcluded i (valuation h) (packedHolds_of_row h L) hbits

end OMA.E107CompactProof
