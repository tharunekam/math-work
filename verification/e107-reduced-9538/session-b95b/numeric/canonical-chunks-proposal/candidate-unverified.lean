import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

/- The original H2 graph and statement are due to the registered parent authors.
The sixteen-label obstruction is independently certified in 2d45c8d2546aa171.
The following lemma formalizes the extension implication. -/

namespace OMA.E107ReachBridge

abbrev Point := Fin 16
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


namespace Fleet107

structure Clause where
  pos : Nat
  neg : Nat
  deriving Inhabited, DecidableEq, Repr

def Clause.Holds (c : Clause) (v : Nat → Bool) : Prop :=
  ∃ i, (c.pos.testBit i = true ∧ v i = true) ∨
       (c.neg.testBit i = true ∧ v i = false)

def Clause.both (a b : Clause) : Clause := ⟨a.pos ||| b.pos, a.neg ||| b.neg⟩

theorem Clause.holds_both_left {a : Clause} (b : Clause) {v} (h : a.Holds v) :
    (a.both b).Holds v := by
  obtain ⟨i, hi | hi⟩ := h
  · exact ⟨i, Or.inl ⟨by simp [both, Nat.testBit_or, hi.1], hi.2⟩⟩
  · exact ⟨i, Or.inr ⟨by simp [both, Nat.testBit_or, hi.1], hi.2⟩⟩

def Clause.cut (a b : Clause) (p : Nat) : Clause :=
  ⟨(a.pos ^^^ ((1 : Nat) <<< p)) ||| b.pos, a.neg ||| (b.neg ^^^ ((1 : Nat) <<< p))⟩

theorem Clause.holds_cut {a b : Clause} {v} (p : Nat) (ha : a.Holds v) (hb : b.Holds v) :
    (a.cut b p).Holds v := by
  have bnext (i : Nat) (hi : i ≠ p) : (2 ^ p : Nat).testBit i = false := by
    exact Nat.testBit_two_pow_of_ne (Ne.symm hi)
  cases hp : v p with
  | false =>
    obtain ⟨i, hi | hi⟩ := ha
    · have hne : i ≠ p := by intro e; subst i; simp [hp] at hi
      exact ⟨i, Or.inl ⟨by simp [cut, Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_xor, hi.1, bnext i hne], hi.2⟩⟩
    · exact ⟨i, Or.inr ⟨by simp [cut, Nat.one_shiftLeft, Nat.testBit_or, hi.1], hi.2⟩⟩
  | true =>
    obtain ⟨i, hi | hi⟩ := hb
    · exact ⟨i, Or.inl ⟨by simp [cut, Nat.one_shiftLeft, Nat.testBit_or, hi.1], hi.2⟩⟩
    · have hne : i ≠ p := by intro e; subst i; simp [hp] at hi
      exact ⟨i, Or.inr ⟨by simp [cut, Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_xor, hi.1, bnext i hne], hi.2⟩⟩

def pivotSearch : Nat → Nat → Nat → Nat
  | 0, _, offset => offset
  | fuel + 1, mask, offset =>
      let shift := (1 : Nat) <<< fuel
      let high := mask >>> shift
      if high == 0 then pivotSearch fuel mask offset
      else pivotSearch fuel high (offset + shift)

def pivotIndex (mask : Nat) : Nat := pivotSearch 11 mask 0

def Clause.resolve (a b : Clause) : Clause :=
  let forward := a.pos &&& b.neg
  if forward = 0 then b.cut a (pivotIndex (b.pos &&& a.neg))
  else a.cut b (pivotIndex forward)

theorem Clause.holds_resolve {a b : Clause} {v} (ha : a.Holds v) (hb : b.Holds v) :
    (a.resolve b).Holds v := by
  by_cases zero : a.pos &&& b.neg = 0
  · simpa only [resolve, zero, if_true] using holds_cut (pivotIndex (b.pos &&& a.neg)) hb ha
  · simpa only [resolve, zero, if_false] using holds_cut (pivotIndex (a.pos &&& b.neg)) ha hb

def taut : Clause := ⟨1, 1⟩

theorem holds_taut (v : Nat → Bool) : taut.Holds v := by
  refine ⟨0, ?_⟩
  cases v 0 <;> decide

def readClause (db : Array Clause) (id : Nat) := db[id]?.getD taut

def Valid (v : Nat → Bool) (db : Array Clause) := ∀ c ∈ db, c.Holds v

theorem holds_read {db : Array Clause} {v} (h : Valid v db) (id : Nat) :
    (readClause db id).Holds v := by
  by_cases hi : id < db.size
  · simpa [readClause, Array.getElem?_eq_getElem hi] using h db[id] (Array.getElem_mem hi)
  · simpa [readClause, Array.getElem?_eq_none (by omega : db.size ≤ id)] using holds_taut v

def withParents (db : Array Clause) : Clause → List Nat → Clause
  | a, [] => a
  | a, i :: is => withParents db (a.resolve (readClause db i)) is

theorem holds_parents {db : Array Clause} {v} (hd : Valid v db)
    (is : List Nat) (a : Clause) (ha : a.Holds v) : (withParents db a is).Holds v := by
  induction is generalizing a with
  | nil => exact ha
  | cons i is ih => exact ih _ (Clause.holds_resolve ha (holds_read hd i))

structure Step where
  first : Nat
  rest : List Nat
  weaken : Clause

def next (db : Array Clause) (s : Step) : Array Clause :=
  db.push ((withParents db (readClause db s.first) s.rest).both s.weaken)

theorem valid_next {db : Array Clause} {v} (hd : Valid v db) (s : Step) : Valid v (next db s) := by
  intro c hc
  rcases Array.mem_push.mp hc with h | h
  · exact hd c h
  · subst c
    exact Clause.holds_both_left _ (holds_parents hd s.rest _ (holds_read hd s.first))

def replay (db : Array Clause) : List Step → Array Clause
  | [] => db
  | s :: ss => replay (next db s) ss

theorem valid_replay {v} (ss : List Step) (db : Array Clause) (hd : Valid v db) :
    Valid v (replay db ss) := by
  induction ss generalizing db with
  | nil => exact hd
  | cons s ss ih => exact ih _ (valid_next hd s)

def empty : Clause := ⟨0, 0⟩

theorem no_empty {v} : ¬ empty.Holds v := by
  simp [empty, Clause.Holds]

theorem refute {v} (db : Array Clause) (ss : List Step) (id : Nat)
    (h : readClause (replay db ss) id = empty) : ¬ Valid v db := by
  intro hd
  exact no_empty (h ▸ holds_read (valid_replay ss _ hd) id)

end Fleet107


namespace OMA.E107ReachCNF
open OMA.E107ReachBridge
open Fleet107

inductive Atom where
  | unused
  | orient (a b c : Point)
  | upper (a c d : Point)
  | lower (a c d : Point)
  | endpoint (a d : Point)
  | five (a d e : Point)
  deriving Inhabited, DecidableEq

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

private def pairs (n : Nat) := n * (n-1) / 2
private def triples (n : Nat) := n * (n-1) * (n-2) / 6

private def lexTriple (n a b c : Nat) : Nat :=
  triples n - triples (n-a) + (pairs (n-1-a) - pairs (n-b)) + (c-b)

private def shortChainId (a c d : Point) :=
  561 + 2 * (lexTriple 15 a.val (c.val-1) (d.val-1) - 1)

private def endpointId (a d : Point) :=
  1471 + (455 - triples (15-a.val)) + (pairs (14-a.val) - pairs (17-d.val))

def Atom.index : Atom → Nat
  | .unused => 0
  | .orient a b c => lexTriple 16 a.val b.val c.val
  | .upper a c d => shortChainId a c d
  | .lower a c d => shortChainId a c d + 1
  | .endpoint a d => endpointId a d
  | .five a d e => endpointId a d + (e.val-d.val)

def Atom.OK : Atom → Bool
  | .unused => true
  | .orient a b c => decide (a < b ∧ b < c)
  | .upper a c d | .lower a c d => decide (a.val + 2 ≤ c.val ∧ c < d)
  | .endpoint a d => decide (a.val + 3 ≤ d.val)
  | .five a d e => decide (a.val + 3 ≤ d.val ∧ d < e)

abbrev tabRead (x : Atom) := entries[x.index]?

structure Segment (α : Type) where
  values : List α
  count : Nat
  lookup : Nat → Option α
  length_eq : values.length = count
  lookup_eq : ∀ i, values[i]? = lookup i

def Segment.leaf (n : Nat) (xs : List α) (hn : xs.length = n) : Segment α :=
  ⟨xs, n, fun i => xs[i]?, hn, fun _ => rfl⟩

def Segment.join (n : Nat) (l r : Segment α) (hn : l.count + r.count = n) :
    Segment α where
  values := l.values ++ r.values
  count := n
  lookup i := if i < l.count then l.lookup i else r.lookup (i-l.count)
  length_eq := by rw [List.length_append,l.length_eq,r.length_eq,hn]
  lookup_eq i := by
    by_cases hi : i < l.count
    · rw [if_pos hi, List.getElem?_append_left (l.length_eq.symm ▸ hi)]
      exact l.lookup_eq i
    · rw [if_neg hi, List.getElem?_append_right (l.length_eq.symm ▸ Nat.le_of_not_gt hi),
          l.length_eq]
      exact r.lookup_eq _

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem arrayReadOfListEq (a : Array α) (xs : List α) (h : a.toList = xs) (i : Nat) :
    a[i]? = xs[i]? := by rw [← h, Array.getElem?_toList]

private def atomBlock0to15 : Segment Atom := Segment.leaf 15 [.unused, .orient 0 1 2, .orient 0 1 3, .orient 0 1 4, .orient 0 1 5, .orient 0 1 6, .orient 0 1 7, .orient 0 1 8, .orient 0 1 9, .orient 0 1 10, .orient 0 1 11, .orient 0 1 12, .orient 0 1 13, .orient 0 1 14, .orient 0 1 15] rfl
private def atomBlock15to30 : Segment Atom := Segment.leaf 15 [.orient 0 2 3, .orient 0 2 4, .orient 0 2 5, .orient 0 2 6, .orient 0 2 7, .orient 0 2 8, .orient 0 2 9, .orient 0 2 10, .orient 0 2 11, .orient 0 2 12, .orient 0 2 13, .orient 0 2 14, .orient 0 2 15, .orient 0 3 4, .orient 0 3 5] rfl
private def atomBlock0to30 : Segment Atom := Segment.join 30 atomBlock0to15 atomBlock15to30 rfl
private def atomBlock30to45 : Segment Atom := Segment.leaf 15 [.orient 0 3 6, .orient 0 3 7, .orient 0 3 8, .orient 0 3 9, .orient 0 3 10, .orient 0 3 11, .orient 0 3 12, .orient 0 3 13, .orient 0 3 14, .orient 0 3 15, .orient 0 4 5, .orient 0 4 6, .orient 0 4 7, .orient 0 4 8, .orient 0 4 9] rfl
private def atomBlock45to60 : Segment Atom := Segment.leaf 15 [.orient 0 4 10, .orient 0 4 11, .orient 0 4 12, .orient 0 4 13, .orient 0 4 14, .orient 0 4 15, .orient 0 5 6, .orient 0 5 7, .orient 0 5 8, .orient 0 5 9, .orient 0 5 10, .orient 0 5 11, .orient 0 5 12, .orient 0 5 13, .orient 0 5 14] rfl
private def atomBlock30to60 : Segment Atom := Segment.join 30 atomBlock30to45 atomBlock45to60 rfl
private def atomBlock0to60 : Segment Atom := Segment.join 60 atomBlock0to30 atomBlock30to60 rfl
private def atomBlock60to75 : Segment Atom := Segment.leaf 15 [.orient 0 5 15, .orient 0 6 7, .orient 0 6 8, .orient 0 6 9, .orient 0 6 10, .orient 0 6 11, .orient 0 6 12, .orient 0 6 13, .orient 0 6 14, .orient 0 6 15, .orient 0 7 8, .orient 0 7 9, .orient 0 7 10, .orient 0 7 11, .orient 0 7 12] rfl
private def atomBlock75to90 : Segment Atom := Segment.leaf 15 [.orient 0 7 13, .orient 0 7 14, .orient 0 7 15, .orient 0 8 9, .orient 0 8 10, .orient 0 8 11, .orient 0 8 12, .orient 0 8 13, .orient 0 8 14, .orient 0 8 15, .orient 0 9 10, .orient 0 9 11, .orient 0 9 12, .orient 0 9 13, .orient 0 9 14] rfl
private def atomBlock60to90 : Segment Atom := Segment.join 30 atomBlock60to75 atomBlock75to90 rfl
private def atomBlock90to105 : Segment Atom := Segment.leaf 15 [.orient 0 9 15, .orient 0 10 11, .orient 0 10 12, .orient 0 10 13, .orient 0 10 14, .orient 0 10 15, .orient 0 11 12, .orient 0 11 13, .orient 0 11 14, .orient 0 11 15, .orient 0 12 13, .orient 0 12 14, .orient 0 12 15, .orient 0 13 14, .orient 0 13 15] rfl
private def atomBlock105to120 : Segment Atom := Segment.leaf 15 [.orient 0 14 15, .orient 1 2 3, .orient 1 2 4, .orient 1 2 5, .orient 1 2 6, .orient 1 2 7, .orient 1 2 8, .orient 1 2 9, .orient 1 2 10, .orient 1 2 11, .orient 1 2 12, .orient 1 2 13, .orient 1 2 14, .orient 1 2 15, .orient 1 3 4] rfl
private def atomBlock90to120 : Segment Atom := Segment.join 30 atomBlock90to105 atomBlock105to120 rfl
private def atomBlock60to120 : Segment Atom := Segment.join 60 atomBlock60to90 atomBlock90to120 rfl
private def atomBlock0to120 : Segment Atom := Segment.join 120 atomBlock0to60 atomBlock60to120 rfl
private def atomBlock120to135 : Segment Atom := Segment.leaf 15 [.orient 1 3 5, .orient 1 3 6, .orient 1 3 7, .orient 1 3 8, .orient 1 3 9, .orient 1 3 10, .orient 1 3 11, .orient 1 3 12, .orient 1 3 13, .orient 1 3 14, .orient 1 3 15, .orient 1 4 5, .orient 1 4 6, .orient 1 4 7, .orient 1 4 8] rfl
private def atomBlock135to150 : Segment Atom := Segment.leaf 15 [.orient 1 4 9, .orient 1 4 10, .orient 1 4 11, .orient 1 4 12, .orient 1 4 13, .orient 1 4 14, .orient 1 4 15, .orient 1 5 6, .orient 1 5 7, .orient 1 5 8, .orient 1 5 9, .orient 1 5 10, .orient 1 5 11, .orient 1 5 12, .orient 1 5 13] rfl
private def atomBlock120to150 : Segment Atom := Segment.join 30 atomBlock120to135 atomBlock135to150 rfl
private def atomBlock150to165 : Segment Atom := Segment.leaf 15 [.orient 1 5 14, .orient 1 5 15, .orient 1 6 7, .orient 1 6 8, .orient 1 6 9, .orient 1 6 10, .orient 1 6 11, .orient 1 6 12, .orient 1 6 13, .orient 1 6 14, .orient 1 6 15, .orient 1 7 8, .orient 1 7 9, .orient 1 7 10, .orient 1 7 11] rfl
private def atomBlock165to180 : Segment Atom := Segment.leaf 15 [.orient 1 7 12, .orient 1 7 13, .orient 1 7 14, .orient 1 7 15, .orient 1 8 9, .orient 1 8 10, .orient 1 8 11, .orient 1 8 12, .orient 1 8 13, .orient 1 8 14, .orient 1 8 15, .orient 1 9 10, .orient 1 9 11, .orient 1 9 12, .orient 1 9 13] rfl
private def atomBlock150to180 : Segment Atom := Segment.join 30 atomBlock150to165 atomBlock165to180 rfl
private def atomBlock120to180 : Segment Atom := Segment.join 60 atomBlock120to150 atomBlock150to180 rfl
private def atomBlock180to195 : Segment Atom := Segment.leaf 15 [.orient 1 9 14, .orient 1 9 15, .orient 1 10 11, .orient 1 10 12, .orient 1 10 13, .orient 1 10 14, .orient 1 10 15, .orient 1 11 12, .orient 1 11 13, .orient 1 11 14, .orient 1 11 15, .orient 1 12 13, .orient 1 12 14, .orient 1 12 15, .orient 1 13 14] rfl
private def atomBlock195to210 : Segment Atom := Segment.leaf 15 [.orient 1 13 15, .orient 1 14 15, .orient 2 3 4, .orient 2 3 5, .orient 2 3 6, .orient 2 3 7, .orient 2 3 8, .orient 2 3 9, .orient 2 3 10, .orient 2 3 11, .orient 2 3 12, .orient 2 3 13, .orient 2 3 14, .orient 2 3 15, .orient 2 4 5] rfl
private def atomBlock180to210 : Segment Atom := Segment.join 30 atomBlock180to195 atomBlock195to210 rfl
private def atomBlock210to225 : Segment Atom := Segment.leaf 15 [.orient 2 4 6, .orient 2 4 7, .orient 2 4 8, .orient 2 4 9, .orient 2 4 10, .orient 2 4 11, .orient 2 4 12, .orient 2 4 13, .orient 2 4 14, .orient 2 4 15, .orient 2 5 6, .orient 2 5 7, .orient 2 5 8, .orient 2 5 9, .orient 2 5 10] rfl
private def atomBlock225to240 : Segment Atom := Segment.leaf 15 [.orient 2 5 11, .orient 2 5 12, .orient 2 5 13, .orient 2 5 14, .orient 2 5 15, .orient 2 6 7, .orient 2 6 8, .orient 2 6 9, .orient 2 6 10, .orient 2 6 11, .orient 2 6 12, .orient 2 6 13, .orient 2 6 14, .orient 2 6 15, .orient 2 7 8] rfl
private def atomBlock210to240 : Segment Atom := Segment.join 30 atomBlock210to225 atomBlock225to240 rfl
private def atomBlock180to240 : Segment Atom := Segment.join 60 atomBlock180to210 atomBlock210to240 rfl
private def atomBlock120to240 : Segment Atom := Segment.join 120 atomBlock120to180 atomBlock180to240 rfl
private def atomBlock0to240 : Segment Atom := Segment.join 240 atomBlock0to120 atomBlock120to240 rfl
private def atomBlock240to255 : Segment Atom := Segment.leaf 15 [.orient 2 7 9, .orient 2 7 10, .orient 2 7 11, .orient 2 7 12, .orient 2 7 13, .orient 2 7 14, .orient 2 7 15, .orient 2 8 9, .orient 2 8 10, .orient 2 8 11, .orient 2 8 12, .orient 2 8 13, .orient 2 8 14, .orient 2 8 15, .orient 2 9 10] rfl
private def atomBlock255to270 : Segment Atom := Segment.leaf 15 [.orient 2 9 11, .orient 2 9 12, .orient 2 9 13, .orient 2 9 14, .orient 2 9 15, .orient 2 10 11, .orient 2 10 12, .orient 2 10 13, .orient 2 10 14, .orient 2 10 15, .orient 2 11 12, .orient 2 11 13, .orient 2 11 14, .orient 2 11 15, .orient 2 12 13] rfl
private def atomBlock240to270 : Segment Atom := Segment.join 30 atomBlock240to255 atomBlock255to270 rfl
private def atomBlock270to285 : Segment Atom := Segment.leaf 15 [.orient 2 12 14, .orient 2 12 15, .orient 2 13 14, .orient 2 13 15, .orient 2 14 15, .orient 3 4 5, .orient 3 4 6, .orient 3 4 7, .orient 3 4 8, .orient 3 4 9, .orient 3 4 10, .orient 3 4 11, .orient 3 4 12, .orient 3 4 13, .orient 3 4 14] rfl
private def atomBlock285to300 : Segment Atom := Segment.leaf 15 [.orient 3 4 15, .orient 3 5 6, .orient 3 5 7, .orient 3 5 8, .orient 3 5 9, .orient 3 5 10, .orient 3 5 11, .orient 3 5 12, .orient 3 5 13, .orient 3 5 14, .orient 3 5 15, .orient 3 6 7, .orient 3 6 8, .orient 3 6 9, .orient 3 6 10] rfl
private def atomBlock270to300 : Segment Atom := Segment.join 30 atomBlock270to285 atomBlock285to300 rfl
private def atomBlock240to300 : Segment Atom := Segment.join 60 atomBlock240to270 atomBlock270to300 rfl
private def atomBlock300to315 : Segment Atom := Segment.leaf 15 [.orient 3 6 11, .orient 3 6 12, .orient 3 6 13, .orient 3 6 14, .orient 3 6 15, .orient 3 7 8, .orient 3 7 9, .orient 3 7 10, .orient 3 7 11, .orient 3 7 12, .orient 3 7 13, .orient 3 7 14, .orient 3 7 15, .orient 3 8 9, .orient 3 8 10] rfl
private def atomBlock315to330 : Segment Atom := Segment.leaf 15 [.orient 3 8 11, .orient 3 8 12, .orient 3 8 13, .orient 3 8 14, .orient 3 8 15, .orient 3 9 10, .orient 3 9 11, .orient 3 9 12, .orient 3 9 13, .orient 3 9 14, .orient 3 9 15, .orient 3 10 11, .orient 3 10 12, .orient 3 10 13, .orient 3 10 14] rfl
private def atomBlock300to330 : Segment Atom := Segment.join 30 atomBlock300to315 atomBlock315to330 rfl
private def atomBlock330to345 : Segment Atom := Segment.leaf 15 [.orient 3 10 15, .orient 3 11 12, .orient 3 11 13, .orient 3 11 14, .orient 3 11 15, .orient 3 12 13, .orient 3 12 14, .orient 3 12 15, .orient 3 13 14, .orient 3 13 15, .orient 3 14 15, .orient 4 5 6, .orient 4 5 7, .orient 4 5 8, .orient 4 5 9] rfl
private def atomBlock345to360 : Segment Atom := Segment.leaf 15 [.orient 4 5 10, .orient 4 5 11, .orient 4 5 12, .orient 4 5 13, .orient 4 5 14, .orient 4 5 15, .orient 4 6 7, .orient 4 6 8, .orient 4 6 9, .orient 4 6 10, .orient 4 6 11, .orient 4 6 12, .orient 4 6 13, .orient 4 6 14, .orient 4 6 15] rfl
private def atomBlock330to360 : Segment Atom := Segment.join 30 atomBlock330to345 atomBlock345to360 rfl
private def atomBlock300to360 : Segment Atom := Segment.join 60 atomBlock300to330 atomBlock330to360 rfl
private def atomBlock240to360 : Segment Atom := Segment.join 120 atomBlock240to300 atomBlock300to360 rfl
private def atomBlock360to375 : Segment Atom := Segment.leaf 15 [.orient 4 7 8, .orient 4 7 9, .orient 4 7 10, .orient 4 7 11, .orient 4 7 12, .orient 4 7 13, .orient 4 7 14, .orient 4 7 15, .orient 4 8 9, .orient 4 8 10, .orient 4 8 11, .orient 4 8 12, .orient 4 8 13, .orient 4 8 14, .orient 4 8 15] rfl
private def atomBlock375to390 : Segment Atom := Segment.leaf 15 [.orient 4 9 10, .orient 4 9 11, .orient 4 9 12, .orient 4 9 13, .orient 4 9 14, .orient 4 9 15, .orient 4 10 11, .orient 4 10 12, .orient 4 10 13, .orient 4 10 14, .orient 4 10 15, .orient 4 11 12, .orient 4 11 13, .orient 4 11 14, .orient 4 11 15] rfl
private def atomBlock360to390 : Segment Atom := Segment.join 30 atomBlock360to375 atomBlock375to390 rfl
private def atomBlock390to405 : Segment Atom := Segment.leaf 15 [.orient 4 12 13, .orient 4 12 14, .orient 4 12 15, .orient 4 13 14, .orient 4 13 15, .orient 4 14 15, .orient 5 6 7, .orient 5 6 8, .orient 5 6 9, .orient 5 6 10, .orient 5 6 11, .orient 5 6 12, .orient 5 6 13, .orient 5 6 14, .orient 5 6 15] rfl
private def atomBlock405to420 : Segment Atom := Segment.leaf 15 [.orient 5 7 8, .orient 5 7 9, .orient 5 7 10, .orient 5 7 11, .orient 5 7 12, .orient 5 7 13, .orient 5 7 14, .orient 5 7 15, .orient 5 8 9, .orient 5 8 10, .orient 5 8 11, .orient 5 8 12, .orient 5 8 13, .orient 5 8 14, .orient 5 8 15] rfl
private def atomBlock390to420 : Segment Atom := Segment.join 30 atomBlock390to405 atomBlock405to420 rfl
private def atomBlock360to420 : Segment Atom := Segment.join 60 atomBlock360to390 atomBlock390to420 rfl
private def atomBlock420to435 : Segment Atom := Segment.leaf 15 [.orient 5 9 10, .orient 5 9 11, .orient 5 9 12, .orient 5 9 13, .orient 5 9 14, .orient 5 9 15, .orient 5 10 11, .orient 5 10 12, .orient 5 10 13, .orient 5 10 14, .orient 5 10 15, .orient 5 11 12, .orient 5 11 13, .orient 5 11 14, .orient 5 11 15] rfl
private def atomBlock435to450 : Segment Atom := Segment.leaf 15 [.orient 5 12 13, .orient 5 12 14, .orient 5 12 15, .orient 5 13 14, .orient 5 13 15, .orient 5 14 15, .orient 6 7 8, .orient 6 7 9, .orient 6 7 10, .orient 6 7 11, .orient 6 7 12, .orient 6 7 13, .orient 6 7 14, .orient 6 7 15, .orient 6 8 9] rfl
private def atomBlock420to450 : Segment Atom := Segment.join 30 atomBlock420to435 atomBlock435to450 rfl
private def atomBlock450to465 : Segment Atom := Segment.leaf 15 [.orient 6 8 10, .orient 6 8 11, .orient 6 8 12, .orient 6 8 13, .orient 6 8 14, .orient 6 8 15, .orient 6 9 10, .orient 6 9 11, .orient 6 9 12, .orient 6 9 13, .orient 6 9 14, .orient 6 9 15, .orient 6 10 11, .orient 6 10 12, .orient 6 10 13] rfl
private def atomBlock465to481 : Segment Atom := Segment.leaf 16 [.orient 6 10 14, .orient 6 10 15, .orient 6 11 12, .orient 6 11 13, .orient 6 11 14, .orient 6 11 15, .orient 6 12 13, .orient 6 12 14, .orient 6 12 15, .orient 6 13 14, .orient 6 13 15, .orient 6 14 15, .orient 7 8 9, .orient 7 8 10, .orient 7 8 11, .orient 7 8 12] rfl
private def atomBlock450to481 : Segment Atom := Segment.join 31 atomBlock450to465 atomBlock465to481 rfl
private def atomBlock420to481 : Segment Atom := Segment.join 61 atomBlock420to450 atomBlock450to481 rfl
private def atomBlock360to481 : Segment Atom := Segment.join 121 atomBlock360to420 atomBlock420to481 rfl
private def atomBlock240to481 : Segment Atom := Segment.join 241 atomBlock240to360 atomBlock360to481 rfl
private def atomBlock0to481 : Segment Atom := Segment.join 481 atomBlock0to240 atomBlock240to481 rfl
private def atomBlock481to496 : Segment Atom := Segment.leaf 15 [.orient 7 8 13, .orient 7 8 14, .orient 7 8 15, .orient 7 9 10, .orient 7 9 11, .orient 7 9 12, .orient 7 9 13, .orient 7 9 14, .orient 7 9 15, .orient 7 10 11, .orient 7 10 12, .orient 7 10 13, .orient 7 10 14, .orient 7 10 15, .orient 7 11 12] rfl
private def atomBlock496to511 : Segment Atom := Segment.leaf 15 [.orient 7 11 13, .orient 7 11 14, .orient 7 11 15, .orient 7 12 13, .orient 7 12 14, .orient 7 12 15, .orient 7 13 14, .orient 7 13 15, .orient 7 14 15, .orient 8 9 10, .orient 8 9 11, .orient 8 9 12, .orient 8 9 13, .orient 8 9 14, .orient 8 9 15] rfl
private def atomBlock481to511 : Segment Atom := Segment.join 30 atomBlock481to496 atomBlock496to511 rfl
private def atomBlock511to526 : Segment Atom := Segment.leaf 15 [.orient 8 10 11, .orient 8 10 12, .orient 8 10 13, .orient 8 10 14, .orient 8 10 15, .orient 8 11 12, .orient 8 11 13, .orient 8 11 14, .orient 8 11 15, .orient 8 12 13, .orient 8 12 14, .orient 8 12 15, .orient 8 13 14, .orient 8 13 15, .orient 8 14 15] rfl
private def atomBlock526to541 : Segment Atom := Segment.leaf 15 [.orient 9 10 11, .orient 9 10 12, .orient 9 10 13, .orient 9 10 14, .orient 9 10 15, .orient 9 11 12, .orient 9 11 13, .orient 9 11 14, .orient 9 11 15, .orient 9 12 13, .orient 9 12 14, .orient 9 12 15, .orient 9 13 14, .orient 9 13 15, .orient 9 14 15] rfl
private def atomBlock511to541 : Segment Atom := Segment.join 30 atomBlock511to526 atomBlock526to541 rfl
private def atomBlock481to541 : Segment Atom := Segment.join 60 atomBlock481to511 atomBlock511to541 rfl
private def atomBlock541to556 : Segment Atom := Segment.leaf 15 [.orient 10 11 12, .orient 10 11 13, .orient 10 11 14, .orient 10 11 15, .orient 10 12 13, .orient 10 12 14, .orient 10 12 15, .orient 10 13 14, .orient 10 13 15, .orient 10 14 15, .orient 11 12 13, .orient 11 12 14, .orient 11 12 15, .orient 11 13 14, .orient 11 13 15] rfl
private def atomBlock556to571 : Segment Atom := Segment.leaf 15 [.orient 11 14 15, .orient 12 13 14, .orient 12 13 15, .orient 12 14 15, .orient 13 14 15, .upper 0 2 3, .lower 0 2 3, .upper 0 2 4, .lower 0 2 4, .upper 0 2 5, .lower 0 2 5, .upper 0 2 6, .lower 0 2 6, .upper 0 2 7, .lower 0 2 7] rfl
private def atomBlock541to571 : Segment Atom := Segment.join 30 atomBlock541to556 atomBlock556to571 rfl
private def atomBlock571to586 : Segment Atom := Segment.leaf 15 [.upper 0 2 8, .lower 0 2 8, .upper 0 2 9, .lower 0 2 9, .upper 0 2 10, .lower 0 2 10, .upper 0 2 11, .lower 0 2 11, .upper 0 2 12, .lower 0 2 12, .upper 0 2 13, .lower 0 2 13, .upper 0 2 14, .lower 0 2 14, .upper 0 2 15] rfl
private def atomBlock586to601 : Segment Atom := Segment.leaf 15 [.lower 0 2 15, .upper 0 3 4, .lower 0 3 4, .upper 0 3 5, .lower 0 3 5, .upper 0 3 6, .lower 0 3 6, .upper 0 3 7, .lower 0 3 7, .upper 0 3 8, .lower 0 3 8, .upper 0 3 9, .lower 0 3 9, .upper 0 3 10, .lower 0 3 10] rfl
private def atomBlock571to601 : Segment Atom := Segment.join 30 atomBlock571to586 atomBlock586to601 rfl
private def atomBlock541to601 : Segment Atom := Segment.join 60 atomBlock541to571 atomBlock571to601 rfl
private def atomBlock481to601 : Segment Atom := Segment.join 120 atomBlock481to541 atomBlock541to601 rfl
private def atomBlock601to616 : Segment Atom := Segment.leaf 15 [.upper 0 3 11, .lower 0 3 11, .upper 0 3 12, .lower 0 3 12, .upper 0 3 13, .lower 0 3 13, .upper 0 3 14, .lower 0 3 14, .upper 0 3 15, .lower 0 3 15, .upper 0 4 5, .lower 0 4 5, .upper 0 4 6, .lower 0 4 6, .upper 0 4 7] rfl
private def atomBlock616to631 : Segment Atom := Segment.leaf 15 [.lower 0 4 7, .upper 0 4 8, .lower 0 4 8, .upper 0 4 9, .lower 0 4 9, .upper 0 4 10, .lower 0 4 10, .upper 0 4 11, .lower 0 4 11, .upper 0 4 12, .lower 0 4 12, .upper 0 4 13, .lower 0 4 13, .upper 0 4 14, .lower 0 4 14] rfl
private def atomBlock601to631 : Segment Atom := Segment.join 30 atomBlock601to616 atomBlock616to631 rfl
private def atomBlock631to646 : Segment Atom := Segment.leaf 15 [.upper 0 4 15, .lower 0 4 15, .upper 0 5 6, .lower 0 5 6, .upper 0 5 7, .lower 0 5 7, .upper 0 5 8, .lower 0 5 8, .upper 0 5 9, .lower 0 5 9, .upper 0 5 10, .lower 0 5 10, .upper 0 5 11, .lower 0 5 11, .upper 0 5 12] rfl
private def atomBlock646to661 : Segment Atom := Segment.leaf 15 [.lower 0 5 12, .upper 0 5 13, .lower 0 5 13, .upper 0 5 14, .lower 0 5 14, .upper 0 5 15, .lower 0 5 15, .upper 0 6 7, .lower 0 6 7, .upper 0 6 8, .lower 0 6 8, .upper 0 6 9, .lower 0 6 9, .upper 0 6 10, .lower 0 6 10] rfl
private def atomBlock631to661 : Segment Atom := Segment.join 30 atomBlock631to646 atomBlock646to661 rfl
private def atomBlock601to661 : Segment Atom := Segment.join 60 atomBlock601to631 atomBlock631to661 rfl
private def atomBlock661to676 : Segment Atom := Segment.leaf 15 [.upper 0 6 11, .lower 0 6 11, .upper 0 6 12, .lower 0 6 12, .upper 0 6 13, .lower 0 6 13, .upper 0 6 14, .lower 0 6 14, .upper 0 6 15, .lower 0 6 15, .upper 0 7 8, .lower 0 7 8, .upper 0 7 9, .lower 0 7 9, .upper 0 7 10] rfl
private def atomBlock676to691 : Segment Atom := Segment.leaf 15 [.lower 0 7 10, .upper 0 7 11, .lower 0 7 11, .upper 0 7 12, .lower 0 7 12, .upper 0 7 13, .lower 0 7 13, .upper 0 7 14, .lower 0 7 14, .upper 0 7 15, .lower 0 7 15, .upper 0 8 9, .lower 0 8 9, .upper 0 8 10, .lower 0 8 10] rfl
private def atomBlock661to691 : Segment Atom := Segment.join 30 atomBlock661to676 atomBlock676to691 rfl
private def atomBlock691to706 : Segment Atom := Segment.leaf 15 [.upper 0 8 11, .lower 0 8 11, .upper 0 8 12, .lower 0 8 12, .upper 0 8 13, .lower 0 8 13, .upper 0 8 14, .lower 0 8 14, .upper 0 8 15, .lower 0 8 15, .upper 0 9 10, .lower 0 9 10, .upper 0 9 11, .lower 0 9 11, .upper 0 9 12] rfl
private def atomBlock706to722 : Segment Atom := Segment.leaf 16 [.lower 0 9 12, .upper 0 9 13, .lower 0 9 13, .upper 0 9 14, .lower 0 9 14, .upper 0 9 15, .lower 0 9 15, .upper 0 10 11, .lower 0 10 11, .upper 0 10 12, .lower 0 10 12, .upper 0 10 13, .lower 0 10 13, .upper 0 10 14, .lower 0 10 14, .upper 0 10 15] rfl
private def atomBlock691to722 : Segment Atom := Segment.join 31 atomBlock691to706 atomBlock706to722 rfl
private def atomBlock661to722 : Segment Atom := Segment.join 61 atomBlock661to691 atomBlock691to722 rfl
private def atomBlock601to722 : Segment Atom := Segment.join 121 atomBlock601to661 atomBlock661to722 rfl
private def atomBlock481to722 : Segment Atom := Segment.join 241 atomBlock481to601 atomBlock601to722 rfl
private def atomBlock722to737 : Segment Atom := Segment.leaf 15 [.lower 0 10 15, .upper 0 11 12, .lower 0 11 12, .upper 0 11 13, .lower 0 11 13, .upper 0 11 14, .lower 0 11 14, .upper 0 11 15, .lower 0 11 15, .upper 0 12 13, .lower 0 12 13, .upper 0 12 14, .lower 0 12 14, .upper 0 12 15, .lower 0 12 15] rfl
private def atomBlock737to752 : Segment Atom := Segment.leaf 15 [.upper 0 13 14, .lower 0 13 14, .upper 0 13 15, .lower 0 13 15, .upper 0 14 15, .lower 0 14 15, .upper 1 3 4, .lower 1 3 4, .upper 1 3 5, .lower 1 3 5, .upper 1 3 6, .lower 1 3 6, .upper 1 3 7, .lower 1 3 7, .upper 1 3 8] rfl
private def atomBlock722to752 : Segment Atom := Segment.join 30 atomBlock722to737 atomBlock737to752 rfl
private def atomBlock752to767 : Segment Atom := Segment.leaf 15 [.lower 1 3 8, .upper 1 3 9, .lower 1 3 9, .upper 1 3 10, .lower 1 3 10, .upper 1 3 11, .lower 1 3 11, .upper 1 3 12, .lower 1 3 12, .upper 1 3 13, .lower 1 3 13, .upper 1 3 14, .lower 1 3 14, .upper 1 3 15, .lower 1 3 15] rfl
private def atomBlock767to782 : Segment Atom := Segment.leaf 15 [.upper 1 4 5, .lower 1 4 5, .upper 1 4 6, .lower 1 4 6, .upper 1 4 7, .lower 1 4 7, .upper 1 4 8, .lower 1 4 8, .upper 1 4 9, .lower 1 4 9, .upper 1 4 10, .lower 1 4 10, .upper 1 4 11, .lower 1 4 11, .upper 1 4 12] rfl
private def atomBlock752to782 : Segment Atom := Segment.join 30 atomBlock752to767 atomBlock767to782 rfl
private def atomBlock722to782 : Segment Atom := Segment.join 60 atomBlock722to752 atomBlock752to782 rfl
private def atomBlock782to797 : Segment Atom := Segment.leaf 15 [.lower 1 4 12, .upper 1 4 13, .lower 1 4 13, .upper 1 4 14, .lower 1 4 14, .upper 1 4 15, .lower 1 4 15, .upper 1 5 6, .lower 1 5 6, .upper 1 5 7, .lower 1 5 7, .upper 1 5 8, .lower 1 5 8, .upper 1 5 9, .lower 1 5 9] rfl
private def atomBlock797to812 : Segment Atom := Segment.leaf 15 [.upper 1 5 10, .lower 1 5 10, .upper 1 5 11, .lower 1 5 11, .upper 1 5 12, .lower 1 5 12, .upper 1 5 13, .lower 1 5 13, .upper 1 5 14, .lower 1 5 14, .upper 1 5 15, .lower 1 5 15, .upper 1 6 7, .lower 1 6 7, .upper 1 6 8] rfl
private def atomBlock782to812 : Segment Atom := Segment.join 30 atomBlock782to797 atomBlock797to812 rfl
private def atomBlock812to827 : Segment Atom := Segment.leaf 15 [.lower 1 6 8, .upper 1 6 9, .lower 1 6 9, .upper 1 6 10, .lower 1 6 10, .upper 1 6 11, .lower 1 6 11, .upper 1 6 12, .lower 1 6 12, .upper 1 6 13, .lower 1 6 13, .upper 1 6 14, .lower 1 6 14, .upper 1 6 15, .lower 1 6 15] rfl
private def atomBlock827to842 : Segment Atom := Segment.leaf 15 [.upper 1 7 8, .lower 1 7 8, .upper 1 7 9, .lower 1 7 9, .upper 1 7 10, .lower 1 7 10, .upper 1 7 11, .lower 1 7 11, .upper 1 7 12, .lower 1 7 12, .upper 1 7 13, .lower 1 7 13, .upper 1 7 14, .lower 1 7 14, .upper 1 7 15] rfl
private def atomBlock812to842 : Segment Atom := Segment.join 30 atomBlock812to827 atomBlock827to842 rfl
private def atomBlock782to842 : Segment Atom := Segment.join 60 atomBlock782to812 atomBlock812to842 rfl
private def atomBlock722to842 : Segment Atom := Segment.join 120 atomBlock722to782 atomBlock782to842 rfl
private def atomBlock842to857 : Segment Atom := Segment.leaf 15 [.lower 1 7 15, .upper 1 8 9, .lower 1 8 9, .upper 1 8 10, .lower 1 8 10, .upper 1 8 11, .lower 1 8 11, .upper 1 8 12, .lower 1 8 12, .upper 1 8 13, .lower 1 8 13, .upper 1 8 14, .lower 1 8 14, .upper 1 8 15, .lower 1 8 15] rfl
private def atomBlock857to872 : Segment Atom := Segment.leaf 15 [.upper 1 9 10, .lower 1 9 10, .upper 1 9 11, .lower 1 9 11, .upper 1 9 12, .lower 1 9 12, .upper 1 9 13, .lower 1 9 13, .upper 1 9 14, .lower 1 9 14, .upper 1 9 15, .lower 1 9 15, .upper 1 10 11, .lower 1 10 11, .upper 1 10 12] rfl
private def atomBlock842to872 : Segment Atom := Segment.join 30 atomBlock842to857 atomBlock857to872 rfl
private def atomBlock872to887 : Segment Atom := Segment.leaf 15 [.lower 1 10 12, .upper 1 10 13, .lower 1 10 13, .upper 1 10 14, .lower 1 10 14, .upper 1 10 15, .lower 1 10 15, .upper 1 11 12, .lower 1 11 12, .upper 1 11 13, .lower 1 11 13, .upper 1 11 14, .lower 1 11 14, .upper 1 11 15, .lower 1 11 15] rfl
private def atomBlock887to902 : Segment Atom := Segment.leaf 15 [.upper 1 12 13, .lower 1 12 13, .upper 1 12 14, .lower 1 12 14, .upper 1 12 15, .lower 1 12 15, .upper 1 13 14, .lower 1 13 14, .upper 1 13 15, .lower 1 13 15, .upper 1 14 15, .lower 1 14 15, .upper 2 4 5, .lower 2 4 5, .upper 2 4 6] rfl
private def atomBlock872to902 : Segment Atom := Segment.join 30 atomBlock872to887 atomBlock887to902 rfl
private def atomBlock842to902 : Segment Atom := Segment.join 60 atomBlock842to872 atomBlock872to902 rfl
private def atomBlock902to917 : Segment Atom := Segment.leaf 15 [.lower 2 4 6, .upper 2 4 7, .lower 2 4 7, .upper 2 4 8, .lower 2 4 8, .upper 2 4 9, .lower 2 4 9, .upper 2 4 10, .lower 2 4 10, .upper 2 4 11, .lower 2 4 11, .upper 2 4 12, .lower 2 4 12, .upper 2 4 13, .lower 2 4 13] rfl
private def atomBlock917to932 : Segment Atom := Segment.leaf 15 [.upper 2 4 14, .lower 2 4 14, .upper 2 4 15, .lower 2 4 15, .upper 2 5 6, .lower 2 5 6, .upper 2 5 7, .lower 2 5 7, .upper 2 5 8, .lower 2 5 8, .upper 2 5 9, .lower 2 5 9, .upper 2 5 10, .lower 2 5 10, .upper 2 5 11] rfl
private def atomBlock902to932 : Segment Atom := Segment.join 30 atomBlock902to917 atomBlock917to932 rfl
private def atomBlock932to947 : Segment Atom := Segment.leaf 15 [.lower 2 5 11, .upper 2 5 12, .lower 2 5 12, .upper 2 5 13, .lower 2 5 13, .upper 2 5 14, .lower 2 5 14, .upper 2 5 15, .lower 2 5 15, .upper 2 6 7, .lower 2 6 7, .upper 2 6 8, .lower 2 6 8, .upper 2 6 9, .lower 2 6 9] rfl
private def atomBlock947to963 : Segment Atom := Segment.leaf 16 [.upper 2 6 10, .lower 2 6 10, .upper 2 6 11, .lower 2 6 11, .upper 2 6 12, .lower 2 6 12, .upper 2 6 13, .lower 2 6 13, .upper 2 6 14, .lower 2 6 14, .upper 2 6 15, .lower 2 6 15, .upper 2 7 8, .lower 2 7 8, .upper 2 7 9, .lower 2 7 9] rfl
private def atomBlock932to963 : Segment Atom := Segment.join 31 atomBlock932to947 atomBlock947to963 rfl
private def atomBlock902to963 : Segment Atom := Segment.join 61 atomBlock902to932 atomBlock932to963 rfl
private def atomBlock842to963 : Segment Atom := Segment.join 121 atomBlock842to902 atomBlock902to963 rfl
private def atomBlock722to963 : Segment Atom := Segment.join 241 atomBlock722to842 atomBlock842to963 rfl
private def atomBlock481to963 : Segment Atom := Segment.join 482 atomBlock481to722 atomBlock722to963 rfl
private def atomBlock0to963 : Segment Atom := Segment.join 963 atomBlock0to481 atomBlock481to963 rfl
private def atomBlock963to978 : Segment Atom := Segment.leaf 15 [.upper 2 7 10, .lower 2 7 10, .upper 2 7 11, .lower 2 7 11, .upper 2 7 12, .lower 2 7 12, .upper 2 7 13, .lower 2 7 13, .upper 2 7 14, .lower 2 7 14, .upper 2 7 15, .lower 2 7 15, .upper 2 8 9, .lower 2 8 9, .upper 2 8 10] rfl
private def atomBlock978to993 : Segment Atom := Segment.leaf 15 [.lower 2 8 10, .upper 2 8 11, .lower 2 8 11, .upper 2 8 12, .lower 2 8 12, .upper 2 8 13, .lower 2 8 13, .upper 2 8 14, .lower 2 8 14, .upper 2 8 15, .lower 2 8 15, .upper 2 9 10, .lower 2 9 10, .upper 2 9 11, .lower 2 9 11] rfl
private def atomBlock963to993 : Segment Atom := Segment.join 30 atomBlock963to978 atomBlock978to993 rfl
private def atomBlock993to1008 : Segment Atom := Segment.leaf 15 [.upper 2 9 12, .lower 2 9 12, .upper 2 9 13, .lower 2 9 13, .upper 2 9 14, .lower 2 9 14, .upper 2 9 15, .lower 2 9 15, .upper 2 10 11, .lower 2 10 11, .upper 2 10 12, .lower 2 10 12, .upper 2 10 13, .lower 2 10 13, .upper 2 10 14] rfl
private def atomBlock1008to1023 : Segment Atom := Segment.leaf 15 [.lower 2 10 14, .upper 2 10 15, .lower 2 10 15, .upper 2 11 12, .lower 2 11 12, .upper 2 11 13, .lower 2 11 13, .upper 2 11 14, .lower 2 11 14, .upper 2 11 15, .lower 2 11 15, .upper 2 12 13, .lower 2 12 13, .upper 2 12 14, .lower 2 12 14] rfl
private def atomBlock993to1023 : Segment Atom := Segment.join 30 atomBlock993to1008 atomBlock1008to1023 rfl
private def atomBlock963to1023 : Segment Atom := Segment.join 60 atomBlock963to993 atomBlock993to1023 rfl
private def atomBlock1023to1038 : Segment Atom := Segment.leaf 15 [.upper 2 12 15, .lower 2 12 15, .upper 2 13 14, .lower 2 13 14, .upper 2 13 15, .lower 2 13 15, .upper 2 14 15, .lower 2 14 15, .upper 3 5 6, .lower 3 5 6, .upper 3 5 7, .lower 3 5 7, .upper 3 5 8, .lower 3 5 8, .upper 3 5 9] rfl
private def atomBlock1038to1053 : Segment Atom := Segment.leaf 15 [.lower 3 5 9, .upper 3 5 10, .lower 3 5 10, .upper 3 5 11, .lower 3 5 11, .upper 3 5 12, .lower 3 5 12, .upper 3 5 13, .lower 3 5 13, .upper 3 5 14, .lower 3 5 14, .upper 3 5 15, .lower 3 5 15, .upper 3 6 7, .lower 3 6 7] rfl
private def atomBlock1023to1053 : Segment Atom := Segment.join 30 atomBlock1023to1038 atomBlock1038to1053 rfl
private def atomBlock1053to1068 : Segment Atom := Segment.leaf 15 [.upper 3 6 8, .lower 3 6 8, .upper 3 6 9, .lower 3 6 9, .upper 3 6 10, .lower 3 6 10, .upper 3 6 11, .lower 3 6 11, .upper 3 6 12, .lower 3 6 12, .upper 3 6 13, .lower 3 6 13, .upper 3 6 14, .lower 3 6 14, .upper 3 6 15] rfl
private def atomBlock1068to1083 : Segment Atom := Segment.leaf 15 [.lower 3 6 15, .upper 3 7 8, .lower 3 7 8, .upper 3 7 9, .lower 3 7 9, .upper 3 7 10, .lower 3 7 10, .upper 3 7 11, .lower 3 7 11, .upper 3 7 12, .lower 3 7 12, .upper 3 7 13, .lower 3 7 13, .upper 3 7 14, .lower 3 7 14] rfl
private def atomBlock1053to1083 : Segment Atom := Segment.join 30 atomBlock1053to1068 atomBlock1068to1083 rfl
private def atomBlock1023to1083 : Segment Atom := Segment.join 60 atomBlock1023to1053 atomBlock1053to1083 rfl
private def atomBlock963to1083 : Segment Atom := Segment.join 120 atomBlock963to1023 atomBlock1023to1083 rfl
private def atomBlock1083to1098 : Segment Atom := Segment.leaf 15 [.upper 3 7 15, .lower 3 7 15, .upper 3 8 9, .lower 3 8 9, .upper 3 8 10, .lower 3 8 10, .upper 3 8 11, .lower 3 8 11, .upper 3 8 12, .lower 3 8 12, .upper 3 8 13, .lower 3 8 13, .upper 3 8 14, .lower 3 8 14, .upper 3 8 15] rfl
private def atomBlock1098to1113 : Segment Atom := Segment.leaf 15 [.lower 3 8 15, .upper 3 9 10, .lower 3 9 10, .upper 3 9 11, .lower 3 9 11, .upper 3 9 12, .lower 3 9 12, .upper 3 9 13, .lower 3 9 13, .upper 3 9 14, .lower 3 9 14, .upper 3 9 15, .lower 3 9 15, .upper 3 10 11, .lower 3 10 11] rfl
private def atomBlock1083to1113 : Segment Atom := Segment.join 30 atomBlock1083to1098 atomBlock1098to1113 rfl
private def atomBlock1113to1128 : Segment Atom := Segment.leaf 15 [.upper 3 10 12, .lower 3 10 12, .upper 3 10 13, .lower 3 10 13, .upper 3 10 14, .lower 3 10 14, .upper 3 10 15, .lower 3 10 15, .upper 3 11 12, .lower 3 11 12, .upper 3 11 13, .lower 3 11 13, .upper 3 11 14, .lower 3 11 14, .upper 3 11 15] rfl
private def atomBlock1128to1143 : Segment Atom := Segment.leaf 15 [.lower 3 11 15, .upper 3 12 13, .lower 3 12 13, .upper 3 12 14, .lower 3 12 14, .upper 3 12 15, .lower 3 12 15, .upper 3 13 14, .lower 3 13 14, .upper 3 13 15, .lower 3 13 15, .upper 3 14 15, .lower 3 14 15, .upper 4 6 7, .lower 4 6 7] rfl
private def atomBlock1113to1143 : Segment Atom := Segment.join 30 atomBlock1113to1128 atomBlock1128to1143 rfl
private def atomBlock1083to1143 : Segment Atom := Segment.join 60 atomBlock1083to1113 atomBlock1113to1143 rfl
private def atomBlock1143to1158 : Segment Atom := Segment.leaf 15 [.upper 4 6 8, .lower 4 6 8, .upper 4 6 9, .lower 4 6 9, .upper 4 6 10, .lower 4 6 10, .upper 4 6 11, .lower 4 6 11, .upper 4 6 12, .lower 4 6 12, .upper 4 6 13, .lower 4 6 13, .upper 4 6 14, .lower 4 6 14, .upper 4 6 15] rfl
private def atomBlock1158to1173 : Segment Atom := Segment.leaf 15 [.lower 4 6 15, .upper 4 7 8, .lower 4 7 8, .upper 4 7 9, .lower 4 7 9, .upper 4 7 10, .lower 4 7 10, .upper 4 7 11, .lower 4 7 11, .upper 4 7 12, .lower 4 7 12, .upper 4 7 13, .lower 4 7 13, .upper 4 7 14, .lower 4 7 14] rfl
private def atomBlock1143to1173 : Segment Atom := Segment.join 30 atomBlock1143to1158 atomBlock1158to1173 rfl
private def atomBlock1173to1188 : Segment Atom := Segment.leaf 15 [.upper 4 7 15, .lower 4 7 15, .upper 4 8 9, .lower 4 8 9, .upper 4 8 10, .lower 4 8 10, .upper 4 8 11, .lower 4 8 11, .upper 4 8 12, .lower 4 8 12, .upper 4 8 13, .lower 4 8 13, .upper 4 8 14, .lower 4 8 14, .upper 4 8 15] rfl
private def atomBlock1188to1203 : Segment Atom := Segment.leaf 15 [.lower 4 8 15, .upper 4 9 10, .lower 4 9 10, .upper 4 9 11, .lower 4 9 11, .upper 4 9 12, .lower 4 9 12, .upper 4 9 13, .lower 4 9 13, .upper 4 9 14, .lower 4 9 14, .upper 4 9 15, .lower 4 9 15, .upper 4 10 11, .lower 4 10 11] rfl
private def atomBlock1173to1203 : Segment Atom := Segment.join 30 atomBlock1173to1188 atomBlock1188to1203 rfl
private def atomBlock1143to1203 : Segment Atom := Segment.join 60 atomBlock1143to1173 atomBlock1173to1203 rfl
private def atomBlock1083to1203 : Segment Atom := Segment.join 120 atomBlock1083to1143 atomBlock1143to1203 rfl
private def atomBlock963to1203 : Segment Atom := Segment.join 240 atomBlock963to1083 atomBlock1083to1203 rfl
private def atomBlock1203to1218 : Segment Atom := Segment.leaf 15 [.upper 4 10 12, .lower 4 10 12, .upper 4 10 13, .lower 4 10 13, .upper 4 10 14, .lower 4 10 14, .upper 4 10 15, .lower 4 10 15, .upper 4 11 12, .lower 4 11 12, .upper 4 11 13, .lower 4 11 13, .upper 4 11 14, .lower 4 11 14, .upper 4 11 15] rfl
private def atomBlock1218to1233 : Segment Atom := Segment.leaf 15 [.lower 4 11 15, .upper 4 12 13, .lower 4 12 13, .upper 4 12 14, .lower 4 12 14, .upper 4 12 15, .lower 4 12 15, .upper 4 13 14, .lower 4 13 14, .upper 4 13 15, .lower 4 13 15, .upper 4 14 15, .lower 4 14 15, .upper 5 7 8, .lower 5 7 8] rfl
private def atomBlock1203to1233 : Segment Atom := Segment.join 30 atomBlock1203to1218 atomBlock1218to1233 rfl
private def atomBlock1233to1248 : Segment Atom := Segment.leaf 15 [.upper 5 7 9, .lower 5 7 9, .upper 5 7 10, .lower 5 7 10, .upper 5 7 11, .lower 5 7 11, .upper 5 7 12, .lower 5 7 12, .upper 5 7 13, .lower 5 7 13, .upper 5 7 14, .lower 5 7 14, .upper 5 7 15, .lower 5 7 15, .upper 5 8 9] rfl
private def atomBlock1248to1263 : Segment Atom := Segment.leaf 15 [.lower 5 8 9, .upper 5 8 10, .lower 5 8 10, .upper 5 8 11, .lower 5 8 11, .upper 5 8 12, .lower 5 8 12, .upper 5 8 13, .lower 5 8 13, .upper 5 8 14, .lower 5 8 14, .upper 5 8 15, .lower 5 8 15, .upper 5 9 10, .lower 5 9 10] rfl
private def atomBlock1233to1263 : Segment Atom := Segment.join 30 atomBlock1233to1248 atomBlock1248to1263 rfl
private def atomBlock1203to1263 : Segment Atom := Segment.join 60 atomBlock1203to1233 atomBlock1233to1263 rfl
private def atomBlock1263to1278 : Segment Atom := Segment.leaf 15 [.upper 5 9 11, .lower 5 9 11, .upper 5 9 12, .lower 5 9 12, .upper 5 9 13, .lower 5 9 13, .upper 5 9 14, .lower 5 9 14, .upper 5 9 15, .lower 5 9 15, .upper 5 10 11, .lower 5 10 11, .upper 5 10 12, .lower 5 10 12, .upper 5 10 13] rfl
private def atomBlock1278to1293 : Segment Atom := Segment.leaf 15 [.lower 5 10 13, .upper 5 10 14, .lower 5 10 14, .upper 5 10 15, .lower 5 10 15, .upper 5 11 12, .lower 5 11 12, .upper 5 11 13, .lower 5 11 13, .upper 5 11 14, .lower 5 11 14, .upper 5 11 15, .lower 5 11 15, .upper 5 12 13, .lower 5 12 13] rfl
private def atomBlock1263to1293 : Segment Atom := Segment.join 30 atomBlock1263to1278 atomBlock1278to1293 rfl
private def atomBlock1293to1308 : Segment Atom := Segment.leaf 15 [.upper 5 12 14, .lower 5 12 14, .upper 5 12 15, .lower 5 12 15, .upper 5 13 14, .lower 5 13 14, .upper 5 13 15, .lower 5 13 15, .upper 5 14 15, .lower 5 14 15, .upper 6 8 9, .lower 6 8 9, .upper 6 8 10, .lower 6 8 10, .upper 6 8 11] rfl
private def atomBlock1308to1323 : Segment Atom := Segment.leaf 15 [.lower 6 8 11, .upper 6 8 12, .lower 6 8 12, .upper 6 8 13, .lower 6 8 13, .upper 6 8 14, .lower 6 8 14, .upper 6 8 15, .lower 6 8 15, .upper 6 9 10, .lower 6 9 10, .upper 6 9 11, .lower 6 9 11, .upper 6 9 12, .lower 6 9 12] rfl
private def atomBlock1293to1323 : Segment Atom := Segment.join 30 atomBlock1293to1308 atomBlock1308to1323 rfl
private def atomBlock1263to1323 : Segment Atom := Segment.join 60 atomBlock1263to1293 atomBlock1293to1323 rfl
private def atomBlock1203to1323 : Segment Atom := Segment.join 120 atomBlock1203to1263 atomBlock1263to1323 rfl
private def atomBlock1323to1338 : Segment Atom := Segment.leaf 15 [.upper 6 9 13, .lower 6 9 13, .upper 6 9 14, .lower 6 9 14, .upper 6 9 15, .lower 6 9 15, .upper 6 10 11, .lower 6 10 11, .upper 6 10 12, .lower 6 10 12, .upper 6 10 13, .lower 6 10 13, .upper 6 10 14, .lower 6 10 14, .upper 6 10 15] rfl
private def atomBlock1338to1353 : Segment Atom := Segment.leaf 15 [.lower 6 10 15, .upper 6 11 12, .lower 6 11 12, .upper 6 11 13, .lower 6 11 13, .upper 6 11 14, .lower 6 11 14, .upper 6 11 15, .lower 6 11 15, .upper 6 12 13, .lower 6 12 13, .upper 6 12 14, .lower 6 12 14, .upper 6 12 15, .lower 6 12 15] rfl
private def atomBlock1323to1353 : Segment Atom := Segment.join 30 atomBlock1323to1338 atomBlock1338to1353 rfl
private def atomBlock1353to1368 : Segment Atom := Segment.leaf 15 [.upper 6 13 14, .lower 6 13 14, .upper 6 13 15, .lower 6 13 15, .upper 6 14 15, .lower 6 14 15, .upper 7 9 10, .lower 7 9 10, .upper 7 9 11, .lower 7 9 11, .upper 7 9 12, .lower 7 9 12, .upper 7 9 13, .lower 7 9 13, .upper 7 9 14] rfl
private def atomBlock1368to1383 : Segment Atom := Segment.leaf 15 [.lower 7 9 14, .upper 7 9 15, .lower 7 9 15, .upper 7 10 11, .lower 7 10 11, .upper 7 10 12, .lower 7 10 12, .upper 7 10 13, .lower 7 10 13, .upper 7 10 14, .lower 7 10 14, .upper 7 10 15, .lower 7 10 15, .upper 7 11 12, .lower 7 11 12] rfl
private def atomBlock1353to1383 : Segment Atom := Segment.join 30 atomBlock1353to1368 atomBlock1368to1383 rfl
private def atomBlock1323to1383 : Segment Atom := Segment.join 60 atomBlock1323to1353 atomBlock1353to1383 rfl
private def atomBlock1383to1398 : Segment Atom := Segment.leaf 15 [.upper 7 11 13, .lower 7 11 13, .upper 7 11 14, .lower 7 11 14, .upper 7 11 15, .lower 7 11 15, .upper 7 12 13, .lower 7 12 13, .upper 7 12 14, .lower 7 12 14, .upper 7 12 15, .lower 7 12 15, .upper 7 13 14, .lower 7 13 14, .upper 7 13 15] rfl
private def atomBlock1398to1413 : Segment Atom := Segment.leaf 15 [.lower 7 13 15, .upper 7 14 15, .lower 7 14 15, .upper 8 10 11, .lower 8 10 11, .upper 8 10 12, .lower 8 10 12, .upper 8 10 13, .lower 8 10 13, .upper 8 10 14, .lower 8 10 14, .upper 8 10 15, .lower 8 10 15, .upper 8 11 12, .lower 8 11 12] rfl
private def atomBlock1383to1413 : Segment Atom := Segment.join 30 atomBlock1383to1398 atomBlock1398to1413 rfl
private def atomBlock1413to1428 : Segment Atom := Segment.leaf 15 [.upper 8 11 13, .lower 8 11 13, .upper 8 11 14, .lower 8 11 14, .upper 8 11 15, .lower 8 11 15, .upper 8 12 13, .lower 8 12 13, .upper 8 12 14, .lower 8 12 14, .upper 8 12 15, .lower 8 12 15, .upper 8 13 14, .lower 8 13 14, .upper 8 13 15] rfl
private def atomBlock1428to1444 : Segment Atom := Segment.leaf 16 [.lower 8 13 15, .upper 8 14 15, .lower 8 14 15, .upper 9 11 12, .lower 9 11 12, .upper 9 11 13, .lower 9 11 13, .upper 9 11 14, .lower 9 11 14, .upper 9 11 15, .lower 9 11 15, .upper 9 12 13, .lower 9 12 13, .upper 9 12 14, .lower 9 12 14, .upper 9 12 15] rfl
private def atomBlock1413to1444 : Segment Atom := Segment.join 31 atomBlock1413to1428 atomBlock1428to1444 rfl
private def atomBlock1383to1444 : Segment Atom := Segment.join 61 atomBlock1383to1413 atomBlock1413to1444 rfl
private def atomBlock1323to1444 : Segment Atom := Segment.join 121 atomBlock1323to1383 atomBlock1383to1444 rfl
private def atomBlock1203to1444 : Segment Atom := Segment.join 241 atomBlock1203to1323 atomBlock1323to1444 rfl
private def atomBlock963to1444 : Segment Atom := Segment.join 481 atomBlock963to1203 atomBlock1203to1444 rfl
private def atomBlock1444to1459 : Segment Atom := Segment.leaf 15 [.lower 9 12 15, .upper 9 13 14, .lower 9 13 14, .upper 9 13 15, .lower 9 13 15, .upper 9 14 15, .lower 9 14 15, .upper 10 12 13, .lower 10 12 13, .upper 10 12 14, .lower 10 12 14, .upper 10 12 15, .lower 10 12 15, .upper 10 13 14, .lower 10 13 14] rfl
private def atomBlock1459to1474 : Segment Atom := Segment.leaf 15 [.upper 10 13 15, .lower 10 13 15, .upper 10 14 15, .lower 10 14 15, .upper 11 13 14, .lower 11 13 14, .upper 11 13 15, .lower 11 13 15, .upper 11 14 15, .lower 11 14 15, .upper 12 14 15, .lower 12 14 15, .endpoint 0 3, .five 0 3 4, .five 0 3 5] rfl
private def atomBlock1444to1474 : Segment Atom := Segment.join 30 atomBlock1444to1459 atomBlock1459to1474 rfl
private def atomBlock1474to1489 : Segment Atom := Segment.leaf 15 [.five 0 3 6, .five 0 3 7, .five 0 3 8, .five 0 3 9, .five 0 3 10, .five 0 3 11, .five 0 3 12, .five 0 3 13, .five 0 3 14, .five 0 3 15, .endpoint 0 4, .five 0 4 5, .five 0 4 6, .five 0 4 7, .five 0 4 8] rfl
private def atomBlock1489to1504 : Segment Atom := Segment.leaf 15 [.five 0 4 9, .five 0 4 10, .five 0 4 11, .five 0 4 12, .five 0 4 13, .five 0 4 14, .five 0 4 15, .endpoint 0 5, .five 0 5 6, .five 0 5 7, .five 0 5 8, .five 0 5 9, .five 0 5 10, .five 0 5 11, .five 0 5 12] rfl
private def atomBlock1474to1504 : Segment Atom := Segment.join 30 atomBlock1474to1489 atomBlock1489to1504 rfl
private def atomBlock1444to1504 : Segment Atom := Segment.join 60 atomBlock1444to1474 atomBlock1474to1504 rfl
private def atomBlock1504to1519 : Segment Atom := Segment.leaf 15 [.five 0 5 13, .five 0 5 14, .five 0 5 15, .endpoint 0 6, .five 0 6 7, .five 0 6 8, .five 0 6 9, .five 0 6 10, .five 0 6 11, .five 0 6 12, .five 0 6 13, .five 0 6 14, .five 0 6 15, .endpoint 0 7, .five 0 7 8] rfl
private def atomBlock1519to1534 : Segment Atom := Segment.leaf 15 [.five 0 7 9, .five 0 7 10, .five 0 7 11, .five 0 7 12, .five 0 7 13, .five 0 7 14, .five 0 7 15, .endpoint 0 8, .five 0 8 9, .five 0 8 10, .five 0 8 11, .five 0 8 12, .five 0 8 13, .five 0 8 14, .five 0 8 15] rfl
private def atomBlock1504to1534 : Segment Atom := Segment.join 30 atomBlock1504to1519 atomBlock1519to1534 rfl
private def atomBlock1534to1549 : Segment Atom := Segment.leaf 15 [.endpoint 0 9, .five 0 9 10, .five 0 9 11, .five 0 9 12, .five 0 9 13, .five 0 9 14, .five 0 9 15, .endpoint 0 10, .five 0 10 11, .five 0 10 12, .five 0 10 13, .five 0 10 14, .five 0 10 15, .endpoint 0 11, .five 0 11 12] rfl
private def atomBlock1549to1564 : Segment Atom := Segment.leaf 15 [.five 0 11 13, .five 0 11 14, .five 0 11 15, .endpoint 0 12, .five 0 12 13, .five 0 12 14, .five 0 12 15, .endpoint 0 13, .five 0 13 14, .five 0 13 15, .endpoint 0 14, .five 0 14 15, .endpoint 0 15, .endpoint 1 4, .five 1 4 5] rfl
private def atomBlock1534to1564 : Segment Atom := Segment.join 30 atomBlock1534to1549 atomBlock1549to1564 rfl
private def atomBlock1504to1564 : Segment Atom := Segment.join 60 atomBlock1504to1534 atomBlock1534to1564 rfl
private def atomBlock1444to1564 : Segment Atom := Segment.join 120 atomBlock1444to1504 atomBlock1504to1564 rfl
private def atomBlock1564to1579 : Segment Atom := Segment.leaf 15 [.five 1 4 6, .five 1 4 7, .five 1 4 8, .five 1 4 9, .five 1 4 10, .five 1 4 11, .five 1 4 12, .five 1 4 13, .five 1 4 14, .five 1 4 15, .endpoint 1 5, .five 1 5 6, .five 1 5 7, .five 1 5 8, .five 1 5 9] rfl
private def atomBlock1579to1594 : Segment Atom := Segment.leaf 15 [.five 1 5 10, .five 1 5 11, .five 1 5 12, .five 1 5 13, .five 1 5 14, .five 1 5 15, .endpoint 1 6, .five 1 6 7, .five 1 6 8, .five 1 6 9, .five 1 6 10, .five 1 6 11, .five 1 6 12, .five 1 6 13, .five 1 6 14] rfl
private def atomBlock1564to1594 : Segment Atom := Segment.join 30 atomBlock1564to1579 atomBlock1579to1594 rfl
private def atomBlock1594to1609 : Segment Atom := Segment.leaf 15 [.five 1 6 15, .endpoint 1 7, .five 1 7 8, .five 1 7 9, .five 1 7 10, .five 1 7 11, .five 1 7 12, .five 1 7 13, .five 1 7 14, .five 1 7 15, .endpoint 1 8, .five 1 8 9, .five 1 8 10, .five 1 8 11, .five 1 8 12] rfl
private def atomBlock1609to1624 : Segment Atom := Segment.leaf 15 [.five 1 8 13, .five 1 8 14, .five 1 8 15, .endpoint 1 9, .five 1 9 10, .five 1 9 11, .five 1 9 12, .five 1 9 13, .five 1 9 14, .five 1 9 15, .endpoint 1 10, .five 1 10 11, .five 1 10 12, .five 1 10 13, .five 1 10 14] rfl
private def atomBlock1594to1624 : Segment Atom := Segment.join 30 atomBlock1594to1609 atomBlock1609to1624 rfl
private def atomBlock1564to1624 : Segment Atom := Segment.join 60 atomBlock1564to1594 atomBlock1594to1624 rfl
private def atomBlock1624to1639 : Segment Atom := Segment.leaf 15 [.five 1 10 15, .endpoint 1 11, .five 1 11 12, .five 1 11 13, .five 1 11 14, .five 1 11 15, .endpoint 1 12, .five 1 12 13, .five 1 12 14, .five 1 12 15, .endpoint 1 13, .five 1 13 14, .five 1 13 15, .endpoint 1 14, .five 1 14 15] rfl
private def atomBlock1639to1654 : Segment Atom := Segment.leaf 15 [.endpoint 1 15, .endpoint 2 5, .five 2 5 6, .five 2 5 7, .five 2 5 8, .five 2 5 9, .five 2 5 10, .five 2 5 11, .five 2 5 12, .five 2 5 13, .five 2 5 14, .five 2 5 15, .endpoint 2 6, .five 2 6 7, .five 2 6 8] rfl
private def atomBlock1624to1654 : Segment Atom := Segment.join 30 atomBlock1624to1639 atomBlock1639to1654 rfl
private def atomBlock1654to1669 : Segment Atom := Segment.leaf 15 [.five 2 6 9, .five 2 6 10, .five 2 6 11, .five 2 6 12, .five 2 6 13, .five 2 6 14, .five 2 6 15, .endpoint 2 7, .five 2 7 8, .five 2 7 9, .five 2 7 10, .five 2 7 11, .five 2 7 12, .five 2 7 13, .five 2 7 14] rfl
private def atomBlock1669to1685 : Segment Atom := Segment.leaf 16 [.five 2 7 15, .endpoint 2 8, .five 2 8 9, .five 2 8 10, .five 2 8 11, .five 2 8 12, .five 2 8 13, .five 2 8 14, .five 2 8 15, .endpoint 2 9, .five 2 9 10, .five 2 9 11, .five 2 9 12, .five 2 9 13, .five 2 9 14, .five 2 9 15] rfl
private def atomBlock1654to1685 : Segment Atom := Segment.join 31 atomBlock1654to1669 atomBlock1669to1685 rfl
private def atomBlock1624to1685 : Segment Atom := Segment.join 61 atomBlock1624to1654 atomBlock1654to1685 rfl
private def atomBlock1564to1685 : Segment Atom := Segment.join 121 atomBlock1564to1624 atomBlock1624to1685 rfl
private def atomBlock1444to1685 : Segment Atom := Segment.join 241 atomBlock1444to1564 atomBlock1564to1685 rfl
private def atomBlock1685to1700 : Segment Atom := Segment.leaf 15 [.endpoint 2 10, .five 2 10 11, .five 2 10 12, .five 2 10 13, .five 2 10 14, .five 2 10 15, .endpoint 2 11, .five 2 11 12, .five 2 11 13, .five 2 11 14, .five 2 11 15, .endpoint 2 12, .five 2 12 13, .five 2 12 14, .five 2 12 15] rfl
private def atomBlock1700to1715 : Segment Atom := Segment.leaf 15 [.endpoint 2 13, .five 2 13 14, .five 2 13 15, .endpoint 2 14, .five 2 14 15, .endpoint 2 15, .endpoint 3 6, .five 3 6 7, .five 3 6 8, .five 3 6 9, .five 3 6 10, .five 3 6 11, .five 3 6 12, .five 3 6 13, .five 3 6 14] rfl
private def atomBlock1685to1715 : Segment Atom := Segment.join 30 atomBlock1685to1700 atomBlock1700to1715 rfl
private def atomBlock1715to1730 : Segment Atom := Segment.leaf 15 [.five 3 6 15, .endpoint 3 7, .five 3 7 8, .five 3 7 9, .five 3 7 10, .five 3 7 11, .five 3 7 12, .five 3 7 13, .five 3 7 14, .five 3 7 15, .endpoint 3 8, .five 3 8 9, .five 3 8 10, .five 3 8 11, .five 3 8 12] rfl
private def atomBlock1730to1745 : Segment Atom := Segment.leaf 15 [.five 3 8 13, .five 3 8 14, .five 3 8 15, .endpoint 3 9, .five 3 9 10, .five 3 9 11, .five 3 9 12, .five 3 9 13, .five 3 9 14, .five 3 9 15, .endpoint 3 10, .five 3 10 11, .five 3 10 12, .five 3 10 13, .five 3 10 14] rfl
private def atomBlock1715to1745 : Segment Atom := Segment.join 30 atomBlock1715to1730 atomBlock1730to1745 rfl
private def atomBlock1685to1745 : Segment Atom := Segment.join 60 atomBlock1685to1715 atomBlock1715to1745 rfl
private def atomBlock1745to1760 : Segment Atom := Segment.leaf 15 [.five 3 10 15, .endpoint 3 11, .five 3 11 12, .five 3 11 13, .five 3 11 14, .five 3 11 15, .endpoint 3 12, .five 3 12 13, .five 3 12 14, .five 3 12 15, .endpoint 3 13, .five 3 13 14, .five 3 13 15, .endpoint 3 14, .five 3 14 15] rfl
private def atomBlock1760to1775 : Segment Atom := Segment.leaf 15 [.endpoint 3 15, .endpoint 4 7, .five 4 7 8, .five 4 7 9, .five 4 7 10, .five 4 7 11, .five 4 7 12, .five 4 7 13, .five 4 7 14, .five 4 7 15, .endpoint 4 8, .five 4 8 9, .five 4 8 10, .five 4 8 11, .five 4 8 12] rfl
private def atomBlock1745to1775 : Segment Atom := Segment.join 30 atomBlock1745to1760 atomBlock1760to1775 rfl
private def atomBlock1775to1790 : Segment Atom := Segment.leaf 15 [.five 4 8 13, .five 4 8 14, .five 4 8 15, .endpoint 4 9, .five 4 9 10, .five 4 9 11, .five 4 9 12, .five 4 9 13, .five 4 9 14, .five 4 9 15, .endpoint 4 10, .five 4 10 11, .five 4 10 12, .five 4 10 13, .five 4 10 14] rfl
private def atomBlock1790to1805 : Segment Atom := Segment.leaf 15 [.five 4 10 15, .endpoint 4 11, .five 4 11 12, .five 4 11 13, .five 4 11 14, .five 4 11 15, .endpoint 4 12, .five 4 12 13, .five 4 12 14, .five 4 12 15, .endpoint 4 13, .five 4 13 14, .five 4 13 15, .endpoint 4 14, .five 4 14 15] rfl
private def atomBlock1775to1805 : Segment Atom := Segment.join 30 atomBlock1775to1790 atomBlock1790to1805 rfl
private def atomBlock1745to1805 : Segment Atom := Segment.join 60 atomBlock1745to1775 atomBlock1775to1805 rfl
private def atomBlock1685to1805 : Segment Atom := Segment.join 120 atomBlock1685to1745 atomBlock1745to1805 rfl
private def atomBlock1805to1820 : Segment Atom := Segment.leaf 15 [.endpoint 4 15, .endpoint 5 8, .five 5 8 9, .five 5 8 10, .five 5 8 11, .five 5 8 12, .five 5 8 13, .five 5 8 14, .five 5 8 15, .endpoint 5 9, .five 5 9 10, .five 5 9 11, .five 5 9 12, .five 5 9 13, .five 5 9 14] rfl
private def atomBlock1820to1835 : Segment Atom := Segment.leaf 15 [.five 5 9 15, .endpoint 5 10, .five 5 10 11, .five 5 10 12, .five 5 10 13, .five 5 10 14, .five 5 10 15, .endpoint 5 11, .five 5 11 12, .five 5 11 13, .five 5 11 14, .five 5 11 15, .endpoint 5 12, .five 5 12 13, .five 5 12 14] rfl
private def atomBlock1805to1835 : Segment Atom := Segment.join 30 atomBlock1805to1820 atomBlock1820to1835 rfl
private def atomBlock1835to1850 : Segment Atom := Segment.leaf 15 [.five 5 12 15, .endpoint 5 13, .five 5 13 14, .five 5 13 15, .endpoint 5 14, .five 5 14 15, .endpoint 5 15, .endpoint 6 9, .five 6 9 10, .five 6 9 11, .five 6 9 12, .five 6 9 13, .five 6 9 14, .five 6 9 15, .endpoint 6 10] rfl
private def atomBlock1850to1865 : Segment Atom := Segment.leaf 15 [.five 6 10 11, .five 6 10 12, .five 6 10 13, .five 6 10 14, .five 6 10 15, .endpoint 6 11, .five 6 11 12, .five 6 11 13, .five 6 11 14, .five 6 11 15, .endpoint 6 12, .five 6 12 13, .five 6 12 14, .five 6 12 15, .endpoint 6 13] rfl
private def atomBlock1835to1865 : Segment Atom := Segment.join 30 atomBlock1835to1850 atomBlock1850to1865 rfl
private def atomBlock1805to1865 : Segment Atom := Segment.join 60 atomBlock1805to1835 atomBlock1835to1865 rfl
private def atomBlock1865to1880 : Segment Atom := Segment.leaf 15 [.five 6 13 14, .five 6 13 15, .endpoint 6 14, .five 6 14 15, .endpoint 6 15, .endpoint 7 10, .five 7 10 11, .five 7 10 12, .five 7 10 13, .five 7 10 14, .five 7 10 15, .endpoint 7 11, .five 7 11 12, .five 7 11 13, .five 7 11 14] rfl
private def atomBlock1880to1895 : Segment Atom := Segment.leaf 15 [.five 7 11 15, .endpoint 7 12, .five 7 12 13, .five 7 12 14, .five 7 12 15, .endpoint 7 13, .five 7 13 14, .five 7 13 15, .endpoint 7 14, .five 7 14 15, .endpoint 7 15, .endpoint 8 11, .five 8 11 12, .five 8 11 13, .five 8 11 14] rfl
private def atomBlock1865to1895 : Segment Atom := Segment.join 30 atomBlock1865to1880 atomBlock1880to1895 rfl
private def atomBlock1895to1910 : Segment Atom := Segment.leaf 15 [.five 8 11 15, .endpoint 8 12, .five 8 12 13, .five 8 12 14, .five 8 12 15, .endpoint 8 13, .five 8 13 14, .five 8 13 15, .endpoint 8 14, .five 8 14 15, .endpoint 8 15, .endpoint 9 12, .five 9 12 13, .five 9 12 14, .five 9 12 15] rfl
private def atomBlock1910to1926 : Segment Atom := Segment.leaf 16 [.endpoint 9 13, .five 9 13 14, .five 9 13 15, .endpoint 9 14, .five 9 14 15, .endpoint 9 15, .endpoint 10 13, .five 10 13 14, .five 10 13 15, .endpoint 10 14, .five 10 14 15, .endpoint 10 15, .endpoint 11 14, .five 11 14 15, .endpoint 11 15, .endpoint 12 15] rfl
private def atomBlock1895to1926 : Segment Atom := Segment.join 31 atomBlock1895to1910 atomBlock1910to1926 rfl
private def atomBlock1865to1926 : Segment Atom := Segment.join 61 atomBlock1865to1895 atomBlock1895to1926 rfl
private def atomBlock1805to1926 : Segment Atom := Segment.join 121 atomBlock1805to1865 atomBlock1865to1926 rfl
private def atomBlock1685to1926 : Segment Atom := Segment.join 241 atomBlock1685to1805 atomBlock1805to1926 rfl
private def atomBlock1444to1926 : Segment Atom := Segment.join 482 atomBlock1444to1685 atomBlock1685to1926 rfl
private def atomBlock963to1926 : Segment Atom := Segment.join 963 atomBlock963to1444 atomBlock1444to1926 rfl
private def atomBlock0to1926 : Segment Atom := Segment.join 1926 atomBlock0to963 atomBlock963to1926 rfl
def fastTab (x : Atom) : Option Atom := atomBlock0to1926.lookup x.index
section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem tabRead_eq_fastTab (x : Atom) : tabRead x = fastTab x := by
  apply Eq.trans (b := atomBlock0to1926.values[x.index]?)
  · exact arrayReadOfListEq _ _ rfl _
  · exact atomBlock0to1926.lookup_eq _

theorem scanPoint (P : Point → Prop)
    (h0 : P 0)
    (h1 : P 1)
    (h2 : P 2)
    (h3 : P 3)
    (h4 : P 4)
    (h5 : P 5)
    (h6 : P 6)
    (h7 : P 7)
    (h8 : P 8)
    (h9 : P 9)
    (h10 : P 10)
    (h11 : P 11)
    (h12 : P 12)
    (h13 : P 13)
    (h14 : P 14)
    (h15 : P 15)
    : ∀ p, P p
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4
  | ⟨5, _⟩ => h5
  | ⟨6, _⟩ => h6
  | ⟨7, _⟩ => h7
  | ⟨8, _⟩ => h8
  | ⟨9, _⟩ => h9
  | ⟨10, _⟩ => h10
  | ⟨11, _⟩ => h11
  | ⟨12, _⟩ => h12
  | ⟨13, _⟩ => h13
  | ⟨14, _⟩ => h14
  | ⟨15, _⟩ => h15
  | ⟨n+16, h⟩ => False.elim ((Nat.not_lt_of_ge (Nat.le_add_left 16 n)) h)

private theorem compactEndpointAt0 : ∀ d : Point, (Atom.endpoint 0 d).OK = true → fastTab (Atom.endpoint 0 d) = some (Atom.endpoint 0 d) := by decide +kernel

private theorem compactEndpointAt1 : ∀ d : Point, (Atom.endpoint 1 d).OK = true → fastTab (Atom.endpoint 1 d) = some (Atom.endpoint 1 d) := by decide +kernel

private theorem compactEndpointAt2 : ∀ d : Point, (Atom.endpoint 2 d).OK = true → fastTab (Atom.endpoint 2 d) = some (Atom.endpoint 2 d) := by decide +kernel

private theorem compactEndpointAt3 : ∀ d : Point, (Atom.endpoint 3 d).OK = true → fastTab (Atom.endpoint 3 d) = some (Atom.endpoint 3 d) := by decide +kernel

private theorem compactEndpointAt4 : ∀ d : Point, (Atom.endpoint 4 d).OK = true → fastTab (Atom.endpoint 4 d) = some (Atom.endpoint 4 d) := by decide +kernel

private theorem compactEndpointAt5 : ∀ d : Point, (Atom.endpoint 5 d).OK = true → fastTab (Atom.endpoint 5 d) = some (Atom.endpoint 5 d) := by decide +kernel

private theorem compactEndpointAt6 : ∀ d : Point, (Atom.endpoint 6 d).OK = true → fastTab (Atom.endpoint 6 d) = some (Atom.endpoint 6 d) := by decide +kernel

private theorem compactEndpointAt7 : ∀ d : Point, (Atom.endpoint 7 d).OK = true → fastTab (Atom.endpoint 7 d) = some (Atom.endpoint 7 d) := by decide +kernel

private theorem compactEndpointAt8 : ∀ d : Point, (Atom.endpoint 8 d).OK = true → fastTab (Atom.endpoint 8 d) = some (Atom.endpoint 8 d) := by decide +kernel

private theorem compactEndpointAt9 : ∀ d : Point, (Atom.endpoint 9 d).OK = true → fastTab (Atom.endpoint 9 d) = some (Atom.endpoint 9 d) := by decide +kernel

private theorem compactEndpointAt10 : ∀ d : Point, (Atom.endpoint 10 d).OK = true → fastTab (Atom.endpoint 10 d) = some (Atom.endpoint 10 d) := by decide +kernel

private theorem compactEndpointAt11 : ∀ d : Point, (Atom.endpoint 11 d).OK = true → fastTab (Atom.endpoint 11 d) = some (Atom.endpoint 11 d) := by decide +kernel

private theorem compactEndpointAt12 : ∀ d : Point, (Atom.endpoint 12 d).OK = true → fastTab (Atom.endpoint 12 d) = some (Atom.endpoint 12 d) := by decide +kernel

private theorem compactEndpointAt13 : ∀ d : Point, (Atom.endpoint 13 d).OK = true → fastTab (Atom.endpoint 13 d) = some (Atom.endpoint 13 d) := by decide +kernel

private theorem compactEndpointAt14 : ∀ d : Point, (Atom.endpoint 14 d).OK = true → fastTab (Atom.endpoint 14 d) = some (Atom.endpoint 14 d) := by decide +kernel

private theorem compactEndpointAt15 : ∀ d : Point, (Atom.endpoint 15 d).OK = true → fastTab (Atom.endpoint 15 d) = some (Atom.endpoint 15 d) := by decide +kernel
theorem compactEndpointAll : ∀ a d : Point, (Atom.endpoint a d).OK = true → fastTab (Atom.endpoint a d) = some (Atom.endpoint a d) :=
  scanPoint (fun a => ∀ d, (Atom.endpoint a d).OK = true → fastTab (Atom.endpoint a d) = some (Atom.endpoint a d))
    compactEndpointAt0 compactEndpointAt1 compactEndpointAt2 compactEndpointAt3 compactEndpointAt4 compactEndpointAt5 compactEndpointAt6 compactEndpointAt7 compactEndpointAt8 compactEndpointAt9 compactEndpointAt10 compactEndpointAt11 compactEndpointAt12 compactEndpointAt13 compactEndpointAt14 compactEndpointAt15
theorem endpointCompactOriginal (a d : Point) (h : (Atom.endpoint a d).OK = true) : tabRead (Atom.endpoint a d) = some (Atom.endpoint a d) := (tabRead_eq_fastTab _).trans (compactEndpointAll a d h)

private theorem compactOrientAt0 : ∀ b c : Point, (Atom.orient 0 b c).OK = true → fastTab (Atom.orient 0 b c) = some (Atom.orient 0 b c) := by decide +kernel

private theorem compactOrientAt1 : ∀ b c : Point, (Atom.orient 1 b c).OK = true → fastTab (Atom.orient 1 b c) = some (Atom.orient 1 b c) := by decide +kernel

private theorem compactOrientAt2 : ∀ b c : Point, (Atom.orient 2 b c).OK = true → fastTab (Atom.orient 2 b c) = some (Atom.orient 2 b c) := by decide +kernel

private theorem compactOrientAt3 : ∀ b c : Point, (Atom.orient 3 b c).OK = true → fastTab (Atom.orient 3 b c) = some (Atom.orient 3 b c) := by decide +kernel

private theorem compactOrientAt4 : ∀ b c : Point, (Atom.orient 4 b c).OK = true → fastTab (Atom.orient 4 b c) = some (Atom.orient 4 b c) := by decide +kernel

private theorem compactOrientAt5 : ∀ b c : Point, (Atom.orient 5 b c).OK = true → fastTab (Atom.orient 5 b c) = some (Atom.orient 5 b c) := by decide +kernel

private theorem compactOrientAt6 : ∀ b c : Point, (Atom.orient 6 b c).OK = true → fastTab (Atom.orient 6 b c) = some (Atom.orient 6 b c) := by decide +kernel

private theorem compactOrientAt7 : ∀ b c : Point, (Atom.orient 7 b c).OK = true → fastTab (Atom.orient 7 b c) = some (Atom.orient 7 b c) := by decide +kernel

private theorem compactOrientAt8 : ∀ b c : Point, (Atom.orient 8 b c).OK = true → fastTab (Atom.orient 8 b c) = some (Atom.orient 8 b c) := by decide +kernel

private theorem compactOrientAt9 : ∀ b c : Point, (Atom.orient 9 b c).OK = true → fastTab (Atom.orient 9 b c) = some (Atom.orient 9 b c) := by decide +kernel

private theorem compactOrientAt10 : ∀ b c : Point, (Atom.orient 10 b c).OK = true → fastTab (Atom.orient 10 b c) = some (Atom.orient 10 b c) := by decide +kernel

private theorem compactOrientAt11 : ∀ b c : Point, (Atom.orient 11 b c).OK = true → fastTab (Atom.orient 11 b c) = some (Atom.orient 11 b c) := by decide +kernel

private theorem compactOrientAt12 : ∀ b c : Point, (Atom.orient 12 b c).OK = true → fastTab (Atom.orient 12 b c) = some (Atom.orient 12 b c) := by decide +kernel

private theorem compactOrientAt13 : ∀ b c : Point, (Atom.orient 13 b c).OK = true → fastTab (Atom.orient 13 b c) = some (Atom.orient 13 b c) := by decide +kernel

private theorem compactOrientAt14 : ∀ b c : Point, (Atom.orient 14 b c).OK = true → fastTab (Atom.orient 14 b c) = some (Atom.orient 14 b c) := by decide +kernel

private theorem compactOrientAt15 : ∀ b c : Point, (Atom.orient 15 b c).OK = true → fastTab (Atom.orient 15 b c) = some (Atom.orient 15 b c) := by decide +kernel
theorem compactOrientAll : ∀ a b c : Point, (Atom.orient a b c).OK = true → fastTab (Atom.orient a b c) = some (Atom.orient a b c) :=
  scanPoint (fun a => ∀ b c, (Atom.orient a b c).OK = true → fastTab (Atom.orient a b c) = some (Atom.orient a b c))
    compactOrientAt0 compactOrientAt1 compactOrientAt2 compactOrientAt3 compactOrientAt4 compactOrientAt5 compactOrientAt6 compactOrientAt7 compactOrientAt8 compactOrientAt9 compactOrientAt10 compactOrientAt11 compactOrientAt12 compactOrientAt13 compactOrientAt14 compactOrientAt15
theorem orientCompactOriginal (a b c : Point) (h : (Atom.orient a b c).OK = true) : tabRead (Atom.orient a b c) = some (Atom.orient a b c) := (tabRead_eq_fastTab _).trans (compactOrientAll a b c h)

private theorem compactUpperAt0 : ∀ b c : Point, (Atom.upper 0 b c).OK = true → fastTab (Atom.upper 0 b c) = some (Atom.upper 0 b c) := by decide +kernel

private theorem compactUpperAt1 : ∀ b c : Point, (Atom.upper 1 b c).OK = true → fastTab (Atom.upper 1 b c) = some (Atom.upper 1 b c) := by decide +kernel

private theorem compactUpperAt2 : ∀ b c : Point, (Atom.upper 2 b c).OK = true → fastTab (Atom.upper 2 b c) = some (Atom.upper 2 b c) := by decide +kernel

private theorem compactUpperAt3 : ∀ b c : Point, (Atom.upper 3 b c).OK = true → fastTab (Atom.upper 3 b c) = some (Atom.upper 3 b c) := by decide +kernel

private theorem compactUpperAt4 : ∀ b c : Point, (Atom.upper 4 b c).OK = true → fastTab (Atom.upper 4 b c) = some (Atom.upper 4 b c) := by decide +kernel

private theorem compactUpperAt5 : ∀ b c : Point, (Atom.upper 5 b c).OK = true → fastTab (Atom.upper 5 b c) = some (Atom.upper 5 b c) := by decide +kernel

private theorem compactUpperAt6 : ∀ b c : Point, (Atom.upper 6 b c).OK = true → fastTab (Atom.upper 6 b c) = some (Atom.upper 6 b c) := by decide +kernel

private theorem compactUpperAt7 : ∀ b c : Point, (Atom.upper 7 b c).OK = true → fastTab (Atom.upper 7 b c) = some (Atom.upper 7 b c) := by decide +kernel

private theorem compactUpperAt8 : ∀ b c : Point, (Atom.upper 8 b c).OK = true → fastTab (Atom.upper 8 b c) = some (Atom.upper 8 b c) := by decide +kernel

private theorem compactUpperAt9 : ∀ b c : Point, (Atom.upper 9 b c).OK = true → fastTab (Atom.upper 9 b c) = some (Atom.upper 9 b c) := by decide +kernel

private theorem compactUpperAt10 : ∀ b c : Point, (Atom.upper 10 b c).OK = true → fastTab (Atom.upper 10 b c) = some (Atom.upper 10 b c) := by decide +kernel

private theorem compactUpperAt11 : ∀ b c : Point, (Atom.upper 11 b c).OK = true → fastTab (Atom.upper 11 b c) = some (Atom.upper 11 b c) := by decide +kernel

private theorem compactUpperAt12 : ∀ b c : Point, (Atom.upper 12 b c).OK = true → fastTab (Atom.upper 12 b c) = some (Atom.upper 12 b c) := by decide +kernel

private theorem compactUpperAt13 : ∀ b c : Point, (Atom.upper 13 b c).OK = true → fastTab (Atom.upper 13 b c) = some (Atom.upper 13 b c) := by decide +kernel

private theorem compactUpperAt14 : ∀ b c : Point, (Atom.upper 14 b c).OK = true → fastTab (Atom.upper 14 b c) = some (Atom.upper 14 b c) := by decide +kernel

private theorem compactUpperAt15 : ∀ b c : Point, (Atom.upper 15 b c).OK = true → fastTab (Atom.upper 15 b c) = some (Atom.upper 15 b c) := by decide +kernel
theorem compactUpperAll : ∀ a b c : Point, (Atom.upper a b c).OK = true → fastTab (Atom.upper a b c) = some (Atom.upper a b c) :=
  scanPoint (fun a => ∀ b c, (Atom.upper a b c).OK = true → fastTab (Atom.upper a b c) = some (Atom.upper a b c))
    compactUpperAt0 compactUpperAt1 compactUpperAt2 compactUpperAt3 compactUpperAt4 compactUpperAt5 compactUpperAt6 compactUpperAt7 compactUpperAt8 compactUpperAt9 compactUpperAt10 compactUpperAt11 compactUpperAt12 compactUpperAt13 compactUpperAt14 compactUpperAt15
theorem upperCompactOriginal (a b c : Point) (h : (Atom.upper a b c).OK = true) : tabRead (Atom.upper a b c) = some (Atom.upper a b c) := (tabRead_eq_fastTab _).trans (compactUpperAll a b c h)

private theorem compactLowerAt0 : ∀ b c : Point, (Atom.lower 0 b c).OK = true → fastTab (Atom.lower 0 b c) = some (Atom.lower 0 b c) := by decide +kernel

private theorem compactLowerAt1 : ∀ b c : Point, (Atom.lower 1 b c).OK = true → fastTab (Atom.lower 1 b c) = some (Atom.lower 1 b c) := by decide +kernel

private theorem compactLowerAt2 : ∀ b c : Point, (Atom.lower 2 b c).OK = true → fastTab (Atom.lower 2 b c) = some (Atom.lower 2 b c) := by decide +kernel

private theorem compactLowerAt3 : ∀ b c : Point, (Atom.lower 3 b c).OK = true → fastTab (Atom.lower 3 b c) = some (Atom.lower 3 b c) := by decide +kernel

private theorem compactLowerAt4 : ∀ b c : Point, (Atom.lower 4 b c).OK = true → fastTab (Atom.lower 4 b c) = some (Atom.lower 4 b c) := by decide +kernel

private theorem compactLowerAt5 : ∀ b c : Point, (Atom.lower 5 b c).OK = true → fastTab (Atom.lower 5 b c) = some (Atom.lower 5 b c) := by decide +kernel

private theorem compactLowerAt6 : ∀ b c : Point, (Atom.lower 6 b c).OK = true → fastTab (Atom.lower 6 b c) = some (Atom.lower 6 b c) := by decide +kernel

private theorem compactLowerAt7 : ∀ b c : Point, (Atom.lower 7 b c).OK = true → fastTab (Atom.lower 7 b c) = some (Atom.lower 7 b c) := by decide +kernel

private theorem compactLowerAt8 : ∀ b c : Point, (Atom.lower 8 b c).OK = true → fastTab (Atom.lower 8 b c) = some (Atom.lower 8 b c) := by decide +kernel

private theorem compactLowerAt9 : ∀ b c : Point, (Atom.lower 9 b c).OK = true → fastTab (Atom.lower 9 b c) = some (Atom.lower 9 b c) := by decide +kernel

private theorem compactLowerAt10 : ∀ b c : Point, (Atom.lower 10 b c).OK = true → fastTab (Atom.lower 10 b c) = some (Atom.lower 10 b c) := by decide +kernel

private theorem compactLowerAt11 : ∀ b c : Point, (Atom.lower 11 b c).OK = true → fastTab (Atom.lower 11 b c) = some (Atom.lower 11 b c) := by decide +kernel

private theorem compactLowerAt12 : ∀ b c : Point, (Atom.lower 12 b c).OK = true → fastTab (Atom.lower 12 b c) = some (Atom.lower 12 b c) := by decide +kernel

private theorem compactLowerAt13 : ∀ b c : Point, (Atom.lower 13 b c).OK = true → fastTab (Atom.lower 13 b c) = some (Atom.lower 13 b c) := by decide +kernel

private theorem compactLowerAt14 : ∀ b c : Point, (Atom.lower 14 b c).OK = true → fastTab (Atom.lower 14 b c) = some (Atom.lower 14 b c) := by decide +kernel

private theorem compactLowerAt15 : ∀ b c : Point, (Atom.lower 15 b c).OK = true → fastTab (Atom.lower 15 b c) = some (Atom.lower 15 b c) := by decide +kernel
theorem compactLowerAll : ∀ a b c : Point, (Atom.lower a b c).OK = true → fastTab (Atom.lower a b c) = some (Atom.lower a b c) :=
  scanPoint (fun a => ∀ b c, (Atom.lower a b c).OK = true → fastTab (Atom.lower a b c) = some (Atom.lower a b c))
    compactLowerAt0 compactLowerAt1 compactLowerAt2 compactLowerAt3 compactLowerAt4 compactLowerAt5 compactLowerAt6 compactLowerAt7 compactLowerAt8 compactLowerAt9 compactLowerAt10 compactLowerAt11 compactLowerAt12 compactLowerAt13 compactLowerAt14 compactLowerAt15
theorem lowerCompactOriginal (a b c : Point) (h : (Atom.lower a b c).OK = true) : tabRead (Atom.lower a b c) = some (Atom.lower a b c) := (tabRead_eq_fastTab _).trans (compactLowerAll a b c h)

private theorem compactFiveAt0 : ∀ b c : Point, (Atom.five 0 b c).OK = true → fastTab (Atom.five 0 b c) = some (Atom.five 0 b c) := by decide +kernel

private theorem compactFiveAt1 : ∀ b c : Point, (Atom.five 1 b c).OK = true → fastTab (Atom.five 1 b c) = some (Atom.five 1 b c) := by decide +kernel

private theorem compactFiveAt2 : ∀ b c : Point, (Atom.five 2 b c).OK = true → fastTab (Atom.five 2 b c) = some (Atom.five 2 b c) := by decide +kernel

private theorem compactFiveAt3 : ∀ b c : Point, (Atom.five 3 b c).OK = true → fastTab (Atom.five 3 b c) = some (Atom.five 3 b c) := by decide +kernel

private theorem compactFiveAt4 : ∀ b c : Point, (Atom.five 4 b c).OK = true → fastTab (Atom.five 4 b c) = some (Atom.five 4 b c) := by decide +kernel

private theorem compactFiveAt5 : ∀ b c : Point, (Atom.five 5 b c).OK = true → fastTab (Atom.five 5 b c) = some (Atom.five 5 b c) := by decide +kernel

private theorem compactFiveAt6 : ∀ b c : Point, (Atom.five 6 b c).OK = true → fastTab (Atom.five 6 b c) = some (Atom.five 6 b c) := by decide +kernel

private theorem compactFiveAt7 : ∀ b c : Point, (Atom.five 7 b c).OK = true → fastTab (Atom.five 7 b c) = some (Atom.five 7 b c) := by decide +kernel

private theorem compactFiveAt8 : ∀ b c : Point, (Atom.five 8 b c).OK = true → fastTab (Atom.five 8 b c) = some (Atom.five 8 b c) := by decide +kernel

private theorem compactFiveAt9 : ∀ b c : Point, (Atom.five 9 b c).OK = true → fastTab (Atom.five 9 b c) = some (Atom.five 9 b c) := by decide +kernel

private theorem compactFiveAt10 : ∀ b c : Point, (Atom.five 10 b c).OK = true → fastTab (Atom.five 10 b c) = some (Atom.five 10 b c) := by decide +kernel

private theorem compactFiveAt11 : ∀ b c : Point, (Atom.five 11 b c).OK = true → fastTab (Atom.five 11 b c) = some (Atom.five 11 b c) := by decide +kernel

private theorem compactFiveAt12 : ∀ b c : Point, (Atom.five 12 b c).OK = true → fastTab (Atom.five 12 b c) = some (Atom.five 12 b c) := by decide +kernel

private theorem compactFiveAt13 : ∀ b c : Point, (Atom.five 13 b c).OK = true → fastTab (Atom.five 13 b c) = some (Atom.five 13 b c) := by decide +kernel

private theorem compactFiveAt14 : ∀ b c : Point, (Atom.five 14 b c).OK = true → fastTab (Atom.five 14 b c) = some (Atom.five 14 b c) := by decide +kernel

private theorem compactFiveAt15 : ∀ b c : Point, (Atom.five 15 b c).OK = true → fastTab (Atom.five 15 b c) = some (Atom.five 15 b c) := by decide +kernel
theorem compactFiveAll : ∀ a b c : Point, (Atom.five a b c).OK = true → fastTab (Atom.five a b c) = some (Atom.five a b c) :=
  scanPoint (fun a => ∀ b c, (Atom.five a b c).OK = true → fastTab (Atom.five a b c) = some (Atom.five a b c))
    compactFiveAt0 compactFiveAt1 compactFiveAt2 compactFiveAt3 compactFiveAt4 compactFiveAt5 compactFiveAt6 compactFiveAt7 compactFiveAt8 compactFiveAt9 compactFiveAt10 compactFiveAt11 compactFiveAt12 compactFiveAt13 compactFiveAt14 compactFiveAt15
theorem fiveCompactOriginal (a b c : Point) (h : (Atom.five a b c).OK = true) : tabRead (Atom.five a b c) = some (Atom.five a b c) := (tabRead_eq_fastTab _).trans (compactFiveAll a b c h)

private theorem readIndex (x : Atom) (hx : x.OK = true) :
    entries[x.index]? = some x := by
  cases x with
  | unused => exact (tabRead_eq_fastTab _).trans rfl
  | orient a b c => exact orientCompactOriginal a b c hx
  | upper a b c => exact upperCompactOriginal a b c hx
  | lower a b c => exact lowerCompactOriginal a b c hx
  | endpoint a d => exact endpointCompactOriginal a d hx
  | five a b c => exact fiveCompactOriginal a b c hx

end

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
    cases s <;> cases e₁ : h c d e <;> simp_all [Row.lits, Satisfied, Atom.value] <;> tauto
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
    cases s <;> simp [Row.ready, Row.lits, Atom.OK, List.all] <;> simp only [Fin.lt_def] at * <;> (repeat' constructor) <;> omega
  | avoid a d e b =>
    change a.val + 3 ≤ d.val ∧ d < e ∧ a < b ∧ b < e at hb
    simp [Row.ready, Row.lits, Atom.OK, List.all] <;> simp only [Fin.lt_def] at * <;> (repeat' constructor) <;> omega
  | stop a d e f =>
    change a.val + 3 ≤ d.val ∧ d < e ∧ e < f at hb
    simp [Row.ready, Row.lits, Atom.OK, List.all] <;> simp only [Fin.lt_def] at * <;> (repeat' constructor) <;> omega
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
  | false => exact ⟨x.index, Or.inr ⟨by simp [literalMask, Nat.testBit_two_pow], hv⟩⟩
  | true => exact ⟨x.index, Or.inl ⟨by simp [literalMask, Nat.testBit_two_pow], hv⟩⟩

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

end OMA.E107ReachCNF


namespace OMA.E107ReachChoices
private def first : Array Nat := #[0,0,0,0,0,0,0,2,42,280,710,1654,3650,7732,15954,32354,65278,131072]
private def after : Array Nat := #[0,0,0,0,0,0,1,21,140,355,827,1825,3866,7977,16177,32639,65536,131072]
private def offset : Array Nat := #[0,0,0,0,0,0,0,1,20,118,193,310,481,697,942,1165,1450,1708]
private def symbols : Array Nat := #[215,30,214,216,396,397,418,420,421,553,573,705,812,813,900,901,1064,1091,1108,1109,4,5,217,218,238,239,240,241,398,399,400,401,419,422,423,440,441,442,443,552,554,555,557,572,574,575,577,592,595,612,613,684,685,686,687,702,703,704,722,723,736,794,795,796,815,826,827,886,887,888,889,891,902,903,913,968,969,970,971,972,973,981,982,983,984,985,990,992,993,1012,1013,1015,1022,1023,1024,1025,1033,1035,1054,1055,1056,1062,1063,1065,1071,1076,1077,1084,1085,1090,1093,1096,1097,1104,1105,1118,1119,1128,6,7,31,56,219,220,244,262,263,264,403,424,425,444,460,461,462,463,480,481,556,576,578,579,593,594,688,689,706,707,709,724,725,737,738,797,798,799,814,816,817,828,829,830,840,841,842,890,892,893,904,912,914,915,924,925,974,975,980,991,998,999,1004,1014,1017,1026,1032,1034,1057,1070,1092,1116,1117,1952,3224,33,57,59,221,242,243,245,265,266,267,287,404,405,406,407,409,426,427,428,445,558,559,560,580,581,582,614,615,626,690,691,692,708,710,726,727,739,750,752,781,800,801,810,811,818,819,831,843,852,853,854,855,862,863,864,865,871,905,926,927,934,935,937,957,986,987,994,995,1000,1001,1005,1016,1027,1041,1059,1066,1067,1072,1073,1086,1087,1106,1107,1112,1113,1129,1132,1308,1536,1540,1580,1620,1621,1623,1660,1844,1885,1888,1922,1923,1924,1953,2108,2172,2200,3016,3172,3225,3356,3357,3502,3503,3510,3592,3600,3729,3735,8,32,34,35,58,61,63,80,81,85,223,284,285,286,304,305,325,408,410,429,430,446,447,448,449,482,483,494,561,562,564,583,584,596,597,598,599,616,617,618,619,627,644,654,662,663,665,693,694,711,721,728,729,740,741,751,753,754,762,763,764,765,766,772,773,774,775,780,803,820,821,832,844,845,856,857,870,895,906,916,917,929,936,956,958,976,977,997,1036,1040,1047,1058,1075,1095,1136,1180,1348,1492,1537,1539,1541,1545,1578,1581,1584,1585,1804,1845,1852,1884,1886,1887,1889,1890,1925,1980,1981,2142,2143,2144,2173,2176,2201,2204,2224,2225,2352,2381,2404,2548,2569,2680,2684,2696,2709,2792,2970,2972,2996,3034,3173,3196,3198,3209,3226,3342,3358,3370,3371,3372,3374,3382,3383,3384,3385,3392,3393,3400,3401,3492,3493,3494,3495,3511,3593,3601,3672,3674,3728,3734,3778,9,226,324,402,411,412,431,432,433,450,451,452,467,484,487,489,539,563,565,585,600,601,611,620,621,628,629,630,640,641,642,643,652,653,655,656,657,664,670,671,695,712,713,720,730,731,755,756,757,767,802,833,846,847,877,894,918,919,928,942,943,959,960,1003,1019,1037,1061,1069,1088,1089,1094,1100,1101,1110,1111,1126,1130,1133,1140,1174,1176,1177,1178,1181,1188,1189,1224,1228,1268,1272,1496,1534,1535,1538,1542,1544,1548,1579,1582,1587,1622,1624,1626,1658,1659,1661,1664,1665,1849,1926,1955,1956,1957,1978,1984,1985,2004,2005,2104,2145,2148,2177,2180,2199,2202,2203,2205,2245,2249,2322,2323,2353,2356,2360,2361,2379,2380,2382,2384,2405,2423,2424,2425,2500,2504,2549,2568,2570,2572,2573,2660,2664,2682,2685,2694,2697,2706,2764,2780,2781,2790,2793,2852,2971,2974,3014,3015,3017,3038,3040,3042,3044,3152,3190,3197,3199,3210,3211,3227,3252,3328,3343,3360,3361,3373,3375,3386,3387,3394,3452,3480,3481,3482,3483,3484,3496,3497,3504,3505,3513,3582,3583,3584,3586,3594,3602,3603,3664,3665,3673,3675,3766,3772,3773,3776,3779,10,12,38,60,62,83,84,222,224,228,248,252,268,270,271,272,292,413,434,453,464,465,466,468,469,485,486,495,509,513,521,522,523,524,531,532,533,538,566,586,587,602,610,632,645,647,696,697,742,768,777,786,805,858,859,867,873,876,907,979,988,989,996,1002,1046,1060,1080,1138,1141,1175,1179,1182,1222,1226,1232,1266,1309,1352,1453,1547,1586,1588,1592,1593,1627,1669,1686,1688,1689,1716,1749,1764,1812,1843,1851,1856,1891,1892,1893,1894,1920,1927,1928,1929,1930,1932,1950,1951,1954,1979,1982,1983,2013,2028,2029,2072,2105,2106,2109,2110,2111,2112,2146,2149,2150,2198,2223,2233,2243,2244,2261,2288,2324,2327,2328,2357,2378,2383,2385,2403,2406,2407,2408,2409,2422,2428,2441,2496,2501,2524,2526,2527,2528,2547,2550,2552,2553,2566,2567,2571,2582,2583,2585,2659,2661,2666,2668,2679,2681,2683,2688,2695,2698,2708,2765,2768,2773,2782,2784,2785,2826,2842,2946,2950,2978,3039,3041,3043,3053,3070,3071,3084,3098,3128,3153,3176,3194,3195,3200,3201,3202,3208,3228,3238,3239,3240,3241,3304,3305,3308,3329,3330,3334,3341,3359,3362,3376,3440,3453,3467,3470,3472,3485,3506,3507,3512,3560,3572,3573,3585,3587,3595,3596,3658,3666,3667,3668,3678,3679,3721,3722,3730,3780,3807,3831,11,37,39,103,104,143,227,229,249,250,253,269,273,274,276,290,291,293,294,306,326,327,329,435,454,455,470,479,488,512,514,515,520,525,567,603,631,633,646,672,715,776,787,807,822,834,849,866,872,944,948,961,1008,1021,1028,1042,1043,1068,1074,1078,1079,1081,1134,1137,1184,1185,1225,1227,1229,1230,1233,1310,1452,1493,1500,1504,1583,1625,1629,1654,1655,1656,1691,1717,1720,1724,1765,1805,1808,1842,1846,1847,1848,1853,1854,1895,1896,1897,1919,1921,1933,1959,1960,2023,2076,2080,2107,2113,2116,2120,2140,2153,2161,2174,2175,2178,2206,2208,2210,2212,2213,2227,2228,2229,2273,2326,2335,2354,2386,2390,2426,2427,2429,2505,2529,2531,2554,2556,2557,2584,2640,2644,2662,2663,2669,2678,2686,2689,2700,2707,2744,2745,2748,2749,2757,2769,2772,2778,2791,2828,2840,2844,2853,2880,2889,2892,2893,2900,2948,2956,2958,2980,2994,3000,3002,3035,3045,3046,3068,3072,3074,3085,3108,3130,3150,3151,3178,3191,3229,3230,3231,3242,3244,3253,3363,3377,3388,3395,3402,3403,3454,3466,3469,3471,3474,3486,3487,3498,3499,3518,3558,3570,3574,3608,3655,3656,3657,3659,3714,3724,3806,3811,3829,17,18,36,42,46,68,69,82,89,105,122,230,231,246,247,251,275,288,295,307,314,353,471,473,478,496,497,499,508,510,511,530,604,605,714,732,733,743,744,759,783,823,825,835,848,897,938,939,941,945,949,953,1007,1020,1029,1098,1099,1127,1144,1153,1183,1186,1192,1209,1252,1270,1273,1311,1349,1353,1356,1360,1408,1412,1432,1433,1498,1543,1546,1551,1552,1557,1589,1590,1628,1668,1673,1690,1693,1715,1721,1725,1740,1745,1802,1818,1850,1862,1898,1918,1931,1936,1958,1961,1987,1988,1989,1993,2002,2003,2006,2008,2009,2012,2025,2026,2039,2041,2068,2115,2118,2139,2147,2152,2156,2160,2170,2171,2179,2184,2207,2211,2222,2226,2230,2247,2248,2259,2260,2272,2292,2296,2297,2329,2330,2331,2332,2334,2338,2350,2355,2358,2359,2364,2365,2387,2388,2389,2393,2402,2411,2413,2439,2440,2453,2474,2522,2523,2525,2530,2535,2537,2546,2551,2555,2587,2596,2597,2634,2642,2646,2648,2658,2665,2667,2673,2687,2699,2701,2724,2779,2787,2789,2798,2801,2814,2824,2827,2830,2839,2843,2845,2849,2851,2868,2883,2884,2885,2887,2897,2898,2916,2924,2949,2954,2960,2973,2975,2995,2997,3003,3004,3025,3026,3073,3076,3086,3088,3090,3096,3100,3134,3156,3157,3158,3163,3177,3180,3214,3251,3254,3264,3288,3310,3331,3333,3344,3346,3364,3365,3396,3438,3442,3451,3468,3473,3489,3519,3534,3542,3559,3561,3571,3575,3576,3577,3588,3597,3598,3609,3632,3644,3646,3648,3669,3680,3712,3720,3731,3756,3767,3770,3775,3777,3828,13,16,43,45,48,67,88,102,141,142,144,225,232,254,310,330,354,355,366,415,498,568,606,607,622,624,666,668,673,676,677,699,769,782,804,851,868,869,878,880,896,930,933,952,962,1009,1038,1131,1152,1157,1187,1201,1223,1234,1235,1238,1240,1241,1244,1248,1249,1267,1269,1274,1278,1280,1297,1316,1320,1324,1364,1409,1413,1417,1428,1436,1490,1506,1550,1553,1591,1596,1601,1630,1631,1636,1677,1692,1719,1760,1803,1806,1809,1813,1814,1816,1817,1855,1857,1860,1861,1863,1864,1872,1899,1937,1940,1941,1963,1964,1967,1968,1986,2007,2010,2022,2024,2027,2073,2074,2086,2088,2092,2114,2119,2121,2125,2129,2154,2155,2157,2158,2181,2183,2187,2209,2231,2242,2246,2253,2264,2286,2290,2300,2319,2320,2336,2340,2394,2412,2417,2431,2438,2442,2470,2472,2475,2502,2508,2512,2532,2533,2534,2536,2539,2638,2641,2643,2650,2670,2671,2672,2728,2732,2752,2753,2766,2777,2794,2797,2810,2823,2831,2832,2838,2870,2881,2882,2895,2896,2901,2925,2976,2979,2981,2982,2984,2985,3005,3006,3008,3020,3021,3027,3052,3054,3069,3075,3091,3097,3099,3136,3160,3162,3171,3179,3212,3232,3233,3243,3246,3255,3262,3309,3332,3335,3336,3378,3379,3420,3456,3475,3544,3547,3548,3562,3564,3606,3634,3636,3645,3647,3654,3670,3702,3704,3716,3723,3736,3737,3738,3739,3758,3765,3774,3781,3808,3830]
private def lengths : Array Nat := #[0,0,0,0,0,1,0,0,0,2,7,1,3,10,1,0,0,0,0,1,1,7,8,2,2,4,6,2,1,1,5,13,5,5,28,68,19,15,44,9,45,18,30,98,29,5,28,36,20,4,0,5,16,3,3,15,18,4,4,6,3,2,0,4,10,22,5,6,9,6,42,13,22,44,14,1,4,5,0,11,2,9,24,6,5,11,30,6,7,7,20,40,23,12,189,250,66,67,103,35,236,90,205,402,144,22,109,122,40,6,4,14,41,18,2,23,59,19,19,20,10,20,11,7,97,208,41,44,85,28,159,68,147,320,125,15,40,46,16,48,19,104,161,75,15,113,237,52,53,73,17,22,13,9,88,147,38,37,80,15,118,41,139,269,108,15,61,60,27,7,2,20,31,12,3,35,45,12,19,12,0,0,0,0,1,1,0,0,0,0,9,1,5,10,2,0,0,0,0,4,0,11,10,4,0,6,12,3,2,1,38,56,29,13,186,288,97,88,101,47,245,95,229,442,155,19,118,111,40,17,7,31,73,40,9,59,100,25,35,43,9,14,14,7,48,81,31,29,32,21,61,26,75,114,63,9,46,55,22,0,0,0,0,0,0,0,0,0,0,0,16,24,14,16,133,289,66,59,85,42,226,82,195,364,156,15,44,55,21,43,20,89,203,77,14,131,266,90,67,92,40,42,29,22,177,269,85,85,123,60,248,98,212,539,216,42,118,156,31,18,6,40,64,39,12,67,114,23,26,28,0,0,0,0,10,14,1,1,3,4,42,12,18,26,14,0,0,0,0,7,6,19,48,22,2,40,50,30,18,21,148,158,121,77,587,1090,405,303,439,150,934,352,918,1694,618,75,470,541,197,60,32,135,258,125,28,204,416,102,139,173,17,21,13,10,100,153,48,52,65,31,174,76,111,291,121,6,40,41,18,37,14,58,125,85,10,116,228,68,57,71,25,63,40,13,153,292,89,94,95,35,233,97,201,465,163,20,130,124,55,4,3,23,36,24,9,37,55,17,23,29,9,33,11,1,72,142,46,34,46,16,101,65,78,197,108,0,19,34,27,29,11,52,129,62,7,116,190,56,54,67,17,24,17,18,92,218,44,57,73,51,228,83,168,342,121,11,64,91,38,14,4,29,49,23,2,32,93,11,18,32,1,4,2,1,18,51,19,10,28,6,44,22,49,68,27,2,11,15,4,6,2,12,21,9,1,29,32,10,8,6,8,10,7,6,30,58,16,21,34,10,65,25,48,105,43,4,36,38,7,4,0,6,20,1,1,11,19,3,3,5,0,0,0,0,7,14,1,2,4,3,12,13,14,34,13,0,0,0,0,5,4,13,29,16,3,24,50,16,13,14,67,90,70,30,252,695,189,188,308,58,434,185,460,811,357,41,209,282,96,22,13,74,109,67,13,96,185,41,58,66,8,18,7,4,56,139,30,32,31,20,134,48,110,151,70,8,21,29,12,24,16,71,127,53,13,107,157,63,47,66,52,96,68,39,282,526,149,158,220,39,373,166,377,796,364,44,217,275,123,8,6,25,44,33,10,40,90,37,34,47,40,53,45,18,218,382,128,78,149,62,370,154,252,626,245,12,62,77,47,58,30,154,346,160,17,215,480,135,146,152,37,50,48,29,230,501,112,136,183,68,345,160,305,692,275,35,153,212,66,19,7,60,96,45,9,93,176,32,44,50,0,0,0,0,1,2,0,0,0,0,5,2,1,7,5,0,0,0,0,2,1,6,14,18,0,6,26,12,4,10,52,65,27,25,200,464,108,102,169,56,360,134,279,591,200,19,131,160,94,21,14,53,99,63,9,90,182,46,47,57,2,4,6,1,22,52,9,21,24,4,46,12,30,67,35,2,31,26,13,0,0,0,0,0,0,0,0,0,0,0,3,12,9,1,50,86,25,20,30,9,74,25,53,121,60,0,10,17,10,13,6,35,78,32,5,52,115,45,25,39,9,18,9,9,68,134,38,36,67,23,143,36,85,224,82,10,58,75,21,7,3,17,31,13,3,35,53,10,14,16,0,0,0,0,1,2,0,0,0,0,2,0,0,5,3,0,0,0,0,0,0,3,5,3,0,5,17,3,2,9,43,61,37,31,198,420,97,90,175,45,353,114,264,600,187,24,116,187,74,13,11,40,98,37,4,70,155,31,34,57,7,10,4,2,26,64,16,13,30,8,70,36,37,117,56,0,10,19,11,12,8,29,65,36,4,55,86,32,26,36]
private def words : Array Nat := #[
0x0,
0x0,
0x0,
0x0,
0x0,
0x1,
0x0,
0x0,
0x0,
0x30aeb,
0x2c92b44459b5c02,
0x96,
0x822e716,
0x2eae96d6b7eda752acdff65b,
0x96,
0x0,
0x0,
0x0,
0x0,
0xc9,
0x52,
0x61dd6eeb53ab6eb16,
0x6b46ba9adb37455532,
0x1901,
0x2abf9,
0x6b41f9d01,
0x102d21fa166f9d,
0x3222,
0x96,
0x1,
0x3f7123244e,
0xbac82ca1765659c15fb88cb8a43fa4,
0x867e121e5e,
0x171f14fc96a4,
0x432584d17d43d54dbb1b04c1ac5f79acff540c0d7919776ef29cf9ce0be3a9f02923,
0x30070bbf3f663c607883ecd3c45a20ba3d53d051cf0ff05d1d462d26345300122a0b4534142a9a0bf9e57862f352f9e3a953a909d4557cbd7a6c10ca9a3236d284e7c170421160,
0xda77e1e24f53b4f9afc2e3d85a966877a9877c1f45f62ea,
0x7c461e9d7ecdd9b94d18d1f2097ba87b45f,
0xb37e459f8e40f13bc5434359b8a316ec9dc78c294a8c152831e185d9bbc14c9dd03848a2a2c98bcbf572547253b24ce,
0x7ca178686227561eb24a,
0x182062c2802fdfba2c7b36fe9c6424387f7a2cc8c0c3d640c20f31dc18400746480ed7121c66868789cf8971e3a51e575,
0x38d498aaae1e18be0ea5d9752be6fadc53090b24,
0x88e3826fc20b7e5166242454e0b2fcc283ff4b553159940d411879871430b24ce,
0x1cbfdd539e8c29a3655f00955412308957e17eeaa83b7f817f202abbdb11f9ace3b96659e15fb10bc46cabc302af166d0aca5394a35ab30e093028167e0c450a699c5ab86b76e1c4338777a17cf766b11511f0af2ec2a6e0e25214be18b7868d61fe831669bf59e81e0631c45575,
0xf1632973e342ab42cd9c7553cae2a461e529a4f389e967f0de1813fe3092c7e,
0x21b3d929206,
0x6efcd04e638048c685cdda7b90fcd37e00b8523048cebbfc8f0a72521a46fc05,
0x7086868a8cb888fbd78cb814c8b29deba47850462cc14d8a4b824664652092599e54d1542fe1f0,
0x2180b15f9d17dc50bb8d764570d1fd17c0aa4e18aad0c05,
0x1c94985ae,
0x0,
0x7ebb363d44e5,
0xc064949978e8b71b0497e92ff82513aded124,
0x2549ba4,
0x70ba4ce,
0x69a2c85d59b74d930bc67c2e9145ab064e,
0x34017b377fef9235feeddeac0e419c7790e5451e,
0xd264deba4,
0xd2f0ba44e,
0x42bfa59b489cf1a,
0xaceace39,
0x244e,
0x0,
0x1e9c12eb4e,
0x3aa0dfc13ea2e7e6eafc167e,
0x731d0d526d9045ceb1f460af3a2bac72c31df6fea7696c14e,
0x1a23885d22eb,
0x4a77ada3ea8e76,
0x70bf64d48a37e8fe358e7c,
0x4d289644d3dc1,
0x70bd67f48e8e809f9afde8e3b1611c2fcd2d8220eacdb9754c7552df4a020769531fb566d4273c9366dcb1da50110bb7af9,
0xb36688ec75d1a5d173a3bd596c14e,
0x1c2e59b09ad77cb1738abee8b9c13f0b00f21c3becaebf973d668ca76,
0x1810245ad054e51134d99a4134d9d77f31f2b43e47d617c179def7b82dee8776200516aea308fbff077ad492f269cb39,
0x1dd0fcd43abcd04fd76e27fedf8e49f1,
0x1ed,
0x12ac2f2996,
0x70bf04c9a96,
0x0,
0x9393c97cecbee30b6c99d7a4ea,
0x2452,
0xea9648f2e8833826555,
0x552cd821555051356075286e02cc030c927079bd5ef98eea3216,
0x70bfba35d59a9a,
0xabf9617c1ce,
0x52481e24ecc8595924e65a,
0xc1d44419b40f684d5d521fe76fdd56463b5171801ec467ac1f677b3ff77efc3e4495e17,
0x6970bc75eb7e79a,
0x28617ac19ff9a98f9a,
0x163f0b8879ae1751d5,
0x7cd07025b2913a9b2052d94797658807102bbade463,
0x20a999dc1e5f10cbb96f2d0a798299b9dd50225138b89cb72f33a5943279756fd5bf72d32e5c07807b0e73cb416c66,
0x3e209853f5553662c09704c29eedc7754136f6aafcc24e8d3ab64ce,
0x277f389aed2df121410db8330a6,
0x3f16354f99163a3f3443552366208276cc58e89c2a77c2810a5953fb2e50c8b1417356d9c58d029e6e4f34a9dcd24d716252fcd2a712e8eb19b4a9c839b7c6850a9e75c49c812054f3af22e6841e97b9a54fd2f736050b393af404a0cd1454f6afa5ee6e8b758334576689e75ebb4d42559561a82aba16ae830ecf1675ce30ddb297d9e2847f9d739ae95675d32e2dbf3af5d9b6d5a16eba22826bb75d77c5d66daadd60a857c0a092aca5d376555e8a4be049b4261484da79663cbe55655b0973d0ceb5d774052e617a198fa35d7e506f2db64964e,
0x415e4440da775ef90438156eb5a4ef69157a3d8d6b5b6ee7765bb813addfc82b49540a17c6e59ffa5bb4816eee3cbe1206adf3b28450ab7f20329e3a70482f9208520da743323216d2ded2df7b66ee8ded53008d4f7a235262053953057441d4ba14ce74416c797f24174ba4e429454bcba14a5e189579cf817302339e7922bad1f1d5e1535da5b6ce2cab42c6011249f223051a76057675b0da269105346eb7b2ddbe34bcd860ffb12d8042dde2f7a790ace8992099b2afa49e0ba3c604b795e515d97d1300e5f2abe0e1595c1e418ea100760565044294ce81baa5b6c63543da5068dc1765e40ec82e7009dd6aa606c7e302046c76c6c82b1aa97c2041131a854682820a22a64ec05555,
0x19d9d15b6ca872ab050255c16805a4890a981dadf6e4a40b0c099049ac83183020c8770c8d80a94b70446e0603c3773ee3c9a733b6b607adda72a5e7c991b08e1f828bcee808a66,
0x774e45b9dc69a2e157881e2b478e7afbc95652f2c4a733bc394e3c468c4e22c45dcb94a5be2c8298a6bdd5099d3879b770296e6b96ff732a3add9e4e2793c88b167389e459eea2bfc27e5cb8a66,
0x1c5e9e975d8f8ee2575557493006fef3a8a44a4df7a7a649ce93d4c2b6f94084e7738bd72ef3d018d2739dbc4d16df478bc6850ac255bc78b0bc58dd0be81cf38829c52df8a5ada829c3981db4cd7e8d7d05d143a7042a1cca943c2bce42bae3c7b1e2a4fa0fb441099c54549c13c859cc5ffc8a,
0x40987e09028cfe740ef3f05b32dbcdbeeb8ee36ea3c5a233ef8c1fa4bba1b7af7f178aa305f17240d8fe,
0x19d2ce5672a253096670d1293df446dc0144f3d19d2fdb93fa9ee125490178e36bfaa7a6c7dc6f78405e00d854a56640dcad7ef3c6481281206c276700c082b902920f021e2dbb6604f1c793ebf2c29202197fa250cbc08c497a0e60200432f3c746577810c1e667c0101617852d101d13241d0f2fdfa72ba07892577413c5201d33bc6454a8897c88379e8e3d2054af24dd152bcbadc557d1bc3ca2f828bc8c9514cddefba3a00a99409807df8af0e8a9b5b264154ea753028ca9849b761fdb852bac625710a9b8261f7f39f157459703efe7642836f711441fd8bbf4b67862dfde6be9afd83c3c7f69afee381f7f4da773c4a78ad46ceea50da0a7795e32b66,
0x1329c9c12c68bd8f03198e41ee7a733047e10f2c14ba9344418e29b971ff20ed8e4dd5656fed8023cb8fa7aa47510f1fd237089c13c81dc35346bae2a5788155ea8abdb926aa743f3d5147d816e7e9ae325dcba73c4b71af71e27931d3db40de44864ef2,
0x20b8102591e4a59c6de24e335f7051f885362772e125b9941924b6e1cad96271352d696008c228e00b3b9bfe52ce84c243fa96e81476270b6025be1c30147c2f214b08eeae0767f5708e3b0627419ae71c74e02408b8f7def035bcef24f45363c3009e412b182347be22a116600deb10bc01b88bb122b184308be246ac60038ca28e0c796fbc909856682ac22ac1c0f3c558c34413b81104b6f59832bcae18685668e0caf2a740a0e720a101c015e3a22e2dc0bcdb3551372badce3f02752a95276f9f02241e97ef4fc2457de9f846439c28c01742c242a17e05f19d70fe730e2a6,
0x34d2da0eb782d0aade7baafa08ef4a5b12ff7a069812ce64122597f33675ef1d2c09b80dbb1949e889aed4465ffc4ece102f56fd0ecff7b0aef04f433f32219cf321f7e85901ae02baa535c2026a6441c04bea1c2f8269ca1e4b82714024df032a6661b6a49e9519272dbf0cf64a9a4d84a6aa78f4b5f936394f59d42e17c47865efa47ff0fb2806b88e169ff7df8198f3841e955c06be64921704f4b33d61896a6a6c61eafcd58e355f92429184ce807f051c45cb9897d72e703012e082aa5560fd012659fb92dae629c320aea152db631bcd480db9a8560f0feb4b5768b1496e4dd8dc26014f05b5f3cb33baf14e147a1520650571754e41bf615ce81ccbe270414c54526afabb157afd0f6f6f94380dbf4e1665c0438bbbbcbab6c99ee0c494c4bb22bae572aeefbdfdc08502ed9b6765ff12aec0be0bf645c840227212e4808299c9eb655dc131e63cc58274cdcffa891233da2b660dcf4b66e673f250acabb42430c8b9e2e52923673ca849075b602333b9f6e260b884afe48b28452eac8a488c4182c2d8171d7721085b2ebcac4952865cf87e19fc684399d700f749340fa70b65f9cc23f9174b941696b9a7696e0653691afbd7416178886fee1f5a2696d0db8e1933d4ef266,
0x375dd5ecd67469e4dcc7e2b1be796502cca2a94bf5cd0e4f3b632f025598b93d29eaa8294f0ce2a90ac9ce3dc2c64ee9c161a14117e63852cee26b412de72e7e29d31f8e47961a45a2af6a515d70846198a25b7085b8ccae973dd9f8502ecfb19ccc62ff274212588c81fe79c6014ac442086942c9cb323ee4094f4947e96ce2fe8484fbbe4f765964fc4ff0956a597b0c071cb9b66f340773715f8f33cf0cf0d3a6c2a0e33df22a,
0x5252a646ace610ff5925cc4cfcecdf2cdf95dea55528050a4e,
0x17bff6c28a49490273263a153dca5ccb4b726fab6eacb92415b74b6e16594b41b096d866209cc660a6621f8cd35f055735c5bbeee23f24c471d02dbe263b8760e3fbbf13aca9fddc925b38ee0d5d0175d7cd5570d4d4c1591f55b77a60919397cc5217518133104a658a72e8d56e31817174128d0affe94da2f317e53144e,
0x144b61106054bc6725b414caa64bd29edd1c814b6c494ea84591cd1053bc3605414295391f3a3305c8f025021478cbe784f6c25b41c8f46418a38d3d1d7c93c93940a9270855cf4e3dc71d6911473cb19c384ee799dc2f807daee187277ee29551ceb7d2eb47df196fc03df67f86e24bd9f551c2ad552a5188b8a38e495068325ecfae32de7fe1a0c9b6ca6,
0xc9b91ed82124f1e736631021f6d33b8e249e371d8f1904ee011fbc7c2ffb70324e104e9cedf7d6c2cef232b66,
0x1685564865a14,
0x1c514ca52b,
0x1b0a40bdd1a77b817c9dee8a8ade93a99,
0x38a4903875360d60ea8173a8176c3a02e83302ed6ed01bed7168b6a840bed03067dbdbaa8b330ce641b03614,
0x797d534fb97d598f1f8d6d032c4094c32e294b64a,
0x199c5,
0x4eb22ea816156e81814b44e7b44a01ac8c324670af81772ba5e,
0x72023351d2d2a352c9d068c88b59f5269face02f1a548cb4c0bbdbc9d67ff7b58eee3817b21774705d39077b6c765ace959cfb8e05cd302f801b0b4eff4872e2a64a32b,
0x729278a6e471e29442da714e289f1538e8b9fbdb21a,
0xb2e8ebb1fd5456eec572f799d07516f377769db14ce,
0x149e74a717e33a9ce4f4c4b87536e9b5fbddae57ee98ea,
0x16182ff997540bf9b7a1d1611,
0x5f74bcb747281cd83590a3cb6ceb9fe0356cd2b0fa81d,
0x1325aaa64e51af57f397481d,
0x8179552bced230217,
0x7b26bb4e72ca1d418902250509c61a6fea8935550cff013cca244f52e309aa26f6b9ec09c4e604ef8a5b6629f877f4bd72fbd8133cdf766edb0a273f68904e274be7105ba89a0c1137c395c2ace6f555db77a6139b6f79c978939049939f6f56a1855c7372d948839f969596,
0x13ad49d2a53634ae4b76eadd9cedd29d916aabc7e6c93ae73e629ec95ba9ce73c912280ea16aa8e7b32c522649cf0753c7b762764a0515746e62aab05b9dca41cfa840e769117ed2682682c68a2839920845f26c782c1b770635803988bdbb9aca14cd7051ac6d1b645c8b18ca9fe1e45e5b289372bce500673d01dd9d435c834b451f273aa1cf2daf3809dbaf38e754bce76ef1e55ef3bc7dcc4b2e85a877d5440d61d870d7b43b0eaa8d579fd86b69eab4c3bec3f609769b0fda93f6f6b0c25954383af807c5b93ebdaa8d46bd8aa14e12c6a0412cab5ed1bd8b90faaa691a22509905d47d55c1d91c,
0xecf66a765aadd4e7bcf230415c40be00aa81ee355a9dc703f49d570410e7548af87755ba7c0b5f6fd9526a7d916fe,
0x29fe03a35aca37ef7fab203abec68ad94987fb494ad14c19cff86a1d2ce35e995b9ceb5f80b90e35af55d963cbbac4fc1d21112675c,
0x14cb6f9bc22ffc22e6228c07bf3b301ee6038c7a7e75747fca8f8f9e555a379af8e41dbd91ac8bcfebe7aff3d753698b1ce5d8a7ca4801bc78ee8022099c7bf17007f3a843c706fe81ca760e493f7aff46fc5e5652d937ced0db49626ff25ce3611,
0x25909fdb1b078a399a6e68edd4b393734745ad113d8f09fcbc6ba16e2a13a8a1,
0x34dbba6bfbbc4ec9e43ce713ce80970a32409ca530a5713f43dd0804be75e2cb812f7401f69d78b7f9cd5741a425e89ce7b90cb039efb1a593acbdfdd35a8f379ca5fe47d97f3797cb7128f92055137daaeaf8f0c3bc77cd93c3bd9d727d57d8b20ec9dbc16724b7ec5d6495da9431b51658e7d929b8eea279d932668a4531db16944c75ec5045e8b4da284fe31cfa76d9db2784fede8c676e39e09c3865d95fbc1d1e6164c9aeca1bf69973402eea43ed3f6755c16746df38f30b04c0108,
0xbe34f69a7cc47f2c7d35559f6e9df3557f6f913be3426b8997f267f568cde89cb4481d67b7d1d2a9a96e67ccd3e4aaabac1cb81da9b24d20469aafb4e50dc350da26c9f6b27e4810b20b20b435,
0x280c6deedee57d8a3908bebf65323ed37bbaf8c7721342ac96046efdfb4a63aed6fcad2ad155641d1cf38d55810bd35bb88fe4d6fec4838a7a59aa83b9442ec269200734fe58c803cb1a7fad8ef9942e361e4903c997f31d2e2d40fab88b9675d732b500a0a0b94b3e5b012370a9509b54e5ef440f2c260f910059bfc75fdcb3e17a691fcb656ce36af817e530076aa35896559ca13abd084590684ee83b61ef39fbe64ac0bc055dc87f57a2857c596,
0x63386c6022f91ed8f4a58cc30658aa63c93d647e558d18c1ef7edf3944df6c3de688dc63e5838117d01929b8881ef424473efdd95f38ee193cf94f1b9dddbf1a010e125344ba46973416c73efd8677691bbf60da7f1a0b2862159592db02897415584193ee87cbfb916d86617c6f576df3731d71076ef9e5173e1304368344b71709037ba3adbb1cbd93253aef5fd6addb9263ff3ea5f65f1d77f7e3f2cb2543805176e498efe8ebe8697ec89df595fb5ae66ce6bf5f13414e641602d2dfd817c4e83cb0079a728d3fca057a2435f440bebb96fe5e890194ad26267f9f7c5b8b290cf8b3529448677ec583396f97c268972f68ad12260302c380ea9d6a69a5bcbf13cd41d12f9b0e075da1c4d53be4f9f2df78faef960b2815f79e09479c4b8691f4f7399cc34a4e705057ebba0f3899ce26f3839a08fda2630a5f60bcce5d5e811250927944e082e65e742826a9cbc61d1192b3bcf7dff21bdc831fd2a95357875f383bdc1731dfdc97cf69260bf8abc596ca,
0x69841c55b8852d56e6b65f49cd3e93ab6aaee048e3e349ab12cbef8953fc5bdba02c598d94f0979356a8027962c29a18757f342a3b6c99e7b216e557286a8404fa0bafdaf3c5b77f8a518993a22c00ff7dd45e2dc5c76b45495397d01be6cb29693ffe7a9344e7b71f27cb440a9f5fbdf0aaa7d5a109122c7115719446efb45a47fee7767c24b16340a9e52eb5652d3901,
0x1edbb47d9f7214bb7f995ff017a316dee1,
0xa599bf2d873fa4ee60fa9ac62905ad05858a9f1b2ddfb4cfe02159d6e059f9f24f4d7101317ff69b127a66fb2d55bdcc52,
0x194378c509d2b7947f69b1bc1fd1b49aade06e3ec9475bd5270e9ac8e3af717ec7dbf7f19f99c61a71bf72c71eab7c54fc8fc6c6af649f6352,
0x6bb1ac47ea982bb81f4e39355b99bdfd96f975511,
0x764f6be93ffbf601f1433d80382ff2dc52cffe4e0bc2d91be6ba34a6b9b3e16d736ef71f266ad334f84f7df2d94b8e0573c5ce021ec13201364a,
0x161f27bd7cf33256b8a956a9cd872d74052932ce11,
0x9a8128fa544342c9596620eb96d850440ef3c1a485280edc7bcf8b341911732c1dde669c516c67ba967de66932f73b1f8ee692ced45372cdfccb42d79be7f696074581de689603c3dacdf797cee0b3b139e639e09efdcb1a146288b04e2d7ef8b0adf5de7799a7b7572d0c8d114ad14fc0515d1633a4d24e11,
0x2141d29baf9da6f16e9f80e5f21255b8bd69bb5cfcd2e4a0678bc5c4e273288a50a2eb6e9f4133ad3760569b302f9f4ae9f832d947e7d698ebaf6afc3d9b332b0f03f3947cce6052bcc04e4e39c7e174f4ae4ff81a92a532567f5d729eaf7e778fd86afdbe72df1ab6687efcf8ee0257b5fb2031c23fdb3af40534680336ea0e36c0906a95d4f1f94d9b3abcb01b538763bb9be65d5b36ea7bf70194be291cfb8c13fb3fbf51dfdf04f42cdd86c077ee386ab68a7f8d00fbbf09f16b9f4aa216,
0x16e6892c52074879f90bcd1f9c32197e72934fc894f7cfc99a04d5bfbfff4832fce7199717aa5ae839935a165d678f9cb6e516c76357c83c5ff239d3944bff09d67fce9ca520723d5bf8181faffb6fe1a22f41c13f5ff6df867aa6ac3cc,
0x5fb5ab76e3cacd4d6686df3813a44c114c,
0x6ac91d216e9415ef523b132d8d26b164852e63f3b8c535a4bbf60283a86a8eb082722833f41d04496d67284ee88b3566b0bcba40fd05a6d29af41c581ce2270ff3509f16cac31a20ff51ea38b0d20c0f09d924e2dba952978361953cd0d5a707a8d1b398e3454f66f92f79b37e4fd24b027bf616c882de7153f57968b6748a62f8bacf090e,
0x52728eafcc51cd9f1aec66cf8273671ae8babc93a5706037e7927dce6160eb428752c74a4e51e75806194ae1d69831dc872f4917500e964edd7e7017da7011592d71701b3e3b98b77729ae4dd6a6a5ba74e85c0ce8651dda5c993e94768ed42640f4b2764c9e2da6e9928eec8a31569cb0593267585b64e49d7c951811d9114b0e592bd974da7d5f290361ba7c3b1401662dfbd122282c0256c39a64dbab561f311112d1801169ae4e0723a0c9d071b750da191ab236cab9590d1b1b390471124fa23691688da8252fde08b4b317d37ed2493f5b8644927bf78032a8905805cb5390e5a9c345acbb815f86415ff75922bcd591a4066bc5b082bf01b2b0c25c3669f2c2993631d3d5edc9ba,
0xbe7367b4ad0d5f5f0b4d5f6b38b14357c86af8ee917ded2ff54d481ae084f7de35c779109fb208020c1c753ee6e4233212d866b93747501d241e6,
0xbf666fbdfc63ccdfcd63ae7688b2b7ed0af8d4803abfe35397f46f05e2ef3f720177451d89d43a7bb379c7039c5eceb61d15958651f238d313c0d100e5bb9645e65a3696,
0xa4872896c8fafbe49c51abf3bcbe5a83a4e60ce8b724a9249374fba7e4bf78e706f9fb2fce508b41d2127638e652931ac33a686588ed721af154397520a0740e6cf2ef71ffc4944d13babc22d14d79bf02eec49cee1,
0x1b9767cf08b1059038ab38a3df5cf3e671b97a585,
0x70f855f79673b10e1f0a245e963f03bc5120df5915e33a411,
0x40fd21608754d53d562490a03594bd,
0x1a0481aab40360b011,
0xca8c8c485d8dec7e159883adb061a1f8330ad055fc4cd7baafc98f2ac42cafbdb704d336eb6762f8d7d726d7172041f5ef2d91b624f7ba53c290f0bee758557b6296ff96d8a2bb5e550599b1ff5bd7739afb4c735cd14d32bdce7dd68e69bb5cf0b15045452ec5fa59e,
0x68d039c9ba5a9c2bd28d490b90b90bd518dc98ae7b07a8c8222d1f515a3698a1c8a82c2bd1500e20806b72ac320828735d0302a51a87fe39f668e54abcab4ebaf416f4402ad0f422f6afb11aaee7a84a91a8dc571cd768b832aade095dba72b45d20b03009bbd107ee902d55e882957752ec0abdd0a89279777845a299f17e22f20ff172da9b9961d96483fbee05097b8530eaee86bde5bb2d7beeedbcdbecafbaf7dd7451a9069e,
0x1e8a15473fad2d1653371cc055df7d56ca019b99be57600dcfaa4734414fbd4f07915cf7049f07c1651e,
0x4dcaa71c41e1e88e988b1161ee78e3dc2a8a445fd44721700e718f634a64c299c70ac7ab9f1459f9585455,
0x185337f30a15497a556a815d92f555b0baa8660e93bf86d6dd16db5beceb55673e774981740f39f3b3aa47c83fa672aca5e5b9c7c167f40f6f4f2adf2dd2aee1cf33cb6b8bd38b689b697fa48fbd3a796f6b499c4cf8dedd5b62bc3d19b8591a59e,
0xb35efbac16aca0eae0ddeba6ef0493a68a,
0xa663bbf6381e521f2f9aadc2c81b1cb3136d91210d830059506955576c3e8b4b478e8b6c47f5caaaa523440b13c04f389e5b418b3b821c6dbd2e434bd0d800d2d4259acd3bedbd6771fddd0b27b6ee59cf68771fdd48cf55d82ade7928aa2aacba51bfbb55bd014f3de88dcc32ba37bc771d1444bba1e28aefefed73fb00df789a9,
0x9949958338c652aaf955189265710879587cdf35252ea733a9311cf7ea0f9e10cca94464eca3c49d2b3a3611,
0x22ff03d90b95be9cb7cbd2151842fc43c9ec4c2a288be12459aac274eb2e99c413c13fb24596a890565826059c455a155aae8075732849d32177e42dc8b5bbaa893e5806ca7c7cc2ca1eaad96aa2492bbfa5c432cdbd5b4bc2b259ea5e86db059cb1fdf2dcd56330859f281859ea8abd6f8513095b720d94fef440eb7a1b52ce05985ee6045fcb39e0b659d30a7532ae099e478a6584570f9e2217,
0x64dcbc4ca1ef955594dc387ac0253c55129e14c925383012d212d2e04912321ed234b06c027f580a752fcf554c0055f2c140a8ab8281564154938de989800c612becf53d2aa055303df5858d9e953d5568ac321aba2c175b61f512799bea20f5334b7f4c6363553d950ae7bfa3d4ce30127210dd53d060c1c2da63129811401894c08a94c06632fe522853b1c73660f7a1189987bd0ccc317def4c38ae5cf6b0a7799eb87145dcdf7a8c17e524c3ac5524d4c39504838962d4c382e230e07dceb6e586f3067b8518b1bf71359873d2ca16bb422184b3848295f548c4f4b284ac5942909e9175da1414342b1612101d68b9e8db5622e7abc1eed587be28174b5aedab436fec26b519dd3a6756f7f09dab5e74d6a84a661d70c3e5bc1222554f7958,
0x191e3ce3459c74f53d00eaecd05a59c37bcbbb1b92da2d84bb34c2576692da2d818b97676e62c5a85565a2442076f42737d77d7c2c6884c598cdef11bdcb05a63d81565813d0aa8276131ec155cd155cb3f5d54b0ed9db9a7a5ae4f5577d676f4a94ff9fe94e599078d5cbb7e637f6f5f6d1cf5f55ce393eaafae4cfc3d145845fa,
0x17cc49e9dadbf302b53f8d24f4efee5b06c111,
0x213f3239064f73209f91e72f999ebfb71f3378323593f53794f5d7196e24a6c1fca9c2b05d7b9204e60c6f5b9a59ebbf3412e012313769ef7ae23ddddf34c2c43f35879c66297655b3d537,
0x3d61485e49faaa42f759265719faaf639c1c29556aa1439c14df7dc65bd5a67592af75ee55abb92657d9a32ac0aab665b285029db2adf91ed6f1494faedb323c325d915ba459e,
0x70a6d77f6f3d712524f1d8aabfb835396fadc8a5383f26c42ef8983653611,
0xdb5536aebdc1ccd2b,
0x195a4,
0xc2ace5c34ae30e7b6247f33c5f57e66bd65744034411a4,
0x7b1de135a4ce478f363602704f74fba7d5bc13bc7c30613a2ccec5e926599f3ba4208dfd7c5,
0x9565e56498ef30e25ce5c09ba,
0x199c57a7,
0x222abf16cac903084fe9d1394d84a5f332042c85ba587157b5d72d678b6b4055d791653b2c37ab14c1,
0x7a24660003d19c5b8d1ab43c19c503d2bcfb571821d2215dc608f494bf156ae9d3e9a15ec40cf4873d25d48566136772,
0xc1643d234aca13b57796875ba,
0x4b71b59927dbb88bccb24fbc7c162acc7d1e62d2b14c1,
0x7a285b483eddbc3374ae0d65414,
0x0,
0x0,
0x0,
0x0,
0xd6,
0xfe,
0x0,
0x0,
0x0,
0x0,
0x11ffe89febcfe3bbc9ce88816,
0x195,
0x4f1496dee1,
0xab754e61b66b53924e5bfe16,
0x10fe,
0x0,
0x0,
0x0,
0x0,
0x367c2dfe463,
0x0,
0x5cfe4dfb5a0cd87eec9bee3dc6a,
0x18ea43186584db8a753201,
0x1e361e11,
0x0,
0x1dbf8d594268901,
0x1dbf8c72185b2c37c808b600111,
0x7a73611,
0x1e11,
0x11,
0xe2b2f8d8f79e5b2471fb1e9bf44f9936f1cbb2ff4c746f5fe2b97bd72f46caee80ee7727c38f777658c606914,
0xb393bc6d0fe66d96a863ea70ff56e7fddb390f2c4366d9c5d5556ceed8c6d8cd69796d9b65977b7ae5df1946a31993bb44ef214d38c69b4ef00b67130af6cb11,
0x1edd5e57f2660b19dc771467539cecb62ff483b4ac5fef3cc78cb3b7bf647d246304ecb11,
0x7dfcdadb5baad678612a42577b036,
0x6f3e6510c6c95ec2a17476a386bc5d08fd55082755fc70d73455309cc0c19f02c105552e3bb31fbb755f935615e3e04fc9fe4f5cd97e25dbba0ddc3155c370bc499b587a6b0e1c31f5f85adfcf27592731f18d0213f95c2df9a46c2df9a79596fda3cd188ba99552e7a07cd77f31edd7365ddebacc7767dbbcaec5f2fbf20f36cb55d4aaf5de578b35078556c51531ecdb7725e6df9d654f190ab3502245d9aa078f63569cf751c35e2edba89476aa09f27f6ecdae2f2ef8bf44d641863615e3a905e5e7cad545dd28c6f95ef2edbb795eb4c3340fd2d78e5f30c11b62deb2d0aa,
0x345a665057d04476f6eba260c62ecbb80635ead759365e7e8c49ee5f2ebbbfecad6c26cbda56d7d2eddde7697f630d6be54e5ebc7ced86d5505bcfed5411d74abcfc5ff514d3662ecd77a3dded36218fb08a7dcea351aec646ff3a8c6f161bab6bb3fab6d12e4c01cc49d383cdb1cd55f50bbd19c753eccaf51c67deddde1aaf4abaaef267e0a93392714d05e2ffe375bb68e1f76302642a5b18c53c3ffc64b772f18d873002a8aca1c90c0138c82bcfb3eaa76c2a995233d8151454c1fe9acee46d530c9009854abaa80107033415ff8272ad9de413466ebe404897ff267f69df9504ba3b746f6d6e946fff2f6fcf498fbc34edf4113ebc3903476a3a886dbb49bdb2ed0eae2eb38d1557bfda3b1afcf6edcbc639750bb1b668b67879fff1c6c1759df4115543318ecb421dd48ef9f7c7a5a9d371f7ea28e14e3185479ecd55328c7d572ec2bdbc3ee55aadc77ae5c7deb3fdacf6ea8f2,
0x34654f893a1361cfa3b8b8641a8dec0a306f1275ef49b3bdb796fc8ff04541773ee349bf63152959df54aa554d71e4e9a47d787554a7db71dc98e4660af3f6f82bab8ce7a9c3bd4d7da3baabc722c1a9a3b6cb0ffd4f0436d1e3d56eda07d2c8fd29ce9cfdee5f2ecd7b2e3ed4dfca89a759b64,
0x5d5eaca4ce164e1f02b1ce9855be151db8a156f8558c1cf1eec5f1f95bfce7f267679c453e20a28f4c7cce299f1a10559a3e0a72cf1422e59c25bbc6037c55f1a68f9c50b646c15ff327fdc5251d9a2b75c6f15d1a076f5e46465b115672f02dd66cbcaab4dba3,
0x66bc947426697e2fc5ccaa6335532ba9d153a5ca155e24dd18bbf1876f09281ceca39d94cdb97b1fd063e972aef7c76efb3d2ab147d8ca25dca369aaf2db2afa5bb9765338850a5c36f47cbc9ccab0f57c62ed566bf1b8749eaba2afa4e14be2ca706fb0b8652d92b90da77225d949f04,
0x62f21865a5556f38ae55572cf6ea25af234f9f9d1b3faf9151501686d78da2806258550dd9becbd5643fa6baacb0a98e24f88611d4a4c,
0xbc6c6ca24d8127bffc9e51fffa4db3c497ecf15785e4fee8dfee687b3b6005f440317ff16bf9e2b3ab38039b3a62f93fc3cb37cbd159ec3f54fc8ce8c654253c4baa60edfd811c6ffe94a9bcb0c336fba932361b9f3e21b8e261a84637e0f551a84ba9e7a3be1cbd12bd34f565cb9eabb81cfeeb72699dfe4dfb1d1db20133acb2b7f74ef594cff5eaa0eef2e88787aace605cf772c9ee841d075921b7f54296a5d1c30b6c6eae9a7caf02dc9bb1ecdcd2c9c8285b781047f97f97e27f0702716518f44ea19849978d8f80c375b78dbea9f92b903c7474025181f02ed2508a0e1de854a46d559f7d2734dc9064f7979b1ed5b4be73dcd2738cd00e8c63d2e947dfa7e4bdfcbebbfcf742022c9abfbfbd27a75fda5b3a97b11a205fb363a0244e77a221b,
0x3d727b1cc5f26caee211fbfa519a9bf35521b1d3d18eaafe9310265e09a9ef1b38d4f793d3ecf7fa13d37dc7012c788661c6b89b2f5c6e3b4ec28d60f178d8f9c3fa499d39b3db615ecf5c1f2f3db4f752c3c534caaaaba09bf5d57238a970139cd4eab39b202f22e7,
0x26a10b39570a53aae82a3ac2d1955eca94ceac9f05484752aef7818e24c2bdbc5871134ea554231c53de2c615eaa8b3e148cab9626542455167aaa10c7a1919572b2d110bcbd234641b5012967c29d7cac4d84370dcfa53acaab8d4dfae5a92158c652b12109f275ec5e3e0b3b31c4539acb3cd423fb4ccae7170c5a64b57d9ab13d55fd14e33e317f189c9bf259e1b89e34d5fd5f580a735618dc49687a96f876dff4c84aaf30e1f4b7f1401beceb00f7f273f95b0b61ed9bb34748528f4d30b6a4aec1334779165295db1850dac916253ac5ca5136f1b78ccb196fb7b5cd9bb53fbce22dc4a625a5b5788b371fffde94c59f5831d5a05dee2acb88d06d9455a1167,
0x22f3fb44e27286c63a0d2c3a7340f90b1b2ad2dfd0b5182590c785bd39ca8750c2263ab14539615ecae7a55af7cf6c34b5efca17e6a9da5bfb95a25e70941685a16e552b68fac610148381502647b4d85a00a80ab552a956857b847dc35ca00374a4202bfae4bc4c6c7d7c4dc903821665d2499aae5f3834b8869a82664e170de52fcd36030c1a587a1ef0a6666ca8fcc84f549b393a64f54b04967b1eb6787f219a0b095d66828ec2c631a0abe1fb87a1223da5795d6847bc0aee54d7295d42d1352481c2a9f12aef07f5808e0e1fb5d05f3e2605e07e7696fecd50652136654d2dfdda69741dfd817c0552ce95f970c93f9ed74a2ac2524f71302e038181c734e3d9c7037e099a7a99a7bd6da5b0d09e806242529782af464d60faaa99cb3f5b697c9814d3924ab0bef93031c17d18e6a4d3509e0d9c0c684befe44705ede167363aefb2cf2595c15570fc707f463f892aa7e8fc0e29918f55696f1b64d6c04916047018e059084bd80e2c902b41b768acfc0306dbf4b38c754feef08d2c3f9b155d031e3632f483e4a576d5fa518e30a5cb2b9aaa55abef5fc4aba52f2cea876f745542aa7fc866f34bfb78b3d555379a5debe7cf1c635e421679cd0863aa0c6d2f0979fd69752f7915860c65961e04aebce00aa419d186291657da5675cab2baabfa609294feef154404,
0x223f587ecf7a3028bbf2c6dcaaa54250dc6595c238d52a73bc319e7f1084d8d49c798e8b4a00e718c7d2030d0c16cd220c656f08ebee130af183ab8dcb22c849b533333183c84865f3c63f8d630b31db84fc55dfec2c661153b6719a637c55d36dec2e8d84d3c061972bc685885b875a1c5fcb129d0b70da2a94e58ed540582dc425ebad1c538c0a85b8e1f8bfe78a03350ae8b4d30e92b89f61e3bb4e73c540d79f9ee9f4a2ac12f102cb2ca,
0x3f3ac26c24604af3f3b0c3855969e7b8ce627b5511,
0x39a7de0edf26619aef45b849893bf632e37e7cd52b67e574009dfb6dde7b75aec4cbf8e64520918bdb26b4177f6333ddc95d336ec6539e7592bb0bd2bf827cdc976cd3de4bf5e63dbae1e65943b7ce3e65d5321452fd3fc8f0a04e4bb88c844c931f7461556f18d8585d6b4005cf503e4df24105ddfd58a3b317f4a52bbb7f95eb60cfaab9f3d08269d70c8d842b7afb1946,
0xc68edc664677985c664cb8cef6c72519aaa96c6a4c216f32336eb0d2b7cd8e32c34ed8df68a4a95af6fa2ee9da2e0c4bedbabc755f428d28932bd24f3ad4d62e0cad4a32a4f92f9d6382ed51b34d8ca6724cae6a1439a9114d8a9ab1134ab2d72d7e02efa92aeaa29c568bd03f4f765c705df823bc9b2b1aa67c46586c1f7eb,
0x8841c30841493335f2e1d1f6047b6e1edb649386c62fe78c255559c871be8e6a6cbd4eb2bdee15a163ee1,
0xdee49b2b3da5991d8734aff2a5b5c54aea11,
0x41793b4bdd5c511,
0x325eac01b771af0e006f3b0f4b798d79ffaf55bc2cc5e4bc02f651f3222c05d8ea7419ba,
0x189f17f36a9a62f4c3672d7f7efea1034742ce036921f6c5f7e9aeec634caf2b1b5175382ebe2ce99b0e31c63ba7b0a2be858080b73f18ec39cbce5e35e0a1fdf3a56546becdcfedde59ddd80bef9cc1653cce1a12fda695d3e2eb967fe,
0x3936ee42f967f8f54c6eaddfe35e8d529dd82732c30ede048c775d4719a6d2f2b6e78798f18f1dab587ffdccbab8a05,
0x271fc51a5ecadb1b22b11,
0x1a476d28ed92f653e4b8abe78c6cd6169a24eb31c63f514b01b4dba811281f94bea201944f68ddda7680242f6ba34a01216319d395be858c634bc6dacecad75d9a7544758eba,
0x2a4d3e3359c697978401c50103fb76e97a32eba91d9a7a53913948da8e68fd48eb91b3f14e3a2048da7e7be7d8cd9e75ea7cb112392957688bb6dd4ab2d4367b75f9ecb44455593b518c904f29e4bc30adf31fc1fab79b36666d9fe47a27f6dfff6bd957e761ab79b32b5d605bb657ce8982917146b53,
0x3acb03942765687575232bb509efbe13ce7ed0c6bc6d81c8e3c51a,
0x9b6e9f189e3adde258d6e8aa5efc9ffcc4fd544ed61c4bdea2b9606fce86bfef378eba9fca80b897b2ed863,
0x20bfd0bef0066d5136f16e9efcff1ff573eed39bf7866d3217569b917b72b76f3a859cd1c8bdde515bb79369d0d7bbf5ae55d565d,
0xc14ed8bfbed3a238603ce,
0x3015bf4eb0fc0185fb40d574ec577d11,
0x145532264f9dddcd4ae9d96e6369611,
0x187bbd4eeeff39611,
0x66684c60c16adc1402155b62a15fe0aff615030ab8ba61a4e7d473bd2e2e2e415ba981df63ea6dfab4ff2f42ab8158ac13d2d539dcd,
0x1951cf85228e7e3305a7b3008ece1643b08abc97b21ca8090fe0aaf383b08b848b470da78408282ec2290e0646fdfe2aa5855672219fc84a827e467fd4911c8cffb1f121e9d54a871a8d7632eea25dd8ddfbf8c319de5c0f46cdd15,
0x243c8955261591820aea7eb6de0a967ecb43beeec08add9021df66169d70ff378af811,
0x3e37637f6e8b42b15c6fe96bd057133647e6f23e6e258a4e7ae201e2ff0afbb0cffcca,
0x519c7c5c7c0ace78091509152a110815513063c0542a63c70c8a71074fa7c6e,
0x6e20df2f982da93b05906e5ea76a4e4c20dcbb5137d99611,
0xecc8c801d922fdffb23d25730e8b5316398e6e1fb26de8b03b9d6b1af07d71bc67f0c0ac57ea7df95ea2a15e57f422a912ea2a34d748970e7f63e9b1cfa9bf4a215d9770fec03c4e,
0x464ff9d3ed3885c5fe4d03d89e2d543874610aefaf4dca22ae9dcf7111,
0x55b8ade45b9f0277129be22155ac33cc484b5bbc18faf2f2f2867c5a23c2e90f7d3cef08491c0e479d911e7d3827dbbd7d7d3e44d0924f5c222a426c9780cff854644d3d0f9fa7c9c5e9a82a3cf848b706138,
0x3c433f42f130c0dc19fa15b3898457008f3b81a8d3288ce770673c6e91171dcfe4e9c4f6697f8f7073bdcfc325dcea3d9fa70a4492a39d611ef04e0ae06e767785bab5f3ed53ca4beb0a19fc0c307a6e5200fb0494c8abd7d407bd296090f50044fb6eccc27a8e64007a8cfb01f5f6c88c290d5816afdff85e455c7084,
0x59b1cfcc4d1a90b7287c4271454b22b0984fbb96350bb2adce1dd7717d9beac0088a06a6c2b1ec2687ebe59b931a1fafa2be5966c1bee054e334e166c8e4481c559fcea8cf362ff86e,
0x16213521025b37aac01,
0x9204f9a816d7a8e7b1f915877e482b691ce44a391a90fbb490a8b8bea6c132542ff34125afc7dd0731d39d8457f8afe157670a6e2015156e,
0x195a97e3d54425c7f9e15fb17d23ccb3a499a4545c5fc2eeb00ea6df9c92705470fdc8ed439158e7e0d94cffadd89ad0e7cbd48ffe0d6a1273bd456c5f6c1f6beafaa2b5,
0x1bba9f87db70cef72495362bb0399721fedb3b5101617ce92e1,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0xac1a56b97d37e161d6e87546b2861d6edee1,
0xc8a29ba42365c951f819ad871c032e1bfd77d29cc8b60717a501d,
0xbd32f17712cf8f8b4cf8f8bbe32de11,
0x20a65e395c7e46dc3956a156d6d67e705ac65,
0x2084bbd0425f756a25dcef196ca7689bfcf6288998eb853daf971b9b3268865449f16b77585ddb29da1c503b311305a2ab30ed4494219cec224d7655bcdce7b2bbbd961561cde472e6a1bef366c25ad5b27bb32f410ddcd5af9756fc384b255aa24b5fb16bba761ff667e843a7dab55bb0419cf46e8585598dd0d5bd6472ad657b7ecbed21ba3d87486ee1111ce15ba2203cd086730ed,
0xc8eca4d9199089945dd2e11cd183865d1cec9ad12ee817723177c9683b8739f84b5f613182d65af39cc6300ad9cfacade4f839f863875b01b50ccbfce7d67f229e460a28e46514723ec9a311d91d956acb59eafe70f0fb49bed342239544c45d9ec11aa262282dcf60893114576117d6a5513765a71ad238f526ad7aa4daab4dc75212eeed87f4b88e7a14b8ef49a447d215844cb65d6e1d2d183ebab848947a5c5e9b3c5ab5e496d3e2f4ad2049787408fb4109447d84453fa5b2d2a2c3f561dd27d592e8f08dbd570ff6ff6e5ad851de5ac4747db40e2b0e597b33513d95acba3b23935d8ac4c65c6deb2f66349472cbd965ce7f632e0791cca2592c9435e4732ac7cb5942d722c703a3596b1cf6917120bdb40db3991f4410714893851e95ef6ff1ca3df147c8fbd383687587bb587b0f8ef942d722e0ba968011,
0x48b7e91f96653e1c2853e5f0ae7713e61d6476cb23044ecd6c8fedd73b2c8c1bd34b988cfb3e91e56132ab2d4cbf8bd8f8b11096d2fda08565ac8f17c365f74c868c80f57c3b86268,
0x1f1f0fb23e1fb738fa73eecaf6fa86e0eecd665b7aca3f54e758f41d91de399668f943de8e3c3d907405ab00b7ae6de0e11965cf784b91e4a1d34f5876fbaad6996e45c,
0xa315f4c21987beb135e2a7c6b50cfe390a822c3158c46f0cf8642a50945650a8c1fe595737c8d7378d95526a220b905cc4668d2fa79847ca3ebd503a28eddee1e1ded4b29da51d1a3e741d653e8ac98d6c7ccce82e1dc3bd42adf8399c,
0x46ca7c8ee6ecf889ec3ed8cf9bbc603682e5f44db145a6a6e682ef185cad8dddaab3ac6afd97b2d9761d6af79f253e7d82d,
0x495bd6e0252036fec4add62d840da91a5bd74bc51a3606e27b2b3256a22ac04e2ca754f3da87dafa46b5e288f33c3caccd352b2d0e553d45596929e20a28f60e3c10a00b39fcabfbbadb6411595122fd54ff429ed7d43c359ace3a51fdde1e587f74c7193b7c03a4d01b6a31ac06e0d9e0e6dd22634409ad8efecd0c3a0106db8454447596b22a272d42daae456943a4e56d756b4427268eac07c88931f3e4fb559f4738b56567cdd28c79d53ff9bf70e7d1cada839b0ed1f58b20b839d95b001d392894f9c9a587001393ba9b1ca6dae86ec97d363ce5fb01d9d0ed905c89e2e87d8edd97d26b43bbe2f40709b4a9229b9257c81b34a8,
0x8f0fcbde7179a309e2e5e14884ec466e12006c9dcadc5bb860db36c71d38df496860de4675bc43ab2222ac40a095135a6f75819ec394111f709eb78b9cdf3f630de14a024a20dc1db5fe252023bdad74f74fc3a9f8b0292f7becf9,
0xcab196d8ca9191e4acadb2dacdf65087185e459ca90544ce195eb591d6af5eb5a2e3cbc89845f41b318d609b1bca6af26a25f48cb60ddf15b6596bdbe4f996a89a90a252a26a45e41b513ae3aea0fa44466a465b7ce42af04ff932223652044ada142c2c2729ac29a9185c396b0eb7b0abe45da2af157c811429ad6f6e1e1102af6128515a4b9285680588d0eb08d0f0b0cd0eb8762684444a2334e22c332fc762564d8665f43c3acac2253584719cea69dedddd7b756a1c4fdeddedfa3fdddacc8c3e989443ff9bd312d51dbc4d7cc94d7b01a32b2d,
0x1bbb4a5b640ee120f61f3e6ec2e18364c2eff6c220f61ff6a183675c384c044db841bc8cf80e1a106f23c2d626b16c2ef20f7976b9515920457946dcc32e335eacc3b2fbc1cdc06cc5dac323b28c8a179830a4616150bc11cd79f682902f7b7b78a30a143058117b599c2de17871fbd37582486776fd41bcc0224eab6ea1d6cfa472152b4d612170a8f0e165514880a5ca5636a184b5a0a5b071d2570ed1b1d0c7e4daa245700d5f0c1627bd2b7c32a341a3f0e24ddbb68935fc380a913acb5bc9449c483a2289114aded6e1f6dc997098439294773c3c27d653e5287559f2a2518022d4c2acd42365077dd36e1c8f589aca499cc603a499ce278528a37b786eb6259dff1c0d8894739b292699f9dea3ecf98c61bb77a99d84f92b53b2c66b0005d6329f4670a677178a7fdc67498248882a16323b3a7cb0015adcf7ec283876bf71384ec18e1819455f0dc20c3aeb5eaa9d8cbfdf36cc494f62487627128cf8312062683c0c4ed3eccf35aedf072d7b633bb644679ab6298994f03b6456c1656670e9cf0947a1edde61,
0xd947159d9256b07335f50d925133d45472356ff785472384bbbf5acaccb19a58d9b4d43adaad5acb2340b3edec9c65371d5e89b72ca3d477fd1665505c7ac2ca589670ae6e0888889e6ab52e2bad672b1d0b8b4ac7cc10b896258b4b166827c987adc27cddc3653e8e8e51ea8951deb544513187c7ead0929ba85aee31fd5a6b63756b7929f832f1cdd9ccd1f709bb34253e5e919a0cfe2225aa7f9b7959bd2962ea8f3e956c29cca,
0x16365ca6b6344360e036524963523e11,
0x7c56ad98ebce2e012a46504e664b4b4704c4ee358b04e93b62238329316bb4ce72d78dc271f56a156f57b0e4651c97c4ed,
0x1f1f70fcd5b1d6c2806cddf0b8c747d81b2d67d7ac0ffd8b85338ee8f0bd7c28703dee1deaa7c5bd89adea294f28f58c56e56e71c2b81c567bedd98027dc1c2948b,
0x8df60a1512805923e837adc2e0996b25242206fb89d,
0xe5d57c222c97402f29d1ab9a2f76b23ce3cd0175197a01750d0d191a46b491df8d8d657239bfc8e52852eae4e34c956,
0x3859395c0fac0ce0ae85c27c9021a9cf543bc5e13ad52b3e,
0x1d55ef51914ab76287708661a7d96fbb61f9a62fb360ebfc234dcc5b0fbcb8d68b74d6f30c8ebe16e35a5a89493cefb8d6a09f89735ec2ac7ced9457938daa99ee37cab0171866f2190e7a8d1f065bb0ac4f5016226535bdc3bce3a3a475969ebc18b9119f2d,
0x535a8abd28f33918ad9ac6569d7b19628d362b0729a75d546754d20eeae9b4453123451e4636ed3c8dddc7755c719cd2a69951665b14d326c6c0ed25acceb10b536d342c6a4bd96b8192b4cbf6e134b469f2ad0d1a568d2e578c85acb78c85f5a9532fd8a3b708eea36e1d6c725754cbc04924f5b32d99ddb6913e12391ab633a8f5613b6343ac01d455e864ca8b80d55bcc7aebf69a3583d479ded82c19a1781a8a3b4e4546d36c217a544752342c32d492f10f24b1bf70f8381032c069216743479a1692fea036a85b5a69e0255cd117a92f92a9ab932dd700f9cd110b3ae6b696dee1,
0x1234ae231c1df191f8e4d6e1a570c94f8e67b260243a8b844bc992ad48e1793f13664f87edd93255112d163ba238c97edcc812eae87099494dde6deead23edcde34ea4a900e0e30ea3ea3faa6ad3dba86be323e5,
0xb576fce91dfbae3c951fadf6f2c22893e,
0xd662f54a6484ecd44a0eaf5b60c5721aaf4a50f5b516165ac45ec7dedeca3c334dc4442fab5b866ac98a7ce4231aca6f6f42735e6f4135f1ee81db5ed02c7f0f9ba6be92c1a390a1340d65292c2fbfbeb8f61c62e6d1aa161dd54332fe139b4c5b8b90b211ea38f98b5a7cda406b85cb5968f969ca139a1a617c8ad3ff5a60d467bce4c309cd7cbf68f7f2fdb0bb5099462ac4ed,
0xb9fc446ad3d5c325b4b9726d22047d364c99a5ae1e1e4ad5c729d61480bee35114d970b2647929401a40ecb27440029114f554639459d4aeab94d307a017d92d2881d5511c81926b2390708f548f4b146dc9828014008e918e5e7e03e1ae1a035b593dad8e83abd10500b63ac81dd5b4019bdb6576bdac8c8e8c8eb92e41cd9da221ae4ed1133bc3234447922393b1dcbb276b85b393c2ceec7c94cf0881a0e22af759d3ecc5e1d611111c0c417fb7d8db98ac95664f536769d369017d92d7276ae34a7ad2d461d2d0c7915b3a4a5923bea6a5b5c7e6e5369d319e6ee98cdac98501797a36db1d616311df0a530bb1c9633443df0f7f44bd916b4e4368dadcfc8a8f246d6497bf6f2512cd6156b1de1568a557faa7a8aa7af3f6520a3b4b67aabd,
0x1e5d684f2597b60f684c83b3ba994e4a53e43948288988f62f7a86b927435ac8ee1bc3d5f1a30feafffab69b11386b948c91cdc008eaa5bfd992b434a3686d2d69107cf95ea6ec2c26d983b3c95a86b948807cef0deaec915ca8abecd4c625aaff793ee1,
0x39c8a317da9219bc5a7f27c97db8d2f78693ac50d3d8bd3a0eda7779d316d159c3e178dfb76e3e34d8be071f5e06568eb86bde172b1688476983fca362fb75439599d3b46bcab4a1472d,
0x1d3d2f1f075e99f13a1d35466d2019a07f62f6768d64bcd6518e566cb95e3e33ae541db3ec1cf9e93ef03aa42ba551396436b2857677d35bd085bf14676de68bc6a3a4699f9a92c75fbed37ac8c956dbd64668edbc1a5a40fe39f765e9f99af29dad1f2f635d5dee1,
0x224487471fc58158e22596f1238e33b2470002423395b389c4bd06677ccbb20cc6f9d88038be3f0f6a20c4dc275,
0x1b945f977efba449e765ea888ad3cd3e37ff0e77e6e23cdf8711f23bfcdccb197119c934b7f16fa72fa2492d95849bc4a6161d5e,
0x6323bcc3767fedda3827e39012a6fd56faf8c2dffe2eb5fc2bd58a98fbc890baa7a6f885985,
0xad8cadfcca44281aff9c4a18242cc6049f9f704b8f1c9496,
0x3b4aafb842aa9820fae67ebb90e67da44bd8202154b57d9cf76e50a473e839b3415f904148339e73df781ae766f5a975988a8ea7ae76826759c2a822f489464569fc9f9c7feb448a8fbab580e5eaa3d38bc486280f5ced217c27f5b427a7f0bf5e84e7f5987af81a06d1fcd76704d06602742f051f1dbf867d88bb3986313578e472595cd85a641304cf5528ee67de15e9bb7b78f9cbd9cb4c102bf55f9a0181365415932a018d9a09aa32ddbab699b946907cb4735f208cbc319f87eaa7dcfb51dcc970a4440eaf4e2fd60a,
0xbca205ab6b60582be6387cdf86d5fd01eeb708a8ffaa179eb9a8fa757a9b4dfb821cc47cc6319cfbab4689b83bb0f65898d8cd6e308afa25a6332007ee26f1865657d6723da40c2e02f52bb9298d69d6ece73af0e2a69ef68eb4dc51c134513454e785c6c8e358b155f63f22ca5eb6b6eee306b6b65245e8ab760e471d86db2e33bbaef65b3d9c724af3ed11b6c3eabb185b0b58e0e6b773ab639d74468719b1dd54e3df39f66a386cdcb0369026d68ac89efc2aa6b6e369c6e2359d63d70687568fe9f897d709c4aa08d35a9c62a4578bda069953d1a689f6b5d0b56e22a8fe478743708a6494f9f01bbb3d925ee724f1c117fa73edba3b0b222af51fcb3b3fd9097c6e5ecbbdd9f3561afe5dfbeba236e28ec55cb318596cd28a7c2889931b918cbe182072d9a36d5acb1a39ded4da401cd00c75,
0x2d785c9bd10701f931d70056888e99ccab58833eba7937e23f4fba7e18aa1b2c47a2910cb2265f0ad8a90025f320222a552657ad9df5622e1b88061b708912aff5ae0677c4703d2d0b55c3cf4fb2d7f183166eabcacc1c75ee2e249d278208a9dd,
0x713c888f13b728fd6f594bd917c7a7ade4cf8d34e36ca16eece697af0b58f514592a34ecca6f4ff4f9995af5bdc5382995bde28fc6ce6b614484b8b8b2d28e1ef0b399a448a7a7a76676671278f1426ef4f8affa5b770f8719a63131051fcacce75e,
0xcd21e939e345533e17d0aa9dd95339c4687bbc4484dfe5fef64b76f5bdae9f1f6e3858fad673f0f73d4db857c077d34b96f11cde6fc3d978ce6da0cf12ccdbc6fc3d90b7ccaca0711544cde261ad78dea3c7222b8f9c26333c289bc86e276a2c2f329db73d18e26e74c4bcde467bebf5f3cd6bc271fe212e17cc612ed7ad3f53d0aa79b9eb33948f3d76734a75,
0x41b3e957c164c06f79f65cc24ff255f5ac9c58beb294337de7a2bf03eb289a9a5151ea158c3d77d97329d41aca2ca0ddbeb044f3d6325d6c75a6ef0b340b16ba2acb385e,
0x6aad72ceb2d2da3996bc1bd67d7b2b8b2b85b6f9f5ca5f3eb9e5f56bec771e2c09a5232ab44d4d67d2c3f8b74d8e06a7c580e8b47d65297c59b1e5ace9cda9b2964b33cef873887ae4b130567724ac5e1e1f6a5f3c32562f1eb520ed46e1eb8975ab29e7a55ab7225cd079c9027c79c79d92da5901eb6d04fc8d49a036abe44db20b459004b2ed6ab279a9db775bd293a5822de6f289e3a6e4d10b9014ef3c0c003bbcdd754a58da922b85126f937ba1abcf355b89251a9356f403701709d44479888e64afaa7fa73a75513cc4558eaa00be9537a1e7140553c0d8e6a981281cfe80b39fd8f3ce03fd3dea3ddc0b55ec7dcfa54f63c5766881818f3ec02c0f59b847e9470607e6fc22223c3acfbd3a01aca96ac6be,
0x1e420c5f4e7652ca8dd652c107cd53d6b731d4c5e47ace0f1c16543e549ab9dfdc28c97e3d2dc4c556a4811686a9854b52ace2f37183fd68b836a951712f77cc1bd63174ffedd388697dd3d8b837c3258cfdd7246083d0369646c6eb777467c894bfbac4715ff463cb52a0eb593e,
0x2970bb7df52bdebbadda13d00ccfc6ee1fc8a395a04e6714377084f48442e53188a8506fc90de41c49a4dc69b7e5e4bcf0643889b76c8a084c6eab2b2839e84a5cc98557bea271c40ee0911193646c6bcf336ee2714ec71191d789cf5deb2f703c2e178b80a664522547e2d64b57242f43b39bd11a5fc4e8183bf7abda107772ddf4f4b54c831f3572aa8b04b9909f279ca51dd6619e565c4d74f368883065e0b5877cb75bd4887728ca7c599478fc195bc22d52c6a337996ca78f516592b9bef956d66a7ea3fedcfbcde43fcc3d16aff4b5a9f00a380bfe6ec1c8e7b3d5ebae71a12b4f26cfd5aa9fcc7085c591adb8c642e2,
0x19c2090b840a155c3a1e222e4d5820948314a304b8092129634670943ee2aad629ac7cac250452a8f848056aa12d085b9c2d1a2ab084b08a14dce1687cb55da74f6d53da194211e90cd17c22eda0fdce168f4e3633c5d25419938a1d56ff44712bdf5ac50a552941d076088baac0d4e124bc447508bbd4554e182249d5bb0a75937ee2fc6265e2849f0e14a8cd00483383c4bd6ce25112c29d789bbc96b806d818389e3e1dd7c42203c6b52f4a6b2878f02f516ed3ab71146dbc6bd455ad05022bd45bb58017921aa31e94946f35088c7a526a8c3e3d765de11def4a95e5a06705a997798a7dbc955452b4d4e178e96aaf5f2f1c4b65a7cd95d3c18a36df265036954ad7bc1ab594b83501b5678ee9c9e4f1ca303063598a53d318e9c622b8bdedfa118515e5e922e30638bdedfa1185210b1b25daccf65e9b7618f54ce630a99cc4a5eb55d83fd05482630c1f1e830c3d44bb623db23eaed0a7cbb70595b9d3d43e30118c84008b812b764df58ca1ed60200711976de0648c16385e94060f3a8da79f062d4811c1c2d591de587cde580b7e37cad027f34f90b56d0b6696903ad35177f5a3a7b5a09fa0751f23a8f818fbb67b812de115ab0f4ef08ad5875bb6b71f28f6bed1cfa83d3daa323c4493e115ab473ea07d51f4ad1cf987d0175b40754240750222758ab2b2056c004adf19a77978d3bcbc0c06f2f1d6a8fb01d5470a8b54f5aa7ab85ec084bd841ee5a6905ed3e780bfd43ff4ffb7612f30760e49b8516dac49e4784c28b9ac88f3847c9f421122f0730befcd2bc690045eafa430,
0x27bc5db8d66e53685fe8a60de459b2514d7a1167304bd166f4b7a054a5e1b37e2b1e684b5165034d4a6108d590faef5d2c2514a5aff1a1a1d8d2b5ca9d2a53e2cacf8eb29787fc19cfb1acdf4e83ec68b49aa9f3122b034c943dc06c95f14c20d9488583eeb5e5222a7422a123ecebdc3ef6a4153d57bdc340f145c7fb222322819e6eb00eb9f4dcbcb8a52071aa7e56b1d56a96e50adf78f8c0de4f1cadf70247af8c4d5984d53febfdc572ce51329553ce7e63f184f1142c0494b372093abf2cfa50fb82cee1c743d365064234b35c29673b036fc470fef9fb7e6b67bdb6125f589d5d33ef7ab00dd44139864af88b4c2a8f24506,
0xf9aa49b304bd6609bfc63e6b70cf138ac147ae2437197acbe78ce1c0cb9404a5b54fa7bf4b8ef4b06565f7ee8ab2c395e,
0x2d3d69edddafd7a29fd200496b4374084f9b70b85ce77576198a2f44cc5a9320663882463f1612849e679b124bcd70998929d3233cb5b8924c8260d8c499318733cd2d632d4a86639951ff6e65ec8c4fb7ba5807f67cd616179999c969902bf332c58cc137caeffb27cf1fe9672e99dc44ebd99ac7b0bfc6b6c2f8deb1ec2fe2dc75ccd76394b7927a0a,
0x5aec10337af624915beebe13372b7af648eadcdcbc52219b853651429a9b132e3318ac4997778a636c53153382b38fa2671c15a4ba59f633f58addf23ecc3467b1363830f19f9962b0f9928a92fb7757d4a5aec45af99e03eef5ef50fd1f15b9c7884cdd54f957de2d7a37d32bc5223d586c26c2c4d44b728a26efea8b864948eaddb19d5b8718ac116148a75e16e70eb5fa8cb748bc8f190f58a45b8920365065f813aa4d94dffdcef813fde8da4d15a9,
0x1c305147dfd3c6d899c160801c2c3c576447125131a4b01344524c90fad65e,
0x168b4c90e7da5a63bccd6ba93e13fc9f8957f31706e4de,
0xd6fae416de11,
0xd6c4fe53610c95a86fcd666b43eee3437c47fd95b45c325e7c2306f47b000df5968cb7df2b4eb3375a2a2cc873c444,
0x70d3763fa240c2332c7d106be2cf78f8db8cd4dc2915e3d34a39178f0a199ac06189413f5230f80666b02d094cb78f85e8d62ef1f6671b46d135bd07c7bc0c37d76ebde371ec82d09646132,
0x1231cc04cc584cb34c39899f8c13e62c231cb7e331f8961bb31e576ba45ec8eb6d7ea5ee6721d66396de11,
0x66f832acad99bd920bfcf8235e,
0x3ede7258c256309acab1f50b959b7d42e51102d442d65ac6283584bf6e4325f459f59b7d8af888af728966965cafbf063a2eb2ecef9c2ff67de222cb74964ab4ffd3c94c9c90096cd9aa1e9,
0x3ef53d365fec8b0a6512ad5b24a9bfee545d1016abc015bd9441a7648b29a762895ba65b3fdba6696acbfde65d2d99974bb7a7050fd6990e780997579121cb06a33b99ff622a3fd6ef565fa8987a9fef33a98cf5a6b5a691af8d9bc1b7d359d46cbe08568cf0f88d6f0fe73b0eb7fbfe67c8b2c9163b58fc8d7764ecbe4be532bede,
0x4ab510bd697dcac97a460018613997bc99750bc71c8b5b6dab,
0x1956ab299cad7c2c9bb4cf96b33b2bca164dd3b79bdd327cb57b0b59593e11,
0x2cad93ad266dbc01a4a89b6f16d31692d7afbf9b3fcce84602119d66396de11,
0x0,
0x0,
0x0,
0x0,
0xb8d9ae682e8eb87f4f8ebda7e1,
0x2d392d23ac01cc71abe8dc3b9541bd194,
0x64,
0x16,
0x68bc905,
0xfd06e416,
0xc3e497cde505e4afa0bd73ad7970e868573a9f52e450bd4f2f9349a408f243d5507921e372391b2f5bc8b52bb67696e1,
0x3245815dfb28d8df5a9cec643e0455,
0x3470b2565399e8575fd608e590e496b6c8f596e1,
0x8e24946512a692b45faedf6e4eb6edf6887807f41fa97ff899d781396196,
0x4179c517ab44b64c05cd6bb51eecaefd768,
0x0,
0x0,
0x0,
0x0,
0x726e5fc9c9aee5423,
0x4b28c8e4c111,
0xcaefffdb1bbdc6c3ad71dcba73ccad8ddcd2728516e1619,
0x1db5d1a477d36a3d5df057db69a066515cd36af83e2d8b3d8016d5cf06bd0b4297144171ab6b206a7837e6bd765927fdea4ac4de473925682ef51aa2,
0x4d3f69f9a1463d6c518d3e6ba9ca35356a4ba2f51e51ebbd4d4fc932,
0xcc16,
0x7d73571c265acc5e4bb3609e6a83dc680d3d365f8c1da7bb963e4369c2fe1020423bf84726f1aca836d863e13ea8eb,
0x267e3c1ef28e46d293011725d3ab64341efb92b30b9754d5c6e966f9d0f7ab59b1171e93c0883ea7a0bcd32745e95e41fa6838173ae8458e22c1b6,
0x5eb417ad76b417ad02b7a833c1590b9033ecbab05900685fa7136f52eba835db24b2411,
0x7bf587bd86868a3aee5ccf644561fd756f53b53beb56,
0x68b7d6b4e565d5963175ee6dfd24a42efdf41e4683bb64c111,
0x3ca0cf81fe7ce2bb528dec55bde17cf99f38ac06a2f5d4fe699866067d1c02eff136ea509225c6998887cd391a2986f382bc158043faf50b807ccb83baada70bb73d589f814c15ebd55d823843c3b99c387dd989b6df89f3e66988d1000be8160c11f34e77ed83a4c2bd5c4eb71363b5c3cc451db8c3f93ab52e42d2745c38f4dba5414eb2e5bcd26d1c7e3bea262e5aec6c55f8e3d9bff1df88c6fcd855ff5164a5b471b14de6de9f20e07a2ce2,
0xbee773945789950604793269c85bde0f13282f7b05789f636cbe15ce45a62d3c8bf691622669f1f0d35569f8669e44f8847d6ec6e18cef28f0e372bfc4d3b12d3932a04211f4e5a07f010f19c82d7055cbe53364607b4bc5484cdf0d82472c849d7171f6436697848127292851e0620d71fdfa52e1e8866c82612f286323360b22b81b19b3e26cc198f82658cd2ed9f0c774d6f749b36c6cd2913630f7b06c3a0ba4244dde87417184abb06db6594,
0x3da95e38c9066204f848cb2758989398a29f48bb3be2a28336fc272332e921455e1272cba12422af2ef6cfe5d23f1be114ec66a977c53213bda98178f7dfca985731e390825a5c9d084d02c48b2f30d59c412f26cfb05aebe04f57938d24611e86e57fc706e212e9cb1f93a98a9c198ac71bc3cc54aa4e209d2f88078719424659f3f53998edf3d523b14,
0xf1fcc53c614e53f05dfcf1a08298054f3a273fe69cc02a739cff9c1176f04610313266442efe651e3a77f3ce43778ed994c9fcdb38832d890df6a5e8bbfc20e715bfcdb3dac0ff97bfccc3c88930f27714617972d0aa,
0xed65de343f0c6b28122e112db8260d59d2b0b04d7102e504e3ce757597f0f8831369de6f597742df63f59ae3eb17a73b38270ef06acbe14226178c81030bc642d26d35c85c6f166b0bb49341513d5e2cd616685958d651283c3e7b3cc7616608906e66390e17c7cf035c2824282ed935a4bb382273542272c77a5de1f176cc344a0f6792ef0d170f2250565f5d381b22e6e4a217c4e9e4ae6ce41694784a25aa285d599e4025fb7c88904d3b69dcde1407cf18c951d3e9cc660ec811daac8ec51f24a8ebe0278c7d31d1d04ca7c521f7cbaa4241856d2990ca75c2538c0aa1a817342018ee4b9f14c85532463e105076218294fb5894a7b1f404431f194f95ced93045330b8dd5c18f9b99e21b25cf64b6286d0b6f8c661e694cc7acfb9145ed217a621f56dae018ae14c1f487f9d5f080603b694ed6e68eb2abc9778ca74c21aae9355ef21169e11eab4f21f13ee0ee485e5064b1d738018ebf37c24bcc4cc7115e1268accc68af09345055cbc3dafc2260a8bae3eb2a15427f95bbcdeb7d6e81b5a3730b139ce69cfcd909fe9377cd26ed76884f61daf088bcd374a4645d297c102b06f9e3c4cc085105dbc265b5f4539a903dfcbb6d10850414305684ca0cf76bed7e9e8fa9be8e8fddbd334af913b0eb9e288c1592fbb5cf4364bed7cf38be37504d309cd42a00812bb0562e68c7e09e821062832ec13fa3f5c8411cd1d6e3b59779b7cec1108a76b5cfc0c7c637c790aaec879f1035c51f9eb6e552ef9a1512239b2ea33b3058c8a641034f1082705a1879a833078865dd29d4378c8c7a86f3d810e620da177cdcc21dacad017433cc40b9bba41ae207eefc7210cd01d0ba80e82dd010ed09bcaae22562fefeeeb006ac7fc722b489b9c74f3a8347c79c1efcf36264,
0x1d6db753f3da1eb9c41a15eb92f23c8392abd9e07b0732def5c97c3992934106bcbd50472dacb64fe1c66c7ea546a619e5edb52d8f6c7c41f77a997535510caf107844363f79ea61f94a363db3a50ec0329550da906509d8c3c9c658d3c532453f093a52f3498df1b53b928d58206a4f1a087b25279da5025340f237c9e330696a77303e4f911a188dd2f2729a52ef53788283a5fee96fbf3009d45f04e62b9d5a4d8ce33723da30796a237dde34f9e5682a11cdc58655f428aaa154d0a132e3697c4caa636939eda7aeabe72935cd47468637259ec9ed255cd70c3397c8ae1877ed4670f3ecc9416683e9e6b3ec3d89db76beaec97475f54ba503a2641a1740497dece2eb5ad6f50eb8e70fd77900ec3ebe1c00dd5806d69f70ef1f0001a37676bf649431bc773c9918213ab2e0994e3c38c282b8ed7128156bb8682b8885879ed682f4449c75e504d11d77aef945c07f8127c17c546941ff880f02f0407bd50bf951a16313e83f81685517ac07beae6279740734f160b226541653d449ebb0df8075cf246349a2ab1ea5ddce79261bed8f2076b7ad760e3647a935e75243799c70b96c3ac0765c72e0127d4f6b1eee71cb2ddaf953ed63ca9c179ee79d5d0595a8e9d4f3c8d3f73fc4652a41407959deca893b5f0579aed4b6bcc15172466914c8550592bbca50b80301296c152a6eb6bce5575b3be5f0e457e372d67d7cec0a80a9d9fdbd4407d1a7e0fb0590a8f3f8a2f3fc2affbf2d8f28efb3f1f4f3f8e83ede4a5b6568ea50a83ee55057ca37b95a164690748767ec9e1dc2f6fcaca72b8299447b5a79d8288aca0650fb5229dd229c6aa3ddbe88194e5714ef6de56629da3a81a634fb448973dcae68ecdac68d689f6e787408c11f6e405c4b92f6767670c4bd8fef6eb2e24e39924a24fbdf2e1b49c168f0fb7f967eb35cd1a03a0be3c5bf972ea3a3ac89b5957db520b536d7b1e43af7699b439fcfdda664da5cfe7a18dd1dcf539c883efed1410fbd38a0a8938fbc358d2cf4efa283b78843b7825710c5bf6ff2cfcb3fa0847d0c8938fbae3e1ab8fc4eb83a7dbe21e100e3a7de18e62f6befe7ed237cc4fcf698c4f4100d044659fe67f8acf2c572bf9842ce1dc2a2a20e572de531ca54eacb1ed60699998d6bdba022a4b0b352f6c73ccb3454c73f94b346429e59f60a08a4faa92ec1057c976f94c70e5057180fcec8a1cec91ecc6ef62bc23815e4e414757c3f8e814f576b3bea55222d8ff67756f5fd7681a9337c771d8c7c74013777a2bfa2be89d0ababd4ba635b648afa5400ddb67aa67ff8ceb63d51d32be4ed8f677eb26049615d4e36093b3edf148aef44d49da52dbc9f2607bd3ef0f7be3b31e4ef2bf64977caee8185629c87e95dcfdf7afdc08867de1274fdf7b8525bd63aa1c35ddb82741c8a8a3c651da7ef31ec6c677b7807809a9796eff0f82acaa331d0d76ef545115643f8d9e58ee5652bbc0c6641b595f1853f3bd097c12949ea31b6efef72a0bbdd1e0aa2adcf4a978ed1fee3710a84bc3002a5a381050efbd0ac630210368f14c6c3b2ad10209a5fd47a4e4364145b26b2cbbc27c38a2fb1ef56bb2ea7d9122d84be1762dd6b98ffa39dad65c39e5220b05f177830cef9169d1517781181049325a8b085da2f5c17fe62fd939fec6a8bc0a8bd573ff45e47b9a8bf610c898517c0a47d3fcb94aa3fe8cbfa83cc68f410e5b051364,
0x20e9be35e5c5bd6ac0d66f5ea379832379837861c0bd60ae3a6e61f5608110d56c2111ed12089844baf8848645775354cbd4234a9dd4f52ebec611e121f632a770f5175567636e73ab94755f60b8db6a60dcdfc4768139052e37d04121ab6e4018a6d3b02681ca5b083212f37f113ef06532b2ef494c944f8d5e23e2fa4d4ec6936e382e326c47ae770856328d9647b22b538d22a326aa49bfd86975eb6cf588507bddf834094c8a2bc2e83313fb5b3bf7d111989e8c9ca310758e4f10bd7532cfdc475a8bd47af8f9fee7c78a434454c47e67ea50507ad9cf2f2f5b7126c8430c9c39148de385eb0ae38545c02482aeda7b29e5ea5431f0a175ca4d7ced904615c7a23d6d9d9eb92fa93914e9579f60653479793f2c1708e457b2fb182ae56e01010af279422f58387ea7deb51ce11f7c659dfd43b014df49edbe1a4f8394b6e0f8055f0ec04c13d845daf94dfa384e28efc5e2cfddbb1b057fc5f0ee93a4dd855fd37f854e32a704c49ba97690103b535c92e2e1fe0fb50bb0bfbf07535954b87e0df1e0d67e3476c3e5feb20deafa779bc756de0990491e4b6fc0800d6d88cef0924398df7a2edd79ffd797913b98b67dffff389de7df8500225d3001e8d4df14,
0x3faf3b1757b54b4a7338f3e86e5399df9eb98268122bb9f9c2efab9c50bd07f83b86829084deafdcdf2b6f8b6e27299b60b83e0482b2901f13ecdbce524292d8b6f329f029f13ef14e3e1f4e789f5f3878b784b867d9121e27ac950785b92d3e0939bc71e27757c2e5fcf0dcf5c515fc23c4e11cbdecfaa1e033efe448dfc4f5af3ee17a129f7e02d1fc2a151253932a2bf450e393fdda3fabb945051c70522ef8b443ead0a8a737c39daf85395ac0374b77be3d61f14b77f56db68794ba6968482cfa432bc6f444b5276683052e1ed4e5ddcf67759491be344adb43be150a663ffd3f23699d60eb74d7de2b15e0bbaf537f136e1ec3dc11db06c1489c3d75dcf89c76288d398dd4f9478e616df25a09c63c5d6d137394e105d38f7265ac82738ccb907b63b134be30cfa4b68dc96f5192b7a69bc3e87108f1741778857bfb554689f21fc7a8d8944a4345ea82f836e34d0e59fbf56df6476fc2ce2ca,
0x322739c7f296d374ab51d1e8a375e7a3eb854668e3764e1413cf0b8b8afe0ab213941f790ac2bcdb153cc5615dbde1f4b77b728337c6564fc20f2ea0de45de68b9f815e453f1d9c1346bc4d0453a924ee71d5a4bef4bb14b6da0e64019cddb651e125e5d8a7c2841f2bcbc45109bbfdad459a3ddea13aa2952daea53c9f153e3d63eb1e5cedd452b2158ab8fef838992bd8f86b8d3961759de0e9f53df846bf49ef7afde4ce9712f0f1d5ddcb1535f6615e86d96981d5d3affa5ebaddf6ef3978c999afe2173d6b23cecb1d63949756ded8dd8a974eb8b9de62f36b4b99acec15eb6ee2952ea46ff270df208562acecdb9c4c81e52da4bf1aa3d786ca7c25d3778a5d7e3e567dce9f1cbde0696445ff4717369b2150b95c63698f677d279df99c3445f49d9c510af0f5708f2510d394ee2bc7a03752e18f4eca4dd7c7c6e863ddf78e1fabfa551d56d9cf45e56aa5ceca172ee673a7e6ded7887e524aeda51ec12925d3814c3e3d0bbda18a76b82cd780ff7329972a21be539560f87429c9fcaabbb5f82ac91ea1275a6dbeef0c4ca88cc974db4bb287acb7cf9d1f18fa72e6e8e99cb9fe2e3a1b7e57b18fa77c774bc5cb2ce7c7ac994b2a334ff1a7714a6c1f9cb998f8eca59f44e30f19a74ef4f8ccb234ee439ba1bd45a5fa9449cdd0def51f7d025710c8c8964d2726deae1be0aef3b64,
0x9982e0499405a92d4175705b036265edb7af035c16e6331310a802db5b60bae287ebd5b9e4ae760b4b284e1c3ca3f359b62c949b71cdeb5ced626dcb2faf9efce402a8280581702ddac879b9f80b489f7909fc5923be5bc94ddbc7cdc84e941d65416837af3fabdf82dc7830c402298ad06c5d974182ca23a121ada191909dd905a2509f682d86377ce9d05b734495499f6e6dcce8a1074082c06bde09e45e8ebb65433ca5cfc8744c1,
0x5b6c7d8fe3338d5d8390b919b9db9fb0d3440c63cccdfa01074c1c090799e4826ae28e0b8ddd1b4d197ee4f34690228315640799e0f3492170b8263582eb0748d926d9a25149cd8377f1e5c1ff093687994ca86bc5c7649785d8c05577f2b2bd49d945778c15cca5194a0a2a5214bc5c86ca861e2a705178ab28a014f785e3f57952a3530cd946548142432a7f379b5a4f79b56c4d955de0e334c6c802bb8448417af00c97991c633b4f3ec9e67898424ce554c800400267abd4d0eb6b203008c3cec5b014a583476fca80251b85de4954a31e5e50a82bbb3cbe5db80501462953203ccf3cbe405fcee2a678592cee573cbef2f81599747987b5cb9710d142eefbca68e095d38a948c13012a6e5f7a1a4080b10b895d38f13b75ba652a7758402909748a7617a2965572e7c1a6b212b204e02a1534fa28976a4080b07d2b360fdc6866cb928da5e51b590a4f36cb8ea7d7753f35fdcc80eebaf21b49f4441fb64bda4faeb914d11050fd9038a246fdd8e539e2822b8fd11911935f283da53f47afd91f9067aa8da919074a32baede013da5ace96f3f27eddbc180117e9472eebaf4fdbe8825d4dd75e87443c52e8fd1dfc88d2a4bdf326ae9fba80ed42ba74e9245305787ab9da487a4b42f5b4f3d2c94c35cba3a0f2f4f2e57b4aa1d0ddf6b2b3cdcb64ff4cadf4f3f27b65cb9649d08742e73cc7b75815b2a0797376937da4aaea7550664f4767c39fc96770b564b54187cb9553ccf5ea3b14de377bede0c4a54e5137557a7c69a908198ae559170ab2655b556a753d1d373a8a97de994502aa58d635248c21234938b2dc7060a5069125bb176a648a97648ad7144978519a9f5b55c0f526a0142b6d3cf0833d044dac657527993797e6f15279ce5e2a6e4fbcf371e911c4f3aefcd940b7de8117339023487784a34de4e0890e72ba4204a24282ae9a7d270cb25dd72365017240f5ee1f7087276ebf43474dd695c2224129d0fac944f3004707eba700423c1d79acfa84a2101c10861e6e8f5567c7802160f3d1d1c2b3e40f0eb4559feb403cd8cf1eaa233d4da537d206c709b014732ba87ce1454d72f0ea752b5fcba9f2b8ae3ee1c0a4e8d9af752027da6b831144d7de9a2f511bd9b14fdccd770e9a12f99dc67cf4d3720bbbec97edf33a5d14121b1bf20457e4543782815925dfc8a8a8a295c7e9faacfc8e33cbb2ae6e86fa67e031e290d5d4ec067eeebc03f58dd18a0e31bb1b9faa98e64467e889b80f8c5e56e50ff2f0c64050ffc4ecf7cfb45b8fe3169ff3df0aa87b73d066adf34581e56742bf4dcedca6df3f16aa1f1550f7a5371cfa6745a6533f415cc873f6ce3926be608e7ed9e4dfc1c3f7746b7c853202bbb1ced8157439f197be6c734f7bf73e24054b962adc22e5ef7e1d1760c6764c6,
0x24d8df0fbda5e7b257b39390cbf6aee4941d87251408fd25f63c077e21b5391731b83ff10da36ef78d734b92314210da9d2a846da34bc44f63e1133f74b220ce255f8d7957e1893213a54ea486314b69e812129a91e7652a0a8eb7fbd7e9ea20c756c3ca5fa7dfbf4f1e50a57a9476b650a00ad54e92528f10fd3e794aa4a2f5893cf592ce0292615c9b960d0a38c57f15b678e6c580ca264a1e38218c5d92b8a64dcae62705d9da9b1ed0af83f27c2f4795c42324c6215f753a02538380610c726f5f5c9b17d77777777bff1b05783e55b8856a05900a238c95c3f9b0b9958dc2b812ff24a2f49944a6525289b4944087af7ac4944513e5cdd7606dd83d694b8a58ce3844498f59eb21b0fe453bdd449a48f5d7a7c224dc35ea50dbf0e3c24fc9e1a7b576e017e763e06ded5836eae56fb43b8087913c6e0dbbe31b10ebc2090793ababd6297665335e84485dc283b130e920626497711074381271a2320afb9a51ac387aa3280208e32b3bcbd13a95ff8523053f371,
0x1705076643bb3e3425c29253ae9ab64df05d7ed08ea08dc5855c43c585932b5896f0df20a5af51cbe45b26fe3e31583c2dff99dc4dce96e442e1c8846ee845182150c2a0d2d52d10383e7f3b876e72b7003d4b6832e7cc901c7b930bf9f08a140f403a0d2d2e2805427ce101f7587536a6f09f315ed9b4f51c8019745bf8d98515916cda797d2a322425c4dc4e551149713373b0428b7c561d3fc7a49bcaa296c8b67e28d376d711a00190976f40a8a0f212e2e60f6c4192bc9192c8e77e72b7ca28559f9cadf7e4982674806cadf2f3129b6950aab8741b657727484619b611b014aa4a759cb9028965dcb23c6149401055e165f0bc08e12720b9773987c99e0b9c92d037841720d561396b21bc92a5d29c3630544beec33b81340302a0a552d8b4a7042c24161612d90e512f2b0e54b4470c286702b944d60f038433fa50983ff304c12d36c8510ac6870532656090883c0d0382c200f65c5b5c819750d1c56db2cba19cdb99d2d490472c9a187aad6b7b2d7846cb46822c9d683ac959937ae461e1199f90e063acac3089efcd63bb5850b1dd212c5979371e2c1e286da586869177484c3dcb67f134db69e6d0c72edd8144613b0f49b8f217842dad9759f9b6b6b0753d5d95d975929c3234f695c4a75ced23f36c4ac78470b63975df9866b784e429f0357e984db23a3a9ef1cce51c421643e73af95aeb8ffc30116eebb86133733d886fcc3091544f2be304ac4585c305c79485c5c22c152dbb5b86bb7ddbf89c0389652b7dadacbc309b9554057436e78b76001956ecabd09b9531c3f9c2122cdeeab0f6951e1a27b87de1370710f3eaafd2de1ac94951c545c3f139c7e9c38552d210f44d7062487b284995e56ebb13f129f20672e38b8e06405815202c0e4c2be149c648e31ec5acaf0f4b83dc1d1c1c829fc997092ab495c9bc1e0641323b44e17f93d64492ff37e49ec4f32c5aef0c5ce7ab5baeac82a5b16ff77b7ad6274069219e0a39fd2daebe537e35e7810c46cd20ee142c075c5d44f48f72e5bc078c4e833ffbfea1bc402b6647a42e0af0322991e5c4cc3912dd21f7e01ca08612ec1104d82eb83f2e9b5b14a66ed3c05cd7063d7b0a3095831845429f96b03482cb8ca02f96548fb58380f6e9882a74c53b370566e081aad5e5a28ebdf6b8ab68495dfac39225fdc89a00870bcc95e08695b91e4e9c36adc8bcefdfb785c37c895a8bf6ea448e0ffb5c151d1568ae979fdb94e0eaa5f0ba2fb5c019495c2caac4c00bf5c25151486f8aeb6364628bce1b6c95957642c4ec1f69b842a084eff2ed0d2a4abe4af6dcfcc372b13f02563c8d31234e1ae3c83a53037cced0f3c429891e62dec503770653ef2f2e2135a9f716500f7af9006fbd54fbbb6a7dc3a625fefa05312db260f8ae46,
0x1b9b57a943096741275ebf54b95cd527201202c84892698725616a7fc9f4054f5d0c10289c7f99a434185aa77bfe36371389b2a04b6bd2499ae9514a8286ca575087ab904d3e766ba65d2828a5dc545857c4bf42920c4d2be8d59e02208b34af810f714f41124d32acd6b9ae4aae429c8660aaf498b429cc2bf7380c5d7083282783d29491e3e62fef5ccabc84f1ff4e02a32af2e74133d4be093555e9d65dfe757a12b8b83b03bb755276e05223e7dbd90c382a814aae23daeff83b1c6d87a5df9c22ec2db79ee99eeee7c0e91b7b9f19e06fff3e3c3283e056f5ead75150addf1e830ce4ffe69a840fee7f9e214e4756c6e8ed078ef7b80f48533ef0affa851e9e15fd03ce5fb115e2ae80ddb2648ac07838b279bff9e3149eb42b67a297135413e5c16fcc993627091fa71548c78eb879db1332946d9592cee0bf77412909eeeb9ae38ea68c1025b3d433ae098c5f441e71e7110d59c0d95cf84ac8c33b67fc79186695800da7d9646e0bbf86602efe72f0cb2f8c4d9d59576556d9cbd0dec042a81b63ef220ea361fa97dda2a831ea9b32b0fe0a8f7b66ee78f526aa51b2213d5922a566bf16508aa22e51d495faf49166cd92be13d9ae95556d7cfb1857502d5557a5489245e224eb466fbaa22af4651b30433b31d0431142db08c2313ffd362a5b66bd7ec400c30150ff7bbc466b70197ea51d21156fd9cc36d30c0134f131ef66c054423bbc22aa165680172100215c4b8c169ae85cb9ff6a0bc4a1465dda0fb5ddea781066bbf76abb6a7341d63d8fb63df1382fd404ad1a4ad045be165434a5d3127ecc84c1e15c054ca6525dbe36eda0b99396f11232fb7f9a17d278eb9dada0367619060c26cfbbec714ceba04999c08d29af54b86b7784f96839af0a47adde13652b0b7a40a0f69dbf422153b9c1ee17da49c4d4b8f7c177b435e1938305ca4492ef08013f25b8e11391528670039466021b242fb5431bf397ce5130cc0825de845c4220e92b01d200c977884236c242ae917888f4d5f51e17843f3810b2a09c95dd3aa20cfadb1780e814b02086f6294e4b84215e0152c325341b421c879f23f29d4b8686601ee17cfcaa8e04ac8fdf3c03d7a560cae09cc5b5c336f5fd968225f8525f779df1f6ed9226c7ff7459fd2bc423f6af3d625415daafa53b64be167d5d8b7f1f7280a69569c0809b3c4865f7a4cb59ae11ffdc8f367b9aef4c32f4840b1110d6cb1861044ed51274972e66941e9d2d0f4e6507e3fa68354e59748c87add4b893f4ecb4113284b214616a5fc4905b5b22ba710a098b0e8df01b3f9483d92422b7d2fffcb560f4f7495bf160e0651ea3bf527d1bfe56763de04580f3c14dc7bdc3cfac54dc56480b1eb0420c520c32b084b50249b1b3b53895bba49d81c929e12b778f820793b99020724a635e53dea07f7b6cb8fa65460086235ba7c36bf736308178ad39e669d064586b8272e5211eb4242ca70e8343448bdd71ac268825748df80812432ca0627428c65e742bbee8db792a574d2faef5bafadf0931f411f70bebfc7ff27ceeec1f5d4bfa3bc13a95ea98a9fb07129108b70fcf33aa35000afa378ab25aa9da3263c83c660c0f22fe60b45d841624fdedef2ad57d4bf88aa317fa2fb0655e3b2f8602cc8882581e3e72cb3838654b25262e0afc439659b2c16dbc55e49f3a9b7ca467ad54f62609ddf84fb4dcb94486a8098011254b99b0aa2ebe62e4ff4aa45f61fec657a0ce9c36d4b809089a795427184150f743d6b79807de65c32b01c7adc3ef8ac8e0221383c7c5f6f4ac99b047327c498970e01f79721421cb70996b7bd5e38d9bfef1f0bc5c3c62472f82442a1bf32e091e381dde032c9092f355f49c3fc4996ce57992a3c645fae788050e86c04d22fb61cb40fbd69eef5567a17bc44a0a42fb8165ebeeff56782e32078fbf93701052f58691fef0c05e12e369eae14e5532e970fb733b2319e3ea57530a3d4a6cb9925524e0daf0b50f5c665f213fd267bfe9d941977bbd704e101e6707a5490944da9da750bdddf32af96956f3386266f18b4ad4933781307c90855f33c874a1bff5f0a5ffeaffdf5e3a75f2a5da52ba974d999d7e11688fde657c8ba23e8579e4d9bc662979082a5fd283c8ba421017d42e435d8920fc2fd5dc8c534093c14eff52e5551f6851fb35ff409218cd3ca3ca42313593851a6da0cfe3bf47bd2c033025c9a6c3bb46d772bfe7522d1ca32c8334a11ae49381a5587da4f7852ae3fd87a97b2457baccf0b9927fa55967b0d7e608a041682ef5f254a8e4c4a41c6f8f05b61c26108f6241ac4f4070c9842e1ca42e55b789575ebc9fddac68ba0ae52abb042d3a7efbc6fcc7cf797fe37dcde3b8483973fdf6130238b5e9841ce9e95c362fd52e7fe105a7ddff1df0b79fae2c8d833ed4251f266ca94f8fd4b105c49c82866b640321862c6a074f1c7f3c5f219d870158afdb5772a1f7d675b6072f82d0a4662600681cb0b165cbbf9978b43b60b21d11ecf00f76e0e38b7d84298de495c8f6cf03120433406c8890d5c3e32203d194e5102149bd816a267e4416f604415681f7e36179055c2041ceffdb2a8290e96084b9856a3a8fc601e120c1a246809606f7a0b0dce03e5748d62bfc15b06c052c3641fdc2befdeb710903a6c6e60b61fc3511b04399a9fc3ffe858b0fedcf61c042a9387880523d7067635b5f7964,
0xd0b161f982fcdfa6840aba4f31c4e72b1f676422a2c88b1a0693998df18be84c655bb36c1a064c715ff269c26f8d0392b0981fab141668762b8c6cddf5530845fc22c36f0ae864c5e3e0d2022fa27318258a8b8444e6274aed084b82c18eb3e233144cd313b2c77e47697d9cf0d94c6c5b10b1946d092c426e3115fe84b71a0898ca873f1cfc278715dba1360db0963587ee6cb5f258bbb0902964e2550e11160eeea8d108aa7360861464128de6700a6dc354b1a109deb2903e207cb1b288ef594d3759eb58c64f9b8454af3eed491b0bc38099468584d7d9105b2ba52b1bb19c1a090572884a0242a76e2b51e5c7ad6b40f3e46855c3bad8886f28c6495f914ae1c57d777d2284f53a5cb62912476bf3c2b9c3437313082207e94d0aa81510c09a552e775e24f43426a97269245541733d0c50b95352f0a9bd6babab04899254bea366847a9a09649e2e899086818f071d70f5f71294e2cd2242782410fd84960f3332bd46fa1250fd849fa4ae40b2cbdde41e885235e62cf0b9d2dcf1af7a9e4262d34f08b2b82a40a1e3764e10f5453df087bc2422adc15346c9434cbbc45a81f15085103d82abdd5eba2dfca6762b02d9f204babc0f905555e13fdbb760c155ffe848b7c2427fd93595e54ed59858ce126558b1fefa1154486a2af69be71d5201c8bfefabbca57615b1311eca71f1d0459e9ef8cabd0b158257c319e26f8c5a3ca57cfc462c30ac636137ba3b5ec50a159c41584c550ac61457e3a22aa3e5ca82937cb7ee858ae84a55ce0be304a3669fbdfbae7fee8a2c27e366ae73dc559913886b3a5ce84ea5eab95496743d685f42607d31212826993724222dbc2504d08145b741d109219e9276e2ca421a7949234761a7af7964762aca1a7c24a9d309d0ccbc0c52a8a640606b61628b19284d09edc86e202d8262e,
0x1610a3d922ea0fc52c28c3cfcea39158b3d4dbedfb5cfcc0de39eb1121eb88b7267e71cfb2f7cffbc58137a9610552dd77ecbd645ba1b98bc33a0c0c918b875f33170e7e6d9855abf630829dffff2b8f3e94f32d36294bd372364,
0x76b4698ff12282733240de6e66bb0a175f35ef33cc948eb38fdaf29f382dc564bfce1785b04f9bcb78a73265fe264139839c8ffcd81c8266209b06e82463ecf52ec9c7fcbdbccbb793bd0bc2afbbb214922b7c8dfb015fc4d90b8b85d1cf245628adfa178bbe27f50bc1393f2b9c298108086bc35cba8df8d4ebab0a374c9adfed75eed3e36d3826c7e1492924c856db86fa175dd80ab163cd04857bb928a9d6c3871961ff62b198661c97dafc7c54ac4f4c7ed63adb35298f8f8fd3fdafcd227ae17e60bf6f20c725df187120aa30c0961e1f5f9efbd6c456296d3a7ce8eb1158a5b4e9f3b84b9048577e6dbf6cad827a73a8ea7ffe2e0a0a0126de74ffbda7b95aaefe6826c3d058461e703d317afc5cdfc62b4db62df3d9cbe64cbe14181996c56e74f7b6a8bd4fb8505eb9eeb83d38feba89f70b07bd413fc2ccfae10e20d24b5254efc40b6c32cc5f9df6c41c134cf50ec8f6cfdcca20e4777b2513a3b8c050ee1fd72188fef98d9be41cb1be31b443c205a220eb192c842edf9bec6b6923ee1a5623958cfd80dea3c274e9078602b8917b6098f495ef94ac566b2f7dcab248495cfb3aeb9cd98cb942ee57ca752e5792628cba73c543875acbc8e1e5cc9bab17e26406b2efd176eb92c0504997c2be2c9624c728a652eae490027cdb0c91975b5a38a6629ceeac65d6b3114ff08d8751f95ed04dfa738556d8e74e736f6fed9c73edbc381f2b8a4e3313e7d48b9f657ed3037aa8e7cc2f92ffb6824624d9075a678c1ae,
0x294fbbabe90e3c960cfb8eb62baa64654aadd236266fd61fc844e465ec871c5d76b64cdfb3d905d887edeba9bdb2f310e466bd8e1d5333d7eacbf4afed7d6f0f2ebbb19fa39a2a2c75b170be869271d89961621d7c2f9b2f94dc291a5db5a71d7dc535ee963d14a2cea3ad45b87ac4eb627629383a99589262fe619b0720a8c85fd0a14c6f00ac97d32fc671713040a596c5bd638a29cf5e016f549f41786b8b5e13f987d32fcdf5cf5e133782b1a7ef5ca322fc6603aeae1e704fc6470fb850784348a30f05574653bb2ba1965e880d9244d8cc5c2b871b1bd627a9b227efdd4b16f84fb54f5f7b4cb5af58ccbac6e8f65822828e3611636747aa4e5c9e580c8948a37bf9a532e038cc970d829a390a47bb9992ec64a58ae7a91007c324e265c7b01c970ff366c7d99d618500c73f5ad846fa73d07c088b8bb4643f65a5ad536f57628c4d697677e54dc9b8f6b8038ca8d06c51e975720c6665a77e7210942ed28cccb7c3f7f37b657773cc85bebb277385be65f74cb28c6f9b9764eb7adaeee62797473b5a01c89fbf062920a706d8c7ee4df9e1176c057080db188da2a4addea94cfe3265f8b2d89440372c5539db94db1a78b58f54d9c639f7189b94dc7a32f1c9111e0b55ad6bea3a6c67b146b5fad7ff9d8d91ee67892334ed06d87102e366573d61a39eb0d6d0d451c9843255d0cc524ed4ec910862e5246521e868cee1fb4ad8d01b03b25f3d4d17a9a5295fcb8cc67a928a6e878cf5222fb67b0cbfe1bd151d5eea4a5b55b875b1428788edf32062c38c5877cbd17990e343d68e9eb469f23b918ad862cf5fcb46871ebaf6b5fe8b657e47896c538455f35490f88cd846ae,
0x8689614649eb0cd97c9c7ae13e7ea8a8a6707e57d7a9f52bdcdf6e360870e0bec2ba2137c904b88cbfe109fb65f6e289f7691df775ea5c547846c520e6e2120b2f75f27c448532d87c2243d915b9daf240282e5ae620ae678538bbb5d52d9c2151f79e572a54ac055cbe58ac6470240ee456c5c683a0f063240b82363c7c9e33c725d8c58c5dc2bbb30648008e1c3f9288f18f4670352ae92c1c62ec16cc12e267f7af3802f264069f4ac87fdfdebcbd44051a7dc5c3ec133a3ba9933a938a57ed7edc68b87020e1e93d8f285ef1e34fe4ee316ed8a5f9aede8c94,
0x4e5525c69d4897d4f5108f172ba696b65dcc364fe544d2c96d7e5d30c872ac9974798376e4c5ba2e3bb8c33993ae4dc655fd5d873b5ab9437f93bb2464e93f07c3bd61c95d5d194,
0x1d541a1671f84b8a52b5142889c742e49cb25d213be769d516e0bf9937e8d2a2dc26c1e4b6,
0x1bce69d69c06cde7ec3499a14074c4bfdf95e3da5456efeb883cb7c9bd10f145eb62eab71e297ee8abc6ee26d05f7180bf00120dde8a859e76fccf5c64aff5ca76d99e77f53936064ea63f33c379bb51566d19709f3622bea112eea116c1a28e48e84623eb32a7dc36a0a65c06b490b25a2062b60f860669c27ee2329c37843b6b79847c05d87ca8ebb925bc4276881bcd23d33c1d833259e51,
0x1e1e4a2125674f997e3fa8e9f21f8f11226445248d514407084cc8cf127a8840d372a1ed470655d3544a511abef651beccfb2760f660f577329d2510c1e25575380da219e1e4e1e78d3b04868117684ba6bb04690ba0704c378c8684f0f50b4a7c787b5df6c2176c25c776ccb7d0b30f8427aefc94a2bbe2582e40c9d7548b3a9cc8b3a4a1a4ac9b5254d650b1e61e4a8f2c7d5be228351f95a1ded8a7db4769f65b9f48b004b45dec6de7625a224e9b25928654d197c14d92d162669f4d92c8bd3645c9492d9c225e96646592f4bb2a9bbc7c85d37a5f0a14fb4d92e9513144b45a4c5c0496ae26bd212554e9635a69f361f06632f4b313133d8c8658f260cb483c32ccb0124320c99d4fa52e19699e963da546f01e03323d51cd21d39a29294da,
0x60ac7a8ddf2dfc1f189721413593dd2e623d56e3df1f8cf6625107c958d5bfc68b49b5fd229f182ac530124396f32be32929651709d654b0127ee09514d7c366f96661ed109b28d9beb1ca8b3f2aa2239ee62b142b554793f1d204994c7e302a3d2d3012d518986b1512142fc5337883cb28a4793f120f51428c483ce84886723cc9fb3918b8f3273992e3b64db64,
0xc894321d254b4322ef0ced174e3cba8b6833b55d4425677c9671f1124f641a,
0x105aa803bd9f21f51539121c34f82ef989f6727b22eaf67bc84e7117b39f27524d06a929c41cd18bb3a08c4690a2599712da46962504ab11370924f8c6bffc7db34ba65e87cb136890eea0eb4d9bd48ea06026fb5b90eb2192d13217dafa9030a03440859171071363564ec3aec97882c7b5d9106ecbd41d392d13216e91d642d1030727ad95a206062eec5dec6d42ecd3a5191917a034448c61206f950d78945d18d9a89b168985f1a6d592267462f314cda9898bc24d0854def9e457d63184f45c86454569f1998b5a7946a2f16e7ab9d8a5c33fb0a164342e791dd1dddab9d91351ec8c3128d0764,
0x466996c3c20ca999235fba38790b5ba3652ec98243a17214a19542f2bbf77d2beda8a1519646eeaef44e3cbb1d7f2e3845d4c8728a0a91a942d94f649ec9250e32d664a3d939332d650b5dc29d14253e32fb3d94b3058adac87514590ce4f5dfc9c9c9628e878b3691821c9dad259ae0c8a828ba852c866d64b476b491214a2a642c8f6bbeaefabbf59c4c8ad9532567133ec4f51d88a4b22f3c8c1271374a0ef6a51812aa49630038ce753d4ef044fb8178ed78a2327dfd310a2ce80b2c97d6c418760174a48327a8b136a1cad32def8a2daef145802384c0faa147d932ca7d4c0e4c916474daceafab3c1a92381a62a0174980693d03da91cedb76b92d0ea5474b4cd3e036b6d7a934fc628bc5b6d685d103dd2ab0c0f49e26c0a41e008e432749ee9e9a2d75b115d5f327f47ffef95d1749e61c8d760e740d422e4cacb7f9867cfae04bba98044d885ede4ed14763a7651e56e83ee53fb5c27ef11fdd2465d9f72bc205b72b11e0f88d47ed5b0120ed727537af528929d7a08a8ea59bac7ef06973fb9507442fa6b225d1b4917eea8e942cb53d31a82a6671ccd868b27fdb09281485048ae405d130ffdbb7e4a328f00175352db83e1965a1ecb52ca3376e4c0894336883594c64910f64,
0xbb59d2d888dabc7cbbdad49141707e351656975255b73d1c223dc3b5364ec4c397240b63650aef36887530ebe5b7c368899d0821518690db70b4bfbe9136104241e49f69a4251ab432ce82dfb8964494fded089b34a07abb5f800daeb6ed24497a96dda0944709f5d7ab53726afb64,
0x24721972196b3c6cd39978d5efea3251ebe2c39661400b8977db2f8d21b21f54720faa358b4fec5ecb22590a0de21bf1ba6f892e9451acde145142a09cb7c8e1a1e9b68b6aadb6eab964bd77ef11de7895f544bb2b6890d2d7a21763a3a8b06db99cbb25db71b92d43955a69a5c6fff8edb1ab67a92719a12b86cf587515116ff6cad61d1546941a7152a69ee58d75547b07524c3e1b3eb2e7acccb2e1,
0x3a596455d44f935f994cae9dabd473a689d369a7e9cacc5e4db21e379368fa425c828521977a4ada829cb6f5059fde45724e412d94967d13672d6dd5badb39689b8768ffa5f21bc95bd215cd9bce7c90df0d68af451af132570eb6dbd98e1fb7ef13b7fb27beab24a555b89bb0ef886ff7bd4f1ad7b7ae1fd87d6f486b5faffedac4b44e2ed3f92f0cfbca78377aabbd592b5f22a9d843a91c6c197248f44e9d0ba0f2ed8b7c8f7a0ee4030d84f2594b6295ed47a69b9063d5083e53af1d3e43e2f5175fc4cc03fc73a73f65e6642e81a251a3a,
0x65d51a8ecf6d9d5d91c83d5034a1d6cfeb6,
0x1919ac1ee5137de944cb66cb24f5006a2caccaead96d99ce,
0x343a0fc73b439943bf1322cce7e76,
0x819753d8cb7e297d1bcf7af3e8,
0x1024172f9d576fd9e0a899b769fb5c078eb44fe227e5f66e401380ff96ed03d982b3722b63a411a18f9af1e08131ca956335a3abb5d00cef5e622573a853e958104fb3f8a5e175cd7053f46ff2edf3383f8152a0d1bbb762dcb10c56dd2a1af79f03cd91ddbf45ec3d2a1ac55fbf7eda27826f69d70e06f3d5,
0x70b8a7ce835a946b0757b31ce969b6b6b4d64680ec966b33efe7bc07cec86beade18ff47245e2dd142852814d011d1cad7eef6ffeb6bb6bea46b3f7f8ea3e3ad17bea6c02b4c6695fb9170d48e8d636f003cbb4e8239a9698c0c0c1b75203e4381e58d7b4f2ea0f647245f0ec02438e60916d83af02dbdb0e5fa04358c7e45ddbe8b99043589b5cf5245e04a86b174a0005e603d2be5636cec872f9693e0a6c09d6d2568a93c81ac7239d582,
0x1038d010301fb6f16fcf1c0f0d4aa5ea14fa73f76ee30539cc0cf477530cdd8138768241895e3f826b9e55e701c80dbe7112959de953ac9d5,
0x3b63a3a95fb2ff3d3ac508ce5956f07a878773dbf3c7467257299b7ff5f576673f4cad9c405c87caecb077aa83d592a883b9eeb0c5fd3c4d4bbef8e468eb210,
0x221d56bc9ca1b65cea9da224a52f0cfe3106159734aa7b78fec1ee5a0f914ee3a939c76a952b3861f1068683e85fa765203eb1c2b391503e8f8c90a5c44df1f10407d0cd54f3798331a,
0x1d1faf90b52a19bb3735ced3525509d058140b363ace44e4a82d13d5ba3a2a8e489e0d41,
0x64b0e462f1d0088273e51a4bbfbd4109520e2d40177b9ef4ab7a6083a28818e5c5c5cef543b1d28745c410291657c9571d00b3a79bf30ba926bcf334b2bcd3cbd4feafa2fbbb3539671f3e5527e3cdb39570e9f2beeeca8a8bee75794a6f52bca43d2fd34c0cd1e4e1a5fae869814ab920ad1fa0482ed34aec09002f971aeb5f2c7302e4cd01d502476680babf2efd41b63ada907ea2643ed33b66eec43699d914ef9cdec4364820f8bc6bd3bfe69dca53bb7b1161f0bde406f3d1ed6f5d105fb9e5,
0xb8b7a797ee4c8d1d7228d2aa5b63c9a4ac09fa21f53bf61ab6ef97614fa572341e663ff14fe5ba8f3bf53ffcdb1468e986cef64b7bb10cf202681fb570ccf209c09a2e5db157e4a12f9b60a05395c7604c93efd03e2fb444d69bd8eca,
0xcf7d5eab7adeb0e2791f4c4dc0a1d73c4f64055cc87bb7440b4b282a1de9d6d1d37ab48305deed20bd2a5104a2bbfa97cd52f27312bcafb495f33d0d6147b4a04adfb2919e6905fdeacbfa3dee3ad8a54676f76390a475d902d8de81e58119ead597e4a4733ed70b9202ea4aff30975f0b59fe7bd0b85e8df9357330ac72b6,
0x415cf23ef7cbcdf1d8583d2a052819d95b2e71ceee19817bd4aaeff8419bdab564756c52731d0304793aeabb37adec0f3414e672958182d1cd20e9d9da451b02c8751849829a410cfddd019026c05bc9d2d395b3fb76bf2ec232ab5393ca07c73dba12a18e560fa0f02f963a42e70a1d0cd2b4461d4d20e27bd0092fc49ea80953a24e0c1399019db1d2d4d01f94a8e0ceca03f0318f6f7acd1816866751d227df52e04a4a1062c94583e83e83d9d4a0192e58cf7d4c18a5410f7d4719e85f66b772518e3fd420c64807e81509c466a6194af42a681c2ef798c5da959818800b185399ce04ad96d592d1512ba18481caf30895b0ca829083992a98ab4084a03124ac59aa090bed6a2aa977b44626329af00b083353e17d0498ea29ca09a5ac080321895e77c8d4b24a0761c437677a52572587c75d03eadb95fa75e5,
0x4d12bc37f80ba4bf69ac70a137eea27ecc495fbd589a4e7d3caff7be4f2b1a169b26959cb7a78befa4f7eb27452d1d9584b879a1f9774a794e3dc6a64d6dce97145f5fd0eed0dd7defca62eb6fdddd079ff7aeffc4a171f38f72828be09a8a0807ecefb230fc1bbb75bcbcdb2f01f1796d05ac77f02039efd978267bffb894f12c77fcd9ef0ab1bd0c193ea7b82c2679a79673d5ca,
0x3f5f351bac914,
0x9d810d6a495ca74156816f6c77a09cce6c75bd3f6d812dee653b8eab5a493f64b5290f31c3e7d437bec70369dce,
0x811b60629b0ddd83c28ec40c6689bd3f633919481a23f60649b207a3ebaf5ad0e5af43f0a2277f91a093a92efdfe67e,
0x24853e7e94926f68a051dc77ab027ea97e7cbf6e6,
0x3a2552b6c6ef719e7f9a74d27a7016a1a73973699c6ee9aec99a136a6bf3e67dfe489b028771af8996f7f4a94,
0x4e7929576413cff44e730d6a6a415ad6,
0x64d9059a467ab779a14007565f0437ab53105b33399b26a07ab03d4e56e5bccf4482fc8f4419ab535faab25895f312b4aacbed8658399c042cd69664cbe6a65fc2ee3b6,
0x70cc4cd2d368a4a49003298a699494cbaad4e69ce513976ca2c1d5d354d3aa0f4160f911a5cc902bf05fa8700a39cf060fa0f96c8c0eaad255abaac2d8194abc8661b43ad83aad5d2a26c5a6a83f33b0ab42780d5d2be2fc14442e87bb91e34d4e81f0c906b53920ce3aebce65bab912ba9a6942c7a679a59a9e39a9c4d963d4bb9a5563c74e403f9a5832d93589d2b6,
0x5b2d3248338fa6facbd2afeff1d2224cd2075c9d0bffe2b14c536629ae04ff8da409fa5a401f616938ed5a7e9851cd1671d3cfeb31acaae4a382f57e3255d7fdae65d52b70564e68e33461dc4a9a735fb9c7b8ac7cedef31ff7e5bceff1f6e0ffb58ec6b23eadb64,
0x3375b6817e72bb64164e,
0xd64092cd2cd1ab4d2729cd29331fcdb57c9741c75cd4da43b5d27ab49ca7604503cc81f40ff550725c725506d364e4b564c23b9de61c73072221a41327618987b6f84c88896acdb240c3c5e9c8940fe4b82d2749ab64fac85ad24b22a0e1ae317242d0d2676d27565b48582be30e57411301a8ab3bf42bf64425da1fa90b5d60af1a292dd9,
0x5036e4505f4817552a35808b921afaa1ac720756fde5d47728faa95d1015987937efd5bf7eaba2ebf4ab97451ddcb6dc974da435f5216cbfdfd90d6353568bafd1d9d39112772435f6b4778184d6741705a79dc37d928ef6844822a182e3477a9d4f8c104540e993641856c042fabec9b4a659205b7a4831039e75f9f5d87d5c03922e77d255a1a2a2f03abab1c64fc03561e01a327d0d0e39b0faa3ac72fd61907ce80baffecbd692b038165fcec0f2bcf78e5040792e4234545f276805176d9ef61350252d2d9692ba2a2c01119a1ff58660a0ec18ed4230a037fc63eb7472a0b614792f414ac07b6bfdb49701137f512ad81992fc9789be56faf9dff641e8f07fcb6435d5,
0xe5681f12cd6d39657c5f95067f8bf9df09b96492c4747652d96846b436d21b0d7628ad80010756d0d28acd5d5d67b76cf6c55f28d5cd1cbcf9e254865639a923c743be3b28e46495f17db481a,
0x2cc4ff3df97986a3a89fc4e3af7dfc6bcaced155a6869641ad43ebbdf10df99c5885fcd12ead256a2f90f6402c95f54eb3bfcfdf7228fe4f4a9079849f9b7ae9d7e52fc75abff97b1a2835,
0x507c894741ff2f6abdbc96f3d3cf619e67c6a1c35c14ea89c9846bcb42699afc6a9295b613641a27b5a6e2736d077ef8e6b2597b01bc1af6e65a9cda641b956da56696de8bc834ada7619a17bea837e768eb7cea94,
0x456a3ec3e7c5756c428960a611810ba459e0c6c4b4aebb96cc14e,
0x67367bb6cce7ef17519758ff77bafb13118746fc3560be18af5fddd3bf146f75fbe659d1b54090cc2d9de8868de34c51f1af8a8d69f549a99b716c7895bf227d69f7d2b78c069d4d799c12,
0x7175425e6326a64573353c4d18c629d5d618adc4b153714e429a41629d395da8e29f3aa3697f15d449a5d62fdf1d2,
0xb579d59a163098ed46cc15756055,
0xb1aa88d32eda0a7681df1cd2a913e5dae6f47bae70dbd314bb7671ca36e312a98fcd77771d6d8204f7defcca6e96ecfb6c57cbfe67e818f7bd002bd821515530acd07f10a77d859ebef57961f0d570f62a7663c1bb94da39bfefda34146e9df2f7bdff1fedb48500d3ba770cc2f5caf2909a2f5f6d6104f936e2e43c213f2813f5726fbdc3a582907735ed9f8ce60c28275f9ac285face75873f9b3c913a13e3304fd7426630adbe92fa0cc56a10861fde4d328042a99a3,
0x14c6d54286df0773eccea6a6081438cdc22873b9e7346fccd82d383bdf27cb4cc7e2a3ecf055ecbaa74c651ff87ea62a08fdf810aa11f871a38a7eee6a8fda4e8a975fc8c2ae745347a9f99cfeef892e22b354d4fcef7ca68fca3153cb53c1df1fdfc8c3f46707ef4c465a5f1f0a3fbad06aed4614d6f81cee7a3b1866bfda1ad5773a098404e619ab5bfdee9130ff606b62b810b058a96782d5c17631b15a20bd6b0e0611c91d8a029428bcf40a6142ea3e7f416860dcb311048d46fb9d06374d790fb9862c80c131be3730068ecc1fd46d8dfa21d8634da6eb7053773fe636a0bd08d1e168dfc750f5a950f4a1d7363785a3778b5fd43d287610de5dce9b44280cea0f6bfd0314d149cc6e8f809d838b5fd1a823773967c2b0773ecee6394c11adee7e3ad8d7d4a9b8cf0cd9ccc15a1fc3179eeffe0b053cea598720bf9a3,
0x5d6e37598e8dbf276db877b9ec46bcc55315455e699f939f8abbde03e5c1050cf6f0aef7bb380a34850f6855e179a71658de3a37ff05f061e3b8179c330b9aadbfb6f45c58547f3876cfedb0243e7bf0be2ad5b393bf9a9859dc13f3bdd5e705dcfb8aaffd315639a3,
0x2eb9d89cc7ee5d64a6e59c7e1498e2fa09390d154cf97802122939cbc68aba6caa6f29c4b44bfbf298072bc9866a10b229d895b8b78d0d72b661f58298b5c32a38df0c3f75e0b12f9c7baef861fc5f402f5e147909ffda71117fe479a74e10fb4ce3038f2cccbf1aaae7119a3,
0x2558a56d58d71cdc2bfe455a3f468fd3e3e2fafa9a5d62a71f19826a7e71bea8a8e6fc42bd46cd75fc68c2bf5e5f1f1713d2db125b625b6d856373659736e6d8440908790f0c2c32acd293f1f873685a8caab89ce84ee4674e3cb78aabaaf503067f1c814d3af3392aea346,
0x163f33ac5479dd4f689c1ceb1b73a8ec60bba817ec179d9915d575cd25f96a344d13db62dd95b7d42d,
0x3a530071fe63e0ee12df3c7470dec2235d7c80663e0e8dced369a13cb73d1ebfca354dd28b36cb1e5fba18be774df19c9eb7bb5603e5d980e103b610779d9eba1e44bb868f2ac31ba8eeaa9355c83563ac78ae59b0c6eeae2a3344ece4f50daa008084b83559ea3cf728aa71a36e332367a038ba95771fd3c2dffb13180d1c967b750168fb3f173c68ec30c33f3f58613cd498b8d702aab986d175958f897164a449b37e0268b9c37ce5e4365501472613d3c804377863c464070c848317c1f93bc936c2e8f855cec0ff83f383c8c0ff41f8024dc861a0e862be24dea6a386133a4de01ce0fc93472d1be02ba916b4a7d3a84266723fa1bc8ff26c03fe6de76f83b7c0db09a532a974bc01,
0x24d68fc78b0b9e0f0aab9bad5d52ce867131e77870d1aa4a9637101fb350b97a7d6b9b13c7d7b1461b6429ae2d1e653b8d527f793fd9a972701f63190935cc986161b8e76c748fe32cec279b09a2c29e35fdadf6362c2b9e5e6da5ff1fadade86f3d9484bf62b1c83331bba2a90bc01,
0x14f878ef7a3400d47a21a2d6116b81291557e68cb383f4431641547c496b0d33472287c00b0c5b51b3087116e8315188b1c42425219853bab830cd2026708a012c67ae3c5350baa721547842023379437c50c27142a3c266627b19c55099de4554e6194c1090859cf3394a5331e3322562ebdedb168c296653aeacddedb3caeb62eafd4da2fad99a3cebac904cb7ceee750ed1e75d7bda90cb84cca74a6d9c65f13cb7a0d43ca7c50725c135e4d8a66b0cf867cd54b5a4a19f25418f3f6cea521f5963fb0cd49dd324eeace1ba6d9d5909c3e740775b2c008908,
0xf139c4e82a84d006278b75574451b12a0f1c4e53c573b1ffebc20312f1e0fa019fae45131b4370d74b1f0a60c9288eebc59155c10dc35469ce1c2a1650f4866843711f8fae327074c7195510c1a5d09131d3bf1e994e64330aab2575e10d24f1a7230a6c97369deedf14794521380db2746dbc6a3ce4f7cca770011b70dfef6185924edf8f2654d992288c75797960bca6327002c2c6c3bfcd39902817de9ef4594d1e7666eb1b70bfb3d68d8a35f950da7bf2b1bbad0d0fd41fac50f0da3d19eecd51e679ba1a2c50124f7a6d0158141989ed1be28a80a0d1f4c6da3c1a1e28afbafbae540662160bcf5031bc27ea1eef446b80e04151bf125001fd40f5a0574b1a312bafc771c27058853ef42c1f4e69aa4845599c3c174eebbd4362be124555c9d3bae86e829308a882ac7b01ee202e8526f15f61f25ec57c2b41b666dec005f15f8f62acebd3f3aa331e5caccb49e29ce6376ce0a02a6de999f7ea7654629937e941fe0abfc14c9b74ff3d1bfb67e0e96cef4f24a9e8f9ded38267292a19a34e2ac21c7d25271ce3364d8d3be0a422a19ac185b9da5f0b0be3fc2c20c70f93a0d804fd7ceb6056c1608a690c375d63a17601bfbce1e003f89d2e6d6328c4a42074b9b8240e9574404664b7dc53047a8af8d09c29982d22d80cc17a6a2b73d5616f3be228af5e483ddf950f161c374feb6aff55008f7fd87953eb61567cb7436ded6dccba59939a3,
0x3cca2aafffd0a0c1a37a588dbba612eafa77c7e358a414b18c7399a2df28abec086801f1aff2caca34cebaf8facc796fc57e00fa0e3a1e2f319eb38bcffc778fd7b47acfe754775e27e87d3daa675fc82127287ff474f78469d47f4b1dd7293dc48c0d3c5ab1fd9b0ca6c95c69dd5f96427e5fa0ff827eaef92b30ae5523069f75dc398cd4c16688b795d874f7be8fe2be5636553cb03d7ca342af2b8743c4c5630934dcf0cd135f45bc7dc31978d380bd0a0c2ac34eac34f42c21b8c849a18a68b439f01,
0x1e87bfcf35f775926d71ffdc1fefcce211998ac232fbf65b6,
0x492c5853262710f583ff73f6bffe576141f12278aebb4cb87fc09ce0a58ff6209e26fff7ebef7dce854e9880feb712541cc4129943e0ab35acce2292ce39e6aa551a05b6b39b7fdb827b87c9b401ecebfd736f409d1570998afb8f76099d69c99e3edfc5c6707b635de65a7bb92a609599cb4feb7eb7fd53ff77b1f092409fa06a764b8534689fc8d63ce8a148a653f091904a65058db7c34c7ecf7fe,
0x3fbf038b5a9cffdfae3d70e49331ced925faffbc3358627b8a6b1fafbd8080e730cd426730b5384377feffaa7861d4377a73631353966389d09fd3513e6ef0916f31e9a1132633282e729586c6298d5331f0ef7468b7099d32d19b13935f19ef7c02871c588cd8baa65b3637d7154c39149cfd4cfc9d156347875af9a2eaee6dadb0e1393dc67f5a664806a3,
0x3c79ca5c02bf93a2b3d6c78dab3b2dd75ebaffe58d99c33b2ae067736f4d78f73b93e4f026bf3975ef6c82938922161194bebf6d1813259ccad49fb83f96a3,
0x67714e2c9,
0x4e6eaa3,
0xb1a30ce166d1f7c532d110d181496c88e25f7bbcfa3c5b11605b6,
0x23669ba5813969f495d42aa2034d1277570d3485dd3478955788e55f533833c253377cab0999097bd,
0x3fbbcb4f664997cf7ce854e98e774b5882588c9e5d2ba27ead4e8a39a3,
0x6754731973f974bf5c1ce,
0x2a3a8c81a0dbf3a8715306dfc560c3c0dbcd022667276766670653155a07cba4099def17f2a3ea72,
0x60d4a9714ee805a249d4e75d66060ce4cbcec82f95c5fde4416d3a9a855634c9e2f56a778aad0b69d4d9331f7bd8c68ddf2a8a7e31e854ec762304a5caeaa3,
0xbb79deb220690b6499f654711b9414e37516ea3,
0xbaafbf39574c3b97aefac4e94eb2b4f799dc586a8ba2c830d45bbe7,
0xbac4aab36711de8d5e447a4a727085a7cea4a836755661ed5b4e1a35751c894a7e,
0x8e00e3f61996568876c16,
0x365946923114af850d9533fc69fa9d8740531b381141d8768a0ef067965631ab7f0c6ac0d16,
0x7530bf7c425a6027598daeb16,
0x30,
0x3e111668ef573be446ec6281c6281e91305d961a11a541cbdb927e1cf18b07077d698382742b1c27ad06776d65a6225edef6f04d638271788f073170b9f73779a77d6388cc3f4c48e63e3782fd944b0cb072e6096b7aacced,
0x3c58d526feeaac1ac3b0b3437f8b1104bd59c478548fb0ebd9d12307662391a025bd0969dfa77cea12cb37a5092ef24bf1de9ede7567525a87a8370962d2d06fe2c4601a88e088a8523bcb4c108f1780061f1759a8510ed63737f5069e425de41b49d0da5f345e6f20d8376188d23006dc2be44636f616bfa55782f42f524f9cf059afb347aad3b8fc77d59ac9949c980cd7b1914464ef5ad8c88bdb77fbab4877530f1b82,
0xc071be7d4f0ab6fb37f9b693c0356af01bdb8067cf7cf384043b6186b936b0b8be010fd576e097590c0fec7c33826106c0765f9655961b7ce,
0x1dcefc87ba2f5e5ea2f2f6351dddfc2a629b8d3146ff5c4569da5ee1bf45ee0d2671f3bd61762c3a25,
0x91f87bf566bfa9cf47c88dd25b99f02d4736f6ef6fc1fc1f0e97b6c837facab15704bd9a524396df918f8fabd3e3bafd2b5267335a4b61,
0x477560f7d001b44cd6b113d8505a0bd5529c9a3,
0x123716b4935801f5c5901e78ec3887cb88c79e0880e64d5aaab4e2ef371f9842dfb3c75e8aae479ad8e955871d9f4aae5e53964b8e9ac3cdd1d25a70f353965c9e7a9e93445fdc5ad4d287d1db250faa3a58b9e73cf7353d4d50e3b17e9390dd4d441794d0738fd135ee8c3cc7681c55c4884a,
0x4b633dfaeb19f8a9635273631ea43efcb03782555a7a5618f037353e8c7eb651e291e6e50ac775950d1688cd038135c34077e68b4b44082b4e150080857283a595a1b54c291234a,
0x25660129c369dbd4d0896ece1b0d8242075f32dad4387ab9e43bc9e66fde55dabb0752b440112d8d2c9383da9684d031a25a50c78728bc392a8805eb4b3e439c945ec2ed4ad69a725e734acf6bd2a7fe988e0a454632d,
0x1424eac73e9565b04338c0ef8e99d23c367d88dc9c48012ac5c060f522c5c43f0a4467c781ddf10f9f7025087c6087811846f6004214c6373c292c371111e1ba93c7d2985848dd307d40808dd300b4c4157e3fac91b0989169d31848ef1ede056af69759923030866f6a09cb07cbda4988da9edf21ef203875873003d44a4169b004d7259210823ca096876f27954d753033bf7de41d06d096731c371863d050ef3d691259a05abac188eb3a13a7a07b563068351344a09a18fba3a7c46b45588ce9eb1dd2d0351dcab1ef04c6b48eee42530d230e8371f40dc0ba14282ca4a,
0xc174aa9ff777f05e236176e0a658b88c3dfc17482c06d8529ddf42d69e6eee8b727dfa80ec59c642720338ec5e61abfa5cec5d132603acff4c3566911d09cd97be4f2d478b9c06253c6a8873e798f8b81bd1fef2131cb5edb1738d5c2b2c27613cb1738683eae0062561baa89473ee898f04f8cb51fb7e3b23d77303ddd514b24ce,
0x0,
0xc961537fce99ead637379886fa118f98fe3e78f929f6589d,
0x15a6b1d9161961a1f96f54ca6b176473f1fdc72193777573631f89a9aa6e998a8709d32c6fa3bf96c,
0xfcc2a5259ed3297c4a3211f705d6a7d9f7ea7d737acb1a46b1eb7d6866396,
0x4b2c7c10248fc297b3938fd6e31aea32c1b4ea64ff777eb5d53e6c8bdb258d0100bd63,
0x1840763c9020e94c1705a3ce,
0x11186584bd32b97477b8c01ab975ad602e39ade769b6763eeb869514f7b0b6951037d859cde9127b29bdcde01f67fbca42e734fae67c7fe57dcb956e963,
0x6a3607bc1df4c33cc4081e3000ccb62569354d311e7b822388f3dc495bf5478c6858053169b2c31ac0fa6bbba56699cd15e713a575c1e0d58cf9c23fa46ad55cf5233c8091d0b6c84e72b6fbe68a5ad5fd5ea8e50990b58f4d48f49b01b82556a24b468568e85a57adb179aa0f51babc0196a20f5d7d21a84f82d0d247ee3517b82ff9bed9abd5b6111f42d064be2d143575e0a4695acd5,
0x102c56aeb1db0e65a2c56343f14c4c7f72b5fdf1da6508b3265bab349123962aa46fef3c5ea449b85e9c686e92ad30a5ebfbb7bda30f16d3267f3988c59e82e49fdfdf6a96c14c1a,
0x556591d96baccce,
0x2d64213ba021ab495506b0750fcb9a20cea0603455a10ec15b7d07b15485abeb0d446550e08feb11aecbabd6acacdecfb426d95a7200e68f9e6bb2803b048a1ee8dd9d848d0d0076687b49769d12058d13b2603569b34bdc26e1e86f960e22ea6019a8d239b43d807c07a472d828089216639f6d288d3872e98d14ba02176555ba34a1,
0x4969e4cc644055e909739bfd335e9916c906a42d669597a864c225969a0cba29ac3c54ca97a99cfc6ec94d74a2ce7d931b54db274d17d07ec80ad0d265a592c541d9318a1f016245b2977ff78dac4f627e88077801be4844c40165380bd192d9496a5cb5096013cffe3fc3bf1600c0380ea583bf7461d6bc50e9ad2dc90ccd726e923d4e4d0774e0836a3757cd7b2ebce3eb1d05a4d74574fb7cb804ef0dff117522abbeff549358ec63dbdf63c77319a39bc1a052ae8c0605677fd9a4fa6cf0e7f74eddfecad23219d73ac93f802c0d2aeb74bc06f75d666fd20e4a72d202221aa1,
0x720f710200b9380d335a9877b60d684faa69696bdb928ec438955b4b03fcbd891485fe022da7f643442fdcdbdbef4e91cd751f3cd5c9de2db15e7cefc9ba569155a1,
0x2bb874d0c793cbdbe0b0d515d594461d83451618f2ad16c859f049deb431e55e34bd8d0b309a434edcd6acf9837f89cc7d35c2b167f0edafded8ba8ef1c96832d5,
0x741af4e2fe10a4f07dd2b2d44774acb45554e0f0c81254b2a25074e62322a473921e0f36716229a7d283ea2b50d24c3a0e68d5a4d0b94870210c2c341d6dd0792916a3a0f9c55baa4cd28,
0x17bb3e9639a73e783d8fcf1afee4f9d874985b29d,
0x3d7c72f679507986721d0103bc789839278355e9879e383f539a5,
0x3e25946d861da602684ebf1a3602bae05894b24,
0x131de70ac34af4ef54c2cace9ad6a73d2afba5405,
0x2f20cc162d7f53d3d383140e6e8ba957ada1304045f34b5fa680c7e913e6a00646830c6b3aaa059cf155701382aaaaacd1a792282779d03d76cab792cfe3a004caac185a4dc9d6aaf292f9e7185dbac903044e46c1332720c2e9dab11b767ab79bd2aeb5efc0a,
0x2336c566aaab30ff775dd101883284b18bd79eaef53aec66bb7aeccaeb62b07b9f5b8afaed637374c0d03e8ea5506e0b98ec0307e9e9ede0d3131eebe5bfefbba453b9bdd7d760dab81771977a974a4d86a6babcfd75d07aaa1569d0a9ae91602cd092cf0061df08993fd4ec74d4d770673047b514dfb9d67054df4589ff1fb0ca557b71ef4cc3ba7a28cdedfb3b995655bdb954f26186642ece3c996c04d9ddd20aa8eba412f72d8face8bd0608d16c7ea741168d0fe3a3a2f0b7b3ea31b611969bc6c7f72f6f0082f8e2d46feb230c8f7bd3e7bb59f605464e334dc8c90bc7bd531c1c4f7ba167ba2efad92ff12540a677d13a80a974ca514c551e,
0x21dda4bde0b02e62c551eaaae7f1e231e537822aaf30601e858eb71e4e2b4ac1f933acb4473c4c3af95479845a75836e32afec,
0x1d4e33df9c429af0a7881a25c6f4ed23d4a67aeafcf43c25c6be6505533fa7f558aaf73c69a187cf1c67a63fc6cc7e9f3b9c94ad3e867b7375db663f2921b17c06,
0xecde7a3e6a6dbf8b90aef5392adcde0bcb73bf499c78c2bfc7e8f859cccabe9e95940e0ddb6aacab99ce2c6aac1b5598c4ddcdfd03705deab1fa7d39ba775540f4ecab69f5c1345c1e5b51bb90646c13a6daf94c75,
0x91dd39868033f8c799e667b2ff955b1b6ecbecbe95e942cbe35e2b27b92bf7a7115b8f957fa9ab34b360f2e5b93ec13ec29bf9d6898379ae89d639ed861,
0x9c30c79e799a244372469c6f4b67c6bfdb4ede0bf92e876da8860bcf0f3d0e334ecf53d26ac95b5204e869b8b1e71f2a8cdac719a41bf472436c3a9a8c269423d74eb1eeae54c86caaa9fa01d915d9811414001b54dd1d11ba6c1b66fca773055a77fa3c8cb73ff2e2ef5d7f720c6ebba77f6e8048dd67afc8b3e5b9a6b73fa5d77729de33f4e79ee307cb3826d987b803568923213c8cf51ea256a9554d64fe3f54874d30e88f1935cd4469d6f14d74d4d14f39c7421a99c317a37514d9e6aecd35df4748ced5d3bc677803d38b774f5c0f4918f9740fe4d4f548c7cbba3a0f4dbd4f2bc496afe925e7bc925fd1511ac9f9bb8a9e8ad76f83cfd1508790126763734a75,
0xb8ee578086d954f1549652e4975705e4924949bc847a714151d5f22df42db11e97675d49a307c124f53f466f1e780e3d2ef59f51a91696257c07d4ec5eb73932055713cd8b3b5cf2837346ad3dfaca5c52ca529a63668feecd74559656,
0x1efa14f8a9bca0a78c4a74d7571c5c2c3371531a73af05590523ea46810759e94d16b19a8307a3a8a7d2f8455e6759eccf014be4f3e533e0a7eaeacce008781f9e9aabc52cc02abfeae8aabd7829d8ceac17b83c582df8ea175e49e884230f416fe00b7e85d5d5013783e401205b0b408425ea77d0f6e220af383f4a9ee7b20aaf6ff3d388810f10f38d838bf087ba41a0a860bd707a47a606186788a2ef890f782f1e8282d03df5a50f73d2481fcb31f9c1842ace2,
0x12199d0a33c846abb0ab72445bb60dca6325206c93540cf4f3b4c66a648db072170b7e991e512f23c8cdb14ceeeeeee395d58e3b0bd40395dc7953126d6de3c499fa4cb63c513eeeef1807cca8c0423ca80cd8a00df29d76d09381eb4548c9b67c071f431405bc4624f649260321f479c171e94f7e3e06243dfd4f1e7460916c7a67a035f7e0907fd6fbe63c172a44fd47c6247e69c8729cdc0652ea8910107f58f8cae48b1f8f30229a745c16f7861144210159a6f23ae0c0fc84843cfb4f609e8122d0044f8615e60d15f3093d712113b2e0b4c2ad29e84f45af10b332482784b4e6dd2c03d86609e63d3e6bd8558136abd3e6bd7b7306c1324ca4412609693dd5686d63a167a0596ab04e024efe04f7721ef9ed0ca525631c0135ecc8f126d6f04134eff183d5d82f4329c50cafa11c2f2310046099e0bcf18c0413a4c30bc2afc685628bf5aae888d860af7e82ab6455a199e00c728cf8ea9ebdfa0c2c232a0c09ec4775643cffcf540b69df0686685a11bef2aca649bad892f206c1b5ff569e,
0x84c664278f5d633c59755c5cf4d57c7acb9726d60c633937e3a87c7a5dfc7c17c174eabd4dd66309611e826a10ec0abe38599ff59315e6a50f8f50c2718509775c08722be4eb3dd1fe8b1e88f0c4691679ccbcc51ba954aa5d3e921d1faf53425fdde5f727f744c43d31e034b0d3f2c14282bab9bc1f8f834d37304b1cdc12c6f595f5a14163096a347055,
0x3f3aca17e6c2a584f98ce621b,
0x51552733df33c15f6f5dcf52ddaaebf4c48102c7312dd3209467d1204caccdddd47d4cdd58ad107c64a9b59049532629334935bd990de73cfa812df5de33fc67eb1cc9d79aed013995e,
0x122c43e9b6028710d8e2a69b19526c4b78cc03b1b3ec7b1496fd807d0a7c1337167706467c94568c57d70cc8a6c486caa29b64932b4f7b053d1c1e1f4d8d6a9bd15c4f3667b82dcfc927a0d06ccaab27041bdccaa897a7529ed2dd39c5e88bc18ae2c2d5de9ac475,
0xea42e1efeff85ed9d9446ef338373534d757cc56e48d4d3156235ee0fc9a1b34e27ac67982e3c1d893db6c1,
0x2b7a60d58e7b049de552af2705e12f897ba,
0x12c5ee7a05,
0x123612af138b13bf35ec34ceac19de6191c7e1795e2041a193e688055017f4711605a1,
0x1980495fdf8dfdd609903458ab45c1b213f09f4f685d5763ff324ef535c9514d84f55e144bc9ccccb12f1a9b894c536699289991a68b8abaf3d61,
0x1c8ca5de8ae492fb92c5c8ca8759595b55e95d3f7a68d18f5963,
0x19855,
0x229030a0e442e96311fa48bc509ffe67ac65cf9110e293be75c2459a8ab64c2131ee2e7a75,
0xc97513cc28bfef9220a5eeb92e1e43a3d911cd1f3f29e0e495495ee44afba77290e4445e81791518c9c2edb79ade9eba455ef5d5165ad2ed840a192a8d49dffdd0b4f326caeb82555674d77d4de30ab6bbfda02c60d0b706cf367f14ff119b7fe9711deff99bc71540ac88a33,
0x6b50af489eecc05516bab2,
0x223e36332aa8cd7af50ab2b68beb26d2d79b5cdc4785,
0xe832ff351523deb2f3a2f3a4963d891667b5d3af160bf167063dedbba954b3adf4d7a6d,
0x52b,
0x2c7801d96,
0x49bf5,
0x2ed,
0x7b1a666e6a9802755d904f4416fb517baf67ab83,
0x1edc18e6fbeadf7a5d8440df0fe3c5767d6cbd9650e1c32f64d5a77db64630783726bb009cdcc1c1b0638c1d27f070606fbc36eef6401c82,
0x5d6cba20a09f2caecbd9bcab3e555beaed65e0c233e,
0x10bd796ce787f560fa8233e,
0x32bc468e34cf7430e866ae714d79533fd2ea0dfabe0e7f2dbeb6d65e0c233e,
0xc1a630765b23e,
0xe0e4564f0d2f383b238e38d0b3800a59ee8057978a259f6370b3a383e5da5fb94c2345fdd4bcf30dda5f3cea2c8fba3ca7e,
0xc195584ab17e1f06b878b8b4c1cb3c3ac5a501747f56ad63e,
0x204dd10382b3df19dff06c32b22e0edd583b236724270232b44429555ec2921147af30f72b8333ccfcb085348cadac2b743008ce3fc65,
0x7078ce2eb6564c2731cacffaa09a60d4982b3dc88ddfa6a3b8352a052f7e567b8e0e4984b3f1addb80683bc77c680401601b601a36dfac60c37facb3ecbe360f05f0782dc5dbf59811824b02a,
0x37eb09f8ee7078c24c1cd163e58133d59ed1e0d38f2ac580b7cff61febc1900e,
0xd92,
0x12429ab3e5304e602559ff592517,
0x1c28a494b65f81c46da29678cbc93603783,
0x3eb6ca5d9,
0xc960d2949ec9b6,
0x38352,
0x323273ffcb4bdfaf5317f60eda63a2,
0xce658293660d0fc33c272341c0d1abb7dfb8360d06783,
0x2b3fa8d3f30619c2b0785,
0xb6,
0x427aac9d2c081dba2cedea74fa6c9830709b0bc31779e9bcb2476f06aeafaced,
0x183ab93d5bab73ff0d59470dbd565fcc5ff02078007c3e33b9de3ffc3dc808a22fa8d72583,
0x60ec983b20771a0ec2b0785,
0x65afcfac1df79bf074cb,
0x7a727f877b03783,
0x1f3e0cca057a096cde,
0x22d9cbf369f207121232f0c1d,
0x22d933fc5d2bf867da5,
0x2edc29f67a05d6,
0x20bcd7e7ee573b2c5fcf91b9b48b44e4e533d06c7e29b08adf615a2bdefb04ff145e5823,
0x82c0e1e4dd372b50320b55f0454a9aafc116e40e6e6939179716ebc93405a8165bc54dc61dc8bc1526a2fa9dcbe7e5559546c4fdc3b32800192d7e316c5830a,
0x18231cdf76560cc9b38047819977281e95dd,
0x245ffdc7796c8b894a736ca48db26a5c4ff0df86a5c2d6051d52d,
0x1d2b9cb2c2ccd500ea8f4fc87423f47ce0ff0aa2db06c1866fceeef8626f3cfe9e4dcdc63d0ebf5,
0x9a0b6cac2d60b71b683423,
0x749b7a207fa038749175122ffe966cbe978634dfd288ca22fe4803c89754dd1d372cb36fc9474b2ca8dc11aef440ec057377144079ba39b9e1d2b3c80f33cb25a6aeb306028f256,
0x2c38770f7160ec3c860c8dc803bb2d8deb2cf7f5469b93e70a3ebb859,
0x1c3d5846ff4345801c2cbfac9ca801c007a70c00e0f80a6547879c456ae65108762dfba11e5b9411f2bfe2075d32cd63abbaf9,
0x6124f5bcf1b021610a45c2d72517ccfea11a901bd404133c64ca2ed1e848ba8a029b014da9080bc54145c0b8429b81074b89efc850fb7648580002d83a90498a6b7fe84c1c9c016401b5fc22ed567ed087025e42401d594a685998db3ae252d125c585248425204b2d02d938c14183,
0x28707a52d7d6709e2df7091251708d722dcd70611c262defb9a08f7dd0774eac081db7ac57123c7a2069b9c4757774bf5c57,
0xa4fcf93e,
0x2945cf5c69ffa4b0b16c93f36294beb328dff1ff60db18a3d6204e629407f8cc7a46ff9f22d33c8a6ec5bc2f9b,
0xe2f5f63800e2c69c4536c517e0a4a2e38a5967d33e99f255ae49b3b9ff3e38ceeceffcf8db155eb6b9252c5bc2f9b,
0x45b08e2df53fd74675,
0x307dcec9d6,
0x0,
0x32d7d7f5a2acd6,
0x1e392537066695ff227e85fe46de1bf4cb653a98c1f4ba8f99,
0x76,
0xb6,
0xc187baabf06c0810bfaa808fd6,
0x48be4bc060ee394fd375fec183c3c1b2ed0fcf769d72,
0x690ba0d,
0x32dfaaeb,
0x6cc65ce0db6,
0x0,
0x0,
0x0,
0x0,
0x8999f2ac8a0b8289,
0x1a5b1e86678e449cd5e024667f1b6774ac3,
0x263,
0x1adf5,
0x1f8f6755a63,
0xba6356,
0x26bce2d5736535e43037dfe3488,
0x98cd32d4ed2b2e5d7a1d2b510116c1,
0x1f6ad5c752f15ce7ed2ebe75d75a16c1ac,
0x49f6a403130ee25ff15b54e45a696923e8ae43d6d86853affb4586b35f6cb6b226b5f6bd5a92963,
0x7556945f1d21eba796a7907c0644795c,
0x0,
0x0,
0x0,
0x0,
0x122c681886c9,
0x263facb24,
0xc7fe0dc721d27aa6d90fc302c5bfa419,
0x10df8189e06492f82a4faa406e94874285f47a4fa8b2096ea41349273f5ea7a2,
0x12dd49033d8f02ff446491a9e8a25fdabc190ddd,
0x124b24,
0x56bf4da70725a1793f6d68306633210d810a18286fc110e9d1a84f9d,
0x48df7f4ad0b08c14c88b29035e9b4b4781667a3c8b61dc7a5cec8c1ff1046fe022b0fa3e59273ba3691a516dad93f22b4a49ad21021dc6fcc9,
0x121c27824435695a161a9632ecd24d72bb2,
0x1b8f5a16f27d5afad27d41de437e01cc,
0x4b29bfce4d9897f21f2b097f2183442524,
0xd242eebfc3a5960038f48243d147cc42174927852a34340b94e26a5f0d6eada13e7809915cabc3010d22030293f456d6cf9b0c8711ee67385c4bf31a23d75e7791fd273b1059277c432cb97e236,
0x39612841b76f65e0de77272d24e435e442e173bfbcf36598ccdae107d5d3e974848de290b9d23b28f1cbfaecb48e7af5e23365e10c4348ce5f51cbfb2f65c8b1aaec13ee280f3e12485c3deefdd916eb915a704f84b4beb8c653542a369b39624e98344692b36c,
0x2410d181b30e5f47e97c719213024b1531f52090fba6f10d2027e321a4721876cbea10df8e5a60fb31cc731826867dd23ccff7321a48c68126dd5f1ff7f88d0fa6d752c0e08ff54c6986df576c1dece,
0x18c251ec27fb428c9079797843465cdadbf4a7ffe7aeeba28dd52c4bf7df86a5caa330,
0x159d084407186b46011c206d799aee8973d76e6ae7aaedad1b5dd27f68138aa2ca5cd06ee07e6fd5cd4c0866f03bcc5502a2a5b5879bf5d040b5f59e63d6505571b647ffd4b94aa5ad613283b7db0a0144c5948d633939690a9b726060e3a8e0eb4c74e78ca7ccacd064b9b798fe1272f5ef3fd0c59f9b01e6780898e6d67e1d5757f7555333c1a2a23d1950442cba199f6534aa98d81b7fdf7658282851ba31f0a0a374d319cdf10526e8f973e610db5182b7dadaf8b6babfc9edf655e34407b948eb9221684d1636988d81b19be1c2cf915eba02159f87e2e5f44fd3a3b55a50682c36811deaacd26e60843d2ee6b36d7d432f73997452e74807a6dda3fa3cb376e874036e74bd1e81e62c39880c777f4875d4918779b2ef87c0a26,
0x56b8ce80579f7f77e58cee32dacedc10e33bc6a6cafe1b7636b2ce3baa999babd849adcfbb4783bd3500145b6b48d5395b885018e9b13b4da6ebdff2114145b76880cdd98d942ee551a29ba8653d50ca468251792d46fb82174228b31a369ec8af77fa02315e74d844e2e82ce937e5f5ca1565d829ca91c6e481153b3ff81257240866e7bfe4d81e3050761fc35a004f17ccdb3a0373e03b0e05e59db67f1a3b1bae22ac702873c5f9105d893c04fc6e15795097b8b65f34b40bb045549fc9bb495483105e24367969b853728d575480380dd1a9d49802d35c8df5d772ea40eae68ffeb01fddd26022ad7f52ee97e83e9340776756abef20b8ffc3ba98a83e8c0c932a4d44759506076a18bddf21f93e67f07798d984451d68f6627c24d51855f2a24e34c6e680ae5d69c9794a2c15fad7038a92ec37e1bfda23615e2ae4f974c721b8786f98f53351772ba2a2d8052346212129bdcf5aada17bb82bf668d6b3a4caef019d95c85d8b9dabdd7b35756b548e1e4a8430c38fe142ec62e6e915f5a6e97ef20ae5924c05f423032f4541231d16419785d9f78258f412795461f70c060043c76bbeb05c37da46985244776a1bfeb19d46ee042c475ee3bf5b487467565649f72e1da86c34f2fa971fad93e3089cdcb20da5737308db4c6697866d2eaf30ea4eb78b6da6863205faa467e8bd699b719693aadbfc943e486599763ba81b45b5c3ba8b176eaf5febd875477eadae93e39beeb3d8fd19e06cecc11983635f9548d1a46f8776d771b27cbaa6fd2f83ec6cddf53b982cad14355d2ce9230648c052c77578714911bc3e96380dbd615a08ba963277f6bc37e76131a3655d45847d5333c05161884999a5574b98c8a082bb32849e634cc2abdd56fb18f8e52721c0711afbbcbe090f0defbc164f617e21de61de1bd298da3016387664630df87e0c28617d4b56fd07ff2ba40b46b5a0d697cd24601a348cb3b05da2484ca5bd62ed10bab1ef3e58a52a5059174fdfba65518a506076a0b31187577516753786144f3c9be0c08026360d891f5467641410e45d3f7e4551c8693fb4b0366a086a6887d9dc74bc0e3f9d0376739efb3c8bba305691c88dc24361276126,
0x55943980bb48e3e6c06106d76893752a9485c557136f0f041151d5c72b04db8402ba43b8b0a468c93cd834460d1e976d2f3e19e6d0db06874a0ded24f2eb4d2837db2be1c8711e9663f0ed3ea21da246903843fad77876988d63fd6d143d0d739769247f5ae790cbbea919b127e6c83fd4cbc386f0900bcd2794a92648d26a693822aae54c3b80f7149f5000cd706aa60bb0f8a9ad3758619d5b5bd6e34c7aaf9439a25de058d63c28ad4af3c0548dbcfa16a7ea5415e1233ac3126e0536b519c3f48dc3178a1465e5160d83e5bcf9b36,
0x1f8dd38f8146890bb18223564464d119fbf56a5a93891a1b1822db95995dfea3574a4d16dc6f1b6e4baf7d2574a7c2971b8dab50a5d43fe84208dc491e6a5c9385b47f1b368f70b9b7c714e7d44abbc7d779159f43bd250ffbf5428488f16deb3e492982f5249b523ca60b5d43e3ea0cf56956557363edf859e6fea1d29faecbac097949aef37b12ad8ae1630f1b5cf499c7cf0d4be179266b9a50d0de2f0371b36d09a5678f0d4aa5529d4ebe0d32af5a67e38d94ffe19a6e297f0e3e6e1aa5e34d371ab62aaf15e12161b7b2370b,
0x3f098213bca5cf2490af2edbb34c0df15655f5349cf47c9c7c3efc5c21e18e787a6fe1807c5e1ef7e006cbffa6d73b32ad370ae2f36c2a6cb8bb889dce29b2674de3fb17f9180995b6cc7a13b9c09f9c55db94994fc5a954c9fba571534bf8db733ea4cc24e3c76dc86fdd425f5ecc19a5e15dd358e99adaa1712037c7d7d1536d1e06ae594130995db6f1d96148d45b2d336165fffb6dd3788360f7beb8253bf3615794559cc8634d774bd0ecb48f65a46adffe6c274b9964de93ceaf17037d7079d9730d277d970f60c06e1d0e96184754c652f2e1e8a91a53ac33a711834bb2afe6d795223ae79579eb77148c9255ef5fd67bb21a639b7fadc7e75bec4310c9f0e46db9a9b13bf2defae566dfc08731d5bcca22b9c35408e1ac78c24f110c83cba9185446b1d7bead142ac738cb6fa2a6dbb95ef9f24fafd623ece07c06e1ff5efb478ba9170841725fe42bdb3ce4d675dc3737f776d6f9b93ae6e8bffa17fa1388a8c30f9b86,
0x5da5aca4500c219b24da10e3930dbc086e1d0a43aa1ae267c5d495ce3c4a5478faca5c60bd374382c1bc6f302661f3a1bc20726780ef129b4267f05935ab86,
0x58f43a4e0797f79608e90c092793a28d2790df163f6248a46327f2316f9d8b1c0005d98b1cfc6131743d9805c39a2998072bbb3177eba4e6304707118c9e44dbfa810dd9a3e549ff11f62c7fac84638e6306c8d19021632ce8a32490f681b82eae475a4f780087458fb421d640acf6721ed60e56c2f432c72c81952ea15f563b8743a8e963f2a3c95382947521b8721ea5c3f4f4d458f84b1dd008c5740bfef70c58f36fe5d5d74a19372e5cfbbd50ddc0bd3d941ebfc30d67cb040c162e084f1e8617dd2309a99b7e5e81278b292a81d8fb965d27b07c82257e48a04e868021bf4a23c564c296098f13c63c609641ab2bc91f8483d6ac1a8a59f09178188037ebbeea7a30ea478eba5d4f406b0afb953cfaafb59bcfe21f6721a47f564c0ba9be9b783cfcfeb1f2b38c9efb5df5d2ce2c73eec99d57432e5501b49d7d88cebe371c006e8c2cef8535529953c30fbb92bcc6d9fab8fcff31be6a0bbd2780cd2959939e33627ff3fd2bdf59d6c819589f54ae5cd0987e5dfa2e7c016a152a17367c293a236a58be5830ca8beece9a7397dd22e6b94314f1d0cdba00beb99203b37055c9b936cebe18dcf4dc34013b3809d07980bfd94336d9d03cb7d0265b3b2232ce9e79047ce9b70d97f666ef3c80f23cd102c6fb6741da848e1d084c6,
0xfbee2a08577676303e52f9578d48db717b893573852dc7c3e4db988b81a4c13ebcdffa0d260eb013fdb8ec5c6e03763712ec6df563848cffbc99b7e7fd8caa77d09954f7f758e3126fca31f992baefa8ec74377ddf55db4209495b978c3099ebfb8e25369b14a7e21b46de526a338e368546d6a7f364fb89a4bb34d4a82cb53cc3cbbcafdba2e8baa5cf49e63b8de3cc3c6bc81640a9481ffb721d8b2937835501453d67967f331a97d545c5708555951326b54521fd545834b1f9c373cf3ce02f513c35fe10c0a7979268f248e2ef226,
0x36701af8474b003860e084d96ced974dabec388f2a5f9ca8430dd95f2b1c58541931b30080ce01fe29507c0cb4db012067f0c2c25cf866fca48cdc07c309c3616388c90bf9f4d997042b658aea0d87170615960d5f9af09a89ba2070428b6c19247df6839a813afc542b9f3c81be223fa8115f6877930e01287d5f12344ffed9b76ed4ac3ca4172445711b5b49f502f948fb6c44693eb23458711330d5b56e324d16b691b0a1ab623be515c27ebcd15ceba474248d86fa56ce389d77894a4457a2bd08e389f86129c649c556ba655fed802f948b1e18a45391e4c3c9858c2ff6c5830a594dd344fc536181f630b0ac18cceb3cdd852a4e2c1089163c10f7e6d20448fff6a5f06f865995f242fc8144843a6360821e66050341d0866eff52ce08358489283a795aca148e171c548c595922b3203da2b90cd821d2151230360c760e3694eab0b2433aab706ede3803c13611398376e4c5976e8ad26e71915f83b2cdaad10e25c7083aeac4b8e48f955cd2ba758221aad0f795ab4f5ff9ac9d55b0d26fb2f2bb9aae17f990ea80391ffdc93be6c0568f012786e1d0882e4b4ba23a19563ca437143825be1f9447995db55de1a97c247e1c0830132b0b8497800470ca613084e1ffb5c3e14c1f276fe1186cb3582ecab0e18077085e5f6e533b35baa104026df933bf6e51d71b3cfe5b18448b306ad26,
0x10beb81061bfae0c1859454001bf2908420f4d0f4f5bd17fbed548cc424a40c223d17eaee5204aaaaa42aa4c48d7294828566c10907d4090c562a4deaf6bd88d7046f7a7020094121b3978c17e1d3f511bd4307a6ba85290257d623df40bad0e1234701663c28e61eaa002736495f52ac0810087f6afbb4e3094923df6c97d72a2fdb21efabc36ff0b070cca0705ce9a331519d32ede028f1b05bde336e0240594c924ae3ede12148db362486bb9bf9bd33e036e6abc24e9a924ae0f7f978f2b95615e24c7bb87425929b84911f8ccf1810189a8430bc29b08a4535e88c935929e094f8f241118725267894a469481b221522314985f6bd22d3b78290e6114eb3e850923c0c5f2300084152f42f93cfa1acf48d8a2359e91b17530187cd47c0e897c498cca47acf7cd4c142e18a632a5a962625f04a66a194ecd4ba31c3bad4bb86d94ec0bfc359f4e8a75387e3eedf38aa3a681269da161fc46a010b833ed5e817ff1ec2498c08b9ffbacf3059f5b60c2592cfc331acf911dfca331c8e9c40bf22caa30b56aa588b181e2d81ee0460fd7117881f0c95c2b102ffdb8c0d8561b28d02fa07966c29580081d4556d2402866e52303d05ed46751bf3ff56b7ba6a1fcea4dfb9267f86c14b85c2fe821786a5fcee4aa87d7d24524f879441fdd3f4fd5a3a00568df9f58dddd87faf1f87804b829346d92524d981e2d51f874de374e65a36c24e1297cdf86f9c05350494212c063029000df1e3c3b1752e2ae3cf086484dbef81e522971134323033c6484918e596031e57306e20f781f31fd7c33ca47b2f01a65463878c6d96071188670a46d5d299d125736cc10c91fd4fbc03b971f061278ab81dfea7de0cdca890950f88c78ecb24c3b9cbc5789d978ac83f6debd5d42e9ecbc4d53c44a311b87930ce592062444d57819c0dc98fc79f3140cc84e1e5996c610849f2ca3359b88da324b07469746a240ce8f8c9049d18990df8a842f06609b24e210b1e97eb959195946d8ac4b06b953134395c4e24495121509627c2e632b1e3244cb1aa62426336515ab4854336b973e1b201886c99b8cc3c1e3c3c3088336462b80d9d3351599b5cb95cb0abb83389a4df092d36e30bc94ac29019c1ae067700d7480af2cd230c08533666ec767042aba02fde277034d06133bd881238bf2d7f02a407f6fc002f8649be19d245c9dc14615e7160e032505ca5c1394216b9b3053b88d8ba42fbf9fa98c6,
0x14286303bc9be1e5523cdbc923faaa669f927be01fc4b1c496e2124796bee3f54174f7d6331a0e80d39704f2ace84c56326d48b2c6330e32a634f43e25c0918d9ab193658312c2e263161846342593ef85419759a59b838f712036b0b334c23c498c78a98355348cf09acd176587989e37d57d2688cc9d871b7349f7d54feb5dfee1577fb42c790bb09be8bbb36bbc30d030a5a13131fbbec7d5980b1ca57166fd6bbf2945ce1238e1e7ea690f68c9fea79a9c28ccdde1299eef937b34ba727539daaefab848ecfac46d7671947b267931a46929bea5cecfac46a29d4fd9fb23ffdc3a837fd7eb0d8ca9e5553faa363609b2317508bbacc16134fc1503aae98c5dfd7c348b1b8961330d0a18cb996684924dfa9d654b2ea8d93746962bb2c6074fc8dfa8156390ceafcb188621cbb02d7303ac18e4a4246f17cafaa521693c72c664ff59ce26792ecd30728a8f084bb5cdc4ea2ee6fb065768da2e550a0b8b976e90c786fcfffacaeb184a377dd711715cba8a8d2cd6349fdf783f1df7454939a20ae3b95ea2a43d79ebeaa701b95b99546,
0x3e7e7957092852de84d405fcc5bd9beaef0f5809bf8a2df8493f35e89bf2afce488b43e9cae17a6b02a53cccce52c546,
0x2fc5cdacd7812a6f94e6c72e994ec964b04a964a9d1772b92fcdf0c5dca9d732918a23418251fd8a1919894ac208acc92a77cd52528658c641231a753399e6fb45387433518a048fd9027bd0e4b48d027bfb2004c938cc46f378c6626c6ee41f31331eeb198be4927bee68504495c5d314ec67363d9360d2e7343d2e4ec1db64beb3104cc62b0725c1b41f9a1535f8d72da99ca798e09ba40bb6d18f9a13edf87d7387e1b6b2d7d0d665af38f0bcbac79a315206cc58a59da273f2572e98d27d7c3188f03706b3ba8f7d3e24fc9287eb118a60918d848e06331bf12ba4731bfbcb24a8a91a43ac65329d26c96b18a,
0x4cb00e0adadad48d85d839d32dd5f3b05ad70e75f48fc2036d6d6b6247a0d45b6b6b403495ca51ecd403495d5af8294928b6d6919700759d6b127924826f70e236d6a541a488c53fc956b42d730d097333fef7ec52977b23b82f877adb08bf098dbc388f539ce1a3b327c82916a4c88abb531a2923c77fe5d7c88e180b61191a0b2ef82e48f976238a0af37c35745217c322428149a8545a475d4224fa5e1e725be86b828538291214290bd69711130e75a0d221271c6b66be6c73ad7e75ecd7459360c5bf83ff953786eccc46fc8e29bf63f353749c1f08a6c67858a2a6730274b06d14231575806d0bf3cc38d1782953bd2df9f9f838fe471fa33d2a9a383d4ad8b850a9abef8628cf8e1250d81c292bb06a2a758d021bc5109bc9bfe5d8358fccf2a407d358759fd2f2a9133b8e32f71e8a494ddadf25194cfa5a66bdf27fc31ce024f45,
0x6e31582648fea05f6a1c698da3febf571621de23f0f938ce0f87c9cc711f19a198d1bc38b7fb7600a99fa8341ab1fe5f3b219c242692c148f896f92f0e2328d99f0c48ccedc3fb096fca935801b11b07e71b8010df9b0c402452b0c5c2c51497073216ae98d869d,
0x15394fe64ea75ca7ebbabeae9077c1da2b60ef8312fe93eea90c9ec9,
0x345dd62de41e13a2df39a10ce87b3245,
0x10ee7510e3b86d24de7f5877c57f5c5743b187bda6cbae2b163a8b62b74c4b86f3e2de624d81ef68c8ea8ad0b8ad15b0e2ba1da3a017dd4eb159d7eb0f7c332e9b6197eb5e9e228d067f58f5168ba8788b4590db2ad,
0x347b612593f31b8bc7ba57d6d3a87a430ccf3e27125d693a1eb4409472f9865988307a923fdd0776111e8285963fddf37917f258fa17f5a05af857e0f9bf850d7353ce783fd0a5107ba74549c279f30cba58cb6ce77c3781fd5266084ce773e7a9bd589e48d52745f55923653d26cc57a2d6b33c57f1e17a343db90882af0867599,
0x3f262c7a8e381d10d51471c703ea377ea4cc7671a242e06219d2490f1dcc7692353e07052b6b13cfeb1c47ac79264f86a566756a7395895b18a56fbda1a2178d1d353fdbbe90793ade8fa7cf4ca106,
0xfa75e06d2e603656d92270b244e,
0xf5068fea8e2068818425010ea8f393e59b65a2e0a8d1ec9759b021d442e391321d0b7efaf51084d131cfcfc45d468bd6946d6b211dd4c043a283b917cd7e4c4f7b97c8acd1e44c25b58d23ae474355990bb24966ed43b96bccdfb17b0ba290b9e8d7d13b923bd5b4c0d1064b,
0xe9cac0a1bd9ba5c769d10043196921ab180a2fb1d383e92f7f758eb4c86dadf8708a630a7e8eacd4dc43c0c2ed22b4f0477e5a75ae45a70747c8221f599fb53ff287d5d2343ee0877637e0edae5f5c37640d1f579e85c16974f560fabda3eb06000fb41dd2caf1d0e064a34813a3cbda687a849f640d3cfa2e95183b4e9da6cd1bc11a1f003bc6771fa5d2848025dc93c0bfc6621d91d20675d1e8d15773774d148be98ce33c0dc36160e50522c1ff88a4f9d5c38288be0a2233e77ca91bdf10a7ffe2e8021b0b0be99cba21e06102ff4b793dd5ad775,
0xbcb6e450af034eb64073aa2d99f62ec381c80a37511ee7421b0b081b5041f53c0e578e579b51ee746d65f561ea,
0x385ed0369686ad06dad2f0bb4d29d5674ae46898349979368d0321544174b7969d45892d2cb32d065facab65dac8562b9eab515ba736e95466030d64b45675d5,
0xb1fa524450b9be06c3d56521d0f51078f72046fbcfc9f795907b23a20e696af72fac86fd791ef368738bc86f91df5fa8d52693b446fda9b438eac9233a9ce06aed73f0d748f2bed492c8fac3a5,
0x11dc0e5d470ee4b10ddd,
0x17ad3dce2c751aebf01f7d7a1ffaa3af5f87c1b3eb99fe,
0xbac77eb01363276,
0xf4f2b0495,
0x4f38c769d12099080facc12598c51289fd3edaecdd01d06b4151b46daeb5ae6c325f83f04d7368d82eb9cbb701fecf325435fd58732062f0c33df7d904ce86ddf9d5ffdd5,
0x56bdaea9b7f01ff2ec36e7a4faaa2f4111d755331802a18d746a7a73ed91c75a1b5e0ec6a7ae6a2c001b5d56d29bbcff52cbf4353f43f820b429b02d13d57910e51bdeb8e5f7917cdf55f7f28e77df86a5d1e6ec8364226b1f668efb1cb7bf0e431b2f7d5a303f49a8f420ff60098d835a5699b7e0963f2df3b978010ee096320f8e7b3ea21b47e21ac7dcc7303fd99149e882c3742fc1da8f960367ab95f2e741635dd5a3,
0x401d57ebacd03bb1baa8e0777ed4e1dfe593bf58eeb51f97edf3cc76570dbbb49e082,
0x39a3bd368fc390efde9b12c70ec87b0d23af3e7b58cfded5d7e395abaff1eeb34758af2b1c395c,
0x52b3633c734775aaa8ef18dae7551bddbfa51bf4ea97b8efcdb7ae68b8e746772b51f308,
0x213933e0eedcc0513da7e9a6e709b73fac2751ad20b3ab26a,
0x1de88a8e3a4bc5c0b44071621ad693b478368c9dc9c5b91938810e51c9590ec5a477ed158dfb0397cbba346bebf6a01fc0546219d40bfbed47a964e935a4e0468d5b80101e6c9ad1e252e1e28744ab7b51811e4866352a302e63c20d1886e80ecf0c383b34f276f5d370834678b1c8783e2fc9e43da7dacaed1b1d39734779f452f177168ea3caa9b84beabf54726ce7f087893480f9327,
0x1d506ac781f511db15c342a6f643ef6c8f2ebb1743043f92a3ccf2437cae5c7216afac89c2771d134a267c7990029e7b4d4fc0f43ff2e3aa3,
0x2884ff45090c75f437afc2208e80467c67bade487a8d2bccf9858147334752f4796a5c73e665f0e897f48e59def9bffce5597fb5800057c9d4d352d216d7e57d5a6000857584e744010a1d86fba20083ae37ad477578de75f68abd68ebf87242d68b6b9d7f4715a571593bc1f80b512fb2d08ce74e56f5dd6f73aa3f2,
0xc0fdf67352e6b13827255430b41e7edc189da9cbebe49b1720e49018770291d4e7eba1f3d5d0f9001a23120dbaac7394af0f1284b1b006f9b24d95010a56a068858f2b19c02aa18ce841ef84cd81e49c61255a3b24a953e5ddd81672564e2324256f0433a1b6e17363711e594ac6293e7e39121a552aded4bd468232c8098e4372bca9752f56ea3c081c05bf6d6752c2d10e432ec3f88794e1bc25281f40fb476543073215d7fbab39,
0x36eddaa79c03ac765a1f83bf9565067e3887e558bbab40334b9a36b0358fc7c2df563a0432ae1615a8e8307d09f216c65e6295f772c2a42b207774ff3446769ffc570c84e33e864f9aab2d347ec57bee563ad3,
0x7e763fb0af9e724ac,
0x29b25a96f3f94e95928f7ff148dfa5329ff68c9d497e1deb177f395,
0xe0c98d636b892e0c6fad6874adf364c5dd4b9923e0893a8b1cff9a8f7e36bf5313a1afbd,
0x6e147b47aec3df9a691dc75931d95,
0x134a869a8ccb29fca9b6fb34c4bed1ddbbe499ffd85fe31e95a8dd3f2b4a4f,
0x6402046d6939b0d6a39a92bb2f68f92f916,
0x547c103ab79b80868afca8aead457cc8af85e2b84ff15a570487d53419da90c6a6b6b683321d5ab58af85e922bdae178af3115d5b56cd427fd9fe13f28ffcc90e13fa8ef5cd755634635595934d1d5a9348eb0108e,
0x3650b1aae55db0f050d0fe0aa581f016c97de3c49a573c3a9f4dc77ceb13a99ca6fe3f15e075cb9a2e57a2705dabf7c07c83906ccc329ca27e89fb4734e54ac27c1659d4e432b1b516619e09568f981bc109ddc3334b1a9a21ac6a1fac6d901cc6c032dcf21bbbb656742f03fade07b0e6c1518d3c604d5070ca9bc0c8d3e6c0537a3d15d15cc80c490b4a7c4359789d216a8c038ebaa4,
0x5d533f95a3825ff53c9be35fe877e29859cd4395fe6a740eedd735c5afacc7bff53da2c43df059d7fc6a66a4c409f3198ae679ccbd5e54e311f2c5d7f3334fc95ea,
0xda8b6922c6bac0533cb31a4164e,
0xf9cae686b692ae5b29aa8fab6521ed64b611d21b46812ab544926b6b69039226681ada3f79fca70cb33eb3e65a4045d51dcc5991209684f05698391d50cd6d73b81da582040e85e4536c275ae85feef42d250a89a49aeb681850be8416d2e53cf430b65b4685ed46b4413a86d5f3fa5f5fe4085978695fe,
0x10eee521cb068489924534450510daf6a0a44c982e3b64911d60477a9b5d9c17035164f2fe9ececbfda07e96c4ca66cb6888e2e4dac899245a36902b58e6476600e5032222c1a1d65fc96d6d4bee20056a3ab5e8760befc9ecc06a5e7f07e055e7b67a7eb6123eae531cc78040164481ce6435beb5d7ec62343f311755a3f68fc8aa38d71cc2d31da2230a479635e8e8b7bbabfe5634ac87b4b1d47cec8751fe48de21f0e57c241b7f1ae77a845471d695a01,
0xbac884c8ad223aa6d2c81a5bd58687bfad7373a34d4d5e4ff4fb93e7c9dcbe9f2f662f1e032183bb93a561344c45e3e3a6949fc9dae199cced24727bc7e87e1a35fda37e216b46aec1a548963,
0x2c2cc57b8f9d7f15ee3d23c77fa2be17b8f48e8ad15d5b780ee7ba4f0b367f9ec1d8773d9667ba2f57a7b68ceb692b21a846ffdbff51dd5fbc31aff55bd5,
0x16df2becf6781f21cc7e9d55c92503f79e1ad391d286776a03ff2fc0fe324fe60e2575de5e3990fcef6681f3b7eaa16875c6a6bdbb20df42f634fd3595fb7f2a81ac7fabeb917ccfcd73a498e98da34e,
0x172f3a076a0147820421f3cef189e71f3eaac7e827cca68e0fa895e4003c02bc1bc9f305691e2dc1df701829931def60706713b0201f3667e,
0xa415213b4293b8294cebce0cbbf9c85177d2143373387124ccc16977979d83599145e641781479dd2ef5c9d288d7af7ae852769b49b143796658ea87059132b97c323e2335e589363c5e5e93619af2ca3c8f8ae5e740e75f5cb4e81c8dc3e9d055186fe51dcbe2fb7a0ee783c7bd,
0x1931dd4c6543b77dacc786d21d650e22efa35d7bdbd741a6d49f3c12a99efecaff1d2f8cbbe536b03093e7a65d52bffb93212b12ec1e4d39072631049884fd4c6629d0931dddc66e3dfce415894122c,
0x171e83dc159dfce056ae5a8ff02cdddfce2a07c107f9d3eabf661484567fe9a47ce66c8e06e9a8f59482577b01b706,
0x1e6f97333a8730a93dc49ad0e869de6a62737a06d038b900cca5c473585739c094209d0f7379d10482cabdd1e0d04fcf18cc7f7398833bc026f3059df9a6c2a0a28ab4db9ac1f9f82eef8419866cc60b71e484fbcef2a0f97236032fad4edfeee52e38bc090d0c055e7055fb4db6fab2cd0335d4d3493904e6d87d092fe69a0d171b8845c8ce0b9ab6ce6cce5feaa73bafd1a79406fb0ca4ef22270a6690b6a313b0e746617ce4ed7766ff37dda0f743304e55fe217f10a6155c502bcd18dd54e6e6e83304d8575541619cd32771720aadfbbdf3914e68ebfa772eff8729f0c5df49f4b5482efe77862fac966e5d99429dbd782892f5c209bdac0c0da648f64de414d8eb7c0e70a70bade536b6afe89dcc7e8689cf3663f4271ea19393bea63eb59b7e8bd5aae6bb210538e68528987db7f514104d1b5dcdb1ae418df95d638a30e7,
0x1539322a60b92f19028285aa4611b90a7b4c886727b1baa0a7b4c3796a506e214ea9e5b9fd04c307e48520a5d050e729b9f575dd6814d158039e9a2a5df30f03d5d741066800bbc49b2ef375c2ae4df657019039d5ddbd9550690b921514da94d1834640c6f65ca82321482c115a3425423e453e24548ce6daea732431a9cdcd82aafe474818141816e893d9ff44852fdfc0a2a0254577027c33682ff0cd955bbfd123e19b5ce83d37f9d984bdfb9c502a9d81f14d929d6666d2a57150c15b5664128cafa968f6650efdbf595d18a23286e9dc53d36b1503b550d042830228c1a230b3e9e49c83197904caf49e8702159d05030ee07c82a334755f3b00557158070c29af80763a414ab745571d61fd5f760bf163fa6b3bd1d9c1dd2382bf30794ab50e250b7b7151b8ba18d0dd34395607a707f2957d5f228fb3b8a3312ad4328ff9ccdf873bf18514f6aae3b43b4d0ed039da3e55a7bef745f237b5ad1cf57d6e4776e8c0f714611ea4f24f26f6ab6f70e1520c514f0cdb1a0a09466c9a35959a39daee26cdddb57e41f5783a3dd021cfd6b1333d37b62c14cd6b5a1cf4d922a0823375beae05adf57e233d6d809d69c76330e3dcb5790d2d5b5b6cffcf30a771e609a07394eef57b8437298f32ac335e7734df64c3c2bd5fab8ac2eb439c72515de28227216776605b5c08cec41cec0daf1866fb5e045598bb1ba9e3395dd5dd3a450ba2e194239d9d9d9181419c21dec6d430a28e1828711b231ca371436ff2a731b72fc7fa93b1bce1b77e79d9af24f23fefd38e3e36f7ea37eaeea3815d68181f0220b31482,
0x9a9c5cf2e1629921df83e300e473b50206e301d052727c9a467ff2901d79ed604aa87b32a0549e8579e091f051e71e5982a0700540967f8971d2d051854730e872383ab6851f07f1dc83bee4455c739fbcbfd46d05b2fda579e1f88d8956f1b26503a90971f0cccd782695643ea79def2d13beb4d82c6e852f7496abe84d2c190ff554ddbcea650d7deaaca396f22efa76404e7bfe0c8a1e47ccd435f7c4f2d523547fa6820a,
0x3371a699595e581c8f38a3acb428ed2b06ddcb399c1015da78b4816f610f994671e3671b5f9d4c820ad2d06782b2a4b69815ae797eb28e2138d818ad8c5a66f4dd9bdeb8d088215ddc6c09ebce2cc5c590df81503b138f1a8d9af2af63c69c592a32df8694a0dd4b027e6704fc2ee24295bbc38f1575678acf0929b8dc166ac2e7e94d325acccaf75ae94f8d8da78148ab2a7c7c7c38951db2082e9efe74e044f7df124e3e4e25bb1f2bf5a566764,
0x6f6e879c8f71fd59120921ae7cfc53ec6f7b6cd29ef7863d36daab5191ec791a0f43be777237ec828e3bb37e8129cae994c14c9a2e97f2a68cf9647d2ef19130f6ff23556b6d27d34328f23acd0f4bdab51b581a0c52b899ce04d4f15c5089dd36b03f4d2ec2f05d305e8fd1250fa5c45faa18bbfd2fb5e375b772fd293d2f7e89b9650b78e969fffe82f14a46064978a8a515133628a5a4bbc750c3e4525f8af2fd4d03b59cca4e28f031504fbb2b43fd70a3b47da72bf7150ab3890415f65d7aff3907079b6da49362c39057020ac7215d0473822af2813ca089349fd5cc9c2766db1c8abf8d2156094dafd6564e6ee7e2df439067c9bbce9b815ca6fce28a,
0x16f47a8ee41ecd6be104cdf2bedcca09bcecc14c0f8467ce271867c5241c33ef41206d33be853c58c873c5705b8,
0x51e3e5d8673c5673d9cf4bcaca7bf2ea2e2e92375799edbb9c669e99ea87f6e5b29138ca346f9757595e8e47214395459bab3ba2e7c1460134518ce28fc38dc7470051451ee535e6e0137bf4a19b6cac0905f0882fb64a36566cf28c5bfb1bb6551bd987462024e54626e747d79c054caee6991d45770946a36542a2e7ba25d9af003ad795aa2bb4de960f35391f8b9c384e66dcdae4dcc1eec2b193729b39d15d740805b5a670a8b929dad9abb6be8692a54ba84bfa58fa34f8f4fd6a81025dd3c432c7485ca46928a9a281b979e48293d33af3c576a73953e5f4a94e09f5d9e4f47a92e7739d3ebb3f25090cdfa3fbd37cede1858e139d48fec2766504de8a8eecea60299c4560f2f22e0b7157802bcb44713bb366ecec280b7ecf6a14619b6af891c5fe0f27d7824dba0ab29993420c0157dde9faf38c5ee209a483a0ab6f605d9944e1c0f5725126726745c0feb03329d6ce04fad201677ebfb7a402c081f8bfebc9f993ede81a47d7e2e16e2ae479be70140e768bc146f02fd7dee440c0c8a37c51abfc1cf4a6f2749b7a2ccc6d9d4129ddb9a9,
0x2859ddc7729bba9b6a51f07e4dcb4c9ee67715d5171e37c6e27aa1f25ed9e6c422f291046badd57942e1031624d30690c9d4ca3291946d3b0bdc7519ccc9c1219c2c75e7ecc85b8a4d8d063effc9391946e1a244e3cb8e76e78d89441340868f5e47903919493755fc38c8e04d105f3b9ccb1dede6644f246e3a0f73d33037166c8d5326914a3415494726e49975c7b9ebc64d4f82eb092f1219ba2aa755f4ddc755ccd9e233faeee7f6323123bfda853e0699bb8d864e,
0x7b27111cbfd171b7947dd79134a9ebc08b4e50e56fba4d9a78cec9fdc09b15c83b76e9fff8032b0518964780d6dad9940a67c543fe0ae41e59d00f79e24634d07b802a827a8cf2cef1e49ef979347f7b38f88b7de9060a55e32387a0f39c54e1d097644cd2d8d794f8a185381537f5c94f796a1e52d9f2f22912e076bf492c81595532ebd52d0e5fbaba5f7e7c8b5385299ccf747be829dcefd64117b5fae7507238a6274caf3af49a22b3ab394711fdf920e414b4bd67ecdfc14fda947e5a6aa9327a14f4f733a3fba23d55f8a0021e9e8a3137dc2015963840fc922ebb052420f5ddc2e7645b3c5bcee14848ef9615c92bb0548d3d163cb9dac40eb283f1ceb3b9ca516f05e682e9225e3ef889d42f125e44ed8e26120a3e20f948ac00fd05e7faf99f380c5c800f93b95cec9b8f7c07b11f958dbf024d9b782bb15fc9209a91dd1f7639ac75bd3b9be90449e52076adc0cff0f4c89f0edae0cf4672cf8b6b419ebb76d4bd6a42c2897807d85ab0e2fa99b6e782b53626b848fa6ce2aee26f758c2e099bc28fb88fb1a1ff55afcbe06e799b6e7f95c62b43c0097d9f55360d9b7d6e4edc682474240c7df3b9d16a094a6,
0x748d3beb417e2c026e870fd6d8e1fe1f86dffc0cda8cc60d892414e2310341d892492562b24ac49b31c45206f10523871c3087df71f04a086cb1d6ee3ba4d35123bdecbed89e9442e24e41ce70e45e3dee393d28c4bada0bf6492c24142e281eb79eff1829038563ada0a1466c6d7aa51c67aa5185795e2aa941907c5fd1ca941907c563fde04c27712909b81c270f85643ccd0ccf7e2cef2b102259ee9d852405d5e36c66bd7ea99dc04a3339f5a44cbc618faf33212362946484cc854c1483999b47c796bf41b8067990e49b92e14d8563f5d30dbe185f9900a0e49e3e14d85f84eed455a0c9367eb7c7d682f836f386dfe40f70db1b7dc6cf7c28dd26cf4c946e9575042d66a036fb9734ce9fd7b528c2dfac17b5356ccaebeb356cd4cb9daad42d0b73b6acc6928fda9a7d2834186e3d04134a8917adac508a00e1d379232371c0972cd71d05fc154f54ee0430b840060b91880c82f88aa7367c86a28f4f6e1380b027587171f3ae3d0e760b6ab2ced428f4f6d4c34221c6a50890145304ec0e1584142038373c786a1170a32804543018638240c41a084523151538065775b5145c1fa298216f6b61c5c49983daf05f10ebe2c16580002c3c4078d950e2faf281fa74e074ae713e5f4f5e94d7f4aa124c6a791dbdc441824b32baf1c4d32e4cdcac16024a50224438920b2a4fbf05e2aee0d02328d30bb826240c4c3152341336715676824c0e824b35530da9a5d6d5f89babc60092bb4d89a050867502a66f2a6738d36af2d72f1b0ee2a5758625cb89d40143b078c415104146523184d86252a25319690db594e7aa1e7b294cbc762073d8641eef26c6cf24f4a7140c90a5f266c0b671507528df1489e8df17829463371093665335cb41e20c4f6e5bcb6f7b9507f5fd1f9ea868c9c59d0b92488a184133d50d1a198672e608928d9da1d050e1a313a319d06d059cf492d98260a192543ce2aee7776cb024c9646038919ee45e3119ec6d91905580c38a6c4a8b364636895d529444b730646629a4287c49401478930ce886cb73c4a4788d5847fc46ae83d3661e3a6c0e14b6be104d1236611448a51ef3b255c91ab01abee6c21c36a6ac86ab78ed6f15d837de609ab5270924a469bf2337e46ac010cee9b357246ae4beb5599b10d905782a1e433a66f45e40a66ce9b1161c50d5722eb79ffca219a302611441,
0x3cca337a19b433376a6859bcafe9b49b9091778566f169b60a93366866d5dee295b77e160e466e57d0526466f2d081f060a7b3e84841ea493503a0830266d4ac04dd9a02e34e1e99b01722ff469c4dd08a7da4cd99bb4e1bec1e9e53f5f1a7136c2bab883fd7c635d9069f06d241bab97347fc5088b20d3b04184825b3b4e7b66c08d3f90cbe44ef8917c469ca6742413668cbc082507214b8e70cbc0d9be543b94334fc0958b342434244984d3f1e5a1887e6284244367f8a109c5426cf8923633d50f45f3deebe6103918968723a2fa19030a1e8643b8a33c94659fe450bb8d0c27afc9edd481473962cd6cd72eac9e76470ca19a67686b851d56a53d4674e868c51d9aa1e7ae98b4a32a4e38f43f16946e9fcedd3848d2c5d4c1a58baf7042042eb90ab91c10719da92192ea6963c04f0aafe1fa55f43f2ae68e9464160ccaaf0c4218a153854fd7bbfad12af91e51468c55bae53d3dc9df4e9dd7ce12ff734cd342e2ff7557ba5629c5212cd16a0b058f7672abd62cd16b3292092a68f52d668f7ba82060f58b0fa557ac7408b4078cd94e0229642c,
0x52eeace0738b2eb96fb55281a0ef9e158eec99df516f021233757e7828459aee9b981a8466df3a6feaaef6a02db327fce11,
0x166994904f624198b1f8873b57abacf05f3e6826b3a198898140ddb552ee735058aec1c9e0538506e59827cdc14080a3e7d5ed607f22a2ab9c567b5877eb37c71f16a926a877eb3b10efb57bbdb64812e6adab6ada0efb57bb736d106db68a414cd93c31787fd6f8cf87f028353fda84eb7825040f9ae6cc7bb2de3325997521f882faf24ab409e90702c5e6c090731ef79ee09ccb17528e3214e6945a87a82eb96e41e7bfc6b3f34129ee5996732fd5fc4b3cf70e70f4b3db58df520f73df239ae9fe7bb9b602998a304f9629c58657ecdb5f8e7ba7bf2e46e9fc9b8f64b3da7bf27e481251947249edd3f4f704b9698ad20e0dcb3f560952ccdb5cd81ce,
0x537062d8c72c053675a51d0c67ba3d72f9744a3cc8cc90e38b377299bfd8f3324518e5814d8939fa98a7ab66faed42467eb636ae2c49276d7d5c67e8205208470c593ad92c903aed892621c7d7faf6bb57051fd81cc91c518e6723b7083933a33e2ea135233056ccb74138ec5deca3ce8cbeb28fc276479233def536123faa74b3b23e33915323e57f4dfeabfcea67cc1c15466d2c77518bff1df67f4a07e98924675323651753fb3e46ff049194e2756bc2d9c708393653989d15714f20f22563291e587314fa0ff41fd47a41e6272563213e92706a5271eafad08f96c81d35f2d6ea2cb8a7f00e781f5714f6c53629f81b53853d04c3e64c3853c832b7c975b83190a78fbd4fc1b229ed4e118be9ad62ae657d16b7a9e33ecff0757628a7c8bfcc177ea7d1f0d491a82464f345f834ff6176b5f9d4828edec64a64e,
0xdc4d74f4cd8e727819a3db08d7178fe88495c7d9a53f6cfab1819dad6e3c990927051c00d8d1fa6d4a23e45e36c70a5c9903c54a0945ac915bd820d4ced6b71d57dc92d37b8c4d97152b1712122b2dc332094c991f7bd4b679565d31a336479138f41b5bf5665ee47bff6e04a3d347b1edb3e41c6b78f7f2255b3000035bc8bf4af67db3c7b5533138ce,
0x2d0d5b27929416f5581,
0x321a6ebe5c4fe,
0x205b2d3e8fcb7d0e0a4ef70fbd2baa22c6f60a65a4aed12fbc325cb,
0x3660796eeee5c8b4e575ddf734c6c4c63713a505a26c42b1b39018dea91ccb1ba181a2ec6a9b7da8a1e66f94df098d7081ba,
0x65bd55053a33f8d1467f16132d0fb93865a60cb274f9f6814e14f9dd2cc89df8d6b80fe9906f45c5,
0xbd617f283584a3b6764ce,
0x162830359ddbd480b3ce98b8b8d40d27ad42b072343ae5bb0bc6ac9030a2813489a2fa2e806b15f64fdff75a1aab,
0x48f75cec9c5ec5579155e730b4ea64485bc0ed378d0732675ecc2854e50eeaf3ab51d3bdb621587438cc77432748acdd0ba99ce8a0081b52f3b30a774f20a782e728ecefde2de6a3a080294ea7670dd44aecd39d1c9e14fa9ce4a6a774c90e50faa55e0,
0x649d09ec469cb622392019487697ef2d040d22685b2c8c9b2d4d4de5eed275def4b3a0ac9c8fd75a5,
0x123a14b0b3a6ffe5e390b72ecae8332aff8dfc47f8a9dd4f2dcb4de1c5aea1d90700bb234bc50f315594,
0x3ab8b49f1a8a1e86a9395b7906a9359ea00f9a64bf58fa2c377ebc693c55059bcf4f8fc35b65d86cd1e5a87637a4e1bf0dcabed95d644e,
0xd838f877e3c0bee59f33e7103965d3bec0e9fb1039b0a7544b4c871b429cd12f8e379ae7f7981702f27965a1d32,
0x21df5901bc57df0d2e0d9d5b6e0eb63d7a8d5cfdbc41d729fb877e3cb1c7e0ebc607cbdea0772a08770f2e0ea8741df6a76d872fee9fac1d7bc29d1ac294,
0x34be34acf9f090962c09777c3b4ae58e3f874b0fdf8b47e12d3efe8d5a8cfb93755ae41da57f163503def97a3f8d507e26445e10eef14,
0x2087304e5562e5a297ee573e77fcf5a59f9b03e9e,
0x3edeb144aab0e797c0cabf2a27e5ff2f5c7c40ed9f97987b9525c08714cec90219e724f97fb205c6cf9686da6db69da7699724e3d62054f935d0167a7c6bec9af09e6c9ad126cf4fa0619cd67c599fbf8f54fc82b3297d699f7ba7ed72d3bedcbf64c8c543279a8232eecedf0fe0cedaa21e6e8cc21b988c5f535759c83410bc807b921aa4009ae5021f61e417d793b7e53aa2774b0e4d5fb9ea58723c43e6bf1a0e5e9eb25fb2417dcb4400c73f1d325a73b3117ded60328e2ff5b5ea7a1c987fdcbeca406351082e5e4d3b8f2f8f8357934a4edbcda434dfacc03bcce5f187f7d7989389af0e7ce67cedc33ecd3b0cdeb99ca76d0,
0x227cb7ac077980dea197ddae9580f28181801a48811f406407806903b63ba3ef68905d900efbe5fcb0e1ce0527be527f8e01fcbd1ba89f2da8fd83bf727df2cfd83bf7265e28e403024535bd74761fbe2908e68f8e1904f954c69bbd0fafa4f810c8908e60dcff04b55188ef54d636a6bf63e8852fbb335e8bd726f247916e32c9906dc99acf96a9ad7dc8bc9146c51fb19ea064c11323e7e3f08fc7aae71238a28b8e68e0e45c082ec917c1c8bc4d0fe4d1f9dcdf3837efc28a20bad2a7c87c82be60fb9452bf7706cca24d827e3f6eb05a3d9e2f0194d0b2e6b412e066beac17a9c65bc58104bf172ee2c397a8134717af66f3ca0b31478b4d6715ce881d85978c9987acb7910dd00c9038a4375a3e390e8f25aee51b5c12303cd785ec948732782099371ccffbbff7800a47809433b2d34cee81cb77f502c04b591a07204a05bb3828a057c01f8b4129d42d0d34e0c07e851d0d390a40ba14b0fc3ba4fda8682514535f4109601e0f320c886363de3fa74300c25fa7f9100fc1acc8be913ccef6762410cefdb3c21eb320cbd89243d57dd953588e6f57ec81794f6bcd0c505edd9ea,
0xfd83f588fc25fc710e2cc18e6d2e2234245e6f5b916b46c1aea60f5322f8bc116096391183211deafa020aea7bab04f4890a432c428b453d88544733c65f9771167e26c1d57e0ee5eb0d474a325130e11c0d46e24c8ea26c9c861ef580dbdf8b5a41c081c69131ada6edf36086f9635c0701f3066decf349b668d287682e50972239bcff7464505c1decee1,
0x44eedefc5cbe88fbefc49a38f1abedbbb8a7d17b36874090e2be7307616f9eb27a602e6d96dc7ee3e06214db7f4e65c97ff2165d524adbcb6498a4b75d5f17a2c636bb5977bae6baf8f3846c39689d872d78dbc9c2b61dea,
0x24bea8b2d5fbea53a969f8d3ebf459e0e4765e96bd991c183b78b5e0feb201bf45991d40eb3b2252f305eb1245b301c87216ca420fc90ec8a432b961d5128768e43a2207bc1a9640e415247359dbbcb861edd6514f6d87764ed16b48982f1b77d6bd1f24753f09a27e7a28fe1373b576aed699321e58ed0ee6fe1a9ce76a819ae5a4db38f8b521f9bcbd5fc03f1db282d950d2ab4342d0afc6b499eef7ee8428be7a94,
0x4e6682d4277ccb3656b21a5a906e9a8a213d9373c67fcb1aff3cb757411b54e4edfb7316227ad393739a161616227a13b7337616eb47c16e49a9ae0ce5e883969014ecc5acac3a27,
0x35793c3ad408d5909cf873c71712e04dcdd397cff12e11f09c09d16b12f22e698ed8b1f423f9bee48bd8b9f5d2fbdb7221e442ca3b06fc0cf37aa5fe6eddbde1e7dbc1136deaf9136818fa2383bc7ac808c878b1e7e1e24fac1ba29b1023f0601ff8789e93ce70f1e8091d9a6c80412879ea79bf6412f74023e4af73d2e2d4b5f0b04bc1f4eede9c9c83784b3e097ede9dc21d201253e5520de21fd37a7379b9b879a869a99a486a0704bc09d0011f4b806f028977ad4cd2c59ab9f7440ba037c872c15a6ab1739a20155960bd3a50b56e3a50dd01349534e49b6fec4144aa62557168864741e6c98063e5d7080f364d70f26b3a074301c8863b1e678b852799a7340f8b5c5cd1024abaf16515d50dcad95c09669c0d9529cfb3c700e07ca79096e990d2f1d4381957e54fe828693ca900650a9f34de6f272d93cb64f8edc039d78fba2b9c57ca47add68807e2ef9a7738f44034983a3c54964c9de3510cd72bf5a90780ee03516578d574a32cf550a33cc1df75c550d4fef7147440b273c914b7ef5514efa77d8b482cdef64fa18b3a38b6f7e2e3b720ae88848b513d8d33e94,
0x169aaeb03e89ad4b2d6dbcb4f0b2d252e1e43af241a968f2b924833939be024a906a2100f9b7bcb02a4912970f241c90672a442900a44048347df0d59361b95925347cdffcb5f42678416883f1c437269eac9274a0fb23658ecfbc9ee318eb8c67ee0cc387e2a30f564537afa6b71ea2cd5bd2cf95223770fc46f7196be7cf77d6d77225e6e5d6c6d6260f71ebef575eec98254fb88fbe15275eb3e8d658c7fd71aa73bc690d,
0x2ed075eb1841485796f06232d68f88fbf1365a26bd2f32b50a5376c894a1447fe98649175fac2031d905306426bb4a4411759b7a6e044c2c9200909215e0429b691e460df645e6f6e5ab42dbc26c47bb7042b18eb596d0e8ebccf0ad7b7083a683bbaa5f2d12b04de5b52f9acb65ab3bb21fbf8e26d23e0e5b1099e05f0ae732b75de244b4a9a0761d29eae064c17aaebce5a80f579c95b2ded76f93fdafa6bd5dcaedbaa249c5bee295a7dc58902eef968372b6b25b26bbc49a0e89faf2c6ae682caba5aca2a137e5f9bd5e8613e6b3f5f04bce65ea1d2a65f79acd1f57004287a32a65f0402d09b91f61a1dd51163cb9c8080c8e47cf22690b0ba5aa250d431026ef3e87a194bc1df94859559458558432391ff63e4131125b2d,
0x10b070ad5a001ad2876f69b5a09946b6d3293c90f3a2f379f57490401bdb7900c09ce4757cebc3a22545b7968a001910f33491fbee97cd730665312841dbda268050e4362f3541cb1319126afb00765066f6138c6314d94e2309b53a67152f933e071c1d300f5c1c6600329adca9add723045f63bc99d29c5d49dc1c10e513e8d67d5043fd8eca7821dfcf578fe8e31574d5b894d3ebd66947f61bef484a24e0bb7b9eaebf5237899ded60e10b51fb5354267856e3838cc2a175d04cf83189e924a9dd81342032f53569d0c4884234a8b4f126910a1821507ae4166a96616981433934a01180cb7c52f8332a402101abec1e4a0f41922f909e9ed6ac2280ef07609af8ab837193837a28f960f918f622462155b7cf06c0408f0781d52310a44e6f9ab6c2248afbd568009ca54074246f8939209008c8a8e8c1852d43d1f0614b10a89a4aa096219a7ac64140b951391216ac20241cc357ce258286f6c8909ba8281bd3775db0fbda05a967b493768189f2e12d20167a90f17bd8083cbe540432335893ca8a09cc6b2d8efe6c216b0e46589384d69e7a3a0a8e0fd7d870209e27cdf8267924a87bb7a3dd1246395a83006622071500c744eedb0c6b74008c4927ad44ec3c1758322e9c94503d56addfa195bc951013f7c80aa2289667391820b29c874e6fb7a807b87484a40007bf07837904fb8301e27069bf8301ce672830783227c0793264c0e9483da6893399a40b52323a6fe074a40b5bca283dacb34203b07b4d1abc4a52d4923ea0b449a47d1f7131147da466b2904a30dcbe6ed165042f9bcbb485079a85daa08505ddff5fe57b5bdeeee83033af7ac3b6af9cc36b3dcdef5187409cd65eb7af890d81b2f6e2c36f9683a046a19a5587997449417d04890fb2d0d702085a1c41f03346ae19ed5ea19df21353d4b14b1b922b87ccb14,
0x613890b108c7077f29f7d9365efd84f8389f2cee7acb63627c9b4007428e7af07925984e6f4d38be0ed3a12cf9f64a298d69ce5c5aa78d39a67abd2159b22e3ac09f84fdca9a16d6992b831f4f0815707b9dcf51f721c7953962f8dfc6f96203eb8b629ee0cf3ab35b584e70f1139dff7af1729b57a90ed4c3c3b3d06e22c18b38be0eed7a83bad65119e73cec590a0b9358ed29effcf879b8ba7786be4484e86b38c9d0b17dedd1c7c3e1db5e44877b43046a6e80b16e2b7ab969a6687acf2d5f07355ab51780bdf79ad77435cd13c3db9eca383019e6e945eba1dc425ce74289e6860afb29a304cab1f6422c9ce4a0b1767eeeffdeb958e400fbc7767f75196cff45e4035355223f8232df566b0f633d71ddab4291eab8f996,
0x23d8f6edbe0f77cf1d36b67e7f9c6,
0x7c76ae1490290c506426899944b1482c5159e62652747db8e24f8acc407d81215c771b072265f10c56205709e54e3ed3bf781399fca56852dc0b79a310ad94d8fb6a50ed,
0x238bb8b1bb0af7bcca9fe3aa68fb22c720645cd2a0b06729e38a6e53f4d30f1eb1bd94471275e989b0c3866f9e2794fec5349d7a4d7d6fb12914ba953f1338ec441bd106a52441c6753dafd701b645e6b8e7a475b0dd9363af516be,
0x58866a21093a2c022d81e449d89decb63bf237b93adf1f6f9adf73bd7b6c1a9133f7d49a59ee0a704b7ef4f9bdeb7967e64c3d4924,
0x348d31353baf808c8a40c8f1504cbd35207bb27b1a76bb5c86af6a6acd37ca495c4cb2bb912a3cfcd9f4aed4d9fdeee0b7c4806e4fddb59c8067ce4f7ceac05e2cc9,
0x1820502c992be013e7cdf2d0b5a4e525a447b9bc683ddcdf81f92a52d7ced9f329af6,
0x2326f3e8f92eb99b3432975cdb1ef68e748bace2f644f8bd913e28fe093380d9bcb41d0af0615fb488c76c4891b03b63d1babae8fa3ed91f16b57e93a3947efb04a3f930723e1d4451f960c867dab3236754d69614bdea969a32deea4ae421c779272737b2d7510b77c38923422f046845948116ba327f7cbdc4cf3f029cb4345edd19313ee4d19350d6e5bbfb803fef5de96cccb5f31445e47f83c77c47f98b99be2daef71e0ad72197b0672d6c,
0x859bee9132843a686bf17a3c1de8f84f8ba6b6426934d6c214aa25ab610d164b4c852893c1bbb00ca6d4a00601e1783003369ce46a72eee1360ddde9a199ce4eac1838324b307901668f16d34a3514166a536fa24b509478c85f342e240a6147a515296417a946c4a8d6246bd4f9e0357d7ed8c3ab992bc0fb226696608e648cb24c87c42c37a65acb3684df5fcb0d71400c9964caccba1602cb996075714084c00c99704891b2eb494d24872d0d427c50ea4ffb60e914534cb824d4397895c51b1074a8aea468aea0721960d366a87069b3405d000286a6e05a427cc44a7f25fb0a1745805b43e2e940c8a578aa382fc88034b434a1b50d543914a8135c58184eea45054d44d68696a44cb3004ca65e9b2522b502358032505839ea49320085c8bc723dd4442a52deddafb96486b6af23431cd803b6596e550ffba3ff0d2860236f4d96216c6e7ee7c3437aa9aa6c06d9dcc5bd8b1f2dd5dce58386b66c73f54ee6f554da7c53f1abd65869b9b3a8cb4d0cd0bc4ad4441,
0x1d3186a4cc7763452fa88639306730d86b93b04869f9c7c5c8750e893456d9310ada40ebadcaa8d145a00f93b801a7bc968fc779a4da43d9f234f90e0eeaaaf1695df385dc16aaf559201de6621dd5c5027ef64bacc9fb8d6621c19324a827e211cca63f1217a60677a63f1b0e46eb9b30f81282e59196f29c695f29a28a8b5725d58d4b00d866ef32cbf9295a574a9bbc9a4fa0d862c6ce51a9150f1dcd7c78a01fe2b948644046be2c98659364fb6960c4,
0x1ed719677dfcefa585bddf7ebe9c7a240ad5a1ce,
0x3154543609550ed2816b496885cb317f2079bdbda6904a5e850e6d2602cb52d356972ef2246963eef8b227bc6d90db27b4262c91030588d50223b735c0e8644d94d689b4da725d04810f64972d91c945fa646bc278b40f9535a4b2249701c08d153c0e666b80c84dbeaf2136cb4cb0eee997dd694d7ddceff3265e64db41c03c685912811dbe9b603fe5df6440eaf2192fdf968072899a84af3ff5f90fcb350226927924f4251344e4609ad833484d0513b1bd831a224746a85e461c1b0741e83fdabf51672cb4941c42faa5ab30ef6a173582f2f4942c6a87678396797fd41dd6945ec9cab3bf7836cbb22dd4fdbd6916eabe,
0xb4c8be0e8533f0bdc3469d5b4f0700e7964c169c4337eed8c6870fa2dfe148869ddfc1bf7d7a8cde24356bd456cbdf57ebc433728016144760714f80b79eb7572e6cf23b03bb8cdf3374e807619bfd5d38b9089eb7d0c0eb4e4be2f6e8bd2f5bb5329f19692f551bbc3c60d14bfa7ab6b52fdf6ec2dd2fb2902e5c9916911e9c36a2c9920586c0ac8038b258b92e9b2e80456efa050545d11409c8d4a9f4a02db58b2afe4ba1b79ad1b222d0ecc11a1cf34d0e798466ac382fe951bff89fd2b23b1b569366f2436dec1974da9de01f63d7eaa238ec01987807f809fd49f91f556b7e0c712757658a2cfd93b238e4edef2d80aa02cbc03bf43de07e07bf23a393f53143b7af9d2462507b4a677b7b29ee9bcd916c271a7f85b5c3a2dfa643859b5ebd4ce8622ceb54b665cdfa1b6be40e11361ab67534a9dedaee994fc66963b4cd7ba4fe04a287999ae4d95d3a757f2911328285e4c608dd6c62323dead7a611ffde22acd869a29d025203f2487ced11ab48e58b4386fd878d7a6d375cc9dc5429120a3bc1ed91bde0b3782a3b0d6421dc5f6916d9b4c6d0e513662da7693e62c8b0f662ce3c6df23489691ac8837dfd69f28a057527517f69d1fb700665968460864064c60b48b38cd460e53adeff862f13142a54b677eae88da983952d33cbf230471b54fcf4e429ffc8a76f24626718c74888cd4d43fe9e8fda16ff6d27c2ddf0ad88ec55692ca58b0599355ea0eaaf159355010a1d69eac8c5be,
0x180c011178d9e75b764930d816c6caab93530ebe64ad0d3072cc1b47cb3e76ac1d97578bf1fc3baa26076cb17c12d92443719fc8adbe10dc8606b694ef30fc4fec984c0de4ad91f79784c3dc9bdd9bb9489b4b39bf2f709c36d1b306c40ad2e5026ce96c6d39368058363a4e4d91123b1bae64181f8ee88645936af82ff1be0bf65a1f32d676c6cac96da0b1bda425131c8822eac11a940e,
0x5d5d66564f25731cdf98a1f9b62592d21f8a45e294e2f1b4522ec4a1c6538d9134ac728148690258c53e895964e4e468769dbbd034492cb24606b14615df6f2d07064f8ed0e5a9af6857d52334a2341ca30ad44ad510c864add0c3bd9432b433c591c11ac49151c913228c4b0d23d46a2c437d9ac99c877b8dbe4d70ac59fc471d73eb57fccffc923c2b88e6399f98d8c59fe5add8ceb52b4392397e24bac0e48e439,
0xc0e1eef843f2f8a3cbe69e5e7c35368c79b468a7168381bf0603797c2bb67d00df41c337506f0ce09aba40c80606ff4c1a0f9039e5f49bef8d6de1bf8e839a7a44a4b9beca896ac96be3f8e4433e8455a90ed9a4d2669ebcca29240bdfa4890d25b33503e8a945f1ccbf8ec3d0d07799d21f8e4445b2cefa7f514f7bc6af2382fc090c6bf4cf635fe9121e6963b65bd058864475dcb8aa279c96bd1463bfe3e69adaf3733ec1fd283925eacefb14c1,
0x74752ed40e21600f9e4c2e8a470696627eec2931628b87bc287b2b719b0c39f300a3d09bc9ee97ba5c1,
0x185c8b9927481ae5ae772f873b87443d61723c67388bd78bc629b98399a65f51232337eb7ada3fc23f0eb3ace2dad6cadafcca11966f2f86941d1e,
0x5edf52b8f1626561498ad479ff4f65e0d45d6a09ccf8a60f28b9496322ce0f4b052047598506830379a5a2d97a11e17581aeda5c111,
0x1a0d5fe85c7bd05133b069aef98773d1514c854530a0b47f37e7838ef5b577b0c6,
0x184fb184f5e6bd0c72a83d26bc2427a25b8890614ed61e6e30f694135c68f3889b4ae69ac8afaf9722df9a3c0cb5a082004d80b3e306498e42a79f019cd5a0a7c297996708a2881664112b565e0df2ca2d59ddb6e2260ec18e5689344852408d24673411e0827055519cd0273db908d83850464373f8f9e1e41cd8a08c7983a0a049d062a184a52ce32810307f367823208100f45b24c9308f322bea8afe5585204198f52994f5dd9062f58a2aee29b5faa031c20acc4ca2b53a51bf431420af36bda0fc40f917d8f2e411e633daedba0e28675504e55fe2e3a7d2f40f59fd671d3297f574d038cb40f1afa077c8a44d00a06f9b2d053ce8980d45ff07aa823,
0x593b46d0378071988d26c4972c0ed46a472b2e92fe1a8d4bcbd3a06f8cd101f06d7a54e29c1566b40dc66b0ceb443aa638599506e59960bb8ab5b2af1b74457f7666bca7a2cf40a7f458152af957f63f3f96eb7732d9ae7abd957554b7e3d5499d1ec077f5dd693594ece670467d6f677349b67e0f6bb19b3bea473499d75d9cd7dfd7bb0a0dd9145415b55afd7ed0b7ecc0de59d1576a2f3df5f0f6a06ffaea5d306d31815b934da856e693fe82c8b6c1927e21f521919e88e493f68fb52cd07510faeee2782a85faabee804a0fbf8b23bfd49d5f3eb04c3ec7fd55f60ddd1377c52e212f97fe2363063906337af6fba3d83acd57e06307a1ef826eceee6bd6b403f6f1d2b5ff9adad1159f9796c1c1c6f830241cc0bf0f5502d05f6735b75f7879da017b434766868fd989f3b67d80dd85e0d8bf8dbd8b9b727be3deb9f6287c23a4d4dfa34b105a6b26b491d08d1a3e306686ec2bd66be8f1255f05b8d019c66804e834d55c53f611989bd68e14020cd3288853ca52702aa737ac56d57b01d4a78577a155cc7ec576759cd1aceefd0418d8a4ff439a5a2939565ef1b8608bcaa980553256bbefe9a864cbbc672345ee57b9572ad41665598bf51d143671bf675b85aaeed2a3746e83f19a505b5e4d41097176ebdadf64fd53a2026bbd6975dff72af760b476ddf58e415d6a1146617b88b3c5ea66c3fd1528b75180116ea55e0ee686f49b63a29b04c11b45bef40c3c93efbce0e4d5ed8bcf79814d35788bd79f03ed8a143c3749ff290b14caa1fba7efe388bff8f62fe5ddd103fec753720fe1b5f6f8059755f047ec55f14069e,
0xefacc8e319bedb515af60e44a4e0b520416abaa6abb25996c02db6e1dee4739ac9b04166b8ad4c4492d8381df552440d0a03b0760f15b971e0f49e0e4f4127ee953d2954a54bee03fd7bb71e0f83bbe82a0bdd5297b97abce03926a54d6b9f6f24d8da9b0400f4ab1e0cc72a8b30ef4b83020782ec877a57ea37eee0fd64,
0x1f4ef4429293fc5b9cb2ad458b0a447268f7f1bc6d64b15b2c2cb5b4882426fd938d60b6c57d94d77eaddc472b4e2e22bb5fb16b7e9ce1a66b169ccb428cdf74f71f0d370534d6784333ee94da047c41ef6af4f96afe845bd64fe116f56ac73c6fe0f10c763d3cfe1bc77a47c86fb8d12348a32ca7f8999a03bf5d28359be50bd2b659e9cb332032c16c370194bf33e3735893e59527d39b3d3d60b24e1,
0x154e052dbe5f5f539aef4ee6d5c789d7fa7bba72bcebea6dbf515c6ff93690af761e7ef3ac2bd87ad6f3fc79ada754d7e15aebe2c7ca651474f1baf06b17907ef2e6d21b568ddb7b5e37eef8dd321ccef7947dc422048c5e526704dd79adf1cb5bfdd46fbca4c2bf277c6fdd46fc875f49ca4f1bc4ecbadf78e5705dfb6f4321557f93cf11c897d733e37db76d5cf4bcdb78af94a077cfd1add65be78f478f621716df8e4706b59f7cec5a5858c3c7ebd185f6be11e57f993e5212fda4e22676e35bb4969239fae5a3d60ca78c556edc7bbeda9ad83be34b826b899f74514,
0x770b195e909fbb55c4b2eabb15a772c70a5f762c1662213be76d88b1eeee6e7596e7632347ce6594add05ae40c16afb6e775fdb5d0db9d54338683226a16d94da2dafdbcfc17b6f96bdff55ac1e1,
0x36b45df71e069e11aad4330e0c59f42cdf7a1046c40691b8213d213c61e48c3a91030eb9b9b9900d12781dcf3a735d357f356e3830fb6907cdf7147b55ea726a552a4d5e7a3c76eabd2a9733daa9ccf432fa33c16ad4ba011ab28e83cf055dd54f3aad49a556ab46ea720135591e28dcce1a1abb2dc70b4e9a920b9aac08f1cab2d57991f3e98c1196679f06d5aefe8719ab74d77c8c1f0208c2dfbb7168071146add1bddab7183eddd9ec88740029c5e0b004c153440b23cc4101e6e923bb89ee83cefbd1fd9011652c80b52c79592c8b55679bfbbee2df55593102d59dcb0d58ecf35dd4abb6ad4cb6ba3db9a8d55597678a5a9d48f0b0b6e6a7511b835319aa69a3c2c622b51eb89e3ce33fad4540cff0e54d7a7c0a303eba450b38c978a1b9464fc740a9f75329ea9782ef95cfb3ead4a9fcecf3d4e7729ea8e8b1f29ea8b1dfdf93776611847e426f53d05d94d1136feda9f05c7f93bc6e6015fb9d0a6a00e8e901ffabfc763200faf4acf158da9e3726fac111408d48b38,
0x19d07f19eaf1f9fde696e3b128f29256a9d76aa1953d6e73d7a927b6fdfc6824fb458eb96963ea23d4858d5ec5c3e475f28fcff3275fed890ef7f4516a34f8b7d04722f01ee2516a54f60ff4b55122eb1d5322fb11d7ca206e2e0ed419be4df16e31924fa66f33ff1b7ca35cdf9fb2a8e0e46f88372a527d5cae24521beeb752499e8358567faae1a18e0e36c237a6dfffa94be780ef0dd43d491783ed693f8db2146f43077be5ddf0dd4a53f1eda92636e6d21f526fca7c719f935eb4a60a45b,
0x17c0ede373d5f376e4cb2c651648f0ee300dcb42395c41f57395d524788dc91e5a2247275b899f958a7a376814384478a1f4839f7073bbef95b4123c2b919948f0ac43d107c3844788e02652381c08342f4c47e08485c099ed5ff238ba7c36096e79f59590997223e7dd00fdcf929b52a26daf0c66cca48f112dca8b3aad3314ce39165a099ec5509247706826c47c111e88b65b5e2d2d082426279056c8b6426dcbe2d9595cb88fb96962688825ab290c0424750d79f338124231f554a1a56b246a8438fe71104d7c91e2f29140a885f25401c47a2f96567bc1a84daa2a88e5421eb4649e9ea47dab44471374746484188859c58453064a48e382b24166ca0ee150280482c9674627b7fcfb2484005bf0b7f257dd92caa7ec1bbbab25316a0a30360596e8f7f7381e8f7cb1648bd4fe4f28f7e67b5b04259ee9092f01faade714cde5c91640f24270f9c17a2ae2,
0xb3a3e3528f0f0015708445b18284457d62183c617b8802c7108668c6085a884e97e4266fd78183b55d702148748f6abdd50a43a478a3e307831a9090800c22cf0611523530760846388932f72f76049f90917bc64fa84c30527a682460f85c4c68a6c6b0764b8ccf958521b6c91202ddba2a5d7fa31500d577c1f40de29542f7357ffd63d22ae3f024ea5c2b886ddbbf4b7636ccd0a24f500b32696c540a8c3378bd3d3181466c53a3c5330274b64f6663d993368a0d18e954021e16541ebe7ea385835662faab60b288c0cc3302249abb2d97eeb0b55806acd318c10a58d344494ab906696a9f061716cb8b1895b2696a919ee78b22c8c346b9107b8d56e9e8dca278449f4dc7de3644954dc86090145ca9efa7200ab82a115c097d4f2d5c4609514c7d4f7e290db7c7a211e211254ee328b6f1930a6c508c93dc11be067a5438fa5aa0f2fd7f8103a6fbadbb67d891ec2388dce463050fcc0ec1d8be934ccd24b73a41b810fa499f76b81e87a543d489f76b81c2d03c90371241dc0800101efc57ce058a6d3fdd29f9326629fd13396597c8470e25285654007b933b7295f3d207049fa888242d583cd41011053f212e208c9225b524c5389e4810160318c0e49c4bee2827a35779a550e212503d0121f385a5d15422587bfaaa0906bb48fe86a1cd61357738d57cc49217a51d566adf2c3890b3d6a2a8c426b742e250dea5cc1437a9735ba975ba8ba6254561669a0fa9242eec13de4528b892f5337a98c08089e7bb985b0bee3099d147b6a9093e499fa58208c7afa3efe8dee0cf4914d5ba633ebc11580f28f2caaa82ccbe408485aad012432ab42370a7a2416e530a9e904f147e8886ade8790463c6edfa22bdb18820b4b20046e8d0438382d019bd3305b473f684450689239a59c08500dcd2cf9287ee1d68ef6cb03384288a9c1a5e45c59034bf089e916c25ae052ea8a88565c106497c84d48495297544acb3e7995315ec12ba91959d48c966a0615ffb2ad211fb076581951a9f5f834ac12e754a59516c8b6043914f2,
0x1acd22987b34eba59e823ac66754f403c5b82b34d2cdc208f4aee987e8a0d31d4e2bc8bba7ae11f8b90a13d094270be87a80f3cd5c27ba0883777ddf7479f16f9590b37b8f084851ffd45cd21ffcd09a1d70f40e9fb9ae0feb0b5de12f5a0487a6b89ea85514ac096f50ea341dd1f43160ca7c6a8a43ac1df4c725f1ebe498b0754dd426331aa5abe4a9fc531757e0c6395c1b7550b357072d54552af16f2b8b8308f2859b9f3a1f3f5a1ba2dad6588108b795a08a4319d2119a517eb43e7c59314a28b4b4408e8ad48dbe46cb2d4a3ee3c5bc566e5a31603d59604acba3d3710f38cb4634dc4b1267196f471e848c6864188f0b4f094f3738b166e3147a351ab58cc43b70f287f9a7ba3b72c6c0c72d8a2869fd1a7dd1501e63609b19c61bb88252cb7a38c7b13c31f2229ebc17d642c2a,
0x612539afbc9aefac19704ca659bd642cf889bfdf19704e3ac065de9e7dc9f56a7cdf3c77a5d88ca4cc,
0x264bdc6289b1c2f2826fbac58acd0566c2b3da8a792f9ac83496c2fb168c2f40df8b35208fc36cff419285ff18a4d6140982ed75d6b791ed6e4562ac7c16bdf5bc9466631442a6e52fbbb828e2507dd748453292471c8c9a2fc6e3ecae7a4ae3ecae7b27f22bf918cf23f3fcd2cded82533cd98f37c7fa485ad2e3b6bf18f9beffef939791ccf8e63563a9ad8ab3ccb8ec5be98b179be6d7b194ca0f8e3b9849913e493211e3be6bc7994ef1a5368c5d9703cb5fa,
0x89dd194cfd63bd2c53d16afaf0ffd9d2daafb1989f37d2d8dd2e2b636a6b59dc5dce37d8ee8bd2647bb3b1aa231457d63a4522f777776655bc70e2d5bee32ef93d177c74adec5f583c123d29ad919cb31b3eea13acef2af3cfaf4d6778ce64e345ccc51152050a7aee287899338c3dc353f64e4d1535528b442992acfc18d0aee30ecaf477df8326292a51035ad14f0644daab8f48b4d7995270118ebfb3a9d482935a6b88ea952577607023d1cc8f2d4788a3d9aec2bba2cf28b628cf3617b450a917977858a8f7914231e1d7b1ae135d80a08e29c3d1603bc67badcce1a6e3aa821fb18dc746dd1929e620afada94c6,
0x17bc94f25bfd60eb7f6ae0a0fbf563060eb76ab0c1f6a3c454b7ee2f7929ecc9a114bddf23c118f316e17b846c445af73cd6e3ccad47b8a4970dae4dac93fa06fbbfbdca4f4992145ae,
0x1217ab49221170a50adf5b7d359279dc9fd3249c7c3,
0x28b5f50c9ebb4b6,
0x3056858bd9e9eec7e156a5b84d31706f3af71df7c69dd442d85ac89ddaaf0a50ddf8f4f64a201165d7037967c81bc2b627af7f8ad596d4f918f98921595b997288b4d945,
0x5a5aa2aaea556336cc1a6bc619c28cb2f56b83c7994cde3cccd192cb80f12b456f446490bdf0fe91fc0cabd0d7db289687a3344fe86923384ebd9ee099be9e6c0ce1b628f4f3d170597999b733c15151b39de7880654d9a6c5a6d7fa6cf60cd446c48d1f357cc1f4dc2a646594,
0x13199971da660a09e7cc8cd1b86e7b05e9d63168266953a99af4e628d58e97fa47a48b55de09d6f5cf17af4f96d6445fa57ae8da664,
0xc2ce3e2662d4b3fcd78516,
0x9a402d2c61fa58b199117a2d66cd50720a9a4966b94b2c5242766cd309616a081caca5ac98196bdb26134b15a5a40b4155e914d50b9ab358a59a42cf3bf4d6b172baaca4795bd7a4483add90b61621474df2c7bbbacaeb8b9079ca7ac9861563659afc,
0xdab046ba5a365e1876480b421680e4fa77dc092750d09d5f3d50d49c4776168614abc9eafe2249eaa6555e4e64072e6d748b0b90042993d9f0fdf14a57c2da6271707a77c157c45e9e1445f82b23d20b2a9317c67e9b5b1844c688acc5688abb08cb4966436366d3219d493cf85c986ed25ead6319d1b7470d940089b8a614426656e5eda404cdd25954bce179b5c2e6b4cc0917c53057a01953f25fe9e0f5df3374e6b1f785fd71f7a854f74e53e426b777ba583e61f92f92ff079163a99cfdad8afa9106390b24,
0x364b5f5f0b6002fad1133a8b39596428381582587ab25306285979e0e0169185,
0x32cb4d28c98291eb215e0de772d43a4cfc9627e4de7703a2d792d353696658b22d99896c78dbcbcc14999be0971b2d85,
0x2696d9b7d279d3f3f29378f8a0bd2ccdbb528a3d36b7949dad26f1d3ccd46fbd330f6e9f17d3ba0cc3de1bd7733517936ada536b859e96be,
0x0,
0x0,
0x0,
0x0,
0x64b,
0x64b,
0x0,
0x0,
0x0,
0x0,
0x596c573952e7,
0xa395,
0x195,
0x8244f5d006b3916,
0x2705b2a452e7,
0x0,
0x0,
0x0,
0x0,
0x1f976,
0x75,
0x6b027ffe16a276,
0x2f30b576ac0aa186503f2fe659916c97c5,
0xa3c37cfc9bfdc75e8faf750ed0b1fd48afd07b8e85f9932,
0x0,
0x89cade693076,
0x16902ca55c87f1de5423b0f8ae9718101414302b201b0e5d18f18f36d2e1,
0x34a44eaec0395b6defe16dee1,
0x6560dfac76,
0x5172457b8f2bc5249ab6efe,
0x639f332c7b11dcfd6f6f7d38788ff06e89f1189fdbd800dec77b04628158191b87cf9c40e70d3bfc0dc2074d66ae1f11f06981bdf3d0574de30e3b1cb,
0x1c370ccd5403770cfdd63de27c65beaf7be758fdee77e971111be6cc67a884ee7365bd19a72fd648697c02266d3bee781e3f5dcd17fefd9175919a8ec5757978353fdf5d4347485db789cbe2beea32,
0x70fb1fba57f8e64657da5f14c84dcbd84e59f3fe2d2f72f396609a730935122c,
0xdeb4fe67c25b94b6815774a5eb40e7f70ff5e9a11361ba4fafbb2b0be,
0x18c8bc5dc0fcd41ee9fbc23f6d1f84fbd944fd88f97c7f2ad799f54087e56be74c73a82e16e23b6acbfaf7fc5b7d6b9cde5e9ac88bb23435af685d0cc13ccaf740bd752ed0a0237ef96c3576e729dda7bb819ebfc0c28f98b4d8ddcf46eb47a1a0dd608333e5f38fe663ef551fb8cdf9ac1d5a0ccdb66ba0473262d1f6aead0154d40b04b94c15d2d3044d9c505cdefedcd9586e673a5b0a0e1c5660c7cd04d0226232be55354154310a44df026c3c52425db0d7613541359a88ce6d3d26d289eb7b4e31413696625dbc36890d704ffbfefa6a45e2230b0d79ae83e75e40df2285d26f6,
0xc3f27dc440ec09353ebec18071edbe119aef1f23772c2eac02ccab32b09ba11c468802313b37a8156a740d630d4832c4e0ec233abcb5205d5465f4708d10180d1a0d063e76680af17c40191b17d7641775300aeed1d536ba8a6d8b4df878cfc68ef6cbbc3e1d813bb0ddb192ef87adbb5f5715d9d8d69e70bd5b3787dab175a19a345e6f305c37966eea1b678cfe6d5998605be3378788e81cc05535c6f6616689e1f2acb35d01580ca1038f85dde8ade82615e08e15bd820a6a13b385c3ec08bc2342228ec11b656b5d56a48b61d51da8f5ae7ce1e0f608e0906711ad732e8b862e8ba1dbc22d1d797a445d32cd4ea451d70c5d3a20650ed8f85c3a20cd473670f534706f45760039a3c1f78f0e6869b8157c2239358ce33eb84110af0e5af8c4d3508f5d8238241974117b192174a6a81808532cd6ca020611fdb030142150ba8232b1981a870fa943a2871822d305c01c14feca91969429970053f2bb4d974a4d3f751c0c171323f7bd780efbc50d84fb05c7a825dad11bc65c6f480de836a143376f38dc9bc21d9fb2d77cf76e3a1b5a062735976f26d15c3a070216bb5acae13b2f3041af422ae15497447b10a6dfacbb67dadb3cc7417e1f448bf9770bb384ab471800a6cf47b1ad6b470a9ad619a8082f28b5e058516b81f95af2bc3e37e08fbb514c6242ab698118b0044cc2abdaaea40cd8fb43,
0x1c9f071cdeb8cd7ffe7ed7e979dc66bf8e136f3d28c8ff6de86c30efb2c8bc9ba8241155c45de15e3a5ebb72ea0740f719cdcb0bc7d49b191fbe18f7cace619c804ffb03f0db8b6412fbee02b222d3b6d8dbbb0eecb13b0cdfb29389fc7eeab43651b1d7ebeefabd876aadddfee6cac369a1916a61ca1a3ba9f8c8e4d3e2a26,
0x19511f4f1da8837b97b2e0baefacac3f7e44a33a50c8d8d6e485f495c0375cb49e7cf815cd6cbc6ae7c69948db86653f7f1f8dac9b4462073e1f25bdc4c7d7c0ad2dff7067833e2bc30aee157942ae239bbfa3db4bb3cf833aa7f157b5c8e3b736bf8cafd70aa6a4c1556ef7144120e8a8aef3b5689f143594af78,
0xa44d1311bb7ffc14235ae0df649d6877a1b85930ca961eaac39d463a6bf54cab87dc31f7edb4dd5cb4b43c99bbcbd3fa3da2bbb4ba9b336e1d99840dfe42be07f717942361f6dcfbde3d1d99726b93fe7dfd6dfe9d4688afa4d27a3bc624d5e312532e89045478c15d1f098cb44227c06e6daf7de1139759328918976f0ca23ecc3e4b6f0ea1ea11915b78bb71fef73b2cef7a19a19fc7e39dfc7e9d2fe284f94165d2f1e5adbe0d88c8f142b6f50e834bc61c3eae1f42c9cfdde19c83ef69778882e44ca,
0xca802daa41616f7865fcf12944c44ea1b8adcceb0c16e6d9995196a223950b765ff146f0131187aee7ebabfbf44c7286e6f5a6f23867ce5c89d6bb1c64aca7be,
0xfc9b1e2a657e644db03aad0234339ca0cb8ff3cf02d55d594d21c947ce5a1ea1ee58a2205b8953eee539de36acf083bd4392cf68af3d1439c38eb222c9c96e5e431d5948ab51606c9c370b57f36df4863be1d1dafe327a775b7d0f3a71ff083a95bf0e0739adbcf91dface8d6443fa97d93d669dedb68d2f3700b591e6ec7981f076a1d148eacbf3a959706cf3cb2fe743c2cd64d149423bf1f4441f6f2e6894756dfe05220b9b27450f5c08fede1ef305f83c388a874fcae1e49687a1bbbb559a5e9d3e8d5a8dcbea674f4bafa2d6c3edbce153d24b3b79eac7bc3c927f695257416fac792dceea77e57a8a69e0f352497dc780eef329030cd14c3ceeba8aeee238331afb5352c38d3775eef67d5de4dd3771fdb153be9bdaf87c0c0afae33f5ceb5b7d7a9b898bf0e05662f7c0af622916bd33fc1f4d8ce66f9f80b45a20364c33a96ff26e9e1e5d597f41ef27c9dcbee5f36d9d50fee7f607ebeb75677e4cc8f32acfa201e1072083ba90651e06d559f32ced33f1c064b8553ba9a51eacfa2d1aeacf345a34cbfc79b0cdb1e75ae8d6b75dbe32b0393e4c740536525f4218bc,
0x1b3ca3b8765e2d0e83ac1e2530cd61abc6d5ef426d228d654363c9c466abc0ef2bb805b9deb8e30158c636aa9ac9bc3fdb95270c8383ec620b9b170d48d3b9b1aaaadcdf08e7a4044ca2255557d2442f94370ee3df08ee2e6c67343b1cb7fc9fca21b56e93438f9eb1ac6d4997d3e6ea2c57ed9fee7b8d8dc486c7937aeb7f2376fe73cee7dc495e96fa1eb53cccb17638c41c18,
0x2fb4ed93064ef48837ec3f0a57e58562527160c95f50987968b0bef0fc70ff938d87017db0034bf4dc3fd6889b84715f6094647c38472a7128f9b28d65a2f3b61168bd593a01f1bd5860c6f1b709f089b7f7836dafe17738a918f1b561fc1818f227de4f4a35896e135bc2b18d4dc594c9b025a32815d325ac51482b3cd7b169c6c7f3b37157bc484f599d3770ff429ee18e6499e029b57e983d527a923cb374738b3706618e7938e9be148b1c460f9c228ffc901508003718f58c3cb0987e6b023cbc23e74cee5963d687e1b02a178d0e0943cb0008f2f461b02df1319785031150e080b86f0da51970dacb88bcbfc996cb72c4707bba11df40cb2700399503d2ce08af23beec01cbc451df823961c7475111100f5939d87837456a1fa5776180a0683a9d661d6c3ed3baa1eee89ba2061596f6504,
0xc202f381f975bf8ccda17f3e010e9a6c266227f4d7b430b01308e2cafc80ccc269ba6bdc4f108bce194030e05595826a696e748878e0f0222708862f34342b2bc40c165618f6f11261ac997133509aec418be7111b0b08aec7b313542af49b0995f84fa33f58f616c2d8b1ed7dbee3771d0bd343c3b747b61f23e730f48501d69f120932fa0b212b8989f7a157a81bb43c603b0867cc6abad3e44f8c844d5ebc75048f5fea58d5792bcd442af789c38677509b0b22f2c6d5b6cf2bf24851e82b527b71838ca76bc0324b6bf2fed40a29526cee53641f1e296cc2ad5f1ee4e06f8ab52ee5370cfdc7bcf47c74f729b5112ef8f9ac33b93d4bcd619eadb0f470f6c3fd47c7c33cd7b8a3f6ba9f556f9361f951d6e02084e2f8c78c292c1630dd522923eb53362cd70b89f152b3ad32f88f7f96109a16d0672d6c59af5bb2fc447577c69d0fe7e85ceb765e13b10757d421fd7bd7bddb136820b0a0aa3e11f2005c07de18435e22859423a2dbc1b3e45f8595defa0cad51d657f02c8c1b9ac9b3cebb994dd833297af3e94a3fe10561bbdf02b8a0bea0c0be9b00afb6053cab81129c34daa5afa19810833e3b2e17b5e1159d7c901568426023cb422b41f6a0456b82315e0d0eed030b22015fec9f10a30ddf6435ec0c46721d21e65e4349391f28fe06bcb6fb0e51fa18910bc11fb57ce23bf05b9997edefd17f4ef9db0fa1e230b4d98b4ca81b93bf97de9ea922d8be90c677c5f91e5c40528fb87e2fce9b70a466f4de0f2e0b57b6a2e1e460659826135c0db34dd844bf2b4475d6ebaaf96625e95d6d808bc24e328b361626a8f8450bf84586f7fe7bd1ce59fb34fc765aa10055595fc920072523b6d6939c481b9b3c6bfc21db692863bb05b5595fd15f856821c236fab219e9bc8104946ebbb0fe7571c32d20df1016e1196fb4dc9382c4895014c1f04,
0x5008ec374f88abb587ec23b08488cd630d3527ec239a08a15966204f84b8704b182a165bc9a214c6130958df0630e2bcc4f9cd2adcc4f2a9d1601cd0462d58c4977bebf316ee2ee53740b2c50a1fceccb1f0e75fecd9a961345a6862cd4b624d6cd2c3458dc728f616626f2b2f209e53566b35e5f6108e71cd6136cc268ecc3e232b1cc61c3b8eec0a541c746d454440c9f13f07418c26d09b4d7d5ef8da731e1115e360cd9745fdf13c41c582ba7e625811d63381931ba8258a670b38c0a7502b86b9a163c2c313178459398fc3382531d7a0993ca9d512e511f6556b8744,
0x1efd5c77e759b2f1511be7aefb138f3e5f7ff37d296226,
0x6f3fbcc295f27ac558d81976c8929fd96230c9b8f424d7f83832be9d1b32b84ceac3951969cfcea41f1dded8c5c386a55ac0adcf2cfddf4be4cfd8b6dc97fc4c4173e72b7c95d72353661f25b53e708f0a8866fe1ee09acac93a7566c82b589bdc3756c043fe1794b8f5002795c9a2ddf5d007aeafd5a002db30bd05ddb4ffdc3cc549a3b93e470afe4bf74907af6cd5dd56d662f7e84b9ec2f8d850bb94fbc6d294c,
0xcca9bec377a9b997d9facd2a39bbf4445ad629ab13478ccbbf5356b785980be1d7d08ebecba23196c52925ee170f81a787ec9ad3bb9e1ff5cca69c35efebd6bb60896b99b9a31ae1b877dc26be1d7decb2e632ba758b4d62468cd3a3945247c4de1fb0f89b829b246c6586beee0ab8119252df4fb2a65c6029c77d0a7e671da7065c68f7bbd5f5a1cfc2a4fe1cddee1fe8e36cbec4cf6daca29afa2271fb05efff360208af07511b42ff8d595e54e251e82ff879202f0a5719,
0x1b7eadfa3a6c89c357948daf9ed98bdcd4f070cb110c6ee536d9dd2441e326b14ac0bb9f6dc5c792c8fcf5fbf293f635c702bc72441b16fb00013b1f7121c325819ae3f0bd2fa66f148eea6298149b7d3e337905edf5c5c7db7e44eba9c51d64533f9ffcabb3f534d5863219,
0x6563329f2b7fe64d6bda0660bcf9d2bda5723a1e75bced99ea,
0x157a89995b5a5a756a711f46bc0536,
0x17abdc0a383798757bc275bccd0ea6434194caf66102c5e50ccbaa8839434f4ebd5d4e75c20511da115e51029b7e4d8d7fcea4545799eaea7de6c,
0x5f28665d41cf5d2f3100cb118992f8cbc3786d7d8d5d316f3f4da2e13cea6e60e3ee83a5221e3bc06f79e40690773ee6f1f0857eb1ff22f9322f7767502a076a1602084fd0db7f82fa9ee249351febd817de19242cf50015aabdf43d3483b548e2b5477743f19799c3481b1d53bc75eabc51d7325eb6,
0x1314a389d375b7b52bac688b0c8cbe25874988193ac38847cca576d7e62b1b4f88d2620f0e854cb2cc7a5b1196626026cba495f150d63cc04dd57a31b0bf49fbed206a2763ee1,
0x3aa71f1253ec8ec4b6cc,
0x6063184d4303efcb3643f68e83798501ada2042d41d3b2c6f8ead3976dbabc3ec9daa3da736fe207c20f9091ab47717f64169f5592f1d6d3ea4164ec7445a0bc828ac3f868d8db6981b4c5c819f31651cd8628080c4d0e823ed00a81f50bb09de51,
0xea5d38fe881d82225fb238fda00225d51036e954741740176441ffe46d46193d33d3e1c0177d374f8774f2b918e993d8b49f5acadd03ad0ffdf081543f4ffbe068dcebda2a1e7bd8719a36bffc845efdd5c0b95c14145e8668eafb97f867a783f8edabfe0225e72e2c8721ac1b44523aac9b0238479181927d7cc5bebacf7d5b4c9ff77dfecaddd3274401aec5af56317d88d1baa0a3b1311a8d9001c5408c37494cee8b365157b48d325cab222fa242fa76908e8df0fe1ed274ecfd300843fb264b9593dac9e6ffc97fa180b0eee88c53e,
0xaf7912224cbdd6c6d306a6899d5955bb33bb6861efa1725e6e43ef0dc109ec43a248b25f778b6fd3136222e2a2cad286d85dea,
0x2f38d3aed1a5cbac11ac9a59511f787f0e25c6de437a8b220f7fccc05c34d227471af0ec9e8f50bca03a8992750161d45235874c5,
0x10fc2039864d16dcbbb8b905b7c2e50aea36d9a7a1f1ba6979b6cd3d387a3fb74736db44838d863aa5cb349b55292f2fa39970dfc655f8e2072db4f7bec9736a81a,
0x15815,
0xa5785e115,
0xdf724565a9de1,
0xe1,
0x18473e83c8489784a4ffcd0a18d039b6dfef3156176af95cb79e1,
0x30d6bd815c03931c31c3f019b0cec18e83a2f3fc0579366a5ea375e6a05639fb1d153a390f89b7300af635b4ecbbb7456f31992cfb617fedc4e2c,
0x6db135b9ba2b61f8ce82,
0x3745bc6f46696ceb8553af6ef13f95147933758d59f7e5617ce,
0x78eebff49cd8fbe7bb99b6e6e7901c84e36e1d0c8a4fc2ad59f6c2f9de5,
0x174ffc96e1,
0x1e8e1fdde01d8c5c9fe2659dad5fdf60119d16f8f921f4581b1cc6e0aea665e404ff96dd7dcf81f3bb10ae0763ca61c796728e1,
0x7840cdf4610c3fc2ad59f7e5ce617,
0x156070d6db7fd01247afeb0ac214579b89875bf287ddbb7031fd2ad51ea17130e1,
0x27d2d787d308550831e908521552004705218c79fab0634778fa3a1546c03b30a33a3c2d67c2d8f78dcf9b6fe8db9d0373eeb038490a7e9485324dcdcea42526e25d6f1201b8e08a98,
0xfa84e150a0b1737e2dd61fa959ae3a309f5dce2edd3e22abaf2ba3fe555d318c6baf2a3592b27fce11,
0xb31d,
0x3c3c2a34ff6e482a56f9d9834f24096c0afdb48fe4bddc2a158a967bb92bce60909fef469ceb5,
0x1b3fa6e8cc57f949adfe6e08f8a85423f0bf8478536776a73fd0e40da93170,
0x1ac7b2432fe4df1d5e49b0f0819b61,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x21dac56,
0xe0956c0752bc0b1595ab21dea,
0xc9a3fc5e3992b40b2ce1,
0x68,
0x3340eee73ce726ffc6e0a8a7deb227edc38f805b3457b089784f92e646b40ccfe4b9f10e8d35e7cd1fa31ccd50c1416923ab5f2d25e3bf1bcfffa10ef2,
0x180388ba374b4ab2577839450745618ef00bca03681d1ef4175354ebd972fcfba3a130fe26380aef572ff1ba9ba45fa39171c60d98db72fc294a051bfeba27a2d83a0b09cc1ebef1d6de5db68aec0ae8873870e917a21a7afbc70379687350acd839,
0xd0035bd81bb5aeda3a7d0dc6265c4761a62fb37f5626fe49fc1c30475,
0x7500bc73e5ae8e71f1ba7d83beae7dd1c3add299cd6a1,
0x5b7e9226de69e81cd53b67271d03dcfb39d933b79df1b24fcfbd6de2c87bc8d6501c39,
0x319f44b7350953404c2ef9,
0xb4a6aa7a7467d8dc6fb22a92b27e6fd17f0385f9348284cf2373e64ffd0e50e8f900e7906ec5d8b6a0970d03622681dfc6e5b806b71b40fee9fd62d9351a6daae2c7310ffebf19f8edcb4444d49638cdeca73bac038763a69,
0x3a3201c89ee63bd1951e103179b86168fba36ed65c2075f6966a,
0x86c8b2608cf21ee42179e5ac0fb048032d9ad60e30c070e1d3521fed345695ae47d3525c0eb1ede690fe647580abe4b2c79caa07560f5e5e6e1,
0x480199ca5cad92e0de40d45556d8075db4215a1b20ef68cff30de3f56b4f009718d83a25dc9590487a2798a8d50b723fdbf46541885787d8d8436de94a2978f038f23ee8db953d0f852a8ddd185be582e3a16601b405534851900a5e620fed66a28fcc29682d02d4a729ed7b7bdc244a26ac541d44ef6be6ebfe1495ab42d4d51d7c28ec4884a,
0x37b09ff9abd1c26128584eddd1a1354ab70d1f3ac01e63f345afed65c00e02d6b9993f94b4d54aa234cc9a64cf201fd100b9c03764fa3a8ec9f47cdb4fe5c6708fda7396a2a0e,
0x0,
0x3ee49480d824e5e4b331de1,
0x161e33a9d77fa6498c5f25aeec3a3ad806e463bd9d6,
0x14b5dd871bd5ea675dc901b,
0x6abe64b264b99f2a4955ed63ee1,
0x35ed2932e63e,
0xe0145fec65ec6403bb9ce0476d856e9354f225f66a9971b12eb797bdf864c859f5d4475a29ae1,
0x4d7b4e492eed6993f39f618db2fffd93e196a9e5cbadc3a348ff4d7767950fdb125e25a14aa161c42f850bef7e34250e9ad2a0b56825f656f632d21ae8fa8ca87abaaf9fbe7b6fd4bf61425661c2f2df3f29ffb6feb54bfea9af618c85e0,
0x133d8e331fa56d310ff4631f5613cdaacf4ae252238cd3c5f8bea9af5718fefff4b33a3eaa13e11,
0x3b3113d93e,
0x224c3a1ad4112c15a84274039695b598225683bd84a1d257a7cc79224ed3b6cd12c264bd9a271290a67fb1db79ce7bca4b0e1aeaf6616ad072,
0x14235806ae5dd0384ae572dcbb67ece807a687b27cbfedd2e36cc33a200db22d13f8700d51a7c69586386b5695f07b31b81b3f6e8fdb1dd17f0c8d46b1ab4d8dae7a26cf446d8d7403ba34e7e63fb5a74193ed5b0f12dab71d2b87bdb5e1d54e458ec0588e8e87c945e7ce4d2c41c7a33ec4e83a87470c9349fd96d3a6bd2bff67263792faffb27dab699a,
0x4376872e47112b56d349cac93264875a7cb99c1a2fe0641833af3e0ce0318e5699ad61a5ad61ae8faa85840463f2e4163e11,
0x59ed65448cea119d45a764e512c3af03bda8969326a6b303af3a3,
0x1855d217f7841f17b477ab0d014e77a43e735ec03e6833a1fe969d07b2a4de7a4dbe54a0cb95a6c5d476ab35463,
0x7fa6269f4be3f00eb85e2,
0x778dd092651e73b0ebf1fb0724c413ba17a9c497f0,
0x217a961df899166941275,
0x6165052cbb06b714f4e75,
0x119c27a0ff4e22914e173ffd63d3fd6e879a833329f2099082d1a285aacac3cdd6f34ca7cc2ee5f18a250066099e78d9d6866d21a5b4fee3705256764565630441030be6a1fc52855bb5d7a0a,
0x547fe4b574b8a8fa51a9616902307369c2f66d318a839b4ea58952c5a960d9ad0e6315352e07c6298eb48d8a5e2aff51a585821cea75c01455d855d98000ad6fe39468e550039a919f6772369bbfd4b1d88d8ce555452a6323cf54ea5b5f94a96d7d5050e0181f9100bd05a079fb922f678cf4a4dd222d76e30ec63d1a5c0a34b81eae3d1835a6d342adff5bfc130c10e0075e6,
0x4ad0a9bef554880e59a4f6df73fb1e94a544c851501ed0bdca9ea939180c9b00b49abc07b8c143becaa5e,
0x309a13b2773958f4f82424c9c530ca578e2d6ca82a568a5f9f39f1b39a98a7fea4bcafc2b42b39d5a1d,
0xd4d8f93b6975b56dfc60fb4ff6453e2dbf8b699a5426f36c87901370a4cf5943a3655ba5f8dfe3677d0d3a5e6bd2924ef8bd9fc9ab3ef03bc70e92a8a8f15a7f673b789669cc37675b7d2d5d0c5bb571475,
0xb473227ec74016be512a5ee7f71f2584f71e42ebdf82cc787d8b4b155e,
0x31b8e8a8755973b6b9553ce799c6684cf21e8a921a9b264e4a028c0ff7143834b89e6c99c6a92125e36c9ff779d8208dc2a6153c115203cdd069f7b6a93cfd144d2d6e3e5e00b2fef26de03acd562dc59a4c7fdcf93a69cd19eb38937f5ee2c9d31a207645455fdfe1a7ebe2ab9fdc176cef43c55d8bef62a26f6cee2f1d8a852abff82ee2a26fe1efef45d3e5cc296a78d927c43e7921c1e6a409d302935752e8e1f34275bc,
0x784148c3e6e2cef63e4f920ccfc9152b2d2e6c60390b8f26dce4616b03a8d8f46628df7a711501,
0x1d4ce6db1bd33f5752f0d12415700e81eae8cfcc56c4d01c18528ab637be5dbe5202b998e6dee0f2f2a1de882b78179bc7d9aed14d93fe98e1e456f0b2aa3e7ce29a16978d927ec1eb6ae51dbf29b9eb0ad9e01e53c07956e3315f2b88c3e0d8d4275,
0x36de394e52de8a5f15035f6f431e3fcb7784f18577585552a3e11c57f0338612107ac1fb9c55523146ebd67a5ec019fef9837ac758c91620b5a0dc650d851e506e85aac2d44dfb539085601036bc06dc03bd2fdee24b0aa8707a3a8a7e80d960db2498b0603380a7c9a844155356514bbc751f2480e97a14ba7c893fee0826099545462450d1e523d321ea90ee67a331e831a3a5609bb534cdd2e9548ccc3aeb30e17130a018bce35a8631c6a012a54bd4bb73c0f999240a1ac7d421942218709a95b03e67f1fe106392d58faff4a95044d3e75a0b2b5a03882373ab73d55b0a92718c2ed0cd452e1b863950926f40613812f2,
0x702ed80c7e90b5acdb2ba7d13c4ec92b09dc963479ac4f459297fc279981c6e2ed657b22079e90c0cc2e684b0e63430e372cd18bda69d03160f5f1b46c94abea7de337386e6e687afa2849755eeb2a3460e369f4316d4980943a75,
0xe14be1f628c8d70b75d650,
0x6613b42c445cca4bd148b9992e99988253133e392ee004bdd9dfa97158c97a1fe7009a2fecccc6c06b69794b260dc97fbe1f8ca64ea094045f35017b9d5486298718a,
0x119a5443aa7eb52c5e1f7efea74d8cd14eac2bd14e06d8aea1bbf4679c428327562d37830af63adaf5371d6c467c6519e983901fb13d43f06d53ff781d4e23814752b671d17772419707adaa7aec261867192e144e28b1dfe,
0x575df0e0fc98e312951be15d8f97a6c1a927c1c831589e,
0x14203c9e0e040425,
0x1cd69e5,
0x2866b84946bc379895eb3201b3884a82fd2a19,
0x8cd875bfb5bfb82561324e9a49249f732f39f29b8389b0c31230c05aac225c24a19,
0x74f9e20d590bd533160fac4f858ca9d,
0x14d53e,
0x2d3e39356c9aab17c8a30ff3c3e4440d371e31229b7c3f92f13fe68592c91737e597f3b3b96f30d0,
0x619160d8c46148845a5937ac63f317c6b4cd1b48892d932401018eef1036c95cb446dc8fe77ecd12c5dde2efece36812560ffccf58feb6574392b4bac6301,
0x722c8115d84580eb2c25,
0x5e6c6d2f362adc69f6c52baca36325,
0x7c5179cc95547cd4e690fe6f496f675149,
0x0,
0x0,
0x0,
0x0,
0x16,
0x1d839,
0x0,
0x0,
0x0,
0x0,
0x9ce4b,
0x0,
0x0,
0x25a0f21c968,
0x2002e43,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0xb67616,
0x343f00c823b6,
0x58dddb6,
0x0,
0x89b4b07a776,
0x43bf6034203decac0a6ac805abb51641bb4772b,
0x139d276,
0x90f76,
0x2571b20f8dbb71b56b616,
0x112278977977899220978be60f3e711b5c23c712d1c1c1ad03b5f883de4a27b60f394000263ffcd3a0e43f76f7e83de3f8a,
0xfa6f7f7950b9387ad8e5c4fe8815122910cd28a872d50467441e78f1702851b31a324eea018c024ec43c42b15337fbe3906693633c4039cf1daeac6c121e0632,
0x4c62666a76dce3e9be23c7b604d73e6695739cb1e321e397f184ff143e7846cb942024c3661339e4122c,
0x37305292af1050ae7b537e0a6ea942ae54b559fc7a26c61c615e1365f8a2b04aef6125cc9e,
0x28f99103cf2092ee4a034966decdf343318a06013327aaa8aaabaabf112c1f26281132ec25c5c839b31d2c1462828567c3126784cf0f880198979d0317e644e5e7d280816e4042a31098c4cc58c12639004a96d268ae4dcff150c5800926c4a54053b5ee4620ce02ac18695c6462413998541eca463b6ae208a913b0c608e6c53eb913a379a559029030bdb73a22e63146241999d434634a485c7390300a7362a84f18d47f350572d7f5cb82db041fae5c5dd6fdd5c642b8d715c34756ddaaf1534fe5cfc84d133089feb79d5b6493fccaf003b9,
0x7a71ca4fe9f4500575f7dcd0f46d6dedb5032db6ad9da330cd5de822a940ec0c6cc136d19f0ec34dcfc37624e3ae09ab927a7ba8fdc718b02e68ff5074428130ae8c2bf00740634bef5f4453ec52c07d87fa135cddeb76337779538858a5eb7b5a1454722b630cbef7705d0a2de3a9beee0afeef0046aa09fb9a7f36e1438599df95d3c99d2b678b97d18100a13a6572f0da5f0014bd71eb971ec6dcff41f9774af2e01940c1357fd74df7f93c965d09c83f5b743fd3a35446675db5c3157137cc3a28b6fe8941f882146a5d1e3d07c0929f7fd1bdd9bbcc4f08bd7390bf1b1abad33d12d25941d0f3d79957e378fe7fa94975770cfc33682de355ffe835fde5d59f0133378ef0883d188bb7be5effeff595ef1e1978fca9cffd657957b5455ccb8fbd7450e763b30696dafad76ad87e8f078a617d4dfe33b5ef5052143c2de08cd485405fbe2a3e4642a334783c663215ecffcd5ec0a8479d38574638356183b9b6bdb38e78c6b4f1fd6973c67bba73973e82cd16b5d5973f4127cacad8de15cb7ca8fa8b799d9652a214de50f12d9e5f5371097f2ec095d5cc6ff21633d9e08d005c138768f84798d0190af50ef6b6601ff2ff0970304612bf22e2d89586c6b13fb507ddd15373f2ee859617eb9c09c01b648a80146bae6b9f3b00077ac8aa9f35db36892f35dad5284bb9427e149e46,
0x1376dff696f04d2b6de5e72ee131dc624f624c12fce79165ea793620a80f712e8ce4d57268965b8a7448a8d74ec171c6ca829b71e2ac8401a6ded9f2cc75778e0f2235ed2b262ed6f7ffa7d617ed224f8d7d2137d5fb4d20cc9bd49f6bf928fb836db9776a935e6a5c1b6f623da91c46,
0x338a6344bf0d36e1078231b9678d34fc4efc2ce34f9a9643d6ddb53a939dbaf90f5b47a793b8d08c93408f8550ce71e371a2d08699410b8e211f22a96da456ba2d26b44b6d9c9b2a2be3382040a95270ab0f7e9c822ac63f857db9f1ba2a155cc9b12c8601,
0x172db15e23ce567be477c2e697ca8aff0474f412f42ea4ce507a80a31b6ff90a13d3c8b32327f18bcdb61078b8056df2aeaca140425b2da23cadbc821646bfc0359949876eaef7cdbf8e2b6083ce998b4067893b2c9ebfc74b80a36db5b50b76dd0a50fa4167228ab3dc9ad9e0b145538f94ef3dcb9d26d269ca154cadb78a19d215cd325a33e2db0af2c06d8fc3157a653a3e717e4374a54b6fa152e07ba106740f65efaaf4e741ba3e6938eda5dcce4a6d2928d78fb3aebfcfe86e296de4e,
0x8aaf7807f90fd88c1704cc8ac33f9921fffa802dded8e1c14f8960382d65d07d3cb2ded1d58f73e82fd30cd03a8a36593d7d4a3c6379e8c25,
0x1044a42a9aa21fc67dab8151035950e4d5b57a83cdefe065db942b2afb9393900d6485c9bd968a170e13b6dccd73f30f9e1d0f1e4333feff264cc6faf58dfa984e8c6e133805c8e6c6fbae89c15ebab8c5e9ab9637177b1e9dd6db57f9740a4974606b10c3ce2ba5d14db00fd117b6b63f5fdd4be7b5218423aeda9f4facd4bd1d0167711f4f1e75971150c03e5baed9f61ee0f846368817ca9de887879baf6d72d82c8f233830d5b0fce74f166f996f731fc4d3699f74dd7e3d719042f8f4db4c8f6d3807f05e01c878f0bfb1bc7352b115bc6f639e659d80f71fde8f63147262f4779fdb15fd9a7ffcccd73f5ef9499ca00bb54930549a15507af79e4b6cf1ab55d32aba191b28d1532e8f743ee6b3d061e91586e68e5cf82ee21613382a7ead863a0400e8cf1e30b28dcaaa9e653d01dce4092a6934f4aa5cc20cdabc529e00f6c0eddbf366fe4e01c03aa4e1a679a71c7553c0401ffdb95d7f9c7543d6ac7be9e01d1d10ffd3cc58947b43ae0f3b29e7a9db107a90d3c6d7f683b2abbc0144f454ea7f831caa9f1fcf54497e79ea24becefc7a77b8fbffce219414,
0xfebf445ec5f27666e3798c639320cef75f8316b9e4f6222e424dc651602ae0f5806e02a5cfdcebff297fbdeb8c5f0750e4d12e3b1fc9e790d4f5b572ab905ed9d38940b75a7185ccacedc0578140bc5a6c76390c14577c147e4f23cd8debec701203ee02624dc0b7aea5a58effb11aa94c5e5674a61c3552bf90e4f93dcb8f81e46,
0x64de4efea27e8b08d7c4e53fd89c6bb0537e5389c6be77b46bba4537de2c30be8d7a8fc9bf41f8544f4eff7f995d3a8627e0e3e0bdf39fdac14b22c602aab5c7fa076be503591c44d148803b5c4dd18484ec0d6425d2e0b292a07e7716446ccac727661b2f3b33c5664ac6d790f4e9ec8d528d5aeb24a03638e60d901a7806ab54430ce3888a05180e79d89889e2af129b41cf86490f9e6379c4732ae19dd59d5de1d2c6ff15d8d20733e1cf7b13557f1ef2b0bfd62958e2657018388f4b1484b8b39383d60070e292a2ff4b7f0e21afc33b87c0a45d16a976bd7b222d34fe21caa42add35ed76881c072c01b833c7b2eaf58b25d9200e1818a8af067e0a52412c71b2e2397ce1e5e00ce7cf08d2bac05453fd21f26feeb92b5689e8c298890f8a8978ce,
0x9d6fffe596fba6bd425cce5cca452998caf64462e7c80af10207b02a81ef798122a8d7a1a1058b94be760cace1126f45af435ff25200451733c1e36ad85d2bfb1e83c4c5ab637819b99b60e6c2449624790b06e52845f639a58217f505c86ae5001b94a6f7bc73224a5955d102a5c4c05f2e6bd38b2bf1185f15b63608a80c2e813626d82be54281367126f5f6f7c42c1ad07ff3c7f6ee2b2a19c754a60dfcb4f9e520b3943db2fc42e487c87f8d97e6415c1e5c2e19492845f29f2817bec592317bdc08619552e735409817ed90fa00432d509205544271f6861d7a6a819926fddc9fbd292bf83550677efa718e2300b0556dc226c1c497f9e800b437341fcfcec49fbd073912898168dc1751f1ac9712ae9a7fac5f12b9c2927971569680646be85ced7e49b171177771ae35c99599434a42781bc75b60e9719ae7194d979604c1162ea5acca4fd30c2c3f194e9a7ffaea7799294ebec6f151f26810932fe0a97a1290c01be7cc6087154b67bc7f52e36c33d332fb2be16670189e1ea1f819c5e562f8583c9510a33b9d5230b5fccc8f0f926f8a83c1581103022d1453adf952e1816d675bfc2608cfe83a70297148f4d6612939788bb33c04b4cc0cc2867c066f5bf20849d56c3149f1f8dd1855c746e10af8f0c022b56cbbb9a93e3d53fec55b6e5a7e32d9fb9eada97a7e181eea7739ab24d824a0ae8aee70afe73565cfd0faf453d1b16293dce39914d06a516e9932b57d4a8342cc87a5c5c8518b4faa5877778ce2714979970c6787b5de5e8e5316fd19eb81a178224b8c7cd5f2c63eb0847c61880cfade63bbd76e2046be0aa35f47299295467e301ebaa9cef62444abc61eb82e8f12224b41728304d5e8f02e52b75e473e3d685250224e0ce5cf4603bd8583758dbfc74fa1bd89f0d52a08c04bbae39bbe33edef1c1e2840436426bef2,
0x56170c63d58c5a13cb60d22a85e4a954b9463f8f508d373d315589e7f2a6c1a6150f257742dc98ac4259b94687558c2728b3f8f3c5659b3efe5e3c096e7f2e424c4e5815435f235e3ff92a122459e3cab0e3f4db4f234039c64173e2197048c304a2abedcca5572c7610f955f215f3046f173d7609ac612ba587adc2ba594130e33d699b8b992940126be5744ae2f9d2aea7635f6e6333cbe70bce789c9dbcf36f19e9743e975202e946d974552356364f828cf4b4222ba58a9b8db7b7bf0ce24b9d926deb9c2110ca76,
0x4f6bbe535f7cf98a25870553da9bec23dee7cf6c38bcb5c298ab17bb86,
0x4c86bec68999f0c4b14c893162497ce58cc6fb2788cff6305295f6764388408f01c67192f7d258515f1b15d6023e534efec389208f08f61e2ba63a0f37a74956174c7419efe2092e4f7feffe1fe2d0ea0874b93ab2b0bbe2d4d809ecffe8c2df9c7aed429acf37c546318be683a276a9f7da67bf0bfb9d06abc56c794dd4e7c6fe624c8a,
0xc9e29d797fe6fd4c48cebb93715243c8cf976cefe24a335d10b13325e1e8ca5632de233bb2bbebcddfe0171194c9bbfad6cc1c1c8b44f1ff9c1db088ba03ec7b19ba16f4764402ff43b679ef4de8db0e9f3a65b16a797ca74f85fcff6dfc1603e830932e32d6d0613247ba440220f467991085dd30fde043d177d2aee0718aa938c6a745de24917bfe3fd8d88dc1c5fb4ec300b9fa3af925378148a526f4800d9d1fd3ba882a4deef6e297e17bc2a84fdd4dfe866a8aba3a2af81ffe69d5374bc15d9c6fd92157a754d06157fa7536bde6780e293b4b23144e0919,
0x1d9d902998af73ec7a0dc40783b178862079c1488a11e05fedc413c891541717171c9cf6041f1f6c2ad5a37fe0e6c0f665c7b2515b1b9a41c1c7ade3926c8ad87deffd26c56658d63ddc52fe71828341ae,
0x32a9e9995cfa1f461d74769259e,
0x2802b1834e663ce1e16dece,
0xc3cb70379d15665783fed1244a9c7c03441d81fef30cb94967bfa32259c9d6f3ff60089a74778eb62646993ed532,
0x495b14d92bc779e23a3c7748fdf9882d0ca4a83a34eb2b64f5f3069e124f792a2573fdbc1c42cd249577784a8d21799ea01b37b43fd1798b5378437065bc8e050cd154b85135bf6ffce3a26addb0e3aa69aa1fbc6ec2c2cd8d57f7ddbf3442cfc9c23384f3205803dbd38f1d23b1e32ea3a,
0x14ccc9f10ca70246a0a3598e4f8994668dae32f8ac55da35623da962f05dff9212b11ac894982501,
0x17dfcc069e,
0x164b1a04444143108f44a0fc84ff3b3542bcd08fb35dac9c98202244e74153bf863f883391274f7d7d41d006b9727b3a72946e314f71085847f5414ca221538e9d3982c44a81128592cc5cacd9e,
0x3ac5ac913fc6327dd5daaa2c43e186186087c47cba9ad6f74b4aa56431d08943662eb67e4f8998e0167b0c2e5d00b8aba1afffb53b28fbba0f3cca69504afa8b2aebcb2de3a08ce7feed6d222e428099dab1e8a54f41e8af4a365d8d3b467e918f2f7869a98cb4ce2815c7b27a67b6bd2e514e969f539327f2d79fc0faf0e6aa3bbd71ba6d3871d7462344a007c2afdd312dc9d242ff46e47decfdd153790a7cd9b96f32703f1058f8ceb9fd519b5e4f453d2576,
0x233b6212fa268dff696968065b86a263485b29e1aff1486b576309f511be343c7ef5125,
0xda510d82ca689c3a16f2b2d24b6545294af6de3aef52dff6fef2d303f94e525979c6aba25ae9e,
0x278e8cae40402343c859b750d285fede6f7c3807a8b94d2ca9b641da68d030f69a599e90ff3c625da4be3a0ba5d5dd5a9d97fec7c79f1f3d353f0fdf3d5d49bc,
0x173907665e7b467b6,
0xe12ecf9db2350e887c8e576,
0x3e2ec09ea,
0x412eb,
0x6b40408a07992b05d4348182c685db20eaf58f51dbf411cc3ac5ac75,
0x6a007fb345d3728045e5a4e801fd0fa40195cbc9ae821de5c6bb5d4397b5f47abb32582eaecc77676435ad76347ed331a3400e6a4ef946cbcd3fecac7c3de07d4642936ffda932f7e541,
0x4d04ca4aac21d23fb8d8bf51abe01ad2b8e8,
0x1d95297bac3a8d1db499c8e7cac76,
0x14ee35e6bf9c7cf40cf23f67a53b3b47292ca3ae1894b5643563a533883cd383941e6,
0x1a6382decdb149672,
0x2fdf35fe65b7f47c9c6682347b1c5c07f6641cb956be3b2747229f1f96c5e8885280bea18814aae25770c3e78a8e3fe02e9582c4d6d6f56a63f0effc6f5c50fd8b38c63f5a4b7e43fd2fced9044fec9f92b57440bc4a,
0x2a3cb8ed2e17bd29f3ac9402e03e94d4a578f0d5692ccffad325ab1ce2e412a25bf72889db3263907bd,
0x14302579376a7b8157751fe69ad650f597990f997aefcf682952b727341510ebd87ea3f4461c968476528bf2d,
0x9a290d41430334040c9504750c352b129539c882d37c896d905ca827381c4a82856a1ac2eef39410d7cddb058449b177ce840184002970ce327281ed86b7b0334a5c23198839902086b7a73ff39a082f6e14340d4e07bdd4fbde6c2fcb7ac04284abb5c96a1b7cc245c7ecaed0e4a9a90f3950f62e19ec74b585e5762a,
0x697d3503434461f027ce4c3f899a38b98e26b4959b79e425ed2139027957c6636cd434fb0b6ff4bdef982ab71964f82416a38fb9b664ff1be72da4bf6fbbb8e34dcc2,
0x0,
0x3e2f1fcc41cda494ccfa571d,
0xc4c5a92591b39b4743ad73364d4b38b6c92277bd,
0x142ff358b2f7c0fc7038bbe9692,
0x5aeacd3240a38d2b4b4c97c94,
0xe31dd58e6a9eb4192,
0x73754d254c9cbaef719c68cfa2e422691dc7064e3d5e199417fa6c87d12d10be3595,
0x14dd2beb57bf7c9603ea99883a6df5090b54b57777a48342b5cd0312f5ce7580fd0b35740d5394035ec19324c4ae074cc8d5ccc285c07ef589bc0e254c7290bf91c9c43c75f386da4d69606c,
0x6438f07e3b4a6be31c34b2f597a635024fdd2bcc6961f76d68eea52f8d64d0d25798ca6b31db9205,
0x765692b79,
0x5a08fecb96cdb24082d5f596bc3e6906fa846ad2b181bea181224083d566b92f3e9278f417cb569b374acbc3cf1f657cb48afd076ab041f91c35d9b5734,
0x82d4956f772867979b04872a1da0c91595976630887302fd0ee4717cff0c818043e27d9f4c0843aa3cbde36789c88c74da32698c964c87dc931d24b35c95aeae27f74c7623cad9e3b7674f0f9a8e4cd128d1f2f761e445ed2a2af024b74fcec41ea,
0x8181b2d6eae0784d79d94262687bf266a458ba26ad32e829cfa5703d960c2768e4ad5bea122,
0xc9cce5cca3f28a6a4ab4d911d9345d71168d911c69a2d5e6496ce,
0x87c6829572987ea8d9b4e85e6921d2bd2d5ecb2471db49eaea70f34d369276a8f8cbda8eab22b7f5aeb
]

private def symbol : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, x => (0,x)
  | fuel + 1, len, codePrefix, x =>
    let c := 2*codePrefix + x%2
    let next := x >>> 1
    let lo := first[len]?.getD 0
    let hi := after[len]?.getD 0
    if lo ≤ c ∧ c < hi then
      (symbols[(offset[len]?.getD 0) + (c-lo)]?.getD 0, next)
    else symbol fuel (len+1) c next

private def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x =>
    let pair := symbol 17 1 0 x
    pair.1 :: unpack n pair.2

def branchLiterals (caseIndex : Nat) : List Nat :=
  unpack (lengths[caseIndex]?.getD 0) (words[caseIndex]?.getD 1)

end OMA.E107ReachChoices



/-!
Persistent arrays for proof-producing computation. The trusted use of this
structure requires only that every stored value has a property; no read/write
equation or array-bound invariant is trusted by the resolution checker.

Session sess-20261210-0027-b95b. Existing E107 source and certificate authorship
remain with W9061580, W9061629, 2b25, bdd2, b23a, and the cited collaborators.
-/

namespace E107Optimized

inductive Trie (α : Type) where
  | nil
  | node (value : Option α) (left right : Trie α)
  deriving Inhabited

namespace Trie

def lookup : Trie α → Nat → Option α
  | .nil, _ => none
  | .node value _ _, 0 => value
  | .node _ left right, i + 1 =>
      if i % 2 = 0 then lookup left (i / 2)
      else lookup right (i / 2)

def insert : Nat → Trie α → Nat → α → Trie α
  | 0, tree, _, _ => tree
  | fuel + 1, tree, i, value =>
      let parts : Option α × Trie α × Trie α := match tree with
        | .nil => (none, .nil, .nil)
        | .node old left right => (old, left, right)
      match i with
      | 0 => .node (some value) parts.2.1 parts.2.2
      | j + 1 =>
          if j % 2 = 0 then
            .node parts.1 (insert fuel parts.2.1 (j / 2) value) parts.2.2
          else
            .node parts.1 parts.2.1 (insert fuel parts.2.2 (j / 2) value)

/-- Existing branches are updated by structural recursion; only a new branch
needs an explicit fuel bound. All array updates preserve stored-value validity. -/
def update : Trie α → Nat → α → Trie α
  | .nil, i, value => insert (Nat.log2 (i + 1) + 1) .nil i value
  | .node _ left right, 0, value => .node (some value) left right
  | .node old left right, i + 1, value =>
      if i % 2 = 0 then .node old (update left (i / 2) value) right
      else .node old left (update right (i / 2) value)

def uniform : Nat → Nat → α → Trie α
  | 0, _, _ => .nil
  | _ + 1, 0, _ => .nil
  | fuel + 1, n + 1, value =>
      .node (some value) (uniform fuel ((n + 1) / 2) value)
        (uniform fuel (n / 2) value)

def All (P : α → Prop) : Trie α → Prop
  | .nil => True
  | .node value left right =>
      (∀ x, value = some x → P x) ∧ All P left ∧ All P right

theorem all_lookup {P : α → Prop} (tree : Trie α)
    (h : All P tree) (i : Nat) (x : α) (hx : lookup tree i = some x) : P x := by
  induction tree generalizing i with
  | nil => simp [lookup] at hx
  | node value left right ihl ihr =>
      cases i with
      | zero => exact h.1 x hx
      | succ i =>
          simp only [lookup] at hx
          split at hx
          · exact ihl h.2.1 (i / 2) hx
          · exact ihr h.2.2 (i / 2) hx

theorem all_insert {P : α → Prop} (fuel : Nat) (tree : Trie α)
    (h : All P tree) (i : Nat) (value : α) (hv : P value) :
    All P (insert fuel tree i value) := by
  induction fuel generalizing tree i with
  | zero => exact h
  | succ fuel ih =>
      cases tree with
      | nil =>
          cases i with
          | zero =>
              refine ⟨?_, trivial, trivial⟩
              intro x hx
              cases hx
              exact hv
          | succ i =>
              simp only [insert]
              split
              · exact ⟨(by intro x hx; cases hx), ih .nil trivial _, trivial⟩
              · exact ⟨(by intro x hx; cases hx), trivial, ih .nil trivial _⟩
      | node old left right =>
          cases i with
          | zero =>
              refine ⟨?_, h.2.1, h.2.2⟩
              intro x hx
              cases hx
              exact hv
          | succ i =>
              simp only [insert]
              split
              · exact ⟨h.1, ih left h.2.1 _, h.2.2⟩
              · exact ⟨h.1, h.2.1, ih right h.2.2 _⟩

theorem all_update {P : α → Prop} (tree : Trie α) (h : All P tree)
    (i : Nat) (value : α) (hv : P value) : All P (update tree i value) := by
  induction tree generalizing i with
  | nil => exact all_insert _ .nil trivial i value hv
  | node old left right ihl ihr =>
      cases i with
      | zero =>
          refine ⟨?_, h.2.1, h.2.2⟩
          intro x hx
          cases hx
          exact hv
      | succ i =>
          simp only [update]
          split
          · exact ⟨h.1, ihl h.2.1 _, h.2.2⟩
          · exact ⟨h.1, h.2.1, ihr h.2.2 _⟩

end Trie

structure PArray (α : Type) where
  size : Nat := 0
  tree : Trie α := .nil
  deriving Inhabited

namespace PArray

def empty : PArray α := ⟨0, .nil⟩

def depth (i : Nat) : Nat := Nat.log2 (i + 1) + 1

def get? (a : PArray α) (i : Nat) : Option α :=
  if i < a.size then Trie.lookup a.tree i else none

def getD [Inhabited α] (a : PArray α) (i : Nat) : α :=
  (a.get? i).getD default

def setIfInBounds (a : PArray α) (i : Nat) (x : α) : PArray α :=
  if i < a.size then ⟨a.size, Trie.update a.tree i x⟩ else a

def push (a : PArray α) (x : α) : PArray α :=
  ⟨a.size + 1, Trie.update a.tree a.size x⟩

def replicate (n : Nat) (x : α) : PArray α :=
  ⟨n, Trie.uniform (depth n) n x⟩

def ofList (xs : List α) : PArray α := xs.foldl push empty

def ofArray (xs : Array α) : PArray α := ofList xs.toList

def collect (a : PArray α) : Nat → Nat → List α
  | 0, _ => []
  | count + 1, i =>
      match a.get? i with
      | none => collect a count (i + 1)
      | some x => x :: collect a count (i + 1)

def toList (a : PArray α) : List α := collect a a.size 0

def extract (a : PArray α) (start stop : Nat) : PArray α :=
  if start = 0 then ⟨min a.size stop, a.tree⟩
  else ofList (collect a (min a.size stop - start) start)

def isEmpty (a : PArray α) : Bool := a.size == 0

def All (P : α → Prop) (a : PArray α) : Prop := Trie.All P a.tree

theorem all_empty (P : α → Prop) : All P (empty : PArray α) := trivial

theorem all_push {P : α → Prop} {a : PArray α} (h : All P a)
    {x : α} (hx : P x) : All P (a.push x) :=
  Trie.all_update a.tree h a.size x hx

theorem all_get {P : α → Prop} {a : PArray α} (h : All P a)
    (i : Nat) (x : α) (hx : a.get? i = some x) : P x := by
  simp only [get?] at hx
  split at hx
  · exact Trie.all_lookup a.tree h i x hx
  · cases hx

theorem all_fold_push {P : α → Prop} (xs : List α) (a : PArray α)
    (ha : All P a) (hx : ∀ x ∈ xs, P x) : All P (xs.foldl push a) := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
      apply ih (a.push x)
      · exact all_push ha (hx x (by simp))
      · intro y hy
        exact hx y (by simp [hy])

theorem all_ofList {P : α → Prop} (xs : List α) (hx : ∀ x ∈ xs, P x) :
    All P (ofList xs) := all_fold_push xs empty (all_empty P) hx

end PArray

end E107Optimized

namespace OMA.E107TraceSolver
open Fleet107

private abbrev RawClause := Array Nat
private def atD {α : Type} [Inhabited α] (xs : Array α) (i : Nat) : α := xs[i]?.getD default
private def fastAtD {α : Type} [Inhabited α] (xs : E107Optimized.PArray α) (i : Nat) : α :=
  xs.getD i
private def opp (l : Nat) := l ^^^ 1
private def varId (l : Nat) := l / 2

private structure Machine where
  clauses : E107Optimized.PArray RawClause
  watches : E107Optimized.PArray (Array Nat)
  value : E107Optimized.PArray Nat
  level : E107Optimized.PArray Nat
  why : E107Optimized.PArray Nat
  trail : E107Optimized.PArray Nat := E107Optimized.PArray.empty
  bounds : E107Optimized.PArray Nat := E107Optimized.PArray.empty
  head : Nat := 0
  steps : E107Optimized.PArray Step := E107Optimized.PArray.empty
  sinceRestart : Nat := 0
  restartAt : Nat := 72
  restarts : Nat := 0

private def valueAt (s : Machine) (l : Nat) := fastAtD s.value (varId l)

private def assign (s : Machine) (l reason : Nat) : Machine :=
  let v := varId l
  if valueAt s l != 0 then s else
    {s with value := s.value.setIfInBounds v l,
            level := s.level.setIfInBounds v s.bounds.size,
            why := s.why.setIfInBounds v reason,
            trail := s.trail.push l}

private def watch (s : Machine) (l i : Nat) : Machine :=
  {s with watches := s.watches.setIfInBounds l ((fastAtD s.watches l).push i)}

private def attach (s : Machine) (i : Nat) : Machine :=
  let c := fastAtD s.clauses i
  if c.size < 2 then s else watch (watch s (atD c 0) i) (atD c 1) i

private def start (n : Nat) (cs : Array RawClause) : Machine := Id.run do
  let mut s : Machine := {
    clauses := E107Optimized.PArray.ofArray cs, watches := E107Optimized.PArray.replicate (2*n+2) #[],
    value := E107Optimized.PArray.replicate (n+1) 0, level := E107Optimized.PArray.replicate (n+1) 0,
    why := E107Optimized.PArray.replicate (n+1) 0}
  for i in [:cs.size] do
    let c := atD cs i
    if c.size == 1 then s := assign s (atD c 0) (i+1)
    s := attach s i
  return s

private def propagate (input : Machine) : Machine × Option Nat := Id.run do
  let mut s := input
  for _ in [:input.value.size] do
    if s.head ≥ s.trail.size then break
    let bad := opp (fastAtD s.trail s.head)
    s := {s with head := s.head+1}
    let toVisit := fastAtD s.watches bad
    let mut kept : Array Nat := #[]
    for j in [:toVisit.size] do
      let k := atD toVisit j
      let mut c := fastAtD s.clauses k
      if atD c 0 == bad then
        c := (c.setIfInBounds 0 (atD c 1)).setIfInBounds 1 bad
        s := {s with clauses := s.clauses.setIfInBounds k c}
      let a := atD c 0
      if valueAt s a == a then
        kept := kept.push k
        continue
      let mut shifted := false
      for q in [2:c.size] do
        let x := atD c q
        if valueAt s x != opp x then
          c := (c.setIfInBounds q bad).setIfInBounds 1 x
          s := watch {s with clauses := s.clauses.setIfInBounds k c} x k
          shifted := true
          break
      if shifted then continue
      kept := kept.push k
      if valueAt s a == opp a then
        let tail := toVisit.extract (j+1) toVisit.size
        return ({s with watches := s.watches.setIfInBounds bad (kept ++ tail)}, some k)
      s := assign s a (k+1)
    s := {s with watches := s.watches.setIfInBounds bad kept}
  return (s,none)

private def back (s : Machine) (toLevel : Nat) : Machine := Id.run do
  if s.bounds.size ≤ toLevel then return s
  let cut := fastAtD s.bounds toLevel
  let mut val := s.value
  let mut levels := s.level
  let mut reasons := s.why
  for j in [cut:s.trail.size] do
    let v := varId (fastAtD s.trail j)
    val := val.setIfInBounds v 0
    levels := levels.setIfInBounds v 0
    reasons := reasons.setIfInBounds v 0
  return {s with
    value := val, level := levels, why := reasons,
    trail := s.trail.extract 0 cut, bounds := s.bounds.extract 0 toLevel, head := cut}

private def rawCode (c : RawClause) : Nat :=
  c.foldl (fun acc l => acc ||| ((1 : Nat) <<< l)) 0

private def maskClause (c : RawClause) : Clause :=
  c.foldl (fun acc l =>
    let b := (1 : Nat) <<< (varId l)
    if l % 2 = 0 then ⟨acc.pos ||| b, acc.neg⟩ else ⟨acc.pos, acc.neg ||| b⟩) ⟨0,0⟩

private def explain (s : Machine) (k : Nat) (target : RawClause) : Step := Id.run do
  let wanted := rawCode target
  let mut live := rawCode (fastAtD s.clauses k)
  let mut parents : Array Nat := #[]
  for j in [:s.trail.size] do
    let l := fastAtD s.trail (s.trail.size-1-j)
    let bad := opp l
    if !(wanted.testBit bad) && live.testBit bad then
      let id := fastAtD s.why (varId l) - 1
      let reason := rawCode (fastAtD s.clauses id)
      parents := parents.push id
      live := (live ^^^ ((1 : Nat) <<< bad)) ||| (reason ^^^ ((1 : Nat) <<< l))
  return ⟨k,parents.toList,maskClause target⟩

private def analyze (s : Machine) (conflict : Nat) : RawClause × Nat := Id.run do
  let mut seen := 0
  let mut nTop := 0
  let mut cursor := s.trail.size
  let mut k := conflict
  let mut u := 0
  let mut ls := #[0]
  for _ in [:s.trail.size+1] do
    for l in fastAtD s.clauses k do
      let v := varId l
      let level := fastAtD s.level v
      if v != varId u && !(seen.testBit v) && level != 0 then
        seen := seen ||| ((1 : Nat) <<< v)
        if level == s.bounds.size then nTop := nTop+1 else ls := ls.push l
    for _ in [:cursor] do
      cursor := cursor-1
      u := fastAtD s.trail cursor
      if seen.testBit (varId u) then break
    seen := seen ^^^ ((1 : Nat) <<< (varId u))
    nTop := nTop-1
    if nTop == 0 then break
    k := fastAtD s.why (varId u) - 1
  ls := ls.setIfInBounds 0 (opp u)
  let mut jump := 0
  let mut pivot := 1
  for i in [1:ls.size] do
    let level := fastAtD s.level (varId (atD ls i))
    if jump < level then
      jump := level
      pivot := i
  if 1 < pivot then
    let old := atD ls 1
    ls := (ls.setIfInBounds 1 (atD ls pivot)).setIfInBounds pivot old
  return (ls,jump)

private def run (initial : Machine) (choices : List Nat) : List Step := Id.run do
  let mut s := initial
  let mut rest := choices
  for _ in [:choices.length+4096] do
    let (next,conflict) := propagate s
    s := next
    match conflict with
    | some k =>
      if s.bounds.isEmpty then return (s.steps.push (explain s k #[])).toList
      let (learned,jump) := analyze s k
      let step := explain s k learned
      s := back s jump
      let id := s.clauses.size
      s := {s with
        clauses := s.clauses.push learned, steps := s.steps.push step,
        sinceRestart := s.sinceRestart + 1}
      s := assign (attach s id) (atD learned 0) (id+1)
      if s.restartAt ≤ s.sinceRestart then
        s := back s 0
        let r := s.restarts+1
        let low := ((r ^^^ (r-1))/2)+1
        s := {s with restarts := r, sinceRestart := 0, restartAt := 64+32*low}
    | none =>
      match rest with
      | [] => return s.steps.toList
      | l :: tail =>
        if l < 2 || 3851 < l || valueAt s l != 0 then return s.steps.toList
        rest := tail
        s := assign {s with bounds := s.bounds.push s.trail.size} l 0
  return s.steps.toList

private def withUnits (s : Machine) (units : List Nat) : Machine := Id.run do
  let mut state := s
  for l in units do
    let i := state.clauses.size
    state := assign {state with clauses := state.clauses.push #[l]} l (i+1)
  return state

def reconstructed (raw : Array (Array Nat)) (units choices : List Nat) : List Step :=
  run (withUnits (start 1925 raw) units) choices

def caseDB (base : Array Clause) (units : List Nat) : Array Clause :=
  base ++ (units.map fun l => maskClause #[l]).toArray

def caseResult (base : Array Clause) (raw : Array (Array Nat))
    (units choices : List Nat) : Clause :=
  let db := caseDB base units
  let steps := reconstructed raw units choices
  readClause (replay db steps) (db.size + steps.length - 1)

theorem case_unsat {v : Nat → Bool} (base : Array Clause) (raw : Array (Array Nat))
    (units choices : List Nat) (last : caseResult base raw units choices = empty) :
    ¬ Valid v (caseDB base units) := by
  exact refute (caseDB base units) (reconstructed raw units choices)
    ((caseDB base units).size + (reconstructed raw units choices).length - 1) last

def code (i : Nat) (b : Bool) := if b then 2*i else 2*i+1

private theorem single_hold {v : Nat → Bool} (i : Nat) (b : Bool) (hb : v i = b) :
    (maskClause #[code i b]).Holds v := by
  cases b with
  | false =>
    refine ⟨i, Or.inr ⟨?_, hb⟩⟩
    have hdiv : (i * 2 + 1) / 2 = i := by omega
    simp [maskClause, code, varId, Nat.shiftLeft_eq, Nat.mul_comm, hdiv]
  | true =>
    refine ⟨i, Or.inl ⟨?_, hb⟩⟩
    simp [maskClause, code, varId, Nat.shiftLeft_eq, Nat.mul_comm]

theorem valid_more {v : Nat → Bool} (db : Array Clause) (hdb : Valid v db)
    (ls : List (Nat × Bool)) (hl : ∀ p ∈ ls, v p.1 = p.2) :
    Valid v (caseDB db (ls.map (fun p => code p.1 p.2))) := by
  intro c hc
  simp only [caseDB, Array.mem_append, List.mem_toArray, List.mem_map] at hc
  rcases hc with hold | ⟨l, ⟨p,hp,rfl⟩,rfl⟩
  · exact hdb c hold
  · exact single_hold p.1 p.2 (hl p hp)

end OMA.E107TraceSolver



namespace E107VerifiedSelection

private def chooseFrom (keep : Nat → Bool) : Nat → List α → List α
  | _, [] => []
  | i, x :: xs =>
    if keep i then x :: chooseFrom keep (i+1) xs else chooseFrom keep (i+1) xs

private theorem chooseFrom_mem (keep : Nat → Bool) {x : α} (xs : List α) :
    ∀ i, x ∈ chooseFrom keep i xs → x ∈ xs := by
  induction xs with
  | nil => simp [chooseFrom]
  | cons y ys ih =>
    intro i h
    unfold chooseFrom at h
    split at h
    · rcases List.mem_cons.mp h with e | rest
      · exact List.mem_cons.mpr (Or.inl e)
      · exact List.mem_cons_of_mem _ (ih _ rest)
    · exact List.mem_cons_of_mem _ (ih _ h)

/-- Retain exactly the clauses whose original zero-based indices the mask selects. -/
def select (mask : Nat) (rows : Array α) : Array α :=
  (chooseFrom mask.testBit 0 rows.toList).toArray

theorem all_selected {P : α → Prop} {rows : Array α}
    (all : ∀ x ∈ rows, P x) (mask : Nat) : ∀ x ∈ select mask rows, P x := by
  intro x hx
  apply all x
  have mem : x ∈ chooseFrom mask.testBit 0 rows.toList := by
    simpa only [select,List.mem_toArray] using hx
  have orig := chooseFrom_mem mask.testBit rows.toList 0 mem
  exact Array.mem_toList_iff.mp orig

end E107VerifiedSelection

namespace E107VerifiedSelection

theorem all_selected_append {P : α → Prop} {rows extras : Array α}
    (all : ∀ x ∈ rows ++ extras, P x) (mask : Nat) :
    ∀ x ∈ select mask rows ++ extras, P x := by
  intro x hx
  rcases Array.mem_append.mp hx with left | right
  · apply all_selected (fun a ha => all a (Array.mem_append.mpr (Or.inl ha))) mask x left
  · exact all x (Array.mem_append.mpr (Or.inr right))

end E107VerifiedSelection

/- Lazy original clauses and persistent learned clauses. Original clauses are
   demanded only when a resolution step reads them. Every read is covered by
   the same Fleet107 validity predicate; missing learned clauses are tautologies.
   Session sess-20261210-0027-b95b. -/

namespace E107Optimized.LazyResolution

open Fleet107

structure DB where
  baseSize : Nat
  baseRead : Nat → Clause
  learned : PArray Clause := PArray.empty

def DB.size (db : DB) : Nat := db.baseSize + db.learned.size

def DB.push (db : DB) (c : Clause) : DB := { db with learned := db.learned.push c }

def Valid (v : Nat → Bool) (db : DB) : Prop :=
  (∀ i, i < db.baseSize → (db.baseRead i).Holds v) ∧
  PArray.All (fun c => c.Holds v) db.learned

def read (db : DB) (i : Nat) : Clause :=
  if i < db.baseSize then db.baseRead i
  else (db.learned.get? (i - db.baseSize)).getD taut

theorem holds_read {v : Nat → Bool} {db : DB} (hd : Valid v db) (i : Nat) :
    (read db i).Holds v := by
  by_cases hi : i < db.baseSize
  · simpa [read, hi] using hd.1 i hi
  · cases h : db.learned.get? (i - db.baseSize) with
    | none => simpa [read, hi, h] using holds_taut v
    | some c =>
        have hc := PArray.all_get hd.2 (i - db.baseSize) c h
        simpa [read, hi, h] using hc

theorem valid_push {v : Nat → Bool} {db : DB} (hd : Valid v db)
    {c : Clause} (hc : c.Holds v) : Valid v (db.push c) :=
  ⟨hd.1, PArray.all_push hd.2 hc⟩

def withParents (db : DB) : Clause → List Nat → Clause
  | a, [] => a
  | a, i :: rest => withParents db (a.resolve (read db i)) rest

theorem holds_parents {v : Nat → Bool} {db : DB} (hd : Valid v db)
    (parents : List Nat) (a : Clause) (ha : a.Holds v) :
    (withParents db a parents).Holds v := by
  induction parents generalizing a with
  | nil => exact ha
  | cons i rest ih => exact ih _ (Clause.holds_resolve ha (holds_read hd i))

def next (db : DB) (step : Step) : DB :=
  db.push ((withParents db (read db step.first) step.rest).both step.weaken)

theorem valid_next {v : Nat → Bool} {db : DB} (hd : Valid v db) (step : Step) :
    Valid v (next db step) :=
  valid_push hd
    (Clause.holds_both_left _ (holds_parents hd step.rest _ (holds_read hd step.first)))

def replay (db : DB) : List Step → DB
  | [] => db
  | step :: rest => replay (next db step) rest

theorem valid_replay {v : Nat → Bool} (steps : List Step) (db : DB)
    (hd : Valid v db) : Valid v (replay db steps) := by
  induction steps generalizing db with
  | nil => exact hd
  | cons step rest ih => exact ih _ (valid_next hd step)

def traceChecks (db : DB) (steps : List Step) : Bool :=
  decide (read (replay db steps) (db.size + steps.length - 1) = empty)

theorem traceChecks_sound {v : Nat → Bool} (db : DB) (steps : List Step)
    (ok : traceChecks db steps = true) : ¬ Valid v db := by
  intro hd
  have eq : read (replay db steps) (db.size + steps.length - 1) = empty :=
    of_decide_eq_true ok
  exact no_empty (eq ▸ holds_read (valid_replay steps db hd) (db.size + steps.length - 1))

def ofArray (clauses : Array Clause) : DB :=
  ⟨clauses.size, Fleet107.readClause clauses, PArray.empty⟩

theorem valid_ofArray {v : Nat → Bool} {clauses : Array Clause}
    (hc : Fleet107.Valid v clauses) : Valid v (ofArray clauses) :=
  ⟨fun i _ => Fleet107.holds_read hc i, PArray.all_empty _⟩

def ofReader (count : Nat) (reader : Nat → Clause) : DB :=
  ⟨count, reader, PArray.empty⟩

theorem valid_ofReader {v : Nat → Bool} {count : Nat} {reader : Nat → Clause}
    (hc : ∀ i, i < count → (reader i).Holds v) : Valid v (ofReader count reader) :=
  ⟨hc, PArray.all_empty _⟩

def appendArray (db : DB) (clauses : Array Clause) : DB :=
  clauses.toList.foldl DB.push db

theorem valid_fold_push {v : Nat → Bool} (clauses : List Clause) (db : DB)
    (hd : Valid v db) (hc : ∀ c ∈ clauses, c.Holds v) :
    Valid v (clauses.foldl DB.push db) := by
  induction clauses generalizing db with
  | nil => exact hd
  | cons c rest ih =>
      apply ih (db.push c)
      · exact valid_push hd (hc c (by simp))
      · intro d hm
        exact hc d (by simp [hm])

theorem valid_appendArray {v : Nat → Bool} {db : DB} (hd : Valid v db)
    {clauses : Array Clause} (hc : Fleet107.Valid v clauses) :
    Valid v (appendArray db clauses) := by
  apply valid_fold_push clauses.toList db hd
  intro c hm
  exact hc c (Array.mem_toList_iff.mp hm)

def caseDB (db : DB) (units : List Nat) : DB :=
  appendArray db (OMA.E107TraceSolver.caseDB #[] units)

theorem valid_of_array_case {v : Nat → Bool} {base : Array Clause} {units : List Nat}
    (hd : Fleet107.Valid v (OMA.E107TraceSolver.caseDB base units)) :
    Valid v (caseDB (ofArray base) units) := by
  apply valid_appendArray
  · apply valid_ofArray
    intro c hc
    apply hd c
    simp only [OMA.E107TraceSolver.caseDB, Array.mem_append]
    exact Or.inl hc
  · intro c hc
    apply hd c
    simp only [OMA.E107TraceSolver.caseDB, Array.mem_append] at hc ⊢
    rcases hc with h | h
    · simp at h
    · exact Or.inr h

theorem valid_of_reader_case {v : Nat → Bool} {base : Array Clause} {units : List Nat}
    {count : Nat} {reader : Nat → Clause}
    (hd : Fleet107.Valid v (OMA.E107TraceSolver.caseDB base units))
    (eq : (List.range count).map reader = base.toList) :
    Valid v (caseDB (ofReader count reader) units) := by
  apply valid_appendArray
  · apply valid_ofReader
    intro i hi
    have hm : reader i ∈ (List.range count).map reader :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    rw [eq] at hm
    apply hd (reader i)
    simp only [OMA.E107TraceSolver.caseDB, Array.mem_append]
    exact Or.inl (Array.mem_toList_iff.mp hm)
  · intro c hc
    apply hd c
    simp only [OMA.E107TraceSolver.caseDB, Array.mem_append] at hc ⊢
    rcases hc with h | h
    · simp at h
    · exact Or.inr h

theorem valid_more {v : Nat → Bool} (db : DB) (hd : Valid v db)
    (pairs : List (Nat × Bool)) (hp : ∀ p ∈ pairs, v p.1 = p.2) :
    Valid v (caseDB db (pairs.map (fun p => OMA.E107TraceSolver.code p.1 p.2))) := by
  apply valid_appendArray hd
  apply OMA.E107TraceSolver.valid_more #[] _ pairs hp
  intro c hc
  simp at hc

end E107Optimized.LazyResolution

namespace E107PackedRawB95b

/- This literal is untrusted certificate reconstruction data. Any generated
trace must still pass the sound resolution checker against the semantic base. -/
private def packed : Nat := 0x3bb4000000e0d0000003744000000dc900044df01800112fc06000447f018001107c0600044defd800112fbf6000447efd8001107bf6000460efb80010e7bd6000437ef580010cfbd600042def58001097bd6000439ef180010dfbc6000433ef180010b7bc6000425ef18001183bbe000435eef80010c7bbe00042beef800108fbbe000439eeb80010dfbae000433eeb80010b7bae000425eeb800117bba6000435ee980010c7ba600042bee9800108fba600045cee7800116bb9e000415ee1800103fb860003fdee1800104fb6e00040dedb8001017b6e0003fbedb8001057b5e00040fed78000ff7b5e000413ed58001037b56000405ed58000fefb560003f9ed38000fc7b0e0003efec38000fafb0e0003e5ec38000f77b0e0003d3ec38000fc7afe0003efebf8000fafafe0003e5ebf8000f77afe0003d3ebf8001183af60003edebd8000fa7af60003e3ebd8000f6faf60003d1ebd8000fc7ae60003efeb98000fafae60003e5eb98000f77ae60003d3eb9800117bade0003edeb78000fa7ade0003e3eb78000f6fade0003d1eb78001173ad600045aeb58000f9fad60003e1eb58000f67ad60003cfeb58000fc7ac60003efeb18000fafac60003e5eb18000f77ac60003d3eb18001163abe0003edeaf8000fa7abe0003e3eaf8000f6fabe0003d1eaf800115bab6000454ead8000f9fab60003e1ead8000f67ab60003cfead800114baae000450eab800113baae0003dfeab8000f5faae0003cdeab8000fc7a9e0003efea78000fafa9e0003e5ea78000f77a9e0003d3ea78000fb7a960003e9ea58000f8fa960003dbea58000f47a9600044aea38001123a8e0003e7ea38000f87a8e0003d9ea38000f3fa8e000446ea18001113a86000442ea18000f7fa860003d7ea18000f37a860003b9e998000edfa660003b3e998000eb7a660003a5e998000e07a660003b9e958000edfa560003b3e958000eb7a560003a5e958000e07a56000460e938000ed7a4e0003b1e938000eafa4e0003a3e938000dffa4e0003b9e8f8000edfa3e0003b3e8f8000eb7a3e0003a5e8f8000e07a3e00045ee8d8000ed7a360003b1e8d8000eafa360003a3e8d8000dffa3600045ce8b800116ba2e0003afe8b8000ea7a2e0003a1e8b8000df7a2e0003b9e878000edfa1e0003b3e878000eb7a1e0003a5e878000e07a1e000458e858000ed7a160003b1e858000eafa160003a3e858000dffa16000456e838001153a0e0003afe838000ea7a0e0003a1e838000df7a0e000452e818001143a0600044ee818000e9fa0600039fe818000defa060003b9e7d8000edf9f60003b3e7d8000eb79f60003a5e7d8000e079f60003b5e7b8000ec79ee0003abe7b8000e8f9ee00037fe7b8000ebf9e60003a9e798000e879e600037de798000e9f9de00039fe778000def9de000440e7580010fb9d600043ce7580010eb9d6000379e758000dc798600036fe618000daf986000365e618000d77986000353e618000ce7986000329e618000dc797600036fe5d8000daf976000365e5d8000d77976000353e5d8000ce7976000329e5d800118396e00036de5b8000da796e000363e5b8000d6f96e000351e5b8000cdf96e000327e5b8000dc795e00036fe578000daf95e000365e578000d7795e000353e578000ce795e000329e57800117b95600036de558000da7956000363e558000d6f956000351e558000cdf956000327e55800117394e00045ae538000d9f94e000361e538000d6794e00034fe538000cd794e000325e538000dc793e00036fe4f8000daf93e000365e4f8000d7793e000353e4f8000ce793e000329e4f800116393600036de4d8000da7936000363e4d8000d6f936000351e4d8000cdf936000327e4d800115b92e000454e4b8000d9f92e000361e4b8000d6792e00034fe4b8000cd792e000325e4b800114b926000450e49800113b92600035fe498000d5f92600034de498000ccf926000323e498000dc791600036fe458000daf916000365e458000d77916000353e458000ce7916000329e45800113390e00036de438000da790e000363e438000d6f90e000351e438000cdf90e000327e43800112b906000448e418000d9f906000361e418000d6790600034fe418000cd7906000325e41800111b8fe000444e3f800110b8fe00035fe3f8000d5f8fe00034de3f8000ccf8fe000323e3f80011038f600043ee3d80010f38f600043ae3d8000d578f600034be3d8000cc78f6000321e3d8000dc78e600036fe398000daf8e6000365e398000d778e6000353e398000ce78e6000329e3980010e38de00036de378000da78de000363e378000d6f8de000337e378000c9f8de000436e3580010d38d6000367e358000d878d6000359e358000cd78d6000325e3580010cb8ce000430e3380010bb8ce00035fe338000d5f8ce000333e338000c8f8ce00042ce3180010ab8c6000428e31800109b8c6000355e318000cc78c6000321e3180010938be000422e2f80010838be00041ee2f80010738be00032fe2f8000c5f866000315e198000c4786600030be198000c0f8660002f9e198000b7f8660002cfe198000af7866000317e158000c57856000311e158000c2f856000303e158000be78560002dfe158000b3f8560002bde15800118384e000313e138000c3f84e000309e138000c0784e0002f7e138000b7784e0002cde138000aef84e000317e0f8000c5783e000311e0f8000c2f83e000303e0f8000be783e0002dfe0f8000b3f83e0002bde0f800117b836000313e0d8000c3f836000309e0d8000c078360002f7e0d8000b778360002cde0d8000aef83600045ce0b800116b82e00030de0b8000c1f82e0002ffe0b8000bd782e0002dbe0b8000b2f82e0002b9e0b8000c5f81e000315e078000c4781e00030be078000c0f81e0002f9e078000b7f81e0002cfe078000af781e000458e058000c4f81600030fe058000c27816000301e058000bdf8160002dde058000b378160002bbe05800115b80e000454e038000c3780e000307e038000bff80e0002f5e038000b6f80e0002cbe038000ae780e000452e01800114380600044ee018000c178060002fde018000bcf8060002d9e018000b278060002b7e018000c5f7f6000315dfd8000c477f600030bdfd8000c0f7f60002f9dfd8000b7f7f60002cfdfd8000af77f600044cdfb8000c4f7ee00030fdfb8000c277ee000301dfb8000bdf7ee0002dddfb8000b377ee0002bbdfb800112b7e6000448df98000c377e6000307df98000bff7e60002f5df98000b6f7e60002cbdf98000ae77e6000446df780011137de000442df78000c177de0002fddf78000bcf7de0002d9df78000b277de0002b7df780011037d600043edf580010f37d600043adf58000bef7d60002f1df58000b5f7d60002c7df58000ad77d6000317df18000c577c6000311df18000c2f7c6000303df18000be77c60002dfdf18000b3f7c60002bddf180010e37be000313def8000c3f7be000309def8000c077be0002dddef8000b377be0002bbdef80010db7b6000434ded8000c377b6000307ded8000bff7b60002f5ded8000b6f7b60002cbded8000ae77b6000432deb80010c37ae00042edeb8000c177ae0002fddeb8000bcf7ae0002d9deb8000b277ae0002b7deb80010b37a600042ade980010a37a6000426de98000bef7a60002f1de98000b5f7a60002c7de98000ad77a6000424de7800108b79e000420de7800107b79e00041cde78000bbf79e0002d5de78000b1779e0002b3de7800105b77e00030dddf8000c1f77e0002ffddf8000bd777e0002dbddf8000b2f77e0002b9ddf800104b776000410ddd8000c177760002fdddd8000bcf7760002d9ddd8000b277760002b7ddd800103376e00040addb800102376e0002fbddb8000bc776e0002d7ddb8000b1f76e0002b5ddb8001013766000402dd980010037660003fedd98000bbf7660002d5dd98000b177660002b3dd98000ff375e0003fadd78000fe375e0003f6dd78000fd375e0003f2dd78000b4f75e000317dd38000c5774e000311dd38000c2f74e000303dd38000be774e0002dfdd38000b3f74e0002bddd38000fc3746000313dd18000c3f746000309dd18000c077460002f7dd18000b777460002cddd18000aef7460003eedcf8000fb373e00030ddcf8000c1f73e0002ffdcf8000bd773e0002dbdcf8000b2f73e0002b9dcf8000fab7360003e8dcd8000f9b736000305dcd8000bf77360002f3dcd8000b677360002c9dcd8000adf7360003e4dcb8000f8b72e0003e0dcb8000f7b72e0002fbdcb8000bc772e0002d7dcb8000b1f72e0002b5dcb8000f737260003dadc98000f637260003d6dc98000f537260002a9dbf8000a9f6fe0002a3dbf8000a776fe000295dbf8000a2f6fe000271dbf80009876fe00024fdbf80008ef6fe0002a9dbb8000a9f6ee0002a3dbb8000a776ee000295dbb8000a2f6ee000271dbb80009876ee00024fdbb80008ef6ee000460db98000a976e60002a1db98000a6f6e6000293db98000a276e600026fdb9800097f6e600024ddb980008e76e60002a9db58000a9f6d60002a3db58000a776d6000295db58000a2f6d6000271db580009876d600024fdb580008ef6d600045edb38000a976ce0002a1db38000a6f6ce000293db38000a276ce00026fdb3800097f6ce00024ddb380008e76ce00045cdb1800116b6c600029fdb18000a676c6000291db18000a1f6c600026ddb180009776c600024bdb180008df6c60002a9dad8000a9f6b60002a3dad8000a776b6000295dad8000a2f6b6000271dad80009876b600024fdad80008ef6b6000458dab8000a976ae0002a1dab8000a6f6ae000293dab8000a276ae00026fdab800097f6ae00024ddab80008e76ae000456da980011536a600029fda98000a676a6000291da98000a1f6a600026dda980009776a600024bda980008df6a6000452da7800114369e00044eda78000a5f69e00028fda78000a1769e00026bda7800096f69e000249da780008d769e0002a9da38000a9f68e0002a3da38000a7768e000295da38000a2f68e000271da3800098768e00024fda380008ef68e00044cda18000a976860002a1da18000a6f686000293da18000a2768600026fda1800097f68600024dda180008e768600044ad9f800112367e00029fd9f8000a6767e000291d9f8000a1f67e00026dd9f800097767e00024bd9f80008df67e000446d9d8001113676000442d9d8000a5f67600028fd9d8000a1767600026bd9d800096f676000249d9d80008d7676000440d9b80010fb66e00043cd9b80010eb66e00028dd9b8000a0f66e000269d9b800096766e000247d9b80008cf66e0002a9d978000a9f65e0002a3d978000a7765e000295d978000a2f65e000271d97800098765e00024fd9780008ef65e000438d958000a976560002a1d958000a6f656000293d9580009bf65600025fd958000937656000239d9580010db64e000434d938000a7f64e000299d938000a4764e000287d9380009b764e00025dd93800092f64e000237d9380010cb646000430d9180010bb646000297d918000a3f64600026bd91800096f646000249d9180008d764600042cd8f80010ab63e000428d8f800109b63e00028dd8f8000a0f63e000269d8f800096763e000247d8f80008cf63e000424d8d800108b636000420d8d800107b63600041cd8d8000a07636000267d8d800095f636000245d8d80008c76360002a5d878000a8761e00029bd878000a4f61e000289d8780009bf61e00025fd87800093761e000239d87800105b61600029fd858000a67616000291d858000a1f61600026dd85800097761600024bd8580008df616000412d83800104360e000297d838000a3f60e000285d8380009af60e00025bd83800092760e000235d83800103360600040ad81800102360600028dd818000a0f606000269d818000967606000247d8180008cf606000404d7f800100b5fe000400d7f8000ffb5fe000281d7f800099f5fe000257d7f80009175fe000231d7f8000ff35f60003fad7d8000fe35f60003f6d7d8000fd35f60003f2d7d80009975f6000243d7d80008bf5f60002a9d798000a9f5e60002a3d798000a775e6000295d798000a2f5e6000271d7980009875e600024fd7980008ef5e60003f0d778000a975de0002a1d778000a6f5de000293d778000a275de00026fd77800097f5de00024dd7780008e75de0003eed758000fb35d600029fd758000a675d6000291d758000a1f5d600026dd7580009775d600024bd7580008df5d60003ead738000fa35ce0003e6d738000a5f5ce00028fd738000a175ce00026bd73800096f5ce000249d7380008d75ce0003e4d718000f8b5c60003e0d718000f7b5c600028dd718000a0f5c6000269d7180009675c6000247d7180008cf5c60003dcd6f8000f6b5be0003d8d6f8000f5b5be0003d4d6f8000a075be000267d6f800095f5be000245d6f80008c75be0003d2d6d8000f435b60003ced6d8000f335b60003cad6d8000f235b60003bad6b8000aa759e0002a7d678000a8f59e00029dd678000a5759e00028bd6780009c759e000261d67800093f59e00023bd678000a975960002a1d658000a6f596000293d658000a2759600026fd65800097f59600024dd6580008e75960003b6d638000ed358e00029fd638000a6758e000291d638000a1f58e00026dd63800097758e00024bd6380008df58e0003b2d618000ec35860003aed618000a5f58600028fd618000a1758600026bd61800096f586000249d6180008d75860003acd5f8000eab57e0003a8d5f8000e9b57e00028dd5f8000a0f57e000269d5f800096757e000247d5f80008cf57e0003a4d5d8000e8b5760003a0d5d8000e7b57600039cd5d8000a07576000267d5d800095f576000245d5d80008c757600039ad5b8000e6356e000396d5b8000e5356e000392d5b8000e4356e000265d5b800090f56e00022fd5b8000e0b566000380d578000dfb55e00037cd578000deb55e000378d578000ddb55e000460d4b800088752e00021dd4b800085f52e00020fd4b800081752e0001ebd4b800076f52e0001c9d4b80006d752e00019fd4b800117b516000221d458000877516000217d45800083f516000205d4580007af5160001dbd4580007275160001b5d45800067f51600045cd43800116b50e00021bd43800085750e00020dd43800080f50e0001e9d43800076750e0001c7d4380006cf50e00019dd4380011634f6000221d3d80008774f6000217d3d800083f4f6000205d3d80007af4f60001dbd3d80007274f60001b5d3d800067f4f6000456d3b80011534ee00021bd3b80008574ee00020dd3b800080f4ee0001e9d3b80007674ee0001c7d3b80006cf4ee00019dd3b800114b4e6000450d39800113b4e6000213d39800082f4e6000201d39800079f4e60001d7d3980007174e60001b1d39800066f4e600044cd3380008874ce00021dd33800085f4ce00020fd3380008174ce0001ebd33800076f4ce0001c9d3380006d74ce00019fd33800112b4c6000448d31800086f4c6000215d3180008374c6000203d3180007a74c60001d9d31800071f4c60001b3d3180006774c6000446d2f80011134be000442d2f800084f4be00020bd2f80008074be0001e7d2f800075f4be0001c5d2f80006c74be00019bd2f80011034b600043ed2d80010f34b600043ad2d80008274b60001ffd2d80007974b60001d5d2d800070f4b60001afd2d80006674b6000438d27800088749e00021dd27800085f49e00020fd27800081749e0001ebd27800076f49e0001c9d2780006d749e00019fd2780010db496000434d25800086f496000215d258000837496000203d2580007a74960001d9d25800071f4960001b3d258000677496000432d2380010c348e00042ed23800084f48e00020bd23800080748e0001e7d23800075f48e0001c5d2380006c748e00019bd2380010b348600042ad2180010a3486000426d2180008274860001ffd2180007974860001d5d21800070f4860001afd218000667486000424d1f800108b47e000420d1f800107b47e00041cd1f80007f747e0001e3d1f800074f47e0001c1d1f80006b747e000197d1f800105b45e00021bd17800085745e00020dd17800080f45e0001e9d17800076745e0001c7d1780006cf45e00019dd17800104b456000410d15800084f45600020bd1580008074560001e7d15800075f4560001c5d1580006c745600019bd15800103344e00040ad13800102344e000209d1380007ff44e0001e5d13800075744e0001c3d1380006bf44e000199d138001013446000402d1180010034460003fed1180007f74460001e3d11800074f4460001c1d1180006b7446000197d118000ff343e0003fad0f8000fe343e0003f6d0f8000fd343e0003f2d0f800078743e0001bfd0f80006af43e000195d0f8000fc3426000221d098000877426000217d09800083f426000205d0980007af4260001dbd0980007274260001b5d09800067f4260003eed078000fb341e00021bd07800085741e00020dd07800080f41e0001e9d07800076741e0001c7d0780006cf41e00019dd078000fab4160003e8d058000f9b416000213d05800082f416000201d05800079f4160001d7d0580007174160001b1d05800066f4160003e4d038000f8b40e0003e0d038000f7b40e000209d0380007ff40e0001e5d03800075740e0001c3d0380006bf40e000199d038000f734060003dad018000f634060003d6d018000f534060001fdd01800078f4060001d3d0180007074060001add01800065f4060003d2cff8000f433fe0003cecff8000f333fe0003cacff8000f233fe0001e1cff80006ff3fe0001abcff80006573fe0003bacfd80008873de00021dcf7800085f3de00020fcf780008173de0001ebcf7800076f3de0001c9cf780006d73de00019fcf78000edb3d60003b4cf5800086f3d6000215cf580008373d6000203cf580007a73d60001d9cf5800071f3d60001b3cf580006773d60003b2cf38000ec33ce0003aecf3800084f3ce00020bcf380008073ce0001e7cf3800075f3ce0001c5cf380006c73ce00019bcf38000eb33c60003aacf18000ea33c60003a6cf180008273c60001ffcf180007973c60001d5cf1800070f3c60001afcf180006673c60003a4cef8000e8b3be0003a0cef8000e7b3be00039ccef80007f73be0001e3cef800074f3be0001c1cef80006b73be000197cef8000e6b3b6000398ced8000e5b3b6000394ced8000e4b3b6000390ced80007873b60001bfced80006af3b6000195ced8000e0b3ae000380ce98000dfb3a600037cce98000deb3a6000378ce98000ddb3a60001cdce980006ef3a60001a7ce980006473a6000370ce38000dbb38600036cce1800086f386000215ce18000837386000203ce180007a73860001d9ce1800071f3860001b3ce1800067738600036acdf8000da337e000366cdf800084f37e00020bcdf800080737e0001e7cdf800075f37e0001c5cdf80006c737e00019bcdf8000d93376000362cdd8000d8337600035ecdd80008273760001ffcdd80007973760001d5cdd800070f3760001afcdd800066737600035ccdb8000d6b36e000358cdb8000d5b36e000354cdb80007f736e0001e3cdb800074f36e0001c1cdb80006b736e000197cdb8000d4b366000350cd98000d3b36600034ccd98000d2b366000348cd980007873660001bfcd980006af366000195cd98000d0335e00033ecd78000cf335e00033acd7800077f35e000338cd58000cdb356000334cd58000ccb356000330cd58000cbb35600032ccd580007373560001bbcd5800069f356000191cd58000ca334e000326cd38000c9334e000322cd38000c8334e00031ecd38000c6334e000460cc7800117b30600045ccbf800116b2fe00017fcbf80005e72fe000171cbf800059f2fe00014dcbf80004f72fe00012bcbf800045f2fe000101cbf80003a72fe000458cb9800115b2de000454cb780005ff2de000179cb780005c72de000167cb780005372de00013dcb780004af2de000117cb780004072de0000e9cb7800114b2d6000450cb5800113b2d6000177cb580005bf2d6000165cb5800052f2d600013bcb580004a72d6000115cb580003ff2d60000e7cb580011332be00044acad80011232b600017fcad80005e72b6000171cad800059f2b600014dcad80004f72b600012bcad800045f2b6000101cad80003a72b6000446cab80011132ae000442cab80005df2ae00016fcab80005972ae00014bcab80004ef2ae000129cab80004572ae0000ffcab800039f2ae000440ca980010fb2a600043cca980010eb2a600016dca9800058f2a6000149ca980004e72a6000127ca9800044f2a60000fdca980003972a6000438ca380010db286000434ca180005ff286000179ca180005c7286000167ca1800053728600013dca180004af286000117ca180004072860000e9ca180010cb27e000430c9f80010bb27e000177c9f80005bf27e000165c9f800052f27e00013bc9f80004a727e000115c9f80003ff27e0000e7c9f80010b327600042ac9d80010a3276000426c9d80005b7276000163c9d8000527276000139c9d800049f276000113c9d80003f72760000e5c9d800109326e000422c9b800108326e00041ec9b800107326e000161c9b800051f26e000137c9b800049726e000111c9b80003ef26e0000e3c9b800105b24e00017fc9380005e724e000171c93800059f24e00014dc9380004f724e00012bc93800045f24e000101c9380003a724e000412c918001043246000177c9180005bf246000165c91800052f24600013bc9180004a7246000115c9180003ff2460000e7c91800103323e00040ac8f800102323e00016dc8f800058f23e000149c8f80004e723e000127c8f800044f23e0000fdc8f800039723e000404c8d800100b236000400c8d8000ffb236000161c8d800051f236000137c8d8000497236000111c8d80003ef2360000e3c8d8000ff322e0003fac8b8000fe322e0003f6c8b8000fd322e0003f2c8b800051722e000123c8b800043f22e0000f9c8b800038722e0003f0c858000fbb20e0003ecc8380005ff20e000179c8380005c720e000167c83800053720e00013dc8380004af20e000117c83800040720e0000e9c838000fab2060003e8c818000f9b206000177c8180005bf206000165c81800052f20600013bc8180004a7206000115c8180003ff2060000e7c818000f931fe0003e2c7f8000f831fe0003dec7f80005b71fe000163c7f80005271fe000139c7f800049f1fe000113c7f80003f71fe0000e5c7f8000f731f60003dac7d8000f631f60003d6c7d8000f531f6000161c7d800051f1f6000137c7d80004971f6000111c7d80003ef1f60000e3c7d8000f4b1ee0003d0c7b8000f3b1ee0003ccc7b8000f2b1ee0003c8c7b80005171ee000123c7b800043f1ee0000f9c7b80003871ee0003bac798000ee31ce0003b6c718000ed31c600017fc7180005e71c6000171c71800059f1c600014dc7180004f71c600012bc71800045f1c6000101c7180003a71c60003b2c6f8000ec31be0003aec6f80005df1be00016fc6f80005971be00014bc6f80004ef1be000129c6f80004571be0000ffc6f800039f1be0003acc6d8000eab1b60003a8c6d8000e9b1b600016dc6d800058f1b6000149c6d80004e71b6000127c6d800044f1b60000fdc6d80003971b60003a4c6b8000e8b1ae0003a0c6b8000e7b1ae00039cc6b80005871ae000147c6b80004df1ae000125c6b80004471ae0000fbc6b800038f1ae00039ac698000e631a6000396c698000e531a6000392c698000e431a6000145c69800048f1a600010fc6980003e71a60000e1c698000e0b19e000380c658000dfb19600037cc658000deb196000378c658000ddb196000131c65800047f19600010bc6580003d71960000ddc658000dc317e00036ec5d8000db317600017fc5d80005e7176000171c5d800059f17600014dc5d80004f717600012bc5d800045f176000101c5d80003a717600036ac5b8000da316e000366c5b80005df16e00016fc5b800059716e00014bc5b80004ef16e000129c5b800045716e0000ffc5b800039f16e000364c598000d8b166000360c598000d7b16600016dc59800058f166000149c5980004e7166000127c59800044f1660000fdc59800039716600035cc578000d6b15e000358c578000d5b15e000354c57800058715e000147c5780004df15e000125c57800044715e0000fbc57800038f15e000352c558000d4315600034ec558000d3315600034ac558000d23156000145c55800048f15600010fc5580003e71560000e1c558000d0314e00033ec538000cf314e00033ac53800050f14e000338c518000cdb146000334c518000ccb146000330c518000cbb14600032cc5180004c714600011fc51800042f1460000f5c518000377146000328c4f8000c9b13e000324c4f8000c8b13e000320c4f8000c7b13e000318c4f800042713e0000f3c4f800036f13e000316c498000c5311e000312c478000c4311600030ec458000c33116000177c4580005bf116000165c45800052f11600013bc4580004a7116000115c4580003ff1160000e7c458000c2b10e000308c438000c1b10e000304c4380005b710e000163c43800052710e000139c43800049f10e000113c4380003f710e0000e5c438000c0b106000300c418000bfb1060002fcc418000beb106000161c41800051f106000137c418000497106000111c4180003ef1060000e3c418000be30fe0002f6c3f8000bd30fe0002f2c3f8000bc30fe0002eec3f80005170fe000123c3f800043f0fe0000f9c3f80003870fe0002e6c3d8000b930f60002e2c3d8000b830f6000143c3d8000b7b0ee0002dcc3b8000b6b0ee0002d8c3b8000b5b0ee0002d4c3b8000b4b0ee000131c3b800047f0ee00010bc3b80003d70ee0000ddc3b8000b3b0e60002ccc398000b2b0e60002c8c398000b1b0e60002c4c398000afb0e600011dc398000af30de0002bac378000ae30de0002b6c378000ad30de0002b2c378000ac30de0002acc378000aab0de000460c2b800117b09600045cc23800116b08e000458c1d800115b06e000454c1b800114b066000450c19800113b0660000c1c1980002e70660000afc198000257066000085c1980001cf06600005fc198000127066000031c19800005f06600044cc13800112b046000448c11800111b03e000444c0f800110b03e0000c1c0f80002e703e0000afc0f800025703e000085c0f80001cf03e00005fc0f800012703e000031c0f800005f03e000440c0d80010fb03600043cc0d80010eb0360000b7c0d80002b7036000093c0d800020f036000071c0d8000177036000047c0d80000bf036000015c0d80010e301e000436c0580010d3016000432c0380010c300e00042ec03800030700e0000b9c0380002bf00e000095c03800021700e000073c03800017f00e000049c0380000c700e000017c0380010b300600042ac0180010a3006000426c0180002df0060000adc01800024f006000083c0180001c700600005dc01800011f00600002fc018000057006000424bff800108affe000420bff800107affe00041cbff80002aeffe000091bff8000206ffe00006fbff800016effe000045bff80000b6ffe000013bff800105afde000412bf58001042fd60000c1bf580002e6fd60000afbf58000256fd6000085bf580001cefd600005fbf58000126fd6000031bf5800005efd600040cbf3800102afce000408bf380002defce0000adbf3800024efce000083bf380001c6fce00005dbf3800011efce00002fbf38000056fce000404bf1800100afc6000400bf18000ffafc60000abbf18000246fc6000081bf180001befc600005bbf18000116fc600002dbf1800004efc60003fcbef8000feafbe0003f8bef8000fdafbe0003f4bef8000fcafbe00008fbef80001b6fbe000059bef800010efbe00002bbef8000046fbe0003f0be98000fbaf9e0003ecbe78000faaf960003e8be58000f9af960000c1be580002e6f960000afbe58000256f96000085be580001cef9600005fbe58000126f96000031be5800005ef960003e4be38000f8af8e0003e0be38000f7af8e0000b7be380002b6f8e000093be3800020ef8e000071be38000176f8e000047be380000bef8e000015be38000f72f860003dabe18000f62f860003d6be18000f52f860000abbe18000246f86000081be180001bef8600005bbe18000116f8600002dbe1800004ef860003d2bdf8000f42f7e0003cebdf8000f32f7e0003cabdf8000f22f7e00008fbdf80001b6f7e000059bdf800010ef7e00002bbdf8000046f7e0003babdd8000ee2f5e0003b6bd58000ed2f560003b2bd38000ec2f4e0003aebd38000306f4e0000b9bd380002bef4e000095bd38000216f4e000073bd3800017ef4e000049bd380000c6f4e000017bd38000eb2f460003aabd18000ea2f460003a6bd180002def460000adbd1800024ef46000083bd180001c6f4600005dbd1800011ef4600002fbd18000056f460003a4bcf8000e8af3e0003a0bcf8000e7af3e00039cbcf80002aef3e000091bcf8000206f3e00006fbcf800016ef3e000045bcf80000b6f3e000013bcf8000e6af36000398bcd8000e5af36000394bcd8000e4af36000390bcd800023ef3600006dbcd8000166f36000043bcd80000aef36000011bcd8000e0af2e000380bc98000dfaf2600037cbc98000deaf26000378bc98000ddaf2600007bbc980001a6f26000055bc980000fef26000027bc98000036f26000370bc38000dbaf0600036cbc18000daaefe000368bbf8000d9aefe0000c1bbf80002e6efe0000afbbf8000256efe000085bbf80001ceefe00005fbbf8000126efe000031bbf800005eefe000364bbd8000d8aef6000360bbd8000d7aef60000b7bbd80002b6ef6000093bbd800020eef6000071bbd8000176ef6000047bbd80000beef6000015bbd8000d72eee00035abbb8000d62eee000356bbb8000d52eee0000abbbb8000246eee000081bbb80001beeee00005bbbb8000116eee00002dbbb800004eeee000352bb98000d42ee600034ebb98000d32ee600034abb98000d22ee600008fbb980001b6ee6000059bb9800010eee600002bbb98000046ee6000340bb78000cfaede00033cbb78000ceaede00008dbb78000ce2ed6000336bb58000cd2ed6000332bb58000cc2ed600032ebb58000cb2ed600007bbb580001a6ed6000055bb580000feed6000027bb58000036ed6000328bb38000c9aece000324bb38000c8aece000320bb38000c7aece000318bb3800014eece00003dbb38000096ece00000bbb38000c5aeb6000314bab8000c4aeae000310ba98000c3aea600030cba98000306ea60000b9ba980002beea6000095ba98000216ea6000073ba9800017eea6000049ba980000c6ea6000017ba98000c2ae9e000308ba78000c1ae9e000304ba780002dee9e0000adba7800024ee9e000083ba780001c6e9e00005dba7800011ee9e00002fba78000056e9e000302ba58000c02e960002feba58000bf2e960002faba580002aee96000091ba58000206e9600006fba5800016ee96000045ba580000b6e96000013ba58000be2e8e0002f6ba38000bd2e8e0002f2ba38000bc2e8e0002eeba3800023ee8e00006dba38000166e8e000043ba380000aee8e000011ba38000b9ae860002e4ba18000b8ae860002e0ba18000236e860002deb9f8000b72e7e0002dab9f8000b62e7e0002d6b9f8000b52e7e0002d2b9f80001eee7e000069b9f8000156e7e00003fb9f800009ee7e00000db9f8000b3ae760002ccb9d8000b2ae760002c8b9d8000b1ae760002c4b9d8000afae76000067b9d80000f6e76000025b9d800002ee760002bcb9b8000aeae6e0002b8b9b8000adae6e0002b4b9b8000acae6e0002b0b9b8000ab2e6e0002aab9b8000146e6e00003bb9b800008ee6e000009b9b8000aa2e560002a6b938000a92e4e0002a2b918000a82e4600029eb918000306e460000b9b9180002bee46000095b918000216e46000073b91800017ee46000049b9180000c6e46000017b918000a72e3e00029ab8f8000a62e3e000296b8f80002dee3e0000adb8f800024ee3e000083b8f80001c6e3e00005db8f800011ee3e00002fb8f8000056e3e000294b8d8000a4ae36000290b8d8000a3ae3600028cb8d80002aee36000091b8d8000206e3600006fb8d800016ee36000045b8d80000b6e36000013b8d8000a2ae2e000288b8b8000a1ae2e000284b8b8000a0ae2e000280b8b800023ee2e00006db8b8000166e2e000043b8b80000aee2e000011b8b80009dae26000274b8980009cae2600008db8980009c2e1e00026eb8780009b2e1e00026ab8780009a2e1e000266b878000992e1e00007bb8780001a6e1e000055b8780000fee1e000027b878000036e1e000260b85800097ae1600025cb85800096ae16000258b85800095ae16000250b85800019ee16000053b858000096e1600000bb85800093ae0e00024cb83800092ae0e000248b83800091ae0e000244b83800090ae0e00023eb8380008f2e0e000051b8380000eee0e000023b838000026e0e00023ab8180008e2e06000236b8180008d2e06000232b8180008c2e0600022eb8180008aae06000228b81800089ae06000459b798001162dde000461b6f8001156dc6000454b6f8001136db600044cb6b8003c0edb6000f02b6b800112eda6000f03b698003c0ad9ef00460b65c001186d8e000449b658001122d8e000f03b618003c0ad7ef0045eb5dc00117ed6eefc45cb59c001176d5eefa45ab59c00116ed5e000443b59800110ad5e000439b5580010e2d4e000ef7b558003bdad4e000437b5180010dad3e000ef7b518003bdad3eef4460b4dc001186d2e000435b4d80010d2d2e000ef3b4d8003bcad2e000ef7b498003bdad1eef445eb45c00117ed0e000431b458003bced16000ef2b43bbc1172d0700045db3fbbb916ad0700045bb3f80010bed0600042eb3f8003bdecf6000ef6b3bbbd1162ce7000459b378003bcece6000ef2b37bbc115acd7000457b33bbb9152cd7000455b3380010a6cd6000428b33bba914acc7000453b2fbba1142cc7000451b2fbb9913acc700044fb2f800109ecc6000426b2f800106acae000ee3b2d8003b8acae000418b278003b8eca6000ee2b27bb81182c97000461b23800105ec96000416b238003b7ec96000edeb238001052c7e000ee3b218003b8ac7eee045eb1dc00117ec6e000413b1d800104ac6e000edfb1d8003b7ac6e00045db17bb6916ac6700045bb178001046c66000410b178003b66c66000ed8b17800103ac4e000ee3b158003b8ac4eee0458b11c001166c3e00040db118001032c3e000edfb118003b7ac3e000457b0bbb69152c37000455b0b800102ec3600040ab0b8003b66c36000ed8b0bbb5914ac27000453b07bb51142c27000451b07bb4913ac2700044fb078001026c26000408b078003b46c26000ee2b038001136bfe000edfb018003b7abfe00044bafb8001126bee000ed9afd8003b62bee000447af78001116bde000443af78003b42bde000441af380010febce00043daf380010eebce0003ffaf58000ffabce0003f1af18003b16bc6000ec4aef8000fbebb60003eeaeb8003b16bb6000ec4aebbb09182ba7000461ae78000fb6ba60003ecae78003b06ba6000ec0ae78000faeb960003eaae38003b16b96000ec4ae3bb0917ab870003e9ae18000fa2b7e000ec1ae18003b02b7eebe45caddc001176b6eebc45aaddc00116eb6e0003e7add8000f9ab6e000ebbadd8003aeab6e0003e5ad98003b16b66000ec4ad7bb09162b570003e3ad58003b06b56000ec0ad3baf915ab47ebc454ad1c000f86b460003e0acf8003aeeb46000ebaacfbae114ab37000453acbbad9142b37000451acbbad113ab3700044facb8000f7eb360003deacb8003acab2e000ec5ac9bb09132b170003dbac58003b06b16ebe44aac1faf1122b070003d9ac18003aeeb06eb8446abdfad9112af7eb4442abdc000f5eaf6eb0440ab9fab90faae7eac43cab9faa90eaae70003d5ab98003b16ad6ec2438ab1c003b06ac6ebe436aadfaf10d2ab7000ebbaadbae10caaa7eb6430aa9fad10baaa7000eb3aa9bac10b2a97eae42aaa5fab10a2a97eaa426aa5fa99092a87ea4422aa1fa89082a87ea041eaa1c000ee6a76000e9ba9d8003a6aa6e0003b7a998000edaa5e000e9ba998003a6aa5ee98460a95c001186a4e0003b5a958000ed2a4e000e97a958003a5aa4e0003b3a918000ecaa3e000e9ba918003a6aa3ee9845ea8dc00117ea2e0003b1a8d8000ec2a2e000e97a8d8003a5aa2ee9445ca89c001176a1ee9245aa89c00116ea1e0003afa898000ebaa1e000e91a898003a42a1e0003ada858000eb2a0e000e9ba858003a6aa0ee98458a81c0011669fe0003aba818000eaa9fe000e97a818003a5a9fee94456a7dc00115e9eee92454a7dc0011569ee0003a9a7d8000ea29ee000e91a7d8003a429eee8e452a79c00114e9dee8c450a79c0011469dee8a44ea79c00113e9de0003a7a798000e9a9de000e89a798003a229de000e9ba758003a6a9cee9844ca71c0011369be0003a3a718000e8a9be000e97a718003a5a9bee9444aa6dc00112e9aee92448a6dc0011269ae0003a1a6d8000e829ae000e91a6d8003a429aee8e446a69c00111e99ee8c444a69c00111699ee8a442a69c00110e99e00039fa698000e7a99e000e89a698003a2299ee86440a65c00110698ee8443ea65c0010fe98ee8243ca65c0010f698ee8043aa65c0010ee98e00039da658000e7298e000e7fa6580039fa98e00039ba618003a6e986000e9aa5fba610e2977000439a5b8000e66976000398a5b8003a5e976000e96a5bba510da967000437a57ba490d2967000435a578000e5e966000396a578003a46966000e90a57ba390ca957000433a53ba310c2957000431a53ba290ba95700042fa538000e56956000394a538003a26956000e88a53ba190b294700042da4fba110aa94700042ba4fba090a2947000429a4fba0109a947000427a4f8000e4e946000392a4f80039fe946000e7ea4fb9f1092937000425a4bb9e908a937000423a4bb9e1082937000421a4bb9d907a93700041fa4bb9d107293700041da4b8000e46936000390a4b8000e3290e000419a3f800105e8fe00038aa3f80010568ee000413a3b80010468ee000388a3b800103e8de00040da37800102e8de000409a378000e1a8de000407a3380010168ce000403a3380010068ce0003ffa338000e128ce000371a2d800398e8b6000e62a2b8000dbe8a6000e63a29800398a89ee60460a25c00118688e00036da258000db288e000e5fa25800397a88e00036ba218000daa87e000e63a21800398a87ee6045ea1dc00117e86e000369a1d8000da286e000e5fa1d800397a86ee5c45ca19c00117685ee5a45aa19c00116e85e000367a198000d9a85e000e59a19800396285e000365a158000d9284e000e63a15800398a84ee60458a11c00116683e000363a118000d8a83e000e5fa11800397a83ee5c456a0dc00115e82ee5a454a0dc00115682e000361a0d8000d8282e000e59a0d800396282ee56452a09c00114e81ee54450a09c00114681ee5244ea09c00113e81e00035fa098000d7a81e000e51a09800394281e00035da05800398e816000e62a03b98113280700044d9ff8000d6e80600035a9ff800397e806000e5e9ffb97112a7f700044b9fbb9691227f70004499fb8000d667f60003589fb80039667f6000e589fbb95911a7e70004479f7b9511127e70004459f7b94910a7e70004439f78000d5e7e60003569f780039467e6000e509f7b9391027d70004419f3b9310fa7d700043f9f3b9290f27d700043d9f3b9210ea7d700043b9f38000d567d60003549f3800391e7d6000e469f3800398e7c6000e629efb9810e27b70004399eb8000d467b60003509eb800397e7b6000e5e9ebb9710da7a70004379e7b9690d27a70004359e78000d3e7a600034e9e780039667a6000e589e7b9590ca7970004339e3b9510c27970004319e3b9490ba79700042f9e38000d3679600034c9e38003946796000e509e3b9390b278700042d9dfb9310aa78700042b9dfb9290a27870004299dfb92109a7870004279df8000d2e78600034a9df800391e786000e469dfb9110927770004259dbb90908a7770004239dbb9010827770004219dbb8f907a77700041f9dbb8f107277700041d9db8000d267760003489db80038ee776000e3a9db800398e7660003449d3800397e7560004199cfb96905a7470004179cf8000d0e7460003429cf8003966746000e589cf800105672ee544129cdc00104e72ee524109cdc00104672e0003419cd8003946736000e509cb800103e71ee4c40c9c9c00103671ee4a40a9c9c00102e71ee484089c9c00102671e00033f9c98000cfa71e000e479c9800391a71e0004079c3b9090127170004059c3b90100a7170004039c3b8f90027170004019c3b8f0ffa7170003ff9c38000cf6716000e3b9c5b8e0ff2707e363fa9c1f8d0fe2707e323f69c1f8c0fd2707e2e3f29c1c00398e6f6000e629bb8000fc66de000e5e9b7b970fba6d70003ef9b3b968fb26d70003ed9b380039666d6000e589b3b958faa6c70003eb9afb950fa26c70003e99afb948f9a6c70003e79af80039466c6000e509afb938f926b70003e59abb930f8a6b70003e39abb928f826b70003e19abb920f7a6b70003df9ab8000cc66b6000e479ad800391a6aee443dc9a9c000f7669ee423da9a9c000f6e69ee403d89a9c000f6669ee3e3d69a9c000f5e69ee3c3d49a9c000f5669e00032f9a980038ea69e0003d39a38000f4668e0003cf9a38000f3668e0003cb9a38000f2668e0003c599f8000f0e67e0003c199f8000efe67e0003bd99f8000c5e676000e1a99b8000c56666e18460995c00118664e0003139958000c4a64e000e17995800385a64e000311991b86117a63700045f98b8000c3e63600030e98b800385e636000e1698bb85117262700045d987b84916a62700045b9878000c3662600030c9878003846626000e109878000c2e616000e1b985b86116260700045997f8000c2660600030897f800385e606000e1697fb85115a5f700045797bb8491525f700045597b8000c1e5f600030697b80038465f6000e1097bb83914a5e7000453977b8311425e7000451977b82913a5e700044f9778000c165e600030497780038265e6000e089778000c0e5d6000e1b975b8611325c700044d96f8000c065c600030096f800385e5c6000e1696fb85112a5b700044b96bb8491225b700044996b8000bfe5b60002fe96b80038465b6000e1096bb83911a5a7000447967b8311125a7000445967b82910a5a70004439678000bf65a60002fc96780038265a6000e08967b819102597000441963b8110fa59700043f963b8090f259700043d963b8010ea59700043b9638000bee5960002fa96380037fe596000dfe963800386e586e1843895dc0010e656e0002f795d8000bda56e000e1795d800385a56ee14436959c0010de55ee12434959c0010d655e0002f59598000bd255e000e11959800384255ee0e432955c0010ce54ee0c430955c0010c654ee0a42e955c0010be54e0002f39558000bca54e000e09955800382254ee0642c951c0010b653ee0442a951c0010ae53ee02428951c0010a653ee00426951c00109e53e0002f19518000bc253e000dff95180037fa53edfc42494dc00109652edfa42294dc00108e52edf842094dc00108652edf641e94dc00107e52edf441c94dc00107652e0002ef94d8000bba52e000df394d80037ca52e000e1b9498000baa50e000e1794580010664fee12416941c00105e4fe0002e99418000ba24fe000e1194180038424fee0e41493dc0010564eee0c41293dc00104e4eee0a41093dc0010464ee0002e793d8000b9a4ee000e0993d80038224ee00040f937b8110324e700040d937b80902a4e700040b937b8010224e70004099378000b964e60002e493780037fe4e6000dfe937800101e4cedfa404935c0010164cedf8402935c00100e4cedf6400935c0010064cedf43fe935c000ffe4ce0002e39358000b8a4ce000df393580037ca4cedf03fc931c000ff64bedee3fa931c000fee4bedec3f8931c000fe64bedea3f6931c000fde4bede83f4931c000fd64bede63f2931c000fce4be0002e193180037964c6e183f0929c000fc649e000e16927b850fba4970003ef923b848fb24970003ed9238000b6e4960002da9238003846496000e10923b838faa4870003eb91fb830fa24870003e991fb828f9a4870003e791f8000b664860002d891f8003826486000e0891fb818f924770003e591bb810f8a4770003e391bb808f824770003e191bb800f7a4770003df91b8000b5e4760002d691b80037fe476000dfe91bb7f0f724670003dd917b7e8f6a4670003db917b7e0f624670003d9917b7d8f5a4670003d7917b7d0f524670003d59178000b564660002d491780037ca45edf03d2915c000f4e44edee3d0915c000f4644edec3ce915c000f3e44edea3cc915c000f3644ede83ca915c000f2e44ede63c8915c000f2644e0002d39158000b4a44e000de49138000f1643edde3c2911c000f0e43eddc3c0911c000f0643edda3be911c000efe43edd83bc911c000ef643edd63ba911c00385e4260003b7903b848ed24170003b59038000b2a40e000e11905800384240e0003b38ffb830ec24070003b18ffb828eba4070003af8ff8003826406000e088ff8000eb63eee043aa8fdc000eae3eee023a88fdc000ea63eee003a68fdc000e9e3ee000dff8fd80037fa3ee0003a58f7b7e8e8a3e70003a38f7b7e0e823e70003a18f7b7d8e7a3e700039f8f7b7d0e723e700039d8f780037ce3e6000df28f7b7b8e623d70003998f3b7b0e5a3d70003978f3b7a8e523d70003958f3b7a0e4a3d70003938f3b798e423d70003918f38000e3e3be00038d8efb778e2a3c700038b8efb770e223c70003898efb768e1a3c70003878efb760e123c70003858efb758e0a3c70002c18f18000b023bedd23808edf740dfa3b7dce37c8edf730dea3b7dca3788edf720dda3b70003738eb8000afe3b60002a98e98000a9e396dbe4608e1c00118637e0002a58e180036f6386000dbc8df8000a8e376dbe45e8d9c00117e35e0002a18d98000a8235e000dbd8d980036f235edba45c8d5c00117634edb845a8d5c00116e34e00029f8d58000a7a34e000db78d580036da34e00029d8d1b6f91623370004598cb8000a6e33600029a8cb80036f6336000dbc8cbb6e915a3270004578c7b6e11523270004558c78000a663260002988c780036de326000db68c7b6d114a3170004538c3b6c91423170004518c3b6c113a31700044f8c38000a5e3160002968c380036be316000dae8c38000a56306dbe44c8bdc0011362ee0002938bd8000a4a2ee000dbd8bd80036f22eedba44a8b9c00112e2dedb84488b9c0011262de0002918b98000a422de000db78b980036da2dedb44468b5c00111e2cedb24448b5c0011162cedb04428b5c00110e2ce00028f8b58000a3a2ce000daf8b580036ba2cedac4408b1c0011062bedaa43e8b1c0010fe2beda843c8b1c0010f62beda643a8b1c0010ee2be00028d8b18000a322be000da58b180036922be00028b8adb6f90e22a70004398a78000a262a60002888a780036f62a6000dbc8a7b6e90da2970004378a3b6e10d22970004358a38000a1e2960002868a380036de296000db68a3b6d10ca28700043389fb6c90c228700043189fb6c10ba28700042f89f8000a1628600028489f80036be286000dae89fb6b10b227700042d89bb6a90aa27700042b89bb6a10a227700042989bb69909a27700042789b8000a0e27600028289b8003696276000da489bb689092267000425897b68108a267000423897b679082267000421897b67107a26700041f897b66907226700041d8978000a062660002808978003666266000d98897800106e23e00027c88f80036f624600041988bb6e105a23700041788b80009ea22e000db788d80036da22e000415887b6c904a227000413887b6c104222700041188780009e622600027888780036be226000dae887800103e20edaa40c885c00103620eda840a885c00102e20eda6408885c00102620e00027788580009da20e000da5885800369220e00040787fb68101220700040587fb67900a20700040387fb67100220700040187fb668ffa2070003ff87f80009d620600027487f8003666206000d9887fb658ff21f70003fd87bb650fea1f70003fb87bb648fe21f70003f987bb640fda1f70003f787bb638fd21f70003f587bb630fca1f70003f387b80009ce1f600027287b800362e1f6000271879b6f8fc21d700026f87580009ba1ce000dbd87580036f21cedba3ee871c000fbe1bedb83ec871c000fb61be00026d87180009b21be000db787180036da1bedb43ea86dc000fae1aedb23e886dc000fa61aedb03e686dc000f9e1ae00026b86d80009aa1ae000daf86d80036ba1aedac3e4869c000f9619edaa3e2869c000f8e19eda83e0869c000f8619eda63de869c000f7e19e00026986980009a219e000da5869800369219eda23dc865c000f7618eda03da865c000f6e18ed9e3d8865c000f6618ed9c3d6865c000f5e18ed9a3d4865c000f5618e000267865800099a18e000d99865800366218ed963d2861c000f4e17ed943d0861c000f4617ed923ce861c000f3e17ed903cc861c000f3617ed8e3ca861c000f2e17ed8c3c8861c000f2617e000265861800099217e000d8a85f8000f1616ed843c285dc000f0e16ed823c085dc000f0616ed803be85dc000efe16ed7e3bc85dc000ef616ed7c3ba85dc00098e17600026285b80035ea16e00025f855800097a14e000dbd8558000ede13edb83b4851c000ed613e00025d851800097213e000db785180036da13e0003b384bb6c8ec21370003b184bb6c0eba1370003af84b800096e13600025a84b80036be136000dae84b8000eb611edaa3aa849c000eae11eda83a8849c000ea611eda63a6849c000e9e11e000259849800096211e000da5849800369211e0003a5843b680e8a1170003a3843b678e821170003a1843b670e7a11700039f843b668e7211700039d843800095e1160002568438003666116000d98843b650e6210700039983fb648e5a10700039783fb640e5210700039583fb638e4a10700039383fb630e4210700039183f8000956106000d8b841800362a0fe00038f83bb618e320f700038d83bb610e2a0f700038b83bb608e220f700038983bb600e1a0f700038783bb5f8e120f700038583bb5f0e0a0f700025383d800094a0ee000d7b83db5e0e020e7d7637e839f5d0df20e7d7237a839f5c0de20e7d6e376839c000dce0de00025183980035a60e600024d83180036f20bedba36e82df6e0db20b700036d82b80036de0b6000db682bb6d0daa0a700036b827b6c8da20a7000369827b6c0d9a0a700036782780036be0a6000dae8278000d9608edaa362825c000d8e08eda8360825c000d8608eda635e825c000d7e08e000da5825800369208eda235c821f680d6a08700035b81fb678d6208700035981fb670d5a08700035781fb668d5208700035581f8003666086000d9881fb658d4a07700035381bb650d4207700035181bb648d3a07700034f81bb640d3207700034d81bb638d2a07700034b81bb630d2207700034981b800362e076000d8a81b8000d1e05e000345817b610d0a067000343817b608d02067000341817b600cfa06700033f817b5f8cf206700033d817b5f0cea06700033b81780035ee066000d7a817b5e0ce2057d76336815c000cde04ed74334815c000cd604ed72332815c000cce04ed70330815c000cc604ed6e32e815c000cbe04ed6c32c815f5a8caa05700032b81380035a204ed66328811f590c9a04700032780fb588c9204700032580fb580c8a04700032380fb578c8204700032180fb570c7a04700031f80fb568c72047d5831a811c000c6e03ed56318811c0008f604600023c80f800118600e000221805800088200e000d4e803800117dfee00021d7fd8000871fee00045d7f7b529169fe700045b7f7800086dfe600021a7f78003525fe6000d487f78001165fbe0002177f1800115dfaed4a4547edc001155fae0002157ed8000851fae000d497ed8003521fae0004537e7b511141fa70004517e7b509139fa700044f7e7800084dfa6000d417e98003501f9e00044d7df800083df8600044b7dbb529121f770004497db8000835f7600020c7db8003525f76000d487db800111df5ed444447d9c001115f5ed424427d9c00110df5e00020b7d98000829f5e000d417d98003501f5e0004417d3b4f10f9f5700043f7d3b4e90f1f5700043d7d3b4e10e9f5700043b7d38000825f560002087d380034ddf56000d367d380010e5f2e0002057cd800353df360004377c7b5290d1f270004357c7800080df260002027c78003525f26000d487c780010cdf0ed444307c5c0010c5f0ed4242e7c5c0010bdf0e0002017c58000801f0e000d417c58003501f0e00042d7bfb4f10a9f0700042b7bfb4e90a1f070004297bfb4e1099f070004277bf80007fdf060001fe7bf80034ddf06000d367bf8001095eeed324227bdc00108deeed304207bdc001085eeed2e41e7bdc00107deeed2c41c7bdc001075eee0001fd7bd80007f1eee000d2b7bd80034a9eee00041b7b38001065ebed4a4167b1c00105debe0001f67af8003525ec6000d487af8001055eaed444127adc00104deaed424107adc001045eae0001f47ab8003505eb6000d407ab800103de9ed3c40c7a9c001035e9ed3a40a7a9c00102de9ed384087a9c001025e9e0001f37a980007c9e9e000d377a980034d9e9e0004077a3b4c9011e970004057a3b4c1009e970004037a3b4b9001e970004017a3b4b0ff9e970003ff7a380007c5e960001f07a380034ade96000d2a7a38000ff5e7ed263fa7a1c000fede7ed243f87a1c000fe5e7ed223f67a1c000fdde7ed203f47a1c000fd5e7ed1e3f27a1c000fcde7e0001ef7a180007b9e7e000d1d7a180007ade660003ef793b528fb1e570003ed79380007a5e560001e87938003525e56000d487938000fade3ed443e8791c000fa5e3ed423e6791c000f9de3e0001e77918000799e3e000d417918003501e3e0003e578bb4f0f89e370003e378bb4e8f81e370003e178bb4e0f79e370003df78b8000795e360001e478b80034dde36000d3678b8000f75e1ed323da789c000f6de1ed303d8789c000f65e1ed2e3d6789c000f5de1ed2c3d4789c000f55e1e0001e37898000789e1e000d2b78980034a9e1e0003d3783b498f41e170003d1783b490f39e170003cf783b488f31e170003cd783b480f29e170003cb783b478f21e170003c97838000785e160001e07838003475e16000d1c7838000f15dfed163c2781c000f0ddfed143c0781c000f05dfed123be781c000efddfed103bc781c000ef5dfed0e3ba781c00077de060001de77f8003431dfe0001db7798000edddced4a3b4775c000ed5dce0001d97758000761dce000d497758003521dce0003b376fb510ec1dc70003b176fb508eb9dc70003af76f800075ddc60001d676f8003505dc6000d4076f8000eb5daed3c3aa76dc000eaddaed3a3a876dc000ea5daed383a676dc000e9ddae0001d576d8000751dae000d3776d80034d9dae0003a5767b4c8e89da70003a3767b4c0e81da70003a1767b4b8e79da700039f767b4b0e71da700039d767800074dda60001d276780034adda6000d2a767b498e61d97000399763b490e59d97000397763b488e51d97000395763b480e49d97000393763b478e41d970003917638000745d960001d07638003475d96000d1c7638000e3dd7e00038d75fb458e29d8700038b75fb450e21d8700038975fb448e19d8700038775fb440e11d8700038575fb438e09d870001cf7618000739d7e000d0d7618003431d7ed0837e75df418df1d77d0437a75df408de1d77d0037675dc000dcdd6e0001cd75d80033edd760001c9755b528db1d4700036d74f800071dd46000d497518003521d3e00036b74bb510da1d3700036974bb508d99d3700036774b8000715d36000d4174d8003501d2e000365747b4f0d89d27000363747b4e8d81d27000361747b4e0d79d2700035f747800070dd260001c274780034ddd26000d36747b4c8d69d1700035b743b4c0d61d17000359743b4b8d59d17000357743b4b0d51d170003557438000705d160001c074380034add16000d2a7438000d4dcfed26350741c000d45cfed2434e741c000d3dcfed2234c741c000d35cfed2034a741c000d2dcfed1e348741c000d25cfe0001bf74180006f9cfe000d1d7418003471cfe00034773b8000d15ceed1634273dc000d0dceed1434073dc000d05ceed1233e73dc000cfdceed1033c73dc000cf5ceed0e33a73dc000cedcee0001bd73d8003435cf6000d0c73bb420cd9ce7000337737b418cd1ce7000335737b410cc9ce7000333737b408cc1ce7000331737b400cb9ce700032f737b3f8cb1ce7cfc32a739c000cadcde0001bb73980006e9cde000cfb73980033e9cdecf6326735c000c9dccecf4324735c000c95ccecf2322735c000c8dccecf0320735c000c85ccecee31e735c000c7dccecec31c735f3a8c69cd700031b733b3a0c61cd70001b973580006e1cced4a312729c003525ca6000d48727b510c39c97d4230c725c000c35c8e0001b17258003505c96000d40723b4f0c21c8700030971fb4e8c19c8700030771fb4e0c11c8700030571f80034ddc86000d3671fb4c8c01c7700030171bb4c0bf9c770002ff71bb4b8bf1c770002fd71bb4b0be9c770002fb71b80006b5c76000d2b71d80034a9c6e0002f9717b498bd9c670002f7717b490bd1c670002f5717b488bc9c670002f3717b480bc1c670002f1717b478bb9c670002ef71780006adc66000d1d7198003471c5e0002eb713b458ba1c570002e9713b450b99c570002e7713b448b91c570002e5713b440b89c570002e3713b438b81c570002e17138003435c56000d0c713b420b71c47d062da711c000b6dc3ed042d8711c000b65c3ed022d6711c000b5dc3ed002d4711c000b55c3ecfe2d2711f3f0b41c470002d170f80033e9c3ecf62cc70df3d0b29c370002cb70bb3c8b21c370002c970bb3c0b19c370002c770bb3b8b11c370002c570bb3b0b09c37cea2c070dc000b05c2ece82be70df388ae9c27ce02b8709c000ae5c1ecde2b6709c000addc1ecdc2b4709c000ad5c1ecda2b2709c000acdc1ecd82b0709c000ac5c1ecd62ae709c000abdc1ecd42ac709c000ab5c1ecd22aa709c000aadc1e0001a2707b319169bc7cc64546e5c00114db7ecc04506e1c001145b7ecbe44e6e1c00113db7e0001776e180005d9b7e000cbd6e180032f1b7e00044b6d3b319121b570004496d3800111db3ecc04446d1c001115b3ecbe4426d1c00110db3e00016f6d180005b9b3e000cbd6d180032f1b3e0004416cbb2e10f9b3700043f6cbb2d90f1b3700043d6cbb2d10e9b3700043b6cb80005b5b3600016c6cb80032cdb36000cb26cb80010ddafecc64346c1c0010d5afe0001676c180010cdaeecc04306bdc0010c5aeecbe42e6bdc0010bdaee0001656bd8000591aee000cbd6bd80032f1aee00042d6b7b2e10a9ae700042b6b7b2d90a1ae70004296b7b2d1099ae70004276b7800058dae6000cb36b980032c9ade0004256b3b2b9089ad70004236b3b2b1081ad70004216b3b2a9079ad700041f6b3b2a1071ad700041d6b38000585ad6000ca76b58003299ace0004196a7800105da9e0004156a3800104da8ecbe4106a5c001045a8e000cbd6a580032f1a8e00040f69f8001035a7ecb640a6a1c00102da7ecb44086a1c001025a7e0001576a180032cda86000cb269f800101da6e00040569bb2b1009a7700040369bb2a9001a7700040169bb2a0ff9a770003ff69b8000555a7600015469b800329da76000ca669b8000ff5a5eca23fa699c000feda5eca03f8699c000fe5a5ec9e3f6699c000fdda5ec9c3f4699c000fd5a5ec9a3f2699c000fcda5e0001536998003265a66cc63ec68dc000fada1ecc03e8689c000fa5a1ecbe3e6689c000f9da1e00014b6898000529a1e000cbd68980032f1a1e0003e5683b2e0f89a170003e3683b2d8f81a170003e1683b2d0f79a170003df6838000525a1600014868380032cda16000cb26838000f759fecae3da681c000f6d9fecac3d8681c000f659fecaa3d6681c000f5d9feca83d4681c000f559fe00014768180005199fe000ca768180032999fe0003d367bb288f419f70003d167bb280f399f70003cf67bb278f319f70003cd67bb270f299f70003cb67bb268f219f70003c967b80005159f600014467b80032659f6000c9867b8000f159dec923c2679c000f0d9dec903c0679c000f059dec8e3be679c000efd9dec8c3bc679c000ef59dec8a3ba679c00050d9e600014267780032259e6000c886778000edd9aecc63b466dc000ed59ae0003b3667b300ec19a70003b1667b2f8eb99a70003af66780032f59a6000cbc6678000eb598ecb83aa665c000ead98ecb63a8665c000ea598ecb43a6665c000e9d98e00013966580032cd996000cb26638000e9597ecae3a2661c000e8d97ecac3a0661c000e8597ecaa39e661c000e7d97eca839c661c000e7597e00013766180004d997e000ca7661800329997e00039965bb280e5997700039765bb278e5197700039565bb270e4997700039365bb268e4197700039165b80004d597600013465b8003265976000c9865b8000e3d95e00038d657b248e2996700038b657b240e21967000389657b238e19967000387657b230e11967000385657b228e0996700013365980004c995e000c89659800322195ec8437e655f208df1957c8037a655f1f8de1957c7c376655c000dcd94e00013165580031dd956cc636c649c000db591e00036b643b300da1917000369643b2f8d9991700036764380004a5916000cbc6438000d958fecb8362641c000d8d8fecb6360641c000d858fecb435e641c000d7d8fe00012764180032cd906000cb263fb2b8d698f700035b63bb2b0d618f700035963bb2a8d598f700035763bb2a0d518f700035563b80004958f600012463b800329d8f6000ca663b8000d4d8deca2350639c000d458deca034e639c000d3d8dec9e34c639c000d358dec9c34a639c000d2d8dec9a348639c000d258de00012363980004898de000c9963980032618de0003476338000d158cec92342635c000d0d8cec90340635c000d058cec8e33e635c000cfd8cec8c33c635c000cf58cec8a33a635c000ced8ce00012163580004818ce000c8963580032218cec84336631c000cdd8bec82334631c000cd58bec80332631c000ccd8bec7e330631c000cc58bec7c32e631c000cbd8bec7a32c631f1e0ca98c700032b62f800047d8c600011e62f80031dd8c6000c7662f8000c9d8aec7032462dc000c958aec6e32262dc000c8d8aec6c32062dc000c858aec6a31e62dc000c7d8aec6831c62df198c698b700031b62bb190c618b700011d62d80004718ae000c6362d80031898aecc6312621f300c39877cbe30c61dc000c3586e000cbd61d80032f186ecb8308619c000c2585ecb6306619c000c1d85ecb4304619c000c1585e000cb361980032c985ecae300615c000c0584ecac2fe615c000bfd84ecaa2fc615c000bf584eca82fa615c000bed84e000111615800329d856000ca66138000be583eca22f6611c000bdd83eca02f4611c000bd583ec9e2f2611c000bcd83ec9c2f0611c000bc583ec9a2ee611c000bbd83e00010f6118003265846000c9860f8000bad82ec922e860dc000ba582ec902e660dc000b9d82ec8e2e460dc000b9582ec8c2e260dc000b8d82ec8a2e060dc000b8582e00010d60d8003225836000c8860bb210b71827c822da609c000b6d81ec802d8609c000b6581ec7e2d6609c000b5d81ec7c2d4609c000b5581ec7a2d2609f1e0b418270002d1607800042d82600010a60780031dd826000c76607b1c8b31817c702ca605c000b2d80ec6e2c8605c000b2580ec6c2c6605c000b1d80ec6a2c4605c000b1580ec682c2605f198b018170002c1603b190af9817000109605800042180e000c63605800318980ec5e2ba601f170ae18070002b95ffb168ad98070002b75ffb160ad18070002b55ffb158ac98070002b35ffb150ac18070002b15ffb148ab98070002af5ffb140ab18070002ad5ffb138aa98070002ab5ff800041d8060001065ffb318a917d7cc02a05f1f2f8a797c7000cbc5efb2e0a697b7cb62985edc000a657aecb42965edc000a5d7ae000cb35ed80032c97aecae2925e9c000a4d79ecac2905e9c000a4579ecaa28e5e9c000a3d79eca828c5e9c000a3579e000ca75e9800329979eca22885e5f280a197970002875e3b278a117970002855e3b270a097970002835e3b268a017970002815e38003265796000c985e380009f577e00027b5dfb2409e17870002795dfb2389d97870002775dfb2309d17870002755dfb2289c97870002735df8003225786000c885dfb2109b9777c8226c5ddc0009b576ec8026a5ddc0009ad76ec7e2685ddc0009a576ec7c2665ddc00099d76ec7a2645ddf1e09897770002635db80031dd776000c765dbb1c8979767c7025c5d9c00097575ec6e25a5d9c00096d75ec6c2585d9c00096575ec6a2565d9c00095d75ec682545d9f1989497670002535d7b190941767000c635d9800318975ec5e24c5d5f17092975700024b5d3b1689217570002495d3b1609197570002475d3b1589117570002455d3b1509097570002435d3b1489017570002415d3b1408f975700023f5d3b1388f175700023d5d380003c57560000f05d3b1208e1747c462365d1c0008dd73ec442345d1c0008d573ec422325d1c0008cd73ec402305d1c0008c573ec3e22e5d1c0008bd73ec3c22c5d1c0008b573ec3a22a5d1c0008ad73ec382285d1c0008a573ec362265d1c00089d73e0000ef5d180003b973ec2a45a5b9f0a91516b7c244505a9f0891396a7c2a44859df091111667c22442599f0710f9657c1a43c595f0610e96570000b7595800305d656000437587b0a90d162700043558780010cd60ec24430585c0010c560ec2242e585c0010bd60e00042d57fb0710a960700042b57fb0690a160700042957fb06109960700042757f80002b5606000c1758180010955eec1242257dc00108d5eec1042057dc0010855eec0e41e57dc00107d5eec0c41c57dc0010755ee0000ab57d800302d5f6000c0a57b80010655be00041756f80010555ae00041356b80010455ae00040f567800103559ec1a40a569c00102d59ec18408569c00102559e000407563800101558e000403563b039001597000401563b030ff95970003ff563800302d596000c0a5638000ff557e0003fb55f8000fe557ec023f6561c000fdd57ec003f4561c000fd557ebfe3f2561c000fcd57e000bfd561b0a8fb1557c243e8551f088f9954700009555180030855460003e554bb070f895370003e354bb068f815370003e154bb060f795370003df54b800024d536000c1754d800305952e0003dd547b048f695270003db547b040f615270003d9547b038f595270003d7547b030f515270003d55478000245526000c0b549800302951e0003d3543b018f415170003d1543b010f395170003cf543b008f315170003cd543b000f295170003cb543aff8f215170003c9543800023d51600008e5438002ff5516000bfc5438000f154febf63c2541c000f0d4febf43c0541c000f054febf23be541c000efd4febf03bc541c000ef54febee3ba541c002fb14fec2a3b4535c000ecd4bec243b0531c000ec54bec223ae531c000ebd4be0003ad52bb070ea94b70003ab52bb068ea14b70003a952bb060e994b70003a752b800305d4b6000c1652b8000e9549ec123a2529c000e8d49ec103a0529c000e8549ec0e39e529c000e7d49ec0c39c529c000e7549e000c0b529800302949e000399523b010e59497000397523b008e51497000395523b000e49497000393523aff8e414970003915238002ff5496000bfc5238000e3d47e00038d51f8000e2d47ebf4388521c000e2547ebf2386521c000e1d47ebf0384521c000e1547ebee382521c0001f147e000bec51fafa0df9477be637c51def90de9477be237851def80dd947700037351b80001ed476000bdb51db0a8db144700036b50bb090da143700036950bb088d9943700036750b8000d9541ec1c362509c000d8d41ec1a360509c000d8541ec1835e509c000d7d41e000c16507b048d6941700035b503b040d61417000359503b038d59417000357503b030d5141700035550380001bd416000c0b505800302940e0003534ffb018d414070003514ffb010d3940700034f4ffb008d3140700034d4ffb000d2940700034b4ffaff8d214070003494ff80001b5406000bfd5018002ff13fe0003474fb8000d153eebf63424fdc000d0d3eebf43404fdc000d053eebf233e4fdc000cfd3eebf033c4fdc000cf53eebee33a4fdc000ced3ee00006a4fb8002fb53f6000bec4fbafa0cd93e70003374f7af98cd13e70003354f7af90cc93e70003334f7af88cc13e70003314f7af80cb93e700032f4f7af78cb13e7bdc32a4f9c000cad3de0000694f98002f6d3e6000bda4f7af58c993d70003274f3af50c913d70003254f3af48c893d70003234f3af40c813d70003214f3af38c793d700031f4f3af30c713d7bca31a4f5c000c6d3cebc83184f5c00019d3d60000664f38002f1d3d6000bc64f3b0a8c493a7c2430e4e5f088c31397c1c3084e1c000c2537ec1a3064e1c000c1d37ec183044e1c000c1537e000c164dfb048c013770003014dbb040bf93770002ff4dbb038bf13770002fd4dbb030be93770002fb4db800016d376000c0b4dd800302936e0002f94d7b018bd93670002f74d7b010bd13670002f54d7b008bc93670002f34d7b000bc13670002f14d7aff8bb93670002ef4d78000165366000bfd4d98002ff135e0002eb4d38000ba534ebf42e64d5c000b9d34ebf22e44d5c000b9534ebf02e24d5c000b8d34ebee2e04d5c000b8534e0000564d38002fb5356000bec4d3afa0b71347be62da4d1c000b6d33ebe42d84d1c000b6533ebe22d64d1c000b5d33ebe02d44d1c000b5533ebde2d24d1ef70b413470002d14cf80001553460000544cf8002f6d346000bda4cfaf58b31337bd42ca4cdc000b2d32ebd22c84cdc000b2532ebd02c64cdc000b1d32ebce2c44cdc000b1532ebcc2c24cdef28b013370002c14cbaf20af93370000534cd800014932e000bc74cd8002f1932ebc22ba4c9ef00ae13270002b94c7aef8ad93270002b74c7aef0ad13270002b54c7aee8ac93270002b34c7aee0ac13270002b14c7aed8ab93270002af4c7aed0ab13270002ad4c7aec8aa93270002ab4c780001453260000504c78002ec5326000bb04c7b0a8a912f7c242a04b9f088a792e7c1c29a4b5f068a612d70002994b3b060a592d70002974b380030592cec122924b1c000a4d2bec102904b1c000a452bec0e28e4b1c000a3d2bec0c28c4b1c000a352be0000454b1800302d2c6000c0a4afb018a212b7c042864adc000a1d2aec022844adc000a152aec002824adc000a0d2aebfe2804adc000a052ae000bfd4ad8002ff12ae00027d4a780009ed29ebf42784a9c0009e529ebf22764a9c0009dd29ebf02744a9c0009d529ebee2724a9c0009cd29e0000404a78002fb52a6000bec4a7afa09b9297be626c4a5c0009b528ebe426a4a5c0009ad28ebe22684a5c0009a528ebe02664a5c00099d28ebde2644a5ef709892970002634a380000fd29600003e4a38002f6d296000bda4a3af5097128700025d49faf4896928700025b49faf4096128700025949faf3895928700025749faf30951287bca2524a1c00094d27ebc82504a1c0000f528600003c49f8002f1d286000bc649faf08931277bc024a49dc00092d26ebbe24849dc00092526ebbc24649dc00091d26ebba24449dc00091526ebb824249dc00090d26ebb624049dc00090526ebb423e49dc0008fd26ebb223c49dc0008f526e00003b49d80000e926e000bb149d8002ec126ebac238499eea88d9267000237497aea08d1267000235497ae988c9267000233497ae908c1267000231497ae888b926700022f497ae808b126700022d497ae788a926700022b497ae708a1267000229497ae6889926700022749780000e52660000384978002e65266c2a22048df090871227c2221a489c00308121ec1c216485f068851217c18212485c00084d20e000c16483b048839207c1020c481c0008351fec0e20a481c00082d1fec0c208481c0008251fe000c0b48180030291fec0620447df0108091f700020347bb0088011f700020147bb0007f91f70001ff47baff87f11f70001fd47b8002ff51f6000bfc47b80007dd1debf41f4479c0007d51debf21f2479c0007cd1debf01f0479c0007c51debee1ee479c0007bd1de000bed4798002fb11debe81ea475ef987a11d70001e9473af907991d70001e7473af887911d70001e5473af807891d70001e3473af787811d7bdc1de475c00077d1ce000bdb4758002f691cebd61da471ef507611c70001d946faf487591c70001d746faf407511c70001d546faf387491c70001d346faf307411c7bca1ce471c00073d1bebc81cc471c002f1d1c6000bc646faf087211b7bc01c646deef87111b70001c546baef07091b70001c346baee87011b70001c146baee06f91b70001bf46baed86f11b70001bd46baed06e91b7bb21b846dc0006e51ae00002346d8002ec51b6000bb046baeb06d11a7baa1b2469eea06c11a70001b1467ae986b91a70001af467ae906b11a70001ad467ae886a91a70001ab467ae806a11a70001a9467ae786991a7b9c1a4469c00069519eb9a1a2469c00068d19e000021469800008119e000b98467ae50679197b9219c465ee4066919700019b463ae38661197000199463ae30659197000197463ae28651197000195463ae20649197000193463ae18641197000191463ae1063919700018f463ae0863119700018d463ae0062919700018b463800007d19600001e463917917516b46145c45bd18117d16b46045f45cd185179177b78460454d16115d153461456455d18116515b461458457ede1179143b7645f451d16514914745f458453d17114d13b45d45244fd17115d14b45d456453edc116913bb6e45b44fd15114513b45545044fedb1181123b6a461449d13112d12344d44a449edb1179113b6a45f445d13111d113b6845c442ed9917510f45d446443d17512911fb6445a442ed8916d10f448445442d12511110fb6c45843eeda91650ff45844143ed1651010ff45844d440d165131107b6845643ced9915d0f745644143cd15d1010f745644b440d15d129107b6445443ced891550f744943e43dd1510fd0f345544843fed811490ebb5e45343bd1491050eb452447440d14d119107b5c45043aed691450ef45043f43ad1450f90ef45044543ed1451110ffb5844e43aed5913d0ef44243d43ad10d0f10efb54460434ed491850d7b5445e430ed4917d0c7b5045c42eed391750bf45d43242fd1750d90cfb4c45a42eed2916d0bf43443142ed0d50c10bfb5445842aed491650af45942c42bd1650e10b7b50456428ed3915d0a7b4c454428ed291550a743442b428d0d50a90a7b48452426ed1914d09f45242d426d14d0b109f45243342cd14d0c90b7b44450426ed0914509f45042b426d1450a909f45043142ad1450c10afb4044e426ecf913d09f42e429426d0bd0a109fb5444c422ed4913508f44d424423d1350e1097b5044a420ed3912d087b4c448420ed29125087435422421d12108d083449434423ed2111907bb4644741fd11d0c9097b4444441eed0911507f44542241fd1110c508b445430423ed0110907bb3e44341fd0bd08107f44242141ed10d0b9087b3c44041cece910507744042541cd1010b509344142c425ece10f9073b3643f41dd0f90ad08b43f42a423ecd10f1073b3243d41dd0a108507342942041decc10e9073b2e43b41dd09907d07342741e41decb118105bb2a461417ecb117904bb2a45f413eca1171043b2645d411ec91169043b2245b411ecb1161033b2a45940deca115902bb2645740bec9115102bb2245540bd05d03102fb20452408ec7914d027b1c450408ec69145027b1844e408ec5913d02741040b408d045029027b2c44c404eca9135017b2844a402ec9912d00fb24448402ec8912500f449416405ec81119003b1e447401d11d019007447414407ec71111003b1a445401d04d011007b18442400ec5910d007410403400d045009007b144403feec49104fff4414063ffd10503901fb1043e3feec390fcfff40d4043ffec310f0ffbb0a43d3ffd02900cffb40b4023ffec210e8ffbb0643b3ffd021004ffb4094003ffeca90e4fef4383fd3faec990dcfe7b244343f8ec890d4fe74173fa3f9ec790ccfdf4323fd3f6ec710c0fdbb1a4313f7d0c4fe8fdf4314123fbec610b8fdbb1642f3f7d040fe4fdb4113f83f7ec490b4fd742c3fd3f4ec410a8fd3b0e42b3f5d0acfe8fd742b40c3fbec310a0fd3b0a4293f5d02cfe0fd74283f93f4d0a5028fe7b084263f4ec1909cfd74093f63f5d098fdcfd34274083f7ec09094fcf4243fd3f2d095018ff7b004223f2ebf908cfcf4233fa3f3d08d010fefafc4203f2ebe9084fcf4203f93f2d084fe0fcf4204033f8d085008fe7af641f3f3d078fdcfcb41f3f63f3d079004fdb41f4003f7ebd1070fcbaf241d3f3cff8fd4fcb3ff3f43f3ebc1180fb3aee4613edebc1178fa3aee45f3e9ebb1170f9baea45d3e7eba1168f9bae645b3e7cfb0fa4f9b3ed3e83e7ebc1160f8baee4593e3ebb1158f83aea4573e1eba1150f83ae64553e1cfb0f8cf833ed3e23e1eb91148f7bae24533dfeb81140f7bade4513dfd140f8cf7b4513e83e3eb71138f7bada44f3dfcf98f84f7b3e73e03dfebc1130f6baee44d3dbd130fc4f73aec44a3d8eba912cf67ae84483d8eb99124f673ec3db3d8eb91118f5bae24473d7eb81110f5bade4453d7d110f6cf5b4443e93daeb71108f5bada4433d7cf98f64f5b3e73d83d7eb61100f53ad64413d5d100f94f73ad443e3d4eb490fcf5743e3db3d4d0f8f8cf6b43f3e23dbeb410f0f53ace43d3d5cf80f64f533e13d83d5eb310e8f53aca43b3d5cf78f5cf533df3d63d5ebc10e0f43aec4363ceeba10d0f3b4343d13ced0d0fb4f43ae44323ccd0c8f4cf334323eb3d2eb810c0f334303d13cceb710b8f333e63cf3cccf9cf38f37ad842c3cad0b0f4cf2b42c3e53d2eb510a8f2b42a3d13cad0a8f8cf43ad04283cacf84f38f2f4283cf3cad0a4f80f3facc4263cacf78f34f2b4263df3cceb21090f234243d33c8d090f74f4bac44223c8d088f44f234223db3d0eb01080f233d93ce3c9d080f3cf234213d83cfeaf1078f2341e3cd3c8d078f5cf3341f3d63cdeae1070f2341c3cb3c8d070f54f2b41d3d43cbebb1060f0bae84163c2eb91050f03ae04123c0eb71040f034103c33c0d040f9cf0bad840e3beeb51030efbad040a3becf80f0cefbacc4083becf78f04efbac84063bceb11010ef3ac04023bcd008f0cef34033d83c3eaf1000ef34003c13bcd000f5cf034013d63c1eae0ff8ef33fe3bf3bccff8f54efb3ff3d43bfead0ff0eebab03fa3bacf40f14eebaac3f83bacf38f0ceebaa83f63bacf30f04eebaa43f43bacf28efceebaa03f23bacf20ef4eeba9c4603b4ea69184ed7a9c45e3b0ea6917cec7a9845c3aeea59174ebfa9445a3aeea4916cebfa9c4583aaea69164eafa984563a8ea5915cea7a944543a8ea49154ea73b43ab3a8ea41148e9ba8e4533a7ea31140e9ba8a4513a7ea21138e9ba8644f3a7ceb8ea4e9b3af3a83a7ea71130e8ba9a44d3a3ea61128e83a9644b3a1ea51120e83a924493a1ea41118e7ba8e44739fea31110e7ba8a44539fea21108e7ba8644339fceb8e84e7b3af3a039fea11100e73a8244139dea010f8e73a7e43f39de9f10f0e73a7a43d39dcea0e84e733a93a039de9e10e8e73a7643b39dce98e7ce733a739e39dea710e0e63a9a439399ea610d8e5ba96437397ea510d0e5ba92435397ea410c8e53a8e433395ea310c0e53a8a431395ea210b8e53a8642f395ceb8e5ce53a8442c392ea090b4e4fa8042a392e9f90ace4fa7c428392e9e90a4e4f3a8397392cea4e58e4fa78426392e9d909ce4f3a6395392ce9ce50e4fa74424390e9c9094e4742539a391d094e90e6fa70422390e9b908ce47a6c420390e9a9084e473a0397390ce84e58e47a6841e390e99907ce4739e395390ce7ce50e47a6441c390e989074e4739c393390ce74e48e47a9c41a38cea61060e2ba9441638aea4905ce2fa90414388ea31048e23a8a413389ea21040e23a86411389cebce28e2741038b388d044eb8e2fa8440e386ea01030e1ba7e40d387e9f1028e1ba7a40b387cea4e28e1f40a38b386d02cea0e2fa78408386e9d9024e1f3a6389386ce9ce20e1fa74406384e9c1010e13a6e405385e9b1008e13a6a403385d008e2ce1340338a385d008e84e2ba68400384e999004e17400389384d004e20e1740039f388d004e78e27a643fe384e988ffce173fe387384cffce18e173fe39d386cffce70e1fa603fc382e970fe8e0ba583f8382ce58e2ce0ba543f6382ce50e24e0ba503f4382ce48e1ce0ba4c3f2382ce40e14e0ba9c3f037eea68fc4dffa983ee37cea58fbcdf7a943ec37cea48fb4df73b437f37ccfb0ed4dfba903ea37aea38facdefa8c3e837aea28fa4def3b037f37acfa0ec4dfba883e637aea18f9cdef3ae37d37acebcdf0def3e73ae37dea08f94de73e4381378cf90eb4e03a803e2378e9f8f8cde73e237f378cf88eacdfba7c3e0378e9e8f84de73e037d378cf84df0de73e03a937ccf84ea0df7a783de378e9d8f7cde73de37b378cf7cde8de73de3a737acf7ce98defa723dd377cf70e04ddb3dc3a5380e9c0f68ddba6e3db377cf68dfcddb3db37e377cf68e8cdfba6c3d8376e9a8f64ddf3d837d376cf64df0ddf3d83a137ccf64e80df7a683d6376e998f5cddf3d637b376cf5cde8ddf3d639f37acf5ce78defa643d4376e988f54ddf39c379376ce74de0ddfa5e3d3375e968f44dd739937e375e958f3cdd739737c375e948f34dd739537a375e938f2cdd7393378375e928f24dd7391376375e908f14dcfa3e3c3373e8e8f04dcfa363bf373e8c8ef4dcfa2c46036ce8a9184db7a2c45e368e8a917cda7a2845c366e899174d9fa2445a366e88916cd9f36c369366e8b1160d8ba2a459363e8a1158d83a26457361e891150d83a22455361e881148d7ba1e45335fe871140d7ba1a45135fe861138d7ba1644f35fcd98d84d7b36736035fe8b1130d6ba2a44d35be8a1128d63a2644b359e891120d63a22449359cdb0d6cd63a20446356e87911cd5fa1c444356e869114d5fa18442356e85910cd5f366359356cd9cd60d5fa14440354e849104d57a1043e354e8390fcd57a0c43c354e8290f4d57360359354cd84d60d57a0843a354e8190ecd5735e357354cd7cd58d57a2c438350e8a90e4d47a2843634ee8990dcd3fa2443434ee8890d4d3f36c35134ee8810c8d33a1e43334de8710c0d33a1a43134de8610b8d33a1642f34dcd98d3cd3336734e34de8510b0d2ba1242d34be8410a8d2ba0e42b34be8310a0d2ba0a42934bcd80d3cd2b36134e34be821098d2ba0642734bcd78d34d2b35f34c34be811090d23a02425349e801088d239fe423349d088d6cd439fc420348e7e9084d2735834f348cd64d38d279f841e348e7d907cd2735634d348cd5cd30d279f441c348e7c9074d2735434b348cd54d28d27a24416342e88905cd0fa20414340e871048d03a1a413341e861040d03a16411341cd98d0cd03367342341e851038cfba1040c33ee839034cffa0c40a33ee82902ccff36034333ecd84d08cffa0840833ee819024cff35e34133ecd7cd00cffa0440633ce801010cf39fe40533de7f1008cf39fa40333dcd64d08cf79f840033ce7d9004cf735734033dd000d04cf3401356341e7d0ff8cf39f23ff33dcd54cf8cf73fe33f33ccffcd50cff9f03fc33ae7b8ff4cef3fd34633bcff4d48d1f9ec3fa33ae7a8feccef9e83f833ae798fe4cef34f34233bcfe4d38d0f9e43f633ae788fdccef34d34033bcfdcd30d079e03f433ae778fd4cef34a33f33acd2ccf8cef9dc3f233ae768fcccef34833d33acd24cf0cefa2c3f0336e8a8fc4cdfa283ee334e898fbccd7a243ec334e888fb4cd736c337334e880fa8ccba1e3eb333cfa8dacce3a1c3e8332e868fa4ccfa183e6332e858f9cccf366335332cd9ccd0ccfa143e4330cf90ce4cc33e4365338e840f88cc3a0e3e3331cf88d8ccdba0c3e0330e828f84cc7360335330cd84cd0cc7a083de330e818f7ccc735e333330cd7ccc8cc7a043dc32ecf70ce4cbb3dc35d338e800f68cbb9fe3db32fcf68cdccbb3da35b336e7f0f60cbb9fa3d932fcd64cd0cbf3d833532ecf64d60cd79f83d632ee7d8f5ccbf35733232fcf58ccccbb3d7356333e7d0f50cbb9f23d532fcd50cc4cbb35533032fe7c0f48cb39ee3d332dcf48ce4cb33d2353338e7b0f40cb39ea3d132dcf40cdccb33d0351336e7a0f38cb39e63cf32dcf38cd4cb33ce34f334cf3cd38cd79e43cc32ce788f34cb734d33232dcf30ccccb33cd34c333e780f28cb39de3cb32dcd2ccc0cb73ca33132ccf2cd28cc79dc3c832ce768f24cb734832f32ccd24cb8cb79d43c432ae740f08cab9ce3c332bcd0ccd0caf3c233532ae730f00cab9ca3c132bcd04cc8caf3c033332acf04d00ccf9c83be32ae718efccaf33e33132accfccc0caf9c43bc32acef0cbccab3bd32e32bcef0cf4cbb3bd33c32fcee8cb4caba2c3b8326e8a8ee4c9fa283b6324e898edcc97a243b4324e888ed4c97a203b2322e878eccc8fa1c3b0322e868ec4c8fa183ae322e858ebcc8f366325322cd9cc90c8fa143ac320e848eb4c87a103aa320e838eacc87a0c3a8320e828ea4c87361324321cea0c94c83a083a6320e818e9cc8735e323320cd7cc88c87a043a431ee800e88c7b9fe3a331fe7f0e80c7b9fa3a131fce80c94c7b3a1358325e7e0e78c7b9f639f31fce78c8cc7b39f32231fce78d5cc8b39f356323e7d0e70c7b9f239d31fce70c84c7b39d32031fce70d54c8339d354321e7b0e60c739ea39931de7a0e58c739e639731dce5cc90c779e439431ce788e54c7734c32331cce54c88c7739434d322e780e48c739de39331dcd2cc80c7739232131cce4cd28c879dc39031ce768e44c7739031f31cce44c78c7739034931ece44d20c7f9d838e31ae750e30c6b9d238d31be740e28c6b9ce38b31bce28c94c6b9cc38831ae728e24c6f38832331ace24c88c6f388341322ce24d00c8f9c838631ae718e1cc6f38632131ace1cc80c6f38633f320ce1ccf8c879c438431ae708e14c6f38431f31ace14c78c6f38433d31ece14cf0c7f9c038231ace08c74c6b38233b31ce6f0e00c639ba381319ce00ca4c63380339328e6d8dfcc6737e327318cdf8cdcc9b9b437c318e6c8df4c6737c325318cdf4c90c6737c335324cdf4cd0c979b037a318e6b8decc6737a323318cdecc88c6737a333322cdeccc8c8f9ac378318e6a8de4c67330321318ccc4c80c67379330319e6a0dd8c639a6377319ccbcc78c6737631f318cddccb8c6737732e31fe688dd4c6737531c319cdd4cb0c7799e373319cdccca8c6f99c460312e669184c4f99c45e30ee651168c3399245b30dcc48c3cc3399c458308e651150c1b992455307e631140c1398a451305e621138c1398644f305cc30c1cc1330d306305e671130c039944482fee649124bff3123012fee631110bf398a4452fde621108bf39864432fdcc30bfcbf330d2fe2fde611100beb98043e2fae5f90fcbef97c43c2fae5e90f4bef3062ff2facc1cbf8bef97843a2fae5d90ecbef3042fd2facc14bf0bef99c4382f6e6510d0bd39924352f5e6310c0bcb98a4312f3e6210b8bcb98642f2f3cc30bd4bcb30d2f42f3e6110b0bc398042a2f0e5f90acbc797c4282f0e5e90a4bc73062f52f0cc1cbd0bc79784262f0e5d909cbc73042f32f0cc14bc8bc79744242eee5c1088bbb96e4232efe5b1080bbb96a4212efcbf8bd4bbb2ff2f42efe5a1078bbb96641f2efcbf0bccbbb2fd2f22efe591070bbb96241d2efcbe8bc4bbb2fb2f02efe651058ba39924172e9e631048b9b98a4132e7e621040b9b9864112e7cc30ba4b9b30d2e82e7e601030b9397e40d2e5e5f1028b9397a40b2e5cc1cba0b979784082e4e5d9024b973042e72e4cc14b98b979704042e2e5b9014b8f96c4022e2e5a900cb8f2ff2e82e3e5a1000b8b9664012e3cbf0b9cb8b2fd2e62e3e590ff8b8b9623ff2e3cbe8b94b8b2fb2e42e3cff4bb0b873fd2f82ede570fe8b8395a3fb2e1e560fe0b839563f92e1cbd0ba4b832f52e82e1e550fd8b839523f72e1cbc8b9cb832f32e62e1e540fd0b8394e3f52e1cbc0b94b832f12e42e1e530fc8b8394a3f32e1cbb8b8cb832ef2e22e1e670fc0b739983ee2dae650fb0b6b9923ed2dbcc48b74b6b9903ea2d8e630fa0b6398a3e92d9e620f98b639863e72d9cc30b6cb639843e42d6e600f88b5b97e3e32d7cf88c24b7397c3e02d6e5e8f84b5f3062db2d6e5e0f78b5b9763df2d7cc10b64b5b3052d82d7e5d0f70b539703da2d4e5b8f6cb573da2dd2d4cf68c04b7396c3d82d4e5a8f64b572fe2db2d4cbfcb68b579683d62d4e598f5cb572fc2d92d4cbf4b60b579643d42d4e588f54b572fa2d72d4e580f48b4b3d22df2d2cf48be4b7b95c3d02d2e568f44b4f3d02dd2d2e560f38b4b9563cf2d3cf38b6cb4b3cf2f42dbe550f30b4b9523cd2d3cbc8b64b4b2f32d82d3e540f28b4b94e3cb2d3cbc0b5cb4b2f12d62d3e530f20b4b94a3c92d3cbb8b54b4b2ef2d42d3e510f10b439403c22d0e4f8f0cb4793c3c02d0e4e8f04b473c02d92d0e4e0ef8b439363bf2d1cb90b5cb432e52d62d1e4d0ef0b439323bd2d1cb88b54b432e32d42d1cee8b4cb439943b42cae648ed4b2f98c3b02c8e628ec4b279883ae2c8e618ebcb2730c2cb2c8cc34b28b279803aa2c6e5f8eacb1f97c3a82c6e5e8ea4b1f3072ca2c7e5e0e98b1b9763a72c7cc14b20b1f3a62c92c6e5d0e90b139703a22c4e5b8e8cb1796c3a02c4e5a8e84b173a02cb2c4ce84bf8b2f96839e2c4e598e7cb172fc2c92c4cbf4b20b1796439c2c4e588e74b1739c2c72c4ce74b18b1739c2fb2c6ce74be8b1f95c3982c2e568e64b0f9583962c2e558e5cb0f3972ca2c3e550e50b0b9523952c3cbc8b24b0b3952c82c3ce50bccb239503922c2e538e4cb0f2f02c72c2ce4cb18b0f3922f12c6e530e40b0b94a3912c3cbb8b14b0b3912c42c3ce40bbcb1394838e2c0e510e30b0394238d2c1e500e28b0393e38b2c1ce2cb28b0738a2e92cae4f0e20b0393a3892c1cb9cb20b073882c92c0e4e0e18b039363872c1cb94b18b073862c72c0ce1cb90b1f9343842c0e4c8e14b072e22c52c0cb8cb10b079303822c0ce08b0cb033822e12c2ce00b3cafb3802df2cee4a0df8afb92637f2bfcdf8b34afb37e2dd2cce490df0afb92237d2bfcdf0b2cafb37d2ca2bfcdf0b6cb2b92037a2bee478decaff37a2c92becdecb20aff37a2d92c8e470de0afb91a3792bfcb5cb18aff3782c72becde4b58b1f9183762bee458ddcaff2d42c52becb54b10aff9123752bfcdd4b08aff3752d22c3e438dccaff3732d02c1e660db8ae399436c2b8e648db4ae73122bb2b8e640da8adb98c3682b6e628da4adf36830f2bae620d98adb9863672b7cd98ae4adb9843642b4e600d88ad397e3632b5e5f0d80ad397a3612b5cd80ae4ad33613062b9e5e0d78ad397635f2b5cd78adcad335e3052b6cd7cc10adf97435c2b2e5c0d68acb96e35b2b3e5b0d60acb96a3592b3cd60ae4acb3582ff2b8e5a0d58acb9663572b3cd58adcacb3572fc2b7e590d50acb9623552b3cd50ad4acb3552b42b3cd50becad33552fa2b5e570d40ac395a3512b1e560d38ac395634f2b1cd38ae4ac395434c2b0e548d34ac734c2b72b0cd34ad8ac734c2f32b6cd34bc8adf95034a2b0e538d2cac734a2b52b0cd2cad0ac734b2f02b5e530d20ac394a3492b1cd20accac33492b22b1cd20bbcacb3492ee2b3e520d18abb9443442aee500d08abb93e3432afe4f0d00abb93a3412afcd00adcabb3412b62afcd04b98adf93833e2aee4d8cfcabf33e2b52aeccfcad0abf33e2e52b4ccfcb90ad793433c2aee4c8cf4abf2e22b32aecb8cac8abf93033a2aee4b8cecabf2e02b12aeccecac0abf33b2e02afcce8b84ac33382bd2accce0b7caf39263372adccd8aecab33362dd2bae490cd0ab39223352adccd0ae4ab33352b82adccd0b6cae33352da2b9e480cc8ab391e3332adccc8adcab33332b62adccc8b64adb3332d82b7e470cc0ab391a3312adccc0ad4ab33312b42adccc0b5cad33312d62b5e460cb8ab391632f2adcb54ac8ab732e2b32acccbcb50acf91432c2ace448cb4ab72d22b12accb4cac0ab791032a2ace438cacab732a2af2acccacab8ab732a2d12aeccacb40abf3282cf2bce420c98aab3262cd2bae410c90aab9023252abcc90b2cae39003222aae3f8c8caaf3222b72aacc8cad8aaf3222c92b6cc8cb20adf8fc3202aae3e8c84aaf3202b52aacc84ad0aaf3202c72b4cc84b18ad78f831e2aae3d8c7caaf31e2b32aacc7cac8aaf31e2c52b2cc7cb10acf8f431c2aae3c8c74aaf31c2b12aacc74ac0aaf31c2c32b0cc74b08ac78f031a2aae3b8c6caaf2c02af2aacb04ab8aaf8ec3182aae3a8c64aaf2bf2ac2abcc60ab4aab3192be2ade3a1178a838e045a29ee37916ca7f2a42a129ee3a1160a6b8e0454298e379154a678d8450296e359144a5f8d444e296e34913ca5f29e299296ca7ca60a5f8e0448290e379124a478d844428ee359114a3f8d444228ee34910ca3f29e29128eca7ca40a3f8cc43e28ce3290fca378c843c28ce3190f4a3729829128cca64a40a378c443a28ce3090eca3729628f28cca5ca38a378e8438288e3810d0a1b8de435287e3610c0a138d6431285e3510b8a138d242f285ca78a1ca1329f286285e3310a8a0b8ca42b283e3210a0a0b8c6429283ca60a1ca0b8c4426282e30909ca0f296285282ca5ca10a0f8bc422280e2e908ca078b8420280e2d9084a07290287280ca44a18a078b441e280e2c907ca0728e285280ca3ca10a078b041c280e2b9074a0728c283280ca34a08a078e041627ae37905c9ef8d8412278e35904c9e78d4410278e3490449e729f27a279e3310309db8ca40d277e3210289db8c640b277ca649e89df8c4408276e3090249df296279276ca5c9e09df8ba405275e2e10089d38b6403275ca409ec9d329127a275e2d10009d38b2401275ca3c9e09d78b03fe274e2b8ffc9d728c277274ca349d89d78a63fb273e290fe09cb8a23f9273ca1c9e89cf8a03f6272e278fdc9cf284279272ca149e09cf89c3f4272e268fd49cf282277272ca0c9d89cf8983f2272e258fcc9cf280275272ca049d09cf8e43ee26ce380fb09b38de3ed26de370fa89ab8d83e826ae358fa49af8d43e626ae348f9c9af29e26d26ae340f909a38cc3e2268e328f8c9a78c83e0268e318f849a729826d268cf80a649b38c43de268e308f7c9a729626b268ca5c9a89a78c03dc266e2f0f6899b8ba3db267e2e0f6099b8b63d9267cf609b499b8b43d6266e2c8f5c99f3d626b266cf5ca389af8b03d4266e2b8f5499f28c269266ca349a099f8ac3d2264e2a0f409938a63d1265e290f389938a23cf265cf389b49938a03cc264e278f3499728426b264ca149a899789c3ca264e268f2c997282269264ca0c9a09978983c8264e258f24997280267264ca0499899788c3c2262e228f0c98f8883c0262e218f0498f27826b262e210ef898b8823bf263c9d89a498b3be277268e200ef098b87e3bd263c9d099c98b3bc275266cee899498b8e83b825ee380ed09738de3b525de360ec096b8d63b125be350eb896b8d23af25be330ea89638ca3ab259e320ea09638c63a9259e310e989638c23a7259ca5896c9638bc3a2256e2e8e8c95f8b83a0256e2d8e8495f8b439e256e2c8e7c95f28f25a257ce7ca3896f8b039c256e2b8e7495f28c259256ce7496095f39c28d258e2a0e609538a4396254e288e5c9578a0394254e278e5495728425b254ca1496895789c392254e268e4c957282259254ce4c960957392283258e260e40953896391255ca0095c953391256255ce40a0495b89038c252e238e3494f88c38a252e228e2c94f27b25c253e220e2094b886389253c9e096c94b27925a253e210e1894b882387253c9d896494b277258253e200e1094b87e385253c9d095c94b275256253e1f0e0894b382255252ce089cc953380261250ce009c498387437e250cdf897c94387037c250e1b8df494737c25d250e1b0de894386a37b251c9ac96894737a25b250cdec9a896f868378250e198de4947269258251cde0964943379268259e190dd8943862377251c99c958947376257250cddc99895f85e375251cdd4950947375264255e168dcc947373262253e3a0dc09338e036c24ae378db492f8d8368248e358da49278d4366248e348d9c92736624b248e340d9091b8cc362246e328d8c91f8c8360246e318d8491f36024b246e310d7891b8c235f247ca5892491b35e297248e300d709138bc35a244e2e8d6c9178b8358244e2d8d6491729124a245cd6092c9138b4356244e2c8d5c91728e249244cd58a3c9238b0354244e2b8d5491728c247244cd5491891735428d246cd54a3091f8ac352242e2a0d4090b8a434e242e288d3c90f34e24b242e280d3090b89e34d243ca1092490b34d248243e270d2890b89a34b243ca0c91890f34a247242cd2ca0891f898348242e258d2490f348245242cd2491090f348281244cd24a00917890344240e238d1490788c342240e228d0c907888340240e218d04907340249240cd04920907340279248e210cf890388233f241ccf891c90333f246241ccf89dc91b33f276247e200cf090387e33d241c9d0914903275244241e1f0ce890387a33b241c9c890c903273242241e1e0ce08fb87433623ee1c8cdc8ff87033423ee1b8cd48ff33424b23eccd09b492b86c33223ee1a8ccc8ff33224923ecccc9208ff86833023ee198cc48ff33024723eccc49188ff330269246ccc49a091f86432e23ee188cbc8ff26724423fccb89148fb32f266245e180cb08fb85e32d23fc9949088ff32c24323eccb499090f85c32a23ee168cac8ff32a24123eccac9008ff32a263240ccac98890732826123ce150c988f385232723de140c908f384e32523de130c888f384a32323dcc889248f332324823dcc8896c92332325a249e120c808f384632123dcc8091c8f332124623dcc8496091f84431e23ce108c7c8f731e24523ccc7c9108f731e257244cc7c95891784031c23ce0f8c748f731c24323ccc749088f731c255242cc7495090f83c31a23ce0e8c6c8f725224123cc94c9008f783831823ce0d8c648f731823f23ccc609448fb31925023fe380c488db8de313237e360c388d38d630f235e350c308d38d230d235cc308dc8d330c29f236e330c208cb8ca309233e320c188cb8c6307233ca608dc8cb8c4304232e308c148cf304235232cc14a588d78bc300230e2e0bf88c38b62ff231cbf88dc8c32fe291236e2d0bf08c38b22fd231cbf08d48c32fc28f234e2c0be88c38ae2fb231cbe88cc8c32fb232231cbeca308cf8a82f622ee298bdc8bf8a42f422ee288bd48bf2f423722ee280bc88bb89e2f322fcbc88d48bb89c2f022ee268bc48bf2f023322ecbc48c88bf2f0283232e260bb88bb8962ef22fcbb88c48bb2ef23022fcbbca008c788c2e822ce228ba48b78882e622ce218b9c8b78842e422ce208b948b72e423322ccb948c88b72e5276233e200b888b387e2e322dcb888c48b32e323022dcb889d48c32e3274231e1f0b808b387a2e122dc9c88bc8b32e122e22de1e0b788ab8742dc22ae1c8b748af8702da22ae1b8b6c8af2da23722ae1b0b608ab86a2d922bcb608d48ab2d826b234e1a0b588ab8662d722bc9a48c88af2d623322acb5c8c88af2d6269232cb5c9a08cf8642d422ae188b548af2d423122acb548c08af2d4267230cb549988c78602d222ae178b4c8af26422f22acb4c8b88af2d226522ee170b408ab85a2d122bcb408b48ab2d122c22bcb4098c8b32d126222de150b308a38502ca228e138b2c8a784c2c8228e128b248a72c8235228cb2096c8d38482c6228e118b1c8a72c6233228cb1c9608cf8442c4228e108b148a72c4231228cb148c08a72c4257230cb149588c78402c2228e0f8b0c8a72c222f228cb0c8b88a72c225522ecb0c9508bf83c2c0228e0e8b048a72c022d228cb048b08a72c025322ccb049488b78382be228e0d8afc8a72be22b228caf89448ab2bf25022be0c0ae889b82e2bb227e0b0ae089b82a2b9227cae08dc89b2b824b236e0a0ad889b8262b7227cad88d489b2b7234227cad89248d32b7248235e090ad089b8222b5227cad08cc89b2b5232227cad091c8cb2b5246233e080ac889b81e2b3227cac88c489b2b3230227cac89148c32b3244231e070ac089b81a2b1227cac08bc89b2b122e227cac090c8bb2b124222fe060ab889b8162af227cab88b489b2af22c227cab89048b32af24022de050ab089b8122ad227cab08ac89b2ad22a227cab08fc8ab2ad23e22be040aa889b80e2ab227c8f08a489b23d228227e01116886b80245b21be0111508537f844e212dfd913c84f21a215212e0111208337f844220adfd910c82f21a20d20adfb10f08237ea43d209c8508348237e843a208df990ec82721220b208e0110d080b7f842e200dfd90bc80721a203200dfb10a07fb7ea4291ffc85080c7fb7e84261fedf9909c7ff2122011fedf710807f37da4211fddf610787f37d641f1fddf510707f37d241d1fdc8207fc7f37fa4131f5dfe10407d37f64111f5dfb90347cf7ec40a1f2dfa902c7cf7e84081f2df990247cf7de4051f1df710087c37da4031f1df610007c37d64011f1df50ff87c37d23ff1f1c8247c87c77ca3fb1efdf20fe07bb7c63f91efdf10fd87bb7c23f71efcfdc7d07bf7c03f41eedef8fd47bf1fe1f31eec7fc7c87bf7bc3f21eedee8fcc7bf1fc1f11eec7f47c07bf8043ec1e8dff0fa079b7f83e61e6dfd8f9c79f21a1e91e6dfb0f807937ea3e11e5c8507a47937e83de1e4df98f7c7972121e71e4df70f6078b7da3d91e3c8307a478b7d83d61e2df58f5c78f20a1e71e2df50f5078b7d23d51e3c82079478b7cc3d01e0df20f387837c63cf1e1c8087a47837c43cc1e0df08f347872001e71e0df00f287837be3cb1e1c7f87947831ff1e41e1def0f207837ba3c91e1c7f078c7831fd1e21e1dec0f0877b7ae3c31dfdeb0f0077b7aa3c11dfdea0ef877b7a63bf1dfde90ef077b7a23bd1dfc7c478877f3ba1e11dee008ed47677f83ae1d6dfd8ebc75f7ee3ab1d5dfb0ea07537ea3a91d5dfa0e987537e63a71d5c84875c7537de3a31d3df70e8074b7da3a11d3df60e7874b7d639f1d3df50e7074b7d239d1d3c82475074f39c1d51d2ce748207577c83961d0df18e5c7477c43941d0df08e547473941d71d0df00e487437be3931d1c7fc7507473921d51d0ce4c7f87577bc3901d0dee8e447473901d31d0ce447487473901fd1d2ce447f074f7b238d1cfdec0e2873b7ae38b1cfce2c76073f7ac3881cedea8e2473f3891d61cfdea0e1873b7a63871cfc7c875473b1f31d41cfde90e1073b7a23851cfc7c074c73b1f11d21cfde80e0873b1ef1d01cfce0874473b79837e1ccde50df073379237d1cdcdf076473379037a1ccde38dec73737a1d71ccde30de073378a3791cdc7907547331e51d41cdde20dd87337863771cdc78874c7331e31d21cdde08dd47373751d01cdcdd478074777e3731cdcdcc77873f80436c1c6dff0da07137f83661c4dfd8d9c71721a1c71c4dfc0d8870b7ec3601c2dfa8d8470f2141c71c2dfa0d7870b7e635f1c3c84871470b7dc3581c0df68d6470720c1c71c0df60d587037d63571c1c8287147037d43541c0df48d547072081c31c0c8247087077cc3501bedf20d386fb7c634f1bfdf10d306fb7c234d1bfc8047106ff34c1c51bedf00d286fb7be34b1bfc7f870c6fb1ff1c21bfdef0d206fb7ba3491bfc7f07046fb1fd1c01bfdec0d086f37ae3431bddeb0d006f37aa3411bdcd007146f33411c41bddea0cf86f37a633f1bdccf870c6f333f1c21bdccf87cc70b7a433c1bcde88cf46f71f01c11bcc7c47006f77a033a1bcde78cec6f733a1bf1bcccec6f86f733a1ef1beccec7b86ff7983361bade50cd06eb7923351bbccd071c6eb7903321bade38ccc6ef3321c51bade30cc06eb78a3311bbccc070c6eb3311c21bbde20cb86eb78632f1bbc7887046eb1e31c01bbde10cb06eb78232d1bbc7806fc6eb32d1be1bbccb07846fb78032a1baddf8cac6ef32a1bd1baccac6f06ef32a1df1bcccac7786f77743241b8ddc8c946e77703221b8ddb8c8c6e73221c51b8ddb0c806e376a3211b9cc8070c6e33211c21b9dda0c786e376631f1b9cc787046e331f1c01b9cc7874c70331f1d21c1dd90c706e376231d1b9cc706fc6e331d1be1b9cc707446fb31d1d01bfdd80c686e375e31b1b9c7386f46e31cf1bc1b9dd70c606e375a3191b9c7306ec6e33181cd1bae010c486cb8023131b3dff0c386c37f830c1b0dfd8c346c721a1b31b0dfc0c206bb7ec3061aedfa8c1c6bf3061b31aecc188546cb7e83041aedf98c146bf2121b11aec84c6c06bf7e03001acdf70bf86b37da2ff1adcbf86cc6b37d82fc1acdf58bf46b72fc1b11accbf082c6c37d42fa1acdf48bec6b72081af1acc8246b86b77cc2f61aadf20bd06ab7c62f51abcbd06cc6ab7c42f21aadf08bcc6af2001b11aadf00bc06ab7be2f11abcbc06bc6ab2f11ae1abdef0bb86ab7ba2ef1abc7f06b46ab1fd1ac1abdec0ba06a37ae2e91a9deb0b986a37aa2e71a9cb986c46a37a82e41a8de98b946a72e41af1a8cb946b86a77a42e21a8de88b8c6a71f01ad1a8cb8c6b06a77a02e01a8de78b846a72e01ab1a8cb846a86a72e01ef1aacb847b86af7982dc1a6de50b6869b7922db1a7cb686cc69b2db1b21a7de40b6069b78e2d91a7cb606c469b2d91b01a7de30b5869b78a2d71a7cb586bc69b2d71ae1a7cb587946bb7882d41a6de18b5469f2d41ad1a6cb546b069f2d41e31accb547886b77842d21a6de08b4c69f1e01ab1a6cb4c6a869f2d21e11aade00b4069b77e2d11a7c77c6a069f2d01a91a6cb447786a77742ca1a4ddc8b2c6977702c81a4ddb8b246972c81b11a4cb246c069776c2c61a4dda8b1c6972c61af1a4cb1c6b86972c71d41afdda0b106937662c51a5cb106b46932c51ac1a5cb1074c6b32c51d21addd90b086937622c31a5cb086ac6932c31aa1a5cb0c7406af7602c01a4dd78b046971cf1a81a5cb006a46932c11ce1a9dd70af869375a2bf1a5c73069c6932be1cd1a6dd50ae868b7502b81a2dd38ae468f2b81b31a2cae071c6cb74c2b61a2dd28adc68f2b61b11a2cadc6c068f2b61c51b0cadc7106c77482b41a2dd18ad468f2b41af1a2cad46b868f2b51c21afdd10ac868b7422b31a3cac86b468b2b31ac1a3cac87046b32b31c01addd00ac068b73e2b11a3cac06ac68b2b11aa1a3cac06fc6ab2b11be1abdcf0ab868b73a2af1a3cab86a468b2af1a81a3cab86f46a32af1bc1a9dce0ab068b7362ad1a3cab069c68b2ad1a61a3cab06ec69b2ad1ba1a7dcd0aa868b7322ab1a3c6e069468b2ab1a41a3caa86e46938042a419cdff0a8066b7fa2a119bdfe0a7866b7f629f19bc86867466b7f029a198ca6c6786677ec298198dfa8a6466729819d198dfa0a586637e6297199ca5866c66329621319adf80a4865b7dc290196df68a4465f20c19d196ca408346737d828e196df58a3c65f20a19b196df50a3065b7d228d197ca3066465b7cc288194ca246786577c8286194df18a1c65728619d194ca1880c6737c4284194df08a1465720019b194df00a086537be283195ca086646532831fe199def0a006537ba281195ca0065c653281196195ca007f465b2811fc197dec09e864b7ae27b193deb09e064b7aa279193c9e466864f7a8276192de989dc64f277198193de909d064b7a2275193c9d065c64b275196193de809c864b79e273193c7bc65064f272195192c9cc7b865779826e190de509b064379226d191c9b067464326d19c191de409a864378e26b191c9a866c64326b19a191de309a064378a269191c790664643269198191c9a0794663788266190de1899c6471e2197190c78c658647784264190de089946471e0195190c784650647780262190ddf898c647263192191c98877c64b2631de193dde097863b77425c18eddc897463f25c19d18eddc096863b76e25b18fc96866c63b76c25818edda896463f25819918ec96466063f2591d4199dda095863b76625718fc95865c63b25719618fdd9095063b76225518fc95065463b25519418fc95074465376025218edd7894c63f1cf19218fc94864c63b2531ce193dd7094063b75a25118fc73064463b1cd19018fdd4092863374e24b18dc92867463374c24818cdd2892463724819b18cc9246686372491c419bdd2091863374624718dc91866463324719818dc91870c6632471c2199dd1091063374224518dc91065c63324519618dc91070465b2451c0197dd0090863373e24318dc90865463324319418dc9086fc6532431be195dcf090063373a24118dc90064c63324119218dc9006f464b2411bc193dce08f863373623f18dc6e864463323f19018dc8f86ec64373423c18cdcc88f463723c18f18cc8f463863723c1b918ec8f46e063f72823618adc988dc62f23619d18ac8d86cc67372423418adc888d462f23419b18ac8d466862f2341b119ac8d46c066f72023218adc788cc62f23219918ac8cc66062f2321af198c8cc6b866771c23018adc688c462f23019718ac8c465862f2301ad196c8c46b065f71822e18adc588bc62f22e19518ac8bc65062f22e1ab194c8bc6a865771422c18adc488b462f22c19318ac8b464862f22c1a9192c8b46a064f71022a18adc388ac62f22a19118ac8ac64062f22a1a7190c8ac69864770c22818adc288a462f22818f18ac8a463862f2281a518ec8a469063f70822618adc1889c62f1a318c18bc89863462b2261a318cc89c6886376f044e176dbc11085bb6e443c16cdb810e85b36de43b16ddbc10b85936e4428162db8109858b6d4420160db490845876d041e160db3907c5876cc41c160db2907458716c163160db4900c5576d0400154db390045576cc3fe154db28ffc5576be3f9153daf0fd854b6ba3f7153dae0fd054b6b63f5153dad0fc854b6b23f3153dbc0f9852b6e43e0148db80f785236de3df149c5d852c5236d43d8146db40f5851b6cc3d4146db28f5451f16c149146db00f3851316614d144daf0f305136ba3cd145c59052c5136b83ca144dad8f2c517162149144dad0f205136b23c9145c58051c5136a43c0142da80ef850b69e3bf143da70ef050b69a3bd143cee851450b6f03ae13adb90ea04e36e03a6138db50e804db6d23a1137db40e784db6ce39f137db30e704db6ca39d137daf0e504d36b8392134dad8e4c4d76b4390134dac8e444d76a638b133da88e244cf6a0386132da78e1c4cf69c384132da68e144cf155136133da60e084cb68c37c130da20de84c368637b131c5284ec4c3684378130da08de44c7148139130da00dd84c367e377131c5184dc4c367a375131cdd44d04c7375144135d9d8dcc4c7373142133dbc0d984a36e4360126db80d7849b6de35f127db50d604936d0356124db38d5c49716e129124db30d504936ca355125c5b049c4936c034e122daf0d3048b6ba34d123c5904a448b6b834a122dad8d2c48f162127122dad0d2048b6b2349123c58049448b6a6343121da90d004836a2341121da80cf848369e33f121da70cf048369a33d121c55049448369833a120da58cec487152123120da30cd047b68833211eda18ccc47f14a12911eda10cc047b68233111fc52049c47b68032e11ed9f8cbc47f14612511ec51c49047f67c32c11ed9e8cb447f14412311ec51448847f67832a11ed9d8cac47f14312011fd9a8c9447766832211cd998c8c47766432011cd988c8447713812711cd980c7847365e31f11dc4d849447313712411dd970c7047365a31d11dc4d048c47313512211dd960c6847365631b11dc4cc48047765431811cd948c6447713011f11cdbc0c304536e4306112db80c1044b176115112db50bf84436d02fc110db38bf44476cc2fa110db28bec4476c02f410edaf0bc843b6ba2f310fdae0bc043b6b62f110fc58844c43b6b42ee10edac8bbc43f16011110ec58444043f6a62e910dda90b984336a22e710dda80b9043369e2e510dda70b8843369a2e310dc5544404376982e010cda58b8443768c2da10acb6845c42b6882d810ada18b6442f14a11510ada10b5842b6822d710bc52044c42b6802d410ad9f8b5442f14611110ac51c44042f67c2d210ad9e8b4c42f14410f10ac51443842f6782d010ad9d8b4442f14210d10ac50c43042f6682c8108d998b244276642c6108d988b1c4276602c4108d978b14427136111108c4dc44042765c2c2108d968b0c42713410f108c4d44384276582c0108d958b0442713310c109d950af84236522bf109c4c042c42313110a109d920ae041b6462b9107d910ad841b6422b7107d900ad041b63e2b5107c49844c41b63c2b2106d8e8acc41f124111106c49444041f6382b0106d8d8ac441f12210f106c48c43841f6342ae106d8c8abc41f12010d106c48443041f6302ac106d8b8ab441f11e10b106c47c42841f62c2aa106d8a8aac41f11c109106c47442041f6f029e0feca784043fb6e42980fcdb80a583f36de2970fdc5d83fc3f36d42900fadb40a383eb6ce28f0fbc5b83fc3eb6cc28c0fadb28a343ef16c0fd0fadb00a183e36bc2840f8dae8a143e76b82820f8dad8a0c3e71620fd0f8dad0a003e36b22810f9c5803ec3e36a42780f6da809d83db69e2770f7da709d03db69a2750f7c5503ec3db1550fa0f7da609c83db6962730f7c5483e43db68c26c0f4da209a83d368626b0f5c5283fc3d36842680f4da089a43d71480fd0f4da009983d367e2670f5c5183ec3d31470fa0f5d9f09903d367a2650f5c5103e43d31450f80f5d9e09883d36762630f5c98c3d83d766c25c0f2d9a09683cb66625b0f3d9909603cb6622590f3c4e03f43cb6602560f2d97895c3cf1360fb0f2c4dc3e83cf65c2540f2d9689543cf1340f90f2c4d43e03cf6582520f2d95894c3cf1330f60f3d9509403cb6522510f3c4c03d43cb64824a0f0d91892c3c76442480f0d9089243c71280ff0f0d9009183c363e2470f1c4983f43c363c2440f0d8e89143c71240fb0f0c4943e83c76382420f0d8d890c3c71220f90f0c48c3e03c76342400f0d8c89043c71200f70f0c9043d83c763023e0f0d8b88fc3c711e0f50f0c47c3d03c762c23c0f0d8a88f43c711c0f30f0c4743c83c76202360eed8708d03bb61a2350efc8d03fc3bb6182320eed8588cc3bf2320fd0eec8c844c3f36142300eed8488c43bf1110fa0efd8408b83bb60e22f0efc4383e43bb10f0f80efd8308b03bb60a22d0efc4303dc3bb22d0f60efd8208a83bb60622b0efc4283d43bb10b0f40efd8108a03bb6022290efc4203cc3bb1090f20efd8008983bb5fe2270efc4183c43bb1070f00efdbc086839b21a0e90e6db908503936e02120e4db7884c3971760e70e4c84c3983976d420c0e2c8303a438b20d0e80e3db4082838b6ce20b0e3c82839c38b20b0e60e3db3082038b6ca2090e3c82039438b2090e40e3db008083832020e90e0daf08003836ba2010e1c80039c3832010e60e1dae07f83836b61ff0e1c7f83943831ff0e40e1dad07f03836b21fd0e1c58038c3831fd0e20e1da907d037b6a21f50dfc7d439837f6a01f20deda787cc37f1560e50dec7cc39037f69c1f00deda687c437f1540e30dec7c438837f6981ee0deda587bc37f1520e10deda307a03731e80e90dcda207983736861e70ddc52839c3731e70e60ddda107903736821e50ddc7903943731e50e40ddda0078837367e1e30ddc78838c3731e30e20ddc78851c38b67c1e00dcd9e87843771e00e10dcc7843803771e01450e0d9e07783736761df0ddc50c37837766c1d80dad9a876436f1d80e90dad9a075836b6661d70dbc75839c36b1d70e60dbd99075036b6621d50dbc75039436b1d50e40dbd98074836b65e1d30dbc74838c36b1d30e20dbd97074036b65a1d10dbc74038436b1d10e00dbd96073836b6561cf0dbc73837c36b1cf0de0dbc73c4c837f6541cc0dad94873436f1300dd0dac7304c43736481c60d8c7183a43636441c40d8d9087143671c40e70d8c7143983676401c20d8d8f870c3671c20e50d8c70c39036763c1c00d8d8e87043671c00e30d8c7043883671c01250e2d8e06f83636361bf0d9c6f83843631bf0e00d9d8d06f03636321bd0d9c6f037c3631bd0de0d9c6f448037f6301ba0d8d8b86ec3671ba0dd0d8c6ec3703671ba11f0dcc6ec47837762c1b80d8d8a86e436711d0da0d9c6e036c3631b911c0dbd8806c835b1b20e90d6d8706c035b61a1b10d7c6c039c35b1b10e60d7c6c045439b6181ae0d6d8586bc35f1ae0e50d6c6bc39035f6141ac0d6d8486b435f1ac0e30d6c6b438835f1ac1110e2d8406a835b60e1ab0d7c6a838435b1ab0e00d7c6a843c38360c1a80d6d8286a435f1a80df0d6c6a437835f1a910c0dfd82069835b6061a70d7c69837435b1a70dc0d7c69842c3731a710a0ddd81069035b6021a50d7c69036c35b1a50da0d7c69042436b1a51080dbd80068835b5fe1a30d7c41836435b1070d80d7d7d067035319c0e90d4d7c06683535ee19b0d5c66839c35319b0e60d5c6683fc39b5ec1980d4d7a86643571980e50d4c6643903571980fd0e4d7a06583535e61970d5c65838c3531970e20d5c6583ec38b5e41940d4d7886543571940e10d4c6503e43835e01920d4d77864c3571920df0d4c64c3783571920f70dec64c3d837f5dc1900d4d7686443571900dd0d4c6443703571900f50dcc6443d03775d818e0d4d75863c35718e0db0d4c63c36835718e0f30dac63c3c836f5d418c0d4d7486343570f10d80d5c63036435318d0f00d9d7406283535ce18b0d5c3bc35835718a0d70d4c62c3b835f5b844e0c0d6e11082e35ac43c0b6d6a10e82db5b842e0aed6b10a02b35a84260acd6710802ab59841e0aad0782bc2ab59441c0aac2d82b42ab5863f909dd608fdc2775803f409cd5f8fd427757c3f209cd5e8fcc2775b83e6094d6b0f8024b5a83de092d670f602435983d6090d650f502430b6093090d620f3823b5843cc08ed600f2823b0ac09308ed5f0f2023b57a3c908fc2a824423b5683be08cd590ef02333ba08f08cd6e0eb82135ac3a8082d6a0e9820b59c3a0080d660e7820359439c080d5b8e2c1f756a38907dd598e1c1f756438407cd588e141f756038207cd550df01eb55037a07ad530de01eb54a37907bc24820c1eb54837607ad518ddc1ef09008107ad508dd41ef53e37307bcdcc2301f75b8366072d6b0d801c35a835e070d670d601bb59835606ed650d501bb58834e06cd610d301b358034a06cd5f0d201b356e34306bd5a8d041af56633f06bd590cf01ab56233d06bd580ce81ab55e33b06bd550cd01a3550332068d530cc01a354a331069c2481c41a354832e068d518cbc1a709006f068d510cb01a354232d069c2381b41a354032a068d4f8cac1a732b06a069d4c0c8819b52e323067d4b0c8019b52a321067d4a0c7819b52631f067d490c7019b52231d067d480c6819b51e31b067c1f41a819f51c318066d468c6419f07a069066d6e0c3017b5ac30605cd6a0c1017359c2fe05ad660bf016b5942fa05ad620bd01635842f2058cbc817c1635802f0058d5f0bb816357a2ef059cbb816c16356a2e7057d598b9415f5642e2056d588b8c15f5602e0056d578b8415f5542da054d540b6015309405f054d530b5815309205d054d520b501535462d5055c24016c1535442d2054d508b4c15708e059054c23c1601575402d0054d4f8b441572d1056055d4c0b2014b52e2c9053d4b0b1814b52a2c7053d4a0b1014b5262c5053d490b0814b5222c3053d480b0014b51e2c1053c1f415814f51c2be052d468afc14f07a055052d440ae014350c2b6050d428adc1475082b4050d418ad41475042b2050d408acc14706e05b050d400ac01434fe2b1051cac01641434fc2ae050d3e8abc14706b056051d3e0ab01434f62ad051c1a0154143069054051d3d0aa81434f22ab051c19814c143067052051d6e0a781235ac298046d6a0a5811b59c290044d660a3811359428c044d620a1810b584284042d600a0810b57c280042d5e8a0410f280045042d5989dc107564274040d5889d4107560272040d5789cc10755426c03ed5409a80fb26a04903ed5309a00fb54a26903fc24811c0fb54826603ed51899c0ff09004503ed5109900fb54226503fc23810c0fb54026203ed4f898c0ff26304003fd4b896c0f752c25803cd4a89640f752825603cd49895c0f752425403cd4889540f752025203cd47894c0f707d04003dd4709400f351a25103dc1e80fc0f351024a03ad4309200eb50a24903bc9201240eb50824603ad41891c0ef50424403ad4089140ef06e04503ad4009080eb4fe24303bc1b010c0eb4fc24003ad3e89040ef06b04003bd3e08f80eb4f623f03bc1a00fc0eb06903e03bd3d08f00eb4f223d03bc1980f40eb06703c03bd3a08d80e34e4234038d3808c80e34de233039c8c811c0e34dc230038d3688c40e74d822e038d3588bc0e74d422c038d3488b40e7057040039d3408a80e34ce22b039c1500fc0e305503e039d3308a00e34ca229039c1480f40e305303c039d3208980e34c6227039c1400ec0e305103a039d6e08680c35ac21402ed6a08480bb59c20c02cd6608280b359420802cc8200bc0b358820202ad6108000ab5801fe02ac7f80bc0ab57c1fc02ad5e87f40af5661f3029d5887c40a75601ee028d5787bc0a75541e8026d54079809b1e6031026d53079009b09202f026d52078809b5461e3027c2400b409b5441e0026d50878409f08e02b026d50077809b53e1df027d4d07600935301d6024d4b075009352a1d5025d4a07480935261d3025d4907400935221d1025d48073809351e1cf025c1f40a009751c1cc024d46873409707a027024d44071808b50c1c4022d42070808b5061c3023c7080bc08b5041c0022d40870408f1c002d022d4006f808b4fe1bf023c1b00ac08b4fc1bc022d3e86f408f06b028023d3e06e808b4f61bb023c1a009c08b069026023d3d06e008b4f21b9023c19809408b067024023d3a06c80834e41b0020c6c00c40834e01ae020d3786bc0871ae02f020d3706b00834da1ad021c1680b40834d81aa020d3586ac08705802b020d3506a00834d21a9021d3406980834ce1a7021c15009c083055026021d3306900834ca1a5021c148094083053024021d3206880834c61a3021c14008c083051022021d2f067007b4b819a01ec6680c407b4b419801ed2c866407f4b019601ed2b865c07f19602d01ed2b065007b4aa19501fc6500ac07b4a819201ed29864c07f04102801fd29064007b4a219101fc0fc09807f19002701ed28063807b49e18f01fc0f409007f18e02501ed27063007b49a18d01fc0ec08807f18c02301ed26062807b49618b01fc0e008407b03902001fd6e05f805b5ac178014d6a05d8053176017014d6705c004b59816e012c5b805c04b59416c012c2d805404b588166010d610590043164017010d600588043162015010d5f058004357a161011c58004c04356215500fd58054803b55e15300fd55053003355014a00cc52805c03354c14800cc52005403354814600cd51851c03714601300cc51824404b54414400cd50851403708e01100cc51023c04354014200cd4f850c03753413c00ad4c04e802b52c13800ad4a04d802b52613700bc4d804c02b52413400ad4884d402f52013200ad4784cc02f13300e00bd4704c002b51a13100bc1e803402b51012a008d4304a0023128017008d420498023126015008d410490023502125009c49004c023500122008d3f848c027122011008d3f04800234fa121009c4840380274f811e008d3d847c02706800d008d3d04700234f211d009c19c02802711c00b008c47419802f4e8116006d39045001b114017006d38044801b112015006d37044001b4da111007c44004c01b11005b012d36043801b4d610f007c43804401b4d410c006d34843401f4d010a006d33842c01f05400d006d33042001b4ca109007c14c02801f10800b006c42414802f4c8106006d31841c01f051008007c41802401b107050009d2f04000134b80fe004c3f805c0134b40fc004d2c83f40170fc015004d2c03e80134ae0fb005c3e804c0134ac0f8004d2a83e40170f8011004c3e010c0434a80f6004d2983dc0170f700e005d2903d00134a20f5005c3d00340130f500c005c3d00fc0330f503e00dd2803c801349e0f3005c3c802c0130f300a005d2703c001349a0f1005c0ec0200170f0009004d2603b80134960ef005c0e40180170ee007004c3bc0e001f48c0e8002d22039800b4860e7003d21039000b4820e5003c39005400b4800e2002d1f838c00f0e2013002c3880b404b47c0e0002d1e838400f0e0011002c3800ac0434780de002d1d837c00f0df00e003d1d037000b4720dd003c37003400b0dd00c003c37009c0330dd02600dd1c036800b46e0db003c36802c00b0db00a003c36809402b46c0d8002d1a836400f022009002c36402000f0d8023008d1a035800b4660d7003c08001c00b0d7006003c35808401b4640d4002d18835400f01e005002c07c01000f

def rawRow (i : Nat) : Array Nat :=
  if i < 9538 then
    let word := (packed >>> (38 * i)) &&& 274877906943
    let a := (word >>> 2) &&& 4095
    let b := (word >>> 14) &&& 4095
    let c := (word >>> 26) &&& 4095
    match word % 4 with
    | 1 => #[a]
    | 2 => #[a,b]
    | 3 => #[a,b,c]
    | _ => #[]
  else #[]

def raw : Array (Array Nat) := Array.ofFn (fun i : Fin 9538 => rawRow i.val)

end E107PackedRawB95b

namespace E107Optimized
open Fleet107

def clauseListEq : List Clause → List Clause → Bool
  | [], [] => true
  | a :: as, b :: bs => ((a.pos == b.pos) && (a.neg == b.neg)) && clauseListEq as bs
  | _, _ => false

theorem clauseListEq_sound {xs ys : List Clause}
    (h : clauseListEq xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => simp [clauseListEq] at h
  | cons x xs ih =>
      cases ys with
      | nil => simp [clauseListEq] at h
      | cons y ys =>
          cases x with
          | mk xp xn =>
              cases y with
              | mk yp yn =>
                  simp only [clauseListEq, Bool.and_eq_true] at h
                  have hp : xp = yp := by simpa using h.1.1
                  have hn : xn = yn := by simpa using h.1.2
                  have hx : (⟨xp, xn⟩ : Clause) = ⟨yp, yn⟩ := by
                    cases hp
                    cases hn
                    rfl
                  rw [hx, ih h.2]

end E107Optimized

namespace E107VerifiedSelection
theorem chooseFrom_map (k : Nat → Bool) (f : α → β) (xs : List α) (o : Nat) :
    chooseFrom k o (xs.map f) = (chooseFrom k o xs).map f := by
  induction xs generalizing o with
  | nil => rfl
  | cons x xs ih => cases h : k o <;> simp [chooseFrom, h, ih]
theorem chooseFrom_append (k : Nat → Bool) (xs ys : List α) (o : Nat) :
    chooseFrom k o (xs ++ ys) =
      chooseFrom k o xs ++ chooseFrom k (o + xs.length) ys := by
  induction xs generalizing o with
  | nil => simp [chooseFrom]
  | cons x xs ih =>
      cases h : k o <;>
        simp [chooseFrom, h, ih, Nat.add_comm, Nat.add_left_comm]
end E107VerifiedSelection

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

private def validWords : Array Nat := #[1092,1093,1094,1096,1097,1098,1099,1100,1101,1105,1106,1107,1108,1109,1110,1112,1113,1114,1115,1122,1123,1124,1125,1126,1128,1129,1130,1131,1132,1133,1348,1349,1350,1352,1353,1354,1355,1356,1357,1361,1362,1363,1364,1365,1366,1368,1369,1370,1371,1378,1379,1380,1381,1382,1384,1385,1386,1387,1388,1389,1604,1605,1606,1608,1609,1610,1611,1612,1613,1617,1618,1619,1620,1621,1622,1624,1625,1626,1627,1634,1635,1636,1637,1638,1640,1641,1642,1643,1644,1645,2372,2373,2374,2376,2377,2378,2379,2380,2381,2385,2386,2387,2388,2389,2390,2392,2393,2394,2395,2402,2403,2404,2405,2406,2408,2409,2410,2411,2412,2413,2628,2629,2630,2632,2633,2634,2635,2636,2637,2641,2642,2643,2644,2645,2646,2648,2649,2650,2651,2658,2659,2660,2661,2662,2664,2665,2666,2667,2668,2669,2884,2885,2886,2888,2889,2890,2891,2892,2893,2897,2898,2899,2900,2901,2902,2904,2905,2906,2907,2914,2915,2916,2917,2918,2920,2921,2922,2923,2924,2925,3140,3141,3142,3144,3145,3146,3147,3148,3149,3153,3154,3155,3156,3157,3158,3160,3161,3162,3163,3170,3171,3172,3173,3174,3176,3177,3178,3179,3180,3181,3396,3397,3398,3400,3401,3402,3403,3404,3405,3409,3410,3411,3412,3413,3414,3416,3417,3418,3419,3426,3427,3428,3429,3430,3432,3433,3434,3435,3436,3437,4420,4421,4422,4424,4425,4426,4427,4428,4429,4433,4434,4435,4436,4437,4438,4440,4441,4442,4443,4450,4451,4452,4453,4454,4456,4457,4458,4459,4460,4461,4676,4677,4678,4680,4681,4682,4683,4684,4685,4689,4690,4691,4692,4693,4694,4696,4697,4698,4699,4706,4707,4708,4709,4710,4712,4713,4714,4715,4716,4717,4932,4933,4934,4936,4937,4938,4939,4940,4941,4945,4946,4947,4948,4949,4950,4952,4953,4954,4955,4962,4963,4964,4965,4966,4968,4969,4970,4971,4972,4973,5188,5189,5190,5192,5193,5194,5195,5196,5197,5201,5202,5203,5204,5205,5206,5208,5209,5210,5211,5218,5219,5220,5221,5222,5224,5225,5226,5227,5228,5229,5444,5445,5446,5448,5449,5450,5451,5452,5453,5457,5458,5459,5460,5461,5462,5464,5465,5466,5467,5474,5475,5476,5477,5478,5480,5481,5482,5483,5484,5485,5700,5701,5702,5704,5705,5706,5707,5708,5709,5713,5714,5715,5716,5717,5718,5720,5721,5722,5723,5730,5731,5732,5733,5734,5736,5737,5738,5739,5740,5741,6468,6469,6470,6472,6473,6474,6475,6476,6477,6481,6482,6483,6484,6485,6486,6488,6489,6490,6491,6498,6499,6500,6501,6502,6504,6505,6506,6507,6508,6509,6724,6725,6726,6728,6729,6730,6731,6732,6733,6737,6738,6739,6740,6741,6742,6744,6745,6746,6747,6754,6755,6756,6757,6758,6760,6761,6762,6763,6764,6765,6980,6981,6982,6984,6985,6986,6987,6988,6989,6993,6994,6995,6996,6997,6998,7000,7001,7002,7003,7010,7011,7012,7013,7014,7016,7017,7018,7019,7020,7021,8772,8773,8774,8776,8777,8778,8779,8780,8781,8785,8786,8787,8788,8789,8790,8792,8793,8794,8795,8802,8803,8804,8805,8806,8808,8809,8810,8811,8812,8813,9028,9029,9030,9032,9033,9034,9035,9036,9037,9041,9042,9043,9044,9045,9046,9048,9049,9050,9051,9058,9059,9060,9061,9062,9064,9065,9066,9067,9068,9069,9284,9285,9286,9288,9289,9290,9291,9292,9293,9297,9298,9299,9300,9301,9302,9304,9305,9306,9307,9314,9315,9316,9317,9318,9320,9321,9322,9323,9324,9325,9540,9541,9542,9544,9545,9546,9547,9548,9549,9553,9554,9555,9556,9557,9558,9560,9561,9562,9563,9570,9571,9572,9573,9574,9576,9577,9578,9579,9580,9581,9796,9797,9798,9800,9801,9802,9803,9804,9805,9809,9810,9811,9812,9813,9814,9816,9817,9818,9819,9826,9827,9828,9829,9830,9832,9833,9834,9835,9836,9837,10564,10565,10566,10568,10569,10570,10571,10572,10573,10577,10578,10579,10580,10581,10582,10584,10585,10586,10587,10594,10595,10596,10597,10598,10600,10601,10602,10603,10604,10605,10820,10821,10822,10824,10825,10826,10827,10828,10829,10833,10834,10835,10836,10837,10838,10840,10841,10842,10843,10850,10851,10852,10853,10854,10856,10857,10858,10859,10860,10861,11076,11077,11078,11080,11081,11082,11083,11084,11085,11089,11090,11091,11092,11093,11094,11096,11097,11098,11099,11106,11107,11108,11109,11110,11112,11113,11114,11115,11116,11117,11332,11333,11334,11336,11337,11338,11339,11340,11341,11345,11346,11347,11348,11349,11350,11352,11353,11354,11355,11362,11363,11364,11365,11366,11368,11369,11370,11371,11372,11373,11588,11589,11590,11592,11593,11594,11595,11596,11597,11601,11602,11603,11604,11605,11606,11608,11609,11610,11611,11618,11619,11620,11621,11622,11624,11625,11626,11627,11628,11629,12612,12613,12614,12616,12617,12618,12619,12620,12621,12625,12626,12627,12628,12629,12630,12632,12633,12634,12635,12642,12643,12644,12645,12646,12648,12649,12650,12651,12652,12653,12868,12869,12870,12872,12873,12874,12875,12876,12877,12881,12882,12883,12884,12885,12886,12888,12889,12890,12891,12898,12899,12900,12901,12902,12904,12905,12906,12907,12908,12909,13124,13125,13126,13128,13129,13130,13131,13132,13133,13137,13138,13139,13140,13141,13142,13144,13145,13146,13147,13154,13155,13156,13157,13158,13160,13161,13162,13163,13164,13165,13380,13381,13382,13384,13385,13386,13387,13388,13389,13393,13394,13395,13396,13397,13398,13400,13401,13402,13403,13410,13411,13412,13413,13414,13416,13417,13418,13419,13420,13421,13636,13637,13638,13640,13641,13642,13643,13644,13645,13649,13650,13651,13652,13653,13654,13656,13657,13658,13659,13666,13667,13668,13669,13670,13672,13673,13674,13675,13676,13677,13892,13893,13894,13896,13897,13898,13899,13900,13901,13905,13906,13907,13908,13909,13910,13912,13913,13914,13915,13922,13923,13924,13925,13926,13928,13929,13930,13931,13932,13933]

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

private theorem table_units (h : Table) (L : RowLaws h) :
    Valid (valuation h) (caseDB base (unitsOf (fromTable h))) := by
  apply valid_more base (valid_of_rows h L)
  intro p hp
  simp only [declared, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lookup_value h (x := .orient 0 1 2) (by decide)
  · exact lookup_value h (x := .orient 1 2 3) (by decide)
  · exact lookup_value h (x := .orient 2 3 4) (by decide)
  · exact lookup_value h (x := .orient 3 4 5) (by decide)
  · exact lookup_value h (x := .orient 4 5 6) (by decide)
  · exact lookup_value h (x := .orient 5 6 7) (by decide)
  · exact lookup_value h (x := .orient 6 7 8) (by decide)
  · exact lookup_value h (x := .orient 7 8 9) (by decide)
  · exact lookup_value h (x := .orient 8 9 10) (by decide)
  · exact lookup_value h (x := .orient 9 10 11) (by decide)
  · exact lookup_value h (x := .orient 10 11 12) (by decide)
  · exact lookup_value h (x := .orient 11 12 13) (by decide)
  · exact lookup_value h (x := .orient 12 13 14) (by decide)
  · exact lookup_value h (x := .orient 13 14 15) (by decide)

private def selectedMask : Nat := 0x1e3fe3ffffff83403cd3c1000000fdfbf7efdfbf7efdfbf3efdf807cfcfcfcfcfcfcfcfcfcfcbc9c8cf88000000000007eff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfcfe7f3f9fc80000000000000007effbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfcffbfeffbfee00000fbbeefbbeffa7effbfeffbfeff0000007effdffbff7feffdffbff7feffdffbff7feffdffbff7fcffdff3ff7fef000fbdf7bef7defbff5feffdffbff7feffdff80087ef7dffbff7feffdffac087e0000000fdf000fdffdf000fdffdffdf000fdffdffdffdf000fdffdffdffdffdf0000007df7df7df7dffd7000fdffdffdffdffdffd70200007dffdffdffdffdffd7020fcf000800fdffdffdffdffd71f0feffc800000020000008007efc001000fdffefc001000fdffefff7e0008007efff7ffbffdf8000000fbf7dfbefdf7ffaf0004003f7ffbffdffefff5e0400004003f7ffbffdffefff5e040fcf8002001fbffdffefff7ffaf1f07f7ff2e0008006003f7ffbffdffebc7c1fdffcc7f6000000020000002000c0000008003000fdfc0008003000fdfff7f0002000c003f7ffdfff7f00000004001f7f7dfdf7ffd7c0008003000fdfff7ffdfff5f02000008003000fdfff7ffdfff5f0203f3f0002000c003f7ffdfff7ffd7c7c0fefff2f0002000c003f7ffdfff7ffd7c7c0fefff37fefc0008003000fdfff7ffdfff5f0f03fbffceffbffee0301cfbf0f0fcfffcfbfc3cff3fc77fdff7f7fdfffe14d4d5155cbfffefffbaebffd2aaaaa8aa828a8aa2aa0aa02ffffffffffffffcfffffffffeffffffffffffc011515455455500002efffffffffffffefffffffffcfffffffffffff219fdfb7ff7feaaa80d1f3fcffefff955501550263f8fffebfffffebffffffffcbffffffffffff219ffff7ff7fffffe831ffffffffffdfffd1ff8002777cdfcdff33ff05ffb2aa86223b8fffe3fffffe3ffffffffe3ffffffffffff059ddff7ff7ffffffa2fffffffffffffffd1ffb40e7f7fdffdfff3ffb7ffbaaa86809b3fcdfceff3fff35ffceffec6ffeec00741c7f061fdfb061fdff7ff069fdff7ff7ffc10777ddffdfff7ffe021fdff7ff7ffdfffc7fed021fdff7ff7ffcfffd7fef2aa1a020edfb7ff3ffdfffd7ffb3ffbf3ffbb000232ecfccffb7ffb1ffccbfec4bfee02ffff40000002000081ff001c1ff7ff001e1ff7fb7fec00505cd7ed7ff7ffa00081ff7ff7ffdfffc7fef001c1f37fb7ffc7ffd7fef2aa1a000c1f97fb3ffdfffd7fff3ffbf1ffbbc00202ccfccffb7ffb1ffecbfefcbfeef2ffffc00080a12f33fccbfcc5ff32ffb32ffb8cbffff0bffffc0000002000080a000080a02aa001c1f07fa7fec00505417c15f357f200080aa7fb7fedfffc7fe100081f07f37fcc7fcd5fe52aa1a00081f07f13fedffed7ff73ffbb3ffbbc0020280fc4ffb7ffb17fdcbfefcbfeef2fffff00080a02f13fecbfcc5ff72ffbf0ffbbcbffffcbffffe00080a12b12fccbfcc1ff32ffb32ffb8caffeecaffefd2bffffc26e93d0433f03c0e0311f0333ccf61c8f33f0300c0311f0311c03c0ccf33f0311c0361c0713d8723c0fc0f0300c0300c0300c0340c0300f0300c0301c4740f0311d03c0f01204034048311f0120c4761d8521c47334cfc0c0300c03c0c0300f0300c87c0c0b00e0300c8bc0c0b23f03c08020088a22882c088a229868288a229862388c00802008020088a0080280a02008022188e2380280a0280a0280c0300c0300c0300e0300c03c0c0300c0300c03c0c0300f03c0c0300c0300c0380c0300f03c0c4700f03c0f02008030080300d8600c0361f0200c0332ccf3380200a0280a0280c0300e0b00e0bc148b22ccf3348b32ccf33f0100501405014050000401004010040000c0300c0380c0300c0300c03c0c0300e0300c03c0c0300f03c0c0300e0300c03c0c0300f03c0c0302f03c0f00000030080300f0200c03c0f0200c0340d8761c4700d0741f03c0c0300e0302c03c088b02f03c088b22d8761f0322c8b23d8761f000080360d87c08cc20c0300c0300c03c0c0300d83c080300c8733ccc00c0310e4b61cce00c0320ccf33cce22c8922ccf33f136544501c02000038080000c0000c03c080000e0000c03c080300f03c080000c0000c03c080300f03c080300f03c0f00000030000300f0000c0340f0000c0340f03c004700f03c0f03c080200e0200c038080302e03c080322f03c0e0222c8321f03c0f000080300c83c0f002000000c0000c03c000300d036080300c87c0ccc00c0310e4b92e4a00c0312d8361f022208b22ccb32d87c04450100200e0200c0b2080300c872380300c8b21ccc00c0320ccf31cce0080300cc733f039608922ccf33ccf61f033300a02c0b33ccf33ccfc0d840080000e02000030000300f00000030000300f0000c03c0f02000030000300f0000c0380f0000c03c0f03c000000c0000c034000300d03c000100f0340f000040340f03c0f00008030080300e0200c0382f0200c0320c87c080300c83c0f03c000000c0380e0b82082000030000300c0000c0300e0000c0300d079200200c03c0e4b9200300d03c0f03c08882288320d8761d8511406000030000300c8200c0320e0a00c0360e0b9380200c8390d873300300c0332ccfc0f0200c0322cc333d8761ccc08c0300ccf31ccf33f032300000c0000c032200300e032100200c8b22cc400c0320c8332cc40000300c0331ccf9080300c8322dcf33e4b3300200c0322c8733ccf33c8c00c0322ccf33ccf33ccf33f000000000c00000020000000e00000020000000e000000380e00000020000000e000000380e000000300c038000000000004030000100c030000100c0300d000040300c43c0f00000020000200e000000380e000000380e038000200e0380f03c000000c0300c0340080000010000000c000040300e000040300c036100000c0320d873300100c4310f03c09800080320c83c0f0111404000020000200e000080380e000000380e03c000200c0360f03c000000c0330ccbc0ccc0080320c8330f0392ccc0000300c8330ccf33f038200000c00008038000200c8bc000200c8322f000080320e0330f000000300c8330e433300200cc330ccb33e4b6100000c0330cc733cc761e080080322ccf31ccf33ccf33e48000020000300e000084320c880080382e032000210c8b80c873300000c0310c4330d840080330cc392f03c0c4c0080320c8331cc332d87c000000c8331ccf33ccf33e4b3300000c8b33ccf33ccf33ccf33d8c00000000000000000000008000000000000008000000200c0000000000000080000002008000000300c038000000000000000000000000000000040300c000000100c0300c000000000000008000000200e0000002008038000000a0380e03800000000200c030008000000000000080000002008000000300c03000000000200c03000000040100c03408000000200e0380e01114040000000000008000000200c000000200e03800000080380e03800000040300c0380e000000200e0380f03c0d000000100c0380f03c0d038000000000000020000000802800000080300c000000200c0380f000000100c0300d03000000088380e03c0f03c00000000300c03c0f0340f000000300c0380f03c0f03c0f000000000000008800000200e000000200e03800000080300e03800000000200c03c0e000000200e0380f03c0c400000200c0380f03c0d038000000c0380e03c0f0390f03c00000080320c8b40f0390f03c0f000000000000008800000200e400000230cc3300000088330cc3900000000310e4390e000000220e4330ccb32d000000320cc330cc330cc7820000088330cc332cc331ccf610000088332cc332ccb31ccf33f000000220ccb32ccb22ccf33ccf61d8400000000000000000000008000000000000008000000200800000000000000800000020080000002008828000000000000000000000000000000000000000000010040300c0000000000000080000002008000000200802800000080200a03800000000000802000800000000000008000000200800000020080200000000000000000000004010040300800000020080380e01004040000000000008000000200800000020080200000008020080200000004010040300c00000020080380e0380c400000000c0300c0300d038000000000000020000000802000000080200800000020088200c80000000040100c03000000080280a0380f03100000000300c0300c0340e000000200c0300e0320d03c0f000000000000008000000200800000020080200000008020080320000000000040300c00000020088380e0380c40000000040300c0300d03800000080320c0380e0340f03c00000080200c8300c0340f03c0f000000000000008000000200800000020080220000008020088300000000000040100c00000020088280e0380c00000020080300c0300d03800000080200c8320e0340f03c00000080220c8380e0300f03c0f00000020088300c8320d0360d8360f000000000000008000000200880000020088280000008022088320000000000000100c00000020088220c8b82c00000020080200c8300c4380000008022088320c8310e0361000008022088322c8300e0361d84000020088320c8322c4333cc360d840000200c0320c8b22c4333ccb92e4bc0
private def selectedBase := E107VerifiedSelection.select selectedMask base
private def packedClause (i : Nat) : Clause :=
  let c := E107PackedRawB95b.rawRow i
  c.foldl (fun acc l =>
    let b := (1 : Nat) <<< (l / 2)
    if l % 2 = 0 then ⟨acc.pos ||| b, acc.neg⟩ else ⟨acc.pos, acc.neg ||| b⟩) ⟨0,0⟩

private def Q (a : Point) : List Row :=
  (afterP a).flatMap fun b => (afterP b).flatMap fun c =>
    (afterP c).flatMap fun d =>
      ((List.finRange 4).flatMap fun i => [Row.packet a b c d i false, .packet a b c d i true]) ++
        [.start a b c d true, .start a b c d false]
private def C (a : Point) : List Row :=
  (gap a 2).flatMap fun c => (afterP c).flatMap fun d =>
    [Row.flag a c d true, .flag a c d false, .turn a c d true, .turn a c d false] ++
      ((afterP d).flatMap fun e => [.extend a c d e true, .extend a c d e false])
private def F (a : Point) : List Row :=
  (gap a 3).flatMap fun d => (afterP d).flatMap fun e =>
    ((points.filter (fun b => decide (a < b ∧ b < e))).map fun b => Row.avoid a d e b) ++
      ((afterP e).map fun f => Row.stop a d e f)
private def Z := (List.finRange 4).map Row.central
private theorem qFactor : quadRows = points.flatMap Q := rfl
private theorem cFactor : chainRows = points.flatMap C := rfl
private theorem fFactor : fiveRows = points.flatMap F := rfl
private theorem pointsEq : points = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := by decide +kernel
private theorem rowsSplit : rows =
    (Q 0) ++ (Q 1) ++ (Q 2) ++ (Q 3) ++ (Q 4) ++ (Q 5) ++ (Q 6) ++ (Q 7) ++ (Q 8) ++ (Q 9) ++ (Q 10) ++ (Q 11) ++ (Q 12) ++ (Q 13) ++ (Q 14) ++ (Q 15) ++ (C 0) ++ (C 1) ++ (C 2) ++ (C 3) ++ (C 4) ++ (C 5) ++ (C 6) ++ (C 7) ++ (C 8) ++ (C 9) ++ (C 10) ++ (C 11) ++ (C 12) ++ (C 13) ++ (C 14) ++ (C 15) ++ (F 0) ++ (F 1) ++ (F 2) ++ (F 3) ++ (F 4) ++ (F 5) ++ (F 6) ++ (F 7) ++ (F 8) ++ (F 9) ++ (F 10) ++ (F 11) ++ (F 12) ++ (F 13) ++ (F 14) ++ (F 15) ++ Z := by
  unfold rows
  rw [qFactor, cFactor, fFactor]
  simp only [pointsEq, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc, Z]
section
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def P (p n : Nat) := (List.range' p n).map packedClause
private def S (o : Nat) (rs : List Row) :=
  (E107VerifiedSelection.chooseFrom selectedMask.testBit o rs).map (fun r => encode r.lits)
private def K (o p n m : Nat) (rs : List Row) : Prop :=
  rs.length = n ∧ P p m = S o rs
private def T (o p n m : Nat) (rs : List Row) : Bool :=
  (rs.length == n) && E107Optimized.clauseListEq (P p m) (S o rs)
private theorem certify {o p n m : Nat} {rs : List Row}
    (h : T o p n m rs = true) : K o p n m rs := by
  simp only [T, Bool.and_eq_true] at h
  exact ⟨by simpa using h.1, E107Optimized.clauseListEq_sound h.2⟩
private theorem pAdd (p m n : Nat) : P p (m+n) = P p m ++ P (p+m) n := by
  simpa only [P, List.map_append] using
    congrArg (List.map packedClause) (List.range'_append_1 (s:=p) (m:=m) (n:=n)).symm
private theorem sAdd (o : Nat) (xs ys : List Row) :
    S o (xs ++ ys) = S o xs ++ S (o + xs.length) ys := by
  simp only [S, E107VerifiedSelection.chooseFrom_append, List.map_append]
private theorem join {o p n m n' m' : Nat} {xs ys : List Row}
    (hx : K o p n m xs) (hy : K (o+n) (p+m) n' m' ys) :
    K o p (n+n') (m+m') (xs ++ ys) := by
  refine ⟨by simp only [List.length_append, hx.1, hy.1], ?_⟩
  rw [pAdd, sAdd, hx.1, ← hx.2, ← hy.2]
private theorem b0 : K 0 0 4550 562 (Q 0) := certify (by decide +kernel)
private theorem b1 : K 4550 562 3640 608 (Q 1) := certify (by decide +kernel)
private theorem b2 : K 8190 1170 2860 675 (Q 2) := certify (by decide +kernel)
private theorem b3 : K 11050 1845 2200 594 (Q 3) := certify (by decide +kernel)
private theorem b4 : K 13250 2439 1650 467 (Q 4) := certify (by decide +kernel)
private theorem b5 : K 14900 2906 1200 378 (Q 5) := certify (by decide +kernel)
private theorem b6 : K 16100 3284 840 224 (Q 6) := certify (by decide +kernel)
private theorem b7 : K 16940 3508 560 143 (Q 7) := certify (by decide +kernel)
private theorem b8 : K 17500 3651 350 110 (Q 8) := certify (by decide +kernel)
private theorem b9 : K 17850 3761 200 79 (Q 9) := certify (by decide +kernel)
private theorem b10 : K 18050 3840 100 47 (Q 10) := certify (by decide +kernel)
private theorem b11 : K 18150 3887 40 17 (Q 11) := certify (by decide +kernel)
private theorem b12 : K 18190 3904 10 5 (Q 12) := certify (by decide +kernel)
private theorem b13 : K 18200 3909 0 0 (Q 13) := certify (by decide +kernel)
private theorem b14 : K 18200 3909 0 0 (Q 14) := certify (by decide +kernel)
private theorem b15 : K 18200 3909 0 0 (Q 15) := certify (by decide +kernel)
private theorem b16 : K 18200 3909 1092 619 (C 0) := certify (by decide +kernel)
private theorem b17 : K 19292 4528 884 557 (C 1) := certify (by decide +kernel)
private theorem b18 : K 20176 5085 704 502 (C 2) := certify (by decide +kernel)
private theorem b19 : K 20880 5587 550 445 (C 3) := certify (by decide +kernel)
private theorem b20 : K 21430 6032 420 333 (C 4) := certify (by decide +kernel)
private theorem b21 : K 21850 6365 312 247 (C 5) := certify (by decide +kernel)
private theorem b22 : K 22162 6612 224 167 (C 6) := certify (by decide +kernel)
private theorem b23 : K 22386 6779 154 87 (C 7) := certify (by decide +kernel)
private theorem b24 : K 22540 6866 100 71 (C 8) := certify (by decide +kernel)
private theorem b25 : K 22640 6937 60 47 (C 9) := certify (by decide +kernel)
private theorem b26 : K 22700 6984 32 21 (C 10) := certify (by decide +kernel)
private theorem b27 : K 22732 7005 14 5 (C 11) := certify (by decide +kernel)
private theorem b28 : K 22746 7010 4 0 (C 12) := certify (by decide +kernel)
private theorem b29 : K 22750 7010 0 0 (C 13) := certify (by decide +kernel)
private theorem b30 : K 22750 7010 0 0 (C 14) := certify (by decide +kernel)
private theorem b31 : K 22750 7010 0 0 (C 15) := certify (by decide +kernel)
private theorem b32 : K 22750 7010 1092 546 (F 0) := certify (by decide +kernel)
private theorem b33 : K 23842 7556 858 484 (F 1) := certify (by decide +kernel)
private theorem b34 : K 24700 8040 660 434 (F 2) := certify (by decide +kernel)
private theorem b35 : K 25360 8474 495 404 (F 3) := certify (by decide +kernel)
private theorem b36 : K 25855 8878 360 277 (F 4) := certify (by decide +kernel)
private theorem b37 : K 26215 9155 252 162 (F 5) := certify (by decide +kernel)
private theorem b38 : K 26467 9317 168 83 (F 6) := certify (by decide +kernel)
private theorem b39 : K 26635 9400 105 83 (F 7) := certify (by decide +kernel)
private theorem b40 : K 26740 9483 60 15 (F 8) := certify (by decide +kernel)
private theorem b41 : K 26800 9498 30 27 (F 9) := certify (by decide +kernel)
private theorem b42 : K 26830 9525 12 9 (F 10) := certify (by decide +kernel)
private theorem b43 : K 26842 9534 3 0 (F 11) := certify (by decide +kernel)
private theorem b44 : K 26845 9534 0 0 (F 12) := certify (by decide +kernel)
private theorem b45 : K 26845 9534 0 0 (F 13) := certify (by decide +kernel)
private theorem b46 : K 26845 9534 0 0 (F 14) := certify (by decide +kernel)
private theorem b47 : K 26845 9534 0 0 (F 15) := certify (by decide +kernel)
private theorem b48 : K 26845 9534 4 4 Z := certify (by decide +kernel)
private theorem allBlocks : K 0 0 26849 9538 rows := by
  rw [rowsSplit]
  exact join b0 (join b1 (join b2 (join b3 (join b4 (join b5 (join b6 (join b7 (join b8 (join b9 (join b10 (join b11 (join b12 (join b13 (join b14 (join b15 (join b16 (join b17 (join b18 (join b19 (join b20 (join b21 (join b22 (join b23 (join b24 (join b25 (join b26 (join b27 (join b28 (join b29 (join b30 (join b31 (join b32 (join b33 (join b34 (join b35 (join b36 (join b37 (join b38 (join b39 (join b40 (join b41 (join b42 (join b43 (join b44 (join b45 (join b46 (join b47 (b48))))))))))))))))))))))))))))))))))))))))))))))))
private theorem packedRows_eq :
    (List.range 9538).map packedClause = selectedBase.toList := by
  rw [List.range_eq_range']
  change P 0 9538 = selectedBase.toList
  calc
    P 0 9538 = S 0 rows := allBlocks.2
    _ = selectedBase.toList := by
      simp only [S, selectedBase, E107VerifiedSelection.select, base,
        List.toList_toArray, E107VerifiedSelection.chooseFrom_map]
end

private def selectedTree := E107Optimized.LazyResolution.ofReader 9538 packedClause
private def selectedRaw := E107PackedRawB95b.raw

private def compactChainData : Array Nat := #[
  0x9502545951a547952a54b1ce0d2357559ea846e4650c,
  0x2540950a5439512546951e54a952c003348cf4867a9b6785da2e191956365e69c851fbc98f429d44306204ca3d29b6f1b,
  0x25409506542950e544951a547952a54b953654e953c236262098b348cdb5391979067a9ad37d9e07b878e2998b8636f8ec246591a653a28e0b694f7153b5b5177f5e4d79a5f457fa5ff18ca63d58f66489b5570f9d9c78d62bb92ea5071244696227097d263c9b32d38be23700f233fd91b74a3944368a9a7b6b29dd188a22ae8b0634a38f11c15af17925e5089133b0d1247697f0697024113dc9bc68280b934a554002c852d247d70a5c3a2183f5969e706a3a48efc7942078ac13f8d89a63640b61328b563b35b386d147e53bfd5915de99671c04c4a59e464b1be480c3dd556d003029118a94c953b86211ffcdb35979a793655a6a8d,
  0x253f9502542950e546951e54a952e54d953a54f000898b348cf493d3d9e867aa07b8c2e3b0919553b5e4d7a66329fbb8aee50714b89952d394426b2a2c1132c7f838f16535e51a0b3380d123809731697092934a5a0a31,
  0x9502541950a5439512545951a547952a54b953654e953c0031258988262cd2336d4e464f8979067a9ad381ee2998b8630b8dbe3b0919646994e8a382da553b5dfd7935e697d15fe97fc606d8ca63d59226d55c858aee4ba941c69625f498f26cc9d9292cb4e2f88dc03c8d0564a3d3f050c598368a9a7b6b2a171861849c12e87671e5cc7c38f152a58d56376e301301a38cec3448f4e3e0da5c004812b0ad503d6828d293dc137600342900b90612191865e31294a855b5967805ceff3d5950e6d15bba8a3051a24057516ce0ecd76,
  0x253f95025429512545951a547952a54b953654e953c496262cd234f753e25e419e867aa1e38a6630b9194f5e593977f5e4d81b78d62bb941c00725f49d9292d2384fc1aca861826c12707671dcce3c58dc5a134494c5682da5c3380e02659da0a3128d2939,
  0x9502545951a54a952c737575a3c42dfd9110a,
  0x94fa53f9502542950e5449516546951e54a953654e953c002125c7382d6cb5e3d3d3df575181a637d8e47d9df6a7db9fc0846645d92ae4fe1cd93dc57299cd6985ab9124449d1cc4ccd3680dd437e8e2a43d53f15c9d84263ddea37b75fa6295cb682f092fc4fad99a7eec1984fbd95a06210a43e040110ae06807de93e32760c47249852e54dd4ff1a102b34bb92ef7a6a50728f18076b28e3c58,
  0x2540950e5449516546951e54a953254d953a54f08d47382620d2346e15d5687a119846a11b847e29991da4b293f873e33995ca5dfd9f269cdab985c65301cc497d36b4e2a4c9d5e96cfe0be8510d003bdd5de61c1a401009a000fccd274ba8aeb479c2461ea96d4878451b544d51582da53a30419836d54f2345,
  0x94fe5409506542950e545951a54a952e54c953654e953c0021cdcf4b3d3d5d67d9e04791524fe2dfd3dc52c191166edab98f2253012444f91858cc03dc9b3f7cc23d30030ef75c9d913680c9263378db83750e695bec52e229cb9154ed92e666a0770a94ca44b412d27c9e53a3b01b2b6d15b553bfcf2332c0e7466d9b0f5c0d93622a8b944c,
  0x94fe5409506542950e546951e54a952e54d953c002262cd233d24f4f67a19ea81ee30b919553b5e4d7a67eee2b88aee50714b899538a54426ad1aca132c7f8594da0b6a1cce036ece025cc49292c,
  0x94fe5409506542950e5449516546951e54a952e54c953654f000c496262cd2336d4f024f8976567a9aa16d222e18c2e4652da4cdb3490e075d317935e6981b63d9a2a8aba2b88aee4ba941c90a263c9d92d9cb8738a528f5e49a7b6ad1aca6e31c462538cec3d39a8736ed5401928c4a3dd996700342901848e023bfd4a85425b45805c51623a49013d59b386eea28c3b3575154,
  0x253f9502541950a5449516546951e54a952e54d953c496262cd234f753e25e419e867aa1e38c2e4653d7964e5e4d81b78d62b88aee507001c9d9292ce2948e13f06ad1aca09b049c1dcda871684dbb5315a0b3128ce0380996733,
  0x94fa54095065439512545951e54a952e54d08d8d2346cd63467a9d887625ef28cf23699195371615c4462b9043776851b91ea56d936eda876ad0e295ff1e9728e12ee0fcc76646d5d8d2a,
  0x94fa53f9502541950a5439512545951a547952a54b953254d953a54f00084971ce0b5d2df8d2336d4f514f7d5d466799ea760df6a7dadf6e81ee3ed911646592ac7362d68bc242e11af54ed9446985fdd127469630fcf844fda33d0044680615df7a2b910764f8c9d8608182236ecdbd6a1da8a6ad1ac538a5e9733fcd134bba4c10acc6811a114f253fda7c7dc93e150294175c444a912bc7bd2c5988604d97f704b09c1308503e4a9599d668cf0d3dbdb506d6800c0a5cf2e5d580ed2548e20150156d55c60ae03e90ef5439d7508386392f38c1666299b67c,
  0x94fa5409506542950e544952a54b9534003348cf48529963467a9b636d9db6874c6218892a4651d9916b5c38203247c1f86e44f5014b554036eda876ad0e295ac5ce422350ff06744f33d31b7b2c,
  0x94fe547952e54c9534b5e638a4d23771a8e0a,
  0x2540950a5439512545951a54a953654e000c7373d215d66c05b2f6d99b6973fa1de89c8b7f3a70edc44156d464463c58f301d02270ec55d359126df1d6a3d3137254f04f852b94b313dc52d247cb8b5c29927906086543a160f1d3c1956dbc1873d290a31384f8251fd56d00482b50b906f941,
  0x253f950a5439512545951a547952a54b953254d9538002125c7383d3d3df575170d7d91f6d840a44d93ac73624793d756e19bb6a8848e127452e1c9ccc038210ee54dd8ea7a59f9a2d8d3e953fdfba06586844fbc1884290f8100442b34bb52ee7a364fa28dd7fb6ae4e2a3d,
  0x94fe5409506542950e546951e54a952e54c953654f000898b348cdb53c08f493d2cf4f3d4579067a19ea6a85b116d21b54811e07b8c2e465919ce073c494b054ed74c5e4d7a6606da2a75f5e357eee2ae8ae22ba8aee4ba941c4f914b86962654a4b38a505748e128e510979269edab46ad84cb15b07f01fe094e33b0f5e594da0b6a1c00709b0540166cce036ece7455b55715b660ad034c0e320cc9292764d7e380909d532573369bdac68b285733600e033dd57956991a7569e1abc6b31acf0030291188499b343ce2d38dd4e575edd7f18a09a7426d09f8d2a39b5ed17c8364cdb03871ac084,
  0x253f9502541950a5439512545951a547952a54b953254d953c0031258988262cd2336d4f023d193dd4f897655e419cc67a9aa16d221e38b8630b91940011254b69336cd24381d6d45e4d79a5f4581b63d998368a9c858aba2b892e889c242898f26cc9d9292cb672e1ce29429d28f4fc14545e49a7b6ad1ab66e31c4612704cf1d9c7ec31f0cec3d38ff554a9a8700d8350148cdbb4bf55401928c4a3dd996500342901848c4931d0d5543754a869be01703a80f31978f5655b5a646eddbb96eea1868a0a2aa54396371468901345974f245ceca5e1db367b,
  0x94fe54095065429512545951a547952a54b953254d953c496262cd2336d4f023f253dd4f8979067a19ea6a85b116d21ef281ee1e38c2e465381cf5e4dc553b5939793606d98368a9c8578d62ae8ae22ba8aee4ba941c00711186962764a4b38a50a748e13f05e49a7b6ad1ab609b049c1d9c77331f0cec6a1c3181684dbb39d137653154c75501a0b684c02d106064a3128ce03388d7e3800e02659596969bdac686483f4184cd80380d0dd58e1a6469d5a786af1acc6b3c0ea03cc3f31978d0f38b4e374bb94e555b5d7b75fde9001245b01e0503640e54c988a2282169c7795979676364cdb03871ac086,
  0x2540950a5439512545951a54a953254d953a54f000c7373d215d66c45b3e6d99b6a73fa1de8a4236f2dfcea93bd91055b5188a64463c68f501d02270ed25d5d9136df1d6d3d3153e13e14ae52d44f714b491f2e4570a64c643821a50ea583c74f282148306544e13d29b6f3d,
  0x253f9502541950a543951a547952a54b953a54f000898b348cf493d2cf4f3d5d78c5e419e867a9b3e811e07b8c2e4652610ef652c153b5e4d7a6606de357eee2b98aea4e913e452e15906962654f8448e128e51095c66a100110e544cb15b07f01fe0db93d794ea54bd6515b5da01001c26c166c83324989d933790455cac05015ccd7c37fcf7569ada786b09acf003029118a89aa36c8e3739057ce75fe2cc8eb509f5e540641a45e910acd2ee63,
  0x253f9502541950a5439512545951a547952a54b953a54f000c496262098b348cdb53918f464f753e25e419ea6b4db116cfa07b878e2e18c2e465000449528d4a382da4cdb3490ea93bd953b5b517935e697d15fe981b63d58f66489c858ae64c093a4696227098f26cc9d9292cb672e1cbe2370128f4a7d3f05151a7c6a11c4685c449c133c7671dec7971fb0db93b48ff54dd153e58d5b8c00d83501928f4e3dd92fb00342900a5860f1848d503e0d4a8697601700482b50b906f93d5956d68c1bb98a58cf25439757146890475,
  0x253f9502541950a5449516546951e54a952e54e953c496262cd233f253dd4f8979067319e867a9b3e7bca07b878e30b9194ccc3bd8f5e4dc553b5939793606de358ae62ba93a400711186962764a4b48e128e4fc1a8409b049c1dccdb94dd153e0c60418168464a31194c36585a0100b43f4184ccde35f0dff69ada786b09acf0a443f336c8e374bb9d7f7a4000c0124f7d40e629619f55c659f478353a85b25b,
  0x253e9502541950e5449516547952a54b953a54f08d8d2346cd9ea6cf9b547621ef28cf2465919cb693bd8f124dc5857908c4462b918fa93a44376a11da136e51b95b5c7a927,
  0x253e94fe5409506542950e5449516547952a54b953a54f0008494125cd2336d4e463d14f4b3d3cf575e319ea6b4db116cf9b54811e07b8f12465919c0002610b69336cd243aa4ef63c494b054ed8f664459da78d5f757eee42313e452e15906962dfccd53700f844a393e151095c663e9e8a93024e900444cb1fc07f254bd64369f1a843540db93b496d76974833249972b68c064b3dd400c0a4461552b140a12a47a92b90fcf614d8578cf002d0c5122e5fa9e1491449bb6638c1633c92ed0acc6841a44b75541d90a37fce416b09acf77,
  0x253e94fe5409506542950e546951e54a952e54e953c003348cdb539199ea6b4db116cf9b5474c61e38c2e3c491964672da4cdb3490ea93bd8f1245ad6d4606d9116769c85908c203292cb7f3354dc0429d44363ea17193024e907e098c263979f69f1a846e44d5036e4ed23d4137454f981e697452d247c9d85c39a30886621b20d1b746e30f4a3d384ca1fbd635051014a33c90c53e7c01b0b906f955b557182b0f565439bb98a5851a241175763,
  0x253e94fe54095065449516546952a54b953a54f125cd2336d53df67a9b3e6d51f6a7db607b8fb644d91964673bd8f123c8953b65119a983b24bb1a58c3f69ec6805c3df7a4f8c9d86078db96a124e930955221a31f721a113e153fc9c1505d7f762184af1ef4b163b,
  0x253e9502541950a543951254a952e54e953c003348cf4858d19ea6cf9b546d8db6774c621891964671d98a383bd8f1245ad70e8de4203247d7fe93a41f86a11b9136e4f5054f852d29,
  0x9502542950e5449516546952a54c953a54f000c2331cdcf4857597406c45b3e6d99b6a73fa1de8a400081f3cb7f3aa4ef644156d46445c098f1a3d4074089c3b48f685d5d9136df1d6d81d8f4c4dd153b54f84f81a594b513dc52d247cb915c2993190e086943a960f1d3c1956dbc1873d290a31384f8251fd56d00482b50b906f94a]

private def compactCaseTable : Nat := 0x79ffe73dcc7797ef2c6e54dca1b933721ce3f7c6eb8ccf178e2afc38786070a0e101abdb47868d0d161a2434386850d061a0433f867d0cf61833f0035fe6bf8d7e9af76ded5bd697a4ef10de00bbc177024c34966928d249a3d0c7808ec11d023093a31570cad995a32b265342a6014b02940436086410b821504260844107820d041608241038198f321c6318c53188630cc5eb4bc6176b2e945b84b6016a02d0027243e40647048c089810301e6020a0390061808200c201000100000
private def compactCaseMask : Nat := 0x80000000000011f9bcf000000000008000ffe000000000000041e0f3c0000000000000000000000000000000000000001e003c0100000000000000000000000200000000000000000000000000001e003c000000000000003ff800000000000011783cf0000000000000000000000000400040040000000781df

private def compactUnpack : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => (w % 16384) :: compactUnpack n (w >>> 14)

private def compactFind (i : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n + 1, lo, hi =>
    let mid := (lo + hi) / 2
    let row := (compactCaseTable >>> (15 * mid)) % 32768
    let k := row / 32
    if i = k then
      let w := compactChainData[row % 32]?.getD 0
      compactUnpack (w % 256) (w >>> 8)
    else if i < k then compactFind i n lo mid
    else compactFind i n (mid + 1) hi

private def compactParents (i : Nat) : List Nat :=
  if compactCaseMask.testBit i then compactFind i 7 0 101 else []

private def hybridTrace (i : Fin 990) : List Step :=
  match compactParents i.val with
  | [] => reconstructed selectedRaw (unitsAt i.val) (OMA.E107ReachChoices.branchLiterals i.val)
  | j :: js => [⟨j, js, empty⟩]

private def splitChainUnpack : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => (w % 16384) :: splitChainUnpack n (w >>> 14)

private def splitProof (packed : Nat) : List Step :=
  match splitChainUnpack (packed % 256) (packed >>> 8) with
  | [] => []
  | j :: js => [⟨j, js, empty⟩]

private def traceChecks (db : E107Optimized.LazyResolution.DB) (steps : List Step) : Bool :=
  E107Optimized.LazyResolution.traceChecks db steps

private theorem traceChecks_sound {v : Nat → Bool} (db : E107Optimized.LazyResolution.DB) (steps : List Step)
    (h : traceChecks db steps = true) : ¬ E107Optimized.LazyResolution.Valid v db :=
  E107Optimized.LazyResolution.traceChecks_sound db steps h

private def splitChecks (db : E107Optimized.LazyResolution.DB) (fallback : Unit → List Step)
    (hint : Option (Nat × Nat × Nat)) : Bool :=
  match hint with
  | none => traceChecks db (fallback ())
  | some (pivot, yes, no) =>
    traceChecks (E107Optimized.LazyResolution.caseDB db [code pivot true]) (splitProof yes) &&
    traceChecks (E107Optimized.LazyResolution.caseDB db [code pivot false]) (splitProof no)

private theorem splitChecks_sound {v : Nat → Bool} (db : E107Optimized.LazyResolution.DB)
    (fallback : Unit → List Step) (hint : Option (Nat × Nat × Nat))
    (ok : splitChecks db fallback hint = true) : ¬ E107Optimized.LazyResolution.Valid v db := by
  cases hint with
  | none => exact traceChecks_sound db (fallback ()) ok
  | some s =>
    rcases s with ⟨pivot, yes, no⟩
    change (_ && _) = true at ok
    obtain ⟨ht, hf⟩ := Bool.and_eq_true_iff.mp ok
    intro hd
    have hunit : E107Optimized.LazyResolution.Valid v (E107Optimized.LazyResolution.caseDB db [code pivot (v pivot)]) := by
      apply E107Optimized.LazyResolution.valid_more db hd [(pivot, v pivot)]
      intro pair hp
      simp only [List.mem_singleton] at hp
      subst pair
      rfl
    cases hv : v pivot with
    | false =>
      rw [hv] at hunit
      exact traceChecks_sound _ _ hf hunit
    | true =>
      rw [hv] at hunit
      exact traceChecks_sound _ _ ht hunit

private def splitHints : Nat → Option (Nat × Nat × Nat)
  | 5 => some (538, 0x94fe540950a543951a547952a54b953654e953cd23262098b8b859ea81ee1e38c2dd8384663b067a17905e6a46591a553b5b5181b46bd5ca63299e728e098f2da57937215fbb94e869622702311cc4b4e33697fa4a3d8f68aed4426d551db70920be8b0634a376dbeb70fa50715b0f2309017943769aca68aa2ae38f1792344952a5af0cec697068e22457f06828f8313d0ff526f0d2900494a802e93760ad60180b906f955b550e18e4f7400342909541731659c929312891f20d09d95c28fe4489d65702d4265132c0081ff8f623da8f6c18885c270694d02b063a48efd89a6364d952d59a6a1829a795714db353ad67c18ac80b8c, 0x94fe5409506542950e544951a547952a54b953654e953cd2336d498b67aa07b878e30b92623b067a17909196469530153b5b5181b69158ca679ca3834057937215fbb94e86962270a4b2d38cda5fea4ba8aed3ef6d551db48e62c1376dbeb69ee5071274f2309017943769aca68aa2ae38f1792344952a5af0cec697068e2245a0a3e0c4f434a401252a13760ad60180b906f955b550e9540e023bfcce06d15a0b6ce16533b34772168826b0020f623da85c27068ac18e9189a6a)
  | 9 => some (4, 0x253e95025439512545951e54a952e54d953a54f348c23646cd9ea7bca3c47d9dd88919537164453dc8cf04462dfc491615c43742a1ea32b91da146e47a95b64d296829a5c954006b0fcd2ee4bbde9a344a50738f1aca31, 0x94fa540950e5449516547952a54b953654e953d634348c23646cd9ea7bca4547621d8c919537166ee33c8e11c851118cc0615d0a710dca172b91da162ad1b960107a95b64d296829a5c954006c76351b51d98a3828f5802344a50738f1aca36)
  | 11 => some (491, 0x94fa53f9502541950a5439512545952a54b953654e953cd2336d400239199ea81ee30b92619e83d14f4f6b4e46591a553b606da45679c00014b9ec6340653a1a58a4b336a4ba6d54f8428acddb69ecf2300450673769895660da2a7a28b1950684af3f4402d9540ac03040cec385ca9749352ed6ad125b0c702b36a1c32004cc68436ec12c54249295b657311ea4e022b91aca615e506941e33c3070c294131c6d5c, 0x9502541950a5439512545951e54a952e54d953a54f348cdb50008494125d9ea81ee30b8f10f329261d837d9e45492acf453d3cf51919646954ed81b6445b5e69151af4f719bb693c00014b8b693404d0778d5fbb94e8696292cb7f08c449133018f692ea4c05109b553e1105742a1cf17a8e3f97dd5a7b69f04cb3c8c011050d3e15d318952538b19150141a55b44af5438fd100b655063b4b641a1c2b34bb92ef7a6a5076b28e3c344980769709c728f1a0a430123834a41480c609295b6412f1da97311ea412c3808eff2b90de16d158575a99b388cf081e3b3504c304598871b644982)
  | 14 => some (491, 0x253f9502541950a5439512547952a54b953654e953cd2336d423567aa1e38f124988a659e846e11ba91964695b51911691577f679c7aa340653a2270b7f25f4cda92e9b55476d28f4860ddb69ecf23090025a376989568aa0122c647be5c3a219139255033b0e172d914a76ad04f41849a87220c29036ed6980034aef3df187a71b4e029045aca63ce5064f, 0x253f9502541950a5439512546951e54a952e54d953a54f348cdb508d61ab67aa07b878e3c43cca498846629991524ab67a11b446e11ba58fa46591a54c05b519116d79a45572977f66eda4f1db47aa2da4d01341dc857eee53a2270b7f1cc497d330098c63da4ba93014426d551db4a3e02948623f970f9a7b69f0f23090025a6254b191ef970a5c3969e88644e495418ed2d9088713d0ff552a14a902ea021941daca38f0d126971a0a34a4aef608187a2760e023bfc8343380de16d14fe4682d5166ce00b5594cecd132c7f818702900034f743df063971b4c1191259887f)
  | 19 => some (230, 0x94fa540950a5449516546951e54a952e54d953a54f2d6d2ec1250497124d3df6f3e07b760e4ab93f98df3d7df6a54ed1af6985ab937500088fb469608c4da05bed9441a01cba30fdf7a4f8c9d52761258608027634a5a0c34a25500ac868100494f23e3140a12a47b6178955e56d06c13e29cb092d1a733554dad5c0c6c61ee15c517915664c, 0x253e9502541950a5449516546951e54a952e54d953a54f2d6d634348cdb512504974f7c7ee67aa07b9261d8384664fe637df6a919646954eda4546bd5ca6ae4dd48fb4d01721653a1a582311cc584265124ba6d5468073c606830fda7b3c8df7a4ac18954f8cb1927609e7506982051ac4af34a44d63f45a0a0ce9a5c9540f830049dd8489031400b40323f85c2c03fd0ff4401ce7344a50738f1aca59)
  | 20 => some (152, 0x94fa5409506542950e5449516546952a54b953654e953cd2336d4002125d3df67aa07b9261f6792acf453d45f6a919646954eda454f71a6100023ed340653a1a58491368194492e9b551a01ea32f08c3f69ecf233e49f7a666974c62540174f8d9802538b1927549d8150141a41d982055b44af36ed50e3f45a8700b5ab40c50e17304463995402b010e1de61a1d32f4898ceb4958d130c8180704d89c704b12a740f82973dbc00c60, 0x253e9502541950a5439512545951a54a952e54d953a54f348cdb500084974f7d9ea81ee4987d9cf517daa46591a553b69153dc8fb4d0194e8696124594492e9b551a00f847a8df3030fda7b3c8df7a004574c4f8c94e2760540608156d34a4dbb5439a0a6a1da5c6ad0e174d4e55010f86870acd2ee4bbde9a344a50738f1aca49)
  | 23 => some (498, 0x94fa53f9502541950a5439512545951a547952a54b953654e953cb5b4bb14a62d78d2336d42351ce061167aa1e39261d83846629992ad8e063951b846ea46591a56d469151af572977f69847aa340653a22702311cc497d36824ba6d551db72e9d6980a60be8511a7b3c8c24057798952c647be5c2970e5a7a21a141d4d995425076b28dd73808e3c613159161e99012bbcb6e36ed4a96a1c4f46ad0880221ce175a0915454555f407f46881d11c3b0ac89e90048f8a3e31cb053924b41429a7336b46c6234cbce571577a66d95665cb996419687c9312c5f14ac05e80a6d56d003550e3dccf7418e5c313044bc2660199a8a, 0x253e9502541950a5439512545951a54a952e54d953a54f4bb0d2336d423567a9d3181ee1e392621198a651b046ea46591a553b5b51a45572977f08d0d0194e8696227073125f64ba6d54680476e0be4861a7b3c8c2400969895660cb1931f07be42116045c2970e04e474a5a7a21a886d04748a45071470265536456c9540d0d739e0213430f9852a1cb07f8001813d0f8a3ff14490b3434d221c01200da3ed4cbc2b200b19444ab46880140c3f0e755152760e176081ab436eda876b)
  | 24 => some (499, 0x253e9502542950e544952a54b953654e953d4a658d00033d21d31760e3b06d8db6745ad1af6328766886020308c4b4e5c381f873c47dc247db915d84f505ae452d5500d296829a5c9540d12224910013cc19d3d31b7b31, 0x94fa540950a543951254a952e54e953d4a658d0d23000cf4867a9b636dae4651d9a2689540e3c6b2a5075addce722350ff13cc19d3d31b7b20)
  | 28 => some (491, 0x253e94fe5409506542950e5449516547952a54b953a54f2d78d23000c49639199ea81ee30b63953e26b4e46954ed81b2765d0c94e8696292db551a00a2b3c8d3fd5699895128a5501b98ac0385c6ca1e55ab43e8da87006cdbb3129376659c2e438086f96b29571941a0ac5aacf568919bba41, 0x253e9502541950a5439512545951e54a952e54d953a54f5298d2336d400312599ea8c2e4988a653e49196469606da455dfcd0194e8a4b25f64ba6d553f0861a22869ecf23127198331f09f2614d8575faa33d1df56676dfcf4c13ce5505a9488828c876758d963785fcb6e941d9016b28e3c41)
  | 29 => some (498, 0x94fa53f9502541950a5449516547952a54b953654e953cb5b5298b5e348cdb51258fc967aa30b9261d837d9e29963818e54f753e24f900b19196469606da4546bd3dc5dfcf5e2764d0194e8a4b08c449125f400792e9b554fc1cba7999f30861a22869ecf23127198331f09f2614d8575faa33d95425076b28dd73808e3c55a19676404c4a2db8dbb58dda871d9dab4165ca32385c26c4d4d6a548fd24110f8888797443813ce4b44cbc0ba69cd2563ff8dad09dc8d32a405e35de98c55c058771ee4af012a140b72, 0x253e9502541950a544951654a952e54d953a54f5298d2336d449667aa30b92613dd4f9246591a581b6914f5e340653a292c00792e9b5528ad3f069ecf23419c49c660cc7c27c98578cf633e9540d0d7a6a17f343124f58d9cb009c876741740d7165c0d439)
  | 54 => some (41, 0x253e950a5439512547953654e953d4a6000cf488ec24fe6d9db6b6329ab989a0b4e38a87dc63dd7612da16b99541b7b3d304f322348925adcb6e941d9016b28e3c25, 0x94fa542950e544951e54d953a54f58d00033d21d8393f9b6346bdab91d9823138a9cf163dcb68954019d43fd100739cb6e941d9016b28e3c20)
  | 61 => some (545, 0x2540950a545951a547952a54c953654e953cd231ce09885755c2f776e1ab6879d837d9e29993f873e846a11b847d0424890ce646bd3dc5dfdab991da4b204b217108c449125f4e2a67c9a7357a5cf17cc2144340253036b55de6901b3f2f3912e53941d718a1a003bdd9b80734d2756218706574bcc52650fb1bfcaeb3118f901be55f6005d56d1d1150e4116550660cc104d4c2d881e553b175c64b3d8cf75001c00c0998291033c58e4a380af1d71e30589036a5d8451a24280be402d00d739cd0e941da586b29a7938f0db32450bd45de99ca58b14a11d805927d, 0x2540950a545951a547952a54c953654e953cd231ce15d5776da1e8a664fe846a11b847d224339977f6ae647692c897d38a99f269ce144340253036b55de6901b3f2f3912e53941d718a1a003bdd9b80734d2761c195d52650fb2bacc463e400179540e183c8db5594e9f274d442d881e553b175c64b3d8cf75001c00c0998291163928e1d71e30589036a5d2090051)
  | 75 => some (290, 0x9502542950e5449516546952a54c953654e953c0033d2073773f9d839151b66575910546bd9bb87781d02dfc23133016d46df191175a63d32270f4c8f2191313e253054f94ae52d54b76cfc4f72e44b943bdc52d64b9936562091f66699b61bfd70a32906f9583d56d1d3d47f95404e13d29b6f06550e643a1d5f32c253a3c8db554a, 0x2540950a5439512545951a54a953254d953a54f000cf481cddcfe8ec1b666d9db6b5759105632a1de89a01d02d396d46df07dc2270f4c5d844f85d254b552dcb912e5192e64d999a66d8ca49540861219574732c253a3c8db5533)
  | 80 => some (445, 0x94fa53f9506542950e5449516546951e54b953254d953a54f58d0b5e00084974f7c7ee5d0211993f98e43d3cf517db873625295ca6ae4dfa150242d917449d1cc4e2a5c9d56d6735fa663dd50e33353eb2da10f50661fbb06213ef4290f81004655028f180738f1ab66b2a5077a692ee0acc6841a1df7253fcceb4f85537385d7ef26ec52e3c8c9266d54db994e9a8365f9a9e3030e0756, 0x94fa53f9502541950a5439512545951a547952a54b953254d953a54f2d6cb5e0008494125d3df7ae574065ddf6784664ab93f98df6390f453d3cf517da9f6e4bd894a31e13dc5729a616ae4dd437e8000150242d9175f83124473136818425c9d87055b59cd4f95ea37b75fa68248bc227f150e33353eb51e599a43d4198137195a66001883f990a400c4f8100442b81a01f7a4f8c9e74adc33b9540d134bbd8070acc6811a11f7253c94ff4f8540a54dc9c712a452e4a9c926311cdb920cc9d56a0d6d941d9a9e36ec136381da8704b1ab440f8f6f003029718e4c0c304597e385e53a3c8db5584)
  | 84 => some (499, 0x94fa542950e544951e54d953a54f5299634000cf48760e3b06d8db6746bd8ca1d982312d39cf11f717615ae65506404b6e224910013cc19d3d31b7b22, 0x253e950a5439512547953654e953d4a658d00033d224fe6d8db6b6ae476689a0e2a63dcb689540e3c6b2a5075addce722350ff13cc19d3d31b7b21)
  | 184 => some (492, 0x9502541950a5439512546951e54a952e54c953654f348cdb508d8988262e2e167aa07b878e30b3c09aa15e4179a919553b5b5181b6d20e0728e1d8e263cb695e4de351a5889c292da2a8ab97fa46d544363da2b84a38ff6415d792767012f70f8e2992e8cec46ddab469eda8736ed5409540cf033c96a633b9a341e508875344f2e2b051da6d682416d400b913dcf0d02c852d75f091f5c3a21804f84b93f5909b0325c1a2d3634a40da3a463157f088a189a5f2c9bc3b349aa2079b383f8db4502d8eff1329967312864b3dd400c0a4462118a87ff53b965e36ccd9569e5a6a80, 0x9502541950e544951a547952a54b953654f348cdb508d898b67a97909194a385e4d7fa8ae22b98aedd9c38a64c0941d1b76ad1a7c6b29a8736ee5503784e025cc4929247d70a5c3969e886079446fcac5771589c2d358c532)
  | 185 => some (538, 0x25409506542950e546951e54a952e54c953654f348c98b67aa1e38c2cf026a8579091956d4606db48381ca385e4dfbb68aa2ae5fea2b851097926face2915b0cec6ad1a8736ee5505645731659c70124a4c4a1be491f20d09d955b55715c291cb489d50e82b565708e8265132c0081ff8f623da899b1709c177068ac12d3634a8e9189a63157b436557cb69a89aa69e480b36cd67c55, 0x94fe5409506542950e544951a547952a54b953254d953cd2336d498b67aa07b878e30b3c09aa167a179091954c05b5181b6d20e0728e17937eec89c292da2a8ab97fa8ae22b98aed3ef476d2395e49beb92ea4c0941c49d0900cec69eda7c6b2a5503808eff3380de15a61b45682d516220db38594c4f43b3477252a05a2806026b0020f623da85c27068ac18e9189a52)
  | 191 => some (495, 0x94fe5409506542950e5449516547952a54b953254d953cd2336d40021250497811d9ea7bca07b8f10f0262bda446a859e83d14f4b3d3cf5152c24654c1953b6445b483614e07356400013e452e2da5e357eec6962dfd74c6255a2a73599f563d928e5108f843370b677dd44cb00453e11fc02bc9540e296a824ba6ad0ded69eda872538b1936ec54050689295b6557112bd73120ce0ae3f44eff192c02d6d14f750c51b380030ecd3ba02910aa5f4c18552db52b0a17502922e12a5e151ea59b59124ae42f2cc2b662185392d25075fa9a736b289bb35f8e0230451175424cec040c68443f80ff84, 0x253e9502541950a5439512545951e54a952e54c953a54f348cdb5000849767aa07b8f11d8392acf51919553b64451af6984b691a58b7f63d8f8442a00119540c2133fd8f87a5e01e6674d1390712ee52a1f9b9304f0d0acc6124fa5a7c6d4068103a633c6d694f2615cf2e5028ae45d584a91ea49525b6c54036f556d55c5a8a543a0ae6b1468703e8e202d910ef63bdd7490081f755)
  | 192 => some (29, 0x253f9502541950a543951a547952a54b953254d953cd23000d9ea878e3c43c09aa167a246559399116d20e072da4b7f68aa17163d90a82d9e550050c7ef1fe480258d5636265082133b217c85fd7ab6e30e29941da0b3d39ab46b28ce06a1ce0236ed59161e87012bbc6f92b9156d55c5853543a0ac5ebc51a3d5899a2405bb76ee87ff25f22288a3165e5de9751365567969a880c69e49a936cd7cd59, 0x94fa5409506542950e547952a54b95354a6348c00367a9d318f1246545ad91172142032dfd0a707e14436e44f5095401441328f4a6dd1b75886624b5c3891f14b554036eda876ad0e295ac5ce422350ff13cc1cd3d31b7c32)
  | 209 => some (495, 0x94fa53f9502541950a5449516547952a54b953254d953d4a62d78d2336d449667aa30b3c098af63953dd4f893e4919581b6d20f5e2764a4b660c00728ad3f0419c49c9540acd38a64ba6ad1a7b6a1cc7c36ec9f23129857659e33d3809aca941cd0d7a6a17f343124f58d9cb009c876741740d7165c0d444, 0x253e9502541950a544951654a952e54c953a54f43f54a6348cdb51258e4667aa30b92ad9e84f753e46b4e465606da613488f5e292c0074fc049c9540cff85f0cfd344d636796a4c11d9da7c165c26c48fe33d615c9f22b90c80502d98d12a0f2e68d5b5a34f1b505534f0d75f1f4c894d1284d796b1110488d10e01594cbc163495a21a09dd6e417687b04f)
  | 336 => some (554, 0x94fe5409506542950e546951e54a952e54d953a54f348cdb5000898b811d9ea81ee30b8dbd77e6cbd9e83d24f4b3d3cf515e414b0919553b5e9981b679c4f914b8a385e4de357eec995292ccda5ff22b98aed2384a39442415cddb92ea4c093a6501941c4cb15b0dda69eda7c6b287f01fe0f5e8ab8ec5594565359540075e49a01682da1309b0cde3380ce2034ce025cc492934a5a0a68c0cf23885756254854055c60ad038e55038cdac56a29abd36f4dfc24ad6db5ca573920cc9263608e04192cd2736e5a796b40f756801a8469d1acb0031a262584e350a44cec151dd7e38615854275abb538639236b86285f189a78a, 0x253f9502541950a543951a547952a54b953654e953cd2336d4002262098b811d9ea81ee30b8dbd77e6cbdf6767a0f493d2cf4f3d4579052c246554ed7a6679c4f914b8a385e4de357eec6962654cda5ff22b98aed2384a394423e10ddb92ea4c09406507132c56c0044dda69eda7c6b287f01fe0f5e8ab8ec5594565359540075e49a0b09b0ce0166ce025cc492934a5a0a68c0cf23885756254854055b54c954385a71a1c2b34bb9e9195413db0fbe3538e497f262589bc29f565d1ff899b5ed8d9769b9a126994d2a35e892b55096db5ca573917588332498d822bb064b311da7961c4f756569a74258400c65fc5470a44c105614e185385abb18a0dae269d7c693)
  | 337 => some (491, 0x253f9502541950a5439512545951a547952a54b953a54f348cdb5000c496262098b8b859ea878e30b66e99e83d193dd4f897905e697d191956d4606d9e70004495276498f26ccb695e4dc852270a4b336928f510d45463da2b941593f0376c4ca133c823930049c37687ef1fb082169f013085c56353fd5b8c04ac0363d3903d0d40f704bec00d0a4061252a20173d59bb86eea1908a822aa58e178d9540cec5451a261469a00349cc46656d95f3114c6f3541a5d68c0cf2240890424697593470ed469b9b406995b453548efd31c59c277, 0x94fa5409506542950e5449516546951e54a952e54d953a54f348cdb5000c496262098b8b859ea81ee30b75ea36f6981b2f67a0f464f753e25e4179a5f4646554ed81b34884952764a38263c9b32da57937214696292d9d44ac17fc4a3d4434a7d45463da2b98aed0564fc0cd492e84ca133c82393a65071271a7b1fbc8216b281303b15b8c04ada933d3903d3718f704e0400d0a402960a6c612183d4a83e0e01700480c93d582b540d9bb86ee82e8861a19089e22aa58dd6385d3578d344a5502404e161468e21543998d551956d193c6f931742e41c2937856b0d2a54bda12149da6e2468d1c84)
  | 354 => some (199, 0x94fa5409506542950e544951e54a952e54d953a54f2d6d2ec5299634348cdb5000cf480fc8e4667a9d317bca1e38dbdb2f760d8dd6378f466d8db676da5b6b6b4e46545ad3715b50dc00004766886225489a22a45b90a387214203111889c5a8d70e5e357fc07e091f92e9b9169ecf503b1452d550154234a4dbd6829a8a68c1ac595404f3222088d3fd4b6333c96b35adc03663a0e3393a65070cc434f650098146b9a936b28c3f3718e214ac1381663433a0ddc83831749365d4d76b1f7c1c96ec5cde3d590ff157815a56f015c56b11031c28f9f0ba001b7c, 0x253e9502541950a5439512547952a54b953654e953cb5b58d0d2336d40033d207ee39199ea74c636f6cbdd8363758de6d8db676dc1ad3919516b37007668860f4a5b90a38080dcd65c397fc07e091f92e9b9169ecf503b1452d550154234a4dbd6829a8a68c1ac59540f4c6dedb7f067566743f90ff2010cf27379ce5739e3ed38ce4e9941d94446b9a936b28c3f0724dc638854641f7d54b66344d55dac53120e175324d8c5d5f)
  | 444 => some (41, 0x94fa53f9502541950a5439512547952a54b953254d953a54f5298b5e000cf48184553a75723416c05d8393f98e23d19b646da1b696dad18b615ce9c0850aa837700011e3a24a89ca2a4083db9a73f4a965a3d7415e35b913d496d0252cf5014fc89c14b556c55d157640555463790de700fda986a6998d6b14e3b5af65506dedc2e3d30f7313cc4f8003489252c4b6e91f18ff687d99b34c4c654dfd2b40ddc29b193cc55317597b24d9a905d4e4df5b0891a45a07a206dc1aa6e1d1343d38f9f149c01b54bc2e856b070a74, 0x94fa53f9502541950a5439512547952a54b953254d953a54f58d0b5d2d78b7e000c2333d207ee54e9d5c6c05d8393f98e2638cb5a3d180086d8db646da1b696dc118b3a702143770dda51500011d9a24a89c8f4a083db9a7135cfd45484cf6f717416e44f524414f61252cf5014fc52d55d15764054de4379c03f6a61a9a6635ac538ed6bd73c8829905997831e5474136cfe700ca55006741a043f1100167019b2dba47c52c41b263fda1f34c4794666d37f5a78c650ddd6e04ad033a20e0c55317597b24d9a905d4e4df5b091681e881b778)
  | 453 => some (198, 0x25409506542950e544951a547952a54d9538d23000cf4826222e16c05b2f6d91b666da1b695e697d13a70edc85b21de8602272263c9b35b51443515089c95404ca133c7ef1fb163558ddb7d91aa47c3d319ec67e04f83b14d2552b94b35d35d6a4dc953c13dcd4314b5a41247da265c28cec5a78901455079406c9b877204f4e429c51a051150e55b46f90b9001b0ad4f9f00490c53e0c14a183c83418b864a5b, 0x9502542950e544951a547952a54d953800308cc2363d2098870bdcfe8b8577e6981b016cbcf4600211b16da10425e687e53a70edc000402b014498f7094f6c836555795400b608e0f4a3f8400d6dbdb711fc8f73062018c59050a71a78d437211c86184da41344a47c6899cf267e0cec4300d25303953c207864a5a790c95c2818f247c39c14b52ac09351f650)
  | 510 => some (346, 0x2540950a5439516546951e54a953254d953a54f348c0031ce0988262d5d570bcf033cc9d8089ea49893adb1167a0f46575073c5e4211a8478fe16d791ac5d99a456a8a124000476491c64a600c9a4f08b896b3618e085761b7d67c1a6172b21395334ce63d3252636815dc1405a1a6cc0bc2536862567d0edd666999c1418f733495864654595a4b68ffc0034c422e84c470aa003630fcd246508d483980e749540585161856c5109fb63d39b8b6e408fc84b61e18a9d73c57696045c6074a22dc9f60d508524c2433e35e12c639acc9d6c0d9c96d3599194e4bbd5d7c8cb7f, 0x2540950a5439516546951e54a953254d953a54f348c0031ce0988262d5d586acf033cca27a93adb1167a15d41cf1790846a11e6d797666a8a1241cd9bdc91c64a6693c96b38215d867c1a6184e61ed33995129498da05771a1a6cc0bc267d0edd6668d25654595a3108ba1311d5f634916501d10d481dcd2273980e749540756586d73c23f1b8b3d39fb6510856c09940083d845a1530d4c535e0d7e39ada6f6c0da386d34cf794e5d6f88fd1585aa416d1e55be51708f6269)
  | 513 => some (290, 0x2542950e546951e54c953654e000dc2f760243b46b199f08b8ca572b148395404e108e0f4a0035b6f3dcc188429d0ae722062592994da6984da021, 0x25409506542950e544951a547952a54c953654e953cd23000cf4826222e13c0cf32760239493adb1167a0f466d91b666da9b6b5e697d16d25b5e46b189662c1aa2000616c877a1948a9098f26cc22e2ce4e0859396d4510d45472b07cf54496a2227173c1e517182b065506dccf4a13284cf1fbc7f91fb163558e5b7d3398cec91c64a63d31a1a68999f0693da6113e19f4680252636814b33494d276cc14da3520e603b7450639d19513ff0ba100d88b70d513094c2cd7835f8e6b69bdb0368e1b4d33de5395d7dd6f241915814681b23d39b8779)
  | 530 => some (493, 0x94fa53f9502541950a5439512545951a547952a54c953654e953cb5b58d0b5e0008494125d3df1fb9eb93cc9f64840a49893ad78c63798e36390f4f3d45f697db47364bd9b5e4f5d5b86915aa23734ded913449d66a448e1c9cd8638218375c6d9bb7a59f9a8174bb163a8cc04fa59732d8ca1743b81966539fba62ac1884fbd86d4290f8100442b81a00f927de80174f8c9e251a44d695424fa6ae4dfa38a97275feca374bb82b31a046847dc94f253fd3e1502953727044a914b8c254a949222498c432bb083341d96d95b7413636ecdbe04b1a886a3103e41089656b3cf6f70ac54b3894e41003158e75bc29754bd5bc190c6ef30dc2dc672535a66453bb2ef4453448c08896, 0x253e94fe5409506542950e5449516546951e54c953654e58d0b5e00084974f7c7ee3c0e10292624eb638cf4f3d45f6d7db873656e1a456a88ded913645d12747273618e085c6d9bb7e697ed63a8cc04fa4b6343b819606210a43e040119540cf67a34cf44bb5fd40acd3f41a046847dc8a7853c94ff4f85885502953726ed86112a452e30692a324899962ba25391ea50766d356d75b741365e00d2736f812c6811a8c40f89616b2cf6f151ce3d003158530bc297549864069)
  | 534 => some (496, 0x94fa542950e544951e54c953654e5299634000cf4876023946d8db6646b18b01d9822e2ce5ce31f3d73c5ab655063e4b6822350ff13cc19d3d31b7b22, 0x94fa542950e544951e54c953654e5299634000cf483cca4eb6d8db6a6d79aa21d9a2368de4e0863a8b6395417fe28e0b6863dce2a6ae64fa5aa5cd922210fe13cc19d3d31b7b28)
  | 563 => some (496, 0x94fa53f9502541950e544951a547952a54b953254d953a54f2d6d2ec2d74b5e2df82353915856650cf033cc9d80840a27a93adb1163798e263918e546c11b446e1ad26b54ae330f9b5e46b15b85d99aa237342341ea8e433c4c22e1c9c96b3820e5b64996d06d4dce3807520e86fd8ea2e2968f88d02555908b63220c76d22212395a9c26b6a5cde43938e7495418f92da088d52a16af13d0598402c2400ebca2f47617db4a2d8180e549d9411405001590533fc40b902f80c709191e923688f323d97285cc8e6b8a55b0340cdb4d75be53978, 0x94fa53f95025439512545951a547952a54b953254d9538b5b4bb0b5d2d78b7e08d5856650cf32840a27a93ad8de638d1b046d11b82b8cc3e6d795b85d99aa237342341eaa25c1c9c96b38219265b4208686fd8ea2e2968f54196422d8c8831db488848e56a109ae5505acc88d2da18f7242ce2a47b9ab9091a4fa145dcd980561aa40254a757d80be13d05981d100b909003af4114ff147610534a2c0560e540505c)
  | 564 => some (496, 0x94fa542950e544951e54c953654e5299634000cf4876023946d8db6646b18b01d9822e2ce5ce31f3d73c5ab655063e4b6822350ff13cc19d3d31b7b22, 0x94fa542950e544951e54c953654e5299634000cf483cca4eb6d8db6a6d79aa21d9a2368de4e0863a8b6395417fe28e0b6863dce2a6ae64fa5aa5cd922210fe13cc19d3d31b7b28)
  | 576 => some (556, 0x94fe5409506542950e546951e54a952e54d9538d2336d4002262d9ea81ee30b840a49867a0f493d3cf51919553b5e995b869159e714b8d015e4dfbb2654cda92ea2ba5108ddb69ee4fb132cdda6ae47f88ab9651594d7926805a0b3378ce037e97272498d276801a2633b0e183b1574c6cc494e150157182b46038b057949540e376b3dacc380ce3e5cccd1224a5a5c34a5a0a54, 0x94fe5409506542950e546951e54a952e54d953a54f348cdb5000898b67aa07b8c2cf32840a4986c45b3e67a0f493d3cf515e4246554ed7a6606db5e56e1a45679c52e28e0d015e4de357eec995292e37933697fe92ea2ba8aed2385109057376e4c069ee4fb941c4cb15b0dda69f1ab91fe0f5e8ab8ed25945653001d792680426c33780d337e97272498d276801a2633b0e185d3094e150156d55c54c982b45a7038c6038d2a55075fd09f8e6e3ad6280a81597c7fe266d7b43645a5c6979a0a59ccd29202492939d09a75cccd7e5f20d8069bda756991a78364cdb03871ac080)
  | 578 => some (17, 0x253f9502541950a5449516546951e54a952e54d953a54f348cdb51258fc9262e2e167aa1e38c2e1029261b1167a13dd4f880b15e4179a919564e606d5b869159e71254f5e276498f340579378d4a4b336800742a144392ea2ba8aed2384a393f0376c26c1329a7b93ee5071270dda1fbdab91dce17158d45a1530d4c56805a0b3378ce037e995d3118d276801a2633b0e18660cc7c95400e90a4461200314a83dde01719780c9157156d88a14c9169c7795978d916971a5e68294e534a45b03128e741e0596935f8d80380da6f69d5acc6991a786b3cd9338dce1c75fdac040e4db08a0967683, 0x94fa53f9502541950a5449516546951e54a952e54d953a54f348cdb51258fc9262098b391a2e167a9d3181ee1e38c2cf3289ea4986cf99e84f753e25e41ad35e697d1919553b593981b6d797666914d22679c4953d789d928d4a38263c9b334057937215e351a58a4b8de59d433680075ff944351524ba8ae90a748e13f03350ddb09b24c013284cf69ee4fb1270dda69f07ef1fb1ab90c607731dee1713b496353fd402d16847dd6a60036530e34a3725a015534cde37e995d3118d276801a2633b0e18569998331f10d895400ea03d0613191864a1938fa05501544277401a34a4dbe60b5a0a6a307076971acf0ba4d9138dd37c4e017b475fd30e7c7499b0d600491885039534629623257579a)
  | 594 => some (41, 0x94fa5409506542950e544951e54a952e54d953a54f2d6d4a658d0d2336d40033d2061139199ea74c630b3cc9d806cf98dd6378f466d8db676da9ad3919516b606db5e46b0dc00004766886225e8a40a38080ca4b8de56a35c3977f5ff81f8247c97d9301b9169f0f503b4852d5d5d53e5500d2734a5a006829a2668c2550067db7b70b91033d30f733e7d01213cc00d006c03f222088d2d8ccec33c96af5ad58e82411b8c93ed9403d39a986ae4c3f1468dc938612b05439383660c29b55182e80ddc64f316870824c95a35d255b45d8455b1f70f560721bb17c, 0x94fa5409506542950e544951e54a952e54d953a54f2d6d634348cdb5000cf481fb8e4667a9d313cc9d806cf98dd6379b636d9db706b4e46545adb5e46b0dc01d9a2183d296e428e02038de5cd65c397fe07e091f9301b9169f0f503b4852d54f8d276801a26954019d43f90ff2d8ccec7379ce663a01c893ed9401f71a986ae4c3f5d84dc938614645d2554d660c4d514c483824c8c5a56)
  | 754 => some (281, 0x25409506543951a547952a54b9534d23262d9ea878e30b91956d4606d79378d489c8ae128e38a43956ad1a8736ed5405b6655085da21858d970e1fbc91f1fc052d20cc24d27651f60e712ac2b, 0x25409506542950e544951a547952a54b953254d953cd2336d423308d898b67aa07b8c2cf026a859cc6c459e85e4246554ed7a6606db48381ca38763979378d46962654a4b68aa2ae5fe91b58ae12384a3876c5e49d9c38a64ba09b164533b11b76ad1ab669ec59b6a1d6bc36ec79f39d154095411bf7715dc77720b4d8b0639b8efd8c55e5184922451da09044f714b491f5c2969e1e50ac16260eca6cd98d22b68d166991a6f3554d7e31d14c527a861b15cc2913dd400c69)
  | 762 => some (495, 0x253e94fe5409506542950e546951e54a952e54c953654f348cdb5000d9ea74c61e38c2e3c43c097656a85b1167a0f46919516b59396d4606d9116d20e077214203292cb7f68aa171429c1f826314436e44f50954090a38a64ba6e31ab46ad9a7b3d39a8754a852336ece744dd9540608052d276091f20d170e8865b743d284ca05107ef1fe414a58d49944314cec5eacf9f35f9a0b006da6f33802e46990e021be5ac655b55716af150e82b0e2d14680c93d59d7b24050366ee5bba861a2828aa96375d3cd163b289176cd978775, 0x94fa540950a543951e54a952d4a6348c00367aa3c491959112dfd4439541ce485f10ff58d81cd1fbdb7c1328f4c3d284f36dd488d892d6b120)
  | 770 => some (528, 0x94fa53f9502541950a5439512545951a547952a54b953254d953d634348c002125d3df1fb99ea81ed99e5e31b543d45f6a7dadf6d7db8736919646754ecbc23c4a3ed90f644d917449d1a59fdd66a59444fd86803e10c3f8cf4f927de80114321857005d3e32b909d841d98206090dbb36f9a876a31ab46b3ce293905ce47a5d0ff4bb82b31a046847dc94f253fd3e1502941712a44af04d812c40f90423dbdc2b003008010e132f4ab429c03c25505c447bd2c598865fdc9c13084c2542f999d66840ee307cf086d399c37608c3193f1a88259454b563952f56f06431bbcc370b719c94d799be7d14bd0022913188, 0x253e9502541950a5439512545951a547952a54b953254d953d634348cdb500084974f7c7ee67aa07b3c097656679b543d4df6a7db5f6e1cda465919d53b6d3096a2f08f1215423ed9136455127469666f5fdd66a559865113f61a00f845548c3f8cf5f7a00458574f8cae427610766080dbb6a1dab438a5ce47a5d0ff4bb82b31a05f7253c93e150284a904d812c40f90423dbdc2b003008010e132f4ab429c194cc695bc87b49540e5169f1add9305afd30bce9c271cb05600d8ac6b)
  | 813 => some (42, 0x94fa53f9502542950e544951a547952e54c953654e953c0033d2098875ea36f91fe4d269c9b116d95b696da91a66229a1f6a38dac3aa62728a402272c58d5b37717666ea07bd8ba94bf540d69225acf545c24684220c54f5a7d6e06df55975684f4c554cec113f5b2c2269b443bf973224aa50b6ba0e7c6754cd423797d326cd4549541b8770e5c813d38f83429c512145801206214f253e08f66dbd4ad33824e73d29a096a884cf6974dcd382081f354192654486394bec51a3dd02b7003469e2e28d421859a480a40f0e4a59b512f3db5966dcf2d662575730549047e, 0x94fa53f9502542950e544951a547952e54c953654e953dc8a000c2333d209883ad1d7a8dbe47f9349a726c44f460021b646d95b696da9b1a46591a66229a1f6a38dac3aa400186a22728a402272c58d5b377163e5d99ba87279d0b1ef62ea52fd69225acf545c2478e220c54f5a7d6e06fa5b7d5684f623d30ec113f5b2c2269b443bf973275408bd24a8cdf942e4946ba1a4539f0d8664659d55334cd414051375f4cffa26cc036515255006ac1af16dd14245294f806b4ce0939c1c16825aa21f09a5d3734e085c5cd5054496ed4bec5c20d401b222808a42e10d421fcd0a969201883c39b6f6d44f4a6d644ca133cf2d512881f75b4bcf45599b7305598992)
  | 843 => some (286, 0x9502542950e546951e54a953254d953a54f000c98870be2e175e9b115e691a63aa498f510e55013287f208e0f4a590c00d6dbdb713540f73062018c69750a768c1c84721ccf29251cd869150bc361881e53356a2188421a42b1c9d34, 0x2540950a5439512547952a54c953654e953cd23000cf488dbdb116cf9b646d99b696da988a3aa4ef685b21de862a2905b5089c95407ed1fbc7ec58d56386df646d9250f4c67b9a0413e0ed2349d4ae52d575775b553e13dcd5014b5a5d247da305c28cf25a78904455879406c8abd6e1d5123d3851a43)
  | 904 => some (3, 0x253e94fe54095065439512546951e54a952e54e953cd2336d4236262098b8b859ea81ee30b6c45b3e6d519e85e417d1919646754ed81b3aa4ef63c499e728e1d8e26cde351a58a4b8de4cda5fe97fe46d528e1db0a2b376dd9c93024e90e55643419cdda46dda7c6a10d508ab8ed236e5a5d5e49f3e54f96d768c0cf24d56550014005841143cb276479420cd69e204970a1fb091f476852d09044f759, 0x94fe54095065439512546951e54a952e54e953cd2336d4236262d9ea8c2db116cf9b5467a17909196467606cea93bd8f12679ca387639c85292e37933697fa5ff91b5415876c376dd9c93024e9590cdda46dda7c6a10d508ab8ed236e5a5d5e4953e68c0cf295400560ec92f247d824d14b491f5c2970e5a7a2181e511bf2b15dc762823ad4c)
  | 910 => some (368, 0x253e94fe54095065449516547952a54b953a54f348cdb51250e4667aa07b878e30b8f118d86cf9b5467a1ad3919646754ed6d4606d9112d54ef63c48f22348a0532da5c8578d5fbb2270a4b2dfe42367518f663e90a74a394423350b6793024e9132da7c6a11a931fc0ed236e4dc6832d3745b5c833192e5501ea4aeb129c4a91da986e61d052e502940e12750870dcd4ac2bed3ef185589328bc0ea0a4461218990935f880f00a6d4a837fd0c54ab20206b0901241d12566b3c03f04dc32038dc02d04e013a83e0fd712bc4b5537c7e6506942c92a177b2c6d72d2ccc9296838d2981, 0x253e94fe54095065429512545951a547952a54b953a54f58d0d2336d4494125c49367aa07b8c2e3c46c45b3e6d519e8919646754ed81b6444ea93c48d5b679cb69292cb7f908da1d33698f663e92392639fd1376df75930179f37693e169f0d508048ed26975a3095405d72b91853615d7af5faa33c26689bb4fa5bd37e74f5f9144008663826b09d8bbc305925e33c8b0e529d8c6166189b1d98a8012753f45b)
  | 963 => some (286, 0x9502542950e544951a547952a54c953a54f000c23308d8f482621c2f73fa2e15d01b116cf8f4600211b16d990425e687cf3aa4ef6000402b014498f70254433da207654ec69695404ca1fc82383d296430035b6f6dc4d503dcc1880631a5d184d0a768c1c84721ccf29251cd868110bc349c81e54f969e192970a432491f063c52d0e7024d4ab11f64e, 0x25409506542950e544951a547952a54c953a54f348c00308ccf4826222e15d01b116cf80086d91b666da5b6a5f447cf3aa4ef685b21de862a29026cdc095b50f68227207654ec69695407ed1fbc7ec58d56386df646d9250f4c67b9a0413dc4f83b48d2752d575775b537454f8d5014b5a5d247da305c28cf25a78904455879406c9b877204f4e429c51a051150e55b46f90b9001b0ad4f9f00490c53e0c14a183c83418b864a5f)
  | _ => none

private def complete (i : Fin 990) : Prop :=
  splitChecks (E107Optimized.LazyResolution.caseDB selectedTree (unitsAt i.val)) (fun _ => hybridTrace i)
    (splitHints i.val) = true

private instance (i : Fin 990) : Decidable (complete i) := by
  unfold complete
  infer_instance

theorem target_from_checks (allCases : ∀ i : Fin 990, complete i) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  apply target_of_rows
  intro h L
  let b := fromTable h
  obtain ⟨bound,eq⟩ := classify b (allowed h L)
  let i : Fin 990 := ⟨choicesFor b,bound⟩
  have invalid := splitChecks_sound (v := valuation h) (E107Optimized.LazyResolution.caseDB selectedTree (unitsAt i.val))
    (fun _ => hybridTrace i) (splitHints i.val) (allCases i)
  apply invalid
  apply E107Optimized.LazyResolution.valid_of_reader_case (eq := packedRows_eq)
  change Valid (valuation h) (caseDB selectedBase (unitsAt (choicesFor b)))
  rw [eq]
  exact E107VerifiedSelection.all_selected_append (table_units h L) selectedMask

private abbrev E107Window (P : Nat → Prop) (s n : Nat) : Prop :=
  ∀ j : Fin n, P (s + j.val)

private theorem e107WindowJoin {P : Nat → Prop} {s n m : Nat}
    (left : E107Window P s n) (right : E107Window P (s+n) m) :
    E107Window P s (n+m) := by
  intro j
  have hj := j.isLt
  by_cases bound : j.val < n
  · exact left ⟨j.val, bound⟩
  · let k : Fin m := ⟨j.val - n, by omega⟩
    have atRight := right k
    have indexEq : s + n + k.val = s + j.val := by dsimp [k]; omega
    simpa only [indexEq] using atRight

private def e107DispatchCase (n : Nat) : Prop :=
  complete ⟨n % 990, Nat.mod_lt _ (by decide)⟩

private instance (n : Nat) : Decidable (e107DispatchCase n) :=
  inferInstanceAs (Decidable (complete ⟨n % 990, Nat.mod_lt _ (by decide)⟩))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_0_32 : E107Window e107DispatchCase 0 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_32_64 : E107Window e107DispatchCase 32 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_64_96 : E107Window e107DispatchCase 64 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_96_128 : E107Window e107DispatchCase 96 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_128_160 : E107Window e107DispatchCase 128 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_160_192 : E107Window e107DispatchCase 160 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_192_224 : E107Window e107DispatchCase 192 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_224_256 : E107Window e107DispatchCase 224 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_256_288 : E107Window e107DispatchCase 256 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_288_320 : E107Window e107DispatchCase 288 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_320_352 : E107Window e107DispatchCase 320 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_352_384 : E107Window e107DispatchCase 352 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_384_416 : E107Window e107DispatchCase 384 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_416_448 : E107Window e107DispatchCase 416 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_448_480 : E107Window e107DispatchCase 448 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_480_512 : E107Window e107DispatchCase 480 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_512_544 : E107Window e107DispatchCase 512 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_544_576 : E107Window e107DispatchCase 544 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_576_608 : E107Window e107DispatchCase 576 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_608_640 : E107Window e107DispatchCase 608 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_640_672 : E107Window e107DispatchCase 640 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_672_704 : E107Window e107DispatchCase 672 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_704_736 : E107Window e107DispatchCase 704 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_736_768 : E107Window e107DispatchCase 736 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_768_800 : E107Window e107DispatchCase 768 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_800_832 : E107Window e107DispatchCase 800 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_832_864 : E107Window e107DispatchCase 832 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_864_896 : E107Window e107DispatchCase 864 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_896_928 : E107Window e107DispatchCase 896 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_928_960 : E107Window e107DispatchCase 928 32 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem e107Window_960_990 : E107Window e107DispatchCase 960 30 := by
  intro j
  fin_cases j <;> decide +kernel

private theorem e107Window_0_64 : E107Window e107DispatchCase 0 64 :=
  e107WindowJoin (s := 0) (n := 32) (m := 32) e107Window_0_32 e107Window_32_64

private theorem e107Window_64_128 : E107Window e107DispatchCase 64 64 :=
  e107WindowJoin (s := 64) (n := 32) (m := 32) e107Window_64_96 e107Window_96_128

private theorem e107Window_128_192 : E107Window e107DispatchCase 128 64 :=
  e107WindowJoin (s := 128) (n := 32) (m := 32) e107Window_128_160 e107Window_160_192

private theorem e107Window_192_256 : E107Window e107DispatchCase 192 64 :=
  e107WindowJoin (s := 192) (n := 32) (m := 32) e107Window_192_224 e107Window_224_256

private theorem e107Window_256_320 : E107Window e107DispatchCase 256 64 :=
  e107WindowJoin (s := 256) (n := 32) (m := 32) e107Window_256_288 e107Window_288_320

private theorem e107Window_320_384 : E107Window e107DispatchCase 320 64 :=
  e107WindowJoin (s := 320) (n := 32) (m := 32) e107Window_320_352 e107Window_352_384

private theorem e107Window_384_448 : E107Window e107DispatchCase 384 64 :=
  e107WindowJoin (s := 384) (n := 32) (m := 32) e107Window_384_416 e107Window_416_448

private theorem e107Window_448_512 : E107Window e107DispatchCase 448 64 :=
  e107WindowJoin (s := 448) (n := 32) (m := 32) e107Window_448_480 e107Window_480_512

private theorem e107Window_512_576 : E107Window e107DispatchCase 512 64 :=
  e107WindowJoin (s := 512) (n := 32) (m := 32) e107Window_512_544 e107Window_544_576

private theorem e107Window_576_640 : E107Window e107DispatchCase 576 64 :=
  e107WindowJoin (s := 576) (n := 32) (m := 32) e107Window_576_608 e107Window_608_640

private theorem e107Window_640_704 : E107Window e107DispatchCase 640 64 :=
  e107WindowJoin (s := 640) (n := 32) (m := 32) e107Window_640_672 e107Window_672_704

private theorem e107Window_704_768 : E107Window e107DispatchCase 704 64 :=
  e107WindowJoin (s := 704) (n := 32) (m := 32) e107Window_704_736 e107Window_736_768

private theorem e107Window_768_832 : E107Window e107DispatchCase 768 64 :=
  e107WindowJoin (s := 768) (n := 32) (m := 32) e107Window_768_800 e107Window_800_832

private theorem e107Window_832_896 : E107Window e107DispatchCase 832 64 :=
  e107WindowJoin (s := 832) (n := 32) (m := 32) e107Window_832_864 e107Window_864_896

private theorem e107Window_896_960 : E107Window e107DispatchCase 896 64 :=
  e107WindowJoin (s := 896) (n := 32) (m := 32) e107Window_896_928 e107Window_928_960

private theorem e107Window_0_128 : E107Window e107DispatchCase 0 128 :=
  e107WindowJoin (s := 0) (n := 64) (m := 64) e107Window_0_64 e107Window_64_128

private theorem e107Window_128_256 : E107Window e107DispatchCase 128 128 :=
  e107WindowJoin (s := 128) (n := 64) (m := 64) e107Window_128_192 e107Window_192_256

private theorem e107Window_256_384 : E107Window e107DispatchCase 256 128 :=
  e107WindowJoin (s := 256) (n := 64) (m := 64) e107Window_256_320 e107Window_320_384

private theorem e107Window_384_512 : E107Window e107DispatchCase 384 128 :=
  e107WindowJoin (s := 384) (n := 64) (m := 64) e107Window_384_448 e107Window_448_512

private theorem e107Window_512_640 : E107Window e107DispatchCase 512 128 :=
  e107WindowJoin (s := 512) (n := 64) (m := 64) e107Window_512_576 e107Window_576_640

private theorem e107Window_640_768 : E107Window e107DispatchCase 640 128 :=
  e107WindowJoin (s := 640) (n := 64) (m := 64) e107Window_640_704 e107Window_704_768

private theorem e107Window_768_896 : E107Window e107DispatchCase 768 128 :=
  e107WindowJoin (s := 768) (n := 64) (m := 64) e107Window_768_832 e107Window_832_896

private theorem e107Window_896_990 : E107Window e107DispatchCase 896 94 :=
  e107WindowJoin (s := 896) (n := 64) (m := 30) e107Window_896_960 e107Window_960_990

private theorem e107Window_0_256 : E107Window e107DispatchCase 0 256 :=
  e107WindowJoin (s := 0) (n := 128) (m := 128) e107Window_0_128 e107Window_128_256

private theorem e107Window_256_512 : E107Window e107DispatchCase 256 256 :=
  e107WindowJoin (s := 256) (n := 128) (m := 128) e107Window_256_384 e107Window_384_512

private theorem e107Window_512_768 : E107Window e107DispatchCase 512 256 :=
  e107WindowJoin (s := 512) (n := 128) (m := 128) e107Window_512_640 e107Window_640_768

private theorem e107Window_768_990 : E107Window e107DispatchCase 768 222 :=
  e107WindowJoin (s := 768) (n := 128) (m := 94) e107Window_768_896 e107Window_896_990

private theorem e107Window_0_512 : E107Window e107DispatchCase 0 512 :=
  e107WindowJoin (s := 0) (n := 256) (m := 256) e107Window_0_256 e107Window_256_512

private theorem e107Window_512_990 : E107Window e107DispatchCase 512 478 :=
  e107WindowJoin (s := 512) (n := 256) (m := 222) e107Window_512_768 e107Window_768_990

private theorem e107Window_0_990 : E107Window e107DispatchCase 0 990 :=
  e107WindowJoin (s := 0) (n := 512) (m := 478) e107Window_0_512 e107Window_512_990

private theorem every_case : ∀ i : Fin 990, complete i := by
  intro i
  have h := e107Window_0_990 i
  change complete ⟨(0+i.val)%990, _⟩ at h
  simpa only [Nat.zero_add, Nat.mod_eq_of_lt i.isLt] using h


theorem result : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 :=
  target_from_checks every_case

end OMA.E107CompactProof

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 :=
  OMA.E107CompactProof.result
