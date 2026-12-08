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
  ⟨(a.pos ^^^ (2 ^ p)) ||| b.pos, a.neg ||| (b.neg ^^^ (2 ^ p))⟩

theorem Clause.holds_cut {a b : Clause} {v} (p : Nat) (ha : a.Holds v) (hb : b.Holds v) :
    (a.cut b p).Holds v := by
  have bnext (i : Nat) (hi : i ≠ p) : (2 ^ p : Nat).testBit i = false := by
    exact Nat.testBit_two_pow_of_ne (Ne.symm hi)
  cases hp : v p with
  | false =>
    obtain ⟨i, hi | hi⟩ := ha
    · have hne : i ≠ p := by intro e; subst i; simp [hp] at hi
      exact ⟨i, Or.inl ⟨by simp [cut, Nat.testBit_or, Nat.testBit_xor, hi.1, bnext i hne], hi.2⟩⟩
    · exact ⟨i, Or.inr ⟨by simp [cut, Nat.testBit_or, hi.1], hi.2⟩⟩
  | true =>
    obtain ⟨i, hi | hi⟩ := hb
    · exact ⟨i, Or.inl ⟨by simp [cut, Nat.testBit_or, hi.1], hi.2⟩⟩
    · have hne : i ≠ p := by intro e; subst i; simp [hp] at hi
      exact ⟨i, Or.inr ⟨by simp [cut, Nat.testBit_or, Nat.testBit_xor, hi.1, bnext i hne], hi.2⟩⟩

def pivotIndex (mask : Nat) : Nat := mask.log2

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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem readIndex (x : Atom) (hx : x.OK = true) :
    entries[x.index]? = some x := by
  match x with
  | .unused => rfl
  | .orient a b c =>
    exact (by decide +kernel : ∀ a b c : Point, (Atom.orient a b c).OK = true →
      entries[(Atom.orient a b c).index]? = some (.orient a b c)) a b c hx
  | .upper a c d =>
    exact (by decide +kernel : ∀ a c d : Point, (Atom.upper a c d).OK = true →
      entries[(Atom.upper a c d).index]? = some (.upper a c d)) a c d hx
  | .lower a c d =>
    exact (by decide +kernel : ∀ a c d : Point, (Atom.lower a c d).OK = true →
      entries[(Atom.lower a c d).index]? = some (.lower a c d)) a c d hx
  | .endpoint a d =>
    exact (by decide +kernel : ∀ a d : Point, (Atom.endpoint a d).OK = true →
      entries[(Atom.endpoint a d).index]? = some (.endpoint a d)) a d hx
  | .five a d e =>
    exact (by decide +kernel : ∀ a d e : Point, (Atom.five a d e).OK = true →
      entries[(Atom.five a d e).index]? = some (.five a d e)) a d e hx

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
  | packet (a b c d : Point) (omit : Fin 4) (s : Bool)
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
  | .packet a b c d omit s =>
    let x := Atom.orient a b c
    let y := Atom.orient a b d
    let z := Atom.orient a c d
    let w := Atom.orient b c d
    match omit.val with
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
  | packet a b c d omit s =>
    obtain ⟨ab,bc,cd⟩ : a < b ∧ b < c ∧ c < d := of_decide_eq_true hr
    obtain ⟨w₀,w₁,w₂,w₃⟩ := L.packet ab bc cd
    fin_cases omit <;> cases s <;>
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem rows_checked :
    rows.all (fun r => r.ready && r.lits.all (fun p => p.1.OK)) = true := by decide +kernel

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
private def first : Array Nat := #[0,0,0,0,0,0,0,0,52,268,746,1688,3636,7670,15870,32376,65198,130850]
private def after : Array Nat := #[0,0,0,0,0,0,0,26,134,373,844,1818,3835,7935,16188,32599,65425,131072]
private def offset : Array Nat := #[0,0,0,0,0,0,0,0,26,108,213,311,441,640,905,1223,1446,1673]
private def symbols : Array Nat := #[214,215,419,420,421,552,703,704,794,812,813,827,886,887,900,901,970,971,1012,1013,1064,1065,1090,1091,1108,1109,4,5,216,217,238,239,396,397,400,418,423,440,441,443,553,554,555,572,573,574,575,593,612,613,684,685,686,687,702,705,722,723,737,795,814,815,826,888,889,890,891,902,903,968,969,972,973,980,981,982,983,985,991,992,993,998,1014,1022,1023,1024,1025,1032,1033,1054,1055,1062,1063,1070,1071,1076,1077,1084,1085,1092,1093,1095,1096,1097,1104,1105,1118,1119,31,218,219,221,240,241,262,263,398,399,401,422,424,425,442,445,460,461,480,481,556,557,576,577,578,579,592,594,595,614,688,689,706,707,708,709,724,725,736,796,797,798,799,816,817,828,829,831,840,841,842,843,892,893,912,913,914,915,924,925,926,927,974,975,984,986,987,990,999,1001,1004,1005,1015,1016,1026,1027,1030,1031,1034,1035,1056,1057,1066,1067,1068,1069,1072,1073,1074,1075,1078,1086,1087,1094,1098,1099,1100,1101,1106,1107,1110,1111,1112,1113,1117,6,7,30,32,56,57,220,243,244,245,264,265,266,267,402,404,408,426,427,444,446,447,462,463,558,559,560,561,580,581,615,616,617,690,691,693,726,727,738,739,751,810,818,819,830,845,852,853,854,855,862,863,870,895,904,905,917,929,934,935,956,957,976,977,979,988,989,994,995,1000,1009,1017,1028,1029,1036,1037,1038,1039,1040,1041,1043,1044,1045,1046,1047,1058,1059,1079,1080,1081,1088,1089,1116,1128,1129,1536,1923,1953,8,9,33,34,35,58,59,80,242,286,287,304,403,405,406,407,409,410,428,429,430,431,448,449,482,483,562,582,583,596,597,599,618,619,620,626,627,670,692,710,711,728,729,731,740,741,750,752,753,755,762,763,764,765,774,775,780,800,801,811,820,821,832,833,844,856,857,864,865,871,894,907,916,918,919,928,936,937,942,943,958,959,996,997,1002,1003,1008,1018,1019,1021,1042,1048,1049,1050,1060,1061,1132,1133,1433,1437,1453,1537,1541,1579,1580,1581,1620,1621,1622,1623,1661,1764,1765,1845,1884,1889,1922,1924,1925,1952,2571,2683,3109,3173,3224,3225,3373,3492,3502,3503,60,62,81,84,284,285,293,305,324,325,411,432,433,450,451,484,485,495,525,563,564,565,584,585,598,621,628,629,640,644,652,653,654,655,657,662,664,665,671,712,720,721,730,742,754,756,757,766,767,772,773,781,787,822,823,825,846,847,858,859,873,876,877,896,897,906,910,911,921,922,931,932,933,938,939,948,949,953,978,1006,1007,1020,1051,1140,1176,1177,1179,1180,1181,1183,1227,1309,1349,1413,1492,1493,1535,1539,1540,1544,1578,1660,1745,1844,1885,1886,1887,1888,1983,1985,2005,2029,2104,2109,2142,2143,2172,2173,2201,2203,2223,2225,2352,2381,2382,2383,2403,2404,2405,2407,2425,2427,2496,2549,2569,2570,2681,2695,2696,2697,2707,2793,2827,2975,2997,3017,3043,3045,3079,3091,3101,3108,3172,3196,3197,3227,3241,3265,3342,3343,3356,3357,3359,3361,3370,3371,3372,3375,3382,3383,3384,3385,3387,3392,3393,3397,3400,3401,3483,3485,3493,3494,3495,3497,3506,3507,3511,3573,3592,3593,3595,3600,3603,3674,3675,3728,3734,3735,3773,11,13,36,37,39,61,63,85,222,246,248,249,251,270,271,273,412,414,434,435,452,455,464,466,467,486,487,488,489,494,497,522,524,530,533,566,568,587,600,601,602,603,610,622,623,631,641,642,643,645,647,656,663,694,695,696,698,713,719,733,743,768,769,783,786,791,802,803,804,824,835,848,849,860,866,867,909,920,923,930,940,941,944,945,946,947,952,1136,1137,1141,1175,1178,1188,1189,1235,1275,1311,1348,1352,1353,1361,1409,1412,1417,1432,1436,1452,1534,1538,1543,1545,1583,1584,1585,1625,1627,1659,1687,1721,1725,1744,1748,1749,1804,1805,1842,1848,1853,1855,1891,1893,1927,1928,1931,1951,1981,1984,2008,2009,2028,2105,2108,2111,2145,2175,2176,2198,2199,2200,2202,2204,2205,2207,2222,2227,2229,2231,2247,2249,2323,2353,2356,2357,2360,2361,2379,2380,2402,2408,2409,2423,2424,2453,2497,2500,2525,2529,2548,2551,2568,2573,2585,2597,2665,2679,2680,2682,2684,2685,2694,2699,2706,2708,2709,2765,2768,2769,2780,2781,2791,2792,2826,2843,2970,2971,2973,2979,2985,2996,3001,3016,3039,3041,3042,3049,3085,3090,3099,3153,3194,3195,3199,3201,3211,3226,3229,3235,3240,3247,3253,3257,3329,3331,3358,3363,3377,3386,3389,3395,3453,3482,3484,3496,3505,3510,3512,3513,3572,3575,3584,3585,3587,3597,3601,3602,3659,3667,3669,3672,3673,3729,3765,3767,3772,3779,10,38,89,104,142,143,223,227,247,250,252,268,269,272,274,275,290,292,295,296,297,328,413,415,453,454,465,468,470,471,478,496,509,514,515,521,523,531,532,538,539,567,569,586,604,605,625,630,632,633,646,659,661,669,673,676,677,681,697,699,716,717,718,732,734,735,758,759,777,782,785,805,834,838,851,861,868,869,872,879,908,951,960,962,963,1153,1174,1182,1184,1185,1200,1223,1224,1226,1228,1229,1232,1267,1271,1272,1273,1308,1310,1357,1365,1405,1416,1496,1497,1542,1552,1553,1586,1587,1665,1686,1691,1695,1720,1724,1728,1729,1739,1761,1812,1843,1849,1851,1852,1856,1890,1892,1895,1926,1929,1930,1932,1933,1937,1950,1954,1955,1956,1957,1958,1959,1967,1978,1979,1980,1982,1988,2003,2004,2007,2012,2013,2023,2107,2110,2141,2144,2146,2147,2149,2152,2153,2155,2171,2174,2177,2179,2181,2206,2211,2224,2228,2242,2245,2246,2248,2273,2322,2331,2355,2359,2378,2385,2386,2387,2406,2411,2426,2429,2430,2438,2439,2501,2504,2505,2524,2527,2531,2533,2546,2547,2550,2552,2553,2566,2572,2583,2584,2587,2660,2661,2662,2663,2668,2669,2678,2698,2745,2748,2749,2784,2785,2831,2842,2882,2883,2974,2978,2981,3000,3005,3007,3034,3035,3038,3040,3044,3047,3052,3071,3073,3075,3078,3084,3087,3089,3096,3097,3100,3107,3152,3157,3159,3176,3177,3198,3200,3203,3205,3208,3210,3228,3231,3233,3234,3239,3243,3245,3252,3254,3255,3256,3264,3328,3330,3333,3360,3365,3374,3376,3379,3388,3394,3396,3443,3452,3455,3469,3471,3481,3486,3487,3489,3498,3499,3504,3561,3574,3582,3583,3594,3596,3647,3658,3665,3666,3678,3681,3731,3766,3777,3778,3829,12,82,83,91,102,105,226,228,229,232,233,253,289,294,326,436,469,479,508,512,520,526,545,589,611,624,651,658,672,679,776,778,779,784,790,806,807,809,837,850,875,878,881,961,1191,1201,1225,1233,1270,1279,1296,1360,1408,1429,1582,1589,1591,1593,1624,1626,1628,1629,1655,1657,1658,1664,1668,1669,1673,1689,1690,1717,1719,1808,1813,1846,1847,1850,1854,1857,1897,1918,1936,1961,1963,1966,1986,1987,1993,2002,2011,2027,2072,2073,2106,2113,2148,2156,2178,2208,2210,2230,2232,2233,2243,2253,2260,2263,2288,2289,2301,2330,2335,2354,2384,2388,2390,2391,2410,2422,2428,2442,2443,2445,2526,2528,2534,2554,2555,2557,2567,2574,2575,2582,2596,2641,2664,2700,2725,2744,2764,2779,2790,2838,2839,2840,2845,2852,2853,2884,2908,2950,2951,2955,2972,2977,2983,2984,2995,3002,3004,3010,3023,3077,3086,3098,3158,3163,3191,3202,3209,3217,3230,3238,3242,3244,3246,3262,3263,3304,3305,3309,3311,3327,3337,3362,3364,3367,3378,3439,3441,3467,3468,3470,3472,3473,3475,3480,3488,3501,3515,3518,3519,3558,3559,3560,3577,3586,3589,3591,3609,3645,3649,3656,3657,3663,3664,3668,3679,3715,3730,3771,3776,17,42,43,44,45,70,71,88,111,122,144,146,224,225,288,291,327,329,331,382,437,473,491,499,503,511,527,540,541,590,648,649,660,668,674,745,771,789,808,836,839,880,950,965,966,967,1127,1131,1152,1157,1161,1186,1190,1222,1231,1234,1256,1266,1268,1274,1281,1285,1292,1297,1312,1364,1411,1490,1491,1500,1501,1546,1548,1549,1550,1556,1559,1588,1597,1632,1633,1654,1663,1672,1676,1688,1716,1718,1738,1820,1821,1858,1859,1861,1862,1865,1896,1899,1901,1919,1920,1921,1934,1935,1960,1962,1989,1990,2022,2025,2026,2039,2069,2077,2115,2118,2119,2120,2140,2150,2151,2154,2157,2180,2185,2209,2212,2213,2226,2244,2258,2261,2262,2272,2292,2293,2319,2324,2326,2333,2389,2394,2440,2441,2444,2452,2503,2509,2523,2530,2535,2536,2556,2586,2638,2640,2658,2666,2667,2760,2767,2778,2798,2799,2830,2841,2844,2850,2868,2880,2891,2893,2958,2959,2980,2982,3003,3011,3014,3015,3022,3027,3046,3048,3053,3068,3074,3150,3151,3156,3160,3162,3179,3212,3213,3232,3289,3315,3335,3340,3341,3402,3403,3440,3442,3454,3459,3466,3500,3509,3564,3565,3588,3599,3633,3661,3722,3723,3737,3755,3764,3770,3803,3806,3810,3825,3830,16,23,68,87,90,103,112,231,254,255,279,354,364,367,498,501,502,510,513,535,588,591,606,607,609,650,666,667,678,680,701,760,761,770,874,964,1126,1130,1139,1146,1147,1156,1160,1187,1204,1205,1209,1249,1253,1257,1269,1278,1293,1313,1317,1345,1347,1428,1449,1451,1508,1551,1590,1594,1595,1596,1605,1631,1693,1715,1740,1741,1806,1809,1860,1863,1900,1969,1991,1992,2006,2038,2040,2067,2068,2076,2080,2085,2112,2116,2117,2182,2183,2184,2187,2217,2259,2296,2297,2325,2327,2328,2329,2332,2334,2338,2350,2364,2365,2392,2413,2414,2415,2431,2433,2474,2508,2532,2588,2595,2643,2646,2647,2659,2687,2701,2712,2713,2716,2717,2724,2756,2757,2772,2814,2823,2828,2834,2847,2848,2851,2869,2874,2881,2885,2886,2892,2899,2900,2923,2954,2957,2989,2993,2994,3006,3025,3026,3059,3061,3065,3072,3083,3106,3130,3131,3154,3190,3204,3216,3221,3288,3310,3313,3314,3332,3334,3336,3345,3347,3349,3351,3366,3423,3438,3444,3445,3457,3530,3544,3546,3562,3563,3576,3579,3604,3605,3607,3632,3635,3637,3646,3654,3655,3660,3677,3680,3713,3717,3720,3721,3724,3736,3738,3739,3774,3802,3807,3808,3811,3828,3841]
private def lengths : Array Nat := #[0,0,0,0,0,2,0,0,0,2,26,3,15,22,15,0,0,0,0,20,6,31,37,10,2,40,46,15,1,8,25,39,12,20,76,145,50,45,66,53,107,52,86,160,85,16,41,79,37,17,0,23,25,20,3,30,55,31,12,24,10,2,0,23,48,63,19,29,35,27,106,33,73,162,47,2,20,23,0,35,6,37,57,19,8,35,107,37,20,32,41,89,51,45,256,352,131,182,241,91,422,188,369,660,267,59,199,254,134,16,15,42,86,37,5,57,121,46,41,37,46,52,38,49,174,435,124,81,181,92,349,147,358,577,301,35,86,120,51,90,40,173,364,140,36,354,509,118,94,170,26,84,28,41,183,347,93,93,185,51,284,84,269,496,192,46,105,150,79,36,17,55,68,49,23,58,148,59,24,40,0,0,0,0,4,5,0,0,0,0,34,6,7,32,8,0,0,0,0,26,0,27,32,7,0,33,27,5,4,7,86,97,76,50,337,510,191,170,278,171,454,263,500,637,322,80,162,211,111,44,27,103,145,56,23,124,178,72,76,77,33,40,11,16,91,160,49,54,72,24,142,53,148,276,114,21,113,105,51,0,0,0,0,0,0,0,0,0,0,0,27,55,29,24,286,414,147,143,188,86,409,192,398,667,349,37,95,110,57,96,41,133,362,157,58,301,447,123,114,149,58,111,59,58,340,786,182,218,354,87,530,228,526,984,438,79,257,266,100,50,23,82,117,34,20,118,172,50,42,42,0,0,0,0,24,42,3,9,15,20,64,27,39,80,37,0,0,0,0,16,15,47,65,59,5,61,134,51,46,53,244,359,276,145,1276,2664,683,746,1036,359,1926,741,1704,3260,1273,178,631,983,368,67,56,241,412,192,57,393,791,247,254,320,58,43,30,51,257,292,96,102,190,95,381,176,298,552,265,23,56,84,45,88,60,186,316,180,39,217,343,166,173,198,96,158,79,55,322,552,218,176,259,79,352,199,398,619,327,62,172,310,178,21,14,73,74,34,12,86,145,76,60,79,42,75,35,32,151,283,97,78,146,47,272,154,209,417,205,0,57,75,63,78,44,143,194,138,30,245,353,107,150,135,59,81,27,77,264,499,146,122,186,137,430,179,302,657,232,53,175,205,67,45,23,57,153,63,10,87,263,65,43,78,23,18,5,16,77,121,52,37,42,48,133,48,114,220,138,15,57,36,13,28,8,56,35,21,2,69,132,24,22,31,32,27,18,22,71,186,60,69,129,26,156,82,125,336,130,46,108,91,36,29,0,34,72,1,1,63,77,15,3,15,0,0,0,0,21,46,2,10,13,11,45,39,38,51,34,0,0,0,0,23,8,42,77,44,4,61,133,35,46,25,185,182,150,106,541,1066,359,310,536,187,931,442,885,1350,553,146,418,468,245,61,47,160,184,108,35,172,355,123,115,127,31,43,21,47,197,265,88,83,154,85,257,143,252,479,185,40,54,62,26,67,50,148,265,93,36,199,255,142,86,79,124,250,132,112,480,1008,412,307,435,141,659,283,728,1371,659,150,351,511,301,25,16,76,116,66,15,90,205,88,121,96,66,84,50,73,350,653,319,277,277,160,695,338,612,1030,502,35,160,181,103,205,121,264,647,309,92,512,834,245,327,323,125,146,76,81,496,1046,195,254,355,176,798,310,842,825,507,109,289,355,127,57,18,139,227,86,26,219,313,85,120,122,0,0,0,0,10,20,0,0,0,0,38,7,9,32,12,0,0,0,0,16,5,26,50,27,0,19,41,18,14,28,86,176,72,63,458,826,239,234,377,180,704,365,695,1312,443,74,200,313,145,51,35,134,234,105,20,154,319,124,115,126,33,31,9,4,76,175,27,63,63,36,211,51,67,175,104,27,82,69,50,0,0,0,0,0,0,0,0,0,0,0,28,57,43,39,109,187,57,54,112,48,175,128,187,199,150,0,36,64,31,33,27,63,172,92,27,138,226,75,112,77,39,81,47,57,194,339,136,116,212,101,339,160,258,567,192,40,112,174,51,25,15,50,91,34,6,59,120,66,32,74,0,0,0,0,2,7,0,0,0,0,15,0,0,30,10,0,0,0,0,0,0,19,20,12,0,11,47,14,7,16,105,158,59,90,380,862,189,166,281,113,779,336,533,1122,528,54,253,365,237,66,34,124,175,86,35,176,410,119,161,160,30,33,13,19,53,110,43,48,62,54,85,65,75,194,93,0,46,45,34,42,24,75,189,87,21,144,196,54,62,95]
private def words : Array Nat := #[
0x1,
0x1,
0x1,
0x1,
0x1,
0x101fe,
0x1,
0x1,
0x1,
0x181fe,
0x204419bf0a933f9619bba637602a4fabb7d7a4fcf5546aded7a9a0d81befe,
0x101befe,
0x1aab346705c0ff2bb9e82c9a0d81fe7efe,
0x4c73264b595693ffdaed333d6ed334d577aed7a9bed0d81befe,
0x305c0df7f6bb5e82e06fbfa9a0d81befe,
0x1,
0x1,
0x1,
0x1,
0x2716af642b157cfb3c2d9a03ad96ba6f9f6785b34075b2d,
0x3aee6a85db55b2d,
0x1720e288461c1598ff90773547dadb199443bdb42bbf6aafb07667b9b673582c075b2d,
0x5c8049426c427ad9e6d6dad9838798cafa769a0bcd3de66d9f3b927df3e57d3b4ef3dcdb30e2f63582c075b2d,
0x1627ea71edab5ec6a85db55b2d,
0x75b2d,
0xb0e97ec065fd3681ad770580eb65a1403ad96f5b6b7ad157cd3de67d9cd60b01d6cb5d37cd3d96799f673582c075b2d,
0x46a336189c034896089b014c3405301a1a57615b5890a5c60d6c682971ad8d6e75b1aeb6d6f5a2a15b4d732cfb39a9b55b2d,
0x1d7739576b9e27ebbf6577aef0b0e82e075b2d,
0x32d,
0xeb05685d331a9b55b2d,
0x1fad2fa86e90361b9906a929016bd8d1ec6c36075b2dfac36075b2d,
0x5490a0df43da579dc3c0ec2344d02018ba6ed5ef3daf53526b5aa0d060778deec6c36075b2dfac36075b2d,
0x3d01aaefbbda6b3d4d069b55b2d,
0x75bad06fa5ed6e35ebadeec6bd75b0d81d6836075b2d,
0x302d9996c222ce67f30b32def66725667f0ba1adea35fa8db995450c59dccaa26f447e5fbb8944584c494e329b3b12865ff625664b399cafa86a158ab389d1364eb3525627bb216cd2687216cd26836075b2d,
0xf46abbba22312f15760ec4510f409977c7ca244b074a81d17c44b16bb576c40ed8b5da255ddabd5da27134003fe0214d86dabc1db1030092217a5776722772fc0ce2ece5c96688b80250f7703495a6725912c1bf4c5dd443d45d1caee4a86834b394b962725cbe40625cb100c07eae41a003005c9c7d14e3e8a13cae88000cfd4200cfdce7489501e535b2e76b6d6cb9c135cc738f639ae659e67351ec6bd68b01befe,
0x837b83bd81a0c1df43df4c5f5dc0d44598683517b7d7b7d3138654f15a27c7b5e4ce041b39e8bb6bf5b79a5cf1ec7beb99c7b1efab47efe,
0xabb06ebb9ae4b62406a96901b95540d0e11e14be9481b12fdc7d3d54bebf5a12838d1f01ecc3b283a07e9eafd45f47efe,
0x72bb90bbb86bbb48f29771a75d80905778542abb8106d774df1020c9514a5a40c95ddf4a5c213ee71dc3da494aec42550528ae1e01bc0194a2b83a78d061efac348b81befe,
0x41aaed690a6915abb9a4560d0dfd6798ac7b9a912f5168d7e71e73cc563dcd4897a8b46ba71ed339aaf5d40b5e81c6c08f636068bfac0d16fd45b47efe,
0xebb8242837c3086b282a1c0ca84148320ada795ed364a4ff2bda404500700d4670e1e7079e89a1bc79e95514378f3f00344b01e04b0102d2a1698dd44886d17c163410987b354cac9ab420a2a841213884e004817fe8aa3078a1c08a42848f66a915dbb3519039c0740fd3d46afd45f47efe,
0x1576f1aa900d215df60e6ab3bd944347a6804400fd7b48f61ce41045b8484587037b7d037d077b6b3a474fbb1b45c0df7f7d68b81befe,
0xa85ce2d204c06103b156aedb3fafaf2e003b576d9fe13e0d9fe1306f16e296bb9c7e63ebe9e71094f7ff8b2f0240d5409fd45164470d204e2a28194a1b2348135023ea13d37f84e88442723861785545715da6b8d12c083516f57e6ce6a45b47efe,
0x28de10a24c51198706e16eb31efda7a0d98f7ed184a438527c1a8d0ca34949f06de5fb400df08d0c85004a4504698e85aca0b2a50063c1ba16b10cf73331e471405218faef0b9e8573d1edcee5cd6622c1cabb4f44aa9c6bb71aee1bb39ec52940908d5816f4f7b2aec73a403b300b1435779e892bba2b6602ed9cef1837d36941aced922e1392da759c13a2c02970aaa691c2f20556b3f750ee8145eed6722b3bdc78f087af8aa1e0e1cfbbea45b47efe,
0x1ff6d823fdabbfcdc5cdc3d7f5d9b6e7b1b41547f5af5504e2b5c72c11a47661aa3f4651f5a5221beb4a4433dbfb334b4a48d0c8ca535c5f5a551fad035e418f3f40c791c8e6d3eccd3a6f9d739974b69be65ef736cc6a75eec6bd68b81befe,
0x55dc341be97b1bdd8d7ac0d16fd45f47efe,
0x61bb291c8a5036452bc3f0fa5fea5bdd4a441be3ebc034cba5fa441b0d7065f5dce2c92bda0419eb45bf347efe,
0x128dcbc2acff0f45c4e7e94485c8db78c85123e23d95ddf11eee06f08dbee78d92520bc2eee78d9255e3e037dbc236d00f773c4781bf141f178a54e729286dfc7ba47d030374636f1b0df60e1eeefac348b81befe,
0x41b23c727c7241ae07351c97039a8e4835e2e240e60dc9e4bd7d9ea1df59ce07e9fb9b45f47efe,
0x3fdd90ac563da67355ea2dd38f699cd57a8b7efe,
0x1,
0xabbbc92d77a9868dbd68ada71edd9aa99cd40b9e46bd6068b7efe,
0x157779bc5766c80da4862a94055d4a6648f2a95ec6bd7da068b7efe,
0x325aee075a8d36365ea2c071b4580df7f7d68b01befe,
0x68b7efe,
0x4bd6cff7b347fa346960fe9a58616dbd8bd8d4f315365ea68371b4d06eb6075b2d,
0x4e82893a093490ab8f86aed7292c0682986824983e9292d3c2f3b761aae6842d9a4d069b42a7928d2656ddc56ddabb34ddbd9aa99b7b42d9a4d069b55b2d,
0xdd6ea15d5d185dd7d557685c2b5580530b663678ffe6c9fa27e13e2b6c355e26834075b2d,
0x10a365ea68371b4d06eb6075b2d,
0x239c957655577c4fd774d36ab42868d97b1b0d36ab65bf5869b55b2d,
0x203ad5776cc2f85b34075b2d,
0x37d2d,
0x1,
0x432cd1901f6d6cb75dfbb01c2c059bed2dd6e17ed3582c075b2d,
0x5a00e13481d163b0c742ab41a018ce80ce1517e18026c6c8ce8d019028ce862f0dd8cbaec85d9b0b47625f65773582e075b2d,
0x718982af94ccc19d03519c6e8f9d0883289c2e919d14da1a0642ac402f66e0432cdac15a2d6623025b374d44c4892adbb34d5392bb2176d5a5761cadeadb66a85db55b2d,
0x126dd6553668ed8ed695d9b55a1ee85dd9331a9b55b2d,
0x2043da14a55d0037caed9b4da5695521754e68075b8580eb75dc663582c075b2d,
0x1eed6aad85eb3741eb58b36d2cda3b327cf3ad7e3f22a6dceb5f8fc8a9d7b76af6aefab5ec6b85db55b2d,
0x668c589222ec4b56a9985b2b6db4c69a16ad9ab6b0bebb42e6a85db55b2d,
0x3b434f30ec54b8d3ca8819544ab018a0d4403351a05460cb01cb9476310b46eff050a8d32133265a096d454d4992ac1408215860d4630531030faa86b62a86b4863b42e143a9a9aa090e74d06a4cb3547ab63a628c9633664cb32645366a612e3b34f1376617cf61cc2f9ec6b85b34075b2d,
0x2629bd5f618dd661d59d7abfb7a558f63a6da69acb19d6d2176d66576adeadb66a85db55b2d,
0x7a7574eae9d4156955add395f5bfb4cae9908e9a6b2e49663dcb657acd04ac5251023584b4415928976b35d505444968a884a5ac03aaa21125aa727e03dae2ed0944495d985d5d8775585c6b85db55b2d,
0x47983b0b1f076163a2e0ec2c78163aa98fc188e0c451180051fec1d140a8ffeb7f39f5560820114422008a2c0c2f1c24afb409de7e83068cd9cfc1c1c00aa6d8ca986c70086c7019840021b1b3510021b1a65a15553351084c8c5b3b1b075454420182a80c5b1886a4cec65545b1ac7558045158304183d27db2c1834cf0655818321631de066aad8c46bbb2d77acd5696ad8f6348299b5bb5773cf6ded5edb9d20a66d6ed5ddb7b57bcf63582c075b2d,
0x7a58af58151860f83af57171fde97abd5ecf0a77db561a6b4a70214c0c57bdecdbc8295ac882fb41ee85dd9995d9b7331a9b55b2d,
0x1befe,
0x1b22698e63ae7a2c5b5cec2f9ef5a0b268379b3d45b47efe,
0x1b18c29c6e49334d8d63c6d6c94d8f679b6635a68368b01befe,
0x1,
0xcfdc133f72a1fbd89fb981fbd83ef33282c9a0d810ad162da2cd3617cf7059341bcd5e82c9a0de6f47efe,
0x5a5348b01befe,
0xc9326c6b6b10f2312561cb68c6b10f292b0c9926b7d6dad8562b69be6b996799cd5bdc368b01befe,
0x35528cc2f1d83160dd98eb3266231a8ec1850117028b22c0136333b4079f3e53e34022e8bbcea81d4d40129d033bbc577bcfbcfd98d5bdcf235eb0d3e16f47efe,
0x4abc4f721a2aebbaab4577aee333cc6b059348b01befe,
0xcd50b669348b01befe,
0x6c68c6a8e5a45930d18a1c5420a9371718dbd3acc562d7bcf7b9b67a9cf2369a0d3e16f47efe,
0x908074400433c0433ec28bc33f46e00c63ad1b852f8d82c6d14b9080d47101ade2f5ae1435a302e34c0b963c5ce3c4fe6f170adcb0b8c306e30f17c0c370c0d585ca8ce2519b056e35056e6828ee2aee98db5df9301ab015a18054d5bde54e2cd95362ad97dd873e699cd5bdaf4368b81befe,
0x743461aed8740a2ab00a362a9b1575d8553726e3e96fe18f057ea4ffcbfdc7e13f79cbdee6d98d5bdc368b01befe,
0x24c1560c5164d8c2da2f9abd4d06e369a0de6f47efe,
0x103766d5d996c3057665b014c1a6bbe6b06566e6d76aef5dbb3e6798d50b669348b81befe,
0x281d91ab1c0231f3b1f563c0f27636d2269e5b1b53749dbba9ad13c347c07d879d838fb7b9a037dfced191d,
0x261a33b394e75a75ef0eb5cdb0eb5cdb1f1068c31068de39536191b3d3c20319086cf5d9a339b641a59e935da73783afe9029271bb4e26de2e673f550a54b6d24e40edf4a5f5452845faf171a531bf581fe768b607f9db323afdfced991d,
0x13ed6f2769cae6a301dda72a491c8ce7492339d252c883247489be56c8c6c786d4d26db345d8aa6c8d6c7c7c1dfc99cd7bb1a03ed191d,
0x6a27de2b229f97a4b954e1d9c29383e76a6fd43495b6d495b7d5b5351bea9ae1d8fadbfb1a031ec38071a03ed191d,
0x4c2592d75c984b306c898de6be12e55beb9f106c2a78f393c771e0b28df459f081916e015170bf0890340c88a012e4c285395c8bc607132fe49c89f927b6437e103026299caecafc506b6927127fcb65c2933c207c9de996c538b24e29ef6a18649cc324ed95249d83f7b993a6bdbd309442db8acb61878a16d8bd951ec377b3bdf07c61277edeee78f19afcce5af24eae9f2e093f7b24f9aeded41272d7ef571daaa8b03766f770477a81d658903c0ddab354c54554b82d3ec0d8b03ac815b6761b2bf10346acb62e017140919d98ad90ce1c43233b7e5521bca0b7d85ae9182c2ded38109552d3f9e0d25ae16fa2e20b22060ac3236b7d78115922fa12a23652c8da1021c656d758eb5bd314eddfb6d5aa998d5eb059361a7c6d56cb73a1d,
0x7ca0ddbb377f1b76f1186efc5bba132a3fbe0de58a3fbe0dfe32c84f137686fd26ec860437846ed08dda1b762274f8b6762278e6bd67d3eefedbfd7c76de86dbba4b5dc04708c37a7c03bf8a1efe4db1663f74fa633ff141df26dd28afb6ee3c819d8b26f8a5845e2b395e43e1bbd2cbc377a62ae62419c8ad818b5d19b27cc555596cdb087ce8be55113e55510862de647cd9709a16e8ba359a47d8d85be8be3138aa10c8fae78107d26f29b2b9e046fb54e3a22365f851bdb232feabe51bcbdf68fe8de51ec7e8b8027b6a23e937943efb1e7df63b876067fc762268139fa05f8f32a516f1402719f8fbae5115e4ee336823d3bed013ba5c746da9dff1e72ecc4e97cf095d1f0f9f4e35bd34dffdf5c01399380f158dd1651f66bc65239b7a270ff067c88fb74779b211ac9f07ae0227d0dac220043f2883a7c38f1802a435b700081e0ac08cffe3dbc03be9a03ba22c4f87cc4f9896cc0e88461800708462c0aae132378f6260094f911e8c46ab198822f8a980e10713746334482ec544a9865530cfb40ac63c25fa12cd7dbb9fbf93a1d,
0x146a833e28d0325e1af78a378de01dd724ffcaf26f6b25f11f8b92f76ca11f1f0fc6191be21efc519c43084686f0857c6b78d6ca789f511f1f3c58bd1f8e56f3c5292a298af8f1f230d1bc3ac202a94e1f8bc78687ad40c330c2a0dc55cb150a72f1e2fd07be1417f6caf0e3c250f316548a2bc6cb14b9e884773864c440aa76ddd8d0e4ce6a3c99cd479fbf93a1d,
0x6e361b8ed386dae33075be38471811e75bba61cf14b16ff68eeb9e1879d67811fdd71e0f973dde3bdf96bb1673c5b0a964de47b44f1f1dd9c433ba7d61775e803f748bddf1bd54e09b4d3ede26bba447c5efb93ec27d2ac9ab4e7d2ac9a4ef7adf1dc4ab2f7e55ad3ef114fa211b2ae9c5bfd9371bc8d952acbdf22707d3eff5b7e0f556d446d7b840f256b1b723d8ae3b879c08ca7c7bd7c99d08de3ef0214b7be8f9c2508267155ad949415464e0875b511ace07bc772d7582bb5f4c53f66af663502deb4de6d176d56cb73a1d,
0x11e420a9f54de8101b770c3906fa5d090dbfb183886c7284c29ac94443941087305040e860738384070aa3023ae7fd60ace6e7f3ec25cfe442023d51f6b6500ee7f221ccf7197910e500aeb40db2e77908720480e008e4e740ebff5eeff4ba41d7e0573036d39015cdb00ce6b0e74bfdb81221cca267a1bae7417fa5f3de70ca82f964e0e4e6f65251874f4f13d3c62c651b28700441627b027c035882f889cc25ceb789d706f00e1143080af551b592a702a383c15d6837ad15ad54ed85dd94e08b59282ab940f0b2bc4e7592b29c0844c88d3ad21f83033f84a025a79378d140ed2b23dbf003c240feaabc7db0648eaae9f9fdab9d5dea77ceaef53417f66ab0bf66355e82c9b6d56cb53a1d,
0x1a97bb1f54715bd51d4bed878f8a32d7d18b5f460ade76a8c8b822b718461f05191c309e3510ad15a8c28ac2bb784f1f085761fc2b6ab84571419629106418883325ee3e22c2128f610964bddc5628970bab187a85f1ad554d7905e6b8d81fe4e875fbf93a1d,
0x94610f52b8347b6694fbc0ca8e619410c3abadb6a3f35f35d9231d9635196bb26e25af7192b628dc7871a8ff0c93288f752d792b292b6f1050d6de2090a2b7b51fbc68f5896be1bea3febfee1dc0486a1e1c1a3e278b76f1ed34bc47b107a2e41e9ba8f917e01045f86a3ed8b5d1a62856e08d6d4283bb4851c9ef3b2891e06562abe0ab2665ba5baf3e7c3145628ac4cc819bc8542c9c195018a21943846ac2ce669a518959591352deebec8424f1af3f75f64278e44269a86fcedfcf7f6048db3ef111b808e1a0ad871d8231c88eeddb67be7bf0a7db5723577c136cf1ce752bbeecaefc255df6a1c82588fb800212d442084ba8c12b1a979c6a04d4bddba8e70c9e706d997a685976b1c58f6b056b178e72b071e3a8dd2f1ce590e323f5839dafea91fd4796193ea3d421be0df001de0d22800e5752e417be22fc37bcfeefff117e1bde7fcad47f08ae14d1b726fc7aac3f54dbd0ffe7562a28414842e6fd7a51bc1f73419d3648d210a08fbc5950827104b116b53a60bc5016a858f50679ab1502dfe4d8226a17b137a304a1070250a9b228746a50e8ca816a3433b0b423e68b7281274f11a5356b3c66ad6611a3282a26865e8334d88ca87b58aa9b75190cbd367e36abdf5b5fabaf6cf7f44c82fed9efb31aaf7d49bcd01d6cb73a1d,
0x2d9d1fd7082f0ea3d6279d47bfbfb3a8f7f7f9384e0b1511505050cb128a384876b682e1206d9498f11d78d7f2dd38b7ff6d50474631b1436236f64bc5315d9d1c83ec97e7bb5127fc97b264dc4ffc1bfba46dd2df51e76ff54dbfcbce525ed950ecb1b6766c826abd7d25eb176a8db36cd9826c9468c7ce2a3acf66f0541be9ab6540f9b2d4221bc488250a162a22a0aabab0521c4178468690211b5a4755c48ea58a328d60ab562b59abadd56ac1780af00ec7705c16b404147ad51d55465528c2bd5d652f55333ce6abc4d01d6cb53a1d,
0x32ac26e4ebe2d21811b2f8f51db1e4cc049dab9749277b4dabed0538eb52d4aa5da6eba508be3ed315276ab2d9429c795ed9ac926eb2af582818a2f19e5c655ceb9e6b2c2e24255ceb9e6b3c48d21410e1822a85e4924853bcb01c76c5e1c1d2c5dc9568dac15956a521b3234ab2d906d6069b79f483500b6604073bff8d61277d246b974ee4eed572e95dcb86512ac48f9c341ee5e300b974ae048380cfb02022af4af8945247a559f3e3a3231358b3ee94ab24ee434062cab9f74892f8e5518038ac51911e95d73f827f2ac13f014ef9568173b88173c5269b113923296f48de406ca59f5e612f42f414dd22686bef3489b11f4a23e9207c7de64cfb797bfd53e4e7dfbcb4e8255a84121f1d048956a255995973baa707ff3eff40d47cd1157d7339410c80fa73e4e5792d3c8a7fa1271e425c0808974ac054192854d469608612fa71e104091c2470d212e08389b386f89780abea5b643848188dfa343434e5ca4694faa9ae232a6d5f4e2b2b98391fd5e382a6d4a9a94fb72d05d53a2227aa6a089ea9f66a9a4bfc4890775672b98aab3eb3ff39f3b73c55aa9ef339a8f63606fbf93a1d,
0x403940bd6ece2f5ed549cb6b0984e900c4709d57119476c7de023fadedee144e38046c44afaae14511f828d091a191a18c2e22380acac551c7aa964aa38f5520ea320f45d49c83d17a0cb2200146119f1b1523233ebe0dc6300489292e92e520dd25f8925c4a0df25e0dcddc1b808132d5de4ad8f399a8df5f51bebedd9bbda637f56fc95e4ddd50c6622018dd9412f0c453c231bb76fad2a90d6ec2de4d28d70f1fe8a2969546e083138f078f78f6928e8b823553fba4cc34d55112692c599523c7a4d46d2f32b13d2cd50c3c79978ea4a578e2188f1c2b6555647c51854b2ddd57832a8ca32c376586432ca23ebedd995627b33c6f124619560c985822b2aadab2cb7b3d32bd621db4969daaeda9ff157faa2afdebe2f26e1ac52aae8d3dbd6e12ce8efd8db08f46c508f47648384979e9f52704012421b6587c2318fb02cbb241c2fdf41c0fb81f63703e8642a4c01240b4ef1932d3d53171ba31b715a4e11d2742e8c8df8dbe1c555a4e25e2a5026f17b5e82338e28a99718935084b80cde71a4f30645693fa61a23e0a4e25e901a4fe90132f64f4e9808de349e65cf880060f810a65d1800499700108293e938c08a4e4149c20abe4cfc4d274e99022b7925f49c640721fcbbc277045f79fd25d25c35e49fccbcb0746e17c478ee17a3273073e4ede8e464e86a89853b49f928d034dccbef0c09c1e5c92a05212630701c093116bf1fc9b49e06af9e989abc93a4ebd49a492735fd30ac636dfe095ae27fe2db7fce713fc26284baaf1ad600f64656fbf789ff9dc937ef805619e39c990919726642afd94476c6411d90466449e2b678c235cfe0978f8865f11f769ffc9209a0ecec2d3eff90fcfbff727389fc13f5c04fc6285807823cb70285e86476ddc4285e2ac87807f0b4f9438321e0131b281cd713181dc2d8606e08d59e699365070c0d9b216c0f1202398b8ac9071c292d91b711f801038b070a4a0b897010e2127f23127e4b96c0192098eb399405cc47acee1448d6792c8f121448e692e97d394d396b5edb31aa3606fbfb3a1d,
0x4b3daff87de3eb71aa0c0c23f3c513101033c44011477887af111b931718a6786ab717045465e94732a3aaed7e376cec6cf77dc6f290907bc6ec8fffb1977d7c49c6f523feefee6f38dce37fc5c3c3e8a19a4d9fec9809a2e2fb9d8d9c26432e4523294b04c0feace3b38447ece08cb1d2ff60a2962d9a50511eebfea5fef03b7fb5f880519fdacb5fffe30df17076ff6386cc8c85f70d9fe80ee2e00fa605d3b9c3b22b80bbfc22843eae22f563e1a32926ece0e1b229b1a9711b48f947046866a468a3c3e50b825e92f7d278d15cdca4aa6793edb3b1d396fbb845646e96c32e03ce3b3c77291bab8d9dda5b8214b8771959755a23d14e247370e68ae06550a9a0bbd2a6224777890e14747e109ea4f9e7ee732b9453bcd33dce6a8d81d6cb53a1d,
0xd351be8ca18cba91a41e1f23486ab248b8eeb268f8d6f0a219abea4355b195b7d35347d3c6d626cab962ae5d68ab95531aca6a98d7bb1b4d01d6cb53a1d,
0x6614706eb812730893ea7c37b91c0d22f1c93b7b91927e57d5bd5dfc1fe309380f7bc9c8d479391469cb7b9186707c8c919cb8f1bd60f127cd748e4623f8ef5727c4c32f71e399dbd0b7d2f7032f7191c93c9b067de127cb726fd5ff07fbefeed0c7d39ef55d9cec745fb6d77bdd77789aa2febaaea4745fa8d7339c89467c8d232b0acbb17291a8ddb8aed06fe923ac44948d23b2cb0ad92215910c6d81ffd48de2aa83e8ca37342a3c19c616a07a99293681c973723e1c645221d0ce05b19320cb7a19437651932f0e20da35b0f780a8f38a8ed91bac157af3406fbf37af3406fbfb3a1d,
0x17ce2c4b7c46e8ef4850a09df2348e8def92d772fec6daaf30128c045236e41f28404de4c8de7cf179c9f083a3de7ca3785b9226f45524d1b7c9e8fe3f8a37c9be2f53c59498655064c9951fe798a8d21f24595347a9ac5a37af2814d1bd78c90193a2be9dfa346f54f6be8ea6798a04e16d7af3a3f8fccf3d6494bca9617ea68def921723d39765cbb5b3b0f28ee1eee90b2fdb48207e4dfac9cfeb0f3b5b6b776b28a3785ba8fe1591ddada9e675cd95e1f7542dd47feace6a3ff568df21ab22f272b6c03fd72555b601ff51f47ad46f9362964f5a8df26c5281c3e78e2dc7244be4f53d13264ef0c3e4ef1414779ac82f1414629bc51202a83582b78a393148f38b26a995db54f4764f1ddb327e7e279f3b73e339453a174ccf39acf2369b6d56cb53a1d,
0x13e70ecc99dbf0de11bc435b00e13fbe8ce0f92df6cedccf32e67b33f99f2393b28d7d99f92f06de3b7c9a0392fb201c979dbe647de21aa3d6f051a3135c597266492ff151b876716ce2d8a386f0e1daa3d49dbfc9b23ea8f599346e4ca3eade28b232e0a9f654e0be4f64519356a3d6e4ca30ac5327650415ec28dd9b2d9daf35acbedfcbfa8f5905d53af7d9c55ab79f76369b6d56cb53a1d,
0x661c67eeced7b9b713d73d05bd60ba6db73a1d,
0xaf3b156793a6c1da6a743b45a77f93a1d,
0x33aedaf25a02b2e4ab2c8343b5e0d3b68bcd082aab9bc1a8cf4555c566d9cd4ab85b349b0d169166d56cb53a1d,
0x164cc056ece5240349f3ac23c07664cb5b5b4968724ecad7861db3b6864e8400271e51db43d0f400d27dbbda1a3ad0c6b44e3ddaa492b201c7ce3d92519379255104e3f0b06a0292455377f51a2ae89e6ce6b3c8d7ad361bbc6d56cb73a1d,
0x4e864c5e99253c7435559e64e89ead75592d1255aeb5e170d1ace726a750a1d2a9f1b2f637f93a1d,
0x77b3b1d191d,
0x2b9a0c35ec9398649db06973b3439113fd9a368eb69cddfa3d12f9da76075e8ff479d113fe8ffcbe585df3e8ffe75e7c27a13ed32aa1b227c3985e6bd9cd57a0b06db55b2d991d,
0x6b1680405c9a2c1ad1b558753474895a2c709d22568b1c274896015b458b8345834c17319fdcf173973777149b96ed6828eb12426984d24397c0b48920c08685a2009997ef901b949960a00499a00c34113e499ccb6a61a45e04e484dab69c909ac313a0e81389d1b47414e9a1649fb9a25f3acad1574f73ecc6abcf501fe991d,
0x2f2d49ec149ee1c87571b0b9693f692226c274eca4fdce4daa1b1278f3a13ef33ce8bd6d47abce78b3cce796a59e673cf528f5fe191d,
0x3a2ab42aa75b47519851142dfd868a285bf9bb4990e9eb917ab3ccf73ece6abcf526c348bd6cb66476075b2d991d,
0x5087291f0a1a42d88e02749f434246075906828ab0a6ed86b412ec9c8549b475930bf581fe991d,
0x524a5a29103146bb5993f6bd1fd4ddaff9986b4193f17b5e462e4969a4db189afc6d8c4de84dae26ff375341b037ded191d,
0x10a8eb669eae9ea2b74a4435ef6b94a5dbe48105739137b633c64149de1352755d149917198963bda5abaab1ed3bd985ebb0bb6ab65aed991d,
0x16e94d168a1572d622d44a3515e0cd37f7b0878cc594bb6bbda4dcdde62c08b607785b037dfced991d,
0x2c544ccdd5aeb5b6b96bb59839dacdacc4c5ed4479f663568ff067db5c6984e8dc69ea669cf74f6c346474d39e293c0d68fded191d,
0x30af85b80ff83e9ebac96ba1bfcd60afe2422c8cc90090de466fcd65c494c1528ed66bf2733b25a6b6e4966bf6b35fb59af49d1a2e585c3106c0a33f9b886c95a4aa916240a0df7a1ef68e35e61c1ff2d7117ce5f7a1bd6a8864697b23857082b06ca23486e79990dd469a788383686f23d06514d6ed5361efd135555e1a76d88cb1017bbcb5c93f77cd317e3b743174527194b7a2cd8640bf033a12dc07c2feb36197ed1f94462c51017e4b77af89b263248c9a77ccd53bdb7bef7d1fbdadd323b83ed991d,
0x1217a261921783b815085e85090ab3b49450089e4d68172fbe4870c916044e3245384085e8442f660ca0d97d150f217b306606cbd43c05e4643321e182651419948d06fad3dadc1e860481d1d11574f4f5817ba21000d10a87b1514f5060355e82963fbfba200835e9e44cb5a344dd3fbe54713b5804ba835335b69b2318b1962856605433a17dfb2e31123519d1ac53244522a76dff3119e0ade447123419088575b460f2a0e3351f3a241ff4b4814d4ff2dc4cb7bdd7bfb5833506a5b19757d0506807454812034ed20aadda53727a0de4389662cdf33eab9ea906fb966d7115d35fb8b983ffbe8c4574d7fe7f99bb1d10b6e44ef54f195169e53ed43e6bec1d5ebf300eb3fdc2b033ec3215019f619e2d39f019f7b502023ec9df99f05fd36023ecc3698c3ee7dc6679ff8908aa6d22f21be9b819280b929b7281726caab40cf4aae1bc66d9aa80c0b4bfa6f96bd574d86555b17d28af00c60d0edf24480b06082240717db618a1990fc54480768d6f48762a243321e071765f4d80b93bc64062407f393ba1b2773a3aa779a7c044e368de0c9355633b54ee751944e8dac696376c486e5833a09804665a02268bdac4d16f9b403195a8bb77028bb764d06f6a33448d554e833a23332fc79f89fbce44fee73a4995b4dcb299bb0eaf65d5ef3db66356e82c1b4580eb65aed991d,
0x8558af5c2a035af5e8926b0558b4b8003c380da7c00f16d2de84b7a1f0cdeab81455ccc11a25bf2ff2fffe739d4f2ebef5fadfb375f7f46ab99e8d55babb4ba6814599d2ecdf43e673e87cce7d15ccc35baddb0188b9dda59a944d1f3b259c47f4ce728c54c9311f9cf44d368b9e33a266a6a2c8f2e8822d4b9eaad19b39e4b923366d566b059341b037ded191d,
0x13c02d629dee155f7a40cd4d6ef7d68c84a9522530488d81227e50665e49b263e68ff7bf6afb51353026e6631a0d3d4ff00ac37534f1e133363570d6896810d337e6f580296b3631a6cdded237bef7d1fbdadd83ed991d,
0x19efc9ca9b55272ab4c6c5070700bf0a1f3cf9f50bb5833802b9cfeea066336642a9d2e93b9f9c197f71909c0697a999832faf660cd859833a23313b9e9ec660dc70b3a5430ee14aacac0912cdc5556832296a0c8ba56340895d34112b5889925889a0d2b70d0ad9385848d22b537ac8f9ceede98086026697ab7076a43191da638577b7246662aadd8233ae5631c2c374b4518e9c0c2f2b689e568ce83d0dd79cf57573700e36f43bc27a13f79c89f29ea69c5edb31ad361a037dfced991d,
0x854c53555e38cb36b066a322ef1ed46445eabd1a05665a0730eb08bed054ab5b03f83e512992658cb5c7fe28a4b0c065cf7f4e3cf7f4d7f1f640ac8552d607c91818a862c14e812ddaf5869f57ab3300a816e42d9b026ee1a5d03f526c36065aed191d,
0xa40ab36484d3240ae43220cdf8099c75604021200702a84550e038c3f2719baa2870120409a6397fc66021c848518bfb4f06fe7bd77bb4efb4f06fe7bd7447b4f06fe7bd74e570258351d6d1d05000a20d36361a1ac6150a30f8b1b00a58ec4068c02806404d3bd84cb43f4cf1ec762013bce283e72edd800932186f1ce6448395ae395afd163b0f1f469615df68c9b176ebdffc9109ca075d4b1f56cd24aefb756162bbef1d333572676ac16242ae9d4d1a167e24d0d7df5c047499026e2a02b2aef09d19043fc9eddac86f8d7defe8bf6b8dc23fd55fa9bfbe0dc0bedd0dff8eda6667b776b5631882a04303dbb741bdd5f7bff6edd83a9630199edfedc860276adf6ed5047dd4f6ff6f2c9af59de0260093e6cef565b215f8b4842d301306ed95ad0d0858f8d37d7ba668c358ff307e686b5405bcb76f34c59d2318242984d305a30dd5fe3cc3de8eb57fa1cd7004d0c96213a9ad215030cc3d0e87034d3812dd10c18b06139ba2048812c4779638ddd88e34e3addee6d98d67a9a0de8fc83ed991d,
0x1fca6aa4284b321089e4210097abaa648b16a48649195ffab40e859358cb6342487afa9ab204e57eaa0ead62cc629a8337ab82f56620dfc46d7538379d7e47ecea706f3afc8f40244a6fb7a5d4798bf817d515be2a05f553af0881e9843b7b33da9d57b20bb1b2bac1ebeaecaedd755de82f0e7af75b7147eafb2a3dd7d87aca3f56d451d57d5fab75751cc7bc626318e631600ceb3b1b389add9bb8ccbbbdd361b4580eb65aed991d,
0x290a8ddf98da9566368e969f83012adf1e55f3bbe3debb54ab32e7760e06468d178ecaf5ccb8312c01049d02ad0c1318c6c9d4d193ad924ba64ea92924815bb692abac7519d564aae5bbd792aabdf8852778eedb2bda926478fab59a82bac52edddb12c75fa89ddc39d61a77a97d86a995ed19580408c01b2be8a4f72da32b78ef226465713004e568079f52fc1de20c17880254bb4656254511f1e8dd5df8dcc3a5398746eaefc6e61d29d7bfea9e4308965ad1560230e054e935a03b1cad35f6630c129e43aa7e566379e52fad7c584a8b882898c0b717062cc0c30e2b1e5de0a307cc049805494b72532e056f24fea64679f54b9f094958417b2bc610f889a538ccaffd8864aead2cd2fdabecaff89a53bc78d1969e6b2b5bb38fff1fcebdabfda3111e3331939ded18a3b11e75ed5fdab98c9cef68c560f0005306639dd5ac552e514408c4c173854e11288200e57c183158c96126e512e3134309960cc687c56ed0998f372aa5544992a62a2da62a20aa7767ff6ba6ff79d6679f6635f4ef3accf3ecc6acd6ee0b6e82c1b037dfced191d,
0x57358a843b4bfb49ac15a862fad4d2dc851a40aeb293b072dd8f198094f2075ed8f83d8c2207a8cc4303babf294dc1abbf69577c4b8826333533e9a8131315be42bbfac8533075607e21ca78de0dcd32b7e418c19434825a5c1221e07fc6f06e699090140908a0830665aca5905145822a8b004e0e2608810244d4dfdf06eb91554f5c04147a84f440fd5ad8afad710f4b953a146aa9d491e076ac0e994cf554ea4ca46c1a461560da98db524bcc48c6555d75246f4c6eaa918cc648dab836054523360da983530e0ebb5b49d83aa9460996ac881f63988e3e93bc7ad19ef30de0aea2981e62d4d5d492a21be07e93160e20c5e373718bc6e6e3198ddba8f19478eedab333c79d54f06f22a46722123198d54f345e513dd1a306911630913a2c7b1ec61422a8c35630c434d8d636823a186baf557dfb92fa673e411153c55570111155fc088455614418f636e603181c1ef3e45908ab889bb39eb1b8779f88b1d14272442a22989f4abd6b82520c42b6398b0761c57d84a9632a417b87630ae0c030631c57857070263996103b07c18c73320cfd7d49f9832c59c78eaac532cc781f83c981e6348c1cc0a1d7d8e2641c18c62c61103845a44786c6318c6b1b0887c31a4d8cc214619931a8c0e14d223a8c8d2a48e0fa6071811a2079981e20c0831038c697e07e1b1b07b1c51f64bdc783dcdc18e497228e381e28e371dc38f0de64ccc0f11d2704bc75560627481fcdbefa1af88c464bbe86bd03ef693825e3315474311009da98c463198c0ded17c23bb759189d4c40366637ac81f8031ed7c181bfeb4c75b6b582a81b07bec098d657349f71e35275cd2718c078e059da66edcc400c600080814c88d4f5becd0d318f1a33aeaae35b8d35ea6e369a0d3e6983ed991d,
0x3b594ffe68d468ed3467ba9a8224d66aa6fc6afcaaa4fc6091d5cf0559b5bd5b504d8faa9a33d8da8a14a8fafaf4b5faacf54ead8f5983344e0f71839e756c1b05ef5761df5fc184fb7adf6c65e9aa9a3f6da33dd3f8aa21466aa60ca08a6ff76183a6db75cfdf5f06e71fd998537072d0953fa24b795ca445cb0237065504e8edc8c4b1b8b95ddaf51a74dc360832a863556bcccdff8831feffa5a90624968cbd866a65e18bdb4cc6065e67f24ec12e44954bcc9c8227ac537fb64a83da56baf7f14197deaa3ededb7dc68fc418ff6d1f8831feffbfdd4663a8899ced4663a4ced6e2e1d150575b738a8986c7b92ae992952a8c447afd7716bb8d1808e95413fdad442e5144e890a988a9a0558a2dab04cc9719b2c2a9d325425668ce4ac1263240890a9ea9ef5ed1bba614e167585b35bb6ec2fdbaa99cd59a4d86f3406fbfb3a1d,
0x2d37023c7137124888a2edbc7c5202616a5a9aa71deccc1253d4d538ef6c2e1b6d56cb53a1d,
0x3bdb1a4907d3193b1b252290a36130d6333661993409d0c9a592f244cdf4127b373cf19949466ed893a4449ecde525093914cde46c8c388e14884b28991320ad919646244bb73ce13090c3d8c0725334662616b30b4a2160d81d6cb73a1d,
0x225ec7d1a8f166199195924b372035f32f0c318c2db47f3aff1ba519b49c9901afbc5111e420e8d393d1e4ddb30c4be890cb4349aada2abb0f26a30b7d99218d29244a8ca3e96415bca883434a8095a1ab2554564abc32b2727ecaa341519920a8f2bebad7851d4651d9393e84f7aa5055c9fd6727ed35775ecdde1682f5ef0bdad7bc2c1bd1fbfb3a1d,
0xd819617a6345e669e66d8e7a0b6366a6d6b0b1d32f4dbaaaf2dbfe312db136d9b59a557daab19875543baa99f663586d166d56cb53a1d,
0x49db3b2b7e7dfb6bf3efd32cc54307298f9c8b341d3b3f3104c474ce5bd719c08f78237238981fb856061458e5611cb89624929c761faeb8b4c9d5604bb4393831f692f5242a4cf51557095339d6a88e4a15e76d495a174ee77b5eae6635ae286d56cb73a1d,
0x4e9ca3338c678d2d1ab8d54e35596a4b14c7491b4669b70d6e3162baab1993335bb6e288583606fbfb3a1d,
0x172837729494b90bc7879032764cc2a7aa766aa7c6d0d0653153cca616f8ff53c4fef5bfbd05f54e54e7c58f4dbaea99833a331d14beebb41abd7bf708fbafbf721a3a68a62035bf7d011df2d1f1df2d255ae4239d102c7bd62afd4de49589ccab2058fe57ace99dce569ef594b98bc4179e4e44eff940b4f2aef5d8fcbe569e55d87c7fcf53e3c9569e55b3549efce8d65494367fca4d4d21a621ca5cdfcd31ad1a9e82a764a63e69c96a7a920a964c9263fbcfa0f9c6da63e158ad95076735ef66cbd4dc6d361bd1fbf93a1d,
0xd44a379247cc94181fc95e6f1d207e49f427e56fe4de1fa80fd48747ddadc8eb24cc93063c3d219380967c04b3f00664e769949f0fc891e1e019dfc3e04c676f0f837e7630aa6591941b9959bbfbe0dec99dcc327d7f97fe4d1ff16c0f55fc5bb58c3ab218743481d334c2da120c32c0e3346466f2e2b998ad2607193102078f46593496a0992d54b4b372b7bfdf2d54b4bcb29981d02a5214d1b8f4c552562a2077d7f4a9fc64ff7a454ed37ddfef96b1bff87e4da40ced9255b8e824b6993015282f39de2be7655ced32cefe1e55b8f2d5a7e377ae1cfe2bbe7c39f018ae49999b15cebfdc76656dc7137f0fc57c6c4dc0c0c5defdf19357efb4dc744cd73ba61931db31dacec03c3d5dc2de21b3bbf7f0f967d5df7efe1f2c01c93234d525bbbc010e0497a205fb01bf7f925254d5a1323499d1bc347c02fdf3b26b034cef9dc96624b3af87f3b7879320557f37e1fcd662666663abc2ad1620200091929992f231783164b95880cd313124cc31b12462c7c3e63e4e54d11b93c3c07944761c8a9e1e34cdccf0ff680f0f42eb332b762789e93c3b3b6b9dd98d6a2160d81d6cb73a1d,
0x35128d8dea8fb3e344ce4744ce529767e53b0fac3fecfb93da6e761f10c8de52b0fcc1a8cc668aaccd0611ad87cddd87d61f45788d72611a307c4d91da64d8515f3b8a8ae14a6fedbe71d2476a55fc82b19ff4662ae91a5334b124cd4dcdc6d1938a342d6664a2bd773bedbed6dbb90b724918c9d2992346664e46692da72b1a193252525ece5b4e5e459a71356679f663566b76dc530b068b406fbfb3a1d,
0x9d6f1f1d7a7b594968764993251d76e43e76877fa99a3353326dd9d333754a6c3406fbf93a1d,
0x2c17181d681579d24a4ed19be890a30ae6257028c2aafceebd857ebd6081f7173039ba81d7182e57a14b95e82bf55485ee4057e5b22f9f640a5c9eecc0f41e07309d33054b6782d986873385b6f7edeff8a8522e3522eb816c2de2b0b69d9ec5616f408ba16e2e73baa9abe7508c3c522ffec122612c6dea045fe93221117f9f531074d4190622e16f4d96b88bb062857174130d2e715731a83ec123ac60a20f18bd3ecee4b0d3cb4c81e9b79810790bd3ea0fa53506d0833e7cbfbd4dd3094f8bd20e83e8c12314e8839991a1f337570e6f03e6692f146b24cc8cd3326c703a418c50a61b5893a31b4c303ae7eeef74bb1d3b643a0ae2db64be46014c1231428eb274b1396889e2e430d4c5b1d2c7ebd9a99fdec56881d26d2e4c643a44e49cb0dcce8b4a69b5cb03089c98960b960a6f22e69b53739a924ea6f22277113919de259df1449d7172891ae76b815619da258a14cef71738acec2b8acecc50d0b8c5eab124fc5e2ae68127e67b024fb50b791a82bd5b5eccd3227e65fcd4ddc1690bbbdd361bcd01d6cb73a1d,
0x69380337924dc67240eb1b1240f973c6e22fc620dee676ded03434fafd137eb03e71deb89f45165c7129cf80809cfd2701d1e6b19bfdc9e7249517b0e2539f3a001108cc3edafc4ba4938dfec1c9fb4f64fda70ae9bfb4e152e7b93ec9fbc5cf2772195e2c8656c5e13144092f318999d8fbe9dd213004ac0c6fc8026c6a77cad45a4adc72a3122549dda92ab590e3e998906583d6a064d5733cae99a3a1934916927a45ae39086ab81aaf0795558b1c755f9466ab00aae0de04cc0020de60b5c601c6e2320dee242e302cde038ed0967551c9f41ffcbf921b30a696b93caacd89a616727ed0b717b4f4cc31389b27ac3e42fd93d9daf3e6056d3d93f69c6097c59322460978dc58cb8e258153346635612554e927a3e33a6aaabbf8cd9bd1f90e23430aac24b8a67f7fe6ae1efbcd73dddf49aeffa49c53330c184cd8d87ff331fb3bfcb3264f93360e33199f200473e26994c11cf99b1a04cde4cea4f8c1f0473e4cd804b31c59d950077188a6699334d0984f8b8459deeb84780f3ae10484403357e3767786fceb84121100f8ab9c63ade3a08f1603dc08d9dc45c9f0dfe2fe29f6d180004ee916ed385624e807a3e7340d5f69d810c4813983af47a248627f1f01300427221a112358944e8da742218c04fcedd23e9364da702772448558f47e8c804f811240c077373b9c1440c07736c6d38d40d816fe3d816813f358580a60a4f027606eff1cddad720b4dded665fe16a4f86c0eb4a8bb69c8b8ed1d893d79c79ecbeedf3acd33dcfbdaf5d63b477f6c49ebce3ce84fb2fbb7ceb34cf73ef6bdf582c9b0d81d6cb73a1d,
0x77ae355fe8ceaa7118d233d2cfb55903e707e43e6990fb03a4c0f81f2536f331f69755d16298db03f4b09b7870ae715bff9a7934e83571d68cf03d576b12747144c666368eb13e8f3ad2d9de26e355da71c7f3b0a38c67619dce3c07230b8b31c6aba185c4c3044ed46635a0682bd285b3779f4467ad42e59b67a9fd41bd1fbf93a1d,
0x196babff5334bdf1d9b789b1a55d34b77924abfe192d7c73ede66a1bd4255987c766b17ae55bfde0ddeb9572490c6d3bbb10b77af208790e98532124a1b43491d351e8757e9d056416ce73b90e8c337f1d5b370b4c3363136b616ccdc35a98583606fbfb3a1d,
0x39375f7b450999375f4216f4c3e183028c58606266d210276211c127485e98482509d209a8d2f5368eb6862993e985430f8a62b18ef491f6e3a27f6f7f98fc3f3dd32ceda5c6ac4679ef64f3b676556233cf7e2c1b837d15fcf7e779115f6772431457d8ac9483955f48e1d649c74d576ba53143e8748ce8342878d1d30428cee1fe2ba4829bd56a6f8ad2fed185cf1498286ac6329ba0e494dd064198d37ecc08b3a36b03ae6ae5869b8e3a4e5a980b6ddec1dd54cf386a75a86d56cb73a1d,
0x2f4594e89dec9b5adb5d354b4a191a9d79ee6122216cd26835fbf93a1d,
0x12e2ec2e71769636721675b95e6154b0bad851d61541792941859d7ac5db90a8eb9d7f9784c058c5c058de5f8e4d1c62640453cbc68a0c6dcd36229347a4a50c8ddc84faf13fb8fbe7c279f3e57d3b2d7b893d05bd60b26c35fbfb3a1d,
0x1d266d60ab7bd6daa92d74a9b6a15522e5ae96b057b31abd69b0d56cb73a1d,
0x39962a262daa2b776ed01f4afe4a69123b1339282296b5bb091021bb8f659ee735ef73c4d817a936065aed191d,
0x3dc943d1af0a88dcd64d7e51cbf5935e158d7a6bf92610b70c16f580970b223b00a0deb2e16442e057d5cb306c405381615477399f73f333993765bd92da89640b325928a1bfc96ee05bd67775cc4ae73381093a27b02dfe40728893fe37bccf1af127dc5ac93b166441cbcba49cdd2ca6bda3374b3b1ec44dfbdef3b9b3da3c4a6bf62b9445c118b12d9b534cc2d8c59962229176407ec0859ef708d3cc9a6ded12572b9a7deb2bb7bdeb2b9a7de89b6f6c5c6fbdae09b6f7ded8b8dbb69d9a7954c512b5327694f8f9a7f8f9446a0bd507db7c83ed991d,
0xe14031215f30bb980f57540e5f85f5742bc773c6ee5e4e50285f890778d07397ed403e7ab9d72df43fb665e24efb6f7cfc97cb3b6f7cf2775c7cffa05d7abfe3b47c6fccfb902768c2df1be504799eeb111111f77f2823eefe4bf947588df3ef9e32f757cf3cdf3c65c2249da8888ff775ccea4ea94818dbc73392fbc733f12cdd4b3f4f80a15e394038df7345ad49fa7c050ac589a80285c2c0d125009d482520da62f8f96b6b3c50be332fc97de37cfdaecfe89ed60cac18944e26f5de241298a87bbf45acc58920c494f1e3768de80627e2f1c4a1346f4c441f38dc07c5e3a9e02110c487dca2772d19088a97196f711e923ee12d1275ff81bdd1746aa8a8a183b7489e2f2ba28cc502eb2ba3512cbd076e8b3fad8a074435dd1663a59fd6c4f51d08f90299e90995c04408f406e32122297fac3302884ba2cae893b814403fdd3b62a7775defe269fb5ebf5e5746980dc5b00f95cf4efa3fad2ab9df20747ed81ba095faf2a934a0375cff6ca1a745b1a981ba4f53a4cc2f58ca8a6aed53a4ebde7bd4d3abde7b5e82c1afced991d,
0xb077ae8eb51216eae90deb6b3e797456af8e47421e8baf10515c8f1fac45bcd66f73afeb44ba6240c4f41189eb3b3344f45cf553398ae8b3545910b52c88bcbaccb151166ea88b2c489da4bdf7b9ea6bd69a855af776635daee7d98d5ea037dfced191d,
0x2cae49ef5e96d007b4b4f2acbb3a5588d6b0deb437ad8cf8f8d2acb24d06cbb68f27580fdeb969321b8378df83ac0b380a5a4cb5267a6c2e68a9111e277b1a3fdedb25ab53cdadd04221155a58c4420d3528e76c44aa66629f98f36635fcc7aa637eafc83ed991d,
0x17aca781117e0e0575b5b49eb494929f94f4a7dd010e6b770674ae80b587399e8cb4af19a57c2fc7a9c40c090bf98191217f35903557c2fe312142b859d6044481e53f739ea155be7b3af036363ad0b9ea53e7595bfe0e2917502b74f70b94ffc1ce37c2fbbf56edaeadd0929e0456e5994f4aa13974a45d40739dc703285b968d4b7f7c032f4397491e471c8aba09a594943813094888211473b749e949089d9a71ced7a4227669c73b5eb38d342c0859ce4eca5f53b02fdaa084edaa72d4a7e63c9cf996735fcc7aa637eafc83ed991d,
0x4bb5ad340d2b1426a828230f7b58da48ad24448ec422a8a845ea22a6f7b8813bd8f04ca09a9d1513617893c69ea65ee789afdfced191d,
0x19002edf6283c3dff6283f8767ebe3ec7d9d4536197b22a7de06c687de3507ddb657bfbf04e041f665da636cccc91c05142440eaa0cd9ef0101aaa00b03efed1fe678dd95fa9c2bf83da3fccf1bb2bf538570150b29ba90a44e5090581542a0656415e03965153851f08a42b60e6b56147f18a42b66b0e56753fe31485e0791cd6ac6c2c647e8b8dc078df3dcb2f9fc6f8522fbbfb4750934dd67bfc725f1c28de378c2b79ec0ade5b3582badc6fc10b13b273e31af34b619502edb7ef769ec288e54423659115a82bbd992147404176350577b32420115699cb4f018c0400938026318f536f7d54162a6fbb7a9bc72edea6f6a42820aef739dee0a716a3978ad47211630513b2dee877bdabc6f2baf927c93d0fdbb5ef740235531a6b1ad649fd0d5baa58d3eac8fa8d3ead0e228927ea14a2d264ef3dab6a73d0597b9e82c1afced991d,
0x21e9e6f25c1ec965dad9c158ae015a14afa57a152bf6b4351eb542d6637cbaf3c36b422b29bdf08a7f7e3159dc0b96a114767fb9d21b20bb1b19a2765d6d56a136aa2444a64e9150a477b6414a98dfaa77e7dedfbdb83ed991d,
0x2008187c0817339e3401ee123bcabbd682edde2d3deb419cb8cafd2067f0aa4f8541b57ae1906d5ebce657e914724759573acb32ae75d54ab9d6caf2ea8eaa95eaa55de17392abcabe77ce52d2f2d2114aea481cb5a559e5f1c79f79aa52a571d615b9772e95f5af0b8a3ce2ea8f5ae594bd74928de5885a742e16f5ad38824d4772ef5d100da627972de772e017aeaa5a49797ac15c17de5b11154b0adcbb29e7ff5cbc6111dc610d18ed90868d30eb66a69d65195e8373fa3290948aaa6657a09d7b9fea201246d290221942086e2dc1d7c4a08a79547954a2f40d112d628e4095473ad48b8758ebaa9561106b147214aa3e2513ad06d481d754804846d2a506644552f09294ebfe7369e3610c6d06a475a028df3f90ade77baa7ceb147cce55a9e71572ad4f39af7b7a936065aed191d,
0x3519469afa8c43d193d18beaac8ade9afb17d95d69695d3d59b993d59bd3595d3d39b84bbd5967a8cf4e6ecc6546fe92939bd34320bc5241794ce6fdd1582020e03c430775d483340c14dc19a2a9a123ddc61e1216fa4b1b5c84ae4977ef92555e4b42b1b0100b88203ade42b82ea79bca46c6c81e502461afd8de08a30b1bc1793cde40eb00c0908128d15cfbe59f4af557a57d4781e3010d7f7979401afc2b79a4d2bf06b415247df4afc1aca5d2bf04552bf06b1e759a5c85e54af243868b90e0802a02aefc1791442f341c204f381fd46a54228a3d23ca1104201817773201c1148402438693ea403a57eb3c6a5b1b0a79740d2778c035101bfbfd279081bfb48da5f03637d8de074af0aa06fef036975176d49cc3a93a9644fefc3fff62f60dc7ffe3fd0927c8ddd293c93e46ee9e38a98c26f3c4f184f8ff75f8f01f8fee4109848277d927c63f8f3f525ee87b824ba8bf85467e947210a0546a2f64d46b592cca8be467714928bd454746fb1bfcc85bf3ae4842abc8e0a385d6d4b9eaaac96a46f736b15c6e46d7262794d7ae445eaeb4b82104bae1114b4822140ce128e9150a128a4560b2deac9ea21729401241a412251b419d810a3bcef6f6b530eaaf497d8e251b41c4a3040428ea16e77bdc01008ddd51ba0f48581bdee6004f04e7a23731a36f402620263006346ee8d3a640a1ebab71ab530069ea64285fa9890a8a3deb3a7208abcd6776e73a042ae3b771f428aea43d3d51173e7397394c6fd64a1d5cf84f427ab1974beee3dae799cd4a637eb7ced991d,
0x786e2354728fc2b202a51f0dc9151d73926a38bffc8a8c9251c26b1e6b44da7d70bb2311c5fe274bef2cdeb91b688575b382bc42091e85d7588a3247d12baaeeb6bb51eb3114661557374eb582b7aed8592f6bddac2bc4822edc7a2375ec2b966f2d9795748dd7a6ec2bd557a6ec2bed4b96bc513396a10f371e9a37478b87911e8b2b8d191a410f24165e972aaeaa963056eed249d5726881091eed2688c420dd76d1553b44633b639e94b32f4a45d9da423f04296769335d27115e9e8a514c47bc6fd693a98dfad27ded380bef6fded9983ed991d,
0x2956495d8f193c7aca6f722cb53eac66f710d30e84e8d3a37b52ef6122044afa7653cc533cdb31af7b9e46bf7b5eafded191d,
0x1c8c93c84888b893c938fbef1f6a29b2488fbe49fab926154a475128c9398523a8f43657127a8987c237743657127a8ad7bdabb91324a6f795aeb7b48ed52365d56594a16bd59128ed5bdd4ad6f2914ab2ce54f27bdb51764523912edaa4729477bdaa548a602e45304fabb543d166ed28f5a6c35db7ced991d,
0x42af415e17cafc7e8eb3e32ba534695adf8ec6f6a5df8f9491e52477cfca48f382042e32dae75dbcd1e585d65f109c6f135351ac3228d93c5068751d47c42cb75e3514547c4195f1597d1896ebc5f34378d62c7f58dede3851d51874c390f57579ea0829ba7a7a8e9967207cb27cb2325121a746f1f10287c9179d150b578ff3e3b6e9034089dd2f1a7441129af2a4714daad473413b751396a51eb7c83ed991d,
0x154a0e57bad4be6e8bb3852c1f58f2d85cf928d6a51de6d6f339525cd803b16a61ad73953f9e4c8e4ad73b52a33a4172854cbbe4c2721f3b55af7b3cc13da8e709de69ee6bf98e72ecb39afe7b52ce6bf98f637eafded191d,
0x4c58549d6a77138f48ef469710c7813ef1ef2fe59f59fe387724fa278f3a13f5a2b65617cf6ded7a9bfced191d,
0x2a93cde7eb4d86c0eb4d3ceff1a79d691d991d,
0x6dded5bb3a406ed0180abade17496914bde1bbb06eca5cc1a658e60d3b77b5fca5a9de73b52c954f46a9921b74dfee8fbdde57beb8dfae37ea037ded191d,
0x274aae56f9d651d53feb4f3acc15bd01729676d1d47a8149c8c56b311e824f9c2b79a9bc54c7553d204967326125da99200f99281ad72feb5bd75806b413d2be9d9759396bd98d5ea037ded191d,
0x6a1472260f68f23b5dacb76aa2745122d468b9c5c452edaa2ad4e88a599868e8bb5329168bccb5e6caa166ecd3f6daa160d81d6cb73a1d,
0x5936dd64eeb65bac9d0ec0eb65a9d0eea69d0eaf535fbf93a1d,
0x4f3b41479374eaea16ceb99cc1bb2f4c3d8b9d1ae3fab863b249d9238f4b7faf770bd7f5f3d1b0d4c2b5361fef63e7f214cee396a59b66f9ef7795e46d3606fbf93a1d,
0x40733dc76dc4b5cfdfdfc6fef238f12df2029249cea87440eaa33b31f938dc6a3d42e5cffc5ea3ed3d8da7ce2949a9b549287449a8f9c97d3a60fa4902e6069db7307d258216e55bed385676d1a481730249a701a7388124c1fcecc1e5c14756ed0d983d0db3bf2c171be7e0f26030fda7c98183cd260f68fd1ec1a3677b4fb5e8fbab3bda7f47fa3ce8ddb9791044ed1d6d3f96d73bdceb7a3da3677b9e76a4f6e774cdb5dea61db56aa160d56cb73a1d,
0x382ebe440adee56edc8eae4436b3b0393048fe2919e7cb6885d58df92467479c0919fbbe9e523201520e5e5152e7cad361abd4d86c71b7b3c6d361a6d56cb53a1d,
0x9d569e55be3d850adda768114d35e4e9a7ada9a16cd26835fbf93a1d,
0x1a1b4857e9d611677eda4bb6269bf6fd34914d369229a68bec5997becc6b3c8da6c0eb7fbeaf5a6c35fbfb3a1d,
0x1,
0x1,
0x1,
0x1,
0x196b355a1d,
0xe896b355a1d,
0x1,
0x1,
0x1,
0x1,
0x29c630b02986063cb61060409f0141fc7681013e83718b7bb181ed38eadc9d0ed47a8353a1d,
0x6790463d73a1d,
0x16e0ed44ec353a1d,
0x371e6b576d5a4f98fed27fa84a42c18c2e5a82cd9e0138fca2ced6ec2f5b058375aed191d,
0x1529341b7c82ed991d,
0x1,
0x1,
0x1,
0x1,
0xccb8dc4e31d6d76a75b55bd9b4df3cccb8f3ece6b5c85db55aed01191d,
0x1,
0x32531ca07da1efdb1cc9924ad76176d56fbb56bb45a5b33a6c375aed191d,
0x11cc945bbc8e6ab1311c80f6a0a4c9376de556f13903673582f3b5b19d561bfded191d,
0x7dabdfc83ed991d,
0x1,
0x16014c4fa5599efd6674aebb2acab0f6ccaab33a55dbe5564ad545bcbd9cd5bdd341bfded191d,
0x7db799c703b6f007dbfac6ac467555efe66c2d9bfd3c037dfd83ed991d,
0x1819e01191d,
0x19e01191d,
0x166ab65a83ed991d,
0x1a7750d69f85eb21801dc87e1ea2226808376050e8b99f27690cca076b472191543ae70db9ca43ae68ee68a89a86619549a78409a7845363c68f73c3ab4dd0c8ad1dc83b3c4142fa1de2376bd997b44f73bcf732cf73ecd791bf5ea9375aed191d,
0xcebd03af469449a7ee5fb9b8867a9e8d6852869d7a48c114b5a9dfc348758d37487795ca19d54b13f5290d4875a92873af4a24ebeab768526a8ebae1d634834702cb56ba758ebea955b884eb361aeade7775745e201a1d6bdb9e84aba6e514e3dde759ee7d9cf1375aed191d,
0x1d0d1f28646d61a48102b9126b445cb9043e72911b5b46442a3415ba14f93475b4247230da02ba35875e45233ad26b05720d686ae8f08c134381d7a21b40d267f9935181a15ead7b6f7530b06db73a1d,
0x1291129bb3df317e5354a3108a2a9542227552baac595128a26d08eaeb3562312d6896a25e13b4bb552a0bd66d9cd57a0b26c353a1d,
0x68b924aeea86d8a0deeb1f4f5eeb83686cf5eebdd6513d7daf3aace66b3dafa274361ef6edcae5c3a8dbf75dcead17aab8d8b9acb8ddd1c03eb666ea15ae2cb7516642b01db80b33d901c0ab8ebf8ddacb85136224614a3250575826b44c2e4f7bad0cd9ac102db105b10207d1096f937c3361b38799dbdb0dbbee1ef42dd14379bf577a5be4dedeb863ed105ba2e671f42a3e85bd688513ae538f0e898b99fc35aa2620b794eee16c6859280bc68777caa2a24afcef6eaeef7502caa8945bd5779442387edabbf5c98aef8924eeeeed0816c2df3385bfaccb8624079b7d8bca75ca16f09536ff33e97682dd700e5794a3753a9d0dbf36fb75d4585abbca2d36f9d37bb5decb3edc16d2aa394611151dce49b233250d8fb945510c9e4a321b8637773928c220dc3430a4c286d1833ff93b4611059837a1882d92bd677764ffdae4ef3f45b5bcfeb41bda6280ff93b415da0b63ef3385bd625745c83eee12b921a921f64b46b05b960b6c5e1d2651667e485b56da92d074740556f77d54a967998d7bdb7547a8353a1d,
0x44109c90008538e270877bfca21defc46108209541e0df941be045822a0000994443984453886fe5e2a839144d0e395146f979c76e8cab4fea5d2a2a26d233e19f1368736a7341178dfe25548fe8709f6f39451c9c0622bdb85bd0cce95c1da44e1f86edf190808c480c0f8f6dd701d4075bb57aaedc2eae2599dabe19002716ae7c70d1395e1e016ae1004f54dd10457795a203138b68f545bf1fcad512f2baa2c04fed6a840279b7cb39413ddf95c587bc4baaf6880b7bcf89bcf2cfd3b7f1c5807fdb7547a375aef2fb6ba04eb750279a3979b763339d7f1eb999eeadc75aebaad5d66b8b6e36027ca0b75416e2212182733eb6eb6e2a857f1c2df33c4fc714f33813f77e3f33f175ce62f61c09c2d98bc7a58127311aad6ca44f54238988bdb913b0be44ee1a244104179d2ff2d576e161644e56abe06abe510b7945badc1de590e0bffd65b81de9432fea83bc4108cff54233bfc1df83280637fe77f83bf04e68913aafa345e456e9ceabd12274316046218944a133b622189a1a2fc2ff2289bf4542214355c68010a11355f45f028665e34333100048885455cce606abc2bae508b341c4e4078714efbe3f79398139fa934b22efa3334de8f21d7321c9a6dd1c9bf526e668b3a202af9d17c5c22d17ee0d000273f46be3a2f1a08c594f8c5aaf94104013d14e6aa022673a2f4a70b9e89675b32c4590139c491323ee0b2c548fd26b8f9c7b93ba669fe43825701af10de24eb1399a2d6e8eb3e5131055729459d62ca5165c9adfe8ba2ccf9464f6279f3cf3f86ccfc4fb73fd5a7299bbf66aa66357ac164d869b73a1d,
0x186f6a33876de20ae6e46eaf8a2ea9488ed6e9611edbb7f75a91024304988c31584df62bd788f8edf0a4bc5aa756eaf94459d57ccc3775b93b679cbdae5a5be5164a2e8dd43dbaa462f0d124ccf868baa92fccb1357c3eb697d50ac87a2c8e42c53c40d1b2ef8d562167200e2a682953ca0371d5d1012df6ab9fe17e7e7b6a72120389e359c75426575403f2d0c4e2037a436e20d807ac94d580d0dc468a229415eaaf4011ad95ad06e0656b6b226a8b9fb9ab9cec4e2a8b9e1df5579c27166d9d0b8d74b954cc6abc8da6c353a1d,
0xb724c9ac16ddbd51a49a3c3d65cfb5c3ac03e180ce6bbca750ab566dfeaf23e55eb2fb61babe3debbf7c3b0a91d569f3dfac7c0e8dc83e9797ddbad71e05b366c0a7f15f80696ff477683608eedd3bbb8aff2aa8277733ac62761b29543611850184d2ec1ed21ed622aacaee36ba75a7ba795701ce7152ae030ace77ad0af58077ae55eb0d3e3f8689e345c689ec0fc0552a49c478781c89ef0db2aa78476387ccff8ac04959d7f816e5808e95b2a558ccddb3bbccbdee7d9cd7bde543db7547a8353a1d,
0x10176809071031492a8400f55ab9065e2cd2ee1f5f1323dcbbebfc377011ad5415fcd60a888a8a8823580a71b9aa91f5fc2208fc9c021ce0920de2862fbf4647f193a5faa2c9e933f289a959ec1bbcbb54ead5ae88dc5552caae128e1c851c3e5dafb73148d94aa377d385c5d4b0032570b60c21b92ae26da55c0c384438e1aa1ccaac2cfa4f53d2570803cce1007eaeb61fabab841ab30a705be858b059bab08b45f295bc72ba8a2dc6eeacadf949433334a22119dfcee437ad06c2a4445ac3dad450af77d4a5f22bcb933c15fea4509ddf589f571f6c8b11eae08b1343605b5a70b7adb111e1815eb0b7a046c7c3024cff15bf1fdbf7580b005bd8b3bff4699da0616f9df33a0615cce8bad26f8ded45bfad64dec48bb1dad142a16f99c2dc72d6d394c85cddebb54e396a354cc6b530b069b73a1d,
0x9472915a43f611480639a4e03bb649c43ee1d6f6af58ba07857942c49a2b4ae1c103d270af088b03f3af024d21f06fa887e2b80352675b41514a36be98354e818ab08eb580b6afe605a2ba57f55158558704a487ef5f5a15a55ebeb5db6e85711c2b064acd7b5621fe14121fa110fd045690fc43e90fa13d5eb844da15121f887e15f85114ddd54abb75d94942c4d6af47f4f1f541a21ff199b8bb6a1e3fa066afd757a31278f3a13c89ff9cf7b9cf243e0cf1ddbbb6e594d383985dd372ca69c1cc2f35fcdeb4d86db73a1d,
0x704d3c6a0f010301e3507f96e300a0f9ecf7bb6f1e7bb86dd3575160abb6f1f86e1b7765c36111b863988c8a23c8f1d0f2a179606b006800953c6e1e236ac47d5baddb9a4678cabc210b282c1c16a138395904e140e56233c658c8fa344473ad69ac74ff5ad35940abc024aa70cb582304d46646d64119474023f1e0d2e2878a1e2d210f3634ffbb4d55d6cb58b2bafdd4b3baf996b66533ad692c9556546694cf8f8957c5aa85cefd1aaa126c51da4d31eeb6ebebafeebe6415ff71ef3bf4ced563c775bb7595cddb458747aefdfdbe138cbc7a15d6057b55875b5591eeb5656b647f85fad7d85f92e7815b0aebabc7451c8f5b82a4b6e8f64b22ce1dbf64d150aba7073226a096bcaf1da509eeaf1e092b4a13dd5e39ad47b57c3b49076eb21bd09da1fba8078e6a485a84157795db61da1f01005859aa02eddd562f1b0426ebb6a59878d7428902edd078ddba801d5daadc8cb1ae347a36a3f43d3743bc6a4323544678c058b7435478c4a694f8a300bb7a1ef3964b78646f97bb7a1eedf641bc9a5af52f0375feca6aebf4d81f2f69fb8a9f1e37d658f562944e40f8ac6082b0982e0a0aa2bc151ebe12071aa38bc590d7922cf0af307085c0044eace04808cf788091e22506afc7aad5421ca138948485d51cca1c88f39fc9f39e722106ad0dafc214349fb4e79cd4e8b9c45473dac558a87b5ccf3ece6b3c8da6c353a1d,
0x37578e96f1602cf1d2fe33504f14cdd4a9c3759014934b61758250cafd87873a60b5d52ccd4f00dd6d3f3a6105f9ac93b1bb6b5bdd60900927e6b640af77b2821613b02270a77459e22cc3b321fccb927ff8b65728f8c170910c29e121e3b8c52f1dc714f1dc6eef6725da92f86cf7cf7a30a79284ef1fbab178eedfbb71bc7e578a878ce3497cc4978cf8cc1651c303fa1ad156178eedf8a856f42f143806bd0fac86e28d3b649d32cec6bf63d60ac8a3657677cb9d467ac144aa6e71d95505f5ec1154b1f97f0dd43486c466c8209d8c1c83f7a20fd6304b17ac4fabc7e2d904f511e3f215d6bd5ec58bc5c453a6e2096a1df1aaba8821eaaa0aa96ab1dad67b52cdb3b0d96bb5acf6bb96cf6b5edb3f03588e9af266355efac164d869b73a1d,
0x80f140c0c41220bed12e717012c14522bbdb22b9ba804ae6e42dc89c5797ad0505c624212f2ee145ba99fb8f1b76e04bd6a534dd343cf88c6f89fec8de05f6212162175bd75c3cf817ce8ddfdeb52237eccbb8abef3e25d4831090b2873ef8e48294fbe51ff7fa94fbf5cddfdfeed5776242015f7e064315716d24250d0a0455d8a4388f93ac159574228cea2ca4f519d64858d838eb2575360e0176f8a4155e3a0ef1d45e328c000a400f38492900bb7e1c780081714293878c020e151b878c0209025c2a378cc883f80081e336e00100978368a7368a28e05e106d7e4efc1f378c020e2bcf0af3bcf6ffd261a73bd6f9c350bef5be776de3bb701e37c75c78e55ee5db00f9d2bbd70285ef1ae00a17bc701c3577cbe8d122901b040825648025eb863240104b43debe00ca2a0341e1c21544aa3a2a0ea34bab2283a970637d92000d8df64834bf0fac6d41ca3d2ef5d4655b2bd751991b403640153641a48de1c9df8dc1d8cbf875a7f0e82a332016475acc5a46c65acf2ca3a8c55c2aa3b9790f6051b8481872ae1be646bff5211204972ab494716e0004fe7da2a29d74ac4ac84a4292e09135c695354bc534c3e0217ad49dc0348f01146e23513db5f5fad3a6799892677af3308b4f22ab33517ac797373baeda73f44ff4b4e21e3a27ec990177ac4273f44ea4f44eb4f44f5576de3428a06ecf03a9d7b57ad49f6af5ddb5a778eed9d50c18ed09e3a085a4f89ed055ca85a4f89ed5dbb2bc6aceef531e79e7ee756777a9c671cb537682f19c72d7ab5c510b06db73a1d,
0x40665f2de2dd998f65da518bfe9072dd5ce0a766a925d214de7a4aadc1228eab70aaa38735f84875c4995a78e69db3d7aeb28aef5d66bb2054a84057b3acd9d61ca658ab3add96ce07e5359e3faa2ae99708dcc325dc1543552e23606ed649778d1a2baa54f1b809f50c64f1eb230943231d0371266abc7d7d3b44096e717811c4555dc388aaab8aeadd15756aa35d6ba29abc50143076e708d51f5618a36a8948aa2aa2a2dca22aed446a3d6101528d328ad93adc4eef2415d6120a95264b231e4956b04615d55cbf5583d52e3cbc44a29952f67adf9a618a91badfbb5659a6f5f2ad6e2ae6ab0518242f7ff5983c579583b57828f6bb665e470d65114ed91c22bdadd76f35bb7828d6fa9a8880bfb42bac08af6c46050b5a690a2202755ac9a2eed4975a497bab4b833fb3add5a5ccdda5e60c99deedd5c2335f06f5ddeeb463bde7bffbdfcb80eab859fde478ca9e32191babbbdf6933d50ab11504423977494997748c44304448b450ab757045804758d243da40d2c42dac40d382d2a44320dbf5d918aeab8d5dc3aee5d7dab9ace2f17359005773aab93af06e6b107cae357dab8eddc1d641d23ef0ab575bab78a54efd2bd7acb4ef2ff464dff4771797d0baae9a4bcbfd54f5bac84a446bb07801af25c6bccbc092d3dc2cf6c1e1ae8235e184b23b208bc776ef1995eb46cb61ae249ebfbed8e0f78fa3707bc71ae004ac1f01953e94f90d77cc6b913e6c5ee0f2a84d0ff854efa57a1c413ffc2a77d2bd0e204fc13f12e2c17a14350d246d2465276e80c1d43e7a566fecdfe0be93a4dc034a459bf24a3371266212fc0097f494307b37f214b4a65d46904bec1f4ba4ef1ee75629455b89292e293a9695db8a2b7ab75278d49de3f1312c7176f838bb649d278a88965eb5275a7477e11dbcb84628937900ca6282023b5a7477d99cfaca47e1db1511b3892e5b3ae66732b97ae637ed1423b67608ed49f2de47b8f17684f6279f3b7384caca6553775ef3dee7d9cd67a0b26c353a1d,
0xdd4ea22ebb82289dbb9751022aaa33ad70971157b5e376d74171283d7b9376de34cd737417cbd47f6eaeff27b5a1ca232e5576cabfd856f5f121640e9962a26e2578cbc10473425ad81fc5d57371ddf8477afc1047c5fec49ddf8477aff7bdebe044516a240fade2eb5ef55aa596ea202fc8140fad35adc2fb5433fea381361658575178157db907ffacf8e14f8ec475575f1e91f0aeb054a3cabbd6c8fb040e0d48fd9356eab481d91fe8fe33fd2ba97c8774dd7abc8fbadebaeb0eb8255ec4717f4c85161c257a122a1abd9148ff009145ea341207af60a92aed2bf068c51e4323387aef28b58789c5b8e1ddb7aec3f944794497233fd7796c38b3451bca25b823c695538a825a4e1e35cf229a3f89e1ebaca5b9f58268fe2b4b93b4f5520a896b3d6ab8bc697178a271e049498b5b4aaa2973851553fb5ead42a2545b8c4b82eeb3ace85c4b7172b3dcdcc516742e15d6a8f2be9ba76ef5d9a74ee05cf9f2be9ba76ef5d9a6a9ed585db39a8f637eb4d869b73a1d,
0xb8d26c788a45188b913e5994452f975df2ecbe5996978e250a5238945943bf53712ff43fe8da413eae1eb22228d2f1c522a28f0a523eaf50965a4a1c296b2366bad135bc515396b5edb3f1ad998d5eb4d869b73a1d,
0x729440d45c7950d8a5f318028da5193efc052286c2dae6a58bfdf39f7e2928e1a8447194b0c09c60371f46e1299188a9d4e1495451516e895cde8b647929114b738618254289959bf16785b6f6c28d10254620b3dbd80c25fbcd0de0616ec3105251b25ee8ecaadf24ff6eadfccf613270a94c8254665e22547f201d9381270af33893eb74624f610b6e1e67e4a8fcdb3946c265511270b724e297ccd4258779ebdb671399f93de72cdb389998d4ab85b3633acf331ae16cd26c353a1d,
0x35dd1fc7bcea30b7f8f23c013fe3d73814be604fd5e4a53e95d5ca0274a7fa2398a7c5379813ea7a3ae4671f8ef9846e86e4a378148e7b305c6ff6f79f64a3c49c658518dbc8dc5928ba99389075ec8db71d59f7c5bfd1dd473a9f17efcea64e45ad751b6a90a855526cfafdafacb30ba3b8f51fd1f93105dfa2d5e8ef941dc725e33292ee4012edc93c63d76e27722483a26f105074cd12657999d965b68f3328de3d628de3ccecb1364c2f325164b6ff95f78c2195944b29cf2bf9984ba273328fbaa3a8eedf2bea990e172b978d85e05bc61506eaddbd644fe3f33eb3c7f40cd528dc3c7ad76fb9ecb6ef5d9a6a9c72d7ab510b06db73a1d,
0x5b00525e39014978b57375dbfae4688dc92f32507aebaedfa4bd459782911c147a1d037384979475245e1ebd0f79a1d074651ddb78f2235db7083fe8d64112281b776ef1ea7afa3f1d1bc723244bb7d1d43278dc59141b6f540f1c8faaa7a3d4f6191b5db09ad76f5bba26b54776f5bc472d46a998d5eb4d869b73a1d,
0xec3edc2c2cdc6ca9b8c26e234993a677712ada04dc7aa553a1a3a1a54ed2a53335d69af466cbd4d86a743b8da6c353a1d,
0x22c51bac23475f9b8e870d86c3a2b9ea05e826fd53302deb4d86db73a1d,
0x16ed9737ffbebd73f9577aef24b6901d49209a5a5a75a64ad0b494d3e3d4671f8fcc395bcab9ed2c62a9dfbaa7cab42c99bab2505ebd07454994899009948a578b4fb4b4fa9f2d49d689a9254b2569a379a068e922a46b5275359169e48e925eb5a75a3c956f5ad3cd2d266356f6dc510b069b73a1d,
0x33c3474e5a36a7a627501000928002797a7a5bfd0403a64a0bf7e38f257d3238f8b7c7238f0138f1cad39e495f9f7f8aefdbb6bb200929f7bb5592324a96a49215324aa493392f16858eac9f6e82a76e44cb74d1513b6e4ce8376bb71eea2cb47516c579ce4eedd93b2a973a42a9a5ad1250101d26605e204ca064801a922e7bc40719a9238a6504d513fe689cea6ab5699553abde7b6cc6b51ea4d869b55aed191d,
0x18cee361aab23ea19b2ba14f914d54ea3348d476869c3e471f29a8295bfd44e9b1db7138f61c7dac9d0b55c9d4eddb253435a1ba6925740ab65b83ed991d,
0xe8cec96b0cae995cdd4d86db75a79eb4d86db5bb5aed991d,
0x3b9b96ed78958fb7ecd4f4665ead2e1d4675eee12b256d8d83ef65bb485eae4d0d386a2f6ee79217ab95ea4da5c3ac8143534edb76b992dde85af29bbc8347aeb8ade34755dfaf4a5a4935a2dd9bb08e2cc16b42e24c87434c341bb0ad0c2dde24e869815745bb366074550a6074c1335ca66cee49e3ce84fcac5733cf6d9cd67bea4d86db55aed191d,
0x1a47f1bfe0de77fc2623bafa3e962ee11420b6c36913a3005b0adc28ec34bda218191f9e7fb93cfdf08547ff17449d680b7f8fb47589fc7da1ac67cebc5f47e607a3fd1eced5b13e8f38f3b00c000d33bd2f72e225be42bf2c38bfce848717c8d7e5dba08406eae01316a057696f6e029dbe44bfb700dc353589a766ac69edeba0006ed1f6fd944c0498981926b030c480f28b105a00b414b8c30390b0e480038aa6f2029a7516ae0ad1a9ae61a068298685cfb070555a3da75e659e678dfad1603fc83ed991d,
0x401d6d1d467b4e1c1618092336e616ed1378edaae8ecbb6b983b6bbcb25c4696a6969caf3cabb268d1e55ce51cef8fdc7df3af38f3f13f2a78fc73be3f71f7cebce3cfc4fcac7b3ce6b4d86c0eb65a83ed991d,
0x319ad3e43e89d0a55d55bb6b637ed56559d689264d70d2d4abb7790f9576eebaddd74921305aa075376854125fb24746da322d6fd2aa16c76a55dab6301a5af0dae8da8a5e3a0a1d6159ed13cf5268375aed191d,
0x4d2d2f06d0dec55debb2467395d9233ec926cb4a1b603444dc86d35f57776cbbbb68aed22bf7464d143aa5434841484992a614343750d134951c0942c9a4f0685755b90a85d79ea4d86b546abcf526c375aed991d,
0x1d25ce95aaa4d582f4baaa58ccd0d9594fb31abf7b67ab3ecc6afded9ecef575a02fd1da1,
0x3a441063380a4fc1ded19e343b1ba4a44c619bb4179cd6ad5c6b29bb34d05e735ab55b31ae359b4db6cb53a1da1,
0xe4743d2c66eccdb682f5b1da1,
0xa33d659ac562db2f675ab05eb63b02fd1da1,
0x381c760681f7bd8a5a8945bdca10d8dea97298b548ce2119ea9bd52b677272b8204a0bdcaadc76b676ec62cb58a0b624aace954a8cea5a26cb7a25de88126ce56954aa5c4d1386c49aa42fe2b3e32dfd73c8ff562b2dfeb3cf7350eccf3dcd51a2dbe56fb73a1da1,
0x5294ba552a70e474e6500f114b91584b8e045d316d8036bc2bf43881b8948ce1119723784465c8df550cf95448cf0cec5e37d52c339fb3971e272e14b8d6281d15cd13f00a27e7c465c46b1003f6fa1b1ab9629b7aae56e23572cdc6a3672b919f4673f166fc6ab19be635e9de28dc546bc52919d38df8cdbb159ac18c7fb894197c71a560f1ae38675e819ce9432f944a5aaf4633e32bdb283a4b0eef9e89f84f427913e192b29e7b3cdb31a934f6379b7d1da1,
0xf8811c94c544c4e3c51315f253374b4494c4f182dfafbe2f156d67198be17bc297e38d3d55717da50eb6c6d2af6379b7d1da1,
0x17aba9eec11eead5dd02147cfba51478b4fbf9a50eaa70450d95e30bc23077811c5f0218ae1292b4aa5ca9e16c307230d51a2dbed6fb73a1da1,
0x314d8382eea80bf13d4e02fc8e024ecf54aa48d72e9c9ee9709e5c89f0894b95e22919d1ae93d467ba82c884656111555399a1d554e66c16bc95e34b95a50e7095ed3dedd52cd339aa345b7d1da1,
0xdb3b870b8d2f8d2b549b1b8d6ac16d55e5eceb563afc037d1da1,
0x54aa5177b5367d285bfa3609367976a5857d52fead793977386cfb5ff4d9c04241202126ce6ce099762efc45388ed9632f702ef8e71bdc4e412804e0467f4bfc4e71bc5dfe105c6f197a16058f074bfa091c7dc3b3159a0163434aa19b013a0b716c6cea5a1e1090a3a0ba122d9f4b04cdba4e58a83678e90a162cd82c12f178c2773c6092ec6b21c5b5d27471b3db3f6735d2ca6a9a7bacd33cf7355e7e56ff3b73a1da1,
0xf2562a20bc4728d4ac5427272870a5f8ffbd96ca1ea41b3ffbe34a49a8b676ac1649b575ad552eb5ab1ce139ab1cd55ceb34ce6abc02fd1da1,
0x34ad074a55f42c6f706cfa42eeda7da57829d83b8e139710687708772d9aae93b4b4b3eb5417f82ff828715e9ddab0431fea8e125028f320c7f05e94697128d2e2935cb957e1bed49ae5e928e222d2c72e6e2e272e69472974bc49cb9c5cbb5185b517775b53264f6a65792ef73c9c8b2ba529165742579c4f4254accae1a8497105e592e20bc12e2e083a97125fa0d2eaf0a105d4ad521536a52aa7d5cce6a031d21,
0xd94c7054a6501074b140086da8785b008a80a482ec83c14855ff6f04321c70a176e1428d6c42a1dafa1a5dfa7b05bf7b50c0a4e460d288e966211fb1276ece773f6d75968cf90db3984238081bb42ffffdcfd65d0e34c3838940960a371cb2e3addc6c75ba6ef13e6344b8b73f26e2dcfdc1871ba3b9f90d272afc6d2e8927fa542ec436d7846e8dd0f0bdb5ed9ee903b48bcb62376c814773e31b29131d2f0f87c99d8c86264dcfd96962b05f26d2a0eabc52f520e1a552dd3eddff052dd3f1a79e816a6403cddcfd1bb4ff8023820b232da8a3d051bb27ca082851bb203774251431c18d00063593d67bfaf88c833c0cbd1bcc1813dcf44acb8450bb0cc656bc4f9c4f8218bb3232ca74a5dd95040a52398238a80a5004d8d1190ea5cd4b144db5ba2ccbde320b9665efb31a80eb73a1d21,
0x56aa2865d8bbe221dcaa68a858f10bb5042a5e0436d4cf68e93b50e95629cd1b68e112eda29d54a00ddb4729506ab05da79a283a517625b58ac8da382251d1d549d551ca31a2a388dd55b09646d1976a9a4571533c037b5dce2fd6a09dd57628f1a584e068bb38c2cc4d59554c47972ae9d945354cf36cc6b031d21,
0x11c9e4f3460bc14ed68b677dbd96cc6be54176cc6a031d21,
0x151e449b73ebaf94946cf956cf91d2dd70bee855f52e5256954bc2f48c7146e9ed93b231c9152c7233a76374b6481e371893a4cc33276ba7ba73a7b6ba768fb9f6f54a8cfd46574eb5c8c7347649ca5268e7a8e48d977b8c9c91ba6f7231ddec33b7bd42474eb5ef72bbd8eb26f538b3dcdb31ae4699c7752a6a5eae673501d6fb53a1d21,
0x2e1cbc85dc8b67957b27c9992974a65652ef93d2a068c5da0e4f39f677d46d6f14b65d4b5dca8867ba9046f50cef8bb97664a02dfe31b3db595b3993b0bbd2963830eca5dc73d58736ce1fdcb4722fec8e1f9afb5394b6c823af37d72328eb2176814aa9d95e51b54ef34bb9c8f6b59ee54b1ca54ecce6b031d21,
0x7c9b1c60d929643b10db50cbb41d290827f0f996945da84ed28bb509c6564a5176a13a44733b4e8e90a0592ae9966a9ad4b3ecc6b031d21,
0x1,
0x1,
0x1,
0x1,
0x1,
0x1,
0x1,
0x1,
0x1,
0x1,
0x1,
0x9148b02455ac0f34a44301f2720128923bcccd32e56796a0d81191d21,
0x5c9b90204929bc84d72010dbb930981bc41795c910640194a4bcc7621e446f94a44394e4f2c6de2046e369a9ecbdf66cd3ce6acd8680eb73a1d21,
0x52221a44cbcc6510c529d29c6d6a0b772723f6b6b9baba1b7cadfe4e8758ba1,
0xd1546fee510132b7632441aea1d6d760d0c0e0d09401185da1,
0x21319f1ab95cddf962faed8c67198d5c6e6f4a5777b52b9b9bda9255dde933ee5777aded766467e5737a317372835c998ce308344933812e18dcd078cf8968f05d5d15f74fc0748b47b9b1e2f8147d1804b933758cfc2563e8177594bfc8a5fe6e05697ad4f5c7d98d2f5a9eb8fac2fcf5f73222bf46e637708803e0a4c95dd801ebbb17003b77373226b83b51ec3f7dbbc5bae7abe01f1921101067224417f0906c19bd44c60a4c8e518e94603b84a27ae3b65f329848ae7abf19077e1948ee0faa6e3a15f51c8fad337a8e45246708ca83838ce838251dcb1f942ad4128f76b5700bf3995a75a8ab4ebad3a9472b9b06c633994c37a41f32b798a2a6e2107b941e0982c91524668a1922c642dfb8458c99499c83dca0ec6425603bad9b02cdc67dd702cd20c8a0be68c8086604c106a6ff1fd4cca6025488f55aa7b8134ca036070464758ba1,
0xe08154dd3570c557aaf45e06e2aaca0c8d69267946b32c64c5f018317c0600dde9f018c97bd3e031cc65e6a9cd53019798cb955ac958215d19c1028c7cc182a0b243382c9928cf446b0705e90707846bb114658d7949318668e6c84260d248d7a035e64a46b3298328d6031383cf8d75d8ddc9a635e0a080d0207546c6b410d684dc591d8303000700080810188a16e5008a360706850c18e015c80539a04cadd50c343c858777df5e9dbeb8e3d7de0382c573760b718dc32ecbc0ee3710ae017d7c819cc8ebe3245fae92220340c4a7c6222c2449d7f84624ce8b1403151d67ec3806ee77cb2512cd73e74499d6a6a0719e626a0719f99815cdd8ce0319ebb55986e7ca2556dd0155a0aabe8f4755b17365746893dd55f460746c6ab7cc67006155d1166b8058a2626e7c3199c132d1584124f5bc2ede3d83d1e646d88ae08d86b158e577c32967a3cc42f32e65b92a87446799b869b8ca42f1a8ce360f303bc6460c9e61bd6f994a868cd27291b53864a8cc6733454a8c8651b3249e632a316493a2f3994acca5435251b328d19f2964b39459ccc3525ada566618b2c59599861cd1a32958cf49d1a99941d8dbe8c58d342eca398b1a685937b90b2683664758ba1,
0x7a242f8dc83835d821eb84a116358d23b86b26d976209828eef2e439979abaa375707adde1c11865d97b0e247a1df041de449b2f820ef99c345317865b083bc1a2996848705048506c2450d63ce898f3930f3e9783baf26eb01f95106010c83f559b635707600c3d693c3eecc648ecb47775cce8e9bd1d10f775e8b0f9e18ef70e65353a2cce64b3998c917ebe5d2af1a692a04d4e7a04a54c6c37eb0d01c1185da1,
0x4a7e14220d70d7f75baa017e3772b0202c5ba0cadbb95d721195dd0299595fbacadc37e81617e0138763caca0160302b46058e3035293cb0e43c4e3c02c140a9c2d831c2de5c98360431a4148780491055a19bae0887e531f84583cad04085bf00bcb6043d1f9a195810b0d4a4c0d0179443b090c4a7185ac0878c4d8c1ee85f3de8f7739a1642f42f9ec789b1ecbdcd4790b2683605f90464758ba1,
0x252a114c37734a7043319aea983a329b8085965b9b8caee641c11a70e86a79494bfaee196a741d1aef8dd18d22f96a0bbda9eb8cb8294310b0636e366e80f9478b115f3c3f294482d61ffcb61a1e1f96c34329c285412905bac113175cdd8445a0bb5c61bb4586e303582c7e18d043050a87020fe7eb6a734ca015071d80735b5ce132b7515c35d6106c3718b15cdc4520600b4708ca5114e517cbf872e2b06160d9645e04522d16004e598b10341086bdde16025ce79c0ea65221a6f532a36a034070464758ba1,
0xe552a8ae0a2c959975cc307050571c040465a2b810ac89171f0465e0c2bc9e56e0865996dc2d4589628a42100dd3bae30510374ec8a615c7f07e9df9615a2b9b61d857942d611ac234d40943660153353c8698cef70232b97beb0d81185da1,
0x2c4f09df71e853d89df9e09c12c40e063d0a7ecb49b2ea606fcfc0cb07341eaafd7bffa70305650e5fe1952734c783d865c8eac65db365e83f046398f41e52639f683cc65c19cffa1fd078e0cbe0f30c69327ab5b75029eeadd58c693b0639801b26df63a7ed5fcc39cfd328231cdb84fab9c2ace4c6b15b783a1e432ad249af2ba7e61cdbd0e6dce608130c06432ce2d64b4ff8b224d0d6dc89c9ae620ff393504830534b4a20ab907d5d0aec1a1eaca32303aba9720ddeaf03ab415d73a9b46b42a90562f52066dd760946ea8835162428364e117987208c227439a0b996245a1cdd8b1fc3beb0a5482a90538d8b16c437ac7b209b2a687ad2298706fd0e8472b5bb05053a3ab5e3ef0519fada9756d7601f7ffdac7edd456eae2065c1fed05bbfdeb43598c10d7658239835af4ad049658ee73047235c6b04e570472232b75c059c6eae02c16ad95bab70502a4e1de84094cab5aa3963ffca031a1584c9eba430d5099b7eafa218d6d99590c7401261b72115127c2b90ac42533094204d05b6dceaccb36d6d816c57372115687d5420a31a108828c6992a18daba8c392b27e0b85f7593f05dd7dd64fc14aa6318c85e0b56fd878995b53aace6b5af6aef53aace6b5af7b9b6635294d068b6fb5a83edce8758ba1,
0x707b013648305d9a59b2c7aaba62c5ebc38818dc65fc21e6e62102ae6ac141c1c77fd536fa9b122db10326d98633cb546188dd62c205b4b6e98e632ae0f60c1618f1b2af8afe305863d2db263ef7ac7cbd86d93046332884141102d04556cececaaa1547ad62319b20a4a1b18dd2d0aaa6933346c31b620d85a588c7d8d98393ab4330e8763624d0ebbb20b4310d95cd462b8c9237367664d0fd5d86ab29b7a1f66d7ab757910a810b98642f03eac052580a983a18ccb902b31e0b8160b8590bf30f1560ba6d486f36f90464758ba1,
0x23cd450ca5929204aa04305989d46d108baef8c43885de65314465a28bbf322efa82459ccffa9c5aee42baa5da310f0a57546eaea97c144dd455289bb04854ba0e0c18d7408cf2152f52f808315cba979a295d60ca25cad2642ccd572d1448cac296b35f9aa8539599406a086caf9995d771051b30e57296e015b621d732b606c0195c0e57c4251d42cacc34002259d6c31dffff4a419461adb364ab1cd3599ffc598d0e254e0d424caf080de0488109dd04dbcd7c60c8ae578cf317eb3e36fc95c0b02caf95d67f2579800738330c1b072561f5f81e2d3303700bdaf92c017b5f73711bfc28020a97ed7b0057d7e0ac9a97c9c4050a92c8c40501eaf28c9ff065207b993f281425938849824aec2c89078ca4552e2465ea6eeaa9732d732be6237f86fccbcc8cf3291bfc37e94fcc89a53f354bb7087c460b38d3cf34c1df3353519443aeb06065cdab9a8dabb29c4a52d4a449b7bf1d8ebcf5d49bdf3fff8dffd8693977b7b8ed865dedec436a86801d79eba63ea59efb7bd958957253e671a40c66996546a75dc54534faa1b4a8a69e644a4755144aa983e552f707c22ca5816613d2864a84f4a139b695940cf85fffc7c09fa4fa2cada729ebbb13da9ae659f663582c9a0d985da1,
0x118b46c81c66072a854c0a92c1a97c960a841508292b8455575520bebaab9ac6095267a8a907244414cd9209539ba64c8ca308db53d1bb37317cc604459bd1b2a3065c132f3584cf3155d4c4848ddd3d264c20b7190957375960dd3d107fa11c73a908eb80bab039f8fabaf38e81c07318c1ed7c15d713700051b0163260c041a36005dd3331d881236318c64ae0464032e4e260e63177410125630dd2aa095487047d81986c3ee0a4703c1b0e0cca60c307def74d080a371bc18528a4fe40c68ae93f9031bfbd6d357509860d988435f1149ffd3e75aaa4fe5de75d87c7508c6d4f6383b083cc46e5df235dcea31b0728f60da9cca03c1b0675e6e65b6c1ca3f07234bb720a49b72251f922a296d8448a1a9e6d84bf71c8212244d7792f848bf714a251e6383603063c5024b22a066e6150d2ec1a808a2fdf9783c250fefcbc1cc18b6e6862d1b30969b7c1cdbc936cd9a5ddde9392417d27c1d6242ae4817f631a5c06040604a5637bd6d96609b730a28c18ac1ace11511ac8141098302dd031d7482c19651fd528fb270991832b53f54a3ec7300b53f5385a9c0415da9dc20aed4e64628b2194a3c600c0b5388728f6a71960c00a40a28d4e11c902d4e11c928f18d4e91219623d402d4e219022f642382f303e50a22652d6531a9e068972ba8dbd090c651e0584e0b73d5711b7a23731a2818046e63b95c01058a89b80653004301452981626ca0886d994826000c0ca3e12939b0689260808fbe340934fbcfb8c62c89212d4e034583912142101c8c48328f98d7448181c1089ec3aeaf9c78b2080b57fced0d4acfc8df9cffeb5d36eb5fddfffbe2afeb7c0df9cfc0dfcea30abfadf9cfc0df75781bf9d41ff7f75f157f5beeaf4eb7555849d5648049faf3aac8484197120be4211b9fe61ab39fd59125e6f3fb9fe62cac1832c8804ac595e717fbf053ada828f08c8d5938900c47980c63c25dd4454b83de98f3d7aac8a3422ac622d97a7c4d54de9b3454475546d451eebc17617dcea3f4f05d85f7326376c2fb9cd4eb0da2cdb2d4e8758ba1,
0x15b73eccb0cd92dd95cacddeae6df626704aa99feae04ca139a08cab16c815899635d58a8cb34ad5d2424d1812aee2e4b1e4b586880a32e1e344c2b154b3ab182efd1d5943ac60878629be8de0c12c524958e2822a8d72a537956098a2c130dd5d455d8dd925c455c4255c056aa882bf7188c10a649a8663357a1b9ffd8e2c6eca2416c62dcec29c5b98230c5e506095090b666688d2e1ff27308c128c4ed8e1fd89c3fa4e684c1318ed0f62784e6391463c088022294ea328c32b57e14aa18228a62f9571062f948868259dc6e3062f68ae570ab9e72be1ff0579e2e57664433c5cdc2cb72098571a278595cdcc1a141c1528b285cd2a1d2012e78148df48b2a4c3ff99dc68a0a650441b55082cefb9484947a308186cc6ea543832af8c6e86b8960cabe306bcaba09331be34360c6b98479484855cc3b9c425a424b83db9dc55c555b824235d1e34cddc8b451b5386d4cd31cd1b539ce19704b4aaee929694c3c425a99175d377ab8db0ba5bfd4489f34e951dc3b529166a9178f39a94fac3664758ba1,
0xe37ca52061bcb8291816eb2164101d4f9805bb8aba86ba46361b323b43a574ecb29cd57a1a5da1,
0x3419072125420d2a4dfa07a51078cf41b7a296f66da456de4542dbc676f483e494722a283909d61f2d86c9c3c92675082a12210c3ca4aa0fcbc9ca5183102447e90a2a2fd91d0f2291c8d87a3d641f242187f5be7afd763a6c76d59cd63d8f13eaf670da2cdb2d4e8758ba1,
0x29df2e22db267557c9b232d56a392aae4146c6274a267df7524576fb687b13be461172bc08a66dc93749746edfd1c1b111420bb7d888a1936222840aaef10776868d2319d2b558943570f4850802187aae1a45e4486d57211af103d21612c686f5befaec74cb1ec6a98a7a9a0bf56bdf6785c36db2d4e8758ba1,
0x642846a0e363804870645740fe3e07671b03f8f6e9b75cb6e6db7493f36d6d9918782834264115a3bf8f991d510d3d0d34e7b1af586cc9acf635eb0d985da1,
0xb15c1e65b07e4b0e0fb078e2432d8e684988491beaa3711fb5ca1de6584d8c971c138a0a66e3901271c9cc09877996c73426e209487184e488d26404952488f20261239a641254094c95716734c95616b59ccf39cf8b9ecb3cf7d98d478a6164d06f36fb5a83edce8758ba1,
0x4cae1628d2661361b89c79b260dc49b1907989b25c4e2ade6c626ceeb7200d4a8859341b0383edce8758ba1,
0xe53ee5cbf234d198e2d862a53ee4cacaf29da3dcf30d2a4c7e706c58e67c989ad489665fca0de7364fce53aa78bd48d32b5a32e0de7e56b98ca82b242d9a14182659a46b6686f086b34281539afcd253f46ddd190ea7450aa46da53be79921b583ce6656b5c55afce41a1a62ab4d58ee64cb497e593f91b72498fcf4b1a705ea6cdc919ea6c2f9ecf36cc6a85b369a0d991d21,
0x2b2c15ef24952a9bc8f64903f6bd4e07496103e07565a737acfed581c879a68caa992f2497658d918bb85169c3ff14c8c9d060f14c8c9d020e2ad5fb04984aac52af6b2adfb30e2b365aed695298264fc5317a0417eccb8aea1432e54879b15ffbfa613665ff7f4c812a326875e916a12094140e6103b260b5c020b81e49ba0a0568e058c91ed72079298a09c4058b7148030398c8655a68c67e5a332d801057cdf944fff9c961a39865c0f3431f2dc8cd4cabd6552b4428db3732f939bcd2379b9a6885c819ea342425101e19369327939785998a0cec5f578b0b307fdf7a24de401515a80e6eac00f5e059b8d2b2d0c40f0333038cc114e08092f2c1819295731ff8cc1bca8f900a001028383a1b26c65acee414abcc83b8fb86cc580c5483465c9a120dbfe7dc772e0e4e601258d54cc6c31593015326d071724264b5231648054cc4c6462aa605893779a931638a3132b9736faa962f91801c5b1cd2402c72406fac9e4c93558aa94cd898b27aa3104b26138d31df4fd18c47954ab972b1ded79e665ee6a3c511a4d06ab73a1d21,
0x78b61f2e2b750ad5099568cab44382e1984382d921c1329b155c2d932eb5b265b0a0d08cd1b9a170ee6c3ecfd84434992a2914902fafa481df67833b5ca2e50518aea7bf08f9ded772a88d60c9580194c14e2c91af249246324924df7c5327c8c9b1dad2645740aaea4a8c902b82b24c9d93dae4b5d28d455d28d475d48817c95d2b7f017723103f5c834f5faf324d19069ab634730d54fe71aeaa55ebf586dd6dadd85b361b6d56fb53a1d21,
0x164ffad6c24de7e950f6a6ec6d7240e56c6d4c6576a95cee9bf770295cea172d9d8e9421c156c2f2a9063a68d26e57b91a4d9ae57b91a4d9af72349a0d81191d21,
0x60a14c00ac1702b72bd608249c141a4b011737527620f30c8101c0e1530ff4fd8731979884bdd4e9bae4919d03590692187410622e42c08311721606d426e8560a0740f418bbd0e8e850f01b66c84dda060d7158b9232a6e93605dc3211fa3c6463174de0b154df30dbd37c57cf4742177536c568c69b0322ef19dcf6762106772e5d93045e3319f4ee633e411d3dd4df4768f9a32e94272d1cc34d9d0ad2d5eb4627ff6a67ffd7b59f232d0c11849497c9cc3104650633d2ad82653656c132c6492925b99f383419970683e620f19c5b04631499c5b046714c241c65596a159346e581a20f7113495c24d06a6f71f4dd2772b989d366ae418bbee4926e907b80560b8490a31917033628332a9b2494e65c2f693245e814a3082940ae47daac2a5971a19b25aa14e54895b2f23eb997b6105eab02f6e5c814e5c8e4fa4b4ecbeecb34ccbdcd4eadedeacd86ab73a1d21,
0x11942829325c712a9c4e4b8984871c865b8f8b909c6e3cc92e39107046d956c00c6dc4e255369a21e60112c0608c418182259b635697126ab1b7615887a3c4cb5255a5912491b649e8f8bd5682f936bd78dbbd7f33e46d897c5924e31511b8ed3f14aaf55cc2089c19a61715563304b7e712b430239c707e6e3f9e0ad35891892c1b2873972af08ae06cc4fbec8343e3db8fc9df25dacab61f0064b8e266ae24efb8dc49dfe2e49926edda3397e77caab415aad6984d22686e31d1571857f080b44ef24dd5dfa9396bb7dc4cab514023b12400226018b060001639f394928fdfae2148235e950efd710a1ac97c913995f38c15d24279fb7e86e2ad0539774d8422c3d2e9c8606904600bcf4d8755f3be3f7317f119833220a0d03320c1b7d1c0a4fce89fbe0a02148fe198c8963578e921e8f224a1c9e940e465f274de46589f5386f48fe3cc4fa07a22c4e807a22c4edcc4fccf962774a0ce734451df5cc4e65c771168783b84773ffc651bfe39f3830202b5fcfa5d2359233710ab089204995ffd331ef96b6eff4d635ffae7e96e9fc0a01ac7f61e9b88d64449081f4ae3479126038a6ba4edd4e49710ac4982d7e9c0c3c8e2c0e2f5fcedaf718579c5d389b149ee5d349fa7723489c890c053a6c7a5d3e996612ce5a0930a1aa4f123489449a7b18f69ec0b05e6ca8f236a235ea0d81d6ff60bb53a1d21,
0x1c182a0a4c983020107e7c064818981029306e2c303a0b9bb04121df734c5369a628560851c6c00c0f710ac7789c4e0fa60207c4e0855c58bcc0215c562b06294328099406e24cfbaccb038ce6c5501812a90629c7464b035a301048e1209183478dc835a9ad72a8df0a4b8c6bb071ee72f7657b80bdc4c3d8d9ae349a0d01191d21,
0x63ab939b88051092e568282caf98ab05fd29caa94f194a79210d230b190ca0285430585899cac23e40ae5719657058cc96eb8558010a32d8924983cc826206c60f3583191805149261610995d4656c2c116d4292646a748c251fb1648551bfce586d74dc910ba5583151ba32196a5352337eacd8680eb73a1d21,
0x38d2295756bd466ea32fdeaf6083427aec1fdba48704c7a505a5e8705fdd0bfb648520d0914099406e5fcce9e2c67f2feda5c6a0645f3e7853e775d33bae7cf996327e423851f3e6014f9e152d05648642ac6401c8c2cdf2a38c960fc28c40e0b0b00290882863c5bcb2632feb042fce2634c320524318ed858a0fef4606c0bfaeb209f27ca9735abfa052246e34c63bc4d1b602b2055830d5a94d4905fd60b8680eb73a1d21,
0x16c7d0a94f94e85e8b2b3a80429a79bcb0773e4d18ebf9db347eb34ed2b83988b115b49ad712fe935ae8a808ad108a5a5b941a582d4a269667482449e7a8c01191d21,
0xb3593d30494f87fc46c247f87fc47a00a503062da5b42bd20e7b16c2216a27b16ca4272abaf2dff1b94f320cf425e54c2a7aa5452291575e7aa5cdd8bad036571c6d949dc74552bcbab6b7c9264538e2527cd71843ac5bd2bc2116d2a2608b7f9f852a12ea85898542e163a204fcc24426db41b6d56ff60bb53a1d21,
0xb44677bc63c98d1cc68e1522d110f2221ca6b58874548d7b3d5ad48d3b9ca9172295091123b9228876968d7b996e34be68bcc65be73e7227f73f32e64d06c0eb73a1d21,
0xdfdd0aa4855242b1763e91d58b33756c7aea210c459883288a310882dba0b2ca929164208a2522cc462797f0eef9f09e44fab7f727c89e29f6635ef73d02f581191d21,
0xc828a8267107521a9551183e0dd3073a846f661f5286e9e90686aa61f7543997a6c4f71cfa3aabe1cfec5f7ee57dede945b0a3993abd089851a342b7b5cdeb76950aded42ce66eb82b89cdd01d0403e111609bb62f5c59ef7b033ae926c37b19ef4b259cc864b319ef4b2831332debd3e6e987bd41cc96706324cf75a9b89599baa554c673ae33bd651468c99f8bfc6bf6e2677a24bd37a2cfae8b3ee6bb5dba20e92597549ac2c6ebaa16a7e54295c4cf52eb5d5d50039d5135eb65e9c0b1da1638f5d88b2b9d919c1dc9bb8902c76853d7622cf660a763b41c16cc141c4db3bdc2ae22c602ecfc414b7690e7da633990cf3064b3cc6530e655dac810671ad269df7f3ee72f1f7c602e6c29176609d52bf35c32e163016152aea23b00b5c62ecef67dc887ddb30bd985d8de932537b8d95b9a6f738ef7245ecc4d8971b3b31322f7adee1bef5e9fbda24ac37deb7a61c7786f0b29730b134a7a72230e5713c2c36f4f86db389d13fbddab5363d8a8b2859da3baeaea6a9d57ab599341b6d56fb53a1d21,
0xb47cc1934e0e36abe60ce09a403160e2e398b9a0007abac175e6bebaf3096c48369a234a0a0dd6d2259d704ebc5b13f19555c83f9886137a3c7a32c6b8d7ecf997c4d8ebe0dfbdc75f06fbef87dbe28cbe54422eaa8ca21880574571b31826166ba073512519588d319a0e5b9188530890b38a6f40d4de896edc8ca169cab49a465044e650aeefccc4a9bd83e1425c23d75a772f8f9b9b4dd5adcd275f29ce8216ead6f69bac2a16e908d232840b473108057efe5ff7a25c8eb33735cd1ee5b8cbb981e63aa46acf295d110ca9bfedea6fc29d7c8bbae45fe43c2bc87bcfb7ab3e32f87588e0ee6c5df1b8eb116b7ae41baee63586bc7645d17b677202b2fe3b22e8bdb3b90181fb7eabe0a475cd6fcc456b7e66378cf02d6fcd5c194aa9456eb740b1133e33d1464fd4f7cb1add89adeb86bfe35fc6bfe883319267567d4c270e91bd5bbf4fae6e535ffa32099d35fd6a81a7bfe581e2589c3c8c67dcd57a5bcfe23bcff0390b82155dd4070fb8aae46e5b34dc70cb933a800aaeab558800e1d55c87a597504b5cb777165aab12ea805d44cac1a9b8f4aaeeb8baa8995830afa92065de955c4d27a52f8d4755d44038762f894555eab80232b078b30f104fe2aaf55995c3bc4cbf1d5665e6557521342d452aa24ee32a1972955eabf898b13128cb85a2577eaaf0d8ce60cf46ea8afe17f571d7fb97cebe19c6e62662c632e3732142515a3fb7e49a97bec75f5989fae3afacc4c299466648b852c9150b31b265ca0371135d4df628b330a95850ca16321926428c4ae6a2c6a2933aab328c98a6f42c40930cb99cc8e7711802330a4cf95d12679ce1399d4f3a82731b5f32750977a73ab46f9b90978e4aea7ee72a15ec1c870d84bf4772d1dd5390ac5156978c011828282f1e1f18ac114f58cf1c3685c6bac67a63786d0b86e0b8fff90e91e1bba90e91e1bcca47f18cbc535e8935f0405bbf142ecba1712e9fb15140997f93148790f86e8919f86e89e9eb5ec5830a020a83b902a1017072a05a7226e5fa1054481659fd0905a3a1b1fb33ec485824372824289048333f42b2ccfb160667e8133110c1dc867f34f6697cc6dd7050b97b63c8909b1e45aafae64d5ac338cdac4df5c265cc6137d7059d71c5faefd71135cad626fae38bda3627cdcdcd16e632c5d1596bf78d7d1a2623e495e40ee33b8c4e5590cae5e7bb7f7596d8fe8c6dfba20ff7641e2ce45112662dc44df3a20ec1d83b0cbe7474cb2e9a8a991372d9632196b7f776d8fc6167e27db9f6dfd05f6ad54f64d06ab73a1d21,
0xc73cb6b7a16e5a15b8cb1d8599742b15147733cb32f45f2c187c31dee5cffe711ef932e23da3fc75ef8d1fe3afc642e9bfc2d09ebf9b907f62d37f42954ed37f953d790f1d45eaf4e8d7bec725765f19adedd11bbcdfe211adec58de6f45132a00440aaf3710f9d188950f4ead6f09512a228a383dcae17c2829d03d1fa2c760bd1171a8a89fe4c0223c58a045ba288c59545f1aaa2f887a39c89cc43c7a38c108b1027c48af1a2e6473cc8e6ac0189f25a05174589f2051514648af919a28648a44fee7fcab1a6b9ee785b369a0d991d21,
0x2944c03cc753a84c632a544ca6ccaecdcdd52a27342bcea6552c0861e3d6e662529661cf2625296d1b47cca59970685e31a322cac165612eb2fe5785b9304443a560784bdd60e52964250f8667dcf0890659eb5c66881296783ee958cda5b5ed5f36a7efd4bdce360bd5d5dd68d65f858ca15a219ce7da368cf7d3f724c1968f1be9feebd2d739f02ff7b7f8478b5ce7c0bfdedfefbaa02ffdf775f8cadb96af411dd026893bca3cb311dd3c6560528f774c3b440a78c3bbad102e6cc927fef2acf52da3b5020805febc76af18cb67fb54d9febfa4ce65c67ff48b544ce2319d75a934575a92eba29e7cc65dab73f95dde0bc33bbc17d4fb3ae42d9b0d81d6fb53a1d21,
0x80907585070a4e542cbaacf679660774e1e670996b039edda4f5eefdc35919aea8e12c52ae8cd66954e66e8f7808663265aeac328cd2881cffc22cab19431bb4839f5d61fcac226e709418dda532b94b04c1620a957466b2326952b4e33760d71a613bec3339a5073f23bfb189ef85673195a384c139891c64fde05809c570df6b213dcd6026d1a7beb7b18adcce783b9d8da781fa9eeb0090873df4fdc18ae0d1a4701fec53dda50a65f149db1ac2b7ac8e34d5be07693ac7614b003fbad0412b7c2c7407e8580fe38eafeed3c1a5cd36968dfdc729407fc2ea84b9dcb91b69700fe03fb4e0dd2760c07e46c86290b869407f01fd93c07f75413a3a03fe146d493de951b6e42525cd0b4909734f6a4b9d73d44ae7aa9f6fc737d873d8da573016644dee79b9a26e5b1b923bacafcae4a48ff303221c40f0bc3313effaadffdf4c4fbfefe606ddfebfb99aec240e70714bf13d40e727303d26e40eb9babb3259522cd7606dd5c855e8a0cca645fee540b4f71cb9c725573fcd6b5edb31a93657736cc6a4d954f7b9b66357a80eb73a1d21,
0x85575737353041a2d751499e15f5147996d93b32a85b694b6cc767934ed15a519463092c1144856429140b3d1a2bb2cdb42d9a9ee79fa3457659b685b353dcf3ae3f7bd195bb2cdb42d9a9edb9d71fbde8cadd966da16cd4f6acb6cddabbd4d535cc9a0d991d21,
0x3bee4107fdf5b96232251505b962322572c429844511307ab0831b9d59fa65995d1187ab8a01c6df1dbff02fcabc8745e316d84ae20a30106ef56b160ead0647ab0ac1df541fbd575349051bef091beb55058ff07c5448a1ea34feb82905fbe7bfa805078dadb6ac19b684dc8383826de7bd0cf7d14a544232ae82e60031ddf329cb58f31cb6c41e6397b2f65d7606e6aea5b630d272c84c58e0195d692032bad3b2cca643d41b0d3699872ccb5d40d3cc8465b4986ee6a1b2e28ca69e6ae6e42e195aea06921e19542cad71cb42aebad9786436609e7043d32887995a6cad2fcf21a1154227034f00ae0c22706a60694261c1a905baf2b6e830b4c950616992a0c305860f54abcc34e7a5374dbca415d7a366329baeb8275baa0cabe2946cb3aaeba0aebf0ac5d7326ace6a957dd575d3a393aeb36cf31582798a9106ff0644abd39632af82597e063b7da0a8e083518df9151294454dbbc9cb1c98516defbce7dc3e5545b6959cf808cdf750b212c4ec6c339ef1532b0a4dbd9753a3fe7bc1336ea1cba936fe333e2f5519b6f128328af1329cb997f65966cb8e7d86a3072e6517988a30b2f1cccc19f1d9799b1ff7e6765964b272eadc11878f556585d72cfc575d0b591d58f13232b2d96dcbaef16abafc5e3b2eb8eb7435fe7578ecbaea12073042217c5e34225d5bacb658e04e63ac4e072cebb2d62a0c935c1483290b102d27498870e053af051fef07f6c943fbc0c938e5ce51b8ad96858d5072c45508d96393975c5383982ff1ff6c8f379b27c25b4e5de6c9f096d91ace05cf5b7fa0bd6ff20bb53a1d21,
0xc30c7ecf8e18d952807a510a2b819463f47e60c7e8fd484f25e52ade4bca55be6ab7e1a1d91dcd09ba3f6984da3fe8ae8fda72a76fa6fed1f0e7c484f867ba43ea5e05e1e8fa5613c47e574dfb5bf2af96e3295b32f6475019e17a427abf656cb36574dc56cb21ea73d666cbd1fc63ad9634cc699646430988b8d68ff9bd0fc812b6598e018e8126f3788dd838c4de6ed6fa979d6b9b1e323e2a247c7b30792a3e376f56de2640efcadc1373c60a21d7b23aadab5b15bd965759c6c3aa81c7c85de3ed78ac4244f2c82b70520ad8b15b3ac4baa84aab67508397456ead849c4a02d5b2b7100a100b56e334e2b611992ae594eb3ecc6bdec85d1bf566ab506f95a83edce8758ba1,
0x1e5612e8195de704a1ff005fcadd03cc72eb80c46a5288d421944e014011baa4a5aaf221f510a979815d7296a410279795dd4d964f410a6395d042984045eaae2042c4d5633345315dd860b2453c8e60e55f5942ff052af6ea2c706bfd3e8df3fbd27e5968d72c758f1aff4f6ecc8ebfac6defa775d7df6defa775d7ae2ce340f0764d4a4baf03c19876a52c1538447aea657c1987c1c2cbaa29c94bd252ba42d2a19aff521116851548c3d148902dd5df4ff0fe4295f87f21cc40ca11fcc39081ac72b6dafe9efaeb92611fca7154010152ea489b69ddafca3f4be5f0d7e8f4ae634bfe832bd2ffcd7e87540a900a80912400b5049150840c4290212a408940c42923aaa44915387140f5449153000f042cabff5adbd24b7021142900b53740c88802122d905b75cbaec4112da081bc418d44bae96d4b02e6e6e2eb905caa237d4975c43205195bd165e5965e8237448158c481cc88753496379ccde595e49c13ebe219e54b4804f2a4dd299f73ee2dfe57087057982a37e092d9e74a7d817a4b60374f529f8887790950a5e7e5fb96cac84dbc8f95e46f4caf05d72ba3765796de9e21142db4ae1f2fadbb8f86a1870f72ae21e917854b29151228272b08f514f51285f14f4cac25d3a75d43253f8be9d7514b6fe3c4b90c94fe2fc778bf36ceb0cb6de3c229e31526fb7b3ac42252e85fa5c4b8a381d621149bf85757aba9964df081af1563875bef742f4a75c52f4b894bbda9624a5234b8b8581232f5180ae2ef7218187ea0a12ef6a5d6c92c3bdce7dedada92948eb791e935bd2347f72d6e59cb29d0bbe6a55ceb39a81753eb0d985da1,
0x8c68006e6e7242909dc2294a1304e94084db9420c275ca9ae213ae0c1528ee0f5144921957ca613c121a1c11581f3d1d75e54122384560dd6e9eae8eb8d1cf4a93ae09320e0dd70575d7131d75221a947471d55364f75c1c694b73f1a070441e499eb05b9e0379a09d798e6242ab6a4b98292d456f70854ae5cc156f04080f5124069262f812490a4f5357eb2b7a2f5442a4fd56d070506ada918bbd29355f3f20a9690404ed262e82d58cfd754314d58cfd75437c42f5813a42147137550b1befd1cc1d090886f52910f49ba3aea39eb4a5374a5b0fef7a0bd5d10c25b3fb0a0dd27257478e7a8e177e0f5a411eae822950819b6c1e0a8a38b839b7c1a81201e0e6df07c528fef7977ccba73ec3d31ec1d39e51f4e7414c7c08401fa788c1f06c1a63fe9c244126c101131f32f033184e04452b80ac7d9f4ae03f4f31fa704db3b2066dc264295e230791c2136179f3720a381484c73d692dbba5109f3752e0dadfa4755b646cead6fa37e6e42eaa4f483becc3ecf98f45dc5f04e2b4ae939adf74f5758e049d613c1b06c1c4d17f371175e11475c179baa7108a8879ba91534a2ae944888a3cdf84504f378ad2e1497a3ade7cdc4291e5a30848f09a412f275bc9e42379f37aea37cf3e6ea411bcc708bc9e54939482375d209c1eaa713d28e27a29c1e94105c2c12d2e0f4a0835be2b07170d2cf404454b48f3233d52cf4eba57960f11d08eaa2e82472e5ba581238f2b2de9a3ba089c1238066dc4b762320b3729211710b8577024bd4459762f6e01ae92e394b018adc015b77988cdb3aadb889d69336e282375b4fd65e9ef00a7c50069ec492fc5f5cba92eb13d2c92d535942fe8f258271d39b07f17c250e231752a025c5a2f321392e659164b9964504de94ae88ba2f424b1972c62f258cb31742b371977ec65f509148125f335197aa65d0a298bc8ccc82932ea0c8845a29451538a21491a2ec0254e77f74ff9a4a2834d7549178f5d50a54622944d4c4dca048c5c6596504b38c4dc532c65e64a3d499632e65f1135709116d232d7065d7631670665e650718b24d8cc4b94529500b8d5c8ad72a66704a11570b3955cb4d11094bfb8dd5c62f4aee666c5f45c1a945297cc20ae6ee0b6415cdd9e7850cbc698bccb9132f1aa2402be8bf57334bc030d9fc5bea7def7f78c7bed03c1ccd8df415c39f990577f60afc1efa51ea394ef79478b77378afe5928fef94bbbefefb77ef7c5bca6ddfbdf16f54e6e40cbc5cc75201078cb108ae6fcd83a84b984baab8cb45737127376975cfd59cde5acdfa8cae6f61cddfdb9bf17339bd816737e6737ae20d4836465aeb3781c698734fd9f29fb7e61cd3f67ca3fd9f2901b2057b2db7e8d32ae467371cf0095411102449cc73aa11399a6534a87190a1391001384e84880e6f0da409a939bb9bda7077b826d2fae8c20138148d34c78510aa21c420c3894244a73fa75298a942639e9026a4098042a0a21342d24201027352d204d4a84851214a428a2a96e3c8b0ef4a31e1cc98f04c5334fb36f6bd8d7ac3664758ba1,
0x38d51eb8a39952bc1d248e0cfa04e2e10cb833eb8bfe4489132a3008eae2f3ee44b295c61d7f75567bc559e9c823afeb9e31c1cfaef88c81687827a41295b477db1383bf84e60c1ccf2b5ff78c48d6e2ffed59f4ada34ad0604246bf8bc7b5d2ad842a54582c539a0c711bfa7d5bfa7feb5b6424afa24ec19cc0504134104d6dd33b87f410936c13df77515a57176ad2adb6c236f546c8da928fcefba37ebd5b7d809efb9936ec3bd5d366934562b6fb0ca78a34aabab802651fb64136345a9c5fa9abb288438bf338b9478575379ab885176f4c7e54d5c476487aaa60f1a408c6511ae52214765d7830d7f99154d9e1b284c41d4d5e9320d5f9b23455225e770cac423ab8dfd100f94d5f23124607f289b5062f19b93123306646938dc8ccf2ae4818a34815f79c8f94ad8b294cf28b7dbfca56f1aa5e91d53dfc85c057d26f361d72934569dc5c3a95b3ac8ab6b9494e410913d5ec4498e4e6f7a0b7bcada75bde24baf9d4e899db96968b872e8e34ae6e71092ebb7bd044975ed3b813edf61dadf237570f9170e755c3ca16ebc82bec3ee1d415eb8d16ed2bc88891d1246e1d54923a479bade541e646f242eb965793aa91e4eb20455435d4adc723431d77172191a18931cceb82e56c45160bee4851dee73aa21750a305c85e134eab6052e02926f38db49e4b336c151a89d6799834db2d4e8758ba1,
0xdfdfab49b1fab73a8f0a546e32037f3ec0e1bfc16edca479954eaa8d49594c8f2953e5e554ea5c32dc5c21a8b9b8305be590bae6b6bbab71aba8073b1d9ce8642537b888d211a643256d3b29a73c299a73c0d985da1,
0x906a3736522fd4f7b3bfa844b3bfa27add96e484833244f5bbad0b8bfd6f1364d1a0a737ad6f07121081e10eb1c9d75223cdd70a3af2613cc72bb13226461bca44a5979bc43ae46a3d1bade9d7053906e93df374f2947548e38f38364656483aea47797a48c39f8cf36fbd37499f19dddcc321ebff01f1ef60f36ee9bde3661bc987831930de415d239130ebaaee8645574a3912079e3d5bdab0ab9e9babba9b9a899ab23a9c6eac622986d58dd430f986a9a8d9645525132576caa251a0d23d56451d4914a4470d1552e1aeca22f2452c5ff9342dda9c126a8f5751cf44d50eb8d755cdc4d4244918965846412c9ab0ac889aa2247436f74da46c922a6fa94dc4c21cfb12339865aa32910910cb1b659134f2ac87396564179cd85f0b2683664758ba1,
0x16575b75193f2d4dd4080cf827a6e20a4c955b2bdd70795c220ed752a14a56f558ca8758e2879ba9e6ad8a6f229957d3aa48babcc76d6f2752c9152e8b2f2c4f56cb2f31e965e453c9e8b75657163e3e7a3f9acf8d77e6b3e2757a322882e8f2f1ae2cacae8e6e4eae0778edf7794778267998191951d57ae777db5f53f3ed1ea6f21548c8cde4ca75a8f17f7fabc26a5fd15f86f9dfdb1e8b753af1665aade9e33d1216e7ce37fa94490d77f3f5d43756479b28e8843108625710c4bcac7e43eaea952e853aeacaf375bc4a097479bc877995d505e728eb6575bc3ccabd5a4cf512f2f156c4ba40754ab7ffde5e8eb7575bc3aa03aa06e9174dd78a2f0cb2acaeb78794a4a8e328e4ecabc3cde4f379cabc6d6830b5acadc446c71671c5ee6af582df95a83edce8758ba1,
0xa0bf5e5020d0fabdf1e6f30af244dee3a3ac9bdc6501441d16f66553078dde63af2deec962dc6553bdd4eabcde65254663280c8000c66a5765207c3aa0cabade5754bc4a5afe5bb06b9aa66357476437b7a51deee9b9e80607cab54f659f66359e169e816e41185da1,
0x7a381b151c1f8eec40bc7e252e233537154a34e38d41c146dc6060aace9d7bdcdb31af7b5ec6c35cb5ef736cc6bded7b1b0dfac3464758ba1,
0x24c02f9217fab361b03ad38c85f3a1daef6b70758b7e4e8758ba1,
0x799bab1f656fea53b7577fb94e58e36ff3caf032c71b781b53a96065006a402001bc18438b21808016a2914bd9381605e573e752d154c1684075282dca90e9b193fe4c0763a69fe6c327f325f95674ecb8ecf36cdbdcf635eb0d185da1,
0x351c7df332b66f2d81e0b95189582de493e66607d27ce9656c49290c98e6f314bd282be54a07e7480295082bbf67900f902a0920105b105c56619360c47add024b05b815b1689f82fd504c5e20c141ea72a0e2e0d8649892b2b25cb8accac2b6cad4c954a062e77f3cc3cd5f95ec6c35cb89a3b5e756b2f66defeb0d985da1,
0xc152251b59e144c5d6a3cd824528b75468a60d3d69834e0704d382e9382e05fb0464758ba1,
0x406ba0679fc93268753f6e768753c6bd61b323b425da1,
0xf65757a14b945aec2c23097b840279ec40e61a2b76e3031cc14656061229bb515c7efb44d14c26ed7a41a252a653cde42972c765d770c6e18d375d6313615ab8c1b3f33092691861d284b9d941711340bd5c20cbd5c20e86562686c68366db3c7dbbb1d232662702c57cc747831e89a7b3cdb31af7b9e7ac371da35eb0d185da1,
0x295c379e4cb5d95c37a54c54caf346675fd574a99405880509395d5795c67349032e08169d77e11a2a540c169a945816931894494b06988d4a1028908984a28fec60bb780c0947e258f3e051311449082800102b7525840ff3e795c01b8b97982e0c0420a6092dcc303e62382c57247f88e1be2261b82a2211aec0dc420a42b80adc4223b8c2938372c047f2110771130840ee2249ac44c2289c441dd8077490ac692582b0522636fa3277bcf958aabbd4c73af7b9a360ba683664758ba1,
0x205b0600546eae6ec1aec10000c7c99d1f2d8c1602d0556c72743b40b8c20d8991d0aa160bc0d0673c7cf20afc49f84fb4d781a5da1,
0x3753045814270dc5137741dd85dd0144f536d694e60fb083b29a9d4a075b15c024c4581c134d1b05d341b323b425da1,
0x5b30888ca30ca054268f6269bf6ea84453adfb82f615b41ba8a8460d3d69834e06b8d382e9382e05fb0464758ba1,
0x1,
0x1,
0x1,
0x1,
0xdf79beb6e6dcdb9b4af5742b53df5b4f76dfeeaeb4075bfd8d191d21,
0x1a22ac95cdd375bbcb9b736cd8ed1339ae6d6f1344ab7adb9b5cedb8980e274cd6f0ba6a274d85d3513b6a7bb6ab7fb1a1d21,
0x63b1d21,
0x9b55b323a432d991d21,
0x162e4ad5b6ff6b7f91b428dc2d8b181d21,
0x1d6ff47486075bfd1d2157669d7bcf6798d6075bfd1d21,
0x32d03b6cc024081215f962c32a57775d27d8693e99469b151558730d8c293eadc690f3234cb558ce0b81f6908f31705c0fb484798b9e82e075baee7a0b81d6d361b03adfe991d21,
0x3eecab0b36da81da0f66d98098f6557d685db4eda176dc2c9a9d96bb53a1d21,
0x69a231934e3069f3596b3b79ac69c69c0a5ae0b9ae0a76e0bb6c85d2a42eaee85faa9ef731adb69bdddb55bfc8d191d21,
0x4ed802aedbcd65aec4ca26130c6db88c82bb6ccc01db780c0c6c1544600c4c486db313120992a6ca668a23814cd800993034fb6e00479ac0095ab258111b36db010a20c3010a60aa17036c23df13f5dc7bccd1b2d991d21,
0xa17f985a34ea33dddb588da0403f803cd89fe0100edbdcc6ab9ab52ab9ab51a85db70b06ff7b53a1d21,
0x1,
0x1,
0x1,
0x1,
0x56b715cf4b8f300f32b49d9b55b2d191d21,
0x2096fb99741983aee6a8580eb664758ba1,
0x12c79681219654985f52d8ab21a18ee8721a1a560edf2e63c1d7dddaed93d15dc0c93f194cb059341a03eec63f07bbe41185da1,
0x1468cbe929942fd243192314ad85ccc4e1e70f80008402b400e57763d8637196be98ce64bb863c4ff6bce83525311cdc83dabb627f13d89e4ec07ddbf216cd268364bc4fbe41185da1,
0x1dfbefdec1c4683de8f7771dfba4696d8dc762d8cbe7218fde539e279b50b1cfadc121739e27976171d4b761cb89f25b0fc259cf0b1a66a6f7785df1b705e7336cb664758ba1,
0x684bb425da1,
0x10e7e70efbc35cbf55807632d0203899cf6077b776c7a5fd37138fa555c1a5cee2a8cbf0f69ad73edbad5dd0e884e199bd76aefa5fbf6eb3d7d2ffb91a03eec63f07bbe41185da1,
0x9b1578bb1d166b049567cf376312d3cdf32b00cb1854f6bdd24921602b98d9726d7afb0144069818b566055f0cfd4cb0d6044f403614ac1c406bf590e889d006c6b00510fd62590c4b4e2c4bb57d112c3120efe6ff4a274600377c14c1f82893faf126adfad5df6270103c8d226f3d15af32d80db40d53b56d0156ce9dcb2b4b2b667d9cd59b4d06df6b7fb0464758ba1,
0x33299f865310bf6351b8d21ea908032f9c8e2d087b8c5e55d80b8c01e44ab789fddadd77d272c4f5cf13faa35c2d9a4d0680ccbe985da1,
0x52b98fd8cc7d5b31f5f5fdd76fe8f637cdfd7d648abf37f81ff6495de63faefdd8dbe9dc3c1efdde16cd26837dde16cd268351b7c8d01185da1,
0x6c74b1092179c0e9b6b13f15b13c8027b80debbfd72d85fbbc2c0de07e0f6fd81fd4cef93342edb79c1c2eda794e368166d41b6a17d2daedce8758ba1,
0x5daf1db8df4041c79382f7e7c7f7bcb49a7007542150860cef650cba4318b956ce56c05caca1e4f121a4c98038a24f6762e428754cef62e562b7f90a287d1e2fe927d563c27eedf509fab64ab7fe52d95153915789fb03dc3ccb03dc380ddab1c8004a2148f9bdfe0189487010f46a747220ec7d17ca100f9431514f8435305637cc1beb090d0b03d631aa1be2958e82403ab1f03f5c7db0633d292d63ac783dae3530463c18cf4a63c14198d91f0363a47b23e63d8e63d8e63a47b418c8f4e8ee8a5694ac3b06ab58f55ac77d7d2c73f2768e9a363d2eb7a5d6fa0e68149c928204ca8895399e1e0e6e4ec78398367368c35c3467350fca39a6639d7666999e6d9cd57b1b4d06db55b2d985da1,
0x62dd53fbeea1b979746830d975d53dca430e50ed95b2a89aa7aeb7690ea7b3737795734d131759b44b271a90e630e18c631a5d634baec9c8645ed9c6fc498eb3d8f9254de0e98530a319f0c731d1575c45d63378a677b67aa6fb00384b4ef792148397b670c2c2ef698333ab1430e2e50c38ba1261c879ca1fb67391873243bef37e63b2750e4318718720967667b92f2e380f72f64f72e9ee7bf1ff8359d89e8bbdcbed6b0b1eaab19bdbe25fff5f2f21719eff5821df5c84e6a5e4cbae7314d7e46abfec7fdedff9788708d064c0ee8f2fca18acd3a442ece2eace020fcdffe2dc5560179702cc5bacd4b6acb96739791476ac18faee550b03bc38f132b22307ac2932e593387b403eb2a4c201dd2a7b140e7d7f6f6fd7e894f0e52d421c0b33dbcd2ac167febe53da160c0ecf785616164cac04ff027bfaf9ec4e91ee5de45d3bd4305ff8fffcf035f9e7ff5c1324c8040ee83539bcd284c1b0990e76e509c45cfb4870d52d09013d0f207041a41a213e15d92b881e6020dc35795c82f105735742869efb3f2e37aa0d9e268375b2d985da1,
0xccf61950c3986187449ca46ddf937f47e2c8488799d89fbf3f4e673f94be28cefc4fcb2d198cef89f8cc4fe73fcca2b3bccc4fc1df32e5a0a2d8c6f91a88c1ad1a6f0ed0f4249cbf64663b04528831237de5397e72c8bb2e51df39a883bcc077e48c4779871393c9180efe4fce1117fabf0988bfd5f18e1d1124cbe7e5cbf175f64ae4891735c91733908fc92729deb77c91cfde5d31c3ae59180fe31f392387522519a7d238ef6ef1d48fe5f3ff50d49cbc8bbf5c4be576726ec8e0c87e582916e68975642145a0d4c7ccc74a35c5168a47c943d2a1ae68a47c943228f12745eec8c863c9128a875aca29190d439cc8791a4db9d92685268e9290d6929396468e8f268b624c83411ce7410b84782fd10b11d4dca97d3757691f7d296f1f377b0357117ebcd01ae5efaf3405fb5bfd83edce8758ba1,
0xe67c542ce64a39928cb6f256fee7c11fcf37bb1dc3f0f0b9cacb9b8b85dd8f49299cb9e06094c3d55c66141133c4cce7f63f254b0e29c9f6e4dfdefefd8fa50e11a514f411ec29d2a9725caaa5e0ee9c6f7838f884609baaf612b63d1495493ddb5c7370ce3f962cc525e36221b9213ba181a221b5429ca099542f9513c5743452e1f35cf335ec6c7bacf335ec6c7bfac7bfac7b4efad1653eb45b4befe985da1,
0x1184450b959fc228cc80f11bd881c01fde3f7a300384b17cafc48e3bf9bae1d458a22f00fdc380e21c45e01fb8701e63869501c35e01f3aa007ce8901cb8b25d5301f9c5003d428512079844d890c37666577b11bdaa7fbdb170955d25d88e4c4aa48849954ff46f788395d9910395def7a7642246a9fc8a46d8ba258bcc56192d312860428fe4cc8f3395c536c39e48a5da260f65bdf618a3522ec39078dc0626e5dd3bfe4aa7934efc671b517dddf60fa8beeef7b7da3dbe86fd264d6a4739cb5a9fa2cbf1f5f5dbe0d1073a956ccc15532cf4faa73867b786e1f873267b48f6028c2cb87a9ef75d70f131443e47307ca2a1bd1839307e21272b51ff5fe6cc1f6f7bd437ce2e4a947a29471cf6738c20c60f8cf27f0dc31960fe67f35de206a8eeaf2c983f75257fc1f92bfb07dd5e612ceba907d5af2702e647d1f75dc8e4f05d76b993991f495e4486eb93e448e4f2593c9f2664c2051901ed28345fd1dfe03f93b255d80e4acddcce4028c30814b291926eb24c301d237407480500f01d2007c86129b1a2bc95eba4b338385baf25baf244531c30e10d811e22c666f16cc2516e08dd13b1046647a28d5a68bd98333050dfcdf02916d23105c3ccae0168be1b641515fd80570d15fd8694160e6608bb8cdd76c08fd8e106d24413040a4482e307c3b49a5e9c8945fc1b4b87d92d13a664600be83f9ffbd83e1ab22bca4b5a662b787848570cc3fafc0c45cdd429136214c385017f0bf9df708f843cff2bf9121bf67ebc25b77ddb375d2d95bfd861dd788ed6dd8ed10c38211d0dcb3ecb97f7caff8469b4db655d8d2e1e04b601f32e1c0770c03c07b4e552a05b4e6403da7328af0e2f484a6022caa57c3f6c201ff70c65fa9ff17f8f7b8703ff523dee1c0ffbb6a7f1ef577c7bfc40ffcf075a72aaef5ef13d957144f903cb5d3590a6be95fe2d903cb5d3590a6bf9ac8535f7770e92ef1e3fd20601d15fdf7d2e0e950341c0cfb35ee7fc1e933f759c1ec3cc81307d750324ec7fe7ef83d8780fb65170830c3d840f137e184f025e6cb395f5d257f97ebb80f257448937b89257ef495c23898c580f8a7903d45c81f6c616f5d9bdc07b7aed45c4fc4fe1f6186626b195103257a364af31cdb87c4e33cd94137e1ccc1ffcc3c6103ea71b207cc3d5d1826d4be6fa8e37338df23f504864c3c4dcc3f8aa4c3e925261f2512a82592f23f30fe200de8a5480de84b91f12987846eb8aedf5df7a5e43744ef6bb7d7ef8745d8dee087652e2bbc4c1f5dc4cf12bb073e60e81df37b81df12b8b3ec5b864c3f050dfc3622887643879bbe3c82d8fe47e61ec1ea4c3d838138a2df78bf583f4acdf116fdfa06287df55053504ad9e4f0702d64a77bfafec29acebadef7a1d3064cf6a88c288bbb67f5f95fd67f5f95fcc6f7bd9951c0dbdef50360ea3dea06aeb0751ef50352e0afbe8504a383c1bebe0ac601ef8a3e1ddbfd47f5fb3a786516c69818c0e0821732935ccc0c25538f033c206040cfc301be5f76ff33f2edfefab3f404f2ffabe86797fd0c029833f3b119b11bebe5e0c6106fcbc03f64c8612d640a8af89ed84d9986198e6e9144a92b3c103284585b1b0651a54e844200b09630ee27d8d35f07c4e86fc4eb1df345a0375abe9f75abee2728c07d03ee05e343869a07dc09a741af13433b203f64074d79c9ae03815b341765713d17f6c457e7713a2be8bfa51764caacad517fd4fc6a67b0c0eb57ccc83edcbe3ec9679f3c719eda08b3296d89d5e78e3599d078fa0f1c7d0ef0451f43bc25b184af23bacf1f223ca2f8fb16d2da4627b074c183e92b488fbf4597d7183c253d7255b7cebfe01d219befbf3bf11953fc44654fffafed3cfd111641e6f7b82b591eef7f5c3b09bd33789c9acfb173eb977eb977eb85535b7b597d70e1194d8d1edff0ff5f89faf967a0f7608fd72e2cb6763ebfb077863dedfae5c1c441df5991ec26c4a5c2ef77e6641bb370892b320585f8d944f67d112e032e613b0337ad96f773bdf0feab20d0d6ce26236712b9e1db68ca5cf0c2517e3ee1fe3eb8d9715559f021c7871a1282650d6568f2d5795c310e333482de5c88dee46bd61a45b4befe985da1,
0x1de3ea10002100fa227f0e8034b6f7d2b214b01a5805121603c70a030a85418b92fa33ef9fc578a17ddc031147487c93f398a5dc59c428462322fc13885e2c008a178a026316031400ca256f2ca808290008519e544ad8572560601428112167001cd8cc356f2967f7bef168adf40de2a5d13f45c0de4dac81650f6bb7c19e11e0edae83c473e359f589cef8bc7839716033c73b3a862b8873f722ff2f0add10ac40d43c797eb8006a1e01a0009d705d5e20112033bca6a878892c752151f917ab9d482d512b794b6072c0ad418b0b31d90b32da644c2c4b69885c2f73eeb6dbe8c7676df4b0617717ca031042c3f4b04dd088337d8833a5f6f3c4c2f188e1c7019ed0fdac00e08958b3a5174a22c623f6c4218888fde1033dc083f7e1c5508a271b8125b29cdd87d0ea1715bc0a793f53edc4b4fb3f6e22780614f267df4fafa1f6e3cdec7e3239a58fc72593f77777d47ebe9fc8e69a7fb08c5fee99ead4cfe2f155bea88198389be9fa0da5b77fbb8e3c477de0f59f01c1efac5f033c1fba5567eca11d1aad2b4be907fbb97043edf77826fbbce263f08e2d508be7ef0318be1f0b14b306717794ac5acfbbefbe4318be53c59d1f0e1785200f945c2f0a660a6ddfbef25b3b5b64396b102193d6401f30fdde78671662f0c5e007d8af86adc3d17d457801fe2cc007f8b5afebcb2e7801f9e08d6bfaf447dadde32d863b31435ec5889fbd1acaaa2c256ca0e7ce2844fd193838c52ed659468a99e11a8f27ddf233f7ddf23c678cacd17fb9c1c7cbede7185f4f910e3d4765f050a8a26a27cc5c571bd84fd7d517e28f8289f4e345c5bbf7afa7244c7c5f07cfd5109f4a18b101a8ba3c53e626244b179317abef78981af117a8d0dd708ee461b14444d4713f4c512a3e4e01bc75be07f5d6f1efb5b7b3b0714a0fc9a9c9be280ce2a2393838f19174abc7a3f0e1f0e145c7ff9d387c0acba45c72a547c1a7d83a3d0565378f9c210e6f1f6f50df7d47c2ebfc5d7cb02f5c06883089f12843873089f053d1fd47fb2fe1d175bdf3fade43f5bbdbf0a274771f3a2d3c747a385c8994d3a6e0339b69f4e22533eaa58fdd6147e2d3e9d5fdc62533ca3f5f1b8d33fe9ff12d115be244f22fd22cf822796e2bc5a384f99f044f99c272c8344fa087c10ba2787991938232a7333e1bc7e36ef1c63776d4fe75fddb53f78eebf150b312b0bbc85199539d0fa6047967a1423f73f7b7a710b2cfe8312b28674aa69e18a24e742ef021fa67be45f387245e94033041116682b3e62bdd6b0fdcb612b61514e50ce9696622228c8bd47d5e5a45de34072738a751ca1ccfdb4e5b7970bc05b0478c95db8dfe20e1117075d445fe2d2b31073a04e8d9acb6625165563470859125bb5b64b2b35905759daeb20ae847aac591ea150ac8f4225942b108232d58112c63770e5a3d416eb1193a5165e5bae1e50496737799efe8798f35ea9ef6f9c792ff1affbbcebfcc79af54f7b7ce3c97f8d7fddce9f05a7f20ec6f7895118bc556b6327e2d4802258a193993d1193cb21bf6ba95464e23a0071c5692c52a60e821c40e48708bdf10b33da710dc39090b3080cd042fc279985198519e335d084bec85985d0338b9b5f8ce0033074917f8722ff0f06556a6b25f98eddcab875ae674967cad686e255a4374aa1bdbbe18c70e60ccae175b8c5977cf560ec2eb718b2ef9eace1883c0adb2809fbc382f1d165bb6540a0ba254fad9c3985cedbcec30e5eb1e905947ec65fa7fbf36edf9d009cddb2e728fdffb96e8ee4873270678d462763bf3e35ffa62e1b80f0de4bfe25019e31afbc70dc2b8070af86ea146db717220075176d5776d5758a2bd1bee3b54b88972a05de297f7ec7b6a99531ab5fddd8a0c694e1f87ec7cad57137e8bfc3d5796f0dc78281c20f9ae8b75778a96eacb907df083df9d84ab14abe907bf483dfb280a41f20ff0e8dd2bf2edda374afcb02f8746e95f97aaf9588b18258b744a37fc22d458d1b917b12006cc2c03f7d885db653c369452c8530e02d40d0dca009bf53f728153da8b55c395a62b10b765905e7b14437c052baa3754f22090f2954f54d42cf2ae96aec01c32b83ab838b153faff62cfd7cc196d0023846b804c08d7445d80224b34685b7dd5f5069d5edd4312855cdd5d89a0dcbf7c4d0aec2782ffde44e05297939e8fc0a44e80a36113aa599f09de350a107356e55de1b84df73ce5ff2a0f5d6acd5b7576022771f1c574aa2f9ffde321e5bc50967042660181315f12dc89817c4f1119cae4fd846439fb08e2b90799003a59c4b7c709c0507e0c89c83f076af8360d25abc270044e459387822c89309f8360e01aba0e10d5d0730c4dc422722a0f6afe29411dd7627ccad0c4de1107224a20f8426f8de507706596ac23112b282258114a5a91507627c08ff2fb1889cd8c23987a1e56c611fe5e736aa522d0fb5c2e0dd7fe74fa5daa9563ffbcb24de95c1ff7ad43d69f2fc3c9e1ee871c30de339a1fe5fa6875cdc3938d343aabcbcc36e1c6e9cd8e05e7ee05f39550629758f15cc39c3f752fd385f43c44a4a09125a22555ffe2b295b034e8425ba5bbf21d5a439606bd5a43d6733e15f99f32f99eb2f99f75fff521eb92972671b7133c0c0e22137018845ab7026e00862f4fc46fa7ea7bd551553139b5974ce9ef45e6c4df9b68032a000819dd0bb393dfcdb49c706197ce3cce9c1a4ce09423e5e38e9ef1538ff486f2324e3f0197cc6832f49d240c0eca6250226481993da655244f771541d4423d3faa70a1fc87fe9ef4f762687ed7746d5b720e0a0f4357047e8967efb3e71be889b137d2fba36adfbdba746d5f8357ecb10e82357d0ba22c5a716b119769c58367172cb12cb968bad5d468a85f2d5d468a6820f1ab62a2628144823579c5c25e2e7716d5ad09735c5ad60ad20ac6690563823c6aff38ba6786f97c17e01533a7bc17cbed5897ed7c5cecfd9d346ae25b1727bc3533d84244b57c5870f3812fc5abf671c58727ba6ffc63fd586fad5b44d5db789a5a3576acd5993f262a69d9c097c389284c1acb1787d11143d13def9c60c96b2254f770e056505c786510822a8427bb8288888d92228886ce0d6505c37c8a62c1a8e160f445b8446cd65b93dd73f22e0df74f02de5ce12e6b8bf03d34d16ba2d0956b3969f10be1e15c3f0e6bc349e1b87aafcd74705f16b0a853ada917a2ffdcad5a7be1717fee48322f72a8e53483d327477df0cb9bbc3c1495ce1f9742ee8efae4e1f9673938645e45c7ebe1168929c91b1a8df97c24f7f2ce8a6ee95dc2ba29a65748a7155e9ff2bd3fd5252534f262aacae9945cb54599ee4a30c8895fedf777c75529ef247e98befbc89c79c9692bcba4d3967177b74cef2622e685dd28b38b98a6b3335e4e5d28988d344c4b4d3cbc3aecca4f1452142594845b4a434da5db09fca9307d8597339c4ce520b613e0e0e40ea2f9577720b9742ef6f2e9f4e5f445b672f2e27c972ed9c69ae0ec2b4b4764801c39c8734f6e890a687837f6ce1e0d73740ae00c571ff84e3dc5bcb5392e1b87e1a7bb478a468f10ef2bc5c3e2f43f26b9d85a0bf2d0718e0bb6818244014b15517c4aa16282de29da54ed2c001848245542305ea4af52570ea98be5b778a2d6d94f8edfef4b59bef4f8e520f46db045889d19e0efd19fe598fca2cd2936882ec94f8028972d0936903a201f2074628894132a892b29892b2a8a025bb16525bbe113fc64bdb8545b9a070e0a5a07742ee4f5bfb573c5e35c1d96ed3e3d2d296f9d96fece4b902fbfffdd82e0eff75c7fdc7ef74e707ca454b722d49cc5afb2def8a8abebcafd5c690ee85d3984e85425c0ec5bd87ba1a458387888b08b13ddfae44d01a84e67089f5c1beba17677ebcb2103509cb49cbebf41c9a9c1c68e089da0378fa9a5a6845426ab15888190afbeb120cfd430ab343a3ebfc7a7ebe57eba111567f5dc94b42d92863f89cbea5dc867fc5d90b72f2db2be294f108e3e394ede1c252e4c6dc7e90cb700228589f373038f0e2abbef17013d80f8a5bfc7a384237d44524eff2aa9e349d44474493aa0151a4fe24991529f28a935ee8e85c4e22dc9e7c6278c33af61b5ce8a765276253a793ba386e8aa82084ac37957af11226576a59e663546c174d86b44e8758ba1,
0x104d4701909c070984f75adf8c6b7f33835bf881ea4689afda3c620b3da1cbff10901f86797b865bfc526471d226400c13ccaf406d2039ed001e55cdfe800dc3d2a37557a6561dda23b8d79bf369656eb69261480c62b1400ee5c2731c40652e5bcb5e6ea809b4093d72d2df09dcb4b7ccb9696f68e3a72765ff1b2ff86f2e27c68ba2f8f2d062df04a307c2f88305f2fc6f4389b91d1e49aba2f3633a79b18f1983265abfa357f1b560de22557c6d5fd3e6ac3db56edf4e3ea0be1dbc305f033db2a0077b07a0c30b305caca02ad16732eaf6298054005d0328bf3f0fa5817993d7ae7094d2c0b70e64f5ebbc3914b345999cae58a8b4b80f45a5cfbcd68f0e34c43ef3eeb5300bec050e2953d86514383861482e540727a83ee500b30a0168b30a4e4a0157245a8957202944ad42989f26244d14c82ef18633c9c9884bd20257d3c7c08f204e1399a5477d283095b344018be3e043e6f717c395018bd118df2022bcc68aec55af46ab4a7c1cf1f8881995b5cb72198b53b7cb72145780f181f1214b76a0ee97fa3f121aade71e203b1f1087a13068620489e2db07a3e1e213e2f811e2e1ba4ae3e3550287c225f8c5bfe2f9f1f8b811f10e01550087da843dc01d43e1e2050678bc72de58425b917d80b932dc3988860a221f0c878045c005f2702e64d2430dc15c28386f02570dda68be1a1a9137afba10915f88b4501437c42f4f00a1a5890b31c3de70f7867158b7860c62187c3260c3e188ee3267a3f45d6e1310fe6f1ae59518d6f39f90b8544f0a0ee8664c4aa3bf6bec345c2d1461feb72d76fb84a2b585adf5b22973a3e258779cdf5dda8bbc4584fca8bd6fd5ffcf3ee3ffe6fc1a89895d87372fd7b68686c34e7faf9d7843d9e20d13a257d7c4234e9e186fd235141a8a4cfa2b4880328ba108b032813081e836234a296528b39495fae03a7ebe54360173842288a2a170194894a44d168aa8bb12ddff744e5167fee89a2ce44e7397673b03f89607e8bd09308c5b2e796e476a2b03f11a4e220d1624fca2d0dd7649c35eb45b4fe41185da1,
0x233c58762e3c386638193064c2773f6e2c33eb87c13b9fddc3e0a1e2508157617078e156a80cf4af0e1fa56fa3f701c0799ff393c523cd2f1ede3494b4ba3890cadcf29dc9dcfeee1685de0195a5ba33432f737d2fe97e5566dde74e856ef76b7795ba521683870b61cd7cf0eba5e6beadeef89fa49af64abf4a36bf0f9066c6607380ea95de3635ded1306a6978416e528983a4e10eca7ebe82e75852afd4af852d2f619b1b0cb3e79fbc25584a2fb34f3064ccad2181cfde0683b4694d3ab5f68961a56f60e1a7529cf952b62a18f4d4bbf3a69e73e243f1dde0796835f7edfb3269d7d9aca5a4ac826fcdcd6528631c6950f9b5a9aac7287ec339607f9b00c83943f1de6d038ef377eb72909b4aa0fc6f28edd0778f023cfba5e8a6bf7ac3aefd14d7ef0ebf7aedf794b4ad3b4b3ec70bbeedf5de3915d3a7ddd708e2efe97f5dc866dd81ecee8aefd58ea5f65ca97db7b060a7f7028bbeadcfefa53ebf76305fa3e49a4b9bf763e1d4b5cd0ec792d13fba0b44fee7958eb1d63ec782290ee0a1fd6a80fd56abfd43f957fe0a7157fcf471fdc19b94b63ac7c1fa58e2ae9e9f407cfee74ff0c07de9fbadfbe03ef4f9d3e3023406ba7e27bae12b8df9b84cf13595bb4de06ba7e21413774f94137e2daa143a7fe835ce9f06e37e235c4df1bfa0911a0338f114e1c3f4cb78d212dc786ac26fd84de07ec26fc3f0e998e6fdd4a19e1b868189b99e90e3c8270d0313633030e3c82c0e641606e9f37a426d03f37a44eff09db4b0319e6c8aa9db09dde37e1e171b1974fe6c88a615509b9845c6dcdfbaec26f8db81a7f0f63c47916eff4ff916efc2f026dddb77e07c6f89c4da6b989af89eddfeeffb4d631358fbf37ed0595f96efe27737c4eb1f606aad4f77aa8c0e4d681a33c14bbde78bbe8eee07c6e5dc14cf76a7bbaa7fe11901fbbc4f6c9addb89ddd99ee846c777dd6d73f7df5c65fb3dd6d7b6977fb5542be5de2320ebfbbf5cfdfaa0e977a906bf85d2f7d7ee06fbae1c37ddfd7026891237b7bbf87985d0434e954059039f5c2340efcf75a072879223ba0594208b48ba39e488eea33ba95f8458555a491c392edf9cd434a226921b3bbebb3bfbaceff9d14808b9a2feb3be91133b8850d299dfa4cee44ceea9e57608d25210d921967fd8650ff1437f6432c9e51a1919533ccb227850765ef0b2c0ed13762f679b7b5ec68348b817efe985da1,
0x374fee6386d2f325dc673d1c313d182ed933ffff96adefafc03de79dbe7b32585db26e1b870ce9dc3ba740fe1d8467e585c3b78f652d8dd5c9bf88e0fffd2e93b38d20e98c9ad5f1b1f13dca7a966726ad6db576b6f28cf6ba752ad5c3c9874cf0ce9dc35999b5cf69dfa7b6118e1b27f8452ef2b4b74fe1b261ded9efb786a54f74ae1d865d8bb5e4f79397601b26a5976c9a86e1e4ec3128ae19604fc3f6bf78a7da562a8621d2dfe1cb44ca9622e9bf492a4328ad2c94214b0ae15a284af459aa81d7ec4f093f08884fdf9ee069ef4a152a28354f6062e5670c8afc45fc020699ec5cac43d8b959288b00c34ec77a78086177d60cac21a710e0db14f4850ae15a2e98332a64cb4cd5a52bf32968090b3a68097963222e5e20452cb1ad7e613858fc2c604ad8363e2fff57b1ccc0052c3159c780271e3f068095866069e8d65be0494ac3303b4949e220ec91109d295b1ffd2d163ffa595d6fc0d3db4ab0ccb7c38a4f3f546e5eae0f70622d747bef7d1174864f2160de065cccd8b70c42d8cd7ffb570368cf4d39ece5724305710d721575a50b0414d39ee075d8109b9b839fb3d40ea60753032194fde6b7527dd1de0ca7f7df78a77df787dd0a1dfb5a673c1fda7dd1d8743b4767e9b3ed6c13ede510f807bea794bc252fbed9f06ef7e970f704af037d030d3cf5b3ee1f4bf86f2e6cff86befd29b3e9efb5b3f74f9554212ad9fe9704e7bc9b896480512204193c72c645bd35dd3d938e08323aa9a21dc9c5bf65cbb2c70ad819cb176589e874b2339627bb2cb13d977c9cbb136adecac96f8896f2ce36599e884d7c1cfd848b7ccca0916f4b7cccef64a96f1f99dec9e8cc2c9385dd6f3f7c4f9eab708ae274cfd8b258ab03ccd32ac300a64b713cc2a703389cb0a933d13315b2f89d35fe0ff55c7eea0873f75852f10e7eca2060d1581fd4b08748da032b7e4b0863691b0776068a9656523c7cf4f1c45b255b4b6770e97fb03076767b949ede3fb4570faa878e0c6cf9e3976745157b035b3eac09cb4b237d211402a1f09224e21435006fa84d0aa0374bca09b04e871bb4ec73919c3b4eebe5d7eb70b5743797f270b95bddefdf2f862ded7e8f0b387381de1ab3872c61fc3c1ac8e3665ab1b261c739cc2fc4640d2434e6390c39818e68c81ce24c0d20e0e60efd084a37633995bf4763d2e8c81f4ba360658f9099c267e50e254e02659598dc725bbefa6fefbc272344cf468595859d0b3a24e0b9e47ee942fa72d5eacf1cb57ab3ea67ad2b1245027340444e2250df748a4991fdf7d2dc33d077fc3fb7fc3aa077c4552e7ff6fa7bcee5bc38a9af28102711c42609e760dbbe6b06fdf1f9e3ddc5b0706f85ad31521f876ef84d4390f878c10e90ed9f34a64fd367ca85b04fdf0e3c28780d9fb4db3e6916e121f9506d9f1616289b3ed9eadfdfb170ed81fdeedb4e8576b6297f076b6d885d979b3fb1ce77f7c30087ce721b17ecf613e97025606637398e50f87fae09cb27b2d9ea4739f60e4a499e81f4b8e739ce7e674e0353d1039f822229670d5b39dc39cc2654b7872c5cf101b35352d9cf0dce796d56cc66d3bfe5c95503a7394b9284594ec0c1ded95f43983696d9537a7cf6b59e67d9cd6a7d61a45df6b7fa64758ba1,
0x1c1d9f612e099d052303aa3ec390e963770391ecac81fb21babbf3765a60cdd681c4a9ec3ed6bce200cec4aea4e39eb2a377038830aaa7071f4439eb40d033d72d302a0ad28ad3b9fc1cf58c5698c375b410ed0660292d3215cc96199c5ae156c4115bb42bb67ca2bc153d8a4cb374c3d039c1f375a0774e99efe832dd83ba67bc65f0756cf7b088709ece19645735c9457352cfcb22b9a3b610fab45043fe1843ead825a2547eb08a2b40c0d35c3e9245116dbfa8560cb5841c30a60612d2261dbfd7ccc8914380e161cb74802b41ca80e91ec5d7cfca7898ac1265778566031a7496ae6884dd9ef1d82d9ebbd8d9dbb074a0ad51c245601f800d4b01e9603d2f654bdefd97cb4181115ad5742b99d6ff0c530fd75e69bbda58a39532dc3dee423919955cadd998dd5d2dece9fa45637775834abe6a85fa8997c215843f32d75e442beea0852115d08568ae15c528457203a81ebff88563c1d2147b289132d0ae3c270a03915aa742fec1c71cc6edd751250bfaab47b984ee421f8cc21fa17f71c17f9c164d06db55b2d41185da1,
0xb14448641d95b2c86d30d88bd00a33feffd7db7d24028c5fbfb04f6f688f21b241869636332a2c93d81a2071950a2564ae54b8a7b3c7d819e7c9cf9d787a6c3dbc9cf28a3fe0cf4e7aebd39e39a0658ae0cf817e2b9fb1e8e7f6539e64c1f5f76a065a1d0be2ec698e7a4990998125a2442cd418ac99a2fc4e79640a580879eec9998ad051cfac277d6e3cf99452c54add6f6d51d84b09fead9d8206bc73ea142ccb51747e84a4a544c5d6e22db32654554ed52aa88398b4b095e7d8ad82017c7b252a513b444cd73c7e354f1102d654ec2551507160e44f89908b2aaf8d9557953359d999d91cf64b1b3fe990e4cbb35830b01df59a979554beb2cbe2ac502540952295822958a8561c3873d98a1d438a5855a508a5fc52c4664454a1118042c84338a96c64468adbca2d43da4b4276181eaa415a5bf4a5bf0a5b14a5b22774c7a31534038720ae5a3d56f682f2ce28f4d8bab695527d62eada554c7aa5b60f6ab1eaa7d2ec305952f439997555c18f7c9e9c39d2825041dda697c9ea5e1784aeb8b1abf523023a43a80b793e12326427d3a90e08e99983cbe904aa45b2a0c2dd12bd105392b1d81a0795397d2b5ff2d6be30195bd95a2105d7a565bb36d0556d62ec143958f6462c55a8070e563052caded325a615b02ab10b6b48c02f648a412a9558c1114c96330adc10fbcaa5b1f73061755b9f664392005b6f6ce02bb257ca5d05b681d9829f795486afcca4ccc1732b132ece64ade660b33007d871a620c2b696d75df1fdf9640412eb9abd0dc192dc460cc02a0879a03302c9abc60fbb49a7a1a42007e09691869ce1896ec8ba60fb0619322d971b46413a5bb6efbd6a05e390015ed1cf827ee3f7dc4ec462b9fbee001d00ea597d70104e44ef6f64b1bbebd57b4c0e1943da8441cc499052c59c24597b097b592b44ac96f60915c140c12ded2870c74d9316c82594cb2912d646514c518c552894718bf178b068765af3fa2fc5a50e52c85fbaa6addf1cb52a0f53ed3a5b4ecba154d5b8899267e7c6954d7bde3edc273f1dee0ec7d118af6de0e08ef047ed5106d1ff9dba8ef046f9fcf0cad71955bb4c4a94556ac4371cfc2a286956a2a1bd67e1404e5623a2febfb3d6fd94a8c04c475c86e64ac69fcac88541affafcae64b259a212957cc8c2cd6be8b2bdae0495c995e2957cf509e3d68e56da0eb9668920ced710ffaaa219dae21ffd383fc73c1fff899e88578e9bec9567264aba2bbfe9b0e4cfb744cd117413d1014c022cfcf6a2427acdb72efccdb75805b6e6150721bcb057b21bab21ba670b2cf92caa4b2a7e59e9029f25fb28c37ac47182abfa67d33d254d2aa7864eb797ffedbbebf077ba7adfbb80f696d2098e08df5f9b7e75ffed1d3a5967aa793e57c621bb6be6139f36cd7edaf984e7cd985eb59afdb5fa961fe6bf6d7c1391fea587f9afdb5f309cfb0bcd828d32cf7661c259fa5b6a003d3a97cfb447569c50b17654aa7f2956dc1f2fefe6d80404ac37c1757c17692cf130e562c512af41023fe9fca294a9c37ab73c33b2ad25c12f4f714732cac1af62be0275203b2027ba3f9e88e5fd88a91911f82c7fd8a993cc59e8218bda1d05638251437c37437a77e7b05f2feb7254e076050dded82b88027f7f5f37c44fcf837ef3b61447f52bfd29138048982283bdba310a077b453162a061b90437bab87108a5480a77c06054e1bf178af00fd081bd0e1bd4bc092a96d3a57ec378002f8010e1bc0a77cfdc1bf7dfed1ee2bfebefbf15c3ab153d99904f5104ac603e52161441251a8fb54418b12177d170367562d2c43a09cfd9603170c9650c270ede2b8c187ccc57199d8ae14b160338164140bf6d9fb3b7b6ca7e5514889dbac02fc2959f41ded51824a0ce9303a23f80d158ae38a3ebf208a0114fc0850a01427da23f41c04110691f4201aaa23ec11aa0e8896045a446b07309a809505213114c87342c84d67404c884f66b1448048e74dff805f8c6ea0098de4b2a0263792c38232212b485ddf90efc54826880953092a04fb050247284f90ea084b50954ac47a736d8261305dc1cd387e5a073e7f2f90ea001c3f6f0f0076abda60872b16952e1d016819d6326f0a3cc10a0cf26d0a591f7f5a81dd05d99a70e08727eac5c3df4292340f2b2c01c3f0f7d009540c6255032176a859a981f3bf80add918acb19904b1b6a9d9a8fde1bef27ffa791cc10c012c00b862b6dbceb282425b768fc22b3958b8c872a287062bf5b674858a890fd9cfdd9a85c4284f2c3932ec87b04e65d956be8250fcb15883bc32ebf97ebc3bdd98256be567e7f7bdebaf92d1efcfef7bf25a3ce5e4b47cb481ce058f856b47a0c400ed11fd3f99c4a22f63976d83032b0a4be91641c10025b4784224a0e40c4a1220e3e0303166813d2d3c38184c980f4917b61787195c9eb3e72f2ba5f330bdb9396fcbfaa98a22396ed6cad79c256d96ac31f38486fc12d4f88ff2f9d49bbeacd4f397fef67fde82aff5dfd9672fa437fba968aa4b3fd77c3de19a167e65fda65bab3d18b3f88122197f6f7c34c961c870e0c9909067824fdb8b0fc3854beb92fd959a033ec3960e92d448f696b0c19f00fd877b4b123ea9f1752003d83ac35021e736dac683a643410eb1b0df5f4247d19fb0f3366f96519f08ecdf82fcb9bfed4c2ef8088c03e562a922d48bbe034c45a9177d9b8dea90e88d32940468a9f601e37aa7c00f1bd53d2267be0b2b3dc3ac3719ef9ee0303000f0b110f9ef8249a1eeae007858bebd0fc343923e9043bb297b580bf247d0deb182b0d23ebe1f2e412b80f648a81a1c7a28070018002c743a4ca92a8c57887ec73b6e7284058e874a58e87db6432962a90194293b7a1c00a7e39403e29503e5f14f1f89607bfc489f4df3505b6c12502ae4e11ce042c820f720a59a427db6090ab93846841538a0f5c4639b6fc9cb2e4f04efaf3276f33b6ec3db6faf59ff0b34272408422cdb6c371e8565149cd9f050a59cf4b39ee75179c2b65526550b66ee64d06a349a0de97d2d991d21,
0x4198dfc931a0ce8157cd2a30560af742987d14e8ede15609e156f69af0e3b2391cf8462b7b4d78022ccb2d7070ef135d3c07a59b2f8882cd94476f6437f0942c87a65133310b36d6599328893c21dd06074c71d93b7b6ff3c416176dc1695f043d99c2fe7b0c9a020ec28cfc280453d83a62b7b073faf1b0ec5f78d87d6f1ea030b3d970224b7f64b0e328d7a0651ae85991cf82cbc7dd7d701eeb25d1595134a256ecb856f7559dd9610fff3ddba99385da8a21f8e4b3990ef14262489e4e8ef6c596eaecc96733f9d043993410e1c31bde64d043cc0e60f6dd6fb6b256aaf68af6db7e10e70fafb312824ec912d1065861dd932c9f5c13eb6c42ec51a1fdd88d039090a090a8366db0eec88a90e991152421c6cb1420f7c33208d887c3212767b760764218a52d5b98c9d0f638bea7eeafb0b264356d207b56d6815ea2c31cb87d761bebb0c0b3b6e4ee1609994aa602de1f1d90f6c26556c73d9fcec321cf6412669d94ecd5b70f8908239a7651c2e4fe1ab68249d539427754e52b98108c5d70e5d7a19578caa8ebb7a192f6ec158c88ec1f88104c1210896fdd8843d94265c20ab83d82216eae21b67c1f74c862d784876a326ad9d62f46cf05e1baf0dd21786d9dddf7461b3ea76bee8cba1969fac4537439b678e3670f4728239c118e91ce87f4da3d0793e1a121a9e18afe42108623a707f3def84e250ba704139ed0f42e9c1fcc26421107e5f9383e97cc120e0826bcf958ccf4f4a0fdd925a87076ff2c1f6d8742676c533392105232672463e452325bab9221ff5c4bffe1747fdd997f8fd503b609c2732fb6fc2e8fbb307b660fc2133b7b6eebe8ff03af084da382709b474e7fd7bb0321444e7fa06fa2e7da3f53c639f8503e091cf96d15eaa65f35f2da2bd54cbb14d9f1591f0aa52ccbb14d9f16f997629b3edbd8678cea5bf0710ccf6cec8e664cbbb173e6cf2e7c3983fb6743bb332e31c41287ef6ecccbc1287039cb7a98487ab1588e7eae183f67ebd9b204f060ff5eca7bec8e412f5ecae7e24171903071903383206cef039ecab27b5cfb3501ac97356a1152cacadc142e7c1594237e6b12a5cd5bc28329065e2c8adc8ab76502795bb2edbb2d3b47624fee7db7f4175af553dd426837788bb6ab7fb3a1d21,
0x38315822b8b020a820f834b06ea03ecd07511cf582ebb3829c8321b2a1c21c304a5dfb4c182ee95b8451f3ead70464bbe2bc0c7e95d856b61982ec4864fb76f48f5ae4676f7418fcb06be64bb81c482c376f4ac0209f605e4b063f3ed855ac33eb23d58edc0204ebc00e393aedc4b2da71db807c0edd2a95dd3de5fe161c8d5dfe8de83fdfee5452fe6bd778afeff72a297f35ebbf872d9dba5407c0828c1fcf8603cb6948319fc0c8c0dfc67f96de206fe33f818381f2bec0c170afb030706e0778f6fab9601c78067000397335ddbbf3c3973c1080258914befab88310dcf6c9c5e0dc118261f89c241f04c3f1717c554b81ce0a5452ef83afbd825dfaf9b025f278bc6cbe287fd9f90573e6fbc317656304c4dcc6f58df517fb128262ff77dd923742a548dc2342e55fa232e50efa23f642c877d951f71690de5dcbcaa570ba5bcb607fa7f8fbef3e7dd43c972d2bbcf1f790de5d84cae5e54a58581925633fbe32a8850e2e120634da70a24e1e2ce34fb1767586c25d54cbff30ed5fc19e61ee30a12292c39f0425846bb809628ac258005783788a9b8d072b9d91cd5033d70a74c1e3f2a4d1c033fa1db3f6f9bc30f2243fa7178a58338ecac57de9d9e861da341cf85f4cbdbb261c1bdbb261fa6db156be8e706dbf6e861d07e76dfd7b3806e8a5a8e2157f425f160df4bef83b661cfdfb7469e36d997fdb665ffd97de8a5edb32fe7ec18fdfd3b0ab3f6a5b8f6e978a170a5f1039a2fa61dc28fa12e8d5f4becfbf930615720018752d7d01c4a3a74000d6c2af8bc2fabea96a00090abe991cd1d7f3d99191f8ba875d5c1d5cbfde5fbab97f8c623f13b2120a47a12089404aa71041201522202978802212e0ced75a2910a3026aa8a1456aa94b09337289f5f19b9dae4ae0019f41eaa234a94440f0a5e51a0ab5230fb9fc838f10756a810a107962841e27462156851e42b4c2a17a54ecb4a8d2a9a44a0fd90913a09683c4e9447ec48a5ed112297c81cf8c2b1b8e7c18752e469bcc3b1b894c3f85f7894b1269d0208f112406bfeda9435ee0234623c428442f40d7db625d17d8d7428d3b1bab096dbe944c4ad34ec6ebe9dbdb734ec6ea5edb9630f34fb6da7d743b68501680d440385e2fa1a730f45851a730f4465a2e632cd3b140fd0d38d3f31871a7e652d53f63752c69e5dfa6f52cca391024253c89c083cc5c21a6f1cf369bc72222094849467020f8283f644af22b05075ad2bc4e220fc4104a83c550720f41f6a138b02080b5dad4bde00a24025b50d7c1786bc506bb106b90a23cc1788235f4bf11afa5d7bfccec896000037b241fbfcc3f661ae00351c4a5d07fc987f061ff22541ff3fc41c925c094871214b0abe7b301f64c82bf964c55afbbafa480d471bfc3fe7fa0fa5f877eff12fcfe4593d25226db3f6d069d73a61112fa2ad7dc2db6d269c8869f35e27e4434fedc4aaff9ffd3126a5a2544a3b6d6aa251ea3c3aafbd220f4b3a66926d7ff324daff3c3aafa76ceaa3d3d073e971e949aaf977ed3a36bed5aaf52baf654b89b902a5987badd4ea83b2eb04d3ff4b7cc3832fa027944fafb05fe96ff60abd57afb05ffaafec5f60bff55e4eed944f835b331f27706f9bf9e346e5c36e5e06c3c277b962aff372ef372cca5ac9dc55f8bcbcbfce012cea0ca5805cb96e3c6e7d7160378804b797c5a97210187dc12cc3f16b979fabc80bcc086ae408960d061a740a5a8fa2d7f81cd7ffa9a7fa1a7fa01fa1a78179024389a701e2428800069c7d9c7fa97a492fc07133bddb81ffc2dfee7fc49c2c6e5afa3982f6914ac3a95e952ba175aa80e5aab38eccb787974ae85e070a175cb961cb5796e15b88231665644a4bec05fd080bf89644ce202fea3c042134cfbd9e869be9f7b2d918e0a0966094a0c6e2eccb9bf512eae9f5cdfa89739bf9c5065664be22716614e2d26a5cb70250ec07c0570c89e024944a80fcfa00a576a4037496bbf3e225cb6ed494bf524a25b96e24bec25c1a5c9439e59267d54c9439e5dcbf130056bc63cbad78c809903798300dc600c2e558818b849a2ad33381975e6548b364eadf4ac78a4652c0d56d5891f950a72b648f607d755b68f1091e287e9f6b2010789f78baef290a71b7e2aeba573edf10b277e62b96d9ac95b7eacbcb6e3c6890b273caeb96b1077be7e42fe1afb03d0abaec9e2615b9894abb4ab883d6482eb213eb654b0784ebc115b796cddad548715626541eca83d550c85232e16cf3ec12e5b3dafb6542c543fce6fa75efa7da576409f90bf791b3b929295744b6790fca51395f5d3aedd4365234b6cf82e306d9fa3d1f1787d7ce2fba295d1717d5dd17e6ef042e12bc509b3b8b77f8dfe1b47f821947c854b7983e16ea4b37d3b0f71b0fa1d87b76948905d29528fb7256510ec3dbba37d9443857d944342955cdd28fdabfd60a9651fb5794b4684f0c3fb1e5f3fa16166fa73e1bb46c3fd77b7c539e7d00ddf56cef2e06c3f0489bae5d76104167c8fffc0fcd7c59f8044f2e81f94d3bdabfa428fa772775cb5716e97c20e23eb57c5ba5faf08388fad5f4b6aff401b3ff0dfee257a89dd4a18fcc64c838851f784ef3ea8413ee56c3e0656c3ef1048ca8969646544819c717d78dc5c47754804a40915b1252b2710d15d70ef492b56d2bc5f40c248ec1be81aa91de5761e9cf29bd6c3c4473bd55273c73e0bc2bfd67527b13f79e79c5b05fe2d5bafa14d05dab59ee6d98d5b99b6d56ff7b53a1d21,
0x4b871e5ba4b69be6749698d3a22bcb7ad2b4cb9acb7f9558725865b44c9bb39d33396fcab1bf64a872158e6659872a54418cbeca2bcaccba2ccb20e6b6de33f4563942d0732e65f66125d418e4ddecccb0d784e0632e71c8330a2ba28e3d170b0ad0a451ce1671d0a200de8a95457418eb94bc8a52fcaa56b5e6e966b5e548a09a5669d7594bc0dd7594be1dcfb94bc1302cd3aeb03730b8e8324308c521cc376b5f5af19338b3ee06f21987b0b35af90fb0b35aff650d2ad99ec42cb1567627b449ee7b992c96593a7b9ee657598662baf3261ec0e2cd9397647e29678bedd91175d87f3f748f44e471d7107ca843883e55f5f8903bb262e03ab24399d86198cb761843867e367607380e982259b3c7418310698e3d943ac2934e1d3061903349965ede3d9c0d390fa0e9a7f60e1a7acfa18d39de31a4c32ac9a718d64d3cc660898cd38c1a7faf8887f32d863b4d3db037655595b0876e0d9d86565d6f769ee100b3dbc3140aca2620158c544e03a4a09c462f1d825ec12894bad98bc203da0294cdfb6307d280a28ac17d7e0ea2faa5b34b597ecf003170ec6200e3834b2bf7d189a327d24b8a9953482225e043f10c52bb33be61cffd999de2452d99df67fffae020de64c62a635385931333153334c6fdc5de19c1ddb79c221d4bc0c94bc1c63034aa5647803ec5f98c578708cf4c86793380c62a632c21f0710c5690df8601889034c78b83893b4d70f0338780610e490110c28511e0e0df52c21dd2613379610ee98861e0efd8af937cfdef431e55a5860877f6acd2f50a9fe0e0c0da2f30439ba61110ac4170ebba429e61e0e3ae14f30db04805d0ae667087b6f113386390b9c3b2d50dc52485af24d40f0b490816b36ff98f27926a97fe5551b97f847ed7bf711d86488fc9ad0074cb21497016a064812c6dfe99c8f2df918080ac539392e850e4e5a80e65b9a80c9c009015aa7a460074cb0cbf72dc9ccf49464c62b3a620464fd353884b2cb4325b9374b7595fb64e07a7b1d3d6fec749b3fb1d311e6726d839ececfa462b763a4732cfcaaf0702b60fa47396c4978221ca38b2d892abc8d55cf2f6abecfa72ddf59bbe336594558fde516e1833d3d58bcfc32e8b8046390131ec6ce2eceb7d488e9208f08e95c658c62294cb708540250791c8385791e20442988089c9c892e8451293188c26686187c4256a60c413091809a8cabcc7c10643fe3dd6f1811cd49044235a08e69933c66e4a69c0c497a95ac3944ca831b5b4947eb5cabb6ba9e2daa6c3e51f18e21c63993bb546da619b6d62afed28fa34c746ed625ed676cc9e6440e14eab9ae1b93149751103b92296cfecdfe61824408296830ededba4d249229e4f451b6ca16b14e6b3b6d067d2d7b034cdb629e48c9af1825cf9f1b3cf9c5418ed49b676983240cd29f1245da9b7676f0cbbd37e1976a6f794ba53ed2cbbe8a1ef2863970d32319d1a7497796e2de39c8e678cf443a8a57aa08d9e0eb9a51137783b6644bb69c1d4087a77d2bb8f0a4c503da2b887331490243801e1c38d2e2fa12f00d034b8bebc21bf7dc0150c5224ae18a4ae10583af81210e206fcc961af02b84b8b046b9012fa70938037162bc1948481875f8aa78295038819126a6012e212748738f1f502f1c6445c88fd0c3c7b606e839981d55e06124a603c7bc798210a8297d8a5e398bd412b070ed2b8f489527a185d2c1f7084cbf8092087a620471e183edbdb6d4f96a4924b0f0b023800e51fc1a47ccb964cbfe62307db6a5d43b721ff5bc92e2249443f7ea4bf6e3e4ed9242740edc3b7b821f8c5c197d490a18c3726094924227e7d9d325c0302607cc4a49d3f0fae0498ae1b811f34919e9b62d711dfa6125d83bdb35df83ad3f5612bf073bbea473bdec79bc7c96f54e7a253c0ed170916f7cfb074f7b0957a266b9ea93c52a252f16bcac2ca2d63013defe2aabfe2b83fb0fe2b83e3361fc5707e692aa1b3e7bd84a1ce0ffe5e5fc5fc87166170792870978bf910f581c255e089e925c58789469446040658e170d6307b0d6307297d630792a7a4910f61596f5b95990a29623c59e925792451408d48a29c022a5128a88c57008e964594457a7823829382fba5eb7622833c259ef157a798bc55e4f78a797b3d807b849dacb5a7ee36774a86b96bc8f8b3c9eadbe2de5e24f42359a51893b5479c6e2e5afcbc49e846b22452d167d2819593558b40c9efd694b34a9ecca76333d19a591e1083b4a07b077b074c5293b08b15a7490821668ad38269d2d13d472a864b7e570504aa192a31a27a8e550d2ecd369a8e8d118454a232ca14a384611d2a2ae08ea115b823a851eba23a29408ebb3d7f696e8b16ccdc8a66f64fec66008a904487d2b74569aa77b67fa77e0561cd3bc495873ed4afc10a279449a34b256ec991929513f0e7ca41860897e8633fe0e213d10a9fc67fc1d3d11d916681d65b6c67d3098393b7301861db7f73083cb7f7c1ee5f0719b6c4447e0233b754e065924d94a51fc57903652997a2ea4f2c7330230e96e05324e564881394328f84639508623f04252a497d885d9a7d0e0c4841884fa18d5fefff32ffb9f9fbaaef49bfed0c2510fbd26ffb43097eba0c4edb4e80d32850877d0cbb7c37fbcfa1e8d15a62433590cd63198d9e1914408a12809380c423c223c531f2846464f28c705444705448d57c1057585bd5325f6555a0f0f0f83314f7ee022928462e297644aaac92d32a921f0e831efc2de998f7e16fd2e3df85bd29f4309c96650380c012ca9ef7f6dd3dfd90c961cd12e4c52a16676462acc425fc99a517ffe4cae97f7674e4cae97f7608e60e6b32cc41d457cc439fbf0e7e7efbea21cfd43bebf694f90d8b0b21830460158bb394392e590705c4b7d1740be5606ce622ebe7e01452df48411a158a65ad5142bf869973411e76147342b582acb50556ce2eb62a4cf645df9aee9fef2d0e4040c57d433e5accdb5b7644a03f10bb31002e566208c040be012da6f768059cea1089710e70477d11d0db50804162ab6fc1176beb680aae8b79f955bb1a4baedfd576c56eade6b4c846b9f95b4970a0043d9a19a7f7b05cfc28847343d960fc1442fefa15abe5cfe69f96993fbe576c9fbfbfaa23f4a78e4fdc0e242edbf4aabf128bfab6dc0c2f11dbd378888fb6da9a3f2b7fc7ee9124a7cc32e8a51129f553023fce08fc43cc92e64ce00c09ccbf602aa240fa80114b64022b4a2263fa76897ec20c77ec07ebf20ff517c4557e67c2733ea9fd7fc263f0a5b27eded221822acb4b8295f6904553c0cad94a635298e2394fb272119ffd9390cc64231d0d5255e5908bbec9e6300f80065ca411d288d254953e2c9f8caf804f0421d4d25fa85c2faef9f5aa5f5cf575938129c803ce33e3b6c591d95900fbce2e2a8007d919583c4acae3cd61100789406fae032d761987f8079af935cef3267c49ae2d7a54964e922549fcd87c449cd7c9ae6bac3485ac22a5bd136dc4f110f39cb9122ee25271c45c2479ce0897231e52241cfce3b0fb27eff6e85acf2112e712155ced9e4baf39acb8f8f312fde525f497ec32d76c0d799d9acede72855776e8aaf6c5dbc0d9c01c06a2f91b6edb7bf2019db76b6389c676ddb0a037600d4b52cd9f6c45bd01e9448e3177f73e71be40319843003c2097151a5e071a9e44e203b2c67cddfcf67efbc30039c00f0bf3a4e14b49c1f28916cf9fcbe5da404d2a8511245b3e42783b7b6d4b61f07fcd87a53b7a952e5a43e753217a78c3c8fc807d954cf18791f900c439db10fc1c43a96a1f5d86a244e2800f6da97c142cbc1c7152a146effd23ea7b40731c28737d459be20fb8441f19641d82fcc8030e107e7265f9f680ca1965407e2b003d4c0659018740701fb2e42332b1c00620fcd3af072b4f4d3877b1419300705fccf0e0b06789982fe6390c715950a2e684654c1ac0ed22691a576d2e7ba52ce0fedc1ed9d843a83edb779bdec7d234a1c61fe1d110ede6778b7c45f316f08f67f2393e5076fb2f9db7e2f28bf2e0924172a805b7840e14bc40a803f3c5805265fb00f90151d903862fc9424e0d4c1f652a4d4fc9f15b522152a4b65f36de1c5e53bf2add835c7de2636ee0f9b6fca0a77d2b9f3e6a3b2a69349a852da23b94501729331f11102e09515b02aabe0f8ec0880b662ae80017172037512e4c60baadb98a620555705d575d45e1c50e476005ae6282d16b9bababbb0183a5442c323f85cc8e42c3718670076a840edf87090b84817145aa170c2f9fdf80aaef01550017109053054f00141481e207d0448037d446d873115843f49621f1851cab76473ed43e90a5b03b2b5088fd90a22ad8223433a590a22a26032b1748ce51825b02b48088cc2a14181be90a120930e541a631b02b1b51b8094ac166017338588d15b045da8a22c411b6ab7c4ed1176e192f92f56cad9a48a855d410a8a92e09f688986d5e85ecde4ed92443c4e900f241bebf97fa2f97f3c807fb57de7cbfe150be5ff6d88704f64f1c92ad2d49bcdb1255ba426dba1265804081995604cb165f925a5f9270bd27b38f608d270bef927834f8be0e84bb5141353d8a3b02612fde212fd49760102da0570244024935d09be98d755424869d8e38024bf07115bb5de9ddf08a777d45a2d4f621a773174bf46bdf5abc9debbc461c45215023be284223f60e0e88c80704711fb60a82eff1014de1bfe6f21aef6d11fb876811d1825b912416b80fd0a10f16d54e3b369fe6b32f039b2bf7fb3d9c97a0b57181a2e090c212171c6020a3a6e485cc1e1c6e6090a303499d086e345ceaf6a48e4e356e317a5d347aecbe5b3e0e70d4e2beb838f5d17abf6f4c5b61932fde15b115e2e5fb761839e2c766bcc62847a5dcd3632631467146765c20baed7e209023b117a12bc8902fa23bae20910480046a0c6014a28092222545920445244723cc724c486472d690222466e0cc2239000477d7d0073822388bf714b5f044b59008c01056965694ba759e00888c847be294ba7a4a5d3034388f59c47d28f121c1f6954b2359f4a29ed4b3ecc6add03adfe191d21,
0x97bf17f7b6441f57bf8e1c6e4c12185e8956bc0ab5efdbca5af61309f4300ab5efc06fa502fa7028764301fc5df35790c07f9f77c9db637be4edef7e4edf600c49f7f4e76df38afd9b6f38481a40e6ea3952db775fabaf02e82749b6ceda418ff45db690dd429d6eab59d5ef11717a243146771174d094d57a5c39e29a1c8c2cf664e22e9859d1d91690ac519393b2515aa79542d214a130c26561626e219c4e10a5e8e64abdaf7ea5abd980cb4b164b6148292f104d95eb63812ecf972296e2d9525bc9dae42d9435284d21ae4299e4942b7d8320962c9f0c9e21692968212f2f10b10ab4b2d2492e20620e05cce296a1c842c9f0e24bb3ca5341e3991710ee87c59b341f504b41f52e3d0fd421a942932243369341efc66dfba1f089220b4c7105320160dd75fa4fbeb833e5dfefbc47714c9e3eb894074c64d24d3898b9204a0bc2c7f147103093879ab0f350535c5f4a0498a42d03017b4b490e563d92df8d94493f1585923f7e2b0164ecbf4d490164eccd2d249aeccd0e56a58aa5b21cbf0be99c19a48ac9941c19a48b52442c2f908b70bf8272e3326660a05c8a1fb26efe414098b09cfdf82540582a0a572a4239fd15f010c3743b0a86f5e9fbea3148768c47efde78df1e48611c86a1fc5a3ec44f3089de3fafed790c89e89b85b09c231cfc631113d71fbeb88489cf061fbf09c89d4390c867dc23de3f78c0ee179f443e23f608c73f487ff7ff839fbc638b5f7b5f2e097704a7ddef31eb5ff63f630f10fd0ba66cbe5aea85d97e150a3afccf8ecbc66155860c9642e150b85962ccca4bc7a5d478720c2421b0ea49f8f42c8e65a603365d472315872325a92329dff0a492a7f47e51f3aa3e717526a395b24d3bfdb3c49254fec74d072a7d73654d2f6aa8af6aaf97495023670d0e4243f2f5da1dbb43ae6dd56fe5caaa3e87ae6e28e5531cabe5cadd5bff4ab92def98fa1e1324d277843e2b8871b630faceabedaea27eca8920984d0e4904fb213247db2132930535128926a394f43719d26653c63f404c63b4d174a7a8730139644a93884d43f662a256f172ff8d29650dd8a316abfb7828b1bddaa0abf537345ee3c31515471aae1dd013fad17fb0abfaae5046ab87780e957f55d725b5d18611256dc5c981aff656ecae6e554cecd176440caa961132cb72a842b4b550c9668d50c115530f3e3eda570e6efb587b0feca58a2f643454a1e8bb9762efa29467862b84b1bb5eeba0eea5fd76991f86f5f18ac1ec944aac1ed919784cbf5f09c3d69e1e9655ef4b2af4cabd187cc8a501c3380c3e670187b891d091faf461f7db8c45ef818a0670a67f85149f629143163e1d5fc1533ea533c92b13756305dd4cf28d20860f38e9055e97b14b16949d20ee2b0fd039c3ffad179fdaf6c3b87b0ebc5ebfbec49983064f2f09411f3ec7ddab90f1660fbd0790927f2f9e87df9a97a8505fd0e6e24bfbd583d5e9aa90fb2f7b49487fdfeb2aa1dd47daeabad118d37a78675345e19d0f378204e0d1f6d2e44f0fbc17b55538abdaaf05ed7a20bdaa902423adea940891204037b7d67bfd6f2d9ef8c995e97b10bdaf773d99dc60471503a6782f59df5ed4a56cefae843ce2de30e938a56cee137bc1f29344c3a510fb79ba89bb22c5ec7ccef4ad4a91714428f4887691bac99e449f59de1322e0f865e95bebf68b3b984f9f52d2a56ceed171e0dd70b537465c4a54785cfc8f4bd97258f0b9f91e97b2e071f3ffee42b173fdb726096bb52eae8b58716b999ac64974a8b5d12a99ac616b528c12c4735c9641f90e2f47781487c2fc83f21c5f2590e2f2d7e58d75b7f5dc1037fd4fa8f644b8bb372a380e2f7c17ab9b95e8a78d8a78debbc6fc2e17be171c6e57a51a8f8907cbd907ebd507ebd13751cd62dd96cc9e51c8b764a3c4b54eca278c2fd3b28817e0b2865adb1b2235142788d2721b6527d839b8db1b2e3ecf664350ca8c9fa4f3e79e738c1b05d6ab98b2bbaaad573ccc6a530ba6835a5f4b73a1d21,
0x1292c1cecd8ffaff12ced2ced6df2c621bc88943f2c22828eded43107da8d3c449e1f5b1cca7bdba7cb867c39c4850d8ff2f8be5a944b8bf5f6932c820a7a28b232e4f4b214b4f16465c9477fa19725a190c51f5125b281a5a274564a96ec79f7e58e7e5c406f97132a5bb2d8e95f2fc653470df6c7148fa11da7a41b3863fb5c37fe5af6d4733cbc64d8ebd3c79b9f2df8fad946e7cb3e7ebdd99112a313d8a244852fa5aa2bbc449e768ee4c74f44c2e33c2fb39ae16cda6c35a5f3b53a1d21,
0xd4aebf6bad5d8a2ee26dcdf467a8818978dc33e06d1284b81d4ae9686712a0795332396b232c0e4bd9ff61fdb5cb9f0d7cf1937575909519e4a2546762e468cebc2ef2dcc3e15fc5467c112b736bc33c950519c4aa1fc4be5977251175ac4977925d990c51e142b4b145a97bfb5d497bf942980d43d4077401bd233cf0c91e580e62974a32adea1bd977d970a7696adedee5be0fd4a2eeadfa5ab7f07ea5667b4b0e5df7a92f78ee151d9b21810c8cac86248951ae3d73020c28f7b51b254d7376a6c370c20c969851b0d0df2de4437ef50df2dd46a2935d4aa8e537aac3072bd619fbd57977c1feba51a956ffd7abb1260e4c8a54a8aea5146c8f1f8df6460a6585330723303148c3209de9877b083b228190f7a61dec0d03b0cfafac3309148b230d87f4aeef0e7c6f6138574cb7b0a20cc894d4fd0a7c4cb63ed4f8681b7bbd3378220733b3a918adbc45104dd841a7226ec20d325a6616f0e77862870ef76423b59196f09bc23eb256896c45c2f99018c00dbd1cb8ecf7aec312361fcf4bf78c9437b6ca38da07e1f654387c3eca8e367efa5e21dc340fb3c9f0e6d437b9413e9c484afa06f36e6fc37b12439b50e3f3e3e82194c1ce46c862818616f522e196b0f5df628e4728c2deaba1c516f4c3deaba61f66f4dd709ac45dbd3775d6822e9ada1855d377bd5743ac3a8eba51d76c306992c33da583bd8b8bb38bb39ddec1f29b960ff64a6a067f07563f72dded47bda8f7a01cce48a5c4f583c0399e0030e7029e29a1678061ce053aae01987d8c3c90960ff079e56992d8312582406aca1967abe9789ddd4be6f687ec59feaeaeff5710f2c01c4700229f37c4f2123f564e11cc069adc3c4e9aeeae142830e52295c53ae155240f567d8b9148b172245d9e4cb64f1c51c8361546414792515151148bb806e1c8df5f1722a052912291c80c64ad5171843906f1649475324a32ca14b8b2e4d74488dd99f67356e9efac36daadfe191d21,
0x1b562935775f9675ba91bfcb357c996b57d14a3276ae37c9f0fe5c4f0dcd9abb2ca50d1736adcdb808b1356e1fb4e7cd9abf0f2915efaf457b86941d3efca357940df2fb2e0d5d074af6fca57cb35741f52e6db1d52d3e5f9b54b40ee4c82cffcdf4f9725e6da6a453f9e4b63f9be9d1cd8a5f2a0d58779bf36d26922dbfcb9ab57f9faf63276357edf40cb56c1cecc9329264fb49483c41ff2e73fefaa25018396ac26d50db39295b287394512ece7097546c2acad61ce2ea99c5158b9c9e535295f92941c41e5241074a90794a941ec220f2920f2841f2946572753be883d4a01c33ae620f7c4a14e51fbbec83f6a391078a44d89b14a8907e56fbe1be43ac861fbd9e362998393f79383d97f47dadbfc113625c1df461fb832ddaf8a20fb232732e2883cc841e20fecc14fbec21721672d79f3e499ef9620f5cd960ce5725af327e19d6fc35cc3947e642891394f6f93e7ff3ec5cf8178762bbe5adb88951ba05fd6cb2b819e21fd83df9657033c43fb071fb10f8aeb908f5be57cb272acd6ea4466257d172a752ad75b6eb7e0b9739c75788a5e375f19c0ced11e3c6fe0c52a1db8f4ede7387d632c396e880badb4c501222a792ec292e7608e0731240a4b9c587b6ec3f2b0ec940ccaf2e92efcba586651024c88324257924b0e24c437b0e24c7095faf7d6a3c44ecb77d76419f5b8a67d0734d47cf0a0654a93145419d1323f76e949931f2c3cae48720296ea898f961f27283ac3596faedde89dbb7464c199ded30fd43778b53e29da43819e1407257b65444af8d938a895f92e7086e39fce57b14a832c8ca6070cf628a1f261907549153e250392b93edec6439cab2caec8a52aa14f651532a60bb1ce54c977d9caf69839977c9148c97629e8be7e1ffe7eb103e567e7a3dafa276f6dbe16023e643914a716023e6439148b3e9cf91cf958f96eae7a22c08fae5c3047d7361fedc0afe1f8f415afbf99ff92bf3b6b9ccc15d8765214753f8582fad638173d4fa0e05cf53ff980b97d7a2f6e3249c919839121474931e23052ad2d56ebbb351c91f54e4e495b99643120c99396e49c94991534359fc85cd755b98fe359f95bae78f26f9fbedf3dba43c6ada0a538417c3196ba43f0de78b5cb5f86f3c5afc9c379e98e78b5c63c3798e9df5e6e2b77856dfa7356d78871256db84bab6892b7437956c86bb2af9c609f50f47525aef9e12b35d2ba2e1b90707b5d7608a411f222d7167e7b35db90593c15eba7e538ed682f9c5d3fb5f8b2f87f0371e2c5f08b2fbfc8de591e90a0643aef90da3f92648279fbc10a012dc50993b776baec1a121c1ed6ddc5df20883f23907f9287fcb65af72c1327ed6e1cb95e2cff6b70e5caf167fb5b87e2d7dd3f6df7174fbe0b7f650cfe0b5cfdc77e5dfead705afb27e5ee8a83e18cbbfdc597457941f484a91e1c5e287cf178a0caf1420bcba7de3e526f063ba7c84a98f0863e22d798ef335c92a39229a4a73b07c924aa492817efc49cfa9d4f26f17eff8fc73ae68292955de292f8dcf96494494e79cfe81a39d39d99192b29ad585cf36cc6add3df5e680eb7fb3a1d21,
0x7e5ca687019c02db3806ebf97540053e88a4144a91f4a309b3eb281807d5b07b33e5db2d86497d1d0fd80d124bfa92efd8c09302687bf791c8f23e1a883e5c3df0fcbb6113b20999129207353b21072a30a444c191f9c191d992c67970df7cccbf633e5c95e53c497a1ce371a9f97991244cf9719f2e32e31638d43776704e341b8f07438c89c919e06797065a63870fad4a9266a4a0e7b32287b038a76472a9295052535232843a40dbab68ef826cccf21ae667fe7a3e685fa78f5cf7073d64343c1ff30eead50a08747754c110cb6a55887e1f308463c3c60a5e1f2d33e1e436cf95621b67e7e2e21f87d67fb6c85f9c9cc9f65f1b7327d97dd862c7c7b380ec8c67819daddb2371ecc5e2ef3d63ffd9c725597b2dcc9619bcf56d97d0765fc114ecbeb1a964a2f3b393e123c958996cbf9365f5179d864e2a410a5baa575712bfc409e7021feebfab145ea93c29d499206c54f6363d6ad353789353b5e956ef20b43cf7264190a541f3e55b32d2f2642891741ca1028f6750f8f1654d4076554abdb5d2e972b1d5ccd06ef3f4b73a1d21,
0x43870abca683a72992ad4975b2a5731181423b27cc3e3cad2d91dba2b4b670f2d1c69d96242e4935584ee12b57504ad424b9db415673f64b89c6a5c60b9582ca54e8fd2d191d21,
0x4e2018c388075c0999715ad032034809997c3003388077180f2644801ee6e3a0e37168df96af93b1d2d6e80c6878a6371bf56efa835a5f3b53a1d21,
0x232faf95b46a7a673f175c3d4b4ae1f7c78beafa2adf99b497d215f549b20abea9172a50df420a92a50df44b490abc12e5254b2643c498bc8523b5454e94969681a29a2a486f902d450d0643d0a1e0ea6a2a5250db5454cd656435cad0b3476a89590d69925cac333a5862b60999cb5526921002805ac1026884142a001563600549350558d43c8a1e09a82c86b19638509643635296e2f04b69405a2835e52579345069c906a5758166ac9c020bc80526968054828d683e525ca93f5b2eb7e7664e892d29282ef674e6a6a40a5d9d059202d93a9593963aeb01734853f95e3754bf7b6a8f9732592f9fff8cbb3aa5fb7be8c33be7eabb7557326834f88bb6ab7fb3a1d21,
0x558cde64c4a345f8ffa378f46a6647929a9866f51a2c951b89bd5582bc8ee431ae28817424bc8f44deaaf23c7aaaf2394525e0d5739684881b9323590870473fd12454dc34dda069320ad24163d6c02c17276246cc10571af820adfef2e7f06f1f06b80b7ecb1cab415017415547523525a192992a9282c1559f82cb3edf741a15aa1f2e0efdcb90405c7d67fa8fa04afedf7bc6fbe0ae3f3b0571f7edbef44fae3cf2df75c7bf1710e7509e56b0685bef34ff7a16f80a7d05dfb815fef2c77e82ae3c0a05b7dd71f3549ff02dbeeb8f9a2c7217e567e232adfbdf046b8fc982b8fdec1dbef30b7dfca9900b918ad2ef357a34591b2ef46f964bdf780188d3618549940fe84a8791a34f031a9ed665bc41fcb7d09c3d43c6d623669df869e69d1a1d792ded8d52a1c6972b151265434ac9956df7954b0770740fa10057b291fbc0e34f7834e81e69f03e91515bfb78754a4be1c3da9497fd801d469f75c41f9a7721a78f726ebb90fbd5de700de6810e4ee496815aab9e44c5b829d775c7df9da3d89db256a9daf014e2aac9dee2e004c951c6e299e4c92656ac3f9dd74c8002eebf4ccd2640017c90644c8526403940828c40b7975e52481baf2b862c99298c14a9226648ab2573f416bba016ebc93b415077b7675d9dd9947ac36daadfe191d21,
0xd4028d414a608143b821d9268e8a8d0944857251a1217ea13c5608e7211e8215608d72def2158c1795622d39f29d513f421d9a74ab47f9f666ea7b767490d73391a7767cdd5cb4c573f671a8d3b5a5c93bb89e672871a68973efffc96b5d276e1c8cd4155dad6b9576b59876c935dce5a9a5abeb0a45caa3253323e59172d77cb23e57d3524b4c919515cef2bb71b8df245f8a37cd1dea8f9244a27d917ec8ce6a20ad537d24e4854ae55f8baa25ebe4f3c92b9529499e6e6934cc764ae48b42d34d1a6551f01728995a6f793ca2d53a3f3b53a1d21,
0x592300ad06ba3499a0a25c51ce5aa8cf3f5a697d90870747e7a3f7972763a53f7972177e459286838b927875d90a7416c2fa4377ba3f4b73a1d21,
0x8c161a5d7e3342d17306d758fcdf6d74f78b7e6fb6b9425716fcdf6d728e1177c815b8e5c45858ac83f94caef6e3916e394be39b5cfbf3ff0b15b70c0a9a569656ce5a96f2ad7966969bb085aa2b170c695d9c5c533a58ba62e2b517039bb81e6ab864cdc1ad13342572047185e8d681a02e408e81f5d5cdd73760a11d5d75702eba900a61c99548aed76074a986b8f1cd866bb81cbdd1e193fc8b9fbec3f9174a9bbd15d777e819b934b9b8b45eae0c185d84612eb07d6862e1e44845d5df65661d9aeab0e4e5fd94d7f83ce7f9d49e75e65af260fab14beeb60f875e5cd87583e6de6cf2e6fcdde4e5f32c1f307e595bd864b64ecfe7ef8329903924c3ce54e4a70739c49ba5ece77bb273bc445e9f7063181672053e82b078444c1f064560f09857a4450f86616f117065eda4f8638785e1ef5a783f86e1abbc1e0a05c202dfbfae6087af563f378421c8b6310e147ecc335a171818746e36185359bae6cc3c4e616caf7fd5cecff773fd0aec4297ac1cda14f3850abcd7afee85aff7fdb4ffa057369affd02b9b615eb09abaa47055c82ad7fb5e97a05737feec7fd2e9a6035a2d2c0d2b402e31863d838605ce6005ea977b67767355e7ac34daadfe991d21,
0xcc73221eb94878c18e639ccc73121f3181b02febaea2fc572959ce5743487feb19b1b0d033f5ec7bae06e21f95487a43d2ac343fd710f6090f30c0d9860560df98398c636131df6402febe0d63d8e6101a1a30f83b8814e231f06fd318d3060558f078382cc6c1c140b0502f07820eee1b27e2525f0c9fbce6a796fbcb9363c29eb94b95bf59f88bf95f11e5794403f791794477d49179f3b4fdd72b56d3461ea6da6860fde7eec33a682aa24a93432128522e50c398ec3245f44fdc0ac0b965a567260e416696b4054d30ce029768d0153f7caf8bee549a9fbc16e20ef3af39959c82ef7f3f71c488bbb22622306045daa044667686011d0addac6efd60effae23fae65099baf438dfa7684b2c9df9b077b565efe9ddba92a08bc7bf1eb4bf2ad00d94e37cfddab7378af6acfdcc18b2e80d5ab3f702fc57d182b0b981fb187e2bc0bed59fb187e768c158343458b4c08682e1ad05da08566713bc00cfc139fdebdc80b9cfef5ed2fbd784405fce3ab964446a6123e4ef40c3c61653bac2775806c6861fb2ea2f39fcc4030fd97a766c110a3f64ee220cfa7611604043956f101fbbc08954d900c3f40c3ef068dbb3309dc1501b0e4da613b1922fa7655d6d0145c499636ce70cb958b95b8bf2972b5e4d872b9f9c4fd987f4fcadc93df7e7174b037fce3054b779b565d7927771a7679eea4b0b89273a9371e8d2dbb55bdc5d89271e37e5dcaf7624e73b3e3b05414928af9d7d534cfa536b9c4fa99f4a6d7389258055b0160a05ecb6b670dda6382f620c17b173396d7b8ae4e3715cdc783b8cd787806744b95923070560c4dee1cc9656ce2e5660328de8de6306c268b803e74724962783e8e49201c1c0a9b83306030734b41534c028296356e8a4d8f24d706b1f06b535c16a2a85840c1648d716b1883ca2c6338707055aa18182c9e2ea4d20f8724dd5c312b3249a5e52bb6334ac6c9b48058d737dc36dcf9d17a760df10593adff41d8e0dfc90022e0a2da48a41e2b97894b48cbaa79a48ab1d148b32e8ae6ca3ec733c30e78febf836d651dc328fe9fb4e2719e1f9bf6736b9f373928e03e3ec33a2506642892a24e8bc5f38b78ac62583ba3bf636ec183a31358bcff7095af3f88af3fae21a2f1baba79f9eb867b86dd800a02ef9857186792593ff7017c37c22105acc24859e52c4a61115a44850456ab312c1cd1630ac0896444b02ab180500baebdd795fa8d25744e513fcf89a27d7202fb53cdc9ec9eb33cdb39ae56ab5d05c37797a0b86ef74be96fb53a1d21,
0xe821c151ff9c8c38e5be7eda0b609fbdf7ce55ae3b40582c0960e3a5616f2b43f7bef18b9f0d6859fde7eff9f8c3fb9fde7ec43f87337de81e0ae1a49933200b8a2568c3b8601c6e33981617ccb7d0e07b0c05ca49a41e9a59c56a73d0e371e851739259234484064c1ae832c2b9c1899cb45a9a5a70ae662257300b8058664d175856a6224010c1e1ec303224c93004098ff30365f195269c2359560b1ffb2fce5c3715a4aa55c39345c72a92a64283415532b00840c040d2408b956145a2da70624e3bc8982856f655cb7973a27234fc7c5dbda30372ad6155ad3ddb055b7bda7b764f79cb9f6f62e5ca7b3c7e89fab60aff39d13327ef3913dddea6b5ead46a9e7510ba6837788bb6ab7fb3a1d21,
0x8cc1415696c196c83324b60e12d2b2b06beb92221a168a1174e568f1690de84239e609a509b905a279693cae3c22f6d8cba8110710bb2c79afddbf9afbb2c6b55269096361b18c160a292583428382a1b00a56a14cf87618f7fc3fdfddfd59dd08f241505f2b87eefe2cccfb00a667d251b81584d240e90f2b512b8534332b3426f08edad0dd43ca9408e86f46e11d0de68c395bceb87047437c1a3708f3ae86e95c1a885693c1a2945a869429e215fb855cc0bcfdda68bb1429750b4dfa7ee737e9fbc2a167213474309a2eba8d052d415dd02dfb75bf68214d051e4d3bbabeb06c48beec522faeea1683c617eaf505f67855afac0d1f42c8d148844eef9f89f85dcdb3c885b369a0d1ae442d9b4d06ab657a4d50b66d341afd2d991d21,
0x52ab539c99556828b37343a9661ffc690bfbd03fd0b90f077d06a0b2b794daa7464e44a85657d8a3e2b4ad148adc95a2ac645e8edb8e302924d1730281590b96bcd8b2c7e6fa707a89ad2649a993531c364c9561cbd5a725d855ccb4c768f5202bb656968f673394aa41859699c224adb65763667dd5914b120cb4ce34bbab2c492433d5cc34ce157ab22fab1a48312beaf2b3344c1ac2028c75792d2eac624acc98084c34a4a905c95061a486058f63c164eac30a4cb27b4df1fbe631d7d754caaebb49a6c9f2b86fcddc789cc3da6c9c69c349eaeb1f40c8ae381a9790888b0aba6aa24d0bac6922d307f64e45f960fc9de81afcb07ebaf25db94cad01cd8b0ec05669c0d8d1fbbf9a503fd0aa056f050e02b228d2eb421a87655a0d35d69a2b034854952649b0b4b022ce5148a85fae8a45aea1b11c1cbf6c9c7175ec6bbf5d7713875faccf95a4f729059a36674aad405c6bb928b4defcb905b6b53a3f3b53a1d21,
0x378837bb5de5c4fb4155cbc9c8db8be4b9e2ef087295ceb4db5b8d607ae4db5bdae527c21f6b94f6b94f158bc52f73546b361afdadfe0eb162d017ed6ff0758ba1,
0x11a723e2ae7b218e66c559cf7bc8aae41d1cd04a63a21de75ba2c4a81adca6735c8e7dc21950e73d30788b017e985da1,
0x5cb41f4a7403bde3e10cda525536948f7147b0b268379b45c0bf6b7f864758ba1,
0x68a84f9888bf0c8b2a9f109b11719a2f26f50f955b2d217c9bde5a19ac9e516c17a86d0efb4b684d354e33daf5705c3a6a75a86d968758ba1,
0x723bd344ad6bc3de9a70dc9dc3f271f58bc9d224af787d1f70895e1793f70fbdc447ce1ee15488db8a7d84555c70c89c374de7fc25adee2ab4b316a2453585e1944f879f5c08136f6136f77bb26deb4ae8f547bd28b7ac56ce0faeeefffb359fe50f40f34f9fb3b7c1f5da4ff3f676f83ebbc5ee3e268c8f6f1f37b8d8dc44ce6d9bfe95c378cf7ff6f77a596a59586315bd56e286689223eef77a61fab564f9c3207e03943d23c51f688323e866e1ff4ff39c95f08cdf0803b87bcc4d845d8c5438501fc30cc076c80e51ec3e62d37991ecc94427fc71ea6c8b2cd12378b8d0c9f1168d1c7c658b320ee8b22f3245b147be8ba21c7bebf8658a4dc5a2d37d94c05a6d9873a2c88d8338d9cf196cfe3f85ced5d8e7196c913e3f9cf6cedf8f9544af8fdb6176ced39a7b3cc6b059348b817e985da1,
0x14256449096a0b6ead416df413227c9adf15689b13a1124ce44c0243e58cd1f01b41701b1313407f0372147790477d6bd08851df5af077037ad790077537c562a9b9f7c6c03589f202c000aac4de05d57a1ca8dcfdd8555a24aa7dc59f1578b12f1b8b26e2ad1571a20f1f790790c0dd6638a6c7de4fd1dd7c5022a9b01393f4bfe5bafcb8be4042581793f16e4e55f2736c573f702fc6c575ae2dc9f8b26727e2c9bc9c4bc69af361acd5a57e5ee4ef2f4af93ad657e5e1ada3cd49499cb7901f6ab8d66c25721ec6f25af2bc1e0d7897184a4d3533ca6863949739f0dcd3fcc9a5aa11a90ed1f15fe5ef944b6e5590ef944d1f718973e5e34b6ec5446d192ab17440715a3c01a7c0c954326c55e8aab8c8e6d1e8ac74773c972731ae2865d31accb6e826b9a6e33c584c6bd2b939e25125ce3c637bba4a25928e7499cedb40f4a5db9b5d9e73582e9a45c0bf6b7fa64758ba1,
0xd6bc0df4b187c4d01880a66fc56296443d12d4d05be89b7b14c0b7f0fc51944007a5bba6409b7e97302de605bc0622a9340a20b7de814459a246964f913076a6cf5e351a0085c98db1bad81adc646df414995b82e55c2e8b2e77eee2171ea68371b4d068b68b7e56ff0758ba1,
0x46b632910d6b47e4a46a537eef287a04dfdd716b634d13ede689e771f35b2ab6486d8d6c6b4def37bf9073eceb7a1b1ad8d631b28621cd76685a3650e69b0d96843d8b64d1e286b5296ceb67802d93529de1aee9cc98439ccf2da7a181aa6d203718f878d306f3406f89a0dbe185da1,
0x206ea6c13c0c8b3f70988784f4dc273941e9ba0f9b6209c277ec2639bd391509e8811c421c02819f703718e1a0594073f0fb8a34593806e059ee9b2afe0e0f00be7ec08a5e5821d096a6a83017fa34180be191c0cce7e017e64d141d60133beb5ecdf5ae81fe65757e488e58eafc911d6a84c26c0b484cef66f9ac8f34fed9dd3df66fa0d1a637b01b583e31bd8d21401da122694ea6e83c6c27f994e94e8db183f26b46111739e6b46f50c6a350b8a89f15d37ce9f4e73da433a11b8d349b60a29363173a278db9b663534f9a0234cd268360ba6c36f864758ba1,
0x6d8b5d6903db16b8cb40e3d91cc27d32f038f1b0f1367be47a61c75ac6deea9e7ff35d704c7412b5bcd41534c26b1982d75636f1b22b3134b46cb6f20f9885f4b35d4e560d5d562cac1a829cbd4c02aa54b285397aacbeef9a5372ca61edaa99cd59b0dbed6ff0758ba1,
0x4082302b17c716a23a379a02848104738d1e23de5e7e127c0411ef0e1db04824c4e447d534387d3273189962d1cdba9638df9090226de1cdb6d9b2048e1f01367f16343d2e9ec8242190918056539593b740601195646214d4466511b471cb21c84d641340ab38846c099696048e367f38aad09acb67736672b381da3fabacc1bfb2d8d9220df34a0ca391ea065b6e63437beb9a3b7224bf9fb9f63ee4bfedbdedb631e3305adedb6d93636049826c05598c9a68f8edcd0f1dbdb735bc6c7d35d93500f8e5e73b2a5cd96ac3476ce021f6fc1bdf95ac5f1f7edff27c08cfa979cbe2ae0f64260fc42b26cd96cc241243b259095ab3596c968495568c1b4d2d2156509d5a118eeacb6680f37beeae83650acdf63b012b6e31b64d0c643040c1d8d8430760fb00b5c55a3efc62f147d800a04b47c6a122dcdf427737c98c024c02428c5f22f78c777fb048540eeff6090a2af140770b77501e22e8b04d16c5423660d441b2d1d8347c0d1e23814359ff1a38242b71e1484d900096ceb3956c9810069950a2cd2d569f56c506f54324d0d21878c90f89b1918d34683605f89a0d817e185da1,
0x110094c8804852e604d9a585717cac3a8dbb0782bb15b1ba89843e97a5985a5a7ec273cc080d64c3d1ae5b1a5a6b8a4cacd92dd9dcac3deae8503f659118d89bdd82ded2c43cc3e776191bdd82c618f796221fddec6c8298fc21efeb4203dfd6a75ff473cff6132436eaf0fd44cd53193787c9a5fabf0ed5d9d46dd98cd831934c690c3a6669ad2d6bd58e7d865ddbadd58e6eac7330d8399eb36ea3298c9b235590c731ef6313630c67c931a31e3334f5b351acd2683605fbb90b2683605f864758ba1,
0x7995a5869f98f06de6dc6dd689dc5598b9634ebe8dbcd4d4b2d7f916e19ee0d6bfc8b70cf70772c55d3bdcbe0c69c2a2905cba774172e9dee58d393309a730c280d3bcbaa9294d6be239dfedba77ad7e4acdf5414f2d198392aa6f7de5a15cb60828636cdf72f83b1c544f2cfb83797aee34f42b962432c5f39762fb0e4cd3d89e58dbae5cbea5c7961440282982e75710dbbcba2bca210d04a65336e21f96521af9b317064c7d36e2c5560cd8abb82d8afa25c0a18c1d52fa3af2d8dc1d9be6330ad31d498d24c744c25984c18e630aa298c2863a2b974531d13099bc3095f18296a698a59f8dac2050f8310e8583120e0ef907065550d015503090d833618e63bee0f3deecd69ef730614aca1e7a3cc25b708b103c45f06c2635c10ec1363782d4d0898cc344c58dc18d29d726b1aa968f92653bf2b64c6497cacad625986bb9694f5dea7559cd85f736cc6acda6836f864758ba1,
0x3026362d2c30081d531e53f1653d09ae283b46c8e5afa335210c62494f8329f29f4b2084c709c8c13189711f253914d2cb78fe1bff09ffd2ae092538e67b4a2431b0613db945af6042a2c69e2131ee00bed5695c9eaaeac0c04a1da40b7377e319bbf98f70d33d6efc4350c79083149a8a6986331511860b4d5d4b4c09a8b39e14b86028c050531406260c50184d227c54c95533e95a9a88e543cc518cda00c401b1556a0151b4d2d4dbf738b31ae18dc697a16a0b78031c00a20c0f91a85811a847c2efd77285ef4ffe471703cb48937e5a457bf1886018fab1a8d0213417c084fa85df26f9b6f3d73e07c8715e75a9204143c984a63e18de246122578a18e632574693714c7c18090c34c631f16320bd83c6a10950e0d1a4c8dc68950a378325788ae053098c98633160311f7c62698f1a11629f746e362231d1356c3c5df6afa36088d738b319888db38ddc62826c55cb0159502c0d86015638ac28a0a38e9526a292c4734c0fd88c2ab33184723a6783e47ac84783cb366233466e76d6b03edb9240fb8b538fbd599c7de8888708c2311ef08788c47c1e2dccb18cc10e115a10e119c75a9c708cc889db3e08e231c76c954c2c99260ff6d11e4a65bfdcda239d7f8dccc9e0ec9207eab83c27838c88e604711cdd6aea08cc25ac7330c2d50aff6493f88f2530dd6aea88e25f12f88c2df08e2392c9b93711c97aa25e2062553145002b8b09b16eaff50c4c58aa8055a2e2c2614faec26260431514c463c188929b78860ec3526404c615c195086042030aa98e8604994f31d52e6f653d0a242c9a985266c3034ef6f1a654990c80f48f464d3801934d1bcd18c67d3a62a668adf396531cd6bd98d7ba9a0dbe185da1,
0xcc6900de1384c134905555affce8fe200a5a64b0c48ad7af9f739fa34b05557e01bf301b9f42606ead711d7aa04c0dff0cbbcb6e99c636e684c0dda393267780ab3cc04d9c4d5d067d640bf131ea0f9f56bcf9b1b2a80dcd8abf4e98faaecb77f5afaaecb77e7ec133f72dcd2dd4c5ccd52afccd9ea6c5b768ed4b6f94ed9d5c5fc6c022d6c1e539f6bb31da22af09c3634c645bdffa7c6a30c786b18d6f7d29f29cf21a63184c2ae4d2afcacb5fef7dbbf2b2d7fbdf6ee45b02375a957f56def8f6f235a3ae2dbe346368fd5d955b942a1fb38319711fee55ffdef357062ae4d44b6eeaf1660e69a3b3287dc5aa2397a2925b768fad6770ed9bda38abd9bda3ae15498dba8410ba371988abb8b8b86d8da218e998a9970aa4cb931e3131b0c745da913e0b6ed538cf6ac2e4c55c173cc6a75a9859348b7e56ff0758ba1,
0xfcb866c746c2d9bad60e8b183c45c758b1ea6bf2b7fa64758ba1,
0x2913136fb08dbcc964981e3ed0d18c3c674865bd0d647cc99945a30c78d8d8622ec91a632632a2f1ba1a36f1a663bac0c6901a7da98f1a68dbe185da1,
0x401abc5764c67a325bd0c809ba2b6ec946bc3e9925c94909a848f953a231c3591f4c631c90c68d798c619368661e3202829e8930c67af1af2190326f119f95b4326be98cc3b031cc7cca9d576ad572ea6a9d576ad5a86d968758ba1,
0x1b12409934270db1bab3131ac7ad9e7e8b86a98c30dbca526132361b63c6916c2f85ac64dbc6d7de5af75ed0b36cb664758ba1,
0x132f31941371f67ce311d8c626b884709e63e88c13118f40bcfdd85a38e3194cb0330f93b4cf32d772d196e3591193151956ae358fadca7ee616a9dcd1c79aab715a38dc5db21c585cf376c99576c9198d2b68560f699e7b6ce6b85d36daadfe991d21,
0x3bce561cb19cb7898e3718102b958b8935c5c8e36399aae371b0956a18d2a02e03053e017b095ca8b498c34a8c68d82e5405c04a756a0d7eb4d0680eb7f93a1d21,
0x18139bced6008572b539f29cb94d796f2fb39725aa15cce4fdf94d10b91fb9a9a7215a9a75f6014bd0cd394bb3bd7dbc9a7297677afab48efd0f96f76b2ae30ab36188eff14057d3275f6e26562d3bb57e8ed9e9df2bb87ccb67ed7f4a93bb879fba7736b37d3b9f53be8d00235bc4ee553272672b14ee0255d04eed4edefc09972b66f369226dee2b7be656c7ecdf11cc4d92ac53ef2b06d3198c932663951a7288dc8c794c663118c4dbc92b60d904c504c500d18d1632ac94062486bc9cb43264a734f7d6d2bd6faab99464e547b331a94c6cb73a1d21,
0x80cd4d3cd4e42ddb169b3ff63a64dfed6a1ffbea642dcab4255077d43fd328ef85bd09559de0ac9dde4dbdca3db1d51ea072677ea8f7711a06f366aea5c6a5cea177ab324863da10572daeec5984ec15d3bf20572411c145df318bbe75e3d9d718cd5e2ef357cebb25a90325731971ab7048c8857263d7792e01f6e10cc6b943b8b9aefb8b82efe560ef9fb8d000495898e4202c39256852a2efa14ac969501032a6272c9a881573059cc0929ac4a4bcc77202264a68623193bd8918031300c2e601fb9680c9b0895a007ed72fda6beac499fb01247ef1843cd2e402d2d0c66b70edfe03247de45b9682a2a6480dd76778dbf5c988fbc8b921a71af24cb55810e4c4ed01511725e434e991e9a7d4f7408338fbeab246c5431bc5cc698ee132e4c606e4c600d710fa119553283a8d93311de4468341b446546d11a02ae54c388d99aa4b4eec2d13b5a27663b2e49992b2017a776465612bd495a64a9a602f6d95b656cacd71b2d991d21,
0x4ab91217c6ae20efd47fd4bcfd0f6fa636ea68fa32243421dfb7e9973a0aacda099227c72fbca1cf9ca6a72b93ef2b0cd4e5cac33591b09f30ff9fb097887ea7d5d3e376c264f11ebb11abad1cc6f2d2e5cb235192907e8de9df35c3cd9a3139a8c92d5452391365b75cd816f9735c8fb23915ce45aa63ca7b6b61a2aae72231f4bf0530b936ca7c8a539b7958f262a53e3390b57360071ac6368c8a446392b194f6cb9f2e2ce4c2e5c922992cfaa59b8bf5c7ff3d13fd52959ee7d52999ee7d5283c55a98d7a9348b36ab7f93a1d21,
0x5c9cfac4cf278130c9923124c964cf3ff4a54c9ed8c23404f8c23406d85a023d8d7a9348b36ab7f93a1d21,
0x144a27b12b85b19ca2545f44ef211f6f505cec5c887d17cfb79b0bd9cba7b186e76717657ab82543e9987d0fa443fa4dbd25e9f7618783b165bb2bd28ffa7766f30f016297a25c8ff23f25ff15c97ff4fcfddebf8aade6f83c0b60fac52763eb9b10e34d86cd58af40d79b72726e0e4cb83ef9bc6d14ecfd82bee6c9a15f987edcd8d131fb857edb1ada9db9ba777eb9b3f634b95c10fe4e85616a9dec4687d5cf277279c98737e6c7db06173b9417215f736b8b95c9a9ca16e50bf5cdb9b5c31b11ea0e6d73439b5c1a24a140b9bdc736b9dc3c02b9b8b903a06a060b7ed9b82e801737e95c93585a12f9b0ab125f4db2e6059aab654791b2d991d21,
0x2a90360353fae05574b3119d803662c7eb0366c090cc66e3fac0d8269206ea3f18d26a3f1e38d47ed1c336cb9018944b939b44bb226336d89813403cdce69dd09ab0a1793b938f393ad4e4224edcdf9bc04179fadbbb2dbaab5a68eaae9dae69dc7b439b4493b9abf376adcd8d6278b606c71f364c358960e6d71bdf7c0a9cf443334f889e8d8bf7168f4320f68f42895a5cd9bd818e2ee25aec5b07d2cc5a1d05af2cc5a121a138d0f15124c35ecfe2712156028c4e71371e8ae51271a8f46e28d82ce48584d0510d0a2ba36c2d634b9e811bd2fe31350e363237a330fcdba3aa790d0d0987fc545742a4fec283e527fd371cf6085d2fe345a0ee3013c5628251de1596ff4be8dd378d2ae5be61fa9b45726b1d2f987f96ff344debcfcc3fcb7f9aa6f2dfe6a2b9844bf0d2e401f74be8ae55c1895c8080034585c9340003402e4c71f2b1118026eb602e61fb5b5e7c1693fc17f9c01c7137138c04480bce4298107202987ec304950017420a217f41dbad6e49b1fd6edd907ce62cf05fe7c48b3ed5128918ca6d52a02e3d6cec1db59a94c6cb73a1d21,
0xe862cc9621a13636e6a13e26fb7c8718682dc9b05878a65c67f7f977f722638e8bf7fb8dfbfcdbd83fbf854cc4bf3eb4d1df9fb77b477e7eb9efcfd73d6dc85734ef1dfbcba67fba5e5df9f4cff5cb0bdab033927609c77ee910f8968f35eeec02dcc02569d25568f6ef9a68feee146d03890b73e9b7dbbe0581b1300956dde16f02d1c2dcd82b182981f68b002e55260ac4ae580d4e583cb2af360a05fe716a2404c41606c71741549804c61bfe34aa3434d8fcad82682cb405ff9d1af5fe7b6eadd40bfacb53a1d21,
0x65929e64b0d3140ac5817806b1fe0ac9e28550067f7416da6dc6dc6de0a55429e7dc3e50f9b71e92019a8cc19f70f80943f05f287f74900ad00e2bc660cf3052f810aaab0aa985aee01b135dd3440f81bc8481fee92813170fc67cd309bb8a1e1570fa5bf287850f197bb9a8deee6f54d87ae1f31cc3efe33262a943d68aa50fb065287d8aacd3943fab70f8d3944a1e34f94ed528943c69f29d6ac4d3e53d579ac13253dc3f94f62331a73194eb450fca71a78cec4b189a7ca72878d3d89a70cf39db9c33d4c3ddb35573dcc6a85d36daadfe991d21,
0x1a76999c11ff1c6ffff073611ffe1ff0f7e0e6d39384c7cf9b79f3c71f5f9ce611ff5ca9b7d7e729d8e05bb3bcc74b3b85ba9b10f3918397ece1073416ee9f4ec5099de38cee40fd9bc2de6dd73a6c71fee3939207caab4e931e95a74fa59df6efb016f66fbf683c6b37dfb41b16fda0d4d8b763a6c6b62e9e6987ee6d8bf78ae9169820cf98185cfa453f5ad8f16c50729ff15924d7e90615cde2b2483d8ba45b618b41dfab9e6ec68320e807b6487b61420b25b1c6a668505bf51b41ad07ba0c296b334cc8374e83b0b53455e4f9874fcb4ce9e0bebb34f6ad54cf731a94f77b56aae699ee635294d36ab7fb3a1d21,
0x80803cb95e80b99cf8e68081dd3da43de07b1b9944f322de03ce002f347e8f9c2f00529ce97e94ae34bc2940d2d2f000b9f00d64f39813901e000957204d96c7d720459d29ecca9346d8b3b1af187c3336ced999e44e781daf6349acd068b48b697d2d21,
0x1f0e3c785e4e83b725d69dd244d75b146379744f3aa4b99ca2739eee6a7b39cf47bba45e0cd579718c19aaf2ebac19aaf2f95066abcb8f2e54be9aaf2f72fa4a5397975e02f0a5d272d2af695730ec5b78a528846defcb2956f7e59f1395e8761ede794f2572a11ae5c91df857a1de57ca7a7281c3935572e59ea7b0efc303f33d9c81755c4020b2fc380c7c51f9552ae74be4a5b4fd794e502e704e5e311e56f0b2812a8ed1de57ab99c7b2f7359e82cdaadfe21,
0x7223c91d2488b41dea591f0dad2251e6f70f692e4f12aa539f8a4673f130d72bcb928ae67351d2ae7d94ba1d6579a3a1a974a61e545a95e6cf3b4e6337676689679a951e9e16f45e12c97ab958cf0b9ae16cda6d16fd2d21,
0xf357329287bc2e1e763f85eec7aacaf639e3b38faf08d956df53ced45a3517c946a2dd9188ba2f05d9a3ce00a42f1ef0b2f679cd70b66d368be97d2d21,
0x3b8f4e15967f3301fe679b99567f3386f58c2150af71ba2defb8f0c730967e8f1c185a6e987bee2dc2fa46bc72ce679a44b9ddb9dcf4ec522168f2e66513d80431f9261c230f37b972d9d87b9ab8514ae0cf94a6ea31875d16a3112bb85cdeea8d44a3f8de8f77b6d94e1d809d9c65650f25736d8792b9a59f17f267e61fcdca76eee6a577b6c0530f16f35a9f943dd93cb9e2e9faeb637a8ce019d3cc3e19c4a1df13c574e8cfae8b7b17ad95d9ed7791f865e44e76b3469e3a7c07af5d3bb0f76bf16cf233c33d52961b9a8dc9b1726c99845aa34b450ddea4b89385ca5bdc5eded2663b7bc459b7bc5cdaa7e1df7a2d9095169669516cf784a8b67b72eb0d94529e9e9e1da3b4a476f586d71e9db5bd3d6786f72a37586deb0de54a2f574d8f7a77a6a8b3d475dad7a3b68eb5e8ee4363ca386c59db1e51477230df552ab9b8f4f513d6d8f5ccad45e9f73892a2cf954b6e22db88b70ce145c3e0b6ef53427fdb4b62cea25db93ec4f6e7b77aef53417aafbbccf73ecc6a85b34daadfe21,
0x1dc5cee2e6e3c571e3e2723c4003c5785bf1ca16fc5735495cd88fc45af176e680c13971ac0304e5c31756ff0b60abb109cf878f750f8d00f53b6da5f094e10a7a87350bc2c52779cbe0de1716c438b74f3b7f8a76fd073b7c03b60faa02d788f2e4e423adf1ee0aeb101eca30b9dcb616ce45bf1b616e0ca21dda50a9078ae44045f30a05d3db9f9c80f470be1f2cc2115459591045844554edcd9cce45ba51eee52a53e6947ab2e9ea5e37acba78b6b3b9fca9cc080dcf8847010c008f80d616164337841dada22ec89c15594589d0f70b0117044e5b902c885cf352de88425be5be67130ef84509bf86cb339ca4a87796edefe1de5bc45133d992cc3b725e5ce044967ca2259f288a3b888323b88cf00477119ec10edca7a2243e2421dc33eab5955cb7aada633ac34f86ab1578f1487b6bd550794668ce46f397d75f4201c22378b2c8df1459c00045c315e31782c429a7c83a0397d05d6abf6ef8625e3f6dd717cf1fae355f6250e2fa271950c2dd28f23417477041f27ff4ea3387a8813e7409e184b468628827f81c5bb73447d3151bfebbb8ba8ffc5d13b03233d73735c5b51e2eaa8b287b8bfce2d2ad85bd59c7097c77fc5bd59c7097b8bf287b9278515cf75b13be7378b420e16ffabbe8f725298845d3fc6fa7e8a72ad9a14446faec92fe4a4bdc7277de829e2c53e328fd81c5b557336f027376fdc35bf42a4bfc3c75a7db8bdd181e00313e1cbee1f172000dc08fa42231f35e24184b7880dc8185d16cd556443e6e626069227e3d1a2cac4dc7f9528f4732b85906aa6271a9625cdd4e5ea7375e17333b8897a4afacaf262dab903567b97aba617cf679fd0a6c2f9ecf3ecc6b3c03adfe21,
0x2e119291bc735db2b2bd9298b3d595e7c9b7e6c870ed21fcdbc8515cf70cdba86ab866dd45b7824fff141e1f8a8f8c8b08b5722df25cfb0b540b7c362f98be9d00d1b2dc03cc9aba76d3d2fe4e41d239ae1f0e3c587ba43f70e144db9f3483b46e969e82d6e7ec3a552b470af7470a84a5c8fbf79725069cf9390779373e954616cf5657ac323c0f406270e3bacaf78c4d2a89cab8510188797bc3028a7b13e1b644e567bc2bda5fa44f70f61bc4af2f224792bf539caae41bc4f3652a3da54ad67ea8b9a0cc5d0448fa6ce568aa8428aacad1314f2272b39901df5d5cae6795576a9c67eefdb331af7b06916fd2d21,
0x2bced6d81b666bcf4fbcd8a9cd93e57f953ced39e53640bd3feedb3b52be14ad785bcde6c503295a48b582b9569faee5e5cce6958f2f4fb3c693c30eb96c9e5cb6036b767d771a5a337ba8450f6577bf5cd2b8a5e02d29045e27de08d3df5200bc112348fc10a3f2461364886caf8b4d8419dd8a775c78cad222b0e5692501293822eacfbe031f147863fd5f13ece774f95858ee95cfa454ac31fa97e80fd4bf9f746544484a90b9b8faf00ce3ebc7806bafa4aca6d5af679f66359e82edaadfe21,
0xae62ba00c0808e7d2e74f950202099cd2a7009dadb28e9eab29d872d865f39f8e3031c9cb69cac9cb6f08de3087a187919db2bc117352bc736db29c41b425cf816b8769cb8e6fd1a419737e8b53a09cf4860e975c836c50df0760ac1b4363d15cd1c9ce009cef004a7628739bdd81f9677174fdf95beb39a5959c0abc228b3bb81b0f66bf34fdff37ddf08f3ddf7fdc2d1ee039cd16f3735c23e6efbf8ae1dd3915c07871ebb9fba79f38c0de5d280a788bc3d2e54ae5fb9f34ff1cba7a0772f39dcf9a7fdd3f0bf27380e257e557e1167ad5c2fc1c9ccf613a53a75cdabc10ffe3867ff04b574a74ff8442273aa4aca1478e36047091005f98514fa53e0988f0aaae9c09b21220e9db2e9ce9ee9c46145b9b7f6b7559554f6dfc5394fdb33cf7355e82edaadfe21,
0x2e2f5fe3dcdd76b630946db03c24570afc22b0616a122b5142fb08cde06d2158b515db6421257354509084a129eaa2d20ee4217d48aa4f45755eacf3a2baaf5679fb9eabd58ad57ab82f6ed53aaf57331afd49b0de86d96e758ba1,
0xc34143233fab17094d9fec17fbe3b9fd86ff4791bb8787ad9d196341fd466c54b81c6cec713903c78ec9c529e5aae3fd6a8a5fd58f60a5b209b2e1eb1ec6e7e0de2cfd60b3fd8d8d859d5f0ff65d3fb9f58c0ac5c4e196078a0a08044b53e1531515a90104f17888b8817003e21211e3be288eabfcab132c0f552386ce02b1c3fca9520ace1ff2f94eaf5854a9437827520984a97c9e0954e0a101da185bc2f01da18000468001c5b3c45bf1e6db736dbf005b0f017d597c408c819e3f5f10011e57c9d01fff63ede3f511c006116c9cffc58fe0b67332239a3909f88b79b5556c1812f110ecf1aa16fe5b3b037379bf42d02f8ce11bc25e352fc7a46ff1b482470d2def9ce6f70f0e7e3fb3836ea85a3896fcdb227799746e0fdf0ac12148b8fcc8b3fb8ffa382277f774615d6f1d19fbeec852285b0858db70f0a28190e752fc818ffb604d43884e4789036c2aa3a3337c16351947d6f59e059b320e468a7036c138684f5a442754c550a013e8c18ca82889d1ddb760a8550b26bd41bbdcd22cdaad96a743a5da1,
0x311b7bff0c9e9bdfd8656540193ac5f77ebb33bd8848d64643d64d9a9ecb2549950e6967feef6210b509d9dd9cf9a2db286d4bb0e69d64d195341c7bbe15eea9bbf04d8a94654c36a73ba1d528d0da90f7c2a9fc526eff87e5e79a3872cfe53fe87ec548b5193aed0d9d42a0a986424ee77823353eaa193b410bba8675bdf29ffc05546b785015d691a90aaa759438e951947ecd9405ba90aaa75bc596a42a153292aa50a4aa9b27123c2a6d9c6a5431683b2a4fb8beeeb39f3378ae38aa021ec5900c3c154651f5ddaddc151e62c3234f2345bad96e743a5da1,
0x69249c8ed9d7bab49ea926d9d97a065be8e7d9e01d1a3525aa36e75e1b8b9d786b65ce2e75e1ad9736dfc47f9f795e8ced79a48cb8839bdca4d1ba00ec2db6624edb0477cf9e7f02ffbcfe6bf80fb1276e1fbe7cf3f817fde7f35fc07d893b6ced0c8dcd4edb450b5a3f4151e06eebc91f421055033d5e3d05588f1a21425803c06e046faa1425803c06e0f482e9a20cf564f414f72e9ef76ed39dfa4079c180b47947770e6853d0b47a42890a07ae36d75cd8a80f3af5ddcde179038bc0f056838579a49b68a41c093142da4cfa49e6fcbed283db05407864f93013eb2700c8785bc9cf73bb5053f27cd0a7e4d936a247b570013e99786aa5765d53e9910c109fdbb808a3f2312e7de6897d59f4c906012fabc9de357939f6f0c993bcea6af60a76aea4b6f1fed5c8f9340c9d2be4d5b6c3bff6cffa5779656efcd32b216bb07bf3197375a833b39b8e9542478a2c9056614e2dacc29f8a1b7389c553478bc236923387a460a7f059ee1e03b897f16ce346fbf3967e1fe8df7e72cee316e8df7e768bf38539e566b8224235f3d5782cd25fbf3d677ceb859b8516cb959f8036edc3f5ee2e646e1f9e43f3d66642eeb30377cf2ecb3dcea9d43663546815ab0bb6635817ed6ff6758ba1,
0x18a90fe028d2460059c34e6f1d1a8d9e3ae6c9eea00b5488dea575800880620692d12bae4b8189b2732a97a2545c6dfd276f1dfdf4ec458a02a44664473640f1679a491280fef9278044040fabc710ec59a4f8d1cdd2e6a91e3aa74b5bfddb5325ae595245b25db6e3b4464bb688dfb08bb675739bf4c5c468b739a2d324e8b4871400151b80ac0a8c46b3b5b3b05406b1775b04070498025dd20793a0c2dfa000dcd5ce6901291230045da2321b5807b9bc4242d4efd34bfd184193a619574ccc45b02a30020adf3ab6e6f110dc0adb0960e2dc12fadcb62171e019ee88ae607a8a08c6432198c8b572291b9b0d6ce2d848b6622d997c3703292e3d32eea23e69abda356465991de5dbb80433ccf401478249e5eae879e9cdf3579606723013672c0ce4602020632599180d6bbe00864e9e4b0c809b3c97b802830b2de4603a9a8f2dbe0b5705b7ec8ab2fd9b3e10460526d9c8895e595992e5892f85112286461ceb08892b8b84511ee4184111eee88914e749acc2a77e1564f6156747409292f5949dc24d60e759b9cd8668bb5b73783b4e62da4f401f97e8031500f86016d587841c344b24b6896444b2b30003cb201eec3d6d58ede0b31eb6ace95f9b80850bfb9daa801e8d23487a0601ff2fc30001f97e01fc1db4999e41c003f2df33d99e58b1ac007f33e0a03820011807c03d1a01f0279c26591e0f1bdff61429ecb643f5cc3ee128d7b2332bcc082a35e007853e8549f9468082064f2db864ff0727e2a328e93f7003c78a4fecb2332b264f043bb89cfad99bf32f6c57e2d0ec57f644029fe6e0760e71ec2d202db62ee46a9fe2df2ef8a502496f51c46d52f557c4a185aaafb27c4aaf9e519420bc5bd2df14ec01c5b3b4881e1c55785003848712144520c114832388f8ac5fa17cb66511de389cb8768001d823b688d4408ae00047871e21918b31acf00bf7b63a5da1,
0x34aed95dee5ffed783d4edcbffde44dd7668db185b7ff11f0bc3d4edcbed91a44328f16c3c7921438e6d47dc3cc9c8e4d40b41935e43b48b6e276ee51cdf079cdf10c2d08dd9c780778f7738e68f435b0473c2dce9b3db3d1526dbbb9b3de2297993e271c9af44715c023129e5e1288fc0b54366cbceecbe6f364446bdfe8b547613bda3f1dcff53a51817c239e16f65b27703f837d2741adb95e32f81fc65feaab8845507abc2db6a5791126c62c889363c5a3f1e078b8659caf5b454165b64d93588b3e790c89ba7f67e7e2247df664691ff3ec7dac5d9a2fed0a96452bd1ffe860b80551bf3d33ecfdfb676e0b186d61ece9758b4eac60963cdec64f3a7ef9765dfac7ef9765dfdca5b8e09dfb9f4b9e1a3aca5543d14ece144882916de1b03aa91bb9187a2b843380aee2377236b057c6b2870b9b914e3848dce1e1c4574e0b914b15ca0ba814aa6a9e92900f27c7814a3bcce6b3d1987667359e017cf339acf00bf7f2743a5da1,
0x2b95aff96db1f23cb7299f57b4df7085c2e69b877cb94fcb94db247cec95c0979a3de3d947d0b49b4a2ae0381b9a2d46b36dbe82a6ed53dab55336cc6b859368b686d96a758ba1,
0x294018f7345b953c81c06bc81cf19737bb2dd6739c0d7a7973d1d66b986465c8b3fa31b6d06dc8222cf0ab3e67c9673c0e19f235159af5b646ed3dcde4dd9449b6b796e638b57a7b9a36d15f6144ff9e38dbe4e4344a40e7261b21e70b9e9c9a5186c9c1bbe0cbc591850394fee481b854fee5e1c5f8199387240dc8c36531e18a395e49594ed5198f29fda1451adac8cbbaa30ec88f0f7b0f3b340e48db48b6c8a4545b48c89468323d2f3c0e791d964796e3dce62d7616932f735a5f7b63a5da1,
0x23c7e90754a0d4d0714de0b5014722f2a351c9902941cdb290a3922db8fc05c92df439abb925be87b8fd4724522d3291cdb2bc867ee14990f7728221b73c3d3af2053648cf96e2932677e7246f9ee4d9433a018e29320974b7cb79e91656d796482b3d0f26f2dd4bfae6b3d0f6d956ca2daf1dad9019590c714a338c78674673f45231ddba16731d6318ee56c809de2d71e5a1d3b6c259fbc5966e56c29acdf052ec95bec8cadf44b3f54734058dc0c17fa46f90a0528dc9237a016b27c0dbcb636c2aa9e6a0f1242dbcea8db40e0ca75e185b7829e6eb09764ed79257925796ce02a3dc5aa506b6a42b79a912d07478bbc3f7fa3b1927bd464efb6bc40ed51de5b3b14722c8bbd2d92dda3b28d47a892b641caf12ddb5ac82a25767064a2f2a3416de04a638a45ae2f1dada414682f2f1419389151ce6f0a3e6de232e6730c64a1dad9da448b6c49670c8d3cec8d7ad379bad96e743a5da1,
0x805e01d0e2d014f7dba029eff97f0a514a7bdc365e687f0d5e3ab23fcb75194751e877019ff6235977bf1df23fa8ef323f16a7bfc484e85743b1725799d710c9d16e779be24b324edfbb216a76fb43d73e15e6f6193840a28743db3c2bcd70fc2df17964a3e5dc207065e0cafa7b93d896ebc82cbc3890ed6d782df080c91ac9d979a7cbb4e4f2618c85ae140a79365c932f122da438467646b65123c20b8a4b3fe42f7cfb98a46da0b90bc35b4f38f039b0bf663546c174d6ab0bf663546c174d696d96a758ba1,
0x241c26737138f36721c710e28ed873682dd6ff6763a5da1,
0x9d4e76cecd39b6c39db5a0b73a5da1,
0x855c9dbcac9f6a72bad35cddd73ed24c9da923a5cdb773b1d6d776fdfb8e8b1f431ec6963987e4ccf8f1f4e42b2505681d955d605b2782e57da0bd175de7ec0502f85ced9737cd73cccbdcd71acd56ff2758ba1,
0x2badc9e63b480e93201720272b918c0b6da7616a65032649d9d85b024af24900d0b4073603b324a993240201562b648b66211ae405b054e8029b16ed404ce7532a6cebf376d60ad36a3d7fa3a5da1,
0xa45d8a821fa1db397379ae4ec74151eb8f91d793472da16f97345b399d5b6d3b6763a5da1,
0x6da845ad39a2de96d96a758ba1,
0x489b2811760c7c2c2226cb6da7644f65b1d6d6e681ad05eb60d76033987b0685aecb884b9d8b926d707a4da26d86d863c387b83e0c31fdcec1d31ce77bf3760c7f7076b063fb839849b3a0a937b41478f9d063c787beaed8dfaff6743a5da1,
0x339cd3a7cda80740112c199fa1aafbf3f31bc697825a5e8213b9c1bf3ed2f420a3a1ac4e88040eb0051b6d1001820624ea29f71c77aca108ed502c213ada0978550ed210f100034ec91fcea04c786f01dcec03b87ba36da10887074300d103621a3a2ec75391ef075b56c259d717b4ecf9d1f074f9b4b1ed6c60205b0d606000a883b1d5b0530216d76d0c3595b0b29500bfcca3d7fa3a5da1,
0xde3cbbcf65c9c6f1c2b9b8bb1d4e4e36ced79b4d2736ded7176b0b8513d038e305b8fb417c07784cf3dc15c9d9e15f893fb8ffe7927bf38f3ba719d0b9e3eecf0afc49fdc7ff3c93df9c79dd38ce85c3933cf735fcdeacd56ff6758ba1,
0x168db1e2121345759e0d5b1d0b4f06b6b41d49735923cb1c9780af34e85a3af63e6ed5b6d382a36b898f9df72b5d85b6ced6c39a7b3cd333ce7b1bad96a743a5da1,
0x8153b05c040838988c72a420dbabf34b5e737ea55da7a73b1a084436285bd3cf4e69b4db4e57baa7d3cbacfa733d4108f9ab7ed06ab6077576305f6348143bdad3bedb60b6afb7575b3dec998150bd54ce6b3dadfe21,
0x65379e5cc21804aae60653e4804be465bce67241cce9bc7480ce72ab992b9593c97ab99b679586d178d86d172d21,
0x4431a94aeb7ae874fd65221d66d5597e910fcac9ef2065221b9201a948867994e874de2ebd082f33df4d66f3d23564ebad75c9bbcd1e9d08175d938d2c6818ba16dcdbc6a2c95aab9d679546935b3b6836daadfe21,
0x194886e52910fca5221fbbd01ec6b468260f7459cdaa9eeb34cdb31aa349a6d56ff10834daadfe21,
0x312326d56ff041ee84293eb0d01a6fac34079bbb75930f2362730348b7a916fd2d21,
0x11a80ec2fd85f8c748807577eb9100eaeeeb3d7aee47dc577ea3ecc7957436057a7aef7eaae817bdfaa25ea89fab7baeb13d0fbc931b519c27ac15a5eeaf8914f279266e4ac3319a231a35d626985d1888a8b0899fb82ad2f957ca4a757c4b1686f7bdba30d87abad0ae816320235a35dfc64abb51a2d746b1aaee358a3375c9a6e4d8314c61b1f4c34d8fb693635987a0a2cf35c2e9b0dc6e34d70b0935c2e9b0dbadb7bde16cda6c36daadfe21,
0x598800ae51baabbcc37810180f544d107d555fd555fd70dc63a77b2cdaabfad30081030db63d773000a38f18ee559f0fae1bfa432cc0383a68a298fd859e74b3f4bd7d2e9d4fe19e0cd71ffa69887001e9a19885001facfb81b99ba1e9337410a9ba506681208519a119a666c17cd2fbd2fce97e74ce21740189b350a13ee854efd9bc4c25e4501e8dac0030f500ab19011a9c7c4fa18997e501b7579c7011ae8956326da1f308c4c7c298f6068abad58fea26341b58b6981ac4c05fa731202298af3511a9cc4c0e07901899c44e2621f41d379487ce212544acc90f4ae5707a6a266ef3890ce26c461fde094b2f0236eaab08c008962cbb377919665976ed3333953167fde9572eca2bcbc6cb36591120d00b399bc4d8849f32a19d1196c7d1549fbce44fee782e344c17ea966d9b3254daeb8d26c36daadfe21,
0x11a6269440305e81af43e6a7f02ecb95407a32bec5cccafd87fa068040d8f0fa03d814c62046bc202019a9b4ba2c76c4cd034408ca7b02e47b361e80a280c5a2cdc0ac808066ecdc1513a266f7603baf75eeba21676c7d30b3a544bd9eebe60ac161a3c55bafe78d86d16fd2d21,
0x110eeb4287b8a87faeb6e2f421dd1d443be656f4ee8655bccd06807a117368c2224232e43c7995ca679e833cc343cbd3da58a52dd6374197f233f959c6741307b1cd3dd66d98d6273772349a0d01d6bd41a03adfe21,
0xc50d736fbf7e32d0d0d07efc7ddf8c3f0d585c325be1f712df1677d0ef59873eb347754fc39f59bf60e89032e16642a1d161c34d0203f871bea650e03f81950fd39a320419477a0f2398b084eaee132c09968301fc02ac7d1de8016c3054270e260591d2a1ec99e8df19c0a26f7f40bd1de71dfe0960a4cffe8dbc4cf204fe933de7f179dfd92bfb25267ff7bee72dfdd9758f9351705e8b998d441e46935b336b3034daad7a834daadfe21,
0x850cb607ad71e1b32f63886ece3909ebfab170d0a86c0954949a6d56f500c3599a82533307b468368b9685485ea0da2e5a437d2d21,
0x14c9884a64c742a4cd8fa857682a99e8d590e9a1821def98b0402a4306b35bd53d6a35855d187e6db9563b1cff2c4c817dbdadfd5fdbf636ca768beaeb0c5858857a6b557a608a82880e0560bd23983edfe96b7c4fd2f542fafa73af5ea4e788213862c0e342a4cd53bbfe6777e146125801812ae98387d6c744c82581830150968146109835509b61561ebd0a882766dfd73af56014b6c05a40cdb8ae981e9a9eba88343043a81363aac4db6afaadb01c003d133bee7165f32928846e4039f741cfb01cf9b655bed65f9c5b6992a1c2183c390d2f07fb5b719d89cb1198e424b343f0e39a5e8638600a26fa37d0fdd9b605237559b7a1c1487bba1d55a1f46cc32081fbb05026061817430a30e0b81817f1038cf71e60a842644654ca91caf9e6735ee469361b03adfe21,
0x3f501dd603cc03a5f42a4edf15445c73b716afe22e3d403a59534300932d87753254eac40279bddd2d9bc3b33d2674bf7522640b23bbc5ff6a77443618ec6cb161b0fd0b85042a1a5b8406c437d5f08ae161b061c3a5a679a0a55629b9a0acc05100948dd5a64a923f56d5cc90da91fab6ae64991d5fabea32a46d5cdd4056a04bab84fab777d5fbaead320504fba09f76c7575537541798792bb1b30172b353afe78d26c34daadfe21,
0x623f217061220dbfc1f530c1f3706558065cca55f57e204aeead63fabf58657eaca9f95b2b60fe34ffaf2b656157a808d3df8a96dec654e34f7e4ca4634f7e58d231a7bf5122be23226583be9e788aa113cf7ea2e92994bfdcaa0705f9e7c7be146c91ebbfbfdc04dbadb7ee0d63d67b31e47be1491ebbfbfdc04dbadbe0d9806e4dbb07c180a0457c050530dbf48e69e91f0736e030236ec6c000c0c17fa99846c7554cb1efb037d01295c10d81fab6d9b7d1091886ce5583caf76e30702002ac6c6400769958572b6136d63214c02b6e1b45c40166aa01214c75b1fbbee2aac6f18155367624f327ad65bac8587b28f5b6069177d2d21,
0xc0309c703d6275cdf039c6019798e983fa8c4e226f03da3ac0deb80a93380a9a925dc24006fb92f01ea54996ac0f68c75751d1848ec188181806a7a808063a80186058006368c1d3d5a99275d1d4d5f58123a384047983811ee0c78494587eb617080f5beb9b5c5f5c1c1b07f560d53f3a31754fdebddd3eaa9fcbbd44a3d42ebe3c3d03baf987b91501e04001e000e02080d72e8033200ef203400180f0b11502639805eb83ebb82415d5c4008df88c8f8cff13500b44c80c0bd0fba553b95c4cea20cdff047130602cd5966e84132c095e89b26383a68161d095ec00bd00fd407a33366b3f98ee6d80c0f536603f4957e0d89b255f8362157957ec80ed95b792fec7597f6110195700d5ad002ac1f33fb328ab8934bf074414b8c5442afd2b5c427606122ae65e81501c1c269a8d8579a0326487b9581bea02b037465dc0065dcaae2100256dadfcfffc0d50031cc24f5cc24c002e7335151081bab065806398c71755d003280806204cb555402600093526486e3fb01d4d423ab01535090000bd5425d44201860c07108010ac49d2d499eaf49080b6f21e6cb6c81568b899500eb72bc1836513e19512c54e7b52ce0b259cf6a59a57b91a0df601d6bd41a03adfe21,
0xf664dc824803c1adb48c0783625c6ce95958df9836c947c194745b9025180d4793b1a5674db2ea34d03b8907df4664edf630861136b3acc0391a76246cece903d859f06c1d66c1f40af7be06ff2ffd23d783105980c0c5b0afd3c0df4c81bff5e0c2a04b35899727ff04aef0775f4f01aceab71b2c75196095d10b963a95d756d5c545eaeebd5d575352d783e0e65ffcdad8dc02daeb6fb6ceab1d815fc30d0f627fc68789313f3b12e7695ba82b0d9acf46db9e7615ecb136d6d98b0d936fb3896295fc82caee3f59cb9d730175cf130175cf98791a4dacdb388cd9e06f6635c6fd41b03adfe21,
0x1,
0x164f26c7264acaa32560527164b256d9ebb1c932dd7c9b214f93943dc26450f307acc094c497759ebdd64d123d89689e4d123da563dae7b9f6635469361a03adfe21,
0x2032461e87026462b301d570375c9017ab2bce4dd3d19686c57973f7e9e41c7a48c3b24125c932e4eeb92b2bc50810546a3645132bc3d662c6864cb9a56334f6d98d51b9b0b66966d98d70b66d361a03adfe21,
0x219f984880a8d8e9b43326630e423563c6ac7b19868d5123eb2222351b0d0d8d088d88c97ab0fdcc4db17542f7539b5585f73ecc6bcd6ef5de163d85c369b0dbe56ff2758ba1,
0x184a0661a644991220702f531f57a8e739cc6a5801388267eee5f54eee51b63a00833e89cd002cc39b1e778d98e86163e36b18d3940c96e23ddc3d81e743a3d3d9d0ec16918964a0d01ce876fb3a1d96e743a5da1,
0xd8fac53d870dc791f4c64e1d092c2d54269ce7d273b151c86bb879c920d1834c2b9d0ef4c84d294d1ea6fb63a5da1,
0x33ac0b0cf82b178cf94bdbba74f08274f1a1bbdebfa05485bbf472923ad6bd785404910377dab772973770042dde19e75e5d192e4cd63a1e68b14c750cf66297314c15a10587221e2e15786105860350cfc1b52452e43c5ca5c868d64852f398d0571274cd39e24e99325ad25c964854a5c3b932539e24e873920ae2473547c7b0bb775273797f2cface02f24facf3382e9b0da2e2a9eeb3cce0ba6c368b696d96e758ba1,
0xb61d1562b3a2a0e79d15353ed277c5f69329d32b9bd9ba07374c9d2653a80dd66faa653a80dd819d30d8eaecdcc91940606cdd92890ad32e39bee2e5fb000275b4658f64b0124310164957d65df7ec97ff7ef24c5330062c930cd61705a157e9d7e2d7a8564a99321566c992c330b59331cea0e8e5d4d592c6766262c0c79a02c9e82dc64eb492bc128a7fb658629ff0351f698f2753c914ff009941799d4ee43aceeb34f266e94d4ccc929ac58d03539b34c50324e9c863635ac49790e6317298ce7b5243d2501ee66c8f586df7f2743a5da1,
0xdc74bef7f240291f0e3f702d440a9181a8b93ec25182cfdfea9938c167eff54c9c60b3f7faa6573a74117e7efb9606b0dfda3fb674117f7345c7e7bffec3754dfb47f0a9baa6ff2299e6d0e0ffa7993b83ec1fbeda3fb66fb277993ebba9ddbcca612a3a2ae6da4c93bea26edc7e153a0a9874495358376982b4c6eb30e66eb24c4e661a1bb60dd34cd32a9ba99a6f21a724cb353684c8f237eb0235f5816601fadf7b63a5da1,
0x593256121d2430c964a4c67abf13737daf95bfd9d62e861a2dbe56ff6758ba1,
0xe4dc769b8fa30b999ba58661ac56d3405771e98ca651a225c1ad0b9ce99715e1635e79b9a9d263c8b4b8e82b49e82d309f3da1d1f3cc2e17b22fd25924964d24f9f193755de86eebb1930864dd5763261d74c2aeaba3ec5b9855d4f7e76855d40fd9e9dac0e4cf4d66e4cf4d81f86e3856f5ec1fc68eaf5e3eee392b40f81fd5f97a19fee3a4dc7c5619fdfb8ac33f3a0ae8210aa7bd13b8e43a2c18ceacbe770b63426165f3b85b1a131b8c2fd0c8663219ecbe2292acbec771d71818c212ee2e0d19bdaec26720f68e9b172b8356113a3158d58dc75c6cc56627215f5bf4c4e42bebb17ab0d8bd771f159305580e9ccea73dc7c8c0c05583163186dff49e7ce4c199bb34d6ad5a175ab54b34cdb31a947a8368be86d96a758ba1,
0xd63852a596144e25840b84b028b0a8237974a1266f2e9dd7616054e974e96547adc23855bad55ec2790aac6079557c67c28b20bc59641404020011371c4a4c4f17897ce8e27240ac3a48034be2e06d1c45b89487400b233d0016342c264efd4b3a06606771b200c4e276dda584846481c7fbd78671301c3583563bdf2676278f7e39f0cdebd9bfc99d89c33acf2676270ca2713aad95f627c4debc0386b08581a777c282203e9bb7c66230259617578cc4604b2c3a0237afacbd7e82cd2d55c0e33f87d2ccb76fdc1ac1c5ee75225c382029bf0aeb6b5840585c202c2e1be817c1560fe02000a1bd7bf08be42e2014dfc0117c868406740719f22f792c08e3bce155c54dfb0d17d893aa67e3d7eb5eb5ebbfc4b42093f7ef29d0aa662ee389219c7409bca7598e202e36005e9d819005327bc0484ef3ad6277f3b3a1a3f7fa10c48575b23461d19db4e7783a33b2089da677cece215388d1d0522745861cec04e6713015892e7c2aae6b648f10b8853034f1325a99a705cf051c46af34c93aacd901a02fcf50680bf7f2743a5da1,
0x1e861805016000c031e1c010818001f4bb3770f87b0c36921d68a6b37c778b7a60a4875a0e390c62526d0d641a3a6161a67e70e840efc84fc61c235b563d3a649f53189c83474149368c1d646014890aa461713ad6b89d50d085b4e356098e83de17cec2a1dcd42c8b696d96e758ba1,
0x604f0ddd85f3cf203419e42a39f60c28368eb3cf1f899ddd013c4ef4612541eb3eddda9e800b539064cf7994792be8b77c67c878b9e46addd093ac9486ee356eec9b776642e99d3ab01564babed3a247ee9402b7c85a280d6d1e5925d7d90e8c24e8fdb434143525d193a2f8eac0d5f1d3f3fb7db461b06927fa14748deca8c55b11b43d346a1454698367253160790b26c93e8ad9c54041bd98d47bea0d817ed6ff2758ba1,
0x80d04230c00ad2e021525418540cfbfdf133cfbf933cf20241b26c2174ef7f9de83013cd8a0cb0e3ff4ef7f25fb25388541d82c61b1929c1a20e83420130d903796cb0c283922c20eb02af9d6fca15fba109caa86d00cbbe0763a371c68eac0f0c6c3305277eaf984fb5e5ea9d0ecefb2c7dd93a3422e9904beefba9868886a9888e82a9327345a51eb858b79bad96e743a5da1,
0x4ebd1805c85c2ee4f1f1a36ef9ca4d1e7200179a5858001bd9a3fcefd1f8d80030b9c78d13c6ccb9a278d5b691652d5b6c17ad2cd4b4a9ab326ab41aad96e758ba1,
0x285ec4f513b27c2c3bf66e575b47cdc7dfb2c9fcdfb37281480af2b33c02bcfcd22e52d2ce4f5bdd651a5c3d29acd4b39b3b92e4059fe756b3b68f69216f3a5e096f10355fadbdedcbc9991b8556b355af566d361aad96e758ba1,
0xe56b5bd27722917a6f65ddda43da50c8da50c8d3c8dfa80ff6743a5da1,
0x1bfb9e51314658a325c8d75454491e98c763f4ca69d8f9c194a8cd84692ca4aacc731e0cf41e46bd066330d19460cd47d33d05ef3fbade7f19461ce13c6726772ca64cec2fd9f7b3ce6bded1b05d361a03adbed6ff2758ba1,
0x146bab7b51e875267167f1e1eadf2bfe8586baef4c23c56fe10baea33300b7a5c3c5ddc3c8c7530d6fe670a06e7530d6fe670b4d7461c8e47bd625c18f85c8f7ac4b88522ef60da1b98f856f6b5e154881bf7bb8dea1b037ef50df7a86cc3ac3eed9baa16eb79077752ecce71d73803dd7f20383b2e221173ae6738b3892e00f9c89a1bc200f01c1d917e41bce63ffe740722c4a279d8d44807c483b028b7c8f01ff3080beacae796571e65722c27e7cffc8fc033c2f9f995c8bf11b85b977aa15c664ac27ee1f8cae8dc2d35d5f72bbd3f6476cba42b376066e83385a6c6bcbc331367633236169a899a997341f50b88df90d611b73f30b4d5594f5f99962a62ce659a898aea9ab34a119559e1b4a115586e98b35690b8150a5c05c2c1b251b7feab0be160d0eeab0be160d96e758ba1,
0x1fabd39161008ebfc370f7090673d7ea86c2a820d83bf4de21bc371e69d23242f172841bc0d189f04be2fa219e2f0513bbcdd7c210263e030e0b48c7c06ee774c05cb8d0c3b831cdd98e7530dd24644cc6e933f4818ce6e971ba6100297c6281f9040441da7e6774df600dde4c6479659fb7411a0ec4f8293747a32b2f922991024cf0301adf9229fb7b5b8051200044dda22ec2f259b92f5200403080375a057a49491677163437606b51087cce08f46a9f3a358111138c56ee5747725d5811e4e5621e599c9539410b72845c85408a72b393b91c22a1d007390b09138431ceb31e21e4431d23c201f0d65078fc783d5661eb4487f85e8b3f0bd56666eea2aeba31b2c2e9cb37bef43a46f1d0f9d03a1e70073ab0b873e5ee8061ae989eb0523c110cb15bb31d18a3a340d60a589ee822d0f98e59117aba22fb78b3d261823c9028162148b3e5554647add2eee5022aa0793aad559477e112165f6091476a7b672bc90cb8a623c9148cb845455489291fee23f511f5b772b582b11ff695b8fd65c908117c2a95ee537ed35928ba8a43a27b2e6dd02b2475a97d3b21f9dc96765487a97f9d880a8542bdd52fb3b2eb8fd2989f10d9fbf418bd6e764ef3f7fbaa5f43694c4f941e92367706d0b9de703be779d0d432a80c7fd4bfd180156f7714a8618ffe779c94f94403bdc0a200c5cef2ae9e301180614b2949485676f87507685e777542836f94128b3c2967ac8506cb36768d3cfb3aceeb9d9e7d9d6774cec73fcd1a79f67dc8da6c36daad96a743a5da1,
0x518eb0c8d85a6cef0e15880dfd5e9b3375622e037012e4acace4ae8f96e53df737d8ee5d16f21c799a85983d661e66a68b7a1f08010cd4459e70f533d07b02abc3e6ef9457d00451313e5d79bbc6b3cef8fa7551568c407bf1f4d8a225988fe7e12cff3f0977e7e101003df0817036b0b15da801ece400707a9980a2808942e671102d1b59881e42c9b0d4ce228546d668df4d0b268351b59e660de86d96a758ba1,
0x445c6fd709c4ade65f7552db14b377aad8e71bba1b597ccbcc39bbdfb6ef0db6fe0d9bbdbba36c7384111bbdbbbd5d6c6ddf392a0d9e2a7ec5e52521b836d13c437a595ba7433d0b9a31b897e7274bb2bf33b3aadf99a3c230799d559c219665c7821a220f0419473869ccf119a35982739c2639f358dace665e6e6cac7b2ce6bded1bf582e9b0d017ed6ff6758ba1,
0x14e99bf02cccdf62f591f23bd5d6b05479236881f300e0714a41cf8a8a32e92115bf4ba545083aa0620eb759d3881809d5eae82b99fadcbbd206d2ea5c59d12aeb81911d6ab0903ceba88fa85489032eac22ce105cf5ced23aa5054f3f548eea5922c0c73f30a73f088b30ab3323981e6708b3a43981b1b9ccf7337ed66fb40d480b03fcac2cc0f088b6205f981f620604818136703ed4fa4e4fe54f25436567909e59c0cca604736641da5703306511cd9510b9f664ce8ef09ec4f5b7fd7682eb9f66e4fb13d6dff5da0bae7d99361b03adfe21,
0x2740569053a8f0f5d40a853add7baea3d8481c16ebdd8545675dc0302443c0281f7409bbd07b0b6a40176b0a0a85854566150c0c21cf015185857c0c3c9910281d06aa044d5d4c991513af248a4b0322456a5836617a74569481e12520685637a542b0ca816057a728e570a8edc37d055279f3913fb9f18dd9a6a9c6739a7bccf1a0dbede7c637669aa719cf3e31bb34d538ce734f799e341b7d2d21,
0x291b09ca0843885c2e543de39e91b048ea38f742a1410a1ee8585397399c85858f7a8f0bb2c70e5a5765a73b1bca946c10a85b2da17560552b64d568f857c7bdf3daad1f0af8f7c2aabf6872d8d9767671cb28d2beaafc72856300adbbfecbb77fe4ffa57e7155fbe5bbff27fc7bbe5352be1ee95a67ca57ce5d44b393fce92b4af8e3321153e5895a57e728349c42d68e7361e9c6a0ab5674e74eace2c2e216dce6a997eb37dd090b10f75b751adb90a1087271d5adb7a62723736f0455d0e28aceaac9cac6aea2c029158d574f5d4c4e0932855d3d76164e61728a3397a54a3a5470d351d2b9528feae59d5febd247eaf954a9c90d9426d9082816af57cab641bfd5f2ad8b6e45d4eb36ceab15b7d0fdd5b23da8fa0f819b7a0f5b60251cb3a1fe880e87df0ea31fb20df0386552b2208eaa2441bdb10ded951d0de7551a0f58f070e51d441bd0de51e421be4b9521254ac1bd2b80e92a5d51f8fce70caedeb2c5e31c71e27072a35120841594e0e4e19384ad949539fa1f20b132f0e273c596540b0a87507139e307832509cfd0fb81c08904e758b8f111c73c4605177f112164412a2efd230a7a73b33e1511320a7c73d90464dc73d930caa150c0e9cad04242606595749032cafa7a1f4e7219502c73e83c0939fa1f4e742d07a93cdd9a61edc5fce69ef33900de29d637a63c8d8a8371a0de8fd2d21,
0x29df67bc4790af0fbd74ce7a42c29d6477171647ba6748ba9d7fd787eeb74f4a2feeb43b1e1f1e1cff787d09e1fa14d75a185aae9bfa6df665baceff5aaeb9aeba8ca83d013fa59bc3e64f0ffe6150bf1e1fa175f9433aeb05eebd0128bfb202cedf759ed5e90ae90b92cdbeeb3da87bfe9e7b1fd7764073e6dfbb0523b2450a175410aea0bc342ea85d7c5407aa1fda07ffd0f7fdf0a95855285056e4046c4e9cf11d5bcabe446119e68f73127a134c46eb3dad1b66a68e7a36b6d39ddde0bdbbd77a9aa639a7b2cc1b03adfe21,
0x5736b70eac0ea25da3a8941512e67057a9e150a91bceb2ce666dfb462d60aac66df857a1260a6dfb482d669acd1621582a4b6b87befb6232bcc05c815c7a24b03d62b6d63753cdf6c0f287c92cdbede83de0972e9e8438f75c249d400874930e492378b74952e9375df6d5659c12f23aa1ba9e75baceb28ab2e2ccaf2eb15befa8eaa2ea43d28ba7ae2e46fb5c40a98e7d48e7f44fd39ed1e9efd0bfa246f993d50beeb8ba17997c7ef57846ff45eb8b41790189722eaa584b987e77b47f3beedda3d4297f1fc830ebdffc5a97c6f23e3fbc12fa344e72e691cf75d47bcbe77b47f4509ce85bac88e7e08105d6e5c56701781e5f0e17856e8251f823add761f75ab72e28c5dfdcb12909cfec05e0177ea243cba8d4b9da8fff9d9973b58b63ec0fda7e7772ea3aad87c73c5473a13cb947f84570d87a73e0d87e5581e0072ab2361ed9da710422b0473f04e72040455473c5467c30bb0f6c7c461579e73ea96699893c791a0de97d2d21,
0x181bc844f32effa7fb3d6dbf7b3ef2116a019025c4d411ea996150025c4a0eb7532bcbd17517bcb9967590a200547bb367332abf167481200a182a7f69ffee9291ad214000a6815ee50a50358adef6fe48edfc78294293dbf0014c34a8d852911b009e85497dbf919e801ed21e901525f6ffa073deb0b014843c8fa461ee948c3dd214adf8534f3b236e6f5af523491b037c8ef456fc2b07bccc644170ac1ef33190c0280a66e31619dd2eac53ef5128bfb42d5ba74cdcadea25cc5750ac8a291ac9d42a89015529f72ccadd4aadf587de1dfea9fbca568da145215d26228dd31145a30c8fac158f5eaa256f46e3dce7a28dd3d79bf3544ebd0a3e6e5c51f376815a89d7cdfa096e47a615c5c0577528bd767f3adf7fdd6a3850af10fbf772bd5ba144b03f0579565736657e28f4adca2d3cdd851444b04aadfa5115bb11d79311ba9d423753add44471c65c73bd473845a750a428a32415c94e764bd724529cf251cfc9267d9325c9926498774ff6a7bd6fbe4b44f3e5f097b9bf9b77475f37e11e97511ba9bbec6c2246759b691c47a5d585416007b0fbaa05b6e154fee3bec39fbed004623619b6115b71170dfb6b7f0a71b17ef69adfc285423850ad86fdb5be85bf6d6f846f2e8eb59655825118f734c82e919c585d1ef9c5c1cfacfb7e2561857c7bd6713d715d280f77a2cba6a728eb5ea38f728ef558248204c90b067aa489ff319471233579640e73d165e6eda753b580376eca05e3bc3ca03ae76ea75637edcf39785bc4aa57ed8b80d3b780185bef04b01c27f7efc27f9d12ee427f9d12975dba025222bf362c2b2efce9d5012cea13851c5e14907aba0bee9977f3ba11e553fbf7cef42e77e77a168bc09480ae16c98a8b9dd4ba101c47cef43722231ac7f9de83851cef7085c57502eedc943b073bd63e61fc0020c576db203bc6c7d0215db80ef10a01bc6c583b2040685bb7b4b88022d8f95bed2e303f33b98518d1310042b140a281b50063054e7807544d8fe17c7e7a64249f222be8f2024f7024fac7e39f6a0bb4f58fc73ed4168a89c93d73ccdb36f7109a5526a349b0de97d2d21,
0x1d66059cc850f1e2abf59a917292cbea5f6fd23af4c179e70c17ac695f05e78d1a57a573c68d1eebac117a21887b38ebd22ba70bab458b60f762923765543551d60ba0862acdb3a566d0f3d3b121fbec8ddb2aa88798dfd8d5d4d985fb7b5b88620d7fd2a9a08ee6c468f55214455770f6150ac451f0b9cd885aa2a7ca55da2c6efb997fd9ec2ea48f52e122bddc28b60875454f5768891fbee65ff67b0af548bd615421d557bbecf039fc5141cfdc125c5c822a7b43e29ea568d7b2218a2b8d0f32cdb8646d2f15477189e6da961b4a8d36d6d9bb28fcabc72b36ec186c353d832a314588a38531dacc58a2115128913fbda56b334bd70ba7a227a1679db9f3b73ecc6abc03adfe21,
0x645d2890f4d8f74f4a0ba45d2e67287af97856c7f96856c7c2bd36b42a15b1ed1eb9f2d39c71f01f099a73d571a0deae67e1738cfddae799e341afd2d21,
0xb4d63ac8dc4e84b08b384b0b439784bc84ce09d0b8a3a8d03b4889170ebbadaef4657fb3da9a6fb0af26eba93a98700d5ddf6c9baaa6a27592d742a910ad8453a9bae95c3c9d60aaa723d1282becf5777d944caa265958cf01e33abaa5c6757752ae9851ddbdd2c076180f19f5d14807ae946a34ac06e1cac0694a900f5d54807c9ca4a80c52942ce01f9bb872a56d0b68fca95b428a64644a3647528a44a3c8a472a5d657502c2a656495b2488b399645228ec59e0a39a551de561b167caf87139a7bccf1a0de97d2d21,
0x4c3d4dd5d6fa75ba975d738ea510571ea88f6b3ba78d660aeea68f327c78eb378ecaa351d947a9cf76f5a39d929cfb532b2056a23dacf51ea23dacde9a6a3d42cb2ced3b55975980f41ee859c09660ada0f0f5475b7f4fe9f4facc0565d66027901bcc0c02ce49b1cc8a3f26b3d618ed8f0dff68fd677afdb1f9368fd67a96cb2a8f75b763dba41a928f7851d05d47b0003d3676365d5ba51d55acbec54bd5d6a5b2f3b353d56579df6aad55b43d55b646bfd6253ec4e640acb3a2a5e8b43ecb2b92826daa622a66dea453c941813db6bfd8e2b479378ad1ea95b66589956688f559dd595ca69aa6f439a7b2cc1b03adfe21,
0x38de883b3928d685c8d3ae7636f14002e46a00101a5d6f079e3c932bca0f8a0bcb2bca05eb67b278f27c19432353343de3f14ac85029713d02150ef1955e82e9b0de8fd2d21,
0x7588de47a59254ea15b880bc406ad9c6e3f19eb23c9d6e27136817958e7e2e310bdbb34c73ca90bdbb34c73ea96699e341b7d2d21,
0x28d1eb0aa4f2e15efe7bcf5733cedcfb31ae16cda6c34daadfe21,
0x854e8a1f30a5710aed5d64992e595d26c7d87f3dd4b1fcb06a3fb458e40ad80b9d6a3e02e74958a80b9d00baa3fa8fff39d14756d51f017d47ff9e734f799932571a0de8fd2d21,
0xde34e8802b75cf4ea05da8f73af2eb796d6d0b8ea06b49546c82afddd55bfec82afdc142bb51ec96950a9759171925593ac0582c7a15bc8058c94ab24ea15a5de6fd547c28ea56e6579bf551f0a3a8172a8105e1d52b05acc0430165d6b00bca82b801d1ec02c819541590015c7a0aef351f2c81b5fcf1eff3a000d8fe1b01781591eaa3e8351f2cd47d056404158d8fd63fa8f5aeb7f057fb8f88e63260cedd9a719ff3ce69ef33bca571a0de8fd2d21,
0x42ae55128f4b0c0f4b08140a90fb080e45220eee305417f10f887a43e95d84dd8f5c5f8540bf02a0bf829e513c8a0bf247b8bf269e4f2616c7eaa4d36b7bf2600d36ee753cce33f7799834daadfe21,
0x1214cf1a0dcae341afd2d21,
0xdfbb461c4d7bb1ecdc5cdc28ea368895c30dfbad7530854ea140203b995dc01375927592d8e1b01c365101223ad46fd2f4c2b875bf763f9ce713b495601c7414c17028e98051d303a0cf05eddc67fcf39a7bccfb31af7b264ae349b0de8fd2d21,
0x138dc6d23c19c4bd432716c7a55c6040dcb4619aa7fd64aea51a8e750cdd63319df651ea20059ca363eab989e8151078b3e55d4a3ff77ad83affbd86963fee15b8b48089ffb98b132f9c513b4b2fdc7fefb532f9c7eae452e690e79a623b5710138acbe51cc74dcdf682c18bc6879870b5bd8719fbcecfe3f7bcc4fd6f229e3f7fade0e7dbcf3400a84b80561b956dea5d79ac56f0de71cece48ffade9975c4ad9e4adf8b9e4ade720bfbcc54b8a39e7d3ab7152e28f79ab6492b715ce8a8b3fd60b20f0aba906020f44b63f1320fc02ce20f9078b3b24922cec924947449034a250a80b3d479228fb8c9c082fdb1e41b1f3981724859fc5e7205f9e77311e718295bb8e7623ed1f817fb5a2d5b0a2b6c1a3a056dc5fc0bf6156dc5fe23ed1f302cf7131e4c1a30acaee6c53097f9d79eca42e698e6d54f759836daadfe21,
0x16161d36100e6e0efd303d2651e44d13039a03481619eb0cf741ee6b499798ca0eeb59a7fcf22cf6902a572b20f36e72b6ea893af60c7993f78f9679e72637669c6739a7bccf1a0de97d2d21,
0x5a348da348f62a575cebf7737eb33f6e6fac293f6c6f9fafd6668f637ebd437730da668de9b366c17c2c1aad96e758ba1,
0x5b59a6eb5aeadd23ba995b59d763cd75a1840eefdac40d1340efda8e07b142229cc242221e1cbe7ebf59b639c898f5f4e11336703b2e44f637ef750a17e97bdcc6bded132f7b9f6635ef65cf3cfdfdad4680bf7f2743a5da1,
0x3796d16cef9543c2e79ef3cf785f955de1705a0bde79ef0b82c9a0da1,
0x1bc1e62cd310ef334df38614d85cbd9a679e369a0da1,
0x39d7ce9b0da1,
0x73b65b2b349a0dee29436566cf3349a0da1,
0x6130c8f5147bb88b0997bf8c944c1168a25ff8df7378e720a229ffba8bdc3cf5cea49375b798b2c66135e04e8a61cb19b2b94c23e866a309e1163c8a516230fdba2e63e8b69a170597bb4d0b82ec597247b42e0b26cd50b82c9a0da1,
0x345b6d9705836a26daf5b6d1432e5628c9b4031397126d0045d1780369b3139728da6cc4e5b6e571bf9522898803d52a0400195f522807ae26cbd1a2c0319545813d4580e5b480b2e8a21a80e5a2e100b2a2589f2337803124445a2cc79168b4595d1c27347eb3b3b2767ce58f5632c7becc6bf9f2f7467b929cb4522d95ca3d53eb0da1,
0x6075ba22ce668b558a7fccc8888f77696c16732f56288d97ca595298a25e72af797c3cc7dbb22dbb52de762ca550ce3de17059e6d98d70b82c9a0da1,
0x2043429fc3b1e737fe68b2e74086b42957808080b3d98eca17a574f4b65b4fb2e9be76566cf3349a0da1,
0x12ece6383c783df52e98d1651a5ee8bd6cba32ac0f250d74579292aca69f472b5330e9a5594d3eec6c37eb0da1,
0x7b9861057739708db65b6e7615ba769d0f7485e4770af0945341a0ce9ecf36cc6b4d06e369a0d1e72ca669d0ba7b3cdb31af76369a0da1,
0x2c1cb407a87b3d0eeb2a26ece8543d9c421770f553076758fe75601e826aa154b1eaf67fc60216df26e41ca017a35f2167f5b7953e14c1235b7d93b3adbfd9f63f8258e7635c039755c849baf597038bfcb04b1d57eca43038bdd9f04000000bf3b0e3f2fe7b3e08001d9c0762c5b365ba7410ad3ec5af67208443b369fc7c93ff8e9da77cf6269d9c41c6b455c9658f785cd70b82c9a0da1,
0x1f6790e591659c72a88d79cfad964396cbd52122f7548c93c6126434d79475244893aa428d4fa9ca8c90d3eec6c37eb0da1,
0x4287a2108c7f75ec18750904886c7afe2898393f1a7c488154db95b012b2f0641809596ca3c8231f656c1cac1aab5feab2e4ffaacbcaeca146555e512e0d7a4df8a2af22995ba64384811227986e485c60a1028796a2e5c850f2d05cbe56428a6384d3066143e0c4307c1d517b105eec3a765c91ed1b4d9aa369a0da1,
0x189d5dc3d62cae560fa8458205afe47ae072c30f44b2d962a07b388e193b9cde00d80241e216572f5597049bb1102af672100830f670a00c2055703021d9f0517011ecec544ece42ca9972bd58002a4c9505302a0af6781656236f5760f0088c2230f670901cbf5f67b2bb3be7f40e5cef3bf42057ad7eaa8a8510f3b3cd20f67a21e72e74abcaf5c0b6fa17c9baf3b3bb3f73b3a121190f20b2cd517953345e55aa2b29a629aecb968a0150b10c0e5ecc0b2b1797b201ca2d442dd95c41b83941e5ec90410ce39d2da7d9bcf2a052d0bcb4d19f009b80c289d9c2b8dc33dc6b4b4859509b66e49acf3349a0da1,
0x162cbb0c09b172213905db6f75a6cae5949a443b4a30f1868f71e346c2e3070fb9c478d1bf7ae18312375f91837571afb869f671e70ee6fee0a70ee6f2cff26fb1fcf3464771a4f181a7b97bebb9a591691eee34ee6964711a7734ac19a7734b21a2a0f3734b21a2c24345726363d9ec28b0a55ebe765b49a53269b2ca5ca698646b29a769bcc73c27a13cf9c89f42fd98d75a85fb31af7635eb0da1,
0x646369a0da1d4f1b4d06d0a0be369a0da1,
0x398f4a162c7944834a90dea44b1f945120e42964506a5d294483d2d07214106a59141907a5a0d4794a324a59ab4eb5c948d2a852fa769d9709e299a679a369a0da1,
0x3e5eceab14a0767d5778a2f155f2453aad06ab91aac5379f6e4284aca52fa769d96b9c539aa35eb0da1,
0x4731e9ccb3b2c77cb9d7ac373a5d21,
0xd83c85c26d46e6359ce746cb34cf3db66359e46bd473ee8eaf2349a0dcec758b21,
0xd95cb654ec353a5d21,
0xc63f245572648d496892d134c99274f25fad10d035a24b25fda639b4e4a31fea74c73d4e9f53bbec8e42b2deeeb30ccd3f77599e7f5a68353a3df5a68353a5d21,
0x46802a689f0126fa0cee55e7eed144fb2e464cc649ca3dc6d929179dcbf51efa9341b6d4ec758b21,
0x149a06acb44fc89179dcae534fb8a77bee2985c353a5d21,
0x25d21,
0x1b2af3e85e7ec1ad144f7cae663e2bf37ee4e1f9d88d154d979cbd2f523e6bd6144f2f579cbd619997b3cdb31ab46c093a778efe5ff13fb8f029274ef1d8b2b1943334cbd9e6d98d40beefa9341a6d4ec758b21,
0x6030dc0015655a0171006ce58134b598f8071bb7c971722ad958746e5b8cd0dbb2ad394e2b5d185746b4895a9a61d1ee0d055c5686d8d1c6edfa36014e50a6036ee3a285fe8ce3710a2c7a358234e3b1fa36da3458f9a937dc38d13d79c28938ddc38af3f9634b1fa06b136544ee663f31eb858fdc5e7fcf46bcf98fa27a27a3a27d97f3906aca356572ce6b5acd339aa360b268373a5d21,
0x21434e5d1652a8d646014918513f2275ca9d1ea985c353a5d21,
0x1ee62c798b8c7e864bf210a62ecae536876a434dbadf68758b21,
0x11e72d952111a685c164d068dbdc7a27af390b946aca5d21c6e7521a7dd0dfac373a5d21,
0x6cbe5452cdb48ae5dcb968a59d948aeee8a19ef3f9558cb3cfdcfe55632d66cd268353a5d21,
0xa01cecb7980bba445524eb16421d62c85bab99a0d368758b21568758b21,
0x1fa71e72fd3ae7dd35ef63d0dced754fac373a5d21,
0xb1513d52d83bb4fbb29eb0d48f1e86fd40bce94fac373a5d21,
0x40bbf4c34445c4d1114c3b122de3a14c5962d984b205f9ae77ab999ef70bbdcce1770dab96d2202c8ac594a29402e237bcc94dead40bba816b5caacd33dcf6b59a67b9b662c65669d4daddad768758b21,
0x5cbf981622cbd6ea9e35405b5b72c0ca369b403c62dfebf5b78c5bfd7816562fccdbd6dcb42138b734f426b6c534feb6c543e2f1ac34a25cad212d212f898f425fe341e369428f58384b8b11643cfb8b487a109ff7dff84dada55125b9371f742c6cfbb5bc6a5bc6b159403e5159403e5144b5cc06ab62809ed73556e5a2a2cacc7ffb557aad8bfda2658fa20165e8e5666b2cb018a01651315ba5998fc4e63e8b19a001f3a2008b19a1423340328569a27963e87c7fef22afde3dfa7cc7a1263f79f31f7cf44f2c7f93e9ce64ff93f3cfdcea5729a6a9ae79ee0b268373a5d21,
0x5cb001381d1c2f443db2e66cb09d15e4274496e13a28b6b9826b9b12dbdcb44b9d127bb2b958a8a137ad957384d893dae6e5a284d8acb45d974df334df34f6cd268373a5d21,
0xe535b3c4a52cf21330ea59e0129726ed1cedb63d84da326e0ad293a102555d39623d5d595e9ca047f722f265331cadf3b2dd596b9d95886f5750ee31f427b73a53ee4ff93edce94fa95ca69aa65ed0b82c9a0da1,
0x9b54a8b6dfae7a599ed627b5845d24a0cc67eae1368e6e18cc2678f454ad2cad22c4ad24a22fd773c0f1dead31984d3d3c7b0b2fd24a3c7e0f56984d3d9ccf1c137a84ccdef1f3d04c81a68af50cbe778fe5c16922e0b4c66f3b4866d204450cda4088a6921450c8125113e6456ca2fdb8cfe117292af322be6458cc365255e7944572ca742f4584e6ab9cd7bd8f635eb0da1,
0xdb515b036db615a2b7ac84770af0946361b23cb8d86f1bfa81653eb0da1,
0x5cb6d0a7953ff9d95ca64c287032b2937fcdd9ff37676cb2db405058d07c90856d36a8a16542a085400b01f9a88aec7cf675e58807cf678a58af387f67528e53af9b7bbb3f6009a8aa0b15e5a6cbcdf1b26bb2f39179f082bb7f8cc429f32a7d0af3420a7d95db9dbbaba138515e7c58b95f22df9dbde7c2cb02edc72c985dbb9708cacaf980420a2281c013141ae280506a84e87b3f545113c413d4d5c6f49fd5ecfdcf14fa95cb299a679a369a0da1,
0x21eb6785f3ccbe723c2597cdeab5f9cbccb3d8a16df39e1fabd7edf86279673b16def9a82cd97821508d765ae70f6f316f2f97b1f32cc808f9967b2b9fcaf996562f99644397c3f6fed9645a4757954796f36a72be68c69f7635eb0da1,
0x162d2826252a2f2ac64ddcacafcbf9db64df4a09a94be4fda2a5f27ef9fc271727e61e271086e6f9151c374b779f952dde6d19a6f7c37f2a5bbce4dda21372249b89045121cb22249bba678b9747921e9eb83e0a383e0f51579f632be135b92268432b6888e5704f9f2beca8625c57521891e7128f67d26cd2129154a5dd8d34e1af4e98676502feb5d53eb0da1,
0x67323fe7210a6aabd9d442412a5c5597f34272f072dd0176dfce829765eac0d4650930fd5656a6afce12e504d954b20f424d422cae5e8ec00b0975c0138809f4784d87b3c47a737fb3c4937e200e560e6f428926ef9fde90a2605e937a0dcfba7a424f5098df8ebf4f5b9ea42353fe429086e790b2c0ace8fa9ff21484373f3d216580e5b2b9481960c0a5f9b95480b52b2637e2efa5f9a9017096e7fd3cc5b9ff4e40132cea47949537eef3d1ecbe9d31e058e709809ce07d3f4786d57d0e8f0d82db80f239809cef262f43a3be78131f0c098412ac51a2ff51774c7c4a012221427221350434be9e13e25cd28604c494ba3fd3c3717d3c3027d1c8a29fd4a442645d8fd6de8d11429433d403e63d59a4a131f0cf8a4a54131f211a13e10006970510d79c84690a4a21a184a4601291c515a501f3e8be658f801f34ab241943296916002c32528a8098f52fa7427c010131f224507c8a7c62951591e5ba185f0ecf7598fc2f88177a817f27d49edce94fcdbffa682e798f6369a0da1,
0x1821cc09cded19375c3c4c7b9bf73f00be9f4bf9f9b0937dcaa937dcd8fdc3967f5c2cff7424b1ba12e252ec7e59feaa13b6ad4425bce884b7b1fe964dde962f5688852894125bd2a5bd2b0110496f4b204308b6114af4104387dc7a52f16e3d29449734b54214ad1dc5c6ad2c13d305c3c807fbd767ea58be754f4b10aae752247e5bef58553d5d02644fee7a2ff8a7d98d7bda35eb0da1,
0x4738ed748bcf4b15b4e53ef68d7ac36f3f675672c7f13f79e79c430ae962b69ca6f9e7bdcdb31af7b46bd61ae57cf3dee6d98d7bda35eb0da1,
0x5cde44f9e45f3fcdcdc83e8fcaf98f6572c7a4795d95d2258f36c9bc4b6de726f10c923f57cdcdef984657b699bf7cc83e577ac9bc4b2cafac47aa46f3324a48e550695645192a0dd9c4883a0f292264f9bb3d73e5645f332c8e5255e794b878fea6a4a7cecb2ba8c9537999313f9594959ef736a72dd573be68c69f76369a0da1,
0xfc5addd1e40b1cedb26e12ede55fd57737990176dd4c9bbe04b2bcecba6e6f8926f79c493774ccad3419439b2bcec9f374ef3a3646579d93b3d95d573d93e769de774f9ba764812acaf3290195e5919207ced332e8de6e19e3fe374f9b53a6956502feb5d53eb0da1,
0x453233a0d84db350f55cddf97aecdf3ae7b2f66f9c8ecdf334ee805eb9db9e29f9b7f14cd3ecdbda35eb0da1,
0x1b6a773b799c6d3a278570b82c9a0db8dc4e2f9ba6f99d6b456d3b29a679a369a0da1,
0x1,
0x19264f2bb4d69959e3fb2c93c7ba6f9b66f9f6769a63fd9e8c2b1534fb36f769c371af5868f635eb0da1,
0x28179d032505e1b64a4979e499324df764e2b70eda315e7bcf3a315e7bcd69d374d69d35a5e774ed33c7a67fce278f227637f389c3ec6ff4ef1da3bfb675f8fd67a778ed1dfdba4e9de3b477f6d79cf9c2b15b4f5dea65ed0b82c9a0da1,
0x1a1,
0x1a1,
0xee22726e29fcbd5c2c7975135b7ba7d95eee2d75bcc797ab9d8b9d6f5b31e58fec7c8dbff731ff9e8e2b6ed5dea6f6cd9c28f1fbcf3de17059341ae99a779e7bc2e0b26835ca69de79ef0b82c9a0da1,
0x7bae365728f2aba4eab24c9bdb755c9bec7e9da4ae52492395ac1d9a4f64e27172ba67172c456b5d9242ad388f64e398f2cb4e221161892c0a601426c31f4ef1da3b8aaf3e7bdcdb31af7b34f731a699c4d37cd95ca3d53eb0da1,
0x21cf0affe36768eef9e89e1534e0b268373a5d21,
0x4858b21,
0x4b1f5cefce3cfbcf15d77a9d7b2f7b9d341a5d21,
0x1,
0x1,
0x1,
0x1,
0x8746438dbb46df636b4bf8cb346573fec6e74da3dd18b21,
0x192873939ab44c666d5cd55736d816adb2b9b6c0b5635a1f869b302d58d68a6b56035b2da17d6cb6d5e8aac16d0db05eb53a5d21,
0x39d21,
0xfb5b69bd8db9d96e758b21,
0x7d224f7cf3dfb1b75b2d82d9a429d21,
0x21cfcd0da5d96974853a5d21,
0x2544133f971cf565ab11f5ccf565aa120561d65f5827f009e154cc3bbf0aa04fe8cd04f827ec74c6c04f5e669355b2dcec758b21,
0x14cc2409e992ae8d0e8ea85cabbb5ad374d3b1df6fd75bfc9d8efb673d6ff2763beda6a761badfe4ec758b21,
0x63315779ffda3cff84729b68751313f312f3375b2da2d6cb69b1acdd6cb5a274ba4205e35eacdd6cb53a5d21,
0x25460c514c589b33162a2aa9518624cb3315110cc4629df6ce87413f35c13da0e6e99553b1df6da6e9c17adfac17ada6a761badfe4ec758b21,
0x6abd0fbce33f4f6bf284c6740a330ecee77da09e04f21b69b74b4e791af51cf5bfd1dcec758b21,
0x1,
0x1,
0x1,
0x1,
0x43ab3b1adb1fd601311c477cf2d4cf3d8d4db2d56cb5795b2da1,
0x1e9edfcbd7d3d2da1,
0xda6bea7552bef53b492b1d342e5721cb9f6f61a9e2adb64ba20b26835fa330f725e27a7b3cc6b85c164d06b47efea1,
0x600c53ad3a794c5f9c05f3bf38c77df14fd23fbe794ff42e4fd40b93b7a9bb472b0fce357cf847d1a0466398623132d88065f2bc413198e3bea7e6f2bc41795532b35044789e84b77ce96df34cc6a79f9dd39e56cd6795b2da1,
0x469d35c9c512255e08df9e9ba5f3c46d22308d9bc839cb1dc478ec23fe7f11ff3fbccdb59ff8b7fcff134b7cd89de66d66dbb7cd5b2da1,
0x1a17efea1,
0x174fd5fa13e9ad99a332259999d7bc9e235ee9395cd362587444ee2e5326be274d6cd390ae27c48cbfd771ee99df38adbb8b61549871276ed5d9a71ee2b6ed5d9a71edab998d6795b2da1,
0x369b16e9e3bd98871671f9874f1df69d8c0d199810bf78d0d6838fc6b463bc853745c8d2fbb4e8d2aacd19d57134ded80e21c71e87f93d60e5301bf6a0427388fb93d62a5c9d0b12e4f7cee4e06d0b11fc4ff5f43ef22d81bc776afc9ccb82d5f93e278ec8794f1b62ddab21e4f89996f9d72657e7be7c0b9b5632fc09eeee49fa4f6279f3813ddd9bb5771ef05cddabb8f696ef3be7e67e7d4e3d875e6998d6795b2da1,
0x6d3d0d3a18b089d0896835d298280db0b0c4f44df34d034bce9af2369bd20b86f47efea1,
0x34d556979926015d0f2619362e1ebe871e05300af60ed60e4e7857ff8fe27d49ec4ff97fc4fa93d89f44f527b13eddee73572be705db75b2da1,
0x3619225aab862531d3c39299799a197137cd33cf635e636b355b2da1,
0x40387ac0d77b20019ded79eca1c090fda04000fb40c48121b4b57fd4028611c36af80e1e8be976000fa8738403d43bdba9feed7dab7e9df76bed5bff68161ba708008d3a3481d1a0e7d4fd4e103aea02040baf9107065c80547d63d7676c25950e074ba9e83903fbb86c33912cb3004bcc80a8721de287028243015c80a86028581400d5d61acd5bf52d2ab7f59aed2f1a5e55c56fec2dce16e50e131ab0e641805e2140793e716e25fc5b6ca920bc66a6bc4178c2e5ef736768ed1ae5b67cf4a988b52b8a7d61a45b47efea1,
0xf90b5e79276f1cba3d6e5fb9eb962eebdcf337febe413ea8022c69d814f53b037501bac4f2bc81813ac0e75ca053b31fcb3d7ab450e63d6bf8172ee7cc7ee7f469f598fd1a3d7ca43ce9d7a394e5a74166829fc448fdcaebf57294fcedef50181bac0a868148054341c33dfaa877903a57550ef349cbca4340a4f57a9d7427b9eb96850e4340a1de0d68fad0011a2ca575f2e916491fa5e578d6ef3ada0eb7d80cfce0c02b58016d4c001bef96f1b5ea6f9cea7ec73df3a73b13edb79eda79fb9ed859f34cd9a4d069b75b2da1,
0x1cea4520866fcb4bcb239172227cce13e47cb248671f83653ce9f98e0d94f813a7cdd88e56aff648e92448965214606bd28c0b929665c81a054b22869d68e74f332d14ea879d90d492742c87391c7f8ef52c27cca77a113e771df9d21b460709da29664bba165436cfa3cc88334643c8a1e13f9643fa16c7661baf96d388a1a4063754388d1c9a493224fa50fe94827d7e9aaf56a835e6cef1b4d6aba7d5fa066f6cd26836055b2da1,
0xfd7638cbfb577d4d677fb9ae99d92b83ab98b2a1dfe4aef6694492ea91a5c589284515c44763c3bf6e62ca01ec771035dc402ddd8fa55c1004416770408cce52152aab28b302b80c95b8959445fafaf960daa06d148b944594dea45c7784f9ae3529dbabd514cbdee6d98d5baa7d68bbefea1,
0x3e54280780f51e0380947fad33aa60449aa85d489356a3defd77b95f4cceb562e0df5fab87af7a03e203f7a51de9f54c09b31bc917445fcafc0752deb7a22fe57fdecd3d4b201d2bc380eb53599ef5533401f32e191786e196603e17d72ba317d627871c6ff816ec2cb6315137b69f0f08224af45757d13357afc95e8aeafa26684a63a2721f98e899af13403e1a25c3b4881601c8a2e2d0399c4e140d50844f8789c244cd1a7bd7ae2513e1da403b45cfd7f44da721ffac444ba7eae908e227ebffa721f74f871e3b3bef90ffa7f5ff21fc87dedf4d7e954ff36a8a27939d7ada54b9a4401cd3694ee117117d7122dfae7113d712a9fef522e27f1f54d79cf5224d701ed3f5ceb48a5c671a793e2200740ed269c8e81f2603f138074d78451e9c4ee393c6fb9f81c07337ea855ee0a29afc145b263b7b025114f7b31c63f25c0b27403f87029f2c07f28c71174ec07f2b8149466388b8c744f27c3891700f8914b811728bd6226bfa10d32989b01be853e245dea9af1226fea204dfd789dea22e0539d33e4f77a6790fe60ffbbd33b1b9cb8029ca6b5cb33ce647671b500ccce9ae99deb204da24c3d1bd66750d242bbaef4c4bd573204da273baece44a85e169d91aef57fe2420738897d8bfb58b8491deb8f1113a91897b8897d44238b07e99f3b4cf10a2a0c2e194e25f21a275ea51ce8dbe63a8f774d7eaf8c714c44a75411bddca281caef44044d631efd4a89de8c7e27ef463e27bd18f31f62b928d33f84d6deb60830ce7cbdef637bde944c22db1ecca6ab7ae1a67529f503897f63e5a25c6c62eca2bcd11d7700bd9705bc3a22cae7db33754acaacb1b8c7d131251673349b62cfb0b2173dbb075e699e7b1a9d7bb1af5869b75b2da1,
0x2c5b9745f0bb005b09dc8bb5906c2772685d9978b16e459722eceb4ae4bad3c9c30103126bc9ee5753af0bf97865d815c9268500d26a23938685f2a16d28542d33e26238721c39c344fb2145b09fcbec8516c270ec4c422f2b8f0c89f32818b613845c3c4b8659d6cba91fb22458b281a24b285c4917c3acc49168ae1e00e34f5b62c8614bad6fc32ebc7adc67ade170277f5f0818050ceb93c60427f40d39b327fff3a398335bf2006972f234fd2135bc3734837d009aa62e8084f65ff5e6b0bb2ffaf340de3d36920ec1c8b97613faf109d3562060c11dca026c8de45d18b70bacd5991788bc499758818448de4522e81b1681d02f7669afa89c6c89a2cefb4471fa3133be78cef91be65b8768c0b4e8f13d873c357038b10d170fd0babcf3cb57347ecd03453d79ed13f444d09641fa448c9e067a2d04be8128bc8a3f84e2da625a3470cf9226d8a3fb470cf922712137d88d1ce9f7df620e23c716b6eec74f399d38e674eceff1774e7e842e0e2ef6882283f4629c7caa2681cc4d224e3b87e8fdeb61dc3fd5a567d8382365c3fd6204face3d11d3e5610e3c470f61deb11faf5415ff5ba70f5ea74e0245f5c27ac0ce38664aec197ae11d3887c69e1c4652787ac080dd38e6bef03f5ba73a71c77caa101eee9e13f8d01eee9e139d3889c7e8c569ce74de44e93c3d3791397613f84eb25f087af5227f00cd3ea5efd0e780bac6f9dd3e2d089fc3e1e8f1a24a0f669ebe5f1ca7ab9793c7ebe4c6f24f14a6894d3c6525797442f8f8b4b42ef2cac9e5d33a8172d214d79113f8e8fc89cb96a8649ac27c27eb758c9392bd7eb84eb1c97adc4a44fd3c923d73b09d2787258fcb63f2eb772eb7064e83792c791eb018079deb7ac69deb7fd7d5c495098dde3118b800a0f422453c62457078c2769a09df8bc628184bd18dde29d7d778a7783492d1212c7f1b4e75884ad13b1425cec5708a92f97e3e5e8d3a515e245f02c25e8f1b4f95e36970c59c392f04ef8129a4e5f71e24be5cea131455062a2e0c4e18b70a02dc2884b25f28b1cbe85a1e064ac5c0893bb1c42ee44eec710ba9541fea022b3bf2e9d861ed0e51fed5f058d20965d0803eb954ce3c13c301e19ab1af57e99e03d52b2a26874a7cd0ff57a80d8f086b43b07e1e168760f89f2df43ba7c6fe8f0feb1343d607d4892dfe5f8dfd0e1f74e68746d0e1c56131bf8741c370fc31cc0f438e214350c0c05fb2684c9a063946d378976afa1e44f500f89402e0431556540e8b57aad2fd29f204658958df2bba4b03a20c03d14a0ef1d10e92c10341533ac7ebf10be207c737ff83fa8bf028170f99544b4d265f07f517e05fec0bc01252d34f6f0db2e9cd2d567c39ae86ac0968eb7f7f5702c2b33fabfb1751dcbb591202356d20a1dfe5e19acfe7d0332bb600e901a5ab80a241ab9f6a3cad02347ab33f4bfeffe4effa5e6af95e22c72a24469e225ab7a9ab0682356cafcaed3c3471f58589bb2632faf7f9309f4e323fa94e6bfe5ef6974e36f1578cbc55fc9e74325ef1b784137ec8155d1a2818c97bb6550801d1815444212a2407c0929d5355da2dfc453e8c062a0edf194df32807c7c92a5378a14a7f1848a61172888258304e274988827700500492669c26955d9904c4db11644db15673226ff1f62d8f8b99c767516c772c6552bb7b2665ec6a75ee29f5869b75b2da1,
0x109d1a07687467d2ae5f9605a0707bed10040f85f207c25d101efb4481e1ee0f738783d062e5a802213f0d502709cd1740073d6881362fdbeac41df562aef6ceca6822f2e4ea768b22f4eb16399145845fd375f09e4dd7c2691c0267af0ea25aa2917a07edaf117974b220b385917a42ea17274f6e97c8c5c27fafd3d83859d30efd75e1cd23fe876ff2da7442ce9b13a6dafcaf2a508a77caf2b4da177d924d3d6f1e34572c9d3c369f8f67acd5e34c81d85ceb4e9d6ff67234b85ebe5877daf72817a80f6bfcbeb6948e9da6f581c835906ad3d044fa3200fd4048b03f5427140d291cbc83b236bd09ea02f51f7ed79e3887f6af6d7de3c0b88932e82244997f012238bc44c1da1387d90b3a1c106dd2a6dc39224cb7a54db872269d4ec44199f8b1174216407c58b32f572706f2fd03bfaf5be03c5f1ea21fd166407c583c0f8965bbe259a26ef8b076e60f455cc401f1baba0795137ccc8b51165f18b32898b401662ccf9458b2f8c511f28b2260edc3076ced732cfcaaed732cfeb5b4aaed732cd331af75341a2d7e56cb53a5d21,
0x21cd8d089a14bfe187bb8726f0572f7ed088badcd1ae0e50e4362d4390fdbc2faa8f50c3baa2aec25d157612eafabece62ae0604fefd4fb27977e9c69393c2011e177c3727e929387eee77b347d9ea79f913a50bfeba4e4fa17b4a47cfac8fa47b85c3797774838b587a012fa4561547f53e87f877c7301f2b4c2227a87650870f53afa2ae057d8775f503aac2fcff60d95d1297df5748d8d977d65037e0cb837d7fb69d303156d1031568efd4f94a8f8775478abea7547a523bc95a3864ad04a2ac55ed24bd4f0ee2582fe85fd01fa2f67f3affd9fe7becefd4f6efeeec6e860604454103ea7b7769f8d1c328dfaf5f62ece1684f637e9150ad5fc9b9716eb7b168f548e1235b1cf637ac3be1cd8d18929fbd6fdfab635bf078d1fa9e29bb5b020ee895d6fa29b88ca0929f8108b4dea21d3877f2074449ec901311ed540987073735ba56e988eb7dc3ce9826f96b70dd6efd6c9185c170daee1b39fcc0a4295cf94952b8a7d61b037d2dcec758b21,
0xa7b8494459561c2e9ecd10380875a7e1b87e1be2d2abda771cf6e2e9a7a190e38b4e8c0bbbee269f80887778672de192281f6ca7ada796f8c9d387550761551100e53d7ebc3684cffa74ed3b97e97e0793514b979740fcb929dbda0503f267e5bee5f2df72e94d039da0443801aa8109f502116cd1d827e717e04124a2212020101fcf2b43c68020554249aea8078807eb28193aa45d949ad3d40fea041b39483bff3d0efffac0fdbfcb84017b7f915b2e62bc37ace70f622e13976d8ce3d613d6ff0f2e39dcbae62afd16febce604138448a9cae67308e273c22b2b63f5029ce435cdfb8243e13950f6284a19010fe436778f790d9dd9de9ee05cda4bbf99edfb418b5ce042bf762256775c8319bf8f75c8e7b1cf4860c1b19cec7007be0dd7db608f7cf4732e87be00f74f53d69d1a67bf9c2e5feb10083de7bf5cf784527beede5c2070e1d38cbf955539595423ca2083efbe7b7ef022579cc65fea8e1d3840e74feae1c0afb88977e5197c70e9c25a620e9c65f10e9f86e16873c37169cd4e3a7c6eb05bc386f581f2f57c3572baa4cfbf7f5423a7f5f0feae180c4bf7a50f68ca1ea1a1d36aba7e1c3d604b079d38681f0eb004b2b2054de6dbabeade06b12a81a405ab0356f58e1a521784ae058e2b0d9fac4ad8d02b7e0e182bd26400e0af497efc73c3c0dc38b7e2bea26c730e02229cc0b809b84c70133371c267b41e057b8604d6fca3ddde5eb7f5e50a8f78eb7f8f50e89f5f6c22294fc3824e7942308255113d440e6e9867818320785830f056539ce53faa574fa87041109e5444a1cd2a734acab61ccb314c732ce539cfd9b39ab754fac34dbadfecec758b21,
0xcd44fcdd6e30e0601bad44eaf2f14fa7b5d8bd8404207145d38a8af64ab178969b8515f4ce74d3b62ee185743a22b70a2b70b4ceb4eca770a51f8a93ffb8bb9d8574115dfbc7915afbb8bcc39d42fc21f374d838aa845d8d29ffa2ba006f5a1cc8457426a68732115b856a15a57fd0c99c912bff28b9431bfc94aca887ad298df2e8567ac72ace5d4af917d0adc9ef8f58e559d8df457c50cf8bd9ecd2bc95d2bc7d1f559e95f037d4af0efac83ad2bdeac6fe46eca48a12aba4284297b8565ed18330f6ac5ed18330f7d51e42c33dcdb39a8f5442e1bcd7ed6cb53a5d21,
0x340c8721d40eb75be79a58b82fd72c21ff2e2e967d90a35f321d43d90acad34089e35ce3c2732c27b20d738e800c116438b0bbd978a73e39e1d75ff60c754e7d95d709ff139e65d235e06f9e59fc38d2de64b399012378e7b4e22ebc60bb25865c5d213ecc478d6710e41bb3f91cf4e208b4e9f5ecfe44ab3e2c5f878826e3c7c5c145a173828be4ba9cf0913f239ace3b78bd7ca9293a1c83a5ba42271189f6473d984af3ff9e1122157fbd9ff62bfdfce87ac4284ffa03f968e03a4b04718e247fa8817c993c961eeeaff2fb6c8ffd0f2504be553e2e3f139e03bc326f52eba3fddc07cb881f9f1f938de5feed207b5ffffcbd9390fff2f64df201c7412f2725e4dc4000c9be5a5c70304f97d6a9680302d205a00aa5f36180b26b138ffdb8d9338f937f6e338ffd797bfa71d87ff4232703d204bac2f64f53c98481690439d3c175a742ef48a2ef4549c65d38ee3fab48a7f624e4083453fb13eae37a9e5ea79b8cf3c024e3d4e3827ecfaf60fb38e70b8e31c71f9e99d38f938df31571f8e0e1e21c6d3fdac58fb44010e8612dfb14ec5e240fb41070b1c60271ba65dff976f71f722f05d0e818904f718a78471b67b7fb14e1b15396f26fdd7c9bfc04ecac673d326f4b7710438398839e99c39ec8e61dcba44ed385c8505184ff178ac58be841a60ec8e7b3d96cfce36802450e1774a13f37e9e3d30100d7827ec117f48d7e6f979a84fcd8981f36d3e6b46ce6b46ce6c8bf9bd922fe6a159760e4c923b4fc3d9c165cdceb3103274ea3b1bffafac726569ba6fef66ca09f1504f027813ec3c00109fa0a5285304fe2fde3ce9f25d365774ee370f84139c734b522a5fc3837a33e69434e2da74ee4934b51ee92e391016340ebed3903750106ff681ec437d871ee1c03f2f0f7e8faf007bf55aa1d820628061a120981e04208e358e08ae123bae3062e9c0f7699d04f50b182f4eabc3dfe8707004723dfe963140d03fed0350e22f0f7e1801b070e19c5c2082873affb4279cec38f2152d7e5c73934992a5a022acd2d0e21395607f89958c1607d9d85982ecfc1c4276cc0cba09f03ecceec6c40d23be78e5c77502d96759cd960af8f71c1178e69684f81e0704e3ecbad31c9b056979d69ba79d9c84f69c13ba63ddc84e5d90e31120a9325558ce2d264aa38553858f1f8dfd9647133f9d1f5e71a2c647ebd530f2b0fc820904b151040599fc8955d989f85955d91289f8595523a56782c71c4d20df51d9126921a0484a16256024b81b3a880a216bf06fecbcb7a216a2028809e809e8a20df4b7ff20df84c250df0d7f2b0322a1c9a10fe85aafd5786b954d264a96924d64765a03609ae6f7f28e21192abe437bce426bdc72bdc594714e3ae20dee405a850f2d9764871700278a39a9738cca291a71da7c1698454d2d3eb30b5dc84dd8d74d87061c2830b4d870fa8e6b99ba542d9b0d16b47e768758b21,
0x977f31ef020309e87f0d86dee03f2fa1c045239afbf2eb70275c0af0f41338e13b8fc2838dba6a59e687bdbc3e386472cf343dede1103dede1512259fd84597d4ba3987772378646ebec98bb29cc5878278547864047a9ebc73f2c3385a7c73f0b4fb846b4fb2e99ebc73b4c7374e73b4cede39a1333c734238e95fe3c2d410e459dd3b7a11c7d99aa013e3ed11e313dd38cedeb476ff8877b413cd5c796f9a38d03f5a46faf60e4ef806ce8364f65a0e06c85da1e07360f9d78bd54707aa74c8ca8597d643c6ab33fe9123ff8ac68280f4bb3a1df58fc7cbf1085de18ae81ef85a794b2e243d7cbf1fa9643d2ecef0f4e01e8b787ebe10f7cb15e190f5a2c8f2c8ec9143dfaf678442cb43b7b6042c917ea457aa73fca051332592c8489eebe7f2ee8b1a4b285d8d9992c9a4b399ec6cf6f6ecdd7bd7d9eda97fff9f6cf6ff9f25ffb67b7fcf3d7eebcd9e02f877feb43c214e665238597d03452a5abe305f4b1ec06e0a3b3d811523affd6cbc1a29e284fc1ebf506e1b2f7a9661dea5f6ce8ff659037d55365f50cff78aa7ea09fb32073e890edffae640d39f490dda58e563f50d04ed209d1a09e0ba430364480cd8f13b783762c61bb209e3f16c861cfb03df0e4f2b275be21ec307be11eecface7f1f087bf5f086639c3241ea6ba619ce68d221bb35185d714ecdeb0d68fd2dcec758b21,
0xa108f08520734108878b8f708211c7e2420aaf2e0f0d13c42a0e1710bcbe059c6e2e38f1434b79772f4b421e7ae781668ba6643cff6dc5c3cdc5c5ab4e89d30e121565afe85a27b7da60351fc0c86f6f81cd7f813cb2f288402c82aaabca2c23c5c671dd6a9c08f15505e0730264a8f919afe3aebeaa3c1bb2397155657881018752c7261c73557803a4a4395f74855c3bfa1fc72e20352e04054b81ecafb6180afa95fe8229070b8f8b040000271c00104d1dc06e596b1570980c3b827d4f0ee03c40371f100afa411de02fb72c043bf53dcbc76a8fc768efd1c76242ad08e3b8c840f143bd86a8fb0f3abea9b8963b38ee5f16279aee338eeb699c62aeea817d814109027704d78812125ce905f53b595f57dcf7ed9b39d12d210a0f015d91f2015dc28aa828d74e8d7d26291a5e3f2212dd1453f7154a4c8f4e88a47c409113b48f68b23ff226ea548f3cf2e77cb69cbb64c8de1dfa00af61c3bf430695a61144578fca94490a385e4570d241c5f5f2c089748f4eb56044b7c896a3c69097e1c296e2e6a405f348fcb72ed7d8a66b0fea8388e1f547a3bea72d91787d7f57af8c27045e30bc2fae3eabee76c3bc71e932faafafad7d402431fc09e2adea6591ac7295231fe5df70bebe6cac3cea012c1942599413d3bf97cde413ec3cefd6c34efe492f54ee7771f2fad05c69de8beb80fac043bf9de8c13f065207ade7d5ebbefa52762027c4e9840169c26a40d144ca38452b3e0702172d481b3bd1e5a90367503d60bfe77493bb885fd3bf4e9ca54a9ad394d33a659d57da621d33b4a755f5521e5ce7b2fe109b1427797240c5afb3edb365f9d66d97e7765ebee741366c144e9de3a659b97996ce64b22055d3364411bb1bdb34cbec1412fb6cf51cc2609e1ffdd9ea2afb2e9f673dffab8aad28810444aa00db2cdf481b34ccd54d98154d952d2bc796797972de5dcba652e8fd69b81ee34853e07b8d226e8dcbbc3ca87fc205025d381f86fdcbf7795fe0381f21ff2bff0543eec01a2e746074e2692ec4af05b2ef898bcb772e5d974200976c5c01241782ee53fe280818b88c5f03f8825e4481ec5d00802543fe1a4409c0f0f6118bb6a87fa487fe88381e5dbc447c6be0bd11f50f9762aa1f69d385746bb890d1120d768a0f2f2d2f315c10342080f37829f9e675eaa59da22523c3462aa819a72bd00876685914ff95fc159e2457d38f143fe0d13742e75cf2471703d485ad112fae07a920fa40d11294f80a750fde4a72245e3d40a6a3c59455e3c2207968025cbbca4dcb415485c10553bbec7d11fc4a381fa578eee47d03703f88b296cb368c23eabeaf9cb34478306755d8fa9423ff3fff5d8fe908776f4f90ceb39679679e7dc78f38dbfa93f79e79eb34cf3dee6dcf59a679ef731ad442e1a2d22da1b7f93a5d21,
0x35592f55b892ff5c97083949716ccf65eb5539fd27458b3e5fafa84689dfa899d1ce4b9660404090c80b675ebe54efd74827d797eb13a00cef973af5f2e717766a90aa3da421647b215eb794511851085fa8b2068a41c2d3132ee011cefdf1cdea5d1ce62f5812efd174736539b17d9d2ecc462ccbb364642d64a18e65d18e94a420b437d3c4faf2a63fe9e1a73ce0959dd7ea5a25d21970b317d26321f954386e921be518eb9da92e548b1741943d4f94591be862a4a4645d86d4e95903296919170e41a0635f48c8b873ecc47af5575224d27b25d257e91ebcb366fbad8b895f55e598b10862ee3163363ce0e3257f2d10b08eef2b10c732a8fad6f6e93991190fd6b7b749cc88482de55ac8f9132013211ec16a4cc47a9331161e088c663000774c4623924b16392ed24ba54a54916520880484962e6345b931a2a218e4bcc4824b977358087194862cb5e6b699ac1a98bb120547133340666cd671f53e7a5d0a2ec481547b04f7e5f4f705fe7a9eccbc34cbe5bd8ada1b55e04f7b13dd56d8104987174eac0fcbec5fcbe2c1227544a07b1aa71b17d5cd777ffc2e535f7f96f2ef57fe5bcbae00692e00788493a72018e606b399fce57df807c503d83980f8a07b073d1fe12fdb399fce57dfc07c503d8396e009eb40ed23240a3b3a43949234803c808f5252d2aed26ab775425fc0a80ef0f0bfd28582ff632206413d303d574a8eac961073ed00c84b27872df29dfbf2df29823f2df29c9411f96f94c53081d41a2008f94bdfcf2207040085d1434206484d03a2074888e7b1581b3f508f59cbd5b28510239dced65082344eb662440aff39e7765eaafcda4f4e6d257223f58aa49d423c2f285eca17710b59117af170bcc54462a2315c2b2f27908de4f3115c92f29ef1ff792c32ccffb239faf66cb33fb2168934f6915415fefda85cca7203a7229b3bd47b3b1ebdea1dededf5bf7ec1cf5dd7b3bca6a5cdbccf4f5fa2fbd43a53fae8bf29bb7c2de29e93dbfecf6fa8bf6cef55cdcf500b6fdd50b755e8045e557353d52cf442e673eaaf13dfafaaa4b7f65ea57ef3d4b7db3fa09ee7a84d9fe7a3afd150d97c963afecbd0b739bf567730ae33bcc24306e55b985539d7acebce7f504f9b3982639bd6f3eba49eccba96f3ec1d010eca2cf7ea981905e5e4f33af35d94f682144bff4c582d34f4c2fef03985fd830e56925f266236b4f0101ca2ba674d15da78215ba6cdb99afb28ad98822ba230dc4ca474668578215a2b2d671cd6bc714579ad78e3e5856429882f66b38927845127a45296bc1c01ae236e236e614534fcdc573708b87e703ea6842b54910f3e62a93d1a527a124dde0a5fb16b51c50209e61e061f0889d94b8a3096bcd6e140470a0c3157198730f0cd65acc3e22483742184244d17ce31cd05103a2f351186cd70afdb03a525f74fb2d42b420f7c08ac3a45d66a68ea6145685badd70bd6f5a857e5856fefcbe57c2131fd8c38c77cf64896ff7bf8c7f6b8e15a96a108c3f463df23c76614970e456a125d15fa735c9bffc91355a72649e2819ae4df80c47ff5692030ace9ce9e0615a5be5dd57f6bfbc7eabc92c9f273164cb5d25c1f60f64fab9aef12df7cfe40755e96fbe77092312d78581ecbd7dd45f1f7ab7e65ecbd7dd45f84e63c08270b4bfb2792f9aef381a2842c973cc0a4c2b814215f470494285749e1c0c30ac720147462deb7930fd4d9f1967942810ad0a0767ea8ac05f91dcf857dcf7abd60213d6028c0deff51cf66e3214013ee27969f9dc3c827faf782792693c1bdc09f14f9a4ae11507ad26bdd0beb04fa49b7fe47027f0497dc6980b5fb710f1061d08264aba08e8992a6103010eac0919ac7bba0757730356028d57da6beebafafbee19b9001d51e8099919ac028805ad7286e4ab855566bb4c466b00994cd55c684b569ee1d24bdeb80110335e6bd8151c67565fe994cd97fdc671954f5ebdbbf8a2ae9654afffe1a5a12656ae32aaa2ae96bc1df2877164f0f71d56966dd9349102f764e38290b1ec1cf6522f09644cae4f2f0e563c17acbcbc5e13255dd21070ecf0e2325c4c8f19590e6284a0aa3e78a0bf22565f9128261142504c2e9865b1cac54712c472f5e55286614ff954a19aa6599e6d9cd5b90b82e1b037d2df68758b21,
0xf9427844a1ee45c5e240b47bb7f5245637d97b1bebb750f55df2e66bdeb70f6bdfafb7d7abffc35eb00e2f58077d0b495c3f009e04b252ed9bf25af5c7888a24b04fb66f720ee6fbdbe66c278e0a3c44e03ed09ebdd0dfbd738c83b09f6c2b5d8bad706fa3d7d4780e16ad770118b2ef838c1bc31710e350b1d21f725a0e71f02eb17145d50029205ea31ff48ba0396ce38a92ac5c496074b81c6d98192977c04719d46acc500e766380c9465c723901ff6c5fb780e01e102e023104bcad373b2c6f15021101ff69dff7110880c473aa3858709c11a45f9d19724ff3a32fc2bb884ac3e7623cef104a2a24ed77644788271c1b1c7138588b1c754e3cbd91cf8e2a290e8bb222a85a0bfd8108ced1550e543f2dabffdc7bfecaa90d63e516821238e43f28b0e4e3ec50fb163e2e36c2c947827f6f9e69fcb8fb162e20732d80303d8d979ec702c25d93cf97884865c4ab9ea335f6d63f6fc5a705d9fc98f04e9bd446cbf3bcd627aecbf3bcd76c778317771a513a609fe513d765f9dc77f35d81b70bb6d8efe6db63be13c778163bdebcd62ce3fc77fd4baf5e2db165ebcd2ed163bff31dfcd16d7a12ffa8157b44f5cecc71cd8b18e42ffd6bdecaf4baedb8218b217d457bb9555ee97d28915eee52b8338e9040d82fe155e2bdf05ed2b6ceb7fa8adc885eb858ebbe12747ee03bd849b2203441113e82480689f5d1fb6473fa437e2475db8b5504d0f044174823caa10b9b909ba67306688e739b67a5b354d9dc0674b46ab4bd278d9fae2e2d529565a2d110c5e155c5aa6cf062ef4e7b9c53cae6e0e60c242dfafa76529cdb3c4c55c12dce2e28e7c542f1585fb33ce6aedf55d50fadbadfe4ec758b21,
0x2e1c9bda78726f689e33449378349bcb92b2acbe9a27894a59e6519674f5f9d3d7a9679941328cbc2970db6fe67e06faeffb83c52eca2274539d3208c5970e792949de4e70e4f22255f3f25797282764b8f223f0e6fbb25ca6ee1bf767a3f764ba1dfa9b8a73b38bb936404fce7a813cb85239fabd409e65c564256429882d61bd5f5d8761fd7cae9f644bd516eab8c4ee3f2b57ca35f2b8f28d5bdb349a0dbed6cb73a5d21,
0x1f60eef40755e99fc32d7f851299fc32d7f8503ae945a6ba39f15afcb5ff2453ae80abb5afc04b5fd46b5806c5fd35983d35d6bf62fe9afb2f51c9cbca385eaef53ab406bab43ae5257abde7fd338c73aa574dc69d052b9c4e9adc3d439ea933a09fd7e7dbf3edf5f2b43c77cba7c97a83741614fd7d0a41845fbafc87dfbffe514837d48bb31322f53741b081a20b7e73bf97afd7673bf9b4c187261c2fa22ec8e53ae9987f239ec9e389571a39615b3422f222fafb2e5eb85d50966fc464f9309d50e701de1b5793ecff18e51576079398f60f89780c0d33987d881e40fc07b47703863985930e18e61dc13768cc763626ed1c8cdd01761ccc3d9b6e8d0733c0e817cb56baa3b339c6bfc0e39b4439d8dd81d75f2faf5d7d7aea8faca57752aefd0e6617ce475d7d7aee57e5295d54fe5f29aff2deed32b5d48f44ad76c3e4944a3aebebaf76f77ce46c3574c2d1e8f914b47d6aef774b0ec301a8c094535a475dfca6b68a6b7cabba9c0d03d7635fa13ef55775d4d7c4fdcaeb4bf427d09f49ddc1fe53bd7bf7ca77ae9184c3a20a473ca763204d7dc72298e6130991f648f4e4d44a22928db596554523a954b152adb0aa7b61144a0e4829e480d4e2b89051c416cdb25064cd89e1a14fae8e2433604fa47871203da94f9dbea0bb666d16adfef68758b21,
0x4d5efa39fd3809e1b82ef876ad8b2e705d2e71124652534f0e0274f0e21ab90a1a65727e5c3bc481fa877f976ac531247fe0dc935695d0d5d8765f477356d0d5f4357ec1cd1a7b1461de04bb51818772ea4667477886ae1ded5a4477357022901e480840e51956439c910240848162d42491ec5d88959511283bda2437fdd9fde7c13e5844fefecdf12ab3f33f88c0c40e167ce8b16a0398b8114f1389117d0ff14df3ca10bb20598b51956d95949409e87fc0bb0a5f25d08d67c7b2d1da48bcdbfe59d3cad1f93f9be7adb97453d9fcf2473d968e22eb6ef968d1c598be9d9f2911745bcb84d3f35910042447d761845f2c5b481719d8d7c0faafc6f05629ffe8f1af81f55f8de0adaa0afc342ef540d860cfaff258a1f3f561fe7f3c97d65c0d59d140fafe8b81b38bac32ce8d865dc9fa8cfec348290ee4bebe4f24bbd9f12384961a41487587c6ff93fcf8a7d839f5d87f5f6fe7f9293a3d39293a3933ab3b9f0b3267726b395f2c0e2eecb0bfd9a72bf5959fcffe7b8c3ffe4b33bc0f38eeac1b788fff3e59d1b8e4970e6c349d9e37e392ceef1f97193f291c3e4537af64ed11065bb2bfb7738a20ad278496c915341ff324edf99249c9b0e23eb081c83a7b20b0ef10247d691064b0d0247d72df12d11c3b8b10ca228b2712039c31647143b8aa024496328a5608ad125a2af2459193d590e7931aae54be95a840f7058b7ea1dcde8fd2df68758b21,
0xfd0414f67ebd39321eb99fbd755ef5fa97755ec5be6fdfd749113cdf061cdfbfcf670beb25b4f0108afdfd7892fc0378e97eda74699d14fcb9c6e0e37aa84171b8b8dea9db8febf2f71f27a1f3a03d5813281d0fd54ede2c6f2f3b2053b02c9e5be87e9f2fa1d02a70bf769de4efbeb29df4a6d8d3b3052053ec6ce4fb0e3fbe58b44e9dbf1df7cd1fba3f590e54040e0910c9404bddbadf69e16365a1fc487cb87cf67c7628b21c84f68839e4b882b21ca8b2be7e081c65ed79203bb3ed13b239327a8e6cbeb71f17b21df91ce35f38dbcecfe5043235c63946de5e69ef3dcd75dde69ef3dcd609fada54969ebb54ef34f79ee6b71f97c5e69ec6b8d82c9a0d014cc6b8d82c9a0d01be56cb73a5d21,
0x25535ece9b41c74d5255d9b8ad7b2a5d3b4d539dec9dc0cb83873becc3ff1976ea49fb1c7fae3357a9092705cd37b216680ab24aaf7bc955ef651799b02fd2d768758b21,
0x1812eb080dc752e9cc3fdcf50e1e0e62dc3f9117f9d117e5df8e74bba92ebc53aa92162c859a0292ab92aa51799b02fd2d768758b21,
0x1ba805f5b206ea017d2eeca4e73a9d4b47bba9c02e493d4aa3e01b1638ab40a95f7a9f397d48a8f54972756951e49de1778b2ee086780bc5f78bfd1df2ee77db2df037e85ad4f94979275693aa91a927cf53d43f35a9d1a9ced4de2fbc0f9a2ee07a05f56b38b902d072d205f4bb81ec954b9792fae5c0f5215750fe881e07f96a4a2e57de50302a964ba769fb6a7a3a724a9f8f81f69ba6c96afc6b9fffac90764eaf94595bddc7bf039b57336ce6a3c0d22da5b7fb3a5d21,
0x606eab905600b96b44d0d404cc7b9da0d8a86afde991a5f72e5abc92c17ebc99bc5cf67cdf547f9be5dd4ed504afbf922e7248ffc3c27b22ad55cc455fb22ae4b3a76f406da123f923b79573b41745bf28b739724b65524f15e86839bf79d0169c5b3ce2bbf60333fa4e4bee80e9da7d2d32ece40ef38af71f038b7e433ca48b7dd33641b906fc86794916f8f1b4d15325c8d8aaa1a0c9e5003d319a0101687bcbb878623df18c43bda6334e45524316495532e45525f1bd6057b24d3256b736cd9a39ee6d9b369a3566d341afd2dcec758b21,
0x1b4f40d1ba6ce9ad544049337604c2e9c09bab4990137723515a24d32033981b080aba49e1543e16b5ad2472260fd74072299c8b6b48548528c08e739c2e46a3345d24a1b2739a23c85485d35512a9230b914523512e84ea335399ba6eb26733746933a3415741e0e8f37bf2e4ef6037df501be768758b21,
0x2bcfd26173a5d28c0e74bae9b25dad3cefb5a7ed99b349a0d56cb5d3a6837cb0d81be56cb53a5d21,
0x503b6713b626bc0e5ee2b6c811ebf7f7762fb852d7fbb9feb06c397faba27b0b8f214b8c3d5efdfd815b8c2fdeb99d795a74f70f2bef795cb4ed3dce9d1c3f0d7389d99ed3f57e272aa6b36bcda7c4e9ace5f9c6160fee82e574c2fec0f13a4d8d21b00ffb5ee881c86e8d1852687f7706970bd6caf7babdee2f4788913a37347fae1b044dfab8e9dfab8b414e1cd771b2d301aeef0cd98681a167f42b47958050d0b7faf5d0c1fd5a1ef2de7797cd3da66353ac34dbadfac34dbadfecec758b21,
0x15b7d4897cd74f5349867ea60276693a84810af33bb938a2e85799dfd682e386f24cf5f86f24c4b4eba68549b4f52b4400d871278b12d5285037cd3a61db81d02d324ad275d3f8c3b5249dd7b874928ffbaf70fd90b349d44877aba33e6b062406d35a44dd6071334430b49f8eebfd69133589c08920854242a2486250a89218568e91c33ac044e27840c98039edd058f3ac1a7c649ac7b1a74bab1a12c685399d1c4e8530a4d3a25fc93f624f632ca0b1f70e6c759dc1d9dd044d32ba276d32c685993ba23ee88f2b6388d658c58318ce706b2c2398d65a731ac057f8631f97b863170cb3c3aca4c932cf0e93d2fa1e49d6526b6fa1e02ffa1e49960e564e16623e59e1ee3d0fd2ce3d0fa4cb11324f11f9b689adb88926e1a9bf56dd0a1a5ac4cd62572899c90c4dbaf15cc0b2ed5ce4b004e77272b2e23395978173710899bee36e99bee2f1eb74d6f6ccde411293062704d456965538c1dc5edf5bbc5edae3db21b842e2f6e68cde35418681a42d135a1eddc42984550e1f19c7e300e6828a9693209c3bae71656aace6b5ace6a3d8d7ac36055b2da1,
0x1a4e0002aad1ebf03eebf03d73cc1fd293f6ee24da2d4024ed338e8361ab8d8740c3f8123fb0b4d030f80b866b05c6c3a16806ea60f70e85a38d07e1485187ec35cf70983f42146a69038683fb6ae7ae7ca697275d1037120a7ff216cb94975487520ec406b2225224b8f760b09030790b6ee3a97bd8c1df06ae41656491ed33ece6a3d8d7ac348bbefea1,
0x73a9d6cf67743b3a85a1a74a08efc791dd51f917d689dce8d2d325693abec90543bf539b7eb537ea7cef53afb2534142ad686ba9e06d3a17d68dfa69d89a468d334c0f17d34afab4d97ecd40b4406fd5f52612d1a579ed91313e2c348516627f0a14f9c94961741e3d0b85bcd80abd4cf1ef9de6e9d975dbb1e635ef68da68348b7efea1,
0x19c24e8616c48968383a688925fba038935ac9349d5a7afd66bebbaffaeebe6a4358d3a8524c2b6284d3000e74812785613469424eb4b4b49b644b6d0ab6d6a868d8d022a17eec6689334a112603499a509686873b12360b449d024efdad65c845d3549e8c2f1ba4e93637ec1c26c93637a06b44d61523a675a760e8a9b5bb57669fbbccd9a4d069b75b2da1,
0x29df2bc4ee75039791578ae5786cc50cf13e2da022cdb8a55a6d16c59ac368bbefea1,
0xe8168b15504a79b3c804a219b2f156533cd910cd978aa859341a8ed9a4d06f15799a4d06d17d1fbf85b45f47efea1,
0x8874da0d868ab3d395ef776decf9a679ec6b059b75b2da1,
0x1cefcb47642ccfd7ccdc96dd6c5bbe6c796db3151156888b16f2e17059348b36c2e0b269177dfd42ecc2e5ecf31ae17059348bbefea1,
0x47d5cdc3616ae1560380736dca6207fa56415fdd734fcf342aae735223eee0fa0afd14f48bf34fe474975e12fe9d28a7525c15f5e16d377770b5c328b369b5edc36fc9a44ea29128b373463cd3f4c2d5c16ee5828b4767f736bf9bb8d9ccbb3f436be1dbb3c7dd7970aa4cb4b2ed916ae68ee597e6e34d014649b9b34d95c3616a45b2b86d0af86415f5adc575ab8a8ef8b01d22b84db9c5f37eb6f8fad31968da33f9592a8d4d68369ad0192afa58a686a32044df9f9e9e29f38674464f9f45e7f84d19fcde7c65a3e7269ac6262f73590f9df32a8b157dddb7b26735a68368bbefea1,
0x8b54de0008cc94657a015498db19698a8b3b844098abb844d6cab8944b8742031773e2273b859d81d14e8f1c7f8ef6d7d44b243bba24551c089be73406090fd181fae0ec358b79a250e7c221cfb471e1683b1e16c6b0d7e5d97e2bdbbc88b1422834dc445b4ce898070c324c6dd1e8f341dbdb8c8b7ddc1dbdbc68cbdbf7744fe312930645ba1abdd7865edc95c38000aad3c9f3a2e50155cf0b7ca02f1b2f6abebce2f62af7378abd01c5f258c93333d14d13533930968b184aeaf807d337f1433fa4c1d11f4cdfc50cfe9301324c0c4b543124033ff947d44e4337a14d564d9d2e4f4172c5e4f3455c4d0a72e9a14cee4ee95af277279a6677275af4d14d313a58b1dcd2d12bf4d17a589134544c518ff48fb3589b4bf62c767ad99e89ea4f6279f39bb5771eddbdaf3cf6359e66db75b2da1,
0x23da5a26039a01ddb147b03bb62c0f8fe3aae016d2e8bca34498d0b314f1549af1122d45e5d1442d550d6c4bd446d8de58d6552674d1680d73c555ea28cde6c40ee9b69b143336c6261ec6ee26c7b6172f7b9b663542e0b26834f85b45f47efea1,
0x53ad1f29b2d286f55378dd9344da0d9dd5b7d68aa35a31b3abc21b466a53d92950db0abd86c21af32b262a75776ec6db1625fabbb7636d8bd436d8ad9926b1b24d2f63087291a665e9e2afb7974137975de165582ed8f31ad348bbefea1,
0x453f537a0e6ff469b9a537a0e6ff40d29bb9bf26a0c8507d168b10a79edcd3fbac5af8fa1b69b42c642a0e834e8fee83e04c2dc03c29fe53a9b44d4df4db4ba9be9b1ce4fe9a53f5375364329e83a1737ebc8dd329da217e116946998abc3a2f1379bf4622e1f993adf6c197f275bf4318d9a2d349a20e7a98d97b45073c3441ad4d6c56a83a620ecdd9b8cd0734cd4ccd4d35d4fc55ae4c95690bffc526c8aec932ac17fe79db9f5d9a6a9e679ec6b059b75b2da1,
0x8cb16af4cb168cb5a9a456b50ac9a7baa68658e465af35051ba32e15f53030a2becb50e42a7b094b8cbcc2ca8c15656a5e076b585e96ddbb6141662f336b4d8395d9f361d9cd5d9d3762abb27b8cd73ece6b4d22fa667d9cd69a45f47efea1,
0x7030e0a6e40982b19840c6600080074e01335130530c6804c4c71a13934026c084e71c13dc69984cf2f4139c60942ea5a53758ce56413f50e21386b04b50e1c6b4d98d72ef86b1e789bf0a7cf4e4d2d7e414bbf02f83b58da671c1353a639d48535e56a18ffd4b5400a5df5677b6d5350942fc2ac117659daa83db04957f1821317f1f71743586b2eb53db362a9b17508f5e05099a6add78250dec5fab0284a87360a16c3b9ebf08ffabee397437a8718c5a09ee3d7ff343837a1bf9ac0138c405a86fc6a97ad79aec8b2649b00258502142696b0104c9379498aa234c8b01427ca05e5fc04b65a3a649847e010b024282384827ca40a8598264826412d90af2ad3e755458795f1a87392d398f996b989bca5574ed30f679b6635c2e0b268368bbefea1,
0x9754deaa76feeb0bcd035cf06b04f34c1579a048cee8f1b4d1556bb9b20a08c3e0b1717adbf838bcd0f7663774177772c56978d962fdc1c5cd968c1363134d367615583f18be5afcec0d661d5d8c68232989a029aec8d6b1c825709832d85ab0639835cd157f39b1de26ee86b9e029e8ce35e275526e626c76bcd86decc4df380edbd9f34cdede27aee3ddb7b3e699bdbc4df374c339e56cd6795b2da1,
0x3d4e15b98c2dcd7d4c1d3dc269ae6da6bedc6b8b5602b196aa8f9fafb71931850c99a89ad35f54dd436a2611c5d12d0890c9b7df90fcb3521cd79543f2b3286cc214dd7d94cd18628072f7150d7d94a875f5a8435e00bee8621b498faa00968603a59bcc341019dcc511b653887319c7e5afa9b987e9dd3188794e786d54804208616d540bc6f7d03120a2624031f2b00805a8d8ccace3f52d4dc4a1b95b2b53746ad7fe5ee9cda2c601c193331300e0e7a00094af3d3ec843327a7a9621bd3c02f706caec405f78dc18974c6e5763831265624caf197b83e25e46e0e000e2e0ee22461897118715c5000094574dffa843a694b2bdcacb0655304dcdb18d09ef38c67cfdcf29be79ecd3b28a669be79ef736cc6a8da68345b45b47efea1,
0x26cd5292af1402a80365479dbd182276f3646089dbcda015090869eb559365a8a933292ac0002180806d9eb1154d85a039b013d1200b902226d1136dc8111366c8b449d5e01b3592ab64db9a5588894966c316cf373da29aacf29c6b6f847ca71adbe6c316ce7bcd6819c278a9ed652de7ad916b14d565b3cdec827ca2d6ca679bd94cb679bcdf2ba631894c738fc45acaaa9b2b9094cd646345a2fb4d17cb5ad4c671d83fef7f18b165acba5acd8b5cc6697335ad16b103174f35cc79194f5594ebdd55afa74bbb892fdcd90a21004253a7643a69d902129c78abbb83a181710a84dbd0a8b9b31b10b79a140063218284254b04f257c9762c97a24972031b01ec9798f4b92f0325d3254c196b9e5e2d692e5ad780706bc033596ba6aa60e01b13582d755c19b217066d61835ec578860d323d39dfb59ffd5563461d758d1b83aa30fa8c0026a636ea66d0caac1de3074dcd30f0554c7410908458804144c700631e1cef11bbab1a246061f7214c7a96058f1fc63bcee18ea5237bfa94831a4bc5a5a54fd3ebafa05a1ea0c16df4975b7e13558ceaf3014eaf497304cb6fb65805133abd6df08c286359757c031e51099ad7fea2816216988b79405666231f2c0a20aaa2a365c40b1a036814d0163a2d8fca255a12b1332d511544312668aa9d843e63110f9c00a5e98b50061c02b87072980be0aa01792b35b3e7a1fdbae730f4336d2b0fb7b1ca6a5b2d738a6aecd3f771edd8f31ad348bbefea1,
0x57269a3c59afd75372375c362ae3bf3b8ef2a9b1558df34b9cd6aee1f735cd6aeeea6a9f62d5aee6aea38fe3586bc77cfbce91ba77d5b62974ad9dd342181b511c7f543dd8d908f88ee52b45bdf11cd5c16ee7345ab9c1b0dc5cdc688577695789a87a1f4d3c555ab154bdd0f6c51cad7ba1e6c2de6e23ed1c661d0f12b0d1e87b53318625aa2c47cc09514d623e246dc451665f59855d862a8d1623fc5a8d151146a271f6b8ce4aa2c499265a9a925e5aa2c4e239a6cd6409f1ed32f9867e5c4cc4f50bbe619af3b072b5ab998d5795b2da1,
0x160f9bc1b0745e94baa1797a4296bb34d53762694f5d9a6a9bb132970b82f4b1594f5d9a6ec798d69a45f47efea1,
0x1869246d07ef9fb236099fb213495898cc398c63b0e53298d22611b1a8dd0ecacb6464e55ce9a90c5b68bb6944dbb86316916d15a8d56cb73a5d21,
0x17d761de59bca3f7e41cdc65b79092cdf65b165c6bcb28616990c779644c61f35d316de59734c3d0c985a64e5ee98d1878633298d1a1a6348cd3e72875cb4da84d968758b21,
0x164cc78c39e747342f27426b6f4ee2ace63ddc39db7b9a5b7f93a5d21,
0x661fa4da155a9a0d266c13070d264c2d1344760c22668126d719a2a9b025a7b154e2d0aab5d5f1867d1da68a8d81371049c6e22d65e576eccb3c69566bdee1bcda2da5b7fb3a5d21,
0x4585bca09be3270b869ac686fce1a6b1a19866c4da1e8662989a9b43d8d6330cd4c61957bb4398f1b6cbdf55ea6ab7f93ac5908758b21,
0x39d4eafbd3a9e4993d4ee9dfaccbe9546a98d855da7617d547fb3a6e9ae57dea7547cd185a2aaa3e72bece43a3dfce79df8be77ee552cef817864f394f7e62d3f2922674dca496b40d2d3249a4ad35a7240beb25d3302aed3d06d69afba2c0ab2a8d5ab854d0b668c4939132d79633a629fd669341572226c2fa59ad325d35f4b392725a5f593b992ace4a48f1f56ff2cf24f893fc4fee3c0acef49ec4f217376aef3dee6d9cd6791af556cb53a5d21,
0x4a363bb187978e5ffabe31d5bfd72938ce93ea9373cacf927dc4c2d9a3878e62d9aa4c7bba638e64c498338c798e31cbb6c70fa4ed93b31dd32aad58be7dcb3b31c63da6552608e93387b26f9f5a9cdf3eb561c97346fef19270f7224fc968c0c66a935a387b95a6d570f24ec1861ddff05782ff52a8fec9e1ccc6a91a62d9360e1f62d3bcced26499754dd3ba96a74e4af1a873beaa59331ee1fd47ea0b4f3ac9cea777eea9b4f71f7df4ee2bdf7dd341bee31b1fa6098aa4da0daf10154c20b1be9fa58ed37ef69e329b833c006781a279fa000c69ad3936254146fc4a7e8c74033c9533a263a24ae9c966ddd31a08cf5fe84cc95a7292681411cd49305af23011b9154476132cd11b24c163853f3b37905265f9fb30984bf38e5f9c129974c335cd93e564f57cbd596eaee6d9cd6791acdd6cb73a5d21,
0x11e4e9e247c9a364469188dd9fd0e549e75a0d2e73ba33a35d09308f2222fee2b5f1cc3e11b8423b0c47910d760f68e1aec1ee0f81774ec36dd1edb90b64a52c994d836266b6eecda25b6c6269272eb65510e499325f191619b9678c532f4d5791bcda2edbadfecec758b21,
0x262726268aab4c94ead676491ac99a92a2d6b1ac90cc330cf1a69bd585e6af5a6835a5b7f93a5d21,
0xe7582758b9d62f70f12535d33e88cc929ae99f4764f26ba67d1d9cd24a6bdcd14ceb94985760530a4da74cd4d431dcb159259a9828da32cc192a8d6e1274ce614d7b14d6c168c15599e6385ba6bbf57defd5cec2ad2762d96263f13bfbfae4bbc4f36f70b6580b7bf4abb19cffb4fb3b0c057a79ad8c2722dec62e6b124d39c6fa4db1be95a097c529bf47d38be483fee4e9e8b0b98c4c358d318d9ac6854e42ba74608d0aa0f711ba171a1368c6a24bd74ff427c9ba04bda0d305c985ad160bd0cdedec6d9edf066601c14b41c14e9b074fd8d38f61cd5ccc6b8d56cb73a5d21,
0xcd2fbaf3df2fde49afbc6788ffeb037e1dbbff4be91efe9bae7bdbd729df70d7b8b5ea4f457de99d6883e3dbf0dff5be34774d739b4ce630533b33af347a677b7af3dbd6dec60b4fd2b5a2d3f4ad4d3a6b4e93612dd3c025f4765f0096e9fa77365f0096e9fa71b8bced33daba6712e99ed3b574ce5581d166730e4e61d234e974c99f2696b1b3b413b8d9dbc03769febbc12c93e6ba62d24e93549264d6988bfa4d4de61f74c93b4c0d92769dc7f59b0dbfd66c4c06ed8aaf6ee2eafe680617b94d2d30748064113f1ad0061401b0bc02d0080c0007788534b9618944e2712142de68db5c8b4d98743041d363d23560c225d3e5190ce25818f49080631381728992c67a392c65136083a4332544e0f4fa581092896736aee63502feaad6622fbb787beb2d4ec758b21,
0x19a817d42c9fc0408cec3f0d616eeef7e5ac4b16fcb589365ac485ba9b9ebe6deeef6644956c53533305b9c4d3f660b738f93f3305b9c58b0b7388b4e3714eb905b9c718d96b4130d154d9f9f808d537ae7954c2d4d05be24d9d3a666eb616e55b136f16dc42dcdb4156726068e3a1126068ab59ee3e7afcb4154b31a38d8b08d5c5c3b8fa2586e3fa1c8d971f1a3162c157eb02f99bbbacc3302fbde170da2da1b7f93a5d21,
0xafb3436ed1b1feed3a9d68aabebfdd7daabfde8492d582af40cb31e4dbec4f3a325d30a618c84b4345526c63674c2a4adb6995509d3168b6d33660e98f3a61484c0aa84158d7af73a66ddce99b7777394abdc6c3d85c377ba5b7f93a5d21,
0xba415ea6f34499d1533bc8bebee49f35fdcf466c2f4c7c318cf0c5787179d3188e702ff1b3bb40c867f9f4168511741e4ee88a16f4c6b119606c14192a8666c61833734aac2d9ddaf333a6798d5d30cd7b1aadfecec758b21,
0xceb19dd315ddc8a5e6690334475cebbc70a483494ac27f770907a0f58fa47de3b800c6cef1f14b8c3e2978000fee3d037bb8fb0b003c31d63b8d2693ac83ceb0e9fdeb1e07871e11bb1b844c00c7dd0007ab06f18d18fd5837871f43ca4001ae346ee3fbfd0f3b773e053df3d5f563853be563db6eadb074b0bd2acd1b4ab5af735e86df6a763a5d21,
0x1f4dc26de98368b6f60e981d31f70c72c48c65519e5dc3c33b9ca632affbb0bbfb90f0c70d0fb48c352ac98658e5a1f471b55a7b4f218feba397939714198ab924ffc0f7ffc4e4c3187cb930e6690c7297706de30f794a75961f67a61ef567d4eb1d6619668661d60cfa9d7f5bc61e341be8f8b1c10862c7042b3c789ca34b11a4105f21bcb9a1cf51a84adfef7f923fc93d3d74f661f31731cb3d4f73d1d63075f4693af2df6ce5bf43bd0deda5799efe3acfbdb4a19491b783bb8d8f8394906f1f295e7b230743794ebf6bc1e9c8eb864641ec3c8cec1d6cb972f6eeb6e0e5e4a41d6c1d0c3d79ec82f119077432379347a2f3c9a3eeecd0067b968d49fc76b9e66eefddae799b663526df6b65a303a5d21,
0x3bc91d2fad0c1893f1d7a1a454860a4c3705114e968751d0d4b93c2ef13e995cf298fbfd4fbca7f5e47cd060764672d172fa1f7fac8b419396c0e78f499f19cfb74c2ff728e7230ea385fe1c61f924619a39172137d728d4698691c6d441d8f54743c8a27a183b4883647e98be48cd0f0796362d168cd130ee30ece69d0dd28bf6a2f8ad122da77340ea2c7ba072b65b83318b21,
0xdfdfb1f0b5ce2947c6167cb9c528f8dca8b15c29794c5629f78629f7818e378538b7b916f2971da61f08aa507dbced6d21c2e43636190b42cf9da6247e28aabc4a696d291b30445bf0f48da14b742d2a91a96e85a1262ed3aede8425d7029e17eed3ad9b35942f0bc2e3b07db29aa639967d98d7a6763a5d21,
0x3b5de6f4fa4dfebf336b1931ff8a79dbe74f5f7fd7f01f9aeb564f78f8dd6f688c3bc7ddeef764c30f7bb564e4d903f01eb56f5a103c81eaef2bf24c81ed3bd6f466d4f903aa28ad7a0cdad4493f98b528ccdaf7a7c51c0c6187bd5a927e7df922f43696fde0240ca3f9b5917eba046e893a4649f812bbe130ef1f77b6c61a8a308f0def33f85bdb9730e03c59f4efc03bcecbfe74ff0dd3b7a5146fcaaca3a74a02ca93631d35fe5033944c222fca361c07bb4070ce2dbc3812c07b851270f4486be893c7b67f846a2187cc5994ee2a40f464e207fe6f4c3e2079475d19bced0c0cf6dae9f603c81f80f76deaa7cddde76763e5762aaec32ba75e9db00ef77baeab3f4203036d01fedef7bb5b4aeed5652351b6ef4a30d0db49c8988466f7292bbdcae869fb44179ebf436dea75674df2f792bf8be79fee9d37cbde4ae9431181ddb5a4fbc616e0a3e5efecfc95d133ec271e1dad36dd9fde7fba6d20efc6f22689b844c1dba5a0cf4965d3e9cca27c1f4311231f232d513e312e3328c7d844589cc83bc2de0767c4478f99de44cf81de14075ae24f8088913bdc11384befd77e1d490e0234da7b0f9720da003d73fcaf12fae7f95f124569da964fb13690244bcbed9fedb544fbbc275f49561eb894b9fee1f961ec49428fbcbc1973fd61fe04ab9feb0f92b8a2aaca621095d1a74aadc6210b85194d61eccb0f46dc10defb2e312e49572f1f9cc34e72a31f394a5c96512c4211259a262baca2cc9463f0763d3d88077d8f5ce133cd7344d73077ecd5cce6bdcd2dbfc303a5d21,
0x6191bcbc5f79388c82821236d30d8df288a0357f880a288a0357f8802d778c5142d7e1e5c2a0e54715002352dd0634a4db06c6d4fa8146a3407b5fad517dfe9c4e216f4300423e3eb6b6c1c59206defae040f9894dfa1e34df42537e83878e01cf4c3d62ad3d8b06fc60087d446c55c563860c87a659c1f060c4411f2e0c88191315e0c1aebbece50df060c11f4f1384510dd678a8022bab3c7edd51bbeb83f703b8d03a13640f4b81fc23a8e03f71fd7176d83316e3804581e338f1c1c578e062bc4b1dab3f1fa2262833641ad3fd66b30b8b39197d6162e4b1e38d0f5a30622b6e2909c007c8d41898bc5e97911006b69ca003ea051235b233d7bb68f1b0fddb44ea13902710a84e00709de1087271a4e7c6dd9ca1d1e9c3f8e2e18fd62987c237a18fb7dba7aa3f46236fb0c7ecc3a746c6dd16235e98da3415d602bacba771beef387089f6f1fbbea7561fb11089d3cfd89788960c3eb0ef0f8464df113a7ef4ce9142af9078cdbbeb2cfa25cf5d1b12fbdeafacda887ce17c55075a84683ed68396046b225e83d62f3cdd1965874e118c91bce9cbde4dbd0e3ccb917377031881f8c0e65b89966199761cdd3c5e7b8770fe26746633778a6ed87f0f959b5ba7e8b80181700303e1f2c3d87f57fabec3ce5877cf8fb44bef3100d57a2fe728a633311f6f1f7b4e0e68bfd56baf2d63199888b2a726114e4ebc64cc20c912d793eeed6668bf5aa5b5ae145b14d3634e9cb5be317b58721c6d0ae462befa1197df47270a32b8319dfdba74f16c32befa19dfc5bdcd0cefe2dae0657df433bf8b61c5ad8a625b2d745eda2fe625b4b79ae2316d2dc4ba3610c0c8e3cc222d6ee874e3b67dbdd62b766338f590e3a7b758bdd70f981a1bf094a7c07ff09047dba74e21f1ddaa1c7aae8d5566dd3a7c0b8b2d7047ba5ac61fb0d26c431b19bec6bd8da3716ed947cf5518d7b1bf11afcca4630631b0776dd1636898cee76ee1e71e019d28fd3ed00cee37df1bdb88c7e876fbd8d3d9b37d6c3e863e4686181d3266fbbec8bfbc8067e90526fb1d62ecb11f7bec36fb3efb1d1b7a6de7d8dba819be8c46180ecfaa3bd0d8d6368d06e7df6282f76c911548e86d1a190d8cc69f7e3e51476a2b11da3ad37caa8a55b6db3a813dd5db6aabcb6adb28eda473b691ca332daa295b5e9e51d164ddb0e1ffe552c5e617e65d9c91a91cedc477913f1d1a281cafe67c9d91bbce00388f481abae77bc6d216f2d8fbc41b8002f10d80728af8be0dc0f08d718d98c4f8e1b5f871e2b5be7d1176df7003ea0dc06d7e9813c771de9de3bf462b5ae89298b2ba34503031581f4c040d13e36b4aa2f4c07d3817202780a50126c09d8ab583bd4b19fdc3b92968ac3f90a743d1c5bce687a38b76d7a3289de3bb8c774cd1bb6c38ed93b0e94f6b999db28a2658bd1148f51a891226dacb2730ab14a89e1110e1a6a358595aea369226d644daea359a5c2cac2d29470b4b3959a1731211c4d60e564e16566e2271204eb9b97558f537f68d5044449bfd5013ed29bfd63e22a5937fc27eb1e11b87a8937fc27e429bf95b457e45ff127f59f09e84ff27f89e744dcc69f7393731b1a682feef332f7d98d50b269b75b2d181da1,
0x11154428dc050851a22f135e531b4252daa4dbb84a26bc86f2a386f135fb4b5108df0e36a36f428d90fd83d73f1ab540b540f14246f0f73c7e3436bf1b0bc66dd0879c78500dbf723437c7a6d5e3390eb97b5e975eeef8a37866dfb918edff6683cf2c99fe28ba5de5cdbf0772c7bb879f3897796e18ae5bcbca4b7617bcbf0f85a786da88031e78b44a466945e17ce8221a6345cce5e3d1291bba728d62dd3071e86e8d32864c69d1464aeecaaa19e1a2f1d1f0f45da1bc3f118e11983cc7cf0f45c867451be4f98df0db797c4678106aff5787c95e1b699f119b50f7c3a6fe3505e03781b7fa06c68dbed63b531a8dfa71e03df88dbed70bda8fbb8fa70f1f0a0def8f87c0a7b5caf08c78a50c707de06384acaa2981ef47a3e1dad37d8be9f44ebc3b4c4e38a85c54850bb4fe2cf1b7de2b7ef14dff085a9bfe34df2142e9241c7816d0c873aef15bfbdd1217cf143b2f85ef00428345ba47106af020018440a16d942a1643f8ace16f9010bfa80032843e4035781f50cc5f17a378064635700f895e28a0747a30c8d21474643e4323316d0a799da4af4d9314f294ab9f33f6e88b3e1f311f575a22c8303166f3da3a9d3b4d7f3ef785c160d22edbad96bb73b1da1,
0x7b3b839c07606b5c0fbbc6d503c0c79c7b1f789f77829fddeb4ff77e9673b50a8f4eb9f4f839dd1d7dc3deeb83c70a5dcee875c7933c5268d84838539e773b5b69789f5dd020ed8923fd9a74acf4acd2baa0e8611599f44567dd7765314e29e1a95bbb54ed6df99445d8212adbf1da7db6c6e54a629c53d2bca3c3ede4a3c70e51f50c769bcebb08abf4de75bb4760de9ba3316d92923a9031e691e29344f18b6c95a6fe37adb8ae130fc552dc715c2a5b8e2e5715c3614a064a68a57d1e657d1e7862cab817c7b7718cf1c2e14be2d8663b77712acddfc7862e51bbf8e2f8e28c6e12a25fe84dd23a367d1005308949c44be377b1a95889f444a712fe225d8b55bceee57d4fb0efeec4b88fa9f5959f6332bfc221379f7c52bc6223cf114f4ad28f3c34653861e7f785326029f7d35154211b85f84405c5347c798b8d86c6c4bf276b98f6d7e9183a538614e537cf3d8d478fafbf93b1da1,
0x72a07eab12886729542955842b9818ad083009e4e7a5fd3d281efbf4bf82c7aefbc5729e8dfaacf4d29e8dbea1be8adfb7c0cec7958410b4ddfad1c084d184eebf143dd2f1c390d43c175ff1dd09dd7dbdff75f46f10d387de375f211e7fc1f81bdbdff03818edbdc99b727dc32610c03ddc3cc99098ec7c8dbd1580e71a64aa6dc98f7721257750b8c7993c040fb6d9db863a7c08dc9f73464f9369a2fe04a19e2730c31c4c5cce466046fa1841490df42cf673f581e884c4f7bb3d064f466364da31b257840caad11a55c67ac6bd1b7b606f8d019df1a0bb7c68d09a5dc9b977949ef81819b6acdab5be0ce2ec19e33e066d6d833bced74e9e9f6d56b6dbd818c3edae7b6d818c3edae7a19976b522cf666d70b0a18896a3984e1227091435b0cdace1f2469ed6086363041f4e67b5472fd3697c4432355231cbdafb7028c9ed56cbf4c95feda312bfdb3afb79eef16457681be8fad9da2be99d50a47427606de46aca13e48fb476f7918f978ede060c91d09729e9178fcd2c0d729ee0781e7b417284599ece70360090eccf70407b97af7db34a04732972d885c10832390c26fedf420088bc4e528088b0aa9c3b5002224ae0236322808f6f0eee64127ebe7c039c03780ebaf089b87afa06faf4e53bceb36cc6a8dbefe181da1,
0xc52528b6197c32bc4cb7132fc612514466114529c3e1c1f81a1cf7f6d439efdc4554d907036d439efdc6372a3de2dc3af9fe1dcf7f9efe862ad91bbd3215db236052b78050a86378456f40a83ec6c0e47ff40c8d42de01e0448ae64248915cca14013849585950ac528ac8ad91bc12a15e16f4080c523778f915c0a87102a6e0546f114850c5c2456a9c7115673554c29f4175ceb39abf7f3b73b1da1,
0x14a71e32b934a03632fe99406da2534767006d93fd636c9de572730f99319c9cc4adeff5627cfeccdee8c6dcce8f7b93ff4f86db458d640ea709a0dbc8ffbf6096925da7fe323fc13d17c98307d9f3faf9bd3effd76ca51d17f5fdca507b43e8afc52e1dbdd29187dc37472a18f87dbe0cbcf332bdebdd2a62d5bdfa394f95ee3119da0541f5eed0fe15e6da1b78f9fd19337884c469f70c8cfea3216e5fe25e3a33ffd73af8479c8f55fd96dfebfbd87c3ee7d8c3ee1c9ac67007fb800dc54fb19fac7d94711feb88e2ba027f8a04ffc22b5396c9dc26a3f111e878f79833a236d63aaf31ff487c0cebb45b3f0979b7471ef96e42288413b7c4f803c786f01bde8f7c07c0315200c1502b1dae8d4700a382589a6a301698af725bfd1ff7fafc9ffae070b80f4fc1e794ee1758964047b966abd0a8a607b8c8f7ff4fa67c7e863c5e333c7678180d42cada44e6f4cfa6cf142d80b0a84d921db8386cf00ee36db285b78507d337870f86214e3b561940a11678ac9c1c3cce165b76365e71aecd885bcdb617c2edc5b6ae7cf274f46ad68163163deb9f3a7ed56b12f6cf8a51381efc24566a75975fde5e3836c630bf6b1eed1d3d81f8cfe75fe5fe2d9f22d9ea1098bd8c57a8d7b6715ea35ec2428a0a265b3fa893e0b50f724e93e8326447323de647b8c68e2828f48dbe37b502699f21da72d863a5e1f761c51587dc50529947d02398a2fde1f18596ce9acf4fa51b8b9312517fa1d643714cdaea465d6b51827886444123119c5b7a4f939e248dbd6d0c8c7c118c763ef8ef226099830d211843cb2127d6c09d3672f79e27c099872c127df178ef3b7e146ed6c0559bc05f951c562b1176acc26b2871dc12f1fd478ef116cb6bbab81f064e991043959457757e1f1118970f76d7b274c2bce9e64daf6465e2c9c163550857c7bc4bfa6703deb223413829e1ee38a20963b1c2bf83fa9c098e048e4e4a738a0531c903920539c913188e0ba231dcac471ca8afc3341768d53901184711e4791a894f6b99c30a729ed5ab99cd7a3f7f3b73b1da1,
0x1464e3e98f47d7525fbb25f650a51e72a291969ff0a72d3f79b611d485c4be37a90b897f0ca76c795af544bcce9a98ed48c4e8a3e54f24f385c31cbf91b4d0e2864c6a7b57fc47fd51f12704d943b1c747fd264ee93097e0b6a66fc856342311bd8e22b53e1a1d4f8553d1dfb5ef96e42a9e4f6430dba8fe2deff1998d46ad6ebe3b5baf8ec6ebe342d88dbced545190ac419e3d9c0860aebebe27d43d8edd8f13e862cef7c51be30c20f9a0723659fe2428c0956706060178a338485634296fcb2f11ef67894696feda0b7bb83a08faabb3c48820e103deefb7bb54b142e08dd921dbdd46ec421e77619dd426c7682ec76e8e3dc6d9e606da3dcf3030deeaa619b20a828700d23c21554138fa50a958f264037d708a8658a8f143b1c364804d733cfb31a8e6b99e7d98d544a6cd0ca9b47efe181da1,
0x69da93b5b692d79de9344a913b3a7a3348646a7712f0c794ac9dfebe88effc3a9277a9037a9a4e7d68c9c53f4a5714f6ced6d4976b624dcb79719ffdc49a4bb0db68011dc0dd25db065be47cfa808453d2bc8e7dc14ae29edb23129f7a63723ddadada7d8a79f6e5f23ef389e5c53c3205aa9696d4928266d7a364de5ae2001e246f4779c8fe8d1a14f85c4c9a0dade2d76b0cc9a079775b9814b79434aa5cb97a425d295b4cd7d63c47fc37e7d1042e5e91f4fb0cf2e4274881a4a37be8f94bda45cb4efad298fb4fb3e8c7da1de0581bbe058296a96131060a70654b0797b882012491f78b9c53140cc806283da923166120a7b96a36be38a9829f6b96f530c48f18d029f88496b31e864338096d5a2a76af591a30cda9262b23d4aa660c7a2f2d3bc2864df1c74e4f0dfae434ebf46661bad639386273e14633c147d17120fb8b267c897067937518c66a8e6190c32a8d472764518ca8c98c89953309829ea3d4f26f4e1d4ef28d4c76358538f89a41328c670ea4678bc225579fb1cc1ff619816f8dbfba36e3079f7761ac2eea2beb59d70ee428afb4be428afcc1e7f0a8763fce9f0ef0dc8f9d644253af8983fc60eb3e26c6191526c6697c75c562b3af7879f28e074bc11bd66a35cf87003034ae75e09f7d39d78204a376a8ef2d875946d1b96653acc8f035ce8c9dbd33ab24cdabdbb9bbf8dcc9d80126a376bf79071d6758d557cebe7dee5fc75e0df3aee1f5ffdb5fbd6a2083b460714000495cc13ef77d357fe0a4d2b70814a7da5733490056d5e25f1b799a4b5d20acebe47ed7bb6a336aa5793ee0400db8404bc1f484d7dc21f442959052117d5de75ed5d494bb5706193ec0193e80a5782927d3ed2be2196af8952572d5e66e3a48403f3ede773d2e9b570a7f4ae4074ee52b99b9827d5c1800f9aad5c6453d2b0a7a563260ce47cfb4ae60c9f6669bbcb1b7c583ab189ba85be92680d5d53ef35d3cde690247dabf827db57c80538b7d2037a923cfa841e135f01f001e7d07140a4c5bf12697ef079fd2f0a135c009bf008019c3fe11f524036e93a508fa0e8c0524c5f8dba4804179d1a0847cc3cfa4c14f227d86460196e1b727d4014ea389727d4048f9f50053895e0538a70d21c28f178f12bc7c85129be79ef4ab3cf6d98d51bb8fafbf93b1da1,
0x20df4b951946e2069dd47e2a381a8fbaebe09dae6f147b83d51c0f726bfd383e62ef409d193f91f6839ccdfc71439fc5472039cc9fc4fc19ba8b97e8bc0f8c8e0dc5dea768cf5241ce62e0c62ea2054409d6a7fb46b2468b873b80e7f064fd6073a5bf0ff70a13dc8fa2eb11dea77c48c44b959149ee4751a0c2111044f8faea24c2eb03c53ab0e2889570199602599175856220732750a9968ad22968d1d745690b38b93816103555188c814030338943ae8de2c0b16a875f3dfa48a5f826ba964371388b79d3a5bdc1d3a5bc29e3958458459033864fb2603d5cb63903596c4584ed788d469103d5da962d6b0a38650118ade277015a65cdbfda5a84f3749e15b710477a28f8a3b6e151db3b646658abb0bad47f462a38ade907d2ae32f45cb0fb78c5e55c55f45da5ed855dfddb0ab98b9f4518bef708ad17957ded17997a2e32c71eda72bde0465c0ce37bed40d7bccb0ad1791519467eed30a8c2aa328d1ac2eb81bddbdebdc3ae5c827bbce379db8452369de8be57ee517d1dca2f7a2839c27b6ca2936d5845c511a768d03a249e8e1125d88a25ed823009311d6ffc179abed7f85403da1b9e188d25d801278437145607f52e08d211a2225dc1161a4c2198288600d1a30c1190451549cf5c34e001a78e8e3a6e6080cb171a4e788149c2888e12405248ba52709c49759d0f37ec3d6811f07988f85c112e092e484f73d22bc9e66dc8b713dbce6bcc5f3ce6be45fe6bf08c5f9b7f0cc66dfc336e310f77335fb97afe1d2a84f78b494bb3bb3d1e68ee3444b3d90211bd8fbbbf3dadaaa1ad98bdc7822a93d46860ab451b3d0af8b6d6cf4793d897047fe3b5b551e7261cb8e2daa8f3930e5cf08ce1b30dec3225eaad8f3935c21d964cc1cccd16c3c797d3d797fb1db7ad5e01fb5807927fc03db1ab7bb21919b21bb0faeb3d6a2c826af0f4d9e11babc76403dabd2e1b3d30c8dbc9edb196f3a7d2ed6ce201f0d16fec3650140919432a6a3468b7f0ce1007a8807a34754751a7123c01e6522c891ea0c940070d6451803c91e14f51c27fe2b24bf158a92c54aa515b4bf3af6afb5df78618aa68ab0a3ac7083e8fadaa8f8456554ebed1477eef1830adfbf523b55fc23b55e82eb582333bc0c92ea96ffd5508ba837d561f6abcb2ec7dbd69106907769aaaa3e6d7f56ced5ad13de44ef1cc30c01fde3985b5de3987bee01fde3986230a79f106d62206b5e53b6bdec1e1c10aa062c3e21bcd2fe0e182d5f844be041bc59e046041bc59e0f222d1105840b1a2821af118f0237912f0cd1908c79112c2058e30447c602c46dac370dd7b480f29e36f2c507c7af20613c50116a88babfd93abfa8047c35b45646d1375c44bd3bd2cf600928b25061a76edc1a2a5c0c2d1ed7f49a4cb0f2ddf4a7d6346845bcf013f4204fe95e9de96f763e8ad2e28652d212d49b314d94b1a3dc1ff76977496a348db8aa556f85725f1236f55bd4a47709146a520794a4091f481246e1dda4a578a5f5dc834ada29469295040eca14b87150b6d28abf7792149009430c94dc67b01714b486ddb36519c60b68614fe9040916cf1b70c36e3a5314f486ded7d86261e92943235b21661a7a31d2ae7c62d24b685da4cc6d9f12e36d04a641e9c0070d05394c81940bc7d26f1e81a65b14d06468381272341d1b4c8d0604e0131e2f12ec6df4cb631bc18c0e8653100251eed0bbd1f1a3e5fbb2a111fe8582f177d3c7fd0b98f27030bcb6c9a1791f26c9cc7a30036e052525c12495aed493a4e4bcc46246c625d18a34c61925e53b6d2e27174a261f74ea7e14e1b49c094a6422411a4bfc47943c5e21b48f085188549e96af5ff62e943109e3444841f31685c703cf042787972f219022a91b8ba58d62a88aae50d508fa628462fa7c5898eca09bae71739f438eea91a0c3af43f42086d5c0df55a426ff4a55efed5d91b86f45708a863e14da2d92378f1fb5f9b54bb157ffd87d0ca3809bbb45dd9009922285dfd09bd900daad4628c2ee0153f0c29fcbf08853e9282f49988bb4e3251038888f153cb796e9282fb9313e864220e9e232e1c464004ac8c901e716012e2120154015390d44cd529de42f4e378ae946f1e970e263d67b6cce6b13bb1a531bf5e6df7b73b1da1,
0x25eb456391abbf182ba5756221fc6bda6ea6cec5759899a86592d661935173cc973735d5c5c2f6295dc8e09a212fc4b2deba78b1cb7ae9e414c7fc0bdd75a35ee4796c11fb9d266e0c12985e90ffbf991462451ccd74bd5756ad1d74bd9832bda168ed6a35cb6705e9e2c6841dee1d6342f542edb878e1d6361c423bef4d1e16dc0f1731ad1dc21b68e8899e11972d5f58dd6377322e3c43635c231e6f344f1c1f78de218690b80cb8c56df4b57606e2dad15468df4f1a22198c5f8c311b8ebd63a42b96fc92371d7ac2146088344461467d51ef55447e8a363783547f4552c6cbc4da1a623192346561f387b2c6a34cab263ff8db264d55e96fe296ec3823d2d9f4cd746647a6462d823e1b7864cf0b464c25f8c687caec532612fda636e72608f8b78db9334dd5dc8a4535cfa29c34641e137048c52ba3391f8d9171b4fc53eba91c8abae2f9126d2266cf85c68c0a6bc83cacc53b4723c8f8a7575c5db2e0f35df0e369f51aeabb6efd56ba91d77c38baba8ce2ee24567717006c3cfb6c46b140df3ed2b5c01eab66b303d56cc0f0acf560541ef16f708c9b43ea0f64fe2d0fb27a4d9a5d56cb8bf67c6b202b1ec6c8676f8b660609b302b15246b55635981c8fe28d6cae647e1a31591717acb65c5d70f1c347c3a606b3e9c17878c8a8f7923c0b67d3f8f8f4ed5fbb15e8deec5795715f1578a30ebd65d8a3de6cd47151d71151d64fab3d951ef365b3c379fd5e759a8db1b27c3018a3ecacc55b3eb7a05e20cf1810678c5569eeee8dfb649ff7e4f6c6819c56b5d69fc6f3e78eabfee6cf8ef2308b68608d8aa9b385f85c45510b078fd27fec1ddb01e1b78d21c776c357e27fe6afa678ee6aff466aff71abe8dfaf4e891a5dfed7c096e7068c848ee3738b73848128a88e8c481973498783c68c56955783ce0999e452e28a4e4779a2674d1e0238514828f8513e6c173eb854715f4fd3ccf8488aa8900eda3b4e0a3f4d8b87d45588a3a2b6a23aa8d1dd47e9954a3a8feaab15f4e53f76edd54f679cd70b269b75b2d181da1,
0xef717812710cf995f3f157e85f0d00ff268cff14cf97ef9f890a685fc9be7f42fe2867ef9fd0bf886783e50d199bce3c78707d2378f94433f14e337a60ce47c8f091ca2d15026ed13c68d7bee0a3c8f6889bc53945a226f14e7d14ed13c81ffc5389bef0309bf8d48c7bfb88ffefef4acfa29e7d68cfbbce3e8f225fc6f1f52b3e9f449c637ea533ef8eae478a791ef9d738d629df390f9fd03480e78ae90a7f5f4a594d532f7d98d47aa6369bbd6dd6cb53b1da1,
0x1b240f0340ec2e1cb6dee476170f7b6cded85bd00dc2ec81a33890fd0bfc8df42ffb68d7ea0c3848df029f646f7bec8df1d19446da31ba81a36a38dc0f03387f265170aeea7a9a903469455d70c9b4703e4f5dc6b2726d2346a47220ce91037e37c14722919368d1b781e45db1a81e350348b1b9cb82132d4833e0681b85ce463a84cbaa86610a34851b02034339a15cb7a42c6fbd637e3231d9148f093b288939292365bd85949c91908d5ce4522c6e737494e173e239c4e53a7343195ce55b145c2bbd4e0f88572d543d5e23bc2710a870d2fef10e363ad94652e72a4def31673b50d7e2dfdb1f7a7fb4bfbc03bc55c07e46c9c0dfb3951919d3e46c581bf78beec5dbbbc3349ca674f207ec435f62b2720fa736c199ca83e00d9370a89c833b871e24dae7a98da06ded94c0676ac0d03067c0f6ae140da9438ca818ca06c54af1bd81946fdca3e7103bce322c6f52918148d53a9637fd6d48a75b55314dc1f5fb6c64b9d8dfb2128f940663b29736574e6564299d3dd3be3f227295f8fe6735865ce3dae64ce3d8f9a3f7b73b1da1,
0x6b2b1f96e63e4f8a98dac7d4e8b8465131d0ed71268f9379a3c8df84fc9bc4df91bf6b0c8d58f90e2c8a225d479358fa89900f1703bef6b0274e3f6cb6b03be81380813c0ad7c17bc09dc6d6cb8b7d027a0f6539e4d73b55aed673d54edc49b897501d7846fe212317c5df2762fb49133d5fca246f90bcf2f7237926515c97b926515170f68b512cfbab936c897e62d5abab7d51d0649be2c5274f497c19daa4ddd2463d12e3d12ec6ee9a5071e8978f6838f44b8a79331fde7fc6bcfed3924ec15b4a762905683c47b1ec4b896a9056b2fa6a47a4df75e49be90cdafee9ce9e586efa53eb1b5fdd39d3f29ee53af58dafee9ce9e8d6d96e74f76b6768978f66391bc53937dbacefc9bd13e2f58ebbfe3ff26f76d4c320716dd3c5f6d0d791c6ae83c78bee9fd3fc9bfc5f78e05398647db51e7cc5ff4ff26f14cd5dd91a6384103dc8c0225f2453bef27d32246f26a3e4f2bf93becebf26f253f1bd2128538d9d7bc908946e26a39d7ba1489794a2a3617bd3c79378294a91beb8e4bd78f0f2b926443ef2218c9322e179264429ba3f585ea2187944812fe3748c954eee85295c9ba788c1f793b9833e39523e903d0e31281b43a57b2509681a061c8dc58f5261c31d87adad893ca4afa18ec329346eea4d1a1be25cff64a21d290ae6d8390b48e4ee85c775268043f9f594a63d78e18dce443fbb173e44a774f8584bef18d8a6c6ef32dce563d9387ac7ab7d1c8a779dada35d7f652350c9d91f6f1f254a6b514f7b6b7929e52014d28fa53bc4a3f453387cfd917f7995f4b5f2e4ec98dc8bfbcca32ca72f254d7394b9c66697679f67d994f6a298f20bde6351ebefe981da1,
0xad76ab5f087be1daef596a4a5090ed486879336f8f277931ffc1fee3fe2df097caaf1e0ff71ff16f84be55e67de087fb8ff8b7c25f64f6b795cffd3b6476d96edad9e0ced91db3fe945b20187cedb5ded4ad406d5536cf187d5cfea662a77b527d6de1f899766a7c7c6cbea420f8b50c6cbce930ca38f9a0c3e69f1b240bee9c7df5d54cb1ba6a6626227cda89516f896e12fe1395e535e333fe391f8ecb67db787a999ed4e3e3f178f248af393ea760f7ab92cd79d5e1b6f0ea5f85d8dbce1fd0e2efc242650d6d96dd919410a8b6c6717fe2a09ada08e1f66790c364732d9e32d9f918bb981ed0e33644bed4fbebc24dbcb5de3e86f4d6bf14aff790cb55ad67f21c10be8179ee3b5e3454d5fc38f4feb9b154abce2de032377bb0fb9be9b8de40a16379220bb3d3828ab67628507a88a873946ec8c1ceecd0fbd7a6557af4c39ed8a237e9d8a328fed83455bdb341bcd8156cb53b1da1,
0x271362a28fd8fb693299389d27b3cf680663d49b0d0156cb73b1da1,
0x13a81a2fd838e91b4d22d7a055b2d981da1,
0x1b629776925a7ce6d992b94052e74d11a36688d4e76875ceb9d6c93a5ce88176d57e80a3e9ae673319d7b531f22aceb18b96d4c5c8d8759d15462119b157abe50379e3c9aa99ed0f1d3e79ef736cc6a3d8dfe181da1,
0xef0c7d35c9d3b00dc5a7f9bf3615b6a8803edaf2728075b474ec02a339400172515cc90eb01e4ed6c519cb978a8ae67261ea768cdf23c0a6bbb1d6a4eaf273b475b5394052fe71efea67d3bcbcdb1520636c97f62ab93a54a0c8c6e4bd364c57d36d7feb94e573beea4c33f7431d63ce44f3f4bd8d4ab6bbbb31add4a637f93b1da1,
0x13e0cddad9dbc8ea48a3b551f248d45c993919248b91d326a2748570f6ee3e4f6f43b67281c8af067e0f1ec4c9598791f2a8986ede4f6fe3f8e8bb6d034cd26916eddec055b2d981da1,
0x94a129513a1da156cb4055b2d981da1,
0x1ecd05ecc73676d1b931f627c86d72638c7ecc6bb1f41b1adaf4d1ab886d70e36c8378d1a3a0ada60c1734542a9d5b2342b70e91a34b9b1ec3a46850d2e6c71ba173626d06e4dd63db10da35d869805456fd618dd1a19a4d6cc1a501afd303a5d21,
0xae586f055b6f1f41b44a1bda1a83674745886ce8b5f6b4565a6738378227c5939de9cb6a084119cf07964e5b444b272db7b6adb55f843cc3b6deac3a0ada1cd0c70c35a7cc7aaff78718330ce821fa1f83cfb68f5fdc7e2da0d9ebfb8fc15421eb4f2cb0f8342a15810f7d659c1a11b5c6555a7ce377f9f2e5c7b48d7660344006351b80840405c8086f1b036b041b01e2e42db6b7bbb0de8ddeeec37a1b98c01d3b05609ca343380f6c6380030007b789da60893a0aa2fa3000516c08bf8e0516147431ec76da06a000a2ee36c00aaec3506f6b71fbcac7a1b3ad08d8ae35fa1afd318b21,
0x768e9c2e1da8006ff56fe1cf5c080b681e47df1b97a7f1b84ea72b9a2deded3b224e9c27170e122e8bb0e2602e7998d4398370d1689b6c4b86f1f8779ef0bdcf75c0bab65ae1a2c7344bb3db1e0cfe37b76c8980df33406f89a037cec356f6037cbd318b21,
0xbb3fdddde8fffc2e0619a37ff0b81866c0cdf3188bf31bb66bd5be383af6aadf877b647776def4eda2b0ef3ad69e3ad11f08ff08543029bf08f3eb49a6d288f44d11e0ed72899f4e511e29d2ddbb8f86b6361b47435b4c343b15469c237c067241475b4c163ee3ca2fe3a2f6a7345db6d6c63cedb445bbb61f1f705067f18f3dbf8d0b44fb89b45c0df2b65a303a5d21,
0x27dbd7eed3b6d1f027781275b11c9c04c24736a81d0e1ebf0adb73814c070abb5691c2a85561034826d26d6c66f836843509769cae631f45c243b6da1d86a81464a648b837ac14741d8368455763a60eefe31cfe30ce7384f73f8e73dcd3db6635c2e0ba6d16037c318b21,
0xde24d1906b464d158f797c353eed1903fbd63df563864da38d833591e7e36d090439495745c7591a36d1783519956522190869b7fa53a1eae38ccaa9d746d82d795bfd83318b21,
0x4b34df23f8763275c3b199e8d4564b7c8ee2b904b154832a68a19899d14315417c9275a41d75521aaccc9789086851daa6f98b15287c67159ec8806a7b415274a39ea74a8db78923a5221ca6386b0745e4b39af7437a6763a5d21,
0x110e62459923554ec8a452336466394764489c21d874cf9194d3790d087a23b40d370863c6c254e66a65e668c26c355a325a318b21,
0xb44f0a6f6ebc9456cc9b6deae256903292327ad8b5a19dd744d1369b108fa5d3666eb4da1bd260759bad3686f4981d086d4166ab733dcd055a551f41b199b55b0d56ff2366b8d26c355bfc83318b21,
0xbf7a460f3ff4bf5f59b617e45336b95eb3547e2966ef9f970bda852a1480e31c35f2f570cd94660fa33bd28b7bdecc184acc503ec6d41b1859437315dd07ecde6be75e1ef08459940f4ed74c503e8b60e8b5e38b5c8a5ae6198e938c1736bc3df9af5f75d786bf06cc67549945243eb1512fb985923095cc193372487db05173729b72991350c14b151e49830a248325619a8f247d28e24621bef5eb0ae862d4dd9830ddccf7b4198574c3b6fccdb7e988b7eb64b5e41cfbfe106614df86dea97f9f36bcc555b5ed99f780fd8d874c43ea1b0ca9b4378d06d0db7b01fb34db65b14d807ecd37deb7bd9c1aba7af75d03f4dd03f75f1778f98a4af6b7b8bc5de5776b4dfbbf68e93a03b15383df01d4da44494dfe494764523eefa078bbd03c7d3d7bae81e4ae931f4f5fa3eebd07d93637281e7af839341f923d72c9eba47ac8b80affc67af40ff57ee7abc8b40f5c48f56db2bbba4dcbb87ae450cdcab9a0fc64c6086775e40ce431b89172cab941de3fb861cab83441ee163f5883d16231f8d8cd03e31e631b41fc6d36a6f19ddb94333cdb31ae360b26834f9a6763a5d21,
0x7e5e42ff72f7f93d63d7815f3576944aadf28ba3513e8cfe3b4bc4ad2f3576635772a89eb72dedd6e4e7c19e2d8aaaff1e337cf277273579add67dc58660775d57f1c09dd5ebb75bb6ebfcdd71cfb24084bf2d5719e8e4489155f438d9bc89355b9792abdeb8a1b5a449f4d41b12ec6d10bfb8e250deb3f8bde3e668112cc6271b1289c4c72276af5f129d1afc4a7544ed67b4bd6a95c5f466333d7453b59f66f8bb36f866df0db8b19b50c8d4c1ad0b5b366c71dab8e5310cba1a7a7a2ce8a2d13271cb9cb9c38ee5db765d56c54c32e338ff9d30cdacc72ccfcf6a75877df450cdafe7750efdafe6cc3461cad4b5d566d3d7bf1ebf6bd1d1f9f0228ab6bf04740e3e1b42339a2674664e447b9cb651c7cb28e60c214e67c9f659c19c91afcd07e7e462980466a20720d6cce50cd96333109c8335235c422c2ba4a7a8672bd6518a96d8ab14ed7dbd184acab11584f444f5755cfaaed4eefd4671e28c2fb62ed78e3a9bdf9fc289883d1cc0b8a6f1cc0b888f93be39384efd4702e58c1b8d0a166fbca33999290ccc97a3f065c9a147e684d019a8630069256601d0db184b611f72d7c376bf0dd79f4c85612d7babbabedbf608588b5f928248adb7ef9f8b5e2569191a0cc07e2d7c56dd21f4edda14377d910df9004915977fdd736f4efc1b24e4e77f8b25d1bcf93155d3be49c9ceff17c592f464bc5947c628958a7d9155be14f4f499d17c12d0f1779a1d349831a71466d54da28e992d40d609bea4fecafdebc6b84e9651d225a8324a2592debe6bf250ce047137ae61ff83e73917392f5d13e9dade74fa6f5ceb121ac3b69234f6e9acf8e7da07643a21a04068324c5c1d8efe4497af25fe9d7afed9c4c5d7cd679d06768e9a74759fb503a3a239fd1acf1a8e7f59fa043f8662dffe7e44eb8f386805ffcf017e8017eabc371e1a00f81920f98200d467459b44bdb00f8f6f4770f2e107cee81dcd91a661ea64496513dc1966eed0251ad0cc6d590acf10bcf09473c171cf330acf2341aadfe7a8355bfc318b21,
0x1f0cc0d7aafca2d3d1db874ddc31ae60d4c1932330d7a5a3bf0ccaac6baaf876b7d2f19c233c3e36335bc56b2f2c9a874b99baeba874b99bae1dc5ba47c4b122712aaecda26791dcc5e993daadedbf7c6aad7ab3fcb3ffe3d5766ccdeeb556f6e1dc97bdecdc94bde192f7f7bc95a407557bafbdeb2aaf75b64b3fda59b44ded98cea28042f64ffa24aaada59b44cc7480f72f99bb3642fd560ed9913f0f9980ebef66d7df01d7decde8d57a5f4a668bee0eca6371a8dd57eb7f6dfc77fadfdb7ca34767d87eb2f61feabd2d55f4d2f7596bc9df03786b037d86ece7b7447af0635e8ae6ec141417c6eda68504b3035b4f2e98998c4cd9cf46086f2f8aa3284653743618cc1ac86e865140dee5a17aa103790dd537874497603137004480a24678ad6204b6b4306ce5e860da03751787b0dd62a697c3e67a582ced665a16738bb233bcc8374182afc7992cd8a2cc98f8c1a63e32afc719d145a1ed957e3a67b7456ef47c76ef9dce679cd6791a4d869b75bfc318b21,
0x683dabea13aa102a1da5aa550976c51b86bfbafdb44d7d85f9300aa72ba109f6ec2948563edfbb7d4df6d27bbf6efb09fbf3eded587ec2b0fe087f6f6b1a388a83f587f043fb7b58d1c4ca1efac3b52970f7bfa64cfc55fd1ddfa35efdb4856110f6301d8443d88069ae85b54d7a132fdc2949e24770ad6d935ed1b09e2d5a2e13cb0c73f22fed5f7e61115b455f6b59e456510ee201d940366d67886cd29c97d1cfffa9338f9ffeeb3df8436694f49b71b718caf25fc77efb3843ce0eb44f2fa83949b6ddde922081395b8c270d086796ef419b6eaca83a13ae868db831d623ada63f1268a0c0bf2c683d7022272907f862da9239edbd72bb2b953833b141b63bb3041e4c1a0d250716ce3b063210741b718fcc97f18fd8f8c6b2155ddb9685ebdb3685ebd8671ed85e6b8d7ab349a0dde696df6a763a5d21,
0x25922f41a4a890b069fa6917e9dd22f7c51a52bfc96295fa4a8906aa9f72d275f2910d75f19494d6340d527d1a7e69d92f86b23f18b0932186eb2df472ebc69f4222d8a75b5b5f3eef5b1d052fd8e6e1a7df8a9c247370d3efc54e9554f4afea9f40d3fc238a9d29fb8573f6525455d3d250d370127b9565cf539b2b2cb1d654f73d2c1c3b704f50ddfb6d3d8afc3a66d06232454ee7af4273d7ed6111775fbddd3bb628445636a9a81d33216d183a0c8d34dace8ce76894b4b8c1a88ea4cc6a61a7c46e99851a4a76243d2304312c9479fca707158bc53e7d0f7de5241ca76341aab5cb0bfaac94858b318a409b68fb8a3ae1d8561dc963a86abbd290adfbb13e3a02a1b8c2a7d7eed1d7e5c69c69c0045ce5b8d381ad3b832cce5b49146a9a4b4566ee86cb61b8d728f116f522dfa5a318b21,
0x27ad71fc1f48c02864c0a984af1ba899a971c95cc6060a971c658304cb8e995c7b0b8f31b5e15eb8edae60a583152c1eb857986d75c730950fbb51d38f61b5d22e38fa5499048fa09c9e0f980adac1da36f07d80cbb2ae3ae3ae38fa55c8c2c34a660d298e971c95b0e94cd19b69a0cba69c7365c7aece683ee3571d981390732aa653ac2dbc87e7b467886536a6641b5b256b8f39a64aa66d3266e79aa55e0fc4699cf0f2f666ad86b57336cc6abc8d268355bfc318b21,
0x4a13454862ad0ff8be849a864a1bdc5507f148217a7e98379090a060ebab06d24204d8de9c56a00804d06fa16072f91263184851b0613631cbd09d1f2c6127d43b47506f48fe0f21ac087a87a150f42590565bc09acc54cb78b235fa79d7d1ac4a50b1a8a56351492e867c52b1a8f921554695099a24129f6712bc66859381adb31acc015631b0d6c6cb235ecbac261c4891fe714709ab0291de5811c6b0a9cb97d677b79b27c46db346eb211c461ce81d709bbeac5aef51b7e02236d90a1cc649626427d5bab2a2ac8992afb7ca7f39edde9f23feecfed7cfb882ac9bbd3e47fdd9e9329fce6e4e7e7e88fd966160268596616026c044e3165ac885888ffab5f7085809189d1260488a6f3d7c3de3aa1e88fa7267f2b213596163ad70a7c2bc29e04eac13eaca9ffc84966c69df968ffe2402397c47c7623cb111f64d6275a3ec949f85968fb2522c65988fc909985988fc47c7623e6a4813bc61c2bcf9929cc904fe3abc93012fd9122c731d585533058d224755722b040c731e499b18c722e7d90b16329628532c4d3f98a0cd50c5066294ccc8540d3f94a66608cc1299990a25008caf18b150d9150465c0a4ca9522bb073b380e762c72186654d316366994ccaf82826cec30f82c6d8d9b1b60cec80b1d8bf137f58b658bf291002c76398326562c563137fa162fe4041962fc00458cc08a1ea1e9c3262871888ff47a5f78ca9750f19d1b4eaa9cbc7053d762d186ecf6270c8ba92da31957abfc048b647674c8c739eaff0bb6d04954e1b67132ecf6d84824da38047aec10a381365396d7676ab6d96db43d9d63054ce59c6ceab165f57a11eba135011004cfba6fc4e1f621a9980ac0100a684b16919a125d04d3644c90008afce5e8d837b9bc280477abfe3747b452ff0cfe2bf8c71d4573797671ff57b73a3cf5dedfc791a9eda4eaf8e634ef8e6318db9a9d1f26e63b1d5e0f53a3cc57586c31ecf43f0c9b1d9dd9c93ff60422c307b738f957c7f1a6612097b614e8f6a747e4f560998dd58c7eae830f67767f561538f8508f8dd1f8dea6aea72b575596cbf8f6fabe37aea6634c3dc7b8e5ad67d98d5bdd4fac34f9a6763a5d21,
0x66586618cda1f87a682f0e09a69805d4636ac1d3602613b4d999f874d5d84d55026ced636f1d37565836408999b69f9b35c1591b10812dc620b18c425bbedbf7db0ab0555ee54a125f2d5b998c50e1d9d45266a7fc8fdde1a9c2990b814be26326ac8fcc299b3b28455086294d7c7451f926c7d97c55d8db1634ca12fb986543163a8848d62c34285038cda5f72a46be40fb4bee548c8c30c3f0f713adad0e2dce3b44254fce1d8d9a33c89970df3f3f5f14b0a42a8881f03953f644881df8a8a38563a68ad0be1518fd1303d4d8ea207d8d63c90948990881c9df3d65561dac0e745492a5dbeebae6eaeb2ec6554cec6558495376b15770f054d8aae504ed5338485ebb2c597433d7e87ad26d08a6049d740aed17675a3f25eb347569dbaf23339525f6b28ee49eaecae58eb2eb245970ad32cb855cdf637569d55d463b2cdd63737b0ec760c762c623b2c240af524fee823636cdeb6b2edeaeb63ecf6386b66b56cefa5a83318b21,
0x1b0021decacac043b981e3cee4772af2bb02d99526575d83958f0421518de3cd510d8f11dfa66bf8e30f5cdc6dd452cb95f140d0dcacac0312e4772318729dc8c649cf43d0d648c6561b291dc613aab838e328e1e8e4ee0c7af170cbbac4f32b70803c5cb2aa11dd60c0f32b016000f552f43bf2b1110c9cb835c4032ca20c40baf86bc090ef3af469151b2b50cae218613959861195f2b280343892104360937d0f95c323116065661897a1f16e6f3296c2937e5765786526f824deca4dd0403256bcd8ffb4e09378812c8a3fe014c0004975f421d72ae410a55ea724d32afc92a0aa4777f6a629bdddf1a7d5406b3e6087293a60e897ac1d4d3e533368ea61310ea94a0bf6b2350030cdd47d24d52926257ff709e57f1800c2099018b5b59f91db26b64b6cd7ca6758010e537ae3ada3acf48507580c8159d79af10da8f880eb9485604eb01ac00282a21ec6cac6202800800da2089d1b949b701b5bc0326b057582b006de058807d7af328b830136e36e3075cc3e193aeb2d91d73af1a6364f5fd271378dba64fa630c0c0e848c6d6e716f1d4094ed091f2e4ca57eb5d7349e43ff630036f55b18db88736f54a4e9321d180a60e799ac18e0e43ff4adda1b06c178a054f2031a5406180beb1a55f7a18c614517b8349a1af6449b1942a7aa7e56a1fe54ebc54ecace254e90a2c654f54e82e5e8772f63be406cf2ce290a70793824537a0b97c0db6358f63777ca2436e56e4f80c4b8b7359ea4fc5b5a2a600f7203b0807a4e838a88c180a2ad1398c17f38c7120a25e66288c10cea79fc481786086a4f0173d3e2404c9289e6513ca76a89e79ec421d13ca68a52757d12f3c48eaf887b4755335e917db5725ca536a89dfef7aeeafe43e52b8dc20abac621a1bb90daa3cc879e58a6d63cb14d44f44fb82252158683598ab54e55662ad3637bb1b0da2dfa5a318b21,
0x6bdea0c4c806049535ef906066020a15380cabde424109864a24603055329933c1b33515530c2055c4cdd432c8c932611280504ba1915711018d358b3792467c04c4c606a9864326331b060010ea6660e982a9abde6180c6bdfa67ecd03040983202318b967fbf7ed71635ad32a70706a223a954ac7b8a9daae0c5cdac52074d766f3afdce9c25daa6986267f5ef2099fad501fb95ef014c429aaa06e33552e5600e9c0fed6a9e62a04b81f1e4cc82a917ecaac8a9d01f258818e87c0faa4c3af7a8af7f16a62b8a88cb05f334032bee2be01328a071450c5525081498b114bea2f59d94550ca0195458ca19210c68b0093f494ca608d8a8b1a10c44a89f823c484251130c4257c51bf045fbfdfe2d8ffdf88847a90a22a4e4d81c23c4741149e9a113bfc190bf14305552f8c54a13150a70760aa878db659b49dba844de93c57fa4527f07d65fc1f9a8e89b64b750945039090a0721a8f1b7e2889b66e0ea2ccc1a64fd5a6ea15ae3626ca3c194400bbb0d2e0f97639a802c032321f2ee147ca51168003a49052892c77dfb63e0f8a8a984a8998aa62dd20015515351490890ccc5206261aa623dd431649abaa98bd7733586aea12303d60c0f707ddc4f43ddc3af65e2728444aeac2bbd1535fba843024aadf4bbbf47572bbd96cac4d56d964ebedcfe9cdc9d63a88477747186a8181ab0547ab254cceaee2965eed4dd28a8f57546f39e46f69fb97ab12be73eb222e188d950a4be23212b2122080f31c19960e07f0203dd9d5dcc36080f61a1cbbf03e9af618901e61cd0b2bb95703e9aeb2f45c1c97e56295703eb53499b97b12cbbb3d5dd65cc9dd9eaeeaeeaef59a2eb2f24becb19358aef72f92acc0f55b899e944b899e951a03d3dac5d7abb884d762da8a90aeb0dc52a18e98203e4bb508da2a4d73e8ad3364633135e2b4cd99972fde0103d348f7a2a92fe9a4bc95b3153e1280218cf7bfed253257ea1007dffbe48fd3aaca533d200eb0155019eb494e6bdfddf5094611f4c23b454c59cd9664858d3245422d285337cd023593a2eda6ce71524a2277e03b448cc55443110ca823294cc4464c7a0c98d63db76ff30fc7d8edfecd31188c6cc46b2d9180204c128c59a8a4a2592966c70262c439fe29f7ca2f0363be5f7e9395693846625544c462f5180ecfaab0a2d17aab0be4cc4749da147508353f302ad2728ea242a4ca93e4298349d2293d4d27424811da0484623b409c8857d55dc8adc4db722b7148fca4e526550e3950c444c115582504293cc18d44b2862ddabff21ff7d557c62f7c3128e93946fbb5bf144614663d1444a31d325be98dab9aff85638e91a648751881c68b75b7fa71a2dd6de3aeb6f1935fe38e91f542b157190ac4a15956d76a23e9d07baa0e8ae83c46ea83a6453fc0856f5e9f27fb57a92b33e07016df5531317cecfa27eaab37e000b37da39bec0008b6f27ef51559731dc99a25b7d898d1150c4823b807e1e635460780398d57b3e96b183b109930618a8840062b0618062b1e9c568a2aecf628a2a3edd4547d2aa0546289e93346c8d96688aa8de658884030f03b3f0f67ba52a0bde69ef3dee7d98d71b059361bd2dbfc303a5d21,
0x192ec98fd03f77f83bfd17628794ffe3752f3fa96305d499f4d795db97c555db97c134499b189b1b2632291eb2b891ec097a8c1e15364f04ad1314efed12a7c94fb7933594d768a476cef26535db2b319b07eada1f60d9aaf06d0fb036f5bec6d87cdc550499ecaeb6de6753efb5e753edb2bada3ef5d6d1f7aeb6d96da51ca6d486163d5b932a1b52345ca6162900a4de4de5246edafb6d7a53f3d57937b2eabc1353771be66e0f41353771be66e2311ba32e5d0c983c4260bd46b68f4310c9ba8219378291b941ff0c50cc5105b9228ddebfd40f747f1943753ee9ba9e885d5dd3d7ab69423eebb19b9a88505a983ae12b71310e0b71374ac8c68dd1ae66e2fbe610f07b983b84c824321d736360f8390fc1ee4f27646ca4ea6ccfb30d43efa9b2eaec2f757ab7566363ec10b1c66c9507f650cf574c1f74da54cbf283e84868729f6f75f7577b061cf2315f5564a83c42f3474a99c931a1f507dfbeab94fe2bd784489d7e2bd7844818a1233485e509323dbfcc109175e52a84b29f8aff08f6ff94ff144447ea1f5ef1503e2185508aaa07e2093f3f447f8a097b89edfc480a81ffb750fe56143023098b8d16d7c86d7d03f22a1f95dafa1b0e02f8d7895d11bab829ba2694844a854a02f6155b91d4cd9634a218b88eaab63397a2fe7b35569805f4dc475fcf157017ae08ae8e6c4950fa8d2be4988c9b9d8d891382a0db0cdacd9b955b9adb8b1ecec677650add53435a9981b9289b35ea2eed6c460b9b66921ad4e57a3165bab1d9c3698c39598789ad98355bfd83318b21,
0x11ce45648b8ac39e0d8356e0f43debe7eb6ab6460fd9ca3b3e1629a0bde785c164da81da1181da1,
0x99b7ebe89951ce5fe39b884838e218eb364199ba0d43f50d53f16f20533392332311fbf45b99bb3716f55b2ff7d66d5d99418a4cd94466ba6199b7ed0d2247d3755be8b73f7fb3661cc4899467939a7effbaef8c87de6abb7c51b232a898791b36fdaee866199bb37208330d419b936115d28d8422832b2c682bc8347d910612cd9a3f92a6dc262f86330d221ce634d936498f4398c6398ca35162af6f644a28ce68f66917ec51c8ef76b629a3e89e85eb1f5999387666bcf556cb53b1da1,
0xb2538876a42308533f2164d7bca49344eb2fec9e2ca50e4b2fe552130f43ba197996e6646f57550c37abac8e6207a2114dd746dd32b2186504436532f30906c72452a4c0c8cb76dd991964e8691f5586648a6abb757dd7532fb16ae55666d55fcb14acbd5610c3556ac88fb62c666f55a537543e83f25a507336d283a088b5daf409797565aaf9311a3d04ba3214d8096464d107ab64db65acd42e8b38fb350ba2ce3ecd42e8aaaf199a85ff3350b5574589d28b1343b28646d8ae7b0109a8d5ac16cd697d2d981da1,
0x98662cb8dff30b1d918665a18c8890c372c449650910a4c0e9488012589922240be924900a28a851040c900ca33aad9288050f5c800647ac0554ca33aaeebaac0b2aac0915580cc62c193f1ebae7dd662989a2335f588cdd5de7234a859373dd959af506f47efe981da1,
0xb474ce5e50930093046ec1c719251baec14882ecfe0fb3f7172a6f67dc86a237ac1a37094123771049884d0d0ef10b46820941236714158c85a37204e0825068dac64382713890e404ec7e8309214123643824346e84848dd090d1bd0f20fde98f8fa7efbd46f78f9268628b68dee46a12e0f66d8ec247994cb1c26e23f7048fdcf81309669fb8d02763a37a1e8d8f43d0c5c834cd1c7c2d388271ac1f6848ecf9f68c68eb8a74277871ca38e29c09310984826393ac391892ae728e58cc383ec75471c6cb715ad7bdcfb31ac1661cb251ab07b75492b663528859361ad1fbf93b1da1,
0x309b0b84e395fc12aafc648e12961c6c66e388d38724cb171aec61ac9e5710ec24637248626424f9fefc6f2b031b90c6626331d831b7dfb3433e927b7dfb0cac634737dc49f1cdf798c63d0c6398cc584e2369c357c0970e430d8a09a36fce118d2647091b9cdf5f51b70fb6c3f59cf493c3b3356cb6ba8b6ae66d98d679ba79ea0d22d5b2d981da1,
0x3e579f9f216aa7f28b274c404d052d4c6f2a9f72426d6575972d66a9ecbcadb2e5a298eaa9eca58f8c6f06793972b21acb2b72ac90d0d0b3246a6eea216ec8ccd4e5b2abbd0a481590159957b64e929fb5fd2394ea41ea57748f6af0261bb90dbb80ed7fb57549550e4a618b9532466c9294ce88e2666c929c6c89c21a74a69a6221e89a7d7086313d7c69edc0204a4636c21e494b75476c92998b310b266490dbed4a4864924db9bb80b773ac9b5daa13a37721da68e856a21f918da886b5da9264ed652e461a366a68021d80131009998806620318110c05e4001313a407578cd63cb258f29231b9d161ca6467d34391d0d7a674d0e9937de99d3259ac4933794939324ea2ac9f60eda8a9d13557d38acd5b979ea0da2d5b2d981da1,
0x309e37b86ef53e6eee09bc6c8b826d73738dcc4dd84b53f3063d1d0318993e2b10f684330f6b327c0fa9f377a9f9898771ce971f9cb71f158c6a7ef9704da47c6ec89a662bc4e35922663f184dd51768ff02f2dff7e9ebe43adb8f00c2b94cc93090ee32523da3091984cb7284c8e9c99256fd5be429190a46c6e84adf7248f250d95f183232ce277d5dd836ea578910e8bcb0ccc1b3090d20bc30fc38fe0c71fc1a0e0e85734582a18b54c5737183a14cf06aefc1a665de4b1895205c6e21c8d4a6f8c41d37d32ddc5d4fc2592908016dc00b900aaf0a9040f2de0979659f92cb7fc041b88133d003472ae6e09532024b00a80562eb87486b204c72d6594a4cccfd92d9e8d9ccfc6495e24a6d0e59264979057fae12b25ca9a61938867ee4487ecc6fdd0514081eb27ea65b20acfdc0e3593447b906a3d8075bea079880fdc0e64fbd51289f0040fb550e885e3fcbac149953408650c4a7caa252f198a533353bd557355a6182ae511af272f2a832a264f30f9c81594443c80255d9900abcab8ab94a618cd2aecd0303e07a6165f7ac3e2981c15873ebef587c530382b661779facd81c60abd30d391f534ab82b72991ef25c913f01bc81d00e7f3e14ef60794a07b7653294ce075967d00c1d6c648a84340e219d5fb6c21e07de2ae49d265531fffe4d72679281d53d3f299dad8895a9f92b53fd9c0ff609429f2beca9e61892da5f6f9749d4c5f754fd8beec5bba0a9db2a9ca9f6b63b12a7aa73a74c9565e874acb7489469d37ef74e8bf7e07848abfa503cc748d153ed1d5ba54f54ee9596d9ea3ef4fe7d34225d1e9a4be928977887f3a38a93d39843154916e64e751516c5bb14f9934c91ef0ea2ac53e64c47c5de9266bc3e697c49e5499de64d8018d246249c849eb9c5624f5cf52e58a9988c07a67c838ac54cc0663e0011b26c75716c40e280de31bd0379ca4a238aae500081a2c3264af2c163e6105e20f69c7997b7c3c49fe9bc3d4dc93fd83b338ad72f3d66b5cbcf556cb53b1da1,
0x3d1a244a2b99ccc28913aa8ce666f586857312dc890e6e3a64b45c8c9cae5ba84843a876343b10e236b4f217db172716edc2eccb0e5a06aa3e46035ee36767f51f230323bc9a3728edc707b65c66742eb9571b3a939b3ab7139b3a8e2d85daca47729c5b0bba299a8bac59c4e9625d48fd531a8ea8485e3fe2e9bc67c5d37ece2e9bd0b978a91c6634e3f199871e91dca4da3ff916eea707e36337507fb078e6bbede33aaffcae83fd968683ff97fd83dc2f1ff53ee0fb2d848543e469b2688f75da157655d5d211893247aae95bf576846855d214595b372b28ddbf95a448caf224a8947e434daeddbca3434d424391264a13c5ae848c958da92c88d2d64b23b53074ae9d1e58522d1b034d4aeb8652e110ec2e194db795afbf2749fcfb19164e4fe7a47f9f91017b900bcc58b191f23055612325e4514cb264b2320f9d1572251489d7968f8ce84ac9f8c735ce6acce5cce6b85c164d86f47efe181da1,
0xd83125aee82568ec642a712e42a749d23b24ce889c819bb3f89e9f18d3463eb41f7e31a3e7866dad125b5ed980c894abb56193455ebcbd1c3c6a6af86a6be3265e7a0cde8337a68ce1f346dc86d49927ba5b666bb0cd982b3cdd3cf506f47efe981da1,
0x381c68cdd9bb9bffbfe07337b8edaff71e60d641a375a6f17ae6e923dee6e317095c7bfcdf11ffabfd778f7f9beb311fee38fb90fa6334ca63e487d329a123ee2bdc766a62578ac7d25652a0fa507d66987c095c0a1985b8f3998c37982e4f861f4cde0ade99d061f305c6874320dcc0a5c3ea08509dede04d004ee3a5a027a367a572a1112b313089a3fde81fe8663f6361a7ea5fcd3f6fb93ffef3fd4bf9a7f8433158c1f7254305032358adb92647fa3224dc7a6198ad26e3b324bd4b14d312336428cdb8ed3158d496b8a3718a9307d49c5c8518b5d504b60877172c714bd5c3a0cfc4bfefcea2dd23dfbf897c94df0cfffdf9d1f57a7c53718bc5313063a47ddef4fa66314f860cb130c6e535075eee58a0dfd3a6620cbdf2e17c6be4bfd70a249990c3031af2f6c1ba33131944864c23045f8a3ea243261117e28faa6fd0b0bf713bda6fc648587abff4ba495f9877833eafcfb7dff7a32637dffb1fef477f3751dfcf598be8683a1dd6d962fde30193e2120c2b62d9d9424243d9e2f12a7bfa3b4642c1a3e8fb9a1bf42ba3b0d8ee586c59acbe2f68dca14b8c3478bd82e5fa41e9bf17ae1abb6376c6fd12ee050d30aae8a0f4dc8316ff8d17af920e5bfe91f7ac31660fb9113fee3fe4f9a362bb3c95d9b336ecf628fa14d192b33766da3dceeb2f573a173b8e3e9067cc37b159eb1a8e20d80fab912e4b1198cfe3c5759e87ac6a38831f573904ba24a41c72e7a37472e7a0fa4ac32143ebdb12d7ae4ec113e4fbcb93115b14278c4e57319c68c8671973198e5cb17b39a93570716699cd6ba799a0d3e16df7f3b73b1da1,
0x350a4c556dcccddaae9ab8b9e88fccb2b7046faca88fcc6e0894b2906e99b550f2cbc3e7ef10751d173cb2b255f351c80eba8b9f3579d45cf2128aaea14a1c1acfdd649a12193a9f84ba1e2c844b92b6716258ca890986247ec8dd0afd5525f14c8fc32a716cd4d59a62893f1db2e0f7e28e5c572dee288babc97ffdb943edef2669981c2428533360b08d22bafbf07575f78ad2eaaeaebef19aeb13860712370e246ed1a27068a3f9d7eabe1d83faa8257df40ca8fd3071ba98ebd27dd37a12e984e44990c33453d45dc1fa5b07e0984b33a41355fe83fb76960949d24a25f0ee9c94d32c4e7a5d2307260e04755d7741292670c287a4d8d0f6f337cb3a565724988fa6116c9246b7915f4b04ce06bd2c1211a4a11e687a509d3e9a489721f1898c08624938efaab69b6cab53918742a4900834dae909707eab0030f8c4c2a3e4991d230120032916b3555ecfcabfa649888988863a3fedd9004caafedc3233606a63e3a667a5d385719dbf4952419d2833e748d3e6106793e0c9f0974d799834f8c9d5e77a05c44b202590e2ec3e63744a4c7c983085c4c1c6dac003e665577964fc4db1d3f398112d9a23038b0ab27981978aac4bb1aaefdeb912d6a25ed4f9c9e636262e02f2c5f7d13eb05de2ce364f557aadd364fd57b54d30e975e39edfb6d593d7255fdd2e4f3e26de556c1127d1db4b93abf6c9f39d8ec4edf35fa6f9a5abf92dc730e37138ec596e3c77ee3277ee338dc6e3757557154dc228c336aba612ee2d2f48e66da5e91f871660e263869bd278b66b8d812f55f17aac9366ee225aaba6aab4bf871749e2e93aacfbf1d4ded2fe0aace31955714492498b115c5c65559c7f2cc91f26dbc4e01a6481397bdc6f9fcdc771bcc6423f066c981923490b5dc60708a019155c65240c27a7d6064a2beeb233aae4b4160d6ab1ae1a580f0e5971d56d2e3aac6ab2a1d40517290145d55dc6a6eba87f0d57aad43844b34be8c9a6f0fa5ed1d3a7f017957e5ad63fd2455e34fd2e4af2d1a7dbc39f58fee9fc05e55fcd3cb5d264b4bbcc9563fba7f01751774fe02f2afe69f25a5846f2cc40eda1215bb61a114fb086b04e9779a378a7a8b89bcf2e13cc24f266ff87bc8abe2350a54337cbdeb1e113c81397bb260485c4edf330c4a4788d87f1ec25efdc2f7c0c944dc4bdf952f7c67ae713515c1ac67ae71289c67ae4e265e6127dc4cbddffe8f5c38f35c4f292f6ade7bdfd8497d8497d8ea9c649f89ce468295b63aa71927e27391a0ac4c49ee424fd124f1a0a5ce8eace581c42849f4285c49f02fe987301a0aa17d0d6fe4d24f0cfd3b7669d0bb5733ceecc6b3d0da2e055b2d181da1,
0x4848207b3721a6c84381d03a4a61a44e466da494c9301d207d14d81d038d6246913b542e1c48d207daa170bfbc77da6d63bed2c2e16974fed34ba7fa1d3e92e2e1213132e9fb0d8b060e9a3449d3478db9b074fccc8dc302b23ff31268c892cddcdecdf424c972dcdecddcdd3df3d66f16f19bcb1a9891e99cdd989bd3c6f4eab3d7cfce6f15bf7d3243a40e75a3686ae3a3dd38dc4eae59f5c69bdddec49d5cbda81314215bc01e58518de2f79d3480c13833050d6312f78c4edc14358c76b050d615611234cd6235c65232bfa2998466336919af066aa14e1011960bcc34055969b75ad3943dbe8cc6ac363258b89849a2cb90e235610cfe3dd7715e38af545eb8cf13637a6bcddf5befe981da1,
0xb4e9b44584349084c50b3303161210d31d6449b4344324e51a79b3d6bc674def266fc96f22af64a43a157d0851d30311cfb26c670abcb8c19be902855e21a461b59359e759d1cfe431290a48e42cc78846252c08584a639fd67f4662169acf68a16b3cf285a6b3cf286d4a7a0c6043d1a3296929c87bf643fa1e6d309925421442c9c884dd2590869992192a9bbcddca9f6a98ea332419336c9c893dd68e4aa7492492329286ddea9ccdbba7831ba832a7a1b77a1b77f76cdd0dbbd020c84ddd0a83a854f410addea9e850d53fba52fe837c765741b286ddd24c61617923cab777f32ef3bffd082f537e2dfcdbb2b5aa15598d8bdbd32c306c8ced5ff2d142fcb618a134f9aacd631f7e5693b6bfed1d77e53b7b1b6a78ee9f32538c270c4e0a991d4286c4993a64713217ba84c1dd0cffb44fb7972eeec683ba7dc2393b99e72ff74ea069d864d8c692d4f3ad9b06cd6a3b3d918366b53469d371bb382e1b1dd1fbdb5d9d8ee0fb73b1da1,
0x3b530eab869a5da5ce9b9fded50d0d49cbd7f91fb07f3198e832427d53796a839943247d434d5d90e8877af9d5e824b379b7daa0329aa4db8db9d4c4850eb799a7186c76aa0530187c851ef15d31eb0187d33d3bd32fd3ed8ba48465ab957f9943c53abf4eb6b637e9f7177884a0c48a86a6c724c521f10b4b916d353f5863a9fb04efb3353e4253a9f216a7e872495a9fc140fe83fefe9a3340fe25b97f53e81fee5ec5489afc5c9c597721b0f9e2fe55ddf32eec53e4d7377aaef71633afffc669aebd24f3e64a473119dcbd7935e48584aff7d816929f497ca258b7f16de6fbb53f61a9f127893c4b24ff293b9f3e49e7cf163eae8cef157f2affd9fc66bb3a1379db689fef3b6ec2d59289fef3b6ec2d59342536274155925b6d6ac0a3242985e4edd4da42acd8e43c9d00a43cc096640164e481acb0fd93ff6242c0cb2720e58bcd077ee8a0efdd8d078462831ad8d0d8ca483308425056d8bcc068db450b17ea105583634c7b1b4d86f47efe181da1,
0x7a433e6017f9816310b85fcf0a9c89f9a7a3914b817f9a152a66e4db8566f2664aa668f728ee91fb5f3ef54e4275b46856642c33eb1e66e793fb360219e7f780219fdf33019a24a7a221d63e545b4b6594a867c5b4370cfc2f93479c52eceef306f0a3ad9dde60de15cb725ce506e75e159dee7c9a37268e11e05f3b8479d773cef9d87423f73c5e7799a93f18abeef33069b75b2d181da1,
0x2a2f2f7f66cf7f757c99a3314e8a2fec4a7b5bf8cd1d320a889fa8bfcdd83e75e086cdb9a602dca27f53cdff13d2edae734659d2cf54b3221ca7b3728149a3cca7b2952bc2e180529bc2e52984d5338b843a859ced22e68c996de5c53728043a8513da850436a997a98da4958502bcce68d0135e6e7c8a6301347788289f79866f10a25c6dcfe6e40b0b25bcbf5635e7268ec6d6e626d6e64ef67cd9a0d96bb73b1da1,
0x443ce10f4bc90a91ad6cc10dded6cc10ddce4e94d452cccc68964a1ba219bba4915fbe64b3e9f9473e234c3e9afdd1be9f046fa6791568fa746f5a1da45e8f138bb23756dd6af29536923776369b0dbefe181da1,
0x37520c4cbaea7c8bfbc8dc4aca7a78cbfbe72fb99d8e5c94c59550f3d8ecd1dd14a24c77452b3a41767176e6eaaa892b29a37a62a280da310d1dd556e5eaa9b374e57aacf72d1c7bbab2c7b14e3dcd7bda369b0dbefe181da1,
0xdd54da8cdc5c2ebad7513ceff74f59db99c95ae9717ba8bd617ba8bd6664b2faff1c898a7e718728a5437403987bda85c94aee577a618a7a8be4403a5676bbb56248c072200f8554e46fb08b95d836917ece222e5748a88a1a5f8d3aee111615a73bbee12e12e89a15748b08d29af2e63681d0a45a3a1be21797d0f7de63b6115a4d38469d77bd2e6298196f4d25cc4192298fdee65bdb4cc718f31cd25ef44c519a22f797bda598bdc32fd1c949d7d4d759db5985ef2f75a97bf9df991822e5efb54e2e8c97bf39b399657cce76101177e464bdc87d5cd3df7c288441008337c953afc2c548348e39f8893a25f44091c9d133bf10b1c05a7176537a95deb7b75b599d879fcf41f757cf2b559719304b0bff15d19b1f6c5cc61540fb62e630b7585fc65866147497cea8e45ff323e865c245fea3f7a51dbd2ee2597a8f3af967bdb1c5996f7339c33728aa6bb3332ae944b332654733aef7a533b8848a30afd4ccd478b5d3778aa25d193052a2766741f28987a185a74a89bbcafc93099b289bb1dde81544dd6f4a2617a4efca4f5d4b661ba24cc088c79ebd266e9ebc704c2974b36dcac2dc30a152888b3f85dc2368a3eb85d5878144587fe6e50b6d02020985fcc0b2ec7527d8d8b0ffcf0a59ca62c1cce1729288b0961fd91128934a6c58784a4c51fca2c9b561f44b982c549b16662526594adc2ce56e095265924d2851fa4c8338d61e85ca5ca26f446e25b62a4e31eb985cce170a31f11890a5902d0a594acacc964f28502fbdc4ee0cca6176d696df6a763a5d21,
0xb34c237300594b52767923722fed994b5bcafbfe7c45f7fcf19b54a2e6c5f7d8bef292805ecd4c31b23a66567715508ce62cafe7ad563fcd6b3049e9f66c52d8a45c24a38a42817766f8a4955e70c5f602fa2baa27a3c5ab46cdc8504ae311b6a797421196b216a21eb6b54d162ba9c7da885c2c31858a7c57b862e6e3d2d5addf2eaebc3d6e62a336bd1e8ad5f36be9917a7391519e9843f6b6dce4c788cc4fc5e23369e369c2f47c1ef1c2ed3e3d346c45c02e5fc2bc768b83df8c2b913c413fc89e32cf2179d616d242fcedce56e7c3e0fc2e4be1d212d7bb3e4d3af34e08e8ae14d3b45c9585be8afa6690c90bde3b49c5d15f8bc50a75b578ed17615e3fcf42ad7331005f8cf1bcda68b2e115f74568d2833192cfc4239495608b4d31e80655610b1742c56c5d0b11badade444c3d226c5146534cb759a8a82dd199922dba32f36a01e27401e3992ea27cdc935bb992cfc66407cdb7a1d1794748ef180f802dd12d2380cceaba47e8cc268aa517511673315c6ccf17fb88882cfa6597888f4f2be2237385dcfc643acbed3f78be066fb192a33b98a80f4c33e9a54652ad39926c6348662af1f4fe2b2fe9c5565de2b2cb202f68d8a33f14ab75e2b2ec6518f8984ab09461e36ec57734c86d28c5a487a610f78dba5de0f8ae73476e843e65fcdfe91f83f021523ee5a35978598fd0bb948f6ec558dedbb1b68ef9fcdffb6fcdfe91ee70ad1e9bee5710b995cbedb748fbcfff1d65dbaf919c62e10cd58feabc556b2ff1f8baa82027825486b4a1103a24cf81980f8198d70235887c8cbe7f366fa3f910b1cc8660a335ced3a3e433f93366005f44beca59b7c880f799ba852a0ca932a400f799be8d8a2f77807c6200f9d1cae894a27cc450b01283d65742be27bf98fc2ffc585fef32826149db676617890b66ea8065746a0842fd3e032ba353ddebcfb2aebc45a7ffa7ca7c42653e25444acaf8967a3852cda73369a4fc9e1ebe00c2bc588c7c688333232d50dd55aeb2f6a46597a1441899850cda4006b8aee69883c6b34fa74db96634b461af73d29999a369e10f70b856622f27d32143de9698ae1785fc201c07e180cd3ade4fd6b4a1bd6b4fa7ad693ad6b4973d6b5a4bb6a76f5ad25db9dab47e9d16e4d3e4f8aeb4cbfd35aed50a85336b58ada5e244d6e66d6bb92c34e76d77315dad0222ec2ce437859179171839585cd1ed508b2b36b85b9e0112c8a42e87867dd45347c373323a35a73374eedcda46617b865a66701e4486b7266990efb88b9dfc378d711aa799b625e3b741d197dce3800cda42395b86103c1894a2f70f7f1599c2ae45624ebfe33754c30cdbd332fbb3771d319b99c5b30cc4bd1b6ea6625a37abe36bd6e5138968cda30badaf4d1b37746dba3cce7a2e8ef579e1ebc409eafcefce644336d1f57c7396b7ff113bd5e5d9c9c7ae059c7d18126ff3b8ce37cb8e22718440b38c2291e0631c63c8798f1d71fdbee3e8fe7840218431557e7388023b2f1db2ff9e141b409d7aff98c74e18f7ae9571887c010cc59521c05500a200c531e4380d9798fdc3d00bb3a882a21180b42e1403108ca8185f8d28bba20ed88781db10f3e5d0f5a6c377691b13d5d2e31236508dcc6bc93a8ebd6e17ded1a9a19a176b8566466f64d06db75bfc83318b21,
0x11066ecde150a9cd13827dbc2f47ac2f41801a408e30f1a2e70098197897065e2c6d234ec4783b4e0778daefc997dda3ebec1d987fd77ffcfba987fd77ffcff5748d39d9e320217e2b2f75854e89fcf0771c0ee39e9e37554cc9c8d66d65d0a25e9ff8e01788b36bed65f0a611a6747c302f8c1e7c0bf3118b3e13185e88c817c79f02fcc1e7bc446e6658e8b47ccca3786d385a042983d42a6f09a738ba8675a5b5e899767215d0000f569ceb4ed684c78a7252565477c619392bc21ec70563bb8b90ac48d8ee06173aabe3188556c9688042bdd8d06f1605fa5a318b21,
0x2f5eeacbd2388bee267206b1885cf585d8d851eac5f51ddc0d03997a6bf67bbd9ee94e9508a634b97d4897d442a872862f6576d42a87299c4599d134f46d36934da47dd037c2d7d53caba630e05909b595b3163ecae55edbf4291d0af8f3ee5af957a6e05e14b8ddd23d84ddf6dfcc66bbfddfa43266e5e8b5ea5b6fa3bebed48c3e9293d5d10e354bce21ee21d2f7787bf4a851aa5972907bf1bdd830ef3ecc7743de437405d0bbb0d81a75268d0c49a35270c56e06f8eca6c224e0ca729694d9f99169247eef30f751902c3319fccc48caceec2ecca4712fce226cb0134bb1eb4bb30bf3fc6cb1992268f6291e615c74919edd37c63ac2a78f4a494d805971e5d246d99494fcb54abadad52156b99b66353af7b0cc790ba6c34dad0dbfc83303a5d21,
0xa46e118f4336bf9b5c202c27f7f93265e2063d34bfe4cbc3278efef6ad2f66ef1cf1ccdad58d8176046cd9cb0f7846cda47f994526165429595532a01082c5979c4ac0d03aa11595128414a9eef28cc95b91081964ca60f7ecb8edcec5eb62d1e06818c028c84cac0d28a60750c61729e9ebe2969ed8c2bd656111207195aed4cfc1cce0ca53d035ace206b51c2e437e03b1bd8e07b5348c4a7cc48c03f65fa61d29e81a53f6bd1437d0de96bba90c5e48d4864cbf72b5e0b2f5ab46841928b2f828605ab47699c42a9698ec0394c8552d3807238a257476dc7211dbcac2988ca5017b6d0b69c101db198329430edecbb060d2cdb2e9998e5b84d2a6f0c8e6176b1934ecb5e8cbd2f1cbba927777c63852b32151cdae701116d565d49385470088b6ab35866b0e6642a393985f895b5ac945851e32198ce26f5ff0e58e7b5fbfbd7cd7edbfac9cc21c0aee4bbb93afd118444d1a0785b9c2221c86c0da33f44670f1fa22d248f1e69b19c86aa68efde985bf7e3bf43de179dfc7251cf33dcfb366669b5189b0d36ab65b83318b21,
0x1da8cb28c830f83f32daa3dc65ae3f522b8561115ac7d48ad71e242bf07c25870ae142e15a4d369ea30c7bec7e0fc88571d1265cca011635c730d08e5a9ba9d31e65c2b4e1f665c2b374d31215a2b909c8561442ba069906945684851c8ae15c2b4e28d0148169c51a19c610471cddb2fe738f65fcd06a2828c8540a343f3a8d0e49442a38f0d42393ac0f2150a61c787740c1b4623b19b55198eea159a66bc8ee49e3cf3cfaef53acd335e6e7d77a9d6699af4575dea759a66bc158aebbd4d53acd335ec6836065a318b21,
0x780e553046277f04d468d826a3557446c1272ea355c02a44e473c28430236d59d4415b2ce5b0aa8ad96c2abab8480aba0aa8c73d817556cb1cac827afc0a604cfa1be202aab658810acf39711dc70d6d4f7f5abb0bab0236674556bd6147ace0a0722bfd58c7de76c6eafd0b945dd8fe974467dc4e00991aaf2cea02cba716379fcc0bce66427ae1051071e8b80b1c58dd4504bcd67e6f575a411428179c12296a5df9e9016a5a4c405ff3e88b38442ce1b9fcc9285a20178451d4f429462a231021a6234424518458a270a8c8fc89112eacbc81712cba87e25f6b2e63396350ff97cd34458c221035b370cee1b18456388a31ebf51d60454457c6b5d43e08f750f83e3798a92e08a350f822b3835d450e5c645c845cf132a964641e94a11afe360a3bbbe51ea75355028ecc1ae3594fcbc73a0aa3d314fcbc73a0b84e364c28ef122963514cea97450ba29e20966ce22967e3c5aa15de2d581824d25dc3398db55a69aa53351a7aba9adc1252a7e1466a94dc2ec6f86079c3981ce73ffe15f5007001c6f82071540054be079c5c38cc3ed80e09b9f7d4a17bb38d8fb286dbed4366a26ffafb5973f57dacbf5488ee372239038f79c811d38154c393938143ed407bd3476c603a2c624c914cb1d6bc7b804ee9000400f78ea6f571ee013963010363ca58fd5eb3e3ee7dbab011595c139d5d48a4ef5601d5b17518ea8a360c67f642bd1a2b04714c11c3ed63daa358ba35462f002bc05300fb20dee51fac74ef0dc857bd4bb7f2bb87d0e35fd3bf03a386e1ce8dc23aa295314456525276d7d33975abe1cba76d4e5d38e8a35100f8a1ea3d142be215439476aa2a1e2bb53db53db430eb6a63a53943ed4c91b51d7d317bb1b262f2154483a9840ba82c6736a8147b585cec2a16a547b45cf10f50a50ebf1b3b1821411842c2d0b2e884156c6ac47eb7e34a03efb0e9aba2c7f28d826088dc1583a04f631be86fccb64109bf03ec8f79f6b148cb8c33056d402464472f619ac2d582d40654021b5507a46d891f632700168afdd5bfabed8dafbfd68d20b5c002f58f635ae376bfaf1bfed32c52a8289c46e09d0c94c6c137f41309bfa91827ba2b80e28ba1b63d21195209ff78747fed07f7a3e1dd043ca27303237d1833ac62a8da07dc3cb11c9c1c8284995d493d3d857fd00198f77591951b0ce707959e8d91ba36acfdd0481bfa099091b1b63639a67355671eba8f016d2dbfc303a5d21,
0x128dade2199e3f8d46565551554d165da0c7aa6ccf4775a3c5a9ea62107b406537c5aba96a1ea14ce8d9e1777c3d3c3d8f90363fcd29a6c7d1630f680a76399b1ec79c9d9d74b5dac10a793b558f856a8560feeed699e314a178132a7a143bfe54f42d3b953d0a8d02f8d74ee54f428c60e8518bedd9e54f42973c76b4df1a6daa173a0bb3c39d852e0a6651094618c29b0be1ce0f5b10a78bbb2850c07fed36212157b0a51b32d57b0a3ee50c9f767d461cedee5335eb2fd59c5d41818ceaf7b0845d7aeb1c296608c416d67176676ad2b13ac2966c614b21ef05b59d9942775821164280de5ceeed7b3c2f49c84ecfb1eeed71b9de166d0ccbdd7f733eebfa594232b2885cb5774bac846d423ba5c05c1767e7f1f8bc7f36c824e7a78816b5fcfb3f358817f9817d905d805c144bab236f63d5d047a58c1764491f9e0be608539677cc8bc8402ff356796702fbdc4eee853a6763a5d21,
0x1877a1784ba7bef2e85e12f85eeec712bde11637c22e0eeec6e10974e0975cdaa0daae277e69ce15ade3d3dc2b5ea7afba0e12e9ef8bbda84bbd3e25fd4ffcf717da0ba097b0ee2fb5c7a7ed705f757f6aeafcf3e25ff9af6d679ebed635f783a9e12ef4fd8c25e060976bed635f601635f6417dbd507410025ee889ea9dec78113fd8c25c8825d63ea789612f838bf97c4bea78e7f22badad07fce9906d6b3fe0dad67fba097bc123cce5add753d13f7a5bff84bd35d567f3a097da68946b53ccab36d3d01782e9a3b4bd4c78d13acadebb3512f531d537e656f5f6a789bff6ffe77ffca87bea422a80296955b805efc667a2004d1ce348852f8b2b72efc52ce52e02900d2ba7aea5232d2b4dd5367331a599eb07e62569b24297727ed166b4d4a078d1a642dd0166968ca5a25d69a6edffd90164d62f34e732bd7dabb97553d8bcc99aa19333e7fa9c9f942a7ed7f93f32a6ea7a20cd81ab8a62091d554fd583a8a9faaa9deba843b2ea10f95dd20c0cad95a8c05d7579a92942295421b2b7aaa10d95bd209020a5494b53d4820cc52c5fd54d76f7a9174d57821da6a9debaad2a0437aa67a94d348aa76610d08c5f692921032bc04305e2030f4624293d1890caea1030caf38ba2d98bc43da7b2be2d98bec5f16ec72ba9612db2b915081a58b0a2533f3a2a21202d0ad1a242c16150ab11f78242c1671bbffde71bbff3d779bbe2042e3c477d779b51df38a9e26140b627a613ed4206244c42816219bbf0ae1a65a9bbf95d32d423152b9f51dd6a54e42a1898c21dcddf85a22a7b0d88aa2b0a17370636b905170cca6ad7b8b8dad99b5a80aad6d19152f61a97dc68a33e8572c2798550856d75af72467333030a028b9b5ae5358c13ac8adacc36bd27d6294345b062b59754625efc15ce662ebe0ad16c2ccfc74e19d679b4d463aac2789d216a05f13d0051b5badabd2d5710a036b00061602d402150b8534a0c280c2a90cdae74eb1971d7fee8865ffd909d6b56c47752ac8c24d6466d4f2759e3f73bad6f9a316e5291ad6fa67173101f557c13101f5572e407c470c07f04560ce2e5a89680f89756e304bab7693385d206a10d4a581e955deaaaa945f745c3aef1eaeb3a75bd4eb2e1d79db5dd79eb867790cd1dea3fde94b3a75d26011a8945f147885120a8165dc2c10ebc1c9f80a262b6b46938e5202d3875d268eff9ddeb87b8161ef3ac3dc938e4ea4e893a9351a50c1512d24084617371491b882a233a88b878f3382b16e123c5de2fd89497246778bfd2f17e0968e729367fe8b7144850a3e3c2d178bfe7746e8b9d8e3fb336937b336f3b7aba1cdab99b3b1cdab99f664d86ab65b83318b21,
0xd32e1e3b3536e4066dca60132aa0216a3f949fc295532000a9004333d345632915557413a8a5547447aa6c174d5006310a10d26a2ccc76a9c39fec5f85b1798becb11ea624519519a9a399a8b119aa4c28e9e8c8813520af51e61169a8acc52029190ca86432a045632ccc58ca1944bcd288a482a53606294e90498829aa6098a474a4836b6af0eb48a54689452d228d8e6e54ed801aaeb6a42c751d3d5d402c9d5654799c1b5f4d896b80b256fa15258e6461666108afa659ba8a8c014924d266165eb0146fc518c8003d31d6322b3afd352d2ab78a90c03acadc933203d5f511a6d2226356e01fa75c56fa75de52555d4875a93f52507a6aaea4a2f2915acbe12d42c40aae3198a8bf32c55982857a88633142ed545f5942a2fac5579656b43d93efc37c2df25785bfd9492cde6b2a33cac651de6a32c1e7eb19e4a328ef3519467928da36d616fde64b7cd4b638158314b49496bb1cc92f63988202d506d56a7958ef37838591575645db5dac07522df557ac405801de4b2f35979cf54afdde0c7a411db19727675e175e29175d2008ad6fddd5e2088cc664ebc194c827101e38b5bc994d1c89f926cc82f16b99fd262afbca920a6bc6619754c82f2f266d6f36b0187bafb80ef254ee1e8cd3092cca5d53d263b81f08ac6b2f150381fb0dd385b5d01e31400818183c339bf9b9863acdcc29c01eb828bad24e02e9db462566c6f4c1e983e8c1fe661ff3acdcb8855c486e703778187f31cac1cc0dade5941090a93c1a8f3702f83a011a6d8f08c6c732d83a37b1ccb60d0a4446651723ac6502a15ac75183e0d85310c1b1b0651498187a49267345f8360ffdfac1cd8e38e311d2510afcdeedf06a4ef1feb3631c527ff7eb0a29547a0a7bc7fcf4b285e9ebd073924c9fd27f8ff1152f4ae314b5ab7347c46dbfc13fd8d1788fc7f88ed439cba0715c684ca011314908a12d439f86d56ab50064fb0e06e873b0e77993f146142ccbc2c479de658cb28b0e06e9479dc39f6ab50e7e77da98406d4c3b951996b5e773756a5280479df11997b462f42a3f3bf3bf9dca39161461858408a85147ccccb9e28f995e7f7ceff4e2bceecaf2b7b0d60af4f9decafa8ea3616edf2d58b02f6b6edf2701bf9dea187213242971176d6ddbe51a5c464a22aa449bc24a0324082c8cb6a61e92252ceacf1092a4a5bd695d60bf4ae90b4ae944560237410aa4cd210b4c69a6e0a0851b80b556791824453d4b3f08aba2e96780157ae1857ae17446eea99ca19b349adec1bd2dbfc83303a5d21,
0x12f6e9b199b0bde9d9aea23e2bff447c43657b23b1b14b8543f5dffd537b5ba2bebb816d9f6f457d7709a522ea99a391a67bc86bf79ec52095ed73887f9177b19abd73a850cccc79d1fedc4177fb7124347a4466ec7cf4a60950a346a1e35bec765fe25336282f6b9d44468b5bc850cd4c12a1f79237d1c5ddadc5def36f76b71772825f6ebd6c7a99796b71772955f6fa37d1ebdc4716d6eaa51b6f7e8fe25b510f45eb67db10def5ef657b5ef8eeacf357177c775679abb6573fdb6caf475fd57db5ab34c6c28ea849b36ddb159ed915ec236acf28e2aacff4e2aacf98fdb3edfa7d8d9d9e9aabf31f91b114331fc56f9e54fdb7a128c95fad31feb7eb2a7f6480ada545554af463631bf5aa334de5b35ad3f8d879b4b6197fc2a324614603bfd471932f35118055142c8d6bd70ad7baee16bd51ae9bb22bdd74dd1d6309329557deb6a5caead44394ff62c8b463aa6731287c8b4653fd55fc0f8c81f95abb9bb5eb4e85eb43c10ebd68cbbb430cbbb4247b42f4a3b4af443529951d5de525eabb4aecb13fecb95aba21d92bbd408fbce27fe9745121a1e4748e989ff7990d6ea0f2eaa8f1a18769f94fffc02da7dbff3e979ba3c9091e9f9de5a37579919162da279e991d57d57bc92619a934641e7f32ed55e6a8f205c8828ee0ae28d573cbcb44dbf97969046da6fcbcf4e2d17e477355c09a2a54d79023c81336e01615994a453066f10cd990ab9d0f29d498908aae9b94cf1dc6c5a88aae2daad7884959c3342896d5e34d54b65d175d5e5e8f37926bbb290df8ca4349a89fb6665efbd94ecc6bdeca1361b2d4176a763a5d21,
0x166467e9a63c33fd8e5d749d3219f2ece867e65e73a19f099d11b1f39eae8b863e7471e7cb523cf96d149b1f3939e9b1f3b493b4a3be58a54717cb524e08a49ca5f2f3a2674851237146e177cbd4d2b8a0afb6703bee4ee4d479251a8e75e40b9cf3af205fe62942ae799ee6cd6cd9a4d069b5055bfc83318b21,
0x158ccdf72a79331fb3fea45268f18e63b915b84d1fb5cad47ad52aa39495b54a28970a6f2bce1e4de67a797ac3944198c8b85225d91ce4a32a88a6c2f511c29170d33325147529ef4e8c9cbdc2f565335d5577a7ea53de9d19397bd5d5e4f2aae6d116af4f3cd872a6386f2d5d469fbbbd397ddd25650c597b36a2937a337d5309333749b525275329775d549a759bca4abaca3363247138663987730c61dcd9b5066e44c24d9b14f9bc8ca8e5ae55d19bf78f9c2afefb8abf6a91de3d6b1878fc9967d7565dea9a2145ab5d6abc7a8d32bacc78ecaf518e037dd2ba2afce4ac8d91e3f9bfe6a9e5728975e6a29181774d12bf3d7731f01890179df9c49174f49491b2ba09759464f5ae84ba36b52bb65918e89aeb51135696504ba48e475dc8992450a112ac318f96742c448b5596172371c2f55953195caa5729a6a9d67059361bd2dbfd83303a5d21,
0x1caceb7542fb5e52d6285f779fb79619431619562314519f1074bc2c5f625d457dc7a259e4b92b3b2a41e52b0b636681c97a92cababa59694cd4dc5b31609b62ff0efd17dabf457a640c954b3493278b30ef246a61de84cdd0f1b2f73478a5f952f9d1d47909a3d52259454897caecc80c9465146575ade2d50252d72b380bdae75e6a61825ff9f0974079bcde25652dbf957efa55fbe3cad6dd405d649d31e2b57e68da3be5b7f6e971e565de4359e655f8ce34ebef4fbe2e5965c4cf4fbc7c7a28d45ce5fd7df5548eca0cb56d5aa22d5659768dfea237edd29b52ed4a8fead565f26a34d3240c505166824e289448dfa8d462da7e42df8f559e3aa4c72ff1eb51f3f50bad550ba518b2e7f48f5a3547b5acb3a7a75afa9b5b52b3cc5670560afd3777d4acff9f47a2ea054d94b3816d2e902a645d28e4c47a4ab2d48a6e8265283251212953c5f63ff3e8be5d04d4e56a4c9526da881764838bfcccacaf1f3b1f2504e5f9a032f2bc4e7202f2a731ce734a6b69594eeef3ad866b91cda1e46d8f77747d59af72174d86ab65b83303a5d21,
0x56a1edd04f0ad667451b1a7747a0f6e867876bd8d902fde707aa027c600cf0c828d027261ba6d7a209902614d47b24856b32f16b30c90076d6f22a83d30e21f4c386008c6900a33ad4732a396781ba02d6b335302f2019999532ce05cc1e3addbba4ece908cf1ec2e51f1e4fe70c8c8dcceecd354d0a999e7d9b369b0d36a0ab65a83318b21,
0x8c727b1b3298300b2e54b37e7be97330171c71b8dc6f3f9c75c6f3be971c6e2719961380b6631f99b6998dae79ec9b59e7b26b3735679ec9b6dc176a763a5d21,
0x232ca62674eea66686eb5fb5b2d69303a5d21,
0x1d2aa7d4b019b462c5e4c3ab0e4a458fbf7f2d265658f63a30aea661e2a5a3a9b036ea3dafe7a3d641b99e237f9da98d4d8b1a90afcd1b54e7747b9d62e94a7397b107c65d61a27862982bb4794c151b6c92c768d83905055e34581639e36535339347f0fce1b72562a74663e3e8dfb068d98e8cdb72cd9d1db9360aa777324eb5a49a3daeedced134dbad6ccdbad069b75bfd83318b21,
0x62b322be9c54613583032a49760b89a2a5d6319f3152eb059b4633a6176e124c2e58c0e58d0a20a95851eced7d94c591e82bb0d2b582ba80aef14ba02b405903b23dbc6d60ad034bc597d26d660649589963fd0574da461a7419fea96cd32a2a5b4ad6e40267452669861a692cbf4b0e16d761727098c1b161b281bf39b59e4020d4b8738f201b5d8703ed3918503ed3492cf300c7e4c37ec0596058c57b8f3319f2e57767465258e32989c6192a94162f2ca81eda0f8ef0c395b5d9415a0b061edea64ac7c779f8eb5e2bad78acc3fa8192a9c1b7611e45ff48af6ef3e3d4aa48adac8af6cf36cc6a05f7beee853a6763a5d21,
0x6656b574636bda3270affdaf5d184599d2b5b3645ddfd76999922d23b72629ba7939186881bc39c9a3327147a533354639234db4cc51e8ccfd51e991c8f40a77779a7b66936c985374289d457d38a80ed6341b158156bf2b65a303a5d21,
0x9869303b3cfe87a7f49175781bac55b7669de799af036055b2d181da1,
0x13cd7a79dcccec5c3ace3a0a68d86e766d6e4a38c3a0a2e9815ff0aa3b3ea29c51f091df577e51dd9e336be92f632d1b460b9d165dc201f7201db2cdee70fff72a3cc2f4a2e7a7a3418b951d366ea3bb3d23af6e14e91db9254ee9b95066e516a19b8f7f17f7cc53df366cbd92a475178f7a475172f4cd914a54b365145ff3457cdf1a4da69a866cbdff4cd97b69b37457ca8b90691e6308b7ecb069336b8a2f41db6d25e9066dfcb63e4db190c9b7f241f6055a5b1818b14d5ebfaf98c9e5f2155ed4af58147cde4bd307969493cf4b160bdca38fa1c619c2a8797ca26d3d84579c4b654317942ec34ed063f68a2364b157adf7b73b1da1,
0x12986f3cccc379e523f98b27de6d530ca9309af0e8e280b9f8c4d51f6ae2712e7d60476df0df1101322392fe1be78b22232e251ea1714ce2ea85d51fe351de251fe38944fc6a3d2512f6e928912ad3de269dc9a73bcaa3e24bb6a51f731172dc97226a6e53a93d0cdcc60d3134944943374d31854e2c64c6612ff1e75f3af6c81f8f4d319809ff1ce5ff8f1ef88866229472f192472f80d2a59be88983686e6325135af12daca540189a8c94373313259551ea9e51de9f54f556beea9e51ca34c2ad6008aa56b227a7912fb6d651ea9e51c8b08a3ee7c44b695ac79eb978fafb198900f11e7f3beb918fe77d72f1f31004b44bdb44ae403130cdd2704044e8bdcb45ef6ccd81bfd17bdb33643e3a0ff0ac0c092144355e830b378305248051013606fdf302cd90b3649b1458071336602379d8a4c03066cc12693e9a87f919b7ccc106025b8fa666f03044bdb21157b6f9627cf1ec189f627e1dd73af38555a2b6534e38b32f705835fbf93b1da1,
0x362010369800e10a36c021b9316170808062c008b7b0db584c316201a4da60d302dae1306d311d6d001501853013e25124009d2a1583f1d810027c4813a27f1e0bb92cf71ff6dcae3f35ece0aff59f8aa4f360ebceb306db75b2d181da1,
0x9868da39879b5194dd2a0c66223032c61342969a698526741950d245eeb431691985a5459832c7469d08a6265a489dd83660f9d7b93379a4a7434914c5829eebbb8466e1a6977489a74a860c1eeeda7dd83661ddf76d2530352dc89b68b13ef8fde3fc6df1fbc7da394e73bba6922f76d351edbdb2e7129446fd69b0d5adf7f3b73b1da1,
0x36944e9ad2459ccc9c692ebf4331968f3a70b8d369b4c95a5a3dae75fa599db52e22a17e964e6156110e534e582268efd42ce2e6365d06d65ebef45f4dfb6d319c3869b4ccceb19d7e989c2ebf71afdfcfd23969f48e211a6714d8e5042d8ce69bdcec54dd0bf773ed24f74c3af3cf6d98d7d3a6af3fd69abcff1f1579c0bc6fd69b0d96bb73b1da1,
0x1,
0x1,
0x1,
0x1,
0x8d07b876a542e85053b1da1,
0xde74278f82cdbad96de66dd6cb7db9d8ed0a0fb73b1da1,
0x1,
0x1,
0x1,
0x1,
0xfbbd69d151c69d8e9b65b7c2c9d8e9b65b7d3ccdd69d2763a6d96df7a65c05eb7bdd73d60b06eb53b1da1,
0x3554166ab53b1da1,
0x19ef4d9a9d6aab5da1da1,
0x40511d58310185e70ef4ba566de76dd6cb6e316aec2e6adeebb0b82c1b6dd6bb73b1da1,
0x383f90ee0b52c17a5d29b65b9d21,
0x1,
0x1,
0x1,
0x1,
0x9c6eb718174e63702e9db54ebafb6bb3b1d21,
0xc0ab73b1d21,
0x3033d9cbecf4955721f99e7b1ace7fcdb2d82f059a9d0e8b075383b7c1d21,
0x29d00e4756a9d60794c738ea02f9eaa833a91e8be7419d48c69060996cbf8091d575afd7cefcf7d028d7e7a175cd331afe78d7e56cb73b1d21,
0x1bacf677974673979193f0605c2ab9b35397366ab59b7d2d82dfbfb3b1d21,
0x1,
0xfa73c9ad8557cba20b7ec166a760b7ed6bb53b1d21,
0x101e1c03ab00aaa8d467e1e750795030be81a2f307c3817ba9d7db7c2c35a19b02fe5164e81be56cb73b1d21,
0xa2428eac23b5acd8e8b0b275560b66a755a1d21,
0x578f35524f3af382fcad96fb53b1d21,
0x9d6636038db02e1ee5b1596ae66d8170f72d98cb706ab3ccd5e82dfbfb3b1d21,
0xc4a2f8aee2ee3e1b8e358f4998771ae00a50027477d30c06944d2891027030fc45187c1c4558bdc30085a23e3be449ee48b798378d1a291506850f7378e5218f423c79e9a37900d85288f3c5cebbba20f6e6d9cd4790ba6c379afc1d21,
0x2e3aae5e205c3714011ad1d549e1c114b3496dd46c30cbdfe646b268a2c5bd12ee925dc8b2eea4b2eb06addc9a5a5a4b2c8ba0b28a451aacc8451a2c52577cf6f2e929f3dffb6ffd60a758a458299c799012cd2d0352ef5deafdb7dc7299d6ea19b463a7af08fd1b6f94d5de8b9ec8779837880535879a44348b3784550eeb16e43a2e6501673dbc22a1710f10bd2c145bccc81114b2a1e650b18df093f992abc90d4390fe5fe360bcce79d3d9679edbde360bccd05d3d9679edbda679edbde360bfac160dbed6bb53b1d21,
0x6e86aeb32122645235c1191bfc77dbc7372e5edfedd729d5c19c4c8b979377907b68e0b45cab9b9dda77bb08dd1d1027bb68f9571e34539b83dc46ef7611bbddc7444eacf0b42c5afcad96fb53b1d21,
0x2dc593c3c70792de9ed14ec75e6d6a5d8e9445ca2929fcba8e12310a77df2e8b717288a364a78a8e10b54edd93553b76e0dd87b4170f626f6ad9b346acd26836a0345afc1d21,
0x1ea80744b54bdc4c07d755def55dc48074ac2c4b7b01f139585aef7b9957626255d44eba59228aa16cccf4722d77138444aeb8c2a2e648b45fc2211744f8d768403b8694dc2195f080d9162603ebadd0301f5d6e41aec180faeb70076574144f87e56a987820c53cb927154988b9bb1595555ee517b16f9516f78e950c5ee5787e8375d1cc2f42efe18809d1c89c3c141cca0edbfc387e1fedbc6bc52799e8ee1f802a4fc3fd1b6fa28120a48991ef4876de442ee1ef41a1ae212287bd05b923dee3bfcd3f49d86aedd46dfb0fc348d75162387917d69170db84114227be2dd8749f26e1f87128b62fbad8bd0da5bf77eba91ae5776a2d99bc5b30d168a2461a8e46b922835c2c8d75708dbf42deee7e515d433f28a7bc5bca9efbacdbe5afac7f63d61e22e751173aacbfbad63c51ffc2772dd8f147ff5fead3fffb1f949d95b54eca5602165cc07903e5ac380f7ac07bd5d4072d6170f16e434077ef872de1a31251a9384ffe563fab84f88bcb01516a0dbe45a2cdbfe4faee640bc32ce6495fbfdefdd765a9294e992bf7fb92727896f2757526bbe3c3f0cc295ffd77c27be2de2a9035f16f154861f0fc7677223737b11e8adaf38ffead46239875d8af67d39a96ae92ecabadc915775d48dd9511e4a23e4ca2f7e5490472f7e54904788e6c2eedee5bfa25af862226d7c36f6896bb536c26f4dbc3c23670c23109517138745542588ff0c411386499eb8aed61387bae3a7ab1ebdb4ac9de9b77d4a7d41a021da1,
0x2097b7f0deddc3fb7203982f84104b007c1e10ff26e44e06ee8d60816eb71a7b7087e86eaae8be20d6370d20b0661bc6b90bedcc3a0eae934244891de2910b820e82c21398989f1a0f1eabc4ab9ee61b77c4db3df9efe536789b5760d0dd91db822422211ae16eae0ea8d357e255fb746e24da17feadc4a35e3fc4a0569b3c7f8dc7746a2687138dc4eb5128d74f0bd33c1bf433ddd38d08bc7e42d5f159c77a1f2bc785de3ff2b8f8c56091686958ee91f83c5edd2a2a1b0187a1916518789cae0599174109132845e2256548b904a11724fc3e27aec27b78a6efb7e8c52538645822b08870c9c045df307a3a1c3c222cb7c9149080e217020f9f2e42730101c48e5068ddf213715d0340ac0dda4a5003769282c530224a6034e17eb204443061527842ee7ef6bcfd24f08809ba0e430b03813606f1222e4ee45c23ff05d1b107b71772022f75a184ca41ccd608fb74ad0dc2098783a1f47ca1c30dedd07b5e596af56d5e2bff7ccf4744ff295989ea613ff1329f6f89a0ea613fcb1c900b247ce177d784ef10f5f5f866dfc141f8b875df14130c15d86dce1ea6f3caf3c815f87950c8d0cf4fe25c35975881dc3085881e71d23d4778fd136e96207c1a2e07acc0e45ac48e1dd4e97add92647af5bb247592a2e1333b2b9612721c80957207414aa8c46f303961172be07cac15ab76eb49b23e22489057502ba8cbd27519ae8d104693647dd6933a9d526424ffdf9686a3d1a2dabaed6640a93161f7d375a0cfd3de91fb1b2852de0d27d882f8fcf484548f9e894fcc2bd87f3e1f551b61fcf4505b1bbf2d5fc945f376f74f451a890e08470f95170c7bfa0d0ae60a7bfa472170e43d0f8d121fa2e190f86e7c70c33fcad1b5d1ae6eae1ada43635b493a3e123d0d862041ad976af8f1d544e88939eab8ea8d61786ae83ac9e18d41bd1843486d04eab84346c342c5c59d5ebf63d77fe01ed24b0a0d0b17161369c361c8c58ee931de89c34538e91d5848ab6178ff1b92f48f4ad598b2887c3e2c59a31d42ac46f1182789d6ebdba0b444b56c1964170d853b8b7b741fb7f12cad1dc5efb82ac829d0c8225d504ca11c5a55fde4546a587f21b28a34349c31ebe8fe1f63d4607638140e8f005dca516a5fdd251721449d8eb18846f4548fff7d18209016591b80b7591ffee8a07645691fd1d26470fc317781d1eb3e5956e80ccc56d3398ada6b9bad394dd6962f08de8c568bc1a7c757c5a62bd570d5dcf069627cdc34b886a158f86b4ab04a2e8d104f0fd36cc5713c769c1d79a66ad526b511b4d86c0ab53b1da1,
0x3100406aadbd26753c7367b86ea5293367973e41f18804021f0d14021091025d23623d50e3625d16421080088da1aa81fcc6a5ba34071a6ae0408265ba53f5cfb4ff16ff91306057ba3028babe1aeae0f459babaebe5753aed79797c2d57cda81e5008303ca8300ebd6e7591cab9fe4936baa1ebe40f272ae70b97e7bddbaebe10f5bdf0d0d0f7bcdbe02e1ef6bbaac5450170d73700b85bda222b8733e5927399f22c80ae407d329e5b95c80b900fa6537345f28ad422a14727795148ad1b113bdcf9209cbe4ef72c4038d7c56eaa365b280635fc6cb55047af0841155741ef84337cf4e2b4ede3e1eaa317d67bdccf58f3ed5c63627862a1227a6cd26a36a7d41b021da1,
0x30c26fd2e274be3943bf7ab8482d51690c5abb0762784423aad5161a4e3c3c8e50cf020d6890e80d4490da29dd510dc83829da06b4a393bc20e842d8d01d66ef43c3dbba10d60a0f8d8a8790c41e643cf2a0f86e180b869db1688b57487b13c68a0883c424943c3d0bf52375bba0d0a36ddfc3f94591b6efb1ae6ea2cb12bf7570f4b9ab77bf51be1d71e21088e6aa4722a15cd5bf5bbabe293d8c0d75fadcd5c0c4de0626fabc6fab81ab407615668f0524a776384235ea95cfad1c6dd7bb8d3ceaec6e2b5c6ad67db0f046c56d5439f71ab5c6ab6508a845b5aac2f4f72ddb9f0b571e10b82e1a8d2aa36a251144299445158812226635669361b021da1,
0xecb68a078303e516fcc1cf50339702c5d581418601d8f5421104bf5062808a7041fc41eab572a21d443704416201088301808441aa6ebac46e11a0eba2baeba30470eb758a9ce15d130794706a0727048dd1403827300b797420c0b848523d8706c23483115907050523cb2475648f2d1ceaf1d1c431007b5dc3a1c22c81ff972de2cfafa52471648fdae9d59bf53d86d37b0c5523ec6a88ab33d24c87a2e1ec51afd8646d8c32306676f7ae19bdb3b7bf415fc3f4d3d4248edc76f15cf53d977bb7cf5f3a5de5dc294bbe95cbe950797a1952eeaef76e850dd2e046eee12b0440e4e1bbf81cac2091cddd39239bbf567dcddfc38267cfb9bb8e56082c26781508b76ad08b7aaacb770891c7dc12741cdc09427f7096977f77ef8e04d5be2b8de9746933dc75728474bd54308faf551a7286048b40b6372844e110b0e45545fc6a8be8d0db5a2fe50b0e4e0938b0d65685ce13e95398d1a46e34b1f46d63d73e9e81cda927f61cda927f1b424e24f393a9c5c8e163f84fc93d63fdbc613f58f0eac7fa7139272c7eb1fe368a5fbbb3a2c7cd885c79fc9fee736217a28f3f93fdce6c42e82e9c59e679edbdfd60b06eb53b1da1,
0x28c7432d15c2b6d71970af457902b244a8b50f77a6d7996908adaf515a915448449656c0902248aac76ba6f91e2610cb08b5f4e20fb42ff0eaf6787562b51bd7f0379439a17ca3d9327cddffd3daa448f32e15b070ea294b549bcf49e9ccb70c65a4f4c39e65cd1d57786d5856c30839ce96a65b5439cddfd24cbc86e987cdf55c3f4cddf3691c36af562b92fe10ae2aa3e0f5c0a3baa8f0915f87848aea61708a857c0a3618d22364e618d368aad6a304fa7e9dbb3cd0b849560b6cd0b269560b6cd0b669366ad9b346acd268341b021da1,
0x521645ddab89a41ca08b7545a04e5f0543d0a0e3bae5151f5be278282dc90a35523764aeea8ebb57ab92a945c695e99f6005394719c7c91f771b8e4ad5b9f9e61fdd1ed5f2b814ad72a15dd1f29d2695c95ac9507c678fb8036c5dbfaf9b586557ba7d2ad46d1bedf1df62b234b113f7be1b1388fedf135fbf625b84696eaaf0d7c01aef1f07aabf6935fc2e0901522a2027c1f49b614aea4dbad353b381a5fd0495644cd44cfe24aaa899ec8884d81280b2136449c2a32826eaefccb7f0fe8e4e0e3c5b9f9fb4faeda7a6769f3913fdb250110a0946cb4b7e1052147572dd53a6f5114f679229ca411cfc7c3227ca1cfc523ac72dd7ee81f8751227ca9c411cfc562d5ca9c411cfc56222f40e5a561ba560a479a82a05491fb285b2e45c45ce5ac522c48be0a0e4d3520ad239b489b8f4d3e2a239eaa0e441aa34f945bcb5569c16ad72abf09d7ef119a39702bf788cd1cb6ab775609c20f8c1ae6e6aa0d735506235c6565d56e412ae038f18958d5aef11109f16aaa62310b015c7481cbc647c7b29d5975580adedd75fd91cc30e5e8b2eab35210c83d2ce17baf0d94478f6707ca65e9b7765fdaeff785c2377fbc2f12b8a7dbb73fb5d516bd9ff4cbc2b59762cdc390f542a75305e154cbb4eff8601f27f653bfc3d4101f080f8406cffff6fa954ac671e338f11cb2589432f8ea552f6e51ea3e0792fc365380ac72716265046484f25051e9d6e341069a3a40eea83f571ce6941bcb93f28156cb38f031cd283797f0ab658b2d64165a4c950b242ac899c892687d9cb5a167b721ffb8d2620ea499088ae9cc909ae048e6cb78c27b073f2a7642412501339b2e89e30aef1a9097b7a372a1c0249f6ec516fa39cbe8f099c4b7b2c712d91b0a7ce0e747d96913255f9d846db0e581265b19272f210fe3a3f65bebe4ed93faf88f8efb2df5f276c9fd7c4716f29553b177ed743788ee9fd0cb64be0a4053a7eacb10a74ffa3e5be8f29f47eced60993fd7df68331770cc22a56bc10b0cd53b554ad75314f6fa3ba3e296ab5da8a42c3354ac72360a243a3f0b61220b6bd50ac2e42c5f2b1dad95e3fadff6b05c1f29cc271f4e610ca053e8ea352ca7f9cb61ce131a4df4ca7d41b021da1,
0xf8e171b871770b8ba4700dc5d23e9796ee2e91f9391ff7bce371def887ee348fc3c451c714f170f1f0a43f4316f12878f74055a8bfebdfc7bb10fd73707b5efeef8621fa2ff0992bdd21faf78884defe03d6f778cf646f1166f75ecb7e5eb7833f43c3eec50abff77807acafd69f067fc211ab12bdfaa121855fa3687067e2033f13edc55ffdbc37dbbd452c519eae889eeb75fe13c3127f6e128557bbe104b7787e83d949edbe12d809c1ec997e1937236bbcb5c39ecb736550b765548ecd924ecaa0890444b2ec84c5612eec240a129984f87777c393b3d9e1ddd49650948643949d9321cf96bbd36a8b2d75bfadd0badfd6fe073d5f0932355ba2ad56e1c8b50f08d160cd1b0543aaf5ea917ea456efcc57b2a76213bb7141f345fcf8a0b1a09109bbc2846550a40b54a40fa7150146d06e4271d9051aff52a8916f2035dc41150489150d74c94617c0f86c46fd64763d5c7d5438f1e96aac7aae98af65ab51aa512506a94ec6c6afa7c41487009ecf654f0e958f874f54ab1db57abe95aa8dac1357aa29c14b3ed7ab23abb55af551a2bdc531b4d86eb53b1da1,
0x5732db93c83b8483a978d212ae11822ae3a53afd2bc73d50b8e96d3d0095e5e5120237ec4810b05f74e4f12d20975c3894b4bc4420914aaa8b838dd0bfd5ffd2229dbddbef3f8dc8744eefe60fa17c8b21bbbff1b21c4e1bab84a85fde7a09d5abbcfe2de7fe757b296ff1484943215de3248625fec4a0bfda86d590f074bea81782083d56af5409ab835948f8348c5e62f956f8fd57a708272e62f416a94bf4b0479abf11e08647af04123d7020259369ea4dd6191d5ae9569072d5aa5ab76960bfb2c5d980c22bbdd3d00711a3c4c220e4f36ab59f7b34ae7dba567a9771cc6bc4a0fc541c828e0ad1ae795c41c73c441470b0b0e4b72b5260192701070cfb91fe01f8a7697c47f9f685f2ac8ff00fd85c3c561e296128e4e70d4b17f23fb81cd07f041dd381c361d4fa705865a8391717a6c2ad8541e5a83b73f8ac5f2de922291d1596d06d3ea7a72dba65bd252a7a55906c2b5ed7ea647d9a89d2ef69e82390555e9cf876e9d91ed7a22ecc906c32ee5dfc33e8bb976e1ed7e3bb5f70c7587b2e172f0dbbcfb7190f6bf79a90f4ede7d729f7c33eabbc47f720f55de23fbcb9f4edd06c28172ede7d9774e72bb7577c480f962404ede5deedf13024afdcb41b7712e26128f092464ba9d6eaa578a1b9469294842a94fbf615c3aa44138d220f08ae1822af0515d62b84570b773a3aafb40eaea75e123cb1641bacfbf3d3eff95438abdab77157e98ab50e146ee4275f4ceb0486d5bb9d4b2548254c4b53de9ed572092bf358af8b7a6d5b77f4e6a88b224785534f6ce98b8933245499122ae29d679994e4ccebe23c12925ac23fc3fc97fbe281443aca356ec401a2508b45d77f73faa78d13c4c9a68b6922b56a5912be90a355aa4af947d7f84f7fe2bf159301168de3bd09e3578246ae2be65b4f257f69fd5da7e4ed72883065bff0a4454dfe9158cded1af7e92f2bdfa440e3063bf5769e532dff6ba9487aa8a522e88200912f304400c838064283e03c4129e16a426f21e9f1f78f5c425c40417104a629ca6008d89315a3f3114e95a1155a3e5522e948f2d269b4a5b3c00c478dac0654e13bb93a2115c0444e2788e22f8709d1027a759b673546d361a021da1,
0x886ab7757c3dc6d518a05cc118a05c8ae05af9960a8e29101460a0e28aacf28d5e0465def2bbb3868577b17d4c4ca755aab9d508a001716e8a6c8a1216ac08f562314fd540020453e3be47b865dc53f23f1de0bd5df1342c1d521d56ce08a7057a26c80057a26ca5be4de02e9502516fb77d2df26f81acc0c8e08dc02284e99111128ae2057a26c890478450444a8823c1b3aac06b11bb02364051bb2053806a14703527df50a00808f6240635ea67a51a077a81fa3372b7c0360f131af518de81f932a997d94921884a2317652480890622d09ac2c16ec8971767209241c8cb91d918d473128d24024b2731996a1c0b782aef79abf3c746f2bbfbaaa8ff4de81fa870005a235912194234898f6472f42cf18f8890908c25c7870ed3cd9e822cf24a08e544440560b68bf0a48b3c012462e18d77c910e7b2449afec3842cfd378045f9297d1a96f577c0f1a96f6af262cf48e098ab17f55938a48dc74fb8f53403f5b8f534e2ff5b8f535c99b3f9306e4c2b9398e4708509882d11f1e37043f857e0aa6396f98947adf35e3adf345409dc71319adc4811ad386a7833f25ccb9adc00d20e1b3e123945751b85a285bcaf9fca327b2db80cfebbf84b941914d145962d52130ae5a1b25d1589214462a48b140abd48562c52230ad922511ae6f728db865f57b32462e8ac73d5a8cc5e1598bd491c0dd1965265d4857a2eb546dd6905bf0c8adf216fa3615c75071ae544af71542155f86fa7b9e92bc2df4e28615c30a85ac337baabe854ba42dc3762aa8f1ea705ce0a38516e2e5d48dc4ebc7b28e5c7a5cba8a42200aeb5f42967a4d7fc1445555d709115c258438a8e8b8cb9c72a309450575f1c7157197b538e99f1c5d988962079a98a441eca079a99771da410039812c01c2dc0204d00dac0f938a23b5d59091d5903a43a9608e49a00902311568884544b31be755c99412a6eda3aaec37db803da2a4ca6559fd80a57e08921560b2b34bf1090916755b905fddd5aac0eac121069738c187390866b9acd6c2696a40360afbea3ebcbc5405beb27a6a0185b890884b5e0f2e40616f2845404724812c13aa8d42d209d645a709d645a88e45ae2527c4e5df1349352103cbbe497788ad3088847260c84ae922a4af822293135775181ea349757f611577c189cd6d44505e436a8701021312105f43831de2790ea81d46275d39ff1316da6ae0f5733925a5df1db550495fca2c74119025c123d640718ed75769238c403b178eaabbe47e01e6311ab16e53aa046cf0b79b4070afff23c2de6c58f85bcdaa453c5b963e16fd0fe6d8d6e5ad94076410024700d4247e18d80eca440511480a5f4694bf400aee180dc3d9b218b84a517b24571a5e08a6cffcb2f0a4038448abc18c008aee822a07e4570fce1c9a098a6663e3040794aaea31d24ccc504057006e1618957973dae98a654a5df2286c55d21a6720c4a9225b7b745db79e6973efa7b16d20c4a933e598956450d5df1de26b2f3d2118c8716d434c9545b22a5b8b76ece3b08a795647f9ec86ac930603a91530c801e5975fa7aac9eab45b569e7d5be9f2a71a5c3e9f41e3c689671e1593290aa4348f5c9996528b74c8b154b264a858a93d80fa5e3f2adbafc01fc175fc07807e7aa1ebbf0efe9eed3f14e2f9eab4538bed3ee2eac9ea64b5fbafe99ff153c1504403c44a046a78a92afdf730c5b48dc8258c593bee618b63cfca9f4b749987bee96ca9fae41c12a7c29e14f6aa0e64b2dd5c82dc59bc73c75caaa94420a546288f5688db0ba4f0bc688622950db1a6c16f9b290450bda8e4e61774a21a428d4ce52b847c891606baa48893848df989c50ca97ce950b6486c84825658bf1bf97ce36a565428554f51b594385bd0421cb7f82f0943a1fe925488a00d5b0becd6650dbd45022a77d2b9dbe10e69df4ae76f4253bc1cd3be95cede8687f414a27a4a44f4cb2b691b3eedcede530885a436f80ac2515a0fe8b2815e95a8337f8ad07f76f41f8a601d301c53a71309e98942edf1d8480f07a703e300e2788af06af5781562b699af6dc4543322f551ad5acf331af7baafd554a3d41b021da1,
0x44551d448bdcb739febd7b7e3be5baf4f1434640b1e28eadd458f1479459434541e0b1d5ab91aaa0f817650705047236ff6766a236fc47011ce0fe265043d7f505edd0533440599857fc7e79668a533205458577e791615e8bb2b3f978d1589fd29f6f0aed8d5eab675707b3f2fcff8bf3ff25aff30af9ade2a0fdc6d88320fe0b63c7e25fe58d85ac8581544463fd471d96e08dd1411285adab2efd0f0ae2f5ba2b8533c72dc99a678e72372458bdba4c9f6e14f6f42c16343f6e149d5df6eddc2fbc695c441dfe3b295956220eff1f6e0eff0435d1ceafdc3d33ec3e4761c86872da7636bd502cd1e143c284863b1a8da1c690a76471c2ef82750e370b018a8121d76475449410ab1ba0283d9505eb4420e506bb4a2046e3c48c42f6ba7db0f3ed2bead87aac8a46a9babda575e88eac470ead2d61c22b0b17ba5c1062b1dcdd57523cb2ba91ebd40e8c81d03a4741f4ea3d471de95a0748ea42c457b6eee41fa2bdb77720f94695bf3dbbaadd5cdd51857507e8a91cdd8b760aea83e9da370d72a48e6ec5bb05753b0af8ef5ebf3f1debd9f55a4756264bda2b90af4ac245374b570e5857ab8fcf90db9817b5efdbf657302f5809be90b57aa1925a34af7292a1e8bf57643a4f1634db6ab9b5a56b55c5aee346bddaad4bd5c74f11e046e9a7457d544a7c2ea42d7baa1341a23a7e1aaf5f4d0b82e6a85c160d8156bb73b1da1,
0x11cc468c86e1c9e65b512d5c2c2d1cb8782996007eea5801f325cb2325ad90f2d7b2b5e21cf66076aac1226e7d8e7cff496bdc110b26e956bdce19b3547779967e23af32cd9a35669356a0d5abd41a021da1,
0x18991e8e93529156177148b6351abafdf5f47f0ff232c13c3165616db7b862d5d12a38d28a4627945aa3e5a128a37c3c1c6b87438d70fc346a0f270452f592e2cf41667f67bd098d88dcaea6bf5751b5137459e515d167a75d0b3c45d03b8790e064521eb1a22f22e8dd76e9465bc8dbdcb791903f0358ebbdef12b0a5c370d937baef87e1b87e1f2624e1e246a864d738baae1517d7202f9ee3e6d5866eeaf662a914acaf4d99dabe5f0d59a6ae4bc056b22479239912c51b2a894558a3c996b282a8f938d5608ac8d3270a3b32147662bd9c63d59c3356706cf7b9b663546eec6d361b021da1,
0x1ead428d8f52c3fb770f479239326ad93e0a7b382d57b7fb7e48e507ab1cf5b4fdf425d7cbb8ca27eab65b46ecd964761efbf6f91fdbafbe3d71d87f6fdcbefe4ee5f7c7265c914995c6c0ff250b8aff96f75bc7f61dc7642d82a328cac981ff2f24e3ffbc8a1ffb8a7fef23072852642ca2420a8ecbebecd860ac520306c300d5e4bdbac6b981ffb7eb70151de3f6f8275607d0581f6a9f3f0ae5cf857c178f55b9f3f978a0d87fa0b73c5cac3c172411f7a5b8fbfc87dee426c7dfff7b772356eac5fec0faa44dd869353c6ebdf75ad3e03aae26df5ffdc4dbebc2eac7ac0fe12cbb75aadc8291d1bd58f6ddcb7c9924a40b2fa325940adf15312feafef96eb66a4063b69f1ebe44bfabff2435ff09521afe5803d1d65f470002b2fa3993e747b76c3d0ffbfff347c7a68fc2b2ed64468feabe1a3cca0452a9e4acbe88a6d5944536af536e80f875c8ca5fa40a100b79720b5e5d418eb90491bf48d90b56d54c9bedc4a9937d81be946bb918dfe54e1b45df7f60fb73b1da1,
0xb757609c7d5ae21c1b8d43e55bab16f16feac5bf64e30991fdc66471dc716e8371c5bb7447a7c90cb45b9c6d5c8fd057a2dee3aec8fd79bbf350a3d20c5bab00c8bcfa41210605f5c0f0b0ebac3016e167d7c9faaef0f24045963220b9323062a4942c7cae058b9f8a3258de5d4b6d772f901015904b3e4edcb627b6f0bbc7aba41750412864362c609ebb227604bad28489150cd6acd26cf3d41a021da1,
0xdc7464b8f94b203f8dd4d9c6b47a73cbc6cebd3f716b67774133f7b8d4aaab4fdc7ee99aae84854f56cecdc92da3bd8d7bdaf372f3d41a021da1,
0x282714eb8e40480b95c7e326bb56a06e3ed01ae8e6e4e8e26c0a7756db4dd6ff20fb73b1da1,
0x7062a6ee342d8370fd3701a6e75a6e6ee342d25a3cba2ddc5953e9d0fa6a9f2ad247fcb44f27aba9dfe5238b32502f13bbc167cea4a76363e3aa655cb4abae377f955393f280586334545169f378929df9491000829dde13b4178b403f24ee6a9d95641ad053f35172daa90d264a9ed9536b4cb6b729c9504745ad73922c75e659893c2b1d7996784f0ac75e659b673546d361a021da1,
0xb9497954755944a39386a2e5936ee91fb9ebaf54f9ce4a8e0c964a8e0a428aeba6bdf2e1a852a39106a2f9a951c8a3e452a2e51ee80572ee580af6de036a4a69247b032166ebf8adba5925582aeb5259084eb07b0a9932ae433d4e40ea9f9ea4cf6b2b1b126d562bbe7b1e960d2646ab25dcb25dc68a880abdba2af356e8abe0cd10377daac596347442b165acbda4cd61510b773aad47ba6e9015a479616bc2c7f2df5e6ccb7d7bb1fdfa57f5e92d48ab9d72157965a55d70a807720715fec8e7b3d91cffe2b257d9201585a06e3da78aff6b8674efe396924993c902d4d5e202a7779249c90795e490d5e493db9af8d69edde6e3b9793d367f1ed66968b31aa66351ec6d361a021da1,
0x35d935d48f6e78519ab8a4569a3713adc7b7c8d77dbbb3eae9c5b8a3736bd7768a9b5b855d2a577691bad7b7cee47292d151aec8e525a06a4b0522b725455a51aed6ed1b77151cbf327ab5cb1ba205d5a02b98e4695592516e36d06ce525515f42933e525a0e8aa8dc6b349a0dbed6cb73b1d21,
0xa41ac95d242dad64d760d749235ba047b1afc1d21,
0x11aa8df7cf7ffafebbfaf987f5fd185a05b4114d2496d0ad2d93cb9341bab584ae856bad8aee16ba158461225775daf40df1ffd5dc2c891b1837615d4ddecc25ebf7b16bb3d3d74ebae8568165caed774795735d3a9875df0ff5d8af0ff20b2bad9c1bb6dfa3cbb160b4142d917303f8a44bbbf8f83bba4f73e3617eae240cef1fc8f6e31fc06986c66b24570c69b24f8d70696b405457c7c06984d2cbfd6ee8ce33c6fd6a7d41b037c1d21,
0x156813efc54eb79617eeaad1abceb6d3db7de75ba17df617dedd6bedd7df9ac0020333a4815a5f7fc85eebd4cebefe5eebc0168875aa2e744307d32f7014997ba872f7605efc1e5c11edc693b8e0e0f08bdd125ef60d6df065eeb6f2b39d67ee3c197bcabfaec48e6245959b9c3412f75b753ffc37e097bfc3ac569c9c5ab8cb557fce2890a612c1afe72e27144a2670298054e10bfb8a14abf481188d1bc440641c9ca3708febb48468ddedeba8457dbf17f6e51e8deb9f9f15118169c151ea16493c509e30aef1cb7a8692169b4fdbda64b83928f4f5fdf9e0afe253445681a7b722fdb9469df056f9d1e2f42e0d6e40fd783129006e01b5c80897b684431343720627f5c7a06c15feb8f7f5ee00c982c2690a29f1eae105ad6c000c185fc4a2493d1902803080e4154cff0bf49a4e17e99fa4f26252226696ac302eb91cd1e06189337ae108e0a44e252680af8d124085e3e4183dbd183bbe38e9a5ad6aaad65aaab58e5ad714c2e1a037cad96fb53b1d21,
0x6c2c1bb4226010c1b6fd0dc83e1fa27c3e8805381ebf0fd13e1f6de7ac8787d10175ff0bf5d9300b000a01016ae22c83719a1641d1e4895a72f2b9609b1d0d15741b6d5c4ea07c61590fc1de90e255727b711daf281f1b01ed1a3c8e8d868aa146c8961b4c0f1f737f2e7c2f3bd27b6672fcaacd26c379bb5327a40acd57334b52cc6acd26c379afc1d21,
0x324eeb73bb91a2aee79613cae77727bb49b4525042d8bbb1d9f7d4bb380fc74fbea476f80fc74fbea4aee917df42bf4f3430c8857e9e68603415827941bab90a8527a5a36349a921223e39490911e352478c0286a398296852f8f8275d27053d0d613f40f3de69ecb31e8763ce44fee7fc7de69ecb31e8e6cc6a3d85d361a037c1d21,
0x67073c3fc2bacd365621765736575db9dbabb98beb95deedec5ed8aef76e14e19a5c3a09362451cd145577977b4a124f0fff59a5a5ff59a673f59a433db7c747305a55ddc3977a192fd60aef4325fac36234c2830d8e0e87abf4d3b1421ad8a105216061432116c7f5e06085432217c669f8c2b23db60ddf1d148b455ccb3cf6d9cd49a509b0d81be56bb53b1d21,
0xd63d85f3137cd2dae95853a07138e7cc4e3b1de678ee05e79c5a9a1abda757b9a9b75bed181d,
0x54ba5bc40a5d2a0bcbc7d70efed8f3853e718b534347b4e61752c7b4e6179a9b75bed181d,
0x7436c74e36eb7daed981d,
0x282ed181d,
0x35545dea9728c2819ba8ce81b7ba5dc6f71de957303a7694f5a53b74ef1da7296eb29eae97b4b950389a70812d2e3b62aa6f653127a6ad67a5cac4c49884b29eaf33cc2696530cf1de271118b33cdb31adb75bed181d,
0x12278bd507ad2a4bdda85b90ce8541c13c4e33d24bd4af492ff174f539e4c33e0210ce92f867dc44e97298ba2f989df793528c7f74ed13f7a2c503a20201fb1108a338476dad465e72b5867e8f17d101027276ec3c04e52d155312f696797a8bc38109de18b4b4499fd33ffc413fdc384bbc7c027fae316e4e37bfd7784e19d3dfde3b90efc2f33fc0ee63929f3298ba2d1b558ba2b8f994f89cb99ce95ab45d18e70f8a56abe27297a2c5d571e2053433bb21754f33f76c489dafc71ce3abe03d97b9ab355bfced981d,
0xde3cb7a90c5a5f0e3e355fe71a50eb6dcf4bec4c4d22e065b82ed181d,
0xdd0db889f453fc14fb05358c1277b7090b2294dc3d53bead569d910801aab822d2e1295780bb1fe07917894c5249b0be3763f746d9ae56954bd570d5dcf4a99ee6d98d55bed181d,
0x8e7b69de12b511ed027a848e6d6e9288a2872ebda3975a57ac1097c4e11a5baca14f29da456d5594208833c2dab6d29b8cacf75ecdbe15b29867d50cedb3dcd55bed981d,
0x53a21e5bb675654f2abdf6635527b13f2ddb3ab2a7955efb31a996da9d0efb46075b31adb75bfd82ed181d,
0x3a59ee13cbc39424289e9c829084bca284f0e2f0a6020ca73de17bc4a7c99c588a62914f93298a4720853c2de1f78f50f8f0129be3c8b090b9cc2c888bfdbc7be3f9a079b6f7f3785d2f467ad45379ffd87f37258a638b17129ce617c99cf1210bc2c7253eae1638e3c3570b94daa0971382982a770226fd584a1638e1aa099c14fc616b11378114b8f0020908041167055980e4c02c79274f38b17c7be34671ca013370b1a0290099ce474bb7c78a644a6a0534e0138d158b8d2ca74242894e828e4d091388afc7175ff194294538eca2650cc53c772986789ef3a7b6e7f2d34327b2cd33dcdb31a9b75bed181d,
0x150d9fea8ecf1d8d571e1c28ecff5dbd9febb6e807fd76f8916dd594db1c28ff5aae23b3336be3f9bc2b65314e536ae67d98d55bed981d,
0xa0da740f483abd1f72fd1f72c3d0c7f5def5e122ea7863e6efdcbae252a890a428f60780894890a0074ba49d21dd80a9303d7b4bab6ca5a419e929757336cc6a4d85c174d22e05fa5a82ed181d,
0xc01b7ca636fc222dc14d4b0207db8585417253d0fc04f3b40d0ff4a9ca343fb214e00dbfb002740d2a12e005c528dbe3a42f09687f3ce1b14bd5d836ff0a21580af7da80743f7003e3c09b90f026fd426f5efc08dbf9b8b8755e60379f540be7e1cb6651371b7f001c515c228ca24f865c22acdfd335175c8ae6337fdc2232a10662b9ac200fe899becdfcca61ccc8b8a04a7c50053e8d9bfd8508c3a48003850905940521201a4a4f8fa1822b828567d675e7e27ef3b738b53732965354e85d6ad56179a9b53b1d,
0x15e14d4b05c1a3a582e0d152de715c3c2952be92e0dffc074bc333fc0be75ef80ca799fc4def313714ef3ccfe26e782521b093c371f368d26f3e1496abe65ebe715d94cf3ce268d7ad8d12f4f04b23e8f4a7f72bd6897b2253e258f60a6d82972e3b68af3cd65354fc38eae67350cf3b19e75d83bab99cd73b1d,
0x3a49d8ebe3ce9e79fb9fb1d5a6aa9db53b1d94e6aa9db53b1d17682fb59adb53b1d,
0x644f192f413f219342ec92396cc90b48813e330b9104fcc1b789ba842f9226e85d961785a8027e0314e16659181b23248813f9180d239100d2201a8b2324899413f01ca701c13e919104fe3246f1fcd29aa6f8f51e1e953417acd33dcdb31a9b53b1d,
0x1329003649d6d0329c8511d6529a7286adf7e1f213a33f0f14f27d55ef80f309bc0995e195e1e8140a7e1f239af2cbe1f79cdcd79648245e2832de2b3a614fe5b4a7e58cae514e3d96699cd73b1d,
0x36529d9608a629d2ca69d3c837983829c82393a05f322bc14c09f3f6c90413e7ec13e04fca77904f813e29c13f657c7cb3955394e3dad5339adb53b1d,
0x1,
0x1,
0x1,
0x1,
0x1,
0x1,
0x1,
0x1,
0x1,
0x1,
0x1,
0xf3627e4e52910f9b1394f90878c34bccd06e3bdccf9f1999227b5e268373b1d,
0x744a443b6887551abc1a4178bda127d44372a0b2b94dba06b40d643d329ce4ce5b6ca4f9c89fdcecc8dcda5f775993332373697ddd665ecf3fac174d06db53b1d,
0xf94a5c8438d691f2720d71afcb233cd1c8d957acb7988cc8d6cf1199189a233233965334d536172f679b6635fac373b1d,
0x58a898bdac5ed3d7453c0df68cc8b5a6e556b4d5ed2b74359a4d06bb57a1aadfe76cc0ec355bfced981d,
0x1dc4845523385b95120fabd514aef7324ae514960a196a2e76514a18a9cd1922c8e9032d8b5b09232651a02f341521106793faf4670988cba18a7ac0d194c36610648bb39b730ac01499c9b4513b31d99633a04833cd1932f346579df3aceaa99f362679e3bc4e336ae6679fe6bdf5a68355bed181d,
0x290c6abd161bbc3933b2681f697f9503f92b92653efcfe2a8a81faec2e06272c1170c222b06384e373e3d3bbce0d3f0787d2ec186b71a48c40232030235dd4eb34f014501240ba8d3f1290eb34ffb7ce697e15e429cbcd979cc60d691adfedfa285cbed6fed877b5b8fbe343003106799adc021487d4fed6faac03d2c7f0ef1f7ee9db0ef8ca4e61a32f30679926ab490126abe632dd4658b406632b562b28032bd5d316abb0655578edf2f1b38ef55bdbe63035a1edeab7b7f1b158c995a2e632a4e6c8c4f6fe3c4f1ded7b3fce6bf9c355bed981d,
0x600d0001518a014cca4a944656e22d75179bda450d635cd1ad8aa06b8d64eca511e68d6d90bd6d91448d50cbcc6ee1aad769365b99b670da2e5aed981d,
0xca6b80995b46797b95f2b68d26d6b80978ca04bd1df8dd296e94810878d123abb9a053822432c7271b62034dbccdd3df5069b75bfd82ed181d,
0xd3b8e3752bf9c2771a7c22f65048a277ca1a7f4ba0c44d1c233f9b11a7e9dec577e53bedb02e065c1b99e8caf4770209d80680aed32cf346055e0ce07ac6f6ee5dbb98ce57daed0c933473d1323473d1126e579a309b9c689a582d6bc20b777f1d8d092ca34e52672d95cb8d999e6d98d579eb4d069b75bed981d,
0xae3ce3ae385016a0153205b05505c815adcae5622f73409b24b2eb69a6d8636ab579eb4dc9cc4d56fb579ea555efa9355bed981d,
0xf324d0ccba1eeb49d4bd60c33061d0003865429ce6486543438090a4918bf30f92a1e73010c802c1eb8092c6879375a6775c141309dd6619eb30e6de86b6c0a25cdb00618882e476824ca14f51c098ee6c17485c3da43db40cac36a84c3da65dac770b0dc099b75cb6c860011c09c105eaa040442509a80bcc654bffa5442556d8039710b6c035414280b40040adb61a1c082f0010548c0061daf55014c3d416c2753755d014c33337553516cdd4ccaed1a0d22c065a82ed181d,
0xb6787fc70a17535424126409c9eaf4b42fc848250aaa87baf4094962aa49038840f6d5ab776025e925876a4b1d96decb6d55b5db74dc6576b73575787d2fda8ef36f318b190c5d5831b57a496d486dd2dca61cb35b597763ab6af52ed6a5da476731b5729339433976ace50cd5b24b2b06654f99e631d6679bdb9e72cf067d9cd679eb4d06db75bed981d,
0x6048dd79e5e1bfe61a7f8ebd48c3d7087c1c519783a2e6a2d2b07c022e45294070aecab7046e11c19bbcf18187ae5a377cd32bdc3c0a9861d05fcad05eb8caeba2b8374537455138ce56dc94f44fcae61b495d85558106195e5bfa27f688417d8b292bcc417cc306d0ac89105f5565c96381810dc12858b2d848c10b2ae5c92d955eb2e4bfcaf03dcb3cb8e13cfe5196b2b957a31f0ab2c3b22b0a0c1ca14c22acac21de4bf8c7ec463f58f604563a143b4210e1dca71843a174773cedcf8ccc1ed6b59ee6d98d623943342e0bae42e0b86db75bed981d,
0x80e2202583ab860e2ea5e11ed8801ba04f590940895d11aab9b978804897136ebbe79404c1d5aef31c0c0090a2440b02501807c501977fe9ddc24ee2460053bd8c1c2babb04f701d7af474558612dd1cdc6398c40e65e32f34f2640041d7c45eb043728b834895c0b8c4b905a24aee516060f2707920a912b3c20a862b9c1b12418984aa62b899a260ca281f83a2e0c7de0c4310e38fbb944013265c900aa079779ff17fd6ffb893208e682e5538292b1cc0079806042b830e00582b30486c73c3424f6369a7b1a0d22c065a82ed181d,
0xb0af4230b1918184cee30ec6caa09d8150555959f650a927608ec4c9cbf61464367bbfa8dd5182652287319125848f472ea1f2240a50ed50ef303efbb689897143d1756e7b47df6e822ae632ae6e3b5a87df0260dd5b06b160fabdb0efdc30652a76fb6c5d30364821e89de46e7a4cf3243055ae364cf2b84ec051b1e610136062c0269db9a32b5bac654cad9abb7cf98aa6c69aa742eb5cce7b1af522e5aed981d,
0x1,
0x4cb2291aee4d474330d929c715b7cc61c9195799a61997991a795b824d56ff608355bfd82ed181d,
0x62203209788225e59724c3d56aad92645053795c839378dd74618a50574408f5a1db5eae94a61a9543d2891655a987a55e52e976ab572ad6b36cd9b4d86db75bfced981d,
0x64a42831eadd5b77b425832f33b5cb5399cb5375a3394cb129a52a4355bed981d,
0xe42862e360e3cc60e371b171ea38be759e5679336ac6c177cf33ecf1af5268355bed181d,
0x742432f358e6319125c4f59372196b81bcc55e6faaf4355bfced981d,
0x5065404c406498f2405e0d0032772c86125864e42c74af250008d2492c863c9272713c9d12592c2430c9e664d8926498daa66d98d7f3e6fad4fa8355bfced981d,
0x80f940a64625101bc9292e05fa993252465bc957817a27e2b95781764db4c9eadffb2fcda03cd0303ed006d806db29b5728dfd94fda37e6da899507d5c9a96ded50202dac940346dea9292c53ff332742dbe486a026655e62dbf45e3d72584034824b81a2f203272a832797d6c24297e35ccde0af0345fbbc80831324e452fc0f23002c6260224c75207cd936105e60248c6251283f1d9234c9b1246312c944ae71204e24e892b6899b7ecfc6d89ff67797f2cface2526664edaa67356f6530b86db53b1d,
0x325ed1835513131abdbc5196266828d8c89133ecfb16c265767fc3af49267458c8912261c391c2bc9323e551f2c891c951c8a4317ff96cecbffce4c8c67e5d5717238dc5ab2513e05f65ff52f39c79a3364af4171bade353556f35cf736cc6abd8d268373b1d,
0xeeb2578dbae0ac93d6054992497b735eaab37735e9e268373a8d268373b1d,
0x1309066d5c2570202b86d1f72182575e97a4197a3ed8c9badc3f8122815c1f4c58486d98a6e6226047dc8b995dc496dd0c0833f7e5eae29bfaa46161ea3593ea90c58b03463205581a5cc98505d0b895c96380146b135ee5708bd3005f2af6c7d58643119b0155eb02f7cb63e57eb93fdc81f0c903e14c0c3571585585a3ab27c15ff164ba4ff164a158ccd1db54ce6a510b86db53b1d,
0xa48280c4b8692900a4313920a14c31305c07182ba606e38942dc7cecbd860bb9aaf65c0428e3c5c04490c83425dc44be2ce265e632dc7073194e3000b050152e3cd52e39501512a71cac00aff2915fe15ff512b61cad0329048006008ce632944a332e3814dc160547816633ce3cc439b8a71caf16b281f9c32bf3fcf75a297dcf0f08fc2412b9050ab8cc1a21931360e24007365481c46ac00caa4c971d005619582c1603964b8e03089388d5c7258dd7387182b2be6db9710005006312b96301030894971496068c62603040f7205c05c57205ec0530dc6062c126e5f95bfcfe6ad8b2b167354e7b2b94b34cfbd94fac373b1d,
0xe963591c3f99a12795c40b95499582985b7851b2572207b19303b8520172135c4e3902ae360aa038469800f74289b198051c72b8d05262ae36e3e18f827e93fb8f929f3be6b99c3e6c558f65ee6b3d8d268373b1d,
0xc090316321f74fb24cad181cad80a813c31400b432ba305860910881821e2ef9757c1a2c646105fcd8c0f50298219249eb6192f9b1f59370aca9822a4a2e4b0930417f2c085ff362c64fcd802b0a0f00d1864e63c2ac415ab18f982c7d0658fd058fd4e0ba9a4729a61eeb3cf679b6635fac174d06db53b1d,
0x2147cf814cc8be037ed88164fca8a93349faf4646ac6c52507cfec2797ac464dbc95e61610b458d8d0499073d2292a5ee4af300a317ee85ebf522105636c685fbc97cd09f30ce426c6268cdab99f7b7ac373b1d,
0x101bc01026510f984332f34072847a032f95671394c23ef111f89a026c6bcdb649f969a193dee6cda68373b1d,
0x3d6d29f09d4653753afe6081800aea752ce910cf4d383f1c88773e92a5852606c167944feb2d6c3341d6f48b378a599417882f10be5eef3388cc8dcda50f75ce4d11991b9b4ac2f35ef6dd510b869b53b75ef6dd510b869b53b1d,
0x39194f5b4888702bc8ef4bc9a2a4e59148d723b3c5272476d1c6877a50ecf1a3f9e8ff2798c8ec6dd3432943b528a7d9b7b7ac373b1d,
0x2031981aa8cd159748c465ca6589656272b954b48c5972a8989ca9eecbd6e13c775ecbd9e763e3650275ecbdd96bd97b3cdb31af7b14ebd97b3cdb31af7b7ac373b1d,
0xb7a5162ff85018142af1470added31edd2d7547bdc29d4c616eb3cdeeba2575e2a07a17bdc2b7b3cc1ca3b9a0f8800f4b32ea5575bdf3730b07aa7ac2945794a01e950ab0fd2b076f4eba560edee16e80813cc826de96451f3a945eaeb3c51ba04fbdc4b87e41d45e97961e85625ccaef683bc7ca2b0f42b12e6271b1228fe16337dfed9ec79463399c6587e16c614a2b2fc51fa8e32c3cc6e14561e8528932e0169551c6a8e171b730a4c09e314451f5c597e75ec7ae5d55652158845177bd6d8a290bd8f922cd2b2ab309dce791686e6d2a16b34ccbd9e6d98d5baeadd530b869b53b1d,
0x202519174513cc29cbf65d3d588181c5b26064a06025654f08817a04e35fc635fdbe29a3853aaf5d50b3c200313950802035c6b42018572c4e150a43ca3580a01ad0835a24806bc189a1e4e50213c77892cf2261f7f3ef84f1da2489c88b1284451ac8a822435e156007284e731244581ec9bc7b587ed02c84c15c27bed647be14487b26f89c28cbd2f3e2bbde886e5ea3dc4acbdd3f4d7f0a25e3e1c48643dac0f535e336ee67edfe16b7b77338033b94482b4ab97c7ad1846e5f62e1958feeb6ee27853f678fd00d9b1758ff0b62eb1fefa4dff7985877dcbc3dfe6b74b135cb2590efb97c87877dd6f17921f44fe644ddbb44fa06e6f2c90e7563721d23d979ebaaf1d4eb21f65e43dd4ea81849ee36451123c24cfe5926eeef61dddd5df11e36aefaa3f689f222517778cff3f54903557f72856b7557f7285577f45e9ddc4df478dbbbd53e081051e8d5145f0a321fa2d6f51ccb478562ca42fb7d090f192cdd52b13993ae56e52a0255d68a1304cead1b7026c489b48034ae173c279926a29168a09e31954ae5ecdbd94fac373b1d,
0x5e2d1a76e5b9c97a23e4708dcd1446e421148a13cba355f13af85c3fbc727284e2115e3c9ffc2e1f8062884c09915e212044298d102747e35544c41efc7c309e33c60747e354203d0144f1ccee589b213a2c2fc7a30289e3757ca278f91fa4ed8a23c65db1040103e21ef85a374dad867a5f8d5164423baf65ecf36cdbdf33a6199d6257026b9945cdbdd96bd97b6cdbd94fac373b1d,
0x57aeba5757eb6556c6eb1ae9e843e64ae677633b17a10c463015faf44d3cbdd844d88466f68c32b2f68e34a443e562008899598997ec7dd52f754bb0ccbe837749a130c888cfe365509617fdf6085231844475c2e3290158633a485c286645f80578fb47098113463f73f9058c65e66a0caf3bbb6ac6c6a60cc3de664d069b53b1d,
0x3113a20e448ea186de9d082107e391539c213fc50e44c1ad337e010cb830253c8732cbc8606f2e09e7af4f131b0da7a1228eb0988ba04eebc5fee7b1bc185e648f03c2f324609c26dc59127205c35c59c0f193d3ad7550808e1621c4ab85887123828881a47044c41ce00d55060341c090744c49e88aaac9c5ec2fc109ece296a98b4b94fcf4b08ab099e395986eb0090326e8d6746b099e09d5026f4e41f87be09e1bfc328e61bf4fe1330058eec2458313c7782c3870872e1f4f4a1e38458570f90663f11302fc287933d060ee83076631d9a68326744c99d49ec4fde7f2cf3f95b9fcba9ab0272ce9ebbd4d53bcd73268373b1d,
0x128f0baf51d6ea51ea197c3a971e2aa232cea45457e0fba3e32e15d16658cb6a197d561aa65e15166d9454383e01ac3f2161fa8c2b6e587ea30af4ba5d87f61fc8fb3b1f4751adbb67ab7ecef8f567f1e4fe93dd334d5342c2b42c2457208bbce44fee785784a39a18cae552b965334d53af65ecf36cdbdb754fac373b1d,
0x15e14c100e4fcb9e687d0c52b1e4c058a945229c06ed70008d7046ba0870056374961502717963c14752c405090d501aa1dfc255f0f7daa7804e75485e42820a58e08151220593b6ebc006240f5008252c150d2ac50a0963414a85041004e356359357b701026f6e33b4ca800d2c490120a2500192fa7397f4eb100620709d1f5e2c4a747c887d897e8fd84ac218cc2f547747f0bd1f98e7dfabf47fd1f1f7007d80fa72072ec2802d7632c60b8c4d3cdd233309e1bc1256c98eb5c72e082b18eb04c16214dcc2797a2982882baac58c11cb82611cf61ffc46ba2303ac5303aaf055d67943d1d5e978b022142395c230acba7abacf4861403d88755e78ffa39a54232b4fcb5f426570a6138f11cf8a97fd90f19cf88e3faa59c7a4c7801cd2fe6069531e01f304f19cbace2c6728dfc68dffdd31f46ffef21e346ffef207303823affb3881ffdd03ab7d8d881bfbd9bea06b1396fec16cb82ff5fdfa72ccfd636c6e6aacf99cd559eea05f7b89298675d530b86db53b1d,
0x4caebe132898592eeab4ff663577c6ba2591d607dd7abad9708ef56eec504889dc27bb02387e0343840f02912c2141504282a0a2c4481506393fc490a393fa8b120c217654f57d469957e24abf8df8d4eaca7bb6109d5fab775b3d5f0757eef650e06918ff263fc427743df0a5ba150f77c3d5f4e458d7f81ac090bddec0d6d9d94113f56610899130a44db3b285830ead0a87ab427496779e79fb9fd9cddabbd4d1d8f3cf3f739bb577a9a0ba7b268373b1d,
0x18a7a8a5e2b7ba10d455bc82b711297a9056e227a52f441a222aaadd7ae8adc0085e00de84312aa1156e004330f2904c43aaca7d2e53d9296035e7aea7806a38b80c4b097baf18dc5bd407a55e12d79e825e7ba9fa5795ca5d72f04bc03a806e70dd457554792303d3d313d10ccd5bb977970d5bb977901557442e8860a21f7f8381c1e0e0f5795ed0e93f225ed0f839b661fb606878500c3d0ee5837fd8bc01874343d77dcb0136d08c5f957a22d2ff32ff0ab17f07a3ab27fc4b962f606efe162f7adc94b0da7b2bda32171e94371d78b7245d6f221887c241e641d44a2308aaee015c18027c187d39bbdba11f296a90f421c85088feabae232987a9061ea11ef4a3f302cc35223ee849ddde4989af38ed3d96699e0b9a69ecb34cf73a68355bed981d,
0xf07aac911579e174a0b17b08897822f4d6f8a5158f431f9bb5beeb0a4110c6d6f2cacc25065c9792c1332e4bc9662e31e4bc96d6f9899bd14822427a889d429f59fccdd8a88c3e6e3198bc9692f25bd509045113af8bfc591cc26532b012c8fe6f09f37d2b0718cdd81b880ab723a977118cc3755ee0c1e873152374c3a2f1471b88c7c0c5f868ba9694c331e8b8c714a5f9bb0798fcdc714b59e6f847550d6f9972c6b7b07229114a2eb75b92389e84a297b8288aacba5c50f509f1707adc52b5bc1318ea97289eb7048b0ea031ac9fdfdc3a805cb2bad96e5d6c9c5fb23ac0701c578bee2f905e717d7b80064c6502b31a0300c9ae9adf8c80f8a7aa57d77f03ec1d448b2f376b799203e65c86060f59e132407b07215880f997216485c18560e452cfcc6b2c6a281731648add5df804644c65589ed4728f9ea27f8c4d658c39ff4ab8c399108114f1f77f58dca00553d31046ecad5beca4ff8327f5d457edc5f6ebf6e2fd5b6ec1154580870c15c43030cab755bdaf8be8502ea11124af57030e0dd56eea11ca9090a2ab7222b8118ae0b8b9418444497286550806040a0340234171080ad2e840311e284fee1f880a60240214c02b93fd500e73fc4259cfbd09673fc1af101f7de848caa9123178af3754897518bb568bc4423a932b5bccb1132e8b997aa86030b579bd032d06b7d098f304306ef30430158ee638ef13cf7fb42b9bcde21060ceb45e2f8c7036a650a60d86e4c745038318d88636218dea6360e2b0402102282383832624f088f1450449311a145b9443198da909718983a29880801544c4b90000c60300100298318c870780851b2031cc631ce3e06c1de3b3279141de3b327a816466e7164632bbb34fdde67b9b675ccd869b75bed181d,
0x7b263357e4f8bc1360d6396cd5f4aaa2813ff7a5e07954f4d110613c8abaaaaf647fbf020dd7a10f432e32ef5546ed16e09047180bfd817fb02c6e657443119572ab9b5da257442e57b216a51c7dfa57e0f582f8a5146c08cb7446c08cbb53c3744b99a3757adca2557f988ddd5abb8d9749d82f8a6c68d1b6ce69af77e794afc446c411b114ae249c25d51230b67108899568891bb1d132ad11237788c29de048c3d51230b60471d95eee04689bb69b273c377884b5d3ce212a4f0b86bc7f9d7a8de13d0b23784f6cdb342e39ab99836055bfd82ed181d,
0x7e5a93d54548c35b7b8f4bdb9a1adb5c3ccc35b67cff0a79bd7b4133a923d6de1773dcddadeeda4d86db75bfced981d,
0x98794a9177536ae8a75de8fa6f5d5371afd4da94ddef4c361576e8a24c94f465a8d92966580ea364aedd5475dca4ae48a728ca01ea60380d404f3791cd9475e691b5917491b2e4e456a913201d7709e805236591b25775d81e4f311763f2229e49e763cc85291729979b220199733bb26660cfddbd667cc4d069b55bed181d,
0x1ac3b7e62feea11fe77e41e49ba24dd44fe7ee9e82717a5ba89a56aead2f53d0488757abcb504ba88794164a954b03ea90c9146615fd4f2b9d649eaf2c904e83c9324c3ca88a5549d5e8cb8bd4aa55356eadad5296af894b5d49d643d5944bce4be6a4eaf429ba52d96979212f0ca64a94ae4c4e8f2bfc72822078dc3c71fa4dd4eb78a5bcd2dd6adf26adaa6ada56a452dc38f92471fbc41752b7a94a8975a93ac4ab6a32806ad95b814a14e57f825d43453c9a68812992b3c4d8680ab65a82ed181d,
0xe962903d3c623e452a7da83e5db399f107648babd288af8c57b7e2756c912013e4fb6eb741053b9bd42675ccd9b4d869b55bfced981d,
0x20582f57678c71dadc71ae271b2c6a6b29a779d664d06db75bed181d,
0x5b1df3f5c602f3544e87460755bed181d,
0xb949016c9c9aa7dfd4eeea414cb95fcd75e64a0af9fcd773324c4900c099799ddc09e43330ddcc75b6de49b0b82e9b0d36ab65aed981d,
0xca483f10c0107fa403494a6319ffbd7e51e02d553d4e561a8a58e628c932d4dcf5607bcf36a6a392d64af19205923ca0bcb26f36bcc65417905bc92649966dadbe64175523ab75e6ea82f0e35e26c34e302adcefe02ff3a7677f00b80ab6fa5a82ed181d,
0xd938556b0cc0b64e144528f339105ad71d7da65dae5605c9b83de67b9b66dccd869b75bed181d,
0x3cc756e81981d,
0x47df987126ec17b0c38ce5e58c3e9101712d8c12bb1bb6b898e02b0ecc4a5653662746ff8accb1c95d861e60a4a829d6ea71b0ba9c7054e96834055bfc82ed181d,
0x3d6cc791635b4acaacc4d472ceb6894ac4a5626b0a3986b751d2ac0e00a060858bc9d7df2d489bc42e69c215d60adf11f3af947f600545a806e0a8060057015b80627030dc856d72a020655a3cae2703044b0216006044803162c7c6037085e5ab13c6781d402dbe5896064f36b53bb267761ee85ebd97b9ad721705c355bed181d,
0x18030ffe593f19951275cac1428c655120561b9c170d0cff2615225b8d732cd336f6859b7733c7ff1fb8f12dc6b996699b7b42cdbb9c1661ba0aed3add7e33ad66999e6d9b34dbad069b75bed981d,
0xdfb8445b1d2c6a2ee798ea69a2a12d686e79ac9cf108eb696e0106c0ab65b82ed181d,
0x34270b30b4870439cb67d4a5381a950df5b318c6e7635373b15adfa45d8d148bb5bf76202ada2d97737ed14d30d68f62dcd1ec7737e9167345dcee3c1dc278ecc9e7ce2d82fa9be759a6679b675ccd869b75bed181d,
0x1,
0x1,
0x1,
0x1,
0x53b1d,
0x4695b4d26cb53b1d,
0x1,
0x1,
0x1,
0x1,
0x79809eada6c32f3d4cabcf526ab7f93b1d,
0x1,
0x1,
0x7993204fdd79acb5c13f99189a04f56d355bfc9d8eba6bd4d56ff2763bf5a6ab7f93b1d,
0x33dad74d79eacd06eb53b1d,
0x1,
0x1,
0x1,
0x1,
0x1,
0x1,
0x3a313e636e274d4ee274d26a755a1dfa93607fbda1d,
0x1d035794ed5872654d3281362766d032df2fd405da1d,
0x2349da77d9cd679ea1d26cb5da1d,
0x1,
0x535a74695a4d0ecb7d405da1d,
0x11acae80174ae06180c5b6ab3f720a4fb916fe30fc37f9aae3fd942f130a7387c5b3ce269b7138f54f34ed5af24d96956051af58edcc05da1d,
0x585e46a9deb5f356baab7f807fbda1d,
0xde55a9d26cb5da1d,
0x428f36dd7799b673542c1a794ed3b26cb5da1d,
0x7044ac7ef7517aab90d2afbd4abcceeaaef2e42b1d4acef6773fbf1758f81c28bee5ddbc14bdb2abd6bb6b66d6f2f72eec01a303db58fed3c9e7977a5e867fb549e5eeb4bc2914bb44a5d4a5a293c7a712d98ef37a7cfc1414e87eedf308858470f9d4f67ce1bed5ce1d59e16f9e7b42c5b03fdeda2e055bfded981d,
0xb63b63f7df0aa485797d2d0d631ad0452c0ef2f60e6c9f7c95f5e137d7ec72ac06aaafbd5973deea1fd62e54b43acce76017d49d805fac52b66cd2ac9ce9782cd2764f6f3bdeb2d8194adb48b0b3c217bdeb0878acff294878acff7574b32ed9ea97fb4bb0b29eedbfec2edbfe76cf7435b7dcf017fb9e61c67787d78eca5a1a05b76da1987a57955d0cc352d252769b6b6d00c6ec79d93de556635d7788eedab90bdce1ab34ccf36cc6b5ccda2c055bfded181d,
0x19f7cb7fbf81bc94b5dd2fa48e45220dec5cbaf38b9dbeb23edd2f6f92e56a78b568fb6333eaace7cb4346c9f473438065adda5be96b72f4f336f89b7ced181d,
0x733d8e95a5ec72eec72cdb1cbf8b95edeafc55294a852a8a3829514beced534aa552873168b8ac459a22cd10862dc7f76b8ffec5c52fa25e02ff08ccc16a7d3741786e5b50b205f67e2eb6cccb4a61bcaa5678bbd9797a0b5e9e0ecae361b7ced981d,
0x3a5ec48d79b37b5dfae57b77a9795dbdaae576f40309ae896f6954adea96a8f9595d5e11b94494953daee97c37aa5dc5cd75c78f6a252ee37ae3c352f86b8de876e77bdeb7a23d95d0e11aed44baddfe9fce5edfe4ff9bbe4cfb53d05f5e52b814e0651f1c940ea2aeb10a4c251aa2888dc40ea345b89ee51c0d0328e069ef54de94620ef6f4fd3ddc21d50a7a7fb8b961f6a9d929e6e2bff45ec8562736e1a2b088bb1311e3815c26106a271f4b311f5d96ded740bde8165af1f329584edeae72f563c71f4b36de195bf11fbb12b2cbb176717007f1f6f1c95dabf3278f3d52d5e78e5ef6af3c7bc72f7b57966d8dd1f4f1f8b992cbb5b664c244d8faebef88e61b57377c5a6f1cddf18902706171e01a0397187f0b3fafe03984bb125c059df999b6cefcef5bdaaf7b8976c37d856fad5c3b22713fafe3bfc07fd131dfe03ffb5f13d84bd3c45e1c287f8444f9c0e1616bcec7cb894456db8ecc4b995e28b7089c612e25657148928898bdef1589bdca5ca26f5dbbddc22c2b66f5712b088b32d9dea95894adef637aa5ef68b8b70b39494c50ec4928277ac424959425c4e79c5999ad82789cf38b334350bb5585e6add859b75bfded181d,
0x671c8a45ea787e0a144cff89e8f818ffbdfc206e2a2f3e2078970c45c4500981ab48ba11a4a78669448c7ee1f8681af784a107967c175168b9970b52c91ea7f356ef56b77f82e5ecceb3e3852d29542611255a6861111a508d2e2a785e2e636e08b45229ccca55034d0c4b87bea138781a13867ee2671c3f77a0e1fbbce0e5bbd033b7f39c4d1471239ab77a271335eef6c6af9177db49a4d5f22e270226250b4cc34a24bdc217b971dbf3f77de2ea17bcc2e3f5c3ef72f7ce2e2f7bb38713be9468c4f6357f8b4a5ef0e27978b9d8bdfe2bc5ee5ef487db7c7c65296e9f8ddd397b9fb54f1101d10f7013c1456ce2e9ce25c447c091044e7c0871101b0be2bcb5e172b5e08a59e32c95c2e95e14a99e30bc7852a23f122b6989444ad9413c744016747098bffcbda3e096c2756aa68f832bd9f1c0478f806197bdbfc2fe5d2ff27cb453c7c2b4c8a892d302073c44186d8acf812607443c025bb856cb7412ce15907888e5e483add58a0cbdc9db7df2197db541f6612b5609e108b3fa2311c225ddd7a7823e0a5a623141189e2a38980ee1223457011f0500502c78be611a85022851189990912f30dea3892cd07000f5ff16783d79928961ebccff197fd4732587ae5809f1c9d2bcdf11cb205ac029656164147d77712bb617c9fa2f8b8f88d1f0a25b8685b57bb3865c85b57e14b9c9fa3c5bb2b415b3b672072c76ce2cf0ed8b15b33d13d7f94425be0174659f3a2ad2c25fbb813e793bb5dbc9c4bf770276be3b6f2bbcfdbfbdb047689c6f69ef9bec4b66ce2ea09160471c9e4f138e4e9262e26fc0a5438e57e03862f53e6607f9bbfef95f817f7ff701c444d5f27fdc0889ab89a5b5722b0d5c44d5a96a3a5b56a5b56586aeb2d5d60462311eb1414a850b0d59ab9ee57477e51ddeb2095de59c55904582502a5b481154a52955a508fbbc47ddc02962351d8fd4b7faffea34aedeef51dae9c2374e12b0e9ca715baaef5132f2c8a7f6a3ef88b17daf995448cf514b7e7de1151511f7bbbf4791a528f458bf1a8fc72dea374e74ef1e2f080940349ca90aaaa4e0c997775c06976f17a72174e38af4fb901c54c229d122e2be2e60c2104efddd4b5502a65316d6da0512d68b29da0656d403e00e8c0b65af9394f390361b9e8cc85000ec00825ba7450c631e2539b9e9c197b8b5e80e36bd1daa531083ef6cf4076d2c070234388031d5388031e5746d80653e653e5e11620971645882502d929d802253a029445b04ca8805b6764ae1d198e888b0dc66c18d601ad1144380d047c62e8d15565624422423d3887a762ece6b898810ddaa61efb39a9361b02fced181d,
0x7c787e36c1e880f6a838265bf85e3c9f87da24e732ed9c23c2b906880c592e769afa06b0ae6aaf8e1416170c66e1fa70ce424e5e5fb2f2fbd832852aae4c1ae5c312f16329557298d72e19cb87cfdda8bc53bddc2e3ea25e384af0a070c765226004f8b16f07a03c7c421f0462f8bc60380f7da89e8fc7a36d44ede1d9e36cf803dbed4491423fc27800089edbe2c511120d53d9e32de12844ef176c275e789f54acd14478ae2b34511e2b168a636252e9422134b116e868744884dcacf3d41b7ced46bd41b7ced981d,
0x5dadaaadbc0378f74f179a3f4bd3976f16da51385874aa5c52f6967b4be1dae2bca5fca0a1a8789414350e94e4fb0f0f1f4e142ded2e73e1c1973395cb86c339de20e78a4ee912e5c3eeaf5e671de3c20f41f094a78f0839125143fa500f2aa94ac0f7cf0a83e91e449f6037752416f9a9581e4428f8a7c0377523bb21d63e17e4758a03aaae75aa7623e9294c6fd903b31bf649e11a5b27981ce13d095420065bed6efaaf49593e94384dd70372abdf5a6836fa5bed981d,
0x20d54a511a5acc0fd83ab34ae1dbda23a974aede07223835b06be73b176fad8e5166076da5b6c0d3d2981e7a9ef3d81b653d76267fb0e650e567e003fc300f9c84f6e979c4aca1c02704412ab2928474bd57640e55fa5894edb15cdb04e97bf53dc8e1afd8f17a5dc3b64aacf194c562a7b91d2b2b44475628edb142c1b1c05c32f7b79ef67f927234846933742d0410b6382fdc16c85b176493af3cff3afcebcf3fdb109cd8ff213626bdfde0761cc039f552b212b29572e9511e5cf80a670521c52e2a72a140ec476ca839f4e1ef444a70047c95559411c29708730bead9d87226952b9576e948bc7e3e690e7802e88e2f4f2f5561747f34a04a5d2816c6f1d4b094eaa089c198b4b765a7688ad0dc35c22087a7628cde9d8a79dbc3b784ae55c167b9b675c35ae5e66c36fa5bed181d,
0x12e374bb3b0bed42a132ca28aea232fd9c4cbbd7f3743bd865b8665d7754570b6857f543daa115bb1eb28d5b28d7172170a85ed210a519ec2b6ae3d7ed21dbebf21ca07322a9b9d7382f79ee7cd7ec27ca2b908ae67e79b02fd31789b0def693b2ed162a937b22c396aebb54eb3ccfab59e6635fad4fa8379b02fced981d,
0x2bd80bbfb028893effa7a02f00098200402896818096836700fe636c07dbe31b48e00530428061030b025a14c6ffb0a5ce18fb7c06568279e5e2c80cec2ab2856905d23392835eac1af2e8a50852c887a87966c1f79d859ace91593ed42f452f2f7042f5b89bfe171eff48cb3b33b02f70bb1bf7cfeb7e1734e170b9d99ec56887c470140a4470d797214f5e7447426c2915c338127ae836761630f0e7bcd25934e7ba4a0d885fc99fe2a61d8d92d422e28659d40180b997f4c1f9c84645384f415042085ca942e0bcb19e367b47db3e1657b5a3eb812a52ef01dec31bf6cdf76b73804977cbdf163e954af4528e882578078989042770f92382f17025425405e6e716effc777ff454af9d1188f7fbb3e14d2cf077b6d3fa3c552fc3d79ba62f970022953ed1f7f1fcf87c2ccd774fdc0c58ba562aa5d3f7f54a59c52c80e9768fb4ef4bfbe9e2d5b52fa5fdacf6f63b7b3fdf6b67b6fd1f6fefa575ffdc1e9f27fb4f3ff3dfd85890f0046c245367b7b221fede17f6c27e284f132f8c43d21f5ee2385ea9f34022a5f3c5a97c4fcd0e16520b2b283b026402627e78b1246a78ac50d762af3e5164d47e0cb84ff7f9fee13f1fa8886fc13c0b1c41542cf8fc2e8e7970465c23c388483413b70a8585911e0a6716447882b2822c94822cdb3b78b2760854e0cb8adaa7d51027803097d2151df8511f1c28806e1c46425c49cff889026aa39e09116451e309a850a8a21bff8993c6aac9c2a4a3fb1420cb8b550aebc250aebd65fef019a9ff660c8a64f9398c9db3b27330a2952a1d88b536da954e9489da65b450341bf983384cce9e50bd9dacff2714ecfeac6b07359f7f719ffeb27c9ffbc9b266efccc23673cf8529e5b3835b3fd3fb3da5b658af296d9f19fa5a84d8cfd2bb4cf37e33f59f62ccf37d452db41544714be6f2c82a8ce16542a291d761c4279e0ed4af7f9bd09c3b04e1ad44782788fd911d631db658c47b68ece7654e5700f901f073e6f477a3bc3a72e0eea1e09db10ded886f9e657011d76b67607758ba6607533fd0d2f17804bd44500467bb295d98b9d3c859d3d410b95c65f768cbf4257febc02b5ddb8bc063f097a87978c7ff2fd2af40a9718ffe5f14a34b034a02a5fe21dedc18a283b83c4a9d1f05c00ef6aab34c9f3a291203aab21d3f18af76a2aaf196790acf5560acfece373ece6bf41ed9b4d868b605f8f85b02fced981d,
0x35411f889154655596e5c0d9c64852223fec8719447f23e90945008fdc78a156fdaadf8ab65d11f8e5dbdbb36dd9ecbb2d3f41d969fb642b2322cd042421cf647341db3bb25cbc56f8507634ffedeec17d417c5e2e3dd06b6a1eef8775dbc5b7bbedaefb4760feeafbda3fbb15f484ff151d904ff13ad06b7ebef78f03b6b6e7506317c18c5f9b796fd467f5f176f6f0a55e3e14a870dba5499f10a1ff867b8be3dd50f9e10ae36e30d9ea1fffaa1fc408ee8a5dde4bfb11f3fe84ff452f9f777a0b35f19f377cb1d2df43f522bea8e963c2b0f6158a7dd78b073e5e20fc13eefc613ff8583fba3162a26410c98b178fba85040deec764506132ec1fdd0eccbb07997776060bf396f58f27ddfc827ddcb7ff3078ea8b6f1f5a9d9f921dbd9dd32021123c3b147aa810ade2214fab64b3d7ebd8122152b78fc2950a4d14110405e3d9c0736412b2c542e427b7e7851ede1b018b8a95808f3853ca16f365e590a2991958b3ce2f6dcf4c8cac59e717b6ce6a530b8680ab7f93b1d,
0x481fdd48bac8fad3f520628ce9133f00a595a67d4b2b677e1fdcf004c56428c237ec2e98d99d58e7f79811dc25d6403388df99f4838fca847f6237328141d4a4194503b847ac7f2d0f96dc59595e696278324121c7261228386448a64e037165c9807e393bc4d7dc327c999717c4ccb73063276596c38dde6452fd29bbcc8a5f6152bcb70ebbec2335df72d35fd77a6bf6c56dbdef2dbde01f8e001028de297c806bc84e890b5509a141384c1384cbb394388f30026be0223a6bf854111d0784294bf481a89d90bf4c58550d0a5d9d9cbdccf8abcb3d0adcf4b611d7b99f157967a03e4023fb6501f2011fcc3d077630ea5b162adaa8194a2ddc7f20f5915711a5f4ec314ba4c579be6297498a52ce7ccf37e73f4b79fe180fa960cf7da68a679bfe9c1bbfcdf456999e6f06f37971a7c52b919d80b97ae2399e2ede21719f5c285ef059f940651f40c5d9c7101e15eb8ec7f5e20f71d8ffc5c0cef0e0f0a8d8ff027dc1e1fac1e10f72def167e49eae20f5bde59f8022a49337bf08ede0002cfdbdf00edc88edf63fc0f2d776eed2d7edbb73b6cefed897c75f2d60201f22cad2fff4e17bc4f0c99c08702d6bc52fc0bd1461f84c1949fa00fe892bd14a5987b66e7e7bb73c29b9f3d31b9f69fea5fa00d4aa5f0dcdc5cd2c561456e1114a9b844b8b845b9d966a5782580241ccb628f03b2b335dfeaadc06e0ddfc4a35dee2cbc38d7795bab656e23a87e1584947128dce25024a5c852e2d2e04ec4848c3f1095503296940601a924a280c0306120ef07182866bda5ca8e4edc0b80ba8764f0cc9fd40705b8b870ad9596828b3e6b9ab0d5bdab656789a0dbe96e751a4d06df4b73b1d,
0x16e901c0d5dc9de3af7d3809133b3bc03524b9badbc72710ca7943fae7689ed5ced11884b9308a564c248a209c180457a45b448a89e027088e38b48255bd72bdc3882716e4f2f57727b8b8c9c54888a461e0c9848a89c2404e122444f68ae4f4827064f3de4fdb04c624505bf04c43a63c263124310915ba251c5e2adc8e212705d0998f098f115b9031e212e1c531183911d907751a223d8484674cc2ccf1995e529e193d333978b3a5a5e0b2bcc40d992ca94f6e552f6951094f4809202317d5b187eb498ad94b4b38a291641a7b33a554bd6c39d77de79dc53d7d48a2e3b08a25c76529e6276d9bfb1feadde6a53cc4303b844ac98314a8a60c99aefdc5c0856d9308c5c9c538a264f8785024e38449ef1a2e12fa1d4debbdc2a6c2694fb87009a52d193ce37a89d7a89ffa89c221de3d8adef44738236d30ba5b30b8a94823ed44f1198110e19e0b3fee6447f92a11088462233fda672b9988f2da2792eda89e4bd2a2792eadc8327f69ec8692fccfe18a940ac08cc18844f3fda5e9dfa4a2fce52a7795b88d4bcbb4a80add9027f7eeadf8d2b25271e3f9cbff3c4329f3349c672914d22ef22e08d58b838b86177b4cce92fc19593fb697fe0e71ed9c5d65e1c194b745d08adf888f2dab662c4f6bbf0396bc0f9dfd2d2d6f9fd9aeabe5ffaae7495f55e8af2c3f71c056cd9fdb8a23b56112944953c53da5cd7e2d4f10716b9158783f24ffe0feade62e6cf6cea912223175e997a2fec103861165b081d3c1d132dcf0765b5ef6cb78445eca55ed2e473911a87e509350239e19310ad9e8211b3d268173fc5e0ff8b09e29272df51b3c1342d9cd9ed9efda142693438a32f45f845124d9e8001e8201f78cef9880609326593393b0f66632758cef6aa21cf2659c0b0cba873d9ace22b649dc56dc0956fc2881d91c9f55b32e2ab6118ac865c258ac8adef65423693e889a6444611b4a87634c8c87f11f6f57bf8ad933faf7bb2f4f67b9d833d9125f5bf76de7089497d6fddb79c379a279125bb643d3d5eb6a273ea273c84533f92e89f85e623b909c4628134f6f20980740a3d024a8be80279ec453dcf6f379a90ed5b3da16d1411125c299efa96d457988ee702e9969062cc0f158333a2a584b72d20c59088c5c9801fc07fb952644570d230414b22a7eca6027b9118acefd7f8083ff82e3104572d20d1108d147b11b4c9616f2cab02bd97da6fdda65942b5102b9656968f4d37ecb34525d1496c40af38d2593495b37640e4c3818c18092c98541842184125c11f96661861214f497e70b330c25d23b2392b723b2a2fd8e6fd8e72a391c423b661b8b092d25f0adb6711c9db5e20ff4e738a73dc544e6755b285cb8a56ea985c45903c446b30ab1fdf99718d7bccb8c55a1332e31277f997da7c6211ac1884769fc8e31984592e110aa6019101b25e7925fe8a2f4f0304711794a5d02a141890926482758bcfef48edd642b60fa552dc9911f9653bee4c88ff02f69482fbe78a5428bd8023119e5e219c00b94bfafe2733d855705284aae67f009ccf8012a923b6cf5f08857915804ac84a2a233288c4ab5f8404056d4781cf160c97915c3c655007090748ecc8e21ca870241c79ff8943f5e50e95e5002adc88156c7242ada8ab702f2adc0f4c04156fd3035331e2bc2b7e974c0f48e54b31d2c0eccc4720104c6adc09c8c5f202ca59e6256c23ab69ce3188c6b5d11d3f629f58680bf4b73b1d,
0x150a27dc897b4ad5de4dda7de4d9348e46272722bd76085e844884c8e97ff93017fc9b3be5bc2362ab7f3faf54450c3e2357461ff6ff2d5ea8f6aeb78bb4465ebc5da232ce56d241d6dfc37c75f18795bff6ff52fc57d95762becab5fe92a5d206489895c578cc57fd28768868c8f6d5032c4f9f18ed68d5453478364cd0ea51d7d2aed71a1c75f788ce0d8218b4395b42e87101195bd0f445c3aff60ebf11957e0104611e7152b364c78834473159b3e39912dca8ab4b2b1467db67e513c6daa311ea7888ec53e3508dca765e311bc57ad9d87d882eeccfb1f653da638aae2a93067d2fbe6149f73c2561c4b494b15c07d846897ae2da2170717442ef0e1c1ac3db7d2f3b549e705349799debdd45d9cd5b6677b0ff9b6e2b3bf8baee978e1332dd7a318bc9d878a2f7daddfaf78b32221d6efd7b119378e7c706161dc58724ed3f2a25257e9507b61292bf4a83d7be3830af7858770ddc4d19f6a373db15c6f777a1cab35e9ba57197b57f80fbaf4258708e1ddae38947f3bbaf43959e27fbf6f811ed0ce4abcdd2558b876dabaf7b587b6a9b3256c928cbc806dcff75432eb82551fec47fb62b13664adc7cfa16bdb856d0b0aace54449475ed7ff7ffff8bc50b5e9ef8a172570c1da457a256ceca10b905eb4573fa63fc85131fd0b762f62b86175ea175ecc7fe0d1769ee28afaff3ce2b0e2d70ff170e79f5ff61e2b804bfd7fcc7f09770eed4dff97ff06a6fffa0cfe504df29ccde19fde3c5e216fd17b53e2b8f168b0dc616c5eb4448f1a25eae191e2876b6567f8f17c5d84bc20ce08dfcb21efd5b7109166f6d59de3c5967e2cb3bdb567f8dd90aed59fd57543eb6eb7f93b1d,
0x33df4e0533323528c981cedf2e07da05daa5860361fb694cbdb4ba501fa52ee5b40beb5e6c7b0e133b761b34133ac26ed79a7b268348bb6eb7fb3b1d,
0xa548cad0ffd465728a2972b952146552aa2f0c70f17f9161fca8ca70a57275281806ed6d9520a78d2af5854296adc063103d2c491527b29c19695c55b50a52b76190c5097df35e99e3ff467d2a33b178a30adccbccad8cb0b2681f26deb26eee56f8df47177c0fbd98a2cb0aa3b0a503193303aa7cddf081b0770b7ae0cb4a65c98832679bd5d70fd4414c851c95053e8b95d0691324bcdeaefd79bd5d5e08bca14be6f57578caa54722fafb32aefef8075aeca459547229114be6a19644a2bcbd9d653d51b228f27235114947292acac2bdaeb7ae1ef5bdb0fd19595e4f37970f26f2a33bcda46918db821730e4322e52a491a5c8e73254295469725460b06c4090d3cef9ae7b9b66ddbcef9ae7b9b66dc356e86df4b73b1d,
0xc17868e64ff2ec225617164e32d9fbbeac60a6247018da0d49eb9179eb005083da3d595df2cc9e2e597af27b8bfa4195e0665620c4af89178960c25d4e2fe22f1cf17d906ffb0db765784b29640d22fb08e6c2ecbce3e97aaddb3b2bbb2f03655e194f2050bc31db2acad862e70dfa36cbc95238b817577ce575e4a916d795353a55e4a295102470912df0dcd5f357e512a73112ba2b99e5caf4e466d3e209bbc7614a544e88cb6bcc2093988dc4531d96df7ad9d864cb6ae766e9eb770add41c6f69fd1477fd1996eabbf93357fb4fb676988c55de6aff6be4dd993357fda448ef077761965becf70bfeab6df4d5faf4c6a437fdf4d5f186afbb65be17eec84ff0bff570f53a86ff6d318bc2ff3a1065b392bcc733f85f170dff69842f99f4ef16631467fbc59985b7133b6d3f7dca99716a0527ee577db6ed67eefbfd918b5c316ca4595e0a5f3f907245264e0536429e2f259a98c8c9f8bdf4f38bbeb832827f9a64f6504ff6b16f6b71c9b6714df332f0c5f612b35e7143ac853123ccd9ec85352b144a1dedc5ca92f1502974a85de00cb54274236685c442eb90b06df4b53b1d,
0x119d93d306035e74593fa98bc29bc193dc914acb41ec82cbb2665bbc0ec8e6697ebda67860785520df5e1597f1b743b2341c951a922b7405ba1d23d945e612840298003c30019920d240d790f792b2f93f109f41de140b2cc9004faf6e49e7d853f4ccf0ee4a9bfb07333d2a45e1e7927ac1399e1a9fbf753792bc54de41acb5d9ebc83596bb0309f85e91f571fcc899fdf7d5325d9c95372f788ff53e6f3253770a6e295370f75d81cacaf8719595d0fe126c8eba65d96505e15d577b35dd756374e1eac522f9f84a64774f91d43a714873b72629a9910ee4fe413dd8c9028fa06df6f209a13a04642742b36d909ddb333b68c919bb9a4669d613ccf207bccc9a0d36eb7fb3b1d,
0x1b60f7e0b11e7171c64a0ac92eae5a962ab8cd5c6691335051fbcfde693335bd254eecb3bfd09b88097046add5eccb0e62301baab604e3ed710e9adcdb3bcf736ce1af58680bf4b73b1d,
0x1de4eb840b9d7638fb5b7b3b274bbfad8bae3eceda16b5efb39ad442e1a5c02adfacb53b1d,
0x57a6a6157f4c4c8160ac9cecae552ad99c956c4abb0c76b6985c1ef8052d202c915688005928281400d152f266adc0a56fa193a0adc337b6ec19c00cda27803e37b7d50cf42949154f294915255dda9066c952921a64c93bb9f74067a454a481ca7d52ae2c74cbdb5e2af8e493254f6e496a8af99e7f1b55d9ab999e635aea9f586c0ab7fb3b1d,
0x3fc0572ec9e60a932a09d8ef241fad39674b3b247b7d637b7e13f97794947b6c5c617630b7265d9b86390f28e612a81353cacf76a8eed2d3c40fcc7f8b2f3b173256bca580278aab133345d3182a92d67693b4d3b2901415e841a56d050560552047c14847b7899200505790f48549982e86542948bc618165a1dedfc806a6a068bc1cc9654520acc34925e5017b27657b226592e4816bd905e204c87409200b52ad135d928b439ece41a9ac8b5eefcbeec38b32eece6af58680ab7fb3b1d,
0x172a8ae6a2519cae6a2bc32632578a3984dd0f7c351e6396a8fe130d5863375e36de1d0dd8ba5aed51924898543814a3fcb9fef22e72a8fb68f29ce8f25ef678b92e43993054851eae8929aa891690b5ab0bf673542eb90b0680bf4b53b1d,
0x1d130060a030581c4e27462741d6eae9c35dbdbeb0dacfb39ab73d0bd67d9cd7eb0d36eb7fb3b1d,
0x579b2d5eabde97bd83178c23ee43ebd30cf765abaf0fb318643c605300a984ac7d2563260fbd8c289e0b9589ec02a54f25513d905768f7cd0c98ff845c23987f845fb045e60172b05c87975b176566a89c2979687d9a9e1f689cb8b895e43c95af30dcd0b8346ef61470397a516c30a56a395caa0fd137eec52b71efd9a5ed1b83ee85c337ae507e66f9ebf578cde4ad0a89c6b624ad876210fb90f5c1aa2725744fd8f6fe3ecf8f21e8925744eb9d0c3e3587863d82e66b4147cbe42969db332e3ce6af586c0ab7fb3b1d,
0xe54e305d16d95764abb265697a6b72e2bd6c032be6f96c0fe010258040569ecabb4c96bb7f0d4b57a5ba2e330624c0fff0d73f65d7260c99fda1d912ecc159137196c0ed7144e5702b6e096b8325ba31233f9136d325a691f7ccc4a27f9d8e332da00076b8ae7a3312a7231f1e9e07f0c96e099fc0ee00061bcec497677865decfff03baf3860113807dc4f86adc5bd3db5b61b5e2e56f63d65dbae7929dbc338acbb8dc7c3df6ddf14cff8b8a7bdc5f002cbc11edbbfd4cf9dbf211edba7eaf0d5a6d5e1efd0dd76eeeb3b7f1eefa35a17b7d00ff69a8c7a5dbedabdf04dd477c5c8f4b2a3c7a59e11a8003383d8085010006164bc259a2231ef8570b0235859b8351118f13112c2eac2c82b24290a5b392b9d259da0b8b195edd5c06ff657b75706ba205cecaee68c095a05d56f4ec0b954a44f471294358916c160bcd5aca8172be2fcd5ae2d8047fe8edc60a9505e2f078bf36f023af25244a169c6635779008f8cfa1016e2826af158e32cbcf9007d477eeee715e7c007178abbfa291835a0af60f7d13898a2c3d780e5c631a64bb414aa6382b242ad98325138938dc6c319fc719ed605e3364bd724d2d0d4757217b59a5a368eaf7e5368eaf6b5af6510b86df4b53b1d,
0x1cefe42fe828c968d0d7f016721c895cce43a730582a1505ccb5c3ec0520fe0a1dfd2d08fda3b896ce5c3fd2db0e24ba8386c339709768ce2e0a70c2c23484f2e030d19ce12eb0e070ae52b3b46e3f42e3a3c903ae529ddb9586e284e1b8b8571ff8f71fdc7dc2e3fb8fae3fb9b5bf8ea2e3f72fe09fb5ace89de6b9a6635ae29f586c0bf4b73b1d,
0x17a7a8ef78782a9500f7ed972a4c069da6053b7bba28685c976750b661a4ed3976994cfff533f3ef01f6a67ca341d90bc4cab7b4ccb495b80f9be80d4e5d8b98293babc6981421a9c9705292f3b674f7bac0d36c51ab7ce5ed252ab72e52d242ab752a069420a2e76776a3ee97173b6842d069d1a56da1486a83b5a5ddc1ed7170a11a7dd4242d8dc50b709d7434bf02b082a13e84f897138176279f3913fb9f21972066aecd376bcd734cc9a0d36eb7fb3b1d,
0x119327a4a6494c5e1c995062f2f4c9c34b0d89a7637eec6d333fa07fad285d897565faa4aafeaea5b1cecebf672db417670e6c6fdc2d2bf7625dfca4452dfacb469da8213d7eac342150b6f8c33e6ec54869d85b818296c5dde80ced90833d8f1b4cb86c1c0a6026c69da871b137b11ce3634e6e89ed5cd5f1cdd13b0d8e83aec74215fb92824bf7468d8a15fb41cddcbf9677a7b97f2cface09e3be60cf5d9a6f9a6679bd59b4d06f348b36eb7f93b1d,
0x38efc9d369fa5cb9d0cf8ac57769d777e972e8c77bd89e67b9e89e44c9b9d56cb73b1d,
0x235a213c87ab5e6074f327ae94ccdbadfe22f3a6522f3a21b178b99ee73d4d06d16adfe981d,
0x8d6894886c536eb7f93a7c9d181d,
0x1e68cdb0653a913bcd520467365679eb032d981d,
0xb169dd171741870989d3458445d87af4317a49d8654de31f130669b1956dbba07d37cb026d8da6d4da93d5a6ee788b569379b2b3cf596a35eb2d981d,
0xc08d746f582efe26fe6a3774a0d364509ee6cb807c8026fbf5e9c71de9e051487c2e8e8029c7b009981a90ef92dd1d1634613e68011920ad897a71a0cc08cf470de83ef2c493b81d11a7a7a77a0a00a77a0a6153ba986f4732270dbd3e1b7a7ccf73c4f33dce991a788b56f5733dce991a788b56935369a02adfe181d,
0x2b5d19ade9a0c86b1a8c9ebd07ae3583b729eba6b113515371921313726322745936373116ad5e96af3d57beb2d981d,
0x9f426447c3421e1396531910c32190cd784372ca4439e16e68d6f6482f346b7b213156789b21b73116ad5e96af3d57beb2d981d,
0xb6507344013a0e13c139d1a1a2700b6392ca3535144ef01b631b14c9c318a13b3ec69a29ccad294ef6b03fc4c7ce44fee7460cc85f53bceb3dcdb35e66c36dbadfe181d,
0x16054e97642a1e516e44acd1350f291703659efa9348b8156ff63b5e71e79e7cadbb5cdb9f2b6ed7372dbb5ccd354d732cd33dcc6b3df52691702adfe981d,
0x2d9b005b0c5ea2a628801c52af14129904c26b25801aa70aa1259d4c51c18c8589cc0420dead24eacca0014c4c74180042a16280c7eadd5a64c65719d5e325584c7056031cc6c58281679ebcd3cf596e54ab3cf596a35eb2d981d,
0x718124deaf1a1396589376024f598ea84eebecd2e13badabc3ef1eb04956eb04f5156eb04c24127cd4eaca2b4098f56b53d6b5a9620404c7b3cf3967b33cacf7365679eb032d181d,
0x2d13020058689e6dec20184d1000c268c0864c1535299a10cacf17304d72bc63edc2681c668c098dcb16afcdab954cac63c688e5660432b656cac46bb10e50ce3daf6376bd98d57b1af526836dbadfe981d,
0x98b1038ac2e1717dc61010b78f8c091f2e18dce0dc2c970f06edff24c046e18a201313621111b7dc805560db26cd4404ab225c1ae0930731802103040eade6114c0fa0634264c4d54002ac4513586042b214c4d9d2e89b299f4b118600028c30807d6228482394fc51494e2494e4ae24538311f0477a88489d9f44405895760eaa9dd53a6005157a50a6362b0f4e569b31d12474883055989b584c95264c184cd35d20263f4c060c2595a9a8c1401ca90aa81563185e772cf1339679f3629563dad5ab99cf635eb2d981d,
0xe3050c6155431b0197c656197c6ff6b931fe6301283f2415b92cd8acaea5bd75d5ee2b764b3675736e3ab6ae6e2f57635364dbde4cb6532d47d4d6c27653d5ab3030eae9d85302774ed5aa5830ae9bab6ec2dbfc7eb3af3913c52a987bbceb302f34f655ea032d181d,
0x1,
0x56d98c8d4659939164d0691b8bd27661f659b6ac7d516d990e6497b2ac5d6ff1b69ac5d6ff1b75bfce5069b6a434dbadfe981d,
0xf26c8a324648201fcdec747806d8fcd9230c98cacac63132081a1987a1d816cb1498c6318e6354f335e969a6a9e66bd2d181d,
0xcd196860998764099864d09e86659013b18c2d5a269a5656a77783aad981d26d16adfe981d,
0x986a3664f50d325a9f3725ade7896ab89c7aae3d4819c6f3b89e3f3d95679f3dc79262d1d9edeb4d06d1702adfe981d,
0x26c554cbb264da1209b1cd2a2aa68b6d9d89a458d7f3facb53b1d,
0x23193a100c193001964ac156018f20080049397958b64a780c5b620897cf8b6ce52936a6667664c908621db71d9088cdad8aaed7998649c3e7b1bd57cec4f634d30f74ee3dbb5e6b9a66359ec6cb73b1d,
0x1ea99bd3319f3e922af1702950c533e2e558cfef186af20151006d03c5c62e5319903e47c544c31924cc918b24f932311a98ef387ed560a99325e2ea6f3379aa494dc0466c900a6f19b27aaca8cea6ed964a9bc667c997232a0ac80de4c99778aa4a33b0e483999263c9caf0b3aa01526619eb39839f64a0311993bd602b2c467bcaa873e8cf63c89ddd9f3c67c15a005658ef9f8b82b2c77cd32554cf3197ab99aa63a2c7540bbb19532f9b25ca4ac1e3e62c9cf6e5552ae632866aecd376c76c4f32866aecd376bcd33cf6798d5799b4d36eb7fb3b1d,
0x2c51871d042ff1673512898b1c5b124c562dc593a2aa71768cc9885f2a98a8d855ded6e9aafa6aa513674e26f6f0cc4dfc0b953a6332ad89cae7a9d22591db235156339ce8397eb9d072fcc9ebd6cb98cce5f993dddbb4e605c33617ece6abcf5a6ab7f93b1d,
0xc094d6e575b95d6c0ef6579a9a45e77789b9d56cb73b1d,
0x2b8c103b00ade8cec4c21970d7ae137503b05c812f79870380c09340f66c4dd260a6061e4fe02b9c5b181cbde897f77df30f8bf15714dfc5c2b03b02670fefdd1b1d1602afdb034c02a84ebfd17ea11ba35b1ff78453fbfe867b1fde06142e17e98d8cebfdc7f46b62fed88ae1ed15fef0221ad7a357f5a31ab246bedc2e2ed3461858769c985a0a9a60141c59b0ec79262dedd5af6d9cd5799b4d36eb7fb3b1d,
0xfa4a3fbb7cc26388d5819cd71313005c40bb97150fb971f499713cc89d1306b4731340dc8035a11251f847cbcde03cdf8928fc6b731265b8e060115c38dc579e199a786669fb84179f34fd100e3e534f217e69f81124171a3809c8c926737293251eff25e9765b75c5b7dc68eb96c84418624c6f0b77b1260e2156342246b12b9c4c000e72b9c1b889c4851844e838b17c868839303eb102e3e58205f43978be47c15bcc0c226e2712aae6c05794e7cae36d81ddc674ddc58066198ce9b777aee05eb34cedac19753acd33cf6798d5eb05d348b36eb7f93b1d,
0x136d0c3038d5c4d98185a80b561c0eb4550a36b071cab55b42ad33638e8628d5c4c1f3142a9b711ab16cadb04d569b6f15679ea8d7acb53b1d,
0x6066408c4af16800b0e1026380558a885582888771ec7e69fc0fc7642fed985010dd9b043f8fb1fc4f84e53a61aad5cce7b83b6e79db04dceab4db7a071a559e46cb73b1d,
0x3310b1a32190ac2a119617ea1110549315938d36f3936ffead2abd56b95a62b62130d88db8dbbfb5ac1e95ac04355cd73702d5b2abe6ae55b3996ce42832c3d3a1869bdeb062c755d832d5566ae66798d4d39e7ad36c5360babbd4e3db57333cc6b3cf5a6ab7f93b1d]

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


namespace OMA.E107TraceSolver
open Fleet107

private abbrev RawClause := Array Nat
private def atD {α : Type} [Inhabited α] (xs : Array α) (i : Nat) : α := xs[i]?.getD default
private def opp (l : Nat) := l ^^^ 1
private def varId (l : Nat) := l / 2

private structure Machine where
  clauses : Array RawClause
  watches : Array (Array Nat)
  value : Array Nat
  level : Array Nat
  why : Array Nat
  trail : Array Nat := #[]
  bounds : Array Nat := #[]
  head : Nat := 0
  steps : Array Step := #[]
  sinceRestart : Nat := 0
  restartAt : Nat := 72
  restarts : Nat := 0

private def valueAt (s : Machine) (l : Nat) := atD s.value (varId l)

private def assign (s : Machine) (l reason : Nat) : Machine :=
  let v := varId l
  if valueAt s l != 0 then s else
    {s with value := s.value.setIfInBounds v l,
            level := s.level.setIfInBounds v s.bounds.size,
            why := s.why.setIfInBounds v reason,
            trail := s.trail.push l}

private def watch (s : Machine) (l i : Nat) : Machine :=
  {s with watches := s.watches.setIfInBounds l ((atD s.watches l).push i)}

private def attach (s : Machine) (i : Nat) : Machine :=
  let c := atD s.clauses i
  if c.size < 2 then s else watch (watch s (atD c 0) i) (atD c 1) i

private def start (n : Nat) (cs : Array RawClause) : Machine := Id.run do
  let mut s : Machine := {clauses := cs, watches := Array.replicate (2*n+2) #[],
    value := Array.replicate (n+1) 0, level := Array.replicate (n+1) 0,
    why := Array.replicate (n+1) 0}
  for i in [:cs.size] do
    let c := atD cs i
    if c.size == 1 then s := assign s (atD c 0) (i+1)
    s := attach s i
  return s

private def propagate (input : Machine) : Machine × Option Nat := Id.run do
  let mut s := input
  for _ in [:input.value.size] do
    if s.head ≥ s.trail.size then break
    let bad := opp (atD s.trail s.head)
    s := {s with head := s.head+1}
    let toVisit := atD s.watches bad
    let mut kept : Array Nat := #[]
    for j in [:toVisit.size] do
      let k := atD toVisit j
      let mut c := atD s.clauses k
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
  let cut := atD s.bounds toLevel
  let mut val := s.value
  let mut levels := s.level
  let mut reasons := s.why
  for j in [cut:s.trail.size] do
    let v := varId (atD s.trail j)
    val := val.setIfInBounds v 0
    levels := levels.setIfInBounds v 0
    reasons := reasons.setIfInBounds v 0
  return {s with value := val, level := levels, why := reasons,
    trail := s.trail.extract 0 cut, bounds := s.bounds.extract 0 toLevel, head := cut}

private def rawCode (c : RawClause) : Nat :=
  c.foldl (fun acc l => acc ||| ((1 : Nat) <<< l)) 0

private def maskClause (c : RawClause) : Clause :=
  c.foldl (fun acc l =>
    let b := (1 : Nat) <<< (varId l)
    if l % 2 = 0 then ⟨acc.pos ||| b, acc.neg⟩ else ⟨acc.pos, acc.neg ||| b⟩) ⟨0,0⟩

private def explain (s : Machine) (k : Nat) (target : RawClause) : Step := Id.run do
  let wanted := rawCode target
  let mut live := rawCode (atD s.clauses k)
  let mut parents : Array Nat := #[]
  for j in [:s.trail.size] do
    let l := atD s.trail (s.trail.size-1-j)
    let bad := opp l
    if !(wanted.testBit bad) && live.testBit bad then
      let id := atD s.why (varId l) - 1
      let reason := rawCode (atD s.clauses id)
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
    for l in atD s.clauses k do
      let v := varId l
      let level := atD s.level v
      if v != varId u && !(seen.testBit v) && level != 0 then
        seen := seen ||| ((1 : Nat) <<< v)
        if level == s.bounds.size then nTop := nTop+1 else ls := ls.push l
    for _ in [:cursor] do
      cursor := cursor-1
      u := atD s.trail cursor
      if seen.testBit (varId u) then break
    seen := seen ^^^ ((1 : Nat) <<< (varId u))
    nTop := nTop-1
    if nTop == 0 then break
    k := atD s.why (varId u) - 1
  ls := ls.setIfInBounds 0 (opp u)
  let mut jump := 0
  let mut pivot := 1
  for i in [1:ls.size] do
    let level := atD s.level (varId (atD ls i))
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
      s := {s with clauses := s.clauses.push learned, steps := s.steps.push step,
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
    simp [maskClause, code, varId, Nat.shiftLeft_eq, Nat.testBit_two_pow, Nat.mul_comm]
  | true =>
    refine ⟨i, Or.inl ⟨?_, hb⟩⟩
    simp [maskClause, code, varId, Nat.shiftLeft_eq, Nat.testBit_two_pow, Nat.mul_comm]

theorem valid_more {v : Nat → Bool} (db : Array Clause) (hdb : Valid v db)
    (ls : List (Nat × Bool)) (hl : ∀ p ∈ ls, v p.1 = p.2) :
    Valid v (caseDB db (ls.map (fun p => code p.1 p.2))) := by
  intro c hc
  simp only [caseDB, Array.mem_append, List.mem_toArray, List.mem_map] at hc
  rcases hc with hold | ⟨l, ⟨p,hp,rfl⟩,rfl⟩
  · exact hdb c hold
  · exact single_hold p.1 p.2 (hl p hp)

end OMA.E107TraceSolver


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

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem classify (b : Signs) (ok : Allowed b) :
    choicesFor b < 990 ∧ unitsAt (choicesFor b) = unitsOf b := by
  rcases b with ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13⟩
  exact (by decide +kernel : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Bool,
    let s : Signs := ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13⟩
    Allowed s → choicesFor s < 990 ∧ unitsAt (choicesFor s) = unitsOf s)
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 ok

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

private def complete (i : Fin 990) : Prop :=
  caseResult base raw (unitsAt i.val) (OMA.E107ReachChoices.branchLiterals i.val) = empty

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
  have invalid := case_unsat (v := valuation h) base raw (unitsAt i.val)
    (OMA.E107ReachChoices.branchLiterals i.val) (allCases i)
  apply invalid
  change Valid (valuation h) (caseDB base (unitsAt (choicesFor b)))
  rw [eq]
  exact table_units h L

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem every_case : ∀ i : Fin 990, complete i := by decide +kernel

theorem result : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 :=
  target_from_checks every_case

end OMA.E107CompactProof

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 :=
  OMA.E107CompactProof.result
