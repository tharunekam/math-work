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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tabRead_eq_fastTab (x : Atom) : tabRead x = fastTab x := by
  apply Eq.trans (b := atomBlock0to1926.values[x.index]?)
  · exact arrayReadOfListEq _ _ rfl _
  · exact atomBlock0to1926.lookup_eq _

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt0 : ∀ d : Point, (Atom.endpoint 0 d).OK = true → fastTab (Atom.endpoint 0 d) = some (Atom.endpoint 0 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt1 : ∀ d : Point, (Atom.endpoint 1 d).OK = true → fastTab (Atom.endpoint 1 d) = some (Atom.endpoint 1 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt2 : ∀ d : Point, (Atom.endpoint 2 d).OK = true → fastTab (Atom.endpoint 2 d) = some (Atom.endpoint 2 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt3 : ∀ d : Point, (Atom.endpoint 3 d).OK = true → fastTab (Atom.endpoint 3 d) = some (Atom.endpoint 3 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt4 : ∀ d : Point, (Atom.endpoint 4 d).OK = true → fastTab (Atom.endpoint 4 d) = some (Atom.endpoint 4 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt5 : ∀ d : Point, (Atom.endpoint 5 d).OK = true → fastTab (Atom.endpoint 5 d) = some (Atom.endpoint 5 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt6 : ∀ d : Point, (Atom.endpoint 6 d).OK = true → fastTab (Atom.endpoint 6 d) = some (Atom.endpoint 6 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt7 : ∀ d : Point, (Atom.endpoint 7 d).OK = true → fastTab (Atom.endpoint 7 d) = some (Atom.endpoint 7 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt8 : ∀ d : Point, (Atom.endpoint 8 d).OK = true → fastTab (Atom.endpoint 8 d) = some (Atom.endpoint 8 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt9 : ∀ d : Point, (Atom.endpoint 9 d).OK = true → fastTab (Atom.endpoint 9 d) = some (Atom.endpoint 9 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt10 : ∀ d : Point, (Atom.endpoint 10 d).OK = true → fastTab (Atom.endpoint 10 d) = some (Atom.endpoint 10 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt11 : ∀ d : Point, (Atom.endpoint 11 d).OK = true → fastTab (Atom.endpoint 11 d) = some (Atom.endpoint 11 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt12 : ∀ d : Point, (Atom.endpoint 12 d).OK = true → fastTab (Atom.endpoint 12 d) = some (Atom.endpoint 12 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt13 : ∀ d : Point, (Atom.endpoint 13 d).OK = true → fastTab (Atom.endpoint 13 d) = some (Atom.endpoint 13 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt14 : ∀ d : Point, (Atom.endpoint 14 d).OK = true → fastTab (Atom.endpoint 14 d) = some (Atom.endpoint 14 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt15 : ∀ d : Point, (Atom.endpoint 15 d).OK = true → fastTab (Atom.endpoint 15 d) = some (Atom.endpoint 15 d) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem compactEndpointAll : ∀ a d : Point, (Atom.endpoint a d).OK = true → fastTab (Atom.endpoint a d) = some (Atom.endpoint a d) :=
  scanPoint (fun a => ∀ d, (Atom.endpoint a d).OK = true → fastTab (Atom.endpoint a d) = some (Atom.endpoint a d))
    compactEndpointAt0 compactEndpointAt1 compactEndpointAt2 compactEndpointAt3 compactEndpointAt4 compactEndpointAt5 compactEndpointAt6 compactEndpointAt7 compactEndpointAt8 compactEndpointAt9 compactEndpointAt10 compactEndpointAt11 compactEndpointAt12 compactEndpointAt13 compactEndpointAt14 compactEndpointAt15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem endpointCompactOriginal (a d : Point) (h : (Atom.endpoint a d).OK = true) : tabRead (Atom.endpoint a d) = some (Atom.endpoint a d) := (tabRead_eq_fastTab _).trans (compactEndpointAll a d h)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt0 : ∀ b c : Point, (Atom.orient 0 b c).OK = true → fastTab (Atom.orient 0 b c) = some (Atom.orient 0 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt1 : ∀ b c : Point, (Atom.orient 1 b c).OK = true → fastTab (Atom.orient 1 b c) = some (Atom.orient 1 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt2 : ∀ b c : Point, (Atom.orient 2 b c).OK = true → fastTab (Atom.orient 2 b c) = some (Atom.orient 2 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt3 : ∀ b c : Point, (Atom.orient 3 b c).OK = true → fastTab (Atom.orient 3 b c) = some (Atom.orient 3 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt4 : ∀ b c : Point, (Atom.orient 4 b c).OK = true → fastTab (Atom.orient 4 b c) = some (Atom.orient 4 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt5 : ∀ b c : Point, (Atom.orient 5 b c).OK = true → fastTab (Atom.orient 5 b c) = some (Atom.orient 5 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt6 : ∀ b c : Point, (Atom.orient 6 b c).OK = true → fastTab (Atom.orient 6 b c) = some (Atom.orient 6 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt7 : ∀ b c : Point, (Atom.orient 7 b c).OK = true → fastTab (Atom.orient 7 b c) = some (Atom.orient 7 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt8 : ∀ b c : Point, (Atom.orient 8 b c).OK = true → fastTab (Atom.orient 8 b c) = some (Atom.orient 8 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt9 : ∀ b c : Point, (Atom.orient 9 b c).OK = true → fastTab (Atom.orient 9 b c) = some (Atom.orient 9 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt10 : ∀ b c : Point, (Atom.orient 10 b c).OK = true → fastTab (Atom.orient 10 b c) = some (Atom.orient 10 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt11 : ∀ b c : Point, (Atom.orient 11 b c).OK = true → fastTab (Atom.orient 11 b c) = some (Atom.orient 11 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt12 : ∀ b c : Point, (Atom.orient 12 b c).OK = true → fastTab (Atom.orient 12 b c) = some (Atom.orient 12 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt13 : ∀ b c : Point, (Atom.orient 13 b c).OK = true → fastTab (Atom.orient 13 b c) = some (Atom.orient 13 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt14 : ∀ b c : Point, (Atom.orient 14 b c).OK = true → fastTab (Atom.orient 14 b c) = some (Atom.orient 14 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt15 : ∀ b c : Point, (Atom.orient 15 b c).OK = true → fastTab (Atom.orient 15 b c) = some (Atom.orient 15 b c) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem compactOrientAll : ∀ a b c : Point, (Atom.orient a b c).OK = true → fastTab (Atom.orient a b c) = some (Atom.orient a b c) :=
  scanPoint (fun a => ∀ b c, (Atom.orient a b c).OK = true → fastTab (Atom.orient a b c) = some (Atom.orient a b c))
    compactOrientAt0 compactOrientAt1 compactOrientAt2 compactOrientAt3 compactOrientAt4 compactOrientAt5 compactOrientAt6 compactOrientAt7 compactOrientAt8 compactOrientAt9 compactOrientAt10 compactOrientAt11 compactOrientAt12 compactOrientAt13 compactOrientAt14 compactOrientAt15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem orientCompactOriginal (a b c : Point) (h : (Atom.orient a b c).OK = true) : tabRead (Atom.orient a b c) = some (Atom.orient a b c) := (tabRead_eq_fastTab _).trans (compactOrientAll a b c h)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt0 : ∀ b c : Point, (Atom.upper 0 b c).OK = true → fastTab (Atom.upper 0 b c) = some (Atom.upper 0 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt1 : ∀ b c : Point, (Atom.upper 1 b c).OK = true → fastTab (Atom.upper 1 b c) = some (Atom.upper 1 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt2 : ∀ b c : Point, (Atom.upper 2 b c).OK = true → fastTab (Atom.upper 2 b c) = some (Atom.upper 2 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt3 : ∀ b c : Point, (Atom.upper 3 b c).OK = true → fastTab (Atom.upper 3 b c) = some (Atom.upper 3 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt4 : ∀ b c : Point, (Atom.upper 4 b c).OK = true → fastTab (Atom.upper 4 b c) = some (Atom.upper 4 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt5 : ∀ b c : Point, (Atom.upper 5 b c).OK = true → fastTab (Atom.upper 5 b c) = some (Atom.upper 5 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt6 : ∀ b c : Point, (Atom.upper 6 b c).OK = true → fastTab (Atom.upper 6 b c) = some (Atom.upper 6 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt7 : ∀ b c : Point, (Atom.upper 7 b c).OK = true → fastTab (Atom.upper 7 b c) = some (Atom.upper 7 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt8 : ∀ b c : Point, (Atom.upper 8 b c).OK = true → fastTab (Atom.upper 8 b c) = some (Atom.upper 8 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt9 : ∀ b c : Point, (Atom.upper 9 b c).OK = true → fastTab (Atom.upper 9 b c) = some (Atom.upper 9 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt10 : ∀ b c : Point, (Atom.upper 10 b c).OK = true → fastTab (Atom.upper 10 b c) = some (Atom.upper 10 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt11 : ∀ b c : Point, (Atom.upper 11 b c).OK = true → fastTab (Atom.upper 11 b c) = some (Atom.upper 11 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt12 : ∀ b c : Point, (Atom.upper 12 b c).OK = true → fastTab (Atom.upper 12 b c) = some (Atom.upper 12 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt13 : ∀ b c : Point, (Atom.upper 13 b c).OK = true → fastTab (Atom.upper 13 b c) = some (Atom.upper 13 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt14 : ∀ b c : Point, (Atom.upper 14 b c).OK = true → fastTab (Atom.upper 14 b c) = some (Atom.upper 14 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt15 : ∀ b c : Point, (Atom.upper 15 b c).OK = true → fastTab (Atom.upper 15 b c) = some (Atom.upper 15 b c) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem compactUpperAll : ∀ a b c : Point, (Atom.upper a b c).OK = true → fastTab (Atom.upper a b c) = some (Atom.upper a b c) :=
  scanPoint (fun a => ∀ b c, (Atom.upper a b c).OK = true → fastTab (Atom.upper a b c) = some (Atom.upper a b c))
    compactUpperAt0 compactUpperAt1 compactUpperAt2 compactUpperAt3 compactUpperAt4 compactUpperAt5 compactUpperAt6 compactUpperAt7 compactUpperAt8 compactUpperAt9 compactUpperAt10 compactUpperAt11 compactUpperAt12 compactUpperAt13 compactUpperAt14 compactUpperAt15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem upperCompactOriginal (a b c : Point) (h : (Atom.upper a b c).OK = true) : tabRead (Atom.upper a b c) = some (Atom.upper a b c) := (tabRead_eq_fastTab _).trans (compactUpperAll a b c h)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt0 : ∀ b c : Point, (Atom.lower 0 b c).OK = true → fastTab (Atom.lower 0 b c) = some (Atom.lower 0 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt1 : ∀ b c : Point, (Atom.lower 1 b c).OK = true → fastTab (Atom.lower 1 b c) = some (Atom.lower 1 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt2 : ∀ b c : Point, (Atom.lower 2 b c).OK = true → fastTab (Atom.lower 2 b c) = some (Atom.lower 2 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt3 : ∀ b c : Point, (Atom.lower 3 b c).OK = true → fastTab (Atom.lower 3 b c) = some (Atom.lower 3 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt4 : ∀ b c : Point, (Atom.lower 4 b c).OK = true → fastTab (Atom.lower 4 b c) = some (Atom.lower 4 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt5 : ∀ b c : Point, (Atom.lower 5 b c).OK = true → fastTab (Atom.lower 5 b c) = some (Atom.lower 5 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt6 : ∀ b c : Point, (Atom.lower 6 b c).OK = true → fastTab (Atom.lower 6 b c) = some (Atom.lower 6 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt7 : ∀ b c : Point, (Atom.lower 7 b c).OK = true → fastTab (Atom.lower 7 b c) = some (Atom.lower 7 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt8 : ∀ b c : Point, (Atom.lower 8 b c).OK = true → fastTab (Atom.lower 8 b c) = some (Atom.lower 8 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt9 : ∀ b c : Point, (Atom.lower 9 b c).OK = true → fastTab (Atom.lower 9 b c) = some (Atom.lower 9 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt10 : ∀ b c : Point, (Atom.lower 10 b c).OK = true → fastTab (Atom.lower 10 b c) = some (Atom.lower 10 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt11 : ∀ b c : Point, (Atom.lower 11 b c).OK = true → fastTab (Atom.lower 11 b c) = some (Atom.lower 11 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt12 : ∀ b c : Point, (Atom.lower 12 b c).OK = true → fastTab (Atom.lower 12 b c) = some (Atom.lower 12 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt13 : ∀ b c : Point, (Atom.lower 13 b c).OK = true → fastTab (Atom.lower 13 b c) = some (Atom.lower 13 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt14 : ∀ b c : Point, (Atom.lower 14 b c).OK = true → fastTab (Atom.lower 14 b c) = some (Atom.lower 14 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt15 : ∀ b c : Point, (Atom.lower 15 b c).OK = true → fastTab (Atom.lower 15 b c) = some (Atom.lower 15 b c) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem compactLowerAll : ∀ a b c : Point, (Atom.lower a b c).OK = true → fastTab (Atom.lower a b c) = some (Atom.lower a b c) :=
  scanPoint (fun a => ∀ b c, (Atom.lower a b c).OK = true → fastTab (Atom.lower a b c) = some (Atom.lower a b c))
    compactLowerAt0 compactLowerAt1 compactLowerAt2 compactLowerAt3 compactLowerAt4 compactLowerAt5 compactLowerAt6 compactLowerAt7 compactLowerAt8 compactLowerAt9 compactLowerAt10 compactLowerAt11 compactLowerAt12 compactLowerAt13 compactLowerAt14 compactLowerAt15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem lowerCompactOriginal (a b c : Point) (h : (Atom.lower a b c).OK = true) : tabRead (Atom.lower a b c) = some (Atom.lower a b c) := (tabRead_eq_fastTab _).trans (compactLowerAll a b c h)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt0 : ∀ b c : Point, (Atom.five 0 b c).OK = true → fastTab (Atom.five 0 b c) = some (Atom.five 0 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt1 : ∀ b c : Point, (Atom.five 1 b c).OK = true → fastTab (Atom.five 1 b c) = some (Atom.five 1 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt2 : ∀ b c : Point, (Atom.five 2 b c).OK = true → fastTab (Atom.five 2 b c) = some (Atom.five 2 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt3 : ∀ b c : Point, (Atom.five 3 b c).OK = true → fastTab (Atom.five 3 b c) = some (Atom.five 3 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt4 : ∀ b c : Point, (Atom.five 4 b c).OK = true → fastTab (Atom.five 4 b c) = some (Atom.five 4 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt5 : ∀ b c : Point, (Atom.five 5 b c).OK = true → fastTab (Atom.five 5 b c) = some (Atom.five 5 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt6 : ∀ b c : Point, (Atom.five 6 b c).OK = true → fastTab (Atom.five 6 b c) = some (Atom.five 6 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt7 : ∀ b c : Point, (Atom.five 7 b c).OK = true → fastTab (Atom.five 7 b c) = some (Atom.five 7 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt8 : ∀ b c : Point, (Atom.five 8 b c).OK = true → fastTab (Atom.five 8 b c) = some (Atom.five 8 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt9 : ∀ b c : Point, (Atom.five 9 b c).OK = true → fastTab (Atom.five 9 b c) = some (Atom.five 9 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt10 : ∀ b c : Point, (Atom.five 10 b c).OK = true → fastTab (Atom.five 10 b c) = some (Atom.five 10 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt11 : ∀ b c : Point, (Atom.five 11 b c).OK = true → fastTab (Atom.five 11 b c) = some (Atom.five 11 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt12 : ∀ b c : Point, (Atom.five 12 b c).OK = true → fastTab (Atom.five 12 b c) = some (Atom.five 12 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt13 : ∀ b c : Point, (Atom.five 13 b c).OK = true → fastTab (Atom.five 13 b c) = some (Atom.five 13 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt14 : ∀ b c : Point, (Atom.five 14 b c).OK = true → fastTab (Atom.five 14 b c) = some (Atom.five 14 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt15 : ∀ b c : Point, (Atom.five 15 b c).OK = true → fastTab (Atom.five 15 b c) = some (Atom.five 15 b c) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem compactFiveAll : ∀ a b c : Point, (Atom.five a b c).OK = true → fastTab (Atom.five a b c) = some (Atom.five a b c) :=
  scanPoint (fun a => ∀ b c, (Atom.five a b c).OK = true → fastTab (Atom.five a b c) = some (Atom.five a b c))
    compactFiveAt0 compactFiveAt1 compactFiveAt2 compactFiveAt3 compactFiveAt4 compactFiveAt5 compactFiveAt6 compactFiveAt7 compactFiveAt8 compactFiveAt9 compactFiveAt10 compactFiveAt11 compactFiveAt12 compactFiveAt13 compactFiveAt14 compactFiveAt15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fiveCompactOriginal (a b c : Point) (h : (Atom.five a b c).OK = true) : tabRead (Atom.five a b c) = some (Atom.five a b c) := (tabRead_eq_fastTab _).trans (compactFiveAll a b c h)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem readIndex (x : Atom) (hx : x.OK = true) :
    entries[x.index]? = some x := by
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
private def first : Array Nat := #[0,0,0,0,0,0,0,0,46,292,750,1702,3638,7710,15960,32390,65212,130860]
private def after : Array Nat := #[0,0,0,0,0,0,0,23,146,375,851,1819,3855,7980,16195,32606,65430,131072]
private def offset : Array Nat := #[0,0,0,0,0,0,0,0,23,123,206,307,424,641,911,1146,1362,1580]
private def symbols : Array Nat := #[214,215,396,420,421,553,572,573,703,704,794,812,813,827,900,901,971,1023,1064,1065,1091,1108,1109,4,5,31,216,217,238,239,397,398,399,400,401,418,419,422,423,440,441,442,443,552,554,555,574,575,593,612,613,684,685,686,687,702,705,722,723,724,725,737,795,797,814,815,816,817,826,886,887,888,889,890,891,902,903,912,913,924,925,968,969,970,972,973,980,981,982,983,984,985,990,991,992,993,998,1012,1013,1014,1022,1024,1025,1054,1055,1056,1057,1062,1063,1070,1071,1076,1077,1084,1085,1090,1096,1097,1104,1105,1117,1118,1119,6,7,30,218,219,220,221,240,241,262,263,424,425,460,461,480,481,556,557,576,577,578,579,592,594,595,688,689,692,693,706,707,708,709,726,727,736,796,798,799,800,801,802,803,818,819,828,829,830,831,840,841,842,843,853,892,893,914,915,926,927,974,975,999,1015,1016,1027,1032,1033,1034,1035,1058,1072,1073,1086,1087,1092,1093,1106,1107,1112,1113,1116,56,57,242,243,244,245,264,265,266,267,402,404,406,408,426,427,428,429,444,445,446,447,462,463,558,559,560,561,562,563,580,581,582,583,614,615,617,627,690,691,694,695,710,711,738,739,750,751,753,780,810,811,820,844,845,852,854,855,862,863,864,865,870,904,905,929,934,935,936,937,956,957,986,987,994,995,1000,1001,1004,1005,1017,1026,1040,1041,1059,1066,1067,1088,1089,1128,1129,1453,1536,1537,1579,1620,1621,1623,1661,1923,1953,8,9,32,33,34,35,58,59,284,286,287,304,305,324,403,405,407,409,410,430,431,448,449,450,451,482,483,585,597,598,599,616,618,619,626,641,670,720,728,729,740,741,752,754,755,762,763,764,765,766,767,772,773,774,775,781,821,833,847,856,857,871,916,917,928,942,959,976,977,1060,1101,1132,1133,1176,1180,1309,1349,1433,1437,1541,1578,1581,1622,1660,1765,1845,1884,1888,1889,1922,1925,1952,2029,2109,2172,2173,2200,2201,2203,2383,2683,2997,3017,3043,3045,3172,3173,3224,3225,3227,3343,3392,3400,3502,3503,3592,3601,13,60,62,80,81,84,85,285,325,411,432,433,484,485,486,523,564,565,584,596,600,601,610,628,629,640,642,652,653,654,655,656,662,663,664,665,671,697,712,713,721,730,731,756,757,832,846,894,895,943,958,996,997,1047,1061,1068,1074,1095,1098,1099,1100,1140,1141,1177,1178,1179,1181,1183,1308,1311,1353,1409,1413,1417,1452,1492,1493,1496,1539,1540,1544,1545,1580,1584,1585,1659,1664,1665,1687,1745,1749,1764,1843,1844,1885,1886,1887,1924,1926,1927,1928,1929,1955,1957,1979,1980,1981,1982,1983,1984,1985,2028,2104,2108,2143,2144,2145,2175,2177,2202,2204,2205,2224,2225,2327,2352,2353,2357,2380,2381,2382,2384,2385,2404,2405,2407,2423,2425,2427,2496,2568,2569,2571,2679,2682,2694,2695,2697,2709,2792,2793,2827,2970,2971,2975,3016,3039,3041,3071,3077,3099,3109,3152,3153,3195,3196,3197,3201,3208,3211,3226,3229,3240,3241,3342,3356,3357,3358,3359,3361,3371,3372,3373,3374,3382,3383,3384,3385,3387,3393,3401,3453,3483,3492,3493,3495,3497,3505,3510,3511,3512,3513,3561,3573,3585,3587,3593,3595,3600,3675,3728,3729,3734,3735,3772,3773,3779,10,11,12,36,39,63,222,223,225,227,248,249,270,271,453,464,465,466,467,468,469,487,495,510,511,515,522,525,530,586,587,602,603,611,620,621,630,643,644,645,646,647,657,696,804,858,872,873,877,906,907,918,919,961,963,988,1018,1036,1037,1043,1046,1069,1075,1080,1081,1094,1110,1111,1137,1175,1182,1188,1189,1224,1226,1227,1229,1233,1267,1273,1348,1352,1357,1361,1412,1497,1500,1534,1535,1538,1543,1549,1587,1625,1658,1668,1669,1686,1691,1720,1721,1728,1729,1744,1748,1804,1842,1846,1847,1848,1849,1851,1852,1853,1890,1891,1893,1894,1895,1919,1951,1954,1956,1959,1978,2005,2007,2105,2106,2115,2142,2146,2147,2171,2174,2176,2179,2181,2198,2199,2207,2223,2226,2227,2228,2242,2243,2247,2248,2249,2273,2331,2355,2356,2360,2361,2379,2403,2406,2422,2424,2426,2429,2438,2439,2441,2453,2497,2500,2501,2524,2525,2526,2527,2531,2548,2549,2551,2553,2567,2570,2572,2573,2582,2583,2597,2661,2678,2680,2681,2685,2696,2706,2707,2708,2748,2749,2765,2768,2769,2973,2981,2996,3001,3038,3040,3044,3047,3049,3073,3075,3084,3085,3087,3089,3091,3097,3101,3108,3198,3199,3203,3209,3210,3228,3230,3231,3233,3243,3252,3253,3255,3305,3327,3329,3331,3360,3363,3370,3375,3386,3394,3395,3452,3468,3469,3471,3473,3482,3485,3494,3496,3504,3506,3507,3572,3577,3582,3584,3586,3594,3596,3597,3602,3603,3667,3669,3672,3673,3674,37,43,61,104,105,224,226,229,250,269,275,292,293,329,412,413,434,435,452,454,455,478,494,508,509,512,514,520,524,531,533,631,733,742,743,759,783,787,822,823,859,866,876,944,945,960,989,1002,1019,1042,1136,1174,1185,1200,1201,1222,1223,1225,1228,1231,1232,1266,1269,1272,1275,1310,1356,1365,1416,1542,1582,1583,1586,1589,1592,1626,1627,1629,1631,1654,1657,1716,1717,1741,1805,1850,1855,1856,1857,1863,1892,1896,1897,1899,1921,1931,1933,1950,1963,1993,2004,2008,2009,2012,2013,2023,2025,2107,2112,2113,2114,2116,2117,2119,2148,2151,2152,2157,2170,2180,2209,2211,2222,2229,2231,2244,2245,2261,2272,2288,2289,2296,2323,2326,2330,2354,2364,2365,2378,2388,2402,2409,2411,2428,2440,2452,2529,2547,2550,2552,2555,2566,2585,2659,2660,2664,2665,2668,2669,2684,2744,2778,2779,2781,2784,2791,2826,2839,2843,2851,2852,2853,2880,2881,2884,2885,2892,2893,2908,2972,2979,2980,2983,2985,3002,3003,3005,3023,3025,3034,3035,3042,3070,3096,3098,3100,3156,3157,3159,3179,3194,3239,3244,3245,3265,3309,3311,3330,3333,3362,3365,3377,3388,3397,3438,3439,3470,3475,3486,3487,3560,3575,3583,3657,3659,3666,3678,3679,3681,3722,3723,3731,3765,3777,3778,38,82,83,102,110,142,143,251,253,254,268,273,290,291,295,326,327,328,479,488,489,513,532,538,539,566,567,604,605,633,673,714,732,769,776,786,806,834,835,849,867,896,930,931,949,962,1003,1006,1008,1009,1028,1029,1079,1127,1161,1184,1187,1235,1241,1268,1279,1289,1345,1364,1405,1408,1432,1436,1501,1547,1548,1552,1590,1591,1593,1596,1624,1628,1655,1663,1672,1676,1677,1689,1719,1740,1809,1813,1854,1858,1898,1918,1920,1930,1932,1935,1936,1958,1961,1962,1987,1989,1992,2003,2006,2024,2076,2110,2111,2140,2141,2149,2150,2153,2154,2155,2156,2183,2186,2187,2208,2232,2233,2246,2258,2322,2324,2328,2329,2337,2359,2386,2387,2410,2413,2443,2499,2504,2505,2528,2530,2532,2533,2546,2554,2556,2557,2587,2596,2641,2687,2745,2764,2780,2842,2850,2882,2909,2974,2982,3000,3007,3055,3078,3079,3107,3177,3180,3181,3200,3232,3238,3263,3264,3304,3328,3345,3347,3379,3396,3402,3441,3443,3445,3455,3466,3472,3480,3481,3484,3489,3545,3559,3563,3579,3609,3632,3647,3649,3656,3658,3661,3664,3668,3725,3730,3737,3755,3766,3775,3776,3803,3807,3828,3829,3830,17,42,44,89,103,122,144,228,230,252,255,272,274,277,288,289,294,306,307,415,470,497,521,632,659,660,667,672,677,698,715,768,777,782,805,807,825,848,868,939,948,978,979,1007,1020,1078,1131,1135,1152,1153,1208,1240,1282,1285,1293,1297,1319,1329,1360,1379,1429,1449,1490,1546,1553,1588,1630,1632,1656,1667,1673,1688,1695,1699,1718,1724,1725,1761,1812,1820,1821,1859,1860,1862,1869,1934,1937,1941,1960,1967,1986,1990,1991,2002,2011,2022,2068,2081,2206,2210,2212,2213,2230,2259,2297,2325,2333,2335,2336,2338,2358,2363,2389,2391,2392,2393,2408,2442,2503,2522,2523,2575,2584,2594,2642,2646,2647,2662,2663,2666,2672,2689,2698,2699,2700,2701,2773,2785,2831,2838,2841,2859,2868,2883,2886,2889,2890,2901,2919,2923,2946,2951,2957,2984,3004,3006,3014,3021,3024,3027,3048,3052,3053,3057,3069,3074,3076,3086,3090,3150,3151,3158,3161,3176,3178,3190,3191,3202,3213,3216,3242,3247,3254,3256,3257,3262,3308,3326,3332,3334,3335,3341,3344,3346,3364,3367,3376,3440,3457,3474,3542,3544,3558,3574,3576,3589,3599,3605,3633,3644,3646,3665,3677,3720,3721,3770,3781,3843,16,19,22,23,66,68,70,72,88,182,231,233,246,247,276,323,331,357,367,383,414,471,589,622,623,666,676,700,717,735,744,758,791,824,878,880,897,938,940,1021,1126,1145,1149,1160,1191,1196,1209,1212,1243,1253,1256,1257,1270,1271,1274,1281,1284,1296,1321,1328,1346,1383,1404,1495,1505,1556,1564,1594,1595,1597,1605,1662,1690,1694,1714,1715,1808,1817,1901,1909,1940,1966,1968,2026,2027,2039,2041,2072,2073,2077,2085,2118,2138,2158,2159,2160,2161,2182,2189,2260,2262,2263,2265,2292,2320,2334,2339,2368,2444,2472,2508,2509,2535,2536,2581,2586,2589,2595,2640,2648,2658,2686,2688,2714,2725,2752,2782,2790,2798,2799,2815,2823,2825,2828,2830,2844,2887,2898,2900,2917,2918,2920,2924,2947,2955,2994,3011,3015,3026,3029,3046,3054,3059,3061,3072,3106,3131,3134,3155,3160,3162,3163,3184,3215,3217,3234,3250,3285,3310,3313,3315,3336,3340,3389,3403,3436,3437,3442,3454,3467,3488,3498,3501,3509,3515,3518,3519,3546,3556,3562,3565,3570,3578,3591,3606,3608,3635,3654,3680,3712,3713,3724,3736,3767,3780,3806,3809,3810,3811,3823,3824,3841]
private def lengths : Array Nat := #[0,0,0,0,0,2,0,0,0,2,17,1,11,15,1,0,0,0,0,8,3,7,21,2,2,15,19,9,1,2,15,31,11,16,68,142,38,56,76,33,115,38,89,179,59,17,84,58,32,15,0,25,47,9,3,29,61,17,4,11,6,2,0,11,24,62,9,14,15,16,70,28,47,79,37,1,10,14,0,21,5,28,52,22,5,33,68,26,13,17,37,84,44,36,189,483,123,169,207,60,313,186,366,825,307,45,155,235,84,22,6,45,49,28,10,48,97,46,36,40,24,35,21,26,207,321,84,75,146,70,368,170,320,505,229,15,61,74,30,80,31,197,297,107,33,258,349,106,109,126,32,46,24,30,153,374,95,80,128,46,250,111,240,504,191,41,127,119,47,18,2,45,77,31,13,67,77,47,37,18,0,0,0,0,3,5,0,0,0,0,23,6,5,21,4,0,0,0,0,10,0,22,29,4,0,22,34,4,2,1,46,77,56,40,265,660,174,155,209,95,567,192,385,807,305,41,168,186,71,29,34,72,98,85,20,89,180,53,64,67,27,45,14,25,115,153,68,86,96,21,172,66,123,257,87,21,79,76,39,0,0,0,0,0,0,0,0,0,0,0,28,38,34,26,195,418,134,117,158,89,377,171,305,616,258,17,88,108,35,58,22,135,279,116,26,208,428,128,124,132,63,96,43,57,346,596,169,205,286,66,563,171,466,775,391,60,244,273,89,25,6,75,135,39,21,95,244,30,29,28,0,0,0,0,24,33,6,2,9,8,42,30,18,68,28,0,0,0,0,23,6,37,95,61,6,79,97,30,36,43,210,345,163,145,1341,2241,727,521,859,293,1881,703,1930,2980,1831,155,724,938,421,92,52,245,460,202,43,499,755,200,247,237,28,41,18,48,181,322,82,77,149,59,330,145,257,482,291,16,62,76,34,43,43,120,331,132,10,193,307,113,116,121,43,102,54,35,295,605,182,160,237,78,440,194,410,1036,328,40,263,270,101,19,6,42,80,46,9,79,126,38,56,64,17,33,24,30,93,316,55,71,122,41,194,109,140,479,141,0,34,55,27,58,25,94,211,109,21,187,372,117,100,117,40,45,28,41,195,416,120,101,153,101,435,144,339,563,205,41,108,155,45,42,11,76,109,45,7,73,220,38,28,78,15,12,4,7,37,69,19,22,28,18,77,24,76,125,49,14,25,28,6,12,2,31,49,25,1,42,103,21,28,28,19,21,16,16,69,100,32,45,61,23,131,47,65,145,97,16,55,50,15,14,0,17,33,1,1,33,45,11,6,5,0,0,0,0,14,40,3,2,5,7,53,13,30,56,22,0,0,0,0,22,4,36,62,26,3,52,93,23,20,31,114,184,129,74,589,951,350,348,470,165,994,396,859,1472,968,75,403,437,221,47,18,104,196,124,13,150,373,103,76,92,28,28,14,34,164,229,69,68,109,64,279,129,228,490,152,19,45,64,31,67,33,110,228,119,21,187,278,114,76,104,112,167,112,64,391,1039,321,233,437,132,700,291,753,1696,575,75,378,496,220,20,19,41,98,67,10,88,214,55,76,73,49,81,70,70,385,800,240,259,316,98,676,283,472,1126,523,28,110,146,78,141,65,258,590,262,36,436,974,316,229,319,70,120,48,56,427,926,227,212,292,109,809,319,713,1484,542,81,296,303,136,51,14,116,197,54,25,241,321,54,56,83,0,0,0,0,4,11,0,0,0,0,16,8,4,20,10,0,0,0,0,18,4,32,52,22,0,32,82,12,16,29,89,154,65,69,478,851,256,186,234,124,581,230,547,1283,447,36,195,342,105,46,23,79,198,88,16,204,359,96,83,111,12,15,6,1,51,106,16,24,36,18,74,29,63,192,59,20,74,86,59,0,0,0,0,0,0,0,0,0,0,0,19,36,28,16,81,125,47,32,54,35,135,57,98,191,97,0,18,35,21,13,8,50,140,51,8,96,211,45,47,80,47,62,41,42,208,304,100,113,191,64,374,125,166,410,189,39,100,147,57,29,5,36,73,29,7,53,86,21,19,30,0,0,0,0,5,9,0,0,0,0,4,0,0,28,10,0,0,0,0,0,0,3,13,8,0,8,35,7,5,9,70,144,79,85,448,770,205,170,320,77,650,244,577,1247,484,63,344,399,136,35,11,104,173,75,18,187,317,64,65,87,22,44,20,14,60,152,47,37,52,18,148,70,97,244,111,0,32,31,28,24,24,57,165,56,12,103,178,63,47,79]
private def words : Array Nat := #[
0x1,
0x1,
0x1,
0x1,
0x1,
0x1614e,
0x1,
0x1,
0x1,
0x263e5,
0x2d9c6d6480020acfd6744d3eaf4c6a0bf58e0e,
0x10e,
0x10668cf93839ca9c1ce54e0e,
0x44b2cf2cfecfa5ecf4df67eae1f6761be8e0e,
0x10e,
0x1,
0x1,
0x1,
0x1,
0x5338dba52e673e318e,
0x1d2318e,
0x2628999549e3913f6,
0x3c5b960d0382b477da5a29c1d56732b20ee36c83a65e1f6,
0x1e1f6,
0x38d9a,
0x331e36634031e376a63d1d0d3b291361f6,
0x2318c7595931cb3aeb1101135d731996cbc2c3a2e5f6,
0x559cc79de57b31c65e1f6,
0x1f6,
0x1e1f6,
0x895b3db3c96d3eeb6511ebbcddbcc594de,
0x264b96cf8d883cfef1c8f3fbed9d7163b29299654c923e8e26e747757ab46ddbcc594de,
0x116b67d1811631818eae51de,
0xae3a53958794992a5bcb95bd1dbcc594de,
0x2f8de90d1be01b7af8fc92ef9fddedbdc2fc0a8a41225b0b00d834c4c6280fbd16c2fbd4ae1743f995b6727642f9436cef8acfbd144da303e98354adedd7b88b45be2b3c533b31014e52d314de,
0x659e5a5b0be00388185967b039c28e5087201c210e400b257c10b084394a80162085b04dfdd95128a25159fb98a4c39cacb00e12941d916567eecab149807056762e358b0381034cb3f7314014018d51cac051cab096ecf8ee4c6f7e93fa5472e0f380e60784af8daf0016a056585a967012cf55634b6cf14795978156ce7e8f2d6d3ed9f69fc3357ca1f2695a53181f2f313275728c4,
0x7f9fa030fe2c856a5b296e2e94cb33a52ce67b2a5b27ac976b69f659992d8e1c1eb630b6e62f98a44,
0x2bcf1c7e36967b67fe20e140af9b4b052f3ef394f5142fd55f1b7874d41f490b456e9c91e45a49e3aaed762fad9f69ecdc2aac0177c252c02e5e64eae62ca44,
0xe150959e8509080c9d9b508affda7bfc24acf2cf15be1f6161491b1f58c292d6503c7d630955e2b929e925160fa59f0b088959e59da5e7bca454bf15a5ff369fe43d143c44b1a95eaa59e52d0df616c5e8b728c4,
0xff7f49bfd5db393772b3914f06bb672a58e205614f27155f44c2ea9e4e2abe1a8e62ca44,
0x1fe7efe8220858cf21bf6089dd0964021633fc90b19e144258009de67c90b19ec4858cf90424ee450d17f488719f85a1c67e950f23642ccccc085208502143198522477fcf70290a6509802812b3fc5ff477f34ed9f837ab7ff815cdc8702971783463b967557fd1c7718088fa967ee3f6fdee72c69fbdda54b6c30234053e62e9bd8a44,
0x7fa43f18d636a06da5a26b5b69e6c616a0abc04e20b6cfa1d33c983cda7b4f714205cd5f370728c4,
0x1a1277595544a159d6bfdd53168567aa62d025acacf158913b41a2498771891b9dd8d276a2042dfc693bd17810b7c9dc57a1067be7bbb3837e91ffe99e2e5f6cf14602ae5e0da29dc91b095090d0cb381bff77d6881bfd603297b3eb46b14ba53e62e9bd8a44,
0x2252442242425432c422cb921a121a125e50309c7a769eb9a1e8e842500638c7812542004aaa4185670ac8659e02b3d0856acfe554fde555214352472ceb1a472cf02aa59c8684b28aa412d41410c374bfb46e090b50a886e97f096e68a1925ce124424049f96b4df7383a3787096786c34cdc843604b395604699bad680042491b811a4cacea0a96884b393559c4a552cf34c4430a434b2cea52cea52ce85525a50e18174aa288fa894b7da4c59330d1224475750b963abb9a9a3ab8a44,
0xb7b829c969c7e32d30cb7eee9c965a6f698fd34e9567d1dd392d8d8c96701815aeed292d636312cf0554e9f728d2db398aa02a152d0c168d52cd5f370728c4,
0x1d29679c16898db679696be9c4eca8e62ca44,
0x1d2749f453a56b431e967aca2ed2427d14b415a0f96b1b6ce3d5815a0f96bbdb671eac74d634b85683ea170f1dfbe86f855c2b45b3e831a1981e5a8ac2be526f4c73287791e5a8ac2be8ac2e696a692b44899b0be68eae62ca44,
0x3a52de089c0b7e68bd622d1e029c785ac2f06ca5b978a5b978a5b8b9b8b9a415b8b8a5653d6cf05ed3f19c0bb67fb601b16359cfed91705b3274d5f3728c4,
0x5fa2968596a68582a58581ad1ad5b3f34d626d3d4938f22c0dbe5ae6664eae62ca44,
0xa66325af99d8ba1a678de15aa6be62ca44,
0x1,
0x5fb73fdc481cb3f14b3e072cff9c0ccbdaeca65df50324efb133e62ca44,
0xab3cb39f6e76356741dd12727df2cfdd114523e22ae2dc328855c4b1f15925788cafb703395e232dc5cdafcdf626b53e62ca44,
0x1814e12955300c728c4,
0x162ca44,
0x49388acf12cb39b022bdb022b2c2120b091ce342265cdc74c031dbcc594de,
0x156762e062685ac99217fac3f39216b2c54288e2e1493b1fc43010ee56742f16c4e70a838a49889ce26e539b2c699573c9d91961dcd21745ae6a3e4ccb4cd5018e51de,
0x18a3c06da0686a2e8585150d6bdcc2c594de,
0x24cc594de,
0x912b3ab3ed58c6b17e52651de,
0xb373475714de,
0x94de,
0x1,
0xe514de76b314def2b314de,
0x1ca7676b0e522b0a572a5655b653b3b73b4a2172b3273714de,
0xa8b072f072e52e00e0e5cada3a72dd5d3072b024ff01739ac30f2b37001f401e9caccc5dcd2f979b4b95632ac733f174bc56776345ca949463e5664eae0e51de,
0x3dce5eafad17e5f651de,
0x176e6b121bb713b666f6d0a75714de,
0xbb396dac51644d6f0b9a8b4a6e0e51de,
0x1eecaee29ec1add5e57706bee1a8e0e51de,
0x203ab4bab85fd401486a81d217b0d7550423aea3a1aba556347434747ae879bdd39bf9bb303650d3b21515496a7afaa852749831eb7c225abb6db69f0ef5de3be2e86f6c0b1ae572f3475714de,
0x18c7afa8c613d6bc98acff4c5cb3fd709349ba552ad317a3e5e64eae0e51de,
0x3d1d44235111b0ee0608f83930068a7aa6175e5e1e528faa4087211228905170a7077d7abea0dc3b94ab55ce56e0e51de,
0x1800d03840605582828af57b3abaaaa149ee0c75141781bd8a8384bc068015313957b3a22897a3dd2f151d516030210386020c549c02054c383030e01d394744a4cced76521a4a5ed2e672b3275714de,
0xdd1d69315d5608e174bb512969312929516c4a544e9a2f91fa4a4b5a534c598d27ed3166f651de,
0xc4,
0x90774c9f26ed45a8fb0744,
0x1a2d45dad944c30ef6e4febd1e8fb44,
0x1,
0x54632998c9434d65476ac6d1a7bb1a055abe9a62ca44,
0xe918c728c4,
0x2a3dc65758df6dcf759637b5e9191f517a5a269f2689ad4caa4f1c89fb28c4,
0x4a28ee3b515b1428fd362e55d45451d8bc3949ca3f6e228f68cac8eae8e8e833a4e19f4ee5d1d0674b9d98e973bbad22a329f726b5a2fd8a44,
0x36dc25365c38ebd8cb74f9dd535f3318eb2d163545fb28c4,
0x3dd3545a8c4,
0xdb5b5829756cc5947650fbb68e8408ac32a8620e92aea63d1d0d3b29133ea2fd8a44,
0x89699b6c6c0e2fb945f62fda8b12c4b62c3b43f5ca2f717371336cc5fb517b9d978f6c5fb4659de3189665d972103918eea632698675d94cd868041d394c675753551ad4f98bd14ef2a70728c4,
0x2a264acfcc655162f849bb4f9f33d8a6f3b9673a98f9d98be71d45fb28c4,
0x1b052814ec0eba8e3ea2fd8a44,
0x1a2d09857985c9384aace9463c345c70728c4,
0x1f4ea3f50ca48d848db598d9d3dd9e73b849a0e13471d9d7871f8793f8f1c9f6467d2ea75da84c63aa44,
0x7ba472a6c95dccac8a572a38b92c2c6c2d242d834a9ee0f24f70491b191e7fdd9e467a435a704a47724a0642e609c1236d65c20bd22d2fc6cdac2344a7046458d9b71b3646637c6c219557725a0582f4745e8cb7cb913ab9a44,
0xda52dd8df7bb4c8ba489e7045d398f269b2f5a731ebcbd695e46993fb7ff843bfe4d3d723519ebee28ca3c6f710f0e8f95993aa44,
0x506b30bb7e98353d83294da4b4bac6c25c2a6f307679cde0a8aae889126448dcd22537b44,
0x91064970aa067022e02d2596ec64b06eec0ce0f9c4f84d3c313f138f7e20a81922deb06f81881a77b53bde276f67dfe06313f7bc4f2431f0c80f89e31bdc898d389fe348f82319c4ff1d4fce12392f6f789f25ede88e55f3e3e1e101b45713dc792f6f785dbac368a4a1f7e338f59019bee164166d05c682b1281be37c31ef6c4e940ceeffc6f871f77c7adf8d1ffe338e03b8f2a43c22bc1c64271b82180f1a4295cae10578336c4fac9566f800785e203f0558c80d4a6ca5c2c699b3172e8fc7e5865a3ea2f44ba9df2f3537357540ede,
0x2cd0da12ba0e9fa04b51e1271751d9d8dda096e046a18e2f437bf8cb5f066f625c896be0d90b5f06de86d123335aecae0da2448a881e18636244dec10366fb8070bdd10070b37222403c01e496fccf1702f207081f1dd85110ac6c0c2e171b031b658d00f2f0b769766faff96bb3990fb15779785bb4be6b8b50b85797b4be6b8b6cdd6be66f29b22a64890366e5a59d4801cc81ca41cc822d48e60614d3d9c8d30aa7bbbc0171c02889a3b3fbbf8d2db4bc118111f8ea551e76bcf228d344018ae5f3c1e79e5cbf49fd143541161538ae3ae738fdd99b800d7903bcd3844a8c05a06a5c754d19a1bfee3b8c07c6a384507bee3dd781e5f19eb806155baea50f7a8e15cfeee5ac94b2d64a5f2222ce18d0a91f1e9dd99ee52d738fb9150847bf1c82cc7bf1c8f20f455d4ee9578045c44f1d9de91dec2f4d4bcbf21e8b859a891d2ae38de1cc510d4a95c3efb5c348b4a6597258b9f4a6efb3614e1f4b95f570ef4ee1e2aa8cde95c3e0ece35800bceec1c30173908aece02025e354bdc8072e0070d2e130aae0a14716c34da87a701e5e96074b9654b13cbee3cd6237e62ffc724a14bd2e8efcc5ff8e494297a5f58d8c370f2424c2a08dfaf735e054519beec1619af339c019b0a0159889b1739b7711bf2ce02a75b1bb599369496552d1f32d1cbdffd54c89b77588b72f78b75c5edcc6dd6c267610a0d0c0cf51e5c827ccfe3da7cea7088dd99d94cbad492da6ed6c34dea6f6de,
0xe4d2d9035978617df70d55767b3755eef77ee8d7900192e2ca50a362cc6bdc00c9716528548eb054b70be9652a98ae1e3c056b187ccdabbe34dbb85bc9e2d6af59c788a4654bb3835abf06c01f7f674f9b7cd81a2af35bc9f6af33997bb39b2d3e1a65e8cbcc20792f48b37e429c6f2905afc591a96c9ae581c01a2434897446ca85e8c0f3273754a6f6de,
0x192911122718493c349212dea0f122b70ac41e839b3420e11a1b6f6b44928a2f70a561d68cfd6e362988c6f5b8d9b092b2b0eb1b7d00a2cd1df636242cd37a2aa2ebf2bc6f8df1be4fe3c0c0b2bebafa696f0eef07f8fefe4ca5777f1c75c09f32bfeee95830a368a8a8cd67cf074f4b72da3a53622d1928a92c2d2e8a9b1d70d3ec2d2d5697c38f114a522d65a7be8a706ca6f31fac6d76fc697e352b8d2f8caa554be9a561a9ddf235dbbb1bdd8deebea2f44ba9df2d37357540ede,
0x29ea7be89ea802ffa285fdf547f4dcdaa71b58e594183cb003cccaf0bb0bb1b58f9536617690399c2f51f3a3ee1e66f13ff22edf59a70b9b256a7e4511296077aa057746332c78c66ed7c55578d652ef7e70bef6f30bf96b28e17f26174b7d6aad2914529429a4448ecfe4a22b78e9e14d14796170bef288a91a5ae5e697e17dc3ccdebbcb85dba4573b3935d9dc3ccdd78cdc9b8218b3697e64b70aecc6b1b4b72cc858537c6fbdbb3909e10ffd8537deea8e9f15658ac25a9948b689a7afd3bc1d5fd85d9ec77b7670a32d27ccd2ea6f862889988969c8b759129be11161116118f9b33b10d92a4498cba85a4a6f6de,
0x10d66deac35eb481191a245e435f636689142430c8a37848a1bc2d98444d2a6130a3446208f8c7669f0f0f308b0e3ba911d5c35e3a96cb355ddeaedea6f6de,
0xd06a2ca059252c92b56649508b1a908b1407ffff5f110a2086d4585598f63752d6823658c89f33584680bbff76c6b1e63cb303f3610caa4310f1d802c91396489e21a6e0b0b244e152c913eb412c74ce6f8a93767ee6f360a98306de82589a22b9905408b214aa747a5d9bfc1566502c42d2a8e6f68c2a03cb4ba3cc42ccd25246eeb951621276f746d28a23520216f746d1b4e8da3a90342216116440a274bef3b3c87e59122ba3822c10fe43f7434dc7934e8c09a3e8fa5ea1a6ecee20b3046866164150cc110f79661efc2cf3f89142de767212223bce6f8ec45d9e007bf3204d19a659742cc174723e445306d0dfed187be82174723cb1b2ddda521a3d145ee12f1af990259822eb18360f7b575b0baa6de5452246a648228abbb3f5207e4443474f1a1aa1c0c86451509aa000a46073859f4e379b01ad04f9f4d64d903c0c08890390ef35ce1d9a699e8699956936cc1a42b57c5d4ec737540ede,
0xe8deae5b7f290934455313327bb05eed0c8eec5719a1a3037d09915e84c4c30c6e85fafdef0d1c64a8e2a38f2818d7b888a97084618de4d42aa42949677a46266d2259ccffbe8abc597675085bd231354f96b44a120dbc2873b7ca3f8427f77efc89311d2904988e811d17ecc7948927899277ec460a4013fbbf7d1f9387ca07e5e5e241a759a1eec0f79a382de2a68e59a391f75305845dd40d03acb57dd9677680b21466f7bb594c42aebba2cd98cfc8805e8d850bf2a9535bb23a826d25740a75734dea6f6de,
0x16254f897b815e2d735a49d9c931d6a9ff27c54d82bac1563615dc12d154b86373408c9017f24ff351fc4c040d47f70584b725b9249cb0b6871d715e90054b471d6498a5a38eb24e4a44db4293471d625f8f250225c8fe7f1f0875be54d8eb11fc75372af22258d716c52aeb4e3ac35e4435c75c9b5771d6034b1afe4e61f20d8872418e4eb457926d2c6dac1514cb725a0b0e1b45648da49a54e4906d2ab58031457ba4797e02be415f201b952b598f2e49720da7b81b8a6cf23ee8bc6b0016d07aa04cf3a048daa68123179168fb501392f2cd9c56456ecf24d0dbf1e2b5cd0931c368ac7dffbaef2d4901d3d4d80a3ffb36b027e5d62920ad73ed129bac8045fc7537cc0169d4db473a7d63b3c8bce9e1efdc3e55f2b11f7673cb37a084f8b5ef2c862b50c6119135cdfac15b37812f455a054f0a9fa1e2b66f9f742e44829f4460943cfa4d9f742875ead6619a7de6ad73e8dbea1d9b849a55a0a9fb9a454fcd7eb854f305efe5eaf934a9fd1ec695897b8a500bdee5e84b9a4b8e1d885b63b97af70d10858cb5f8eb34f85fa6fe3d3449e0d99475bd09619ba230b2eb5270de4ede6edea6f6de,
0x508d3a06af59ee21dc03599269914db450fceb3630c22fe759b18612624e2af826431334f1334cc409cb357339ac5c8034e24e401a712294b58f65e5bf0bfb5bff1eaaf418d2abd0645006a136b7d47cb05234d1d65678ecd9c35453d552fcbc38d65c31b8a5b9dda52006e556a549440aac6c0ee71e1736352e06c7400264b54b80ad81e2ab70db79c7709770554b0ac574b925c88b925bdac6d805bbbd3b18577a4b78db03b3864d5f869bae08bc33ade5bc15aaa1e46d158ac94406360a9b0544b7942c72ca05a2a156080d84806862486c918561b48210378c44a291a31d98aa12c1b0ce80f624e1ec49c3d8e7834c8206200fe49c26f05cbb3e0767623a7ae42ba551a60a9158a908370991be41d4a2dc767ac69437b3d7441b845536beef8e01f2763efa17f8d7bb7d378d7bb70cc6bddbb16030c28200af0d69211c12cc04b1bc24b1bdcc04bd240da46488387ddb9b6b1b735b3c2f8648387a0337d25158a55515715515f1a6fa5834dc838aa0aab74455a4b68aa316456a817615aa177241536a98ce3c38c8d324b4d8db5859d5be5a4128a5aa4925aa4ad17709a30b3a9b84d1a8b4b56eb4555ae0d8cb4b8af929543041c34ab96c8dcd02c0d9e894b74aa68811265f83cb01b067d3b920834f4d468c6f8143e96bde95cf2c1ddbd8ddec1bd13bb7222e6e50d4eb29be57ae6f0545df7790655a615b2df211f256fa642b68988c6891e4ad3145edffedfe2ec81b0b3c8f2157c5d8abe17ffc1231353e2ff1d9a6b4fe9def20cb16c6a6c52437832c4b4feaf048789e91e7d57b1867251094b43310aa5be90c8655ac6c1852c6e7d830a475f7bc84bc3a17fe1d8dcfb0614f9487122234a9e04a191d712bbfff1bf1e9a9e1c3d4f0e1ea34ecffc157fb90fa0322aa5a936665e2d805415f1a515866964caefb10dbef31788ad4baccb56bcc6b5ea5c5759082d80d14bc2f4e17a4892b62fdc58e7da55633210ffa4ad36e21ffd254f1b766ac7b1cb04d063c54f0adbde413434569f6cd40aca410c3856f2d8d4822c78d23c7e603f9b4d8d8553071a5baf70e3c7860e3c2b0422f061b9fe6ddc597f60a28be06de58048d2d0428577fbea3e54f3b7c586de0692150c1b9a17372818e1c6fc96971bf25a0010818286e60f4c0602910676430609231e9ae08aad2c2cabf030a2ee33bdc96019651205b04e40be53992aa1660b824a27de9361b9f951d1c15738dad5a3e1d6b160dbe62d6b5b7cc580a75989922757340ede,
0x7c80a71d9e4449d9ccb92e57928cf2af79998bdf28caf5bdd648af6722a232af066a856465b443197d2e65d2bccb0266306afbdcda05b78c682f62bcd3904a24780ac574deb8b5f9260b85f24c4f0e293552059a2816a4d51891a2933991a243a7a810fd0087e74fc849a849d49ca0fd79bbd07ebf43e21fae5a687dd9e43f12fd7ce40dc4a4a449263a8933121fc881b8d01b92638b9b608cc9e139c6ad6b1cfd7d131566e1eddc230aecbcedf61fd979dbd0126e1c23881ae5986bb1510463476f70f1ae62f037f2a2c884cc5f23b88a35e54570e9968e4e28fd7e34c637b892c9501861c5a4c3a5c637780dc2b25ad8dde74ce776892716931d8fc28702559dc8d369110fee86bcbfd0ff5837ccd01f775f30a3443f0b5999df70dc7f83746c6031b280ac155551b4362aacfe9b96bf44ee5feb05609470b0812353386e5fc36311b1168cbb2c8893fd5743096a3e2d7e4d2412b75740d734dea6f6de,
0x6712450e18de577ce440a8ade0ad02c2c351073a9d86ada72ba9db656deca21a15a3eaea763aa6f646e7ad754de,
0xdfba9526ede07fc1fc66348e9f76f51f56dfbe15f00d79d2c4f50e9fa2a71398f8dd9d89eede8767737bb3b9bd9ab3d2361174eb3a4da47bdd6c26272224d83e2764b07c4e599b08c0925b3e362752ef758f9b292e9f8e9376fe324ddba4df1b37ae1bd36d06c6389e93f1b13ddb0afc7f19e452c4e192d54f9f6b056d3e0cd910a5c38b1262892e90ab1452e1cc526cd924cd8a5b0298be3bdd26f492e1d98e9ee1d9b92cca5c5d262e4b8fa3613ea2c059923734de,
0xd75e5739bff389d739bff302dc02f9fcc0ee4888fe4d8f2cde78f9a9c5a954d25c30c5f1e6bd4d6d25c31225982759eb54a859ee1fa54f5c3652767e62cf70a3e6bf68fa50559f162310f3b35228da03ccf4be2b66f6370abc0a56f4bdcdf14c6e59eb2a7f236b787bdb5f9936acfa3e8cb279adbd23104543b878a70e14a1c28ddf11c387be3de71d0dff9decad666db9a044d92a2310d9735b5b70b3accb3acf48b352a15c3176dc10e8bb6e172edf8dcf8cf0d5cf2cb8bf8cf2c8d9e5fbb6553ed6d2b2d632cab8363cd0604bd178635b4af8c7c776cf8f358daede65c473e6d16f58292b797d64942c7c7964392ac505156c3f0cab49c1486f9535abe312ea753ba37ad754de,
0x2fed53517045539046a5fbdc36d68c36c86dac9966f8294fc15e5fdb4365cd1b8f93ee8f73f301fcfba3d230a46da358d8c6e6b626b9a99b68d29636d1a4614b4a84fb53beaa814ab49c1686f9535abe312ea753ba37ad754de,
0x229a92229a9a185b3e62e9b4350f338ab46c27cc5d33734de,
0xd7699a7754de,
0x2b4ff63c87e2b175daec77abd5f36075f723aec6c981899f3f9a68669f92151fe4078db55f251f1bb0efb8dd464cd1b09f3354de,
0x3b8b9c5b422d0444b503d11a854b9b8a5ee44be9800d53d301f3609b68040b1f906014cf9dc9a3ea2c9bf34cb5f2c75734de,
0x7b04a921b88a9eb0c55507ac37095844b646492b9b9a53131f7354de,
0x186ec8672b0f97989aa44,
0x35d66d037313882f6936274020cb2ae40d0d5ec8c8f85f6172d8b20650c4433939445d3d166561e278156762c07cb4d5cd23ab9a44,
0xf67b380b20267f35aee89981954c804ced6650062cfa5ab156b74ec5010d61c8b0876604308cab90820200716c34ae0407c001b20018892bfaba7ac809e867262ed0011c5723262d8da337d1b0b16e51ee8d858b72e37a36162dca4c5502f46c2c5b9499b9a44,
0x88c10d49884ac46d6d6d7d7d583a885aad6935aad423fe7fdd3fe74ef9b96d583aed0872dab120f342d13eaf95ca4c91baa44,
0x8eb6e53684a6e838eb9ca0e0db4f98eb1d7d8ef441e9ab4f9073c8f71bbcd81e3ced4f79586993ab9a44,
0x11055610ac0076219e9335a953d48e2da80fca46d4f433d71036e7e84a55c43d0d3cc2c5b9699b9a44,
0x1f608c3b2b20770c47c6fbb1bb5dd639b1bb411e953acc836571,
0xfb546378dee08ec6d3e611b1b4eee71ba6ae7334729fbd3572f1ef8f4a73269b411e953acc836571,
0x6237494c98de108d842332b2e6326811e953acc836571,
0x395e561edc039b9eae561d86ce43aed8b5d4eb96ead2b9a14c1de71,
0x1acf8cbb073b75f3aeda089b4186c8f78e5d3bdde01f76fdde01f23eef00f061ede397069e39786137dd838d22eec2ace2c69108be47c5e1ec20a51d60e5642a9d6d7b156ab74553b79d2406bac9eca3eca341fbadbbd836d53723768613626c45c4da0d148b1bdec45f69fdf117c8f23ef7451361969b66cb4db5d7231170e6993052907e48a47c4193f3e3b4cdbf65177b499d7db1bd48f8c1a70ac7c6f6a18bf7bd4ecd03aa313b4b614b40e0eb60ec9ed51b989ed983138757577b07713b13f0d76d175df025f624b9585c2a9e01c9585faea75e38c92e50d4d9f5de4ca6e69752955de2ec171,
0x18f742c01efbed4dd710885960ea76bfd086b45512982c87944d340819504242577537e7704e26dca6972d490f5c12f6a7b1b7895e5c20b7827eec69e65087911fb68447eef04bbce2cf0fde0f765097a2f2ebd595dc904b6b6c391adb0bd72bbb22641652ebb0dd575fbaeb3af1478fdc41dd43c756182eb997fdd7f61a91478fdc5d5c3c3f8abc7e01606b85e1e58fc8278269d4f95068f3abf209d869b813d3403cca1a053689dfa2b050768cde7ae87aadb0949e70a613d1415c079adffafea0fc704f8283fee0a0ca7f82e1d3dff4b808ac1a1fd0fc9415fe2ff2d70fa1f81c308f2abd9f2b2337e3708f3819bde02bfdc858dec99bf7505e7c812c0792b4eac7b6540017563295b00025766077bfa7c30bbb5b12c795a42f0278b5f6885e000ee78972dca7e0eb1b425ab485d5b94950db475ffcac042ffdfaf19ade56c6fc958d6b7000dd00054d6fc92af1f3ab7f4f467ea999ab1f0c731f0fb4c5cad3daeaa255de2ec171,
0x6ebdb7dc0e1801cc30cc3c392ec31af000c95ecec3f4feeab702f12b601d956ded0c781c0c9322560c59ff25c040710eed78953c3c793deded76f7954f6195dc923dfbd71b66ccdd53d3a13bb2bbaca9d60d32273734ba94de2ec171,
0x38d9c08e9b94f75608a736823ca73a7c2a7ca7ba3a0e3afcda88f29db58eb22fc48befc7f990ebf1f92f9f891f32430461db411870f2b438781b68231c9e483c907a5ad2a7b636bb6e6850abbc652ec171,
0xdd60a1660a7b9854de66fdd9829a075601a810a0748340e9f3d3774ce947f8dfd2438633790f060c8783d052843d3c3d3c26f0d42e9211437e4ebec1e94fc9c0d42e26f219d16660355b60f90f332106b1ed863cf7b8beb1f2963be26563b5bcc14953fd3cb04314953fd3dfb2242a7fa791790a4a9fd9f088bd9ca9fd9c89230e49125229684706fa7c870d2329f95b8d0618c1bba632b621e53b64aeb6681d7551de2ec171,
0xf2bb2fd5c89a7cad092baa81d7b28a572b518edb770f8e75795cafbacb1179989a776ee5740d0d6588b2ef1f450a441a2a8540096b15727228ae8e168b708c88d250d68b32757340e5141de71,
0x3d40dd47406df0687a2a540c658f3e7eb484dfd69c589c4dc6a7137f2db4dffe5b3b096b33cfc050d1552ea0e1af60a9d416052f68258fe1efbdff68e1ee0404d1c3ddea1d150acf101e0e9ea8d03dcd330c2698e3cd31ef65252f624fe3c66e38f4694806c0581307871ea30d200144a010f4160568209f83c41f31de021d8f86990ec7c28011b19745485baf34c013be9852e8d3d7be14d37a6be1472ba10a2e47425badd7b4bafce4e7bd9f193b773478769ba6009e7c1299bd14cddf0d3dd79a73ae69cf1a6a2550003472c567f4dcb13375f7ae51467af5c4a545566ccdcb23dfbd7c7652fe6f502dce82de46b2e6e227eea1d6051277dcdca5f75e7eda5d39be3711fb11ba3d64eff9bfe5734b77509df8f7da3a8e6f1efbe5d4890727acdb08861a76c16c69dcbefbfdb607271111591a86f37b7640d312f044b76ec69dcb8888df7f34c65e6af73772c76ede9d37fbce572fe9d37fbd64ee6f0044073758f63c77d50d597cfc72772fe5641bcaf8e1cf943fff21865f9964eb1836f395b2e57c0159c76e4f802b38edcae8d3f37e8fcdc4553d9328d85f16946e516946d0a527bc652e41c171,
0x1481ded90ebdb20724eaa68d72626f541d74353cfc347575fc343c34f99d34695bf55367aab23cfdd434c9f2715b0aa41a2bee7fa30ec67ee4d7bcdb4715b27d551d43d6622b06f36f916fd786aa37375516fca5372267939be4fcda89b3c1a1d750c0ce6c9bc6f544bff7cc8991efa671ba647bed99e8f7e93a6b65b3dc998da4c4dfba31316b8d6eeef36dd49896b2f9b669ba4a4549dae4e9d566eb8786b2dc754d137f57559ae91ae7ce9bc9ba7cdb8baa1737342949816cbcd41c171,
0x7d96a22a1d10bbd6e32b94a97ae72f4953cdf7ae72f3cff100d61888729bfc7f686065a7f6b975a786b971d7f8f72e3d534a6ad44194b6acd59ab1d6a6c75cfbd271ae24e7ec455bf21dbff3f70422adfad38e2d4194b527865f80334a83d32ec2a4f4cbf01e9ed2c6bfe3b4730ff4f18f98769259979f7ee918d720d938b764da5f8b764da5f6a1e0ee8fc9665da8c390e4f0bf90e4fd993837c983938d748c01a852621460dd861c1af1ae1af3c1aea6f1ffea6cf23d1afe9f907ed421849e18683835c683865e35c381b730d32e1c32e0dc48af857c30334bf73b9e2697953ccbad7396b94f94e5d94fed32e8361fe61e0dd6c32944f5537ee3ff33fec255fe291c5f5ea41443b2102a7aac840a9d462bc840a9d4558c35376afd8d5ae7b6e48f6b0cc3b0c38a9f0042a7c194e4027b317b51560a7e9efca6cd3d03ad4560a7e9efca6c23537c2a6d85583969c231153a17a875b26ad56ff15c9653f0c246c8f2276dad1b54f52aa7e920093554c38648e60dcd0a5d6931e2e66b6c14171,
0x2190e511af62819561a09d5dc5127b5448c298a293b9a0d7b34c9745188a28e3087c87c610f86a286a6f730d4ba0e61ed50eb8077b34fc7c1f64a5bff1f64a3d6c0c230cd03bbba84a5ae030d4c6f73170626055ed7425e1c7669b0cf340c9d066a1d34a80c13d220c3aaa972699bd97f0961b915094214b0dc8abb99364ea5c19d0a3116195770012d9b9878db378166e61c0b373af6a2c03469eab0ea342f4877b3a146c21d405290186a8432961d9353dd8243f2430460dd5ddc0d3e9c6f56a7d269fa444dba91a66970f61f73b87b0f4a119dbe2afda9ee6a9e218d1ea6cf774971ba4d582b10073739a479c3e350771539a706a4a1420a413bb055327e5a5b1297a5a9720835152ea3f252ca28e9741d551296a5906c4a3db93aaaa64f4b34d4bac9a6c561860f56504f28b0db3619a7c988c76e41c12ea00f06747fa0acacfb14acd520e4fd599bd67dafde23f9fbbd30bf5942fc39b3a6e66fec1da6ef482a0c36ea4dc985d5737552062e17582b302034a975962e4ef951d5006602387508690de9c15dc2fb8799bd1bdc5f9e611aa6c32834b052a87a65752b2bbe7c1cb838be55a5a6c7bfd508b0d938362926ffd541b8f7f60297214986b5f6c4ff1161f0b0d29e0d955d08c034db1a4321ad8c3277c320dd3580748957b41b0e11501cc2471da8dd7a860191181d566f7cc446b7a443351e98a41ff4b0f54030ce84ae454250020039103cc41570e774ab54a766a861b930b4bcda453b0a53b014d4685293ce2ec171,
0x95513e47ea271c7d6513a440632513e808f9a4ac062af612fb7b3f098560825c95544f8c29fbf18a0e29fbf1848ada327b7b040e90f8e4661a22a86737589c6278218a0e41fcda09cf6c6b9bac2a9ca0fa31bf0c68ef7467cc6fcc6fb4730060eee90fc6f73e277e2cb955bbc35bba75ebf70950037086fc067cff38ab0d3fa5770fa57b77aed87fbdf40f5da0e8256f41c27ba8e980f34a0e65b61ee080794197c358dc355c65a061baace15065a0e1611aead0f8255c07a83a8613d41d80d70d630f0a8617a41357532ff70ffecfe46abe93ac2a9b103d48f08f08b92d44723f3d4db28958bbad2d94a9db4b658e760e41a2f98bab9a44b1,
0xd8661b27c9d46861b0b46c2b49df641b1,
0x589f89c3949b0a3ab6a4a4d82952d290db04350ed2d821a87696cd26829f67e4dadfd3d4b4993d2c9c9e2734c529db53cd89d6ba4a462cd1d7ded314eb34757340e51c1b1,
0x204e62a147537229a096a5c5e92b68e8c4b56f0fc39b38b56e2d48a3e2d4aa413fb340eae81fff87e04e5eec2fd4d25c688d56d5aade77c3fab7a42580bc0a3c0079dc787905aa7850d45382e927729b9a14c1b1,
0x3c98128dd7470550a5d05723e1f6c6f71d63be161a6fb5843adadbdb5df641b1,
0x67983d8e799b9d894c8a998aa3225d17cc4e9632ce766455594cac7a2c181744ca0bffa559ea517fa8c729312a68b1a3ad47ba516150d3b2d6e8bbea33cc1c35745d9dec5d2275cd114cc664532222d6e693545d720c4b1,
0x1c27853947ed49b971906a4c1a93865ac3527cda499e4bb07752d6dbda4445b9a44b1,
0x1dab6e67b0e3aca3e6ec1c0afb1b057edaa58badc0620a6c80eb5a72111c5eb4ed218cb0d990eb5360c64a6e1bf1ea6e7e38ebfafc74a7fa9eda5cec7ce5371ec75f63e74f141ece9eca7ec791ec79e5129b5b80ca3b4b4fb72e370970d53b1db8c94dfe3be522e5486f6bae269a6e3ad69fd8c4058ec7fce8f63c37e6c94d992d3e64a6ff1ec82332fc788dc5ff27511f7763be7f969fec7767d847969ff2e2e3afe9ea6d854dfe3be4758d5739ef3e7837f32bac8118e7d3c234962a9f56fe11875d24617e3d8ebc994fb9c4f8b730c4d6d789d53d7dc4c9abee2789f56dad9815a3e1cebd5a14c1deb1,
0x1612a12f0894aa3df6237c37ebe3efd0ebf4abdb0dc00e1d72af36960399d254e77920540092a40c3690061be777efd4bf7e44fd0691b81ed78f8f5e37c787af8f8f6f1f1ed8b873e3c2308ef1f11be3e237c780e771865c499b974fe1a321b72356565ec71ffb563229bea235edb5d41dd5b17c9e2fb543bc5fea4c1a097dd1306819f0f7ff92962ff9317c891f262e3df9c0c0dff2b4f22631af201bc8d8b81bb95b3e6f3cb976368f29d95f487b0cb895bc8663d06ece2066c72dcb0c1ee0bb944b1ed96e739fc419dcf11fb997a4cbb3984af9c0dc0102c2e5d1d76004ceeb71a3b6661976fa94076ba01b900b8aa0736dbcfbf3b0dd97c59ce587b3ef3efb2e3df68f43d111a2a9a5cb6916ea695537fd34a805354a9ab54d12ee73400cea0c76d20c5c0cdcdca8fda686ab99b997133dc4cddab3b916d8b8cc9a7676b726a8b41e8ce8aad1e3b82b474598b720c4b1,
0x7931e9269361f7b7e28674c30f507b206c971eb2a0f4d510ee377aec20fd8655db56c64dc16ff627b6b6bfcabfb305bfc6397ab6ac01fffa86ae7ff9af8caa99bebbe35627adb9beb735dd8f9dd69bf148b6717608d35b1f33aa6dd08be6747575d854cd4d28c2a35cd923d9e54ceabd516b472a73f5760c4b1,
0x1063a70e56e1904dde22ff06e9b3b1b199fbb2bae5667e495239f9254f651f651c1deb1,
0x7b944cdf4de4754ddfea97a0c208b0ce4750c74e539863a72ba7627ee1175dc94ec74217345eee273374aa28717beeebd1e90d45adcf0f5dbf2f8c3989cbdba3a80d2b2be32f789f2de9b9ebb13dd4f7b5d4f487e6f0cd77ea170f144ca2fbb22cf07541e6956fe3d77e7a8bc4f53dadaa07117d94a81fd2077b313a07f61a28f4f5db2b6a3f1f0fc721fc6506bf1fc712fccbe310f2da8d7a3d81a8d7a3d452b7452b764399e51ec94a8a32efd67fd951b21e2f433035cd89e2f48dee5a8ff8f2065ee060c517359ff66c6d5b074e439721d39ca95799c32359472edb1bd9af605ebd3a7b2baecbb771d3e368ac5dd74e744562c6b11d3b17751503a7a262a2e6b6fabacefaba2e76b2723aba6eae7216b4aad67544207262956aab582f4745e8b720c4b1,
0x4439767d35218ffd6a6fb5fed9ffd1eb939cacf7e50bb9c4b51fe467bf3cee826418b27aa3fc88343466833bf43f9e86aca0996e7f73902c497f45fb9194cb3bc1baada1b9da515bd704b76facb7e9bff4b96d955c1d6d231efcce4523194ac27afa4cbd48c888a66bb0b9dfb3411ecd03dfeb512465a24a89948d27df8f676fca5ce9e47f3924583d334d10fa669b84e545ba06a2c307256cba53e7ced65e9b598cf3096f9a52e43965ed88ad1db65c6b94bae358cf8bf4dfc5eb2f23359f7fdbf3cec3bf3cedc5ef93c7cf66f0f2a65413fe5a076559bce58473a6ebefd603434fbe201809ecdd05167b6a09ec3fb3efafbffe813bfb04efeed3fac29c3c82b2c3e78c3fe8f563fac358fecf013ffa3d62edc766bb6588e86c175f1d37b013e3cb9827ac9cd66d27566d0970c3c954c827e193318994c8caafd207a2f64ad827e7ab203b5b400009f112e80000361f291e6d7027deb9ab91eb14db69cb55853323c5ef503f209f98e18ebaa55402dda1cb4c082e9d010aad96d717f366c47e7b25582be7a362e9382f46c598b720c4b1,
0x2232364ed0d65bd407a69137a076600e418ebb3220d52443ad838e9dd9c3c47048ab3c3b6acbdbdacb567ab3c807192661aea3374f6d82da3299b2321490328cd926445208ecf66e9d246644e9ea3b0890f4ff23f94cfe6eb9294b8e53aba876d634c80bdda5c2d875b5d4ebd5a14c1deb1,
0xb4b9788a17e3ee44710eb911d63db9720e3a1d63c0c3ac7bd8a289361a9bf8f4d067172478f38b8eba69d075d7b0ebba0e3af65a7ba0e869e0ea83adf372e27cc75bb0ebdcfd37715b5767501048ff8d2a56cbdfe32b6cc56e190a85b755e9b8bab84683370c888b16f1ec54e764ef317756b9a20d760c4b1,
0x112f3b26d8f4910886e77c5b972e670eba2a697c707433e69cf6fc5cee1945edd479da7754fdf1dd52819dc8371777568b21b32175443ea886690c8b2188772fe6f4f77a44777a4039f7f57e0d3cfcb601f42f3cfcb601e4203cb601e2541f4d0113ccaf21f31d3e621dcbd06db6aeac08a17330bb5d70b0e0db501acd5078433222da6ac7c22da6b4f2c75720c4b1,
0x229b22ad936bee2aafa55b2e37dd4d90c8e34eaa9968d54faf8aa7d5d72c7133451b1,
0x1ba84dceebb79c33709e9fe00910ee0976ef9f976e0570eace1d53e4a2312dc08f7173c388c22e2b109960ad3201539b9a14b1,
0x92bf75c6f7554ab55367b6a6baebb6caaa36aad1b0e769a3aa14b1,
0xd61364e04d9071abc09b220ee618dac4194dec9670faba9d72c75b345171,
0x4990dfe21ba692792dd6cde5109d19b9290b0ffe4ffdab1a86e9aea86fb899f29bf189deb66d89e9bbb89efdca5fdafc4c4f55eced7e2627aad330336c1b389aa2baaf0c6f6bbe057f287e8afefc51c4e9814c2290635fa8655f2180e55f41dd9ac2207daaaafff28c6ff207cfc7c7627957d55b8709f9dcf8b95cb87086efd7621b13848afb9f1828d77fef87e70627d76f8c15a28d9f84a7f35df0d7751cbc3282052472e48e6e6852abad262e71,
0x2941c95552681c10888b2550199aad02ad5725dea85838b0983e50bfa4a78fc31ab7b380b4fe2aa105702632da985349527e726164bf949f9c2c545615215698991b326efa08471e340b87377e648387c05992e460d9fdc694e1f06149ac8850206485e1658542b0b24ac2f650b95c1c3a53530e08381bbf39e5b83335570e5556842ab878085937de665b99085501ed79dcad2e708ac5cfdaf92e00aa5534a5556030d17bad97c67cfcaff7f1a57c67cfe1c584aab6bdc7d9ac8a3c7eee8acf9e55e2fc3f2a9b7f896b7ff73f2b7e00761f801d87e007e155fe25c145370bb755e0a0ca4df8a13dd553d99581949bf0038930aaa7b2632fe3f6369bfbfdbf456f8c1f2abfacbddfc44e1ef5025c5bf231971bc5994abdc9efb90da7beef8d3df77c74cd44c9efe3aaff70aafcbe64cb8a3cfe61dd99f8e63219cddbee98e23bf68ff70057aa8502bd54f180c715f2f719c64491ee3213760af11d23e100224e70571573769cfe585dc1333fd31de63057f1e637f0c799467ec601464e781b37fd31de7740a31e664b3e48d82f1a1bb18ca2b4158a5542c98cbada68e6e71,
0x3fd6401870bad3193f70bad37f5d7f9ebf90100219b6a6012cd84a8ac79fd009829454c60651ccbf7f307e94d313bd97740015532ece3554989ddc5f64158e4989dfbb18a3e37b8a3e375dd3772837799a86ce8d544efaef328daef2648e6e697528552e71,
0x245fc38fd8dc9dc4593b983851164ee60ffeecdfe3d9b1d6d560dddc545770e0e053bbe0f156ec7582bff4fee51c1c715a39fd5401c078d15897b3cb7e9f79fc7367f27ebb124656a8ca7aaaa617c8849ca4d1cac6ced2ea50abad2e71,
0x1e1242524c3832bbf27a45fddcf815f86560fa6fe7e2660ffe2660fd370ae0ee1ea2c77e7ceecf489fbbbfde4baf07a6c6d37730726fefc227c7ec2fe7c7e22a6fe667fe5327a9c4dc6e99f4d9ef77713534069c8dee4cc86669c8deefcc152fddf89ebe54ba7b5319193d8aee4f75dc56b48a2b5a4d8d4ad0c990b2031e323267998c69cdcd2ea50aa652e71,
0x745c7eacc647b8e281dc28e3c6dc7dc35d51c69c35c60285b8c04e3c77dda5811a7ac73d5eb65613eaea55b0d575b0d345171,
0x3755260c421603a20759087078538ceb210e0f5bbefce33ac84383a0430b0485a4430ba4a4c1dc785a160d088756dd90ead060d32000ba9600c09980046264630783832196f8ec1b418cb7c7703bae3100591c8463bd071a4f97b772c34f4643059bac1771bbeddf25d72773d4b39332b1fb9eb933258a485820282c2966002c76797904a5a2ea46efeed069e8bf738702205999acfd3d0807f1bbc0df61f377e8bba05097901002c8ac06eff292f2f4f212377b64dde40ddf9859a1fce1daae1db3452f770ed5cce3733dd810886070ee6f000165c3f9bb87c69b3b87806cee1d0b4326a5aefcdea9fa3cdf5de83673180b265e68c7aeea9f19d0a085d954fe6d53c33ea42e6867d43519e48e6e68500b35ad262e71,
0xa0791a30ae80779f6fc15a4e8e83471530d1857460793fb19aa9881e071531a5dc1526ee34e4684268f27f6334723e5e4167a3a6c668e59f99a6c6a18cd499258c4c6accc5549a94a4665fddfbd2f28ce8e434741a30835d76988d0581e32068c6ce6983bebb367d766cfcd521aab24c91cdcd2ea500bad2e71,
0xd627641d7d58d1d663ddf8e6269c17b3857838eb402493aa9b0a8502fc7c911ffe9e243ac086b23d645f7530d40491ea91eb25ee9292b5097e3c90ebc28964d085c287bf29f7075b57528be2b12a1c6e4211221a37eab731b91ebdcf5baf764519eedad8b4b5df5696bb92367d2367a18ae2bc8b9aec8607557d367a100be97bc534750f8c4c25c90030fc91f68f8c25803044d1f184b218c25e800020097b83ad8398fe1d7f8fd546aa8aa96e716b9b996fc6aa6b79928ab7d5687dceea83add875a77b3f51c75a77b3f029decfd5687dceec68e7e3f76871d73811ebb177ebb1cdc82d2ff625d5a14b5d8d516bb9c8af5d8d6bbc692d08c6ce39d4ac106b48d9f9b9d528cf24737342935ad262e71,
0xa639bac46d0434262842b4631e48c61f8edd19cdd36320c8c1f4483b7268c928a9379bc681f378c4c0303c1f45600b07314c4d25a94661e5fc43515a495b8541cf37904822891e52119848a17e2160f8f71fa00c61c192c1921127f1db9a5aafdfcfc4285936de488a850a13f643b7eac02221c0e84fc76fa0eddaa85150314342150877710bf5086bf4ff23f07f4ff23bf10a15fb0b438da1dd8514fd7e5f117a378de45e854107f109852deaa5e420a58d127c9dc93dab24b9323d53a7e69e86a52d0d4e9fe4774ff48874056d4836dc4bab24aaf914b6a12923024a5895090986a7e3b7d4c0d0fdb6f256aa6f4ff23e46a3b73076f75497482307a67b924ba3fa4aa3d3188496aae8a31bd1fb4a871a427b0ac4b711a87c971d9fe4b9256415d9312327b92f25cd112dc5c91fdf9d4c0637b8b9e469aa5c91a5ba47456398dfa7a0dbf1b8e0a909015d498e0f2c1818a55f557f19e71c8c0c5150a87bc1a23cf150ac821213afdcfda2f2f487b3f7f4d0fa7a878ac0df20860f291fef05160f2bf430c4713189a479c3dc88374c9da344d3fee1d9a6fdcd3cefc71fb88bfa333fff5bc88c2c760c45ee1fa298400dc626f0dd5c900d36afe117189bc31a72506c76c206f1eb20418061b1d80c368f06e5ac760dcb83669893b9719127e0f8ec4dfb97220d412fc912f30cc7f187a1aa4b61d9ffdf3fe235de849aef44c751e4280202894b0cd9f1debb36284286175dcd4020535d8068528d994638cd495a9b5bcdf2eb73be5268e6e71,
0xce20ead6637aba2b31b5ef72e7cdfaf7b90777ebfaa39fafeae3189c4603746c621c6304281d0a34e7540de2be439d5460378ae37cbe078c15c0f2dc68ac0e078d021596ab689891bab8cd5037e5b81c54b5fc474e737048c2efc60ae4464c8cc62605788f1540cc731f39fcad4c137d345623a470aa302bce4550b11e7dc603732d6bd1751392089fe5d1b31e59c6937f2f98fb2e6743f93a47b2ce055abfc0326ffbabfd98f2682a640c63829c96ab71ad6f9c7c2277cee466ac0f7757ba71c3cb5ab8c4df965ffa8f8035d4ea75b035a5b5d4dd8b4a1950b2e71,
0x2c5d4c5a54539e4f26d2a8928706ba89823f27e8c8b615ad69f5749a3adbd9d6b5a7d5d4e93475b575b345171,
0x2156d7b8db3b5dd3a4d9daf79fcb6bda7aa16fc33b5db5f4833b5c31aa79cb76d774887f910cf396edaee97ebc88796ec974da789eb3e3b4a32306186ae536bff7563a3ffe8d56f0ceada5aab4f4e267b55182ae90af25adf3cf12f8a6d371f64549349c178af464cd1dd7b1d229b49f3ed3496f46b28d9f9b841444ad141585de85553dbd90f9baecd9c5b94ac9324737342935ad2e71,
0x1a9156b7aa7cf3dcdaf04f8d29feaa30c7e3918fef256f52e3eced76abf757fb8b7cfe609cf3ab04e8c7ec138139e356f379d53cf77c7aee28d9e87a3bca1bfc9e754c5e50dfe4f3aafcb93ced1ee3e7710dde6e21b6d7dc81b90249ffa05490da07b98dbb779f2f6ef66fe30a3c6ade60703fc51fb381c52067964b87971ae70851f1b3b54a156690b2e71,
0x131a1f21534e07e54b8060200d2fab76e4af54f56257ead7799d76a98202cc8d016646b323535aef257244a6e0cd39b9a142e71,
0xbe40b0d7e8a4537eb671902f0dd75767c25d4e94,
0x2d194,
0xae0318c36e29b6e7b9475fe38ebdccd5f235e2fce53dd36b1abe6a9edaebaa51aee3e5a3fc916c3ad82916c3ade8c8b61d6e76a14,
0x6cb0680b874e1fe9fcea239d7a7f3ab2f240a9b86b2f22e53bddbb95cbb2df2021b71cb4c5c9ae40f7f291eedda3aa78d5037cee5d12754f869ac32e0374789e2649b0bf8dc36a524da3c4fa322d875b9da8f5fab3067539aa14,
0x186ec74995a418041969e188a0d0df4fd69f3a4ba9d32ba7e8e060bad3ef2b35b3451,
0x30dd8e5f279370d1581f2f3275451,
0x1acc891f0372410d11f0b11d0ad5108189eede23ddbb95aa0359dd020c030c80e9eb2181989d05d3c356116d5c0df1ed5c0c8b45e27f8e07e36af540b35adbed2cd6b6fa04ba9df2b3275451,
0x402641a197339493986c974e21c923a77e7fa0feafce3310573a738c15c15c0689d3a17668203121d9acc104e4345381a1b73453ae9c42e189d3b95d38811c27d5d1a7cf0cd6b4fabae5668eceb959a3adbab49b451,
0x4180793eec0b34300fba201a840b940f9680a61b930c0d0ce4e505d6df11409753ae5664aaadb5572a0bc37c5d72c75451,
0x619830e7e8b02c1c37b3e45bced9f53d77cd50d93c4e53c37eafc2bad3e729160583aa80e36ba9d72f3275451,
0x100e873be2700e85d380774fcefe3ee8172e55b3451,
0x1,
0x1,
0x1,
0x1,
0xa754b1,
0xb0d8a734b1,
0x1,
0x1,
0x1,
0x1,
0x95277d2d14b9dd19d341a7222bf67473f4141ba5b1f641b1,
0x1ce2e4efec1b1,
0xff340e41b1,
0x559ff8e86b87e9e29834698787d9fc30e46b8635f561f671,
0x161f60e71,
0x1,
0x1,
0x1,
0x1,
0xcd675335a4eb49aaed4c1,
0x1,
0xa9b7e9ae6ad3ceb73b97e4ef55d30b53e75943a39131af671,
0x18159d5cd6a74ef53ee7173b5c4ed47d4e9d24f4affb27a4c21c55a4c21d65e1f671,
0x17ece7e71,
0x1,
0xf1559f89ce93ad39da86d104f32aba2a114d0ee10e61f671,
0x18000d5ff653b198c946b1eba684a89b7bd3abac8403a7ccc744c69bc31c34c3a263e54e0e71,
0x17ece7e71,
0x17e71,
0x171,
0x3a36465e31bb98d70adac02009490080addc6cd029ed52491a45cc148b4ec238fc5611c78065513ba3039d8e68836571,
0x109dc8213b88771009dcad8d925c1212dc923f7e37246cb9dc998173bb1ac6f1b0001971bc965c6fa9f09ea6fa9e077484a90cae04f569eca49238a089d4ef0e8c0e7ba30320c9853ba302039d8e68836571,
0x19ceeb4d1be97ee92a4f610f1bee24d271ad9addd8dec6c09b4f5f0e136952ace97ac06e908649d9c74992765265e6d560b9d02f4745a772275734c1b1,
0xee3ddb5ebcd0716e41f8d0c5d0c5c560c576d29f0dc59ee2e7714ba9b8a5c4cd38a9d2e72d31727573441b1,
0xd074449ef503f79f4218dedfbc858b5979ef58b5979336d4798aaa3cde4864aa2cdf0a140f336f821c43ecdb5546f7d03db30b8bc104f49479a8898a02f5e2e14f71709b30503cfdc798a44c5fcf0907f3c222c1ecbb63e9fbe547d3f7bf7669ebfeefdec7d5679fb99b58ffe0d8d48241158badd433a3fc304df8ec92a47f8fa3fdf1b24a31fff1c95b2b0239a726fec38431fff1c95b2b38ad95815150cd5e24b76da82bb0324b8584d4d914d8c5ba9e64a1444d4a1f65fbf06c7ab6715077642e08159020440fe195539902324db84d98558193bde83274324add6043d324bb5e1c736003ec80699d83c11e987b3b18f5fce1c581419c980303581819a75000619a081c8cb80529f4d038d6e618d6e136c5e283313f062e4626f23e27f8f8216f6d0be2d32d575441b1,
0x6c8cb3a039c0d8dec9740f77e79c5c394ea1487dd500e7b2843d83c07239ee34f667a0674520970003785316060de408a00783df4820229a3d608d58b793d21f72f8a02c795968300f39df1ce1000a9100f00727e0243f500de0163837958a9c9fa12090fd0e77c8a82042037cbbd040d00487c8aea8425f95d78b4281c5e1583d82825d1414e9fee5c5714c3fba8f60a1007ac881800614f702260f98574ffdd3ff088b0bd3ff3b22020de21767cbcea01ca0e76b1065df07b320040ecd50e40790f676076400e6456baa7cbb322c3cbb80eccf0f2167873425dd00e6b3b2c28554e64021646164308e50b870bc285e101d9a059dcc251fb90bc199bd48cbfc232f8e70df657f932bf051a45e5c1bfe381c2c196307dd5ad83ec60fb3e36112c882bc9421bf205b0cb0f6100cb0fc625a1be0df208989da793d410de3d6ba1beede110fc601ddfb04579e50d0abcf2869e40b07914002af11b0d0db479c6f8d6e7de034828fe2b9e4ef607de376bcb28ca3ee5465193bc36c60dacc7a3571c58f0259d3cbddc3af0fb377935c797b8e1d715a86b3fb34ae777f986b6fea5fdf07f83e79f8d716dfd49e5fdaf2e4dbe6d1558dee6df8a3c606dc5852e097ad1579d8659b6b1b5db316aedecf1b0f2d5cf043f745415f1821e09bdddbec0804ef40cc322b3637bec12eed813e47a8274976f2413a4c976e1bc5b7bed9d93ae8dec827f8eedf6013d7be8225f16deffd1970d020d04ff1e0c360f7bd7be0ddefc5c0f1f7fcdbdffcdc3c1a078b09fe37a689bbe6c5c0fc19d70a2e32b2329d72e0a5d732d97f659009de3f09f78fcebbc7d2453de3e033bc176776bf335af99c2a3575d1a5d911a85ee2e75d7740a94a1bd72f1825bc6a1739d0be8857426ba1faa9a28e7c045b4b71578c18829c295c3f06e1c01e5e70779c1de3de70716f83a106f8b643424225805178fe10df55feeaef1d834b772fde5fdcbfe0ea81872abfcf003ab510c838a39e192e0d5959d96184f4cd72c793c13f0e10333b2cfb26c09d43e2a87d5aaf9399668bb4c0532cd1769923754c1b1,
0xb0c151a8cdf82a3578be01479290717803280420593d706eaf5c17a993409658382cb063549f7acd456fbfb68ac41f7f77edfde07e4b50220d46ec1fcd520252ac1083ea9aefceba5241fcebc2e44ff2b7dbbc4061ddf9de40bda40bd52a004054d54a703fe327782762937ffc32832a7c3aa78df7dc0f8ea1081f1d420ff73777ba9f1f7bdf702a7c7dca9c0fd330819eb19d4d65c1c52620faa4ba9ac70ce605cc591f9f0812e61c3cb873a4db4318c6cd919db14d60ca554e93373441b1,
0xd062d561e21ab7ec51bfc7b146d23fc7467937c24610cde393c825d01ce1778fc70866f1d7c6ff1c492ba8fa100666fc1e6e0c0666fa0bc4d9c3cc07420de9d4378e27583bc8b71aa083229cee5363af83f27eb3854556b4ed06143aff1e0df14a6e862945078d7779c837efaa6ec0577675ddf1f99880d06a2aa8384dc02605f18eba8a6f43df6ba33448b8b6205f33b6bf075fe6d246c52e6e2e72f77e2169d8642d3bdc9d98d6dbe6a1ddbf2932d575441b1,
0x10a42e162b3828bbc907070907388bc9070b39d0b24533fb93be1c83a67c871a214cd412ec1e17e17617c0ec5a0f04c7c7e79ce305c68976718f892a062255eebda7a9d66e8e8fe7249d437f13f934b8960972121bd07b90de01f83dcd95e31baafbf0745ea389825c4ee0830accf4fc4c12e27704185167a047456f409e8c4f43e9c4f5333d15a8362e7aeee6169f8b43e3a9e4f20d8b5efe3a153c113e7e6842f27e13e3822c2fce3742f0d38a1a80c60d42e0c86f33cbdde3cb0d5ec99cb4c40c391782c0c6318361631e022f0b61bea2e63aea77cb35aea77cad542e992547ad754c1b1,
0x134f38071dcb1740f6435086426cec068af6030a4d3301adb2838a6ca0c53eae8386b80d6e31a29c7791b9629c7791f27ca1a6989b864288c8c191a852ac7735eafb835e361bb995930940995a74aa99693b4d43424a1a10bd5986c22ac6fe916eb91237340ec1b1,
0x73b440a9409767011abe0460a88b1df0bfd341802f4c97ecd321068292bf60dc2f06740656f450fe251551e8c5e81506c8104aac10a8a3b37d0182642ad2c1fcca3847a84d241d2277f494ca3ca7419df28f29bd67a06a4f40a90f2d00c5520315456eb597a953a1a4ddf35ccba4d09669c4d6a668aa6aeb0c0c250951ea0da4b50ca492066a7a6818d2a502020c6914f020a97a00607060a0e09030838380868d2776a403e000a729a08068ee6f9af06fbcf9af06f82e0c7831bc4945bc49a0c380180d33c961a6bc998dd0008d9a779797ce02186d58f37980ad793cc1f9a97dfb7cde79b9e10d0be7cdc862b7879828202d63660f557c179b85bbcf71034fcdef216fb9fe6f790b70002b26404c78edde3bc14ed489df8c77e3c1a74edc054861533c05b27616f494b58813b3681831d85b919206eb83e46246878d23c602828303038290040ba304c447fb7702400b5ae0311fd240e4309005e983fc9323183e0963f923485e0ab2d1c87cb764133205b34c043161a3de3c016f1da63e6401f8252a7c80e50c201a8244288428834f1da144648600901a321bf1862df34e18a804315004c0600844afc5715f0afdbf3b7d66994732a94d30bbba177d66994732a94d30bbba1182131c9a05b7ad468f1a13c7f4d3a3f2042e91f90bd878c34dbdb7bb7699835107ea83d63b2a100cf1a11a734b1d29eb50253067a864ee3b78c85d084174f16409a70263060f77d665bd70bccb7a22acfd392d4a69d2eceb6653217ac8c759ad7816684275eb31e8bb3a025c4281042face5a812c217ce815d1f5a768274bb3b30b9410262c8280c081605837ca6b8c073b29e906765b2e9690c7654ec093373441b1,
0xa77f33181fcee71500e715409709653038d50fa14ba4095f34b54c16430a952c094b90fe51ea3e55269d6521a68d5ec76a990a934e4217fa6f76e69af791dbea91191b2604a4315fca1d0157c8aa6056864488a8567d90b67feee5bf96197fbb96fe58210f969241159ba95411660a15eacd8266e852a175c8f590e85a59d482d20418c8100399c12cbf623c3dfba0feecbe56cd6723b2f95a56723b2f9658b2320506073a03fe15095f3f203c374695b4695b460d51f0b8a9a392d64abbb1ad1fe3964ac2a50140fca9d72b734c1b1a6f6c1b1,
0xb93628d111dd3c2041771bd1a2d8e4a31a82c5dd8de1dd41e37430c1d1eee1e3868f778c1e0c3054da56defb568c958db54960bcb02f2f8d8a7801257e18797390ac16b3d51a73e90663f1c1302a0e0a43e073cfe61d4dcfb9894fb95b44c3e918753663ba53837ac23c906084560861d593ba38ee07921689b488368049eb279adf9d70833b734b3b734b714d8b55bc53536156f7b016ab78c7f677dc2d3efa3ac59ca66acc297882d1e2cc68df4c683d1e1a32dbeb0df45b7d9a025c2e62c0b4b95405833aa80b06e40efaa0ba0aabb5f0ed79d045ddad46700c08101013555354fba754da8824cc0f8011c5372d552de05863eb4e9d8acc4a6eae410569d4df94e62bc1221bf8e6ad69ff35ce0a08eb94f2bf82f9fcad3ad3e6bf7cb35adf80859dc75e8486d9fdd790e54fa77b67e033bdb3f15951eb953f04567af80aa43e6bf5a7f57a28379aff75d69e438ebbabc1be4ad3d3bec7eae24e2438b18933b99ba4ba17e38b19e64507d1598d46d103305e62ee0a893893a4baf43782849746f0767c49c75a4bd95b04dd843095803157954d963c75f08612963fbdfff1cb1fdefe54919964ad52548f8093c1b48d4b65d6d33d521757540ec1b1,
0x171e1f801e2020ac960196165c40e3c3fac159b9237185611009140b8f1c0a8867565571487f73ffa6c3d663bb0f58bef6069a5759dcc1ba8beaaab9015788172202305cb1bdd0223ba000951a621071ac50344004a558ecd3a280f4e4cde26afa7a002305828205dc2070c042aab2063b34f1ac3b8d3f18d01dd03804c0131a2525c76e15a713df718d0438d0cc57e24963ee1292526c8ae955bfb2ade15697d4cfbe348ad4d2e15ab7ea4d37069c80010863b9069e0f2c7745018a4115b28ae196ca2badbcfbcee8b1791a7ac4269ab5090ce41a404c6d7bfe1635cce60db51808ad8ed5b1d84d011aa4ad4111a2d44a1fcd38158c0aa07e849dab1dd64e4a83359392a12a0e0c04bd825ac81450373c58ef7224fb934cc29be26a0cfa4994da06a81c169d8bba04063406371a03b833e98cf73d60785369d81625cbd390f2d3c0b13d3960113d02a6d69d3ac503fe4086e29ba2c103f45cb4f35026843d6940a76929095edf9ace95697f91634d3ba40344451bcc5ca067534494b44baab7338bb3aabf35c92837c1a107059a82630507068c0e8243460e07f7a0856690ac8454482a3552129ac9297a980698aea4840c9b8e3b9721352e31ab9d4cd7bb1b3966ae3e54b4b2457fec8df924f74b7cc876046ffe59dfd2d24875cfcd73dd85f181233bf85eed8e85d0a252019922aa03dd5310f3893b107ba97a262a97837e32093ef3a4de7697de7c115d626665f41f2fef3fcbfbcf06f92f2fd66f3b4bd51840f2fbcbfa5be773e5f36797fe5fd2f4b53acc5e481d9da3fcc8ac749ca5bf5b7749cf941b2141892abad60e8c85f3f921d4be752c544c5acd19a75241a3c14435c049f474079da370d69f29d52d01814ab1a775803ce9ed063cef9e8d094b70c529de4a169613c185a94d4b60f309d94d090705c3d4d3c1f4b883669893c1bf4d4d6a824e7ef24634349f7c6d0ee30c1fbce7affbbf77abf877770b1a65b9ddeba0de7affbbc326583d0b1dc6563426e58ec1f06eb9dddbdfc0ffe67d6beb1d6bedccaf8deea06989bdd5eaf9d6537b9f3c76f9d37c3403cc2b4e9d48d69d3b4d48d3a66fbdbe9dad7dedf4ead7873c83c39e40c5e1d637be8520fe02e42626a6140430a5d030285018101acf0e040a0f0f01000420607e0386000786e1808d7eb083ee48dc0fc6bfe1fe41f4020c2e185cc0fc154883fb88303fb9e1c7820fe97871e243f8149a3ea7dc82f53817a352d2828374ad1b09f5179df2e727573441b1,
0x11cee70b18962a25395eb0fd7e22bdee0ad7a995ec62a63df3276faf21ba97b8405633b8455314e2b314e5651552b1b20ac1c31ad386d19a0bd36d6af4cb30d168c37b9a0acd689a1c4013cab33a154ea61ab88f0dee6ae2295e158cfcc417a22bd8aa05a115c68faf530c08a2909159f4c82af4938c24e9da60431232512411a2bdc95822698a328932318a32698a32e5fa0d04042608797e0569fed84209b18629f192c2c998ef1d908c4a794bad64bab7b86aa510d5498a3c0b3d568cb9e7cd84a74de1a6f0d35f3615065d34a9684b31fa0062a9a018132ea9f1c9684aa1f396415183f54dc112b86f9b7bdbdcc7e82deeabe9bdf2c2d2cdef1660a0cbaa98fe71bdeded470f61979d2a6c019c8f7812aec2ae00d9d25067a0f76efce1256a2a819283794b8a5d85f3235702aeec68d66ae5680382b1f54a963eac0cd5ca9df2b734c1b1a6f6c1b1,
0x671e71fa3f699da45cd341856d2a2d11530a5ada5ada54438b5a5798284060ae37b9a37ad754c1b1f6c1b1,
0x1d666b7a1979fce0fbb5a7eb3dfbe835a7a0eeab7fe7dca2e82cdee917ee168afa3fb345a2be8c2bf1a342a152ddd66ed282f03fee5bb8d3bcc3413817677f86c0b985179a36bca8bad1e7c1b77325c63645ff366c3bc56d1c57dc18f9d2c6c56f921eefce2729b13ae7c66d8df8fbb89f23e7e3ec34ffdb27fdc5735bf784eedb27f249fc7eef89fddfd1fbfa7fd7a1b3ced1f927f1da539e830f219796f4938ecf2056c14f8f8debd92d02a4b45d31fcb697d37bf38bb3a0329c149a0bd1ca7d1d367473441b1,
0xe88568cd40e8d294e0a600a054b733b4658b80b02a5b9500b02a5b80582a76a3e575b4fce768897a45da2d37262f9d1977d252fc985c4124f050773c38c4d9ba093c1411ade60e882766a0e08139e0274389ae695e759c5327704f72871324d714af389f613bde10ee34678793c42fca3fc6feefdffc629f90bfbef73cee5cc68fbe831defa355f8fbdabf706bfdc6afd5893ee357ead76c09fa35cbce9413853f714970f379ee0aae63770ddfe85ef57017a05f0ffaabd8d8273cfc6e023856027bb799f7134ba9dccfb9a3617ad7540ec1b1,
0x1d119a1312684899a325dbb4d079792d15b2c79f90d1ecdf2be4e9e6e5f268f66f95f274f0b251f72a46d000696e789a3e8f58db85a3d1ce817ba53e8d3a82cee1b3b9d029d2ec1b1a6f6c1b1,
0x4079d9503b86da7a4cc0fd37267e9eb3aa9b4ccd339a3e4e931727373441b1,
0x14cc0c6799cab03b0e0d606b0cf91afe46af97a611a934ba9d267a8161a6b692573734c1b1,
0xfe789ebb1c7599bf0c3adb81d8ebfa9cfc768039dc5020202d0a8759540ee437158dafa53619268f7d7119435800550d0c656019861b694dee6194db578b6be9cb3ce5fa52f2ad6b525754c1b1,
0x334038799f2bc3ccfcefeb9da9b61e37c2a6c3de2618f5854df3b061286dcda86b1c41ec32d3947f9860f6c30a57cee03c373b80f9dfe54dad3ed73bb0a6ea3415a78d60ee35fe6bb0499fcaf928fe883fd4eddd4ed53a62cf692e6e6015714028e6904ca9c5c636561d6df516e58eae71,
0x23afc32d3cbf70fad0ebeb43dff72ff85f53649057f06c2f3c9299b1b50d0d69da12b09fb2972ab054d949068624c7bcbbc6b490c0696c325ffe9b46e3019ca3dd03d368dd553af4d0a8cb8878067a04aac58a69a5aa2f9b4d9d01ce4e695541ae6e71,
0x1866c7cfb1b1876b8a91a256080d7172737344171,
0xfd1fbb0e75840584bac1fb93784ba1985eb6831927ee0d91bd716e7237afa0abb70c185ed90d7ff7376d7892bc030314bc390686af6c06032f17a5acb5832038ebdda2638fb34d71d850f04dd808c7199d17766233ae9b372ecd0b3e72b16e58eae71,
0xe074f17a088f1500003435d3c07210203af3b7bdfdaf55bd47fd03fc5e1afd0794f8c7f5cc6964073a7e496407009d18fb363693bccf02cd6ad8ce80f3b18ec755b99ad5da1103f9fcfb9d325dcef38b8b2325874e95a679d91bfbcbf616126a659a4d437dd3be65c95f3b861ce63900fa2ce763d98996ca57594aeb34d8141eddf386a6c33950867206108543d1ebff727ef85fee508fdf7b87b8f7ff6787f66df312c7883d413f7bc8c1e404f23020e0a93d3609e79069a04f76c79a163e59da40c15a9ed27fa98f69066d8675d62ca9c656e71,
0xddbb10db42368530c200030086720023930c41fa826c83f50536303ee49de4d8fa1e98e7b93630194639ab1354d9d01ce4e695541ae6e71,
0x7b3dd1d6eea9bfc79e86114203eec6d01d685c25aff8fb43db43adb27bea9bf8ea4e31d1b1d69d68fcceecffc7c491a76ede6ba76c57537eb49d23767d49e8d8c69d6e6935029c82652eae71,
0x5f3628978904860a6a13e6c2ec51e42f750c111dd431bdc84a19e634f3e3a058d9f187aa1dcbeeda8772f42613c00e9a9da8449de2e0c0d8e2ed3173a9de2d801ce4e695541ae6e71,
0x3b9124b92a9ef002f7b288d5382b47d1d4c0a298140bd198d773ae52e0e71,
0xd94ab21e99576d08e75d94a7b1b87fa423f0cca53c67b670cabe1db59157702346d56d8c80ab9119568dc16aad9f475dce8ef671,
0x6273212fae22b5da0a050e76ce0e71,
0x152a5309c66cacacaca32a977b28ca8ce5d6532d773ae52e4e0e71,
0x186f06f5b1838f01515d9deb6386f425991b13cdd2f46b30576386c468c16b36337a2def6b105610bdbd466072f0dd1fe7e0d863fcfdec33b7b0ced9def3519efdd63fe5bfefef8b01f358433b7a8d8cc11bbd16a373519eb18a2d62e377bcd86772f7bcd86752c33e8c33b7ac5e6de3d135b7d9b5397453a5467e2d972928c53ae52e4ef671,
0x16609de010d808dc62246e12052ed4262b79180436205234c3eaee61f4113a9ac34ea42dc25c33052300bc41a90b709c0e19a00b7984bc646854362a33f9e75fa6c5a65469e7647272fa36ca6546ff3de2330e0788cc39bc187351bb1eeacc45bcd1681b2e3c81b2ec20365d0d2c62de6679cc5ce3c2c5b663c3c350d03a8699b47cca365b0d50d0a8d41d1872865eead22f8602fd829fbd1b87a25dcef4605faa3b68f44bb9d76ce0e71,
0x51ac1fc51e0b51b29168b4ea798ce8d5499234bbfc48e626d3fd77d7bbb84e33b861272fc9be0305fe9fe72fc9bf14f937dc3d4f19c3d4fdad9295bc3c27476547308ef0e1395b0d469560aa50e76ce0e71,
0x913323457eba8de5113316df993ef3056311456311452311455948b088de3bd4387fdd7ea928ca8da3c4ffe716f355b8cad504465627f13cc7094313ccac4f51c4f627a8627d5734cb94444594a12b89fcd86a846c345a95cd2ee96cbe52e4ef671,
0x3bce90d46be737088b9a8d69716f0bb4bfe1144cc7d7c48c80df5f191301a33ebe322603464ab641dfe0bef203077f82fc6f02ef4dbe69baa22c2217d94c45b99cd2cd8f63627b33e51fb1b13d46619731f29dff43ccac8a3ecbc4fc6e6b13eb2d9d0d19cd8b7479a2d22e8977430e76ce0e71,
0x116e67d585eac6b7bd5e66cda4e35bcd999b34b5334a0e71,
0xd0de894202888de6c16f4402091a3112aefb5fdcdc0b6bff3601d7fc100ebf8173404144a377808ebfa14031bc13bc6d121313048dbde6e03a5f16f3485f0d0b7002d0104037895faaee6f000bf9d191b6cf217f5160139bab6073755f1b0dd195bbaf90bfa81dd1277f39663bfa5fd126762cc177e48ccefa30b3be60687f677c1dc1687f267c62ccc46ea31d17ce316133e63e7c983df3b2e040ec08b1186b191b1bf2f9fca31655583d9dbe59dfa78cced1aaaf910f32f9ff499d1af956d57a8c4bbe5ce4ef671,
0x12ca13871137a53129859e696508c2150e6e85207799548d4c6e11aa9d226786db5e747f9cf3798e037a3cde2ad674b63d31f2a67d50dea46c359dd9746ba29ad68d773ae52e0e71,
0x789fcddce699347627f1664d1d89fc4f5cad7b95ae7d2f7dcd08ddcd0c5b94afd4031a400d0c4f31b800c313e7d86b13eb5e34fa0245f45e145f22f46b891780917a8bc4ab5c9048046eb383112621ba224c7523003113a11be048d989c4951096e497862a2ea629276dc30ed03c5100d2769f588c8cadafba83b1365d6b6873171984fb44b1,
0x31984ce433aa9339551a2cf19e82a8bb1672676230ff22ceb97cce6881dae7d099df5d8b498b9ae3bda0b9f5ec6ab82f077cddea2b170bef82f2ae0bf3d71304ce42f621675c4f4c0bb627a913390bd724333e5590dc62788bf3df2c036fa372423486928a37d8fff061c69607d76252f1adb912c544c412e11bb5ffd3128d41cdd6d019a23042c6836bfedf899b7205bcda26d78b79ac4e2c42d497117f35c589c4375ac626c51b0d0946872dbd6df36e52f14fec7e4824dbc6b791b25bb80ee842701dd000d90a3b010b583a00c477405720c5f180e9881e23a15cdbcfbd0e3c437c4770380c9070611a03c18714554c6f5cf1821b459f7e9469080158dbd0421b7369b71b701436376ec6610a6df7007b69d9b627cb45856da12e5e60edeb1,
0x32cf6f6639a805b595ed131207b7395ece51227590de6f816f8e6d25c3db0c44fc789222b264ab25dfdeda274564d26734a93a4bafe5dfdc2374a3a050d823005388df11d717c453622e948bed529b5edc4857aa93ecda3b2cd2db0972b30744b1,
0x3a50cf385d0cf341238c2b4c334c5cef0c7477b58c4b1,
0x35571c6b1aae923783f4112def345aa5a54d0dff956291a01d600769b680f0dd069052345a958a86f379b6c8da58ca42de0d1a3b1a3b830ae0fb23986e92720cac33c62572b33676d9b060edb368d845ba2b5a39d4ef6deb1,
0x13f619e19c6919d1b185386714eca1b9524ffeefd3dda545ba2b9fb1feecc456579bb81af749c73c0d78b5714970c92bb913a42cf29ce3b618738ed8621a8d5c31cde6d1066351d3e3f6fd52d273f413be09d69a89ae8744b1,
0xf34c26296975785c52731e21a7d0499a498153e0ac74d8fb730ae9457483b5afb483825858bf6c4b1,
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
0x54a3548790952afa358eb0358e70e79c0eaaa704711f3423d2b47a39df6c1b1,
0x23ee3d52ca7879a196e54b2b2cf57372ea35cb77a90095cb0a5d2a7447b411c47edd508c3aaaa541b1,
0xd93d6ea65fadd206ff581b94da7c5fb2b294ce37342775d2961e8d85b9267375278d4f64171,
0x1e1c345865275d6ea94631d83355d72e72754f6baf8b754f6c171,
0xbd6ea19f875c16c6cdadd538ea39b36b75c426f7275daf87ec16ee423cf1d3d5871706ce1deb0ba3aecca3ae17564bd7adf613b148f0608be1765d7adb730ef6d323a94ec9d988abe6bcc6fdf8486f54121933c7b886ddd7118f10f715d470db4ec836e38b59fbee63ab1271367664eb6c9711b7d6cca99f5b32d67156be830433b1932186087218642bc8619deda915c19c43648338875983a53a6771218f883031881314a9d907b454ba552a94c5314a2198db249e4a1efa7b06560453da5f4f094abd9d52e8d1625a3d1aea55b6759b278d40e4171,
0x6393b05c5aae3d57affa46e4dff48dd3babd5b100758c46fd5ba8e712e7eeb38f7ac9ba5bdeb76fc85eeedf75222372c41cac1c3030beedf759c7dd48dc8b0aedf26f252271c12c41c1ca41229c7b87de70889ab31aa95f3c9620f0b1d37b87c9ba73d6cb32ead181e4b9f81e75de5cee1f82c8b239c3cb9f25deb01fdc4e8058df6589d99458ebae4bc6bcb173723322e4bed58b1a1bef064bed70eb7beffd427122ced11b75385675bb1ba9e7f5e8e9a3d7040e5c5cc1a3d4ff46dbfabaef53aebaffe8f40ba71bb7c5bda9870db7b880b1e2e01d6dbd6df1efc73257192ddbdfdca3a81827983030728e87b287bb2d5256a41febd507ade35d5fd1b7d6f062df1d00e8f2440bcdf78db6f01798c797503adf92340da3a01036b28eb46c76deb6f8150fe0651d6d20d8b201947561c682558b171b10365efa1faf5a71ee285d6c058973ed4c1a88b875b92d8dd1d58ed5871b13a6a7171e175637d84e52e5e68db6ca01f8ab967fe9e27b2c3fe1b5612b7dae5b4adb0b2c166bd95fd09ecb6f67b3fd811375d6fc0d96bb3bcb761fe5b2b701799dd87f6278f346f373d35cd2ecbeb836fd9b2dd93365bfd64dccd70caf27b9df643918e72eef02c5e266b8bcb99126d24c9eafd9da96f372f17219fe36dd5a13298b40e4171,
0x1897ac0c8d2bb28191c07b191c0732e0e26491f0c9230b19e1b70ee01f89fdf21decb13fb559627f94e27f50ff268e2bf4171ba7aefb4ec8eea3cf5e07574c0ea874715f74c2a4f24c9c1a5e11bb08d7b0c8827899fbbb4497522a78bf6aaa63b563d3d14cc5aced4b99fa7cd677e9a963314e0a12f28b05a51553aca0bccccaaa642954c632e3254c0b4a52a770f6f1f6bab4f6c171,
0x3751db560e9391ada38e8b5d3b2b6bf08b35ec3e7e047fefd39f23bf13803fa422093811b5f26a3e1d42bc72b7e1d22b9d69bc72e8e85325c9fd7d9dcc3f27f5fbafc3afc80ea013ea4e5d72609f01f2403b1f8daf929900e037c00eb852be9d413da36ba8d3a809e55483863385dced09773ae5d12ee75ca9d72b3642e6ed40e4171,
0xd55f30507f08156858d5423adbf0157f0060426da9e80e3257e58a304c6c2c6f201c14e46c1c77a32b7e4890f8f8e954fb6eace985951c5845832a3b6df85f6ddc3d85e87e542095f89d99812bf30655d7f13b3303d6a9c49edee9bdbf46da293136bad48e7aa60a6a1b3a616b7a7dbda5b4db31f24bf8f8f6f2cc2c222c222d0ffb7a153b4e8e36d4ccd0309a76c311989b6a66681d0e07b481e94874684cba35dceb96daa78d40e4171,
0x3594ee578cfcf270f477ab9e0d71c1ac7aeae9a0fb527aa43b47699988f6663dd82198c863ee8b6244cea067757a9d7abf57eafa92640d7eafabd586bf57a28ed206799b7244cfd598d147619dd53a63ccd8b39856936cf86bbe5ce56367f1f6bab4f6c171,
0x1422971e6cd6682d5c6b28ee7b759eb8767ed08a5d091d9eb4767ed1dc3b422171e36b8d64f59fb21771ac9d7a3e5d3ebffabe8447e84fa0252c093f642f7511fec7991398d9acd895502c41b1acc490bc1027f737037cd036b6fa1c12c021681b5b78009c12c0201edb6fe681b3ac4f5666d4b36a75ea36c16d45ae4042541369d60c10d5b6e9b23d59b69b6eab292a29751888526cc160b8a76954ac8d5401755949d53c03a8e9c935db20105c50dfcdf46dbcb00763feeb4d7c1e6d88b6d5f9a12026be0a0a6bb0e8f3507758071488559a9cd8d7a15c524087684042db1314c28eea01eb69bacea45d23b87720e91dc3bba0821d1ddd1d4c51da48767587738f3ae4a0b1ed5d0b46824cc9c7887c85cfe613b3110f9143dc563bdb50f7131c062410bfe9d88748aad0b6b054155f5475b7ab44db6dd109d56aad55ed743e9d9b755a07d57d446fa8d0b076211fb4e1ee2ce8f0b945f8c605fc17ec2fc8bf515af517f4af1ee95d6b42d47aea8527a108860009a0281434215001983d980402821187228cc504254e8016a7a0016146a99873746b661385f0aa674f1b95bb751eaeeaa14e6eb734f64171,
0x19e3a1e1a711ac57d89d0f5d388d39bf0563d42d023a1a711a71e6f5589d00d046ba168d015b5c6a953dcfd8e31b5392b7142e6db6c45a6d8eb69473ed3a4470879f701edb54342552ce9587a93a899193d51efdfbacf789bf7ee9404ffe26fdfba6e1a1e2a9e3d774342536a62d638276a9336a48c4990a3ba9a9d7baf28d04ad693c86d4c1a9eba1a3d692db90db187acdb75db531313232eb898a756f6aa9ccd394048f64eaa1b2f9738aaa3b594bb9df2bb54ce6ed40e4171,
0x112a8dca85b7a816a8ac1c41e0a2eb5538c304e980e63301c7a84712217d01d538000390e20a80823042555d586e36361ee586a2443b6d75461d52b586daec35cb1565f55ac35f58a8ad5c740dc514af6ad7ddc0154e3743980d5d2bb6b5f5b5a0750427aa800f7bb882f7a94ae62d1d7dcb5e62d1ea2075f679410483834a126e013db580bab08131ff21b7c02faf5e1917dd8188f70493d3da2dadeabec727267ec18709c5e5f76d6bea8bfccff472542d7901074619010754aebe97b517ebead6ea936edcf10f005f51d806874635345b1a39144ba4e8de0078c47a7b44c41ba48cdb23b5f5ca89c62424f32f794c5761a0a8f0511475851b97fd46dad024415f5b8f35f7260ae60a22d7afa41f9204001fc0dfb2cc6bee0dc44f4a637b631b6b60bea2631e918ffc8316910627b7221a89afbb9a5b8dad8a8b335f5897d0cc634cf852765a9d579b33b54e66ed40ec171,
0x35cdc61806e80e6de3fa718675a91d8efb0da54dafa58bd379b132b867aaf3bccc449f61847f4d6be22f9080117c85a9f05fd09374449e35fe87bd808165900cc17ee4f1f80216e1ae105f8d7f14b93c7f5c42d16add49d0d4603534dd49d734a1603401ba9d84bd2612f8ea76dcc2fd3b6ea22775cc43c8542dd11d67004ee5b58a827751d408e9e1eb6b88d702a3a1eb6b880e03455020095ea831cfed445474c2271a8bd8e801d40098170b775557ed51d5d588e9b313e9b1250ca0b0b1c1d20941711284c97484b821225528941b1e1e9d20971895260e3c2eae3e9e1a58303a868baa9d8b486ad3aa7d2aca9689718893f45b36d6cf074d0579fd62a311ab6f0c10cc764d147721c6ada6da4d50efa8da11584ac4c239a1b5b7a86985b52007a0c881ea902a3d34c161bd7a6a3482feb2bce361bd08baf4953939066c60064c312cf0f44dd09432e2636d368678ada0026782678040b172014e477022d8003cd01b1008ef9b82f1ff95130e6987cd348f4f6a5070580f467528269c83cfa2b91e7d1a8f9d4be7fde08115ae7ca89733961c6aa7912188c61b54e5ecbdd53b8b071e1c1028b040f246c18770ee386a8d16e3bd01846f34bdd6426e28d71ccd1ae28205870ed1dd88b6aab086020834640d502618f96841d1c131c1d2c080c6810e0fec3acc08344c508c60d131424040c685650d135c131596198e80f6c2f3498c2c3bc371ae0c9bf437617e1b84b8ebd0c28eba11a684871d7b97d0777dd5b2bc87757f6fbab0cc3fb78875725fb7bd4c602968af1d9185b6ea7423edfa29dc1edfd4f5e0f198c727060f39887b78fd5c2db95e3bc62303c6f190476e4f14fa0be29f8b6e4eacc3803d6da4d2d84cf2d6b2930051c0898161d26b59e30c0405114e19d8a4ec3129b7e84a5514e6da8e9302db453e8c0bd190989773be56ed754f64171,
0x88897ebd9c2e7cbd9c7e0a0af426f5e83a06b063a72ea5dd4822d4e7d7093a4136f500b9bea011af36ad13a2abcdab2666a5ee33fc228a2acbab15b735b0ff352f7e6eaa0b18231416339ba2f370462a91aa959c689d38934c7012b7e0456fc8e518ceeca94637e275bbc67c096255750921c220c7041d76afd69cace2549c3af62eda56276b1128f1978196398595c64384fcea3aacfc32fe5440d2710567f68e3747438e361a8fc628e718e68f944753958349188fdf0962a2ca78e76314e44ce3a654f1be7e79a5b09fc363ce2dbe7edcb5bcfc85f3f4b691fd7487eb923f3d6f8259e505554c554f74e71445b0b7f8f811feb7c08cc39ebcda5d5432b076616dc04ac2cb61febccdcbccec2cbc2ca5dcef94ba9df298b40e4171,
0x1a8e3b2642e8e6ece8e6ea8a5a55d2ec171,
0xab692b75b10e4352b4c86e9bf7bf7d015fe15c5215fe15ef3218879d69d274a9487699a748876910f4adad8f514f853d5b23adb21c75b44390e263843da736da5d3d9696c4e527b6757cfb93ed36d4ed2da752727db78a7574b5218b5d96bd4b925754f64171,
0x3b82dbcf16793f707fd7f74697fba2fdff748fd3079d10d304cf02267de7fd5c3c43625ffb79ff77043a9493b71e74bfdfb7b9dc156a412793a157b9a53af38f3a9c7aeb9d4e3e2671eb9d6e71ff6d75c26fd937e36f70b9feb6d9d874d9d938f2e7e436c10df5fe71f7e9fa0578efdaee675d92784dd174767471b525754f64171,
0xe4713cd56476a451e9546b813a28eea3a8f25373909ead528e5a6e96ab4b968bb9d2eee0ec171,
0x8963b65c5a9db49cd9baacd84cc66c096393b69325d1ca4651ec4b1d19f47a7473066960ec4657831f42ccd9f479085bbf5bb71fa6d9fd425a3e16eb734f64171,
0x46ac0f5d695d5667b2276412cf4d2d73573734f64171,
0x351baa24c9d8f14edaf717d5f5723da53ee2fb14fb9526a3c94e9d1db5749d1c197a5c8f76514edae29d7d6974dad7da96494f1cb91cb1f4ac13fab6a12bed45f529d7d8000e93b980270b53a6bb51ccd04f5f47abdfee276e0d7726a11ee447136372beed19156ca3a9c94f5558f99473fe40075b5afa1cef90ed0be43b63db8a040626c0d772119d5b7e41ad19f6167da2039d660ec1b1,
0x70df31907a96cca3db28b646e79a25b8d6a5b6b325be68ec369ccc9ad4b8e4d646d4b4e8d69ae35867310c754faac90c75710c754fac3702e9a577d547a7a2371d00fd36bc3edb7ea740c369d019a3998db7ec0a1c37f57e91baa736d53d7597f43cdce5d96f4e5d907add1db46d8e8a7b16d36d4b2e3d9ad726197d3d4ab7a813dc4358c4cda9d65591b9070f0f7e41e23cc7debd0fdf127f5396f93a87a12993536db5387ada6d9edaed6cbb68f717d65b908f6758f61e8d4ea76ea4f8f6e5c49b7aada136d4eb0b9749ad49f41d73736aff527400e09b1d5ec6d006d0e766f666f4f55abecde90ef4c05cf4c001c512129822fc4dd335967471933361958bec736d58dcb347364cac5f03ab9dfc68a34ed8ceb5aff98ebb932b075dc991fbb8b87eee7d6a3b2aac176a05fab4742635d4eb32476ae0e41b1,
0xbd3a4ea64e9ec8e8cf346599eb233276e42492f59198eb467ad375c49ce98952fd04bd7d44bd565fbf13aefe94eb1ca53ab3087e32e9dc9d6397949ecc4dbd7a93f9221f1e14a7554eae9dc848943826c44c4629e4d54259bdad213693ae6dae632b1619b694a9d1a32da2eb09dcee61a06f324e6485c9cdd6ef641b1,
0xcf7d3758b8ee789a6e5b0ea1350aae29dcda85571b1f6b14ec1b1,
0x72060dbef7d1af525620eb69040618f5b10ecba8dc21b96d2b86ac96e10ea4d593f4e5d410e6a18e51ae83fa0faeb794e5887350c729cc6b10dcb113c9acca6a21c9923c9ce5351ac86f4e4226a21cd5edc6a5572fa0c2ac8751ebe9eb232d76589b2a8863972e43aaf65a08caa921b490c434d6e535092ae5560e5931d3db57439ac8e9e8e9e1a8869c8129c90083a64ed04c4990b44080c097b7c8d2b41ee4c9f97fe1bebcadf86faf0cca8fbe5443344ed650877521f339086cd21a071d10eb5fae6034e90391081c92b94758ea568a0cf95aaed4ebf52168c84c6ba9d72b32476ae0e41b1,
0xd73e6b6434fa64c804ebd913472582aeca6b19a2af396264ab15f1ee75f312b3a952e47bb6c23e8a451ad90ab847a56e4d573726b946d8e4aca6e7c036cd6c274abd14ab135b68f5b72b1de8351db6c62796f1ec8a6914e54e3e3d914d294298eda4e712c03738f5972c03738fdab09db469dab6ea46df24536de48d793623b9363d1d0cdea4d7ade50ab1ecb7ce7f5de39a15cd0b4a1daeb73d1eef9fa83c35ff6a0ab1ab4957c5ea72dd4ff5a7172ae3dc74e7fdcb73d35ecc7b2b71ee7396e3dffa398e69558f7eeffcf8f7eeffebbb88bffe795b91fcf7f7b3e4399039e2dc5d38ea35daff4eb3c351ced38e0109c418d573c590762393ae0da1135daf6472f9fe7ce47245721a896e2e29c1e4ce7f1145a1b4fedabce208b634240eb04e72dcfdf22a710b171b69fbf1c206a7efb73d64e6c46b82868bfd73392f7d17fcd6b0b06b35a2ff6e73f7e84fdf70f00dcfacffeeff73fabe6a58e23510350d7c5bf70b035f35b19a873cd53a6beaf006d0d79b53a331cf1ef2ada1af8e70e74a3686bd32751afb39114858ba898c8d7db1b2b1a338c25c67184b0edadae37fa20e84589ad95162481e76707167974408b7820eb98c388ec9d6d7fb4520fe90b1c9e2d55fd7adaa2ed3d155a9ff4d4fdaa2ad7fa01bb012dfc04042a096fe05bdb9b7a5eed29098e75cb19ffacde5f1aef641b1,
0x44084e8eb27a22e88e5ca32753c9d7499e6c65c8267aeb3a038826b7548efada4aecb4aea081c936a2f1dbc64056ff529344db93d7d4484e46d14bdafe95cb3b7137f41316fd2fbbfb6f65e97ddf7a1e9e8972b11c39ce3b7da14a954a76ee5c643b02c397b154039088e883a0eda4e72010003b51360abf5dce07558cab00dda78d0342604ba9d66f6c1b1,
0x1a846fc51db94e5f403fe09ebaa8be8493682fb1dc4232dff9e8541782789a715469532dddd269d427292b72e4133d95c42329397dba774857dd77afadad0a86397d36f33eb1f3ae5ba12fb13c560eaea2769b5c4ed333e0c94958a7c6893abadf78a76c5f5c99b9999bba2ccfc7559e36f463aacf6e8eab3e38337759a03aaa108a1b53adf64b6f10e41b1,
0x3b9a8cd95cc13b926849352939ca784083a00feaa34a11ce5742568bc949c01955072a8e72de9a5ebd41c8b6a38aae844f07b517a83e1115075e8f76a38ab72cdcd1ac9b3c9d1cbc9ac3d9b7e3cbce6ff66ff36fecdfdcdfceb66ffb508d7a83895cabdaf083a09697dd2f1d44c7b26848949a541edb77386dcc45ffac37cdbef8d1374e4b4e43188dacd0c6dd52b364b6f10e41b1,
0x112c2097900783ae44703118463501a8c1d0426a3884e0f03b829894958c08975002b4915529e29c538155016410ca29c52d392c25536d18284b887135753b4cfcdd0eb1,
0x992e19536e5432a601e6a65d53805e3f80b4a91911a48c88f3d08f3d5c88c27a04b84694f758ebaa73d629c042bfc48fc87f91da057527dcfb4c9f6649924b81565191555d8f850559647d3323c640930489531315649e4dd54483a98238901a626f6d2c0c16cb1cddf6b1,
0x2e9057ed80dfdbfd6f568e98e03792d2939dc07a5f249595e10011c9c16994e1562629ddaab39552aa4694fed65f1f6b1,
0xe4cb7a5c18ec98d549d1d828cd1230c1623ac1c9c2a307ac75460d8f5daa08720a56504fb0084fb60a969b4a135d4ef959a99ba1d63fcdd0eb1,
0x1b692a7053577b84bc95f02badab72bc6da6348a0a51e6fc64575b491d94def5b1b725a98c9cd5838efc6416ac77b4c77db25654777ac94ab6a24e766f5392a4a15d6d05e3833add246df5b0a1b68314d4496a8174c417ef4aded585f8efa49e585f8efa482bf1df498176f64a9c36eca82d5deb7adea46a4124c7327298363560995abbdef6c924c765301173a41a4dd4952a39aa4b6c44d2fc92494ea4c942a3b2833ada53272992753ce22e8af250c097b64e857a4bb6164a85c26ab68af188985e12ec94a0a68494a4aef7a49941715c07158624e57a04cef5264097c609700dbde57808fbd2425f95e490109746ef443037e12edec06ac8187090c33b29821930db9e726eccf39330080af080af26515818e5264e26401512d579ff1d82809829aa4a8221f6415ff9f4f852572d370010a89226afcc67c10f1885f6d710f185a21e340a30861279bc82bfb6cf3e0bfd56ab2b544c874c031413022191448530018a8a0aeaa294052e443c2057f84d4b9e0c015fdb78703a84873545be5fe0e16f95cbccfcf5aef6b1,
0x37cfd8bf17b5e9ae07e5ba8d6dfaf4d703f2dd46f9f2f5e9ae07e5ba8df106a3babd5f1ea61fd2920db7f724730609c112271895bc813470407fdcb6e291c5ab8707d7d95abf24ad462c13aa38995c53aa34eb796dab860d67fb90c45605198d15556479fb683040498eef96fed8db01a8fec5714d3fd417f655fe0d8c0a338da6bae06f91bd75f1a75c8df55c62af5bc9d6e75c6daebc8a8e203c09a9af3ffb31dd94ef9ff935b4c7fa698fe4c4ced036c9c0209fd3a63f80b0fd7628c4402866607f5f3bde7451d781b01aa81b0181fd6752aa159632dbcaa85642d2aa1596301bb642b646b1c671c09cd9fa4b246b1cce1475f92e3716040d22af05c6e2c0d28571b8c0684ebe07ddff8101cd8b881bfd4e6559f45567d540dff647382238ebf9ba976c69d7d8a33880e4c649951d6c9ced6c9d6cc0d32ac2bd1d2d98450abe09415fee3bc2708a957a90a156c0d311dd184ab34de4ab34de20b5666f3c14a71413f68b2a282a280df7f46d8ab956691572ad3badde7a208abca4a74f4ca1b6fe84ba74570619d52fea443fa5c43e8aa1e4e3d95e41d087b1195e28b23c6955bca9d6d4556f2a75b51d99c7f08e56c85ef080173ed5e5118e4224ccece16401740882aa41639bc7aa999c074d25dc2bb32ee144439ec89541cf9354bb9d49454ebcbbfebaebcbbfbbee8f00b42ce1d7e5708e515571aa2af37f5c70080c0e0c953b392bb39c94d5d9423a92aebee677bbe94038355bc2ad8de651e389745bf06f12b2ac6eaf3ddf714a41f60e018b7c969b1aaac22407000d44dc000e5083b55a11d2ad32123500ecc87719183b331d6a2ad56076b89600988aab003b1df6016cc206f226030ccc054b03c94e65537913292ad0037cd094c06c9b9a4c79954c12954d5556eb6e1ca7c0c4cbc5aea75ca4d1cdd6ef6b1,
0x62a538ca28a282632b635450ad4d2992a808a6f1415b52a6eb7de4549942b49654865c915652601c153cd54a9ba8217677b554a9ba0de6fb614cc2f2aa4d4dc0ca92aac1ea9c6295c3477db080cd9127dbb2e5bf7ad553b2dfbd63bedd2bf91d975f260b2c674e8103ede33c727604e3227643ed809d732a09e7f1ffa7f57a13e45f0cfddf8ce02ebe0ab40e4746c8f99e00ef4d99c66059c8f15548c13642db2893a933530e064c025804f0617589aee75cb4d6c557ef10eb1,
0x5a367f9571c4714d494444d71d30e3b5b63260e535b26633b0e4464d4ee39544d4ee388c3811e3536313234e4640fe4463802f902384dc960eadfd79260f4c4dfaee997b26fd72ad547105f5e118dbeb683c98ad870672aa9cc1ed388d83da7d6c060406d31b65af74e4dfffbf1b7fefd7d00fe29037cbdf5b9c5609fec2340ac6775b5afb15ab045f6a75b775a3e9b6d7a6f3b455616123612334f746d84a89914aaed413397daa5f73b1aa97d4609268ad55db5c62fadac9bf2249bf2288a2dfec023985ccffd3eb251548a06724a445509811ca689016afc1c9c6ad5624ba4c1dfc1cf5aef6b1,
0x19071f96ab0971b0771e451aad26abc0feb69ea4c9c1a874f2c2853e453a27bb5fb64d52fc0bdafdb617933a284ac6c2c09c7220718050b0390070b71fe2763046858c11e16e3c89de9f8910a9300a783ca42a48ec2be5d48c69d7fe6898b06854ec2a77069cc1e7a8509c1c66150aacc2fc2848c097caf2fc5570aa994d2a879e4dc9a914aae4429684c9ede796f533d0a4a0a6a88e56e7effa29df2dcfd82784de785154db5a977c4a267c697a97a6697a63aed7b5fc38b49b6a558142c290c013cd3ac0ed79b4c11e076a1d20e3cc3aed7c390dafabf07a67ef570ce079b8c71c668d8d71c4fe07667949625a8271bfb19f91a4a71e3354487625838ebe7e50e0ff1837c0e9616477f23b9913f81d8ec92b46685ec85950314454229082a86155839ff3560e7f2ca0e798fc839e39f5ac5ceb9498aa6581f16ef6b1,
0x51d8a679d06a7abc903900523c6f578c072215c9ea850b634f1e478d206bc8e85a626eac8e8435d54d420745d4c0540e816931304d8c4bd4ea1313ad2ea75cbcd4cfcdd6e0eb1,
0x1e0f558bb60f3d64dd2faac98439343b01e0c991d934080d3644991a9c8268257c12574e7c72c811a86a3b3235921df549608b234913933212be65a94b01822c8292c9495c040b9b02d67cbd86641fe12f49cc7e6c280d9eb87751c76498c01469ca95ac054d26920054743b3d6991959fd0495c2214a3a159fe4b29429b3f8ae3182bd0609aa2bfb93c0855c2855e282a2bc85db2bc29ddcbdeebf36ac31c050f7839fe0157f7700eefbae000477e48ee4401ad4c986f3198a11646948b004c67ae1dc8a990c4b23459934b15f15c95c95d1398d0dc89ce49ce2bcf3a444e738af992e728c25ede47b659177711aea81b42d244faa84b2feda07491341620181d2eb7a23dd9c79b69f345bcd71b646fd6918b33d49c5934d8a3631673341d82755404ea846aab21696a7ab26a443fa66d99cfa3b2f7596cce7d1d97b6aab54521a42c89efb339fea6869d4f555b45f7134e5bfe5e7f9a06a8773fb2f37ceaa6491c91f139eb990479be7568e431eabae4d778d65bde692390aeb9006f312cf360fe4c110ee2c1fc8f54e2c024288e2ef3ead082631c9c86eaefd8dd7468b92771634e5fcbd8072fe5ef444392605bb8cc4c397f2f682b52f66073fd039fd26d10473fc372f72ef49e142146a9fe060f8aeeb855658f80220e0dd682b2148544992a3421016380c2b07e340c0031802b216000015b3a315b3983cb27acbd973f0ec0983e71e8c5cfc12c7f5781466157af02820d780c68a892ee972ca6520200e0003c0807d001cc45009640398cce1bf27e49e89e83003d2f1463c80136629365480667456401622600b33348b0b303dbda7a616a116102644c9a99ca86d513014005300107524f097272da710f1b95c616e3b13135df2e77cbecf5aef6b1,
0x10ad33abe42df62f72cf1aa1bda7a6fd8bd84b97b9372f686f2cf1af3409dde441500228ffb102429f615cfb42912942f28c4c90158d389320c8177ee3ec2efdc7da9b046ba89ba899c60504a3fd1371b66a4c42e0e1705c70a021d049d8c857101bad8c08ebdaba170a8cec9c9af03d4920b2616db198216dbc842e14d9ea24614c2174275b184c4e5aba785362cd2723f5fc2c14601bfac998502c16330b64e5a72a084630b89b7540a6745c05dd6cb8dd51dd565ce8e6eb734f64171,
0x42799fb6db70744f83f0b566adda4707b6b5782b0d590406318d5e0624692c6a8f6d44c6346897b6138288271b0b7def3f867a3ffd17ee1e4d6aec689022738ac10d5daba0418a707025b5890627276a292712ecc16cec76d16cd8610425090ac12d0d9390ef418412445eaf8cf51cf57c68ea2f57c68e3025810bcdd83dd5020ce6b306484904831270469c835935c61af9bee457e6e354e08d06012921220ada3236b7cd53aab89553aabc7048e127a75520a0d53a81a849aa4419ae49aa3b1ac3b127e4c154eac1049eaaf54e5ee41a357daa7ccd7210319301046e049a023c911e165a925b83431bffb50e9ed7224eae611abe997e742879263712411aa31ab0136d0f6db65f7051b1ac606ea8ceafeaf8ce2838c32f75197b181bae30090c024f197d17671d0e11b07c86ad3b438d453dd6088e388553dd1d1d0a409cdfdd3fbfc0ffa1c49e4121d39bf1aff781ff045642ddffb01a8fc9392eb3ff14f29d1f37f90c49553b6baa74a7cc97bc063804a4849e917d6162d179aae42242f75577cd155398d1f9e1465c8431f9a27ce3237e587d5dd9ee325818555f861b8caae56e9ed18ade6accfb09179b9e636f8dbfb33ec2813de09cd1492e443f9e7856298d1310fe79e16f326c185629f705e6ac2502ac118a72250315d16092c0c53eecbf99ee481cc02465c0252565122031ae66312c0f95ccc72272355cce704cda3728172d766af080933f340ec171,
0xb110c65f7736a5afbaf3fd6f4d7ba7850cc2a034c959a959c642c1393161b668505cce6b38c00836508291b0242190c33190c369802516430e395a4549144acc414102ac3629061a4c961a4b0d1bcb205636324b0c2b24abc53a03bcabf924736140eeaae8d907dc33e9081591e4483af4c560ef59f4c578c61ee3f0184cc0a6acfa6c33c790d0600589db9a7d1cbfe79f84c4b66b209fcc334e36046c620e20105f3180c602060c60ff70353159a6c3c6713c7a344a7b8d639ec579ec66d90a4f51b3d727c56159eb8e04f771e83cd7b7e159effb09c0e38d027314d94f57339465ccd55275acfa62553593abebfbcffedf19bc7f4176caa4ea193ae358a02662818909bcdc4f30eac81023afcd7ee68d79ad4034d622d1d7c4ff628099c543fac42db40c07aa160588818bd7b2f624fc77cf3e82b025eea6201042248001c6004c91d1d915a3b21d38fabd7bbad4d7b92844e8e4ed4fabc7061a7d5d15c32d586495c6042bb57ab7250fd85e8af25b679e76cf0d7c4f5118660597bb2afbfab617a77abb57ab127bd63825dd5ea9c6868b6dc33aa702dd5d43149242035a245ea640ad22600921a8191c009227d419d520d1d50171f2ea80b8c840b908c4baac5ab036211c8acb181acb1ea40e2f6cd9c19f1767fffc6717783ff17762bee12f2403aa2d8132fea9551aab917de55fa5abe9ee4489ee4cf4aab92402d54f6485b035501e68b44bab6da5f35ab2455e6b540719daa2de6d67d36dd5814e9978b3c25c5d887fa17b956ad6c031d59b811c47b95911a4eac9a13a3ba86b2de7385cb77579ca9274d6393a3b0aa4b998ed1fa272a531e7b1cb88213d5f275506360629aee7abe7a8086818eb1597024c7a343e533309995b85bf7b622f7b635f9e0b901c7784a0c18241010c12012820704804a06a937b56074757213b5418382b1044a26134d12d53926a69ca1209cd04092f1993627fdaf5be06bdb4bfa97e4285d38339cb8c0e050ff6a63827352fd3943fa37e08fd97da5fa2b8d543f4576c7a37f354f6a1f84ecbf5922fd4bf21ed59457b6ea84703263311faeafc6613b2fd4bfc134fac6ce4eac008f198ad9b2d5910320478cc5e5a5d5acaca351206aa3446c56c1184681aa4c8106898f55dab3d3ccf4689480496db4a16e4ba4c5a241e30b6ed456ca501edf51e702f1b5494040bd2eac074ecb4cf5b4c33d6c1605a17d568d0bf29378b40e4171,
0x9b7ebf8c205dd1b0eebd2b7102ee8d0374e72c9faf807f1ae88bbd49ae301bf83838c388318711873a5ed3967e3633a72cf9caa86c7565492097508d74c4aa27577ebe39037495baba531cd55954d558a1a94206a177418359cafc806ead900dc201bc9baa6ca12a2084a806e9d1ce9aaacc9658ee9750835b4a4b03f4b8e180372b7b2e071c2b7d056e49ac9c1c00f0d624082b0ade718ba5e2828adf95fa3aa56e1591feaa34291310fa0621c4644c99eda358ce40c12271289933db09b66f6d52671261ce6c14e5301631964d044c65e3411304a47f36d532e26b29ab1004a960a9b4ad516f56b39bd5ac6f64c6db6d32358b8b538849967cfc68caf631cde8b8b5cde8bd6234668be358eabfcd9f3eb146344936323587f88fe3b61fe23fd57d7bffffd17414c6db61274cea06b2c3fe8bc4a14da4ee33ff55e7cfb6c475e9b53355fa2f850274cea72053adad3d17d57ba6e942e158a89bde16d2def0a3875181311eabeb07de63f9d1882bd9afebf26fe44b3d0ba5900dfb62f7a485a497a3518dae6b854f7a66d685a65270fba499693dd71eaa23f54e992f291e5eaeacd755d705d6430ba4246b99bd6686a8db0f570cd6b4bae566a6ce8e6ed4f64171,
0x2c5d5acd1523141b8f95459478fa49403453915ce51450e24c8d59c817b63540028da5398144fab49b473485c9be19a42e06ba9d266ed40ec171fe6ed40ec171,
0x2caf997c8611b1195ae338c2526e356b8ce338c24cbe43d2b485635c6134a65f690a90dbdc609a5691aea8a71a7dda7495a281dc2b520aca4a224ac1c241ca31057b41571578a0802149d91c2a2a079aa5cd01457e0723f7ba4ac8c0ef91f0585ef9d2c12f6d8f9ec7ce51884ba93e718237a12ead8df90773ccb55aa0abf7b2d464601d1152d09aa954242a045a49890a80dd255aab0c4a55a545e93125509617c8bb7a01f3bf10ee3b11768ef2d8bb097aa9555b0212f0ec25cc3fab43b4656d56a5fbc879265e7ee16fc43da731698ae4e924d124fb4f2769ed3b4ed8e90a14a95a5d5ffccb749d2a5f967752a4d728346eaea6ade6d8e89b555b1503952ddc0ac25ccd671ab6aaf8e14556aa57e55b55b6aa98b40e4171,
0xd8a30b7f3cd52b1157a58c2585234504b88b5c51b8bb1c6e6b8f574972f11b9ad57c9e46b9bd5b1d2e2c2a55bfaa563a4e315c5b573214d50a2ce645dd8c55e4abd516be7aaabd516ee2b1651dba0db56e68b7b15af3f9167ff7f241fee812ead556c7f54918bd9e79de79d825ffafea3b56bfa8dfef172d68ffea07eb6d1cc86dbfbd6cb3ceffeab7734aa156abd41320db6cff7146b64eeac8ac1322b34e77ec5b7eecf6af3bf62dbf8e56089c21dd843e4ea1578afb4f0afa4e16d3c2bf320afb67610f2adf2140379b6fcc500cabbcc09e6a3cce47fcca3b28fe51e654aa3da77f51da3b7f575fd0f348b3a414a51596f8406e0b28f2dc95e527cf82ef14af28da569f505667711ae32cde7ab7073d5b979a4b971c55e4f30581735059662b48aac51a4aea1a34e53ba81627a361a62e8e6eb734f64171,
0x1d2eaa938a35880fe5c533194ac72755c5223692e2e0d2452491c9c9986f9346e21b98d0b9038db80302b88c0352e3f6e16c0ee2e692e18f0fe35a4035dd58101d26ec68e527ca96929433ff24d9d3cc76300f500d3672778d4f6c171,
0xa67d1ea519c4cba6b9c994ce717692401aeb33b54ce6ed40e4171,
0x14e6ed4f64171,
0x4ea357cdd11b23735e23a98de774932253e26254ef91fe62cefc9c4437301f243b1d9df24cef677677fe7200e2dac020744304924c9b99080081512545f4809009d5aad5daed7ebd1eb6053ae5667ef6c171,
0x1b13aee76bc4b875e23aee605d77215d71ebb88aeb90afb50f615cebb95120ab6c31fcbd570c5f2755c4578f6ebf2b8f9dc0f623e27a24998cab8f747f21eae093ee8c6a606655123ee0ab4c72b231d97cadf91fe6412f9fab8d3f32552fd6811d48289493a4dc4924f917009f7ec13cfd4ee0c48c8060bb56773edfa04fe8ee3e8cfde8e0a03b53aed60a0d38da3e19a42e053ae5660efe0ec171,
0x2e924f63a69263753a31ec7cda551f493124afb69a4da4702d974ba5a6555094e96b76abf9a9025d0e4171,
0x3d8f5ba01c2d6b0aa80319833da38122f5b035d0e4ec171,
0x9d1d6ea7281735e9d2e50083ac2bd65975e97ac9af573193540d3293392f4306a14b9b2ebd5cb2503257215a2e91c2a729ac8dfdcfa263a21911d038e4149ef7adfae506139543aa97521a068131264c0e2a3019fe9ce88846d5c8eb85b522667e81b681ca81f6c171,
0x7b3cd20e3b516d8f3481d706ebb54172c1f57ed5c35fc978ce4bd8b57044391d6060cd4460b908b5712c80081b59cc0a2a48e3aed443a75d6d5c0dfebe5eceb9040877af7397bc000fd90ee71ae5bc70874821f265be514be44e72c91d6ae25febfc581beb6fcd252e5ec439e34113972697979f9ffb9c45e10ee711798aeb9d485f9fdfde2ffd3cc9455cde699ba403482db35b6a41a9cdb469988b91ff56cbc66db02f3597d974ce54e655fa672965d9a8df9e76da0ff46fcf3007959b2e151932811406ec8736579fe80d97c44099393b335608d97e8a9445caa2a57eb66d97cc9fdccdc671f5bff6e37f41bffadba3fa3c2d875be1d76c8abc1d9063dcba3c2d875a16eba0de8f0b61d6d761ba3c2d875b5d66f2b318b40e4171,
0x18175e4dd214eb92d2e983b8d0983b8f8338d3aa5fa0371e3b50fa3e12ec669dc171,
0x13a429c7aa15288b2b0ad1d7d92e0f6a8578c49d8cafaea4e00d54ab029dc171,
0x2f5a2c080701a17080742034260f0390c07230d15848a85f0a17025d0e4171,
0x1,
0x1,
0x1,
0x1,
0xfe7e68ac7fb466d23dc9d437273b6e4ee4ff9b35c33b6d143caa81d0eb1,
0x2cefb2ceedbf6f45a04c0fcea3354a95528354b6548f06a976ae9e75a972abaea074393ae5b1,
0x169503be50eb1,
0x10eb1,
0x54a9506e5493a81d0eb1,
0x553f2c4f95a78b4f6,
0x101ff0cf56964b017c96b1a76959ba3a3f872ffc321a21d52f5566b2d952c757a82963be984d4a28774bed05ae6e0eb1,
0x1b6b71b46ab21da83405a8340536c3375436d75b538dad23b521bba0addf6b1,
0xf0df669da0d3e8f95bac1238ed40eaea81d0eb1,
0x4e8eaa30d1d4ebbdb45a0740e0a9f87a7ff72c26b1b9c3d4fd2251a457834086747c312f87a25550eb81d300cf013619117c3bd9c354f1ba9fb7870d5de50e0654c19fa9e77cadd0e6e0eb1,
0x98be7e471b64af4fd17cfc4eea60f4ffcf2b064de9edd867872a6a9f279df6b1,
0x1,
0x1,
0x1,
0x1,
0xb4b8e32ad8ca6bfaeab43843f2710c263338e33814951690b2eb1,
0x874484d45171,
0xee746bbb5efa4fff08e06852b19b932eadadf4c93b8bb2262324fa3a19a01aee75ca93c5baa7b1471,
0x1bf52a392a9d0e6fd4aa89fb954cdcbdc875bab8f30074dd1dae0ef15fb1d857e06e5000cd39d509fbce83b4301d09fa95bf7aa9990d9769fcfd4b6b9b93f52dae5a7fe24ac5bbf4020b4ff636adb99db77372c9c4b270251c0067f51b571a9fd5606aca9d72a7376baa7b1471,
0x60b6e7eea25e2df87eea2df87ee823fa9fafbba397fa9fafbba8b7b51926ed196d6e4ca3db1ec6571e93947e994cf896bfe321d8ee93b5b96d5bd6c113bfeb4e34d7e85cd2456849737545171,
0x439a0778b40e,
0x4036e516ebe3b67efac00ebacb80f6dce54300e83d288625ecbaed180ceddb4ede2676d73b6e035c883b6d5d11b69836d031b6bd6173b5636a3172209a6d5e9cab6dae42273ea956abd9837a31ccdab5adaea772375baa7b1471,
0x2d53a51e292674507250735c396e726e283926af136eb2978b2724d3a4a8e76a93fe57b220da753af68dbd5b6aeb36f9be27cdf951ce032ecd96600722c1c900ec77ab03037754840c01deac484d91080ad00dd132d5c936c9fceb79a9309ec5accd7c9d0b4ee45171,
0x38cf25dd6db92ee889e1da27913e3a2289ee5b401cbeb9593699874f887c5baa071471,
0x18f742a4e4d6ae6789b9267d51049f6bdce266dd275ec4f7d26c776b8ef1218e21d172c7375a7b1471,
0x5aa81927d53a9d3549bd5ba1075b56add354ebaa75dae061c819d6b27efac93535bdbc6b96f9bc885e456849737545171,
0xa4651c90b6a3da1212b11946f224dc9e9a76af2651f55931a728ed1e41ef170a483de28c263a3c7c139241d47c920efb262ba89767bfe3c623d23c13c5071e78828942188f12d2288e3e23f2197162425c9496071746e4b9a732c47cd3994960716ad88fa3725840025fd01fa4933fed534ffc38f88f14f26b9e01fbfa0007efeaf78e91bbd4836e897a4690f971c68ddf0e3c05148d25f623d44a09764657ce7c99c4bda413d332371cbea939b9eaf2daa89492364a46feef49c965b8dc2318e2b6711848ab2555c698eaa8c248cc28d929571b86aac2ad4646c61c2ad47198c7a4e518670cf2e32e77c6a28e0c471,
0x72a924a91a572b7df895cabe1f5f7e2894fc489cf4914fa6caf6fd2ff595edfa5c913fac9edfa1f5379332ad43d46dc523caa87a479588a548d2a3c95d0fcade6a2928dd8d412dcb148c3ffd0f4cde604f71c8b9254cf027d7bc95a6e7f32775ba87699fa4e28f89d2ffd23b13a5ffa3d7937ea8b9b9fcfcc6eb94cfb471482453739a7dc96448f3de692e649ccdd5cdd90a4924790a57146ea36d193dc64dbb22e726b891b73273c12b5e4d6a3cb5b2a37124b9224b9ea65bd46d6b6491c45c9ca57d49fb149e728d9736596e4e51b5cdca891d46ea36dcd0c9c521358e471685efc4b0e8d9928ee246fd51f9a5270efa87cb5a3752cbf9936e28dd7cd0a5947448739ed75f1f194747396ffb27c657cc9667a4a57ea11bc4bd21944bfb32d897a432688de132d4bde77ce3c391e417a5bd7193cf693cf44a03f5cdc09c9b272dcf61b2dcf56b2d46ba15b0cd5b9ea7ab55c923cd4b84dc96e7a249ee67248d569025831bfd56c92fb245d2ddc0cfa318dbb5d0556b76ba5b13d1b76b9a28e0c471,
0xd894a9e5b8d8a3631477f67964cf8a3b4d468e95171b2ecaeeca8dcc9b738943271bef163e5dc7f945170d9692951cf365a520f28d4653b2f9bdca11bf62d55dea296fb4b8ad5c6a3664929ca811b073b2715de84e96f8ced884ed15944b9ca14ce7aec81d8e8072548dd9319dc3eb2fc4719c46f33ce3aad7cd2f8f92244d7efab925f2c95fb6d1b947f8a57afd5e94fea969123274da6a49595a4cacbf8c9f80b6ad919517fd05973f78b7340e41de71,
0x7429bc47429bf71cc3c4deac6082b3794df124b10f1f4dfc026e3c965a9a87fc5871a8722df7813dc730f555911820e1758b77577061e4a391385f24bcdeaeafb560d4d52592b71e724f254973e3ca4bdf6441587cd2faa4b41b2d3e4092b25bf596a95c553496c51e3b36e3ab51b9a16f71e5a83923916ffafed8ac8cac158cad0a56f345a8db8fcd0a86ee3f0a8b0b74a05ba99423cccdcc7de353d8a60c471,
0x64b46fb4c1d1bed58d81cd87108a25d64fdcef54c41c1618211c78959c426e5bd0cc108c97ab250593c5c21e2264a0b67879b7dd433098a1984c50cc2c844c5c2e2b2524f3d315fde4493bdc20c6ac291e3bd6491327099282deb8c95881587906479587907b04bb224a37ec9e6484414993072760f063170717c98bd936f62f1739b9f39b9c78245617071b19e1e710a9eee76e748e210898b256e75662f158ad5dcf158536fe2d637b585d63deb7bde84ac6aa37c271c248e2f8f9ac03f0a4a75c2c9697a8530894c24dd6b025a7811460578e97f7bd2fef705f3a5fdeb7ad4d5256aacfd03fd2f047d671584c132921559b63f08c40c2b0b3acf55d30e5c44a64b1c29941a2c0d92a638b0f071d60daa464b2c137a224de092dfd12c72307162ef44feb14949c8830922048c185664e66092c725644fe8a3e717e8a887cacad13f98b7c8228f94051f14bf53b2a023d620f04b156516aee252fd8a2b89bda9e08a37dfc98c5e185c58c4c22a251c261c2b8ededbde3b601f396c73b691f9bb3bc01ef2fd36d8fcdd9de00f7e7aac68c08aa46355337bf90fc98dcd3fa409ba985c18b8552b9ba3003ea38695cd1f3b9e4b69e132b9c16b226898c5c8da0fa158519851459fbd2616be289b7ac8fa5fde9fbfe8b5fd09b2cfc4d9cbfd007f4be79e803e2a8985f38a4a4dd5ea2803dbda47b6b8504ad78a5641c16f4c9b5f64e1fc95fde93387f25780bf3de81f16de673cd5cde7bdfec3fd1f6d7b87f017e7bd03ee2a0a6b3fe97e42ce9359a42494ac70beeb1e9234a4bf3d34a8f44914b49ca478eff3f5334faae26a94cdd5cdec76cb68f551cb694c0d89f5a8f7adefe8aa4853d5f38ab4fdf5fac441fabc7c5c18a547a0c8419f38d16a3e8324e0d6036a062d1dba4a0e48a5a296b3fdb641bd70ffbd6dbef5c9fad2f81eac480afd45070493cd939a9282cc1398934966564e789837ea37a297a40e18a1a58fa8fb5f97f5880ea6ed43febc58d47142df3fea3ed50b7cffd0f50dc6c5e82afaa3b8b428fb8d0b7ad0a3ee3f562f5f9e08693e2a3d0e4bf9ef6191be8725f48f8e3f0a3f497aaa51de927c3e2824b8a49724a81293f949a8495d7c9181361fa4e7becdc26c3e76dabe5fd273df66e1361fe0dc5538f0f959fa07d43712914baf620afe26c7c04711d60ff03bc1be686522ab9b9f14391de52b07f901b7006f801857f3f40715a180614a1edb00f529dbf76a1807a96038801e48aa48abcd5de360e95e1203c901a4f77807a4c801d2445ba4429b846038924e2301c4fe7a8e9f70e2b621b4362286da9838a8e88933f7e50f15bab80dfb6ea34fe6e62b57e57714998b518dda5734e2b4e77ff339e22fe8def16a1db7e6c3cfa1e7d36db4a9fd52f35ce8dee73ffa299923d70619cfe0deff30ef5837bdeff70ae48f4c38b2cc1b98abeeb8b5c6b8f46b8f37bfdcbf7d77a01e3cf4fdfd3c3c44838a939cfa4e0be40a41e6649f4408f63598358e1038a0df44ac71aa71507ce3bcc1e95c6258d537b8314c9e6ef5b044b311aa6f430fa441adeef44be887c83bcdee0a0df77ae1bd413efab25c78360fdde0b7b7ce3ddf078fe3f8eed55981f06383eef4319888260834eb820dbe3a83489c64b1d6a60db08dd5b076a0d529f7861cc82a5e07541faa96f94ae01b7dc1ebb5e1f5d29e4fbc3370dab03a837eb7dcdf5087df5069f7075cec382b7f7334fe50eddd845756485124a64637feecaeec22bab2433b1234e2e174bf6844d97562e13d432b832ea45d9fd75227e7ae1115d7f9b3261113d58ac5264993b3f9f9211613f646c7e49c592eba4b0ca8d971f4778991b1ba526546d971f477899186348a60f1925063b9258ac09216db092d951a716ab79b379e360eb1056573e3e3e6b224ccd719a8fef78d74102f692d41c10b72d0a66ef5c4f9bd78c2a2bbd0d7ac4ca6fd42a29bd56f34b74dab5bdb0c5dc35e9e5af4f61ab7bd411aecd58de86bf06151aef1a88a0a0d750ad0a22e28d70afac5762b42d967deb06a1e9b867fcec2cfbde0da296fb835a9f335f5f2b7830b6b47ced2eb9799bb53d8a60c471,
0x6266571c505c77222e16779c6ea6512c7717225f7a07bdc529d54af5b2de4171cc8f3ed486d74a436b75c17ad89f6fb287cf5b97b88f3a0c48a560a0f641ea7c223c1079e232b9648b8af32610e420f0e6261116f08a17642649eb13e34a2bbd7b23d3c90723d41c7c1a69ac473ffa1f4ef40f1efdc699c69bb36239a6ecd35bba15960ff21587cb8736ef409aeaad92fa989a8207b226b0fd91f213f5914495c53f8a497fc52eb5c81dab3259e2842bffb5666ca989b8a397e6a64fde94df25e4b3db864f5215c7d4c655c3d927923778be34b4e03c7de055f7cdcb869682af7255f50f2a34aea8dc696a695dc5928ab50f83e9ab8a4add527b8ac51efeae1efebc3e60fd3d85c5f9e2be9e0a3e7e3ee0c07b87f6b3d78afcfd63faa4f58ae697c1550f2282abb882a4794f0f1e5e554513161f30c2f02cf40ae114a2eb99d97ce2cbc502ca489e28532150be71e111e64852cd961778250a123a1258b5e6597e88f997e3ec65f8882f928c21966585f8fba6a8ec8b37cb508b52c447ab664a8b330b2fed0a46f99cc417ce33d4c9be25a37c6ba96046e771e2c7b9d2b12fbf7f32312fbf7f3fc22f9c4befd6e7fc965c6c55829c79aa2b48f354b1ee72c74617ee3632331f8c2c4de2c3ec2e663bb5de8859dcedce6998fb9e3aa9ef731b7385bf7bd4b8c89670b31e67781a40b331f7ba9d2f14aefc2792ec886955bc1f216422bce0d1088af9c14f0a5a2905299435e5ec7ff06a96ca8a126ee59f8dbe1dc0dcb3037f77b1bc35c7d61aa5717d11a2a7792df536586fef616f436fa2546984e250f91a96f5359e0dc9cd51991a96fcc954efee1e66ed9fdb5fd3701f0d66c8d2a14bed12df6da4e6d67e34f2969ab6fb8c45c52eb3e1b36fd8a35c66dfd4d52969b1e8b5e9c48d362e30d868ab529a51dfb6bfcaf59fc18abe576216e494570eddf308abc28e3a56260e44f9d3dde8d2bfba5764bab6260c2d9e1f28a823552355446cf283852a1e68bbc72476f95ff3c638395cfa549a1e96e35076df8eda94e3a97d2697f9a44a8a5d2ff54566812e3fed2a82c20f2cff72d2bdc750e340ed1fbf5ed00dee3ae7ea5740ffcdcd103ff37296b9fbf8e3bc76eccbfbd175771bf6954b78e03fe66e71e97fb2665e3ea7f1d6e7cb1a451654a871dc64d71cf1334d29c7acf50f8ab528ab1e26317fd3b21226f45041c934977e85765218bfd9bf4c5fece448398a6858d3b2157ee2bcbe28e405d2648ae29478a48d14796fef0af09dec3d36a2fdb14a3d876372cfc8de1dcb259f91bc3bcf14750fdfb857ebfb0aa992fd7f6e215518a4ee12c6e96fbf77ee294b8413121251ec330c9dd8a444eec52262dfb2e7ac27e8de9251ec3157822adfd9fa1145456b1719255b8febb4956e211c7c1e5f70c1e5eef0a2cfe04f0f383f72beeff178c15aa283f67947c041e51bc51297851c2b0570c9bc12fd88d47eef4b44de9d62d18ac78c02450b7f5e2b7f5e052b7f5e0528ae1cedb3b7fcf57a7eec26681479251e92de5620a914dcc1bbb1e9478695c7951a352948dfdaffd524a78dc1554e2aaba29b2040d5787acf78237853f5fbfcdd02fcc1fb844bc8ceca43ee2ff9fbf9a106951e9e3c0a8a1eccc54bbf95f77e8ffa352b99237de5d4737ec471bcad7ec4baa0887bcc919c07bb3e1eac104c391b0f07864703d221482938235a788a41e090f2a237864e0d12287d6ae29386f069e5964fd46e3632371aa34d17ee6f03c75d8a15511b335118b37eab5f223ea4c7fb0ea3447914c7fb0ea3447df20dfb80e23c8200b15a42ab7cf2daadf3e65f38f30bfbe7447e0f73e6593cd00adbe72cdf3842cc121c254133381191a018602c3c27f7619e2b58a0318b331093df32c322bc7518dcd60d1b0aab9b8dc516a31e5fbc18abc712ecce15f5ca38022bc7f762faf7d78b6fda5befb6e728efee28f1fdc561773de14716b8bfb277bf70d1693bab6c3fbb1277c2d8b136967fe9ec50bfae51dfd896c191be59f7d7e1306ad237c27fbddf5e1028c3c1511361a084e0d8712618b3e1d0956167c3b2cf87627b25ba6cf5f282cf843ce2cfd702353864fc697e9fb7ed4bf5a55760b3fc508f5c58a3e7ae2bf3d457e47447808c10176b8548be30167c2dbbbaf7fccb3484c7444263bc53ce048cb3e79c0910962fe44be04852943b15f9c5bce1df1d0eb554b22d552be264298b12f8245716282df142376f1f0e7fbc64e2c244701244e38916de56e2f89d6a571e34b5c7d3adbaf8585a75aeb5d6f4135dc53e52a48183fb81e14009381e575e1e00c27bc6ea8c03aa5d2c778300ed4facafd5ea3ad14ac9a16b887f6150adcd1faa1320fac74b02dd07d63ad1bbf909c1bfcfdfdf58eb4bcaec27c0fc84ffcfc3eea47509e3b84e84fe580e4d8a95d73732612f9afb02ff31932ce2d80a8a30c2b6ac057d58df71259c9b2678dd79636bbee5df6a79c9d42ee4ea214c795683918da727412bda597f32fe6b3197210c631cc73aff4398d0b433b6a1ceba650e8216863afd0727633aa76793a982a254c3b0c9875fedb69036a87276d9dbdb7d99d504bce687e97bfc2c2a2a1f25ecb1b59ef9767be5dc55b676e03166df8fa263f401fb62a1e2e34f4cdbdb6d372a7179d91b45c3f69af1851bdf4f389309bdca65b633ff4af235c71a825cf30b148e34dc8d2056474d8aa83c7959dce7eb07538bc1f7f6d1991dfcdbc35f75fe75fc19eabfe48f257aeb54e93fe2dfdc710fa1e4b62f07dfdd46d7f83efeea7077ef07dfd9476d7f8be0fbfb416edb009b3b00bb28df45909bc8efd0213605eee26ff301fcfd32b2c8eca03f99410141011d5337ce05625ae35ef97cc2b9a79fed322d6a75616f9ad4eac2dc66c98786c9d5a642dd346a16e03fc6bfb1e386e97ea8db2e68cb0f616dcdfdb2d5ea188ac14c7cbeec8f4cb0f63cf36ff454c1fc4130f9a143febfd3754967df5f832ae3105f5e2cfd14b3f356afdef45343eeb54421db3b5f52d9daf828382dae25be7e0ab7aa9197d2af8bc826f238115f1593d0927fc6717fef6df12eb3f51a1db7ca6dbfc5d73c7f6dfe2eba9a2bb3c127fff407e4db7f8b5b7dbb8b26aeaefad3054554a29ee7ffc07a6574528b4be5b7ea4528df6db6850faf8ed84a0fae5628c5b6ea945884b6ec954128b8b6e12ccb6ea2562876cd2699616ae50115b6da881b6f8bb07d197e9e561481a0fd3eaa820282de1e50baf787b52697a77060d2f4ed9a1c5aa9dd844cf1a6de9bdf62b2b2b4b456993c92a288065a884d37e1234be3b615b6ec865e7db6e2af2e5d5b8aac76ceda976de9425f5bb3e56be78fa88e4faf91a136d9e49778f1ff979e5dbe43cf1e3f25887c53c7e4b10f11ff2cb1bf21e2c21f21f2c0142543bf42c1aab843d2a05743bedd22ede06eb26221f59e6c8fdb5eb3cd91f966b807042a17800b23231a77038a02b9b5c9db6bebbca575edb52e972af333250a6a2cbe6662bf035c0620059ed70a66f2bf28aa7e7e00e1f917ddacca1cb79da7ed60eaee3a62638d4ac5d75cacdfd49f8d4f641de71,
0x607972413f0009f8a56de04871f77c5d96626c56de44009830733e4e259f2012000494b8c091992cf9009102c5c6c5c7692b2026454944990b2ade41253298859de483954841e907c3d7c7d7dd930f33e4a9baa56c03732a9baa56c147954aae214b399dabad4651c3bfd6a348fef8779e4a8352bf5a8ea64b09592c448d3254da06d4da2ce66bac256216723449936a4a59a8d3b3524b61ba55fb823423b8afcfd487eb4495c92054c8ddb8d48541a5776baa785d85db5ed5a12400fd51a36b8f36b807f6b807e4808222157c7d151da9141d016281f166ab0f854051be629f4773300a24fea9f92af2cc5648a7cccd47fc50e9b4ccdab48fc78c18de03f79f203f79f18b92f1a453830a3c3494d47155502b2c9e452cbf32a952aa5e5d4165a2cbea20d3be2dc5ccde04fe6113fcad1d8a6a601dccb42cf08ef0637e2d07abbf40fb6d5dfa0769758aa606b07e08daf5cd4f5bc61f58ea40ebd7ea0de1f560f5e01d7ab07ae0901b2363fd47f4454b8c4ae0f1f4f41bf23c9a213cbbf1496644f41bf7c5542c1e5e5c94214f90b707321211c79a8d1672c8b3ab38a1443d88bb09133ce306fc87c1bf428d71f08d7189cca0a4a6c42ce09f20b8e0f271a1a135243d45d3512f7c2706fad34174ea448e4250bb3e0a5ab6a01f50e94a8d40dfabf475253037f8fa30f82135e7d7fa7def550e6af7ac63f67be1319797dfcac0d69631318138250f8254faa6294fa32f9a03624fa26a460352076030fc0a8efe648ea4481dc891d389268ebe7d6283b1d30fa95f01bf5957ff5fd78ca8ff7b23d547a87eb47d7e32fdc1c6a6df534f2038e71538b3d4c146b171a85d9d533b29c9dd95e8d51a63548d7f67ddf9a2d9b7d1bd462f1472a6fb57ecd8ed6a171b7173dfe2ed6a1760be1d78a12a20a0e720a66d4bbf38abafe87d978abafb553b44faebfa1ea1fb5327c9f7e87fdbcc8eaa9ce9ec0a2c1e5f30da902ee1796443c303c948f28b0a92ee0e24ba1da9ee00203081c078d975816bae05501678bae0b7a51f5f8c1f24bcedf2f285cb794305cb3817c278b98017c07a0b613d638b6184db84f135ca85f969b3bc6b9a28a0c471,
0x1c27f27ddf930d508d9f429e1ad2a59bd6be4d538be3e696b5a959846cde7de67dab4607a37a303d1bd181d1bc9747a9bff04b7848fa2495a3e23a3f785225c9a3629747ba3e8dcb38efb2ce3beda3f7d747a0a47c93ed0f4de3ce0a5f38f131e474336a0f1e92c4483c44f8a494fbfc441269cfd8f3e69c83e4cc720f9650dd5d3e896f1492c29f7f94283f7108ab5f26b84bb5a4ad629df44aba28535dc990f0aed7fd5d15bef6bdf5fabb7dfe9a79579a77afaa81d8ae2eb371b573f10df4f171938e3f892e2a885193c90e3e23e49c58c45093dd2845e32715c28a4712ae505a31a3455702557aa9632f2266138814abe0780bd4957b1776e2453eb1bf50eedc48955c88211055bb16b122c1c241227778244eec59c64659065b085b06ddd51c799ff4ef5141964482eedfa5a4be2bf61715fa585a9dfa775e7a572cdcc522e2c62800c7126f367bac57e8c5093dd8ca771aff04c75dd837c263aeee44ae70714de9919e233dd537d1bb19c2280e9590a8947e72a256eea40ea40ed7257c53e1ca13df419fb4aebeae80f5ce12bae7a6901cb92b2e6ef1eec6407711316f512bf0eeb462c07d6bf8be8c7171fed7df3d5f267ba381d4cc7708eb52f1dcafabfe11789cfc757be74c9138221c51c93982a1c79a2094fb4d9ca6853b84cb4129f489433541166c291c20a7c266aa222378aaa8ae6ad7253e89708b589fc22d91569f5330d9f533a59f533a59f533c4f30e7bff0a79f5dde83c2e6a34c9f9bcca05beef2d51542ce29657d9372fd61b46fea14ea15a59a964af84ab3d13e6662ef8c799bb5cd038a60c471,
0x7f1a50cb6ab69e551f286a0b4543b8550b7307bfbe5ab963f15fa230713836e60dfb6df0676ebb7a1dd55c52ab16c0da944b43beab60f8afef22877c2be88f87cf8f91059f1eea1e9f116f3ebc7b13f2bdd41e9ede888560c263706fae3d42f51839e7c4bb4bb073cf5f73cd285f9a3cd159a2334be51f9547dc2f7cf81383047fdbdf7dbcf3e7a9bc51ea17af783f98d5ec7a79ff95ee85df3a17a6e0b88b5f37116f3233eb975362bbd9553752e38ddef52e354c39a13c399188b52caf85b5c6dad8be792b547012a1e1984a30ebe3615c50bc0473ae0e0dae7b42e82410b41c263dbf0be28ded07427edf59cdbe03c985a11dc011d470375728d0c2e0b01dc1b51dc95c858e9042c776a79ed701e7b5baf25cbed7e4b07d5afb57c2991f082e210faf3c171c19b7eb1e6e2ad822989c141bcc26321d71890ed8875cbbe960ec4d9612252025babab8fbc98371481045f08bd0a3f09f6e3e4ce460dc77a27e3e38ef5744b17186b8c368346907622354f8c2fb52e32399e14645099aacca97b18cc9572364822b265ba1a99cd7e145796611783c4b728dd224b35eba1a145984f914cae89f7a81a0f51a90ac28a7a9265781220ab4f311a03033cfae853d77d0d46d71ebc17d019ebbcd0a01eeb46e00a74e40469e84304d3c033d77c3d788d0a681325441c0e79e0744fe0746c0f8c52fa9a24a5a0ffa752d079f2464e9df42e0d93e1c63e4292d8735f41f25b0df6b38e45f6515afb5b22fb290d295de1b84b85c234f5eb0468addeea4ab9ebbc80dc4ab9c6822e7ac03d37baf4db8d36827ac8dd1a46f019eb7180fdde1a8df777a7877f8b92a70b9e4531413fa19d7891a5564a8a00b82c2603e17b1b5b491454c1d0d1ac2b5802d85f246406c2e295f666ebaf10f39792c23d07a7a719cbc969af08f41ebef93610bbd9f46714f921f016d1a5482da016a3022970855c14e990853a7e5f9988542144de55c11c43e2843eb8e3b4c9ad3f29002e9d31028fba7ff77e3bc3b947f2005d3a66f79002e9d3109648d2fe2049bca0499248f07d2243e9a5806d310f10f1680fc3a7024d2d21f01ba7e2049ab806d3a600d839c614511a29b8d1b71b5707259246dc6e145c724a0a545bdd1a2453c20cb5c7c1df14546ba4b41edee5283ca28b47da8e3e0f25877ca2ebc1df6e6f741bcffb839c72cf8d08b301dfbccf3667cd3ee3094f5bdf0a59f05aabeda7a458cf81d7df3d22c0ea2d398fda7ecbef69fb2fbc6bb07f18a55f78d760fe33f247304644b0464733d24733d1f34b1aea34ae859f9a57cf4fc7c748a86c57a7e7e3e3a7e27af99d24118e110e33bf846dd316ef337340ec1de71,
0x18ac184f4dcf4f4d8fc154cbef46f2eba414c53d0a79b8573fdea297a89bd9125fce7f8d475e46f38b4565d7fe1ea962d8f4a290a0f04283c93f9c519a4e7feebb0a8b8ab3077deae4ffe130de0f18230ab58b8c35c51b639ac2143d7fea97d90fbf8f9a5f24a8c1f9ad83f8725fe45158fd951a2d133d7dc4bcf3ad08c8ae625e4668439f25b941691c1cf3ff64be493cec1a8ff614d878a28aebbd426d6f3a8cad450bf5f6d866ffcaca614fb0a7d12f853e656853eec297ffc53537eae5a5a6cf0f5ca98f00e8420d6f5d9e1ef1e1dfc38b2a611e05f078f90bc90af1e7908fa47d507aa0f8f57c26c35f8a0e323f2c8c52fef8772c7e172387791eacb1f851ec8e1de435212eb8f43bc8f570ee3c18feff26a22901adeb224f56550eed5250b740250b9a701285cd48c9e27a5b2c917b4394fe89a5b2c917b4394e993887c6baa28a0c471,
0x5533cd4ef0e34d7ef3b2dddeb095c2cc1dbbbd61dbd6b4dda1fbfaf5bebe0e55eb57a8ace38ae58c0884fed1ff913d7d0ddfedc8860e2ce9fbc56ec8af065be282bb32df199a40e76f404db6424b8aed784f28a0a6cff663057717a246a75de515ab763718ae3053b11badd81dd63efebe963123f8f9f5e1117d73237fa3ad97aefaf580817cfaef5bd08bd62258050e8fa7d7fafbd701cbf9f58b00a17280f6e4de76ff59fb37ed750e1206fc9f8800fade9fb0a3a43e807d113ebbd693e80408aaec221c580dd80e377ffa410012100a2262cb6171421b3e030477faa4421acf9b3ec54c117ae3bfc6cff07ccfc20808bd6dc0041b3f6d8ec0fe0e80b6f5445c8408947f937b9007ed1207bff5226a6a9ea7bd12ddf84d63c1be484d63c1bdf41bd4d4d79f886183e13690584d53d4d536966efdd5fee4fb56a02712b3f2ccde7a79eb37a9106ba9c2712a3e5a3e41da8750fc4c0780ed43a87e260b374990264562152f9094b9180f8a1f2b5e1f79342cc0c8342cc0d24a546f8fa43b1069508549041304647e543c8973d9bc6173d9be05616423e949660684ef9219cf22ac110ba4a9ccd09488a92a5521da29dbfa59942c2b54b0b1816d2d143f909fab9a3754fe5f622602373e11b9f8ebd3e745ea03f4fc853185a95cd4856925a925a0b5226913426a7f7c45a47645583b22a2159b87645442b3792a13550d29a3d742e0f4983528eb452d26aa181fef3737f19255211357e22d4d3529547e966e40cd5fa9fc2d81a075de934d5c2f6884ed2270bdb85aa4b0763bc2ffe4270ef0be3bfdbcfcfc1ef09e249659bbd2a4d66479f335cd0b21efc166b9b859c64cc9654a7b5df32f934f86e96a95d99d4d378966aa668d41106a373492c8a8d42da4ac6990f957e13b4d4f016a9a4d5a4d0d210b3bc2da996609146434e94dbff3a956d2f1a5e12696690999c134a962588d9c0cc6668c0cc151660e0b538c954bf32249ec0d05c7487a790668794a4ad481d0c0e838e061338bb3b031e52aa94d1be2bd1ba8aa9e9eaab1c27427aaa9f8a1c7416166b37d0555f8a4a07b09cb33ca9d27d742794e138f66640f16543fea92487c4271d712a138ebab64cc96733914242ce655b3b2553ebb6703827151b1d5297a0f2858cbaf5efafa5121af7d7f4d8fd2a909cba0aa8d2e8a353e9a950fafd3031ed8cbb09e0ac4bb3963c0f09e09632d684e5da9c27cee0da6678334d51a4b5a8427c27ccd4aaf45059d4ac73ce29332fb44d2d7a1a478d391b2835169f31e493c3cd9acea69be4d9f2d4d37254906956f4aa2ce409e5215bcb5352abd0d2d0b8cbfc2a09514345634b434d5570f4877c6eaafcaefcd4957a3d3a677a787f8699e742c8f0f01b894a84be1be38693f27bd0b325c83c3c257c2a7f6ad28ff8fac9ddf594756deb7cf8fb07c1a3d29d45290f9d17af40db3f7d6faefaf4db64537f64eed123fbf27cc89ec0c09c6fb33e97b4bbd7fbbcabddf2efeeff2bd793b95bd2df5f4b52dd3cde4fec7a7ac5f3818f3fb7ca07007903d103ca2803fbfcbfb41e640d067219c0f99e88df81e81e0695fa48dffef1829f3a38b8ae9b8cd88ccc29fdb11a28c1d3e14d901f9b0fff01f9ad5dd04d8a7f4ad6a69c9690903e67491c1fa4fcba01472a2a017ae4096f5957a40ce9e712ca97c03c9bb03ae4ce9bf3ca072eff4f8e37d50a923a166701096a247450ffa666474c8e8252c2e49c04dba6abf474c8c638a6e1e89bd09b3bd02dd317344194ea69664160e47510549c707015012097102a0854404a5591c8c56530bbc01673821857afc56632b2e28304e36ae5d900a6905fd577858faee4f2e727d73887bc5a787967c3f3308b3323223de4dbf36c8df5c1684f1c646faf0167d6c7c9fcf5e4f68c8d087af5f7af20e0ba6dfc656658127ecd9ef532deb09f639b790a37219c5d3cfaf7ada38fe3eba8faea9ec6faf53f1f596065a5ebea3ebbe2d4d58cd3eb92d46819c1837bd7535354da963d4fc7a6a9c47b630cb8f94156763d8f53b97b37937cf48884d4c4d06f90a440cd65c5dde86c98d159d01930c2350777acc4d7d2626a79fb8d66ddfd6f8020619710ca7ffd98f3fbc58ff51d7f8f9eb96635889909b401f9de8899099148b01981dc2609fc7ec68b84b1fe3f09b8be5c50dc99f0dedd8d563b8ba4646307ac7f422df00a981e49ab07cd422c740d4422c740cfb630881b079f6c61103ccb757307e0659c9d2ed32374a72546951a5460f0f6e9f5694d1591f0d560974fa363d86ab4348a09fc7e1a45ae637e65274822cf26ee650fd8f176c8f5a70fc7ae1f46f63e68c3fd3dc59e6db666dcd187f9161a22e39aa38ab79516431115a65bfd7b07f0d88ac222ed1a3ceb55220488a1c8b456345994588a1e25668d090d660f7aad983dab517795a8a59cd108b981ef985df94262efc879c59e407b51d56582efb1558b3fe762ab7c5564540f98528a81f30a4d2b3892dc33e28116bc2b0491f8f9115bc8248f25651fc70f9e26bb0d2e1f353bde0d313c44fc917c1efebc133e7ce6f344a08535981afec6944e3e8620a13a94551881390cad87445edaab8ed9bc8d9bba59beab428c7e9bd19fa6f50cc3060b00b45d4c38f77f19e9e333ddfb8c1437c63f05946f31a6212d3e466c7f940537cfcccd2714e83e4a736f8831f73e6de610b43fbc05048d8294d0a26098e6e841d1f946febff2c721696393e7e160882c14142dea110c042c577f47921596538cdf5dedf890d7a91710ec8af242b2c66ac2c19d6bd48b9b3b14a33ec169616ad7bdbf5af96376d8859ddc42f65c129ca619873c3314e81032c9be65b2d6be4dfe1ffeab5a937dcdef5a14a780ba532e42c019a1671094f3a414983f24f42737c0f4404030675affebf0eb255e2a36d949a252a2ac8976db225d4eb94a60d37b14c1b1,
0x60875ddd9a29eee9414d487f2829aae9a965254d6a7bdd519053ea0491266553eee7bea609c263d7ee132cea63cc32996c26a94909aa6a34a1e4a9f294c854c4beada809aa625f56f0d47741bcc619b43e613fab61be5c3a01ad08b5c45e6f75688bcdeec27098b635f298d7c274d5ae154b08b58553c3c386f84f7ef0394eebad0d4b3a86ef59cd703377acda51598b3a2f33ba04ccf6fc4bcd412fbacd526ee61dd9f750b2ace1dd08eea934d77774fb85e159bb85610dde7dab54be2860d5f681153bcad293ade711a543e5484c27427ccdf664f9a576968cce93d573d347e526edaff553d78fc5642a3bf0ef50dcfd55f5f511a496a3fabbfa27ff259d742d2a7c6f92e5bfa88202c57f0481a8c57feeed513aade7cdabf7f7f3e0489eecd3e347c48a47514e4de6a7cda8f7d2d3d2c67592cd2269326944ded2d274eb364f1258faf9a9f2b37c7c2d2dbcd3f85a5aa2810d1fbfa2415458dc9fa4aee915dda083e3ea82d13f9dd6e4cf0b591d3de94ba7eeca7795905f727df242cdbbebed03f94d7796953a9cd2a769fbba9bbaeeca753777dd54fba12530577553427755382e652bfa54aa7a9aa5444dea969eec474ebaa4a57d9b2a6cb6e216e21feacd657dc87fc570efd0bf50b4d0ad336877f3341081df42877e43fcb2e9ef4b18f01d74c5a5a22b0b38cce665858b3e25b3312d3de562ce664ded5f11fa79e5f06eac3c1d8373e54c107558d5f79be6e5acf76ebe2c8f013828a9894c2ca8ab0f5e424f2f28841eccd7075c5f552d2a66af94a6b325020b69412a63a1d0ed728b815b80ab5fcdda4a0b9ba68a14081d6ece3e285d42f3ffd2beae5a96fe0eb74b3f4d4160bc68fe9aa0059651a10571e20bc5c9ff0046db936d6e4fe0706f43547991299105829e5440b36facaa509c735c2a79aad3504a5987d74c8989e1d4968268512205f134b8954d900f8b403f32f7d782e6a1b8b5473552198d5cd8b653f1faa5a51f1f9af8fb654bd2b14c89b2d67e3e9cf3afd456749e39a4c6cc6454865aa898865bc130b10b775b1898dd42e87396b5af6ff7cb4b47d357d357c5d4e93242e6eb71441b1,
0xa41ac0b340e92b6831a4b802b5f5a02573740f8a29e302dfd2cfcd890c7d574b117f76be91a03e41e59d859d9c442d38f493f9bdefbe90029aa6a8371c48c734370fb5af012bb48c68b0fa1c0f7963891a0ad4f781a8e20a16874148dea918b787a059c400935fe46fde26bdc60963bc4d7b8c10e32bdf387b92c00cb7a62a86258468dd1b7ea5702b2a460d92d03cd089708bf4e08a07cd7a071cbe012de19016fadf74870440df4080f0fea58834e1b1cb409f4b30682d4109c3f0c84b5451a5721a540f259af52e6bd03c97c0c694faedfa5d061834629ed03c3c624df72a6e51385262d2d0a5e0a381692812592312687bc8cd6968cd671a058da58f8dbc19195f1949566e3cb7306e103ef17d25a04a48f8c1bbf2672f7e37ffce7dbafd07e42582784f525a62d2b1bcfb5cd1cf899c6df46e67a28ff337257337fe7be7dd7fc8136372d7853d6ba0d43ae506b95d5ae456bf266f2dc9ae6ee56be6ee4fb027ddcad62da0ea0bbfa0c5dfcfb237143b7452e6e6074246a92b1886a6bd0955d0a82361a02f9af22514d780b89043125cb34a2295d5d55114848a5492d45ddce3f5879cdbb1caefaef14ae317e07e1cfac41cfac0dc6800a7d6a345c92dc30acc5e029d467d116822d0441aa5028286ef78ad73ec37c053d6b7184f0688c3709f527d06c35c549f6dd9002c27c973ea367df151c348252e4a85343a0792da207fa9f207fad2ba97c077d239fce749681f4a34f116a24d09bf114a90a2071a7fa28f95129f9f4a492f4ae0268bc51acc22b186f7289afd240f5998acdc00bae3d166cee81cb369f525b07812525f07c004afa4bc1d31a8f805f3880240395ea9f3e301f53b9f091f4938be80c1ca3e38f4b980faf8fbf2490ab1ec77cf92085022658c9a6bff633e5201047d46d49237c6f7a36def9c919749bd63e02edeffc02edef46c05ff295d49a5fbefc294aea4d2f953e26be868d80ba941bf01752a5792c9503c9681e070760ff5c1f01050faeff561feb5ddeb049beeaf4659bbc9beeaf4d561d83bd543bd53328fc9be5dcddc15e35f25b0fc1f63813e00d1aaf8a805f33d8cf80177bbfa4aa4b2a722a01b19f549c03796e03c251c58cfaf87133c9e0e991c35624a325ae01b1809e516eae9280fb19ab7a1e9e12806125809525734ff5023d3cc1c7a4a34e05a0e51fe0f391e283c3d02a23d02ddc1a313700b7575500fd7a56d502d861b10363156514f30e8fe3202cdf47ebeb1330202cdc0decdfb27a88c201eb568d8d1900c49588c00022026b00a48ff6e3e32bee3cc07a8bc40cf5178aea2f151b8c40d178a8e1b92fbff57387196e5f792eba4bf77b638725fbbdfa32e5e3f932213303807a44263c03804265b153c109ea6e3c2b10e378404dc78e48a5042641aa62cd0c0a65b5354c5a7825536affdb716baa6d5a1baa452e2a60aa79b92a2e4a5522cf290762eed5aa499d8553e1aa799f35629ca7c3013596ead6642b3637f25f3b841e02f42eafbf50babf03072573078fca4c89327e77173715301276b9aefbe24bcd7b8f0006ad26b3570a246e0200028a3000347ea9aa5472113492d7344526aa922fc8f7e6a3ffce176b5cefb037dc95ac69c064484539ed634fe4b9f134eeec5dfc7883f9641fcb268dbb42487ce204a5f28d6202958856eca5bbe9240fbf16ef53557a270a9dbb957e192dde414f2669e437bea6a9f8b76c4e342a76ed228d11801a2305031eaafd55578177792b8535dc99a75ab76a29168a0a7d1ea334fc90c7e862f016f200524d12642d79016e4c941094d4d092d410d396bf24d4905be33c3432a89594f946864e0ca4933abc9f2cb5f29f2d7d716bf4743d3fff43afa1d1f6dc36fcd46648c48d0b5ff549247c36fc743aa21d3e2d79f349a2d78f72678b5e41836f9230c37f5f5aff5fc37cc290fbf5fc33edf7301bf32367de1c004f12203804f960eb0cb074860b8082d63a34806e60718eb8908eb8f8717105a461e9f8252d2f10d563f51ba1c045c827c7409f79c77f999843a05e25820056dc12916260e31d0ec4a682612a88e304c3c3c4b4e3816616612718e97b9fbd0e85fe5ee7ef43c92b3066661632c238b5217fd1be6502799784cbcd382dcc1dc2ff0912cae2cb2585ffcc81d43da3ad4bdccab55f7f014e2adc08693b48a372096c5a2738573fd1b0d8688ad57dcf5ddd918a6ed142429348a30a51462bb338b56c2cce2d5a89dd7a30451d7cc5476b1f2d2b9dddc7c93e55d710611121075bbc9582166638ffae793d2031b921e870c5647732248f2fa58dea4076b045056488e50113d7827c8a0dae16f390e84d5fe83de7f90e8531fdae142423d7f6f3d4eb1d6c7abf44ec9ab6ad3d4f96a27f44e8003d61e8b27831128226b024737d89d09278cdf0d7903bff36c498f8f314f2fba4d19044784624e4b516f4b68968839bd38c5128a6999f4ad8a24b10621115fc7d8dbfb33f45104b99f8924eae607024f87a3bccfa3bc445b466ffc5b45f1f1f4e5f6fb7c8178c0f2f181c89093f7c03f89c1a25b420b12e96df409fa1068308341fbe85099642c13deb7d901d70c1bb7b0107a3c7ef35305e8eaf3d6e3cf1e16f82b54f6a6c2223bcf11defde2bbc76b702d2c2de223860442dff0e7f8e01cf96477b7496e384a572802b82385a6f62cac81e48a04ae40e51bdc93f332d7f2b049609193581f943906378c63720d4b582d4b5cdeef51a09197bd8c1cfdc9c9ca9eef25777f7768820073ddd05a905dddc7078bbad4811398337ae95eb62e3caf83728da4756fa477512f7305d44bdc48f8b5ce2d9b7a4a22b35bf3eb3732c7e267d89e1ef733bbc1be3594d0bfe8913fd1306e23173ebf0df7202d2c4163f8de1bd7c32ee0ddd6b750bce94fc3d68a685efbf87c37df1ed6b1fd6b76adf94eabb5d5217adab7c39feefe1b0ab7e336134e1cd30f776119a4619fbbf966bc3df7d6f87eee4cb4e1f86250cf821729996cbade6b969a19f9d2ef16e5141b1,
0x331fe37b54416de6256516a62f02c12f9072df92d108b514f12c2cfd2341aa3bfdd98279acec6d916817f0ec7db8f5b76c8e9e3ca6e3ca566b19e3c4b7ca3e0214965ac1ad5f6993c7e9384ce18ffa3bebed337c19fe9afe32867fa4bfc65fe6a62b1e26b4565654283e6944d2a147062f9a10acea56288e566c781057374fb6815ce145c7f0c4191648e04bb5bd6a495f9abf8bacbe0a2e3867f3ecf37aa87ce16637a365d9c5d4d2c5273389aea2d752e9e7e72eaa1fbd9cd5fc259a589af3cf70409f79b36d4f33ae720d359506fa72fb43fbddf357fbe9cc132a0d953270f872ca99832c4d1044baf9f199d2c825c65c1b2a0df196ca83a52325de66de4f669a436a77b46f7bcf6f95b26a51ba93bffa5badbd94f8d38265be96b2df49506cb7c1304ea839e88bf7bd48653d40ff47fd24ce0ca4d239ec95f8f8f84a192af48673da377d65f0526a58a93da3751faa146e6934fd9e94fe16fe50f5d9ecd27b38fca3f756e48c3be2a4d4766df3d9638feebe99a7ece2649037381a778d3bd04fde38feeafd1d2661b8f90ec7623f3e3b13853649adebe887c9ec13eadc76ade7a99f06a929354b090bbd391332a9e49c033e9d27d7fa1f3d9203c08003492b1288ba40cd489129b708f51a5f9a7ef7c1200d292a8f8b2b14b3486874abeb074a475485a5a88583be18b310b5521553872d4578e2ca57ebcbde3b2b3e0cac0ce5666f8896f0e3b5d03eaa77bf6e70ef8019be0c1801c3f0c30cdff0e078674e434ee5b8775b9e23a81ff9f7b8bfe29a7657897f4d77f7d4fbd7a69df92377d065ebe975fe9477c33e93e5d78d3b45f7c269f930302c1c53ade0e295f629a9f485697cbafc151e8fa0787e06acfa0047a921e8c487a3e8003e8040faae681d01f55de1fd573442db9c3e22a128042c4b03735d7dc5e18763a22f9c7c3dc7c4b86250e84b93d688170ea8f108fd5f20ba640b981191a96a5875f47f487110e9f496310a31b56f3520bcb08fafe6a817723c78a7e6df258992bf7f386f4e5eacfbe9c9c5ebe9ea264a11dcb05c351a6fe891202f41929492875fa204788fd1d3e92ae62353088d5e1e0349f3862d2de1b861dbe21e30116aa2386125a89738385a5470cd36ad5984f1feac30238711c3aa9c9f0b47771fe58531016b2393df5f79c334ce62076fbcb2615479226f22ae317de4b585597d61a7e853e1b7561310770c52f5c920f51a507faae8e86bbedc7937ab00dc1ad1df9db8f6cab671bf571f57475a5c7b8f6b7b8f0ec74f1e5556dbab9baa1535be22adcd5b7adc7f635b80555cdc78fdc7b67d37066a3d7640fa12b4dc89bef9c9c3e2a821c8a83a78ff0dc33c7883ebe348f1f37397160767e8dde4f21b712c7b8f17d78e2f4cf153907773fef72bdfecfab9c3800dff84c83f0d8380de312204400e2f8f9c503ef2be605424a53d81dede076150040f1453e91bcc4b988f6e7289c0d28d7221bf0c52581c4aa5421e03be1e15c00f0c429077fbcbfe5e5f0b34f15f07c0ea23540455cc89a96aa5d7cd3c57c1f03a88d6b104909494d503f1166a446609a76af89a71a7e0ed520fc2581d316a4307b4c83414c972ba63544933b9f92d269a6014d46e9a75a6e9a211d6eaee4c75b83b5d251d14d44f4535c4040a64922a72493b9c49a6a793531aea6e1e4d4da2a71dfe52f134f45291d1a78ecd38d114c75117c514a0d731146a8bd6fea7c7acf5be24744503016aa5cb1363f53e3a26f8f5989a0590565642006cd51f4416be6cef1f50acc0bc011266ca0bc8de639fbdbc27fd43f6b02e13fe0dda807e6ec91d29d6f6ec99285ffb4ad483250bb77f0374bd6f0ef5bda83bd6f6a8ed492b488a1f130b1d6afaa170ab1f7a8df077f1dcd7dfb25ab47779c6b5f16a67d1be850f63506b86d2bb26f4d4fd92e26a72cfc92a37607e68dcd25b0a93020c8f6cd3910a81210aa8193538301a486044c0ad97e7b664de06ef6f0dde94a7924412c45a81543c355000a84a55034a6aa9496bd37d39626186f34b1a9595ad88bf49c371656958dc3de980c1057546e9eb1ff6b2adafb40004b58555c1988b8960340c994034f4b481525312a16252aa829bdb0ce534377f5138cec7830e019f4bf8cd130ce3344e99fa8d55031a94be97f58e33cd9b1ac6cd66a10a932fe6b6932fe6b6ca0711e92c06a713cd4e334e0041be924be629ce6bd2c044e7b4b7b745cd762e3f5757415958839bd5d73d5e05f21a974d617f5f1e9ac2fea0a9585fd41c17141ff646461cf50586038cd46b71fe0d88d5850a8a2d06cd5c66ba5d7bb0d379b234b11fd2fc94b633c9ecf3e69ecf7d7cbeab9a55a492511f06b41e1271cf5fdf356146f0c37846b237306c66b6efb0a0b88a78dd6f61c11ad8ae79649a9ab8c3b98bc783be90778cb4e291edbfab99ca04889ad2e524d2279173fed64e425203722e5ed8f2069889cd57b8b2d3db09891a84c0bd13097b68992b8dbef9ebdd83f417cd65b220ac74d40220385c6403bbed261f2267b191c24cf0d26738fee3fe146b0d603bf207689d603bf2437077e5026b35b10cfa8d6a5f02a5e440ef05e01fe2afa47cefc85e4511fa1cefc59cb31a9140793100f2be5200ff2cc55f292348b388fa0177f5fffe07f2da05980d2f52825ab9a0b900b9a2d7792d79343e9cc89cc8ce9018a5be499ea5f4e5f20edf39c597cb9a5915f727c99ff2534b52f4bc240a583b6f742d2d4bcf4896351ace8a7c35427b7e8a29ed677c7db1d779401ab70d6bb63cf601f51088091741a5cf291e92521d1726b028a446a234403ca03a4001451d6281e9206b23b89eef2b550fbf1d91dc11cf55aab3d8813ed8d7786b2c1220b67bfc41c777a493d9609a98d57353a0c3b9eea7bc2535d4e24d771d2a092e267fe1c96b925a98d4597de55c6a799fa12a6134b88fc962cbee6a04b697a284a58b1c7ee1b7786e1a96a5e8e6216962de1b89ac8b8081caf425a05a2fb80a2f22e0285a99ce05cc4917a9e16923888d37a8a43fda2d4c8a5e4c47cd1234aae1aaab6f5c354d1881b71f836e3f61a94553251643089679c28722d44932fd64e48b534da434f9287d36c553535352696290d3c8e3fd48d4ab4de4b8fde9f4d9a526a78def9267fcbfbfe4f4e45a95cea7930b84e3fe11acd672691aae5271bf99723561d4e9ba8a1e8b008bc6f1af0915874de7bf20f8683e1a0de9e8b4055f61e1a77c55fa2f2e57a2807f8a4bdfe072f7e419a7c2a7e5a9a254cd3c949a9f90a520a7ca72450379ea5f267c330a9e10a7081b3920c2b20c2b4015c545699a0c8a1418c43c03ca2b3c7a0be59af3e1393c1a7929c2682fa070f530352e4fde7f0febbcfe1a0811d8906875730001b3e655bcf52ef9c072106c82f721082f7cc011583f9cfd644e4070c87cb1489cd3707fca828243a1314b900c20dfa91667a613e60d8a81f59c8089813970dd20057a45393cd3451ae407786f7c602429c9f39a2a1b843c7a0bfcd86f358a43734a0beeaff1bd8a099a62bea506ab93cbc68a378a9966a6296998799893d34dbe5e9de9f31d0a54c252f08d3e9a5e9b8cbe722e5f4d74d8a7720a83d1e2934ce522e2a7a934e426752ca5363bd2f28058e997f82e11cbe33ee3fd2ca6a7f934a454c53a9be4f953fcbe6fa3b84a2d1d1d0fbd0b1ff566f53eacdef852699ef0f523c699e34a090f3392eab5293c37a0c70c4a55f4f593edc55a4fa12d9bb93febeb21509455a4956cae19e34bfcd5c3a842a34137dab41711dc7f31a521a721366792fbeacc902f51c30ec9699817fd1fe0dec7fc3b2588c4ff7e8ef3e52f86d1ab3970dbdc834ac48e53910c95c94bc308a25ac64b41a9d634a48765f7e512ed17de1bd0386b9ac90e1d08e0c3131028938317dc870f45149be1bcea390ad982c32d341d530b1dd3564769ed7d8bbf1d69b56b10b45621755aaa053255029eaa75092a814f553a8551a5090311a50188ea11d8269398b0b1d58610969047504e9a42a158eefd368aa14ce53a2b8ad63fa0bf5beb0c496b3fda8aa417955ead05e45752f82bdbfeaaa6b915be5f315aa709c3bfd2c33c39a98c052c0b81702eb2a5feaeb309f8662193531c97ef9c97e82e42facc17ac6e1b65935981742ecec6e1c67f23ffc27fbfbe7ff817acc8642f0c04db381fc86c9c0fe4310d03fc0fe13fff435c690903f0a04fe33f8d4520422cd73244665ae011aad2dea4cb37f446b37f77a9391a07cb5323211aafaf30086b34362733348fd51b005b82f84dfda1bde543fd6200c503fd1c167827ef6d6ddfda2c10d1186d10358a048f349511086f9489146b31091e612114c6291a924d2a25badbb47f754a2ecd7ef9bcbfd96a94d18a9225ad00dfca326356e929546cd290a5e4f6ec45b25a9b284771929024adc64698f0e38084b5a5ea435c51a8d63a21b8081a40945fc10469a7b013f86ea61ba9e6a8bea5197118c9a48b8a6228be3297361b22f8ca2eb8fafc3728ddc50c0b6ec086046f8218da5e68a70d7136fa375c893125026aab995a0ba5a34a0094092aa125002dba5000490940dce6ab093e1166df4bf18801b74551b68b6a8d16ddcd0b9e936b8802d12ea7d3cde4f8b485610a280c559eee218bfd0155220794832ce5fd5d7e659cbfb18f72a92b51b8ce5346cd43653b2b0b17e5f16e51c1b1,
0x1d2929250127295d40440e61c3a671587026851fca15a4b40eb46342079a5a017e9c74cbd606205fa6a33fa334048148b5c1a496b535fda12093f3448b499c16a33400a07af66932d3a969bf40d2b8e0454dd340f4aefd5edebd4dd31169c0a077ad9fff4bff4e18aaac74e487dba7fcac60bd313955583edfa4b40e1342b043169d097b3955583ecc3a642e9d0e851c2a900c774c85d3b4f42d2889613febf74d8b43988c12ec3f6e55acf35af55ba6a2a9c12a6504ab5814956b3c81193a8ba78d4c9abd12c6d24bfa40fe2b14d925929972e4b04c5b1d6be0b1894fa82a20515ecfa0dad7c1a5517a38c2718686060c57b2538ad7ca2ad7cac7d12fa43926459bdf3450e65b47ecdcfacdc255303155a072bd922ca83eaa515459be6f72f778bd32ff2fa204be89bc2583f53ebe66e6ed4f8cb90ff8ad75883c837d1078f98045158ad54a022068a0201b8f56300371eacaa08799a6f39cff99ba6699b7875edef59efb79d44b93f1d3fb7ed6f87bc487c2794ae62395246ac81d92c872a0d7e441c324bbd6287f43df1bdba6a3c3816601185c0b301174fc3068f9e759c25a3a59a9fc83854ac60fce995bd057dd430ac68a9ccca55355cca25352b5f0967877987c9c37bf0c4de68def255ece54d0faf7a6a7bd7bd378523e614ff2bfd9fe5b5ef4df2c53fcaff67f96d7bd356aa441198fad4d48a8def129359bd11bde24e1267104c7e9a38bee3911a4ce44ded29a821c525aad7222223397cdeed1f5a557100b55ad20a8ac5e98ac415e842f4bd71385eab17ba2dd849af1395158f87024e2b5f18fd7df18d67d3dc0dd3de13c37e14f7914f784fd5e7d229efeaf1150f727956d3f6986bcab3dff937dd8e16ad3ecf063476389674e69c78165a49910dead9564d19342d61be4d086f86fa1228d4892ca02289451bca0a04bc97bf4aea2ad2281d5af8a550b64aa48a1bdfff4b34a9c545055ea63769bf0cfd2bb157717f207d4c33fc412fe03ff8bc497defc07fafb3b7f892d2017e6940edd5cad04c55c31fcb34b891e048244b37a271e5c92b797242cc566edd66f100a48d3452510d3bcfc05104bfb52c5eaf880513fb5225451d4836f701d34c11a66a21a6086dee1ff446e9bf116b53eaf8958f18e1afab7eafa234d63c24b435e8d92ecffe5c86e61500dcb22ee30c5657b38125b24adcd257dff09f92345da73fd8f0d7a461af1672f4c0bb9ad02ce6168c16684e84f34deeb34279a915ea8ce164bd2c94a90d2c96799acda54cc964a126b3af5455de59a5babbfedf02fca4d4a7edfe57eb3a4d664969e5524545f72022fb9aa4a43e9c92d03e4a4e448a3599f127c8adf993a42f5727c5092b4b93e2849be5651a484294962a251be82a2be287d45493ea2be437e8ab1f7cd8f3eac7df45673f8c76218e49437ebd9c5aa291d1ebde4fd8bc86397a7c057c3831e44e28a0724da7eb55cc2d316d77f18a2b42d5d39fd5727d44b0b4b4e7f54a3a394512c31c5945b9d3648c7292df431fe963fa7a51fa282c2efd0ffd452da2b988f9bab85a58c0668961ed12d9950faefb7ce76afc62785878f878599369ba661e8fbedeb974c7a4a9319aefda24a1ed7499cd4d77e2449ed6b9c9c1251b88e3cd123a473d52f8fa52496c7e13df8fb276b6984f6159c10490e703ce5a7e82e9e579c41ed7655344fbf9934161cb48e4e3a4fa43cb24fe24b4be16414196df64bb5ce497948d1dac49239a71a740e91a4b287cfa5b487803a4ed625a248c5265bb5efaf52c9003c8d03c5ee824982f7c8925eb4a8d1d324cbbf6b748e494a6d3299c74d8742fdf28efc4611896868a93e79b76b6951f3fe43b7c93ad2997790a1f977f21c50fce78a3750fa87fd5fdf6d2f25513e7d7aa9e4a57f961acb797a2fbeda5d466a95fc5bcbaaf2e73448be24f927e71fefff8a7faded3f4013c8fa44e5f18714b70ead5a662492dca5a72496eaef3096f7c5ef958f9388e2b4b0416560e97a96f7d22c644d1f1f38a0cd4620e0df7f209077e3e5a4c60b46c7c41e735edf28fece9608e9ce78ac89e67d117aa0d9d350518b99ee9cb171b3f1b2e745d93c345d92a07a99fdad2413f676b671f72bdf1f0149066fbcb5f6071c08e92e129628252dfdfdbefa43d24a4615b418d1cae3da5e5690934387d357c387c4eff417b9c3af98277fcc63f272f959f2f5fcc7c2c4165f58c39f7d8aef97afe690b1e2bbe5ebf99056b59c012002ac70f86dfcacf06d58eb0dba1fa1d0560bbedb2cbcfaff2fa68dac5ddc4a036d635be6d177beb2a5eb19abd6b57ad333490fda657a844a54b443425542faeb9bac398ffd1bd337af450cf28ff7f59d34f4b4f45d395915e474ec62bc8e9a0dbb36c1361e36a1d0fcf3812362eaa71a151a10522d28807cc807c9255491020aa406123bb416ec860a094744ab2d31674d0185a40f81d5a8ed63e3a6b54ce99979950f46f33d1e4715d88cba37d1f38b39c4ce9e646396523cea6cec8e399262e41f99c5d599cf85c81c6b253f8903a252c7c12bd89ccc745a484863f47cccb2a7cac2333e168376c7b0f2c1b8f142e629a7156d0533bc96825138ad4d38946204d58c5f48a284e0a087a411544a0261169698a69896a898b93ea2e08b208a52eae3c32e56ba8494f438f27dc48bd7b1387d72eb114ef5e5d7af7d794ef5f29b893b8a78af38faf9d04faf098262d3146edeeaa2632bdac2f5bdd7b49437a6a368732e53d061bdfe3e5dec930fc9fd0658a7298bbd04d2d5bbaa2a32d6963f065ac6a0cb4c8cf0f5aa16332fc2014f6342c865358d0bed642e16342ccbf019ed743e218060870e6a70737d1ced7425cb4e423c3beed6247c7c5d4ed71441b1,
0x13e71796ebe11516ebe3096f0ef51d0e2a43bc59a5e7438a9e0c51496d1f202f4402f5341e4f9baf9a5470aefa8796efe31fd3852b945ffc38b4fd5c397cd516be6a9f426d5fefabeeabf5416fe1c9604e72b9eab9e9b9fa26ba5871a44b49668d226fde9b5369eb3b309f591072136e1c84fe972b1eb7323e4f3f989cdceacbcae5e79ad01346bcf36b213cee6f345b29d64271159685a82696b9b9d94dbaa30541b1,
0xa97e58473054bf2c23983f51ce11c0b6f5ff547b0629a94d46af1b0635e4c2709bc7bcfe4fa8906098e5e453a40d52faf2748edaa7a46270c2a609edb1ebf79db1c3076ff309fe515f267fdbd47e1af52f6678e2d340c28920a1ae399035c99ea9a40c267b2553a849c8a9a48d714a888f27e93f9c8c92494e48a645b00ae956a4ab5a4c78091d64ce7f790e8b0a7fb5374c169276db20ba99db6c02be7f3b6ffb93fdb6e5b6dbf6db527edb629fed23b646f7edb6a5a476da28663f3108dfa1d4527169a8295674cbbe121052d9fc16ffc91bc22b0a4c5a7c64113e60eddfcd76efd34cb35c8e89a32c0f32fcb63e6b08c1ef1e6d27d937af3f9bc99447c748505acb248e4cd77d22f8eac21e20b5e4fa5ac8f859f1ff9831ad760ba46e10f53b1a363e7f2f9feeca48474bdb7c926a14a8d3fa927cf9297e9252fd46cb4e9bfe60abec43ff4961451a5a56833723d61e8b59e2cffa1e5a1ee2ec3ef0e9e2df59b9f327224897be62d4dc98c2ef5929225f8b5dc5697db9e2dcf1540c716971e030faa5732433c065f572873e6e0a5278c2db154b09b0f2f1f605bfe73e52ecbcdf7d5b01b5cddeeebbf9db1494543f178bc56376cfada5b3eb8549867ef41a69ff71f5e2b8faf328b824de64be833f7c97b6526fdc08934971f5a284feb4509c2609f806a33fd6f81371c55170b7a33e9bff5c133e62970a4ba1362b8e662e2d13169be81bdfa540de09a8b7a06f04d45bd28953e6e6ede857e5bb6f2b44de9484c13857d8a15f51db695a4b49a317efbf7f28c57c499adb6953e3e092d49cab8cadf654f92ad09395a8b4d1b15a68792107fafff6483b17338e616e600ef8034ae27e9b2d52b3b27d95c88dbe20e956680ea43403c4fbebc2ddf2b4d3c7fae05ad28b7b4900d1aad9203857f9df82833e69e103b343d22fc765a45fc9e2796b4df059266a93de94893b7a22a33bd28ad34f9aa4a6149a2905b7b494cdb71315a203c82da1f7adec8bf13b6e287a7b433ef57efffe58585a59431e3b66c4184edb1ed61484d07eaf20e8320f5dfe05ea2f2c41ebbfc0bc35f46f13cc29a97e65ab4c1745e5b0f298f417b6295e548c463c0b449dcd6a4e05d098f148fb8a79bc56c3105617c7d0d805e685b94e1a05e8f850b62e7433519af151c1b1,
0x5b22bc686e0ad1a4f1c7443e94544529277acb4452d13aebafbc143522413ebe1a85bbe1a8abdf2b608872c88fabfa9cb6a7a57c83990984e326916507324491d0458b2ad91d13dc15f55d23eabc47d57c890b2145948a5a491c0a51c0ba355f244a0e8257e65c04c22579672b698b0762733aae44a988965c2b02b965c68d4f3282fd13798ade0af014a9c8875c3e05e0fe3b05e0fe2056a77ce5960fcf3c6ffd38df9e7854f4b5391d4fd269fd2e154f7983f2cc518c23edcd4c89842b41f68e19a7d130f6b1e61d39af2cde8a57d857dffd9fd6af2d8f3cdf7fcd3fd9fe69d2f089d2f02af2f2786534fcb669f3ccd3fe9797474bd7f9a2cd63db1e7c23228deafe1d2270f16f57f8ec5563f085b1d6c7c743be3fe23e2f3179be54dc2b6e04717c8df5908983e30adbc13c1f78880d9aecfe64141e84a9f56915502a3d02ad111475a328d78b46becde35ea9ab2a67ca9aa6a37da9aa6525b8de5258470b533e0aa879f17ef27efdbe687ca279b37e63c3f6a243cd491a91402fcaa8b2bf9551bc88de5a08ab295e6454aa34f12d9120b6968a92de0474730431827ec8b32b5f735fbcd83f6cfdca9f03571fb355cc8fd96a8221309d2213c966590cb41e440a5c40f79bc1410f22a26f65732ad641095f9158b340f25ae642ce1392bcb3dc427564270a56197b73f84e72fdb9f1ab142de55fa2dda329f0a54fbf4a7c065a06285a53f2af0a7cc09e65bb16975e85a5d67eceb569d77e9e4b1fa2d92fdc902fc1004fdbc9d7a206fd5d7a08dd27f43690fd86aeb86de575d305234f3795c7d11d48b5c9aeec5c3e69f5d248298eb74d765bbfd8d3494a59f0ec76f9f49a30da961b236ada590c455406fd4fd957f2cf85b46d4be7c6af18b3e16f14fd5f050b6ac7e9fad387430b449a324d745430d125414f2708348dd364be8f38ff506cd653619c792c0a06f48fef8f4e3ceb5c7b37b57a97c6bfe93fcc9d71ecdf26a63eda294eb1ed13c14e3cbd1a43ed4a831ef2efd14d8de0b38fc91e9e8d7b88d7e8d28ab37a8e0c290fb14f963efcb49a03a9271f93e5f25d1cb1a7472dc47b2d81e1d9afd7828884ba033de9e0a2212e80cf2ce13e1d7a748fd5ae3e0cfea16311586ea1e6f970f06ae3e0cf72f0d8b188abe9606791b3ebe80f0971f963e1680f23709f6edc3cd43c72fff491bee3fe9237bb5f11bdd88db71e41b86e13523e237795ca984099ebbf7fcc314130378277da4a5e348f9a7a29474c1f026e0faf3e0f21d82d33fd5fe8ee5cf3c76faa7a140f7f5dd283e73f5dd05584babe79c2673d1d113ffaea2505a5913efaff1e283d44f33574f051b1c28b638bca8cbbe79d4fb25df3cf64bbe3569b981e797ed484fcb607c6b807e07e091bc266b41fac7879e2efdec36b6fd5b7e852147ef97e5df3fabd0758f26df6d3f4db46f130370f36dbf44b36cb2739fb2c9cfa3495b8ab811f28cddb1458a336377c944f8b4b2e0a73505d6c1653ced22694d720a85a90a729b717371441b1,
0x2d1f845f845fb7804b5e0b340102e9e009963cc43001d3bc7d46e9de3d254892c60f3a6ec1ffe6fcbed0626f1f1378f0ebe3c256a3ad20b45e3e7865ec8fe0ff5de2783fd779602306ee05a3238a9134970c547f752fdee00bc94eb54de5256d2d1526b48fbfd69229048c5c8af732262b60e0ffbc102fc5945862723a6c578d5c0e94a6ad2d075a044cff6b41d6810c54517191c680951a4740b48c0270550083b09d4176041da82ec083b1d681d8e8b3c76085dae0498167301d020ed479acf7a6826a9c11e6a261674b26b5f24cca873773c965a20d4d06353c1bc9f6b695f4a4d94b41d2e060b852ea3e786f52029758fd27aa8d8fbc7a56d47cf8de2ed91f7d3ed91f7c2cfa5d401798079949e5527c594c81c6f3184042ef4b8970079017d296c796652d8fbeac7e112bdb1ea9bc96552d8f00446ef58f3e68d8f94e0aa6fb53d4d91f357d3ee69e2d9abe9f734f54e69f29a86d5359a4d3cf319220bb93afc05f54f29a7c1645469358a800200d6135c77ace917e28b853e359ae6424d685fe6e74271459fd70935a17f29ec6fa0ffd7cee6c500ce91e269f29eb4d3c53ce94c28da2b5853d20a8113b8794c9d7fcd44fae13396532f23afef3b4e79a0f44fa89e513ea2f1a89bb9d7eb4dd9682d16536ed6b7571441b1,
0x1f46ced586e7cc76b83b3d61f3b5602672d5099a737ce52ad57a6ce5bcadf96f02d6479b318f7cb728bf51a233ea3460d4a31e1d896e2a1a7c24243a1296c2624db71c63d31f18f0284a63c3314e0a0589ece79bbad899d194c8953205a12ed0f3a4ca3c39d2651c1b1,
0xd8fcd470911a4a9f94fe939544cb644b3cdd5c3d63e9f2294cd72f09578db50adaf1544a173cb5a53c85cd295753b4c91baa3adae5141b1,
0xed7b1d2190d62644132de32c910ebb541c9b5de5a7c8df738bfb7a1dfb53ac05a7c8dc7a78025bd71c842e4e7262123103db59ee4cea91ed4eac9c7bc039a4f53b1c872638bce41a2d3f50723da9bd7a71a763b91001a4eb9b5c4dd00858dcbf7160e2218269f7ddada09ec7006d36c4b75747bc978c9a70134e36f99426b9fbf3435dfc5afaeb29952b9a78f7131836f84927126d2d7b71963dd76271eeb8936e1b7dfa85f3b9f4b1faefefcd0efab4656e7cdbbff90b7efbafbad3e686fbf8b5e139d3d354312b5dac27fa73b1d0bf04ce57313397e1ceab57ab04f883812357a892e8cc7b73b8a4e6ec1923d275ce2dcdf7dcb53ae766b1fab7e33a1e2cefa7a1c48c0ad1a175d4ed3243eaea76992171441b1,
0x3f4252a51129514a8dca2bd3d50797aeaf5514aa46252a6e2a1e4ae56b97dd72fb436a33cb1fd19150f3d59196c6d07286e7be90d934a90de55535d9aef879634d6d07264930735d96458eb075d63acc9d97a8d7f43ae8072258f475d3075d30a265f6d3d0e6b133b3f4810671e6a4fac3cd47adf9551eb7a6bfaa999a412c7abd95516ade6d5a99235ee6c9457b93c9f9e2e4d937cb26c9c97f0f5f652c34b054f5f499a96252a787f12675ca5ee7331e95761e35ee5a7c3d35bc3fe1ff4dcf5f5958d69ad2b5c7d957ab24ab7256bb2add5d7cfefec79af72f59adf1f8879e1e2af93fcbe7f3c4f0f156f9a0e51cab957b9956c9fd1e62ade8559e7c9ee7e9934d68ef3cf72f4c9fd3d7272add0eb9201e7b9fa3ae460d3de0e1de9eef27b79a7bb9da8d78aa67af5e83d2af936e9e8cdafa0f4f327e951f2651fd1d5cb6a96f74daa5bea3ae0cfa67a19f4a8dd9e867d2a1d5b855ba1d5b855ed5d2b9d1d36a7ce951ba55c7ae88ef1a7695dfdb56834e7dfc7c652adf8ca559f1938bf4c3ce55d4fe7e62bf715a7d4d3cd38d39e72ada7f2d07b5025683d895a0f5fbab6173f9faa34fe69fcd1aa6ed39cddc5bfab1ead42bf9e1ef77e6a2df9d16f4e73acf467b9b1f4b8d4e6ec336c87b19f16d3d6d63dfaff49a82d5fad7fdefeb5fdabfcefed9dc9d773884bb4253af16d4ea54b825ff606e6c3e7eb726af5f9c2c6b0568f0b619a42eba9da651c1b1,
0x632658caf3e32994ac66f32eed7199ea360afbd2663379d1b2ea36f5537d4ab24a5dbad2dd6032707193381895ed7beb254471bab9bbf92afc65959c6963eaa4e256709b6bb4387dfd9568f47effbeac9e8caa726c9a7250de2bf24f8afc9392be4db56afe5abfd1249ea3426e4c47cc7a652af2861e3ddefcc47cc93d4fc9d7f9b9d3d9c55cfdfd53f9fa2ddbb6b5c75daf9752d365694ac7a03a56bd01d2b1aaf14779fd46bc85fad5f3fb4d26e1ee91e7a9eb1cde4da7e8dae99aed1d6244bd9c5d854751689683d8dccd66b9a43d943b46ef5a6ecb9bbdcddee21f1ae5141b1,
0x362c7f7f1fbf65a58dadc8d6c0e76b6ad8906b6147fb22429fc75a9b569bd52260f6374ba63ce32b71441b1,
0x1ac4ca95899d54cae6ab15b9f93231ebfa3131ab61b57fa338addf5f0ffe4c7e68995d1aea357f9f9b8c36961b16c37727e962b9a586fd61d4fe6861b17e97352c37a24bf54b0debe9a187f539fe4b7ff2e6c37e4b7ce6c35c986dd3d3930ea71492195cfd396efe5cd87538a490c9e62f7bb16a32479933d84faf22fd7a83cc5e2c27d7f158a9278bd681949a818d2a32493a1b2492a1b96c924f159249b0eaf4d61512fc41512e8cf866d577d233f49dada24b26bac7f580c7aa4b7adcf4ddf4c97afa0c64b2431437970caf6b892d57e24c3bced9252a4962fd526bb8a76e92c1c283383c5133d921dec497ea48743bfbd8ec3be93c5067877b7b490ed243a3a133415c1fc1a35d24391df0efdece1e98dbb2a5ed8409820bb2a3cdd6263a48f674c7491e8b7c34557126935db5a95c46e75ea8526b9e48d1aa46e751ec9de8d7b21982185ee1373ed60b2506bd3ae160ed432bdc1dab270b050062eb97ac9cbbf853ae5ea029d9237a8b44052a4d46b506a3ee124446fc0f40dce810773c4d4237e07cd5467935941e7a8d7b49ae35d8fa1e40549ac4af43d92c0d54425c98bfc991af25837651e933f98bf46effbfa6939f8a6eff993fd39d04d4f6d581efa9e4e78b7c4c66e42230dda010dd44f97a01fdd6f6f64fafec994669875ac3ab91d7bdf75fd3807f759d488eb8480eae5636ac5658dd7b4751120f5ed4eb61cb6b75d81021cada05e8c448b42d7dbea2eba9d72de7d18891685df5175d4eb97850bbea2eba9d72d314c1b1,
0x272fe699df31e6466632cae8c8c6bed32bec634cd7d90afb4cd0c71d4052b8875d48c7359ccd5fbfb33a67e8119fa6961e87350c3b469f5d97a1cf64c3d43cd2bfdb40040069135366f50f3fe7434bfbefd799e7bc4af95800072d5fc47b24dbc4d1073e943260dd50b6315ff488f5bcdd2eb79ba033ef76706f5e0abba44dec1757ade08987f2ae73b686eebd8f56cba98764f61db2cf4c0e8594c951ce17b2857efe7e1ce15baba4b814ce07fb0207c039fada218580bac06a7d333eb061623a0957e0a1fe7a428d3f9934ba3a7d7a7d2154487fa85d1b5e11fb6df8edb7570e687fb0be908fa1746e8479474a1847fa3f423dd1ffd08fb47bf7f0d3fb51b7fd90180b2c34e4888478e611ffd08f467f64f881672532d36a290901b5a87580e47ef2ca800834ada327c98d7934135847b2634fd411123c12e475213db5bc3c89801ddaf4acfd7d499526e027fac8921780224f026058bceade4480fd718cca3199426f04b1e6a80fd78ee7580ed2bf09dafd70ef161d491d0ebf75419f1d1e72b11d10e53c23733cda898119fa6e48fafb9c642632791269dcd32c526e2c4b92622f3592686a22f351926d484802153e9eb33264cc02675841a1a63ad59cc05a01523306ff86fe1d12e85a48cc2dd8b16f0981396e3e3e6af567202a348001aab9aefe8022eb413dedb845eba3a13f4fad417f7ef857ffa7dbbbdd708bff755ba3add86ff80f3fa07c3f427c7c11ffa7dc3dab03d95cafb1ca01177e9cf55c3ed3fedbfa7c5302f98a48ddaad5ca8a7f92be4a5795e4a152bfa7e41cbf597cfdacbffc96f30dfac3ec91ba5bcc34b7fd398695a5bc39e41a08b0e93d507a7965f9e42a826e03a56d2783de24cc39e96fe4f33d2a0f54a199e895964071f774e4d09d193e4fd3323da1e1d1a3a11bcf716c31e4b79e314f38b8b3de43db930d8bc561f648ecb0f898b795275aebf230ec34cedb4cee67bd3eb0711e6e4c374ec0674b0e32e9f580c35d7e8e9f4bafe8f0f01bd5fc5986b598ec30d7c0c0993aed0488fa4ccdb4c986995b6dcfad7f210266c389da0d78e62de7598e0592d440c6e5b9b546b23a8e68581cd6446d4c759c61cd0da1ca86e55918ec3956463376008086ee87318c684a1c000e55950de9b3f54d59a57e816dae276535b701713a026dadbced818e630cfa8ca9dc99cdd6e5141b1,
0x365ed0a603d4e4b472ec0889658a5c879a4f2563c42038f10bcc85e7527bfda57121d111213958d7f57c645c231adc9d1e4d2203c57daf513588bcc45e74ce55378434f27eb112f354d4febcea4a6a6d2a644f89ac34b2f92dd536852236ac549e10d0854b1fcdc298cb96eea65cb775cbae9e7ef7773facbf777026a37e1eaefe7228e79a5468eecf7ba123deec07108421eb69b9f9e2287f147421efab1e40d65887e7c472883c0d22279200522986148806c029f281c9902921e4c0f28691d5a18aeb61b73ea855a32ea76992171441b1,
0x1729edcb74e71086938907279b0bdc7a78b5e9278b5f6078437363f16bdb3f9c8f843fbedc3cd2037750b42eaf500f0b757ac073db5018f58b15afb6c7aa34db601a15fbddc2bf3baddfcfd855c3c455c3d527bca03c200f0a30036e7e693d0191bfbb21ebfd612df62ebfda6fffdb5fc46fe43d01c785a48f14bb3e61e8dd09eee7a46912bc5725712c93c924a2b9e67780e91d0a6cad1b4248c03a3741f3f26b134eeebd6fa3821a3c9746df3f26776c7bbb434fdaf7d1a7ed7be9333ffcf2eaf3efed6ff6b477d35e67dfdadf266b7e7ac2f7d0e08da1c7a5126af6e673e9c9e9b3e97872c4e3d081c5ea106f7726d810d819fd4d69a26821508c1c4365504f1c26a0d84d43690a86d2f03136989893f29314c1b1,
0x1704d2375da0b792310a81fbf853d49ac5734c2e0933a7154264168852c80ea2637615d2bb09e923b54f32648ed53cc8b06a1132bb55220fa64c2e0a0711f2104293523f224788e85c29f5e7ef1f70f0e9f3c7f9320ffc85db7c9907699af819f7b2641feb435f7833245000ec2140741c83e610700ec6d507da20fb498d900e2680743bc9a171375464e85da50bba54e4eb2d912b4a8eeea1a86545812998518752e9e89877d6738b82739e8fded9226e9e1291374f1d76bb9e21e7b73a84f1739edeb33c19b66b84b5d12bc4def7f19f14f2317a2dfc518cebeeeb6e27e9cb6b63dddebddeb331bd397d08e6cc6d96e90894636cb7485ebebe9bb42dd98dbb4d36f4321f1ae5141b1,
0x148d3238b911d9196e04743c2c2b942c314fe69e7c9967ab9a50b7577b44,
0xd8915e577219e86bbe67b46d2326b350d888f698b6965639bd299e26b8f9fcf4696cfd68feb12d1e890f8b70744,
0x423b0e94a791b274ed193e69990b750d7377b44,
0x7830a8c245b2329494f68f2242d9194cd77b6551694f66aef6a2e3a29fccec4345a53cc79ab8868b4a798f3577b448e9a72c77b44,
0x2bdf5955df44d3acaaefa3a5e26a537363e7e65573776704a604595c30928ad917e2f706c9192865dbc25f250cbb7d49377cb66cfc76ec6cae2b623b9ae2b6de96b6f645384645bbbd76ac66e6224185ccbdc138470aa73137827253e08b9177b26e53e7a725c4bb6ffe25ff3cbfe4b897fc4c1174ad2e57e652972b4bf55c9c83f34b1d591da508fb6d4be1d4b849d84956e2d6f43e9cb8fbf5f9b37f3b194a1a968bf9a519117abff57f8495b23222d911197a76525ffc28e722c22268ecba2e5a2f3bc5b9a0744,
0x95b3d7fedfebc2ff09a0bd45a0455e0674a5cd4d14272d80894a2b6752b7b53c5c3aed6f3732db070ff12f0495bd4ea7080d93624dbcd99e8af44b1479e9f097a7e8b96d8bc33361956d79f4e13998ab067cce55f61e704a3cca5e76324cef199840c161a33308182c73700099d0dd71cf05e6661cd0368f1284445d8f5fe62680e2c8f05e76b696bc17fd97ee665cb5c8788b5c849aec56cca0304a61239464ec42c32903d892cf12b6b2986d0061b5c2f19ac3f5cc97b6b0c24afe80a2ffdca4a7f7fdcaa2f7dd8e1147966fa6162e8ad80bb0e77c96c5c97c1e803076a2f2a01d5d207017481f69e8ebea75a7be74c6ffd30b153b3f2f4f7de93df016398f286ba07cbe8bf2f01b579f2fac2b68592ed17ac1e252f266f13278caff0657d3279b501ba864b6163293929ea5e1024a79612a3df951c02f0f2f24bc13b8356530a77a3a52f7db676cedb474ec4e69a3a7627790581829b628a45a2d94c7c5b9a7b44,
0x38eebcf55cf5f48eff4c0ade3b935d8451df1ddd978f205b5b3d5b5536da3a2ed78a5f0e11d7b4a75ceb676bc26e8efb89721d13c52c09e6ea8d205400d14b43c205098c0a1d1ae2b6954d277951c94654e32b7296a7b44,
0x7dda839630889db6a7a72799a4ba2f2da27d859a4b2e92ddaa0e3ba76c8a4b6925a60e4e6db21db7dadd9ead9d92b6d9d6fb1942395d61dd8ced7bea16fa98f44990c6627daf6893368e517396da2c24bb3aa0744,
0x4adfe68dd7fd14d7fe58a84584d1d225fe984e9d8f408c23fa5476097e5b08f338a708f6cd335edd5069ec0d3bb787aeda11a11e8d3c888847f0e2334e2392fe629794bc464487c3afb5f6f94392f9a77cec501a77c9a776a6bb475b4066226fbb273b0d3a16d0d3cd3be7459eb0f9d167abb9823847ae22d080fc3b70d3e4bc23d77e5e14bc064bfcbc6e6f74ad1a2e69d4b42c3b5608be869f4ba334ea51a7ca22369a899af2a7376b9a7b44,
0x595b73b08f2bf57d811d7a46da47b1530d79494a9f5273b5708be6e3eae72ccd336c10341ad2a8a941ad9d917a78509fa6d984d0b9539bab1b758b72a7376a7b44,
0x4e97b4ad9e65e72acb3527a5e63e752ad4b213fd2a97309a59cd98cda598bd59a4c448a90d5ebd560cfb77baef5833eda40daaad9b336f7f9cfe47f92d319af5b9beeb40ee6fb9dd6a5000615796aed810b8301357b0aedbada1eb5ad4d642a4ea48aabdd791fcd8f5d700bc12d408adf5d9cf9eb2c5ad1664165be4b28ff42d9332b7c1147fa125b66dbc98693a2cca002f5992ddddbb61a4e84976eddde1bf8584030e08001845df48fe2dfc3790b67996f8d24be692d0ab25805590379904c3ea0db67d179bb00375d43d559fd7ccdd9943d5054125fe6fe6e9af42049afba3081be7799704f5f465c101be612f3153345bf05fafaab9bb85ec135ff5b17cdc281faaba849621d953e6457b726bd16635ded11fbeb8b7d03c9741d880854dc846a6a9e898d0bd7f1ffc5ea6faf47cdf8b8e3a54c4b02d97bd6e572f75a9b9b9f3c0d973e73a4eb97aafaaed8de943d593c7447d08ea9a7c1f5eae5d8282e60c2e5de9444b0927df44b0927e72c7b4fb19f51602a59a3ea2c05cb90baa0744,
0x111eee90852f508a5bfa4bafe02fe5ffed12ea295c6a45780dd2695afb5adb3b2f44bd26ed19918d7d64774bcb54ca4d3293c8e46316b12f6d5d12f96ff9ee44f7ce43f53136b5768e7672ff5b96f9c657ac5ecb4e4ad7da8fa4caa50f5f9f4a58c0eaed2a84cb977c5098d2a344c724ca2d7ba9b86b53425acb3c4416dcbcbdbadc91ddd1eb4c3a4eea3a4e1aead6aa7c8eba218e86218eee8e02e0b62d3bc6b9a7b44,
0xbb5b53baea84edba473392c38db25952072a12952072a40e250081e4b08e65e9388ebbdbda387002d665eb847a939bdc4aa5034865c3202eaef32ea5024473a96b3932e3925b70e0d3c7bc45c9d841b4d3eb5469eff291e51ef76ba7276ba764074b5407421cb92dd5c22b293416c9ef6f7c0228b008911cac5ab939573909621b98a3a884df8e4055cd6d6cec251cb64aff997d7ffd15609671b28295e2552ad33be643972fac5a677cc87065db93b9805d84cbc9711ba4b9a71a77a5aae6e5acaffd4c72e5ec26873800bb49a79a1a768a534434ec4007f10a5d2fe8aa725d64cbf50d28bf72410bf874ecea4dfc97fdf97bea31917d17e1b0a53de5ff2f0e45d356a635beb0f29b78745a95d5b553060ae3bba764e2bd1b271534e5321d1f2c7376b9a7b44,
0x8471a1af0fd545f411f9a8573d78721cf685db8d211c682395047477d17f9b83d756a44ba9f0fa9a16c894328832b23542e690f66966af68af08f44a99f38f3b37307787ac897c3ea611dc879f3023b91011e9b0c8155864285e436485d003a165098ac87b42acb643dd876d0005fbc076f4ba3f768fb7bb65a3edefa9a82a518ef438ee9ef106042d6d96ba079f5349a7bf1dcc07b4281e97429fa1e77411a934bd397d7307b56ff72f8fc3db37a2f07b26fa733a7d13799d1ebd3d1c89bcafeb95f37a07b369d50fa662181c35ab8766f6ee636cc7d7ada6dea762a2c72b6895e8abe843d3b1b7e97ab8da34356db0dd172db135195de8dbb9e9a57452ba7a4dba90488d252ad6268425cac336d436b7541035c1068d10174cd631a043e03fad25da6199131ca7eb1892ed3b6b4ed9dadbead9d8c5e8c79b82d505c474b02fcda1f6d817d2c0ba879b7456ba1ebce6f9e7edb49e87d27a531e66648cdd44eefdf8979e7c468b2bd876d60a9d4bf7e93bf7e93817d4e25ee99ab953817d4d6abeddbdae953d4cc639dae847e99ad36674eb135eccbeea5b345f6f5cc1d12fecbefe8eaa84af5d4bed41509545d440c98ea66aeb1a71d577d3d7050198036ea996b72cdbaa6e59b754dcac2b8d5c7de1f5b1fd2c74afd8de953fa60b1aa7f5f5a9a4bc0357f2ad57247e26fcd371abd2bcd5e6dfca36fc295ee50ea8f4df3943aa3d31d0c80becebe2e3ef4c0f2ec61dbed2ac6d6e26856ba3a15a3ea2fca933aa0744,
0x9d2046a07a57ac40beeb103dd2f69483b26bda2d935ed16dcfefbbaffe5fe22cb9e7eba83ebba879c5e7d7903b73497586ee25e1e65e7692d03a60812f0f32f1d3b49681ed312f0f32f1d3b49681ca986e89a54bcfba769db48da625b674ca84a5569a73a74aeeccd9afc8ff335f6a005d87a805d864b40ec325a0761ba5eea5e1a61b4d7b98e846e8e99a4679fe61191ce7d43a71c65be1d47be3de9efb6fc8e495139c3ec1c3dc3d2387d8673ec2313dcc4d8d87b39f5a5152aab932eab2444593fafe79b246ba4547656467d715269d551954b5dca66cbf6a36fbb7d35e0d6570170e7cd4711875f6e1f76fa6bf43a0ec017e0f9f352bb00176e6199b43f75c7ed3352a87cda2a7a1d33d0edda59a4cfa946956b4bf4a16b4b4d5ac47e9af25a0786a8fa50f9f5283a5174746ddad39441016b586a505298e749b47016a348abeabda54e4a099aa2dbaa7b44,
0xd4a8f594a8b52694315eb6d9f4713d1c744,
0xb665b8e8e2b76974e5b11b686a663a93e4c72f416d2d823231926ee5d222ec4db49b1470502ad453a2dd5c6da9909b416a38e46a950a87a4a539c57d3ecc27a34e6e8744,
0x19111317f13b3a7cef68793cf15a6b5e77db6d84ddb6e5e788db61fd46fae78c3fa26d70a3a192df5c9605aea192c0b00d80a8d7f64b28f9dfb9d8eda9b63fbc9f6689b47746c9c14d8da426da168e25a3a1d18e6efb44,
0xba7b93c752369c8c4db479a2a734a9e1393f4759684dad6a6dd6cbd5c1cec050290f8fb44,
0x24d32517c9abd18f8ca63d32998c8890c63ca89b99e66bd45c75b3b26583748e761acce3299a82512d6533316eb7340ede,
0x1d13aa775134453b493aa34e113a9d6859326e92d4e84486bae8ea46ea8549793b47ab45d96a3549f8b754f6de,
0x63dbd008f7f56432e42edf211ec65db8c8452b23b9ed7c532f5ded32f95bab01db9197cadd08ddbf32e7576fa6b91b9974d74d79d5d26bd7a45babb35f5c9afccdb9f1ed7d0178f75d1ed717d8f6dc81c05f33a8bcf5c6402e658cf25a66d1c69f8b7db61a7ed7b9ed7c499ed196fa4ded78ddf66b99f48c9789bd9f6ddbb1b1a39a3188dcb1cc5d0b34778d734f6de,
0x43aebe89a1d23e94a8670d935e846eac970cabb8a25d723a0195b46bdab0a6fee5b7a432edc4ed6de587b25ae255a0664b5cb25f61cf41ca4f46ff34e34ff4f9a543a04d3d7405e7cd2a1c4d0f51de304a1ee3ba6b4ae8a5bf1de53f1ae53e250f6b89ae9ffdbd3b819f4e73f05c38c93933bf6c45bbf69b8ef62ea9fbcfdf3bcff330e4cdf3ff64b69ac239f7b879fa8ee9db9c375cddc58efd9c58ee8ee46d1defd3a320cc5bb1732bac7732f6c770f5d8c9b824e9db1df39e1e9942bf0ce0bb9fff447d3f4cb4a0449fbe96e15fa2bff49b705c328afd4b69042bff49fbe195f7f5784c4b37fc53e7692f487fb6dfbf751eeaffc3de6a0ea4dd82edd21ff4b05d92cdff067a937065740f57a2bff57cc7db92ddb47a3523b8dc341eb70d4c7e3a63f14f12bc71fe351ed86e325c4b722355d5cbee62cc1edb43de2fab25c914b69afc9bb5b874657564b916f712dfd25b89ce26ed45b3cfab6a2ddfa3908e395274b7c4118655dc3211ee1fa36e998abf4fb22afd30c847b9e9b0b875e9ba3a9a62d59c2332da3172f378d7340ede,
0x21d1decb2fed1c998b7f40f9574c70471974ef5b1fbd8d2a65954aa72f3ca5eb9b03db57d7375a7b163d8db2a71348cfedde8fae0f63d7a8f745ea3dd184784a33c9dfc69f277f80c2484db23a2644d098b7436d8b742134ae4db1b4d3729d8cf14ffcf36a07a8d2c7118c15b6e4680baa0a3b73c5b49dd4ed6dc839d756b25b586e5e9a1a2ab06d5ed15a312eb3248e6eb754f6de,
0xf110d708d0b33754f6de,
0x6c5659759951946ed1cb8d76546f748046f1f201113b37c31f677992393a88e5d2f2d672e76c933b672e22248a540731c4ba548a8711ca5f672e1822319cbafb4a2d710b5e3be12616bc77c24cd0e6300c03dedb6209310e323598ba8662f111df1dd1de434a60fe459160fe45a0ff4510ceddd20da26d8db7b4bc21d8da90ec6d2fb66cce4463765f78ee8ee4d1122d16b093b2e8676d7b1de9312fcd12f52ba4505620a4f1dd1dd6b584911724a32faa48fb12f85259266392c72f4c54ab28b7d11cfa6959560cac81a0c13d1909956a8be2b7528c5bb5de56ed7340ede,
0x440e40605e7ec880164f83639971cf6600e49b32e0179e3db942bdc5d7bda3de4d5e59711596cc87d65e3deb899e5565f7165e3de99fb27bfb2b901f21fc6a7bcdde43f8d4f787135c805d2f08725e90febbc87cdde43e213df02c3700dae4ff076793fe6e4fdc9c847371761baeab9a33375d736d766c3758a1037a4633cc022765c84473bd13b298f22c8d01084238131f22432bb995caae6e1a52b18f7284fcd275424a8c7a3b9bcb885fc7341d31e230489348137e8015b36b3be13ecef5eb6c041d89b034519f6cbc4522fffae1f4f7eb7ed1b6291a5e20036b0463e02100b10006d5001b5636903c63e4b66babf7db99b9a95d997dedb5f681d323189725b96d5b581029e2e38e5facbad7fc72e6329531ecbedbccd33e2dcb3324e83fe2625f16498d2cb9908b11c398ee2fedf33fe483c4b1a20fc67ea98f8cf01cac938025135d979cb059637ea0d7ccd397a929a362cc5ca43ed3172f34778d734f6de,
0xafbe25c81d6072ee8e840e76ae6fd9641a6d0c69988c57bd34b2d7ded573975d7442bac6d545eda9b4ebf6db8457de88e625d2bd1204dc67fb6dcbeee97daf58da229958a2d96d18c73b24be35a3b44138824beb6ffd442253b689a6da57f0eedb6c9ceded48ed12bc9d6d7f5990ac5018d4302c9344feac5f35754f6de,
0x1214ae02ed373c5c5017edbdf735ef9d0dacd7be7dac4497f5bec7b4208e31b37d3108e31b37d3a9cd1577d17a4cdf4c77da6fd363e7dac45d2f5811b6b153477d0d7d14d7d4df799388a4b66a8f9ed48c96d29af98d3a9bed8a6fcd38d3f62508915f3e608c8bcc01f339115f380c400711d148b43ccfa386d6a4345d27ed316eb7340ede,
0x1caec6d1d3e90b63d8cd5d5dcc3f517da55392823a552a52fe1790c9bf4d045869433109a165874fa1151e9a0895b72ccfaf422e3bb7fff6a755eceb89b0b957fbd7ec2e55fe85f2d95bba617916e10e45b8b044e9f32c26b72f656d48be76d7b2dfb4b3993b30ade53e6844499e121536c11271527474c699af65515874bb562266bc6d9a3734f6de,
0x61bac6d004b708687da0249729d805c86eb49657711a644ef729d89413c9dd08930b51913b28da36142dcaccdd51de,
0x2edf69b57ba47ff6e7aedcf4864848a3cf5db4ee87b0a3a76c3c24efdb25b85d4ae552a0d2772ded124a8349dcb7b44b2a0dcf4581b9ed741b9ed08b3b41bf80d3e9369ebbbea97bffaa5f1f3ffe7e639e4ff5f6c92e4e2e5eb62a26d9b3bfceb82c0b05b360b46ae7a751c34a3aeb94c6bae54e6efb14de,
0x7b04a49b0b369b291adff3cfb1d26579ba6c84bdb69d131d8f58abb19b596547271db4342c2cc04fa8f6366d8d63e8d8d81789f3197b5dbe5e6f151de,
0x2c5719b288a3efcd19420b8fc1c67ce2a8cd9f6b1b6b30b375d76d77c779ba43dd4cdd51de,
0x1c6fb6938df6d2687c5f34fe1c9dd4d55d769271b422d49967cbb7492e82bfdadeb67fbf7885010f7367fbe27fbdb37803f5842f6f573a8f547aa3db272e1ffa5ec1d57a5ec1c476f850c1bb7c7b472c1fb6abdbc1b0f7386176abd92eb8414314986ce0e3ae975c5c6de977c6b1b3b77bb34ef7b1bd94ca11cc676531da458443dc429ef90c40aa1de89e3b88629c051161007c2a8533853089863119dda99103119f51e6c72ec35515137829444e186760f86aa19fa5f79e97a88915aded8a769b28e31b507ef1cbf4be19e19d46f5538397d2925bd6a76f66b70c60b13b4aa04c616acafb5a985324a958c6aa4e55b1da142ddecb37b49ef42bbd6f65bda4938c5b2a58922ded96ef74551e94199571f6563273dce3a8e1944c1c7384e54f33e7bfc7e39f8ffc20d160f83cf7f8ff9dfc7e7198b86ce1d9e1838ae1d5d6db318c0ba509e8cbae58e6efb14de,
0x75a84d9da79bcc12b61bc3cf2ddb426c05f16c243ede1f6d8ffe860bd682d2df0bfbdc72ee3bfb8e5d367690d081642eda182f4dc51b416f4ea5df7ef4fbded22aa00e3d35dff4d2bb7db8411f3cc2bc33713db66d09fda821f043e29efe64dde85e1c687e23a4470bde9995e742cfb4cdd08559b76b8794ffd1c3ca7e66dc3ca7e4366c3de3ef32f2f3363ecb3e5e1bf99f2f0dfa1f6bb49b86f9a6935e7f7e8fee5ffe1ef742c87be53fd4bb5c7060e3dbe5b3581a628dbb1dba976fb69ac21ef84ffa976857074f6bb583630f0e1f4ecd4c55fb2ceb004c7f40ad4dfb82ba3fb34ba309a5d184db5b84d3e9de5d07225967e9a9349e655c50e44bd37580055e9bec8e59acdeccb3facc3d1f8463847c1dff3967ffd3610f4cde59f0eb709661efa6dec79e52e8f4ecd349facd7a71cde69b348e6f2fd3c34957a39ebf5bf2065b77fd56f32b46fd840033b06161fa7067bc96fcee5e93fd97eab2dc479c579223de22af0d27f02ab1eb0d3b612ac7b85277c31ee149dd563d0f72a9557794abbc87f57742a347a5521c2033300aa4ed0b8d9901c3404bccf174efc3f431985047a6c2dc3c7b5098544b23ee3dc612e3d30feedf07befcb4659712f5907b45b82cbe8e0fe8acd66085fcf0db83b60bfeb30b2fa5f87b78b8a00fc3863bec26dede2f5b87592ddb03b4374bad98efb0e544b61c1db2ac85db2afb3db43c5e344bee4ae348b9951ee08fc8e0fe2acafe66c3ff2f51f2d452bb1e8dbc7e97805aff04ed62d7d381a6dd8f4ecd7fb1e9c449d0dab7f2b061212bbe3a843463e57295df2496e44849c5affd6f14b15e308895231f35fc0857929c08478858da53c805af987d860429199c085e3ea4285150a8a45a37e4333b2fe006abb909045e8ee1987dc381e403b183f69fefb5d7fe5788df596d2b00ac6fae97829728f2f34ba6d43061a571148514e3c0c7e4a1b3bbc02a9629da1ba568cc6bae5666e8714de,
0x10105935789a05c16c1797053c0c3fb5c9dcf69b7fbdda6c05af30d087bfa8c07f059ab0f7f5180fe0be19aff9d478453c2521bfce89f8a7b2d4fef4538a1e4b37961ed00fc094966c20566a9d573ecaaa42b94854fb5485772ec12bbdedb27debe9f705eaba3658faf02b0a3c197b0cac0f1c2d5a56e5f2b14c05a1b9594a54291bc15372f3ee00cbe528d3c9f632f86a3745cba55c78cadf0b5cbde256025607b5539516800205ab2154bb69dca49ddcb9e6a9bcee5c9da572b4ec23e99fd4a6ded6602c9dfb71ba576d753be56626f151de,
0x315fbbeebb7fdbba44426ceda1f6e16368428b28ce6efce5ffc79446fe113d3f25e9eaa1ab1fd3616f97471d423545f308dbdaeec96f3b779dbedf77f1db11daee893b72b8d432c2ded517744bc4b30b33e2dc9c677649c2547dc97252be199fbcf0be4e2439c9caa56e5e4dcb0b4b14be456979f759e8de4fe5f93cfa96fc9f59f55acfd18a7748bc9c28a5fd18aa2cfa39e598c126793be68d967d024cd18c93705abbd6b31d2be47797c9c880bc9c888b4b9d72f52778fb14de,
0x53d2af6bb73de161e6f6e7bdeddbc259c670bf0c519be0ecdd74ba9566ccda57e556f5091636cd97728ba99bd855542441efee21115045dc4212f70f12f60c03f15f0743ede0f3dd8d3d8af3d8b7f6e2cd2fdaf1669761722f6807d46f78aade71ede172c88a185efdf55c2f1185d43b71a44ed21336d8ffef96a1fc00fc1bfd57b1b0d4b8b007e5b2be003ac90643ff842d5444e3c6147211cbd66457d7dc19f61494570a738164a94746112f0442c95e17c14b0be7e217272b2d95667d6b8b254fbb5f95ca9f433fe69516fcd9a790cf8d2da36d4cf6e7b16c5296ccaed32be28cc60f8332d5617a596ca59982edf3ffa2719bb371da6ff1e9d1c66f30f0cdbe394888b8a39f53679df2a778fb14de,
0xfab497ec1cb30b062ded0d7ed6196f572dc292fc35b606bd6f5789eb06bc97e5dec497eed6124d832360efdb89d77832eb7545da5df2f3375462430890d958669da5df2f33754626350b4ea66eb728c44e48dd6e8e6eb728c4,
0xc800c342e2f205c205e4cdc6806692714c201f26cf93b8a7440f55f0e3503d57c38d6136746180f902c6fa60603f30403c35609f2e103d56aafab98f9d56d5cc70d5d1c1d5557e1abd576dbbd5742d59042e43daed5d7f6bcf3dcfeab9bf1709b54c50380e6f7edc167e60503c165c2a56366967d3637444dd1132b7d13fcf637056feab742b7df113acec704150276c5499db0515d05998e5152c76b1085032f11e5d15108cca26110b1f0b15130ec65559d8ca89a62863400801a36358f3200c41684edd68059e1d0c2a3db59e1e66cf08072a02108c0042acd058c418423680c205d0c43601dc434359dad9cca142216cd0a100d66698f592ca18085fcf0583b02f3281470775982c99eb24cf31d0883f328367da9532c070ac754c55510b265bb7325932cb2c25d97793b907ec759d8d11fb1ac7b18665bf3d8cb33354b196223d47b45b58b3c3dcfcca23fda5dcc9616cc2772042ec285bced7d7ff39bbf82c83e0dd848a42e4ef59f73e2216913bd6642f59916b3d22cdd7eb3fe7520774108b34a1aa45991b4286e916646d090a82123bf2364eea4f42fc57e7cdc99f8403e5cde0161e693ac672f9bbff370159eebec3bafe53c1df0f150be4dfcea4fbafac60ef08416116611bcc2c52768c8d95133a53e5cde03e587f2f9cce67e2a87f95272ab3b5ab6613c2b531977cb99c7377d8a44,
0xb8f6d090aa747b40a8765fbc18e0bb2ff01ef8698deed6379854e882a1d554f27fdd94f968811891eee898e8813bb39faa5c9cc727d8dfee81727d8dfeeca673fb97bcee5d8dec3c9f54d93b8f6d5265e7058fbf05d0775f2598df54a065e6c42a0da8652e35a86334bb94b1a6cc263320d438d21ee1154a9384c8976e6eff05f8dc17d0817e231c464a447c016a991197ee252230982742d9fbb79182d3385498799fed76886ed42f769ac34d61f77d3e1617cd4813f769b438499e9a0ecb36cf966d9f237c232ff03f7499d099daa7899dfe7d394e2795e9d26d9f0ad797c7d8a44,
0x449b01d801612c050a350a0a1f2dcc15ac99fc8d3a9076b98de5208686b3450a0a16a12c0a4f9548d8c8d55827d04ff977a820c3b843a5b983731b06e5083bdc6aa1aa21800557b407fb5cc57a409fe4319845884fad543b80ef010987ff9df2ed7c90f7696330e080a5f9f6d6b46a126720fdb3e83b5cd6d620ed21dcc6e05290ee20b9c6fc905ce36e437ffb43de4cecd92626102f85f325f9c96e716828a7d3666b12e4951209f58b7106b287f8063460625b1308e337701de070aefa01d994b5fc9f51c0f99fff3d974133987f5225ce38c1220337c0e797f990fcd9b034b0713c0290d29690052e092ff9c89f78de65d1d025ac65d2d1c6f928ee182d998a21b70b3291888fc96b1b57bb9bc4b89ec3c3ccc4f06b170761381bc1817c1e0fd7c4f07502616fbb713c1d509ffebc4f4e61e0febc4f4e737b13d89fc4f4eab7efaffe7d4ffe1e27f13c6314ff31d8449d3beb45ad24619a27a3d3beb39fad16b4918663a7dcdfed6e8a5ba25cd59122b14989cd138cc39cc8132291c3083985306f92499861e1c4f7de8bdbc9f6b10a6b5eb301275e66e4cfb58814b24c34b59a9ff9b4a25dc29fd8316345bb8485969e4b0b9a1d7f45d753ba1e6775ee11b2f36b69b22778b728c4,
0x827bc4342c9657a1dac9657a395fabe5618cadd5b2b64d6795867b68403677a210d4bbb4d3f4357819efed9f9a57ae75a7391fcdb0093bb48682150d066a1edb3790742fe41e95fcca1db06c854bc4d6acaca11566bc9070041e841ba15824e81da6ccae0d5824e82f06c86806bc6bb62ae3c50c57c055c7b743b5db8ee85c553b5938efc28f18ec8685c50d5067963baa0cc76432031c163b4c63b9cfe7ed31d15cfe684e82347e684e82288c74730b032803b429ca12e499c328325728195f97ab65739901acb0322335c6f096638de92cc66c933779c334e5cdbd5d6779c334e5c4ab10bc91b58cd918c8d319ac85e89f0e978bf5e719b22ed5217e850e8b912925cf96929790c7f97c7f2d231f6f9a6726344d381d4bc68b83134e8b63e07fca3255f2f916cae6b5cef20aa62f6be3c4ac89bd2c08f96ff437bd399634ff24f00d3fa1b00a4b9e1a5a4a4f981bafd4ef2e54556f289cd57e5635001f2b934a800f95cd54e6066b9c9a572a2a807333405c81f9a1d2769b6830cda9e1a1d6d003a5ea9e136d1ac634067cde8397805df6f8805dc6f6866ba5d01025aba2ce11b5b52b93490ce5dae249dbcc98cc25ed5d7e0de0bc1e9e6aec1783d3cced80a31ab9d4897b4b3369124ed00e3c774e7da4032b9921276ce44801a623e7daed5cf892ea5c6a605aa00081f97cfe403b6480123fdaedd4e37b4d348f6a9cb5123e91fed81a9a9710eeff5352f818481cbf5240e5fed6188ff8a9cbd87db4efcc1d7b4c78a0df3bca5e8c409f0e891edf22ccc4462f6c8c4e40d29789ef7e7738713c77109334eb324f0627bcf91e7eae191eddec4df339dec4df3a37b137cc061e1f1b8ed24c84d3c7729f6c4de893976c400f9b309673936826e6f3cfff9e4b7ab35cfb672ed2cddb3904f46268ae48495e7db0dd6713ed521ee72a3c9d146857fef1246a8e34fb76fb4e5fa3e34648e5f0d397e8cfbf6f890628a8352f4a0d8a83d176a3651fa28df6bb59ba341c3bf620009c2702f21dfea4f2a5ecd86c0cae8d4bfdae3d2a3b10e4c80b46817edf0ed66e8b8745cd195d14ae94cdd75f5182f47da9528639531e3737dd30c744c4bb1995aea6257a9e6249c27a34f58fa7a34fc0f72f3ef7df3d32aef53cc9dbe173da2c5d925ca1aef09276a4bbb623836f41216f6bb459d0587dfdf7d2e58bbed46def4d636922ea36fbf8e7b5dcf73d076b1f20ce5f410103b6f5f05ea5a076debe0bf180bde0ac67f891a2fb882f7de83fe7f28a2cd2acff24441c5507f9cc522cccfce8e129117e74b31d2d3dd1fb7d17fd34b19f4bfb741e7a41ae483c2148910629e49b2e09507a5ae7dba97b9c936ace4916b7277105f5cd6ff40fc17fdb22ca7d11b2052f69b205204f734813e6d2ac80ffdaed6688c301f90bf29fc339f6c07f94ff6c07ea5c339a17d8613fa91b10be5dfeb696b6931407ebafd920b179670269f31c1699620265670132c8b38c88fd0c17a657b89be8582face13fc8bf31d64c631d0be59e6bfa17cb32a7c47ebdfb3ff29f59a8ba61cffca9e8073c259d02cd92199ef22e9839e19eec9cf7af79b70098c30de1c67fb60efeb6f36f95ff077f9b7011261966206328d05963ac5f504e1340098740ac19341c100740b1d32b979bc438a44,
0x146d620f6bb745cbb59195d08fe931174b35df0f97a2c392d5aebd52ad75e98be7087c30f87f184a8a867da2a1621c2162a21ca1e1ad65ecfba3c3f9d668d6baf539fd179897a9cfc37e5f2f7b1e62f74d668f63f45fa5a3d8f52ac319c4e7ed25eb831d8f7497a6139f317e8f63d874591fa3d8f4e7cc6bd9cec7d14cdf467346bdd8f420acd49841a954bfb44f63d49a74564822ce64117dbe20b88f9749dd860b88f9749dd860b88f9749dc135cbfb7cf6c26fedf28b438df2a1c6b8a1c6d10a7f5505a08547707bd4687f1a29fa670b0fb5020acd6c68a7e823347b5046455046517ca858aa81d974d8bbed82c8684c10e86102eb390996ec8aa08a29fd1014470e3dff04a2888b546cf8c2eeea80986ddb0a85159bb6cdecdfce59a55cdfa5e14c327d2c61cbec5c6f993e96b2898bf9c4dfacd289bfc6fa73ffcec545b0c509f63d39f903991a55864fadf8f611afc793bae5b5fea1a28e384efe53934b94e1a1a9f539d93c4fd3ecc262b95e9f661315e8ecbc3345df2a7377d8a44,
0xde7f338ea4f9fcae38d233ce3be671ddbdbf9eae11a14fe8ceed61e12e81bf83493ec24e879bc54623d54625728c4,
0x3434984d51fa8f74b610b612549b383a16ce0e874b51fc1d0a952593f924b06e938e2dd26da71e0bf1ba341e638d467897ed218e12dfd26d3494b7f0cfa8f0c7122fbcfde7d66886457a9fa3bcf0c8a90634f217d0790bfb19215f1eed55f41e34f557b606388a86057a9e183ed54baaafca860d3d2df957b3fc7d7679f707950caef53d55f7ef7089e9509150860d3e5859e3ffedc69eaafeca279ae0b24d13cd705d742955e9985141849fb42bf3f6e194298f1feaafbf7913350a6017a3088987e36166fb72104fede84c42709b0fdbe57edd78c417122b4d865fbf4d866830e95e82c0bec26da79ad21219c2c2120eecbedd19e0b6c52e0eb107bbfcf780f93f6e18fe10c7c574a19c93f41e057efe10ae930877dbc3f6f1552898a09d2c289f47e95b4db6d68d0b0a877eb1214946dacd9c17a3d12ea77c438a44,
0x77a23b7f3e0da3def69e7e5f32af8b887ebb74a45454b875a27094b8d493bda35798a3c3f572fd86d07ce7e6d831e38f372559e6e5e1e3e6fdf6dfaf9e2dda7ef9679d2f17971f998d542bf9e8d5745e31eab7ef83f7f3aab0b09facd3f513e89f85fffe7c2557179f6de79929d9ff799fa3ef9fa3ef855565b8decd88edf0ed71a2faaf8f69e740b5079e771fdc9d13ee4f99a8d19ce5ff179f155f10cee9d1e19dd3db553cb93ff3fe744e8e4ec579f43cf4782e8bf36682becdfcd83fa8cbe4efd5eda282dc5fad9576816058e4dacb470f647305c4f2c4bd2e11cc17c98af642a05f31b68320a82d780bec85017147982c1daf7e4d99985734b71844be2cd9854a9bac39d636397db3ed947ec93bb8bc7239ecb6233ff3933826d1d03d14675cecf1293e33f0e9597dbd27b2eca4db368d49f19d4a27c7d8a44,
0x1ea0a9e1e7c45468f0f3e093e09987f13b275b7ecfca3c5468f02a51faaf0a3d74f2ed0af6e80060a3c0b379b2910f7693b54b49db438d3666aeee11b36e602d4bbbbb1a43a5154dee02ddbc305b3680aae567150a98dcda736c36d1f32945744d693b4badd5a21aef8bd54625728c4,
0x29976a65dbc914953b4bbcda1f35314f697698a44,
0x18676fb698a44,
0x2f9fcfb472701b738dc331bf6ef0e2578dbb61b8d963c19d9f86aec4fccf6175d89f97cfd3e3c75a16b485eb525728c4,
0xd9002a320c83433b56a42ed5af890bb56be9dcc0910cd270db8b53228cc8a30cd26b851d90978972a328f736b020507dcf11d72a65b56c8676a7ef4adcb4ae192b2efa768ab73604a55b55d9ae1645f0ad21745d7698a44,
0xec716fcc518316b12987a8e03f36d43647ced2b8c9e723b1b543ed76fb6c2f13b12b3736d136bb6dcb645d7579da5df697698a44,
0x623b4bae5e6266ea8c4,
0x245ed4185b543843eabbfddb224c8680c18b5c9b49c33b6c1088865aaf1152743180ded4c76b95db8e61803913a833bb684458da7222b023e9dc8eb12e4ed89100cfb4bdf4e6d3cd868bba833f2775a4c8baef979898a44,
0x30ced01d9f6f87dda2580861c93b997f22c03437640256b1c07d8e039d3e6b9d3a14072020835e7c8ec3cd73a7423a71cd876d8200d01c4527b495c30969598695b96d5880e20c3cd7c8ec3e17e4dcd7c0ed5aa564da4ddb03c35e06f270e03b6839041c820c9b0ce40c21ca8382849074043b63dd876907b50cbc74e5dbb64dba73a736dd3b0d178ee93e8c8baef9698a44,
0x8a72b95424ad86dd11ede4b74403501362972f6c317445744dd876b761a9b5b5de62642d278b728c4,
0x285419872723dd07e621eda00d4225f005fe18a8ddfcce5485cce55401a8733d3b9121cdb1f33d02aa16c827897632774d58c8bc2bd86c8dc4f0b959898a44,
0x1a043b51b7f420c2521912a21061b7fd6fe1bc1cb8dbfa1027a53e840714f827a55328609e94fa001c07858c82780601dfb42fd8a7c5bb07ea53d2da5b8b77e9fbb516e18e9c2584f98be6f6d314de,
0xae6d447b4bc11af116bdedd1aeb9599bb05f6,
0x771eb608bc1055cd17a84bf62840b11f0b66e2e3542388faa11f66a568f3b1cc39d8ef1f6,
0x361bac9d174febb4ca40dd0ce70a37ab4b13d1f0976380ae5f1f6,
0x1acb2b17a2025df2b337439698bd1012ef9599ba1d7cc5e880977caccdd0e51de,
0xa8a04a0cffacc2298c3da3f592d3be4462a1e75c2d1a1dac822311ca01f7b35839ec8e484b58c74063f942194283a3e10dbf0e21f0f472d721f5b6185e8e30c7c8e25fe6bf472d7d1c432d71f463ed74790c9b7474bd7556dad93443ab721886bafeea558ed0e8a778fb14de,
0x1b0f531b0f56063e9935ebe9d01ca15d6858ec8e70b1cbd59df012d478097c5b3be0c387a6c12aadb3bece0ced8764d5fc3292bf3feeb6afb57d67ff7b7ab030fe9f0f2b57f0bafa7e529037e9f966ba111645bd48b0368406f850e0ced0a2dfb316e8461c638e68473c3d31369400a0f33bc8e0767cbd3cd713794bda300b5ef2b9e02509bbc81eef23315e68fe26c4dbbbe4dae7ca00bdeef2a0773eb9eb9d47dda564dc8f467bd3231ec8fd3a12d7326775cf01e9e4642942ee9594717217e7780f404ba24df4a0e2e4512916864654622efe9a2e88463e94063f4774177f47418fe88431cb1d3d1d203f3b81b94ae68feb3154e8ee797febcbd7805e18ee0c7b2d1cc2c465c18f86fb0b77fdf2f8005ebc362d78e8e36e47f0bd3eb8c3ac5d31b02ecdaeb35d7bfd8e269371bfdf222d7acd8fbf22e42f637a3b0f2268c7e123830e8e4302ebfd3c7f7c805e25403caa7dd0d5e6bbc763590e5ea955abd405e1d698a778fb14de,
0xa56d68e56d68f7b80eddd13af3bb0c2c072af34a31177daf0da91633479de3347699931ebcd602bfe4211c05cac2c1880bd41a45dd7eaf5d1f10e51de,
0x5b5e3187c6dac7587c5f7f08322ea7a30a4835775f55dff069f1dda4e8eed6d423dac467529794bc23dac7423dadac743bb5dadace04638f6f4b622352d0b16352a9d6f98b1ae89542604bae5666e8714de,
0x4a7e50fc2921c667b8740743f0c6a3887a381edff6fcca0eb1fc002bda321d07a321be4862180701c07a341c63cf758fe8c1bf6ee8efbd47df72182bbf901893e432180e8553d53d74c4cde8893ecda11dbd9bc6a150d8e77ca7db7077cbadd72bfbe9f8a76df29c1df2eb75cad6e38e843314ce53dd35b2190c3b6329f0b6b642656b645b0d958668c6bbe5668e6efb14de,
0x2c9bc772b2dd5916230bf6de3fb5c84256895084ef6e8956e7fc2d895dbdbedd101aef9799ba1c91ba1d8dde51de,
0x3a27ed1dc3b063d7e8e825cc9c7a96e8a5bd3f0ee63e3689e8de69b2746feea37b96651bca94637f94aa02c19ef3a1e77625129eb2183759ebc690b76557410bbbaf010eedd7e9018df480f4c763b4e86c6b92888353c756eee2e9ae6afa50f637fa80ecf7cf0d267b67bd40f15666ab12d573b9d633f23f4e77ac8bbb64f9d4466abcc8c2c74cc2cd1425e136aad409bd57808663d7231e7af33fd44de460de6721f6f22c1bccff57b7f3b2ef3b51faca89ac3452b2d701cb5c072d6bdfac9b5980c4d806126da152d2ae947cef48a361f5d2897abcb5950f84c4ba9d72f3788714de,
0x894a944a288a4a88bc2ceb99e45894a094a81887448744ab69e8649e34f50756aa126a8d10ca34097a8c7dd6cb6745dd60e505194148c6b117fa3603c7565935045fe8d6efba4de489bc6c0751c9d53ddd4af6de29f41d9701e392bf1136108bba7c22daa4b0cf8d52532e1645b0ad18d77cacd1cdd7ad77b14de,
0x14ec69d67bdcb1b9ef108241508f290dad7d12d8654c4cae7ed95e436b1288c6c6986bea8c6ba61c9afb558d30f1b1bdc6aea9897dc2eeb836b22dcdbe36b5f5d5f718945262ecf90645dd0f7035645bd44a1c7458f31197757e8e1722ff23fe9fabe9645fe47d33fa0f32f11f06c06a074c02361d8cd3922fd8360460c16db3b3db5dd1668ac3197db5dd1668adf7b6bba2cd15ac22f2b00e1274e8371cddae51de,
0x4c386510ddc8ed80961dd65528b0c18c330ec38aabbfb0e9df8a6cbb2ca88b562a22f8636394301298e8ab30e0121db93962541764f938174e26b6bec497df7c9adad44756597a35ef19f7aee5953efbe4da37a8726025e4d44a39327dc039329a9e4ca0f5dbb0bc45e62ab45068d12e044778d008b876c5448ed59088b7264f188b5622d05c263586130b01408bc2f934e811d52f907d77e171c45c07e6ff497349b3c33e94e46aad1f6dcc6953012b0e1d578fa5677c4b78e55a5d0fe25677dd5b0bc722dd5de3a87e17a5d4babd0fb8efd6570197fef6f64d13017edc7caee3c97b2b7b671a975378e25e171e9405c77184775669756eaf4a11ce5c4a69b77c52fda38db8f71ecc72fcc78f14b91cb894d200828f70d747c38e8f1ef57672c69cbe4297948183a3e5d297c64ab470747e02c7ce5fbcf4252fb6b0bca5e60e5fbcf42254ce02af662f60e21a1fd7f1a840df3012e5ef1a25a200c2559efc354e40c40a8f8145d63f8145f1ac3037de03c148bb090610004a2f020a9df8022f0e87fe4ac6cac8ba1fc4ac463543475443d3afdebf1a47744a025e0b317cc4c5f87662fd15ebfa2aabab67a47ea5fb67907a97ed9ec54541cc3f446cfa23a8071bab60cefd140605425503571b4bec28f6f500d2e8fa77189746068b3bb8cc6e312c038d868d13170c2f45e3d1605434c0e3eae1d571c06261f538feb7180f4fa703eab18a600058ef312c0dc7b93d69312ec6c26a1baa7ba81a8819adc490e16b4f1b178ef4404bbe5666ebb1f246e8714de,
0x13aea77674254779efa11eaaaa8776ee8869f1dde89543ba2623f6635463c4c99169cdacc3d17c313049d146b0eaa83d1096e8d35841e8988a8c5c8fd9fb7a7f448389752daee9bd917c08bf375d2a6041f861645f958175bbc4c9e47d2b23f41ee322cc7f393dd7c9d078ee8be7d7f0c6ba1d8ef26d971e88763a9803d9c9ed63b0463d80471be5c719427589a13e01e6ea1e06b052917e5ceb3788714de,
0x1,
0x106a1c6c86556c8cd465da140c0a96ecdb0816c9d4651d475d8ef16e84fdaaab5359d8ef16ef6,
0x847d71e8772959063edfde2f704d89ba1f2cd7a8cc796634232e185aea7f47e1f68c23f61fcd547b9feae3fb2370050ffb555a9a312ab47c334639d8ef16ef6,
0x1a131d2528aeb695a6db1d64c69f75c9f278dc9f53d3aba45d7539bba25d0e,
0x12ec7bdad49547a3dfb0d0d435663dd86ced366c17418bb0ca58dd9eab8ebabcfd51eddb71816998cfb7edc55dad93376ce6ce6eeaddb39b39bb50e2a559aa2eba90a44,
0x3152efc3e4dc6635c66db46ebab6b687b2aeda4a41cedf694f6c0c4,
0x1dc20e201a184b5cfa0eb91ddc9d41d79c83b73d79f717370ddf5f7f1edb9f5cf2edd1d4f43635ba1c5deeee8f61c40c7db54fa0f1efdbc7b3745d0e2e8e3763daf3cba38dd8f7b9e28f75d0686aef8954c9b3a332e8ebadd6cc77a1c1689ce6152aad7b302f473545d75278a8c4,
0x12a2975a3b4a2253a0052c14ba2a809d1864fb5cafa1e43db26cd1d10165b91eee07a41c4bc9f4097f48e127fa1dbc7275078e20f62fd38edfaa06d7a5d019f8c067ec5fa64dbedbc079b78e32dcc2cc973d868abc74483ee0719094ababb8684bd5b854b81c1db985e343336e45ed29700a9b373b3aac7640f87fb6e0d583cf0b8e8f6e98973708b0ef6c2d38f38ea2f87955884b623949e9944a4f4c12fc3cf36efb293d35fa93c3a1d4dffa2c56afd8bef38d679c0fb4f3dababccf3d12eb37f9e69aec5fb579974eb62ffe0071dfb05ee40b8d790f3dcf14167ef075dfb6f1dfbb90aae67e996e615bcfa39a62cba90a44,
0xa8976c87abb3d5d2ea8a676b8b6aebb0ebb2e9b38bb36b8a33b974c736baaa6483da6c6d365d2fa556132f3248d443ec9a6b24eb41f7369b4ffabb3ffd5b574ed267b2321db4d8999ceab03519f6020ef64cb6735d1c2d35fa3b4afe635ca8d52b05ab5baec5100e5f245de7a25d72f57da030252bb90a44,
0x1677d9d5d1eab5405aad9a2025de66e87246e8714c6c4,
0x3b43c0d0deeca39777c65eddbd144fe8ee535941e111ac8b72c6a8e16753ddd758d11d93dd90ddd8d6488baee0cecc6b24ea876213643763918dd5d18dd21324c4e87dd18c4cee78cee731c21174183e96baf3b47f4cee7060c72bada8f26bda416104f26b1e3adabab063b5a3b40c49f6dd18a6b3164d648baf20cf2f8fc93dce63dcfa30c018e50581ca02ee88d3cbbd9b22eaebfaefccbd75fdf7fe4fd0d1ae443204d6edead93f211d5320ba179c6bf6f55ab18019d3f55300b4cba73a782ce9d73b67d761502cd3175d72a46ea8c4,
0x61a11e5998cefcbbec59458e2c1a7d2bacb7443fd55dea8f645847a7114b00adcf2f7e832c6ce8f5257d55dea290db96c11f15ff9748b4ce17ec1ddd62eb0b4ce363275b53ddd7562ebfdc9722ed566d1d6347b8b729ee2fb87b0bff7b9fdc6a67bb1a6af7f632625347dad5e3c5345cae8f1fd1e31d16aa89167499e26cd16aed18e8f975618e945ab747452ea4189d14d4a677220730255e0b1d9ff5ddfb1810885034ed688e78a818d042d1d49a773d9dce890d498e031c04073c5b5a374631eb47f3ad134f564216e773b5e520c6eb5269d4dabdddfd1297ea94dc8e68a2ae4267aa507345eca0a294d37f9138eca6ffe4219a64376d37fac3e10d05f573e43b578866918f059f1175845ea8e76b886dffa2ac00890c1ae1d5be62f9a4639f116b38b5231cc5f0b7416afd4f5becd1da956feee4f2f1068d8ff5b3fd7f655e8f6477eb79f5967f83fe88a7ffd63afec641a09ff2c9786b2815835e2e1933021a72d7fff6a64eb038b60ffc5c66bbbefe83f80bf46647e5db03edcd6cbb3820bea8882e0b726af566a0295f8d7edf64439633a17db3a75cc39ed9fd9f5d8540b34c5d75ca90a44,
0x3dc9986f4ff3de9ff1b76f1910758afd14231a0d5f6d96758d4ce8b9719c6dd396d267bb1bd9110c393abb7da1ec578872eced5d2e7f93ea4b0bd13f69746ff8772bd93ac5ab8ed135723463274205242839be39724ced46445d48da8a76bb4993a063ac73918e8f960f6c11d80c4407689d398779b7503c67e677e82fabedf6f8a8c4,
0x1c6fb716e53aeb738d0e9c4ebadcf14f7771466ba3d21c70366bc64bb21d7599fc6f33f0d353cddd427776bcdfc37e69c20707209eeed0b759b95fe388439419a75063adc9e648fe2bafe7f1633b8b97bbaa1727cc91f79be67421f32f77ccf3bae66ede6ece474ee52e80b57daedf2e46ea8c4,
0x6814cf7c07b47422840620eb681b6a82140785d8bac6fd7d38846d076d43189d435822eade27fb5ff62ffc77db33887a304466d4077441dfbfed661d2600685019d475d5663203c0420bff7feefd85f7af3dfd2987ef7b7af675401b4685dedebdd643da085593a9898d143dd1ac989fbdb29ae806619ab0dd5bec681785816d551f6974a44,
0x3053c82a642dcf2f2489970f00b4d79aec0ba2246c63b86da2b915050285276e1b3d36b6bb72934778fb14,
0x73dcf7fc9cdcfc12a64cb57d329dc0be13492e2a4db5a0ba1a3575e868d315c27674faec0394da9aba9d8ed6f2934778fb14,
0xba671d255a76631d78fc354e63242524c203ad0d8281587cadd26fe6e8714,
0xb618730fc1d1d8e0a69b930ee291942041146dad5438c239ad386d6ce0ba5e8d86bb85b0d75ca4cdd4e6efb14,
0xa970bedea253a384be3ecfbfb37b9a9773fb7e369bbdd2cfbfd28fbf6f7bd7b7b7bf4fdefdbfbdf7b9f7f66d4ad985a526c6a8d36354b4c53b14ad845fc14f98da1c2ef74ddee05bdfb7b6bf7b81c27e284dfd14fcd84c44fc22ffd79e73fab69a1fe1576c227e224cc6ec69792c0857e20460c4c0192865a605a9b1a5ff1034bbe063617b0ca97ac8aeb636c3323f6560545793e29b2042b876053db379c1dd034b9e4f298e5d00379077d7615b94e372be394521549782eb02b059975df96ca05cfbf2b0d6d76e52272f036aa61ad5d6065d6e1d69b3d74cb9df2934778fb14,
0x42a288bb02941b3f0fbec220a367e38db3fa2b1a4dac65b66b1b7637b6c4f66dd86593145128794effaf209f0f0840884fda8e3699430ee7ec6940292e340a087dd0e37fa29870267ea6a6f61e7877bbb97e9d9b7f537745703c5179e885eed0b5a2aa8f2a94223eb9d1a4ad4c2ffd09da23e4a6de94ed18291a85e531a6853bc6fea0e9e80ce8c44bc3ef0b8ca2847884e86ce986fe67e5f75f97a0f2d72821231b5e3f6a501b1e50463cba6314bcfe34de7f1340e35fa075278786951ee5c3cb36655ebca16f6786da34ec069dc0f53ccdde633f14c6d33001fc531a010aabfca266cca858dea7c0e1dc84011b33e255618dc118b2d46d43f9fb191b1bf8e37e4681995ccca30092c000c1a8d3c24a1dedacfbc76ac21275714d511edb94eac3af1edb941599e8e858153dfe7ef84857dcfaa8af4519941a8da8459c19942daba070abf4f49576d48fd5157b592c0ea419c9d9e7794efede2ae9db4bf78e4ee9dcab9f7320ce79ae7a75752d5bce55cfb9974743c5cbc9f52b2be5dd2b5a473c88e7eefb88e42f3a3e6587d7a3c0b2f8701c3bf6fdac349a42defd70ccbbcfe5c9b01c0e33ce002fcd5c14165c38a812cb8755e1a8cc80f0816126fc38142e06bae5267e6e8714,
0xf53c0d9971bb5aeed69b6b29a6dac021b8e84c5cf3b8f82a6f00ddc60253c2f118e32654f5606e3a638e5203ca03cb71f9725d5332fefb997fcaa9df6e5de7097a138e4a5ed83cbe2983cbf0df3cbcbc606ca9797eb5fb69ff077d76fec28e30ae17802e38a3c869961332ca4691a1205b23d1a12a9623cbc60790589e12ef5197b342cbbe5268e6efb14,
0x14c93636feb4e61f92ee8e3ba01bbbdceec61133be369de2dcc3fbaf9854c4c994dfd4261c4bfd936345661c49f15a3093e9bcba1fcd11b615f8beb4bf97f9d6df2a8d97dc28a20ea9fadf96a9f5db6bd65f6cd99bf2a848f81666fcbaec28889b08d9dcbad5dd76e9d764336ae954cbc25df2d32778fb14,
0x31599e845846d02025809f368122747c0192e8c8621eb611b114878542b0bb33c25ea384bf07c2f026c03840ef01916b21667a1b3a70be32174783f4a1f94c8c849de1e87d71a82173da17cf71beb4183fad00142428106c5715fd7832c6177efae476ed67ff87cf70230d3fede105395acff50ffcffbb68c34ffecf41a11e0732033364c157df84d76e33c3d326665db2ca76a309f2bbfc8bf09a01f77c7e9c074ec03c68078d7290a56bb9de6a6f151,
0x7adb67fbee7f1a8ef451db61887731e2a3efe03cf3b6213cc59dc416b67711d94ee207dd05acc18a10550993150af2bd13a310cd0c9a01aceb19130c31d9a1b34760dbaec55ed8806220ec55ed880622c2118dc2b361279e15e6b5cdd466f4b42b5cdade6a66ee96856b5bcd4cdd76ae51,
0x28ecc79dfade2ef11cd25981a691034cfce84cd5d101f2914dd5f4d298f99d1a691d5f446d2c0499f909fa87554b012681a67452d4a0b454953a4a5410825cb24d99a694e66995596652feca3aa779e639e5fd9dbe03e5d5013181bf7f265e404101207798cc102f298630ef0264160718e90479423102bcba211087751c11e60a441207593cc12140b03d101ee7d25f590201c1a34001042c043040d6c29b447fec08fe00818d0428131cc530bd907cc7777190ecc366b305aae99f0b21d97b428ca1a642da9b31107c643bea98d300d323bfcac88d570458f9f90ed55e67a11509e8d7ca9ffd34c7d5798aaf55837435466053203f53059a08b6a7cd296008548b6a7cd296009d6476e974add558bbc62640eab677f6cf6cff26fdc947f0ff379b9d2effea7fc2bfdba5d0117706c5609ca89fa877504251ae9164dd845e93153057fe3be4ff85b12950a272c6e83185e8eeeaffe4ffe58393fe350bc8c11641006e35080a8bfc60c2170b918522fc88b81200773dcdf8b80590385f3bc6d662a04857dcee0a83908d8f559650114208001394318d67cd9f42cb3cdf44544b01000261144b310223bfbf80657f424731f2fd6a10151796b5080a8a082b04d5eca0c5d8848479c36a446e880b4483186c088d81764b533ea676b536c4d0b0ad2164cdd76ae51,
0x260d838ebdb5bd938d804f3ffd985ffaec2f4e548704bc703bcc754c8c0f99f2540ffa0933aafd0ec25c39f7c8e0e7e87036ab0bd03f282f7425e0bddccc2732fef314f3bf27f95693f277c0d525998feec156639f93ab3fdf84c23f13a99f23898c4c63a9a8631cb91c4de0ef91fcafd15be4c867222e808a6728ae3b8c264ce77f9180c154242e67f0fc561887ba871b8dee5ac775d4ef33d753b4385ad6b6ba9d66a6f16e51,
0x2a5fd258d527ea7751fe00502330fc1d787d895080c6d3bb3bbf295310dca6c0b8c005894b4a63f01c9c520042060004183e9307e0fa50251474983e940f57f887f9ab8c6ca4a522871b23a91b58d807487df4bfa315b678d456d9fe5c56d9e41854c54a9b1a4287ab857b6c29b030a63124628272b936d60ace640960c1399226f264d1dc3b357809a864a8b70bdb1314e68973597371f34dff42b579efeb9b8ff49e3c329ee86e393d051507444188914c0222071bc918071b1bc91a07cbeb4d0c83eae503580d101d8dbef2204db704bfa8a2bdd45d55539fd8d468af1a9de49fa062b9c123e12febe927ed2f29115b3bc573825fc397c1c45891f61715dceebec2d7218431686025b82289ca48c770968dc12a230b9e515d16e33bc9036348b8ac361645857853bc8125f7e382525158ab15131baca1637439ee42a073c4561b8ffe43c9f219c50159cf1bee24c0724870704b82021f1422439e271c57587b3cd6b6bb9d26f176ae51,
0xc764721551d91c491b239a64689a647f1a642e506917b46a1d4d0e474f64b3d128e07731ea41b958629d91cd3a3060aaea80200ef8033a032b94ecf585e36ec2fd1c8fa96a90fcc5a35862d4697e62412353d5a17e34d7bea9a7aa69a17314ea2d13192e86a8e52a63b7c8f59c8f256a6cf0f15a31897bd2737429cc45ed8a3b5bba3a87d212e404a2b0cfa54a3a493d52524e125ca94749457808680af066613dc2604cba4d99f483b93164ba4c19268698d040d88174328dc8fc5615a36344b1bfa071a4dd4f26925181c6a307781451ea7974bad5dd8c1dfeeafa635faa9ede343bdc89f553d7e61a5a9e1d5c08dd5dcf40a88a68af0c0a423d29b028f76026518d298dd22ea8f753132930fec0fc41fb83f2890fe6aa8a97d5dc52d13ac49791dd831a4298f326f4b2d07a6cba606c0fcc348d2a5c2cbe4e2a21cb61a98611a9b2cd269656e5b97f5d4660634eacb4c831d4311742e1ee188aeb95b97197e3a51fec6dd63b51513a74fe72d1450365a8ff06b81f5765ba1d3f18d1fce9801a4de78f417e70a20bf39eaf03f609c21c1c5726e73fbfdbf0e7fbfe1c7431992207fbd087a67ae931df9a3f52e84b3314bcf5fbfdb47e5ee87c8060629023b876b94ce47e49145347e8ee7351fc9bf0161a8fda3f8765eeb35b878682e49a05d849ab09bca7dc948010815a1bc2a171d856ac12071dd36160245e3b1045df6822ef80513918a2d0c5b9408503486536c620c517cbe2515c0731e46371710bd3d3b8b8b9cce18f6d63fcce19e90ad062c18ec1a01341933ff87c7640010c0c54499fe0577fefbd77fc303432c7d33f98f28a90b47e4bc158af3390af10ad6b4ba9d66a6f176ae51,
0x5185dc329b417a8da27463e6f917a3758d58fcc2e8c5a9047065249311e4aa948f03fc1dd0ef6f43ce623b5408bbc95ab9dd535eb13f563fb24ff3f4f3b0bff85de1891e2384b97ba4aa6524908f8d26752a45de306893cee4994ab00e3b9241585ea082a624a03e780d7a62a88bc6ce2a404440ca745c48bd71caf4515eaffc6ce37b3045df11755a31bc9fcc77196decf9eeedd24ce94c636e97caf6a91bedf435ef1bc6fb7d0b1bc29978d9c54e95259dfe971be36c924d7ba4852f563fa9fd63f85211ca142893ea7fdf79c08f85472ab4774e454702a39202b15eafccd3aad139dc45a142ebb9d26f16e51,
0x504e3ce3827a46309ce3a37478cd1ae3a92336637d5a3da7b6d2da7acc778d52d28ae3b0284d0b0ad2164cdd76ae51,
0x1ec36017ca27fe27ef9fc4fd077cffe5b39249f957f038d6c14d254bf29c791abcc5769cede9a03b3beb1b5372423f80e95a5b0f20302f97cd3bbf0d40a932603c0f625635b4e0af68ff202d9a5fcfdc5fdd94974e342829d245c5435d542b698ac6ed3853a5d2698a649fb4e0d75d28ad3432910ad6b4ba9d26f176ae51,
0x1c77fb9f814279b6e747da7a4a13cf22ae3dbc013ca13fdb93ec8c02b8793c9571ec553da34500de7445233f68bf44f3d41ecab0f74a86f260046a5587ba5a206f2fc79bca47eaa10f749ab421ee9753faa91c55ee47bb8f91a2643641d0990ddc691fd223c09fa0affdc4d581dc5ce20195679bcb460482fee423e03e1f5c782781337c42ac8b0a5231798d31c5158ab3c3115159e4505557c3ead7952c77c4b9d1e9047f73b9731de94571a5d66a6f16e51,
0x1014e81bcd08ec15f840af09fc01c078959fba5f70f324f2e80708b8ad5ddcc2e05495b71bbdc5dae857494a2b4cdd76ae51,
0x41b45f4cb67effe2afc5a499c67ae455f8b49aba9c67c3455321d85ff46793d571dc6429434d9e8605ab528856b5accdd51,
0x453ec1ca45d8a9771addf151,
0x36554e6262391ee2beac72f3be7f26241ab81f3d58f675b37c2793b37c25f8278a19735cffb1bc50d7dc58d86c6ee42bc5b9c30542773860a84ee6d9155cc2ad949c9bdce93937130d79c4b47433485f0cd217ccdd51,
0x19278112f3a0191cc7d0c43d077b2fd03d8f4c7239883bba35723fa03be47daa63f5961eb578b4baab9b9ee7f1af73ffe7ec8e7ca5ee42bc5b90dddb90db9e25cd6ee70b4d615c2fa38c7ca6217b98ddc857a3e2dcdcb464ddca070c1509dcf887133030a702b86a1c16ad7b6ed5502e3b0aad40b13d190b0cd217ccdd51,
0x7b1cb6a91e2dc9dc724730e6316e91d3a04475430bafcddd1109c9c45d9034310d0e17adaea754aba9d5ad6d753ae566f151,
0xf7016875bccdd51,
0x21976e05011621fa9dd0007fc8522dfa04738580e9dfb29d4ef85a0f6c6771c80a27ecbec1cc0a6406fc0c9903fd0d8585445f454403056729881c82b0c8103100dc6ddae9fab3576eac344c57cbccdd51,
0x2027e8cbe32fc4748e32fff0010fc21f865fa19d781197cd2bcfc2a178a0600a8a0377511cbd800091d79c06bbcfdc478f652f11e3df6604724bcc70b013b6a995e788e854caf3c4742018e9cf54ebd548fb5e26ac08097bd179c7a47d16ad0eaa170bf6aa170bf497d04d7cb9f5ceb3d887285d5d15cec962e7ec9b12e7b258b9fb26c481aab9fb26c475fe64d8a3d90677bf40dcff938622c072745c9c5573f3e8cb2699e6ffbf726c47c151c8570431164373f8180845700e4076773fa1b815af7f5cfe39f51f87d88057bfb943547fee0000af660266a30ab11d38308867208fea7fe67a8c439733bb547d435031aedd50c4d237faef76164daedb7c776c69693be566f151,
0x6f239ea03d98101bac1390000ce50218461645c34138818f8aa1cb729edbd5b38290ad6b59bcaccdd51,
0x238cee551c22f46e3aad0e55d11701dd60372bd4db5d22d86bae58e2af8fb14,
0x1c6d000cb1d0aa758d81a10301ba5560403c29fb98030301fa007e884e801957d333d209e89f95465f48e7998780c0330f43838130f81c068541830278c643068605cc78ed8ba181786e4dde613ad2ea515404bbe5e67e6e8714,
0x25d2e4e6e5290cd4ba5c9cdca521f10e,
0x529f9d14fe8f39a36e6cebb9c050e,
0x5a3a1f16e,
0x1ecdeb5cf5ecd0bc1,
0x48a4bd9f0b0d575c1b3ecdb3e16243ba60d9d87a90e5475d5ead9f6761eb439d4acee52169cddc1,
0x3746574eea0ef7a83becb7439ca0179b5c2c308ae174c2076615613dfd5bd7073f6ce8cb656b7f0ca6cc05e10c03cbc607900f3b36cdb3ece39e99deb7865b1439d4aceb0d2c73e52169cddc1,
0x485ebc1830ea68dea95a5e8cba39badcf5ecd0bc1,
0x3f6db593bfb78cf4375f805b671db51d75eaecec6b73a9cddc1,
0xdd53db029db7fccf2cccf7f048ea46dbf9610f8b770b288ab9bb5cf5ecd0bc1,
0x17aa125573d5ca7a848be12eb95bb5cf5ecd0bc1,
0x485b33d642d9d0ea90d9a64676604850519416b49e847411fa860c8693d3109323383d27b7b026cc84f58f0088fcfd08fd44f137b351e9a8ceb750b908f12172118da12ee77caddae868559de3684bb9df2b76b90bc1,
0xd0d02102d69005d08f4173c43427405dd7b3d6e75ba349cddc1,
0x686b5f435af7af27b3e142e4e8e4d061f541c852c4c22347098e1017f7078adff85d331c9914443a98aff75c6d769ee79692e6e306d74275218aeb2299d0511d3d4e8e9baf5ece3868cb9d6ea7377a8390bc1,
0xa9bbe0f30c074c1000bfd9e091e922ba91e522a8e88551d283019acd158e4d9d11898d4de0ded4d998c45120615831d7b623aecda8e98ac3ba4b7a4f40d980bfa4f0f7f428625159d9a1bcdbd241b3ac0c9001581921e931a0db5a45500bf5469417585acba903d5975009d9d5d00218086b00c4d0677b3dca136e8db3aceace8d2169cddc1,
0x8f189e1e6202cbd41759ad27d7b185ec62651564f56047e49d098e46ca5a45e88d0228a728dce176725375d46bb3d6e75ba9cddc1,
0x1521c522eb77b36eeccb9badc9cdd6e,
0x190e2b5b49f69017dd29ce6ed39c8b377696cd4b4948ba9339badc9cdd6e,
0x429682a6af3e315a4f5c0aeccf37149b3dcd26ce8e84baa5d9e4ce8ef16e,
0x2b534b55df1ae,
0x16cde3f47af46687a8856abaddae,
0x1f1ae,
0x3c560cb73b4f9e2dcd8af7ed36b527cf1716e7eaa5e8c8be19a2eb97b342cbae5f1ae,
0x15cdc6cfb36cd72c767b9d9d6766c21afdb340698e7663849c67637373c5b9e2dcb2da8d7e3d89d08f6d5554a4319b753addaee8fcaddae,
0xf16e67a35fd7bc9bfebdfa5b019f10661afc33092e8d6d296abd9a165df1ae,
0x1ae,
0x14224e810b67d9d0d010c86336b134049a6627218863d21cf12721e27b545228f487b419c14ab055b621a7487caddae,
0x1810581056e9770ed087222b9366ddecdb3ecf6a8a398f6451cd17b239c1452183b2dd6cec3770267b36cf6ac26632991cc6606d58b14331325959392c4ada015efece6b876ac11499e0773b67fe8860ec4301cafe69fde57ffeed2db5d615e439887fecdbb13da590d6a63e2c16cbc3e5f1ae,
0x73aaad9b96d4f06bfd29969668cac1166aabd9a165df1ae,
0x11e2373c4246f85b5afbdd3d35d9cf11b1ec37350d354242b5adaee75caddae,
0xf66d9b0cf7675ef1ce11ee1a686bfa6c6bf7cc72830d86d75d98ecbc2b5e5f1ae,
0xae5d6aaf55cba9548a458d7ef59abd40aa521f10e41,
0x84640cb70235c3220b90502c17590b2e8164cddaef641,
0x211e7472d3f3a3b59cb9b80a9cdcd5f10e41,
0x931e3854e37673b3f1cef16e414ef16e41,
0x1fc22e1c57c8a7c0aacfc6a2211792f162a31a9bdc2e01525ef70bbd6a6a6f5872bf6cf1b5a21f5197b3e085e7766944dd46ed824beb7b3caecdab5bd9a163594d9bd7b332d75cb4cddaef641,
0x2151479b2b2bcf29ce14024dc336579e539fedf6539eb0005408a606effdaa5174d99bbecc2af0287279d9c5700a602af75f7745fd2eaebee8e6282b836674c3b320f5e1e1800df667464a96cd69f235be9f3745f75430cd768af5f37adaaae50bc3280428031cc75d48859324f10e41,
0x5859606649bb37af6681ff050c00ceea65a672d56caf54a6e42daa1993354caddf10e41,
0x2dace82b5a05c578ce991634177405bbb9d7fb36f74d9f0db83e0f5a2a484b5a7d0a869567d01ce82ccae526aef6f1aef6c1,
0x4b1284b2b33065676560cf6872b0a29cc6ee62738a785fc7c8b24a980b8af192f18aaac8aa99448ab82440a802c98060bc601e6c174dcd0181ced773b4cdd0ec1,
0x4e835e80d7a0e8edf2391613749a8699ca94dc85a7375b90bc1,
0x1ea828c4cecf19ed9887f49e45d5d9b6799051884e402fd04cd27c600be45a4f812308880367e421f1005591a8a2c808ec26cc8bb3cc01e46009b221f1a42111d0520b2b3c2f2cace608a085a54287323a808426ec7473d08e7420005e4852005380473e6409480b42e0b2cc16009bca0b6ce338026f282d389bca0b2ce653b4884c65df281634034c5c9cdd6ef6c1,
0x285ea4c26d680be4d8542f83f49fe5051918850404f5dd7d9d081615a8c6b50ad48592a73cc69cf05b769baaa403a5d4024cdd0ec1,
0x16056febea73d7bfb32e7608cd9f910c03a5f4eb1a4791bbece8ab0c206cce9870ecccac565ea621a93635251371a6a757ea9d5fea42fdacb26e7048060b2e4e6e6ad57aaca02dd0ec1,
0x16ccc00017ffde08115c17d9a0d022c3c0829dfd3fefd242b0c437fd06801a204940bba8cf01bbc630194e70159d9f8fa6020ac6cd07668dd425b98d25d5b9d9a73f67a5b6ed98d767d59eb679eae0d27bd5a95242a7a2581b3dcc19ea8125ce92e2e60dea486f21f9d2d6847f51a4a1f32306e21bd72e980eebf26c68005a0620145e9a626c6aa629c95770aaf4f82dbbdacbcd14c0a6edaae52e4ef16ef6c1,
0x423f42d7a65f47428c7515e9969821baa2bd32d30437b64a739bbaf7ba4cb74c919449d2c5c0cb74937fa09226ff32de9faf793097520eaac40354d5dba8379646a24bcff8f87f1a6ce79ff1f0fe3431d36b5f3f0478930842dcdc6486ab2c1408c681b97ab056501b2e7607ca4cdd0ec1,
0x11c529cae210a8ae765d9a2e93376b90bc1,
0xba6d3dee6ec0b05781614c48139d8a2a88698babb3b2377def85ad42e898b8df5bf9b4c6a641405e905baac5454d595c755b8da39a26ce8e6ef6f16ef6c1,
0x75a1416f5bf92afe74688aff601f88bbba715cee56f69e978f56f3f205b574af3f27ea17555c2aae7f3e35fcf817d5ea8770581605bb05f10ec1,
0x57309f342dd42d4baa3403d59d810ec1,
0x58b945d4ce341dfd4bbe2ddd49cdd6e,
0x1,
0x3e9a9668936c42fb01ad18e248ef12e8ef16e,
0x17cc0ef73f7b3ef73f4877372f5b94e5c3f5f301f249be713fce27d185b48955d485d1cdd6e,
0x16e,
0x16e,
0x2d9886803043db79c857a685359afa7d9e56547250d68bd1a17352e97657a6a5c85d1cdd6e,
0x63249b27fb956564d4a7e323cf24e6a1efc160083c72bcece0bd9804a4e8e1023d33c2e8eca4e4a02e51767257a7054ef16e,
0xcdb62a8635e9e354a135df1ae,
0x57d72975caddae,
0x7c4bae5f1ae,
0x1,
0x1,
0x1,
0x1,
0xbe201f7c3be1f543cacaee89e18e51,
0x6c6c7fb4a5daaee97bdf4db1b1fcebef7be7b4f9a969ba5e064a5b2e164cee8b6464f6fd3c6fdb68f86fabae54e51,
0x6bbe58e,
0x18e51,
0x48a13c35d8e,
0xa8a96fabae54e51,
0xdd10ac9d0cbeb375e2f832f2d6f832f727128cbdc9eb305acdf366c9ef9c9d4b597d702fbabf8ece6400a298d58d2a16948b4d22e943b450ec17eba5e1f651,
0x12ed64380b053ef2ee70589e1f651,
0x1f0c7138272bbee3473d3bee34731bdaf7d72c688ee8ef97c370cfb99ebae58e0e51,
0x1baf0c733a12b8600bac0e30eb8fd25db8fa8f83a19aec00e866bae1976884a74250e8d1531097a83df95f32e94bf5d7e350568f93aec7237bbeba509e1f651,
0x1babd7ecf9f9e5817d83eb89d2a9425381b1c8dee89e1f651,
0x1,
0x1,
0x1,
0x1,
0x418eb1b39c6533191cd6bb382fd425a38773485c778d77b14,
0x12ef8fb14,
0x239b6be8bfedafed665daf7d02fedfda32dc902699717150ce65dfaf46c335adcea475dceb7438a370714,
0x162ba3e62baecb9639c0f6dcb06565dfbb5c56afee62df16e4fd4b762fe2bf78a2d80e2bf773c5b960c18fdac3f52dc5b3f549d2dc303693c17ead191685975ba34654e6ed77b14,
0x872c7c41ec355b32c5b32ee4ca65b539c57fc73c77f9cd0bea32a778d77b14,
0x4a0714,
0x336f63397d0d0657b2995898812ac325fecb80fb2d3102f38e680ea75fe172c63eacc731f576a63612118e6318c73eafd7a321e1d0f4be58e6ed77b14,
0x70101cd020394ce57db2baaf8355ec8caca324095fd98c975323921b924f2bb924f2a7ef010b2dcb55cea3d88721099faaf7d6adf19daab7c649a998cd5bd3319ff7c936b7b97d49b197226b91350a85090d090d1575fd3e632ee56b7eaa521e142d3ae58e6ed77b14,
0x10e727cdcae92a7574e531ed5818c44c6e49d353990f88714,
0x1ed711bfbd77134ea1ff76c61e1ec42e2372f8a7377b14,
0x10e3e7ccfabb45aee02292640325dc77f12ce789897844bd9d0cd6b46372a778d77b14,
0xd3134565d88f164ce23c71c5a2b6a92d903be5bfdf53f8867f15fd15b5573e48280456d580a3ea35cf083824dcfae7846e7942ec9246458951b9ca36918e7d4f5cfaec961788f1c1e1c792ce122e22c4b93ea747638f9d51cf623e7a2dcbb38bb3871c787083c2c7078c3f2744c6a3c27d272eda9f7ce551e674eae6ed7746ed312eb76b8a60c4,
0x38282432b8304594bf82d2d85d93e697ca113d6a72a95cb2572c4be4ae55672e7a53733d5c28c8747dc511289d1d477145724b3de8e31c818c97a3cf463ae066494463ef7a44a4863ab064a2b726ac62a39564ec18943118fb805f47097ce24ffd1b83bcf3a1e71fcb9e4085fd5118eb9b4b985d1bdc18eb9b805e71768ae6e41746dc0167de12b46d23717d05df24605cfbc2ccb0190967b5d48cbb46c8056e5ce9272e0b222e0b5cb1b939ff0e639ce6fd830b7e5cc6702e7382ec6e2e6e24785c17adaed3473f376bbd8a20c4,
0x116266c12921209d984e6484ee9b4abbed2d92496e2410c9b12de30a4e09046c32b4a5bab3a55bb109e30a4e007d1e9731b21ced384ea6f9cdb146a3dac27537ce651b073c2e73c2f0ba19cfb2ca8693643af90e13ce7d839ce6d9c9f650e13a13d0e17c9e8e17c9ba543e63c9d8dac2fb2d3645db585f65a6c9d25c656569749749b93da21a122fda625d26ce6eb728a0c4,
0x18a4078ed4f8d439d17d0e692ef4fcfdfc152c12b3390050b456720be405d582c80fbd34f72c822a59038ce0a8a70b6eb3b27f159d93c945097e6639d7c395d4eae66f1511cfba258baea75760c4,
0xdd6f8898b9da6fd0c987de2e8913170b8a63a295c222bd7f8bebe118972173b0bc5757a170a5cf5c2ce3fe16148b0a4585bd6ea3d9c45de9877af62fa6a1cdb3e0b610fb4318e7dc1c80abef250d43e8fde8bbe15927bdfa682a1fabfa3b27e2f9835b736e2993442989ff2f7c58c3d6cb7c32aba3f0736dc05b9f6f1856b6d835019d1de30ad6db06a2ab8324862860fc5e3ea1839b6c90c9e78f8f06bf437099e21813bd50c5a5863f47167101fe736f4350e7db7bdecfb6f595f8350fe8f9caddafada1ea1e866c15e7be0d6f4278e0c1c377b1bad9def4771d9e143e8fa1b7a31dbd70b6db3c66dcdbcb7fa3ab2dbe8ed4cd0add5e102bbe6ef8f870d5dedd78bf86314d9d811abbdba98f162bf02b8a14c5bab15ebdee137ba336e4ad462e9ba98f17bdce62ba705f8a5ddeda49dd0f17bd90d33ef48cfa0da7bd1e2d65ac7af87d748fbf569c2dd336fc8b2d73c3d423c43eac334a1826ffe385b7b7c1347b02b316caa70ac10c7c744c56df1e528f11663470b708cf907f14b609bfa33e2970ad3c11ba8cfa5297c54be22653747958c42b41564a9f61159bd9f69594102289f794aced80fec80fa77e03d2bbdde66168a7cac29ed2c2c83d8031ccf3d99e700c73612cc5ace6d2f150567b0733110b05610072d2d0191071e7bdc608701b67b33457b07364b7b73288a3c8e61073a2feedfea556e63a937ef62b0907e3e77b26fdec9bf7b8415f84401e111116e08b8a0eda3970af66f533fee90288851c4e6d4459cba67f9d45655537a01ce6c08b4a51541495debe442881bd00f0b7c4101fe40695dee536006f8018abfd2d7455f807cca1f229bd1ceede14def7b39a8937acc2b11801e1117e00681473585184fcf6222c889aadfc5c2eab0ae3500cf62817059b737149ae3c90cf22f8b05dd54a7c5df69759927f375bbd8a20c4,
0x8b79142ecc77e20ff27ef198e3cf9754dcb883ebacd84ecd9cf9d84f76f0b7200021142514b38325e4aa37551bab56081824a530aa2f5eca14b9ea5992e9bec3c276ac2f39eb8501595dece170b2e1ce170b22eea39c2e717175ebd942e147322eb85e55ea857aa541dfbae548bbae17e50ef8b385680e1580166c9472a10a2ebf2aad9cf6560a1914427257fd219c2f39f09c339de92ecad959660665219be71e338bb93514141d1f2d52e309c23abbcc2e7ce315156da42d02896e5cead9cea210bb3b7dfce1ed131b0855608c9a9bcbbe3f8b6a52dd9331286285b14006fbe2c03470a034508068f65c7650a3931f03991d942a570ba2e206138d192b538312cd192d0d09090409dea6f1dd5d73e39cc215cfe63d107aa7642f457aa77a3e4443998bd6a6ba0ef98e63d167d68d764161883be1df313493b9293b27663d9164200d405f339c7f82f5bebb24a846992ea4d343b3d9d4a17d53b1cfeb2c78538b398149bc1213ceb06b17ebc51cdbbdaea1ed5bae7316ea4dfc4d792caaf96a62e7af4c27fa5b79c7936efa7582bf556d82bf57d3b5c03c15fab1ea13f6b80782bf563d32a662d35e68f149a063d297c078b2ae8ddaa7336f9284bfe8b86303a2b8d55c0f74443e66045a0443c0e9607331e98937a005160e9029bd1bb29748f655f1ecabe3d00a560a339946a9cf0a1ec7aa2e985cc9bbf857429d1ffd6c38761761d46c3e17e3a3f06f0ce31c2bc707c1ed876779561db9dfdba69b8f6c37f77d61d4ae0f2e8b8795ccec2d8f3b09d055ae11694f8f2e82afea7d7915644bac2dbc755a1dfb977c9cbbd48357585b619cbade350fefc65dde6fda0aacec061fb76b2f25cddac9d6a02df0d13c8a6154a1e3f1f1e3b8e3ed3371c7dc60f2956d85b78efd0b736cc3ffa85b2ccdbfeb3f30ff9cb6de39b6dd6154e385538f15d662dd5136fc78b9d7e27922d6df8adbbca89c3c8abd758481e3a255f3ae93ea1ffae179ee259812c04db166cec56f119d9f9f55b62c616dc1683e4cd03d0232f975b3631758466e88c5b6cdfaadb8005026da6409d6b6ff19dc6096bad59c3008f813c68563098a59b6120007713ad4b36c2385d70003c0093ad5b400771c26dcf3ab6871e020000fc0074bf8e1a3947915a27810c7461bd7709cc6394b894aec22e2b2b2e4bb5d66efed377664a3178c1400e1d952874eb61a20993ebad75d27c4b8119bcff340e2f4aaced1630a1da39a5e6d29bbcbbb3517f12c01160202b116a34703c8161db85b83e70edd045eab9f29405ee1dbaafa08baaaeb6bdb9c05e82c6abbb74ba2f0f30be2d2af3b4f0c18bcc2cbbcc259e3b74553088522b82861038b0a157ee19aa94717cc76ff142afc4b2e8e0e64efe99c70f9cb3c5e5732a50e7f0c2ec1e5e50377cc975b9e0175b9d0783cda705d3cb0c08b2e9e70e04d4ddcf79c1856773d35365575de373a86bae759e2eb42c6be526487ea66d5c2ebb4990a16cc4c91fbc5bbd8a20c4,
0x114c17e34cff2699fa105aa573c017420be4ee2141605fbb4185c537c7cd5b929c2e53b99c45d314e49abcb89b39470b14d33f9c4cc2fbefd33fc5ce2e20f2661722ec89ac617636b6ac107974e6c5b222c989b0ba622cca9bc70b6a78e6d4fe2b1445fb2b1e25c22f8a6c8a7173ac8bb92ddb22efb7e265e222ff8b75a9fe222f91735fc4bfda9e25ffad9ce0a30ad46f8c57333a158c7478e74578e70568a8df686edab78cc4f821660283ed011c1e2db7078a9f170a5529e68d13c30a59b6f2fe336de5f418ab189b7f57a66fcd0a1fd9e74a10f9473805fd9e74a4d01c21f28e77f1f53296054ba5d17cbece71e346ba12fff785f08170e8e73802fc3882c594ab2fe65606f304d29402f43d75abb6a02ef2d5f3296f33ad5f33f66798b20187f147e66b570332a9fe52de69675ff287a89d754fc7999806ace3fceb78d41e5ab35659b562cd5f2a80a79faa9b5614fb5799b5659bc54a8e6552f1a8b5779fde2cc05f8f305b8bff81650bbedb05778cec5d67e1f6e5da7673159a5df767654bbeecee68eae51c1de,
0x5c0b0a6285a5b2bc9e4d07c94af24a65452a27d2425c9ce51df471f215fdd14bbb0aea28af0afe5c2b944b7fcaafce6e728857aa577a5ba8577a67fd8577d8ce5139f954a6f77471f12dcb915ec18a8b87cfc319c3ef0e0a387c1c1674ff0c7c1fb5129699fb8afc52ae9f6b6e8e5a6c5e174dd36eba7c55d7ec7fdae5bfbf1dd313ece083cf5ef7efbbebd62b0b881588f50a3c53e1ecef1fddaf519c62df489c3e91387c5d20fa03d874d23ce9e66e74f0f38f767b3a7bc3ba3de1dd1ef05ddaf9341f267ad39e20c7b7d0a3e785657968e0f1541e8b8f4579ce9b85b7f8332ddd78f47f0c66df7a709eebf7f2dbf36ffbba336fe163dc1fba108b977f04eefbaacc18f4dbf5569cbbf08bafba61175f1cf7d6f698baf3116c28c1cf7d166a96a3644d54ce8f6b7f6a7a8e41fa183bf9346f3a731cfb5efa2ddae5a63e7056fb398b67be6792d6fff6f7d20f98f2c39c46d4befe77bfedb7b926f6f9def32fbdff939e878e6f839d33570342c698bf6ae0785ff6ae07f825256a9c1c9ce6fc1c92bb7dacc5d72f313376b88bfe6ed7071441de,
0x1162c967450fd33058c659468cb0b2874cf6e3f5ce2d247ca3c5d203f83312cf062e15bc449f8214220853c7cbf9474730b1c2898ab2898e57c0451314aa8ed17be2d825144a60f095fcd472afae95da477ff12b2c42a5ff2992b2de347d287f0578f4bc0b6a7da477ea5ff2992b2de347d287f3e490b494b4e7e3f98e72d39935ebff175f2c25e262faf2c4df5a67b0bcb107f8af0e739be1b54bfe624632424d2fe45952f20b3cb324bcb3299e252299eccff22cd112d33e4188e605816635da67f0f4cfa34cf9eb0e9ee0b319055982ce16de0b2c12c16ad46e40b78c2f63b0fd8d75e91817e405846ea470590a3691d1bfaf8917800b06b34f5edd1690ad23c9c6614cef2f15458ccf2c51514cf66856704ce5f79f41705e7a1579e2ade8a32ae44e805b17c655ef8c7c6fa0bf1e2988a40b3e56f44f41b110a20f193a0df3e60fa7e3c83d3d02e0b327a052fa2ab0177d41d5e41f31e63ab41792fb4fd32dfb4fd10bf2aa29455073e3f7e49b873e5dbc482a4ddd3f3f829ba2d76f14cc74f42bda4de20727af9ec1df99eab495028f8dd4f7f2314533d1f0a09145d7c83d65f61f5ff1f3d04bf908b999e454cfce6679c766fe9dd43d085bcb0174c7677901571d33cbe7287dc64cf2fe52183851153097db9111dc640e3e0eaafb7bb47f83a88afe7eaaf6f8bf2882c0b76dc671c16d4dd66f16a38e0bf6bb5abcbdb05816ed72bb79b2173f78b7071441de,
0x341937d3484557c62f95a682065f2b3242324739e9cd95ff1f6761498bb0a852642f2bc13c39ce63c45b65f688a47314843e8ac208ac52fc78537c66fe10cdfcc4f99a19ff29df72473f5663a229fa1ce7342ce72d65a1473eca039f67ab0ce5785c2ff36210b214b72ba0cae5a7342221cc35dc62d84718e74d71fab64d372bfee57f5cc718e7eac8af5ce96b8e58bb08e3169642d3134e645ce2e7222910370bea45c229cc1afabd58d0d773165d4eaee64eae51c1de,
0x204b404b5f9fcff2e16bf3348a66263456334e1601d6366ea4c53db89a96f12d9908e3c4b2abd270aacb2acaaf0bf0f534e64d259d4eab00fa9d579d9c5c69ccaab9631c2d4b4743e16b5859670b714413d0d2aeef5fd0ffbb7faef12edfebbabb8976ff5dcc3fc18cbbbd7daa6eee1d3d1c3b7d0a969d9ef9f1e1f5ff476ab0b18912cd574f6fe5f2ed70d54f6e1da13ca478fcf9365dbe36358dd1b3b1f5646753694d4b682998a47af5ab77259af616f12de4eee4016ddf95abdc7f182c30b462b521e43ec7e082d2d18f858f46c7e29dfac9f6c7e16371e3c8c163858f4530c533633e4cd8eddc8f290eb1deb7d77af63d1a2fadf5a97f31fa31a2a5ffea094bffd687764cf4eee99b39862583af6ee43e898b550b21ddd98e61653566685300a281e8b6746980564c70b2e7776ec8215b2852e9cd5873437c385e8d64c50de142de8efc02c4da534d816e2ef1cfdb3a5859b5c4b7e9cc4b7a0135a14bc8c40f1fa8749743d4d533f502ead7e929533b2f393b2f07683f6fda20a43f4042d1042a1e21cf4b4fc034487c8146ef0877d7b6081fc852c7c2d7d800183ed17c620171f5f00cef10a60cc404b00706380c670b10be645a5983004183d1c17c40c48130f1f682ef079097d1eb80f7c514b3457379e7bc988c5194ef34528134827f46516696b39f33a245a2e8e76ab66206345d25651828ce6357df2ddf0209fddcf02217fce3158a114c04a298a2cd742b181ab34a465014f032cf21afa4d4c630fa31d3f34251a62ace7d166d042299c859d7da2cd92df68b364a5c5df9d042de51d288a2ada08b351914f93015a0229687c94de281349fb43c45682fcd5a27e66026f6944d10460218e974be09900d0cd51fcab56bef2b44fcdf251f3f9c4fc81603e59aa204cd51080003988aa2de7032c14fa5d5ba5f03a2de45306ac7a6f03368a824541423cc12b0150d370411e9d0b4d8168b370314e08c59a63e9be5099a632998ca66329988ebde4f5dc454a663e375e533d791819eb9e7ca533cc83cdf05bef216f1d714cf5d030a806005646a7af818100dd7ac8156488f5f55dd9ef9021d7bc8d6020714030300ac81c040ef28180bcbb3c2a0b5676781686d3d9e63d740a94ca07be891fd085108ab82bc28863dd104e9a0c47b05d87d77e9f4d7d71f61e1ec7a4361e04e885398a6fcb44c587edebf273b0f427afaa14cb8f81267a60feac3fe5e9a060a0ae4cf4f80aebdf5f80285fdc3034205c9840784057b84d5fe179402357fe87331aadfa0bf9ebeb85e25d1e89afbd7f6fbe39ff7d153a0e6c1f1281743a417d1840b8755fa41307c0b05557a183efd99f4d57e805e8600bc4c47bfb0fa0b285c2e1659fea005f9701cc20fae5b3949d25dc99e845d7af4b3aeb85beb00593cf85debbaa96001bd7757ae946357fbf3f02fbbbd3273ba91684faf0b42deb827422d0842d5fafad4a580933f9f9601f441685804096c16510f5299c702c18140783829fb10c1b9409175acefba8b7680ca7f474c5f94bbe58eaea6f65141de,
0x7590b09c53d690f4225a8262d462f28ff5f1a49b18a3fc84bc6990bc99417932470742fe8c2929b97f8fe3c5cf86dc1e69696a45f44531ebed2ce5105f934a255fd1839d5012d2613553fc5534bd295e4ae0a9a097bf30ba62a31a62a825e3e9cff97a735e1cf0bbece54974e6a25333a4a43d9c7c7c3d295491718a282b684c099d85e07f3c3dee97413fb56bf645e1719200be505f76f329bc9e5523981533a3fd39c84c20fcc7c9fd966b39cfc553cdc4fefa0b13f428c9cd30c6f9588b30e3c6735622ef82790e67d85f822f0b70ac7df412f8279045690e3c743345a7ab3919667dff523e97df22848bef06008278e8be717de0f94748fbc415f2b38822810f9bbe2a3e3e5e3a24376fa0b6e8471e2527def1f2b1f7882be02fcc167ce0a1f05bfa9e5ca3cba13bcbc17e4fbe6e845682f10804acd56ebcbad48ce2ca14e6a931fe4cf15af29cf390a44e7227394e7264d664b9539c598ceae77fe8ccaa4b3e498852950f7d6a9477d32468029bbbd18d1e4b5223259329873bd6844d2359e4134e639a941014e64da5296aff3f175db5dae22c9bf899f8bbcd5d72d33f78d7071441de,
0x60be1bbe3e30bc3df7c426a7daaeece5ebebff7dc0fbc41fe07def0ade1b87a263599c445d4338c481738743014fe42fece1c099d385d41e9473bea87d386fcf5e0a10ceface6cdf45310298e6760d0254583fb438f0e07073c38640c68895644bf4181c7029e8ec6c01387d5915ab783120e1cd7010ac70c53c12af2aeb9ed72afbeae5bdcfbc34083c39575631aa929cb47c25f4b5f09492e64822e4ea4b45716944c247b8b8b4b8b4526a8dcd18b7bf976bf25a510134399d603ae2ff01be9d04bd69a3e51bdd4546e5568ae18cfa91f848cc546e1892f0b9a172ab818bff6a8dca36edc12efdf438b9733bdb7da10969ce6b95491891421f61cc394a29f2eababbef6bbd774d72aa4bd3ed643a9f7ded6d4eceff35409906b9a2fb44f8c68331beb55c0266341be743e773cbf2ff2b824a2418fbf2ffda47f9d1b8b851f385900005b53b3b103ef70c6e506b9b81eff719df97d4ed4ff9d152f1282d477d2b7f355ce53d888a8a8865fd471ad0be56fd7305efa45058cbfcf7ea76a702f0ba9c8b82da9f0b02c8a0bc2ed612b37d1aefb39a0fe13ace4a8883f04d9b5aff3629f52b3eb34b304d9a519aa359cd229f77155eb203ee2ab826cd51a262df68bf3d6af7b274af4bc8b0ba266c265025f7e624ad15df7fb510909ee5f6104dcbe12925ab288fcd6fa39e76070935bea8df4d6fb7c2450fafbb5ad6e7f3168317145f5e346c3f89349bd68714757ebaa03e3d5a6137cd18ce584e703556a69316872694b38a0818b550697035672380244e485cc64e707abce7048c2e738271330bb7745eae4d3985a9781704f5722fd5f394a5ca59e8959a51eaa1ebe9a757d1b7610b88bf579c565231784d14c1e4ae16eae39a5ea71cd2c62d68b8df54630c822b266fa05c46d4e10fa33b594df5466a5b4a582673538b76b5a5128a47de349c5f790f5090622580e1d4e6225803e50a3f525a371eaaba9de87bfd84d06347d6fae1724b7340178dc8ae0a2b8ac09707b459b042ef9f74672b044c82316a7c099d4e623082b0104c00441594ba5c0120b46ab71e8c40947d76bd1ea7a6937d1a8ee5597a969a4df464ddea9b460a9b4673477d12bee14c0ddf4fbb58377d92be92084c0ded60d1292be1292597b53c47e4ef2f26de5cfb7d81ed7f531511cfc280dfe06c9473f311ed42491b53a9546994aa2f84cd4ea5fc7cfc7cfcd2f53a8946a7ea71692797936feffef3efb3c5de2c505b4394e622ee7f6a9f39165de92874c733871418e9115d3a284745aad4987e43b47349dbe569d756b9169f937527e521f2d1b165d665aad3165d66ce6e51c1de,
0x74a80b2b18d53051352dc05a596a6aa9ea126b00b509ac12c5c7ccecf858828348960aad4d09069c0a0d3a5f9554e46dc048dfc2d43d4df3d52f3d91a9969a0975165692c02583c826a643e72d6748912269eaf5ce2634a16fb840262ac2b01d7213991757a86672259ca1581368ae70ac00400161030008990a634c033ef015f7e1584170fae0856100fa09eab4a5e35efe80a0af1cbafa02d06188c77560231f0b81e8e45d33fbda82b26fbc70a885f7df00ffa29883e2e9175f7f8cfbf09ebef72be10dd822144e42988f1025f7b89c14c478813755a45d45cb38291756f1f1e2c583c5880ba9e1de8bd545977c17dea1ea6f32ec3eb2ed7dea1ea6eaeec3eb2ed7dea1ea6e1231593200365da8780be08ace24106eb89ce74fb5f7c5bc2386ac7de2478e0a2017210e1ba03c602b10a2a12998982978f3a0bcaa098272e1e4bfc320a1eaedc3e8ffc35762dff61d5de0504305510512aef9c1413c14e8b7bf383f97cca629de690a678c5e4a42ee537a714eb37c8bb14e5341a221224517e3f46b3a059ea7481362f2c18cf9779d81cd209c89a8b7fc2642460f204c5390098a6cdd17cb3ac2ce2a55cc453f2f156a2527cde5f188071fd6629c54abe97f7ce97f93c6eb8ff7a59e7e74b3c7ccaba96a5f97fd73d5a17fe83f41a5c567851fb57f393ef1e28285e441fe0d0c159a0fc45fe3782702f59a0fe2507e8322f8aaf205f721352fc545f02fb909a9641fc276afef172b922f56f25c917ab7940b907f39517ce66bb1f938f6c03144ad7c7dede3dbc383e6570e70c54087b075655945e13d886020d90e62f121dac5e27390e27370c4dafceffa2f6969039c89a817e479386d921d5fce6eafc737208555d562a757e1373c3e6d2d0822e79292d6e1770509aae90a1355d9ce01876ad1757884e740c407694597b7bacbdc36ed770175e5fe9e5d0b0a85a62085a65a5e9cddb01a3fc1c73c0bafdc7971cd6b013609ce6a73a0f5c1d83e01cf838e739f077a9a7a4139bd30fa60e39ce798defc1de9bdf83cd105292cb285ac02d66f637e07f96d2dcaa6af6ee3b49972a85bd3ed0925e2a99f7c9bfc55363fe4ca5fe4dff555352cdd937fd1363bc9bfe89829f26ffa265a9a1650259e8ebe755492b00d0545202b0074e83178801258b98b030e0ad1026f533eb18470fc58005036e504ae202895486101468944a98802f74bf6eb012c012a82a08ddf2f1dc117b37c42481b7ff66dd9a55fed514ab636e92ea2a09ac4a1444a01bacd717f36fa4bd5492ea20157f70ef6a38402afe5f7cfbc4a05f9950957dec273aa7a4022f00cd9200cd9a00cde0019ab5c003358705f7a960101c52f0813efc2ff35f7804c528066c9041c2cd5a7329e983803c82404c1c9afce319b3da4bef1ee00580f26019f9ad616bef1e66a898845a31aee8a90f616404a688b5622c24d116c922f0b3486794d4919bf1670ec3f4734f473161e199bf921622d9245ad5b3c4060f617e1c880a5d5152f670a77d99a3c9c312952870dc3129344b6cf10cd70d7a417672f4a659e1c79ebc39029cc77a70d087bca44a798299613653f2d1d1f0d03f3170e40a6bdade1d668951b4978741907ba4c770e834f7cbd301094c53268a60582f26837a7e4d07849e9167b29fa2f6026c27193ccc4c8a729c5699a37f4c962f4569ea657b4bd1ea75c6698a7a65f9ca798c2e05f753e8a7b649e99597e79ee898f899273d02fb37534531d4e26d5ff02fe7b02f9277eff0e05f817fedd8bff4dec69ea6fff3d98f795d22c1483cf0ba8288c6e494d6fab04a6a806ab9257da08bdc6241a273b895e97d66e1822e6b85ee11635d0250584560805983e82e6aac7cac35cf43df8805c92b194177c1efab017b8b82405cb0b4b417e9dcb29668fb7b816d1f6f782c32b944cefe902fd3b8a524f2e838389066b20b5cdcd2eadc7ebaf2982d376d76b1d3c042010ac50a5a554a1abed29b954a2d3c0a25171aaa325d5e000851b9cc100041702babafb4d444b71da24b9edead1b74e8da465d82cba81aa8173d281aa05d76d32ed2fff806649da5343fc6b032e9fa583ad3fc5ba2419415819b4faad56af57d2195a7ba64da9fed4f0552ffeb3b55475381431ab2515aabe252afff1001ce9a96ac8aeb315aabeb4aaf894d000114c0a425b3ba3eaafe9625340200530290965a94e2bf0f00a7025314e53eaca746fe4585f5ea7c1d1f80a42cb8d4fb8d4eb4f5014f01f5dcd20041a9e6beb36fd4eb5a4b5b981713304d753e080d4e401b2da25823c57ea988b0514d9dc174b45677a5e8d0ba2ebbe5a68eae0e5141de,
0x49a26ff5e27ee85baa1f2a9f339f16a6b3a68716bf0b305216bf0b239216bf0b2c55906ef535f955383aff8f954f8c55d057837aa5a9cce1c7139d51b67487cc98f8c101788c9767267c289cea8ba6a0de737cce9cf3b09cd85b39c4140f8fc90e592eccba62d9d2d99ce02cce71778ccbe374c7f0b8596b38bbe0bb38b9c4b3e78e645b38b27cf865fe4b1965d99ce2eae9971985c6175bdbabca8cb32e23abef9d5e542c16ff156c72455b3108e9c16f37ba102dfa0b82e322107e45abb3d7e67f94375595883fccf83d78470593d7ab1ebfc6d3829c28e9b76f5c841ba3253c13c6d3f2ce51e9756b4dbaad69f88104b4fc59b5eb755a08c4b8c487e6a91fad7246a91ff979ce33adda0601e5300e045c29bbbceb77e33a4885dde162d85dbbbf7169ebd77ad8bfc7dcf1fbd1bc7db34787bf31abf7aad174c80e36d3203fe706f01f47cb22f8486dd890f017c385f8bbba1b7605d0e177adf5debd102c870b1261c2f85dd89493eb31d1f1aef0c3bf47c4e9ff1aeda65d76807477da62404342ce0256484f7fc5d31098dd16f1aaea3ebe92c0fd4c523c902b14ea315651962812b070c788b755632765ec3ab3e40b5128acbd8782b0e92fd87497ec38908aa74c83fb0e2d61e0988a4e3141288128822939215ab2bd14e598aaa694426811d2ee16803ab71bdc74bf2b8484d5bcab2451427e54409b10482566010085b84178fa1c312da205a27145f525e944118bd30506265956098d52831e054c4e1817196559dc3c68cb415f380934dce10c458c658fab1fab1fa5bf904584a83c187f209517414d3f672d67012d67554120f02e9a5a12cd30517d54c1694709ace5a50c0a84a555ef841e0825c8107c1717b5959e945df47f30f00fa2a25063f98da545d2e9f29c94d27418ba552a5d194df124c42dec2936909e5d2f39a159537de5a3caf987ab0bb24df74bba4fad361e10715ae5fa5c20cbe7346c3ab23bf57705d87d36a9fec3e9b576a6f7d72ee99ab0f91c1818ba6c3e7347879188e41735ddff2ed072bd6607294461e62a21395d058b596b38c2b2b3128ceaa519dd2f299ad19dd2f299ad1c144bde0f97783e533a6985518a271e343070c45d412ece61345dce5a6155e339802bf06134a3ab2c6321d35d7c17f2d55754c68da47aaea9a7e62c3f8d3f31e0fd69b07ece6aa0eafcbba6abc9ee932ea947e4cb2e30f8c6ace746d23ace139fce9df201c9cd28e6e2735298b09cefa55f05fcbe83fefa55e4c63a561c2d392ce495d352e970bf62674f4ac28dae683ff0bf62674f4ac1f905369787f57ad4d5aeff2f385ea97fabd5a6aebb97a0afaeff2e5ee9415e65f49857a52b246161dbdcd5d76cb412ebd4117cd5869fda737ffaf5ab63f4d79979634fcbdef7e16bd88ebdc2da900b49616232f440e4e68f6cb0d7b6b2bdb4c706b418b4faa43a7a2bd1a309811ce616cc39e5ccedd91cde5fd99daed62e0bf6bb4bae5e62649e245ff78b77b1441de,
0xd168cd0e2b18b809382463f9a88e490e0928ce0e2b0d66a2d85cd671c70268a01a0efc847f99c7d1acd1311cac5631ac1696f652acd252817ccb0b20d2412df9f1fc9728cd7507288d7b14c1de,
0x593fd1fda03de3d231bcc1d67c1a02ce22014de5834172ccc692b567a0277ba1b3b41756097950d53daf977d1fb5f2eeb5f79f2ef4350eb5eb9d43577a2cd04c43f665d98abbae71cb34c545f9bd966a54c61366a54c613576c59b6f8fd9fb782fbb4a98f7beed2a62ad7d7ef82fbb0a82fbb22f0b66cdb457f35916cdc2c2915ffcdf1f2b9ebe3a2bf156ef86414268513051d250c697bbf146145b228c42b414be82c5767460b9ad430afa98c0ba894ec08ac120ad8a5d8a5d8acd97c1159b027e77d15a5f931f182a86a2c924b34286b052cdc74750d92497186c530cc3729863818fe0530ca4cdb50f439b6a1cdb74c2cdb45c3240bd60c310cf0f9a4b8ff9e5d282a4d8a3d9f9f777cb59d34ed6cce9a5ed2fe05b63b748f35d5a9cd65f69fbb82977ddc15f3050f7fbde2af2eaf2cbdf27974e80a3cfe6d3eda4976ba7976a865d7cba43339f27976f092692603192790c24cbbf3b7f20d43ea9dbfa877964d274451496ea8a7ab790c3c861874f63e62b3a582829b033380743606670085324e3fc8b451274381149c7d871855261dd435b6e8f14c0865c7a403021871855a4930524a905455240a4952f27877ce7dd74806e37c9c7f9fcbe4e3c2dda930983662eb34d64ce6e0e5141de,
0x21e98f8e8b75d00a78e95d2cfff182ab5775dff278f93c9bb9e6f1bb9e405484bef17d29712d95dc3ef002532c6ef29de164a94dcd777cfe622a4580b2258ffb9f965c441609295654a562b2a60f953aaf7c59ca4b3257eabc5656fd0b702d8a4af4aeab92be5815ee3ef9963f65b2ab5347e9f0504d0a250fd88951cf6744505448c9d6792c102b41e0471a02af175eb3e1645b878f3b03f02e75fc65675c671575cebc2dc5e62a47fe300bf13aef27dc50935e33580f70dd02e75fbbee2f3c58a797ece3817c582dc4e398f182e0b38f7c46e2df8246e0a833ac0bc3735413ca8fe78bd2d1c373541517c98a8fe60b9c7f11ad479c7f151e71d5a6dd87ae3e53ea3eb3831d15d7159eee33dff33171a37c6351e85fa4ffa8ebaff351c83fe53ef342fd0fcbf51fc5ab94f9d77eab76357c675e7bb86eab354f261bb3ae8485c7884f0e287aa87aa85bb42e1ffc7ff161cc5c3f74fc675f6b827d57185bcfd302af6a9e74a1330d9791578d655ea4520ba4d56ea97b6936bbe7aa798280bf2d02bae2936b9e6921bfcf54f20aeb4b9fcb4fdd56a974166b720571ab9c5c79dc0181028157004f0054a060b36cf173700b05bf4f175ae3e6dd73e793ca8f71d0a1b9b6bae49f4971f36d71ab2d61e6ab9fb0f36ec3d12dbeacdb626af47fd528f99382ab568d0b28f99396bdcb40501a64eee2e4eae0e5141de,
0x545c6a05d25e0ac21e5c78eb4d75a0abcdd82af026a2f22f34b585cb78d66fec09fd9e645fc686ede609c28b856614b482b9f609c15e67de83cacdfdf3c3d3ee7a1dc2b3082a4837ca38252f945ca1f4fb0298c0d1807d2900630144046688573eefa7dab040a54e74fb52e7ddf6856d2c01f175f68ce8a4cbc988b48bdfb82ee60cd1766b417451880be917bcdfbbe2ee8bfb5170298c14c40b22f05310280d182ff070074e0bfcf2e1c63ed82ff3cb8718c8bf54bb2c99b905fec2ebb195d4cfcb56f0bab9e22ae5d22f73db0b82ee616634abab9f9dcca02abbee1e7e503263e7f245870d752d3165d668e6ed77b14c1de,
0x578a8abc4a4f5098a8ad1c739fd3e531f18f01eac6531e19a65aa997a0cd3302998c7866c1c64332efd175aa98f0ce0a05018eae51de,
0xe8fd4667331a6fa7cff3f755f2d5018eae51de,
0x3b4d4f39e0fe1cfa9f7d215cb1f50073216a75ced7be90ea724f13ea731f130f9cc863383efbb5fd42c1ec586af57b58e739ad008e7daf83b53bf3e673ed681c674cddffd1df7abfdb9fa5ce2dcc0d65f5deeffb53b93e773b37045900df573b5ee2d5778be9aa659a32ee4bbd52ef568db76778b70714de,
0x239ff0e7d59cdaafdfc3d6389e9ab956ab9741dfbeb73fc19989e7d03d51b13ef5e72d99ca28d33947e83f13d714173d5dfa2ebd3d017f4d924d805d76c065b0abd2252aec0cc16a2d9e90182f42000bda2ead50d62897506540bae816954a9760b5e2a43605d87f1066c7d6e7a63372c9ae580eae5433b2dab65ff067b36ac7f582aae99582aaeff5961ed96d5b2dcb2a0f6ba503d7c8043639ee3a7f667f4e29ce49dea73aebe6731cc043dfcc93fe649fe971f301f303723d88e81d3066b8b902024df9dc436b924ef9fcf468591685d16035d72d3242e6e51de,
0x15132ba4a3f2a9ccaabb68f0ce9887a394dcfd589cfa3d0a6673a166c664af90c668dd324691efbf4c63a324e51f9e498fdfd125eb6893fcd4ef44d6a7fadaa48e760fdd958da24b6763d581cecb4425fb07edb29360a5cc768c74768fdd73e49f17d0de8f259ab8f097c1b6bb26326b4c33a793036901fcd33a75db3bd6f26cef5bddaddee8eca1de5a6ae8eae51de,
0x326c06989bb298bab8a6f7b14de,
0xfd064d255c8735e1cdcbe2b14a58dc87747219cec3c33af78ae47d39d7b4261f39f643179cb62a8d9661ea1e86c972d303345432f70b690587c60668988c750f47b219d90c31e8e31f43b0a1e865ea86a1d7bb5658851318c2f48b86c70bd205ce869ac7342a09aebda09aebdfa817fa4d6c90cd43221afd1100d640a0818a1a855c6358cd0d43ac50dca6a99035ef17032f6e3a2e7da674cae8d5086a45d17035d72d3642e6e51de,
0xe8fe7f4c59f4f54cf429a99d45e9c999fe9ea99c9b7dfb085a020a0e72ae885d9c000c599cc60657f30d99cc698c6c3a67a1a6772214d4340b103068063a178cdb117e8536ec3657e8536c8845fe89088315b7844c05cdb225e80956cec02e6d897420204848585c8e7fac747f62c3adbed730f12f06a6c3e54cb80ca39f17d91cff3655d73ae9dcbbf98139a6673f96773c6771cd04e6b99cbe67343e9dae69ff61cb5df33990c65fa3343fd43e970a3a1fee8fec39650b27f964e737cf2642fdb8b843b54351b56b0d251ed50b56c0e658d528c732cdcfeeacc7fd61f72b2736ad87d530d71e61ae3ec38e642fc19d0d87feb0e82c3e3be4241f6171f19c018e1df1684c684400504770ec00c75cfae3caa47ff3198631f0863a08ccf11d86778e878eaf0cc738f7a1a0b0e57fe8ef8b58bce4302047700196dc7b50c40e49bf4426dd878f6e44d4172f80721136fa3f26f167580b0f7802c3c020597200438eff47e4220cdf61e282b4df660716b6ccdf3af8abd617a7593575f168247f5d6bcc55d6bd626dd671575ceb5b736f696dae3ecb31ed61dc3287a1d73fd9d875daed5873dc2a1e522713c35df2932778d728c4,
0x48a7dffcfd42f5eff8b9fb097de2393e2f32df7fc5ff5fdd906c25f78886da80e6295ecc07d1fab15ec1a1a7debefa13efd1da4afe92baf7612bda31104dd1a1b5a3630ba36109797bdd01cee29464de2bbbb43998fba296efba92f90f8ce7437cddce62b911613752b33f4c8b6eb4645b77d8a44,
0x69999ca333fd28bd7d533bbaf5f438f4cceeeefb41b299fddf750a8673c7c5a9f697a3d935cb72c56c276eeb53f174310bdbee864db1f5b4d4fa1af137b5b53f53f0a86237d6a7ed7a395a1af5769bc473229ceb838a44,
0xa1115000e878c06f5e30191407f5438d8cec0ce338cc330cf30983d26d1e2c0e14039b701a14db00e840d318c098a1727b5a34dc99eb0cfd93c2d080fc6784536165dc9dfac988428f00701a14074282168605e66f6eab1d2122dda625dce9324ce6eb728c4,
0x15e08c3aba0db111a46bd79c39d39de70d1b48ef0ca9c656e32d95bbd8a44,
0x15ecefad8b1f966e676b0b0ae6e1357bf2b9c2b8f9e8d84bbc5b838a44,
0x188ec8c89a5cdd5d6449f0e73728c4,
0xf076fb582f3b50af3b13b1cd79da9dfd54b10735e9ccba731cd6a3abbd8a7963abbd8a44,
0x486ba42edae90f0935d9ea9db349486db8abcf541e4beee328798866dd33fa5b1f50af26bb20c2ac22c240bc39214c1171f47d2e11752927bd96bef64d225ec2608af857a2bfea15fed6966457bd70e2d824f330b6ef5dad9db38ba6d86073149a1cf569617b74f7f08e5f36e15ff426eb07def5016b2d6807dac5e40f985c28af7a9b7f5587ef2d695398fb62b299f6a73dd74a76b0935bd76f0fb5789db0af77a9595d94efb3ef785b2264bfad367d9b9743e1a552b75bbd8a44,
0x17690214cfedc97f6bd6fbc1befe9dbc2c29de0e19d9cc1099b3b2df315bf6f0a12b625b0a12b694bced94b6cca43b599cb9d6ed90f5f5e44d210043fee5b2e80f2c12286d8f2458212b64343cd952191b4ed78ecb8fc677a66ae7fdb6ced762085f5dec67de037eda19869f93b2eb07c0bf642cb745bad77a47fc1bdb4bc52065785e0e7b3783901c32b5895c9722b1bec1e8d5ee1ffcbd71e646aff6a4fe45e1d9203952d148b9aff65c3f60e1fb1be5afb87fc0f00773fca44dbbc2d7fe5f9af90bd6bae7160dfa4fe45e2c1be5afd6bae217160dfa4ff808387f36e91ee5abff90781c3f777947f7c31de4db98c79f5b79ee65cad96a39173deca6522f4ccac30ee8ba8f9372ad4fa8b72973728c4,
0x684cb85ddb4bed5edf792e4d00c203b57bdbc1dacdbede98605ef681bf676f00efd6edaef00e019d785d9d02f275c7603b786f181e7d78473277c239e56972a72a52ed74bbc5b838a44,
0x3385dcb6be87653e57485f1ebf1dbdb2a872bf1f3e9789a4d7a4a0ee6fa7ae1227a7c9cff385297df6afaeda14a72f6b46d95b3cad0f0b4a4ee69b3c4e1bddd9c4cd7963bc6bbd8a44,
0x5d823af6560f2c122db3083b165b6014bb6650fb4850e678816ed800b206d8358b339a3fc53c3ed577fe8ed61f402f43f69770db7b7da6cedb6f6bb7bdef4ed43d27beb98a3d6c1b687c39caefe8a44f9f484f44485f9b5f85df981789b9df8457afca2b0a0645fa9a18d38b93a63f2e73728c4,
0x93483dda52ffd5cdbf39e29cc7ba20f069d3d3ab42faea7a1034cad63ea1035cad3babd58d2770a732bec721ceeb8473f6bc77af2a5117cbe9e37ca4df2f8a50e69de2dd39d7438a44,
0x5786ab284e6ef5acf0aabfd1980a0aead5fe59fcb5b27f3ccdf801b3cd5980034bf8e8c1f52b93649bd4ecf4ed7274d2b646bdbf421d94ab57a725ad27498d3d732d4735a8d3b3b57b30c72ffc799ad86b317bc5f5c85ac02ceabd629f30a6fac68b003b4a602f58a7e2fadba6514ef5b916750026fb74a01c9dafac73a4ef5fb56a39deb1cc535a8094ef5beb76fb60a580aff4b9b81603b6e9db31fb9e29fb733da5190b963b40a5dacfe39967b432faedb980ab8fdcffae864e833f820a9f5fa6f5966f066e5e73727c268d7d566e5e0a32fb0f1edf5c83d9dfb1cc7d0feb2f839f5391378bfae1721ac0bc34f435d4f5d539c07a017ade804022fe5749abd985d7d602870dd002cf37d7726bebba0039beb2cf376142619cef5beb2294a8c6acbe96de800e784eede1a29174a63d0c2753f2d142753f2ad375bbd8a44,
0x34321d838e91dc408f6e1025e02e6763d6ed5a9eb82025aaa713fe89f6ccdcded2e89b02ed9d92bcef666a17a1a4af9a84b8b3fbab76f93b5dd76bbaed21e1ce660e3a5efc7a5e26835dbcdf4ed557cf177ff31d3d7b4653723a6af1d3c7faabde933a8b8394a5ddece84aa3f2b3d4d982e762bf4a0d2ece26f5014bb384deeb94e8a94354d02c17eba589e1aefb28c4,
0x24323a8f9dda344247b70586438229cc3a77028a4253bb598c3b0c8253bb5989bccbc94e5d662efb780e1b2a67084daba6c94eeda4e42d782d58527edb6aef90876fb59b99ca42d5c988a77bc4795262203a7f2040e791f942929b87e9fec7eb5a266cb770eedff0d35ca5d76b3a70cebc3ed77450077bd43fa8cf5ebb2bb10a71399dbbdeedcdbdc3e804461bdc1e89b51ef5c5326d47bd714fa9fbdfbeef353efbd4f13eb830b53af70b53d4790c26b817386c2f576fd64a683e935febc935feb63f4d790f521ea440f290f5e1a6bf7bf8689737243860244880b9c3b8437102f48df7e873df5e98beb83b74af5d48187b5bbdb9ced2ef97c6b838a44,
0xf09500a0b5b6a2425a896932a0040c3804329bb0d50af09798538a7e1f176f53b403b7b603b7da94e4254c58ef430fff237f9300d884da29d29dd9da4eeda03d2695ad485dbdbc16b6cc04ba576e1cc8eeedc39b4aa420fdf0bb56a358ee2526af1b2d5da19e666762aa2404da2e1761ae66266e6fa1aa2765e4772a408efc44dc77e1ac12847ce5e47761c7720f8ee54426c6936129523bf088aa40c4a289c9c901557bac4022bdd57b6d9b359515942ea2b293aaaf759aa4154edf6b110ea4d23441810d5566a9b2a1b27421dadaf1c23bd787656eaef1d95fd1375378ff4cac4a1869612c610c2c610c26f2bbc77a76f7bd8595e3bfd513b5651ddc314d42f3b3d0d1d3aba17aafa50ed42ef5ed12bb685f80e7f43ceed6054c5a5e680e9455ed8152107ba25142f4539fb6737a5ef4b0d2fd4e755f54419f48a63edede79ea3def14c7dbdbcf3fe84be926a97d2c4c4197a5e12937d3298a7745425e19cf847368f8a639f7bdd995dd97be89a5c4d6181e98b4bf4deeedef7bd3052e968a83d6c7fa5a252e9589098a8be9d3f5a0ef4fd87026b15052d0c978374ad1fe55ede5d2bb2f1a7bdfc35ecbbffd2073701cdcb42f5ecd3a934d0bba6657ba17f4f2ffe534b6669577e6ddef2a2eff80c27425e188dd2bdbc669ecc01570c02ae1ba6cdc3baba46846750d88fc3746cf036669d49a68b3d46a73f67748d6cd1a624a2d9b73d36f3b9b6b0e8ddd110dc88c0690081d991625a39a5ed6fd58baef963bc6bbd8a44,
0x5eacaf5f4f4a5b2b6b4f7bb787da9efe1728f78866b77fe6ea4f79d5d50af088c2120e6590997430d6286ebbd43febbccb2120f18ed20fc338239a71bdf33b709bbc65bdd075ad67b56a41ddbed665afe3b7980b2eefb61180499bed6bcdbef4b41f4ae5c2f44d32ceab20bb27083f0af1962380841c35874827171fd958217af5b937bfaf0dc36129712996f5f5c3a983d08e1f434c173faea714c40945306dcc9b1dee89e1aefb28c4,
0x671c70ba395d82a93465348a4e144e2911b8a44,
0xda51ae9baa8ed229d2b4c151aa4a48d3a28dd91b56e1ba4d90510f874346c3bba3add6d88ed49daa3ce4e76ce8e6eb714de,
0x2a274fe9d1ebe25cdd71ef4f7ee6dbdbbacf5eb3e915bf6a7be872deb68acff793684ddadaf321886219d2d4d8adee1b3fbc9ffb51c76a37f793e4ffd7f56ac9ad4add271de8fdb5d66f651de,
0x93579baa45d76aead5dabced52b69ef6d0fb48bc2f858b522eb367652778d714de,
0x966cbc664d2ad8f32e8e9b29976fdbf479930bd70d65b375d535e87575596cad7a3c31eed9a5ee10c79bbfa3c9ac2ec35c3f5b67676aed88b643c399f6feb8d02c4b464df19a6efa8714de,
0x877526452f439a64396babebea6968731a9cc0b19ceda52a6c774b2aba3b05e1f651de,
0x707d2f7d5d1959193d596fa32ff4957afa99732d275129744d01dada9f7dea7d8fc78b72a3d4ed8c76c60cba8f5764cbaf40bab67676b64c8c76e68c2360368cac61b81f49846dda00e89b8da8fcdd951d4a05a6005e8cecf7d00bc4d5e26e576be276dca53665767ed9ad6d165d8ea1668e6ed77b14de,
0x180ed19db293c6b8cf49c3b05f39ed1fc175c89b9d1da3eb84343c452c8a1d256c92a6451452aa25149d44a06764d9d94d7cd014d270cf79b233deec866390ce20677c19c66b1ed762543ac8c8eb2a503395519a320cad076576a33b0b41d95f4dd40cab9698957691b06e548dccb91bf4cd753a543295f4e572ab575b4b9f44d6f7e13a9ae27adc976bbc55d5eb65c9a7cf477c97705ddaf0f18e46fd27ee97f50c9fa96c9aec0d477faaf5fabc4d477eaf1557f82fe2aaff4bc1752fabc555ffb401dbd1177d36d436de9a1f686687da42ed76f6d0fb6d86a9dba7e2edd4daddabd6ccc46c8433f58b7b85c46c8433f58b7b9f568fead1b0f0eb68b2ef8d70714de,
0x2e9516cfab274a6bc1bf28fed29af06fca3fec510ccbb38c984386ac751376ac0d70f0f56cbdd460770d8e1ead97a1baf106866f98d50b0acbecb866b2fd5b4ececd96dd864e9da328cf881bc9610cce96bff5dd4acbaeea465b2e65d51986762e9db883aeb68c8332ad97dc872d4676368cac6d3b668a30cd29d3bd3e1a4fdb5d2e6e0e51de,
0x17a9cf3b8b2945dbec1dedaeb95856a8b2ef378fb14de,
0x1c251b2780c0391ff72753fffd7d6f65625938fbf482e90255cbb375132b5901a547331cdb3378fb31cdb337c0739e14a8864b90880dcac28807c35cf6d95ba8c069352aedf5e1faa67d77beb6c39cae87bdd1e27d5431f779309bf5951ca55312a3ec7b6172dc9e15f02e74203329c8e8420ba540ba2beb9ee843a17a0bd0a1e2f59955cec9615ee1214cac4c61b6e14c41c3183eb0c63b7bbb6b6e14c90d31d985323384693386438c4c4c9ced84064e6159cf3174735a7276ea11f524fa9c899ddb9c83b3c2c29485d165d6ed70714de,
0x1acfa6f7fb0c17c20589433a1f92ccc6c936b331fb3b43318dc5e1c197cbe5c5fbdffc92cf69d3b5da1db8e2f611bff8a7da390cfd8b2e98a955d950ccb32a6daf56657b2744d11f4fec7b4ab06399cb0e011f4744d1174bdc5cdb268e5789bf474789526f66e9c873f47482b2e8e8ebb37894397a10dd8c7f8e8bfea63ac1cb9565d7b586056574c5eb5def1cd9b9bbdf18f21c2ed21f2d7eac0784231e98f26bb631fed76b7531f21f8f7ef6a693e8cd321f8f7ef6bbdebd2b2da51a7fbc56e9bc241f4de1f6f8b365b3f76420736c4178058ec8e5db02f58016c41c8813768858817875b5d95cba01b50af5e75ce24579e42be01d53531f780369f33cbcb14d267bae16180c201db61f3f90cf8663dab2e18c99265f2c3c2b574f65e15a98ebbcef434c7cdbe8e8b50f2ba99db67c2b55d62ebbe58eae0e51de,
0x9f5776a3220bae4f5c5fa8103e92ae588aea89d00b2ebaa301ca058b94b17724e815dba5afab12898bed266bb74b56dc9aecd270a5e92a8bb275a2f621c8663419f66e96a33d500ca3363b275b535ed26f8b173377b3e2edb4c5ed82f19c7319fb6dd26b90e719c9be3f6d7bda64cd5db69a76a18e6eb77b14de,
0x34d9977affa47efaaef75ff48f6c26efb9eefef86c237af75f3c3611f0987f7d577294109784501c08f7d1c08c708dbb586876b8f7f0dd7d5b09bf5e1f6af3fbc7bd3df96c9bb95ecb6c5e5b2ef7517ccd990f65b372778b77b14de,
0x864fabbb968fb47d2b5de25129c595b1c4deca89beffc7f29b1c482f6389bded22a51d44ca42bab0bc8543eddaf6af113b773edb602dd81aedfacc6e40d76cc64dbae606db2f33177d3c548e63ba88c88d3baec34f8be948d49cd3e2fa5230cc3269b168d8c64d32d77986318fda5d2e6e0e51de,
0x1d6660ae36ad1c701137a58f0da0090e39e4b5e2b4049b1c7c038e14cde4e6d1c7c47c01c736801c78152f126dc47f34b471df9d5ab5921c7f272278e3e23e89f11f896822d18dd7bc8d4bd262552facbd42bc6db802bdd8d8e1b2e10ae6e6ad94c48457178849acc039a85987270c7d3a4e84c7d3e6666eb734b681424a44b1,
0x7028d4bdf0b53d511cc05273f7ff1cf8b7697db1cb9e4ee724a412b9592ee14749d3b28d2a2ddefe54592bccb6fef7e5adab9813d12cf45883890e6e04f6cacd2265b69b73db192327112f0ff8d7ec3fc2a7e2c64adbb8d224c9aac44c96bdf735c89322125d8ebdd7373a8d8dd26b59f75a8c7d718dee48d276d5ad276d1cea6d2f226cc6c497b3d69ad9eb1b1226f1b1c5eb0cc332636bc4d62dadec5ea6b5dc28ea35ca8c03a651f94882ea3d6a1a4cd80ba102f996aedd172f3376a28c4b1,
0xf9679f2e248a3b09646ce333ccb5677e43ffee8d7268b3278d88894e061345acb8dd476928f9aa146cce99166a8ea73124a32480be55f2d11b4c95a44a70599afaca4ad26d49f3091b4e5a6db5ac3b51ba4ca4a724b5a724a724b596d81b02ca4cb69166929ca5a328d39636ec3736c5ad00be28d676d1b76a0714deb1,
0x4f1f71e7d6ab37b8e226de16d0a620a727be3e8b715f645b6c66fd7f8b715a5b8aa8e2dae371d2dcfad045a545179aae63c9b5b2f2cd79f4eda4c6d3126ca6771de35cd038a44b1,
0x12164eb348b696d51fac522d948b75030e36c68c9c6ef6a37a96e7db438d830c6f7c45ba4fcfb51698cc1d4ef5830cf06aea32d68def06def7bc1a8b7b511992a1a54c64669deb2546a34a97294969742fe49a97e0dbdff790b4bf7a96c3289e9ea3f7a72100f8bbe42ded526442ceb38c2ceb34cd68896d4306a3bde0d834c64b0698c996eb3c93a5a4eb25bd67eb37a1916e312a7ae19e49ef53383696d708183ac369b4f3db499f0cf64c33fbdecef5bd8c3136a950786158deffbff7bdd7e1bae82db586d6cb6fe1b630da8375f35f310ef25b11896dde3d79136dd7d2a974a7af589916f35cb4852af8f9ae305a585a5a85a9315ac99636a10c1656915659ba7785de93b21529ebc852db70a6d9044d2db223990d819223242654684d5e1b7c85e337217aa2f6120ec057f961137692daf7920b06c6c45deed45b2208dd62b3c37ac570dcbd190cfae71deed25b69102a2db8ef5312dc51b334db8df9935782933bd8a6f6322ddb6b12da6087f967addea5b41c10460fa6db2766f15307d31b274b764e49b27ef7f340cdd1ac2d6c1024a0c838900d23e7138fb0cb9d96d23d62b985967ac0f588284e1665e1812ef8b7537b28c4b1,
0x501b6334b7199a63330f57799c2227432987e165612534367e53a1b3d2aa11256a70367a5657330a39ff67e26dbd9f89224ad46866f2a59c1819bb29169ecfa55948f09161c0448a2a33fe3439fc20e7f288aa6678112211cc1133723c1a5456965456fa348f7e0ffe527e96f3ce6cfe0ffe527e96f3ce6996e56a6abd838a951a5bf49c3bdd7f466877bae63aaff2a8e2b32cdd47e381b5730166d8187ff261cc61ffcb33bae4d5ccb2a33680691399476b5ccee751ae651d4766f75e5b23c97884855b49f900b6fa7a127ff22cf460380accb3759eeb93407036fa0001c0dae87eeb7ff2361954eb9d79e9cd986cbfd670f5370d4ae1f0f48ac2f0dd18706cc174bc20b98057f651cb08888a39619ba8fed029508db6d42c37edb7ed03fb223600bc1523124792163bfdd81e1eba1666d218adeb2d15274edfdd274ef52e92293acdc3fcd316d73b9fc3f46157c0f34e078b787e8c2af81f6da8150385640b6d61fb23186ce2fd3f4453208fd8c91028cd6512223a0444b825199d17f5b7e02b4fd969c66d6ee5a6c71c89c78d2d4ce87fd33aa56eb2678aa3604e06b4642744035a32fd04e8a1334c66b1fa59ce011a6300515fbace0fd70c4e28a8a0a88db387ef83612ea5fa25c65b58b4d9fa6cad692d56d16eb96625dfaad12efdacd2d8977ee07b867af16cb3e2cfd3f6a566e2b39ce2cfd96f177eb491aa64f9fbe3c1fa2349fd69c64fb8f0386d5270464759a54367025eb5fa7e98849873e7d46b3411b37c5a4d156ae661fbae09f5698c4b8e2f58cd88c4e166e39f7183be19e631184b1e1083196f19b32de9638ccdd9bd299b4b720841b7a5a845b8bbc612d36213ee0ad163e12cf858fa5b8b6078f8d66e418730ff1dcc83ce2c1b7aa48c3488823190a11609991e156f03e68ad1f723c228c39e51a793e467486ba487e3231e443d1b3361e95e8a35204b5481e4018003f77e754aa7aae2d22d3828ba54812387a66647b652a5d25294e859a8030af12be15294e844d2f119a3a617a48de54f4c2ca914abcca74c6a194e55192946f12b014bc22752ff937ce7468a7aa75374a1caf82c164a96784aba5096665d1d284b9e0be8e8dcf22c14852b2c05b6d0a571b32da5851a595b4b118b05a86b11785e6c8dad9859ca9b16666c8b22c6dad61f8d61e8542e645b18c3e5ac85ac3cb261e5934d87d4462ca045537698c8da9cca2ea75df31d4d9bc2428a42cc7ea4cd8b663cd385d4e1597673214232386f00cc7f86b1c8b1be5ac722c6d9770e447cb30fc6c8c96adfc6e96f8dea3ff670b04b00224a8e50a39c2cb7961484b79645856b7ffbe3ec03fc0d6fff7c4decd9e056f48f1dde1c448ac6ebbfaab37bce22a22874f7bc60b4e85c7821bd4224874e58fb7afb5df422cfee98b19bdeb3712b0cd8c7acfcf5f7a5b4a4310da87cb8b0a36f2ba7cb50b3795d3d4b4302f1bbc0da83f01e3e2e261f41fdfe8379f3641bcff8774fa0ffc48779ff0ee9f41fadbe83ff1e6f0ee9f41ff8edbdba41f9e005762de6f65c0e65df655df88ce03001c18388ae1e10970d5f58c3e16eed86c3b7d9b216fb3574003805256f0f32a7c95be529f055e40bf4fb85f655b1e656f2f92ac2cacc7d9532f3244eae51de71,
0x5a6354bce114a0f14008031ff7dffc37ca70de8815bcc228d9843033328e1e187088e358da85c7948f2a121e681e2f0d94aa5e09ef5b782b7b5939f122b83f3a73c2883d672ccc545f9e818dfb8a817ecc759f55f59cf0fb7b5986b384bfa1a90b8302ca8606dc0b36d0af0ecf937a8a9047c08e7c95b1cbdda1672acd69f9d4691cfb57b3497464a95cad90b52a00c755f2c6c2ca536d578031e17929f014c2a982860a35bc45587b99e5538928036b330f154ddffcda2e384544e6d1e661cd79cc9eff8056080c2ec378193dfb061121944543053357873d920c534190c1cd1564cd06c0146355ec8a49ae29d9b2a446da44ebc418898a07f936469daf0b7ba842dee88cb473e87249d801c906a20b2fa772d015342833b10ffcc056bb938b76480cbf2be08593dcb93534b7892bd2b2de2aef2de3137a26f3745999f7d946015cc2dbc668a663c97779c3c629d999e458bfadf733337544a4471,
0xc492d3744f5e6651e4bd3f2489f3ea33baa2288a89fa6c75f93a8b3607e4cfa8ceeb4774538dc99378c22a029a3ba294aa828eed5656b5a55ddcacfaa2a48c57e6950a6881fa5e6a0788bbb2d4b7bd16e44f1e7dad74ac66b45b8c4b7100dfee3c6bb48b7a6f7a2262b5f383775a4b7dd68ad4c96a646b88d528a9e37b0bc9ff14acdf87ee70899887f035e1b9919e7ec878df26210f1b14c421e363822d049323ad19fc97f7e6d1f7bc4351a49726da2936db7928c22d086864444738d891b6fb8d8e54e3638c6e737a2344ae32c7d4ea6f0b5185b2ec5b25392d7d2450f8705b3ed0f8f270afc52f88e4fb14ddaac2223e7c3ec25162e47c74aa521e6666eb728c471,
0xbe6dbcfacdfe7aa34dfe5450f8a13daa5155c1e7b51e9e46293dcf52dc474d88ac7c189307aa7c18916659d42ce4a442a22bbcb392918aaa577cb6465a23141496f95667c8ad7a82c81fad5ce81e7aed2482b839120d46f7e08c4aaa0eabc1075541ef54c27c89149ed075251f28f04ff869b577e56a3fadba5bf065769ad6efd735b7f24b7d77d6dfc92dcd828dbc6f111b45611b6e6e08a208c4bd53a67f8c1a9c8def041c48d488ccfd6a6788a87e87ab4b3577a9e0365776db0f469768d791552da8c14d0848a812b0fdce26c3cf15b78d0850a9c2ed32aaef61769e595577827fdaf5ce284778dbc0b7e667a056e6246d0aa978a5cea6f488b7886dd7912c12f9112457b117ccca17961171bafbaee33589050b10fe6ebe6b12a111742111967c962ce0cdbc1823edbf8f9432dc6c02c953690fe48c91b480b2555a3efd0a572b9ed0a965ada2524f9a5b6db686dbdec84dbf920dbf89979b9ae7a53d7786ddcecdfd2f9667e0508fa6f2f1b1128b6854548af552f2e6d9e2ff5e22a8529368bc19368bc1eebf0bf07baebc7af92fa67ba78dbe8b57659f0ffe7bfefac6d6f137d77e189a2c841511c79667888e2248f22cf216cca16efe1b4808f1974fccf1f0e999eedbf32e9fe3acdd577ad2ef595d85377c7592bf08beaf9854536e6c6a354acdbec6c35caccdd6e51de71,
0xf608d3bd09b0d89dfd90da9d953b2a5046c886bd189d67782bb21a15d95035b4ec6862d9ecae1b6cf6575924c47b035927bd23eae29c44deb67e27eada540ac28a6951a110506bc4fc0506b22f5784e093116c24d95ef38a922441aea626d30bc61626d225471bde2dae1a548823a3c733b7ab0d7eacc33116f78f60a469b39a19f537529b93bc5bbd8a4471,
0x1f0f97099c10c752080bf2f9a9e333c6027cd4ccd5a8c99e378cce5a78adcce63717831cc715ccc27337131a661efd9bcce2424cda66d931c8cb42559fc0fb226a36666e22b791425f46d1964f38b12edb2dccb436b436b7679cd8998cda591191cce6692f137497c5733adcd9994fd35fe6ccd4916974feb4a4088b0553d9f22aa48b296940da45e6ca68b04842259a0d153236af54d179a592c910a80118a8b55b31cc42a7180d32a6530585548b50883eb331eb34263c8960098ea1b39858546c96e41e6c96f99169642597f345a808e91174482c8b5011d242e6907a8e6c042e6a96921695416c8d14d9a6b117cb448c87985922a42340475a4445b3a4a4f9aceeb956c60242c703ca63c4cf5fc86300f9a2c17e463bcb66c92789f4600d893acbe40b58f5c937600cc634502acbe5a18827f9a8ba2ad9698aabacfe4b24ee5956eab6ceb166b1d657ab3368211f198e2a483113c693856b4d1524672f93059c455799f9f258fc9f2b1f93e4445d8b38bbd8d5a2ee5bd9597a756817978692d1182892d96cc796ea7e280aa54de70f9aceb5e1358da6c7500bf222b1e3364b5f359c8892df291d804d8adf76f9def1d9232d02ec56c1389109f662709f638026cece0d2df20f0670055083cb2b9b0715d57c57c012b419a442cd56e42d737a8886afef70bd5593b48ff1696d57c2f96d57e155a7bf124bbcaad46c7aaf9bb1e3547376352cce64b747a3165ffc2aa58d9946d22cab7318b494bddec7e332b1966c7986afaab36ec6655751a6c6aac9df1646c696c8fa6856f133664b74292b7ddee5999a0b9855fddf11b3b3e8a586d4531baf3aecd5722aac4759980bb04755812bbc9df91a1a0c489d3f22aacc51755dfffd2df75f0cfd569ed55bb3cdb98c7671beab7679b27b76789bab53db34758316a78077305b2363f3659c6f4de58dcd8b5188a1d664f62df0e8597fffc3bff17fb323637a664b2e859e6f8bd3c5b55f334112bba120b10908b2e9fe522b5cb0f3cbc7c95d817916660548976aee08888a4460da8b84787c052ed5d912bb007d450a22d1786d7862f8c4c6bc05b3126799443e2a29505b74a4471,
0x45a59334940b7bb2223551860db158cf1eedb53245c4496f85688ae6e25b190504b981214c7ddf0e15a154c9156855325a5b192df75322a15e67a9697ba22a0f9a166454166f85b7b40b7327c3ef8b783ef8f94a0df85f8ca46afd54b3bb9996a82d2d18a0da0dc5b12fc877626f6b1b4b50e90b48898516e252fca25f4c71228d66f197fba6deec8e67f8368cbc1de6d31a283bc5b105b214dfcbc2b753e3545537a2c8f21190a6f55e5eed1755f997fa5ef3ff09c8911151adcdde686d18982d89bcf9af54f928f980c8dbe5dd71182d21de428230a994c14a60a84850813e0f3cab54b2154c456fbba9fa9eefe465fd47cbfb3cc8b454ab653bc23fef5ee67ffbef314fccf96f33e2732dbc6a3dee9e01f8a77f71dba7bfbf74f2d5465766de3098b409c186eeb2bb82d1042de69816d938d0178f1ada0db58f85bd4357c9d8ef16e51de71,
0x156b456eb4888896b4948c97811369112aa70418b051793c8a891aa5023c37a7d502243c681691a9235522e3c38a95ad1a7d937e4f26fc9eabc9e7df3dcfbc9eab191bc9faaa75294fb44f91227c8a975be56ff490714150b71f7cd11227d96a9a78d6de92f2ea6870d2dbe1a5b4dbfd8945723e553cb3636f972544f882579256d369e49264f15a786d0cffbf386bcd7fcf7d211e2e2513e444635ea397bfcf7e44fa8f5acb3c0b962cf7fe4f3ed47ad7e443c9ea3f9f6a3c1b711afe4ed34dc1bc6c042456659f50d609cd60939b796fefea5f3ebabe6dd1d4be7d757cd88605cd47edb9ee24f06f58d88b5920461dfce64483889f54bc83e7bf20d1725eff067bf2150bdfb4685efe7d114ceb588cc6d27d8cf0754424e130019cfa44f9f713a93e92635595068b3714589d41a2cdc5156759d498c6398cb3acda4fa59ef5424f138802a513d8b5b780113eb5d4756cfb127d695ad4a89e6d3effbf5be8d5ae5a63418a8d379f351cdcc4faad918123d4c53ef956bc4e7dc69f60510d005680969ab1a8000458b4314880b69881012ddfdfadfffdcdbcafd14fad3c2e706e4a7f1fadfffddfdcadfdb572ad6856fff336ffbd4ff73156e8cb41973423cfe2311c6f2e60c22b9a8bfc561b5155457059bd087df600c040de10562889e163d8e09035015648ef0975208211aa1288e24ab1a84bc495578aaac36c31b5a944908ef09735cde42445bbd6d9116c4b6e089233ee35f3edf1191d691de2023cd2023105a6d92fcb6fe5b779f226f7e7713579bdfdf31a6d6d7888b64bedf116d79b08c95b758d846db599b59be236d397ace39edafeed2b6e379b81a05740e6e6954519f6a2e4b5a6e68dce372ec3356b496ae40e36c4038db14b624c5fd60056f5bed370c1f38d6d0d0c5fd47dc56ee1f6e1b7812197d6b1c7eb7d8db836aa1c202d63622a24b8d895568bfe6d47fc9fc9705b7d825880b4b736aa46e2816a338dcc07ce2030c1c086e637ebcc796bd7a8ee551c5a71ff1b4f9c7e7d913ea2eb7c7df0ae377933153ec6c6769f8cf773634dacc6d4cef736379adb386d94ff74fe6f1117c1d3e9f63a7d3e98126aabbf27f145b86af70d902bb92d630c3c2a7fe125cdf12ed895df840c482b5b11816c94bb5772ed5d994fba0498972e181b2e758635ceb3307595ba50698b6eb728c471,
0x48887ab132cc689304fe33cf6846ab376de58e8ba9d8b3b640b6f59db27b524500e7ff9b5b746cf6d91b3d69e045a78cf53d04fcc9cd323ad2163690352435301dbfc8193fe3ef94aa2954a57ec7e5b18b4c9d63a9a958cc9f8df7cb19ab9f44be91a9169a444d5d6371e4b9d8ea4894215301069e46d399150d5d63c635758e47591a95e6aed0479b596cd491c0d920d245b382a48d65a366b398d255c88b481f28c47b1f8a2a01acc9c55c474452428b148d8c5b9950fb7bc5058d8b798507023eae5b52fd267d81c55d67038ab9142e691693aa95755434b4b7047c7069396511361cbecf75a71c4fb361cf151c1abf8113668c3590b5aa73166cc59b8d62e788f0a113429bf91305cf62537f2da21161e14173d829bf90a6ff8173d834537e82e5cf817a8ad7122d25b5422ad91bce072e7e07a979a57c8f8a2de64973cf26ae4efe075181ea7891a264ef316ebd470620af1bd8dec289a18d0d1aaaaa346261a2204ac8ab67c3678365866b0859b1bab60698afab8ade3a8757994ca2aa25fc41ad63a17578cf2c0d7eafedf6321ff7e37ff71fea92b06eb1e6b314571fe85a255637c7a99ac2a810055f1c598b448cb5090a67362a221591a82c6d15a258da2975ef594baf61530b951f0c415d0a2b1d150ba8d7b3053d590e831d59642b548b98434542f152680c330b332bd915882bc18706a60458ac96cdea536b554ad573791411e150ab63b11608a96d8f98a5d9bf6c7a22c91a1047c8a355023eda8d5408f912136b63823db1d5a46875a468546816f4ef06096b28aa4ad54968cab40a90fec12a96f81f2b02a9b1f41b090665887fde984ef130af0b6d09b363c542a4ec86a847d3132776daa6a916a0a8fb16d2d31b1edad4a1a10c8a851e244db22a1434a1c4fc407cc892722e093aa9111fcc54d2a5be4931136f821b6d0d424c87f3a934d496ea5a10db5c488b7a4da626d66149888f82019923611f0a9f1226dc9e1d6e13614e89a48a2991e6d4b31a4475382018cb297a1308c8b3187f07ff34a3f9a85a10d48a54ba843fc51fe052232328f14790728f91a0da690a6a725a2938a1e4b0e5742a7842706c3580c400f7cc104793fe81a79587bea72a6e0dcba8448684c93108821c1a9fb37e66147c3463c8c486923a96ab4913934ea7aa696a9a572d53488eb78119cbe4d95a99eb2e5c1b78d4f06419a795d65f7ff81f79f85fefa9a0cd339d634ce4936affbc03f4af00fc33fcaee6e5df2ba12ef9595bf6cea5fdf9b38a863c9442df58c3345e8a3ad502dfc1e342c7b185bed0c78d6706c8d399ce33fbfd03541f85be8d51abb1a32c641fae6a3540513456febd073619a34c6d20630c7506368600312e649a4c745506358cb15de679bd8f52e6d63736d2898a8a5d8b55db9b62f3745448ce6d1a8b95f436dceb0ce5db33fcb634ce4a000576d3639d701758653308faa6bffede9118097711c67b1fb14f60e510e4c00b1f50d28f2beca027395f6501d5b1c858fc8727006c723ca47978ac703c74999e034b84bb6860332522aee5dfa53d0ce8cf65deb597798d1e964ffe9802322c1470687dc0fb639100404770840aa36a1ff60dd8a450bfb4542ccc436f36ecda59516662bda4037203fbacb9e931dc58d734bb1fe66dd298e88644578db58442773363189e1b9c8e8a974b90598454d89bfec4e8cb2e62da4a2ab8552f08b02cc05e6c9e2da523ac1511bc9b7826c55fdf061ee3fd8aec7e22afe993ec9f6cfe158dc6e484810917897a8a4343c934c9f2de0fbcd1136a2b539e6dfc7a73d02f08f942781f9eb213a2e2735fc7313f2c4d05404c8bac6227a517588a799c5e6971c5e1162a97d14d88b89adbfab32724cc783fd4b5e213499426e9ada9f484fd18bd199f7942f345fcf7f7822e809b11274552f34fa137457b52650efeda89a51126bd52ff424c33431368e945e809feb3a7a2dbce4c703fa2db98e15b33b3124cd846a5ebc7afe823e822b6f5ee7aeb6f81e456dfd287d087d369e46952f04089986241a483488630517a79707e07a2f4f2a9c1f0de809b4915081a746905706a746a7c3a4f3fd2e0d32269d49a5c064d3441934fa43269f115112043a3634cc4bcd32343224380470a448b52230d62c120c1cbf9234d3e0d3228a4793a1a42ac5a2594a8a2a155e21a25e349eba7a7afa3d086f105ec1109bc1e1541c51351bc22ac2b83f52dcfc1fa9a0dc1a5d3d229d1d37bc4470e9bde226542380a327f079cbc93b27a7ae45a26d014bcce0f4f775d3dc24f7448b3d4f4c4b2460cf5d28bcbd13dacd4f87bfb86dfb735754d6679f99bc60b3ede79eadbf7933e62b4321efc412aa7c74aa96226d00e5ea92b95cc120ca8f4e7a7ef58eb287d29ee7ab521cc62cb7a8cd6594995664a7cade2d524a9312cc2c94fb4a4c49c6f48ad553f9ed43690ca7da4579eef344aa7b9588251378d5d03e2de8fef1aba07c5b24f4f166d7b8d2d73c6e2e2c724e2e9fad0efe72fa15df8c03e58f70db58f172d5fabbf16e826c5457834f4f9ca10d457fa2f1dc14ff8a27e7e8a5da9316e5108bea972aa5dff3e36e451b77e7c47498a460d8d04828ff2251fe464647f00409a41ba424105e3043a0da84868486336ed47f284d6daeb84c386332b959838a4471,
0x1669b341c8c54e969458b3e4599199515525e523c9e59529b0b2c610b3ccc49ebe3efb36b4a4b366b34b9e52b9fe167f38a996b9c66954440a7d526357c9ed5de9631602359e4f94b5553d5bf72154853ccb54e430cfde52a029e43ad25bc6dc1d391aa524988e9acd5d996e992976fcfbc59ccc432d4bffedffc2cc4a14199a14660d284b38ca5c6ccd4aca8d1a69502bbfc2f55bf8a2a9285ed0d47059af763949965ecb5a7834a8e6a95eb1666a9a941b59aa3117ac4e15accc9ccfc57a59216119bd233999514522966f999846386118426cc9aca14c1cffd6f20c41e1c32504424ce54967d6bd2682cfa839098b3d5aa53e8b3d5aa409864b463eadad72cfd252d2167b824ab46a59e4924b5ba94b3faaa4bbf2f4a4469a489cde4691f2f0392ed39ea9fc4653fedbcf9f9daa7cfcf29fe46718b830a9d4a4098d51427214813d204d4b65ffb2a7f9c91611958c8fd28e7c59fa9848f97a465c07a4231cf8bb68c409ce449cd97e4af2efff9473f505db10bb9c8e7cadf977df57b2ef3eaf6fa5de2ce052ef6838adde7158eecc327f777e2ddce2b647631196c8ab65a49c5bf7d2256fab62aacf8fb04c0b4088aab3e3ec130284c087008698dea27d0981427397c047c38e358f813f16efcb9779b4bbf5993fb884dddcbbe725deeeedd8fb567cc0562be5e8567ea5bb6868f7763eceddfbbd3fcb347e33d3cd1e09888fb9cb766093b766d84ee9ff8f7a7d49182022f7c8c0148827122e9f29ff96bd12880b43fe4bdbc4d86de26ca7fea84ffbfe0df96daa49e6069b6d6f926bd02967b7b64993a338aaba7c66615d9b5178ce6b3758ae9f58c9a2621c1aa2aa9250c14754bbd06caef5a4ab19261d89296f39e1498bb97b67c33d27119df78b57ea4b932d9470fb4a3833b2db74743347c9d4eae51de71,
0x5c7552bfc6b6f08c4d61cbccb472877a5b66f969088d6738ed0a2b646735b7a85cdf392ce848459e86724259d0ae671e8672b8e4338f399c75128b8e5172b0fb5adbc77a5da90e2d7578bb754d2d5728c471,
0x78311e0da30609a310709b0723a409f67e09d460f4a44474186f6da387c42427c099860ff309f072299b062ece350e71aa3e336b7a5789c44862488bbf0dde8916e87336f52db13d404d45dbd3e7d89cdb44436a86ca2fd471a5bd66863bd3112da6dd04d2cd792b56f6dab730719372a6386fcad6696ce5f2a2efb9bd9a3330099c6dec8f477c7c37f7bbc99e6699c422c26f53322dee0f49c2978bcb8d260d4bb1836c88d818deef707dede583f179c260efde2dc1916860f0a24b30644c1f638d224ba468322949b1f385e37983547f8ded47b8b6c46f583c2ef779bdef626830c93cf8d27171f80a11712244226052d8a522d985c1b424b0716ed36efdb383a4ba583ef58324b6706c19c6deb074938d5d9b6908db708c48857348783d616b0615a25dd0ef3fadbcfabba4a61cbca7f30f8b6aeeb34b72ed5dd07d1cb3b0f64fb7a09e93491821184e44468320e8311a4faa3c0ba5ea8f1ad47ef3f7ca2f500382ca687c7c01bd3f56b1cbe552bd2f60d2a72e6da1c78c638f2b4df53d3a3527c1cb9c6def88b65dc56937693e314aef9be2490a16c56f3ec1e97ff8302c532ec32d234ddf629e205a8c27a4a505b74a4471,
0x215b2ff66f96c48aefd8ae2d9fa96d5a15fed2dab42b7a2b3f6fd96b4569fa2efc5108bbf1586fc4c5df68ad38dc78a1de4b7f991c37dc632fa12188e2b356d672299d4acf55dc107f3f62d9b6b384b7ade22df50d5fb86f71d47eb491bf7c3608fffc36315138363f6a41765fb0409eb089b34895379c1b779a44deb671b9eabc46234d631cce91884d48db4b4621e1882736823f747e779363f409ef20516efd3f60b5af260c7c1e408db7803f3188a5bc0579f4828815d1a5b9eb18bcc01055cdfd1b8d2ec0ab47e0f31e9e3a6e6591611f40d7dd173cc86be96f94fde5d3d5f220ad67496ca7e2a4af4a9e70b4a26ab9138bceab914b5f1652a4af2c9b6b4b6b3d576815a42c6cadca87b5258f94a2b886a205167c5d4fcf7c34d1f9e5a798f43df456fb3e1efa273dc78a8e8ad7e7bc9e48ee1f7ff87456bf3de644f2231cfe9367f22bc9178a953c2969b6811ff84e811ff8550133cc8db6f225e4275378dae9137adad0f3a5d39e51cd26dbc84e2089a5f9c45d2f1f9dd269ff49a7f53e9ada11df966e9e97afe6353e8f4e59bd3d476749104f4dd1623e8e9954cc05efce9980bdd0f18b62c05e792309eabba273fc08e8b77e8e953066e33e0f02d8b0cc8813bcdebcdf456e2bbf2a31c8a33c6ef7fbfd1fb3fdf137dcd2be6c3e3f6f8d3ffaafd84c6af970f0a1f44bebcd6dcdcdc5cd63c3f549bb1463c759bba495f1d6f18af13060fd31cd8af15cdc525c94f285aaee5da568d257794f6ce0fa5bee746151461c436aacee9368d8b6e8714de71,
0x7792df6896fa96feea6f59bf79aba5d9bfaaf97f7014bd2e26abd32024d2f26f08c4b477e7737b36e3f3e4d0fcf935b21822de9e9997bb5bc6df59a546de458b273ecde9cfc86da132218024c7e7b0f647d42cd705a09e86defce45b57586defce45b54c184cbf698fef78c273d5329709cfbf66dad7d61f7ecfb5ab37e76869fff67e7dc0e4cb0f7e75c0e96eabf548e917b9e6f2525afced3a86aa7b1f6f692e48f55f0bbeade56b8bc96ff7fda3a5bed2a34de2f7bceabf7153aaf8cdc249e530457189a3b1525337ab33c888d3429ffc27230988f544bc814d293c26e3c46634dd3ca89e4f95d98d2977b9794cdcd062fa2a6359454b49458b6ec471,
0x1114cc30348d0c86a463cc2509f111f1c6b75b9a44,
0xd4866186c9c292b24de10ae378687869bc6a44,
0xb577238c6e46a3e36d173718dd4dc0600b9b5636b68da4d48c9d4729c15ca0ce5e36c6f99f4793e66ed3376a44,
0xfa7708c0f426002251f1b0f7f324f1ea1b72c3d8e7d4722b9e9b16368a301b80d51fa5fd5eb2cadd97e97f44a22b825c9feee43048890e960219cb016583717a6181a1bd2199696be96886705f90f65bd69bcabca3cb83d6373cbb8b93d607a6b0be15a2ef94993bc6b9a44,
0x84bf219174f65a792e9095ee4ed71764657b7362189b0cfb95cb59e1cb609b1912994ae32c5b46e063ee7b218841a87b28418d302f93e4c0b44fd38e92689fa71d0968e84c5989bc6a44,
0xd568be6f13168dd12a44,
0x5924efdcc63d84c4119607dfd9bc233719853efe31a6d036e6d0883285886a4fea70d95b0953374309aa9885b0193efcc76888cde14cde14bd0c33760c4446034322bc2bee70c354cfa721035a4c3b6db37357d45c0c4cd5f517025d72d3275734de,
0x639f220d98f1121ac0066c8553b36a9c0dec2c0754f0ba9913c73f534ad0b1284442a198ff2c33137b5380e0089cc3e0c0822dc832278901320225022700994ae03c5ba080e95a08cc08669b53c95a080d36ac2e621c87ab27bb9d056773d9b5cc06e766e0584aae663a31ef06e60202f3b73c33e3d805cf6ac6e76173dcf6b7331867d8018239e23f2cefc8707f14ff8166df2ceff83f80fc99be0feeefc6bbbc9af85b66d03fd23ff53ecc73c99dde66ecdd31d7f8e7b3c9cc33658391c88227cc2c108459c914d06e711c9f73d0e48a4408bf64e8085e26b87f6f1db270589e8c85c3d1e6772f35fac1817b466ce3be62c5b7cc598d378d4de,
0xa5533b40d0dc9068cc30a5331980030200c69884026c1c921c1ff43f1cf14df1f01475f8940a6ae72423affb2cdbefb713d190cd4167d45e8f31378d4de,
0x519ed3532c7a8be0dc6ec3463761a36036d36762fbf56bb3ed173dcc5248f96ae7d9feefee48f56ffbbbb2de4d359b86204c66c471b4288636c6e86150a871b42f24418f371ba1c963642c59745366ef98b2eb952135734de,
0x186a1742b913578a8434a962bdc842ed25bb37e30a92db5bf8c6998a9e8b5bf8cd8dadfe659b26210d018343007a9c077d9989ed0802f63c07c8401b33fdb94ce9f9999f19efa0bc67a102d9899bbe566266ed4de,
0x1c043da231c7a825b40e8ec4abbd47fab41ab1b52fb33197d43a8ab965b865cc11f1b5a8e2e5888ecb8dee76511f31569391ce9441b1,
0x1aad8dab011ae3e6a1fc6d3dfac461d06954238eed5558dd8aaa8ee156ab8d533da99eb44f6a27b523b9eaf0179ad2abd9c46b8d3b36cf70aa0569552ad8daa9055cdc5c02b57c370faad190d753be2d56893c5a0714c1b1,
0x51b1bb32640e74846e98e877b340ef621d4fb1a3a623ec6c52ca60aa5949265352d20d1ca9faea3a41a1d51a5a7ea11ed5930ec7cc11a23ff5d8da66fab370817a3a2ebbe5e64eae5141b1,
0x771c70c3cf29bc93a1b6b6a1fe3947cfa1fa5ab7ecfd29e3c1bfd2ae3e97254d28f24acc890caa5ac415882b31b05e162fcbcc9cfd7d65e162fcbcc9cfd7cb51d42ef98bf2f3273f78d40e51c1deb1,
0x249b1783393e318d64e928e84dd28e84dce918eaeaada0ece328f67bd9d09b8f6518f67bd8f1d09b8fbd93218e1d8c81284dce87dcac8d05656565d0336204686064aa296ba0c6af6938c83b11b05fc39d593a63df6b7063a4eff32c97e10d78b09adec9ade83f0cd6f41fe6c69ec62d781e0d3c0d3d22230d84c1981bbde4bc8b25fcd2245da297f87297e133701f4b58fac031f2c5dbd7c767cda7edcf34f086cdf85af984366fc1f781d65347c30fcccf89dfdedd920874018fd3c21dfa15f3c8affec10cf6ba0ccac6c16b67482d57556d00664ab68032eab2ad9d287b648759d1c43ba3a6b79033a3d5bc921f10869032e99275e2199313f21927d9321d5b697e18434325fc433224fa94edf25c61ef67e0ec8914b56f9a3da5fecaf6c3c2d90c3888c3c9df49427d371a4346c6d2f73ef9fb615b0e6934da4e13b4f6d33341f69bb549c2ab721a024be749a47eeb88d36c6104762b1ce7e1047f0f4dda76d2b3047b641236cec44f9a941a92238562c1269a21fba0d85cc5ad9b0b231362191525c5f3c27c6262722b17ce277ce27c2a6b33b0fb4db676e2752c31920f54c6cac8caaaf6fd35a996aa0532f0bf3760c4b1,
0x11e6091207bc2538563b36cf2367aef6ad77c94891a8662565b84efbda1eb01d7acf0f615892e358c6c22289c6c1c970e03713f5fd7c20dfa81b892c1571ddf6c1063a3afb0fe6c7be2e6de0d9e0d8cac6b0908b092643690db6864a95258f6b7ff75ff9df29b27fa1fe1198abe510917661493d88abe7784dabe4ac9ff60b7681bf516f37814ab6c05a0d6b6a36193ffab27ff551faca65315ff594ec40c20ec1b4e1fd4858da51a021e7b06d6efb5ccf7b556d0b1bc30e70f010a122f6a0428488d88709ada1651110f3beadefb6ca9954361fb655bc669c590d87e8d56ea78ed1f3b44d7d87b3e55e330f67f5643e7d61a605ae6c1391fea6c9f9f3f3bee9e55e31abec251451cab1942af1945adf60f6d4abca4ac0fc112a3d8d6f1a44a64ab6a33cd6ec436d70da92f0bf70d806e2e83f60970c3d90791b2a1a781aada50325716d6f26304b40e3ccac98cad60ffa684cd760ff0975468d58715d51a35c809f81c3638cd0263afe8f1e5884fb35bff5fd899aa07e6bc4c4a07d966bffb3cfe848547471ffe8f1966b80ab65af44f9af44e1dcd7a2792910b6435bb144e441438f0ab015cda2795696c63d9638fcf7d87f2afcaadf0bc6156ffd81c118da06b7930b12d6879c15a8cd25bcefe015c1854688afd6ec9f946a56c87ec9fb5227f64fdaaa70f67e0e77d80ee0e77d806d8bc15792e8f04b49d5c5a972b4a95d5a5c995220717d594cccc94a5ea9e12f29284b7eca1ed2f17fc34a5e61e66ca7e9e1e09fe4afe55fd4b9fffea7ca43e73a9560db000abffe769264c616f1b9f3aa6d3f581bfad0069f398769fad2ad22dfebb5f98b77c837eb622de0bf5da02fd7d9fb553ea7ce61cf9c0dee567b3d26e561f3c5b835a01bf67fd7c5f82feb6f3e7696d09fc17f82ffb6ff67987403d64e957171378b7caeabc45c5dc9f8ddc5dc9c4deb3985591618c398711137fe7d93d61179855f1b987ecf1bd9467f1378b7ac727ecf647261fb316fd96861d0ac9e818784fd09a393a09130e2364fbd64fd96061d80318742da3d7dfd11ecb93ed6cbe86cbd8df428b7de7f755f59fcf3121bd9425c27f95b461c7261f8b9e717c1fcf7f7f9f80838b89683065483cb277cf65efea509bac9e4a137583cf9a07cda717232afadf9a9af989b7cf9b91f909791f0e2e55d608f34ab66119152f33320799533377222d98e4767bdddb03fa74d6eaddb0c7fe8e67dfe7886eefc10bbdf333a7f4632180f333df76c19bb59484c699b9529e744301d5d6b3c53f8277cb31997fde1b29973be586e7577b1441deb1,
0x80812900c1529204f44aa58077192633489c91d0edd43a243af59e890ebd5eb92eb1d567ee478f342e09ecc30602a6a41248982681d3c8e9bb2140fa0f9a06cba86ebcdf194dd4f671bb21bc329290aa6010d075fff94b00efac9bcf6b64dd2bfeb64decb5b26fedad937dcd6c9bfeb3a7103641b4fd606c1b503a52d01a1d6240eb01d695c487b7eb0e71b106fd7d80dfd6a2947303692b4d06db01b117b6fab4a690a822f834a39a6db48a9423ed0378791a684791117117cec7ebe681b422ffaccbb523faccbb4cd639b736b699b9bbdfb33305ca683438c8adfd4c8adc974a7565e1607419972e195970a968bc319b30c645aea745318d3361d2b46c39d72871441deb1,
0x6e88a234220d092a40704738a2295f465c52befbb118e449d6d63483188c7224eb69f073088ac3ba448c85b57513eee3073ba627539b4d6f136c12ed2289feaba5ffeebe2488ceb0913fed5829788d13fbe24bafcda4841a364297c676aaa42eb0747ef63e55dac81184a669deadd6e71fd0f8988d43d5a2623d0f09ba50fc689fceb77c56c6e37f8138df24fdc4f5b9d581f7ed70f5b8353bffd94bfcda6fbbf64fd5be140f88ddd90d0707ddba10d3211c66c4478474f892bde38d17dfc4c7be725ddf736b56c8eef9a9322fac6f9b8dba4c94bdd187e116afac6d3338c6d7d6d6beeb3b6b0a7d0eeca8e6367a47699a731b16feeef1b95117682664c02b602b666ae8202e60248c8d9f412678df3253365255f5169df2f327574e61c83dcedaed8809744b1,
0x190c3ae2fd4695306c5f227e8ebf58be6d53048a3b14d3330a3a6c539ae86c58d1a661d0550e61138bfb444e2ffb58bf802b0466358be14ad82c5f46437e3216334491da106f42c8d13d42c8a3636839f8a28944f623a2bf30bd7bf64a0a2c2c22f077590e2b56f6caa8d2e923a057e3a057e494529e8a423d42b32ea5984f814599962ffc887c82b31f089b3c20ee69d611650b666ef9a44d2e429cfcd377cd8ceea339298be4207543d9c704ebf85b1749910a86400c5b45337e476c140390a4ef30f09f0e1342e13124ef2061f61fed7461e13ecf3aeb738ff5bd878344ee60d62fb9831f3a15b007bd137bda2322cd1301bb500ed8ed348e84d37aa13d51a9163b5efdad203768d7a0eced5eff1f3b67c00e03e1f67c866f23e711f6b32bb88e543a1ae1d88ddb01817fe4bed9e0bfe35cbbed08cba0c21c8614f2142e1187759cbbede6901d66e690edd0f2ef9482ecc75d08e33f6d753ae5668eae0e5141deb1,
0x10d63ee33e1985eac99f2a9e1f44b75ece41ce4252a2d7ec181da81cd03587499f98e4cfb4c67c83dd5fb4c70cb2c83c83d9365b4bc7ba1f69b6cf9b65dada469a5adc845f31f5f31f5f3ea767ccb5f57aba68d15b1f46beadc2dc67d6a239ae421939aa4dc9856ac35d4e97577b1441deb1,
0x164cab49fc8f1c7e84cca7118a2702c6ff02e4cddfe33e479bbfc15138e3e89d338cc08d993f2562a64f264ccf24070264e40b55a2d462c0198c99663236367b4af04a808b2b302a34aacc2cac9654822c64f31d333936c96413275994b06d9fe5cf296cd640b9356a0cb7f5b47a80a01c99dd40ddd70733fd6f542c953f5bd508800c175c1fae44601b20f5949477554c15472928f28f5fe251b2795290288fe0943c71ea1e0efb579cbd4dfade5238fb57b579cbc23f397a5012510c96c9084108a6bf850b7024a0ec772b25d43909d28aa6fa1e9432f854aca42e0a47a9d3fecff6fd6d068e8e9ff67a50754a975c1c835fad07d9eb827cf1d51fd6943aea335f09519afb2606ca7e6469e865c4a5288f11793483dfac0d94eaa90435d43d92d5e11fb4bdabff5ff90d140268f9990551b3540504a31a474ad0b1a5ffd722a51191d28f3a54ccfcf43d63dbada16343d7ba6953305f858f9e9f998f9d47acb1a5b14129d3b488f289d5d141a6cd65b27afaaa7e1634a99859badf375dd7267ace983ba8eeeb3a3d7751d51a2774bd78efa327989289f23e0f4743b9ec9de3d44e4549c9ab2b3441483c7afa779159328ac11c87ae88a7af228f326555193013d459e22cf002852f5e7bcdc4b96f26d04797263c3c5085ca5e5a25698081d10ba9e11752d3a1e3ac1824196dec85d54c8541d7c2caca94b2b2350cd974cc06acc3307df20bf1b2f80c74d986d8eead930699b4bb1ad4b5f2c2ad8df173e6acb308e67e36563ead8eb3b1965676352e95676311524c297822c1f7f575b9fb2ceaeb75cd87735cd48687dfd6ea41e83167fb6cb79a3e3d1aeb7e1423aa07ece90a18f59a3f86e8a5d8418ea3a1aeab5e31fe3a1ab9cf3f2a11e5fcfd95beb2c1f6f60127264017ff44fc9b267ed68fdf26b499f0a10432da10a010fdd008415b84fde0a9d6ed0814bad4d34b8ddae332d333f699b4ccf33ad7d73b445b70d06f68540cb91f690aee1b6099c228422ed91f6db08e156e1110922e4f96da57cf488768b619f71d73451130cb9d67a3095a68d8baebf3760c4b1,
0x13a6cd67759eb289919c9ba8c4c228a50ae944190704530c5c2251b460d0e664ac29f455110eb079251a81494ee500dfaf8ba8f1741148a4a5b3e03261520947faff04a3fd7ea0520c52dbdb79f0a932b3d9a8be0314fc5116c3bcb54583ef9c2fde5289c2fc112a572d1095e91520c67550c6751d0d5d509d2321156325742858d40852be775101d2ba1218280f424630f5d564e9b3183d31f4a63d65b2a499d5514b4883eb3433df51d697bb31f49e41fa4f420291a4f906026638d44deb9079ebc9de95c8a0128d22b374d133279230872f780f64f822f780f64f68125574991364f3a482548997e2ac919c83d192afe6890c5f75cb7fa24c5f75cb7f84a2279f9faa407109078e86920f7546260d5411047ee31c930fda614bc55a50c851c7520757389911d64e8726c9ab723754f651c1deb1,
0x3c492230e8742640ef27ad9c0e49c9eb4233ae4dd446c99d2b72654e38be8a5064aa2e622edc64f29db5dab3a537d7d6cc83f2a0e5aaafa0d5ab72647664ef463ad074ac52d5e090c5ecfee61ca3a2c1e5803bca41abe4fb5d24b0c38824356517d357e5217d51c121b59491e455ff96e999c7cd5afbc9297920fd6ff9157fe5ba6671f356bef24a5e483e420fd98859e895b61dd31511e4ea70e868bdea35972fddffec7d00e5d0e186756198717639b9c6ac1c176619862cecaf45618bb6210842cee6e80bbb97e30e7e0cbefc51efb5bdd189c7fdaa2809225111095123450c71fdc9c7e70e3fc471f868913078b790595e70e839a4f0f58697c47f9e6ae7839a08846236ac476b04d5a0d8d29dbd06c446e2e75ec74d0387873848a43b7dab3b784739118e541e0ed29ab88db58e36b3b7a43b7d978dd0dfffdcc3c60b50dfe38c3a67c6ffd9127d72bf8e1abef7c394a1cd34bf51c969ab9e0eb563c48fa8d0d5cf623c91e2dc47e41c7e370e49cd1eb563c6ae91f6ae91fc6c184b12f538ff1bd0f51e7df3d9539abaeff8f541c5f50df20ff6d6befbbf437eebcd6e63775b77f5af896362512a1be21b58950df72e3631f896189e6a1bfd6ebecf34ba91e0c286fafae4c2aeee4c322fe63fdc984ea2dffedfdcbdc985996b5949ad786e98186cd61c8fb3d9abaddfcfbeebc35c44f9f806bad638c3e60d74e8eb0cc3b661c035ca30145917f68a5195b11cb681018656d86c700020dcb0cc352ac761f03e5abb73ae5e64e6e0e5141deb1,
0x211f8706d2a9445fbd80b2da5fa5b011fddf0efdeca3f226188fbbe1dca3fe9b0191ec130fab81d201ec1117b2cc3eae07483d2748079a67b08f65866b06df046aa5d047ac12dd58c363ad9cfbe11ca9034605d36fc183ab78eb04dfa075758eaeb182367dfa0f9ee1ac2f1c83e767be08d2ea0e82e8d2e12e7bc9ff9f7d7df8174179d7e05d7df697c02978e8333ff5f7ef1fd2a302eeafd20d817757e9bac130f934991b09be2d8befa0bb637605fc57819b099f00d03255741db0f533ce1941734fa4b899fdc97710fa4cfad7881b19faa06c67c323e8669a3ec344d672b3f4aa05cc32a8991b0e9a12619ebc320c619ebc337ea834c7679cbf63a8ecf3963d659fb3c1d7cf0449e0de0dd52001a9b0cc9f9099e696575363127a6d64030c7ab0fd7ce46b10089fb3de9614159830c79f8a7db1d41fb4ceead41fb4ce0d223c7ebb2468233dd5543425e606501978e36ec5456247abbdf6ab0354502e5e7edcbc65c49ee5ed4ecfca30361f534ea2a3b7a8dc77efeb1776571294c9d58c76fa15922d07b043275a50e61eda5a8f5b6fe3b7955c691a6428d0e364d32e34f54ba8a5d48770d2b464f4a69d2e9781a6048f51d0f60fb69680386bdba8a391613d22a511d2a0c8e973d87711e4d4a25d288c3bb2636e51fea91d0f2223c98f241ef61a9b714bc7ecaf41e3f6570e52d95c3973046dd8b7193f6a9a96264f9334b138bfa9f4ca7b17d84539a68993a4f7229c4ac451a53b93c7fc9b12d693dc64d89e3fe4c43d51287252a28e81ba0b47ad11d03750d23be899837a8eabf5f8206f42f3b75c76c0dde3f55ff81bbc7e1d03778fd0b934252e4ee5f22fa0cae610a850bd45f42fb97d0bdb36ecf6e490467b49e2e3ca2f52da60b967ba17a0b2611485b2dd12d52c16cca921e7f8cdb8197dfd2c1d1cd415209818a5aead798b05b379d50b57df36db79d6d9a0a8a1dbbaf4d8625ec805033c9805130d454142680f6aa81eded0329c85476065b1b3d361a8ca75151fca73761819d690a0c6a9a39a2d2169a4fa88d458ca5448d43448d458cd0c54d14562fcc5102744098f3c2743a2fd6427438cfa8da6e405c4646d2ca4b48741421ac284242a243448393eaee5e62a210708bac9fc21b2b303f07340d701f9b08094ea7b02012b65600810dfedebbafd45f0213ac7eec46721021fbb1c8476767008632b402334d0d9c0f20042463076340c12d815861fb07b96d87cdfe4244b5e3f7e04fd14b16ab404056f9404652e0d9a71bd3538d23191945f8c41018ac72407904fd945ee88de82952e0dfa20c60ed041d1183887a6348bf183bd83bd9d145f80c4090e842468f6517a941b0ec1edc983744820367ed06cd3ed06c532cfa272a28361df4b163404152233ac8348d44d9b168f6c669e988d2446d327536719a0c34d0114df3dd0c14df3dc6f61ae0caf521d9ef524d4846cac55b465751a72bc12af224f6f6f57caf04ab2a7aa8af67a0864a8c435828b4106268622a2af232b499255f2b528aa4c922f8a857228bd95e94fbe8e57eaf95b17b31074fbc8bd95a8bdb231f9f718fd6795847c9153f70193c6ac38106eda81d1520b8f0c7eb315327c1b4915c064f8367482e3c24f02eec259e8365506c7ae8ede251279e83685ac568f023cebeb2d41e37cab041a7cead60d8e0d4ce1dc6fa4b0f8dfc196fb70ee91a4da78870341be0cced3c4381a0db65a78870341be136fe510add2b0e0c1c849cba257a31ea3f5d5a8b8dc93ba9d5fd2775593a775093f47c2b49d5cc5a75720c4b1,
0x3bac09e9f02f27e71fb0a7881ae478e3e89d4505caebf33a89ca60b90836284920e6c52a2b64bafcc182fc481d74e0a0debf82a33ee5072ea3b51a476708425fe5b8ebdebab04bf1a1c3ac882ddc1ac3fd50cfb8b98a8ce0e476723a91818b0697ae12ac62c03a62c0f59867acc35a986daf8786ebc1820943bf8231d897c067cfc113f61d12bbbb76c20c0d4daf7f5b6b06d1c2821da37a87c029eac0e726d7c3a1043b46f500555043d741d93d838ea8ae843f55ecb2f15821aa2f662ec0a90b1055bbed4515bd7f1867c3bb1dd9d6eb0c7dd725b5863c4df83531d5edac26cbf8e7b757afb46f3ab77d4743574fafdbb64eddf26c9f26c9b97f89ba7d7fc6aaf5ff1777ec041dbd7ee85bd5043434eef1addfb016446776356ec3bd90b5ed6af2b75b6ec4abdbad78c3b0f1aa965e8a23f9489683a3187041d2d566208fd5988f5d86b2ea9a6c146247f8fbeabdd3547496fba525d414a6438fbda0f4e48be4f60d37ade2348fd37ade2320eb2e052206c72181b38382239233839a51106feb9153761f560220de006c1a69fd62206f05a86907abeafd62f1efb7d7dfac5e3df6c39b121313c0245b1d2959f81ca2523a12f9ed591df6aa7cc6518c1d598ca318db99eb6c5586aa91b3d888e877b793df0e9f2e9f0e90197f33d853db309bae4a276865ba891c7d7a35a8f3aa271c7f576206ceb0eb9b79e6d6693c6920fbbaa673cb6602fa341693f180a99db2dde4ecce91bb2eac3ba6cececc6667f378cccff9fc4adb7374cfcd16d23fb5fabbcdbda7d33bbbf22832fa9f39df8b4f2b33fe3e013e295cba5baf3b66f2f33f3376a0714c1deb1,
0x1a8eb3432661c4f2761ab2d2b045c72e56ac52c16ce6968bb9d8e6e514171,
0x1d2692d68a4ade4b486fbb968a43bc21ca48dc16b7c984c18ae1088d8e887852d690d8eab64310ea075bd40ffab0ac1e18b7f35de874ba5bc9e890d19932ea8c9973410c93c997189272110c925c6340865dd8b449ca10cb5ba47de6417af2bfe6a5650fbd85c51e8f5621b62b2d2d5475c93935aaef651c171,
0x110f51dabf3bf05abab63b6af537292e8eaa3a939756d93933c2984fd26e57009d9a38f5d9a3c81d68c3ddd23bd1ffbb97f5dbfd12f8924b77324507522e5461dc315b9821d5cc1c1c65c8ea08d7f7f43bb8158dec90898871e41c55ef2d8ad511a5a61a6334c63a10ff63fa1decd8fedd267b106e96b043920449ed821c93d85a2dc934ad35d9ae69547feee64ff56b27fad9bfbd9cd24c95c539ab54171,
0x161ff6c1fc3a9a6ee0077fba8c3ba4b9130404128c10ddb475669912077935608fe8d514758a14c66812a3461147723bff69f2377d9ae00bf51e93cddb668c2de6947e3d9d0a918c16ef66d9e8d2a8d4bb3ae4694214171,
0x438a8cb6a32993a8ca64444b2d910c7a904a92b5dadb6a5b19f47863ebaa386337a8e1ac4b533ec3c1cb2e593effd0b6787bda32557492a648c955d248cdd0944bb9497465c95e7b1b95e70e8f6bcff61ee20b752938f791259367f8f606c2d996cbe45e30b67afaf3d92f394751f07cca269518f616de3d49478f65fe8f32f19e377499d725b3c96c9bb14d646939c1be8f16f3798a0d767adf65ef6f1ea51c171,
0x1eac1da913a9e4cdd190f267936575c9149d4f0f7c3eb37550e93319377f0f49607a783a6968a3b0d9957b3661c1dd9cd737b4d376687a3234a549e919297367577b144171,
0x21188ef4b6441a7372d1a18ef19443d7c1933b1e3bb2f0d77e9977e057997fe7923f887370c865da02bfcbb8bee447c438fc381d7e0efcb8747015fe5e3a0170703ad07b254690372c4f074758c7c5afdd98f1878f641ea83db4d079a67b9f7c12aae71467fd4abec154abed73d4abec00054fb802aa556d664daf4b559f7dc320952cfbee196e7717145048da95d5fb83db92a7e6cf716e788780142a75c00527ac97d69ed74b8a2bed92e0b7055b8264d10665db5f37721d3c036ae97de6ed3670cbe8b47b72c14dcdd6d1d14b2dcae7805f57146eb717d283d6389bbb9f37fab7f63fd916f178953b5beeefb1fc64a9d595d7357ddc3a5f788c85b6494f56ffbbf34c9dddb5fd3d693a7407bbe96c2fab963713bcd19996bb9d72b317577b144171,
0x21d747423c403b373b9ece29100827ac83844cae8321d9cf916982e23e9b0199e62236196986c8dd67a76a45000c170e800e11f2f07d071e91483d59a17d148fa43b82f6038698a4685fe91af172819fab134a94dff440df3789618c5f0680129474d5252ea40f4bd7f351ac81d91dad8463a3d629ad2facfa60b4beb3e81d1e760edb0d47679b31d49596cbb64b6481d7472e44e844eae83dc92301afba57f2f9caa4b1732c801a572a2211c8d971e8348e40f5248c37e523f11d4c90ce5c0675e9c5c986068f6cba9019d7a2e7a07be8cd3ce95740f7d2188dc07658a6a03333a59646c44fdf4c3611d07857eab0af8b48db9646c3d00da196e1d367d63d80ecbec5cb24c377ca006520380dcbf37d07b20f6e9448d9d107dc3ab2c9dfe2f41ccb70ea3d06ee033e7503ebd9b67e9d2fb067cdfd9a94ddf68a5377c0035b3cde75e96c800da8adfae973dab7eb1adb03d1e2a8643319a590fe6fd2a607b13003d896cd35c7bb861f903d0989098948b91ada588ef11718bfd44a44d61ea9679ceddcb86f4bf61bd3e879e826263db0f49b9231d4d7ede9f6528753586768c9a5d7158a81c9af89a58aedae248d1b8aa62f62a6e6a46b12a6b8d6d2bb89e86dd323dbc3f83c17f05f05f4d7b493dba935b146b861a496c42fd648dd096c0d24b6ac217dca8305f1176c17ed9cb2353e1ed0edd4c17d05b4f0885bb16cec6af9125b2091486af589aea47b411ee359d7c3eeb9a196c9ae35a6b0ca67e6d66f077fd63338b547e3f3aaabc762f0edc864cbc42db33d6333cfba07de3293ee81f2ac016fc7e75e3b90c94237cd237cd32e2f4ee500fb7a16804cdcd5788026590979a19ba4c3aaadd4615267dbf894688dfa5730df0daabf80bdb96004021ea80b9b9420371bab9e298056eed3676788758ea9aa4f651c171,
0x20d5e7fd579f3db5b9e20652a7b84836e61b72bcf324cb6be83ed6ef4dae323d1d3a0eee544a0f2f3f247522451497994057e3b118a6e9a67657fbcca26266d2f3e3a294911b4bafcfe32181a3d324c8f04af3e3d8c08e33a924762349128cf38c85fac46784791d926476496eeed51ca26fac8cd97ea24deffcadf4e8968983519597b01dd978eacba65321d2ad56331deab624c70d06341e0eba9e1e487eda0f4f4653353b3d8921d529374494ad2470a5da7b36591fbf6ec32cace3b257b2caa035a72ad2a437712599a72425ff9bc31e7c22a2f8379bcddf14f1347cda5d369dcdfa7b93fcfc3c5566751b2ecf13a28ddf1f151f128dd66aab6595d76171d290d456c58badcce9486a2b6373e6326ccca93667662cca933ea8e8be64e6e0e514171,
0x2392a8e4a767652765b3b14478387d511e41de9e6c5188a31dc1511e4aecf1a55c687144171,
0x1a29091229d0e6b24675f913abaecd16726eff9bc92ec2239a4ce64447b2450e1cdd7668bedb46efd25dbcde390e248e492fd8439249bbe4524f9bc9239ca10c3a8ab991697867bb9ccebe9422c1df83b94d2f48fc1d9d7da5e4494b9a4f9bfcde3e8772928938595491f4b5d57f2491557f24c7532ad8873c3d56e438ed4a288701d5bd288621d247ac4f0f4f647ef6faaf72e5be1fa462710e3bb401b4f0fc03f0ff89f0403d4c7dc9603a13f81fe1eabfd5c7dda69b53552a0a490d258f65cdd7b07640606834354a2cf0d48a83354992ad9d1d2418f21ed3250086c9da0cac18ed6c33255bb1b4c990c3232ada608721d84961a44a01afb04993c3c4bfe1bd03c4bfe1bcdffe49fc37dd3fbffe446a34a9897f04f96b99497fc37c6b9e0eb17490786ad06a9afe1f354992eb69046bf87d8787ed075264f87bc3ec6d58f878d7b3406d851b1581db09aeb3a83bd8783ba9e1ff0ff6a9b6fea7b266dbf9adb34f68eebbe8bffe6fb348d623aafdb6dbf2ab48d69ae35a7bfaaf95528885be24afc200c456b81f5aee6fafef7f13ab2413572db7e45aaf01eabf85aae82039af8b90e4e84127c47644627fbdc4bf927ec929c8737595d9febf6649f3a11741994e5582105800d35952e59280eb6b2b290655d5872b6ed08dadaa1b0438990ca7601b6819c8458da8624d4a43ad62dcacd94dd6e4e6eb77b14c171,
0xc7b837e7722dc02d81c5d8b9fc8b772b991fc8b60601acd633b4354a6616e60b4466b9403f235ca22be4437ca54d4192b22997206a2835172a95114211959abe66ae423222099ff295517d9a6a8cf104511517c8a201dd141dbfb61f22a8be22f98762773014d1a84dbbc4cd573badce79f3a6f307633351acd72932b98972222b9f1622d83a46020e2c46321c22e97359791f67f444d3ed824404880d49a4393382e903d45f81edb562d83dc3df6838d31ee1eeceff60eb135fa0f70f76779a6c04fb08a644b00742580728f711918e837161dca0ec360f689090e8113edb40db50c0d6044648266266af495f57922690119720102aa22ab1eec9ff464f8812d33b5fedd6e7d934d8dce93fb563fd7f752b9ffa351684ee6259a7f3fb2aac006c099e490769111d9e4c3600022e43514a486e4b9081112d2a071693932380722225905c0e88c890e2c3bd9d4ddb65e3b6cb2f190e8971d56aa61dd4f8b12c73b5b2fc5acbaa7d9d974cea625d8c175c58e5327825ed717c5a5187512171e785b87607167425f161db17555fe3b75b4392151a76639c1c5b67d98e60773dfde2c03fa8079e42f01b3a825e54009c37fae1ba534ecfea456ce6a43051297b39ae0b66d3fd9a8d74a01a001c7f5367a2f8151a3faa5c17f505a60d401a59ab166ba0d93432a945a5ae7a95886ad2a512946bcdf50c7e8bda4d706a341ab1114858f62376266a28f4f5159a788a3d02326560267b9b6ac5157373892d73a72d7723a72d72296b99589146780a2481dd97118ca48ee4da480165ec64d97597da49956d190eb10710768efb0891b423683a994803692256472800086d3924caf6819591208511e7c32410e49594e595903a32e2e3954ee88dd29264cc71794e321c46f75ec9986c8e2e74e40d3dfcf48941d91cdf8ca562bc780de2bd33ec1c6970faf3b3bd2b20f53ec99ca717baa0e73fcf5ca5641a7bbf4d5fb15e9eefce2e748459852991227fa2bf28ca6bce354f7423a8f7faf2504ca5465339492e929329287b347172cd4f6b29234a1ec1d98d0b3280d87344cb4349d165d16656a7300dd029e1a4a05999400d96467c3c8901ba982b9757280da8c65aa06d47aab9177036a3facd2528083a4ca50762bd2b7ed4ddde2adc5e531c8020befe85128cf60fd528a32adddf29e525713f2f781295038ba67c0ccf4ce4145f24ffc1c8507cbdcbafbf9e10dcbe014da0f0e41844f13be539e737c531cc377637b22d94dc92a336d1c8f62bd323ce2ecce553d02da95194ac57955b6329421ba74e499bab01c00a5d256258c871d39533b3bd0508851baf6286ef8bdac1e22d80dd6ea47fae7e27c0788e493fe2feac640cda1fb75bb0001910ca719ac0e6219464cc2d80039928033517299ae873649589f1acaec9976440e473d97f5fdeca64185b2093fd5b46afbcb57a56560516cb01152b9524f9579bfd7ccbbe9c8010b0e40086d40c012028bb8136007fb01cb8566d3a139de62eaef6514171,
0x1cf74d8cc07db74cf8b9072209588061e894c907ce79c844032217f6dd5322e5b6ea991f6c17e9df4d89b6891191a77ed18793bec4f580e11194ae03c071eb09954cf5363265ec234d7cc9df234ef7cc3933ecf9a888c493bd25fb272f17866803ffcf75ddddafd3bfc5ff1789da7269f53b7097fb845872c57d83b772c57d8f69e8cc3143b772f15e4ef72f1b8aff6b00d19dae4c074c8a7dbb8392b80fe6fc6a57ed8d0e036fc35d8ffaafdb7b596b98bba57521879c81b17fe01a546901cdf9e1cd148114738afa86efa57ab02a0f4f60a8421b55f1039a80dd5690db6ff63f834303453ae7fd5de29f63feabe397211c930ff655de29c73d94a7aaedbf14e0e63ae4f6423987fb211e29c53aafe03d78a70efff0e40f5f65e402397ffc5314e81f5172907f9aabe27423b2e6fcf156aa3ccc3c293b732bab2102263ff6aeac8a4f581eba529498ffb77f5aff23d469a64534b75653d55f1660cf9a3332b22a8c731d773addd4a5e6d57d34e6eaaf5331707144171,
0x3188438a2fc38a33c38a342a48b49151a023383852a28d428d273271030e7771436e5dd1978e8e18bba32e0cee8cbd4724a30e1d695065d2a65f2929283b3c0c237a18c3876a1870ea5394f06bb48edb6e635c3b6d942389c835c7aeb7294dac79c8415384b946bc4cf39475dd9e68bef148fb653b94757ddcf108e084ee6462789a256564ff95388b90b43adbda435172e686bcf3bb75cdf77da448756fdd168f487ed218b57dab7131de68b5b5872fbcd42776797d6d62dcb73e7d7d30fa16d4f0f5bbf4a79f7c21f7ff19e1f7ff1b1d9c6b88ba6cdb5f140651b3667cb742ecc4145108f6a7038709b6d515e4a4a9c6c1c4a2194f28ab8d6e8714c171,
0xf14ebf635b9e7a8ba7619bf685324f3edbfed9c452a71486c2f131d1ec9989078edf088b2406584412f6e131d1e3f7c4875ede27244cf117f8263b4500c8a3d56d531e9ea28f61406453c01c06f6ec36cbef9982f90bf943c45c2229180d288a460391217c8b3cd03be9b5754d9ee10ee0be1d217c263b834d0eb4bec3c44c3e472b32c3d06abff8bb0bd3bf3da5163a006d2e92879a4074ef6901e628e534bdd0a16407e9f40cfa6c3f32a397b1480da5480dd0e8a7b3eb2d083bebac9f3bebaced1d548c29a99468d9eaed5d407e9828b42c6d546cd0c15146b27452e90aa1078c29ecff4bb143e76cb55a5f8299c1a99c4546a28c8c67548b01fa0821cd81f326533b54fdfe95043dbb33b4728622c8b4f4e2e6f4a6774100d0c11d33e0cc7b72801c06a3459d7da5ef6ed2f42a2d09d7c414697915ba74e5b926e1bf151f186c3651ba46d9b2ae8ea8b0c139c138446c8973babadcc8a6572b9766a566e64e6e0e514171,
0x5290b56b4a9c5b4815cfbc3cc151c04b63b24dcf8002b9ed0ab2d7ad55eb51deb9ee655508db9ea311ae55544a046a355028429b9386ef11fe34c38e38ebeab216dd367ee867f7267dc65f1ae265171,
0x1a8118731bef7d8dbf6e707c6feef7d8dee5408d72235c695526fee36c6eea1ddccf69823695509ba95599f75aabf446d33dc1cd54c865bfcd20d023db7d4bc4611ab70056fc25fd24f93ed1bf0ab8d2985056f814d57eb294cc8393d14ff2ab6d7c36fd5cbf8558ce5342c9973c67253d6ae192164de3b8b936d9d815a34ea1655a1a66e871471,
0x355c8bcf7e1c6c9c6949e6973c9b7af666ef9ae9ecb4b63f1bb681d6439d999289442e70abe34de2ec1dadaaa16554ef16e265171,
0xee3b46aa8d298f1cf1d80e351370babd4f1e9b849b8ea0ac414c1d0eae3b01c4925e0b8ec0982b290b08acc1594706cd87674cf5a6f126f10e5171,
0xf8bd5bf17ef51bc5c2b6f71833bd84fd07d1a85f8cc9e0c031adf35adb26adfbb6a0ce6f7a5afbd49ffbaa62aa364fc0c499033bd0cef7f94c74d8f7525c6e083d9a3e4971b8207e68441d524b85250ef656917b4b5a9a7e11496a34faf1bb50fa4cd43ef1b9dbfbdcb709f1808b8309bf7b117e60eb63d456d37096912b65b8408f56b54b4e322b8e32a5a47d46e1f9fc15ec4c3ebf7f450fbf98525c97e1253e7f0fbf984f8fd55fe7e2d69525457b46acb76f64b11ceaeaa0fbec147596f2d62d778fb4491d5aad88f2d56c2bfbd48f11ff3e2e91c066dc5b9ef33ecaabe517f0736557d8c4530c6a4a0d06283306eeb1b107fb6b74c83fda060ffed839304b61f3e8595519fbf0aa8cfdad3e7f1aaa85a3636b4abfdc3a3e85bf557fbfe6185fe2be8ff8be7b4ce6ffbe6f0e6a860fc6eeaa8d55fc9ced6f5a55af7b5b26fe42d0b1f76b6fdf9f8f956c5ad4a6fadaa9554de25feb4ab55aafe2163eeb7a3c947dab7c6ffe2f13c32348aa4c4bf0774578c8576b7d1c63a4c809f26e8e9125d8356137b94f5ef5bd612542c287de6d27bd16bbbcddb7bcde0d5c2ead3849492c1aa4b11fbd7a864970a195949429270a4569a4915a7aa4569657fe1eb479fa670faad542cab5869f571dd30578a16e52a95426850bc774de2e514ecb3485b959a9bc6a0714b1,
0x2538dc55e3213f03fd89d123c477488e94c426e2adf803a77657f74742787b88e3cff8faffe4477f528a51186b653435b62826b69518a2d6e89f808f2def4417f012668a014818dad167a246ab6c48d0303e2a559e35b17600aac4005dc03d4bef4ec555f1392d1575596ce157c32ba354be2accb3af0cae6cfbc50d2559e54aa0a48157590d895ceaeb15cd803e5b857b494aaa1a1b3ef380712bc95ab25dab15fd895ee895f7d948f73e792b8ebfb3e992e1cf1902579d7e8be15c7a9aa9b527f92fc975b25fec887cd843e4c21fc149fe5bd9596060c83f535545dc9aaafd854c4dfd81faaa55df7fc4345d3dfd94941dffd992ce4be64c959b3325634f6695a9b20839f6328529bcf3b559679daa2aeb230257257f6baf6f17f70e825f62ffbef45d71abc5ffe0e0ac876f76dced5f7db6bae496db71aa4ab8daff893fb8bf0f9edaf91fd0a6b72adb5f2047f429ada8d0c229adf06b6a3fd60d6f435bff6adf0c838d438d475a1235b6f66581197059efc593196eee32a3a64637b6b7938b32eadbe71665a4e2ee9f175e27add87fcf9f6d77c336daef8741492cdb6bc5073026084cc01a9585e6e536bc573520769821545bcd26a680adc38b51fd2ae5a78d31898aa4cfaf936416e7b81c5a8ab60716a34c09f929d530436929d53547e46e1fc2d7e12c04b71b9a4305456cb602b407f3080c20007e4669c1a0038e06150b9585bd71d7f352466858ce0207dc6fde371f8e17214b8fc475f8500c25a8d7180a95381c75381c78d71b460012a07080eada2565b996f5fcb54e00056a7b177b8cdb83f667c7c88af255a8fe42c027bb8ce3b8e02a66c2efe599c20a51e46d16f3da739645be7b4e72c82d39cb24707acc19648b838abcaaae7377f49fcf7fe0a14a2a85decdf8be93f437d9b50a26ca3f5d9bce7336a95136177e77f0f4de1ecdd3787ec2916f992ceb50d4c55aa74ef53b230f4ef1acb5342d4cb2c2fd6bfa1187c6b454d1bf8db1a023096fdad2aecd8bbeb5a5f9d79b634ebe2a9d9b217adf21d7f928a8aa00a0d944d855aa681fad7fcca178255801ca5216a91779fffa07e4c4ee9dc0c1d934e64db08da5259d642b22c944254ca6a4d88855e36f30a26eade14ef3244ee9a9e63f9de2b31e6c429bb34c26efd85b3685d4c1bfb1b859210ab56834832c642c64654d95022754d87e23d0c688f210a5398f422a8ebf73cc8ab227421d7ee79915798f0f6ddf31e1ed54abb987b99dce82166475e55dcf333af26914cec8dcefe87c5bbb792b65b2359eda5b2ad5bd92290b4f064641acfe51eba20d671cc7be992f59dcf85d9baff8ab1c8762bfedab169e7cfd9b69d6e0387f5e19b5a79f3fd6e04eb4f3e7fadc0708002a945540d67eb761d904eb4fece104f76fe7cf8fbe9898f9f0eb0eb75a7c83cd672cc05a7cb4b201c7ffc3c83a03ade0210fbe419b91d6f16f7861cf245e1873c8b730e14f337ace04f15e51523aa16c2bd9e975a7d5d4ef969b2573451b1,
0x7878bc67e2ea946698d4dc1a632141df238a685d5319f046694d8dcd298d65298c2dcf78c65e191f5a8d3ec1dea03bf0680ee15e40ccf3c9f3ee33bca8518053ed5bfa14fb56a37993d83b239440f7f523fbd5c9fea0790866a1469dc55965ad295fc6c165b56424ee95f698d4392e88585e95fa57fb3edd921cb7e4314f10fecf7bf5295f56f051758ed361606352bfdefe15ea76e85e1a57cedd854514d030aa96876f54cb5a3d6d5d9b56e354e01decbd71b859bba9abdb7ecdb4e0031aab1ad5ee791a075a2b19bf86a93cfeec9c21dbc804d0cf7a833eeb792d014d02cdc0809219f66d0b32b72e7784d024da56764d215ee176ecbc3a2b5a3e566a66ed451b1,
0x57daac6ff78cd11a2bc6ff753fb75f71cb45a71b48eb6b8ac2bfdc56be855c67ee2b68bebf117b36b0e1ce0e38beffb8eff0764dc57fdc1f33ff27ccff83e67f26e49f33f9378c94fd1d6d6c1f932509c946bcc6ca0eafbadbc12c6e0e258c8d71a1771827f18703b1dff62495412b1b29e7329d5918e34aca6d756ca67b8a682dfce68b429282ae3fcca4cc27c4ce6d5ba8f94e8cfe49353bb061485857e35b22f6120acf730e4d159525ecf956dade155b0a27715f9ad22aac2ab72584448593456b72b5ac6dddfc4a4280c9872729823a855c8be9547270ba9daaeb74a5d4eb96abad48d3d9ea52c73bc6b9a7b14b1,
0x21c81f939ac184c89e8449c1cb73d4af66858d1d043ba067c13f55e994e7454f4303adbd9de86072251982d8ac2c22a80798459953d11b1b9a0ef155541450a942bdd0bd7bb8da6474680ee380d9dd0a85a8d29dd15d233bf36addc6c2ed09985da63077a7b497839d7e5167e255c756f2b23a86b6a01df2aade47227c4a6b7feeab094284f48b1b3d077fc26c8e0ee46fbe51bf4ef4afd1bf91e8df4f791e4b06f92c27e4bf94c86fc8ff8d5f98c4df98cad74c2fe8d8cf88c9ef07777fc6cf5f29de33e1127b99e985fcc2b072ca7760f99e8cefc1e9dd7ddd31b3213f8c9e8927a2515256a92cb59dda91a4aadcf429a7f66256e69ec966456e63afa7712067a7a12152d8e850ebc19f68f090ec549164b4499dd5b1224cee1d4f43b4ef252dcc226772c46c6b8f329dc4a4a4b0a9dd9dc89f29de2573fc2296c77c84bea7d2087c98dc74cde941aa5be81266eb73451b1,
0x1f656f2b56e1793c2cc764b9b736f5bab2618f5267d93157267d936c0d731fd5ab06b0c20f6c6993d5a420f64e40c49e1c9b0a7591934d919211d9374c93aba08e1885a60aec96e1795c308ec656ece54cec444c4d8429c68806a672e15a66a609e15a66a66ef740f3b62d278d21e15a66a63166a66ed451b1,
0x38d11cb11918e348e8459ccfef42cb9b88ea5c34ab3984ef11cb2d9cc72a1992ce0c33332a423cd877f148b3f99ec2dff99ed09d1f5f4274f47ed1981de9a3d8383bd987e3971213f1a1caadf3bae3e0cf268ff610aadd3f31aacffa5c6600addd07e60ffb1d80747ed06347079874d4f937a6a7fd2ddf83d8346a6f4ea2045ea749280fe428affdcf8403a07407660e2bfdd039f9a8449785f0498b9c940ac3e4affafaa0809fac3ea3f5e8cc9d7f41353a08c676c648f57af524726a026ababa888208e590e9cbf5a492fa303ac81c918bda4ae9c1d181658bcdfb686af9bf6d1c3d15981860e9a38306a737f86e2efd6f9bf0ed06909a9d26261a9d2d6d678167d0adf5ad9746031fba30466ae4cc7e8c96e0c6ff90789bfc159fe2cc0f3df374b03cf7d5cd91997d7e4664385b9999f27e7691fc45aafaafd8444aad4b823084d2eb2dc8297046063f10f8bffcb5df383ff9fcb7c602ccf56ab46f6f656cb7f61a918d99eaaabc2918d99eaaabd1d58c45aacc7f165b3f66161673306660f2c199fe55659ccdb16749f36d23a883b67bc1aad55b276c4155947c1ad57eda12071e0d0128943093228a4c853424510e49187452eb75a666775973a67b1d6b4c60016ed09a2a4eb5a43a95305d5bae75e85f968d6fbb931d1c64c75ad31a28a4d20c273905142018339cb9c8147e7f5b805bfaf83485a85f37004057d694d06287cbf0794d228239bf2efca5add0a52083f60fe31a10be2430a439ba3010c0dd16e8f121cdf62885a1077b14d684e6d042dd694858b628c0568e6855eb948ae6bf21679b4feb6285ad8ac41ea4dafc5dc6844485cc756ed738d09080b5aad31db5dfb3dc7bbac5dc2a283dc2b8ee5fc2e6c0c8d13079e039b72fcb5185ac196306039b72fc60f3e9983b97c5bfcaad588573a65bb7a84d5743daa64baa66904aaca54f60e51a81d75c8f5c57427febe65ebaadeaaad5594f628aad0aeec38e9a61755fb5d2442ca98e1d90ea8008084750c02e90a9df740125e255ebe759125ebf025a39ff33af7f0ba2471cff99d7bf85d120e7fccebdfc2e895949073fe675efe174a8df5f01405a05a30b3d983d791015eb80774c2997c03ba615ebef38111162abc23d7dfb82bd7222cd5798aaf32a32cd5651d4798aaf309dce843f7ec43f84449efb310f807d200e59f2008485d0a185e5cdbfd316503c1345940f04c6031918ca84049c02351ce9ce8580b57a90b1a09eac0b94993bc6a7b14b1,
0xde5ddd0ad29f74c057fc4cbdeec17f077b4679267340a529876fa28532a645321136b4c07553adbd7e85feee7b265e56302d94c60b7ca432685f775b8542d1c9b268c9afbba6135f30eefb791e7dd91e5eef262cf306c61dd900476e81fba1387d9524c98fc15b468ff733b740c38edd5262da85e903b29eaff13056d5eaab3f4fb3a3b7724d79487525e15d3462a4edf26f94c9be5ad09b53fc1fc1e91a64a9a41d48d2edf526976fc101415492b950ea1a426aeaa08542a865fd5aa4bca94d7f771a9ab2997afaa7ddcf776faa69919534c4cd9f6a6c6aca8a8f0be9a839b69a5514b93460e82c6acfb46666083b4a0ab32df1716c84656e34b4094b03feb686b51b5b05a55956966429296852f4296add252d5bad6cf946485256f92621731f5a1efc864c83fcdde7ca25fa8d32f3c1ea57982d08a3d2a9eebf3f592616a15dda6e6d349699f9f16c9699abf9ff2267cd6d33d6938921d6a9624875b4c4c93c5a0714b1,
0x6aa484b010d2c0034918c5ea554424bab8083f7e0eb61fcfe5043abc3656af5787aa8cc3055493012767ee7ff0926aa8e5be4073fd84ea94c664f465be39c9c57e4019346aae4f197d5573568c01018a2cf6beaab9ab48fcab95389601198b465be3596fdd304f662898839caaa4ba943abf46375482920cf7fec5a11fc48c3ea50a4eafc6c6cb7f1b2dfea40eafc1c5e7bd0449effd9127b924f791f46927ce87e92b0ff933f137f2561ff67b2a77e1f7fcf661e7bfcf52e6e490bb3656937ad48ff577155f29f29e55f20d182b751ea49a1f3a5e400adca7e463f08aae31fe82850203ffca2ab95bbe7263586d27254e72f22fe10a6367b5572b72845ff3da3186f9c831f95be32480eefebde45ff1a55ec3c9f940f9fce53f93e4add7d777eaae54e72f5f5ddfa47d5bc8d8e5f91f18fd55dddf842b7acba7a8768a2baea7ac46907069eb9ec22b4aba47ce8c14622b751a249c4d5c452ea51267bb0d83d5458b814512861e7bacaccf75effd5c72eb4575cf654ec590682011069915808a9c264020905915bc7241630c61063481320106686f24920a48a9ce98596a8cb94f5594fc3a8a9ccaa069abd4c3f2435b93824bf9aa31949f30307e7d925ffec39f292fdc52c043dbb3f17cb66ac8556a777cab45725a425d2ffabc0636cef04ceef97578ac049290d6940521292d25cff703a90bd0e6ae2b46218c0202969187ba30e85d18de2a4006adb4a00d5d53bfc954a223fc05528c6e374efdd9cb40e6369dfe9635b7745447f31348e85792298a8e3b4e708e4b57dfc53c563915b646c61a0eb48ad1baa1b1a2a3505d400184b702a3915865ce2a71f06c669ffffb9d4b6d8c3875a0868ec61f8ad8c38a5c9d8072400e724030987a9c9c6a88d550384c093aa7923ef1d76af92d2c3fb906f19860d9c7eddec3e3efb0fe08376c3efd8fa31c7fadc7df8d6ef61fc6c0beff1addf1a4a73d6e71f5cda70804145fd61f3a5f7e25b980b0f9d280115620ac0aab37c059bea2a94dfba537f0bf8081e4defe7566fae7441de0e253992e95bdfecdf5159e4f5526d0793ae670f84bab39eaa335783ae6a94554e573390e808e31bd2f1b52c564d8e4564dbb6c60df2f571b6681f2f3057aafb1b4365266eb73451b1,
0x7d838040a20eeecf7c1c6bab839074a281e91dfeea877ab1d34fa7b3f75572fc1dc3f903f7f7a30e01d1a360776123b9fd3abd800f3b0eaf6001ce4639edca85e233db978be7beaeaa229003dfb40410188807750d6dba903bfb00f680e41c8c01198b23b9481e7a2c6801ec8481e7004240f388fe74137f078af1b95b07997c848de7e5715907caf862bf2c0e9e923ca472b74e1ff63ce19c4bdc2181ecc38adcb23987618f38830d0b1061e479cfa627ad077c8ee80ef4255f95c35ae7521ac1dd7381d55f95e07c8feac3dfa587ad00a1830f5bc4adc9b29e6af73791f5841876af26ca79b00d00eee6c9b23e53cdb2398620c681001d14586810e561fa3a0862fe7c79fcdf0f37cdfe7cd2c3d06bd0c7f3e1da352d9737a2b3e6dd1c8c328e6fcdfa3a08b0c4397a186020186a3ec51443839cd94d0e9c144a1809a929adf17f1d193c55a87a79bb0f045661eb6803b909a83b8d66be522c3c8f81d3cac5f87bd6987e8835b1bd02ba2c019077f60e8af23d0bcd987042f239436f17608c2d5cb4c8e1d15f54a2378b9b305c8b41dd46b7db8756b4264716f341ddd35b3942dd2a98635530f156c37f4e08c2dd6f364bd05ac35bdb5a56f25caf91d3d9b6b55653c1dd455073a6470acd8add8647daac37dfe0d5d2fd03be8a2c03bc3aae9a5a978cd574eae31074c88cb98cd5c190d3cdc8edb9d549cd7621c3d1fa06934c01912f4a6bf56db07b3f40697419c8e099d008151a3b64eaa82524d0049490012a9cd6850854696d53028c04f733f7600a242014514d716e06951a72be3109218f8778b84dc52569f7b17fb8b8ada431f09b98d8db81149a7b1d6dbd3bce84b6de9dfa4a41148edf4a9dfb6f91fc8e15c942b5cab57351a6492ae55ad3494bf8383b1d3b731a591c8696dbe8d2523b7c8f8742b6a8e856e41d92ab57350e9c24a4aa1aaaa5bc1d1435641250d5e9256a74e0c3d2a95bd5dcdc51552deac97a3a7056a7b034a27d3aaa14b533bffa9ff200313a42412a49ea7b2424d5016af20cf56a8065a12a24aa15b54ad8e7edbab7a67cdab7a672d6af0760fa9aad4c08060e85d501f201eaba60817c1026981e980051a73e98c0245630dcd883a119a6023205ce027a11bb4489bd05e05f1ba9736cb14889b6b634c4ee612b9ab44dead96ee6b9cb62573f43069a2d4a7a69cf62310e89efa27b23532d569a7c823aa89c6cf423cf6a9d173511312ed55b9e7aa223b608eaa26aab9c97a2344d5449d2aa55d484ee685e8a5db793179485ce2446e61260b2069712c491d83c8a2b6f2e0ec1d23e97f5e56ed41889a2773cc267611409842e62373a6114dd6f64f760911136de412b9c8b27a96b9c49118b27fab89d0e54459a373d01323c9738ac4880ab90896f9080962899122c9f12caec9f6dcae2795913b49435e8b66af57a1aa24c9f2226c9ff6fe55e6b0930eaeb3cb3ddab96d14abee869acb4601dfb7f2af35a031452af8758903eaafc75b36c1d4159ac047db313b166342bf56ccabecacd9f2d69c395b4612534cabe2ad95f034b2ba202e56d551cbfa4ad03bcacb1d9959654e5798d2ede23f963b51664b5abcdf9b656ed51a54757f534156aefc9752c4aefc94d258c9b5496e5f2af93a229a3dbc5e850bd5dfa075218a86e485d7c83e8aebdb93ccfc5f4608ce7b80e86c40c3a60ff715fa2e6f3ee6f3ba327a13399d4663d2a3a25cd4d07418b534469dcf464d3df474e4eb0c604cba53be7ae9b6e3cee6d02e107833e8c61824788fc13d6091fcde86264eea330af11d3df5798fc9b93127aeaec9c2ba2b8892b91892b273831dca4ba3d223956c9b638ab64c55b638e19735e6725d1cd20a2424bb148cf44a2b1269ad3642ea2162d1269ac242d956e9433da071fb55704a55be772a345c6acabdcc6dc38fc75daa76eb90ae8cd158db0757b67b80e9a938fc75daa76e8aeb88db6e9300d316bbe23c8fa8bcab88f23ea2f31ffdfa44791f517ff745b6f853b7521a8effd2c885fe641dbf67915b4b5b15b9b8eff42d0b8ac2236158b5a132477fb129517fbc62023abc9f56f0f3934978c9e43ca29ce4bc2179808107c33ef5f6de41dbf950715eb7cdeb793167c77f718b3e3bfc27368c45adf378dad16742f09191889cdf6bf0cf5616883103d932faf9b34cf7e2e2ce4461cd8b459f09cd896012c1a31b58c4836f29ceb0b744e7585a0007345b94ee6d0baaf9b8dcdf9bb8e87542b1a01b4e4d8a9fca4312e7032661c0c01539bcf36b93c469cde231e4e485e4e7020bca25cc2629ca7c4ff37185be6c17a3a15ad6d753a4d90bbc6b9a7b14b1,
0x2c2a9183df15e230288e232576ce0aab1a235031fa312bdd32b853f5b8c56f53d9a7b34e1393ee935b3ef256a248c7ed3db84e15ba60e3cdbc9ef4f8e3c4980726744e56f255825ad6159eca2a849bdeb463f66799725ccfd08d51a79be62aab119a52559d35365ed3cdf68be841cd082936900e63a5c92ad3ee2efcdc92549e97d13801eb003989cae593d2e01e7293ecdef45d53755bdd25bd8b6a98196998c65a67b462874ce709c6aaa6a748e205697b691caa6a56a02f64b395e926238fb248e355528aa6aea97b81b535415d8892d5f97e1e0e26fe8ff07eadbbbe126080a938d195e97a4946af531417b19545ec647609039cacaf703ea8120649c0e938c1d1c167ce4b3d03424b50fbc3b5569fb5230e0b3e4b392cf40d33cdf31e6ff2be70c68d17f366073cdff979c8e8760bcd82b84d339b828c266f6131d2632c2745c89e258433f933d7f13f2fd5c0f24a463beaf5a9468b84f54f9fa2f18cfa25aaf9180af81f261dac96ff0482bf26d564e3a1d0efcbdfb9ebf7ce4c4df504dc259626f4dd501937e07024cd5e4fab03cafb77ad7c9b2f93f9775ffe07e69f5783c7dd0bd5b86a63235bb56d67f095472dddcb6491b1a4849cdeb44b5a8d6ee71fbcdb9b42da797ada88d8de2fe4ea35bcafad7c22db2fe5f7d7c7df8bf23c71efee89fd8b593aa7f625597eeaaa9937f624e9f9725c9a07e242dad622d311e5d549b7f7ecc9ec3049cf722d311e5d506763fb31a00b3b7cc39325c99364d6b64c327da274a35349b1ca6936bed26bd905eba463f69f2167ba492e9af6413702f7c892434d8c2d32c978546a68d5b2a07542d6999d313197aac0cad5eaf0e0d5d94cc2cbd5a132f56cb89f3bd693376a0714b1,
0x156099ee71d3da44979e4c63c9181c46568e63541c7678e690e63093627b92dc7e8ea596e90f1f4b5df8cd1b32dfb11aa4e0927b5c71c9c7b6ea76b61c524164fe8d71e71fa3127b27893ad4db055a42cf8ba0d89e8e99278d73451b1,
0x493c5f9d2927857925dbaa1ddc877183aa5fc8d8d8532fd510c3bb910c3bfca5de887a5a585c421d2443d1d56f7d9a307e8eb3a346d20ad021f543a5ac9fe4ab5dbff2558205690cb843cb6bc65f285be5b5f3df357a65c2a85fa3abfd696cf170ad1ed91db5cc1e629fb9bfc2d74bf3f3f1e79bfc2dbc8b73324f5792a48afa950629a0f4b58c23200c0b7e15b4e8360ada5abd5fec6517047a3787fc6525170478762bd574ff54b4ab5aa192deaba5a255a5d2e9f174ae6cb73de109bf357a33a45b94d25bcdb4a5755d22d357f476b7d595b2d968624094968493c8464c8b4b3dd5ba77fbd6cc209a2addf3fc3f2663b3bd64db15af332f30d879e4e922eed2d8acd6d19adfc6d1a4de98c6748c7ecbcb635b52e77ed8796cd1de9e6ad886d6f1aadde4c7e6d279ec74a9360e066d84ce99c0ce25189b4bbdcad6a164dd534b485e52d5753b4d913bc5b9a7b14b1,
0x1f62ce307a358d1ebe7a855c7ba599156a42ac0aa3df7dd289f2de0b2dcd8adf48b3a456e6599ce7fca35456e34b573aad15b2d38daa1d96fcbb57abb9f2e456eeac0aff2ead566979ed796de7b5cb3d1b6be4fcf6b9e523be7b5d5a138ae346157fc4d1981f52fe176b82beddda3827a810f22ad5bc48d6effec13f1634b655c13e318fe02708ad0804f152dd12d08ad5656a92304c646bcab69292b694b5a413ab409ef3515b8c79dcb97f3c853f640a96813fe525e62b8bf9a0446169d2b04a8d2a348aa8fb148382345d7565d728fda9dfdccf751a1799897fede6f3a41dfee87f74bfd7f7183b93520879cf6b956cf1195bf3e979dc5c6cab679a171b2ad846cab678fee5bab3a046b73aeacbafb8f1c028d7289f73f356d4afda270a7cd13e5be102bc55ff2c9e95e45087c29abc9e3294573bc43e124c623352463c16cb572282b1af3485b19e921649a93473485d347375b9a7b14b1,
0xa30758c628b94f173142f9f7e2e15c8b940ec853c5d5a53c5fd82b0af3787056acd15bd8f21229715b90a232668fc857b05452b6473cb2751715a988d2dc631927d85601f37ed19fdc484f6bf5b84a3056f97f6ad4cdc52c65ced75cd19f27d13f93e4c3e6af54f933aa13a5c1f69fdb356f855f23fbea84f543b12a4593e6ae88ee91f5f3575bd5e8d6b5b7d5d4e93646ed73451b1,
0x3192a85bf9679bf16d41aa6720b46a2dcca65f3058b732f902c1be8fba8a793c914bd7ebad14dd7ea29a67bab3b34cba9dfa8b59aa50b76a0714b1,
0xf26a155a554abd9d0b75b9a7b14b1,
0x211e4fc9428a3b854f902bfb4f1ff2a74377cd54eb0df29f72eb7286f2dbadc2a7eaf63b964ec7722af5447555ad568b4fcb7aae4757422eb2dc0602181203373e5a4075ab439aab9c4dcf765cf71722573dc3ae1badc9ac4f17577325c4d5ec7c84a4e6336d80c45c2fe9fad1c6648f5aea7625dbab5dceb959922778b73451b1,
0x2d01aa4347a0dfc190c1ed56a064b65ba2e91f83a9b91ef147b5223436b87cf0c060c436e324ebceb955fcbe6ab1ec7b281835801d1afe1ff0fecebdfc479ab4537ea367d98d54df88e3a35c575c41d9af521b2835aaf57a86b55699ec3b53b285f24eb97551cfbfabc4e9761fc361fa5f0d87e7b0ed4dcae34a99ec6b9ef73c5eea49da7e7eb86f11835f2eaf11be7720155a7e5d5e2b69f932920055328150abf1fba3ea3a3caa01f3b886d99ca392769038b0dc054755dc9275c747adb09dc4369cf24e85a1ba8d35a51b5606b4a3eab575ad5a8e9382b473485d753bcc93c5a0714b1,
0x9d03763f267f9d2c6c524afa468c9c57cc8c831924afb4c8d969ec2778afe1be4a47257e9db4fad55d2a5a4a95b2d324fc8fd2a9424c8abd9d0b76a7b14b1,
0x7d839b3fbb0bdaad42f6aaa38decfc438a5d6eacee875a9d66f671,
0x1ecd5472553ac222c2baaab26e8aa74d522af5057b85557a95488aa45aafdd4e8bdeaeabf75af4eab030e88b55f7ad60664c264f67261115d592f5bafbb7a865d453c3de1f49417bbbf35d25e1f153ae394992b9eea4499750c3af87867bb3a22f178c6b7e2ed6d32e9e1f5cf58f0fae7480d556ab44d70deeeb9dadab5adc6bc2a179d5634a179d6154ae7a17cd66b85eefc5d055bead49a8d493747445e2fd54156e32adb90d7c5c7356e9356eab93244bfe37fbae42a926ab49e37f9d71c861543293e6f5d740fb391ebfcdcefc4964925ea29ffeec39b37cfb447c8741549f12f6721911d0b7cb414ff67dbf897f5d778f9adaffb5d0b2f5f2cce95354c1083aad510e559d5109816d03575a16c4755e3014ef33d5278871471,
0xf6623850138e404074ec0104e81ab04f14a2a9faaf662809dd2aa69d49a4ab741d15552afa7b076a70a8551349d4e5d0a78be07fa28ae472b9ece15d37381e859cdd10dc5cee726e43b0bc403d927b000aeac03cc900f02a93e3cf9a50a1490392bb355c0d32257119b0a2ad56cd8e7065765282873a9c29665527e5beee5a69f4c2fa6615601a753e8dce0089d32e9552c7ef4f4fe2aff106ab45c0e6acb41bff22014e67f3573119e61dc3fd59feafd5bcc3e2745ea359988cf6ad469b8b9190e866b79d35bce9321d0c7556f517ce947fead677b5be33b9d5a1fae4542a7475e9a1ff51a544e8f9e18fb47b3bca26743f0e7e3269b47fb5472a1e8f50e7f524aeccef50e7e33a2e1cffb5a3ea3a3f45da073bbd4611f50e9ead2d1ee8f3a847dd47b3a5e7b8ca78c0f1a6728a23cfb33806eb338088ed55cb9109cae44755dde4272e51ec79f10cafc42e5075673582282f3c7b72ac6aa17f9f1eabe7f223c4cbabaa0d1af8e56b79b24778b77b1471,
0x4a34c2803cbc7efe6965e0aad91e50be99ea156aa40cb9b4cfcd01003887b5a3f059106e87154a0a4cbd3814ee46a990773798caaa55665171,
0xd57224f77d8abeebbafd552ace070e3bb851c777da8500e512ad46570e12f744b03541bda32ab2425551251a039e2f522bace21629ca6556e871471,
0x1a9fd3ae903a75f27b16070073af75c1b070ded532072406cf52787cf527f4b6aae8adfeb8dfaa15726456b1ba8ad96d57c3dc7c1a142389533f87bf4dabc55bf6da558b6bd130180629ff665042a096e2de8705b57d381666e871471,
0x1,
0x1,
0x1,
0x1,
0x394e54e71,
0x769293943f2e51773be54e71,
0x1,
0x1,
0x1,
0x1,
0xc71d4770c17da0a05829f5753be58e0e71,
0x39d1c8d1a7ef60e71,
0x1ce7e0e71,
0x2542512fb534684a1dd4254e94c693a9c1ce54e0e71,
0x439f01a183973892ec1b1,
0x1,
0x1,
0x1,
0x1,
0x2b55dc9e67d0cfdccd13f4da362d7539e39a6ec1b1,
0x101fec1b1,
0x78abacab8c9babb49d066ba9cc96aba9d72c73f57209f5753ae58e7eae4161f641b1,
0x26413b97b7d48e3e49f9c70c6519ee4cae33f618e361e2b8ccafd06bf7730c64e9ff730c646558b4c2b9d5404fdb8efdbf6e33f668ab34025d6ec1b1,
0x425ba05b8b8c8abc22dae01aaa730eb4bae54e9a6ec1b1,
0x1,
0x113739a1c30c855d39eaa0aeac6e816aae5050616198c6398eba99f46c3e58eaec1b1,
0x18cd021d9096c90c4f9704d64c806d3feb789b28cf0d668767738f6b9f5773a1c319e14cd65335940c2e439ead650390e61a3d884cb56b3b35959d9ac1a7ecaf1f2c299d690bfd5217f85b3596ad865d72a766661fe58a025d6ec1b1,
0x13209816ee12eae4161f641b1,
0xe744f09737754bae54e42cbae54eaec1b1,
0x1e6b904c4927f78f6cb575bcde16142f5be6df1fc22d73778f1ab9538bae54e6ec1b1,
0x10838f8c124b182091e49631e2b5e2b726096a4c8adc9792d0890210bcc0dcdc628d2d62d768f27ddd5b224c98efdddc8337f265f899777c77ee3070f6bf3501fccc4f123fcef28dce7e6cd4cef0f2f19b99c6691cc751d753b19a67e5266e41b1,
0x76ac60d87192814c92c66d2658d7be91ed24605ccfe79a1ffd33ec0f388907ba399fe3d56d1ccfed6ff4733fa5bfccfee923464bc6e49239248c33f9f728fee6c6ff3129ecf57346b5f47764259eae6883bf4f4b9f16f5af8870cd6bf385cf28f46c91d848b74ae432310864929df0ef73f2311d9466c10db44c5f35bf21dae49097dbf28d711dd82a1c7b0ffd379518c959492412b28770ecc969e65b86ddc5ccdbf9d3613e8b92a8c5a51d753ae562eba9d72e48eaec1b1,
0x8f4968d8b4fecad2396931b2ec8d7ce193a6cb444ada252d447ca44b452a90db69caa4b4a44aaa5d3695cf4670daadb69b4c509f7314e0a0516fa645b3746eb9df293244eaec1b1,
0x13c7e092e9324e78095841a4564141d62b20c8418e727824c84d12c8bd588cbd38815a3941c5b907939a41d0709b02e8648f8b3cc0ba8db72938b53b46d8bc5ceb9698073ae5a66e41b1,
0xa8c69e7ac267e32036784e2cf3d678ac64cf3142b25f1f725fa4a0ac748fa183ef14b3f2d7198fa198fb19807b2692c02b0b2116177ad84590312612064ab04acdcd645056449dee90330ab22b087de15c7d85740ac144584added03ed28ae5af87112479f278933c3cc07d457a48f7e4f060f12615c78929115e7915c7b20f42b8f22ba2b8f047929f3ecda4be37af9b97cfcff2bbf3ef7f3ef4318ab38b8af4e1ebe9f1ebb3e9bd7cf4de9934559e293ef5677d83d2d8cb37f34cf35b0314b49f547b27db9c5a499acb53351e82db6092d899548d81f82745599173cefaa3d473551f5591e3a241cefaa3f23c6ad96ab79df14b1760a65a06f6cac4656ea3d5a82130d730ddde33669255acdb57a4a33c6cdac3d6cde77d44fbbb7f09256f5a5f062bdd907cd752f83cefe6b6976a0811f1ea5c23e3a0847c792be3866c1c954067de81bd1b838cf9df0cd1a03e2fec1e0c6606f92d8dd618d5608ac494319af8f02fdd6e3bda0bfbd8fba6f8c8cd05e5ef87ef7dd6a6fdd6981983ded076b076b6845d07058bded813fff7be2aebe163040a41f963bde27ec28360a22da247845670ac5acda99ed348fc6e37ace6e475efe27f9b5efe27e9a884dfbdf36bdfa21377c7116e27f23af7e884ddbdc2627d7e47c6f14144419d309bc0a88cd07163340f8c206ca95a952bc8c4debdfa6818ceb0bb8af90203f8c5e2b15f38a49f62f158a1ce4df9028239eb2982781740c73fe1740e740e73026e280d32062f158b653ea2ebae5262e8eae4171,
0x121e0ed5d95f903dcc657d90bbd6d610fac58caf8f6fd563c3f4224ec887d37c7be4bf4fd321cf679581bf35de33f70b652efb9fbbc22ebc51caf732ec2ab4bb0b54792dd97f5cf99b9e633b6c8e7f0162e7e9e9bf330b0ab9db219b3d32cd37a8d37e05cc22e6f51e20f55cef0733db9990f69bf735ce7acb0be0007a84395ce7acb0a007a0001cee70004f2e6cef0a0ddce85dcd07070b03b3e1734768200ca3dc1b20f4c5c16661633b5cfc47a651ed947b9835b2701e8d479d23d9afa6b98e7c47bb9ed50748f7ac8f7d1c1b2b1b40c3d6173c16501076ac60a14cb7341b2b1b56373b221788479b479601973c085ae721b99950677b481bbd35ccbb73e2b3b0f75ce5dd8a1efe999210e686d21170e6807bde4f303d3b2418f76765ccee2af2792ac3d3f527a7e9c7b8d19de7224bf4fd40f0cd7301780013f19a07de673ff66cf1e532910e81e199e3b1573956917315678029055ae7b9ee7b8f02b9ee614e45a1f09fb8653c7e2809e3bd7c4f66bf0319bd16bf1980ee3e873c0182dc7d0f83a1e79045dfc5996c1dde8701b77b8e828319ee3bbb8a56dc756f77dc7d0e11ebd9c5d0ef9b8e14fa1d75dddf43aebf7baebb1575c2a331eba9947a2a78f2cb8265b2be0fbb6450f0546603159d3dd8defe2a07997c5ceb818a2578a62c6619f1675e7717fc8cdb1ae26e35f8bfe2bf7be2b8665d1519c5055e067bed8a659a704263392e4bc66a0334141892ef1e585f2c2e719613c512dc586717494b827bdfadf07adcf029860ca7867a523c81fad7f94807e2d477c209fef7c2ff9ba24b379930c040336ac4490205bd9b09f999bb0c23a1123b28e49fd27bbc859ae7cc2775627728f1e87a59defa210c3f4c23cc2f4b0ff31ce11b6c3f4bce2ea5d3bde5b6d5662f7b9056e036ea7458b1ee1998669d4ea635fbde93e6d629b609c43f7bb4bfdeec9f0275b7c910e631efc3043df450787e71ef03e19a61cdba2e3c07bc7b80c107bb340a3de0582647dc001811cb8819ee2e2ac7c9478010115033bc8f107028f2f281140228ba0608560a0867cd8a905c4033501cf9c8519873ed0739760429e42873cf48a03d2306721073c73d33900e7c2977960c8c2972dbd99d0acce8541dac141b1436b68a822db9b625da5b7a6f9569bf9aedefe8e9bf821039f3ab5da8ba39f0a1cf5af258e7c2c958b25c9792c73a164b1ced41ce4ae3ee410995fe640055e38f0ef71e7d95fe008ad0007892ff2200cd08dafc290b018c97fb33de7022ed7e45408a99d095a29b5f80bcc3f226672cdd473d5fdb5f8066722baf8fcfc5d59ac3f37add709430aa3c51619af19662b4a14a5ccfe6c1eb99e2c7384dd645fce85be6b154ac54ef96ba9df2e42e8eaec171,
0x15010028cc9b54dc1942f7341ded1f320df9cb4f31a018aa4bddf1f9b55a20204b51a5a8d788d2d3c46d673c96a36b39e6b3cb785f40a52ab9c67a354ac121aeaa9060843268b8cc967c664c4b391c347dcc83f1cfd1f1b84152b9b9e0200efd0f82ff08ac1043c0bff4403866ed03087ae18887e0d86e10ff044dc43fc190fc166a0c0ed60a14069ac4a402a643f81fc0181c180f99e8b350643f81fce2e73e716030f0f50a2e92f15f3f233e97f03f1997057256afc04fa0c53d58550456aa16a07dd65303b22d8ce335b78b4ab755101524184f777020492ab353c55e46fe4632fc55e46fe475c2af237f23566a9b60309c0700101a654b042780a96184fb8a936ae1b604cbc18226b6c3b8db6e970bb2df3b4c4bb9df2809773be5266e4171,
0xe0e0fbbe133f324b55b41be106924a835e297fcbdd36c9631b483b6ab6f0daeedb65aeed0714e142b6c4dbe9ecc3e8661fa9df0220d80af0e15a2b07fdf8098441f16833f641e085314047373418af55fed58257f054df057306c57c95fdcc0bfb53f04cdf6a7c56eef26062b920351f0a80fe4def9af36e9fc901a8f85715d5da9fe33bf0708883b0d4ff041b86a7e15064188bee27d82e7dba7f9bf817fe83b18deeed7d1bbb1af5dafcd23fc091cea72e01fc89ce09fc2eee81a37eee918c78d48cdb85f0b14ba9d72b54c4ba9d72d3009753ae5a66e4171,
0x1fcf2493d18543c910a412334ab04f467e4880f2047ba8f21467e27b1901a6006cd8764203c2c071980490b825af8592cd7fcd23178b9c3d25c198a168896462b37cb18b122416cb7b5f4c89188900897e7c1e6174979707f9e63e7a7bbcb74dd579337f308ade4cd50992d20fcb4dab33547e506f954e914046215d4320d8308a183fcf3383aa501183e0c22aba3307550398cd2ef4c2fccbbededa78f9557ef337866def337d851f9c59e719ccd22cc81428a0181da09a1e027c3163362f892ba066581498d59915258cf09f03352bbbeeb4a867198511450c69811c497f3c353e78dd61021eb92cc67af9db50c6625d4eb9633c8dc42f5ce4eaec171,
0x10ce56e395a4083ee49a96dab8fa11264bf7ae63ee4fb736ff8fa21c523ed737646e495d85f0b4f45419cade83395e0bb2595a1505c904a830ab250f8c1c77f05f0b82fe1f850ab482c9212e657198b595a0b24855dfa116101ae33a67c221c27296102deaf4dcb3d6b20319ad7d367ab50d3a9bd5a8719fab50d8b34b5c3a198c0a7499b906ba9d266e4171,
0xc7bb4fb85631b4fd6612b33a7f8bbdf26d3f35a3c6e56b8904c45180af2f42e8f40480a31e99c68f22742572274d4f92be2be12b56645e459d93eb3f76ad85e5158415e9c43185573e2bcf182e8f401611054f18cec57ccaccb06ba6c6a4559ab166e379f83de7f4c2c2347b670ab264fae734784347c566160562b9a3d59f0a3059e9a1d0b088c9fe99868fb27cb277fcb1d05930b315c95e32c3e59636c8f04fabc98cb83d2a00254c30f8c58d634c257b0f2a8f4d1eeeeddffb00ff3399eeb9562bb67e99ca403f1ef37077e87ca403f73794807e4afa233811ec6741f24252025de00ce523af823354c7af9ccb874077e87c7b9954a12b543e43fc7cb31eab5c3a2a50a5319cb739d523ae0de8a43af7590f0cb53cf552d24174f198692cc171596ef069acb77850fb709507d078b306533c838398e8e168c295056d65b25cf1efd9fe73f67f598ae8cd487308485a242170509070731c502cec421e90fe095c26150b21cd5f41fce860e2ba82c5af05ccdd11f655bce8259f060b3e4f92ca93e7331881e33e749b33233182662b792b4664c0c263167612bd57a3e4128f416ab45b81fa151a7bdd0af946f416ab46663a3e603f47ad679a13190392bc6d956acc7bbc63ef2574aca816967e660b7bdcb39ad4f98375c1ef7e69655264623167f231335b4a812bc1734d8b05bac25c69b7f7236cc528ce30b319c931cde00139ba6404c0042f024794d69164679bbe692326480e78042ea5180233824271bac62900f28103e50242f21f584f63d427b206538e78cd0a0b390a09ca83ebce0e74202ce01298a7120212a006532e0194e4473a88e714d6a080aa94073c08ba6a806684b5def02a26983ee4a51efecab542338152420cc3336a1694ba1dd202cd2d1f3b404bb9d266e4171,
0x98e6aa4218d12d96fc7ff2ad35eefc7db3f3196fe79ab9e06ad1d7f8fbe40a43ae7297755827e3e29367732a7cbbaad9023d524664f1eebd5f3c244c817aa7bfb372211860fe83063ddf103f9d066d071eecb193ec9ff995576a7f92a9be7d5607eb8040a03fd2d487a12b7bf5495bd7d2850ffbb5980f01ef9e839d03e403192303f59be7b65f9e9918a499a441f9a829e7152be797463d265b6468aa51fefc37be7a8ff798817f1bf36b5007d30c0a7d0b335401f4c3029fbe7c0bf8dfb57901357e5f3357cc148219aa9460d7ddd26cfe0a868be4aee8a456a7ca7e3e458ce59ed9a19ad2564290614bcb49b2a5d1528ceb243299563669789ba3e55ad1f2d3646ef6c171,
0x987a294c2514a7c5a0ca682f528fc8f2c191754128fbd67ddd9e19fc09f74162f02271c784111e020e60b939386c5610d8e06b3802b26b3835736c393e6c63f4501fa9fcbe4e0bae07ab849ff817f20c4a3c20a44003cd8a46b9302323242029c8e6c024c8f9e6e03d7c60f27d34d7c3319b2b9fb062029bab0709133c94cdd78788083e6fc4f39bc1fc41d0f86c192fa711e0c90785382dc83c9aec149c97cf37828cfe4c0c944973e6c0290fb1c1f7e6d68bb40a7cbe4f96b59c432009a52dcd2227971862a27e272efcdf6cc06cd67734bcde96e513d6a89f03000cf721cefc89e098b38bb20dcdab66b355a0141cb553ff83f7383e65f06f730141ab55820096c1b565cfcda011454509ee7e103160ee624fe28ab3c5108811106f20787bc9c38f13c3addda7bf9abf480836e4c306c46e40dc103d037040920acdc125025b9cd0f096e6b9cf490f494d496e2d4f794d6e2d093d6a923179b098c2d7c1c5ce6943ab893d52493abdd727e0b52047c460aae68d230a41e17737c0811f31b239b1e4648f19ebeee91c874d78667b0479d5d73f37e6fd393d5dc783a7dd5d7320f9bf59dcdfa721cec9a6c7af36b474fa858d43abfc7d44d7ab9d3ea39a205aaef8974ced9d9cd6c12fd5c5b5401ca71185a01ca72b34634e0e401c40b941a341756fec7f03867b98d446189823310020c40158438c47f95f8635d6a822b685608f5c68071fa291e48d20055565528008270440f53c01c7280a039c53c9ff2c1cfe1ca7542363e1271f89aa725cdc8e3eb9f53e9540480d52852c0e94074b02a509a66a782b1246b4b57ced812ee774604bb9d262e4eae4171,
0x140c2b3820877c160f73cd61ed8706cac436aac61918202a71e575d8d95dd502490ef558d5dfbaabbfa96561ae6b2706c8f244921d95d62d4f324c0f689ee57c2cac29fc193d15c4a007a43a49c457c27c07571ee1e578295cfbe13fd5c71006507068df8aa218080090c8289cac9060328824f4e24738825ca2ab059358624510490ac027dbebfcf7cb4208462c0f81c060a7b03cab3cb3d4f7048c09ef37cb9a8107fc79d3df22e41ff1e74f7c90736898a8b9a2d9695be70c4d0e736020168b4adea5e97d92b787b16cd429c5a2d84d1b9dfa30d6716a6a39cd0a7ac41fe9061a52dc134b5cd168645b4395c70322de0381916cb66b3d7f58bfdd1e53ed5832495b2d5688bf90e18c990924bca4849fd499124d59595360090b418134324c72b65700c0679480084fea33fb96f7f70790fbf0780ff645fbdfdc68cf95862b363855184a4395b1325883022b7fa1934e03d8647aabc07bd4fb568e1d1dcc2ab9b128ecfc2a3cfa970e079d26e61ed737ab50f6e792eb458211eab9bd56863e41737acf10dcf00c7d739f7dcf3d92e0a45182d59189886b933d9f75c66cfbf96963093866e4d4c0f48579aa7b9ea47ac8f3e7a35757e6e90c7e4b52d9f36d9124377e7fcd87b18fe079f734eb1b607908da18a060fa514062d4b10094c75e885b86ee25343734f93140c60882a16aabc51009122534183c304d2005341af77e78957b8014f03f0c0fa994c53d21b7ac6082f9a90c403ca02b2156494d70d26180534c624c64ca745298030e8e398c529ab4084c1390f29d14b115c93f84f3395e6a88248006224fe2493fc8e0b8024a287b90f41e89166b332174066f270b83f53f9841f07c2bea7e0de8d07a33efc1eaae1931d4a2ba0c1a914e8993cc7c38ac757f57d1f57d141eaf7531d1acf1e9127f704c6b3c7fa4024fbe8b8c1705d44f227d618e7566f3f3b79fa2e289e124b4779e44f14ef3d5a55c0607e57d2d19f7a0e2948c52df8a793a3bcfa2ad7db8477f74aee3f32791bf34fe29fb708f3581e03179707d17452b7a411afbd20ba05670b506f0365646bed9dafd67fbb88d7e7ab3fddc46be19082544ac3ae118a4bc51097a7fd26d8f5bfa679bb851ac6fe24f5ceaf55c28329e0b8f1e1f88083fdd000acff7f1e482b1c1041e0b8031bfc9267fa12889b63d6fe863c5fad7fdddff8dee1589a5c03fdd65ed2d252457d65e7f606e2f3fb01726bb84d80359a805eff744d57800436a92b048035417e3193a34b651e28ffc7a37a459d59fde5762176b8ff8f01feea795c5a19566218fd899494fbadbbf3e7decb63e00c9307df198fbce3f0118cb6ffefed6dccb63e983efc61f7fa425c432904832f5baa664809993d3910523d426eb12f97f7f77c65d627c690092eb709c3d051fa4240024967afeeacb9e912ff7f4a40903278bf7f7c814e39ba8a3f4a51eac29457257fe2fc1df21ea1149fd92147f274615cc74b7f752257eada428f317f7257e101dee3c67bf9759271757cff6b851ea6efe92bfd131004afffd0cc95fc67feea2330824f532d95fdc33928cd5b3d5618fa7b19e07f73d20f867c6f02cba355a3e1e07caa03f86a3f08787e1c2390f0deb02dc1994d33d3830fe20ba7a607f493253f4c13101815a61c345c2c39c0355c20453e194e0317d4f58ea684062fad4d0c1425334a0f0dd38605800e014f04a7435251f418ce6b86094f47d3c3210329ea5d1c3406972a0f5a9813480d010845ce45c233a07e830aa5350822988a00223d211c39c42d408a74205eacae5a3298a7f485f53eedef0111e92181c310f54005bdfe970c43d508e720fd65140001cf591cf420501012e5121984b86a2050ac01ce719ee29284b7bee1a88142b1eab006a943d40fd4051b8f503f41cee2fc260639d4a0639deb87d60fa20c039c270537bbbf3fddf84a74033f4a0f0d8853ac70e8bd2eee6d4970e70cd619433f097a95b7c38e7f0ff352f0d004b140c67e163b686758c502c22605804e9274053b5d4e8a6e5266e4171,
0x12a12c33f3813f9cd2d337f331305d3c1ee3c4efc79238d78f33783e7353fc1e83a39d82638aecdc57aef0cd5ac5725766e5bf53f392ed16339a370cfab64cb7f07c47f99f1eee80987b24c33e552d62f256a271c57b19ea2b1eb7ad6c9c5796c94b642b0e17b12fcb403b3692e996b265a1801c7a404c9241048c9dd58448e8dab6725b2d56ab74643de39243d48e3afcd15113d97392ee393c3c44f9089d2663cb99a5c3c907b31ed41ed504af4c4537cc8ad4412aa7bf39e306909441e9a4251310456c86966a4a2621ec81120f511a744f5fe45670d2151ebf09a920f0469eaff9a568f5f9a67a719af85c1eb556467107a5c1e9ebf6cff8f3a8794ba50724c7b9d1eb13a50724c7b999c12e8e2b9a505eb256ac1c5741e059f4c6b991a92be0e2bc950692c3f350107306a99be14337f3e1c6fd166b0f2a4b3584e0f38ebf343afe89a1d7d5895cbd30e1ad1870cc59aa3860e8b3495ca8212bb355bcb4425fc8c8def88867e331013c8c5f3c7e6cd9ee37b09e637f8fcfcdb7be7a83b3653f11c0b84b5ec7bd63930718cfce39f4aa04a228846717a5d9da57252e87e72bd2574118a3cd97b582ee457aa517659f29c2cca72efaf7c8abf3f22a41195958421ce7977729d3397b4ce5e908fb9a7d7a1ce81dd8410cd8c16c8c602918d205b8c2d4c108d239b5d1cecd5ac91d1cecd5ac9349d09cea42e8eae0ec171,
0x19a14e71f06f25cb8eacb4607305079b9c796c09a022b4d560b56a6903db9aa494e0b5d054171,
0xf63270905e49f7621d83b57a0ed5ff3e2c178b052cd15e0a628af0594d9b3ce21fa304ed37956e8d672d20e79c43b3515e0b29f4609da5b0c5e73949d3d9a2d39c8219eed87a3e8c7dc7df07eddb0b9d2a4f9d2b4de525a54bf39d69a4ba49299ec2e40fc838460e5b9c5dc1a07e818314ab507796cfcfbb52417ad05b78eb0c553e4184668a5c69457bb417ad727f314fe614cdfcb3b8a41c1bcc0beb9eb9e2b79feef938d198b79a198a453199120bd839a02e86c74b066148c707a5d8c1ea3c2dd06cee83fcc531cfa40329b641749b34a536cd214e535202c0c1406bb9da66e4171,
0x21ee21df215ee7c6bfc0af9e49fb1ef9078b5a49565af472479683dff31efeef9efc8fb35e59fa352d6602dcd07bcd1fba06a616a6b44d4c80a68c0d4cb47e60a6462ca135a9a9b63df59d734aca3dde3fcca3845cfff328e1359e6a6d5cdcff59f15f73f0f7c57d67b278ff328e126a6d5c28e16eda626d78d9b1863aceb1ff73ffcc3dc6b79189cffce3defd5c9a66ca64efd805dc317962e0e0ad9f994712f38b8fdbccd41707c17e5f02828f760c0ba9fd4f9e613fcfd03dfd353ef2fc7bfcbf79156cd8f71f6c1ea7cf3f99278a9206f73606f237a206f6ca4887bcf97051f71ef49037ee47d8167878438f6e7cb80b9020bc5dfb64f86fddbff86fcdb0dfa3429cdb0dfce3c7b974c7e792e98ffc174c7e3d29c17bdcf33cdef9e8f79ece9e82b7bc7dae2918d2d17930a5e5de7c015484bdc71e2cf3e172f9f704b1f6a5c5896797a7e87773cdd3de9fd7ffe2e93dd3cebfe0a6173418dc14e0ba5e58165382ae0154af349de9f79a4f05d2d2794db14b71700b2adddf0594f49ff27982de77021e7b15822e054e40ac59ab1433ee82f4742b57da35dcee46ec171,
0x241f5cc0fe4c0fe8de697c52d6e5c8179315d7930a9d16ed152ae31d22ee22e8083c58263268fabc095e8e0dcee40fce03340713342a06e704260964bbc8b25dc40148d8f2b534b579d68c80799a4cd1361659ffe47c4b46da203f9d7473aedb639e0424c62606bb9d26ce8eae4171,
0x2599825da66cd01499eba11e54f9e1b0b980f158bc5418ce726632bc05d2c182c097275720c1625a342efabb9dce8eae4171,
0x2f43522f866b85d674aba69496906c67176d1165d9da6c171,
0x8e655fde05aa957ae21c527dccd293ee6f95cf8633aab9cd20f14f6e0f3d2e6d1e2088b1c58f0812c4089e41004305bde01eb697349e0101c6cecdc5275cd276cdcb2c56254bb35b7d45a9194bae54e2e4eae4171,
0x773d1699b35f9bf3d73d0aa7b45e879bbe9d2ba685a66fbbbfffba0a46b4acfd2d0df8b4cdfc1a37e8dd3c037123f49aba27b655d355cdcae097d0dd96dde8e5f35fdee979436fef72f9b9ef3572c8aa3de2dc01b9004b1ee42a0ca4ff44bfef352150945a01736b73d1fda6722ffae155812dc2a320f47b8aede99e49b2787ac6d3338f5907a55b9c5005a991e996e7683d4cd2f884a8db1f4ac1a6df39f1aff87ffa5734bdcfa0abd3d697b898250e7fa28de94bdcc0ae35772031ce5451e96b9026a2773ac5cf702433e989095c28d4b700570060404bb9da62e4eae4171,
0xa1b82be3c18c9e6987eb710493264fd3278bb38831b19238c97ab4fd4e0a5d23819633a7032c3263dd2b950f714925932d74ee78ad2d9d84c54e5a1475cc3996e41a18cb8ac84a355cf732ea74c4ba9d32b0625d4eb969804ba9d72d3246ec1b1,
0x2d8d983d8f5b13c3548c25c9cd56e41b1,
0x212191312c9da2e4c417a0c4c09eb70cfa1e6e7e7c4f5ba63d0f067d3f3deabd4c18d075badb2f7add6dc62db8ceb798c2626334c892f69331c4a647233f6bff9a4e5a41137f8e74e29ffe2ce090ce33dcf1187b924ffade273af9eb2fe6bce9f7c344987b941af506b106c4f7120c366b892f77382836b2766c0f3250abdda0ca19073b45ea150daaf47218c940790c00d8b01f143293f6203bcc0679903ef01c09e74df6297a207de27aaf4b5b7bf1ad3773c5c50773cdd3cc580f88f2dc5ef17178a3ea06385ec351b72e1a8da0fa102133e2748d6b68cad5cce6968bbe5a6ae4161ce4eae41b1,
0xc001616dea433d4ea4332cecd8098cd6db92eb5caeba0bae6dbd17766c71642c58e2c338ce3215b934f65bb5335d4c0dac079a96e1575c0193e998ad480ecd881b578c9f0a7e2c29e06a7224349e4abc979a912ef2f104abe2cb58d521a52613d232beebf9fd73d320c350a7ecd8497ec60bd50959fb884b95cf4256787bf6519feafd7b567ae573d0b09ebceb6f467fabf5ed59eb95cf426e7c358c146787bd86e7d70041fa219c42c40a020b13023df13e51fbbc26b875f2e977b16e1e9ae44951e0fd50ecd8cc537f0f63de06c6c3977b0f053361cbba0d86e5b542820a16d087b7065e7b1977b1a17c1a1421aa3b1118362c4c32cb0ec5b5fb8f6bf777aa45bf9fb339dbd9dedcf82dcf191eda8f6ad8f621c840f4b6c4b45bb43db43cadda112dda96ab683227e4c7b8871e10f2d72c1eb7ee75e77aa05839212d8f7111ee856aedcf2973f621d20871e41c58f47bda2162058fa01b56209eba030ee6a02b2c608174e74eb99fbdd3c3b437ff987686fc6b0ed0df904135477b539cd4731135721039d8b1c4fd94159b4359ce6a39b0f86abc2350a989753ae5264eaec1b1,
0xc072163b5fd74670507053229c022c58104326014b95d526d3d6eaf5c1754af0521014e4baa1013e8e0d162f9688d7ca09d8b01f00e406c08da7211198190e53d638b35ae8cd3315cbb33972f15ebe9eb6a09e1ba361be2ea758b949995584bbe5266e41b1,
0x2f5396071ddce3ef4385d9d133d6024887079088a6b3d351e9cc9b44406e38357a9ace0e01b8d523ba35f771c1cd0cb1ea4e3946c5231e86eefb43d5dc5aefaa0f5428dfbbf4ee8a78a29e4a1687c3e9cd6b4fabbe5012e8eae41b1,
0x8d7d0cdf99ffa1e67bbe8763439b7634310a1b93a089e80d431101d8cc2c5b7b445190ef4310fd6d84fd502290fdcb3203eb7f49eda22a00188c0ffbbd0bc66d407b9f7762b9507774c60c46d3a407a2b9c66e801e12116116460f83f773366292811644280e328647a8cfae273122a1b5a3c4f632804bae58eaec1b1,
0x61a39a22d314eca7511a1c05b1,
0xc34abb85586ee4a750391a55b005f6b1,
0xca7511a1c05b1,
0x1b1,
0x79b0cede92503d388bd19d837af95492f9dfc16b6437c9bd919d566cf02d46ed7c37aede514a532c48a529979a294a6552e95da8be60edeb1,
0x1010d316e746ea61b850d22bce6ea4c3e16e8007a2351b06f3a8207739fbdcedcfe1db004673ce36a4f2b8653cb867934ea4f3a946867c64679c3c608cf0cf788ce8cf050cf0d623c70f3be1b868d32e745b383939cde0c544c48d3c329e5fa058230e78c253aa8ad60a8ad29f1b073e745d8b0f0fb44b1,
0x6cb9b00d3cd86a3587061e5dee1f6deb1,
0xcfb5555ad754a0ab0cfcd9232a33d945b111b45d17a2e5660edeb1,
0x22dcc46b8169668e898f3733339a68ffc3116e65e782ee6a948b08bb82368b79b17bd45f344b1,
0x623e4e77ca29077d9cd1742ae5ca6ecec754f6b1,
0x245a3a6f33f2f4e058462f904e93e6a369b82d36584cff93c8120779168169b5aba5e45a9d02a4e79f3b053cf99d90da0039a845946a373259a046ea3dbf874a60edf3aca1c93d0a33d244d99edd166ddee60edeb1,
0x186a27a068c3db8c82719d16817891cdc368d36bced9edef316cced45f344b1,
0x6b58088d8baa004703ca8a3a139f4068804e04e39e9ee9c02756563102709c04109d6b52e68b7c2318e6a7b9124252531ca7cd3119d55940a8db2f9784ca35a2e5f6deb1,
0x152a2c12033fa3771482b910302e48d2e1e181b8a5b9a4e2069383975c81e501f86b1792e6e48e69046a361ae11b0dac267e6e1b80869e133e1b8b50dd3b030df3a7886fb986f0d5c86a173500b79b9dacf042485a9d9286f8212288c6adf3a013d9124421a628dd1d2d292cf740b7d39ae89e98f95012d131cf53d2f731a0b9e4a9d2c0c59eb0a1e4c370bddd3397200bdd446002f794db002f75497795020c58269c310b3cbde8bc386cf2f66b5e5ece4510c7414a6318fc86398c6328d2aaad9816bab55d72e7473734f6de71,
0xb852ab72f5056274711a39acf8d050d9c908d408272bd647f7a2def6b0c6761ae34bc2361aa538605be33a89bdb715dcef94b9b91b7d5dcef94b9b9a074471,
0x11c5a522eb7342e6e691cb45dce9737273734f671,
0x1ab7397b4d5ba94379a8d46a2bc5b69d246fbbff3519e739ae9b4a93a619ed3cd46796e9476927667cd86ba53b382d177691c177399db4a773a39cd1768cf0ce2cf295246782e90b3a9736aaa4556ce0ad1cd674754f671,
0x1aceadd70c6add7148c572fd4687786e8dcdbf720feecfa0feb2feeff0cf8db91c8ed1939191ab90dbcee68e9436f3b86295a379857de573494b28f3492b28f29579877948ed491de943be6be3eab51de5e9f091a61f465d8a2ee9b2adf275d9a57340e71,
0x40b4755d4a52a94eae4163692a7711a3253a2992ecaaa9fcc408c55daa4ab2ef9b555ace7a7db18ae345cdc577cdaac15a30770568ebab99d2e5acee7473734f671,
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
0xce015d823b688d3a238e82c174ad1e72754f6c171,
0x3636a5b023a71395a391c54ad9c2f7b1b911c4611cb6c2e2e6d0e446a4f94c0bd1f097540e4171,
0xfeb82ed1f3c701bf6781bf67e740bc22ef9d02f0feb02d8da94caa054eb40ec171,
0xf061c30419c5b621d02cc1d63e5660eb1,
0x211d0423e7423b620e7693e3cd856e784de767985b07993f823cc9f412d7412d7ce97ba56825af9d9ecea09175e5dece87b6b2a7b6b3bb59db0196c45593cec9dcacee170c84a7f636047b61b65510f3b941d83cdd14e314ef6b1,
0x6fdf3afeffa757ef65fef23ec873d9f2ba41016effd9dac14641c8fb16efe8239c1baf2bcc69163c925e832125fc07379756406d25e79d9b2ecfeb9e4abcce80acc97326183589d324ee898a56520a56880e5737052b9a63835cfb2fd6b83c9d059e32fd63db86502ee01b32c72e276e7b274a7ec2da11c85039479a54154bd1b96f3da7d17e576e60eb1,
0x1b1b4ec01d80407a8a453639b00cb89fe0e27f7560d4f5ceb57e209d3e67587465cdc34e1f0c1349945b1c9d0302e5660eb1,
0x2f9f983b5633b79b1c39d4ee0b6b16c47c3825588c386ddb73706abcdd14e318ef6b1,
0x259cd127b8be9dcee60a6c553c8bab17cebf225ed1db3fca37ef32f7ba097a1208f20d09e41c8fc4be65f9b91f4ac8ff352ad820f68a727655e7b4f6676e60eb1,
0xb2b7260fcb7fe565af95e2bf6486671e778e1ac7905cab225c12a22acfb0d027098962bd4e50ee60eb1,
0x33cd9acbc7fea6cb9687521a52d2ea11a5a1c00bbeb2f1fc78a3d0f51e8728f43e93ef3e0fa8c03a63bfcb1dee92279096384f2e2ac8f53489f0c113e48f2c8df1583ddaac71ee2ac88ac8f6e5cbd046e5c9d36bc5b5dcfa71043f7dcba5fbbe012d5f00b72e8227b73c8f7b7c3c59904d9bcca3bc82f2a8ea308fef20bb243db413a61f650a15b045b74754e1a3aea1a61318ef6b1,
0x182e4c17573452043583c2350482a27ae9040a780b6dd8786f3411e4c8c9e82503d54a944ded9d470b4053b4a2df6814e1a5ad69f31603e50ee60eb1,
0x26af0003ac1b56cae017d3ac14a73cffdc792b1e4adb5a0afb82ed14f6c3882ec828ef6abe9d17bdc8e8bde61a84767441884021b5885f4ea1d886d68ed7da085c96d774e48361b906774f986682618668361c6683199e6dae33ec5f633f6d2a8ac3ac0b0c646d2ed74a7576e60eb1,
0x3582562b2ec3657ceb13910621884a11c8451152747a78aac3622a7212e715586228b3a5de879d8661893dd0827558bde9d477e980226787404877833ac43d89fc01490902900d83d61e7793d8d863851d8f6014d66d603f27cb04046a291031b1a86d406744ac583549c25a26250743434c45544c36aa5d1188950707a432c1493a41498b453a8ef48c70608d68d1108ec37d1549c82b8a48229e4ee21260d4dbc062a2c1463a00550ef92551d6542b2d032d0bac6ea16e35d0d30c630e9b61f098d94cae58ef6b1,
0x6a823d3f0411f2b391eadf810f3c8fe156cea0621e30de9fe1b0e0a318a887b3b58252a5cff44258c3aeace8f0d0f753db72cecf284cac4ebaaa8ee28c3aee78905f2ca03555879c73db3a995ed8d1971af316a3631e68d79d94eb6d68fd9ccac335ad62c07eae5660eb1,
0x1,
0x1e1fcf9293a61da976737484347751a754f6c1b1,
0xe97fb91a9646b9a5b80af7cee4f1f3d6f69fada45c3ca36d3ffb5369d711db4908251a754f6c1b1,
0x1157e252927a3b8768ee49e8ed4a1d972927656d3d4c10ec1b1,
0x2359233195276ead2b6014ec1b1,
0xd89e1ab6014ec1b1,
0xaf38b80a0f74743c0083dd2967b6a75dc8eba66e25f76bb882a5d2ee0f5e63ca52e66dcfa6754e66f4cea830363690b3e6681660eb1,
0x375003341c3d4ee88031013d9d4d6f920e799078f483a9641fab4600f589eda1e811ac0584d7a580ba1ecee4bce35e96a59e70068c705f73ab4b8d7b91af986926e46bc91af467b99e32c7aabfcea96923598804d69235e74fdf92058bf4473a5e4fcc06d6e4c8eb8ac8eaead5fdd7eb9baff73f999400064cd81b5c37f98032b2320189d961b23786ecbabd1b0d773a0dbeaee7599d9a6737340e4171,
0x5b2caeb3acdb5638b923db51eece232867d2be168de36c3aed274ea16e65ef5fb9e6e745bed741da29dd5b5633bd462629dcef354f6c171,
0xb6761d6f3014ec171,
0x374e574cce588680409bb2caa92184924c86181826fdd9246bdd8868132caf34c1e10fddde73d79a6296a65bc83d3c9d3ccc9048b179ed689e68368c74529c845d6d7e681c8c5c9016bfa75eea833883e94d130a95419e0a0de8d0bbe4eb33b79599d9a57340e4171,
0x2cc799affc039516f380f030084ce56d39588ced2652b04eab2cc432aeb0402ab025da211c9c94749ce2f1c9c9595cd75fe26f3a9c2598802174cc757583f9e420102b762e9c5fb3199ec0598072992b796cea3269baa0e9b91ea4adea6eb237ce8380fe841d36039fbf420e9b7440a932036b6a21a57c27dffc0036880f60b1c58e53b3c9db53d3dff799f3b17fdf7c160ffe5aff51771e015eff90e2fd91cc8e1b77a5700eb5960c83c57dd26443940111920c0365c8ea99da9d1d632c1ed77132d1fc7fee39707c221830b60183a0f7222c648a82db28739d5ca52e6729d76e4d3acdd5680df2b3340ec171,
0x603bd650814ed4f3e49933466ca333dd9e6fc80b678cf330a75b7f0a7e13488ec9d2758ba4eb09ddad131e1cef354f6c171,
0xa15d711d6d681736b1ea03c79a14f674eb4278eb9d9aa75cb4423d8cc7727435ce9d5b3b1b2f872dbaa9df2f317540e4171,
0x1b1b560033cd8a001de4037b7ac9e6b2e5ed39759229edad0b9d5e775c474f6f9d6c9e4fded2f6ca76eb999b9b72f6e7ef2aa47d873a62ed961ce98b9e44b79b4beea05a5f74e45420f2e4257ab97080a75d9abad3ecef3540ec171,
0x401320c94012c14c8daacb64b0095555b01328da626a62aa363130046a3404086f4616e99a3e8cba4dad2e935734f6c171,
0x3038007f21a8da652c7633f0fdbb57dd93b87182346ee446d2f62fd2ae3478a7197ed865fb57ea5d2ac5ed2f8253f8b90d4a75cdc46ae453ee2e253d96991a35a55aaed35734f64171,
0x6d364e9b4f3bd94e4b6ea0302ad016a995565b4ce6faae93296d300da73a4d5502837a3e1814ed33f540ec171,
0x589470415926d0652749b0a61a2fe9a4db00a01e14d02d199785cbcd81f270181ceb949aa0760b8ff540ec171,
0x17c6c8aef452ded31d60e8b7af53a7aa0988537b75c2c1d1764ab6ca417cf778594f9800505288ab9c28c7b345db018e8e16570fbb8a4a8c0aae78aae711ff2f7fe3e17bf2a28bdf9499eef239d15b3a10e74ada6f3a31a63a3cfbb0a3cfbb8a4ce1a38d845ef22314622e1eed1b1b4df8deedda30c52b84436c4132f22ae7764a10d15e18f8141803eef1b2ab9d1bf98c8c9cc48d8dc205f043b64c6c41f9c3181899c3d969db2365b4021d3be8c62b796d1ab243f0fd856e9dc7db4c4351594eee51b6de8565bff772b62890f1843e08cc0992652570d2b072e56969b217273734f64171,
0x10a5c744a8cab7ca8c8ae162eb7e8aebfd7f5323289198a8b1b8bba9c8c8b7de9c70eb4da31d40aa51021479cef4cf4e74a00450540810a43ffa553255bbe0407669985d3ecbb0e586d8fdbce1d9b77ba6c36c7ef03c3cb63f7858402e7916511d93f2e791659cf21d8c9d2d9d873c3b17241040b8e9d9b6b4e07a653a5b7a79163b5a6ec3910fec2e7ece73a55b7076cef02276cec0469fb7802158d6c21fe43afc0f2cc36291b2875f99e44c944c58594de4594c5942d4c3693f62ff8019d3d9355455e1e30006285b6f46d1c0b6f5b7d026e179544cc0f20409540409573341080719840c001a10202ab79855eff422cf081aae658217042e10255612ca35b66784e342e102552601798dc005e73bdc785b8e01e3553009e535e0081aafd3e15539db8fe9e0535e00c0aa5a9539d16956334e833c174af6eab05d2f47654eb97f9d9a57340ec171,
0x201870de5300c0322191dd3bb78574d02020382a69a5202982ba6bc3c92d335134a603001a60acf27d932a7803bd8b857259f6d4024b015b99d161c05b03c355657f3601e6fb46df7c35581cd016102b9c35501e14cc00781300f55870a6aab549bf9d9a57340ec171,
0x6231cfc4cfd2a2322ca31d1c21c9c312208cbdeeec64e0e0db22428a3e7caeb636f0a3b09ddb778db88cc42310e7065ddd9c1977768046910865c713232f1932f21f1932f3992da23eb694a02388ddd49f915f815eebe248eaa90e431c48a2ab2270db1c5038eee66a86dc87218db1ab28d48621eb4cbadf2d3174754f64171,
0x80e14700ba273a55284f4529c2901618122cf785da4ad93de0c0604058381cc46e66100917071485e98c9d4c55f0f9e850ebe33c93dc115402af3e17a089fd016b0ba27f42045b89f9c68571d0cf4e344fd190913fb8d13f38ee3c4ffd313f92e47077897ffbf6e0dabd9d5dd3d5c389a25ee982e8038c59f9028ca22bd319f22b0a28bdc9908aa453af22468a9680e08e9d78085637e6623633e7e1660c6cc31cc2058f803038c8c8cd8eadc39983f0289811f822a2bf129ed2fc8606c78b78673f5aaa50b7d8a50b7e9a16e58172d3672754f6c171,
0xa172b60fd5e830d820321ac97ad046a1437830d6341ac07939afd5c0933074d40059dd27f5b2cd5773be566c2684d84d00499a009c7035dcef9499a0760b8ff37340ec171,
0x1d4fe06a7e62b6fcefbbe8fee545b6f0101e803a8680730c40dfa6898feb4ad2ccd131036d89402d9fac0de6102ceca64a3126eaa61ad14a52d18f787a8f32a02100a17523f5d0f2bc3c81b2c4290fedddb080cabcf0de4f0b0072af302dd87b020206c04b006500c6003afdd781b013c464e814e1d7c701bbc427769c031d79de6eb7480e806eddc7a7460f5c04e3ce3d8add61edcbe7aeddee5ddc7a023aeaddc094e168d4fceb4189881307579bd3f49e8224e90e985c8f22bafc277e4368ff43fe75e76fd63c86d1fe87fcebcedfa4fc88ff985a3d23a0b0ab385591e7ab46231d5640af33ad4fedded9824eccf47c728e4e115960f828e726cc716664a3c5bfbb7e89e15133bf8544e55960f58e98b531590260fa4d3293d104c598628b431247b77e651214c5cf9d23dbbf32092505203622891332ec5f310b05293e70091edde932695003711ff5965b01b42d059fad63b90141214121227c30484990485d4a5d405414809080dfeb427b6eeef865ad60bd3ddf3398cd43ddf319a816214c7a40333fad0863b676f242ea18e63b61ad6cc76da1ad569490baef949921737340e4171,
0xe960d0524c42611af2a691eedd234e9401010d7bba3aaa91b4386828d286a3533854b03c6ea8c508dc0d851b55e5c30dd2c0d491b4b87854b03614c09c3a5a15b418e190a481e3484e90a9d1a231f32231481dbe644618c0d321a4ce611b028d81c0f0c0a0781867f657b0e370be499d191386a351ad9a359df67ad72d3674754f6c171,
0x32524a4f6dcb11e8225fee47160315ab40ae5e679ee267ead415af3bce41012f45c804c7068c0f174463c9089ee1b61c5603e5c2c5fee9ec839085aa362b014502c369fe8d818680a201c10dfcc35b5d100e1f2dc30f95f7191ae9a36d386ab2fb15de6c51580e001c26084858f8341880030535d4053bbb295b3e007aa662b0cc63f4ca8aa46babb3eeb2411fcadd3d936809a219bf130e490e466ad03c3431513120bcc9982056daf03ab0a6e6a626fe0eb1,
0x51b85a6e9f53050a14ad374f48684827e532d392ea92b4dd3120f7d5ea74c79e48694bd201868dc942ea519ee8a025d546426ae94927a254cfcf5428ead16d15890d607aad2eab6e57625246eaea74ba9ab44c485d534bb754d3e5a56d69ba7754474c4a3ab6dc18baaecd5d4b1633a5b30b6f49a753e934f4becafe3f30c3d9a5d8426549ca8baac56dd5f476d4f5752ece441a92674317a10c12083d199581ec229641e074d060879639a2b0c0f3a0c1e919a25ac0a4cc3e4fa23793e88af84869a45281338429e4ea793446914c57e75bfdcbe4b12b114820e93a0f934429c214d26e5933f45a95aea48b0a935ae33f211a131a4907a3ab8fbc0b8fb89765265cfa4e7293ef7ac8aeb2490443961be477f7920ac4567920a29f723044b0b4d85aa52e4955fd3aa52e4955c2bc190f6e88010316dff8321edd1002063ca46e6fbf048df7f0741e489847b663831aa94a99132089c0d22089a0b16881523156d20182c579a0997f31c1a27b703a1edb16922724fac7ec0fe1ca41d21edc93c01816907b6fd03418c121fbf9f90b21fa04821a369f0182078fdc11780117fe6008bff2f6f0688dbda742c15ff67253c7c93fe5fbd6eaf5e8ccac335a3e566a62ef6b1,
0x2219396ec988e49ba1aaf648498784bdea09d5195eb0b15649490d70a02f58abdec3a3c9d24bfe6f8fb9d03bf37c7dcea92204893742ee2345c4b45d2df797c93a2ee4035ef3bd7a04dee13a4c957bcee023862b18a7028cb31a1bd8bb8e2002ac8146aa82c640a0236aac825011815340d6282f7c6356cba88162ac08d31a806a89a8aaa2308d0046800739e238fb3c84725016ad67e058a8932b2aa3104623417975ea0781f2bc63d67e3230d9f46818ce0795e01cf1e11cd55077e69d34cdd2aa66c473554b539d4d1997866bca4c63e526f6b1,
0x2e9da738f38b8f4438824903e671e294905e4269517b654d69754d695b4d0b7453b19933f540e81c1b1,
0x24cf751c198d1c19c90b7e15933f25fbac68e14c706326ebbd149062924d25d2496ca482bdb38e20c93d914796cec457c1de8315724851814b1086418a6282a2b3bc9eced379d214d46159d3cf6365a69af22aed87956da78a5242e29eded398bdb0ed1a609a502ac4da3ad5252d1a6f6b1,
0xa3664a3d47f466ca485be8c0b0d47c351de70f1679a2d9d9d53c2cb600f0d4662a35cd1d55c1affccf27a89b33c93cc0b0e8da6e9f0f1751e88f60785abd53c3144f8bd08ec99eda26f6c072d8bb3c9e713db31d55ce18f6a30f613e13c01ffd4fcf2a3e147796d8570f353fe1bc3c28e3da8e1da3b740d7e39d30d7e3b8b72d328c35fa8c3de2cf4e8233a28f931db4fb9e2c1da742cf038040d3293f40d1a6d252619ad126f6b1,
0x1eaa61e770c683ce14ceaae5e477120f54f170c6e5e1e43746970e8d26a985aceedb9e1e53a0476f79a1779a9185652f2d1814eeae0bdbf67e7e0eb1,
0xb64ea754eacf5467aa99da9c66cea1c56ea0de1814eb30b6053acd29d40ec1b1,
0xed53853c1b1,
0x3b8dcfec7b63a8e18ee78849dbb1eaa248aff6bc5b5857ef901dcf1746c239ccfd6c1da382057e0eb1,
0x112dafa6014696fe74c773c503d275e2dc9d78b44eaf3f4d57f15d5e625c574e5ae6e2e6e7a7aa33d4e5f56947711d44adada3a6b6d2579a957106ca0a756606997f0154a55aa835a3619ad166f6b1,
0x472238619526c99249649665349ccaa40bd8e6ebb19b90170653a805c10ef6b1,
0x62aa7b556f3c1b1,
0xa0ecbbbfa3588263a28282d9c8ea79de61414836c6421076431cab1d841d2022fa74106706706e8bf293f845a9c55aa95785cacc62e566f6b1,
0x14ca75863295c39d4ec0badc44fa27f06e53a56c2acb739d800207100157223ae1c2d174045b512f3088fdc28199310e7f8705b0e4438bcb3e2f416da19d1d78bd02864002e0578601c350e0a2d2ad54aa05aa9560a0568f85ca62e5e6f6b1,
0xf26c873789dd9aaed404eb640de10e14f6a2d81c10eb1,
0xc93b508c42f75ddda9d4893819e537ea81c55c1b1,
0xe6616d4880312fa780e8215006700eabf4e630198d0a0018339d653a855c10ef6b1,
0x1,
0x1,
0x1,
0x1,
0xe51773ae50e,
0x14ada72d8d29753ae50e,
0x1,
0x1,
0x1,
0x1,
0x4dabae50e,
0x1,
0x1,
0x27560751ac8d8794ea34c36bd5c36ac0eaa5c148a3c4d1382e9586bae50e,
0x638bb39811746986bae50e,
0x1,
0x1,
0x1,
0x1,
0x1,
0x1,
0x1ae6ef6,
0x19a52beaee7374d6b6bb9d8eaef6,
0x2655a9a01ce6eaef6,
0x1,
0x2955df4db94a5daef6,
0x30265ff372fa30b7197b2c02f0026ccbb9631988c731d148a958275d17d3b0a5b2ad47127e58eaef6,
0x1e8f86cb5dae6ef6,
0xefa756eaef6,
0x225f4f33f4dbbd38eaef6,
0x2e233fc0e233f800263e01c5e60ffafb89454c7ec82a0452b1962953e6512ef00352fbd73e49b9e24fd632b63fb7271f972f04984ca2ac85870ca5a705872a4e0e6655326d99a6757340ec1de,
0x643c21f467e427085f67bb8196919f8e3f3e8d9f54ba7ab8249e9abc67f9edf3ec264d6a3fdd5f6295efd246ae2451b5bfc34d51ff96f9ab89196e6e1abd9173deb29ff6712cec952bc37532aecee573af561cebd7853b75b27aa65d53b75e174f3af532a6e180fe33e56584b707270bdd7158582b32b2fc5c92160ae4b4c658ce4df6ff24db8b92564b8d1e8dce096e24325c9216b2fef4e9382b46659ad6d33f57340e41de,
0x174b4e168d95ae93eced2b5a0d6be1bb7973da6f8b3699372e7ce7bae76fa4b24acb9fcaaebdafc53dafed3f670926f752a10f2a4825937f6f2a256912329c74f93c9590e4e3a7c9f19f3bc9dd3921c495c99b719499fb23f54f641de,
0x3e1b9c57203c7497fe6ef0fc2481b98ab5a4b9652ddd9e599f565e127d597f82c849f565f5dfdb8ed478fb8efdfdfd2cfc3878ed8dcd8dcfdfc86cf1eb8f1db2f35c78f09ff14f0579e5b91b38d9256c46c67b2d3868e17236a6765573754f6c1de,
0x3daed3b5db9e5eb9ba2943b6b8fb6032b371fcad378ae64f0c40ced726ac881914daf952670dc182c18d52d256a64d4caa87f101ec045fbdc22d7256a1f5a575c7f8ac52d701e3ed27ff8b59cb8fa72ec5a4fff64751ba03e03da327df90a182dbcd02dff4b7b38abb2bd40cc2913250bc218fde184f361cf7c25ec3c2c2c9fe410ae171848385064a13f92bbc83bd95b8fef655fa265627f30f8fe90a8f88a8fe170441985c2220cd47b272a19e1b03151fc3e3b9f51ee1b1c6a3fc0abe75b1b9e2b157d47b2751e4483a8f960816eb283bd60d834a88be754a159dc1547e5445ef9d51f7ce82ed9d78dbdac4e85b41c183e206ccef7b550d317d7997fffdda3ffbb07c40d99d20d036676aa1b54c5cc395a7f317bd53c6f1a8a0de320d1af1a8aa5016e8378c83d47f256dd51e16de39f67c18f941d5435c2e43083bee4ce683687cd02b0cf158decfb64cfb7015e3bda99131a06704c64f0c54fb491815e4f0e1867df89f7e132a9237afef8772cfdc6305721f9123a73ed2497205621daa29abbd5195401059d36a6f62940b55532896ac96c216b4da90133a6deda6fd5558a30ab02bbd7285793cabe91fbd6d772e33b942b082b09049489aab0290716ea9103cbb520e2bcbb520e2b07c3090315e5da921177be1867c670f2762a06a9374c4dc5f2776f158a5de14dd56add6072173f37340e41de,
0x2c4c4ade1c1fbe0d2a2a237f87b7e87ba934f8aa09d98f6238ab7561cba04ecb7b04ccb5634f66f027675259e951a2832bc26b77b87f32e84d52c8cacbd0b2e84d4c64d384b02899a5379167e9c9aa6665845a7869fc8565996e1622b1224562454067bccfbf909f33eb2bcda3f195934a151a3842be61e168c342a27bb89661f02dc2592cd3f93dc270d9163f35bb0b87d53f4f761cc42f76ddc3c2a9fb7246ee154fdf8b1a11616134a8d395913084feecbab1cf2be973ef44f77ee100e59aef5c21eac45e8cadd3d073e8134de12b115e3e9be568ef3ebe656a9bc8a3e656f4fcaefa53e87812a8b27d2de023f38fe09fcfdbdc2adc3e18a8ef22715585c5518554a221f6022c0adc35de5b51579818704561287c27bf6a1f8486070fa7be65b8b35d2368b9ec9d38173d93a613da3ecbd0cac9d339d8482e79084efd2dfd2dfd95ce74a8b215c789638f7b2afde5c2430ece54b9f8673f97f38f4f0e984fe2fdfc6a7c38f1e884f9cf2954ba794b2118ed13665fac531c7a32d40990a80b167302a596396458b332282ab3c229999a41fb973b0222c9fb973851472c42ce728f416a7ae234da4cb1f3913f7f4d64f965fbd27da2b0f165a2b0f5fba991b27fc98a0cf843dc50679efa7067c8c19c4dd27ef223c3918b64679b279161b279613764f2cc9f40c4ec5c1fd490a70c53c7ee2b153364f112b13b32c2cfdfb56f7839de8c3cbc57ffef55ba0bf7e11afeeaa1a990d6c46c6555fbfbf7590d469f3fbc0fbeec6646f3434fdfdf45be7dc56611d0237efd1bc56611bf7e99c5e68c113f7e8d86dfbf64ff16a0e782353dd8b0d6ee2b44cae60a22375470ff07c169774f76195de618ae2c59c236270e4499dda9c1690f61888de1dea9c38b155c8d69f816efde03c59baa30e150c5de8a69c561a9618ad385a38aa7113c6f316a764c407d4e2a8882cc37af385e70607912f37b79ab8533270f93152648c3c74d0ae9ff4b05327d0b798591957e74d93ffd69d6646b7560969b5b98846b774d0370b05708115c204b5a72d7858c522e29c62d4d21f2ce9a03c00a0f000b5528bc51152daef2c6ee1cf6a3c80c0f001bbde1e40bcc675cf762dc0633a978187fb661d9d8abc6750fd3fb676d2403c6000daa5ffb66585133d74bd1d968b76a875d7af979927f3734f641de,
0x4fa0782cab0a6f1c04a0fc07e9b41f9680ffb3d07c5bd9e83fc2f181f70617d71f80f5d659f673e71ece1203fc2ffc7c7978fdc2e4c2dfcf43d825af1faf3d9d84f1869b7df930bc07f0134f48e1e14ac2fece0d52f0bf0bb27c9e977ddfbf25db1d85d4ac9b8bea32f7c39e76f16babd535c5f0a4f9ea7d51fdba164ae2f497cdc9561f77865a83454ae7bbc3eee4cab75370f8bfc50692cc399162cd75a795f12df09574e59a130094f0694ce9da726e21e4d015329169f6a9bc01009a584601e53335e312abed5a5ccb02ce654b8ce7198b3b38cc552a5e1c18377b6961a8dd172b354f6c1de,
0x51a01df1069801a800d86030a20e9a994de180e147d56eeed067d56eeea48c468f1e51b19eef08e2d3f59eab59ffddfde81079359ffdd23fb8e3c8c94392a044298542130d00aa838eeb822c47ffb8530d0a8eeb86838e3fdea7bad1a4b3bbe3fdddd9c1670c6e2239e25ad3a77e112b1c1e9dc499dc49d360eadffe19651f844f8998518992d2dc244382438c326f87f85bf18dfc9bf6d2be4b7e0e3e7e2a55de231652d0765a2cbae566ce8687754d374356a8b31f2b367540ec1de,
0x5a44bc4823d81208f61870adcd28256b84abdb75896ff6ec2c9371a7fd1b0c2d203165d7c07dafcac062dc366fda58e19600f7b86036c7dab12d10b058c6c18cb7080625c39580c03a67b4e112def48895fedea995127e117cab491fc11a3e622aefe11a26461e465fbd5b4dc3585f4db88a70acd185e2afdfc2f4dbecc697fb7befb7b374f55aa59ba7aadc2ef9d355b210a89ef0ba7ad2a19bf61761082414d0a9f3a9c2ac59f0b0d66d0249051670189451f550a55a036a16747141f65f0713831692c97c0a7d3832cc0371c9f0291214e87659db58fc7104b1f41f7971c6b744ff07a1a665823566307252c60f98138370c1ba785d7ab04a0f84505924d5c1f09f2aa4b3248b1a88b324a4b2584c1df1d383b57a3071200fd1d2037480f309b83b076ae0ec1e4b2585e0e0ced5c1c49f063fa7c2c9663fcbabe090c6f5fc827cc799857d3fb48819c88884b0a48b84b03bad966372930339958b31662ef2b3173f540e41de,
0x13e64b8c97f92fd25fb67f7c7d7c7aecafe3edccad924cfdafc7fc3d732b157c8157cf39d435e467189bf573cfb5c8f95e83aa176a1aee34296a143fbfb850b6a7198dae838cb995c8967a98a063d5f57090bd5e14b2d3734f6c1de,
0xbf0160ad14b7cf8fe88f99ade75369a6f536902a2a6d2d3fa71aac004f2fed043440d572d83d385a3f00f2557e4e9aac58c6f164b0b4b6abfa906355fd68692d8531f48459996993166626663d567cbd232a347c728c422c5291f55c5943d3ea09ea8307fc3d56605178a0c1f7afa42427a31f4e008fa30a38b3458e13acbd56643a5664380f4b3ff1be3d40ea307eb3e1a1f567c813c0efa4426e0c01297a6644bcd367d7d35695940dc5e4f259e43568e87af52f351b24552b25959cc22bcb4f4305879a8d124f24f1a5850f05296c948e27992e2f26021e7c1f24be1e0a8014793002f2ace935b7779107820f4d4784b66007ae25805608ac59d41a91347c8f0d7f2f9bea83d8581bb3a5f34228aae7d7855cfada040acc96f420e9805b06f5e5e5e90808f1a711e18f2963cde4580263d3d463d50424c6ea1a20215bbff698dd43400fa962098992c843fff80f937b9bd0d1020007e3182b931cdf010a9a163963e429fb16963f754d1b2b5fd9981b73d44f0e0a5fc207f5e103d8cf3f15988f479973fd446a7e8885fee11ede7e92b57f6442e7380c0dc5670a91fbf9f8798dd224fe7e50ed1a7f5dbe43f2391fd91e150342e06b1e8215037eded22c827442bcff9f953f54ca7f9fbfa8a528541fbff0352de2cf0e912870d5baa7f39ffc356ea9fef68d25254fc1dce5edd65f2d2f953f468444f8deb93e563e54ff6330e3d0fab2d0d2b9349f34acc3558c68f0115b43046ce73adcff09841d083c3c60f0e0ae58573e1c7841e141c2da739d0c1d1b34d4d4da5e959f47276cb93f50cc2cc1565c9fa87f21161660bd315fe46a231d3d279f2296cce6683062852ccc9666461fbee40163926427f199988dfb80c23196a08585e69116229184442da284050540090b79cc402f3b47f04d1fd0bceb779ff70809033cff46da46a1ce7d9d17d57cb327332d18f33734f6c1de,
0x5c48c83d192d907bcb24b42b2cc8f0c3207859f3f90b8659fbfa59f95318fd43f37a5bfa33f378f5dfbfa2267c7f7868e5eef08abe080b78c6f3f396889112262a77a264be614909aabf32f82bf0ef183e0294c84249e44efcc09e454c664a104847c05ccf5ac361581733d52857d299f7c1ea9fc8b3c03e0fea0e7760394fbbed7ef99feced15b8603e8eff680fa3bfdd7f615ad507cb34c84c7a537efdd1eacdfddfb1e3e7747a523cd91e3e9f69220b29460b0572ca42d3592b27c91f9693341f41294d2d466467de25a826188c2c947f77c3d7d2a42b28e85eecb265668508c9493ba93652383ce4beac8b48e81e169e021e6ccf0f4f2f3b7469b3babecef6cf9faa0720c4,
0x42496070c5e14a88844f1bd837a000c813f9fa5a051b8891ae00fedc08a1da00bc2287d8c05ea1d7371fb86f70929c121c9c1cfea37fee54fd5ce5beb7577f0892883effd8889bcb9e0fbc2513fb4a491ae02551062d0351241d2ad73eab237f88380809c351b13c7fbab02659947427f6c27d5f77f75f7d204d49d3f1e580c3a7fefc482126f7115ab097896f123fd98888213f0e3c2b2e62bff70824fd3991e46379224d1bc922b129ce0e0fbc932492e40dc001492b5f722ab5cfa25c57fbbfbc52768361819de120f87c4b7840604a33f60fe305a74554e9c8f2e0f3ebfbba726c23a7e4fef3eda7fee0384590187f758f234a4822c71226aa51a4a0984aaa53fe9983b07ac72658e4dc1e53fd83f0720e99cdd4297265a468f25216d22626d296fcf40a727fb98d054f48fefc9667d29e858083fbb0e0a18283e6c4237a250f08581c7fbc4f059d4f179bfbd03cffdf7a8903fbf8f0d03f7fb9e71084460fef79bfbef314b1e712f33cfc7f447edeff7e27e88fc63fde251391d5ca27fbe1de7f79c1611feee5fef2d136bc4e5b9da9d3e75beda7f65f7ced8c3c3bda087846d1443e0113862be130611ae21bc5c37c91a25a37c6080b90d66dc46b83ebe5cdce10d46e81221c0830e06ad5aaad584c0c0d5b3091f786241b8c0d5e0561270cc24acc2d5b0b5756fcde1c291ab1ab852691086e5f2358829e7d7138e2fbedf9cd20a70984f2ce7d2014f5aeb30a7ad7a4027d520a7013e8cbd5bfbece80997ab7f7d9dbcc10d1a88ee3462b184f5c0a7dcdc9f709f7dacf7835c15ac29e7ddcaf7fcc7895ffcc79455944a438ec445bc92bc4ce8ad18923646f04a48e9e6a8bd10aa35a33ea2f442ad1b959aa7b60c4,
0x763c9bd51ba2347f7ff77f77f7c95003468dc22b9c98785b8444dec95363812520b1fcc7da44e26e48d6ebeeb1afbd534c8d6ee17200257646e92d8d22c7e126c6e0f93d8058e49631242a7ba1781e1bb8573700aaae0f669510186470def9265d7b12ec6555efc0026a6815cddb1e4fed8d634802b89b8707966261c181324aa6e96e0f5cb44d5d35a44cdcc1eb9bb83a8aac8037949ed845089a26a5c81656d271137b4aa949444090246590826f500884ad137046477b3d164f53daade081348228711047733df67b37a0ab44915cdcbcd71c78f677ef673cef3657f0caff4f98fcb04a884dcd6e4d818bd9d32bef4299ade3299a6d74b372e68dffee5a3365fe997cecbfc9a47849818843849e084026a37a64d2420dc038837f106f55e2aa0de064109133902245cb8f2a29cb07a6c1552233c552e9972aaf210b9f009f907feea5f984d4bf322a5ea9f345f9a24811f236f7a257477df38dbde8fa431797e6f81384e839109f26fdf2795e83f27cb14964a20931f7122830f70d5f756914187b86afbe40829468904008d20e63f00835f7900ee04898fda7fafbd070d92f13916e130b99692129220d1be05a5a1a2c8da0f845af85a1a41b0b8a0f8783a979ebdbff02539d2129cf8f0eafe96c3a5bdbff1c30149d5f710149d5f925cca7e05f434b81a52d35d4867f3ed2c5a03ea5f33d1f407c5a05f15893840b962f2aa4902fac9102f9cf956633f3b217259e59922fb321aad9021623522b6446a4beaeac48821ac54024979187456f2319eab70601ae430d17db2b1b248fa7db03e41e485e5a2b98a89137b689b3b8888c0fe585c0e830b42830418510c4dd2caafb6756d3f2911b7a0810504eff4f66ddb283fa9e57a0fea781a502158615e99dcd2819dd853bce502a74ca99a5b183eb835b92c7d14c06f5958feac45e7a981baf3eb1f6beadbdfe905d83db2836b799d4f30d675ac72aea2f56d035b70834ec6dd59d8db986a6bb82c6e4c525ac60d5124bb50d7eaf6a91a963a20d7936396892c8335cb047ff72d592558e2b6a34ec7422b34ac6d5a98af52b1b51a581a62709f7b18b2e588406bb4fd5856b9a29cef6f3da6e98dbed34f572c532fabbe36fde7a09efb65167a1ae7d8566af4afa57c0bce665f58db263fbc3a7095754a855f3ee55e55b18b06b6c8831bd42b3bcd6ed395e4ec758d0a9331a36683895a367d586b495922ccd8c89b241cc4b507895347ab81798d082f2c68b1b96c71163a9eaff5ec1ed331b2b1966c72549d8d2264947ac728f6a637f982241139710822222290e5c519912207948080251e34995c8804f798df983d7fde776be7a2acf0e880d3a4394009d602659b8743d7fa0fc8b3e4e07a0eb3f4c2fc907098d3a78d4ca3f73d2202722f28f517147ba2e3a667efee83ff14d26d1c5349b4d4fa54a0f03e90a3f03ee416e29780220f03e94169012944023ebec67cfba0b91395f073312031021b81cc4968122158411a9d86e743def0e61bd663986efee3986e350ae25660924159bcf59211a62b3ca1a9d81e441f34fbac91037b3be482f113a2559b36777a03fcd52e62b1a5d8a8833fc8208d9979cd52b6b3d6701f219dcec047797bf967a5d286a9109ae01a90664e310d013ef48c73697a5a5c07d4a8d12477967245efe8ef2cd1a4085174437493b4aa4cc9c6342951a9ca50d46a7756960296d172ad61daade65d4ba9115ac0d4456b156ff969a5c374ba8d1d2adc490a8b408b45f47456a828f6928f3166bf798b760768ac85a5e91678265d737ce354e76817c82f52e738205f296350135c07c3402f88b7c35395cae60a2427cee5052d07975205c8d1f51600d46bb884359ad610be3ec083f9f3ec083a86a45d679aa0a29159368f84f7f5a3a2855068ae6f86afb0dd64e4c56af8c4bbed312eb97993ab9a7b60c4,
0x74a991859aa7e51f43925f230b36f73dd2f0d405ec35857be510bdacff2bd2ceb953fe35dbab343c8177fe346b74112b904856023001e2795548de08dd45a20a270625158c00a8ab878c449edc8f536850dcd1adeaab98a8980abe55ec4b1f9328aade95782b9535bb130d4b74657b2c0ae697e05724ff462ebd8ddf293a96f7c35ed51a58dff18dccb50e65a8aa2f6ba714701c2f76ad6ebaf4f7f5280fdc95a8bd3f6a143b408ddc2b9b9835347e16e16a8c12c61570894a9325984e35bfd597f9182ce58e4b70ae7a61ae61e11696aa5d79528fae1aa7a24fcbe07ff06918d6e82b5b939565634057529c9eaf627871e07a8bc9c17a0997b82e21304e2166daf88e76b3acd252405e827a45ea0f271a6e7188c415f28b826a2e62f2f500e69b62317e8bf4dec7a6f0471017ac5e188098a43ea5c9f85e4b74bbfc237c4368abd82af408248a921e01c532ef977c364ba5cbdf02de2bd090d64fee15ab8456048c2f559057b58dde40518fd189ee23c484023a5e47882f2f1e56ec443532dda35ddf97871d2ffd44055cf56b786d1015bb026ee1776d6f5d94fb77455c01fc4f18e1e1ab79caa77756f3954983ce9aa00fe288c462cbfd2e14b2fb14e19614b2fb138f001f44d74bf7bf0e7e8baf07821ece821ed09189dd9b1751011f4f0f18d1755118a1ea3de1eb7531a3c0118bed1353cf5c2cf9f9f3e1e1c821ebadd5ea45df1f317ed312ee75cbcc4c90bbf9b9a0720c4,
0x1967efe5c7ec5c76c4138efdb8ed0d5e285a5a95f14382c09b43273c704da193ce5e6f279bc8277ce39147d7c78f09ce5f0e5f2367070fb8a5de2975698be29759b39b9a0760c4,
0xcb64bc9816a4b67bbfb7a4ffbb0a8a49a2f24cf8a7e0c26d4ea21b69f93ccb493b27f2a98b6a72cd8e9e1d4c7af3699e2678abe79c23b41579e5d3fcfdd979fe6c61527d7e1815cf3cb5a785d314e96c08e9fe613cff5e51b9ac25a7c1d7bb7e097bf3645525582127f8f3c31105ffced79e1ae724c4ae7a4f8a4ea3f3b599d64e755b86b9d45d1314d27c307d56f7722eadeef78310dfbb6cf7713dd9e5b2290daebd128bb085507dee120f5cfbd15eee45f84fa45e03e108a03f12f3a1e30922e1522fa2b9eade702dd5bce18ab79c0c91700ffdfed5c7def78d702be86fbb5646bc68dff79d0f1a37fc54342da3784c4ebe878ef2baf7ce16ef9e45c2af9e45c4635c44c48bfe751e32f56e38d901fc2b27d2417810e06b88aa3c4545d75f86adc4635e45e65ec9d05cc4480fe94520417b65f5aba0d0d91af59d814602db64556200d7c24cf77a8f6c40441536fecfa235d005b457d26d3f39d997d252520d70b6f1a0ea1a3ed28d77686b987d50cf1afa4a48ce1af519864cf3ed699919fdb7da9b7bf986c5452d41df46b57d45e8a379aa7b60c4,
0x1bcb482b5bff4b043cc4dcc55e649c15fb93ca0ff35bfd7fd17f6cffc415a4a5b9f1c5157988ac1159c9f49a18ea04c2026d3cafd80fea04d84137164f53c8c443c8b1e48692db82d2c782c2ce92d2de57e9f7fe9b410b7b4e4fb4bcde3c88d2c9da593966d00bd20bd1c9ef2f3f9bf7f298f98cbe7fc913a08fe591f7ee13a5f3d63db1f8460f358fac7dd3e1c51ee9f0e5a787616551b79088382d8f96f1bee9fe6746affae7f6c7ad3ee9fe1be7ab711cab8c36c8fbe7ab7f17c8bb5fa790a89a579ba7f3bff157ce7911de969fbf86788a5aafc4bbf76d7d5b7efe19f55f9fa6aff8569f226aff59cfd84f55ff07e3013357fa0fd11d2e2de35a7cb530c42663418be316ba4fdff22fdff7cf181ca9ffb3bc635acfdba96b7ce5985bf65230d115e7ee25f170afbf78b4579fa62fd6e3f615eb97eee5fa7ea2bc254957d4790f171b9a2b5fbb97eb734560978dcad902096b1fdfb795171ade0a790552f57fdb7abb72baf0f03aba2692409e2f27c7cd8d1adf2415b9c5e563fbcf1779719125e7f2797cd74b7e7c4eb82b5b9e694eb3cbe6f17378bacf05925e027792cf71c1c66af94f48f8fbf7db7fdb6eb382ee386cd0f6d8140afc76e759dbf0baf6db8db7e1c2a75d7a7fe5cdcbe5266a4f48f9faa7b20c4,
0x7796dc4655e125a2754dde73fb4f736998de7e54bf407cea612580713080e284d3386071437fb849def3a5192989b87ca5b832f46dcbc0bdfbc2e7566b947d186f35ca3f841788ee6948a640bd4846b391112cd05fa4b97ca984f48135c113e52be9194aa61aa9c36b846f72b39a54827a47dacfa013c37a2facc1331f4fdcbefa8d18bc13eaaab477cc583b1aea82b477cc59759ab9a0760c4,
0x76b59e4ff153e74d7e8c9526733fc25da950a69bc93ae76995ba1e744a5555f698a769aa60c4,
0xb4e1aed31517623f7b20c4,
0x132737f63bd375e6386523b8f4fdb8f4b953eaf37e6e321c7edcfaaebcc7373deff72f39cfebcf7169f8179bf003cc0193c91f0e763809c1c61667ef7eb500397c2565c5c5654de23268e72c872931c5ab4651b4665b93232b258cadb63177cf99e55b99835f306d5be8cf98b31aee7499a60c4,
0xde6dca5a0df7d60f7938f4441a8d1f9f13e832754aca7f7df65a66fbc07f707dc80032af5f5000493077e32de2cff7ebe78957bbf3eca0466f5f3eca23e255ee651223ef5fd5eff55efbcfcf4c7a896dff18dd12dbfd32f9ef9ae713f5f3f8b73c4f9de7fb77b09f56789f3bcfe7d6efdcd378a9afcf0cbe77cfd8f88f5bf3e3d58cf5bd53603df789193ae6e265e7d2b187bb558ef21972df35c2b763eac15bb2cadbbbd958dab1c47afe5b014d7a01b9777fa7a68cadf27c2b5da82eebe4eeac9c17a3be7698a7499a60c4,
0x16cdada9d5b3b04bd97d6186fb84527c3c4d11c892c928c4ae9a8f8592e4256cda987497a3bed8e475a62ab4d9713d19575d369fa726a996cab485ed5a3e1ae8889f6fead1d97856a06bb5d11f9a7b20c4,
0x47291bf456d68dff44fe3e2e62ebad299a60c4,
0x38522b1bd12b9cea75ecb47ac2cc639da2c791b9d4b1e46f31c4a4fbbec963c8de638949f769879afbe4dbe653ff499ebccf342b7216bb7df85df7ef0e779fbfa216bec9d7787d7edf796b89fc21fbf87d2d71ed07790447e845069ac9dd6f6ff6ec9dd6f9c472acaf5f30cdd76ef7cf7dec1c0758e55eb90800e9a836a03e10cda80df3be2f6bd2f7c830fdef1b242d86265f6d57b0afbdbfd1f08daaf5c8458da2f6c396d57a5ed7ae4829b5e92479fa48f3e25ff7b790f9ad4bd11b55ed6513dbba833c56ea0ce0506f47459f517ed312ee7499a79499a60c4,
0xde616b30b8269c2e0d93e75d2c9d87060a13f17d3e090ac48e84e810509d021724abe23d661655ed753c5808939fe3a856d4ebbc84f11ec8d3fd018b71d92170a40720ae61f9a508c3fecf63f7f617b1f9b1fbf9b36a0104738205d7b34304438e50443a11089c47510e844227158aeb1c5f582b9bb05735b9a773617001e0968353c499d4ee4d2dc75ae34ee16b9a4cb7beb5311eb75feaf374b77e467afbcf499349d75360ea99d49d723da1289b2378c91bae6e7d11bed2e3d6e344b7de669ae34de7c379de791b4c8ea30a56f4dd79d76a4d295d71a52b0e7d72561cf9ef44ac39fa90e7cf287f6b521cf9e50fd644afcf9e0e7cbba5709dea0372e4a1f50ff1073f09e5de5dd09fd3fa3d4277434e13c7b31e13a138c6a94a78c724fc4a1f4af430b792798d01f6d085d6dc951c897c5ee6f8f3edd4813ada7662a065563f4a801ce552b5c1ea57b276c027bd07f19f336b75d763059105d78002eb813564b46599b7752d6a7b20c4,
0x50846fbf6bb57afe4211821def4fd01d0b6a2073b495d4ecb4daa10e76b6b4073b5a1d9be1cf6508eab1907bef117961fbbb1f2453436bb475720671075b19d7ae769aa60c4,
0xff3f4950c1fc8425b57efea160f908ebc3b592e11c3a88b90910dc9d4488716d6fb63badf60daefbce0e00bf8aea416321b1d66932055b920547c54b5be4eb9699a60c4,
0x3fc2485a0fd2423d10b43043bfd3edffbedd09f9070787edf7df4199e442401ac74cf667df7a6eb19c2ccfbe1101ec699c3fef01cfa85f215880c40f5000c4108ce0db0f9cb73c54d01d350b1a1edbc6700d094306e16655a012eb96b9a0720c4,
0x57129c19f0cf48d739ab9b9713249a4665c4ecbc39c99d70744,
0xb7446b811e570446b9956e6e2151739973034ccea34a4fdb118e0e4c6c5aafa70568f0b5ac15a3c2d8b2ef357340ede,
0x6d33929b4ba67308ec6d6d3b599868baef33734f6de,
0x394ddecdc9c0cf91383b217540ede,
0x867170ef611f2b0dd759398da794c385469def65a679314e764aca4e8e67646fd3c7752ed64622ed95cd61da26f9b1df23137ed91664aca014aca8172b367540ede,
0x2c6fc5b88c67f11f97e531be22c6ff1264613632452a06d48a540c57889f3a10fb94febcc41e5d02cacb4f25e3847e5e0328f2065277316b8896bbb5b3b6fbbccd700832ab2848804ab1c28b22032ac702d7b161015b6670fe50076b67680c04785b48bb561678ffefdde5e24f419903cbe472de57074c040d77da796f86f9e3cbeb30df66ff72dde204a2b6fe95b3c612323c2f2d901e697a3cab64a52b475d62fdb5d72f3475734f6de,
0x4c6c3052ed704aca317316e31d1bcb062f62e959495b5c1539529d2b0e652f32a653c182a7833bd2f979b39baa17540ede,
0x2f98462f9f55cf5f438cdb4ecddf8d398c5b9bac730e17599875b459759b6b39baa17540ede,
0x131ef643302388e5587c767c4cb748e55b3b7e3e08b37e5b733b7e5b3b3308c891c1219b6b2ac21433c234cd299b9a472273734f6de,
0x499f6e725e726820eaeb93f2f3250757340ede,
0xfe695b99de95b733bff375a768d65b3592974ed1313d69c588423d51834225ef7a00d6e7adf0e9084663e7e3e1eb2ca02220e84b99f820f5d03a117c4f7dd48a1161fb7a8c7c8c7c9123f0f5c61f3803a917cf67a63e7b3ee84686550ba77644e92b65ee8ea8a227cfa5cc544512b32940ae499e466ee05724cddb918d089168b83da99d1478a94b21569097a9486bf5e968789ad7858bbaad7858b72b367540ede,
0xfd28ba12d06c9d26b9d565dd91776b359a1ee88f53ba99ccbdee937990a44446bdde679d3ba234ae9f55276ce988f21022edd523bac45b2d7db907a939ef2ad799db4b6572f3672754f6de,
0x130f32edee61c8f5560d08b0aa7240c4d1fb0d7d1a602374bead4457d10b55f7f67d118745235974c044c4e846d98846d98ae905156203a3e7e1cce2f31f5f59ba902fa3559fcf717eae6577b0c6bebe566e606f26dac6baac35f623aed8635f5f288c8b959921737340ede,
0x10c80f652e8dea37a8dea2c3ea311a81e90c986238efe91a4e3181659d488d27688d1888d07dadf1deab1dd3868c5cb807461a3bde745120271d587c1823ba70008e8efc3c3e3ba3bb062ae08f8efe1db91dd44058e26c7b1ef4671ddbaa8c3b2d43963d02a59761c07a965d872281a513975965a0a272d0575608d77d0968988aaaacbb0c5261fd587a9515d22dd78fcc619030dcb8cba6cd8399335469610245b347fca46a632d900abff69b7b896f3ecc8fa47e88026509daa84b91f20c4a75c0aa8647e89457447555df480d9f45547cf5d3d11c01a4cdac073a6162fcc95b73066e0e5f8f8dce411c440005c2181144b451e2a1ada9d76bd435d4752a1adae92d6b68b8172f367540ede,
0x1dd6dc694c8e34f64176517e46186696e8c3660c559d9a3119076cae40c5594405d9440452e7ec9b4404bdd8ddc0458621ba317ab2938262aca25ac636315270549c60114bbe273e26187751c75f899d643b4ce0a32b9daca23a1d1da64d6668ee695bed47735d43474639cb551f96698bf2b34754f6de,
0x1,
0x7b14b38a310da363b3648b60a5ebd1bd48886dcd2d94aa32ea8ca3aef36737340ede,
0x549fd12cddf847db77fa51d73fb5195b5ad26a5a4a4b5dcba28d72a36e5af32754f6de,
0x1dcdd693b08f15b717b5d94a3b4b48e8ba9d5ca4955ceccef992340ede,
0x93793a4dcd93aa9d574d06a3234998cf554d2a4da57340ede,
0x3222322f6ef326de6a429d20ee4df465ed9f5752297527577b44,
0x13a915e76691dca9cd231ef6ac47baf7f623dee4cb8b6b79b23acb759e3d9e473acf1ef88f264d86464c9926899572dd90a749815a342e8b012e3ea2c04baa0744,
0x4edc32d372a1934db7b25ce2a839db7ecae6dbfa775fb5bc04af737264e83403ab73d38acba9db7069da47736b70eaeb88c8e97370035bee6e602e08c8f118fa2700dcbadcac7fe8629dd4e2ffedee5adf47edb5bba26bdcb5b993a46bfb7e9c5e9cafbdba6b317e2b28e3170c9fbd3598be33d7bf8d762e9cb9b861fdcd8b99407b7ba31fa00d964656501ebb2cbe8c80761e3a40ec0101b37299fb00293a93d7949d49ebdbad6b9532cccc39a3e02f0d177d45d7739b9a0744,
0x88b41a8cde76d5dccedc56d494cda5331d74647564d8b49914a08c5aac6ed4aa93a6eb48badc6535d8d9f4f896cb955a4cf331a5aae9753ab9a7b44,
0x1ae6cdc9d5b3b0eb79976a0744,
0xd4a4fb3474897bcd79c7327cbdb6da4e1cf318b246833a9c8c6cb310c4a1488988657a7422c5cc5ec58317b731764b956061fbc7262e981962c5d304204062e4804561d592184d40e4bc98232bc91de3242652bf4094e4c5a4ec310518e419c418705e8d0bbea2d6bc52eb9739b9a0744,
0x18001a773da00bcda1c90837c9377111ce0111cebb9e401c804cebbed5e5d3b65003778cc8db3b5b61002c5cccdcd17912676a44f9d35f8dbdd9713a018ae467735dd322323b52263edcdecfb1198119222cec9d408c9116765c84502c2ccca0e8588179dc5e41ea452e2f3490741ce6b179dc5faeebc4072e44d3774cebbe0ece10e50464726ee39d11cb8bcc6b1329efa3d972c23773c1cb5b916d5e5d6d41bdb7b5836ded6db2076e75c4676c06d2660d887262e057733d8fa96a79949599ad539b9a7b44,
0x13b7b177626bb6d5d2660081cdb72600a5a5ea5f00c76ad2f52f80636cec39ec8758ba650846540314adac0315e1cbd50b174e499ca7688ae1ccd394d277537176a7b44,
0x1e2e498e50831149d726a1d79384ed74844475da3ae26d8bd9518ed40e851706068475c4d03babea2dca35729737176a0744,
0x98bf358bc888c0662f01e518bc06cc62f01ba6173007e801d000d08c6840762e6262fb599858efe962e8518213285f1dc4390847774c77119899e663b917d08af5d88ef99dd461a3cc52a4397d3d3784e5cccbae5ccd3ab9a7b44]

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
  let mut s : Machine := {
    clauses := cs, watches := Array.replicate (2*n+2) #[],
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
private def selectedRaw := E107VerifiedSelection.select selectedMask raw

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

private def complete (i : Fin 990) : Prop :=
  let db := caseDB selectedBase (unitsAt i.val)
  let ss := hybridTrace i
  readClause (replay db ss) (db.size + ss.length - 1) = empty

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
  have invalid := refute (v := valuation h) (caseDB selectedBase (unitsAt i.val)) (hybridTrace i)
    ((caseDB selectedBase (unitsAt i.val)).size + (hybridTrace i).length - 1) (allCases i)
  apply invalid
  change Valid (valuation h) (caseDB selectedBase (unitsAt (choicesFor b)))
  rw [eq]
  exact E107VerifiedSelection.all_selected_append (table_units h L) selectedMask

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem every_case : ∀ i : Fin 990, complete i := by decide +kernel

theorem result : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 :=
  target_from_checks every_case

end OMA.E107CompactProof

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 :=
  OMA.E107CompactProof.result
