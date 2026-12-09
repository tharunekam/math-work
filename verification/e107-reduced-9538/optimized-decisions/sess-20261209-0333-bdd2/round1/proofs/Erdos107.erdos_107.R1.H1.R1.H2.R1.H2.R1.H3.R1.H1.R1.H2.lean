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
private def first : Array Nat := #[0,0,0,0,0,0,0,2,58,302,748,1712,3706,7732,15918,32370,65282,131070]
private def after : Array Nat := #[0,0,0,0,0,0,1,29,151,374,856,1853,3866,7959,16185,32641,65535,131072]
private def offset : Array Nat := #[0,0,0,0,0,0,0,1,28,121,193,301,442,602,829,1096,1367,1620]
private def symbols : Array Nat := #[1109,214,215,396,397,420,421,552,553,573,702,705,795,812,813,900,901,970,971,1013,1023,1054,1063,1064,1065,1091,1097,1108,4,5,30,216,217,218,219,238,239,240,241,398,399,400,401,418,419,422,423,440,441,442,443,554,555,572,574,575,576,577,592,612,613,684,685,687,703,704,722,723,736,737,794,796,814,817,826,827,886,887,888,889,891,902,903,913,968,969,972,973,980,981,982,983,984,985,990,991,992,993,998,1012,1015,1022,1024,1025,1033,1035,1055,1056,1057,1062,1071,1076,1077,1084,1085,1090,1096,1104,1105,1118,1119,6,7,31,56,220,244,262,263,424,425,460,461,463,480,481,556,557,578,579,580,593,594,595,686,688,689,706,707,724,725,727,738,797,798,799,815,816,828,829,830,840,841,842,843,890,892,893,912,914,915,924,925,974,975,999,1004,1014,1026,1027,1032,1034,1070,1073,1086,1087,1092,1093,1113,1116,1117,1128,1952,57,59,221,242,243,245,264,265,266,267,286,287,403,404,405,406,407,426,427,428,429,444,445,447,462,558,559,560,562,581,582,614,615,626,690,691,692,693,708,709,726,739,750,751,752,764,811,818,819,820,821,831,852,853,854,855,862,864,865,871,904,905,926,927,934,935,936,937,956,957,987,994,995,1000,1001,1005,1016,1017,1041,1058,1059,1066,1067,1072,1106,1107,1112,1129,1132,1536,1537,1540,1580,1620,1621,1660,1844,1888,1922,1923,1953,2172,3172,3173,3224,3225,3502,3503,8,9,32,33,34,58,61,63,80,81,285,304,305,325,402,408,409,410,430,431,432,446,448,449,482,483,561,563,564,583,616,617,618,619,627,628,654,665,671,694,695,710,711,721,728,729,731,740,741,753,754,755,762,763,765,766,772,773,774,775,780,781,800,801,802,803,810,832,844,845,856,857,863,870,895,916,917,958,977,986,1040,1075,1089,1101,1133,1136,1176,1308,1348,1492,1544,1545,1579,1581,1623,1884,1885,1887,1924,1980,1981,2142,2143,2173,2200,2201,2352,2548,2680,2696,2709,3016,3196,3209,3226,3342,3357,3358,3370,3372,3373,3383,3384,3385,3392,3393,3400,3401,3492,3493,3510,3511,3592,3593,3600,3601,3674,3728,3729,3734,3735,12,35,85,223,411,433,450,451,484,486,494,495,532,565,584,585,596,597,598,599,600,601,602,611,620,629,630,640,641,642,643,644,652,653,655,656,662,664,670,720,730,756,757,767,833,846,847,928,929,942,943,959,976,997,1003,1047,1061,1088,1095,1140,1177,1178,1179,1180,1181,1309,1496,1539,1541,1548,1578,1584,1585,1587,1622,1661,1804,1845,1852,1886,1889,1890,1928,1957,1984,1985,2005,2009,2029,2104,2108,2144,2176,2199,2204,2224,2225,2353,2356,2360,2361,2380,2381,2383,2404,2424,2425,2527,2549,2568,2569,2684,2697,2706,2708,2764,2780,2790,2792,2793,2852,2970,2996,2997,3017,3040,3070,3152,3197,3210,3211,3227,3241,3343,3356,3359,3360,3371,3374,3382,3386,3394,3452,3482,3483,3494,3495,3497,3504,3505,3513,3603,3666,3672,3673,3675,3772,3773,3776,3778,37,60,62,84,105,222,224,226,248,250,252,268,270,284,292,324,326,327,412,434,435,452,453,464,467,468,470,485,487,488,489,522,523,524,525,530,531,539,567,621,632,646,657,663,696,697,712,713,782,822,859,872,873,876,877,894,906,918,989,1019,1036,1037,1046,1069,1074,1094,1099,1100,1111,1126,1130,1137,1141,1174,1175,1182,1183,1188,1189,1222,1224,1232,1272,1432,1437,1453,1493,1534,1535,1538,1582,1588,1624,1626,1627,1658,1659,1665,1669,1764,1765,1805,1843,1848,1849,1892,1925,1926,1929,1932,1950,1951,1955,1956,1979,1982,2004,2013,2039,2109,2145,2146,2148,2149,2153,2177,2202,2203,2205,2223,2229,2243,2244,2245,2249,2261,2288,2322,2326,2357,2382,2384,2385,2405,2407,2408,2409,2422,2423,2429,2452,2496,2500,2504,2524,2526,2528,2547,2550,2566,2567,2570,2573,2583,2660,2664,2668,2682,2683,2685,2689,2695,2707,2768,2769,2781,2785,2840,2950,2971,2972,2974,3014,3015,3038,3042,3044,3045,3071,3075,3198,3199,3208,3228,3229,3238,3240,3252,3253,3328,3375,3387,3395,3453,3468,3480,3481,3484,3496,3512,3582,3583,3584,3585,3586,3594,3595,3596,3602,3664,3665,3667,3730,3779,3780,3807,3811,10,11,13,38,39,44,83,104,225,227,246,249,251,253,254,269,271,272,273,274,275,291,293,295,353,454,455,465,466,469,471,479,510,513,514,515,520,521,538,566,586,603,610,631,633,645,647,715,742,777,786,807,858,867,907,919,944,949,960,979,988,996,1002,1008,1018,1028,1029,1060,1068,1098,1110,1134,1144,1225,1228,1229,1233,1240,1241,1268,1311,1349,1412,1433,1452,1497,1542,1546,1547,1552,1583,1586,1589,1593,1628,1629,1668,1689,1691,1716,1717,1721,1744,1745,1749,1812,1846,1851,1853,1854,1856,1857,1891,1893,1894,1895,1896,1898,1927,1933,1954,1961,1978,1983,1989,2002,2023,2025,2028,2072,2105,2110,2111,2112,2140,2147,2152,2171,2174,2175,2179,2180,2181,2208,2210,2222,2228,2233,2260,2272,2323,2324,2329,2335,2350,2378,2379,2386,2389,2390,2402,2403,2406,2411,2426,2427,2428,2438,2440,2441,2453,2501,2522,2523,2529,2530,2532,2546,2551,2552,2553,2554,2571,2572,2582,2584,2585,2661,2669,2678,2679,2681,2686,2687,2694,2698,2700,2701,2744,2748,2749,2765,2772,2778,2791,2824,2831,2839,2853,2892,2893,2946,2973,2978,2980,2983,3034,3035,3039,3041,3043,3053,3069,3074,3076,3084,3085,3086,3098,3108,3128,3156,3176,3178,3190,3194,3200,3201,3230,3254,3304,3305,3329,3330,3332,3361,3364,3467,3469,3485,3486,3487,3506,3507,3518,3560,3561,3572,3587,3656,3658,3668,3679,3721,3766,3810,3831,48,82,103,123,143,145,228,229,230,247,255,290,294,310,329,413,496,508,509,512,587,606,650,672,673,676,677,714,743,759,768,776,783,787,804,805,808,823,866,897,938,939,940,945,953,1020,1042,1043,1080,1081,1138,1152,1153,1184,1185,1223,1226,1235,1266,1267,1269,1270,1279,1310,1352,1361,1500,1501,1543,1549,1557,1592,1596,1597,1625,1654,1664,1673,1686,1687,1688,1693,1715,1724,1725,1740,1741,1748,1842,1847,1858,1862,1863,1897,1899,1919,1920,1931,1958,1959,1964,1986,1993,2003,2007,2008,2011,2068,2073,2074,2076,2106,2120,2151,2156,2157,2170,2198,2209,2213,2226,2227,2232,2246,2248,2259,2273,2297,2327,2328,2330,2331,2340,2354,2358,2364,2388,2392,2393,2439,2505,2508,2531,2555,2556,2595,2597,2640,2641,2644,2648,2658,2659,2663,2666,2667,2745,2752,2773,2779,2784,2789,2798,2801,2814,2826,2827,2842,2843,2851,2880,2882,2884,2885,2898,2899,2900,2901,2954,2962,2975,2979,2982,2984,2994,2995,3000,3001,3002,3006,3022,3024,3026,3046,3088,3091,3096,3097,3099,3100,3130,3150,3151,3153,3157,3158,3159,3179,3180,3181,3191,3195,3202,3231,3232,3233,3242,3244,3308,3309,3331,3334,3341,3344,3362,3363,3376,3377,3378,3388,3402,3440,3442,3443,3454,3456,3466,3470,3471,3472,3473,3474,3475,3519,3558,3570,3571,3573,3574,3575,3576,3577,3588,3597,3598,3644,3648,3655,3669,3678,3731,3736,3737,3756,3765,3777,3781,3802,3806,3808,3828,16,18,19,23,36,45,68,70,88,89,90,91,102,122,142,288,289,296,306,313,328,356,364,415,472,473,478,511,533,604,622,623,666,680,698,732,733,744,745,758,788,806,868,869,896,930,941,952,961,1009,1021,1079,1127,1131,1145,1191,1192,1195,1196,1201,1208,1227,1234,1238,1252,1257,1273,1275,1278,1280,1297,1344,1353,1364,1365,1413,1416,1436,1491,1494,1498,1504,1505,1506,1553,1556,1591,1600,1605,1677,1690,1694,1718,1719,1720,1802,1806,1808,1813,1814,1850,1855,1860,1865,1868,1918,1930,1936,1962,1967,1987,1990,2006,2012,2022,2027,2040,2041,2080,2114,2115,2116,2138,2150,2154,2155,2160,2178,2188,2212,2231,2242,2247,2258,2286,2293,2296,2320,2332,2334,2336,2338,2355,2359,2362,2387,2410,2431,2442,2472,2497,2525,2534,2536,2575,2576,2577,2586,2589,2594,2596,2643,2662,2688,2753,2757,2761,2770,2782,2799,2830,2838,2841,2844,2845,2847,2868,2881,2883,2889,2897,2908,2948,2956,2958,3003,3007,3008,3025,3027,3048,3049,3052,3057,3068,3072,3078,3087,3109,3134,3170,3212,3214,3239,3246,3250,3251,3262,3263,3310,3326,3333,3335,3340,3365,3379,3396,3403,3437,3438,3446,3451,3455,3477,3489,3498,3509,3515,3534,3542,3544,3559,3589,3606,3608,3632,3635,3636,3649,3657,3659,3661,3680,3712,3715,3722,3723,3767,3770,3771,3824,3830,3842,42,43]
private def lengths : Array Nat := #[0,0,0,0,0,1,0,0,0,2,7,1,3,6,1,0,0,0,0,1,1,7,8,2,2,4,6,2,1,1,5,15,5,5,34,68,26,24,44,9,47,25,30,102,45,5,33,36,20,4,0,5,13,4,3,15,29,5,4,7,3,2,0,4,15,22,5,8,10,6,47,13,28,54,18,1,4,8,0,7,2,9,29,8,5,11,29,9,8,10,25,40,23,12,189,300,79,84,97,42,313,87,237,408,133,22,109,143,52,6,6,14,36,18,2,34,59,19,19,28,10,20,15,8,139,208,47,52,85,44,242,79,149,351,129,15,61,47,20,48,19,104,215,70,14,169,268,62,56,73,17,22,13,17,116,164,42,37,128,18,153,41,155,269,94,15,71,71,34,7,2,20,41,12,3,35,45,12,19,13,0,0,0,0,1,1,0,0,0,0,9,1,5,10,2,0,0,0,0,4,0,22,10,4,0,6,12,3,2,1,34,56,35,21,194,289,102,98,137,64,275,116,252,472,157,24,168,126,40,17,7,48,98,39,9,89,115,25,46,43,13,14,14,7,51,81,31,30,32,21,85,26,70,144,63,9,56,76,22,0,0,0,0,0,0,0,0,0,0,0,16,24,14,9,136,261,76,70,158,54,262,106,172,497,201,15,44,74,22,40,20,76,203,77,14,160,260,90,98,92,40,53,31,30,195,391,93,120,169,46,286,120,277,539,232,41,126,175,53,25,6,46,82,39,21,70,135,23,26,28,0,0,0,0,10,18,1,1,4,4,42,10,18,49,15,0,0,0,0,7,6,24,52,23,2,40,61,30,18,21,134,260,127,86,751,1455,405,335,520,214,1070,352,967,2225,746,75,536,565,208,92,32,144,258,125,28,294,594,126,139,163,18,21,13,11,98,218,54,41,78,35,174,87,111,348,164,6,40,50,20,38,14,58,170,91,10,116,214,68,58,88,25,102,38,13,152,292,89,99,133,35,251,124,201,547,196,22,138,165,62,5,3,23,39,25,9,41,60,38,25,27,9,33,11,1,67,142,46,26,57,16,101,65,78,262,108,0,17,29,27,29,11,94,153,62,7,111,208,54,67,67,30,31,17,18,159,248,55,60,117,51,288,85,168,429,159,16,86,106,38,12,4,44,67,20,7,40,108,11,28,32,1,4,2,1,18,51,19,15,28,6,41,22,38,88,31,2,11,15,3,9,2,16,28,7,1,29,46,9,7,15,7,10,6,6,33,71,16,20,39,10,64,25,48,105,43,4,28,33,7,7,0,6,19,1,1,14,21,3,3,5,0,0,0,0,8,15,1,2,4,3,12,13,14,34,16,0,0,0,0,5,4,13,34,16,3,23,51,16,13,14,103,90,70,45,357,636,245,200,281,71,579,202,556,1129,410,75,250,292,106,22,9,63,122,78,13,150,219,41,50,62,14,18,7,5,84,147,31,28,31,35,151,61,129,224,80,8,30,48,11,44,16,62,156,61,13,134,157,56,55,75,53,96,112,44,279,526,193,158,261,63,389,216,399,796,364,44,230,340,134,8,7,41,64,67,10,56,140,42,33,47,37,66,45,18,205,385,128,82,173,62,464,196,301,666,255,12,66,82,78,58,30,154,346,215,36,244,550,138,137,173,37,78,48,34,285,567,116,136,208,68,459,173,360,825,275,33,163,212,66,29,7,60,103,54,9,93,197,32,44,50,0,0,0,0,1,2,0,0,0,0,7,4,1,7,5,0,0,0,0,3,1,6,14,14,0,9,26,12,4,13,52,81,42,32,236,506,178,115,192,124,445,155,329,669,248,36,127,196,105,21,14,53,198,63,9,118,200,52,55,74,3,5,6,1,22,52,16,21,24,4,46,12,30,71,35,2,30,26,13,0,0,0,0,0,0,0,0,0,0,0,3,12,10,1,53,90,30,32,37,13,95,29,53,152,58,0,10,25,10,13,7,35,78,32,5,53,107,45,32,39,18,27,10,9,88,134,54,40,78,27,149,51,113,309,114,12,58,75,24,7,3,17,27,13,3,35,68,10,16,18,0,0,0,0,1,2,0,0,0,0,2,0,0,5,4,0,0,0,0,0,0,3,5,3,0,5,16,3,2,9,54,66,57,36,286,525,141,90,175,51,424,146,352,711,236,22,145,202,68,17,11,47,100,46,4,78,188,31,49,57,7,10,4,3,29,80,16,12,30,13,65,47,46,138,55,0,10,19,13,12,7,57,73,36,5,58,90,37,26,40]
private def words : Array Nat := #[
0x0,
0x0,
0x0,
0x0,
0x0,
0x71,
0x0,
0x0,
0x0,
0x3647b,
0xd08c5d61eaee4f9,
0x9e,
0x6507b1e,
0x52fb2e2bad43f57,
0x9e,
0x0,
0x0,
0x0,
0x0,
0x39,
0x3a,
0x365c6eedc5d7ae31e,
0x17ecb0b5fbeae344dba,
0x8571,
0x9a95,
0x9ce13cdb71,
0x603c15fc87abcdb,
0xbaea,
0x9e,
0x71,
0x18cd672cc1,
0xad7f9cf6ad3968c739f7595bafedb7d03acc1,
0x2718ad3491,
0x3b1f0c62beac,
0x60b3a50960d51cab6562839673c3de7547a025854d5dcabda06342bd0606fb79ab897651cb1f3,
0x18c081cd5cb3b430d3e3fae11ea51952e8b08e54c81dfcaa81630d46141760890d94a0bb2a0c5d954afa106041e62820b6e4f31058062badcb9027247cece3691acfe562627520,
0x899665e7280aa03cf9749e3f51754c9cfc753707fcafade6fd9af0d4116,
0x18a50b3e4d1688f8559a28f39a451346487d5df32a126849654,
0x1eaff425e2f8344f7864e4ef57863156e9eed0c0a760c58906025ebf5710e5a7be57121ac094c054c68519051bf9654,
0x8ace7a727613d79a6846,
0x10d9cfe0f93b7bd72efa9183e8f269cc6bdfd5e0ad3fe4097d5e4007917b45d7111d8bedbd5d8de430010ac8f46a2d1fabb00a8e1e59ad,
0xf2b1e41339ed13b39ed0c08988a7e08ba5a73e3cb9a54856879654,
0x1a7329b7ea91df266ad696ac781298d070ffba934c09134710ce6942693879654,
0x19cd139482b72fd5dab684d3f7f5b5c34202a694188449b2a694675952ab5eaed593425031c18919ab404df3754f5e5efb50c1813594220b1356deb7a8d3cff2d87aba304f2ca9e8230e043ebd5dab09e5d67c4b6218c3564345c978dacd7cef0e38203c87b5ce499dc9942c31,
0x1375b98de0a663d5dadec27043c965c88188a6b4e1a43711e48136878ac783110f0b7ef0c6948deb9e35692a61ff879654,
0x138e3dada8e,
0x15ed648ab3c43271751be113938b8b22cfd0b57e0c7c78ce7d67c3e63854f75cc1a8529654,
0x49272743617c787fadf0be1cb6af97d6e11f0688456272c8bb524b2bb38ea26d317d1743673d7392,
0x9dcd0c954e7fc673fc5476af8b4fd39fe63af0355e4ee6,
0x1395955a1,
0x0,
0x57bf5768340d,
0xa1eae79fd0518587daef97d921eaac,
0xa6f8d345e,
0x81d654,
0x7ca3778edeaff9d19af55a075923a38ec1,
0xf7e0058f7ea6a24ed591f02e16d591f2e8162bc0c00bd583f283f281da5140b25,
0x28ab5eb71cac,
0x5d503acc1,
0xa1d0bd5de903ac96,
0xdb1b7a5,
0x2cc1,
0x0,
0x3e3e547bc1,
0x6b392b06678ddf6e377ed904c759f8a8f6a5,
0x775b4b196a5941eeb3977282a5d8f7a5d883f6f16fe9e89c1,
0xa10535d647b,
0x81be567fdc2c25dced,
0x184252d9df770db79e418a,
0x14b21bd904d89,
0x1acdcf481f04f6974a3c4dcd772ee637110406f9af1331fdc1ee4dc2d0cd7cdb5f3eaaf9f85c3d5cd93203d9d67debd5dc9f3b41ec1366,
0xf577cb0d05d9f1d83dd86cd9e89c1,
0x3b28b1d5ab07b511531a1d8c2d5ab269ed0d984b538aa8ca4aff07b89c1,
0x1948c82accd76c65912a31807ab26bd1d795ab61b5c3e9468c4d8b3a7651a3b9f9f13a51ec0198a3c9e3240e46f5846fee52c3759078636560,
0x1baa882072ab37fbb59fee46f0fa6fb32b2b6b2073a,
0x243,
0xdd9aeb99e,
0x81c6959ba0a36f139e,
0x0,
0x19a08062b391cac,
0x2c3a,
0x169e5916c690b13744d,
0x9b248369987bfc49cbf92669e3cfe19fee3dc34828c2d75e1f96711ec6c659d9d6,
0xeed038e7153376e5656,
0x14ae6bc4d4,
0x101de052c2cf79a342ceed6,
0x60c2de886026e896d67a96c2e833455b8bb59f0b7a8afa9045ba9596dcf207,
0xa2a0cdb1692cd5d5a7389,
0x81d984b7a7b835656,
0xacf2d96f2d96f9afbc3ca571,
0x52f12ec101f076bce277cbbb5d76778a00a84f1a9342efd7d2e79ce2,
0x32b45524a2dcd68b85b8b655f2e563da82de2b4326a681a16d8945c0ba8b796fe5be16e882da07e03fb2a45b0952ae,
0x1644b0a7b3523d77156b89614fb0e82cd12c132698ecf0e25d78e54,
0x37755cae6eb701cb8603508e1e,
0x128334d147032a1294275367311e657f3106545970bc50110cdf0bc0b9103819092f683b20c9002bd395ef0b97ba5b9064cdd7bc2eb5a1e1940f85ef0bd98f8070b9bb1965e379c2e6ece392809057cbde17057cbdf12ad91bb51108574370bf460af97aa2ddd0ae8652beb376d197103b6029c42ed90e8c85052ad4ddd96cb0e66d4ab580fe6eec9a3013765ce58ef9bb68d03e8cabad510d11a3d6b46135a819375b952ac503443b666cb94b76d44071511038955bc40fcb5de58a269dbd81ed24ddc7b76e621cd74942c0b8f70d8e86bf1c9ec1,
0x5db937fdde95fc5bfa9bfeef777ddf25c13b7e39580e76ced9e4249bc32a254025301376d860e37c1fafe1232bfafe120c48ca93426278843b7fd7e5404aa4d30c105409110932553c8426c81010e455408eee0bcd3cc26608ed88c07900f270e273fbb734f88cd4e7f34fe0608de0a89403e2645cf5181fa3bcd3cc7026c07c046ce4448e952350c9478c35bdc82e739a413e08dc4b760d6af37ffcf0df106b5693cbd060b0eaca84a470948f01e03c3bf06e1fff0e9515c3edbd4f126ee2c3f86f880ffcf908dcc7cf1e281fdd2a8108aa8030fe540fea8d20203dfbd191587efebdb9cd22af46c1a80ac4377621a3dfa4c1a07f02809824dc0cb52c2cace3e79dbf77b0cac10c4d0aa84ae0a44511a82ac2289b289b011bf12030ea38b06269497f9bb5ae01548e96ff2b48c82af2f90d682a76f2bcae9ffd77707d7c7bb752e1e9c801430d544a2cad3a8b60c12e1ec1,
0x244410c64a193ee41b078d80680e9c80f301ccbcad25cee1fb444195a5a410220864ce55880fa47948eec36051823df224ca01007bfbb98921a64363df2a278867e0efc1d20950ff8adbfdb2dd409f2c30476ae,
0x1039f4dd9f76d9bb50ddb011f2c048af19a0203ae572b97e780e7339cb0906834676587f146ebe4074af186d948f8b934701f60178fceed93c3c32e7915cf39f2b39e0dbb48e5573ce74e06e48b616d2047ab7d2c351bfcd5f92a05b86f2c4ae,
0x277de6979c9bad31367eedab465eb7cbb673c5033081be010184887226c884a07e3a6f95a9c598905ef957800b02ac374397be201b1bfed1f110d42e1e352f220573212a78be2504907b904944cf98ee2346948ed03b18efa3b0b90881e56c39137e35b86973d28e60e8786,
0x27bd2e86866ce78c401f84bb447120c7fe244017d46d776c176ef40ef44387eb67e7e91756f4ede2bc18f1c1b1,
0x4872a14842a642a672c15308427288422677ff4b7ea08a9c1b950b1829fb6fda2e0aaeb2e0bc11778c8f97e0351d9429e84fefd77078ca6f83e4d01e705cf382f527d84423ce0bec679c172e0ab2c733b9c7758fff677aed8fc78aedc46a8e0e3820a9091fd6d1c1b6c5ec7898d05210841d1c677eb7b1a0307436e084411d6d6351df190846f608db0323f139804608dbeb600dbeb671464544248c27caa247c12e7807e8552186d85217fbe01fae4fb086001b7e5d6c6da47393ecb9e102a0bc644121054882f18f78671ef9280be20488c12e7f009f1c1cf7e4fc4b9f823dfb9f2eb73ecf2b8790a1b6126123f15d61ff5b8f7c81036fe8c1373804ebebadb8c8c070b26b17eb0bf0919778ae8f7b54ba2bab5c63234ac6be7d246d1cb9ecd46cc2545603c562a6381eb7eb2310d541e5f581891e5b21c0ed01705315b379aea3781f92551b537d9d66dee7dba7a6dd3aa827fef53d6f350a1605af7f1c9ec1,
0x2b8200d9c38080f81f27514dd3389f06f3fdc2bc704bb6308004e0b8ce09100837c0fc80c0c2136f02739c277838ffd9c171372d8abf9c139d92fe28df8e4bf8f8d875e4e24683fe75f97baf7e3ca3dfcaec9d9a63f0af1f189f03b2fc7c08c1fa,
0x11b8353c7d4d28f13510abcb2639b56187969d35f470a8878aaf0e1c33bfa79aaa9a39c1cb92f09952f4f85805540c04f189f443ea81304092a2692a81255e08407aa92a9126bc7630b69cb4b472c3faf7502dc40988b4b511428f1520909924efa2a71e3e206510b2f37ec4340189de3870d8d6864d3977afda38f4135489f5f810e968bd9818730bf022e04079f75022d78a822ee0848b974abc60dc5502ef8b5555e22f85cd01442a9176b7e3c203b3013301107aaf4f1ae6cffc6b622fd638aed7f2adafe104bebc4b3e747422fdc095098f97ebef889b19d5d1867459ff113ddb5e34f988a1a7c334f76acc155058ddda1f5a9a548c14f65534719741b,
0x3f399ecb5d22e22e5d99dddf1117fc971ca88221c4ce0d0045ff25c127006b9848bd9445cbbc6a08bd47e356f50b9044facaeef122080af0d58cc78842e22da4f612a54da885c44600c122f1c115e3824b65f001b851501e4b0a038498b178210a88407c239c984972e782a2a08a8b1972e7835c82a8c2910095c5cb9d72960a1f442238d8d3b38e3c19cc2473a3dc81b3e70f0abbd0d71170d7b01ae40e00c3fa65438ecbb19c38ecb8045d01e1c80f53b38351c070b60407b2b67c1740738e039c6c2a3a84ec080f83c3c1705704078b78351017571770708d836330c0fdd0300b6c1801e0c7c3026f8f642654d04e6bf51e51363dece093704461955ab2c7b82039885b80f9416f03031995cba9ac19280f24b999dca2d75175d992e525a40155c8f705764d8f5d25b2fe654b029174d54092524316938b93a20c881ef513b058099999345ed726b35a71729172e4957bce38d848ea8074e30bfb2322fce16d6c792ea9517b7185e0e815d9de05f01f225cce09c2aef192da2f6935585247445a471fa7bfdb7fada1727255ef63f8f86a9cea80d501c383bff03c19bf5170c0eb7e00ae7cfed562d8b45f8fd7627fb32462230,
0x247a091d23cfb48c24ade87d10305db0adc9a602aa88247381501fc4c1310ae2e7f92d4d1310f12c9801a1b1937c49a81668049a2ec112aea1340056a382ea9835db196603ff45db9a0259de5b1f11ceaa07c3dfcb6300b39de2120271e4c3d967390079af7c6c7bd93947bd90073d20395d400a9d3bbca9f38d3827f5f6e012e30f432eaef49361a71ad44bf11338,
0x3a3a2ece12ee5b7c4b6bbb24eb6d7b566301f9d1340e606c1,
0x1fdf43706036b6ab2c599cabbee66cc5e03866cdb7762fb413b6f80fe2c5ccd84b880fb3d35962ae06aebc4aaee684012f7c5bb6b786ffb445c8f3ca0c266716b8c8f6b7086ef85dadf6a03e47f87d7e7843adaf6eda7171703147935dde5d130a7aec47451e7567d359628d4f5f3aadee90d728eb39ccafb15cfe4891528b80c1,
0x34bfdfa9718a74c5137ea06a8ecee5d831ef866a888351f6aa6c76284977c409d60d2383fce73d391b02759d4c677476feb17384dcca444debbc4eb097f076bd3e17041abafdce62d4709377124afdb76fd2412a380dbbd247762f47b4e9e53fe966bb768eea501dadf23dddfd18b7fb840fc076b752da09b1c34065d9232c2e91cbe3df0bb1cedf7e974a3f48759d783a26f8955bb699384967d93ceb967e8555fb5959226b8062ec1,
0xa0ab2fc54933b5b49901c6e48b46e51ffef50270b9363f1008afd25ccfc114bfb63ca73946fc7abd6fc825f9aa1546e8dca774dadf49c978ae,
0x7e008e70bf00,
0x23b1c0009cc1,
0xa4006bbb3e6c70d739b1c6baa09f86c5,
0xaa1af25b6402ae03c9242fba800165a84d943d1a3c62cdb8b753c923c2979b716ea1ed6a800c1,
0x45b162a7c2d8b31637f9cff10a45acd15d2d407e46,
0xc4b5,
0x68bb779a0f283b4e776e59f8f07d1cd3d7ed8f79a0ed9b3e1ae2d35a37d5437d08f7a0edad4091,
0x7ac045b904d523734414b5d75233f70a9f467eebcb2e113506bc87394678bbcdbc3f070d7d05197503b3d1481c2f4233d18d9fe0e1af790d7411d5508ec783d2d58a075b,
0x3d5ba01ef404b50002ae0fe647955a806d09e896,
0x1c4ed6d58f161a7779142db6bb62834dafa3c56fc054,
0x90b5e2d0b1983b20705e2fa07f5d1d196a356c1af2d8d2d0281c3ddd56a054,
0xe6b3ff742ddafbb44c31e29,
0x13105f3da1e014529638045b4cfd4fc94e6a5451cc5b43,
0x16625186686b9eea73a28e72c61e8fbb29,
0x1a1fd60643fb769bacca,
0x11ef027c34850900e145aacd69e9cc7d1f473561cd4b61a53eb4b65ec576561897d5d4035007259c8bd8922916bd7cb769589644f895b7e44f37761d5aedae7b0f76cedd8612faf4aa3292b12e28817a25a87d66ec1b44f9cf956ec7dbb7d13e64e7995af80a942573d15875cff5b77dc44fd29bb82c89eb9fbb28a434a2e7ee34ca145ce6994ee297f2c69887e1aa089e05f8a85364ee520b9cc59cb03e13a598025b9e,
0x377fcedc0616dc72ddbb5bb5cf6ec0528f13673f71c376b9fb80816e765ceb9ce0c86c02c3c4dd2a96780187173a0169cf6ec62940060150e58626e5395cab1b38b306ced4c03dd628c994921803239955cf39d9f2a26ddc4d3bc0d9eb9f6ed9d80033bcaa77feffa0180705953d538065ae02c72db3c0715cea0a690b4e6725b5808a5cf4cd9cb5ed9ee21efdb3db3d35b3c3df9ce76e99f9cee519f551ac6ee4d6139f1b949681e37284d9ced9f0339b50b351bb8e70326da8738132e0604739360250a4c7113782f3526ce72d020214f93739be64d80cd4adf1a9ce84dbccb7548a2ca16e84d40a532,
0x6b57759460010132d06558ad49b6efca5feaa5e1e140a30056b9c01d7fdd76f2d7326cef53b6004fd5738c284d32f2a26a1f7429,
0x2f1f1f00017630e785a0673ad74a4df8f652c25adad3c30adeb5924193d06c7addb91bae5f1fbb436778914f1b21628044fc753dd9f7429,
0x2d78ad1ae7d8d73cc43185f7d3730bee60a18424a1602ec5722a2be89bb6eadc5f0e0d4b39f01163316bf88bb20781b67c8e39f81c1c444e782716072ed129c9c5285984e700fe560696959bfad7fdb75aadb3363999fd5dfc9e67ff3ad43e29,
0x4f29678a50d6bc79acb07b5bb3d93ec9ab576d6d125b27b0d6a51f9c715111510c9ce36f62a12922ef4a2ec09e89d1c129,
0xf1429816e72cac309d4e09c89b96e73467cd95d9f20254fa07d2dee59665f3ecdd93f963dc14cf97936cb001a023f1b010a91689f8fcbe6087d7b07cd9116c6df289800ddacddad3359b8090dd24fd2ba752c93e0b59020a3493e0af249fa2daf3bb03029a1078766d8d5917ff53b1b7ca27e47dc6d1338f631189de2a7e8b03df06a7ca7a261ef09fc160bc293ed0387d1eb19591342de7cf73656c0c6fa2472c0ad9ee30a68f4e889ac7c112b0c3e60847873a1e8212c811e589847737e7866020fe5e4eed8bcbb80eb2dc1489eae7fd73dee5ff5da617cb5f9388ff3de23fe77c47f9eec0b5f533a63710b50f623135626ffda1e760f72182430f908e8996b2d789f876144e4903deb14020de09f4be6ed129,
0x24b8a8e6b5b04d724c935337899d0cd1552e4dd8aee84c8e73ce4f8ee93132642a78623679cb1b7961a358460ae7352e3de04bdfac7e4c15de145902b02b0ae07259786531328e1857d6e794b7cc973ef186dcf5e5fa73d6,
0x2635026d059866fdeb4140202a0524304de8edf9843f1e9e8edfdf740105bd3bfc45e0a50260dd2bc15ec097d5ba7e94e04d6eb5b117aa03d3936b5a826c946137d507a728552166b4156dc9ffc15f0b02b5eea1216ba16acc12ac344c56f03d58096b6dd63a59bf54f5d16045f9312197cadb8b09298a1218837f4d6e6dca8dde0ae3a1f7687651534f4346506ee4d7ce4d9ce0de86e5b37e4b7cfddfcba39ce70f7c9a55152b7a2b59e,
0x213d012b509c60981462989c27c9a304e27a1db00f2fbc0c8b94e4dc502d67a7d8f22613057a82cfbe4d640cc9e7a38c087273c2145f39517e4e4e7a055a43c6193d39f273eca140f7b1219340c871ef96e3cf48da3195902d55903304e8281af9d605aa3409d2046f1566b7c3c78573dadf8c0ae77199d946ecf67c5196aa3078809c7e2d6fcb81d8c35af8b67182573f660593f5ace711c626f644701498d3b28d15ec94ca113d02130599943cb04115501d99989a482acda2238f01544a4f0444c45608a65838ca40d822f1b1c4e452ffc124f4882817ffa9121e8648288a1920ae2274720f6c6926749912f956829c73c4c556039664009a624cad8ea89b544c4df638ca95a795a78e36771e3c91768c858d8e0a8dd98a84ad501c6d19e48ba85ae50096ba0015d748c45f639f6cc1379d8e7db304aeb9c7159f799c45f936e917c69ce3275e2be2d6f48d9983b10e071d3bec21376d0f1ce2a1aecd0d3b7ce6400eeb67c80f4d9d6b2908ae0f65bb18249aa3401059e,
0xe99620ede2fe4e2b998cbcb546b2e4c6408472a44e07b82b8df2721ab6340b8bf5ac486158c5998d2aa2a53c8aac27a4c7ef2ca89994f588caccc3d9e854c2a7ab27a9e867478923b3d23f866b226f91319ba32d4fdebce013fc6bb58977e1f6f222df2799ac2b5e05333928e8fe1d4775977117e5a145b047b115e33b3e7ac823a36f3758e80d99c205471,
0x24382a27899c020b63d6ec7980b1ed1c9,
0x19be179edaa270e63dadaa202da3a53745c188659a2e0c432cd11d00045af89b3bae7ed1d2267533f385e7d816f6d69a66e133adad80d5ea176ec02c1abcfc04f44f4c9,
0x1d44ed177f9f4879133aff76a788dc4fa7fe723789e1674c5fefa7c4d3584762da08ec509f470d0be182785f87fdbef84dd3cf33bc2ce80,
0x1275bf13a2ea3f844e7bdffe7384cd9fb1d8936138ef417729,
0x1e9c0327dc9e063393ce2cc2461ee0eb55676fed65622e0f74b5393398e40ff4b0185fc951efe4ac48f2c01f8b1fcc7de38d39,
0xe73984d9bb873acb56e8ae30e73cecf95cdd5429,
0x2b78fa7a28d4b0f374f114a05b5201878b6b41452a81a1f076d6b55642c1b317d0db5be2d47b65dd9adb6b7c317f2ac7c7bbe35b8a81e516feed61e0aeabc0cf6863da1f710bb8c940c5bc2acde40aefcfe5767cc787bcf3e003583731e3c1eeb52b65ec2adadf2059bbea1659aa7ee77f717971ad975945c129,
0x81a20916097ee317ba4ce3984bab50a293407c427a9fa0050eb7947b76b33490f4b234e776fe491a79b827187a8bbb18259825fc4799ba9fbb7f39f72378f88e7dc7c3d2485d0dad848f1f2d7a216676718a1cbcb5e7a40f64ada30b0b14e8f8c56c614e8e56f18a15b0303bc969a8d4e1e3e70a1f3fc0e6b0256f031ae06cc51f2d6c5815c5a7b2a0af953d63d2d25a3365d827ddd684e8dfaed95af887b45d992c3ddd6ec798c55f1561642feb8d541a097f11a0973c96d6c1c6a871db75a33b6eb96c1c65af07357cce6af2d3ae4055fd8b84b867d1f0f7747e9b99c25c83a3e09e041ae30d46177290df0faa739cb0c428f2960,
0xad0219ae7947907cf4e7bc2cb57166357c8f1ce72b07960e4b3dde1c09d9b855ee4f84f41c6b59f01a99fe1b39366e057f74568a2c0789f2a78ae5be1339fb7c1aac8afac0cff058e67d15fabf03557e62c129,
0x1cfe39c1e7a86856b53dde00f2c62,
0x42a140a12daed539cf752d5e82425eadda9b1cc06ad0a6df1ab478b0706e7aa6f33cf1bbe171e0333dbb02739e6a09ea3d6078c8f1eafcad486b2501e276fa80f1a1f95a8648105a817c42486802935d8cdc5137f2f48afcf482b2953d02815eb3d0102a7a79a04715e708573d4aad315847416be9680f2945802d70c8c2d7d2d05361eea6c78cddbb336e235ccf6ee794dd88d4cdb8cb5bb86992d4506f869d7f2c32651030350bd89d9ef819c0c0b7afa7a2efc3dfaba89a91acd681,
0xd48502981cd04fbe7c855ac120521eb764d82207dc1eb86b30d131df6a73e48f83f4c2d06ae1ef3cc6fccb765de85dfa58e33d3187e56bd52c2d33a960e7f33902b88cea9e9ce7bf9d63813efa082a0442dadc043b7079c8f0cc25af8f0748c6bc1c6a81fcd47bf2c584ec584e045d9ae47351cfc60ba9dbbb43e56a20aaeef6ac8fc46a056abb7048ff2506487ce86a2a7caa91b525207c0ad9f03535507c00526c1687cb14731ccc9af50d4c9f821ce04c5ec5d692c2e59d8586014d7f7fe6b356a74f2dd9c7316a0f3c5d183d35057b72967bbb55dd3b74e7334b023ce2f511fd6b2c46e7bf9e0478b5dc70deccb3fd8154d9a3d947ce7bd752cf84d376a57cb378f6ac91a9755fadf02c6fcf2968bdd01f9ce8bcdfd6ba1f5e15ffaa498bd5ea7a8b7e26e11f5b177a93f4b54c9,
0x25a4b7a964102b589023577aa2f72d501438add58165f98f1cfc7f07a4bd18cf1cfe1abac7ead19d6c67bd576b9fe07d21f82d87e7e7947a8b1180855c4f38edd752cd1c129,
0x1b86993b89ba515800910f4507af85a04e40b894995cf5acb70709ee2d7119c7ce3e8993c674a45c06f5e37cf81fbaeed504117e3a35bb8f842b3f4f41b,
0x4065244f1c437cc58b59ccd5d15f3d09d6772168dbd37767b212e12e70bdfa589d57529ab80d584eb3b3d9db38101d3b4287a8522f06f539ad643d0b04e5795e33f23ce3ec7b2a5a96ec21aa34acfaf0d7feecd4c9,
0x39499f11836c04b82684a687de39fed60416e8b55,
0x6094f5558ff8b4dd84a7aaad7c7c463a1cd0c9d7ef3cbecbac29,
0xf77ace2a4e91d23fdb5a580477d7e3,
0x500221d681944329623f2142ea5cb5c4808929,
0x1942221fede98f228cd9dbba9358b2a39289b6466ceda5537dbb952b2832220c76d2ac9cb76f4a728964d72a6514419ca517623c52e9503623c269e65767ec479d9fcc014e783bad767e83ffd9f80cc4e783b88cc666d9df0b8ce17336cef27bbfe17ccf3431ca19a6f2c820bfddfe6737678a103e1798ec9ab26aab922786d6d7af84d86b17501ca72,
0x191ee9cbb97769a8a76faa98c6edeeaedf5394cb682380478dd4b8ddcba5e37c8e809b8044cb28eb9da1dbc8fc728ca7f4a977077e3732da38880be0880975a3ff3e54300be6172ef62c0313547f3e50303bf09bb30e4cec0d1ca0ba5ae0ee76c8d88e916b996160ef75bab47f0691348da02378580f0889364768fcc7cc7b426872056d8ba8714756b0c1eef28ec3a36051cfdf759770e2ec76056f0e08e2688903280c44caed91bb76d1a8c7a975f5d7c9a7efea5d7c3aede76c9b1c239555,
0x373caff0f2be0ef41e4d3276760775ce76c9bedf53b61d45fac93f9465e0e37d2d27e9134cbd27fd502278e7cf3a5a6b93713c734,
0x7b70122c634683063c1b83731c448bf20120e0d871a74d72f722da24f2f23964595b691cfc37125095801,
0x142d4d2d6528cb769994a1101b20672776d9e3845a5d5b388dd5b387b834c7f779ceced2c8063d4a6802e5cc7acc78e26c7008c7ba88b92559348a11b268951c2282f728eccef5d62dc0be3a3d0101bac7207bd8d0174f87a7bd8d01726126e02e599b2937cc9c0ef6ccc300e6639f86dcd2a1b73ba9354ba6eea79f09b61dece9fa736f7bf807aacaabbbbe29,
0x128fe19a3d2e44a3fef7428b7247e68cb5c08929,
0x126d095a727e065350625903c4d3a38e4a02023c0331f3c3368e312cf07bed0c38e833ca10521008085306e5527b4602853ee672652f3f7bbbf6493f93a62d781e077572935cbc996bc0eab26c1583c889d15387e7dd7086dd56453a3cb55c0c117e7f86861a3e1cd1f3cb47cb5f5b6a888c4d748fd9e1bc32eee4b5f67e4cba23e3adfd38684dece63e844b58dbaf76861c7870d379fb38db6cf85de79f7fe1b57c3c2b411cf78e7f01e667bbd8a430,
0x643aeb71de121d137ea98c6d75b1979f4e198759d0a679e29e4c3b3cc4cbf855e714e86047fab4d2e23b63e29,
0x20da909134a8678837e0939349392718f6004938c700fe249e9c049a0d8c2a208123f3e0927760de02a5adf63955eecf24f1c5d8e767a0aa3126c155609b5563c555826c9134d5001f1e100978268e2131da0c7c1c9fb605218f1d6084c7d8f9368a44d1d1d31c3a870be2e3d624f08e18feef68f52175557cfb3191d55fe5d80e4182fd55fed83c00b973efd9c58bcf6557aabec357d8f9e81fb7b2cf093243177007291356a626bc1b,
0x38e5ccbd57dc989be5f8f1ec816844056845cbec8125416a8ab54592ecad5d34a2de68293e793a0e5fe7f88934c6001fa4042c00a02003c007b2900a3106048b530e3d8ec100130d03aa921c763d89bd5a0701df572a43d00e18235c1c31a1708bf2661224917d04239fe4da177841a5f09f722e428227ef4b8c797821b018f2f04379782bbf3f810c41f676cf5cbee408803d7dc8127c258ffda84d05b11de72c41c7e3c757cb63f90defd6d6cdeb1b515d84d947934198aec6f466c04ee5de72ec1080e3aa220c87b8cded871894a9a34961b04b547892fae116c6252a5e129570d8daad1a49e24a48668703c51ea9c6c5af354e39198fd1cc75ae076d668fa39f7c9c97ad55bb0c751f1ff92fa39118fac43cb20f7220f2d741c065308fd38,
0x1472d722f23c6bec6e08b71d526e479872adc00b55a71101121908356f00dc0775ff03d90487beda4a620f87af9cf0913d01e220e3227a404a9b8a828bbbe3a9a3860648532e78e918f7910372f79ce65bbbeb5ca5ff6c4b722214f6982e79dcffbf2d689ae630dc4d50e,
0x1d6b552e21e75f3563e936aa5f932d78e8929,
0xc471fa4b266f63f49641b85da3c1bec7f6ec40ee5986336020eea6eb242dda1bfb06535c08c41ab385ac80bd0dd8ac4719880bc0badb4671f5b6296689a78acb15d25996d7a66cb29ae75adffadfd4089e6b63e29,
0x3dbaaa3a6bc928b9cbe18c4edc54a3c18ca4945ce1c7e0e35228ea549fc3615ade7ef6296ba6b9931747c28172ffdbf62c968ba951bd2269bbeb71385c2b4397fadf505bceb23852c9f501c26bb5627e3e6b63e29,
0x8989d6c7a583bf5bef08ab1f9c7828beb6e10317ede49f34f737c8eceff263133f0b7f85879c9f53e29,
0xc1ee7a39ac4f1623,
0x3adac,
0xd8bcf52545e0eacfa9727fc55afabf8b35eb634e23479ac,
0x22d6c6387aa48149a35b18ec1d5731cab9aa94926b6834b5a36b5c59abf5696967ebc968be55e0bc93a0d17cabd65a97b,
0x5657a4579678762020f6435976,
0xc4b5a97,
0x614bd6ba341e5092da5d4bf2f676b927bcdd7baff3416b22d1bd233f73d6e6cf7ed5f2f431bd78089,
0x1a0caaf0606844b5e0e55eb34c25ae0028ebf4644c3f2c0a3913002f6bad759dbf2052135198405567d63b705ed98cf7a,
0x20d0d385174497d188fc5176,
0x4f1bb25927ddde92f7ac93e222878050b02d8b5978089,
0x10a45076eeed8850fc1bdba264b200,
0x0,
0x0,
0x0,
0x0,
0xde,
0xb1,
0x0,
0x0,
0x0,
0x0,
0x9f71ae69ff8c5d7cb0d61e,
0xbe,
0x4409ed1c9,
0x275e45fb34cfad8dd92d7b11e,
0xbcb1,
0x0,
0x0,
0x0,
0x0,
0x727c6ba560b,
0x0,
0xaed12b2d4e7ab0d0d3402d9b5ac5e5cfbddcf2f5c7151e29,
0x1879d41683649637bb1e71,
0x1a1f3429,
0x0,
0x3bfcb6892c7d71,
0xeff05f0d8a439b3388f207129,
0xa973e29,
0x3429,
0x29,
0x1b1e4cfe8a03093a087b87ff7c4736795be04870b91bfcd62bf8afc47120f5c6493dfda4a0b03639b29,
0x2bc9ba4bb7e3dfad34162dfef1672887a67e116d8267529a1626a67b0f05a9573545b4cea5f5d1d10b731eb39c1775d1c7dd12ade525e5ab45c54a6b648b9b29,
0x514b3e6e8b898ab3457add53ba87a4f4e4a77fad157713f242cdd64aac47c6f920b5ef7607429,
0x106246ef0b65a27cf1346ddd33ef905e3bfd84cbd01fd03e29,
0x57ae968f6ecf2bd868775d5d6ef2135dbb1cde84d18e1ba1bbd1169300ba79a3189690b863622f4c7d3dae5e8c66ef674e9d39a3ae2db76e9af4bb24335487d491d321a4749bbaf79aa09b608574865c4d6ee21dbd9235c6ed2bd9225c6ee4c96d2a8104a268fa031c1238218c71363ac3beb1f683eb72577c87a685db8aa6b0eedf7d603144281db12dca2a284bb76e44d01e8e98a8674a557030ce17b0e45b771d65a2e3ed11bb22ba63a80fbc2e7c66ef8cd9bbdf73ef717dd3958dbe57f51f60bd1d87ca2b5b0d6a4d51761cec3288571e9a21920c465a6,
0x1e8b43d3765cb8a9f26e425f2a75ce65c2887c6465a9135419548a6c269f1965193570c5e65dc317e0b809881dc9e54036500e1bf712171e705e189ab89acb9a7ae194513418060b82011686c82241e669e2c7991b8908a29049a15d7186db32cb0561b4953ea754e4d32994179453a7560c179649a9c0b900c7c5103e5d99780170da265d5a46405996d502d42da9c0b1682e415646a792ae7cac17b0cad4a2c0a135848eaa023e3f0132cb351545a659962d2aec91caa89f41745a36ec1a27482f4addc167c45e815d1b770c9cff4e0591b4905f426ff3e968d103607f0cfed8b7615085d516ec2580a91b3b615d1884db774445f4376f86ef280545fd3e8f4f4f05e8b8450908d91b486ecc40df21960b62082ec26c91d191ffd1e9e1e2417a319eddecba9f28b9bb91b6fe75cf96cdd8c8cef5577e7399462d7eba03693560,
0x5d89eb85b468bd09bb9963c8b793cf20c79d101880382fb2933b9269f614c89b6eddb2575d9ebe4f190dc9c98cbe8a59429f45493205f27d182f62948da7d1265417b2cde0b4893f5913ebe3e50fb246f8c28734f44cbe905a73e0bd893a5a7920b417d843fff5f6ff771cc14607740,
0x1c4f8e1c200e89f175768c3589f4ddae9ad11b7b114b94e7d88a4ad6f9b961b7c80d140cfcf920dc1776f8b196c7c7d96556f89449cb5bd810596debed9007e65ab7eca189883013e9129fac585aca282146b9dad97ba06108b8afeb2dcdd885c0b5b7e6f41e21dbb8f6e6c49724dd1c9,
0x317c95f3405f273b6bfa1cca2258edcab7c0265962aae24c060d05d5bf1484b816f41f6ec5aa1ced936c8cd9360380edd995cb60b44e6f352972e481956470e8932a305a23d93b044ad722c6afc59419f51628f901b1bb2b25af378b42bf7e6af79986cf72c2de0addc475a05728e4687b065877e9f856ca2b5a15267eb9ffc8228cb9289ae4a1f5a4c25934558f0ba1605c7b9aa1605a0f566921f74c9,
0x391fee2a5f891b63efcfc4a91fa3eb186d9228d3e58e63bdf0c4deb129641b0bd63b07ff3bd5ad86628d31d8fbda67cf3e94b4ae8baa33106b5d6bae23947e8c03d467f6b0f7429,
0x20a0b6bc8e3e4f018c4ef84d24f82461b1ed7278cec11263385cc642e4c23838e238da3e86f193eb01838f404f06218bbc70309218bb93ecf0c5d5dfef5c91c16b8959f6e10446b9d9e081b721b268c32442d182ddb71c209f66de4a334f017b6782cf7017a138bb2482d0309f7e56c7d23255ae7bb88d78f102e35e505ad56b9d058d60b69182c2bc0548e03e4183060ce70a2eca37d39df726e3800a57f53d8e4e69e6ca339ee38463cbe519c8f2b98c114423d7849e12b22e0faf91bc051e7c790492e4537b28291f471a4d8ce94decb104d4290932416d216e2e153e63f55590f7ffa6e657f88719f392e394fb7d844913d3f9c69571e9fe26fbfad47b193483fd911625a6a6fa80abbea4fe67c47a792b8f2f4f74f8548f05c25df67da1f31b0709f6b551,
0x131b2ef106cbfa01aede767f063b3eb7b3b15054dec349fef61e4d9c9e70568d7afd16ce39b68fa46fadaf12a95dad13e91d07c14b54c9f2fbf93d0e245eac37aae8576da3630100f38e0583e6c49fb9fd8f630ac9bdcfd756bcd4a9360b08ea584782dd8a5b707f2b7a91c899e8f493a1bba313e8d1caddd4cd1be8f99172fac6,
0x1c50577e783695f98ccb5f30f48f6187d0e057fe95fdfd3dd7348c43fd821fa4ffd0e05c4d1261a1fb227344b238924af97838706ef20f61d2831cd2e2b7904d515ce1818789187f37871687e49151895424c0c24aad04d20d228e4e24489409a553ec93ae6e5e4d40cefd18b772f5c934255512e6805b26c4502572fe4d73402ddcbe2dfcbeecb98eaa6b6024cf5c20586535b74fa1adabbeb5f8f6ee060a02b29c384d8c235b0a8775afe616a0da40248ed6d838c1240af900badf10a27687a4d7466e6e5340158f180a68b5bfa26262682f01568dbafce8d41d2a89815ec0b606dde1b2c40e1bd380df9c05a003d431b7917036b453e943b66cfe83eaabe9e8d117836b2f5aa846d842e609bd5e9945a604c479e71f3f6b0f74c9,
0xc6d1c22201d88d8d139b1ea405749a6fa347bcd4626f376b9b35b2479a4dccc450922db11ee576524492e0c332c2228c0b9c995726139b62ca45998995c9a4eca872c562d0891b2a02236d727c147b28d02f8f7445bb36a48c2492482d90d6ce3057da60f5c9bd7416e8e601c099cc3c03d8f49526956e70e626ed13572744de18393fcfc8cfe470e6aa2ac861f5505f040630156489b11b9ba3c20d1e11b42314b65d77ca37809c9cfb4ce6d790813c416f9ccf9067d385d71173122f3245d18a5e5c08ba7b9873b3b5becf32445492ebec29f4e11b01b4fb7a62f62564916c5245f3ddb406b16f346b360d6110832fcfa2091ad2a4dbcf378bc64a935f5e079af4b849f67fe6947a61b171c1555550b47d90c2e154e179878c230623d9a8f6a94420b766e24b0f0b93ef507db09a2d01e6ece8fcfe680f4e89202bef5f7f1137610b07d634b5a50451ee12431c3e8baab32c12bf40392b8fa3de4e3dd6e4d85dc9883e626201d6d1734fbfbdc8c5a249f2704f5b36687a49e4e7d8b4859be6d016b0eb7c4fa677e80b4218d03121cd1110c664ab6bc2e7d383a5caa909562cea478e63aaad895c2da2ae6a96d7892aa16d544d9b549ec6f73ef4598f889b4208908445156e47a60415467e5677cc44114abae04cca10442424242d6d56b422e47b14a1ce5707322cdc4e4c05810,
0x6b60b89d39bb0985ba9f65f7471d1c1873e0891c187c91361f588b7d253316fdf1379b54a3d354624de6981250f310cf0ffbcbc1bfaf4b5b0572add3c45926f351a468b88fa0bd97d16fecb2a30b49ae55580932374c8409b05d0d4ec5b19360b466b7082495d9428b61378b982737c293fa647124fd122c068921f0e60549f44a4f49c4632293e8b93e248ec11e26c3e3ec6a8f992b6516a3631b1b2373493d49e39f87d8fc736368267c,
0x13ae6dfaaf2fc1d18ed188955096d046916bd6f6326b16b0f7429,
0x170b4bd0c9178bd183a73e35f7dd729cf2002ceff34050df445a0306e029de5a07f16a779636f633778dd8c1b3806ed96545ea2e5e700cfb22a353dc87967d1b21fc21ba56b88a86fcd85895c0278109b06fcd16b7bfcbeb7e5808658a744df2d8bad01e297b1f666e48ddd7134dd80f0bcc629bb629f6e59e397e5cd733ac76ecf38b5ecddb07e1760f6c99e83fd9a8d017f07f5ecdd96778d833850c914bd74f278508e880a21bbfab16728ed735f367fce3ab6ecfe7d7d05c88fb88eeb118db1f636e38f9780d1c9,
0x922dc913a04f1fcf05b87080d0c13a1880e179a46f443dcc74bc7341a2696c71af31f3af0ab1ec58ef36114e3e6d7bfe7493ece88d91725c8b9275b8d860d5ed8badb97e69f936a23d1eb7f2603105bb9c9c4b97c9bd6d9dfdc22a4868af73730acef937708a1e917c0b58a66f88103d2911a1749705a118d726b81ef37939f7ee8d7175ac5c9900d208f674da52,
0x32f05b12f0e98bcdfa9202f4a241bf883752daf0a445b1a2e21346dde2ab817cd3e9108fade8e4eb0f74c9,
0x68ce4f97a43e239fda588d2a746cb5461629,
0x656726d222cb529,
0xbaba317f477e75298f6d61eee345e0f2d22351ee956b6950f7da4af47be357dad87c3485b77f0742a87fd1cf8d5f43f6d6dcfdf390bbf3b89c16b676,
0x4aa0713572ab89abeabdb6ab82bd8c5b71057f750b621ed882beabad669d94859da590beebb35b70f8aedeecb58857aaf5d76d5740f55f8a0aed6c5b55e5815fc3d16b7bac55f75f15fba72bc7b62b876cbeffa7ff7d3daaac51943a921ac18c85c0e1a5745ddef5f6cf7763b9d0e6b87b5e7e29,
0x273d4ffaaf39a27e39f4a1755fd2833546f4a1607d5fba16819654f6d35d1a282f67a7a777f997f453572cba7d32cb5,
0x163eb59691be7e3e79729,
0xb64cf6305d8c8d8df4b2674171be76b136160c9e2675aa5b36428d25b36b606b76ec194f6ea73fc6addb35d2cd91518666f52d5db3d960cad59a9e8fa3ead483479e8b5d5a36a8ee8e5843e981e466dda6ad7c99bd1f6b7fbd0999e6421ed0387b5e7e29,
0x606a5cc2e0b854f9b3d116e3d1b511b6a7dceaeabeb696be1691b16c0b9055cbeff406cc1d85985bb41cd406ced416bd9467815bb2edbb5ad0c039357c1a355d05bbb1b770af7ad1394679abc1681fe8a0a56daafb103f3e40fdea0b02c8817222efe6177f5545abeaf31ef591f84ff46cbc5de7da340e60b9f7efb09f5de751b2d6582b,
0x14d081ea4bd1f96cedc2f8da4bd8fe4b367cda0b913e40f404b596,
0x14505bd089105cb1b0b50bcb5b48d16c2d3990b8d1baf52d2043b5b2090bbb683626d0bc5666c46eba16296394167e73605c1b,
0x133ff8bc438a0721035a84b9abf1763d4fff6317bd0b15de3b456f4b1deadd88160577c7a58e206add8840eda5a7df17676c9a65,
0x1130074d5d3ce9f74f35a9c7b3e9e29,
0x416afe08e613055543c1f6c23c68fb29,
0x69dcd4c0bd4e1ee88c239eee3e9e29,
0x143ddf8bbbb3e79e29,
0xf2830ec6cb41ac51b41e361baa19872a0d555152c7b4b4abf1e4d57d8ab78e595a11afcab4d9156a47bf5c1dd9fea3e372ca46fb4b495cbd,
0x1362bd57aa29f2240d5a4818296aac9e843057e364f63032709602a834bab27a9464b564e0cacad2ea64f83f301ff0d66c1baba978fe1db1112be3fee54997c7f8c8464e11ee703e739ce32def21bdcfde4ff9118a90d41ec7cc38d,
0xc9ea6c1968da9ca469e43b43a0b3749cf71bf0e9445e52e0e37d2aa847a1fc77c68429,
0x349c789a50e3b796cbbff7765b6e2ae9e42fbbbba7d83a7e2455073a7d8423bb0f60c258d29,
0x69b28a728a46d904898d898db053111ad260c0446a34c04c9a9c1bc820e8a61,
0x187d3668a6f62b82defa60df178ae0d17a60d56ba6a59e29,
0x4356dadbe77e7badb61088d825ce578246853ec51192231b653cb8a36cae1842ad3ff6742897cf0cdc416376b95d87c4b68d83ba372d1570cef20ef95e2b6df6796c56db7cde5e68dc538e06f915771b2f2bb8d460cd3f9e3bd4d4db7a5caf2dc0c5f2f6,
0x89befd438f821dacffb2cd38c854b647882d88d1f7ecc3231b042ae9929,
0x83d987d98507b309520a0c38186683aa89beb0ba2ba7ba7e371bf482834c401fe8d0ec1f44df19360f1edf1c4c6b0b0d48bbd549aab5dcef80ebba6aaa8a126b078fcd0395548f54c9,
0x3251a13c1578aa177a9a9828dfcb808c399ca8bbdfb2996f896f8a955e22349c702e0fd4b51ac205610805708d08c37efc1530fd14fdbf192c32d07792540522e57a2f07e70855c0b69e103ba8ea5a7eddabe4e0b0a960dc6607755b57eef2411367021b9d7d20fb7b52d0eaa3a616eef7d1bb4f9ff271a447551ff062e1d9ecfb60fa401c42430f0c005fcb49744702c4761c2b9054e34aa278,
0xc398e20a7cb3ecee93564988714b71bc44c252d46f12351b616a5a2afc51282d087848842e321cae45be7944bd1b41fcd63a9c9a912fd5d4876a65dfc57efff076a82365af184,
0x1c455152aaca67f61271,
0x1ecc3ed8d61c9c577110398495eb3b541e4e2bb0706f59c9c69d03516b3eddacad4d4b8a9df7f9de75fca9d7ebc18fdff5bed7376308fb8171f649e56bda08d3a61,
0x2fdc57c578a92bfb071278ae49dd234ab2ef60fb8c1f2ac2e1b5e29f60fe218ab2d52ed7ae0ebd2ed7b0c96d495172aa4d2757ec7d8eba2828eba2f08dc6c97896cb4a8d38a87486fd7f76bc5efd4f743525c95698ecf54c9,
0x30f8bc921bf8537f2dadcb8a1b4cc5d93a1ba9bb4b8e6bd4dac9,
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
0x12965ed17d3bd54c36130da44924c361d1c9,
0x5d01eed14a7ea7033c947aa591f81eb66ffbde8b8d52a453e30343,
0x1f1dd09b4cf11644dd11644dccbad129,
0x3e7b57e8bbd40faceb5eca,
0x81295eca3c1f586b252bdcef2be76a0e3d93a4f295ce394eb688c529449e76e972e83ea952b5071c7d29e763ea4e952da5625a95c87d6212d40c2873eb15eed43914383ee88c62b8e31250543d7eaa54a01eac4259eb9e68ccb0ecbeabc3e97aa549e77a5987999ded97bd07d493c457a5712e80d05bfca7af67d3b5ebd12cf0a5c7d4a55756e50fa5ebdbad7f6b9e145682d23cea9b9ed129,
0x1a528bdadfefb656029feb087196056529472b0a974aaab9a5d483d98779814fb194b57bd8ca6a355e5c2990d43529905335496aeaaac0e48861c2a64dbd7e36a2990d405fed54a640c90d515336295737900b6e0899a503292628cbb800856dc52c0a97fabda4fc65eb255177927fdff4c9277a1a281aa9fa40db34579292975b53d09a7d3f4ea6092695d224326186524a52b0f54371bcb73dfdc8ad63f6d34cbca1057947fb946465d4dbb8d54dfcef6107fa521c6ea15bfd2efd664b594b149766396c9eb2df55eca72d97fbbdb5ecfeb6eea5d2036b6eff5528164642c50cb48e1914b2a772ce54ecc85a538ca0f5141ee56529ffd537cce181e83386ab75ffc261ffe9ffda0fa776c02e79cefd29f9de50b6b6029,
0x3cebc9afd27aebd4b932c353c10200133d0f3a4fe7a1fdec9b0fea50fd94987cf39b6e955c0d6b4fe06bb39e99830f6ffcca2886183e396a2f94adf2afeef24c49bd9c1fbb75e00ff1af326c0c7e64aabe494bcf517a28,
0xb2c90d64418b3e1cd6c54c39be9d72148e77da0ec393f1a94ea53bda1f11d408a40b433f4499bbef7d94315e025ab97ef7e67efa7d70f2fa406e5b97d387d6dbe972245e4afadb71202b256,
0x1f1d974d172e1559193f1e5671d8555ca4546a4db99910e52b964fb640e8a0e3123d37bdba77bfec91cbebeacac972e5c13a45c8ad2af212530d2af027d0e09f23ea1e4391ce0a572de8260a57261a57ab96f4130fadcbcd6bbca7aee926d02d95cf538bdf57c02395cb9145db80ef00db5d05654ce565aee85151495149479c1de20fdef2f7e673d3a37527eec4c3d9f99cf4e8d98e062d46c2bad4931776931d82c3db71cce9c9ed129,
0x10303a379269bb1e8f035bd40af2b747a81d1d35ba68af4cfc49d1427a13fb3d156be7b77457ef2f24eb2b4136b78c01fad975db7d5f80f4e05bd,
0x1a3b5ecef1214d1d1a9ecdb39448c2c2da5ba2dee43f6c377d055bc649829616cfd1c5f79056dac9329df9bde8f1bbc49aecd7e8ab3828c6d03862541bcbcbcf0e8ba00c6d83de3e37b6f65327c3392179caf32779f5f21c3ebf601e1ef7490f9be788e8f56f603749bf0fa3e4957983c9524010daec6eacd4f3ab1bf43145f591d346f5bbc54e3ab6f1d4f0f0475e9071fedfdb6f7b822c5e6dc9e3726c71f5e42d67c7cde4bdecbcaf8e3fdafde6ddf69e3684f918f66b077cf60f6b7cfef66d55742bcc540c692d93e14c014add1ebd2838ad9116f9e414311b1bcbb3c1647d3477deccd791bf738c7a6bd1aa7f37dc101bde30bcfb27797bf8c7bb3fcdebdfef3be25bf13f36ff29f0ade29304df7bfa0e207b86c9b8e77a37fdfee0103deae481e84ccbd9d61561ebcc8,
0x99b34ef4cc9bc3684e43e58be37935d6f6c5e4cc4a8548a98c980af299a30379dafb0ae74ab094af74bcf2c9d1b0e5a15a231c39a7df03a331996d27295ecd7e96def440a4fe1988774cc6643968fe7935209a5bf7931f3cd06f5613719636e592f93aa5be757cb3bbcf6792f9f777cf82c6819ed166,
0x161278df7ea01fa53bea40200fd263f7ebbee4df40fe26c9e1547db5920783875b404703dfb0c9f1c067d3a7fa930c74e4cf50239e1f0f4fe185c348527ec09930e968a4e4d6b41a265a2d2e1f7b1ce4efba0ab59795b78a1081df5e95b7b7daa8290ad654e1dba5529fb4d6b94fcdb55d243614b7d1d20bac537ba745e1a010a7127a6b5f3a5b9c756cb729b2fe9d2685f6a92e71f69e41cebe5de597497ca9757c57a2f2b3ebf59a5599b44eb6effd6999addda5681c0a09b7d,
0x5f5f521c99336d05aed091f7ca2a8999adbb28c73f918d94017f48ffd7ce3c1613fe96d53369d83b90e43a9dae0fb735fd9b96e83668671e2a6dfec12ddaa0669f751d929836249c7ca6ce345766c19b4f4ffb7f5ecb67c7db49fcfa1c746d169b77f06d67dfb3f540d3a3dcc38ccdb066f4159ba373f630188c3edabd84a90589b9f62a6c78ef7e5b15de21a315f096f984943c0c5e90ef127251987bd8fb79fcf5b42f0fb92befdef44aa43ca81fe26fcf47f322ef78da17a43ca032866b248c609b7bca28dedeb0b280c628d95ed804878cdeea946b016c09fc10aa507984dee0761490c9debafd95ec63cd9935584f4d24ee91fdeb72eb9debd1b5b9f53d9f6e93d5453d1260e0e0abdd304b649e9fa3f9f7bdec9b4f39fef7555ce327421904bf9c167b47a373d718b90f35f2e49bc9283add8534604dbadd6e9bd5481ee0a24ef1b6a8ea4308aff1d0964acd056e7cf3165c217aa981b4aa441767066277e89466d8adbdf566e1d10488a7272551141441138ef7a33af5df57122a98b6171a305fcf95ff5faed60bd988d8f4f56cacf105260aa5b08ae50c7813d017f7e82f2bd59fe2b5f19c6de0dfe17db3bfb21bebc17b3de3cf9e9e22ab95ebd5c6dd6ca02618b65d9fdee0b05767e8ef6c00a972ab3fc35a6115e3e0bdeec55110c7112de3ec10815c7c40d745c2b14d6c09103b8283bc9bc7a13e132efe052098fda13e0bade2f4247098b414a5bffe32cbfe7d984f65d801b966f223fe70660dafc707b06c,
0x64e894c956c903904a07a409b5a5234f16f092f74a969de36b53f7ded4f985d5224d5ef45729fde8af472c0e4291855bcd3d1192152b233977b19ead2bcd2d5e73fdeff366dec6aa51d1472131548c5543368d915742a63765f6fa456bdd0aa47bdfe7e3bdfe60edbdf8495591bdd8c9a0c6ef3f329d16f6f9ded8df429c84d55e4902927569290ab782bab2af2deeafbdfdb0cfe519fcb79fa6b311c20e31c3b29c6e1dd11168d52530efab876d231a0b57e1da719a44dfc6f77ff246361de2fffeadd3fed7a4b403f73a7f0283fc3b56d1d6f957aa89887114d564b2,
0x70c2f037920c3e28dec0da8e9d7429,
0xb32d4cf46f8178ac9d3d6b2c473f3f3c64f0d23871e1f86e06787ae4e77f94afced264d87d79257bd5fb3f336ed16783,
0x18570f2107e5dff4ebc38641f9900725b5257e807b4a5b445017ffaa58532517c805fe9d08bd266b0ad97a6b6271e52afaa7f868f85b53cbbfef8657e77b2fe0f31f6a7bfb906392f4e3a0cf691a5ebe70e4863f1c9ed129,
0x1bd903b99bdb87e1cca57be5a7ca5dfaddfa57d95ae180cf7429,
0x1b93f6ccdc1d948b4e4a47304c32d56527eea05081dc3659f379bcd14fb2463ef32c70c9ea4fc34a6b73b2c395e,
0x73f90239665f7c6aeccdee97df226e097364fdd0f7429,
0x6cb8035de5652618181069fb29c5a494a58fd96c035b6df5014df45ae8e2041459681d9742f6589f4516a28b0d6069de562aa1589f36fd5be3f68d4b6fb2555413ca5754551a916d4c6a7a855b9de6a7ef4c9,
0x1bc353536f14e0d54b7aea2b9ae146b2ca4bc53ddb666acbae514a3343d1a01b32c6dfcd8b8aff3e8e822c99d97bcfbb7435c552f76e94948a5175b8bbdbafdd6a3d72db503ad2574bc62f0324adad7986eb4b5e75af20da2f75d8bd17badfd463178103fa490458fa49fd41461631741d9ecbfa62ef4ffe3652e4aa7f35ed976966c96fcf96c80a0d4d50b7435252d56fc8f83bf8acabb0f69277a90f214f5a08a9b62ba9698ad4b75d146adaa4f5a162b32ff87f672dfca74125797482f3baeda5bca7ae65f16c06c7aefdbcc96d6ca35f1ccbe75f76cb751af80fe30d6ebb6ee7e9ed1c9,
0xa9c3729412859a92c9cdec9c374280596281a2ac941ac9dace4ebad53559c964f823e4dbb8e4ead3b51af0e340475b77baacc3b2193747518fbb445a8bd3cb45f059baf0a14ecdb3f6cfc595bf2045a58b3530d,
0x6b36bf6deefc3c1ce367fbd6ef3c523ef4,
0x18eee9b65e18f53719e9def7f2993d3aa33949b5bbb0e4d87f54ecc0019c7d92c00cf25a9bd616e0e5a0558f0850d6817d679c1d0369e6b3f0675a5808198539e9456390270f3a2953dfcf834f54a191aa7a05127bc1ef1e1e70683f9cb6b6589de6d537d4dae2cd3baf6dd06a50563d48b42730f8b1eb58e787ad5b25231a9ca929dd7bdbad78a6ebab1ebd87ad78086f1783cb6ab2d40c0467ceb77beb4b14c0d79f79933581c91629563d6bc00d433c1e8,
0x1f9c87e91a07fa2a781770b69af785b041e1a3bcacc01b85e1785c357a5a06a778da5ed59a5a77a724ef5e86e17d0bd94dab374409b20ed5d9e01e15b17b01f89dfc22992759cf4e0f591cd783d70daf0277e12f6158bea48360ffc0654906c1fd855bceb02f5399ae47a305a3a5e891cd7736a526bb51a949d507a2470442fef7429ad397ccd77a0ba0e7239cbe6095909a608733942f641d6c8ca2f64e896c2ca1cde2ee17bc2d022c52f5c1cebbcc3536efc0e945de5dde837e9175846a500c8f40e7590bab4af9848dd7dfdc9c916b307eb611b68ea82ea0183cbd81400dcfc9111019ac33dfbe33e4e3beeb91017580b62effb6d6c4efddf0b00c0e0eada4f591fe0f7c7c019ce156f8cc975f838e3eac4ef695573abd18f036b56462d35,
0x21bbd259cd10282064b4f7a46158139ca7f83d70014b6103f18b4b4e6da5b784debb24b2fcb747f05fc58d9494baebd703882c3818334adf0239d69669fc3e9e6a612af7c2cc35592d49029673ad5d7aa954d5df5d1652b55ebaa49ab217b5cbff0af4c9,
0x464cd778e7c792f453790bf1bd4b0881d103beab6cb883777a6b36fca0b0b68d0b2f7ce219b29d0742f6f0d65a06aabd35f8c6ba48e24971266f41af8d5b5844b64e894fc64ef16aaa0792c3928391f6d731f91f6d706fe85eb1ecd4141d629b6e0fe4bd6cbcb2957a4215a77d,
0x8242111596f72ee1d243d6940ef12bcae0563f072c7046f34a0af646f42229237a84f91c0948a4238e09d7143a30d3d1c3ed0a1d2342de42dd6626de0c421bf9641a928ff563aa097be2bf6d49d5f5fdb52adc18896d634f8b38fa1092aad0de0ed3f58f2ccdd1c9,
0x306186d8f9a40bc04b44efad016cb8e4cb060e0b2f41c080be38e4f7ee94b1c7ef4dd8609a14fe63b4c764c951,
0x2a525ca525d8186f58cf39e457a33b7249130d4be3d2c05ab2e2d0d4af266579900e3e30ad51be970c0c04351ba8bdbf88f550e91f8c0d2e8b7975,
0xe919e9b9ef0dfa68b1587df726d7b3dc9bcf626c0aca4a4e91f45a56ae84aa535e5bc555,
0x28d072b95443797e5ff4d61fe7cfcee1b9d9f3a4acbc18eb4df1e99465763f4a0654f74,
0xce43ce765ec672f7d8019bdc197be9d18cfd3d80a57e76258032998a8b46ca95f9da1bda4f5f3ca6f4f559537a7a94353973dfb1ece93cf4b0c67937e4285d6f5d3592979db0c8a8b47f64d49afa8d95365696ddd46f24ae57c12dcb4ca3d2846bf1419d2d052897ceef289fe9e76e95612dc945e25745e06fa97ae592d4834509795a25ec3296a4e1c7515138feda9728f59657b47b07745772c8fbbaf779f34dcb2929a3d2bff3eebd554fa8b4e84a794e61f12dca9af01aa7281bf9f78a395a5d9289145786e0ec553f520d61fa37e87f38f94d1b087b8688a47e1ec9,
0xcd63ef3123806a2abdaa83de1ef0e2a510c01a4749c855e5e064c30fcec9d9579381893fef826499801bfa8039fdc1e135f113b127a6bff547dac28d2e27a6bf8c03f6127ee7db0901313be0dca0f629ca0640fe93bffa5d487900f4aaae79d4a53a29279f9da45cea529aa80739d4070030cb783a67fb4af4aff5f8c8bbc0cf519bc658522e1433f30f934afcef46652bdbbef067ea51ad2f4d68c72fd4cb2971a9e44ac4c540c93279dd52e6419b9d2291a29503531414e56928325e5098fa4c9b6e5292ca1ad2eb0025f8ca7734c804475574a81cb1d74a56e18dcbdf56281f1887bb752b96428d32850e5117550a29be391a53ca507697da31f3c81c2f5fe9a9edeab90f3ed23f1ddbb53baf6ef6e79516a50fe880a510812aeaa1a94a224645248100697a20f6d288bfa1c41cededc5200cfe1b440c0a1f50ffd5cbf440e9f582787bdedfd625ea1fe8c102547283292c07b530e845d22a1bda9b8306ad18a068ab021e03d4af6d07451a992c708323c9e6a44a2590d1a2bd4e0a9f6e91e6a78486181edc8c9c1f0eb490d252dd6479dc888937a1fc774ac99af21a5a4f0da5e77eef594abdf1e4a8,
0x536d3b5bf6575a7e5abc337a9b2252fa57ae44031026723d525bbf7bef59a7f25224e9690a5d7860cd2c70760d25294ba0499a94b8d7b5e52e52fa56107b1a72df7652f2d490d63db9dd2bd832f69132d074f6b2cd7e8d2bbc7e75faa03abc7ea5d19bfbd587d9ddc74cca,
0x62fdea62fca67387397db24a6f5c807d6477d867ad8186ecc377ea3233232489baa3cef474587440e77191914f5b28ab28ae7692025249fbcee28648d1b97187ec8e9f5df745dde8efaf57761efc6031fbbcff674df51119b2111990f5e96420dd51bce821f2ea2247bbe365794e44e7babe6173db9bedcdcfc536e7fddf1be1145351f612,
0xa7a392895083ddb807b712a880bd55915e75ebb7a0fb84ae4f80772f496edc449444e77b7033271cdfbc52e87bcdc61f73e28f46c341cd7d4ab98fdd52fd3bba50706f946a2c1e8af48996478bcb6168eca0838a3728af6837f2213970d06fb9705e5f97e5a9b00990b86adf84998342918a51f67b7e0f6e1d0d2dc926ef6ef6f0ded2d8606f651e052c39336ef5c9bf172d68fa3bd6d1fee700e44eadd2c475a423884a53905e6fa9595e6b4a0c0ef5ae2e4dcf3f069e8cc28ed43aeae525,
0xcd1bc31bdd2f437bd19bbd3c62666f7f81ad9b4747bd1831d12444fe1277b451cdef46990f5ef7230c811756e7e9ec9,
0x3d4974367f22992e866e9e54db8f47451292aff31f5392cd23a3b592a3150a92f42d625f28af934e4755fe4a15153e7c97cbb3137dcf5ad729516e7cc9bc295b7c3eaa2dcc3ead9ce80d61033b380ac79d6faccece219bea2b3246849d9e608f2de75e41337b016b96788f10c250ea8ed9e2b043240e6ce0c5afeb0257b3e7260f686305ac648886379111e3da648701d21c28f4660eb8e65fec52a3a2dc924daf1e462e454f32dd1dcb72f0cfaf88aee456d35efaf81933297b462a32639599e9cb23157cef7bb22bd7cfe82571b936e416b0a82d692d1b80fde7f77bdf41775b7ec150536ea9f9354f70e1a19f0d936994a1793cbe03d4703bb751c0da5bda8b7b8a20f93539301f05bce95045ad59e525ac1da8b8907fb6c2c48ba4f62f96ddbc8f6b4ca43a99f3cf72f0ec96cf2d312371c1476e5245504c,
0x37945869998ea2b4dbde24587d8a7eabca34d1561f696e9722444a204bed926046491bf254992a26053067c8fb787c14da5f66fab2ef3dbc07073899ec906385a7fc0c49299d3e53917c3a7cb3d59e74f297e57f95f6ef69d83fe36b4fb4bf2af1acd3f35a375c7f444f46f95f5a7f60130e9f2206d697210de2a3365f5406491a5c8e8ccbc15f45325,
0x91ed3123d778a90bdd92c4c4dc7ea8ccd015d194fdea431291ca6eaaeec9dc33da45ebd9b8fd1890a88653d56a6a82882d019becc21bd94adac55bdad43594537d68a60c72ab10a14dd379eaa3c3bd6446395a54546fb55341c61f0117fe5a6cde4da1dd64639cb2672dcbb131ea663b13dcbf6cc772c63b4a4afa93dcf5bc827eef7860c379a5cbdede7a72f698796c249c2d076fac1c30927125ec1ef0f7a97543dfe0c380ea0fb97703efc37da929519a6134f9dcd3fc99af698e1dd56134fe5aeecb587aac3c7e7bda49921fe60b820b23922904c51c81df990d02090d26470e5b11fc81cbd8581401894545d18e228eba49334562a5db8c633497146a92ecccca5b405aac2f6a43c6f1ed33be4507143cb5cfe5458544ddd9b6f997eaa41fe46557b4d30,
0xc292ca2ac9c0429b254664a5ea2a8328eb08e8896a4968a8e92116481d26a9b780dee8bcb594053745ac0bd4cb4a0a9cb54a1453552d55000396a94334560b6d21d3486852a6005c25131841483ee5aa5005489333f9b1847268c35e94ca5b3221dbc0014c29e87a1e5357ede0dcc9ece64a771aba3d55cc9caeca8b0d554795f697d26491034bc9aad88f702d6149667e3529a695aaaa8cd30fd4b503178104d5179371cd14e0a2e5bf181bd228b4123d582a8b0b558ba2e47ab2d2120a647ab05a1804708a917b1d48d18ab022f63a8a917478feba253a2053a11f985252d7ae88d7a68b72e1d7e6e4908fcc566acd458c7ed666fafe6486ac5b33d5bdb7374d64a2bbc7525156f6bd39ff273ea738140c18de1a800522fca46ab4bf218730aa86fa02b5526134bf218730aae05490e415e9fa00b56f85ed72e62aae5cc2e7da8dd13870370c8628457b6118f619051921f00e828345415bde77617f222a830485580a7c2d55be40e492243a0c3078228288c2e081c64fb48c2567c86a7fa616b7029419315fcc4386610e3bde2d9b5a53f5666ef683ef55b5b2bd68a977fd6617f7eca7e69867fcc33da62ef2cff0b5a2532da005d12996d07f58361e8d356fe33f421ed21b4d4cd767a14cb633f421d033dd633f4a01cf990e78a25478a2f9c278657978f17903e57b8bbce8c8de746463b068c8a8d37440a2d355d5a6f6d37b7c48a02a91aa98f3cacbada9f1112ff99ff69ff61aa9144e89f4bf086e5de1ba9c93086f9b52acf3cea3e5452d5c4e6227fef32379c053ed33850,
0x1bcdedf320a63053c800c5ef67cd67a7c9864573d30ecc71f02ac803979e4298528f73e48d6bc1d9303bbcf129eb4a7bca29a53125166f7a7c45ea37a9845e0eef098496845e4cf8e01de56b587f5cef4ff8fb701fe429e422f8dca6e293e45a7cb029b0de5bbe6bf75fb0e147a649ebe29f4aac9c9929141ebf01f5efd0a726c116f1b8bcfcb73d86c1514cb4a5f145a653eac75f525261db9e5eef85371dc7532af29aa7fe7d31d55becfab459f6128e957b53ea9ec5f4e7b2d2c80c3c433d8fd3c9f77d0e3f6b393e96ebf7ad7b167f5fdf449b9798a33b8627bc5ec59e284712df744fd3f745ebf5e890c3f987fe993a2534de9a1d4cfbf53c74efa594aff12ace8b4fb4710,
0x51201ee99c6a04eb52a47f97c5ffd245c7851a0051f7866a826b4904388771426935c1b3a054bf42911cee06d551,
0xe76d3b4a2d32de77b522a6fd99b3db0ad56be33cb65a91e05ceff8a32980e1440bbde176b23143b0a79b4c5193121d3368ed317b564f369d3235ef148a1cc5d2b3a3edf6fb77dbfa518dc04d46296bd997ada62bab93c50c7c31f52a534d27ed5c9ac94d4967ab1511f52c534d7a2ef71917daa726a43385698ad2babeb2e1833fd5fded26898a19f22d259da06,
0x554180dec81d0dcedd5fe76019cbee019f3ac1b7b25201d5921aef6c5e8718a34defd94b2768e5f3222f7be99ece83a185dcc8ebdb3594a96170cf92e29d64e7bf6616af564b8a456acb73db3554a4f3c4fea81ffcf75392caed5f8e7b0abafa5bca6746401c90766bd8a9145a595de391517f73dfd7f88746af61735f24a2f9dfd45d4935e950cf62b476e52f37e2e0eecf631edf51700fd28670fcdfbd9159bbd807a94d7bddcdddd00faac53f61a8bbee6f0d9ed4b85137c8fea65786c8f9f63ed9823cf789eaaa58ac31e7f801ed13a,
0x1257ee1ca2d522de5fba8cb4a54df254baaccd5298b7873729386dd0c33bacb524094d5193219bde8e448fa393c64ef691f44c818a7c35192da,
0x272a4fed0e4bddf4d4fa73393ebe3a19231d06f71c3e4e9c9ed129,
0xde4e9c1ed129,
0x14d627847da5586ab5c1c93b6b2ea15e987028f5ad652b97e2e8bd8214e5f926125c5177bb3c684b5a6a478bfc62fcefe0bbff1b6c23d8c,
0xecd35e4ab2176a1efbb814b021548a46b27246b47029315586dd7a55f92aaf5a36feef178a36ea455fbb32498b45c90dbafbad2f027dec05af5f7dee2dfa55d57b5ffbd6efd1ea80b5e1ef2bce26b30d35c7b7912f4d735a1f2bcabba3893b592,
0x2b2e962acfa763d55b631314b204ff4ec74efa59f4967886342ef95b45f8ea7795a9df8f8a71450b9ed129,
0x18bebad23255f418e48da65cff5b517cf73518ecf6f7429,
0xe76c5d079a2a6f98fd9cef7b42b497a06aadd3479deb36bc97acdae791486f98310de9478a20ce9c8f8c5373598e9129d4621be6b2128f1d2c323a3e3d76b2345444aa2f4957ada3863c562005,
0x1d2850d1da8e641d746f612f2f4d7b3dab4814a5ebb5e8c3abebf5c8d82930cb4a580ebd0fadcbe65cd74a35ded17ad2c2f4ba38378eaa5d135dec2e8ad2af5e7aff7af0f9af4005d27affdafe1f860737927ed1a34693d766e6e8198cdd83d2fff377a02f0f37a699103378660ee8630626e8bd545a0eeb23c079a2b9bb07ced879b987f5590876a98dbdce3a36df371dcf4435b809ed129,
0x36bac33e39e7deb448f0418364963cf881e7e448811cd660fa3,
0x1ebac2572e7ec509463b97df5e9e96e009463e0fbbddc0befb23551292f429,
0xfae46a301a0621c603908188a0f035372332c723b148cf3713cd450b9ed129,
0x0,
0x0,
0x0,
0x0,
0x1c9339e7f67d862d827f5de5bc9,
0x6cea41aed55d0debb54f0dcabf560164021a1b39e5,
0x1c,
0x1e,
0x156c63f531e,
0x293ce9c1e,
0x2affd9660ac8bc25f917d97782a2d494972617b37c127dbe566bcde5f3e50eb3647943aaaf527323f68547a237efe9ec9,
0x3599dfb92339333f44673f3,
0x147ebab607cba4c7b4ee579b0e9c9e7e39ed9ec9,
0xac82d964f1958db25aeb6cb354b5d683faf56ff80ab7d1a866e97d970dfe561bfed7f51a2bd75b671b2a09fd9cc769cf7b4744fb47259e62bdb366d939e,
0x1b366b0c7a0aabb0bf97f9e3ffddfca6d1e72,
0x0,
0x0,
0x0,
0x0,
0x2730af9c9c68ef8f3,
0x4f34d49c8929,
0x45aaad6ef56e0fb15b020cab6b52d6737df3bb3fedc9e691fefd685,
0x95efc1ef67599ad4d1f67587882b217d3f76cd38fd4542b9be58b9fb8fd9bfcd56a1e79b4da72ff85f68fdeeda3c0d992bac2ffeec5b000df655f869fd,
0xb2a403f3746079467f96012778cfcee472ae5ecf3aac7b66a17ddba,
0x621e,
0x5ed5b83c97cef0310fd5e63d5a13f073c7c02e84aa1fc23c219f875aaaa957979791dfcf3737cb5f675f863e4b66ebb,
0x2eb4216ad67dfb661bd62f72deefc003232af7f40fcfc2dc52f7a1f3a1aa05827a7a66ab51bc408a0fcaa0efe8a941e18983bc1293e66df14f3a95b7d58b7ef982fe89ea29,
0x19ee45facaee45fad32fedda7e65c3af5b4fe81641a1532ab4bba7ed21d6e77f8e4f2c29,
0x695ef43fd893d5cb77af97d0d5d95ec0df8bb8b97b5e,
0x51b2f7acf5a19b3d8183bcdbd08ebbacbdf09ea613ff1c8929,
0x1d345b1e8249b1fa382b5dad060cd53002482ea9dc852055840b40a88f0f97a6cac776b61828a2345f29421391d74c385d40d085443c23f39b1982610bf04a1fe0ee55cdbf50849aa15a40f8433207ebf5fe70e65d0b30025cb8770f1246e5d40adc4deb21fe96e81ea41cd4ca173742d8fe2f6277fb5874a784dd3c092f56fe1e20eda7eebe1cb6dc334cb9f499d026ba5429,
0x39be26ac679be9fd993e2ac979b73742e1f1326f24fc3af737fdad9b7e0bdfbf3c17b87c90ebd810dd5173351cdf421d1f9ffda78ebd7315f31da7d17030218f725814e66e38b57bf4b2949437cd29922bbe085462cc91eac89cca6798fde6c49496ae9cdc914cacc9aa19a52a2b9bc179889525982f92bad87ca9085582ca2b060155af77aef64d223a87d15cabdf4d5284a4c9a52ccd4f6c49e7691ed48f63ddcf8313eda2ffbe9948461398b4b579c4da1cccdd0b29515b3791855a68fb24d9bc874e66485a2d54737fd5272620bcc5ff6d11c736c41d5c60055bdfaeac1bdf78ff39e2381d52599ba2104e6bdbd8136093334dab7a36ebf8261d1ea4bdbb8156f124d7ad4d2db867e1ba6cfe6dd5a7ecc7f3469f860297170e579904cfd9a7e0a957a5429,
0x2379b7ac0c8192b3c374e41222d1615a5624e27efeace569b95296902ebdaeaa48ad20167cdbf787e6e8afc59c2e5686a6b202c49341d5a16f0f2013323c0693ca49aba38caecefb3e81dc8f4e481c92e80ba211902558e04cddf82fac94a75d32be0bcb2b45998fdc4cae94f4ecf607f5d71094d47567f905eeab3e4fea88f9bfd6b57404f68e0ac,
0x161389b25301316395279542a615862d7e751fff94b5ef5ec7a83e7060ae501f59999f280c9f5503263d661ca199f5f7620ca1210023d6c7426f4e70aba2d7458fd98543fd2dd8563d1c9260efad4d17fda793939df606d370f63ea10,
0xfbd22c7cfd45fc13a449632e89f5e0459d2f28a657ac431f0bd7ec950b28332e1553a72b1df45d3d18328d5dacd36a167f10c4b6aa8830a62443c7789fdfd93a3d18301fba34d7549e74f65910a6db0687a6968dc2b0871c2974cc2601871a030e34f5f45632b268a8b28a5644a281816262b65870f5e1324657b0d21c61557b0d45a393934544b3f06011544a259f9edf8b304bdf8d0e2f78fa52d275fe78192ff953fcf584311f8f33a61b17a3ee4b9e0fa9c6c31610a474ccb6c97214932da869bb59959a1ecceb5ef665ed34ea96f6bd997b1c59691c5911f162eccf1cb5ed35d25e9d698a31f5f599465f59b0c843359fe62a11f684f0ea6c19daed533b15d6bdb0cf0eb1c07dbdd44b3c3a9c212836f9d41dc6dfb4feea3ec965bf83b8dbec3d3fa1008607fbea30189a8142138fc72a50c97ab2b4584fa1facc92e568423d4e54fadeb0ebeb8842065663eb181d88f58eeaf6842ad17f10c94a1f6a64a99599921d28f24a3860640f2a92c969fd501b914600c8e1672aa7c1b2b305aeb52c3c56d773c0730eb1c7266d773946259e77228ccbb599b51995af44b8e577140d83140d1371f2b758610c192819293bda5ed7a21855b5f3a1966bb72af419c92983d765ea71e4307705fa228a2f29e6a6799ca9b43cb2feb1e5d4ec1e78fecaf2b9340cfe2372ae3ea7838395e53c3cc6ea69caefc1c1854c5a980799caed25a3abb54d5da36a1cfe748c39318a8511e0651a711a31d1637ab1bd50ec857b8d3f76a5379fb92badba36817a4d5ea36bdf100e30763c6cbc6837d6c1a8096209876e40d7e38d593aa1b21dc8874b86b1613e87ca51d1bd08dbe03f34a130243075a507e893228088fd406251942a31f885934067d6e586a238d044e1c06b2fa8dbf7589babd418d988e29bec94def5ea537b4380d756a69f5062f4461a3bf8cafd0c2512994e1974d99638e4c39312b73b1496a5a9adf1dda5adc271de186dfa9ab7a9bf1dfa253d64aeeed3a188fac8076a14e13c264adbc4a6c9690ce794d1179f09e43ed0edebc188fae99f1f5f5c4bd6e5698961ef5b95f59e7c970ed0da669c75d433da7b9c73eb1f63b7334e8681e7d479e99021f6d09e50d4fa71c1dd773cf6180bf4b6d328a46251c,
0x10e6342700926e073ab208ca3cc944209174d4008dd50c1eaa1ea10fc98fd3b2b7c82710c69682867e3120ad422ea85a861cc80c00cc17e009afd8cdf887061da4c943f5f933a61db801533f5f933b5ddfa96eaef3903fb10eddaa1a8ba4aef3b7254fef520219950e3578a409404382708462519130c3980992ac25054f9731b531be24dfc64a0669036e7c619a155f82484980dc98366931f818dbfbebeba9fad9a7f7f3469d006a307906812a88ca2af0f27ee4c14816181ddba3ec9318105cc793f0750b144173e44faa41e610e4482dce1020082fd4d5c1aa2905e8417c9f1472a475c06060f3d4c2058327ff372e943cf51e7818962942112dc991a28af05bd782a982412d0583eb05a2796053c3814c8721a4e914f3ce4dc5cc842434a7bd7464752e5022e8d45560fcabdb6121f4bf7f6be33ddbeaca643c1a3d421131110a013284a1461020c002ba5138ac0542a06eb0872a86d913036d9090b19215ca325d6650ae530e4cb7282ad2d3802ac39451c174b28a3c98ae08d44f4986fde8d27728d83d289de4360f32e356587f1dc80031e91cbf7d000c9a4a4988789f439360a5a5a7064e93534893d075093c2351368cc86f6b4893c611be499c4f127e26418c09c97f61fc92370ed0c13d00978c6bc0fe1dc3b090cc6bd28750975fb4874df124580436bb11d2893206757f5dabb11f6ebb11f6db1950c34862183255b3abeb22076210836088833818244577138a2766761b657e2facf6938044204d881a30ec301a48591f9808ea2632066011019747f5c0192211c410c92849d9482192509389baa08186356703495aa0addf25ea91d9d1c87ee8f239e64a922146474661a751c7efafa6a86ea68e57e38d1fa28e2e47b6ced1bf6e4cb147228e08a758bda3f2a3628e5eb88dbbcc03287f0af0c73ca70441a28182b0d6efea7b613218587b6c383dbe0c30515f07520fa6a27718ff06894f30c1eda6631f7b74df2d3263ed5828bfafc104f7212a1f88c864a03a2532ee444cc99350cb09f8ee441dbd412c27b9113320777342796aa2c96460480efc1e6f6a2aebbb975dfa9a8c3518ece9bd9f674d6a4d7d4454c629a5307788989266e4dd8c88dcc8a60779e5caf6e5365752cf7e533773df94cf3f46d06515ab0979f32ff78874e190481e2d57e8f7f42fdb7edbdab42fa17cb7ffebf63df80324901c7f7d3f3815999af281b0796666b0add010c33caa421f996a545dcf28065a943464326bc24d6458530e66b086522a106d77e446d1018e10fd68703d703d7042bd1ddfd484e241870086a1fad08c037194d6c79527af40692b1fae8dfafebd54885fda830cb5123a4b636c6a371a4528f878e1b5778215490c06e7135fb44721c4361d699adf115ff2037bcc36aeda22bf86ecbcdfabbc37e5c36aeed8290df93438aec49fe5396cd1026b30e12150377cf2a861d028bd914405d69fc650ef63c45fbdbd8f127b43a9454fb1fa9ee093cf9c1dfc1dc54e046bf844cbedfed77ffc23ed380eff94a6e07a65a2801e996841b0ba594c415f74a7db72b373cb9098a386d2b2f2b01e7711328fdd5cb19486d46519729fb4b0de2691022705dc947fc5d1886f00346765f0b2efdc4fca3185d19810de961b99b913330d866b919ee4b66b32edbf6c4947310d99430369176d885061a469a9296bb2ee921b206c45f91b4344018a05a3140d090c4850033eb86f248618e4084001823910e1b210086a24c97c7df5812865287d0270a328f0a1de493dacb4801c537c815e491a4caf5a886f04a3c3790a1478386feae45d36b27a9a791ebf5c2f0d9750ddb64b1187baa1bb0c18a306ba90ba7026d9323a60cfdf52961db61b43686d0da1bb0da4ea7298a7a7424392869bdddd4eb5251d3397c5345f6e570d232ba67569213629a2c7157da71a69a1d4a7e48f3e9bd1fc3a25b6a906a6f6e4dd70ca99657b69b258154ab922324a4aae5baa8e5dad16a701928ece9ae592e976794646425a612b4b94cbc69a25f192b9699384ad375a5d9d1515f02507447b5a5134e690ee00ed0bdb8a51a305819cfe91a5b248639b65ed8760b39e8d4d487673ece265263e9a7136c877131cc79f4d0ea268cd289e363227a389f4c4ef9c4ffddf3e6e1d45782a2bf4d1e8f6ea566a63cfa8ff9d6083d9e825babb9fcbff95dcc39fc0f13a3b5675478a10ea42ab085f8c8472031c,
0x1206f48213209d37c64b0eed22226a444488ecfc7db9499037f662c83c58535483ac204665642921981d0ef0a116a6bd45985d7045bda4331214e487605eb83922c434d512396a50c816988132fc15c73a7e526c25f00133332a25776df791c01b7f0979580fcc2eb6ae9f94f408f5bafae89d6e9a7a26be521263bb8291dd4ca04cbba33db532419234fd6a74a18f292a5a5dddce494d38cbed7ef68c01a28ffc7788071a644a38ee27abb4f7e60ccee27e760b48cd7664221df69e449e99d76d3ed693325fad3ed004e19b934e0cf9e42425fdb2fa86bfa99c8703a9d82650d9c1327daa1ccac10e059954396febe5f6d896fe0c5183724cfe3852a1da0cf6bf7f7b4e4c32ea7061dff4b4c0510db2e1b9592658dd298911a0d61717146d964c53ec83243a8bfcb4cb2663fc2a9b8771be0f37997a1f24cbc4e03f6274032f28832448129fe99e6f51920426fd2f017eaee7eec5fe97f1b99665ff0cbe9dc26e526e624c3ba79fee110a1e6856265bdf13039cfd95ef893cc9772def8ee2e264bc589bec42ff258e597f0403b86faf13751387d3eb8460a9bebb0a81163273171d42bb9c7f877d7d27b98b27ffbfd44f71f7e0d818194c2a6a0f3300,
0x6ea45f7f34623e3e34fb4081b21bae510721018aab5a581ee1c530ae7bcab9b02f97cf7f2e15feab741c62701b08f9c04533aadfeb29fd332a29febdce75363ce53fa068769e757e497362116fad0d0cb3d66656a78a4b80ffb3bfea124250ab8232610afa33eb3e815093c754213b7a9c575114978e677b4fd7d084e712769e34223f50047f4b40cd007be5e5750339f540c0c1fa5a162860aa20e2d4816299d6c51947ea13e3762488c994a3a958d1a7d34fa1632bf465cd988928ef9c78963f39bf3746f736e6fe3947e6e8dee1eb38158d5b71ace6e80be80526861c81fc5f5c604dd0228419c86e1b1b0c2b4bec07c36352ad3755bc335f8e204c269fd070e0e0219758ad637a446817ec33387afc8bed80ab9507302788c0adfb0814bef8cfae9ec12bdab84cfaeef85d7f8720aac7100f2d4877b6e61c18c84c3f8ae01ba7343f19e8fe21b8a0e2443768310eadc64c5a7aebc0d3792329de55554fe734d36218c5d78f056b0f4c3e7a1017d268a,
0x19969c9877a3108523064d0d9283d1e9c6f8804079341e8834400c58b24a29f5656128e195c92a8328ce4488e10032fd594558190565d1230710fb2213974031bf40d63259234a65a52c6ec71bc98072137fd48137981192fa090528a4cdcf0fd1d1a91670ffac892f0129f19418e1428ffbc3e19c3c0f0f8106ff21f206f980c2ab9002560757cfaff7d3218abaef9f6bbf95b2d12af2bf4461d56702aebbfaeff03e72b2868a8134ec84bc2f928184a7dc161561beb451b9312c9c81bf425fae1f552caa4a7a7d14a409f5611b141305ed49935262c4564b9588a9ad1d0ebceb491a40686b89882468409a6b8a4e0d0a20438bcfc2e2ada6d37842018de19a3912081a0de3d9a46933a83b0f94eca1be311cb1b0d09431564042be3633210a90d904f18688120c8419c300152106d910c5250304b414e1b650d9914e1b9229281bc622e04e4702fd8d3c419a5e5e272472dc01fa8407edcfa601d9931e79fc73213b338aa2395bebb04ae18011820eb910ff7d3ebe5610842437b5383a63da13da003447d752c31cfaa0dfa3dcc2891bd5d8122b3d67e2ce7d007ebbfa32efbfd19683bad07a1ccbfcd04331dafcc40db146fc735d8874343fc1dfcd779c2188ae252534119a11864a68b91ef9687f843b218b26448869d6dff669b09323d184d1ee66c04a110d73ca4c15f2ee4cfc898afc990c64f6cf02f991ea48cfc9833f126adfcb9dbd73f97ea76f495cf4de5065895048496fc4a144c37e507a1f330c1087f80b2,
0x17cff1a520034359cc6e4f7aa980ded16a635d4fbd03f1fa2aa4564c510ac0183a97eed5c060dfa8725637bdec4e7686823fd4344fb4b612ff7e1cfc4e12bf00fcfce7f57bf9d304a23425262a3e4a7a68be5fb2745e8c3f3d433d494a5e98253166bc65e060a1bc67e34fe38d341c12e8037a73f5b1cceb612a7bd93fe69211dec72487bd93ffa9c6d061d924237b3deb128964326c47065efd9df5029d5effa64f3be8a513e7235ff513f49aeb36fe7022f9f386cdef5d70252bde71f5d7beda45978befc7285da5e6d029598ded7bdbdfde8c7212bde9498cdb6e11906fd363ee3978c53a60e44e8d429,
0x3cd26726509e40ce213cb96112037d696090112208632584385898123ce089c5dc18589c19d42919cdc06c2e0a148d20d50a44082852246b90d91aa78d3ca048ca5533ce35234193b891a3502475c06737862d79d51f7321e73a1b71210c438c9a72488044a4f033084154349e0711b2673fa8d84a4f033890b5be522368da47fe89429582214239fc9546a56082b79f1ab98d21031bb896fe4024bc01736414378024e290f950819cfc23e8f343fdb97e7edcdebff7d6e538ea654790f3b9d15284b36508f184bc7c21d0147430e1e7fb3a43819a00f0b1f8280a4ce497fb8271b009cc3c080efcbfc0ea43f3464d838fe7122931160d1933664faad18097c5e34614d18958784eb8df847f08a7095a483a78c1bb5e4f1f30886c80a78d23faf3082ab15cdad1f0138390850beb73d20aa2446d0912e6408d24384f909b893c570e23508f28d308df1c6917f3f8d7757026858a439246e53285b4e5e3a299a899f14a88dc4a8486f15dde691e370f2600427eda020908f275b8c511b94236dc9cdcda7e617a8f70e88a0bfa84e4f3fb639fdb9427921c18271b5e0271773b87565fa21c13043f5b4439df1f07ea84257c888ca211e8223262e34e4ccc85231cb048ce591fc9d142999364f97979329a8745f2d3a53149e77206f59525ac85a609f379426831cb182b418be51a66734467ade7d002fb905e0a605dc08851b636e5e463868536de414146d3118b5d938b66852d208a7c16b46f229462d7b8146c33f9fa24099b95444c2ef99933fb1afcfd643086cb8d9aa8c654751b0bcc72ed77e5cc642b25c11fe4246cede728f91e0ac8a3f13f05652cffcf89f42b24611fede7b6e27c47ddda348177efe822d7c4fdd449f017dc7e1cff7838e2616b828136dcde736424672c6c6428e70e02704dbcaa79a460855d64a51a476869a911ba8564d87785ae39a3469c4fc70554f0ccff6a24fb8f6ee7e9d0a5a6a42704c845a7dbe305834f0e00d46b8f16152acfa90cf0ef8d472d70c8d401dc1e20cd31ae0b5b08641e2d28decef01dfd9a375def03bc1a38dcf221bacc8211cc6d131acbfaeb6c2029710aeb1deef04e5fd6411fac805c7e396520d9020b2098c7103f3f393c78172cb07f1c78f70058428571ae58ad7588443cd811a42c7ec64ade700420ff65191129fe4f417fe8914f21a8d29f43329b51d08d46a35ecea3210804cfe2118fd05b8fde4f5c9b746f417031a99cb647299f9f985f72b972bb9595f284120acaf57c845c0884110b95c55d2013241d5471b94802351bb55efb5b8320b738d39a4f99b4791151a3e338a10a7d5afc439127978c1dce09c3cd47c8df219aa6fd919c38f949b6d53db7915354e8da0db7a519a086db78325e7caa3bcf960de504545207cf4f28883057085fbc2141467044353a4442701dbcedbc250bcb6dfe3fb8a6395ee90b95c2855ef2c5c10d62e07cc56486ffa5433e8df9606958215930cfe775c0678bbc33cfb7033f60f62819e7dedb9b978c5e2df453e9ed8a8d56c14b42a5be5e5c596b165bc1f46ddbcb43b251b8d94f89d84e691f8c34f3b982706121c,
0x164666207fe088146817a7a0e7e9be475637288c044313ac08531b844e3c9c724989ec6f0d8fbfde95f797ace02f138f375919c6cf8214b8c8452e93bad4c778997d2be65e9da5876db7279bc4803f08f887403cb4fe14c25a5adffb4e9ed31d6cfcd0533a7b2674f692053f681fcfd22473537076853681d3a7888a674d3ed1823eddaa9cda5a34e79387c03c7abfc6cb3db38d753018a00578bc48427284039e54245f04350f2e204ade27b2f27d82a86f30b90c15be108dc40c4ea9c43165fb07596450ee1e1e1ff7b13e46e27be610ecb5f27398a522364a55c391324c972e97fe91be3c8d201323349f6d0c88f1e8b8da18d3d1cae370c5b878d19c8e9278c929c8f1bc61da0ffa03fdda726d3c735e85393266a8cc584f011625429f20687c9f2958c8462cd9c1f336fa6727f11028604f262e6188c941178b1a60d0cd46a43c562cd622c21c9098c907acf11873238c09e4ef9c17cce0914f79ce71e3db9d21f313c1354fa42c17e7c21d18012a99,
0x458a8975e318b073714cb1e37501fbfbfbf9804bf0493797882b60e58b132848769eb064c211239e5f1e02375a14e09fab8c0853e0244d9df4fc9511e1c1fbeb808fb4494275b011d6ed50769a92fc205f8979b695ad89fcd951d547239fa86dd2abad53156b01cda8b662f367035fb6396c736bb9f06ddb60146494b601cdd6bb74a23313c4a6232340d6bad7b51221799025143b751b43d153d7350b1553d10db23315571595ba6c008bf15731b014d9c2dcc6cf42206727544ee6b62f7a6bccea6b221b67229817f92334597334a12172e892a1cab7693e671c950e86ddca4e38b45ee02d17ba4c6a8624eec1a8db0f50cbdc48e60a756b20fd260156715000672710aa50edd2a024a0248427193aab3605baa1dbba338870bad69d555ae8738bb5ac627555078e684d9a9fa0f1cdba71e943a041f50e8107e8687a9939196c526ca1ccd0428681081342442044a9e28624fb35fce1be90a86a73040a9130427d0093886b34009643893ea250dd1757d2e9501c3ea6bf5f45435384334702108013da72250ca7881d21385dc12eccc8414922d4900e32494fa5535f6e4006150c01c3d08055906634e5544955174667b424fb503abef890b8f6f0495443c35370e0de6b0ff6cd7da5592278c841ff01dc832aa86abdbc12a429328aa246048931c150c2a217011644d5b21f0d238880587856a78f889f0fca702be18568b10242b45890951e509e5a17045c45113e6eebd3f355b5f5496ab5a7589f707a78912515f7ab814447d3b4e29aceb1f2f231c9d129ce9eeb9d4cb2c2051cd5aeaddd52ac9ad65735bbcc22957288cd48817989993f97ad6b2c5bb8225680dafa13e5f82c5f567ebdac956e253dac03711244ac8958ead81b89898231498176496303ac0f885d89fafe897ee095f154064654c28254eb98c2473efa7fe7ec5ec30b64eaa19281b0bf4e5d2a357b270df2ffcfecf97cefd7e9eada54507bf64d3d888810e2071e6071f58ffd4d6400db0588db04e1090ff54d042118bfa65b109b006d8350c540327d1c30e1ce18f6488ef7d521b6d0d5a369a9ac986f127bfcf3152c605924adabac755cd5574fe69f4abf29ec0b540d4f68ef3e950341bf93a7ef923e0558d4f6d3cc24b9522961f0d35441b0e4a914cb580cbca796b058e75ec01a3af6154ca6fb24e9732495c9294f7cd2441a57994a7d4f72d3a3ec9c8f2475f9291e4791cebd3d9c5f798e0ebc65fa5d2bec953af63a4c8cbf302bf9f6498415f94afa74959f7267d4ad37f96e4a003681a4abf9a9c3b90f6f8a2a470f11c1361bee08354cab9195ca4cf6d15c3d0ad20037b4e573da49af6d08c984386fb4e1be1da1fa2ad0e4790c955ba181fa10ea4f9429520ce0c5ad1e6993e8135d0002680dfaefe841b965ee24b938b5bcfe63941ce2576b47e8bbd245779b980e1828739c04,
0x9835a158f0a2bb2b1c850f09936924a1b272419f16450edb4942e3c4cbc345262235bf563eca4698435a4c67892e2edb81f12419b1631c3173223e2d09c88e932162fe40b4211a8742c981158193022b04932725b8c9ac694b92495c18b70a9e1617140a3598a9aa6355c9a917e484d443f6dc821936dcd723fcea6e12b95f531574114a9d16a9a56a62afcef92d4fab3f33fa37e923795e1b20cb159294527c35e772242967f3bd06b153bec9637f1bf23137f3b88c9e37cebc8befabe4a5c9184b849d709bd712b9df0a41f14ef72744e3829284d80a4a20c92940deae2ebae0446fe36a188817398fb730735b594daa3fed0c99a7a6f6af73b1a3facabae6c4cf551933f526b951d100751aebbd32633fffd02c9ff527a6f8100d84c7b80588ca13931c522d78677fee41cc3873eaeb80dfc931d27623344cb1c8ced33e8a4dc66a937167749b6bf1ba00a67ff8dc27d6bd825e004bce2e117e825f84f84bfbd3d7e1cdaf469e1c0c8185fa58c328d388d22cd35679a16b20d326b45188e0d6b403646b15b466b1535a388558c610215ce111738132e70f0a9d8a1c681946147d3c6836b00015509ecc652ca1a8922705f988e2826a17eaf762fcb0a0bdd87f085457b8c2f7a1504c72a17bf403064707264ce813c6e60e371a78fe60e0083e67e3c7a379b6800cc2a9ed635913c6a6e022a6e28442e3f1ca1384323c6e03bfa0151c948273f494bde6de23403a1d209cfc152159e24a1521e0410f023ca22413bf962e1e44c8c2a802158d08672ce6a09c15f013f985b7f30dcc9542cc2d8453ded0db8055a34e16c157ece88a33dffca09bf881b08db58a09c433ae351fd30da834c1381286228a1a148a3244e9133a6942439e0453a87b52075a34ce699382426af1250e930e057c10b0d1d1a10aa34e784f7a9807b9549958f1ab2630153c8fc82bcde51215f298f5370e153c6cc69554f530af2c6cc68de5a8f87663fa460ab839b95c71f003588cdeff05d0201862dc79d71b173ba20f148b8bd00bf362e8ad1144c669d9c8c1af970cb6f007f7fbfd1264cce00dfa9967fa078087039f5806fe5f6b4467f2cced57f89a31f513ebc0199c6511ea35368808c8303e44e32973250f02154fc1538b31b09860c66c80fd1186318599407f1c1168d3cda37b5a233f1c0118a2a7e6f6b01cda2660436063f0011818a15af3607d600ae5131ccae019e560626b26574bf2c44993539a21c0c123213c7811984ff908848d84d7672844c9aa1e190c2c4e20b8e268e24214ece8842c7f2d277e680426a09d3ed8a1d5fce05a4e5f7027184813f2928287ff4e3f42070f17121e70442703090f111190f0307098c3004ce3fc0f1fe319a0210942060094233c6d335d3e6434e04849c7fc422c612e9f38fac6060928ce33868cba79ca104ce4920a12121f0e5304e132194c24e7d7d7f20263ac6d821a2fdbf2e51e42a4b44d838605a03050fb762930f979a267ef97fcfe76a5392b007cbc92d1c4e1acd55b9acd674d4d1c4e5a1106835693bda01320e2d894da7dbf5e6e1b31f31f5222baf26f6a098b442826a10841b21f42201ab4326204ecec0c5feea9ce65a40a1f8356a6ac207ec0f941fc1023f79b30e6e27d20fe869439425c4313ea61d10f17686b3592a2f238dc62c001718b1aae6d7870a435719a0cd2b326bf407166bf5e1c517f4038f858c6aa4806ab1a92e7f3f16352b18f507d4c91caf11c595fccf2be64a6c564e6357184f9cdcc2d4d20d5c613e7373088753c8ea92322c8f0a6b620dc29004d48462a69ecaa1b8d58d68648468cc8e608918d389ee8b9a8f66b1bdec4bc3646671ab4a980b4c5e459434580333319d1679922463818e28bf0793121088a071278f006361dfd4e272508cf244f89d720228739a5b1155082a88b9d9462288b8c042e76580c7f5c39d9b6c08d43831b43e46bb38cb9d90d78db834f479e0ecdb6e6d9b6dcf7275d8201cb4a196794e67e433af842124eb88c8b8a1e4a402a4a134902dfe7be95699a02aebd73db8335d2f937f4bd75e417324ebd0f09149ac48baf9185813a93a4e26420dcc24144830b03410c9e7526239d8512c9e16850c8327a343d0891656630acb43c12b409d2175d2005513c10a57c087837a90e64a1c14112c30304801c03860b36019890b9e224eba7371e786060408919dc14311c3394370baed938c9e00143f0a18184c9813af49d9b5d7c073b349aebe0a8db22243d5a8d26030c0c2ebf048d93080e2718e0800ae4609b1edc1d2d8186ce4719dfdb8551003eca01160235495f6a540ecf84af8ec9069652031e800d9a8ff284c380b2ff6d9446a8da6767f1a0c7a8d4007105aa3b2d95cd8c7fca6a1b2fe0c79873da018450d3b572f9bdcf7831c6657e074038d21da9caf24d3f9bfca60080c71965a8ea6a33e213298639ca60218426049f4cfcb2d34c769181352300a93efc6992d03b8c8d53cc53537d31e9bca6f8cdee519e2052ba255850211e3aae801e8dc79212f1c3bc490d118e7c993e215d09cc522783e81ae947010268254aa2256a863bc61d591063f3471104907063c5c75549ab240789cc20930447404934b0c5b17fb3b71e320f3345f15a5862d162245fdd562f8a00826c2da8804862f0ac11517b44cfcd17338858b4e0202217c7a7517edf6d0be3e8b7e39b8f8fdc7cf381658f7f84798e3f1c191e81aafdf3fd4c4244a0a27bef5d47fd99a6fe02a36cc0d471ed47d298f299b3519e5ebfe81018142292d8e2f18860c8e2f5f3496a64b411a8496f5c967dca236d741953719d28a9b8dbdb8eaac34e11324a95d68db4f1dc65593986286f4a7bd4ad0e8f337a5386f2f7e95ef7a10f7b42e5b8e615133d6e378c6009cf4c24b84c5a488b04be3dea55ca9d7ad86131793c5f9261096e3090cf9b09200fd25091311cb9efb952b7e116005358526028c298251288a84ea92599d2a32272d510f8e40eb8e2f0095a0c2a3ad9684a9e3d1da936d7b3f6d4a13c4eb284b9685eb48b51eb6495f52333242b40d3cf379c799139cd9e11788484e6643f2b0cb94090fcac072b47e5140e74655b0f1ca924299a3498e72a86a1f5bf22a1d3554968064e3f100c904819a02502cdff00a1c76708d27c223890b3034857da08b011fca9bf646c1936166f8286c9a778e19cc9ad1812a4e2aa272d4878870232a5542231722a3967c24d707e9250b2f7e9250b2f111020880fcd63523e0e28557048fc15152473535558d2af6d0fa9843800,
0xebf96423cbf20caca400ddf8df29bbcc087e9efd002534054e639fc6320927bc5d1267ab3c71731cfae2f1f473258a17e7e2860e4ca6d8e84341ca95d189e6b08d12075af54afd5f3f967d4e530c5043e9a601eae5999ef6752986536abd1f4d325bc4d0a7a420395f8488677f50e26829933f283861c9b396b0541ca62a3c84a8cea8e9a98bde1dd2dec0a782545583608b982242c1f1509b096fd5853f60b4a15a698d698362851b437807839f460e38ca4681d5a7a4d6002a7cc6f871e285f0e7d10812d8a9a7f3b79c095afaf19ed458133583e94f66b19a4a025c435cf433219e88a41164cc24e2201980712542111f036df429d9ee7634e7f2439fc9d34be9dbf39fb0405cede91e76f4f48dd3ddb7a3795f04048f3e9c48f869ff1b34064a15f48091cbcc6ce656e427dbf742850496ae42864c10a7f3d48404afda34c43563b5706e378b234683629fe2cf61ac38d397e472dc94f6911ac38d6929c8fd244d2e123c94f684b723cf52b9255e1a5fb65e79aa81f37c8fc9a5536148413d78d85ebe6fd2a3f31fb14902ab36d1ff62ac920913d4afb157364676954993cd92ca8157324c87dcce48c06ee41d419dd97f54360e5e1873e68f87663b2ecbae7f7a0bed5d2645be707a54c117fc059b8172a01739a33d7f7bd17184f4abf943b681017fe22dabb368cced4320f1005df8a00bdf107676d2fef6981722da789fc0e71adea3a2be81c6f67f1883f079168d10d9cbc827944b6c946a8ffac947b3e1cfe334a82ae0f81f77949d71d4df515f535a48b2946361a0e7fb3127f03b3ba942b4fb3e9d7c7cd38c8cd3d9e714e7a95cf6e3f2e2cf49b4686827be571851f3ef221327bd3b37cd150f84d9ee4a568685869ed689ef5727aa2242c1ec1ed087364f17304584241c2822c218a7be742650d83f70bddf344ebfc0df2384f3633d321f13ed50e98ef6a56ea12ff339bc3a9ef150124ac74a64283d3e3cf69f0f829b4dd48bb27cc8f299094c4b3d69e2a6f9ccea68f6c2f534c136361c2f77c6aa48029ca6fcc2e7027630bff536d10e2cf5a6730b9310214c2341fb6a827a594ed89db13d2ce72d28a6d99d59daa019f4a7b41276bd3613d74865cbfd67f5d6403909f9653a671733821,
0xeb71507dd112715a4cfe075dfb9d64312f930ad3c79b9875cc9d7636af13073ac5d3dabfcbc4477f073875889d2556318e0cdffc2530cdf0efa7bda1accc77c4b98759b6734eaa710ce9d7336ab249bf61589840,
0xe296663fc879533806206a13c8906e544eeb326ff162f6f345676158a193f70e908778a9de91ab4d27d6f9c0d437dc8bd08a939bc4c7f8211d0915fa1d9d61687fac34ef185a14eda4eacd7b91f51f990dd3a8147d670ac54afef4d154277df8216688bd063a1f4fdf6a18bda1811850f1fa23fbee03472f566d2a7d12166061aa97340c5d53f4a515bf1a83787d7fc338315bf4370ce0c31b8ce7a9efbd65d254e0190dca9631cd63df7027b89c8770d0efc0cf7eff2c5c0df7af4fdd5b36e957188fc1bda6780dd4d53b13c0123cfdfd359499032c2a981c491fe9e66299b5c5a1e23cf4e3bc4aa60511f9aabb3c4ce591859c2d16d60ebbaca67af4f04964c898385068145b5435938e93caf41bc2c47412953b7c3be12c54481fe40b26509d2d475994e831066e007e8a4af3544a74a57abf824a370c40d29a519629f860861223f387497bcdb4747474e9af75d9462dd37c585fe4990b077812879a255de9b43709122d657d33abb719cfce7f8bf669b889c30ea6debd4e9b73280bc32043527e9df74afc4e4906fe02f0b021d56684ebda8ef8dbfe938c9b263045d20cfd49d7be23ed6aabb4eaf5d2e92cf42f4e26be18e032bb8a9c114942f10d25679a05d30cfe2d7a0d46fd09661a23181d6946fabb38936a2b0b0ee89b9cbfd2a300fc8ab31c094afb61a300d375e90799c23ccf64ffc93780e93af07eea2f9510fa73bda70a54fb6607619f99b5dc5601cb0fba6846366527fc5e64f8aad3da7db321dfa95ec2bfa852a687ffb3f1f7594ed770efb17d2e6f977dafaea8fa6cb23ef6ac9f7dcd45e2f11e14fab249c56455ce3b96efbe2b84bd63daacc1bb138a8e351dfe274c9,
0x10af7ed0c4dfa42e2fd9944dfb8d61bf642711ac2b1852cc6dfb037085c6148a91a50888891572d5dd5fc2c664290e6e114070050ed44c4d0807324365527f1cc2ce18fdcc29db1f4afe389d308819c784e864efe22cdbf748d0f70ac5e64ab15f9c9fe60686da8a028484e03255c7f867c505ffbaaefe0c1de6a139cc1d0218f2e2d214fc33070ce73248528ea62e5ab99293818956aeb865157ef4a29fbf76362eb914fc53fb6ec5d703db1bf6645391c252cdc323a580d0f528c9c66bc99acc9a4a484188bed52c2ae0778a1de2e6b2eb07b8d4a9c294c95fbc136904c132122dfbda71a4aec18a7a209b492bd4917db5122361885c31725a6fd70d38aeb192b92bf88698be14ba7413c4f29c2f8a922b8876120c1391fd22e4a8e1264f1869af4c149e0270a04454d7e8ceb02317876b1909c58c50007f4e04dabac21b572909b5759908706224bf642fd0ec6362024f6b18c6b21d8c642b1c4d16bbd76c5aec8ac4fd3af0de4eb7063ae64ac36d433f434ebc2f37303034ebd7674aec450de1b86e6d7674c5e9c8aaef0df83a4e7086f6a190ded673279c22fd3ad9338506494eb4ef0c98c3985976186447024552cd60d7d1223dc0ac2cc08e25f4c8912f07584be064d75d311d66286cf9531f77c5d862902756344e1c75362293ac2bc36e33ad539d653687db16d0477c0d7c11e4df409d1f1d335534160ff1b5b6fb4798154cf232a3e79da18a9914a618e4950e8e4914e496880001b952c9c9936362c34df67e9a03c61194e452e77e82eeaef62e8e0635e777ce961b155dea402bbf8ac5d77a5402841807f424ff873a68801c05618100053af4b9b0dcb7fc90fb88ccdefd96e258ba4c28350b8,
0x86ee39b241b875c78ed50e1427c90dc248a15f341b857edf19c15e7074654a714875a66115e31822c598d3eda1c9e971e8a67f71ccd10efb7a14a969690ed484a3bfd18a66f999d4584b2c238c9c589c13862499302677041c9d3b0793830a7dcf3ba0216c7f8bc5e2d8d4dcae3f93a43af0b8f86de58b84c90ae3e8b48f3ac19123f064c2b162596a445c0a6e74a59264d58aa526fb2c8b498c71121065f43118ac5ab7be0464e8564c58c9d5be6109d781931c29327b442c9f8199d11c96d1d50c49d38218377e83788e2348156cb9c05d93fe88b325d6257ca87dbe30b800,
0x1b8f91696fe62875fbda52598a2d2d53f96ad4a559dff3956a9b3e69df6b7d3be11de605f364f62ff5073806f3ce0141ed593fdad3fd8c58fa9a9f6d4e3ba969fcfa3b27e93f64f08ea749f34c9388c23694cca27773a87c399ca34e42331bed3705dd625c60bbac4f4c9,
0xcd093d791f92420446d25529c8f2a9cc61cc14963aff05b73caa554df02d1b7392ffd9c7e,
0x26363fcdb6b28c06016cfc5d6d6516bf31805b01b7ec12406d008fe6732aa52575c52480e5b4d40dff4d40e20084ebe2f5ec0d847d06bdb552ad55211f0f6abf7ebb662cb7f20b57f58b5b315aa22956ab54f9a01bfe31523631521aaf7adc9fd7adfd6526d2942f145b0b16c9497357f5a75c9c13531cb7ed58a3524826a92ea53562ed3dc349741c516291acd6058a31f0475f6d93d19dfaa3485dab4fe69,
0x68d1183b56f71fba7c78b6e3f78f8f615374d5eccb75581460c5a911ec8b077007b7d31da505f0c75c4669969902d3338b03828206c3ea3e2e09d58587ed6a3c1c06c1d116982d28bc1890e906a9b6d43dfe3cd610f8c4f6745874808b43d7e8fb468defa96eb7edac7ba913be7afb39292dbdf3a815efed72a710b6c2c01db630076c8d2c8c70d8eb3180e8ff6671b3f747f2df29096cfef886c71af436e0fa33bf400f06d46b63ffba6fb51aec87a753aa17ddd1792f74ea34d94970f4ea0187a019d7b2a593b5517ba7a9d545febeee8f42a87aa2f9255e81e9d68a3435da8d5146a83b34d6ccd6f0eab8a2f2c1ef452e895e8bd158a8a8a06eb45da5168bac69a2f7483b2858ea2f17ba90e8bb1545da5d4ab9269838ad033de4a630d1d4036,
0x74d644a13facdb0978711baca88d97dde56b28c393873d37ccafa4aa7072346c04e7d2e9112af442d13a7d3951c8e7a34f15f4b4ca93e0ec2be733969a57ef8272ba2e990f2cb49c7e2e8a1f7efd196a2e0fa6e983d8ba0272d834596e959e982592ce8f42ce4c5791f1674967d32d59e82d032d59f4c565916e8fe974d14701b3a88f8742847acbf1c,
0x85daa14a1d57d42f47f429b10963e42346c8536a11adaa47f3a963e316089c96,
0x2293d8ae59a93d8a12c572d4ee9ea7ba255bd714254f72b7ada354c81d1ea52c069b53ad3b9546342114949ec0a9715abb0280b5b1e34d76414b682188f5657d1f0280650b9ef90f43e2cfc8de8f8b3f6eb3c82b6b8b00fcc1e0ac1ce626232d032d21c867045a0b627219c16292c50082a27218b455b147fda3d265c4df928da5a5a28ea53f066d433c08d1e197edc0386596683589abb7e297fdbff1e4b5b7f4b0b3479e806cf8f595b696a07aff8d80bfc2da1e804a6f7fa8f22bd38a03410ccf36d4de947878deef4657a57605016965772c71f8e3a652f16d77fce9ebb50ffaa4345b3077cf4876ddfd521cdfe2194be1addf55d4e3bd4fb5eb2b6cf9fcfd0d8381d4bd63b9b64e56f3db9396f0e9f5b0cbc984ef95f19812f6e8431b3db86b6bc7b655b64576954ff5a7cbbed92a872de9ebe14176f5a344bb56ffd578fc22725bd219,
0xc042810c19568429afa1f92abe1d4aa05e4e5a102efa69598f0911897e7c9c90406441dda9bc865445a6160193a76cd3d3680347ec1a69f60bf357d336dc114071f71a3a68af82f6f73212871d390d06e4e6d8cb42db7b7b81990cd9e873a5b5457406439d23682ee30188982785e94e4a0671880ca0af6d15deda099218e4876ba5051c9d4866d9b00fd399905188072436cfd399ca04a894aefff983dfdedc52c4a60f307ffc73e272d88639ea46e7a62d057510f509212ab4004638aa034ea42d023a23ba872d341b34a2d76d2d87304e9cb00f9aee73d5c10bd39cd77400f595d77e9e56ba8560c1caa159ce104237c23a3836cd109a60963da0cb63288d8619ef8cb330707a1b4875dd0c1fb3fe44df8a3ece0b022c75dc28fb38182ed4e0085f74e194ea75315d0f7e8eb02899d4eb89ce6ba506b139cd755d8e6bb5d9a8d0e76afd6c8cfd6dc1e89df3ae8db7a75d4644f4463a689db4c3603d3e805e9ce744277a0208ef511c20b705a4ae98117be13fe7d5d35c167e3ac94ebfd25dc39b92d25ea968219d4f53aed48b708a6df4faf9bdeac1f35a5b3aee4c8216f4c43d70cd6506493e051db805b7a6b8e9db4b34ea11c109048dc119561e1f73ddee1575dbd30a0fca3fab23f6eb9f6e51a1b61a471a156d9aaadfaee18e1b655a8da4b0c8afd46c5511c13307b571a755b688a12b022d1d4b86d6cd100c7e69fd3205a3f656f80fe68f33a9736bd43089708865f207a04f6ad5804a09f4a9e9cb7e21097a6e7a60e93ceb09e8f4d27ed7ab6b41e432296fc03d316ab79d65aadfe1ba7f87570ec9e96e0013a72ce981616b740e4d8897927aaf4f58429f93911155bcebd592b6c4dc31cb8639277bf609b6d5e825a68873d471a2e20,
0x3864a9097a0774463d787452401dc909ecc0b47f24b95ead1e1d0ade15f661df6955a29626f95c0832c39d0c1068cf78b7676d9ef41a0a76656f31477c65ec2f027dcda1fa93e3d7d9b0b90c76852d0aec0ad94bcf7d75027bc58da7325a092cf7e478cb53d29626f199b7ceff52c697bd0874d62dbdb75b712c258c01007ff0e6dd76acdaa719881683ad59d00,
0xa938f538f5929ba92ef53767ffda4ead267179b3122f9c85e639b3743ba113693889b4896d3e0563f110b8742442ebcdda77186501a64a200692a84f9b8a419668818d1b01b7e66bd086def88f7711ab62c42fa1f86575cdc68a341411a897ef972110df8dd10e43d01b7cbad37f4afe8c81b1180c8b7cab75d11a0f699196f81be12b6019690f8b5464970b72ccd9102520331147c5ec3d893168c9,
0x8a57f3075d4afeaecb226d103582d23b2e6caab239a7a66c958c7aebebdb57463bd4b157044a941afa16d7f2b75e2c6380e0ba740ef0bf25e8654232ff8e4a80f043a23b295c5a061dfd7ec9840d13fd78771412557d709c1301dbaed4591868e09bee3f828ae53e8e26756129d81d413d27c824210f88552f8f9e103a31a08ca2c999979be0ee9146f9038cf52d1501bf6d5a5ea05f8f3164a50fa1a5e1af28f4932d2f1a0d7e49f213e56dbe450b18a77a44db1c,
0x71d0ee96de4a6dd75e00b5d517435231fe7ed6d4,
0xba8f6c3c1ae9c26031549cdf64595369eb775ad527ee2d4,
0xe4e1259a9c9ee8c32cdd715431fe,
0x3e79e32aa739f5be34265fe554,
0x2889dd0fe56d6ff0fb95ff2947d1f7fa8256757d63ee567531b257695d65f5906e277647566b93934fe679cf3d069a768ee43f3b2aa7cf3f95cbb92b6e3c86d9b9d5f5d4ca89796ec923c3793b4acf07da996cea25867f532d8fae5410427c4599a0d66d87a0402689f44f577a015727e4a,
0x366a91058259f85b93f5375160bc3f6e8232f805b83453f273ce16fb6eb1c531648d04a62afc8e5a43353df0915788c8c58f3c81696dce83b9c44b0b27be238de15fc806b35ba8853618215fdfbe8871fdc4f7f738295890434892dd878263a085bd9407c2dff32dfe5b7e04e528157e5b02157d862af52c6b2d90bf94800314cfde50a682c9b99bdd94a3ba535293bee94f5afd29a5babbc04ed4117f20f89178e160b6d21ca040815df703bec34164ffd96ceb92faee82c364f96d2366b71d6dbc4eacd0936da9b04a4639e0fd9aea65b54d81d4c59ac323526016fc6f96cc7020e0c8f35a0c374df414d694f9896709acfe30d9ac1bdc83a532ca,
0x3fb84e56c007de15a974afefdd8299b92bae81e541b6f15083299a802b5d1f7e54b58731669ca4f5d0ae0497e52ce6fc39a57e551d595fd80e54,
0x7737466336df1ed9f21a830dcf6dde281f9b73681b35bb2be6d03068e7ef8cdcf6dcfc0048b4a606d9a0d3922f7c12,
0x9389ff6187efcc5aca2a9dae665e5f4ac4be2eca59c55b843759cacbba289db2716db7966e8a64f0df974af8be1e30afc2bf0aff079982d6947457fcbbebe57647243f4ab1dc65a28d973e560b1d73f2e5c81edbae4a382bffd9584d4,
0x331b04b35999b6d49a959be2dd25b706b5d6bafb90635c6b827d97a5f7cbe59bcd158ae84ebf297bd,
0x71c3d181104f9bc4a7cdac1f3df718375e71b90f984fc3f6e04cc5e4148f14172727284e47f5b488272097cd4a5b9d5ca09f35379cc735ceacdf79ef296ef90d61766a10a7fe8a836c99a1a7463e57e06b95b330a7fe5c5c14f6c154604d1a1b7884c9de7c5582ac9f19382bcf8b73d04eb526f909fe56a8fc6f1f296e95fac96db3be672ad819af9b0d59f2cd4b6c984bf5b1b70a4c7d64e6c91e1bffaf0d923e1cefa88eec323bc0920f4afe77a579de073bd1dd80e681c2ae2210a4304e0a45fe50d,
0x5759acdb6f104db825f193b0e138ad87dd09b746506325cc98561309a0d752d85427d9ec352d9363749f70cbd9a6eab5b2b2b296cdb1c6ec33504b59ba0d357e5afa5f99706c671b5dec03531f6e7e09f28496bac7e31ff178c27182be55cee403359813de7c,
0xc0b6ecd6682609d0627d4fc7b750607d9589fa39acac9e0a5dc1f9a32884276c6d6c09eb04e54266d22f6e00240777f66fbacd9ceeab64ca1d5bf974912f4ff842ad98932cbab48be13417cbb09b86a429acb82785f03ab6d2f15204f07d2059703682fed70f9736fd7b5835b56d2aa9d5f5438ff0fca903efbfa8af750127a7e,
0x3aee4f3cdaa352f199a6d518105fa96d952d72d8ea626d8c6dc206826753ab6584fbb67bde12d305b0fcacac604ed826c3d93d452d1acddb61487d9406d2ee0d23cfd97a4d1adb4006d2ee08c6db6b3743f97083d303684ff81bb37bf9b7fdfa004de9818b378293f1f9910e7e4549ed686c9548d9704d438290b1ad21038274099465207a185408cc9c361bac85c57d5ba4ecda092c866bf558cf46d49e32b3d30d664c73ffcc85528cd7cc64a0dfc11dde295c54a9447a2024ede25bce3526bae8461ae66bf807dec24b15f045f9e1fc361acd251155b9d9a13ae2073f09465d760cd1509c68aa304e06166d9df0436c3ff328ab4771b20f0c1ddf99580fd21ff8c383755173f7cbc55037717e34230814ead8b3f5c8103895192be2f4657f68464964fc42aa2f86eb4da6d254ab32046dcff8219310838ba4f2dcd846e70597d5b50c41b4a7c2db4526c2ada87f7e0c99ba6d1af264aff207fceca32850c7ddeff6b75081edbf2dac5b58d6c0c3cb6598ea4c687050b4b6503db30c63809d4,
0x189fef053e4fe1f933e151304a821ad61ebc5a76571513685011ff1131008ff2ac0a7f1c66eb1c9c994630a746fcd7bb99b8dbcac0d6e08f0df0e023771cf0f0d14fb82bf302a927b8682bf3b2fc7de017fde3fb5fc78a7e4f9f9e371657e0483bfb302fcc2b41403bf6a2578fd069fcc8b02d7706ed7f30683bf6a5efb9df21a14a3ab888054837bfeba039fff1ce2db7907bfff03fbcb4dc489fd13f8530bb8a64817575c7a672976d711014fdefdf5f02dc277b199a96f22f5626,
0x755c7103eb423,
0xf0fc49d9d3769b095ef104dc4275962ee70c13a4dfab209b1046e1af7e6d188867459b1687f139f63ed073a11d4,
0x9ff5a3a5bf8a9386344ec2423f229d13bf77c2ed01b54ec2469c36eee3371a70c24b89df87f1a774eeb9ba48bbd6fc77347f122e5bc1308ff331,
0x78b5bda69304c13385dcc96d93d6ee1e6e08cc53b49d4,
0xb2d95d3baa0f64fbc8e719b3b965cf7f6acdecdc08af271ce30c79b759fbc673a4ff0756568ae73a1fdd7f3a6cd,
0x18d396efe09757ea5e35762b1509d6de,
0xba52caab2cb81b6d655c1a1d8bc92ebc0dd104a93177292b78b37c7c5cfddf7e5c6a45ee9c690a06ecdc584a7aadf755b6e417d4ae907cbe02aab5158895f56257ff5f077e,
0x1a979abd35e66ef3a7e9fa6e2ee9d46cda92c81722d75810b754536c17ed94bdda2e0e0361a566ca168a75bac1b0fc07ae346dc17d9b61e6d6db124dbb083f61f5379ccff33e4083f61f15eebe697eb2b37007bad794287a6d25ad5361fccfdf77386829ad0549f2d909927c8b54b2ab654dbc6e827dd40f2a1edb517c5f199bdc85d6ee42f8bdd6333469d3f977af9756c6d6316ef4d73d35c66717f4d719b193dfadab7ad566e92cc50be20efef1ed251e34b2fb9c54a8d37047d067a4a8afcd9,
0x4e7bb2ae9d94ebdef36f8e856ef12cdd517a741cdb2be1edad8b345ad74c411d83ea5a7bde6d3af7bf623b369b315d20e30e61281c73f957847dedfc76594b78acabd9bc7187396ee6e9616eec8f9cd07c3f166e957416e16df7a1779fd8fdd56766d6e3d23fcb3b2e8516fe5e,
0x10bad7ef13106ff1c1ec1,
0x1bc78a6df33d966a80f4dbe40799ebda9788709f5dab20778aee0366c07a6e87578f73fbbfbb342443416e096ad0f5ada282093bfb341a0f5d52c1375fce9eccddf92fabab5b3dd07943a5f823ebfb8879580e8b4dd05ef75eb29bea84e4af74bd1548515236ab6d06c55cac5505b6407dd4da46d98debfd17865494eeeb8f6cafcb013ca5,
0x37b91655065585b3f68b63ae6b9096e03a795c8d23dca96ca5a896e919b7f4db74ff983d3570fef4e40a711fde9e0d2f578bd6940a6d209dffbe9d16970b137a779561fedb294ba12cdfed001835d3034772970b160900de907a8599bd401f27f7766ac7e4e832c81ea88e01829d8b5168de00c9de8a2a12c0296840fc83f90567fe2cf828a0592ea9642f4dbb8a6de9f1759ba5b8aa54174f598aa5f4f7159f2a582be366ac66a84e2a0dfee4b6e635fbe0bddd5b604dfbdf9d35e82bf7ce570b1e0af0960fee5ede82090960f2c7a957bfccda2af36a53e2ef61760fb98466f15617f0fff38a82be13f86cb335068,
0x16dbfbed558d9eafba5f7db4ff4bc9df25bd1c3a9a713701fb5986f577f2bb5dfe0179060616cfd5d017a2acdde8377e8371978115ee41ba7c29baf2f9062b69d071dfe1c07aba6ee97bf7096,
0x3359a2069b81be2ac81e8021be234c9d5905f19acdf109b610f8f981ec9df025638e7fac709b641d66efe91a01a8556868d6b6b1b5f3b37e5c25880d939feb,
0x80d9be9b2780fc72b81ffc84121ef2bf7a0f795fbd78889666a9b337f15e6d6684f166266faebf15fc5f17e321e657af1906dc57a87c8e5b192719d5fcaff4add59d63f74b2fbf00fe82b1d9a66fa97f3cb736907c9deed42f771ce29197803ffe6c409c35ea1c79f9d6efe361ec1,
0x18db6e976b9ad6a915569017304055a289648fdad5175ae55289c1,
0x5b5db5dfefbb7ddb1edb63dd6ad4d3871edb4fd98b13867eec5c77dbb569490bca9572ba9efbce76cd65753df79ced9a2aea71ea76a71ec77538f4c53adba9b96a642d2f9980feee9d7f776c81ffdcb9bc552ea9bb56a484a4805ca3b8ffdcb3e86d7308d7316ae78d92557f0d1ae1c743dec8e87bde4e8f2cc1,
0x116e2567736d76cd56bae75ae5976ee529e247cfe2dcd87b6e0ca6c4259f3cf3658a714f14f3b6da6e1be0966cb45,
0x7475049447623876dae06d6d001,
0x2892aa253969a2b5b53052823e448a2f4c6894175128bc3171cab152bd6231ca2e71a18af955eb10486c1c1257ca20c55d144af79620d132a2467b1f32ac6f095f15f61e3a6c6844a05c5ebb725f9e58833eb4f3ce5c61f46d55d3b082849215ea8f8ebdceaa97b4d7ccece2ac5747d6e5e906b7f6f63c8a6b7f66220c1e54796dfb07e4c78d1b5bfa635e78c501f74b87d7b445e833eb4fe8d83f74f5b954b9f1faf58a83bc868982ed,
0x1b35934186de8135e9542e2e880c655d250c649aea3b4c6b90352084fea29a90b096dd20803a5adc142f2bf84312eb110c52a200c4313276c318a6b5c31a2c12e6b5288806a433b7712aa707c530761d5ae6e257fb933b7e88973e8f389e2b83fe8c189162784cc11354545657fd6c6751db41afd08649ad4696ce6d8a8bf6a3a995b3060ece6dfb63eefab658a0bf71a80ab95c6b5683a3cad2cd70ca32afeec41b0cb86948069120421036c2aee4558e552675ed5b0cacedf69ac81dbd9bb2772a7095c728fdddb98c0a349058efbcd61d79a4603d2e7f501726bb13f723e388edaaefbdcf23d8f323db03cf39fbaaefb1049fc8f6c0fa09df49acb8ba0d82a46637fe40c174360e6b2e8489a46449fe710ce4d624f06409af4935991744bf535847f695e79bf64412baa57035dbf856cfb2ff95caf94f35c659562ed,
0x2badbad71ad6b9d69c7f5ad72e36d3ce02efcd88dc0813b67e172662654438ff2add89956dff7c1c974cdb6bb4b5b8218b94b5b450631924e010ac363725e2035151b0de5768305773a2bb88974c8da63f6e343bec4b18fa2f95daa0ebe11059bbba55,
0xd6980286d6cd09466c174662a684b5ae1d6b06a2d1bb198a2e882dae09146ecd60e3625e588963e92a6be82452d58ae2e9f5c57d95702ae26fac37c53f2ec8f9abecabec31117d0ae55dc3841681136abe205601fc5f5c492fb4f70e104710960ebfff5be6eeed957392a3352eed,
0x6b529da95f16e2257189cacdab5bef657cdce6e87a0dcaa04b019ee7bbbca12e2e04a18972e6987f817f87feb9358b2417d8b2d8fe4c84a1feada9421fd57ffbedb50bab943f9605f355d348523e918c7ebe7633417e8712e3b76d09840622eddb683b6d4602e1fa1d0bb34af8407ad7289535aed257b8b01b7c0661dbc2034179dbd9154c5e70caf33531dc160db6edd95b6caede563dacce,
0x1c2554716da9e2ff9838ee3a1aedae1bd76f1316f6a316368dcf3a9b86db54b52d83dcf43f277bd,
0x18e0d975b8511c7cbc98b83f551db4258a148b1ce1085d95c706a676d411c7ada8c4ae2753eea3ce38ddbca413429db63f2c1d6b061b551398275b6438b8ed30a86261082a238b29767b88b6ed30769810ed902185b7caa18b8be47769da5d51c6a6b7c8217b9f7ad0e8982f049f277d37f0189dbbb701717ba965f2f02ae852284e3cafc5c1e0fa8f5ae3c516e9093e6d2e2ee0d271db7785ed8b52bdd8e0719c560de61463f8a0cef303d6e27c1b2dc4b3f2bf358a82ca85f413c9258b85bc217fc5d91372e4e42d7159d4df7313e8982aa3a17d93d958aab1b82df27cd4b298c189e565ce5cb079889d9d51d97c54611c792759676c882ddd605c1b2ee61155a7f8cf05f8416be6a362888271,
0xf06291f71f944d912a3c7622ae91ee365c47f67170523d8b92f11f537e2c47d4decbe2e5b8ee5ba8fc9db1d628165b0e78165bf2a8dda5efc7639e15b471e7595cb0ab6873f63e748b298b6856b6c5b73905daed9de551f96705133954dcde3e18d84e5e7de20f918e0eb4f389ffde330965bf3e636dc662bfbf3f65d16fcfedb8d7e6233826ec4fa9136e3378b8f88e299,
0xe5c904d8ea1438db54274fb427df0b5c09a62ede270f509dc5956d9a5f76173b78248471d93edb6b98789f5418b6b07134b4b5c2b9cbd6f8315dc2254604223838fc042e21adc12ab6d530895df55d0842abc10b6d5573f3b8a80312a7d00e0d026a054540ae1550ebcb30138ab4e35bb1d4b58c1d717075b5db1d4beb5ae35a625c5d2f75ceda9adda88cef5055f03ddb535bb1ce885f138b82b9857217b876778cf03d721233da92b370cc83e69d3e74ff34eb7b68e9fda8cee9f0ae74c9f7ac3fece6a7bb153dd785bf98575e2a16cdbc0eed49c38ad30,
0x152a48211d62c7b2495230a2577d383ae1e2a8c04707512418fd6d783a2eae91ad313135136388e0a89b1099f21363ce7ce776a21c754b5e0a823842fc2d1558f0816aa4426a001b0b410eb5b5dc2dab4b4638168058173076b0ae2ee16d5082a30b0c09943b66a26e666c53bcab57aec7cb833b9a93cdca9ab08df17adc28e6e35c63547d613d68238cafafa9ac27cd54cac27900cc872019702dbc900cb816e70b7f3629d413ac78219d63c0b739f9f51ecb079f9894442c1e54d035534d9e734f3624fe71b5d06fe021e2041f9d96219bd152e70010cde8c1570da76c666033b2b6433faaaf0ede151c1be34c08095307d602a60626382aadb8385f4052a71a233aa71a10171760c2aad6fe40b82bb061547f582a9da2deca08b7f6316a8c112cb654044c021c6e0c76341e2a6160f010c5b7c787a37617bee023b4c30bfc04316d617bd30d6c37fd8faf856d86ffe0c78c2a8e02602a8a89155494e1f249ec258bb444664d62a16e6d58880cd0aa9096dac7b10a335c58d3d8890925569d720bf1720a2b7045a7fc420cf8a100926334a8ce8b0cd708370f9c7d70880bc3d8bba892459fb87dd5d5486ff9010edc24754b8bf93a5a62c4fafced6d57b22e2fe42447cfff59cb476ec5a8fe4184ea8fe2610176bcb8ccdb1033320cff30295573b5aac1a9fc6feb91307540b110016a8caab8ab84dfd8a4dfd7355fd5fcee102ad5781627062622b7028441f99ccb8db822bc111cdb5033c1405d52ba4dc815267d5788f42c34ce55b1ff1be3c5c5e51baaee22be8f63e355dda338953f2ed,
0x163e94f7d27550b2be9d167078bc44a91daefae0fceb874f463fb1c511c2704120885f84e01f1535be56d26b8889ef15e60d4fa895d6df05dc462f0b8bb88254fce3b5372e1db626254e3c1e5585e2da556d2a3c98b8d4636ff65503bcbdf86be5e0dbfdcb8ecc22ab1844dad50a0aaa3ae01a913e82a817040a01c1a8cc7d5760d4710ab6571821a130e4ca08555f00ea00425b5da62250bfbc8ba17f78504b6f93e2e66086853d0ab6d750f97d50807597f8198ae2f77c26f764deedf284c3bb00f6401eb85df22ff24c85e7a935414fb8d0,
0x1c6378895eaaa0d3e5ec8b12e4af8ae41c4be2b95554d58d41d7c5,
0x50783e92cd8db6254aceb621e443c62d6b138768462d8dc067d2794419ac9c7ada0eed9bbc77d5d73ff80486e5938cf2a38d8c33535ac40c1129839d1c659a96d08e2da101821d6d03567697310b2c190763b1d8b62edaa7dc4bde0ec7acb0641db425420dc3b5c5b5731315edb8241e14238b075083898aeb4feb74ac1894184a96d4a88c1a523bf5b83607f717a2b8acd8b16c674627ee19,
0xb17f7f2b831fbf7f5c6a617c466c558f6b9bc4f8cf03f83f673633e0f71503358f03c8bb39a75b582e2f81fb493857f418f2fea4a4dfb8d16c2ffb8785c0ff0c45dcc4229e5e7fe7dbfbdfdfb8d5b63f950a7c3d08ffff5c881ee1767ffff0bb98589759586a8c5da520f425416ee75b8ef27fa9d6cca3332c29961626d316b9c431761afd52ceaebe1cf236625db57ec4062e80c47f7c768182765e72fd8e4a1807c763520938fc64b39c78d97ed175c55292964903e45d97e738aa7f7ab9b6d,
0x33b2f8a458cdf2ba337c310cc8aee973bb6dbc70f8e3c048aa938a819be38b170a519916f2a46715f4bb56376ac752c59963a965914c5e3a039d701313c00db4e33a,
0xa8b5a0e0439,
0x18ced6d,
0x768b7514a58aaec0306dda8b82ed1d6242edac3df9f9866e6c5,
0x42e2d98a14070705477525e1dd78751db64b046ada75c0b5c97e0db5d973abc5ecddbb5bcffa06813f0e8ad9,
0x7e7a50b74c5452ce0e0d48a7d6749e94fa8a2e058cfacfbfe5868ea82ed,
0x54b6a161ee1b754ec4d4,
0x3b6a1e2d43340854767c76c14aa23b6613dc28653d8a5e7a2eacf08bfdff69d79e5ebdb37776dd8bd5ac268af6d167a,
0x3737229e94f215d12e892cb706a326ae182db6d4015d7772da802b920af3aedd18380b54caa1792e55c10161825858585b000d8bd02001e009cb68c67db42b76,
0x8aa55119590d3af4edfc4ebd2d6458605a1daec85bd476c396b6a75da3b738ec36ea798cceff44d4,
0x60955d8424bbb7e4b18477fc08b510216a16d8bd9f96dcea716abc8,
0x66642118c14b3d4079960fae25c76f8845553ff1181f16fbb76d76d11dadc1,
0x838193fd862e7ed27521e,
0x297d659f36111c924fd655fcb1884661b8d129493574330faba1a67e5eb705af58c16bd9d1e,
0x5b6189664dd156778fdc7b1e,
0x50,
0xcaa696f9dd873da9a57a58ae785a2b96d4d4b6afbcf5a4059cb15a94f3e57b5abea9f54f73de7d1fcb2974b1cfd2f56a662fada07af9d7cd8b67b0f5864bffc1d0e5beac58798b4ffc7deecb70d011b7d4,
0x26e58cbe0fbb79da1a4d5d1bc4db0ca91eaef3aabe7a4a2a551c10296f3e0a24dfb6d5edef6f51936d5fb4853620ebb9fda97fd452353723da75f26c7a7a75e26d82096bcf2ba925f310d594c04da0c1b04df5722471bc7439e9dcef964d8573a65a4b545280a8573b3afd979be783fdaac55e7fee973b0ebb71cf49f62374af94cef48ba2cd538ff0e2ccef27f3e4c0cef0beabcc23feb617d4b1ebffdd9a8a0b6c557ca,
0x10016ab85755c77e5ffd0332d04b54bf53d7754e55f55ecaf293a9766e481ec5e7a0a4e2d61f2a3dde3c7e61f4af2b667753faa5b019e1b7d4,
0x3a2b435c9e73ce6ef107be37f029dfffc3f4c3aeae6c859d8a590b5918675,
0x828e875e764b8ac3cad205a23da7dc7b7ebbebbe46b8c07b2300ff8bca256f869e4ba57d7d6db780f6dd63c07c5e957dc13c4734e6104c657c36df5b1d88eb9b240d4dec,
0x1eeebcbef9e37b1f55b7909fb175fb3c9a8cf4ed,
0xf9f1bd659bd8113e37785afc394bc4b77996b89605023af1375b8d88f231d84ee59dc3f6017a0ade70c0763878980bd7d59687282de2d705053d641415cf396f3ee212b447fc6f595a03ec3d101eb904c6f79f79fc82b0ad708b63685655ddcdcf67ae6139168566eec41e85fe14016cb046,
0x27a19e62ec90c6c474e839e31e7489a5b6f71203adecbc31eded5b1318fde260a3a0af2498ebb135747af37c2825b93e33bf7cd6d6bcbc5eb2b0e2e28d26293cbd5da6d8b1f346,
0x716b01bf3f46bd8c6fb95403dd88c65befb052ce15f479cd88043988aab3d01aa17ad7bebd3dc3f63d77d217aea830df3296ebe6cefd9a1fdf3947b75a9f069fb155ceb3b6856a0f01f835dbec7eec7622a3d949e6201de4ee544d4,
0x6a89aa103869203dae85a0bcca2a7cd19f39eca1ebcd02b416249bacbcf485acc6d626b87ef6c5660b30105981f3c06243fa7cd670508c8c8c8ca1000e36320d6e35e6420bb19aabbdec408c637a0b054093a1bda4811777b01de49ef7c1bde0d01dac220bb00a84882e849e1a20b2190fc0e26c87ec05b14b70f30d26800f04afdb602720ec03f6d5926830dc7dddd886c04ebee93ececbcb5267a4831fac03b013bb10019ed649a69e5d68ccc5504f662a727cef0a9f3ca04eb5265d6192155b2a925599b606479cb60647975f9403ee5ea5d7783c92ec505b62f331e28cae89e44f4af63b45478f209fb24df8672b8aeb46bef72b0cd15f3cf175cf4f365877ac29a3cac9580d46dcbae056a4cccd1a495656046,
0x11cf46a9ff1f7e39f79d082c4d131bbcd7df8e7ac1e6f7b1187df2adede7e8e35e589876a6c6c8bbcb2d4c8b636c40ec38f3b1b1a1cea705ff440edf2f321640af66f2c5428f3ea7b50aa6d27957f49076f6a3bdf79e9df643637654daad1b8fd814c6ec9f1137254f6bb35ad26dc4d4647f33fd1769e0fe83f9b46c531dd86a79654,
0x0,
0x3d2ac1962d89ee23e150b229ebb1254ddcfbb67e,
0x62da9f7bdaef00d8a83f8ef7bd3ee4b139ec0e185be3bf56f0d2abca6c83fd9f57e1e,
0x63b0eb68e32e3a2c9b43a89c73f5b13c4c3b130e7ef475f38eef275250b9e,
0x27ab3c4be423f55f8f18093bc1e585aea27f059d3fc7dff37dc807ea8110e59f3baf1d,
0x6c718cce5f25173958976d4,
0x29456f4b57646d17f47925e01dee8fc1e2b317f075292524b793bfdd7317e8bd0bd65628ec4d4ecf2160203baf3dc363b559fe8fbae3d9d6ad642e790be24eeebe1ba17c49ddd71a42eebc756aed1dced568b4436e8a36e3a9da2e4f4dae771967b1d56134cc231b695cd78e8ccec4d4,
0x2161ebe7830216d9f765b5a8abd8c4d52bcf1df5c5c629ede5c8e874c322dc2204ebeeb83c858130f0366491ae90b6ca0bac6564b795b5c7d023205cbc7a05cbadedea2b36c04eb5a2ee6754a4a3a8dad03eeac01ceae3e43d4d6a53c50d3ae4b2d4a687e1faafa19a7922835bd8d812758d3ae5a70f5590787da7a2a01aded9eeda71f5f5ef249470fd9b3038794aac0b9b4bf4ced2fcab01a7d696da8d6d50b398277a7c545979491bb3,
0x7819d676f0fb18bf03219492cd1517079fbc1fe1e892478733ccd5658f9cf00be7c1e23f1ac59e5f18124bb237e557e3e0fdf7fe6c5ac56c1ff8d79d4bff67d47f54ff159e89a296,
0x9b3d61cf3b3154,
0x80b6f0fb3cac522625638fa11fc63c049b02aefd5358e7809e6374ac0aac7304d5f7f7a139474cb6b496f5bc03bd9ed011f85ee7a3e9e296edf8a2fba54bcf563c97f839be4f1db7594cf75a59aadb412686eb9d5f5f47e39be45dea590e0ea5c7525f5f98eadd844a4b5e7c76da2de6d6dbbad19ed9db4f5e06d5bc7acecb54,
0x349e96b84c2a9eecb5c20afab227a96d04155c7383488201cf54c98751d45b49d87342588b075587524e0eaeabed6e8c0e4c1d40a75c23ad8bd024b575584e782052a94ea63f2511bab05b247660b0a441574436719f8db5d88cf911d3a812335604eb02b2f8e5d9068e16dea60ed61396a768e504480ce405a8bab183001d27a0120f33758bdd539c1ad3cd439dcd17a9565f7f7963f84bbf0b7f7b54a35174ba5d20f8189613c9d2ee1712025d1f7f3a9dc102b5ce8f4778ffd0b2a676031d676e3fe11fe7a27fdc2f02f006b5f0e80e5f12f5c2632ec11cbf444c4e83039c296d649,
0x21774f8f6c2882f389a4e2cac814b49d95d56bce5a722d835a582b6a56766051f31caabfd6d6bcfdde93b080f6aed5ab6eb076a0fe31e02d4ad39497a,
0x3e6f9de6b35a85d5b6147317f0f3a90b9d485df9c85ee5c85d278311a0a7bbafbf0372fb1e90aba2383d8f5deef976f2c2cf6e7e88a1742a17aefd0e742f15ce623bdfbdfa3f076d77ce227342f4767ac85,
0x1052c84b54abc80dc3dd97b5af3765ed6015c70f42be51a797118a635e6d57cf183ae1f8cf1e6ade50a13ee2f24c07d9c277ca6c0692f4c9df2c366c84efaf09cead5b6c27a802ed01ab48,
0xe240eeba4f922fe92961bdcbec40e23cd1b3cbb5a6cf88c43c36cc09aea50dc1e90f2c,
0x3ce69d4b32b555badd24cc708fbabfc195dabf995adf7eafdd39446eb1d82cba4b32218f2c,
0x1678b7dece37a2aca4a89677db8c7b827ad4f2c,
0x42c2b55a175a97f62e1e5e18fac7938c07ddd8e6,
0x453567961eea15594595856bd624a12c6aebdaf64a1d98aeb0d2255b47a4fd15e47b5cf1cbd882f3bdba4fef246c39e757daf1523daf44453c51ed5ee947aea79945ed7ad1cabeac4b5159a967945fbfc19f50e574b474570772289679628a382ad046a3eb4f24540357a9425dd695c444579dab691ee2b4b51cbd06e7761cbd8691b0e5a5976551b83567f51e99461b5ac567f51fc7e3f11d472afde4dc09f500d5ea27e77439dd557b69dc26541e69ae5d05c7b76f2c7b1ea2,
0x1a61655efe91645f293b822d2751a2c22e69fcf95bb4fe7f4b89759350676da316143838bae1fda1b8889a8bac50c1b9222680fdc8725407ee29631f0e1d75c1d786d2e8b2ef2ed2c1b03561197f3f22a123ae11485132118a86bb664029d8ece9db2ec33544a8d2418133d4997b7dd4f3a032da88b09ab1c20c6ed9913642e1160ceebbddb9e225291680ca276d15ef3ecdc3a0aad60880a6bba935676722d14b037bd574dcd7d5c975bb09b9aca5fe3d573c65a4b45effa4f8298cb283b0bb865a8c12241fba0a1a350e53cc8d27cad25d7d5b96ab5d6d5ca86c0a1a4f34c1c8ae756ad75fe655a821ec8ae7ed833f72135e0a118f9e5838a7c81291b873ec3569a94f0e0e7c1413d43b17cab8c91ffdfb823a408974f2c,
0xf3c7474041dc4a1ed3283295bfe5699aadd7a8cbf6b01c79ccb69f6fecc1fa8a92661b4bddd846a27b2ffdc98cb3ca4e959762fdd24cb3ce3a9af7577500f2c,
0x128dd5a01e8ec9bddf1a340e383bddbe250734aaece76d19bb236441bd3fddeb61ac1fa9321f00f93007bd7ce3a6ba4887cf5feeec592521742f01124aaeca3f603eafdece8f2c,
0xdc0e4ade72def68640f85f8a42f17fe32ad83aac5212e7b2562249d035168f8be122c1f040f32b422e588fc1af7b287d6fb717b2035e5a72e3dd889d7a3d5ee2d0b532b71288f17ede8e47e979c4b7c80efde09cbccb05ac805a473ff64f6f863b742021cf7b7a0695fb00e57ec0301c57960295d945ff84f601376203d935f203b234f159d89,
0x52e9594bc952bef751d8b4dcf07df1b019881df4dcab493c70bad5bc24dc69576ea7b3d2d5a35e80aeb79b7306bb00dd4ede7405294bd08ef7e89,
0x14d79edbc1cf5b4750575c1e1bd8878e6125acfbddeeeb0ce30084911def07d2570fa4a4021fdd71e047048ef00eb5a4abc0645784655f23e244179567064ade71a3468de510aba80d671175f0a359c407a03e559c4480f7ca9aed4d0151f77c345101d11db505b8f9f74050846e0882dcbac16e533e6ab5c012acab4c7c9ad0b3a63f2372e3422cea0408907b450b90474d530d047abb4f1dc6746371abd5e8d710ba368f7183ee3e157ba0223c3dd429ab9f7ac02c1f008bc86f74281805daf029f31a6ad83e88abb4330701c0819b45e7907be1e3a294659e11dab6acb5f87f0d146284423de48a50474a68e18388b491316923e1a3b4722c8c6bf6d760fdd064268df9fc0fdd0642a0e0b032ad0a1a8df7b20fe1974c8c9890a081a45cb9106513251bd72287bf53ee083af387d7d547c2b8ba88f2,
0x170728e1495fb8bf78cd728986af90512bfacf858ebf7ae937f19bc0e7cf211f54da680fd9b0b3989e911944f79c88f7b6e748f8f63dc6f88dd4c567a1768cde6157803b93cf2cff28e8ee2dd80532e52245e18c4ef9d059ec7fc9be4639d7e89,
0x340e72e68bbeb2844c7965dadf13524e2ba68b8adcd5f942595c03b82860a222b9ea895710a1eca24181629ab5ad44478b2441c508c517451061dad7a7e0f0fc095f1f55e41d760d57873b00c88820f0b51a122e1e3dc6fa09076fad8d81518f6e37d071be41d9d885bae1fc30701eaa50c0aa479dea35dd8650870fbaec671f001277e718130f0ff0f02700463e1ff98eca2113ece1eb3da818d822d5d77b6663b0bed32b294340ebacc711dacafe988c7c182a129a,
0x83ea9c6a5b9b9b1b82202ccef112e48ae5169b5ac71a89349a4d3accb556747e59108c8a27e4da3f2c4609730973e908c6c86fa5c9811fcfc68e0c7cb8644ed3fe088108f26d14bf2c4473e30be8c01771aa45b85ce308b80a6370ab089381483d698dcaa5ca27ecae25767bdf7bdc4a4afcc56e6e6b7fae3e7ed81483fd45f959110c2a1d95e2a9a5e2a2ef194c4bc545de3298988c10ae6cb8ae0e6ce56d92e4afc11285f74af2a815782e20430aeabef84bef75c22ecac210f8595d503bc2c195d55e72bf155d9c045854309eaea3c0eef36c957842f65e87b5af3d67a7154a3d94aea8ebb3d9f1a2aaf01d9c7e0820897143000c888ef5fbf0b183e88bea250b01c14d8901ea98f649b71f67c38b8e7c876550fb74d61ec41e3c2501dfc9d4d796a3080a7972a002a166387b60dc60740560a2ead501e085b950357876505d7b378f85d7b3899c7958575faa6ecf052da6b366e352e63fb7173aeec71a963958233ee275bd84745528957b18ecf8208eda7b7f6755257572c48e8c20dc8f76ab398c151799f2f83f117f65ede0531b581ff11eb03125f5b40454e0ab0b0607e1b81faaae98923a3c78d81ab90d8fc3cc20ad72bd6a0e15497ff59cc0dbfad57d6ed682af19dee7e89,
0x44d30653d0126e7bc5edbaf83b0cf17127bec02d0c3d276a8748f905253f09dd7c6ab48ef2894ce5473df147db7ccea889589e888728ac6814833ed9af8b238041dcfb0ca0916159ecfbf20cb37d93df6917b7e803b11cf48b0ce7ad3d29ebe08bdd379ec22fd69550bc0e5ef4d9be83e3dbee9267ea9eeefd261dedf30e1d9554a3e838a9427be168c79553da9ed4f776eeeb5ad5ba63c15057d78bc30e3ddc74e38702beebd4103f60ae0272eb6d6a93c8a7ae912,
0x3aef39d77afad116fdb11755614067d8eb0e3a,
0x433fdb6227d8e5a27f4c54eb8b4515cd4d1ebfe3f19fd9bfd35ca351dc437e52b81156a21d06ecd79e4bf9dc8833e71b852c63f717d9bc19fb47815a9755987c1973fa5164450b420279850106f2eb27aec403f845d8e7dfdbdd56a6315a51e71d82d83eb60cf7e89,
0x8d7bbe3c9c59bd9af342fba02e5ac89bcc0723994559959e021ce159feea8c938cd7558d4b3eab510e567fb48a6bf7703dcc0c3daafdb03f60e91117957ec1e88bcbb35bfbb92acab3cc8dfa51dc78e298a97540a21cddd76e40a21e4838a39e73b6ecdbf977aa1c85c4977aa0efd18364bd32bcf7aca387b24a245,
0x1443ba1f5f7fa2fa9690d347e2a0f23c976b59a1bcb81e4b806f391c4f65cfb7c527c7429026713917637e89,
0x17cd54b1ebd41d63febbfec7f8774a39,
0x9ef8ce3e6,
0x68bde5a948af36b7c00fc0c14b03e3e6264efea44685d9b30970169620138c68136cc13a9734fdaa12efcfcce241e79a06b589,
0x6f28bff3f66b1d6e9264bf9eb5a2d13ececb1217f9e1ed34b3f44eec35bad8b42a168b92dd7b57988d0b14046a8b38d5ded540a5eeabbd000cf3d5de356af673435b182611887d4bfabee21ea161a9d89,
0x2abf14fa26f73afc70cfe3d26eb7b62f7dba2bb18fc72ae0b,
0x42331dce1a9d89,
0x488658a28194b3c80e3b9e8663a81de6422624790dda47679641bc4c48f7a3e79123da243d02a01d0d0e376,
0xfc028902cd7842355e10088a1445449b551372ae4ad243d3344bf1b491e125ea137aac4de4ab2fc94ab52f526b12e6b6a7b6f6e23ffab35947a57bcd79db63d3426bdb2e88a2bb4d9f6ef9a501c8e51d15f83b508953e635fe5492f113d7e1f3d6d3a9d807f9de9db41bbea837a33cddbb685a81687638f4356275555e0,
0x1bc9323c047490008f3b68,
0xe224f55e27cd27a3f8cc74bacf9a06f540c3dfd7f38ebe7631d0f6bd55ce8f2c,
0x82d174adc5c1b7de918291823a8dbad09445a3519a893112c48dbe87d680f13fbf1e4503,
0x223,
0x23a83439e,
0x3ba9d,
0x105,
0x205f189cb4d404ba652896a32ae3e07d6a945933,
0x40a666571c5ae3d174bab3ab9ee786d24efd74bea50c9eba4acd571d488bfda0f256d2c165e48133ff665fed23e8133c171d7dbbb52e032ca,
0x6b7eaa32b299badfd54a151b77cbc9dfefaa6679f4,
0xdf77d357fcbaea079ec83e7bb2d61602f78f3,
0x1eb999602097f04620a3d729a56fa097e85adcea762b4a94fc9d7efaa6679f4,
0x1fee8bfdfd7474,
0x359074267a199e82f5fed0959334abc4cf0bf2b179d4108bd7c10415235a47482a67d33d9bfc148e9e5a2f13331,
0x7fbb0e1198dae699b905396b7fb467ca31b467c8169d8aef74,
0x32b684490168b76c4aa1beaab86831ee7a8df6820fd6075cf55414266eef7b434cf79dd89334f3174,
0x1c7649a4b5b4d81863bf3a75adc779d20d8d8d6a74988999fb454a5248cf894ab849731355333d435d7c1599b07fb90f83fd944cd334cd75b0ff6ccf8298a33ec2c5e4c231828f9465d7d91f6c230fb8da20a4aeccf717f79667be70233fd9b1fef86b50,
0xaaceb37fbb19d56ee7807664cd5933b1b59eb87a2845847637fd8c999e605b36f3e74,
0x19dda,
0xda72d99fe5d658ab2ccf4eed607,
0x6748d1aa0f92ff7fd3aff7e6e9d52da06,
0x33a9de6,
0xe549f169ce12553afdad,
0x1333a,
0x216eb8bbeb1458b3f1aff6f9e485e6e77c7dc7b,
0x4b5fb62e8305fdedf96411aee7b146907b9f242dad1adcff45e07c0e85cea14594933,
0x133177fa1cb7f214d3,
0x7e,
0x13d16d1f9a179c1d1be0c5bf205d143fdc97404606200a234586225b5a5ef83,
0x394ccc6bd8e48b55f4ed04ccc707094e2efced67fc18472fd97b0b121cce3fee1167ec5397f164b9b95c2de15d0f45106c7a907fb96,
0x3fde88cfa7fa662d55ff755,
0x50798efa999894317,
0x4cf19e99a2c4542c2ffb4166a32767371,
0x3434ce693bf552d1,
0xdccb5fa07d32b5a5aba5cf43,
0x675e9f13786eb9f4,
0x416abd0e3e6de,
0x3a89a994312074deedf329c94b71ef3b9f71d8acb738adcf294255143035a6959479b9533,
0x1fe93137faa32ac20c1814773ee3a832514ca133ca4edc7ee7a0fadc73292a0f97d32eea07ac8d1776408619191ebf5a77a6f97feb152499be4af27bbb9465411afa077532d420cb834b5947fb06,
0x11c79995c7faffbba52923ced37ab94d3babbb,
0x229cb7cdf77df2e03375f218d9e6cff6dcc4a1a2bf9457d,
0x99b97fec1a439625e079fd49587fb310d352385b3ebed23f71d7dcc7bb7eb7d54eaa2c205a54315bc0b111ca29d,
0x15bbdd0e359bdf0c1e74f3,
0xee7e0742bcff7e484f8ccfbc3ce8415fef3dc2b6bc056d43056d786f9e1c67be0d23a4ce2a53a03a467e2901e70cccf8aacf89df201e5394cf35ce08f2b9d079d21414574b8378c08,
0x3894f29d33fee83f87fb237ef18dfeae347457bfa67c72f4f1213be425,
0x3c7b3847ff205da1824b458e87a21824b07b78a181339272ec05054d1fae44d7861ee7eecf3df498f352ff9ad0c63f16f28bbb66,
0x286d7b68d1742f1c15773fbd7ac0e49d3a799d60d120c325179303c6721dcf9041cba0e5c54ab9a688607e6aa72fc30b6722f7f78410df41520c1cce2db8696e5b9ff95507af1cdc301b58b082b33cd98785afa5ac16da3cb2a24ec5db4d1d28da9aaada2a5ae0b5bef368f08087fb,
0x104ceebdafead3d9ab8e9ead6073cdcb73564ccf34f773b8eac79dc720eed4685e01bfb1875a0af6bc7cf29a51777754e987,
0x1d18b374,
0xc0db419cf2b2e0f36a8a77efd4b9b474aa5555a351a778378717847e5368f03f4,
0x714ea83fc6d0e7dadaa4e3ef29a9675ab29ed194bbd8ba50c742efcbbd73aac545df94f0cd5cef4,
0xdccf3dcfc5c380b51,
0x72bb3267c1e729dde,
0x0,
0x37d2f69d1a12de,
0x1d49216c795d7335f149217fdf156bcb524cdfd99c5,
0xfe,
0x7e,
0x1fed0a8586ed73cff743fdcd58df91bda5,
0xbdf0a57ce5f406435e0998bbcc73ba5deed7419d9ce83efe,
0x514a37e,
0x37d4ec7b,
0x6750b0f79d7e,
0x0,
0x0,
0x0,
0x0,
0x3cbf3ce9cafa7dc7787d,
0x174c32a8b12fd84e7f467f071508587bde89,
0x10b,
0x1bc9d,
0xf8f48d790b,
0x850b5e,
0x2cdecb5a8723b372cf00fbb1bcb0,
0x10bbccf0471190c7b6ce2369711e89,
0x50f5b83d9bfa7e328643aaeeafd61e8912,
0xb1435981b38ef9cfff4f8ae30f2b6b727ffae1d7f4732a4f7ea18f4e6aca1cf6f297aca1fb62a8d1d,
0x470172cdcac823e33eb9cb310ff399344df51e589,
0x0,
0x0,
0x0,
0x0,
0xb23a69e6639,
0x10bce8f2c,
0x113fe2783967018b20659ae7cddefe8a85,
0x2abb24afccd4b9e9cd0aac59a16fd92a2dfb74598d23b5af8b988d16780f34ef50d2f4b7f0f2c,
0x278596216b1efbfe3574b1c5c6b65ff471259bbb,
0x164f2c,
0x8659be08659ae77912b225aa85a3caa7ae8667baf75ac716acdb,
0x5a25e9a3fa3f82cd0ac0542e8d69b639ab0158015a3c0a41a3ff25d1e59d536daa59a3e7a7803e16d52d12b16354b4f336ddf99f07606239,
0x2ce4b89ea966ad61e969eba2ceb1596de8,
0x138fd61ea170365ed6275ddcb3317162,
0x9ef76c5eb23d97e59adb597e59e758232c,
0xb29de6ae96be9ff4fa62ef04e2ed344f6bb2725945f3779d351669dba6f34f9f9b494efe6f58a47c9289e9bdd20ac7cfb5ac737245d52f37dae8a533b0bed60dfdf3f2f5b79b0ed7345d8ef6b7ce26dbf79ee72871ffb58b4d2c44d7253d9fdae68adc1312767e843dc4eabef675f86dbb69dfdad3a626ba54,
0x1e6e224e76c3b9b890ab97cdacb24e0ab0720f75eff2fd50b8f685874a1c4c8783e799581edf3fab4f369d736f988f5bde67d2399e66f9f9b162d7ee6dcd8072d4313d26903fd169610b46b76b7ea8d7f53544f45aa2a7525d734ab9ceafe6d6863c75e6b3ab52,
0x2cccf3a398bcdf47d14b291664acf124744d62d2274ef99acac964b37ccb328e6c5b3331f374489a1685a175949c4fdf36210fba967ce5ab27c2c5910f2ccb2267dade229f5fc590ba23e4eff44e8d4,
0x4ec7d8ce5b7f6df287efa828a019f33d7b96c5b50842ace260621a1269a063e716896cfe86e7561664d69cd78eef5f68d0,
0x22773c76545195cb950d12aef12aeee451a50891625cbd5b4b2c2c4d33d5435785eada9cac9cbf5ca86a208431594e4132a2a86f0265395ea6d94f5c27de2422fd7292884f8ca7ae3ea54897a7d5ea8bd6faf928868484fb6047cf45cf9abab91ea9154df354e44fbd9fd590a568ac50c47da2b086848ad5d91f74977456346c3975745944dd5b06922edab6aef3dcfb22590fa918358d5841f73b93ab72b27cfab72c9f9d5b924f12ee2527ede5d90fa53b28aa88bd8611d6fee05da13fd5f406a66d7580c5188d31f2c6850cb030cd209f819775ec09f7572edab827c185da13f025109fba2f687aa09fd9e2f40df3af48424bbbeaf4870bab60bb7cd62cbcd09faf7de75ef228949cec82efab0a455ef4ed2e2104e59b39ab0274e6f489434432feed1fbd4dba2c8842bd74e55103117a50517d17f4e5287cfa1e44d10ce8be670c1145ef312cb30ce55b34cced9a2858e96268d2851667e936037d3be9a0410b0cd0fa486758a2682c4ef504ed789a222d0a222c4d04edf7fc94eff67fb406109921962abd,
0x12195fbc8d4452105ef8a3902105efb21920b9977d4105d7df09093d5b94922a2c8e045b3ab811354157db51122769b1bd25e62f6a4952317913562693754cc8129e64097c9fb964feeec832a1b416082f253e8e3ca4bbae1be7c313129f08489045f09713f28e05f31179894a40be779a079951312c874ee2d056b7fcdf25be28faaf3bf5f332e8414cb14654a28ccb6b7d0db0085d06437a493610e961b6b7c634911adfc986d20a786dd5f204b8f0d6246057748c173d20962e3e44145912afc410aee1240973b225312e747094a37a807bf50dabbbd6e3a7048779053fa8c6813ba17748196146aeeaee643188e1b86ca977a386e1afdbc177a343a362f853177798bbd9d30ddf44a143725badc7213221baba8c71c647c51f406898e32a76b7fc289d218a30659a3a512adfe21479c65577729bb9962db8e6589ce58aeeaef1c6af71f9af1e24f938a3dc4a48b326967147b90c950c1e99692428d2821126b41949320448130869e558d3cab16eccd7d4f2aefdcd6f98b419297069ff5217316c5753e35f5751814c5b0cf9d02ebf4fdfcd691f62e7147ef905cfddfd90c31d82242e3b436647cc228d885de691df342ec44c2c248f544dd4f9e4cad2ea48e9098b342d23f5136b7390b268e83196b7829713eaf38eb5474cb5a9c6263f5ad310606d24ec74535cd839781e69b3b33506ef6d32b362505d64a82cd66ee7ba894ca82db3cf1f01e4a376bc7077dc9471cedc125377eabaa0bbb64603ca0b886025be92c95e39e4dde420bbe65196629ed3c9581f32bbb6db7ccaf1df4f83ba770105cd42c94f0de04069d3a29f52e71c9d5cdf326a160535179d88eb04d1ca046c4734b4f9d08f9e765dc8a1b86ce6234ea22ef0da84e34ff51762ed0b20f23951c86d3b23951d427c9d81357c5dba7f69ef85dd0904ee91961b5cf3a0c31935e712f98c669c5de95e686d65017686ce3fc49f3f3653fec78bf51a9c2bbfb587ceeafecfa4ff26323e4813660,
0xaef69d4291e68624a44a0ca6943f801e25a7e44d1540b14417c5173813eca5059ae6a0f8f27c057d4581ea16c179b56c496abafe65666598b676cfc88227d6d9dc0ffc36ca3ed86c11eb7ce50adf2472fe055a196e5fc0a88ece37fc89487de4f0ac4c4b67cd33e1ac4902befc3ef0e2684f3c4a4de699d9f9b9df308a59dd879c09f302bcd3ab155d3ab2224894eac957c929ee7b7655c8b2ae9165f674260889018cb2274204c815becad2f724c128df3de93b9ec11765848909a8de19065276703755dfd86a686a632d0d8c623d34b2640a3a1361b41a5e1b26c093a286ec2769683c3e765a721b17645897ef86f7a1bb0108a86ecb2284ce4e498e86dba01e242b9d3e,
0x321bb2ed27ca834960ca04027cc2307faf23e0e5f1281af9c8180ddf43596b525f437e6cfd66d9c0d7ce45cbbff41c0ad81b3925f59448cde2504b2375f3f5c3089bb64f8f823142294e44cf810f9639392e625faed8dd12b2bc897cf8937c6eae620facbebfc8bcbea149736e6e85c973bac490059ee840dc72704b25cc4a266b8ae3c72e69d1238097376a705422c9ace5cc2af1e242016704ceacf0da983beb954e2106900bcab5b0bbfde3ec0aec4ef29a7f29a7797fc20e6ba5ec6f3e7d5c906b9757d96021376b2ad0bd244acc8939c6ef11f7eb8172,
0xace59d6728c03c0665ce8440e04a34e8b20665292205f39142b222c909d2cc46ea9046eb932348e6179a4ee7ccf21f5e77d79ee7ccd634dcfe6e398677333cf31dcddf274dafb8b8e737c0460340da3e44fad8fa3b8bb2bae778596c41b22ce9d3e7573e68fbe7ceb3c44975788f4313d1e9003fd44a875cdc973c8922acb200721a77a8726a77d964582998690c01d6287fa87713a226f3159cc5e60d29d070ee83e37be6219f50729d8ce69299f306b13b26f3efef863b23e114ea1fa5cc5369a6ec2727684535ce181a1b041b3b29d0e7653fa88e9d1229a74c5967524637cf24442a1bcdf3090ef8de2184490c9db24282b2a0e2b4dbe7cd60d0a1deccca4df4155bbe413e70ec6360c638ab2d36f9c124bcd2af37249d891723a0afee24be3eaddd5e0afc3ffe9529c92ba4426867209faf937e696674c27007,
0x16c93264e68fb24edbea85631bd27a3213c0c897c065c449e10e7484e5920328d1c228bc5090a4ef5bd9193bd48b3c2c4ec1f0deacef5c307fe8fad8fa3586bbe377fe8fb3842709684b3,
0x211a22e6c465cd895c8eb8e52359f13d67b2b65ca1d892429589b5a222c970c7409e3a48211111c7968f3bef300fb7c88e0e1f2e04167f049a5623e043eacfd027368d678959d2647a8cab4d7c471112ae555d57cd91de820fb9179b41442f43eeb3e752a49916233af36828b3c8a8d67cf70179122ef841b3020e5dd049b2ff967b640f5a30787f16d0d97c826c423e7ce8e697bd1bd8df21ea842052124c81033e28346719c53174b00320300d429d24c204c9e5a1e9206629e8de9d49105a19d924764d1ef9168b520670d202a0aaa8df2005fc8424860cd8dfe449a4c1cdfa9062424e6c6746f0a48e234b7e605b46f0cc28c0b42a33c02d1ae068494dafd8be3651b8a6290be806a42fa0c97859f031f714c5089459eb3c424ea3f8b05b18a39c5a9311f160759f03ace93c546f8873d1be262d90490240bc488f913600bee405df3817494eff05b220a7017daffff3c53917adbd70fffaf7ef0f391073b878f2103cf89d9372c1820e966629f8783cde472c6edcc871b9dc8a7f02303e0558d36661599d33947b43e3b47b93f948c1c083889288775f35cd3bc60d2f0f986dc9849b958b9f886490d91c1e70007bcd85f8951f2b9e4c1a17ea6477685f617e250bf11220bbbab9de639f34001da2e682f79c75e781329372616088899faa69063c9f054d22f3dca64e88ce8808f99e521e4fb7391098bb9be8779179c43ebec8f1245e446e4978495c8fb7379d304bcf3a24eb6496f33ea1997b931bde625dcb927592c69d1a89d5d6f24ab247a38eba856b3e99f8247690b048ba975d6793ba67d09d344e929d7465dce91be3e12c89f28c952bb9d2306df533f013b1291bf69f6393b3ab17a7411e4405ba4694f90bf93791c8dc4913638,
0x44679318cf9814d3b9d3cc4c8faf19d8cc6625c6e52437550b4ca9bf46ef998599338c6753926e6408a57c3ba9510b1a67446ebb93cc71e4c24582295717893b42295bcd71e4d1c59be62333723cbe6923ac14da4af3733e623605334e9d4e88d8da11022d3c9e7a2cff7c4e61f1c127fefb36748cf3746f3463359e0633a2f9e286b3d979d4ea9bf4bebc85466f3e1640be567beffd313e27be8c85586f9b61f710da25e518a441f620d87da325be37d863ee4042ce04d91b332cd9a39f3326701496ec580a81a679fbf03034cf35fff23f7ef3b07ceae95cea47cfaa1,
0x24a556b6148c65f59426b9bcd21cebcde5f9a81f3a120d231f7f4f8ccaa33d86afa1149241a7ba4da7218a20f656bd37eb990a8606ef3f0b593f5816c4874e184a87d8c79acefad0e5fd1273551e9d1e49ce496ed479abc7da48aa8f4082a3ddd357a8605900d98ce2efd7f59d4afabc72f5b3bf5ac415935c28626842a06d15f4ee97ab74963c44d0a47eafa9755726037e5be7d8245943e36865faa21134dfc426697e091a8264ec97026f2de6763afeeea6a844493ec964737b575e33b1d0372574eae12c4d50a129617d877d3a9336f298293c60921f7ee33b824a2132d50f953a92f2f79c742a06e3b429dc935e1e5d2087f1cd2d7d7d8ebcbc6725a39981b88e6f2984fa2463a0a553bbdd06ebcd62eefe66e6eab331272b0f17551fd659a862423ccd53e623e769b7fb15cbf3799a8683cd800ad57c2cef3980da0e018fadfad730afe96bf59665d92e6fd65d9292e611c0953192ccc7a69aa6c108df4331ec575e5ea309955dd854e6cc35663e5bcf8c1065406d04d98aa443b00dd87973670ecdc6c0a1ec18f5db143639849736d99ae7fac6bfacc4d66ff952fa55f02d4f79c92c48295b6d9439bf4957cca84b6c43e23882c612461c55494c167e362c4edd5cda0ae71522dcfc59fc041fe789f253e23ebcdd5f33f365af61f4252af2fd2cf115c02092e79a390564704aa8e8e06b05cf330924612b12f9e5c218e6bd76a8abe1249e5e05cb706dfaec654c7ce59f42af817e9ab52eed03ff12509ca099850e1c5e550d5d4f8ba5fa82a62a65f6b54cbefcb12ed72d5392858a9abbe50812657b4b957d6493b3b397dd33f3b297dbbb04ffc2e27bff5f453312436d03a1609a0742e1b7dfc2d49c1,
0x7d99cca9492d4910ca74325994935e6fcdf363d8f523e3e3decf6727d3e4b38f32842d4d29442afe9e29846f54731f6c519230f257c92a1ca92837dde937d232d50d35f2324ec466f5bdc6a1b2a3536c4a9f63255269bcb8169f1205655c878af92a7dd2f81694794c64125ac0639b418c1e5b4ef9224e4bcb1c02b7d94f8424d60863d0961f3424be11644e4ea124d240a930781e4f793e94b82964fae18445b893b8fa4711d0a4925c08c2318eb8924a2349124bcbb0c69bed3d37912e014aaabab45fe525730be920424d700a5afa4d83ef616bf55defd24c25258f82e617954af963ccf8bcf1818b222a22ef5728b4f6623d21a1cc90c82262f630d178545ac71e90ac75545f7b45c892a2d253d9d50e166525f396f9d1601d634a0ce297362c8a8dd7003e96b91ec449c895491ea92e295f730b54b9bc3e01f3b26c41d913cbe9c79185cd3b10c277c64fa4ee969d30b9e44914d220ae6e02287f0ca5ac81243d3de59ed217613ab5fd88ee679143d463bedbceff9b90f5cc5df90feab2bca7b594a13924d287912c4e50908a5362a87df287ed2e79ed3b0969714a539a2294c8a53da4e76e7be77d73cf7298a725b8b59ee43d4970535ce43dda3d6d20e539200f34a49d20dcb9a5c5c529e921efa300550f9af13450f0b2309ae115c166d0556012c0cccd2425c3eb3a25c388220a8fa1a8f8ad47c5610d7c2c9ac5088d473acfc8e7028146b1245b2cde4d25864e5b4fce127015628692b224886a91a4691242286624601113ebbd2af1d91ce95ef49388c3bdc061804918c22f8f2223384078fea4e337ac2c2542082ae672f3bf7ed8aabe1f693c138a8fb1983e4208882221267c7d427c7d43e5927b13b39cb1f611028649d9b495a8966dcb20d439acee0a1c472f0106e5907b26acdc4fae179e0b579f2dab7cdcb90f9b9721abbc946aef3de9e6050d1887c59becd4653bd6ae854328d5de5bd7cddbfdf2d5a04179f7ab9a31e37ad5ae601df3fac63c71349cffa718c19bcc866853c921ef310038652a19bce69abbc815690007bcfd208911f33caac829be5dbd97cc2274a766d437cc5350edb9cf92ce842386f6f3d994f3389deb84992430ef6898286a19b706ca16e18bbd2ac9dedf756deb13668aa9f30288a4ecf6447bdc142d227367063a91880be286840ae08a59fd2c90e43923bd33a456afa274870a63126285ab311dd6fe44a977ce0aad8b3ccd899a5599a8659b368906a92a790ee9559d1dab597d0ef66ca8f21dd433ccccaad907390b55a74f38bf0e5461170d2cae3b2a3a3413c4670b333c2fec19669d50c6f2cdf351654ea0c49e535f606f4437af9f8584d1ddec954756954ef56b1bdbe3cbcfcd9e28bee6f2f5678a1644beeefa7773b65ca59e49ae199a54ddcb3e2e9902d6674c9de112fe7445aac33a92fd33040237c92fe56451357ad80164745824417dd5bc7914ee779b897fa316ddfd0b3f367ce6efb3a464625f51becce25fc93ee9333c09dd9368d6a39d231aedbb3839a8546c49cab2e146bca5165a1b2e506bd881252635f353449338aa0cf7acdc6d9445554e285ca45ff12788ccd7cf18321af9a244d779e14464adabf3c465194557af65ebbd7250d6781ad2ae161546b8eb57e5478d1e12fbd612fb57ee22585fcc92c2f8d6fcf7071ff9a8623fbb1ded93aff8426a77babd0bb3ebae9dec2fef9bcaeafe160c7fb13eeae9d2624d2a93070,
0x24896120a611650ead3927830f121222c884c06e06f116b9a53ce00f600df99392445979b146cf1404a2526680df6245891f1c67346912d2f2f34ecce3bd4f7cdf333691d9c9d99de24f1944d1063d85034f1149e6ce81ba169e987d834f1a7e701ba74451cc42e461d450a179c9ee721702923a9c91ab814a91693e08decdc4e776127daf81750d3aa1e8eaecd844e8470e62d3ff57e94ea7ab326768c99dcee4237cee76870fa1386b129311c3a708bf357c70f1342612543bcc45ffa210822fbe7108560540b8cbff250de5eb33805c65fdebf19f797a71088be9de422fa8602e46f02e1402ee1cc405dc5e149d315a70e9253c156cd68e3c2b5a191c7ca734858fbf04991471e3cfcd06625ef3ce8130553efd5514f1035432f5454e1f3bcca066aaabff3927a5d25a4d4fbc4d6fe9c812b31af1249c5c5933b24fa93d3b3896091573ee724e42cd65c8b2e59d1d12933d8e514f625735ad6a9bfe0b377789cf44b23a8d579e9851aacb39e893950c4219df2bbaa255cd5c7f4984912251084815619f4d0a76e3ac31f54201dc6752507ca146eafcb3bd2fc03f5756fbe64c981d33efdf916f89d0a57794eadf94df0535f6b2e3f9448972badc7b2b2a1a1b289cee7792426cabe,
0x549295e249b0264129ad9cd89e25ae29a8912e248359aa75e7351d7c5912484567b8ba1f1475a4d049d9c54126ca09d9c3db540eb69458b9c9c40e88677173bc5be894ab34f44c5479674c1,
0x39ba431f734274d4fab8608456adab4910ef3218760c957ccfb0a31a486e6af7d3792ec5dde70ee25f69b20cfbab89e30a0ce92f6db0efab718506af7c24f57a6dd3cc7421ac62ec63976d5c3b0218fabfccb7a488685f80cd8bf99a161970939dcc75c5da08fd295d36c54a847e93a18c5de93ec5f6aec5fd369542f68c5fe642eb23ef6977f7aca55298a11c3456d6751616da85b116682173d593c70c576a52e6354e18d838763518c03a706683ce3c893c93d359f4cf11583889ee7bc1e4570b0cb26b79e769b8ae14f0234e1cf85fb7fe13df8c8b3d29135b173433e974ec3c4d79226b219168652535a44f7c42d4e9e2470b2bd32af6bdaf48a5e84746f46eb0e93b0b36fd08ebf8383a5c4e448b1c5f1d5f3862748861986,
0x19d8548fee1bd89386d3a91893bb15348fea1b897f7264c3712b085fdc9e367510da7bf5f126449bcef3e8b30db889b4f46fece8f98bb5cf0df843691661b70c5cd9d5969ea3b7f176eee2ed201784ee1bc37e2f80b393a9508e21d04d289e608d60bb8928c5b0d8b61c46f9ed043288459a9f2573a0cc562e94bb4a909f1570a3afe9043cd084499d08c19c6577286278a189e02332a8f9c46e173c0477d1275fa1dc9d7cabcdcb78d5f3ca8b538ade42358aa17cf734623e7d370e5f9779d5cd839f9df32dce811c67a29d88b3c07b1595dce8e0ade9570b33a7495591023889d09b9c508f6b0b0ca434fea7c6bae7276ac4645d97c4791c4dee81aea234aacc8f99ae785c8fb9d5e6da08ef8b328e95beccf9a53c2b542371139d2983188318e17ab29b15a784e92f02efc36d57296b75a5c65a5b9f4b9c4629fcbb2445eaa770dc4,
0x12b7c22c5becb7e5befaf3d77eb2245a79cea4a752032ce688eb58a9d7cf221b8b7224de3e69396f7cd8af892f9e069319c0b7bddddf33132b2e48268a7627c8330a898aece6c4e996f599d8a59113b25a265c5e9437efd16b2fdfce92daf19cc59d10b821ce62d6497462909d50f33abc1be97b023,
0x37258fe2a8a8963e84593bf97778936a0eeef13bcfb27eb56693e39,
0x28d95bf2de9efea8ebb669c5,
0x18a4f556491b674796b1df99c936b51e2a8a91b5d5d51762936be4fde5f1de93c1d4b036b166d72d22a46cdaedb1df698c7e8f1662f54450b2234d568d1ea222f981a14638b2901b,
0x59adce9a669de769be769f57b3833368a46c31f332cc464b0f7dd36ba16b696eca0ec9b489a774698b764d352a2c616d96c814a468a814bb269b12168926468b00d5a61ec8b15a724a42d31f194aa3fcf5da7248541e1f51baeca348da631dd5ff65b32285577e0f2c639eb52115a62c8b97e5a887aa5c56cffdd73cf68341af4adcfff31672cb9a976d1d,
0x313a506b29df0f9a799dbbc33f945e9f0f19fd18da8a88d9d3b35b2d59026ad60e58aeab35a92faacd809257df47c8ac02fce8fb674e8ba16e9d8042dea7d651a8ab5acd65268a9ae9e8d1659a0279d48afff763d1ecb37e8ec1,
0x34bc8c75d58a3af9f96608f2cc1,
0x2d83295cae8ccd9b99a966528d64b0d4f357ad2cfa3cd3cf4cba084b3cf4c5a3cb36a0cb354b28e264b68f10f4d9e296f8194910d3d8a1621d1f781949d9d588692d4196a0cec6afabd372c21e9b4f44310f3d1692dea2765e27a94e32ce26c400ba6cf5e662241ebcf641ebcf6da43db1eb3c34c434a1adb2548d05120a30c3506e8c6b79a6c43a021e89abe28e7a65c0d3de8f35e7dd67be4746a206af9e6ba8c743dc74cbefe89c1,
0xbef59ff8bed0350e6596448b20c02d39b64e9b6b3e5b00e78a6dacf9c9b44eb3ca24fe353d704910d00b3a23f9f82c22d3977d5c1eb66e4852b4c0984b35753c848cb0d3e835302ced98a5dcce73c5362f669cdb9c9b7e0d3cb39676d5ecbb69d0fcd67af7f92e9666d2dd511d1d52059b4c366c86d0dcf08b4437f6f396af548e172282397771628deb4888b39b0b5a7c0dad36acb3d696b5aa64d0b358d5363222b4d616759da3e33ffdbf1bca3957f951baa4c71b5a7b9c1a8abd184939549ea6abac730d9c23b084df75fca481709835695f7879ccb0471649164edb0e6725181480e643ef6fcf947420a2d825da87fad,
0x245f5f824c8e75474609b686fe9f9e7ec40f5836de467bedb33d9b1bdc84f785681e843d0836cf7db1f684eec16,
0xd035b363cbdbbf83ec7abe73612a28cc9658448ca984ec6458dd102dc4c4b06a7225e5a74dd50fc0ddd4b3586e8e4418c5314b0876ccd,
0x10350f213a819b257169501c51a709dea4b77731108515b03d4297686fc422631c8cf7ecfb74ebbbbfa81bcbe81a26c6f9644d1380c3d10fc5f8762da06a597de87f63a61f48ff44d4,
0x106e96dffdf30cc7cd9976b21728fa1d8fbb,
0x19ee6deca3b6d077e3ef2f776f8b20e7b5ce49493bc5b1,
0xd6a0d7b713ebafe,
0x3e7febeca6e,
0x1f5eb3c82510eac4b72212edca850364a1766dd5908a72b27116b0eeefb9296da4ee59c94b6df77ec3d1475ddf76d90bb725cde3b93c7dcedceefe96c52ba2cacb3b6d674aa5b64adb89d966a536ba137e5ec768a5ef7113d4aedd6896258fb6afa0cd,
0x355b6964294b516d94a5b4a4ef28fdd154a9afe97e3f504ee43733749e3f416181408f8ff5a210582fb6698b76528418eeb41b299fbceb526be6afad42f2b3ac465a28eeb72b49b8ba824eddba4ed316e08f1db64152d3b32c3686ec423cbb3643682cd32276dd6d177782edda6386f0bd68ee1b66e16dd6db6366e769918fa96a76b9db4c869fdd6d76e921b1697660d82bfe83f2131fe9da05a065cf7fa46a18a424741fbb5430,
0x195beccb50cd1666b75750266d9c59a7c81328dc6a1b4cf7036d9c3e83e5be41956d,
0x1f4364e61f118781ee2edf8e6e8e4d973d6db6b407eb7f5ab26683633d6ce5a5,
0x29d76cba0bb75b4d6d107edc85b6dd5dd0b7da133563a0a51bbee546d060923beb6f730,
0x192f96d75c88d6a5c564b360d6a5d13e1aed999f9f9b4568adbf925a96dd6d6e227dda6da552ef5b16715,
0x303d40b967357d5906c6c7438d8c0ba0bd71b7cb77d00b967dc3ecb3e36dd02e6321f2ed4115c0dc6262dc63badaedc049b31b25605cdada8db4e502edd6c143ee05ed9baf2b9dde1d9af4cdf282ee82727ca0c10d5977084176bb5c905f2841460b3f2dc72ee3f6dcc6fe459db60ac5db043df1ff9166c6e26c53bb7bac8daf9c91af28c6caeea31a4dbe64d856f305656c155c14f7c826d64e482f9ea7be4db3342b6b320817,
0x3172d6db6f2f3badb09d876b35804cc6dac4675b6d84c2b1cb73e58b72975d727caeb720c13ef2ba3ed9a823ef8db35f1c47da371b8cc67bb1b78eda9b35987adb0d3e,
0x37d50551509f7335f334fdca2ac07409e3ffdf2098ee90a19add99db60ca1114faf2a76bba25ad80fe3ab2f96e0996663d9462ee81ae62a64ef425f2fa059df2c4124e2703379a2b6cfaf1af97952c711cd9ac0fa2af2f43868de417d7fcbfe3db4e6fafb6c1f2f34ec0999be5ff4f757ab20d8c56ddcf7df724f8a3e3e7bc933257ddf36aabe7f3dd6dd65d45f47bcebf0276dfa,
0xb0435ab2fd9d6bb5423556b54adacdca414150edb6b7551358cea8d6bb51a3b8243c278c54558ca2fb6d856ec9b605cc7d807b2f6bea99b60ab59431f6a1b328782cab2f6159dacd6eb624ff5e72edf2acbd536718c6db94d97f7ec913b728d91b19f1ffaeb9e566856da6d8c44a2cbd9a8f73b2cd0ae341489b3956d219b765e5fb36c15c6777cda0b6c6c0db6f025b62cd0580564371516dc1dc421304ec5008a1dd6de0edb1cce0a4c59b8f0fb892dc67ffc74c487821e0c5b5b4c296b904e75ff3fc872143e813d69b59b6121d8c86620bad51fd6fc859b8a82b8a87c1038e33f44a1e33f63c24390d598130f7ff86201aedb6ee2ac6,
0x36a16240d90415f62f3c385393342b5a82edd69b508e807d6be47539fb2e9cfd978ef9747ae90d1bcc4cfc16c455c733932cbe37899907a3db4b2e315eb58b75b4850ea7cd727fc6b8a7ff16b273c79fc15f2c6b03413ca7698771b67a,
0x4eb7163543aea2c12,
0x3e9fee3a76826c512ff19f6e1f7aebfac826c43411913f35feded75fd646ac308e88b2bcadb58d,
0x35a3509ed1d1d0276c34a561db386e1c90eba2d642cdbb90dd873ae4875ab7871ac2db90bd5fe13f9d172c77ce13fe747d3063e1bb45304ffd,
0xcef8aea8e3415d77b823be41,
0x164f9c966836dccef266f51b351a83b35f37539669c99b82bd70b376993fb9ab66a75b8b3777315ce57fdb96df8db7775ce72a4fcf2cc1,
0x5d38be4fbf31873d6418ab702bddb39661e,
0x3721606c4ada59c97eb8eb6b86c370b036dc59a068549ba361230f2aac6c6c85ba30c5a553612037ad45babad6b4e06cabc2fd8a8a880dfcbc5b5803ab4b2140daca2db20bc41,
0x24b36717b4cab952ce4bdd66ce2ed9ec9b78b9ebf650b7599d16d340a4cdece6799c57abf177c7ecbf716cb8d15ab1a76b8bc92938bb33b798f58d35659b8b98a172469b37338eb138bda67afb5ea46374dca5d94152fee7f7590a85eed0d06e9fdd634d0a61e0bf7edd347986d1e7afd1f81fd1ce73bf5fda97e020fecb4e715e8f757f478b5d2175adb8dad6d66b7747cb3b59a62cd68f42ae7bad9acde8f3d635acadfaead41c07d9ad5e54cd80aa2b0cfea7f98b75a6b3b255,
0x17a7334d0415fc9ff2c5db90b7dc9d8af868b345eac6853df656e8b2e9f4afbb17b6ca9b5d566ea8869bdf2b44edfca26e021cc758808dadbc9df2a5b7f39399bd15c4d316,
0x7c346cb23b1edc68a1a85ac1ec1,
0xb66a4a1cd9adcd54359a95af14ba16d39ce6b99b49779d1f425deb20bd6b335588687a66f53d38e87134f43a5f1f1ab59839a6f4cdee202ef33a199b35d2dde59765982789ee4f7d16268b2efb906273da0f46cac556a890ccb2c56cac97a0827b2eed94bd680d58d9f59b2ca09eeb406942ef596427f17c979ee7b55a1555f6f5d4a2fabffdb70775bb70619f6aa1a1736eb17c,
0xc77bd707a8949ea1cf52b7565584bb36caf50e72be1c73d56c804df70d8b3e56d391a0c5e052cfa05de69815498ac5d06dd404f52efa873d45d6ac02ef4bc0b3e0d29a7d5d4839399bce65dc5453b071d641177c9e80a79c967c1151d708ff9875d490abdd0e09d7a42d0b40c39b870d2f149d97bcf7f85b0e4fddd4cdeaffd5ffaadb4ed06835209758557086d3b2e9777de72f4ac75b8b3368edb66d9676d4af1bf33925b725c1dbfcb4db16616d416ad671,
0x40d4c19b1d411dc1dc26df5e6ddd16601ee90b41dd3989b2cec71df74f718ea47f33164160dc814b3b7e056c92fef25f71b296f4eeecdb69c7bbbb768e6c1d51d,
0x203a256123671d6b1fd6e2e286ffebfa79a7b4ef46dc5019a7fd64269f75f96f9de24eadb9b6bbe83fe08718c9bb89fe4d914ffed5fd335a76a07c2fddac5a198ce762cd,
0x7a56ecb8ba966d9679b6856ca066c1ecdb2cfd9d2ab20a466d8afd299be59fb336e43eb3e94b3d67f57bfbc06855b69482f4b6f5b5b221b14ac6dc5e8d6ee577eca15e95b58b3abbb77f56c8f42fdef1ceeba27ab765050b9b6edc1,
0x1ad72856e901709294cbe02aa9274cbaca4fd8baba65dc3f6ba4ce363d048df070ad1809a839d6c46b4d8f41e2fcd55c1a21e56ea40186081654c9,
0x1955926e55937ca81502b12e1fea154bdf58047ac52534b18a2605f16ea44891c436c5959236d4517eb7f0c0ceeb7eb72af865d4552ace2ddd38759e56a6e82dc97e7351ec5b5a52ccc5ba2a947b16cdbf9cd05ba9e352605bc1f1fcffdf83956946fe6d0b735f6f0972c966613,
0x70f8570f5027bde4baae09b986c276dfef6fc056dd0538f22df8cd09065053aea2df865970e1a71c306d64241be19c86ba5c37484bfd6eadf12cad1666849381b4374b459ae04e1b355c245936afbedf0eb3455a125a2e125a125a2e97726c234cbbb2ca7003ed33d6dc3deb2ff18b8bb610023cee3655fada74e4f2cc1c9,
0x24f9dab06e87ff968ecf9c204ec78474c93ff89b6182beee851dfc7f1d6fe67cf8ef5a70a9d85ffe2013b4ab872772a03fa036f8e62,
0x1830801808138ec256175065cb0c25be5a05e54a85c7941e3bc771413e92f683ca3cc7741e3b3cf156fa55a41d53478458e902bd6a74ab683f189af4e70b13e5e80adcab07336e901d2ad33615336f8c1d978d85165c2e0d72f106f08561af812826dfcfc72bc541b6f1d35ed760c36db476e90947711e4cfae86d8c766d765684d700e9002a5588a2a60f5654c42a8ef84e0317ac5954775d5ec3575757a0ce9e1ae06ce03f3fc2e8609e9f4c09ef8f8104017a4d6bd262797f9ff9ba418bd72c3311e3a42bbecfdfa6bd0af94bd3f761c2a7ecbd749b6882bf9865d3e38340f02541d7f15684d472e09fbc1e1f150e5214025cb82e5bb715952125d8e54e20131576cfd955d314bcfd6776eedba6c3bb78d309707ebc698e180951d2bcf9809f462d9fbb6e1f6b7f0df14c6fc18c4b8800f98eebd,
0x1b9387373956d722f1092ad3673072853dab82760b9fba60a7b5277d1e4253214f5cfa64fe1262818ac032a4395c7603951dd0bfb80ba19063b2e8670fe21fc08ee872b0946021081990807a1db619e950e0398ecdde8ef62335842b2c00ad014205073091dc857181c03290432850dd122a1a2962e11772b773b9618dceeee89c6ff3905e3e21304f825942fd09600c9a503587cae1bbdf314fed75a53fbb021fa12c8a7f679e337574a2cf5aec9d4001823f1085c7023aeaea2c470c9c0cadae09008dcf2d1f5d59b26c991be7019d59c1708084ad86f156d66120d851242050442542fac10922119446e65b67e20d532bc78dfc7e8188943362b4b05db86406463dd8ac1a5059476e0aeda0a87d9beef292833f0f54dd4696278241064a41f476eb3189209a65a5330461b3826ccede042c4ff476d9bf46dd2e136983b7599b6d5d55fc766261a66deeda0b67f8d9fe63b68f3b736f09973ff9c877e9923b7f7f382977c784db11ffce46c3356d07c2656026180095d858484815c70ba24245da8d1b87aee1569884a3b892ef0f8e3b7f48b5dec8ee45405d7edfb8ecb8e436544ae7f51df8dfa8ec2615fd7111fd22dc31117e5d19c7ce8efd8573e76203842a25f31d81c28efcaf3c8b82899c57057c9d5d4a21f064768ee1aa9fdc77a500ddf0d1304aaa297c455f808b4826a20157913fb0b7f1db63cfcd7b812a1bbcddf8352552e7f0924cb4b4b48881b0a48ddcfdd660c6d4e0632cefcccb7dc34bbf0dc13f60d267ff39fba836f9d75055f2375266fe0d87e5df31df68ef5a640cfee041151026b80ca,
0xa825fd325dc2fe0ac4cc4b15acb820015db6e9d3360e04b7704b82ba58864802a655c99418265e5776c1978ae76764cad6c5432ea19054c2b7c542b7c56bc2a15b95c3e2ede50a9cd23c997223350e0342be20df1ceceacf3924446bd7434430fc78fb9f282b59a778bb608484d66ed52eab33cc67f022b55dfe81a2049e4c44e0ee68b252164eb179c062df45accf2b9fc30cdfb7eb33cb34c04bcc54ae3684bc24ba25ebaea109f9deb3cf8ae426210aa6f1fe80e13742b1938c2b82b5c1538c3530101837447002baa4328,
0xae375f0989a1be3f9d436897e1b7f0486de0db2a91265ff027e78a3bc4ed66d02376cb75f50b82665d7dda7e65ec2fa5d32ee50d0e2602886ef8c34667d7f6eaf16ff637620483709bbe326f815710f127250378c6408ddce157cedc64dd021cc8b37d397213ade288955222510cd1568388029aa1120824116171bb135c244262b92e5f6b88df5b42b90919fc0841edbb115151405600def3d9f4efa965129df14b2ca2ac97d8cc34c7f04aa1c,
0x52c7aa1c338a262650eb07bb960f594547b6098aaa1f32e4dc7227ba3d50eb32aa1e2733dc078987c4a97c543f8c7a256512c2e0012b02733b9820788440ff6cf1143b13fd1ff16f817fd367f13976e2de12a39212545488f5c9f2c396c82fb7eb3a9f4101aeb513926604a9498930c7084fd24fd670366619b3d83afc656799eaff19f9d6711b3accc6766623a49dbdf7568cfceb348915a9c939d76e83bb741c40989b884b91eb0711ea7084ae50751280bc426289b10ede674dea2d61827849b1526e6305655d14e5523d72881c11089a02f99370c7fe80ae3806b735fdeb310ee0bcfc0baf5af3ab5818b05e764f85eb5e7d6f0d17b526c15a7ee4487c7c31addf6253f6f8c37deb64495818a72d17be4d0ae0d4761b7e0d4b20609,
0x36fe1e11b7b7a13e9df3faf6638435d4d6d4e1f171ad311adc46b09f1e1ef56b7afa88d6126fbefdbd7688fde98c4a98212fc6e0b7b530bd9dc3f3c8d6e2e1ae25476c67c4a8ded11c,
0xb93acb629d9c820813c69d849cb284dc72885551d93e42555944aaa8ce57049ca8c22b6b8bbc542e21035702595f370221347c170f8b8daf2f2ec754ed2efed410456f8a882f246f28242f2a9c3101ab9c3120bc6b923ca5c2e42085c702049e5c2b4e6e6a1cdc9ce1518b115a8510f2adc142c8c9dcc4154f18953c703c0f049ddf384276bc8255b120998c6e793fe359eaa0822c7a1fd082316a7a6d8fa131706abd389828583c588c55c5b762f498289c306a8e7085030323bfd54c8ea30e103c4db81ab427051dd250303982c3cabbc082ee181907c1c30de6d7180448f039d1dd4df46a6cb3b3b88708305b8c506097bc0f04baf3c55a018c8a9c27349082546280c5c185762d1b395c65528de978e02ef12ec1e9995704f0f16a3155be38027c703a86465a5115a5d838184d7195720a9c3e3c381ba619c2b987c86f2937e070419d1bbc85786f22efa06c0f0306ead96218a9b6c33705dae324e590d52a35418c6db0cc3386db70af0dd52ec00c83e833db704d9c0f0546d97c9077c8351bbc8367b927f977019216936ffee16b7cd7177d1e40f2e109,
0xa813b5e5e5b1f8eca8c28450f91c7e24de3f99d6098c189b55027e62232f978b5917637485e7579e383f9d41cf83e387c1b4b933b970632d39e0da5c5df9c84cd409f19012eed71c906d376840a919c2b1473c67c993d6bc73e140af7b9a9e1ddf1fafcc8ae0da9956fe66d56c67c267c4c57071caf719ae36bba13c5fcdb96ecdd98f3f52223e4b6c270778fd131b6335cadacc2af12784ddd8cdd660abcb1b921c10a66eab31802335cee94bc3753d43123c5f1e3f564187e7e404a67c8c1db935a663aafecbacb96f888e185c54968489e5108a42e18587c3304a102ea677fbc4dd29,
0x5f713ec91c7b1ec7343363f4f63e134a55dc4eee4a4a6acbff870017c497d0249c00a4038b4ee2d39c525f665f860891704ed60a943784cb83542c65d6eccbf056b851817dfaf112da4f6630580960dada7f860b0ae9972ed408fe011ff595599c0e387471a90495091c7c2a413b1ab43bc49a4bd95aadda6116cba4de2a4d9cd05b526ceb9f9db3d8d49276898ea98bbb24b845b922ef00b6a516f86d397e506f63729a317e7495a7e738da5ce3657a717136d60314aff04d4af157f635a38da5d95ec5697ceb1ece0bbe3f2b8394a48b9c6061f961e3c33ea670b3922e5d5f70b9f55b5c551384c6175c38f2ef82eb0917f2e18c2a7ff46d19f4b6f45f9ccfcf054f1919858e818f0f8adbfd27b6a97b968497789c5f7f2b1d4aee19f6f5fae4cab5639f6839f78ac556afa6d56fa65d774257d2f6bef1500167dc13ee09b6c562b170494db36afbd6fe6dacaf7528707e97dfcf65ffc9c085443f21d3454e0a820164ad3a0fce03ffffcbfbae0e3a0e9aae7579a92daf6aab77da65dfd84a1f182a9694b68d34e84a182fdac734b23389357efc4970dd2c6a58386e9b1f7cf4243450eff56b8aa2a56955f39a7ae9690954d04027d09,
0x1f98972f7ecf9a40e99092af6a5fef924af6ff927f7218a8292ce004d18f18cdc6d2cda7025b4e0333134078880959e3c49554c7e39e24060a4e2438e7fc95bc8e1b1d45ea5b18055358213505b5399d8e83b19b56a4384989cdaaa092a9af190e71d89803c6a9c487092ac2b856b34db85669b51a12fc6ae467e9cd58a0ae467e9cd3810ff131833474e9f8d57fbd1a11f1ee11fbcd54fa71e2b47ef8355b5835b45a95731bf5ca924b44550bdac62d17845ef8bc16291d117062f05c895865c5fc3c7c5bf8cfc6d3f746419ed49175538af65cc5c955251cc119ed517245d5495e1ab76d84ed2957b8a2f61314c5d462d2bc7858b62f8459f146dfc8b3d8a6dfcd4613ded71062f86ca5df9af6ad36f7a1cdeab41dd75465ec1dd7175955b2def7bda8adaebcd47ab6f2050921b0739009bcb4b5643864a80c1e3f222a6a473be6cb5c39f99e8245e45fc30d9e0f3037b52323b99ec245c59fc22b51f36fe305f28305c781cf5073a4d46f62ba2a6e547cdbc57624b0f1b892b583aa63c3f1aa7012558249873325b8d5aa22211170c61189259841240a80225c5c92c2a190f23ab121c044f7aaee84d4d5144abb6f66b5dcd20d0830607199c199d042683bebc43bf283f3656cfd077b016cdc0ab9d931b9f41efa65818ecd7547996c975963d2689a0b475e2b57934b079728bfc4e66a340a18133e5570c46ce06ca758cecaaea962a28ecf8a8ecd7535056be6b735f6ceb68bc0b551973648017950858ae86b16a3e2b62dd968ba1c362a3a0d906b67730607d0a2d858bc09ce3a3154a46173217245f89cad5c9c7599c6b962d16e3c4e34e09e1fa5252fad8c09af1da20d9a3df1525a84ee6fb5ae13f7dad648e88aba6969489ab82d84cd616c616e2dde7f0684f9bfd1e71d679d82255165ecb0215510e3acf393a854b2e57673aa36642b34e22c12248e394094e3ece479542b3ecd6752c70cfbe4743b3b5f9e0f1c16dea68b60b6ffed4f0b080c782e6cb4d77e7fead6b519a56bc907e660bb8567348d80dad93091b0c8d15fad54cd03be2ff340ee3375731459720f074ad0812f8b14aa805874b1cdbdaa15915400ef854af2495a0eef3ede655a22a3237888907675e166d70757fa7f7f40ef03048dd5c1ded03bda0efb6fed864732f1381fc1237f6a02b80bb2375760e3c10fb7c35b5ef0d615c4512a8009,
0x2899fda8ae515cc279219ed1bf75759e49ebcbeab3d9a757a1b97f6f8fecdde996e10feaa24e5751bf095872ba1a43c42180285f951527b58ee9a64027c5fd8a741d3cf459f8974f6fec59fea94e25dd321e4fb53fb7f6d43afd01a7c0477f12ee9d0a1a1f4d1dfba684e44bc4b57a672f2168f2c95751c897a0129ed6533b51c79ef8c4bfd10bce60967a8b312e0544f6b39e90bfc6b2127004cd4217f8e7bf44386b32b708b4e33d889c9ead6c2b709f4d9e47e612620c16784498934922cf1952e0e3accb9f38f86650f1fcd69b3a92e7db3bc3159b6779c26df29b413fd49570be18d8cc763d6de1b6c9c67a99dcb5a11ea7e69d59be546cdc8db4c79d8f3bf2d9e71b73dacce3fccfa6db18245a57f9f4da9bfe1efe0ad3e38d6987c71ade1897979ad380273c5e78a879bc39ad7c70122042978431c97a57fc97be7e7382685714bd3af1380b1e3721cd6e1ca325ff9931b73ac46bc002f0e0877e635f516843cadcadcaa6843f55ff90ce0809ed74fa134033c35355e19ae9f6b8e8f368b9635f6b963e1207961e19a01daaf0ca883678155c4de221d1ce2,
0xeb87abf1a9c5ad677569d78c663aea9c709ca81c66ff18985d6ceb892ae2a8e5ddd9d2a7f6cceae9d80fe2bccfdbefd429,
0x70fb3b9735b917f25acee94b970e1f2a9064afdf72e06088ecba271dab51daca8051441c48a891441ac477e2246bd1db88919813ce106b184ed357e28ed6374efd9ca37f6ae19b56f8fa3b6ad3d816aed5a3bbf75ea3b7c7efd8fbe9c667536f5e9c58f0409e19d71d0665db5b36b25eaa75ed5fa66204ff17c7df1f027d71d57a1278112bc00749471c687fae4ad69c8cff68e780cd4c13a39e033b1fd3102066244d8f9c04f22c42a22b567879e0e94ae9f1acf57a5f4ed56624e75bed1ea5aa83738741385707942100f10955a559b4c545d5e93f5cf964bd59f8e9c4ba744b03300ead5d634373a837b578989e1bf7c2715ab3f009d3daf1501320955c4003d44a2f7c583,
0x15b7ef891423809d2e186ae2e2298d72c7a426fd5e3501352f27dab5b3afc6651e1ee142461b43d0904fe13e4fee7badde1c04914604c18aa97bb5dfef0dc25c1e98be0fe6c531716a4e17c7dda9e2d4d809fd88c5f058ba57ea6be132bf6872df7042284816d04b10158b9c4764cfae0958d85f3ac8a74e2a5fb508d91ba8e3d3860ccdab197baee2c34db3adadfd1ffc1f4f6948e8245bc5bd40cc0bf62dc074d6114b9055033809a12e9c77875b2f6b7fc2b5d38b7888efd3eb7dfd8aecbea8bbf5f7f484c9c5dabeb7fd9f59b87f7f9c95ee2e26f5ccefac8ccc8ab5155fbf6e5f2e0223fb5c4382e2bb65e1d2dd8e5bd6f07ade0cb3043d32acf2ab910874aa6c7a5820d5c5ef3a26b72b0c5de2ba2ab0862672e60bff76cdfa41da4643af80ad96a91142772855bfd2a18db55015a1c02f9c218a2e9296ed70c36e456d294350bf2158ce37195fb85740e13d52d39e980bfb802f8125a595b27ef5ff8bf7f715d5b0f56649d8ab2756ed2b79df6993babda61df6f64e69b122bf32924e974351bfe224f2cc1,
0x38d6d9762b1d97e499a9701565b3bac69936d4a4b348a64625c1206d70e9031cc1ae390c63b1c26a708497609938ae7182700c1da40f8a4757983faf9ccb6d5493240cef80272dac1979e2bf74ce79577479dd55c7a0c18005fe8da3fa32e74fd1d0a7427c962b6bbfd3313e9ff5f77567a7f174e8bb90bf8a9d457fb2c8b102a2b9dbcc290bfb757897cc29c62ef5d45ed784ed429,
0x3f01d8e6728c4ee4df1,
0xbc8e5d80bc8cb1,
0x3546b882d84f8716c092520b671496a82485a58585bf3411889f863ee230f6b50f716c2d9aba4e270d4ec7274e54,
0x524116ef2d9521662183559a9764f5c9786344d09461676161a26f86d95a80f0685acf00262cd9f0c69b316fddf15ab66a5f0079ddc30f7a3c7bacca5b4921655e8e8c2cfc054,
0x1f8fd684d6588b3f959a966fe0b2158872cd1a967641bc7c3d87ba1103dcb20de34ce42b1ca07eb613ab1a6276d6ad4c588c56b3ec03e2789807b8d55c3b5eee35570ed4f5b31d80dbae74e54,
0x3e3cd786e77601fd50e54,
0x967c5b71684f599e0fb9ee83b64d6ac2685db6ac7d3ccf5a5e82d5abbb678ecd2f153dfcab763c01494f6f2b36ceabcf685efec8a153a1039356a123ede5db96c1,
0x27030c01215d74268417078ddba105102cf5a09a8024a4b3b42759a1567099484fa3edb639150412cb57ae0c0238ebdb6c720d9cb36683849783145abab51014f70f49b05afc75c853d8b824757084015eab341c1fab05eb3ed75ac10b366b50a7bb053d87f5fa0c17cd7f1d07ffd50476d430a7e0d182f66d19f82f23f0468ce7eeeb35ab92d008ea7adeb6cdec357417efebb350668503ddb96e08ece9cc1,
0x7ac1fc7a5af52082d4fcd0b56ad2093232ea6cfc5b3f109597f48aa5ed1672caffd7657d16caf61c30605ab00221,
0x763835d1eec02028556fe4723bf479a7d0354efe7bfad64b16e42d4404e5788aba1d8405bc1,
0x2cb580c26e566d9ae633eb9c9680e4a2d67fef82afd79c697db279980d6b204a210b8b5cdf5c857dbe45bc0f3b780d7dae60d24f43b1cc1,
0xa2e0d0e6adef2583b5f6b40c3b5cf1878148e0f51593d6694fe0928b70af8b207a1837e354cfda2acd1c9,
0xa32761c599cc9c78eb05879e38b40ac1e5882ff61e1e9678e714b80b494f1bbe65800f1e047a3d78e118677aa91cf8cc3f761df508d4949ea11f47f62fc2a5a1d1633c4661a94b5540,
0x1452cc4782f4f64d8f56643f30e239e64fcc3e2a4cb319e4a78e38703b6938eeefdbb2e8786e26e5bc61386887f9cc24b374d59230f440,
0x195a5ca06af10eb3cbee53cfa6e7cfbd3d3ae87411,
0x17912e996bb500282d480fa95a9ba689fa9d13c7d01f580532a29da7a89f95e98a9e8a1ed67681ca2896e07e36a0ea5ba91944fb0fd502a079587a2aa588a5863d61c0e5450c7619a394edace9d150adf8f8ebc60c2830a317b5db69acc614b0d448795056cf2866565408c8284c4eb4c28b9d65872efe2ed61a5b5abb4bbac9ef497afac0993c707d74866c3bebbb7bb0963eae77d6b2ed887cf2c3ad72be197774cc0373a1567a4f060666656734b5e9e5117b3d95803002f5c85866e719b9ec815f18f2f9e7a2bb739ebdb0fa6f64e4f1c6373eb81d2b9774e6edc187108a56,
0x14088c504cd2be8e7b43bac5348d35287006514a69eb1960960e2869b0fb6920f696f6d239ad31ffaced5a63e869ffbed41d15b4443ec3ed61d134f5901933bd2cc0329e3cc601eb30f0cf4ce80071cf6a818a07b2b4aa6a59de8bc7d1503da5ed18a5e930e68e53c1b7358633bf69cd1328aa2e968aa5f60e9c61ed32aafb7ab862a8a2242952a29e3872e308754c56926699f57b0c5d6b9ecd5f49464ad20ca283970f3996ac3ae65ab35694838a426ea57148010a50ac8d2cf2b4e6ac0075b3815aa8412c52733959ffadc1df8e399104802da98896ffc081598b075db0b765ab6785876040811152a81ea03ca5ca32283ca16be5c2c472bc54be391856056bb8b9ec8730a940efc7e1815c41335b4ad1469034cb5be38354a6575f1f024780a089c966f7c8ff73235cc8d7073c8f29d9d940b00223d398f4b089c48fab808d4d93f8ff948d63540a46d4c1a24791f0113821a48a0fe5205238190049b38704dcbb8abf48e79ffcb7bc828d52ee0483913ed8ceb0e7b584f6909ba996b27fb0d269611241f8897701ea1effbb22449bf698e05bdd5350a516,
0xc063129d52ff26f73d271eff7a5fc4cb050b2b5fb3947bf14a585bfd856d5137123d26f4ac22785862c1d8329d84459008d487563d4601ac040875a74a22f54b6991e31c9131afc4b97db5db0c01ca9650a6d3694ce4b0d4b1c9c10ffb753477137ac12832b9652e736ab0fdc82bb0da77a9ea7dc95a3bf94cb525145e370906c9ba9d2856c40beacac4e8d4c9,
0x240f5a73f667c7c8307a66b0f1baad31d5f327a29287883ab644bbd55031211c202b7e340eedeec918f3e1301acf8d037676aaace2d0e5df862a608027b8a2775fc3c3bafa0ff118669a7e278fb9ff1730241949688376cb7dd616,
0x1a1d4c06c9e57651233db13c1844e46d2066749f20b43986a6f72f343987ed112e9ed15c813c534772cb4a3cadad5cd0f78f50fbe4358fb6783a2b8390a5966986f2d735928199dcf24560642a92b692ade7971285b5b81e5aac69e878cf6cd61df3c2df4a50115f25568687783643cf018cb26cea5ed9e87c4f8c507459a5aa35e0edb39889b786b759407dd0d8f7f8b1136faafd4bd0a1b95a06ed54c27a3f8f7c46abea6df5c1a1344f54f33aaf9870d311efa16d31d30f8b5e778e0d4210fd3d13a3500,
0x632b77b1ad9a7b23d639798a84bb45408d7a035913f0da76950d76763ce2b8d5af86b1e427eb3d06b561e1e1e427c6b0d6d1c9df5ba77a715959333d71a29ac7801671ed039beb,
0x18d26dbb0b0bb84dd90544dcc6e44c2bbcf2d44e67c7e45a119db7001e9e4676725c221e76022ae532f769e72dc8a816499f7bef3f868d8532f660ac5571d84429c9d970468376a4ef4f45225ea93856f222cc453d122312f475e5c290fe7bca2a15f0ef362f3945813c50a63b96719dee89fcf2c8a9403ca01429e5e1e18831327aaffc639487ed9c4a27f3c031b9470c2a45e6f5d09663787d0a307244ff139e29202af5ef3c6df35d44fd670be74818acc56e0f0fe41489e8427a30f9c4fe9c3637a27a7b4626f9f270fede87adc7ca263de5a3139e5cca7ae047bca4c4c2a0b442a0b29f59f1dd701df4c4fdb3c85c6e790bca79f2422779901ddebe4f0d08fb462685a0f847877989c13d6273d05a389953d86cba4ce8227a6387f6d53c827772c4ca6a7118ef8da365a28415790359f3d01df49ed1727cf90159f44bbd90563053e62a3d7871f2322a519a07cba2b3e6885085cfd067439234573ffb1e7acc1e9772815b47242b6b483a185264c49ee8cff7b8ff0d53d67198ee533df71cb682a468c991fef3f72167a968d20e37cf973bf58056cf791e37991b67c02a841378f891f95f3ca0de67de68cf776c8e470e77de67bf94430c8df16a74c2438d66d9f3be35f167ea6d9f748f37d2348c8be132a607db3c2cff37ea57ffca34c4c0876640c0acf6c96c38dc27ed99e1c23cc91e30215ad79c4d080,
0xb546f6f4a98198994601f3028c6aff19538cd6702b501c80bcc6b8fed3682aedc3a2f9c6819802640e10ad7604e635e786b11af3c3285224a392344be76ba40ed577c3bc003acc222ae1b31c1e03db202b464ceba3c3cd1fc3fef1a330272ba89f86adc4d244fd64f0e33ed01e87ba796e3de87ba793e6b56748c6ef98cd74614d755bb95b5af371e51f2f8dbed9f653e14ad93b8fa9bcd10ed4f45620ff817fdb81fec353c2fd13ef6b8f17d7de2f5f2269ff6f914bcb55a6267d9f3c33004578a60c26699f8663d8280666689995d567c,
0xdf7862705404c89e360f66142b5a80a947b77041524aa85510268aab14d3793456c3030ccc11361bef03979e58ac4d6ea67f3d13ed44d5b868ab74397b180adefa56f7d397d1c4fda56cfdf6d8d1c4d5b5a67049219fa89d54c3f5c7d1cbe4faaa3f4630ad6c3e8e5d27b4c5056cfd2b7932addf619c15884540df7d986069b766654544aa7d9a7034fb7d2920b7481534d53328ee1aa976a98ab3602154808367d3054e07a0b67c359aabc41adca303c241a120df6836a495ff0ee2fcec9fe5ee5b57c2398672fa39461877438a8c2b67ee5302a5ad07fc6a62aa00ad5fd0e62c2a2b72d81ad6a5927958059325a3c053c538b40f416c30fe786056cd3efaa590048c32ddf7c5a796c4efa71064603302c4130e4f0c1e61e080e5ca1c39be95b3972842fbe90b887f95b397aec0d0be9bf325ac2c2b1862605f397be798c9c09419bf82eb56b,
0x261082d548eca0d0542100c29430365ea850190255059e762a82cf76502026c252feeda204ab58a87a0a3c5346a9b38c788206c1821853d21942155f5c384ad3c435a0a8282aa43662a82872b4855454c402121c540d6ab70971f2a4ad83658502221c0661001c4ccdb8d9829144e5762431832aa43e0d921853d81b3a28d844308e5ef1f025307675b2dd6a1d39776c061f78f765ce8d95c76fb7c56eda3f6f8af1b03b74ecc7a453da9cf3f09066479d87953ccfb5471b43ccb64a600a9871ee176553ccac2254db21d5c5815c0b93ef8cb8d98f5535c5cd0eb35cccfb5b2b91ecfbe8731531861bd43a3c53a68ea6619100aca343d0fa97df2a5f30ebbb8f53eef489ffbe9e1eb9584826612049826267819973024bc7cd7f2327de310503130650c044cd9061520414065a743011333494e523417262706340a029690ad4914162b3c1d56c2ca8aeb34d133456a60bfa13e7a78614bf89e1113f8994a946d6d654c3b0596e2bf0606941a2457a26c4d9d4c13d4ea7458ccd04f5345a9d1512a7458c8affd7a254e8933f0cd6ce0616181860a828c5521b668b0899b283408337b289b360b620b05c1d93131c00380e6cc8603844ea3cc7b2ad0eae380333fd83bc0738ae7039c38e1149786e1b87c570e498be2eb5700f0b9dc00c64972e3daaaa8e5e4b522aaa02520098e29720e0876c260f4530983d4c0eeb107258c9920a237646633d20ca56c27ac8ff02e54b018237650647ec3f14bc682b06e7a1878cc79a6f7a006682298f584f4f5a30bbb414c121aebd811627b058284da9a962301c167e30b3f0089e0cd8167f88f1c11025301e0d58407807880a9c080d9c67cb673afaded76ecde5b37cad575d6ab56cfb352d9c07d6b59ad4f1187d54c256b543e9e6320c0d9e954a9e31e3eb816690df5932b40f66c0fba2b2265ab315ef52ee3ec8754f5660ebd4a98606ce5715fab73d68f6f4ffeb5899ed4009e,
0x542a25e38cf9e563639d4b4a8bc0abb78c574083e104cf03d07a60c90e2b8ac6636678b7f77d3defe9ed327959d2e22b19c6ca653e04c38ca6f490d6a6f4c5b827e8dad43db08c438c3a8983d78d22aa35af279a0544542662dc3a41f9512b2c9ca54e5bc11f2a1e198c49ac18b379535e4f44b955af9e5151ed6a7aac22400f1e0b8e4f6b781e0358c6793da14359593dd6d0f1ad0a637ad608b56877b55a1dc6f84e7b43bc360e7b4862394f0eca7fb486052bf4f7c3e24984d94ff15d9eb8995c33c27a4c306147fb051fec296558dbcc6d1a14bf24693633e7b6a6f2cbda8c720a11d8da1729431b6972aafeccea2ca7342c2685e3742c98dc7bd8fb51a8c520533cc30f4df31b5f6243e2f29ed6,
0x2c6b1c1664c71d6e19f3f4eb4aa4,
0xe95ab181007985c985c873d359620c827f0d2510130e167f3f1f1cf0efc809c602756da04eade9563a56acb10d2ebfacf71eb8d2963ed664bac941f7595b3db8fffefb1077871302fb83,
0xf42763dca585807bef70e49c35931d1227a9f8baeff6d105bdf07a13877ceb44d64c676fb4792f075c262e0ba278533fcd7ed6d6175aad0ec9ad2a7914e83deb69ed53f0e4a8ef8359ad4bdb3c0185b977595a3d49e6320ffd92dac5ce5b09cc,
0x2c5cb637e7873c0f8279cbf0fda7524d215e553ed9303ba74804c19edc4d23fbff639125cb16070190e75bc912a5bafcb26303a6724ccff0d19fc0ffefd9865ae1e753331daf1d13a99ffb7075e1ed266fd8d59add129,
0x145bc8cdce198f9ba03c6a56a137485b9e3c27206f2ad569c076ad077799874dcd99ea8ce37193ee4f6e56b93f47849ddb2a9993f855b8ca9f4327cc877bae3c39,
0x225f3e239da98e3d19a66b0f7e632cfcf0fa5be597dd2de09e72753c3aec9fba5681,
0x3038daf43ce3b772936603b77617a25da9c1daa7c753d3e3a9e9a9fc49cbe052d1d62856e24adc0d4987a92c58a4530b2ebb3b6879760553f1e817d6687ea7f322753f3912a9f941ad4fe790a85811238a42cad45aafc62d3cad75a22cdc703b0efec9cee81d616bc47794eccb41b89968360788f3b5d2a7ff8db322ffc7075a5be376ba7e7f256ba8acb7923bfca9dffb7467b8b3d306b06d53f4ce1df31fe3cf037c7bbdf83c4cb4e5d40a177d52,
0xbc8b7bb29600743d257ad7a3f43e8f92d6a1ea9496b03d520ea30d4b5483a34722b0ea376533e8ea980ad015354eaa99e042c578d2d8dd1e4bff7d1c3d42e31c16411280e4f587de0f3478f07a045401e8afbb3064f24814587598f58cf1a203d9a4ea7827da029374b366731666929cf8dfa95016ee6e92e8728a8ac452c5533cb0e740ed0d1317b173e92f8dfcf4b2d70216e8e5f18b9ebc162e62f80596b824bc085ba9258b149da8beef64a6b4b496b52891f8189a281eedd492cdc3d7194202904d1469daa469dbc4e5d200f55925007aad81db060acfdd41ac54cc33d1fb97f40f58d201e6cd6b45f1a96e5ab4b33f53825b5a5ab38ace759d4b760565af8c96ed5213eea97ad2dad5374c4e37462e1eed54eb78cb2042803c53dbd9bac1baea68ba9e11a0e9d4f40d5bf06ed4b1b05658c3cf9537eb1706d6763a1f632d59b8b161ecf0754b95d35c9367edf77ddd4d49358f40ba3f3c2c9ae78a4e79eae3eb89afdab978fceff39fb67a5985485ae83d429eb6ceb0c09,
0x2ba7305eed41c080963b60bf7dacb11419e345d12c8471a2c9cb847e8e09fcf314f090063bef6281acdd788d0e75b0dd60161c6873e266f39167c2c9b6fb30a48bfa3ad86f86eb5ea1a917c78b30ef0ee8ab386f0ef1ae28773278029d3455a83aa72de5d224e37ff80408b0987604b14d19e56bcae7e03e5e45279036622df3c82b0dc590339d4b5bc01f0fa5bff1eddfd5ab5ea9867fb17369c9f1640b53d1553fe064f90a59ba56d4f75e92cf7bee873a956a0e050d363f6a5a5a61b78ccf86553fe0abcb345b97f63e98ab7066a672120dca937c3f88116685b80832e9cafa523e16ff1ecb53c6e958c36e33786c57fa7a27440,
0x1d555ea58c4d431aa898a260679f5c4c0e8e094a289a9121de91302a54cc9b5526cf2cd129,
0x98fac8350d683d44f881604f2253d38927283e4aa71b9b80765af8be4e40c0b76881ee09767a6ae959d4876c3e941db0fe88490d0819e6b40beb9eaa966e0ede1e409e74497fe3d4e1f281540ef2582ba3dafa278f531fb5fa43ea9fb7f98d61e409e2c3c676a529a05b40f6b3d40bd4f2b4c383c3266954a335878e29b18a59eea5698c32ede952e7a63c0d6b40e4f4c3cf17c00a1e2072de346d0380fbb51b84ea580d59e86afadda8da95e9db4a60aaec6195f7cf17f484e73c5f09d655bf517f44d559037a80fc5f018d663536fafaa03ff619ff9fff3f89297cf2247d96bebe0d33fe7f1331d07d6d499f544f07dafac84e819067720433b84fc1c8eadab2f7a74f3dd7a14a63a2d5e9d2cc1e16,
0x998b356e70dca2c82899c47457616226a11208a0a248a5b46e145c2811c463208a407ac98510972b98549e80273c3708a2770444b2645b891f48c0a408467622eafe579f2c7b67fdd17ad7e3c49c7ad2945658037bbb69473a2393851a9b87a099dfa97aa723ddefa073a519a0022007a08e3578f740eb51735a958ab5869c03aa088bbb590bc3f72b78ee306e09227609d65c7a13762f5317a9ab4011cf169ea86c5bc0ba80aa5f3e211f40e6a18a9d0f9091cbb770e7c3ad60b53e9548476af8fe35aa554e4e9210d5e9d98aa9dd8a5a583e39c8e722af1ca46d3a27a7963eb6e4b26bba2835a93278abcc9e5264f58f2d45969ca4691cb293f11fcc9f91cb754e77df2de1f71f53b6ffb5fdb7ecd7a8a61143cb854f327ee2533678a9ef53db884f4c344f2f3fe1d8fe53ea5f8ab07ec7f8653deb8153c7bda3aeccb8d339dca9dc2a7bd6e2c69628e479987aeba8e4f4f0e6ebaa64b408c28c528ccfd48e7d95e667c83f86a43b453f7c08e4a1078139993dd9e08e4e401c8f14bccf0cc67d17a94a9addb5bda41e394d6938cf2369aff2d920f00c83fa66ba92361d092039399ac8db7149ed652f568d2ab3b50d6fe76a09237dd416aedadd1a8b1f267b54b11b6a96a90e94d1a92891874e24bf41ee7d87d333902d4f471a59a0194d4da4e146762ccee84c601cb754b756866b4cc601c87c03137a1f9a9fcd87fa8016ee8100594a3c5d767637fff6ffd532040f6c0803cd32de3ed9ea9f6b47f8c0cc38033d59849367a614ea76d15cffc495f97792be132cd4b58181816a03a96b326aed516a33c581c64fdcfe83e93b0c8b7d4f1caf8d4ee7f41e6a35d12d3952e0,
0x48e597de79f29f8a9b4e472d398b02792d6b535209e4b9cc4c67f1da644c660408cc4c0ce780e1cc0ece1f9cc43e73b8a4e61d6efee3e3d03b39b74b0c41adf93ca58e7300768156ae8c81c13cb00010575d983b2d459da735d195d01a45bf073a99cff279878eb701e1e9cc781bd439d4ce64b1ceabe627babb82523fc48c25809bfeae00d97709e1232beaaecf2d4e4f147a,
0x1db43f621298d1a717737091c620ecf7103be96f03c6603bf30480e2d0ec3487ffc1ad4244bc3fdb5b476e0ea4029310a00cd1ed0e8743bc18102f46eab681a56d0506bda1dd6a95363c6ecf54982b730e1fb3d1928d27ed3b7a306ebd0c34e6e95b2b671db42d741c376608891e99127e84aaffefbbfffa0dd22df37d8909f19e8a385224dd38342ddc2cad2d03c1e8624f5a5,
0xd44f0691a154a35a5427c2913c1e4739c11f24684f885281ef0606b64609fdd893901a9b8996894a58852cf9c187a720503967cd0f45785bef8517dc09c80e26444f0602461ef16f9c194e2f23e0e26090aa723590198c8d09a60442074ed4d88a948ca406ecacf5b6f52222a7ab3d2bd0f4f68a929acecf559d67a27a05b369297a816cdf5eb3a98a9ef15af8f72b294254ad3dd59e9599fee6cea515e138ddc8af09116a83bafb2f7ab2d5f5ddb59ef509fb3ed6768509da75a052340c089,
0x343c5356e09a1ec1dace554bb69e3a79f9f86ab938b03cc7aacc73f5229107f6bc007b3a673ddfc77589,
0x78451398be82ffac5bf8e33bd6338c7f8f730772d7a8f6e18be018bf55dce33ee63c62f8757260135340c3261e75c7c08e6b3219f4388f723d5ca4f4dd84c7d3760c223986b5652d899e14e78c36889f85fbfe97c1ca221d655592,
0x3e39986ed38a88480f4cb4f9ed2ff54cf03cb6b2c459a26981c09ebae24ce8b12b0f312aae763b3bdd3db9fc679d577b3bfd758929,
0x47daeded063dd463889f3f97ec3ee4c058007dfda7ce7cea2ea79a4219543b1f92eb9da978929,
0xf004a50e478c41d43d9a32f61b4acef4ae2a3dd4f0f01a633ce794a5ee965ef56cecf3b4e43f8c8c5e039ca6337706189d06863cc331419063ccd32f678d3f16531dd78499a00d1f060cd1889e08fb4f030069b4678d5800c79fb034f34671c3f7869cc6e5e2c28a97e636ac8398ea9c5834ec396e951d5ba48757634b74f529b72267b0d555a04ce172f4332ee05d558cdf09c50f9e3a65dd4387d0bfc3b2b84e357425dfd2559e590359533e9588bebd2d6be355580b5269e1e2d6bd3b625a549786ede95a52d5ab4a380de9c0ed5d4d9587bb6ecf2fc94bd4a2f703fe5f51e10bc61a6a1f6f253c864ab3755acfe798677298dd27871294302638378fad59e3a4e3ab7e396831c7027d4bcafeacf3d2a5977676f9f5a0adaaba73d4f7eb594a203e9e778a1f55d32af85586fdfaadb3ebeef328bd3c1f7ab86f3280f70dcefb4f2ca6,
0x9a347cee2a59170ee1d4a0cb0caeb618bede3d66e938f407833470d3ca238cb4a957568f29443147c22ae79c4194b55b45101e799ef6264a68cc6e211e5087bea03e7be9703889a341f41dec44b9d195795a44ca5d27b1b984b84c4cb9c0394456470e86dc8e7b7baf03b6a109a3c8f041d0576cedf03b61dd1c73bb76eeac329284505dbb04a40d190e0d1c5265a361408a2b0855e94d1cc7d5f1876961b0288e261152d55a60f668d1877b07663110ef4731ffa1cd0620bae096c48071d49eea9d98e6310fc75861f689bae1731a9e5f12d479fc72d98cba1d33c5d61865e3872e26ab26e60c59e3d9ddc9bdcdddc4c87dddc87c8b28010fc4ae33b90f8071326c6130711030f448c3222999ae1a6527d24d7a58426f71874ba5627bda211695dbcf072944dd5504f60d2b1ed3da5c03c26fe38eca936f6ec226f4b3cf6f76ec375aab66990e9105f1dd645db9e63a4dc708baf8ee90a8b2d8e910526e5ac326e0a42c52acf73d54cbe17ee49b96ac58223860f694628baf7ba964199ac66947b35c70cd28f0c3ceebb905b93ca5bae54558e007b1831b9ffb5c937308a65d782e4709b1ed2cc19a51e8a018108e988ef18f724da41e93725dc99a54a72cc1e9841cba54a72c50c528c1e89d2d34c5c7acca0959ad9dc52eb1801953c43f76e0d2d40644d02fa8827e63e54f618696c369580eb16335e91c2ee0399ac9b83918772cd64ce593ea0027e017728048cef599db14c73190748e5acf51e18ad93ea41c61079e22e67948b32d2acbcbce17cb50df02f9a71e34f301a19ebec338acdd870fb3beaff784039b9c47fc6ad677f40197099661a9584a0efc292f267c9499fc40c63d84544760,
0x4773e879889c79a65089e53230f3fb08dd4f3ccfa814cfab450e79ffdcc4933d87878783862c5079c0a534d139e632983bf6f2d191c220dc36053f6411dfe0c82c5fbd8114029a6784f394eeee453113c8a79489cf312298765264183df324cae7b9fb7a6573597550e592e01e8d7d2b1289651e275b1d8102c3cdd54071c,
0xd2fec1d58d1ff73b2facb47b88034f907dcdd3744a78fd9e1e96fe0c5a7b75281090f4665dc068c3aadcd39fa05e218f5f1910ff1ec9f19d8f596fa0c06f8c7f28a7cf272e630abc24fc2b9fc3ce6a63ab7da2ba30e837ec72c60dfb747a537529a5e7876922fd7dc3bf93f0ecc37569f219ebe5a5007be6869dbac736bc0f8cfd9ea97e262d4f88797dea6f2f9273759dad457d5634b9f54b890f2cc9,
0x1a33cc3a95f46c223b0ccd9407418347bf1fc60d3df1a573d1ebe393468da3e407651edd7a3ccbe3480c0d0ed1b4a0ecb84f356b908e64e687b10ef673999fab1718e911ee640e8e03e8ce406d27a79a300fa6ff26a0c9bdac0f306ad0ea0f43d8617b768f858340d43e87015b1d4c07b063f4d01ac8972877461d76e1d64faf4cd1640701ac7287591cd2cf2e212947acaede28e596962a794da55852cc4890d5fc1d8e8f477eb4f2564d2cc01ea30e297ebb91da4fd278c877a97f58a897a97eaf5d2c4be5df8625ea552c35f8a52c4bf86267a2878792ba3dcba51e7b7867b73800f22772820e00f,
0x708f3d7da35f0fdb19f5a3722fe70d670697770e04a3235b33063033c3c21ae4a1adc1c68f5ce256e76ef5ea3bbd9770d6ed62ad6cc359352baec729722835cfe50663fcf6f58386947e9dd689c9,
0x265f79c4fcbc786370acc7df21598fb1beb5e783fdc227b915cc7d5a837c80b9e589b34f333e7c30f8759f137c967f2dcc8701efc27cae567dcd07ade4225a26f73611289b10cdb5e52d92c89e9805e0cda184ef3198789de630625493c30eab398636cdc6c8bc0ec2104891c6d00841216aacb51ef2637209a153db86185da4050f7b6d7d0570a17b407827e20e3b21e0773dbcf2146f3d7bc87cc8da5a8557bd7b8876f2dce14290152104942972aa9bcbc3e7daabc2aa00c2e411155601c606072512ae07403afa10610b02530752048708583c96bd1a138c0d3dc803b04d9c8dc6cc438a2ea78472108c159c820f108043661d5c76825c766cd0aa4e30ed667553b8d9d17b982e1d59b011257a5af0128964687662df30052b444e987b117251821d9e82b4117ec0376ddbc840176fedf6bdb845447905373b3d0d4574695ebca2b8502e08c33b374e762d1e295becd3730227c1704528e2e200100079ee636cf318ad68eb8220cb5fe36cf31916e321b834dc44c18011e151f245bd47c00430f2270dc0e2e70fb3d0578420ec77f60a0e04ee9827f4c2a47970f905052b48df59d088de903a5a03a7e98cf170b7d5ac5ab713c1a40d59fd30b7ce43692264ee79e26ad0ee10ec00dec803901148b810208efa0b7c67e45c4c3d99f5621b7f519b92d6c52182e0f78,
0x325e094464096a5f31c323db4b968718e10ec91990d2f1dd10d2c4f2a6fb9118cc8f6136a9f2466434f67212c48739264e5d4e34775cbed759e48e518d22ad1ca797763b87d8030c273da334d19a61172fb6e7ecd0e003c6ee966e9e66e889d33183079babe3877485fe0f34879389368e8e1e62ae1aae1c360fe78f279c84cfb357138a4cc6513a8fbf73c914f3e139e1a516e1735cdc6e623b9ee6d3c1c44ee15a99c2d97ec1d65fb708146e4503d838e1d3bb193175,
0x8bad37207a8b7209efdbb596b860e015768b7d0dcb5a3badd2ee0bab0caaa6e2a680705a26c1dddd62aa49047286e6eca2ab11d9454b5d66cfba2dc7269d45bb16f9469f2b408beb6898e5dd131e2dde8bb41cb9ac135c063ad7960d24e5ad78f6e0b5e045a7562ddcb2d8b79690b0c3e5afad59af69f4adee6b535ed0dd558e0d3ff543bc292cf2d494b85fe5fb60861a8362725c5b4ec3ece06b42d3b09fbe2d3d09afb20c0898d67bd86a80794bc1cbad309800d54ad39cb9a73f758ab8294d4c7c00fef73f4e5c67d70491867ec57eb8248ada9337d4e8e5d00c9a30c66fa8283d466060a541f3056dcb26404168e5c9904f15bc18281cbd8f61e61718080f10404cb5e3d9c11bad58da5a70e56dd32a10e56cadd515b74fd308f31403bc7972d10e46fe3cbe169d5a0ffd5010fe19a6b8663f560dab5c4d1e751f6b7ab55ad9a8fcd147d3beb5c35eed5a8fa7bad11bf5efd5fadaf0cc045de17b97c2ff2dcb891f73ae29d0fb87beea4a05fbae2ed6d5d007d683df24b193f89025a583c3ef5eeb07dd8b93699b860f6,
0xecad20c879f4e583bdcd2203c5ad2c630ab57261e7c270c4c60c086170ee606ac970fd7e4581fed792927ecd03a02f6707db24ee53a38ec55491c00f0eec60538e383bd931f53cf028157b48643018520ea6500541940ec0262a68d5265ab022d59e0e9ca2db20ee496b28468356ababf5c147dba63ca040670e97e8187edc5b3c51249db67dab81ab79a9de75486a74cd1680501e531c7b18085796a9b94ab834ec75581f18f52a2b33c5a69604c7959ad073562dd664169b340f3abf6eb3f4ce372f89471366d518eb44c557572fb55b3c1dfb735c9fbbba8877637775ceb4a2c4ebb565dc46eb63b1fb2ebea89675ff36381b2d045aa021d62baf1c1de2fb3f5a607680e0140441dfd69b0689e2aaaeab5d63175deb55aebfb607b1caada396c4ab03fec958f02772f86e7d46be67cce168f62acb4bafe5a0ef6434acf37095e0baa45f7a6a62acabecbd606f52784089d146b0b7b9662e7c295b82a68b8c2f1173cde847bbcb5a117aee7ae1a219e5f65e8f3297d22d227c2aaf1623c95970183268ecd5610875a3accfb5831995ccc8dbcb50dce933614373192f99c2e5481c54e261514bfb9ebc5ae36bfc08b08af09577303061278e033ea926beab9e3cb6131f70eb73e98785a41bb32e1e3ed3733191715bc3e98dbf56fdb9bd5a1d5cc032f5e7486fb4e5afb8e7c111d15111e789bfffc4e451d181860f1f4e9ab5018c0e32b21507488839739ee6afe545f15fcee14bf21a26e5b165ec0a4582a7d8c3ccd85d796fd6e78584c5d7b82ab40b5ed725b55f489f0b661abdc5317052ac83c4e5a457569868274eadec787d369e1c870d8589f33eb3ab7b162d73c2418b3e430d785dcc5d4ab483c4d8bc244f52b841907deaebab74a56835e723472ef5d50e4830600d5e99f88c8ba881ceb8e5a6b0d71d843912f0a100b98407db30b8daf3975c88596e9aea5f3076fa2785924973e4d6ecfdb69541d5cc3c48a11efdbc2e1bae27e9f0c7a89af3e060b9b9f039108b5773e07ca8e71e3c08e108b8c4dc4abfb9c809357c5ee5d40c19ad85d513adb776c073e2be71862bf84706b55cd5c81bde6bf74d735119944f7eff5c5a6b52f092a95ef52baaeca552bbcbe4ab438ee1255f7e06387fded03bdcd207615538d04489ae77b55f6c89f58e3d82df04e09eaaa3f85fb46a5721b33e8dd01c7928770bf2104154e18764e7d015eeaaa88bf87030056cc7678206f7d8e43697e5ddcc883fa12f7b5ed8bd1d71fb76d063cdb9a1605c74c3e4ebf7d0f2cc9,
0x4767ad520fcf546ea2394a355a8ec65efb9e567af99ed51e77577655ffab1de93c987a9777baf9e641c3a55ecb49ed50734207cf0769ef0e57a6eefddfbb3e7ee6b6ef33de10a0e8766fff03be357f7cc861f8f6d0de3ab2661d55dee9efb285a68ad35ec4298012937ec61957a1a80e74ffb00b34c0187fee67a4e4cdd7ce7a7fdd33090f4fa69a5acc54f9af49cbd337493266c34c3d154ce7a9ac64bf73269a4ccf3261e616650cc1ca1877396cf5e5e6e64ca1ab7893f279be7543943309bc807547a7861e7d58a95730ab9e96d478e79f66b3ddf5d341a09385ad1a1e5d34d3c6fae92e9a0ce4f1bee87b44f5d240e3a5a0f08ad08b0f8719ea4a8f2acab96d5749d85a407f708e87b0865c3a77d8600adc38adf861983ff4b8c893c5ebfc651d6fba1e61ee045d3f4d5dd7f2838e7158,
0x1d3fbff1b54ef8fb8873825dc436863f081dd3ac13629d7dc4d8e5ce7049aba0e39f66289c9,
0x7e3488fe139c2701a195a04e1f663911f55b47e122ab623c3b0b51c08666e2fe75562c8ab57f1ab98dc037e386adc4c6e2630606677d58caf464c6a6c09fead4df898e63700d31cb4199dcb419264866adc3555a4501a227d5b8e138d53c1170d3133c01a227e9229c69d58e75aa37228189e4118611f4e406394461f8092fc3547ba6a3cc3f497fd2c444f22788c3187e008913f09e19897ea5fbd781fe44fbd6d3852ded032024be23555686785fe1fd2f9df87ab45ec7559,
0x1d25e1c9556d1c448ad38a23e35de0cd56e6aceb06d77acfb7eccc570dcdd983b8aa475e6ed1c8a7195671b1545fb99838696226cca4743cb1b99a1948ea2ab9dee39dc30b794bf68ba35c5a2990cd1c1bcb1c8ca2ee70f6a492715b883fc6d34749e5b47483474a41d110e9e6d5ed07deab0db5d5aaed70b97c351cbb0c2221f6b87878786aa2ef31f87c3d0668ffb9f7b9e6791f76ad4762c97b01b980725d5da62e07eada6a4ced4b681df31f2a79e794fff7aa91bea3a063cd3bb99748a698bbb871318331153f0bfeb861d2ddcaae9347fef83cfb9ecef321eb86b9fea33e64cef68f3acfc23ffb59fa5586fdf0e4eff2b479624,
0x2fdf6846cde1c81fdfab7c008987384081adf157089d5ad1ab66fe1bf7da11e2be356fdd99a1e6d08be57ee79915aa0ee234efb4eb6d3c206d492b4e2b76b93c07efe4f84ebd98b79d5a1,
0x4e55a39e2b93cb1ee4fee7e64170817d7edbe7878749e3954ff07324ffe4b4e4f2cc9,
0xd64ea15e3fc7e,
0x113ac3df18888d63eabad3d24ac3540dae6b0ef98f9c2343d551219c3f6eaa021bed044e0d388f3abcb5f3ccc5af2b6fcf35b13f6c5e2acc61ec4b0ad9fbc57a19aca5d5,
0x16aea6964f6eb9e62d69ec0b171b255bb157ac1eae0f0d1c6ddc1e4960f1eb5caaf5a8b452ae7b5945f8a1ea164bdd62d56310beef1548b3f3d674d9c94c1afbb55f17dac55835316367eab10aa5c592577f65a55685569ed656c97d56ac3cd2494a26254b75c9752f44fadb987b814b45c0,
0x1596ac4d27223590b60492f1801e44be8b450c9e24bc099445962df712f317fcaad25e7ec054fe3acf97d3e5a22ca8bf63e15f2d4d16aa9998a74e0f2cc9,
0x1552c7c6316b673f677551e,
0x563c1e9eecc0a35aafabe31ecf55883d032b2ccf5ea7832b24bcf55a84f0f103c7ad13da283d66ba282b0675b58f3581a6bd4ac7ad5b3d1ab56b04aaefe630cbd3b49423fcef35ea3c90fa07aaa300fccc0cf0f0e8765a9c68f423a2855433f5564a,
0x272dc4d02b4c0b56831d9b3ee98d3f3800116e9805c007e748661201111e1230709183848038461130907046aa11e8117e44bc00477a27fdc89fc3be60005c2f8dd9ea1de8efd1044d6925c24a0161141bf82c90f5259955dc92d566746b24a8420039f18c02ee708af8d08018216308290c244c39556ad1b805aae8d03373a9a97346b7c60598710dfc2626607098f5c3020837a1bd33015a32ab94f08f8bb8c7af8c5df86670bd41beab83f33385077b8168bbde8a636bcc683450d1f96768521ff0c150d1f941d5c2dc1e,
0x529e99307906099f8a5a88f3d683801903209e69250226187ab5c4a01ee155,
0xf59e56907226d38915b8911c3ac619cbce5f9e722387431e113cac81896784a3c49d6a326e881112b093c52d1bb3d55,
0x15a8340d084609292a03111523e312a06ad024212b44406ad80c40c724f2363f00f98e31d6bf1dd92b98ebeda324f2042074180adaa88cf4c,
0x0,
0x0,
0x0,
0x0,
0x43,
0x18043,
0x0,
0x0,
0x0,
0x0,
0xd119e97f3df05f07b,
0x13d7c1ef63,
0xbe,
0x194a5b478273c61e,
0xb21ebe6a87b,
0x0,
0x0,
0x0,
0x0,
0x1fbf063,
0x51,
0x6f447fb11e1afe,
0x48d0e8fa3e6acd0a69a17fbae28f086b5,
0x1e593f831da075cbfef3cf90b755551fe,
0x0,
0x7d5b639f5b90f3ea145fe,
0x6ac1a0ed857ff0f7c798e6b582e0ef9c042b37ce8711ccca31e31e7d45c9,
0x145a951fe71be7ed1b11ed1c9,
0x17c1af12fe,
0x1a4f5b49eba2e0eb9fe7cb57e61097b1,
0x7a8b140eed636ff5f5d1169840f479a53c380b68f4e0118363cb5fc3a0b72744a5ea8252e1debcd60b5c261c35f78b849515864e6cc32,
0x145a2f3605ea2dd82dd94ef59dd56775a3a345d1bae6f9b16b7b6f70345d1baa9d1a2493ef9f7b8beb9e6f4424476f6698b784947ac332a5b8fecf3a95e68c4ccd93e248f7a30c916f0d1bc16dd68e8dd547c5a9325bda96c5a,
0x10259ba5ae2163ce59d8b5c4c3fe59ba477ad7e734e1d68f3ec2ce5788b395f57e09fc5ec3384dbf9ffbc624ef3f74c9,
0xf5d1f8fd1bdcb5eb96f71cd30cbce4b5ee570eb4bef63ec70f0bfb26f4cf9fb1e49fe5b4d9284c,
0xfae8ac32972d30fa5395ec2f45b59bb3b736bdbe32f491767ad7a7c2d3d708a1257af516fd4a4a79bd10a2ed0a6551445e9f1e5f4357aa28ac64a2c994c1fa1467c90a3502ecfabdaa1777ca3479ac1c5aa3a153a54133d5c8a3a5c9ca5de4f8d188fc9be1ae903430ba243448a8eecb0acd72b222ae663f90b1ed5529ff35cac7f74fb70c9bf1d95be9efc2e97241f4f0907f9bfbf93698727bcfbed3c976f4e84db5ada7e9982d2f4330ce9af660c2b7e7de5395d7ac5a2ed11c9d30c843cf4e58185b69cdba65a94c52db865b7cd34cc1e0b5a62d698b43336cc064c4331032b5073dfa5b79e9bbab64dfe6f9b72c55e6f0adbe6fd633c17cdf2c797af83a52255a702e45190,
0xadf299778ee7c76ef1445a51994a316847c16e94d7efd79bcdea7f722416d2e68b197a8a4cb23956503f570fe4fac3b5cf5dfcff5d9cd54eb6f34e228e88491287d6412fa46d381295120e19c33df64e54373433be1f64c379b9f087df219dd94d77bb90fbfb36e19ef0c3de73553adb936e0314aa70ce5194fd7214e919feb15a265957d250dd3dd18f9ab993273708a6bac690b57496a7d852a4b81ee4aa7aedcd962b898cb8465a9f7153e96c29511adc5154e6451f360b9bd39a52285a51e94b6cd2d9a9d448400c5194ea716ec8254e51984228cedf53a13a7e81f2c112608edc5a81fb10a0b9b212a42104220823862114c90d75c35832c5589845606413e08ca28ede09edaf050504c183ea790d75a50c69565f0e91903195725414bacbd4f05b2d28d3d4f19e438aae06fae04c9515152cc34a458c9cdfd7bd6c69570b6419f53b7e697627b2f20cff79618239b2d21dde6fd7856bf7be8a10489121cbbbd7868b012886f72ef05e915324bf51696a91682fd44aa5f81c558d7fecf11849658a643fa9572b218c7375b7bbb494aef7d05aeeee54654c49737d87932fe53213320c5e5310ab132a224e5457bb577c2ae582dc4cc2be46c299628ca6982b94eecb64e54539529cbe6f0af0a91b9a7901af90387f372987643cdca42175052bf0d61c3a0290632857e02954e81f8c4a5fd0ae542bccac455fbadd9e4f9303146946499f27e15f2af146499ffb328cbab2a15d5ba9d75aa74a957957ad7b1cdce7e235450320f37d30b1a67dd1b3,
0x8129b2415d78e4cf28dc8d3fc16d829a62883060e6e55a62d34e9aca4423b4b95320ba90b14e8bbbd1453bfd4aba32de4f98525058a45b479b742d7aa9267f25ba6cfae5267a3d4dbf549aae8e96d9fe74acdcba59b6c6cca4ce0c916bbb78fcdf76f1c5b59a4e8e96f5cacad2e265697454960eed9b69c9396498e49a7c365929149b5a4839697496cf8d27d9e93ad49a95ca654b17fcddd26a483e161ceff369bbfb3f6dd76c74ead98ff2dbf693c38eff95a65a4fdff1d887f0afdff0b0edfac83ac604ca4,
0x2e785cb43dbdd7572b4dd1051e4184c36fc220cb602590c32c558c836e32bb2ce5e1f73f8732c30dbfe10653a68b9be1965cb9b73720f9bcd897d6653a06bdd9fd1377f2ca1b9b02112be9c883d116023eb206328dbcb14769f486b25cd7d0813a0b24898afde5ec9a7a1364683dcd9ebec73ffc167afb01d6425cdd19188b929,
0x129e0a06cb33a1cc196645189999d0fb39a6572e13e4a28d5b5ca1df386b9c89aba03ef765b39b14947ca1e3d7aecd0e5219cb8640c732c6442722680c1b9a338571eb1ebd78b40f81488f257216ecdcccfd4ca2de2d085a5125718096f16df6425e10399b218dea6516c10c61e118c5da14475a86823e49f4c18bb18cc4c1913861dbd48372c9b87c15ca5c51a1f916dfcde6d5badbd7221f4521411f306125092311c5ba1c4a6582a642b2864ac97cb5f34b469c4b2b169a140bdca53a164889315941203b249adfa9f6f3f7429,
0x6635848d63323eb989556a6bdf5e419337deb37d730fdcabfdf5e6bc09f5bf7f4cfe18fd2589cc6d8c198d66c198d67ae781ac4ba3a34718338d30c62745f7e7af253d74adc44bcda279adbe0d769b086bd13cd69dbe629cf5deda7acf8ad6c568ce7a4e6f615f3beb7991b4f9ada89bd10f7a39bd10ed36f44328d2bcce3a6f62881775fed18e81775fed129,
0x15406faf792ea7f37297c81bce9082240379484ac7d26d23117cda323a48821c79484d249cd62624838f292ed4e9733b3e626061b1996c614811bc918d334dade5dfe2af3527475256930d31415a11905b697070f952d9a53d5e6060f4c083df5e117a55d5ca9cba821da0c80c656df451870d1c1c0f9e9843695f602920fe0caf4e6fa1cdf9a2dd129be2e996f85a5353d0ca1b078d2a3781e943be4f3460b72713d70cb2cc2ec0ffdf27355399704ae9255a4a5068997d4cb245a2dd1d4e2de92554e83a59553e48b7a2a770f5c0c6ff56119c84a528d0eea9e65ec6fd30495eaa9f9b65b12526988d911953f4c6b0e53142448e5a3a143e6c236846989263b4ce17ab18c5318a8b5a42a2d7cc85787c14b9bcfbcf7cadb05399182556114c6de72a22f31f7bbb905bcf793e08b965fbab965e4e10a42d4ead617ab43d5c424af8dae1e2b0bf79dc1d68a54f9c73773c5f4a2ad8a857afcd8ae6be583debc4be82d1c8e12255739bc5d4ec5927336b457363f744605c3a62d207b92a9f73c736c622f15bf554ee384aba3690eb6324eb3e0ff34e8c29671e4f76c53de4fae4296de562c548e02f6cd98548d8fba53cc7d7d93227d9362a39249fbb59f36c6954adf36759a5679f927eedf2f3fc99e7e49a8a557ddcff30fe8d90bb4bf9be8de085c42,
0x51817769a453299b063a2542be895b1a3cc52a295a6e6c9720aec7e14b4bec82b29f963a180902f90852d2f298c853904d166c4e67d91b4a4274668d6214f73fb2220e4cd724414a70d6624c830c488b5f324fbc6773e939c49987c16a8a93c93737e773645474549f2249e2344fae5c5aa24994f36a6a649ef4fb6e4c5a929dfdcdea22183e8c8cc1f8ca090be8dfd317c365fb00be3560f854658ac51cfad5370ef28cfd6274990c5e78,
0x15dd9cd2951b05a15cc30fca29e2faaa7e932798a58af84a052ac591fd87af01815ff01bf8b9985f5f5b40f04afd5dd97bbcbf309394d37ad7b8c34e617bf67dd8569add294deec492bd17db090f982812f7769ea7ee5d1e96eafb5ad458691f76eb493304ed0043eec2e6dd61247c5243e93da5683e65d42fb3eac641dba9ec83d16ce336572556e93731f64b0306265e53cb4e9632a30c12a41d6b29bec95ca7b3e92f129ca5735453cc7d2dbf69594ea5929ee53a7bf6e19f683cc3d635f786b1fc9ad7a36ebd620e3f210785f030d994e53f438fc90eca471f921dfd202ed0e0952ee4e17f5a052f8bac082e493a0396cd07be5f3f962430b24f2745c7a1f14926f5d17a94fe715f2b94ac920f43d21d2564addf041ac69552b77c384a8c7124e2b5a54a9fd94e61e39f43c93c8e1c547ab52ba1f90834c987a5720b3c643b1ce41ecffc95824eddfcc9b1c97049810944b02257049c75f3f9b84625b2e8d6b51f5a67ca3635e66395eb63460,
0x6023f335409ef0306143f329e857b1cec3edf478f1ae09ae87b090605351afb687f03078f58ed5e6ac59e3e4b43ff13dc90cba960fa3c78cbc97b1e3ff173680dfb882f3a5fe963197ed5dc5f54b862f065f717882abf75d8592fdd77d60607afc7dfd58f0fcc84594e0f85873e850f2ad841f2041deb0087966f2b28f905555bfe116030a5e17e311e20917401ac63fb6c23cd0f48d18ff0906c3e5c9824f46addeba616c24eadcc031062cf24f46adfb322c4f3eaabbdc013c0c7ccff57e55f470d7f5a8e39ef31afa5caba8f7abd504490e2f71decce57b661dfea806781d7ca2a2af99f5406f4031bd6cae175f7a95aa407835c298252af8cb9314b18d7a3855560b5e5c78d999b1d88993bdbd613639835b1c55584b460618485c2098b8a881e2e61dd6a4ab326cce10b73375fe75c6de44d68bfcfd760d5f359bb7d66117640de93ea1dc9a9918a9b34c69b087776c2da56e02861ed9d8464ac2557371661eb500c2dae2eb72a4a0367843ca2d2a6cfeca3535568d47e538f773afb2479b51bc76159ee7d1eca8728d66745cee6db30b67cfea31aae1e7e6dce958d5b361b130f725c0b679d2ab852c5879dd720773b8bfd9ff7e10fb5c3c7f296b1a0773ad28bfbd74c518b239994befc6d1a8f5c837fafbd7df995cf42178f9b3457df92f910eb901b7faae38f3203ebd6bef6cdf60b15cc97f25fdc9a0892b8019fba49e3f7ada3f22df710f1ce56f21d008bfd5039bf8120a2c78f6faaa877c8c3096ac7b7d36527871c69f3f9179694b0f648833ca7a001951a669f3205cf14a7cd7cb4857616e20e68971afe15be124766d2a25c0933a1f745ff82e3fb5c7049e4774804bda857554d187ce6f3bfd50ec9520f37922583e3a537e253432a3fd4fe4395057105bc469bc7a04c544d38f815b3062feaa545f93373d45e79b90f40a8c606020ddf634806a2fcd308fcaa055f5f4f50c07dd77457680fbb4d4334cd3a66924eba4387672a456de8d41ed2fd4fc836646cddf0962ce4a1181bfe312625926e541f69de73bda6c2952d795255440b8e8163ec218fed129,
0x1e27b62b3a27c5291d23d745a523a44f4c7d6e4f8326d48e797a90bd078762479f523dfb3e368b7f330aaff3dc9124f7f3e6d9f5c4aaff8bcb9a9eac7c453e3e9adecb62334e8f4e6ecf0a25392e4f9237ce32646cb251b73d35291ca6f88b7caa122a7c61e158dadf5cc3c37ecc7164ab6f25bec61c6cb2fa0ecf43b53fe3fe8c3970ecaefa71938d5445e3553e55737182beaf88c1551b67f8fd4ef8558d7852148cf955f5cf460b7274a1e6ef54f6614e7af99ed572d62bc4f518a518a56ffe8bf1fec3118e34779c74545e7fec2a9fa385ffaa7d9eda9f66494bf5e736cbc0ab2a035654153be2a7aea8d4e02e5385d8f9cde57902ee1ca426c85793456555411d49f6c3439c6ba095f79b94c82d,
0x68f822a4e8b94aa4121d73ad3db0be75e75930b3ac38f871ea45cfd8b6984e93d87173fc2e5bf7e62d129,
0x6d73e18d25f241a8c7ccdaf5e84bf99b5c0ab27d93e9f0537cc5af6b3856202df7e160d63e14769ed837f7cb8a833c278c69af4ae43cbd678305a19d2b986067470afac333f73cc833d385d1ac86433e999118ce2b80cca310b5b5e23818ced82307e2d362de2887856d7d14f79a99bc23d371383fc2e8b16d8f89360c322da0ca7d36af139aad2049f358adaec1c4759a2da,
0x2308d538368aa771250da3a9c3d4989f7093d1522287a922430d43df1a9d6322a92a75c0f4cabb734b70c8cab953ac79382a758e6aa9d0ae1f53f409a5a2c127146b5d85e88382454f859711735e1623da9ac46452ec924526aa5fefb1e6ba8fcc1aecff71aac7fa8fec88c0a2329a53588e1b9b44bb85e1611c324cd7448a49e4b8169262de6914f893f1b45c7c9524d2b457ef36d751d1275d93245a0d922dd865a5cd24cf8a5c10641f0e90ebe6cc7fd224d724194ae6759f1763b477935c1cc2f7e9d7d6f03b0e33ed14cebb63e16b873a29cde30ba9e4a23,
0xbef929f7cc9f7a4993168556ff496022f87e22f877527f92769fb61d5f216fb068a17a789892deb00ad2580d2960e6e016a0428b41b00d74c9d0f37c60f37c8541b55d85e64af3114baf306152af8935c9dfefd2da179ab926479b1dcce3a6d6e7a8d4ec69518ec17753e5e7ed129,
0xbe222c7f3bd88e7cdff30985fe9053588ea783f6da3fdc516,
0x1f33552ee9fbf3f0582bbcc0b91e63e,
0x2466a81a5036b2935c9b66d6f8a3752c8562c8b15e7148d67742c3452b3d8d445bc5edb2798a4d8a645a798f92a7de1fd45aaf2fc516f17d152,
0x14b73985a95e6b4be4b7318a249b40ff5b2e3f25585b5f7cff08fd1f37cd3cfb161afd85b5fe8e6f73f8a2052f37b9355cccdd3f4d64949fa55fe8bc97fdb8a5cb6bdeb845d17af7a972d8f65b25758c1ea154902960460f666376460068c01cb46632330a0921652dcff759f09ff258d2d34a58d45f76050bb1feb3d6a88a40cb0b2fb81baf7719490b8185f03da28d0b7baf8c5a151bd953f0ad6b79ff05f737f66fdb324c5a95b6c66c6cc5a93e23673f6ce19b51634a324d51a916e7e3386c5c9604ab4b6742b352a9ecb65a6a649c3da52919291519142e0b8ebede7ed129,
0x3d28c056cc2fd0386e191ae2baba2cf15b511e0471202d4ec586f4affa433f85996a23c54e55a2fafa545c8b74c54559fad1518b359c758ab2ed3582ed9f48fcca2c70d7f74c9,
0xb163e317303618c7e62,
0x4cb6837c6732bf0b14967ed1526d78657ebc360d7e86cdc3e19fabf8d9e8a38a4f633e81681690c905e7a8be2cd3a0ca5258a328c59f05daf3df33da1baf414f49b1a778e95cff9e9e14d09b715a97baed9e9dde8a125c57019eb40ec3bd0fa519e0bba053eeef8f8f85de7aa2b6f9e1e0b5e4b48bbb6adcbfc0fb9a171ee39fb4463cf9f93dc9,
0x1858e4ba79aaca4661156559761aabca955ab48bbe6ed483086707a2ee01855b9bc94a5db82d4f39cfe60bbeac26049ef348b1f32bb0bb2eadb6f659fb7bc2c5dc88bb2ebb194a681b0b17685f0b17480b254d9ead3d193cd69e84ae828ca6fbbdbd14653d4b8ded70fb096bdef085b53b7bef7ded23fa9d70896aa2fc91f54ec5fedef59e51f45c16dc22967a41f4508a440981020a6e483050a48110320a189ab082ee3070e435c828c76d4f9385ded5394995b37b32ce60a03deeb399395abb6c7622b6829465dd040ca5326f88f2297799447cc32a045d046016,
0x1eb933efe1a1e9ffd93d103eb59f3076ad682d985f2d6ddc4fca3d0c81fa991981908d02511be91b85190de335de926592cddc676b632e816,
0x2f206668113085c58a10bc0cb567032d42f5216fe39bbd1f5d76817e728fcf59ce738f13ff90354afc81ac8fef9e0646f9cfa431214e3e5872dcfdf3c82835b6e2,
0x6b3c407a85c5a07a0425bf09df3dda0f4230d301adbfa6ca146f4218890bcf5e7e8f750a5a0a83fc3d90f4445215765903d08594e655c0f4b5f053395e30c70d07c5f9be0396769053b28da0a3968a33701bf74c9,
0x248dc9,
0x1118b490878d,
0x3ece6367823c9,
0xc9,
0xa18aea3cb1165f139bfd7a0d059e17bedfc2b8dcd7a6c341a15c9,
0x1d9cb7491a80cb33e1687d03fbc2d282c8410eb8406fac8ecdee3088dc46e2be9412e016c9dc3b0d046e95fa11b7bb0e342b853a9c7cd7b1f2c1e2,
0x1752dc0452d46e372946547bc1711ec1c9,
0xb2726164ebeb0a539587f66af46ed3e9bb4f0ad71c786e6bd4,
0x3cff7c42610964e5a4100b42b28ac574ce5234aa9b0dcd786a07c9,
0x974a9ec9,
0x10bc67b88c1a445b2d298aa6f2dcf7d2c185a371514c9e8de08cb130a34f262e70a5fcf5c62af69cdb8ca36d3710d31e3eaa48c9,
0x1e23245ac7a9ba4c671a14f1e6bd4,
0x6dbc125bc6ef8760da78c3aa9c15637ba6a8287f26177ab7f121fdba2ab1954d50c9,
0x54782e361c6d890a98daad81025096e2bfd905a0469d105b693d9d8fff6aab6a0bd220e41e5c678f327cf1f71ba7b8f9df9df4a2a5b241dc4e00bd2c77063ac0c3b550e85bfc450ff8225fd7d5a4ca0c698,
0xe4f6a88100c97a596122fe759ef802e2070abbcbff2131b1eef847fec50a1705c7bbe9ccebbefd429,
0x389c3,
0x1148d610e8aaf3067cfc530e957b6de2bb5bb87ebc2515b183eb7e2bf619ac7caec359da,
0x2673a0ecaa4b0e370b39d4e4fec381ff8c0fe73df7ea03414f9f0e6f6744592,
0x4cf7072c67ceecb71be499921e29,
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
0xc3125e,
0x926e52d0dba4b89797848c316,
0x49ba289bacdd1664da6bf02c23,
0x28,
0x7dd2e8eb502cfebcaca52840f07da2a1410df98a05ed4bcbdd13c3ca97d7ac43ef4d188f3cd2913d4b4347eba0674ac5b6f61ab6b25be0d4b44520b,
0x6920dc7ac7c252ee3c4616e3e452bac74103050499ec695c0b96910453fdd240cafe0453d229836de050202925e76959405c16b309c71005b09c7c2b0915870017832b6dcc306151b6f85eb1d4e3e16a271f784b210b45e71e45274d7f0426e0823525e52f4,
0x293cb5769abbf8a3a5de5e50a1dbac2e5ad766ec6b5db3e5bfeaf6f65243afd7a60,
0x164e5d05a5a0b22cb38c1605f43f584c371e95530e7a95dba5bd3e396a4ef6c5e1ec9,
0xbd6578f82d0e621a2b808617cb2bcff428ae82378adf63a1f8bc8f4a2193f162991a177767652d3d0d,
0x44faebe8532bfe454bd1959f30d9e66,
0xbcacbc5381411c6f8767b581de5e90b88cad79827cf668452c3637d9d190a069b2aed9f6a51c3c65c90bc747426fa3676e3af0d78458bd5c3e920c14d649464956dc82428229bc59ff0bbd61b971bbddeed66edc5ed62cff841eef7bbadeee16e14f0df285,
0xd652f78a40f402d4bd9a25379189999caf2f19b6aba86e4d78befbd15810a,
0x15de1a282cb847bd30ad7bed0e883860df55b78a7678253945608f81563f4fd7ae8ac75b4c4a43ee08feeb0e806be759ef2931051a1ed0deec9,
0x331d7c63364f3bda2be060acc75c66ccfbc0a2bcf12785cd8c876086510717af3ad0c00404c5953d3ceac09ac69b2d02d4981d69ac25bc3b33cf02c080b3a811374ded2ffa3bda2d960a5fe77bdaa890e05589a0ad981457a8ad793027259bbf90d401706fae2892f6a51b2c0aa4352cea05b6719840a850dd63155e566102d75c5623af106190e4af145354bd6b57f4d661d863bd8163587ddd9ecb57fb2f7b6b24fbb8f75dfcc9,
0x2a5bb8f96eb6f792364657fe5a27508e52c695fd928a57ef57cc602f468ba4561d81605c0a4725045de08f15f2ff15a83ab0937e7d9a4ab3e46c4abb7b00f915410c9,
0x0,
0x5df68e9bdd64f5f6989c3c9,
0xa52475feee3c03328af29f22a079cbe3522ed0d1c52d170f78e4f74c9,
0x7551dc78d19ab16a3ed37b,
0x11598391ced77331d3748ef74c9,
0x4b40f4bfdd64fdd74,
0x53001bf81ba81bac1d1f19009ba91fb45a6f976b034dba557daef4344df42dd54bfa11a511a56c9,
0x5681c6ecf47d628fe340c16a47dfca3e85a6f941bbd2405e97f0f7a3f9773fa94cbfb549463d65375c91eb137e5b6a515a8a435bf36b02bd0375459602c5ae924585a19f1d681fde5fec2a5ed9550d867e33fd03fef3cbf16568182f75a0,
0x1450205b7fedd15f97f02e0b16dc7a0636f0df6bd445be09b1362cadf2f82daffe8ac4058b24f429,
0x51887d52f4,
0xfbbcbc3e867594aa6c5bba07bbb94d94e0c7d56cf4f0f315e93018fa7804fb527b4af15813f15de74fa84fb5b0d2569ec1df295cda06d94d9416a6907a,
0x57573b1f6cf211a08730591a478072058e41a0597673820b7b02096169ce141353d1d55a0933d046d1b5026a02cbb8072adf8400bd075492ec1639dec8ffd27251fd5ff9cd3579eb6bfee17d52d02c45d5eecf0bea3a94a1758ebd4204ea82530b49a6b50b14a14d957f2944954ff86f2db56a561cb0,
0x2ba6da57a02dad37f28a0d1cdd0e4a354378a8139fb4fd3e97ba7fa5dc489e9a95b7a5b5b7a580b1649d8e305c34e0f7429,
0x20d3685e0565ca2cbe8e0f0358f6e7e440b6bdab73f85917ce75de42b10a7fa596415628200b,
0x1a0a0a7e535a584414829a0a681a7a10f90dbc78d7abf7a03811022f1e352db2e0d428b4b4277ceb6160b,
0x31b3506fa3443d07025579a98e8145c3fc68a78dc175,
0x686cdfe928df691ccfb0a739f4bb2f4eb429e926673d2d1bb2f01bf7bbb2d192,
0x173c8be254512cb37598ead51,
0xaa2606be7e808786a9751,
0x114787915224514e198af019474a5ee97297218fd87fc6b951b4c0c25832944bf2d4712d1b6425b96bd7c505e97ae5ca51f49d5d2a3e9a63af944b12f4b592ce95caace489fd3235eb128953a68819d225fcbdfc7d1b40850027ba513902f4224a806f6,
0x155ffea5b0499901d20f341ab011695aaaaa56a225cd2b51e48bb9229e68267d6d29124714d04511733eb1570d2362532af8b8a93a8a8a006b1a5634906006b6ffa52acca9b0196e556a572ffa86fee38d22af0a4d4d0db9c29f3f7279dd7936e775f4c0c658333ff56091ca507cf72f53dbaae8aeed17a9a34cf1bc16a2ea8245d507b2640b8e6a6a4936ff6dff2b665196051ee,
0x32e53f1bfe24d550694a732d0307fec79d2b129e1af3f2fde995932a5c4e65e0ff7bf794f75d32a08b63da45ca99aafb58f632eeb3cdc225da5cf7429,
0x94db947cdf377e349b2d96514bd4ae01ea342f49d86ebe7955bacbee483db66ec3307e4949341b95826e0e95cc3e2,
0x3709a08c3e940ca57250ea55c80f43d94345257e63779cbd9837b7dc5e80c09c9edcab00f737d43a95ede8702f4ae4a49c0bde7b7e2fe909848a688568b6caedcadf1c84c3a1d8b8767a1d8acbdbb362b2bb7a0eea9273738651,
0x82b227cf189882b0d71ac4adefdc3ebdf5e1992c97a78ef43320437b7ac051,
0xeb4185c3a936b8228b478bca9be3573b3bd330813645be2f6cbc9169226d244796e076c5e3a7a4ee48137dd79edf526ceaf13221b97bda40a655af56bbbaccf8c3ed26d711be11be1b866029092bcb731be209c33155fdc384cab06797a1786eeb868441fc3c4fb9c2d6bbbac5e5bca3b4637a89470309140a3ddc333d6bc95bbc28a8b74abc8b861e28b0246c1b923f2fb7c092c449c03db90010e75979084d88,
0x6961d46f19667c8acb6332d26bc316365377588cbe30985ef123c6f467664bd7b8d631223229f43171af58267cb278fc607b4e38d,
0x494d7014d4a53f2e6b2a6985bb11f48ff2d44d2e5b3dbac253b77cb14e53810e4ba820bc59220c081904154b04a75294e7eeabe21fe3e17ed803b5843d51bbf2a10ea253560214dcbfa62fa12f029f97e5981c7894c78e62a63ab96853639c396878923effd9908ea6f2ecb8e3ae3597ed565f718a7fe514fd6bcb14ff64724aa51,
0xfa6cca7bcc5c47978c534441921d95eb194616b2926f36137676282250b4a361b322d9915ec6ca7bca395bda379bc4da394a2f1cd60c1e09a6a6a3d66268ae67c184171fb456476b0b71e35178d9a2ab922a3ecc32515c202d8b1928afb28902261dcccd8fb30e11d2e611d234e9999973691ab54d225af178c16a45b9680b5211f915fcf14da6f8e185a3db29c4872541068c28aec61a243b67ecef5fd45fc3c0a7854d60e22b8562cd623df2e68384354eb32b58d30e147bbcb5a0ce29ab6b06b46c169ae5ce58186e61d1c1076305408427ecc2c4855be0e1820b09d5bae51a6345f498d218562638bf854e195bf02e0fc549641d5bb971484fc699074ebf1b70ce15ecbf85f9dc50f85234638a955eadf44a94a63875d745cb51e2f178b20a9458619e429a75c0c3c7f4a571a8e6b4a0a0c737070f1818494ebf7de8536c510d8e3e1ec9,
0x14e3ea53a1f59e955555740a83229be2b2d240e5112237bc5a0cb0fb27a5931544388f5f4806fb442f4c95701e43d29e86568c1672b3dd57cd164abbaa6682851aa1213778e596a8fa0371226ad77744dc8d36d3f69f43b88de8da7a99b04593133e30a4761bc7c169c7da78d6b43e678fc8a99ac715c65ee45be1568d6c9,
0x1b529b86a29295aac9669eee11,
0x3178692456af1583f55aac4daec5f4d668a88b2dafe1c6fdff5f3a9a70dae9363e2b23563c5f4b827702f5c8e7bded4a749fe158aa3593c6ad7a797eea274e9a20286,
0x2ab6ea4fb90e3c915c3e41f9e43dc2f5547648c378ff71bb886f833c08190aa2450f64b648b87baff75c352067e1419f4465c1ff13e03fbda4794e494408c819468381177a3ed217c3c74d78dc5176605b52435e069c3b1,
0x2462ba5784594ec74b5222ca7788514ccb8da5bfbc1a9251229d78,
0x24b8ce713be5f3b5,
0x1ddf90d,
0x1255a48eb39c936b5acf775814a6b6bf1fedc85,
0x7af7959477a498bfb712724fd96cab0e769eadeea9767dd55a8a4d3648ea85,
0x1a1e0bd803b917f73e904fc33d07ae823,
0x6a6f4,
0x35a29ea9ba29a198a86ecd2a93feabc7c9c7ba7a903a4fdb5dbdfbe0944bd5dc95a2c515deb47610,
0x11d443460a2c0d47561a4418b5de55ed54a75eae181031503a947b50e672a575a405976aac2a3c56b58b0297807a2bed55ac5f89bf0c0a188711b0fc68115f858bf08fadd17424d355be3c9,
0x800a1b13e962741bca3b5,
0x1dc25fc11dc25028c947cdd374a3f4dee9075,
0xac851425a6c56e74a6ab28b8977a9bd2ab2203,
0x0,
0x0,
0x0,
0x0,
0x1a5,
0x1a5a5,
0x0,
0x0,
0x0,
0x0,
0x31843,
0x0,
0x0,
0x1b584e59ed28,
0x5286598db,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x7efe1e,
0x3cff82e8f37e,
0x8ebbb7e,
0x0,
0x3eb550a97fe,
0x607cbd18bf4109570ab9bd84b57b28fe9ff2db,
0x18d45fe,
0x8ffe,
0x11955fd3557fe5575e7e1e,
0x14bb5b63c05aa61139800c19c824906052c1c07083f02239d34316883e5348860484ca181a1b1a1018ba821a71a5d7d41b6cc692086e2,
0x189ce739e18eb5e75ab17e4e7e39532b6311a447ea9957e11fe09623332058cc017171a2d0ce0b832c53862e788c064e72161f50d39f24e7862194ec9cb99ce8e5aba92,
0x2d38a07b440fa25a10fa2bacacb7151133e796228f70f13f96a196a2e5458d9e43e4fad7a1ba417a11628fb102ef7e67f85b84e0db3e16e1350e5c2dc248673f45a68d2f59,
0x1f3ee4f9f22fa9af9a894195f9c22c42afbf0a69c8d51772b4bc30a68d1262c6b2bc23ff39fa9a83174c1,
0x44682188b5bccb1a14684a2ceb16b7228a739d1a906360e85d23215c6349911ac1d87490842189e9c6d7a54545442e9ce5cd7a12844b223484bd2a0221af71b4083a041e73160b1672e4844aa5c8c74e763680c2a20ebd19414dfb1674cce74acbec71b526df29cb650dc21336f940ce5b272e1f1ea68e4e4e42336e0ce311ee20d3223ec745d6dd6deeab6fa2fb6f9b7a6c1f4896e9d175b75b771b1ca9b7c1f4f560fa445a19444cae971f49088d48ac186b195c679b78a095ec5441a2f6a0d044a89102654568b8d1962940d194539cf7ad0b7542a55d6a341f4bd86714b67af8d506046c6f58fa236352c34a488d21098d863d7af50b425e9ebd7b10f5e84bd213d71f4ca96da450fb1c51c525b2f47d28d73fccbaa51c680c229d622245b186c2c32d50d6bf1832192de8bd8ba52d58ba73d8a29ca12c103c,
0x33a2236851a31b8408d491338ba132389cc369ce2706bc116169123c4ce48fd038a47a17f526104dc8768d26a1e2b01285fdbf463bf48687061d86751fd30fac712f0d18d3dbfa61f897ccd08928e258f3319d0b6bc7a71461653cbd244cedcb08d5ac6cd673079a48f9123cbf3a696939c5681a02474819c6671c9f48f99c912850a3d21c88d26dcc25cdcc6ee0a75c8a498d2185786d0c376de4db7956171e042ba4dcc6916409b96171f3146e635701ab8f39c9f6dc350a15d712bea2b6dc409f51582912972242bc340c2e06494b9c36dee6dbdb6f6ecbf94641dd603021c2232a6dcee4239704f2f6c01800150c9a0c00c9a201860f2c146019d575e079a6099261c494ce59891ca722647b13cd884917ae51ca38cc8e23ea2706013236013236013238c28c0dcee64739b8949c72c4ca3020c88793c9809c24034f3b918b92ef84092efee1e4a3b1e1e34c8d4064e38025cad5840dc1cb2043096ea06c343444406b006f8fe1a9baac39632b9618cbd52c65a5bda9125b4070dbddf3250011691c034b29aba594eefe9655d1b1928c2bacaba6a916e115d265420be518bd05f45fb9b93ce126713917538a01140305865b3ef232601f5c97182db846fdc6c488c5f4cf9540237fbcfdf5ffad4b0f45f6cfc26aba894ab6cf12e8ba8baf5bc7655d772d9f25eb72ab95835687fa98687f45e3889475687ea6528be87c8b35e55d45343682c3437cab28ea5d5699d02bbe4f91dc3e1bc8f86f23b8722fe8175d8ea6972acfa16fa2f8341f8215a8e24ac128ca3518223a511c7380,
0xc119638395428132113380e01602497f1cec2408a1c2aeee57fb9cf2a672445079525cea54c7afe4a46fbfe65651c9cc02d71639214bea5172f59cc0a27e496450f437433f08727f4c5cccdf7c8104b224a73c15005d20a284394592eabf99459cc73024a13f30546c307f273382273f0e47e60be32004b8ffc62788a792e812ddd5a5d723e5b118ea68488a08e02c37ea132cace,
0xa8024de7a74dbe2348876e25375f12b052b88dded629847d06c1e0c0753f5e11f41b411c137620e5f2245581970237524fb11f09a21081448ac6afbf98da19f727e2fb0af909b1a12a44888db183b6e3dfe084edb1aff7afd8629871a8d723919e24e71,
0x21a0f1b35e5263f774f144302f26c6d8c482425a422180ec883f2018c687b12ac442fa12f0396260468788d085c683faa192955c623f506c3e9fbea209673b17192ae4c7f0b347f36f0934fd11a0c731f91d9993712c9be1105ee39da1e832ad878201250b2b650d60fdf242be561ac59454473f7218240f25924ae13307349d04a1df043ce8aa0d95fc51c61f4eb0844d051534955dbad8a0d0ac394c7498e8298e91fd3214db8ef4fdf2cbfaeae5b25cfe40655e65edc7b4ab14e9a9ed1c1,
0x184f9e61589c7a307cf3bd0d61af2b4773abf44c27ec32168254ac6b477ef43325b7a7878bad4b6875bd761b87c9f5d6c3e686c3d1acdd207ac3c1,
0x624bfefb93a982262a2e01b830e7178b4270c04428575c38dafe878a0c19c67c5217e3386b186217ce5883051882faa855b15838e7b16d7e0d53ebc90a27842a2ec78a210b69c526e5b142148423c18714262914381fd791dbb809c5a9804615cc98b2132c37b104a98188874b078ae2188b4774042640c3018cac46bc1f62b121c04235e57c0c225317c6a362f558ba431ab6302feec4f7453be2086115ce045f543d017cf7e77fb983338d7fdcc19c9c41e3827860f0f8a67b120ed08b8178e20e41eea1352c7fb04ea12e1a61bf3b0dfe29ae2e29a004b0b2fd60d94201e37246e0110c7d5e1cc1a8d83e8efb8f98183ea50d978b83f565a1dcf019ed080a42b10ce335c7d961a19f1783fc9ea3bf7a4087520f2b814858262407a19b6747714e7240406d479227f7d443875820339ddfe3a88d94e6e26532034b100ebb9254e3c9808849cf93ca73e4f212084a1222e44c992f22503390b4089d77138e686905b9775397108f28c39fd8ddc391e572c3f23716f4f930e25ad792de78bd0d1c845a593d687268e5a2c9eac9c9a5968fe6cef565ecfa1f9c5f917cefef296fc0b8a71e7eaefc8f55b0be85eb7f25c42717e6afdc5e851a82b2c177bf5cb284dc5c727c4dd6ba44211f1200,
0x64ec7068524c21a4e939163e33a32f82138f2998c9e53262cbb1a170157951ff59233b97165de057d10d96a3e1b85b2c2787736391332990c65c793e347a89526584ce08c2171984ce510c134830106532710b951bd8bad84ac0847ced534e9ddbcbc675a6be3e76821d5e3bc364cd1bffb888cf478de3bca899c4fb5131b05f25025c050b3e057914bc7cf22853aa5af7442d0e4f68d4,
0x6287906c53831ec54b8bf831c0a11123ffa8891f90e0438a6220408c52ee021300b398294929010c52fab14e71ce08f56f056f0d8fd5cd807f0d07c93d8847e74727704076f02a901dbc0736cefce12e238757efef8ecef3ab6711391d80690bcdf1c0c1fd8048463bc27494aaaaaaeac3e3a02aaaf8f540702afef8ec23bfa83d309222dd4c78013ac447001355447b0c3c2e4c08ae42088884e2e175ce70f351dc5a30089d30baf1674475f73973c4c17d5cd07d7dfc93731f552c387e23a30111a6180164e97c9f5639c058ddac0e11bb5a1c3d40270f53c2446dd7b5b8d07f6bcec149d2f617241935420f02419770e75116aa9ba83fe8835f42448841fd05b84d0783463fe972bd2608cb90977691aa4b555d2f8d21197a1522ec574be37263466d63575f25433554eeff07fca88465c8433d37fd2f85a91d6d49554955467b6d75fd2fd2e43b543a5b5d2f254265547524655475224b23ea8e948ca7da1a4ffa2fd0527fd17e16e125d022e83605f9904e086cfa32e931ab411ec0254,
0xf9a0fd51ebf88af394e5b070c54b2e87eb0f9ecec1ca9652ac1718caa21250922a872c156f1f360b15551d4caaac15155cfbe0a09f7a9833ef82c0c31818b81448888975ce1962f1f14abaae29892b18147072aeb1338ab18eb51ca0e3c602060629b71d5302609b0553ef753182c5390011d3ef999f772e0cee65031f99cb833ac289f772a758728a6229c830586023cc236045f92b71e1551108bf13733c68328611257b3cd8580eb8563fc75c2ecf1b040f65e3a140d9c115bc672c483f61ee3439599514824c52f1958f54b705a49a6677dffb2b4271c404999983261c20630602a901930e0015213ee9301d188f73242a5b442a413724a84c10d46fcd949b51eb4cece8f6a369fd71ff64e9a5f653ac7ba3f98846e3fa626feb8fd714547291587e399579204562227e7d1532727313f3ef20311550622045b08dc691614c1cc2468cc2d022a0300c2df3ca88b91f9f7cf627e79500330a33fa8942f5508a332158c444a289a163b1a4c8681acca37bdc6a87f1725fe06c38e3741cc6a7b21aa49f582e242913dfd15785c7d7e29ac6d89cc8b1c87d5616d1131778454319d0907624241951808a44543bbfdd3ae64b09721272a51713054b810a7b52bc4f74319b77ff00cc1a70e493a79221bc3c7c87c87ce3f21f8d414325b490e972a1f31fd73f21cc6d4895474331b8ddac6e409818542aa8d2a6889504675f05070b3613393272a3d4dfeaa36cda3724494f1ad23985078185069ce3d5619d41d8e0bd117d6e782ab1319cb883abd5c121ec305d73be8ab46158913570aab0be823e83e4583ebab41fce8ed171c5be25e2c23f3a75f0af24411f9cf9d18584b1e83f26f8176dca7fc23fab397cae7eb00338ee216e4e76dd7283a2f0705718b45b17ab9cc5b8ae54f171a2d8beae09062db1eaa160c1417e685e5838af141b0bfb106a0daa942d02a543507c5be9e83e2d8a4274f14900af93c70c5c66958d4a4a74f41fc6de6c6f2e1038711afdafe3374f92c51ddd3c67957115f9a8c86843302be7f2d93f7fc8361b8daa919d6509030449952818,
0x888d00a8289ac7548b7efc917b94ad4b2916fd4d20f30e107b19ec42622d3d114e308d0845a07f819e103c8b0cdc49903d239074ec6e727b9c8dcee230559103d6a22341be49ef91886c4ff7b2c841be4b58dfadca4b019b8c8f9f44c61df3cbb93861df327d01b9c3ca438b4fc61e24664d344c198ccf67daa12aca727a4d42eaa1e9e88e7471090f4f4453d8cc980dd3a6466591832b219cee2aca47f299e5868229ed8ce8e112006e2455a8aad40901bd3104f6f1f2af93b430f429a6005ef634c738aa6097ba07867d35181413de4f7bfec9fe3d3df23872a597c270927ffd9429a47344e20f1c45a704e09c4e09c138c1e7007290b8b8f0144d9e957f44,
0x9c2445688da0454e8eb11070fc7d58c335b7a024e33ba54,
0xf151830084f224543bc13cc6b0712a7822d0679100b10cf8a738f4e16b219691c7139c7a5893bd271c46018afe9a20ce83c2fa4258b8ac1e33de7c2583907e2c1ed314b2b1b71d2c641a7b60c25d219ac741d0741ac7e9de7c833e7d0dc25630ccf9fdf7e7cf84c67b4b92cd4c6e36b38dacc67594f719c6659c68360dea1659de0b5c84a36b30d20f21cdf7faee73e1c80472c55dfe453fe9b577a6da7921bb822d130786,
0x223f11f882329889c4811c3615fdbf748062f1725fad2188aa49219483d32ced2cece32bf421772491862e1773aefe2f43812c61b5dfc4f08041583315211485c11520317746192236182bf185b112788bc623856864453c83093f0bb1b1e27e70311449e9d0d63e0210c489634242e3388b8d719c05b07d0927f851ac6b9e64aa156fd3a6e18f680b8d718c63477f6b2bb970c1ee0f382922b6825d33a560ee46a79caee2678ad2ccee4fb6b89be67cae673a4a0670dc0365571fb9c89d63b9e9913926744080d1327467752d1b1d8f2405832e3dc60927ea49368e3fa45,
0x43447f88982730a86e004c1093906e39915e3c1b8ea3c762c5ac78112fb57ab63f4d3c51765e708d9675814dec5a7868e0441beb8203a71b2f93d2bd23d8695e91e05c6ba0c0993aa152,
0x82dcb6d8e040584ab5fb53fd3770e0e7f875c6,
0x718ec76321751a0f68d4,
0xe347e36ecfb35a6981b5be2024f5ddaed5cd894936ba86c85896c7c8c75b67376c4351ed7049bb061e1e92e2426f52ea52d4dba,
0x3f90bee9d7f970a3f55ff0d767fc51fa6ad53707f9aa8592a287a85921a2855d8f53038be558eeaa154845a1e5143d11a9eedd4934a936f16a99969742deec7b2cd03d527a7a965208b999d01ecb4b4b040f5e9b343a17df6659a4e763e8ff07dacebe0a0192078829dd41a36,
0xc52c35b5a21a46a2a1b1429668b2b61fa4b259a2a2867f28be90cd6746d7adb895659c1ea95629c09450ba2ba6800f68d4,
0x1dff628e11,
0x304eae9713c8a9cec5d2507d3c1688e93ad8be1e5e143cb188f52cf1c3f11e22f9d5968174fe65a9a256805aeed623f0400284ce74ddd6728317ffe112071e85a4507a7e03759c003222f22e7839b47f8faf42d533d,
0xb8f9a8e735d60ef9bc857b800e739827c857b92c71f201caeee3e5f5f0ad72732ee93884a8f6ce6e3ebe43a4fafce625407004574112cb6310e38c4022547b925a16d7dccd7208793bbab843434084b5cabe4f21359ce00156200cd7c9eab8e4d742858a89066b094d71d4181d5a8238f147e81d5f9ab850ae7db4b3d16bf0d06c429a80a3f81ebb3927e9bb5927e9af450eba00b39021604f4049d744b147ead012d363d35aacef957aea16fc977638140b2da4122df9bc6777c72cea700b6c2bfe99fd428fd345905c69860fe22,
0xd55387520c105095cf6a60d496eba800b04440d15da6f66700a8e9b656a9075,
0x34da893e5342b113ac81a160ae450788d88868b46ce6e06bab56dc529e06d823d25c03c25fccffc06803f8b8b0df4275d0c51eec51ba54,
0x11b67abd3e5c659a15503dcbc956c746b7fca388b10fba25f774140f65a39a07a2511db7c44c196038a8228c8684582b6aff30fb48a8a42dc4a62fe23430188,
0x193e86a40d5b75977e,
0xb00a42cc34330df80,
0xb3fd5916,
0x6547b9e,
0x652d8b1c8106c09c06d10b409c0c9c624ad88536e394efb9892b09b0c1ba5,
0x31d4a6401ca741bdcc803512146e09b775f94d88b6f8f214df0629ce78afa3ac796ca92408325a52da5fe977589da0a76ac5ddb7d600fab00b7f750b20602c6401970dc080e205f72ee65c0cc0323f90be9147cf8eba4a509,
0x4b09ba3aaf527d2fe999e78b3ebf412d454ca8,
0x1b8535cac75196e0e03b2418a12,
0x111e9d8ebfb28a424add3e921447e0f4aa6fd3b9185cd37853505736413dd65a509ee,
0x1315ef54abefa57d329e667e9e7a,
0xaa121055eb1843d68c6094110130445b086c5582b7d20a37961b7983b919259b2029f0420e17823ca93be585e2ee026f2ebff3aa0f4bef966de33053d631d4856f1b2,
0x1159029e852c7de3ef90bdc6cea82a58578b1bae85576c31b0a09d630e5a1cb5bcac6cc37377739087c636f9e5bc6e04e1a1319,
0xd6b14750acc9fe3bd607c0fc7cb75b7cb712cb7cad63621034035fb60379e6c6d41c9993ccb0f2628c9ce435598bcb0d56a11509,
0x3868015bc4a9e8835cd51c91057aeed1e3238417b212ade23efd64ade89981e376b0361a12936cf991c0e417c575d5bc71b59ba1a0d496cec660ad0caaaecf941a1551d1e0a15c60938d9093854fc04572895f26d8ad78a126c5e3324d8aec87e3fce409849c8ae5575f28486f5a282839434577c775fde6f417bb5a0bbafe435cf73fbf72f552b7884e30fbffac20,
0x1c667a39a09b62b505143c423d12b7a75a86b1082c17d2a18df27b029af007f5824878807c8794eac425e1e13411222e13a8f08e09c56934495aa7c,
0x0,
0x5948f623ceea2a3113db9c3,
0x229177368e297717793eb77292b4f71b52daf0e13,
0x3509f7bee40ac34bdac0dfeeeda,
0x2f4e583fdf23941bceb6b0e5980,
0xbc555d9b4da1da,
0xac13c1c1a12a4721a13bae2d2dbafeaf96dd71aa2a176a45ba3aab635f75f0bd51afbae85c2d168a8b4544ebddc755277744982611f5b3cf35e46f88735e46f8e4f54,
0x6e514e0d61573a38d04ae3a75cc2a0807801ebab771e60be83ac12dc700ecf640d6c6201273799a8c737973c504582598244dfea6e04ea2f565179ebab28be2b21e832bf8c1595ea5e00e7f5c1a414552,
0xe01427e8345562ca0cb19b99bd1456b2c1edddcf935fffb790458e8b224ad2cdddd74acc5fd39e6,
0x1b5be39b562,
0x1e78e954db74b4b106e3c92f5bba5a4b20a5ab04e46434a4ed4beed69660ea5068d035594b2c85ee84edc2d7c4ef3dad7c35f9f2959abd15966aa97be6c20197a,
0x607ad696c2e12c004e800e11306eee41e1e3e38272832c730015bb6b22088b5bba73dd436bf9c252e16056e04475529160429d7b901170d656563284fc36a458393c10822c2eb7b9c9c53a1489ced55b42b00dc65ee7a094a96ea,
0x52d59075872a5ad6a5ce672a58e427c7a8056b6411e7e23ffa1bfc12060bd0723fd364b9ced7bbab460,
0x73b9ebba4250d2b1d75b2360a57c757b0fcc8d81baf9ac20e4f54,
0x8aee16dc42dc40e1be2f48501c8de7a5e10a6e09f5c43fbbeba4983b7efef06ff00909d6494cde2f681f7a0752f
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
