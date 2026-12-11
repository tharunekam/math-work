import CoreAtomValue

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
    rcases «omit» with ⟨fourVal, fourBound⟩
    have fourCases : fourVal = 0 ∨ fourVal = 1 ∨ fourVal = 2 ∨ fourVal = 3 := by omega
    rcases fourCases with rfl | rfl | rfl | rfl <;> cases s <;>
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
    cases s <;> simp [Row.lits, chainAtom, Satisfied, Atom.value] <;> grind
  | turn a c d s =>
    have u := L.uTurn (a:=a) (c:=c) (d:=d)
    have v := L.vTurn (a:=a) (c:=c) (d:=d)
    cases s <;> simp [Row.lits, chainAtom, Satisfied, Atom.value] <;> grind
  | extend a c d e s =>
    have de : d < e := of_decide_eq_true hr
    have u := L.uStop (a:=a) (c:=c) (d:=d) (e:=e)
    have v := L.vGrow (a:=a) (c:=c) (d:=d) (e:=e)
    cases s <;> cases e₁ : h c d e <;> simp_all [Row.lits, Satisfied, Atom.value] <;> grind
  | avoid a d e b =>
    obtain ⟨ab,be⟩ : a < b ∧ b < e := of_decide_eq_true hr
    have z := L.zNoTurn (d:=d) (a:=a) (b:=b) (e:=e)
    simp [Row.lits, Satisfied, Atom.value]
    grind
  | stop a d e f =>
    have ef : e < f := of_decide_eq_true hr
    have z := L.zStop (a:=a) (d:=d) (e:=e) (f:=f)
    simp [Row.lits, Satisfied, Atom.value]
    grind
  | central i =>
    obtain ⟨p,q,r,s⟩ := L.central
    rcases i with ⟨fourVal, fourBound⟩
    have fourCases : fourVal = 0 ∨ fourVal = 1 ∨ fourVal = 2 ∨ fourVal = 3 := by omega
    rcases fourCases with rfl | rfl | rfl | rfl <;> simp [Row.lits, Satisfied, Atom.value, p, q, r, s]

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

end OMA.E107ReachCNF

#print axioms OMA.E107ReachCNF.valid_of_rows
