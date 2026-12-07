import Mathlib

/-! A new rank in one of three concrete planar configurations forces a true five-cup or
a convex hexagon. All source clauses are built from geometric configurations of four,
five, or six ordered vertices. Each proof branch has at most seventeen geometric rules. -/

namespace PlanarInsertions

abbrev Lit := Nat × Bool
abbrev Valuation := Nat → Bool
abbrev Partial := Nat → Option Bool

def atom (a b c : Nat) : Nat := 256 * a + 16 * b + c

def holds (v : Valuation) (clause : List Lit) : Prop :=
  ∃ l ∈ clause, v l.1 = l.2

def extendsVal (v : Valuation) (p : Partial) : Prop :=
  ∀ k b, p k = some b → v k = b

def assign (p : Partial) (k : Nat) (b : Bool) : Partial :=
  fun j => if j = k then some b else p j

theorem assign_sound {v : Valuation} {p : Partial} {k : Nat} {b : Bool}
    (hp : extendsVal v p) (hk : v k = b) : extendsVal v (assign p k b) := by
  intro j t h
  by_cases hj : j = k
  · subst j
    have hbt : b = t := by simpa [assign] using h
    exact hk.trans hbt
  · exact hp j t (by simpa [assign, hj] using h)

def surviving (p : Partial) (row : List Lit) : List Lit :=
  row.filter fun l => decide (p l.1 ≠ some (!l.2))

theorem survives {v : Valuation} {p : Partial} {row : List Lit}
    (hp : extendsVal v p) (h : holds v row) : holds v (surviving p row) := by
  obtain ⟨⟨j, b⟩, hj, hval⟩ := h
  refine ⟨(j, b), List.mem_filter.mpr ⟨hj, ?_⟩, hval⟩
  cases hb : p j with
  | none => simp [hb]
  | some s =>
    have hsb : s = b := (hp j s hb).symm.trans hval
    subst s
    cases b <;> simp [hb]

def consecutive (s : Bool) : List Nat → List Lit
  | a :: b :: c :: rest => (atom a b c, !s) :: consecutive s (b :: c :: rest)
  | _ => []

def support (stamp : Nat) : List Nat :=
  (List.range 16).filter fun i => (stamp / 2 ^ i) % 2 == 1

def packetRule (slot : Nat) (s : Bool) (a b c d : Nat) : List Lit :=
  let x := atom a b c
  let y := atom a b d
  let z := atom a c d
  let w := atom b c d
  match slot with
  | 0 => [(x, s), (y, !s), (z, s)]
  | 1 => [(x, s), (y, !s), (w, s)]
  | 2 => [(x, s), (z, !s), (w, s)]
  | _ => [(y, s), (z, !s), (w, s)]

def hexagonRule (mask a b c d e f : Nat) : List Lit :=
  let mid : List (Nat × Nat) := [(b, 0), (c, 1), (d, 2), (e, 3)]
  let side := fun (s : Bool) =>
    (mid.filter (fun p => ((mask / 2 ^ p.2) % 2 == 1) == s)).map Prod.fst
  consecutive false (a :: (side false ++ [f])) ++
    consecutive true (a :: (side true ++ [f]))

/-- The support mask is the low sixteen bits. Every malformed stamp yields none. -/
def source (stamp : Nat) : Option (List Lit) :=
  let tag := stamp / 65536
  match support stamp with
  | [a, b, c, d] =>
    if tag < 8 then some (packetRule (tag / 2) (tag % 2 == 1) a b c d) else none
  | [a, b, c, d, e] =>
    if tag = 8 then some (consecutive true [a, b, c, d, e]) else none
  | [a, b, c, d, e, f] =>
    if 9 ≤ tag ∧ tag ≤ 24 then some (hexagonRule (tag - 9) a b c d e f) else none
  | _ => none

/-- Four-point packets avoid both alternating words on each ordered three-slot subsequence. -/
def Packet (v : Valuation) : Prop :=
  ∀ k row, k / 65536 < 8 → source k = some row → holds v row

/-- On five increasing vertices, all three consecutive triples are true. -/
def TrueCup5 (v : Valuation) : Prop :=
  ∃ k row, k / 65536 = 8 ∧ source k = some row ∧ ¬ holds v row

/-- Six increasing vertices split into a false chain and a true chain with common endpoints.
The four interior vertices are assigned to the two chains by the rule's four-bit mask. -/
def ConvexHexagon (v : Valuation) : Prop :=
  ∃ k row, 9 ≤ k / 65536 ∧ source k = some row ∧ ¬ holds v row

theorem all_rules_hold {v : Valuation} (packet : Packet v)
    (absent : ¬ (TrueCup5 v ∨ ConvexHexagon v)) :
    ∀ k row, source k = some row → holds v row := by
  intro k row hr
  by_cases hp : k / 65536 < 8
  · exact packet k row hp hr
  by_cases hc : k / 65536 = 8
  · by_contra hf
    exact absent (Or.inl ⟨k, row, hc, hr, hf⟩)
  · by_contra hf
    exact absent (Or.inr ⟨k, row, by omega, hr, hf⟩)

def replay (p : Partial) : List Nat → Bool
  | [] => false
  | k :: ks =>
    match source k with
    | none => false
    | some row =>
      match surviving p row with
      | [] => ks.isEmpty
      | [first] => replay (assign p first.1 first.2) ks
      | _ => false

theorem replay_rejects_model (v : Valuation)
    (valid : ∀ k row, source k = some row → holds v row) (steps : List Nat) :
    ∀ p, extendsVal v p → replay p steps = false := by
  induction steps with
  | nil => intro p hp; rfl
  | cons k ks ih =>
    intro p hp
    cases hs : source k with
    | none => simp [replay, hs]
    | some row =>
      obtain ⟨l, hl, hv⟩ := survives hp (valid k row hs)
      cases hrow : surviving p row with
      | nil => simp [hrow] at hl
      | cons first more =>
        cases more with
        | nil =>
          have eq : l = first := by simpa [hrow] using hl
          subst l
          have ihNext := ih (assign p first.1 first.2) (assign_sound hp hv)
          simpa [replay, hs, hrow] using ihNext
        | cons second tail => simp [replay, hs, hrow]

/-- Determine the sign of an old triple by transporting its three ranks down across
the inserted rank and taking the signed area of the three planar points. -/
def old (height : List Int) (inserted key : Nat) : Option Bool :=
  let a := key / 256
  let b := (key / 16) % 16
  let c := key % 16
  if a < b ∧ b < c ∧ c < 16 ∧ a ≠ inserted ∧ b ≠ inserted ∧ c ≠ inserted then
    let rank := fun i : Nat => if inserted < i then i - 1 else i
    let x := rank a
    let y := rank b
    let z := rank c
    let area : Int := ((y - x : Nat) : Int) * (height.getD z 0 - height.getD x 0) -
      ((z - x : Nat) : Int) * (height.getD y 0 - height.getD x 0)
    some (decide (0 < area))
  else none

structure Trace where
  split : Option Nat
  positive : List Nat
  negative : List Nat
  deriving Inhabited

def check (height : List Int) (d : Nat) (t : Trace) : Bool :=
  let p := old height d
  match t.split with
  | none => replay p t.positive
  | some k => replay (assign p k true) t.positive && replay (assign p k false) t.negative

theorem checked_case (height : List Int) (d : Nat) (t : Trace) (h : check height d t = true)
    (v : Valuation) (hp : extendsVal v (old height d)) (packet : Packet v) :
    TrueCup5 v ∨ ConvexHexagon v := by
  classical
  by_contra hn
  have rule := all_rules_hold packet hn
  cases ht : t.split with
  | none =>
    have hf := replay_rejects_model v rule t.positive _ hp
    simp [check, ht, hf] at h
  | some k =>
    cases hv : v k with
    | false =>
      have hf := replay_rejects_model v rule t.negative _ (assign_sound hp hv)
      simp [check, ht, hf] at h
    | true =>
      have hf := replay_rejects_model v rule t.positive _ (assign_sound hp hv)
      simp [check, ht, hf] at h

def heights : List (List Int) := [
  [-21,-9,-9,-10,-12,22,18,15,13,-1,-4,-8,-8,-12,-15],
  [25,25,26,28,-27,-17,-6,-2,8,17,4,1,15,20,24],
  [4,5,5,9,9,10,25,27,30,34,4,-27,-34,6,6]
]

def traces : List (List Trace) := [
  [
    ⟨none, [597027,525249,655423,787661], []⟩,
    ⟨none, [655423,597027,722150,525250,262215,589887,787662], []⟩,
    ⟨none, [720959,618533,728108,525252,722126,787662,787676,131143,589887], []⟩,
    ⟨none, [852031,618537,728120,525256,787676,787704,1387720,589887,787662,728092], []⟩,
    ⟨none, [1114175,597041,787704,525264,589887,787676,728120,1387728], []⟩,
    ⟨none, [589887,787704,525280,1387744,597041,662584,1114175,787692], []⟩,
    ⟨none, [589919,918776,581824,1387744,525280,656856,1387968,1245419,597065,597073,918764,1114207], []⟩,
    ⟨some 55, [721131,1245611,657304,525280,582016,1387968], [65929,263041,589983,1180920,1388416,597129,597137,1180908,1114271]⟩,
    ⟨none, [590111,1181048,582400,1388416,525280,721363,591299,597265,1453952], []⟩,
    ⟨none, [590367,1181304,525280,721811,591747,597521,536320], []⟩,
    ⟨none, [590879,591459,1182840,525792,722323,593283,617489,1181574,1519296,539904,597509], []⟩,
    ⟨none, [591903,592995,1185912,526816,723347,600451,620561,1183110,1522880,583936,597507,617477,1519200], []⟩,
    ⟨none, [597507,1522784,528864,602499,1186182,585984,620549], []⟩,
    ⟨none, [602211,601603,1535072,538144,340994,79874,619523,649219,1568960], []⟩,
    ⟨none, [619011,1568864,550432,353284,647175], []⟩,
    ⟨none, [647175,1569152,557536], []⟩
  ],
  [
    ⟨none, [596321,524319,1376487], []⟩,
    ⟨none, [596322,525190,1376487,1376494,524319], []⟩,
    ⟨none, [596324,525196,1507559,1376494,1376508,524319,331813,1376487,1442702,661924], []⟩,
    ⟨none, [596328,525208,1507563,1376508,524319,331817,1376494,1442716,661928], []⟩,
    ⟨none, [596336,524319,524536,458809,331825,1376508,661936,525208], []⟩,
    ⟨none, [661872,596448,524335,200753,1507571,1245436,897136,1204704,525224], []⟩,
    ⟨none, [727408,661984,524367,200808,340048,983292,1128256,525160,525256,330176,596336,596448,1507571], []⟩,
    ⟨some 103, [327881,209,986259,524431,524529,338064,1246108,1126272,525256,535176,596448,596704,1191808,526024], [197057,198849,264640,986310,727520,200865,200872,983283,986275,596400,1128624,1126272,525224]⟩,
    ⟨none, [858544,524559,524657,340240,983964,1193856,535304,201089,461569,268545,986499,596400,596832,449,1508259,1509187,1126272], []⟩,
    ⟨some 137, [328457,986883,524815,525201,984732,550408,1126272,1509155,596784,1125168,850432,549640], [262929,68353,199425,268801,66352,986886,858848,201249,983971,986659,596656,1129008,1257344]⟩,
    ⟨some 410, [329226,3592,334856,850944,526097,550408,1126272], [329219,263697,67120,984739,1125552,859360,1402752,850944,201761,1248803,597168,1129520,1388416]⟩,
    ⟨none, [1121456,527121,366608,864128,850944,597168,1248899,1518723,1534470,785408], []⟩,
    ⟨none, [597168,529169,539656,210960,1251865,1121456,866176,553480,1520771,719872], []⟩,
    ⟨none, [601264,533265,537617,551944,223248,1255961,866480,878464,582152,1536131,719872], []⟩,
    ⟨none, [609456,1244160,552993,247824,878768,718864,1564803], []⟩,
    ⟨none, [625840,719872,581697], []⟩
  ],
  [
    ⟨none, [595983,524439], []⟩,
    ⟨none, [596022,524446,595983,1048983], []⟩,
    ⟨none, [596028,596372,524532,1048989,903181,737342,802878,1198140,524439,595983], []⟩,
    ⟨none, [661564,596760,524536,200760,339992,602127,1048990,596028], []⟩,
    ⟨none, [727100,596784,526224,983544,1229232,1128848,524443,602135,671806,1049014,596084,1049080], []⟩,
    ⟨none, [661936,596832,526240,596400,1229280,1128864,524467,602169,671862,1049080], []⟩,
    ⟨none, [661984,526272,596448,1128896,524536,602225], []⟩,
    ⟨none, [727520,524491,786936,526272,596896,1129344,602289,1311224], []⟩,
    ⟨some 24, [2307,346369,1395168,524683,555264,596273,786936,1311608,787384,597792,526272], [267,291,262413,197409,66316,263940,1311608,858592,1406720,602417]⟩,
    ⟨none, [858848,525067,555520,788280,526272,197505,67201,280065,787363,673318,1312376,596529,602673,1395424,1047040], []⟩,
    ⟨none, [859360,526083,556032,788280,597041,603185,1395936,1047552], []⟩,
    ⟨none, [1121504,527107,789304,871473,604209,1427680,1047552,1113088,596999,1395740], []⟩,
    ⟨none, [596999,1127431,529155,372737,791352,1113088,604167,873521,1121308,1397968,1429728,982016], []⟩,
    ⟨none, [604167,1538240,533251,225281,1127431,1401884,795448,850944,877617,1433824], []⟩,
    ⟨none, [612359,1562816,541443,249857,880665,1402628,1433808,850944], []⟩,
    ⟨none, [628743,850944,557827,1434376], []⟩
  ]
]

def rowHeight (row : Fin 3) := heights.getD row.val []

def rowTrace (row : Fin 3) (rank : Fin 16) : Trace :=
  (traces.getD row.val []).getD rank.val default

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_checked : ∀ (row : Fin 3) (rank : Fin 16),
    check (rowHeight row) rank.val (rowTrace row rank) = true := by
  decide +kernel

/-- Every ordered insertion into any of the three coordinate rows forces a true
five-cup or a six-vertex convex configuration, even without fixing new signs. -/
theorem saturation (row : Fin 3) (rank : Fin 16) (v : Valuation)
    (extension : extendsVal v (old (rowHeight row) rank.val)) (packet : Packet v) :
    TrueCup5 v ∨ ConvexHexagon v :=
  checked_case _ _ _ (all_checked row rank) v extension packet

end PlanarInsertions
