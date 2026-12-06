import Init.Omega

namespace DisjointPlaneFlags

structure Totals where
  count : Int
  lines : Int
  doubles : Int
  triples : Int
  first : Int
  second : Int

abbrev Valid (t : Totals) : Prop :=
  -24 * t.count + 28 * t.lines + 8 * t.doubles - 4 * t.triples ≤ t.first ∧
  -24 * t.count + 28 * t.lines + 8 * t.doubles - 8 * t.triples ≤ t.second

def add (x y : Totals) : Totals :=
  ⟨x.count + y.count, x.lines + y.lines, x.doubles + y.doubles,
   x.triples + y.triples, x.first + y.first, x.second + y.second⟩

def empty : Totals := ⟨0, 0, 0, 0, 0, 0⟩

def row (m b c : Fin 5) : Totals :=
  let M := Int.ofNat m.val
  let B := Int.ofNat b.val
  let C := Int.ofNat c.val
  ⟨1, M, B, C, 8*M*M + 4*M*B - 2*M*C, 8*M*M + 4*M*B - 4*M*C⟩

theorem row_valid : ∀ (m b c : Fin 5), b.val+c.val ≤ m.val → Valid (row m b c) := by
  decide

theorem add_valid (x y : Totals) (hx : Valid x) (hy : Valid y) : Valid (add x y) := by
  rcases hx with ⟨hx₁, hx₂⟩
  rcases hy with ⟨hy₁, hy₂⟩
  change
    -24 * (x.count + y.count) + 28 * (x.lines + y.lines) +
        8 * (x.doubles + y.doubles) - 4 * (x.triples + y.triples) ≤ x.first + y.first ∧
    -24 * (x.count + y.count) + 28 * (x.lines + y.lines) +
        8 * (x.doubles + y.doubles) - 8 * (x.triples + y.triples) ≤ x.second + y.second
  constructor <;> omega

structure Window where
  m : Fin 5
  b : Fin 5
  c : Fin 5
  admissible : b.val + c.val ≤ m.val

def summarize : List Window → Totals
  | [] => empty
  | w :: rest => add (row w.m w.b w.c) (summarize rest)

theorem admissible_sum (ws : List Window) : Valid (summarize ws) := by
  induction ws with
  | nil => decide
  | cons w ws ih => exact add_valid _ _ (row_valid _ _ _ w.admissible) ih

/-- Each incidence window corresponds to an exterior line M and a fixed physical plane P.
The four marginal counts record all windows, all local incidences, and their B/C profiles.
The concluding hypotheses are the geometry's third-moment and point-pencil inequalities. -/
theorem global_certificate (ws : List Window) (n flags pairs : Int)
    (hn : 0 ≤ n)
    (hcount : (summarize ws).count = 1463*2120)
    (hlines : (summarize ws).lines = 1463*3120)
    (hdoubles : (summarize ws).doubles = 1463*1248 + 480*n)
    (htriples : (summarize ws).triples = 240*n)
    (hflags : (summarize ws).first - 169*1463*240 ≤ 3*flags)
    (hpair : (summarize ws).first - 169*1463*240 ≤ 442*pairs)
    (hparity : (summarize ws).second - 168*1463*240 ≤ 444*pairs) :
    2879184 + 960*n ≤ flags ∧ 8637552 + 2880*n ≤ 442*pairs ∧
      8988672 + 1920*n ≤ 444*pairs ∧ 20245 ≤ pairs := by
  rcases admissible_sum ws with ⟨h₁, h₂⟩
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega

theorem pencil_degree (total : Nat) (h : 2*total ≤ 25+6) : total ≤ 15 := by omega

theorem cross_line_upper (edges : Nat) (h : 3*edges ≤ 13*15) : edges ≤ 65 := by omega

theorem direction_gap (s : Nat) (hs : s ≤ 13) (h : s-6 ≤ 13-s) : s ≤ 9 := by omega

theorem nine_complete_lines (lines emptyBlocks : Int)
    (hk : 0 ≤ emptyBlocks) (h : emptyBlocks ≤ 78-12*9+4*lines)
    (hcomplement : 0 ≤ 8-lines) : lines = 8 := by omega

theorem nine_empty_blocks (blocks extra : Nat) (h : blocks+2*(12+2*extra)=26) :
    blocks=2 ∧ extra=0 := by omega

#print axioms global_certificate
#print axioms nine_empty_blocks

end DisjointPlaneFlags
