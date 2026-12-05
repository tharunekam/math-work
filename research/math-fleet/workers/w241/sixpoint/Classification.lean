import Std

/-! Exhaust all increasing-triple colorings on six ordered points satisfying
the four-point packet predicate. Triple indices use lexicographic order on
the 3-subsets of 0, ..., 5. At stage i, all newly determined packet tests
have maximum triple index i. Each mask below tests consecutive triples of
an explicitly enumerated chain. -/
namespace W241SixPoints
abbrev Quad := Nat × Nat × Nat × Nat
abbrev Mask := Nat × Nat

def packet (p : Nat) (q : Quad) : Bool :=
  let (a, b, c, d) := q
  let x := p.testBit a
  let y := p.testBit b
  let z := p.testBit c
  let w := p.testBit d
  ((x == y) && (y == z)) || ((x == y) && (z == w)) || ((y == z) && (z == w))

def newlyTestable : List (List Quad) :=
  [[], [], [], [], [], [], [], [], [], [], [(0, 1, 4, 10)], [(0, 2, 5, 11)], [(0, 3, 6, 12)], [(1, 2, 7, 13)], [(1, 3, 8, 14)], [(2, 3, 9, 15)], [(4, 5, 7, 16), (10, 11, 13, 16)], [(4, 6, 8, 17), (10, 12, 14, 17)], [(5, 6, 9, 18), (11, 12, 15, 18)], [(7, 8, 9, 19), (13, 14, 15, 19), (16, 17, 18, 19)]]

def extend (states : List Nat) (i : Nat) : List Nat :=
  states.flatMap fun s =>
    [s, s + 2^i].filter fun p => (newlyTestable.getD i []).all (packet p)

def packets : List Nat := (List.range 20).foldl extend [0]

def matchesMask (n : Nat) (m : Mask) : Bool := (n &&& m.1) == m.2
def permits (conditions : List Mask) (n : Nat) : Bool := !(conditions.any (matchesMask n))

def true5 : List Mask := [(66561, 66561), (132097, 132097), (264193, 264193), (532482, 532482), (589840, 589840), (590848, 590848)]
def false6 : List Mask := [(590849, 0)]
def joined : List Mask := [(10243, 2049), (10243, 8194), (20483, 4097), (20483, 16386), (36869, 4097), (36869, 32772), (49158, 16386), (49158, 32772), (66565, 4), (66593, 32), (66689, 128), (67601, 2049), (67601, 65552), (73746, 8194), (73746, 65552), (132105, 8), (132161, 64), (132353, 256), (132609, 512), (135185, 4097), (135185, 131088), (147474, 16386), (147474, 131088), (163860, 32772), (163860, 131088), (264201, 8), (264257, 64), (264449, 256), (264705, 512), (266273, 4097), (266273, 262176), (278562, 16386), (278562, 262176), (294948, 32772), (294948, 262176), (393264, 131088), (393264, 262176), (396288, 132096), (396288, 264192), (528513, 4097), (528513, 524416), (532490, 8), (532546, 64), (532738, 256), (532994, 512), (540802, 16386), (540802, 524416), (557188, 32772), (557188, 524416), (589848, 8), (589904, 64), (590096, 256), (590352, 512), (594944, 4096), (607232, 16384), (623616, 32768), (655504, 131088), (655504, 524416), (664576, 132096), (664576, 532480), (786592, 262176), (786592, 524416), (796672, 264192), (796672, 532480)]

def afterTrue := packets.filter (permits true5)
def afterBoth := afterTrue.filter (permits false6)
def avoiding := afterBoth.filter (permits joined)
def containing := afterBoth.filter fun n => joined.any (matchesMask n)

def expected : List Nat := [15, 7280, 7295, 221568, 221583, 228848, 819712, 819727, 826992, 1041280]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem counts :
    packets.length = 908 ∧ afterTrue.length = 843 ∧ afterBoth.length = 842 ∧
    avoiding.length = 832 ∧ containing.length = 10 ∧ containing.Nodup ∧
    expected.all (fun n => containing.contains n) = true := by
  decide +kernel

#print axioms counts
end W241SixPoints
