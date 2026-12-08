import Init

set_option Elab.async false

namespace SquareAdditiveSearch.ProjectiveMasks

/-- One projective pattern is encoded by four bits; vertex 4 has fixed sign
zero. Each record picks disjoint edges ab and cd of the five vertices. -/
structure Matching where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def Matching.valid (e : Matching) : Bool :=
  [e.a,e.b,e.c,e.d].all (fun i => i < 5) &&
  [e.a,e.b,e.c,e.d].eraseDups.length == 4

def matchings : List Matching := [
  ⟨1,2,3,4⟩,
  ⟨1,3,2,4⟩,
  ⟨1,4,2,3⟩,
  ⟨0,2,3,4⟩,
  ⟨0,3,2,4⟩,
  ⟨0,4,2,3⟩,
  ⟨0,1,3,4⟩,
  ⟨0,3,1,4⟩,
  ⟨0,4,1,3⟩,
  ⟨0,1,2,4⟩,
  ⟨0,2,1,4⟩,
  ⟨0,4,1,2⟩,
  ⟨0,1,2,3⟩,
  ⟨0,2,1,3⟩,
  ⟨0,3,1,2⟩]

def projection (e : Matching) (p : Nat) : Nat :=
  (p.testBit e.a != p.testBit e.b).toNat + 2*(p.testBit e.c != p.testBit e.d).toNat

structure Cell where
  edges : Matching
  quadrant : Nat
  points : List Nat

/-- These are the 60 quadrants in the fifteen projections. The table is
validated below directly against the edge parities of each of the 16 patterns. -/
def cells : List Cell := [
  ⟨⟨1,2,3,4⟩,0,[0,1,6,7]⟩,
  ⟨⟨1,2,3,4⟩,1,[2,3,4,5]⟩,
  ⟨⟨1,2,3,4⟩,2,[8,9,14,15]⟩,
  ⟨⟨1,2,3,4⟩,3,[10,11,12,13]⟩,
  ⟨⟨1,3,2,4⟩,0,[0,1,10,11]⟩,
  ⟨⟨1,3,2,4⟩,1,[2,3,8,9]⟩,
  ⟨⟨1,3,2,4⟩,2,[4,5,14,15]⟩,
  ⟨⟨1,3,2,4⟩,3,[6,7,12,13]⟩,
  ⟨⟨1,4,2,3⟩,0,[0,1,12,13]⟩,
  ⟨⟨1,4,2,3⟩,1,[2,3,14,15]⟩,
  ⟨⟨1,4,2,3⟩,2,[4,5,8,9]⟩,
  ⟨⟨1,4,2,3⟩,3,[6,7,10,11]⟩,
  ⟨⟨0,2,3,4⟩,0,[0,2,5,7]⟩,
  ⟨⟨0,2,3,4⟩,1,[1,3,4,6]⟩,
  ⟨⟨0,2,3,4⟩,2,[8,10,13,15]⟩,
  ⟨⟨0,2,3,4⟩,3,[9,11,12,14]⟩,
  ⟨⟨0,3,2,4⟩,0,[0,2,9,11]⟩,
  ⟨⟨0,3,2,4⟩,1,[1,3,8,10]⟩,
  ⟨⟨0,3,2,4⟩,2,[4,6,13,15]⟩,
  ⟨⟨0,3,2,4⟩,3,[5,7,12,14]⟩,
  ⟨⟨0,4,2,3⟩,0,[0,2,12,14]⟩,
  ⟨⟨0,4,2,3⟩,1,[1,3,13,15]⟩,
  ⟨⟨0,4,2,3⟩,2,[4,6,8,10]⟩,
  ⟨⟨0,4,2,3⟩,3,[5,7,9,11]⟩,
  ⟨⟨0,1,3,4⟩,0,[0,3,4,7]⟩,
  ⟨⟨0,1,3,4⟩,1,[1,2,5,6]⟩,
  ⟨⟨0,1,3,4⟩,2,[8,11,12,15]⟩,
  ⟨⟨0,1,3,4⟩,3,[9,10,13,14]⟩,
  ⟨⟨0,3,1,4⟩,0,[0,4,9,13]⟩,
  ⟨⟨0,3,1,4⟩,1,[1,5,8,12]⟩,
  ⟨⟨0,3,1,4⟩,2,[2,6,11,15]⟩,
  ⟨⟨0,3,1,4⟩,3,[3,7,10,14]⟩,
  ⟨⟨0,4,1,3⟩,0,[0,4,10,14]⟩,
  ⟨⟨0,4,1,3⟩,1,[1,5,11,15]⟩,
  ⟨⟨0,4,1,3⟩,2,[2,6,8,12]⟩,
  ⟨⟨0,4,1,3⟩,3,[3,7,9,13]⟩,
  ⟨⟨0,1,2,4⟩,0,[0,3,8,11]⟩,
  ⟨⟨0,1,2,4⟩,1,[1,2,9,10]⟩,
  ⟨⟨0,1,2,4⟩,2,[4,7,12,15]⟩,
  ⟨⟨0,1,2,4⟩,3,[5,6,13,14]⟩,
  ⟨⟨0,2,1,4⟩,0,[0,5,8,13]⟩,
  ⟨⟨0,2,1,4⟩,1,[1,4,9,12]⟩,
  ⟨⟨0,2,1,4⟩,2,[2,7,10,15]⟩,
  ⟨⟨0,2,1,4⟩,3,[3,6,11,14]⟩,
  ⟨⟨0,4,1,2⟩,0,[0,6,8,14]⟩,
  ⟨⟨0,4,1,2⟩,1,[1,7,9,15]⟩,
  ⟨⟨0,4,1,2⟩,2,[2,4,10,12]⟩,
  ⟨⟨0,4,1,2⟩,3,[3,5,11,13]⟩,
  ⟨⟨0,1,2,3⟩,0,[0,3,12,15]⟩,
  ⟨⟨0,1,2,3⟩,1,[1,2,13,14]⟩,
  ⟨⟨0,1,2,3⟩,2,[4,7,8,11]⟩,
  ⟨⟨0,1,2,3⟩,3,[5,6,9,10]⟩,
  ⟨⟨0,2,1,3⟩,0,[0,5,10,15]⟩,
  ⟨⟨0,2,1,3⟩,1,[1,4,11,14]⟩,
  ⟨⟨0,2,1,3⟩,2,[2,7,8,13]⟩,
  ⟨⟨0,2,1,3⟩,3,[3,6,9,12]⟩,
  ⟨⟨0,3,1,2⟩,0,[0,6,9,15]⟩,
  ⟨⟨0,3,1,2⟩,1,[1,7,8,14]⟩,
  ⟨⟨0,3,1,2⟩,2,[2,4,11,13]⟩,
  ⟨⟨0,3,1,2⟩,3,[3,5,10,12]⟩]

theorem geometry : cells.all (fun c =>
    c.edges.valid && decide (c.quadrant < 4) && (List.range 16).all
      (fun p => (projection c.edges p == c.quadrant) == c.points.contains p)) = true := by
  decide +kernel

def occupied (lo hi p : Nat) : Bool :=
  if p < 8 then lo.testBit p else hi.testBit (p-8)

def byteSupport (n : Nat) : List Nat := (List.range 8).filter (fun p => n.testBit p)

def support (lo hi : Nat) : List Nat :=
  byteSupport lo ++ (byteSupport hi).map (· + 8)

def full : Nat := 2^256-1

/-- Bit l of blank[p] says that the lower byte l omits pattern p. -/
def blank : Array Nat := #[
  38597363079105398474523661669562635951089994888546854679819194669304376546645,
  23158417847463239084714197001737581570653996933128112807891516801582625927987,
  6811299366900952671974763824040465167839410862684739061144563765171360567055,
  450552876409790643671482431940419874915447411150352389258589821042463539455,
  1766820105243087041267848467410591083712559083657179364930612997358944255,
  26959946660873538060741835960174461801791452538186943042387869433855,
  6277101735386680763495507056286727952657427581105975853055,
  340282366920938463463374607431768211455]

def overweight : Array Nat := #[
  0,
  57896044618658097711785492504343953926634992332820282019728792003956564819968,
  105163620732621797825676529657995729446907606515868152847930213170537081864192,
  115298976739689190124078382650476590315951553443961280184380626200088956370944,
  115790314868311485204546074844704504468768839049718982861286854017993932800000,
  115792089210355835628969534550889936025685071716217779143061867514880864583680,
  115792089237316195417293883271839703056419313422585010572052431590507351173248,
  115792089237316195423570985008687907852929702298719625575975762656403356843752,
  115792089237316195423570985008687907853269984665640564039457584007913129639934]

def absent (hi p : Nat) : Nat :=
  if p < 8 then blank[p]! else if hi.testBit (p-8) then 0 else full

def maskFor (hi : Nat) (c : Cell) : Nat :=
  c.points.foldr (fun p acc => absent hi p &&& acc) full

def coverage (hi : Nat) : Nat :=
  cells.foldr (fun c acc => maskFor hi c ||| acc) overweight[(byteSupport hi).length]!

def countTest (start : Nat) : Bool :=
  (List.range 16).all (fun i => (List.range 9).all (fun w =>
    overweight[w]!.testBit (start*16+i) == decide (8 < (byteSupport (start*16+i)).length + w)))

def blankTest (start : Nat) : Bool :=
  (List.range 16).all (fun i => (List.range 8).all (fun p =>
    blank[p]!.testBit (start*16+i) == !(start*16+i).testBit p))

def coverTest (start : Nat) : Bool :=
  (List.range 16).all (fun i => coverage (start*16+i) == full)

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def checked (j : Nat) : Bool := countTest j && blankTest j && coverTest j

end SquareAdditiveSearch.ProjectiveMasks
