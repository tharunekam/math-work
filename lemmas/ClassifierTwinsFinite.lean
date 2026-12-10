import ClassifierTwinsRows

namespace Cage70.Twins.Orbit

abbrev Tile := ℕ × ℕ

def firstList (n : ℕ) : List ℕ :=
  if n = 10 then [0] else if n = 11 then singles else doubles
def secondList (n : ℕ) : List ℕ := if n = 10 then nextRow else doubles
def restList (n : ℕ) : List ℕ := if n = 10 then lower else doubles

def clear (v : ℕ) : Bool :=
  !(v.testBit 0 || v.testBit 1 || v.testBit 2 || v.testBit 3 || v.testBit 4 || v.testBit 5)

def pairs (xs ys : List ℕ) (sorted : Bool) : List Tile :=
  xs.flatMap fun a =>
    (ys.filter fun b => (!sorted || decide (a ≤ b)) && clear (a &&& b)).map (a, ·)

def first (n : ℕ) : List Tile := pairs (firstList n) (secondList n) false
def rest (n : ℕ) : List Tile := pairs (restList n) (restList n) true

def used (a : Tile) : ℕ := a.1 ||| a.2
def val (a : Tile) : ℕ := weight a.1 + weight a.2

def allowedTriple (n : ℕ) (a b c : Tile) : Bool :=
  decide (rank b.1 b.2 ≤ rank c.1 c.2) &&
  clear (used a &&& used b &&& used c) &&
  (n != 11 || !(((used a &&& used b) ||| (used a &&& used c) ||| (used b &&& used c)).testBit 0)) &&
  (n != 10 || decide (8 ≤ val a + val b + val c))

def candidates (n : ℕ) (a : Tile) : List (Tile × Tile) :=
  let r := rest n
  r.flatMap fun b => (r.filter (allowedTriple n a b)).map (b, ·)

def mat (a b c : Tile) (i j : I) : Bool :=
  (![a.1,a.2,b.1,b.2,c.1,c.2] i).testBit j.val

def rotate (x : ℕ) (q : Fin 48) : ℕ := enc (fun j => x.testBit (fwd q j).val)
def move (a : Tile) (q : Fin 48) : Tile := (rotate a.1 q, rotate a.2 q)

/- The first two rows index a page. Every following 21-bit word encodes a
representative, two permutations and a transposition flag. A malformed witness
merely fails its equality check. Neither ordering nor uniqueness is trusted. -/
def pages (n : ℕ) : List (Tile × ℕ) :=
  if n = 12 then [
    ((5, 10), 0xc8a01810c0808e060470402180010c040000981403000018000080000200000),
    ((5, 18), 0x40c341cb520852103328838c341a0820652002000039f7c180000c00005) ]
  else if n = 11 then [
    ((1, 6), 0x2184811c280001400009),
    ((1, 20), 0x6841430000180000b),
    ((2, 5), 0x2187011c3c0001e0000e),
    ((2, 20), 0x838a84144420628102130000a8414480002800013000090410400002200010),
    ((4, 9), 0x82189c018520822900013),
    ((4, 10), 0x238d010c6008e320471b0218b010c5c000360001a0000c8000600002e00016),
    ((4, 17), 0x8208ac5104a0822300010),
    ((4, 18), 0x1145107e086370021a0001080008208233000180000f8000780003a0001c),
    ((4, 24), 0x15c510a00005400029860934200940005000027000130000940004800023) ]
  else [
    ((0, 0), 0x10d44384a01c34800029071d38000a21834e0c1a4860940306901404e0a0a50505402829614048080a804052c2009c1014a08024840120182a00c14c060a70305342889a0c14f0602402013838c9a08050040278201301009a08049040240105380829a04150020a601053c2089a0404a02025810120000a00004f000270619340009a0004c000258001280009200048),
    ((0, 4), 0x10cd80866b006508032f011ce20009c043338013fc219d800070000378002e0000d808e69080740001a8000d2000fa00033021c3810e140871204384021c4010e1a08e9d0475c822a8411df608abd0457f863ba4315d80011200088000438002180010a00084020988106040826404180020c1810608082fa0417b020bf8105e8082fc0417c0203c0000c800106000310004100020400100044790003f8001f8000fa0007c0003d8001e8000f200078020bbc41588082e804172020bb0105c4082ea04173020378101c230ec4000770003b0001d4000e800073000390001c4000e00006f020978105b0082600416b020b70105b4080d20406a020338101a0082ca04166000180001b80005e0006d000360001ac000d4000690003400019c000cc00065020b2000190082c404163020b0010584000c60006200030800180082be0005f020ae010568082bc04159020ae81056c080ae040580202a810158082a6041540002f000174000b80005b0002d000164000b0000570002b000154000a800053),
    ((0, 20), 0x174000c420a5b0803f82099041502100bf041348031d40014e000670c142840304010e61008300094820aa4305860832b1043d8004e041d1c206850449d88398c0093220a5f1056d882a6c41e0a20ab31057a8a11a401cf6004b31023300023c209c600a76105448014c410d6e186e70439a8829d400a7a38485042a0881a9c40e7200c970065880224c019e6008ad1056a882ac4415e630ae318760081a3400a86206cb047a58c2b80000b60005e0002c08221c104c02087f000648801d841906202731015608322c101a00008d0006500022c2022a082cd0c18b8a252c212aa20342000ad00022461906000d4103a9081d54618fe000da00043000564105ac20951104988c248441a5230d151473280026c514c228ad70414f8a3c045156e28af9147548a3b300010a004f40004184148410df218725145a000055c51e7630755086708a2b44715ce38ec2000aa00054800102005040003f00054410e000014f1459a8e2c9451e5638f171865f882324104dc2027d0005a8001a8404f6100e41003c0801dc00266082bb0c175820cd8000fa0013e0003d8205144056a2033f18172080d30000f00014c0003b080d2c40266282bb141a28e0ba80029628336000a40809d4001ec2007308091820bf43064c20344101a0080d18406842013f08085080cbc3062210d1e100968424684066c20334100990804c0000e8001471017b000510000e400143180918a0bf000282383260009f0004f0406740013a0009c080ca8402523030a0009b8e0c400026800132000980004bc6123c0012d1848d0004a80025200e9500757802a4401de200aab10569882abc415e220aab00569843b7c5159e105081018f861c30406382011a1008c080c984064820122100908c2b7c1159c203161008a8c1c200024e3870c00092000488002400011e0008e00046800230001160008a) ]

def hit (n : ℕ) (a : Tile) (q : Fin 48) : Bool :=
  decide ((n ≠ 12 → q.val < 8) ∧ move a q ∈ (pages n).map Prod.fst)

def firstOK (n : ℕ) : Bool :=
  (first n).all fun a => (List.finRange 48).any (hit n a)

def rep (w : ℕ) : Fin 174 := Fin.ofNat 174 (w % 256)
def px (w : ℕ) : Fin 48 := Fin.ofNat 48 ((w >>> 8) % 64)
def py (w : ℕ) : Fin 48 := Fin.ofNat 48 ((w >>> 14) % 64)

def inspect (n : ℕ) (M : Mat) (w : ℕ) : Bool :=
  decide (kind (rep w) = n ∧ (n ≠ 12 → (px w).val < 8 ∧ (py w).val < 8) ∧
    ∀ i j, (if w.testBit 20 then M (fwd (px w) j) (fwd (py w) i)
      else M (fwd (px w) i) (fwd (py w) j)) = mask (seed (rep w)) i j)

def check (n : ℕ) (a : Tile) : List (Tile × Tile) → ℕ → Bool
  | [], _ => true
  | (b,c) :: ts, w => inspect n (mat a b c) w && check n a ts (w >>> 21)

def pagesOK (n : ℕ) : Bool := (pages n).all fun x => check n x.1 (candidates n x.1) x.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem initials : firstOK 12 && firstOK 11 && firstOK 10 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all12 : pagesOK 12 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all11 : pagesOK 11 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all10 : pagesOK 10 := by decide +kernel

end Cage70.Twins.Orbit

#print axioms Cage70.Twins.Orbit.initials
#print axioms Cage70.Twins.Orbit.all12
#print axioms Cage70.Twins.Orbit.all11
#print axioms Cage70.Twins.Orbit.all10
