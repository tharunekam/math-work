prelude
import FleetHelpers.TenHoleHereditaryBounds

namespace FleetHelpers.TenHoleMatchingRoster
open TenHoleSubsetBounds

structure Matching where
  left : Nat
  right : Nat
  charge : Nat
  deriving Repr, DecidableEq

/-- A matching consists of two disjoint two-element subsets of six heavy vertices.
The base-eight digits of its charge are its six vertex degrees. -/
def choices : Array Matching := #[
  ⟨3, 12, 585⟩,
  ⟨3, 20, 4169⟩,
  ⟨3, 24, 4617⟩,
  ⟨3, 36, 32841⟩,
  ⟨3, 40, 33289⟩,
  ⟨3, 48, 36873⟩,
  ⟨5, 10, 585⟩,
  ⟨5, 18, 4169⟩,
  ⟨5, 24, 4673⟩,
  ⟨5, 34, 32841⟩,
  ⟨5, 40, 33345⟩,
  ⟨5, 48, 36929⟩,
  ⟨6, 9, 585⟩,
  ⟨6, 17, 4169⟩,
  ⟨6, 24, 4680⟩,
  ⟨6, 33, 32841⟩,
  ⟨6, 40, 33352⟩,
  ⟨6, 48, 36936⟩,
  ⟨9, 18, 4617⟩,
  ⟨9, 20, 4673⟩,
  ⟨9, 34, 33289⟩,
  ⟨9, 36, 33345⟩,
  ⟨9, 48, 37377⟩,
  ⟨10, 17, 4617⟩,
  ⟨10, 20, 4680⟩,
  ⟨10, 33, 33289⟩,
  ⟨10, 36, 33352⟩,
  ⟨10, 48, 37384⟩,
  ⟨12, 17, 4673⟩,
  ⟨12, 18, 4680⟩,
  ⟨12, 33, 33345⟩,
  ⟨12, 34, 33352⟩,
  ⟨12, 48, 37440⟩,
  ⟨17, 34, 36873⟩,
  ⟨17, 36, 36929⟩,
  ⟨17, 40, 37377⟩,
  ⟨18, 33, 36873⟩,
  ⟨18, 36, 36936⟩,
  ⟨18, 40, 37384⟩,
  ⟨20, 33, 36929⟩,
  ⟨20, 34, 36936⟩,
  ⟨20, 40, 37440⟩,
  ⟨24, 33, 37377⟩,
  ⟨24, 34, 37384⟩,
  ⟨24, 36, 37440⟩]

def chargeOf (mask : Nat) : Nat :=
  ((List.range 6).filter fun i => (mask &&& 2^i) != 0).foldl (fun s i => s+8^i) 0

private def concatMap {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ concatMap f xs

def pairs : List Nat :=
  concatMap (fun j => (List.range j).map fun i => 2^i+2^j) (List.range 6)

def generated : List Matching :=
  concatMap (fun e => (pairs.filter fun f => e<f && (e &&& f)==0).map fun f =>
    ⟨e,f,chargeOf (e+f)⟩) pairs

theorem exhaustiveChoices : generated.toArray = choices := by
  rfl

def atIndex (i : Nat) : Matching := choices[i]?.getD ⟨0,0,0⟩

def masks (m : Matching) (v : Nat) : List Nat := [2^v+128*m.left,2^v+128*m.right]

def configuration (a b c d : Matching) : List Nat :=
  [7,388] ++ masks a 3 ++ masks b 4 ++ masks c 5 ++ masks d 6

/-- The two heads of the distinguished heavy edge have remaining degree two.
The other four heavy points have remaining degree three. -/
def target : Nat := 112338

def fromIndex (a : Nat) : List Nat := (List.range 45).drop a

def candidates (a : Nat) : List (List Nat) :=
  let A := atIndex a
  concatMap (fun b =>
    let B := atIndex b
    concatMap (fun c =>
      let C := atIndex c
      let partialCharge := A.charge+B.charge+C.charge
      (fromIndex c).filterMap fun d =>
        let D := atIndex d
        if partialCharge+D.charge=target then some (configuration A B C D) else none) (fromIndex b)) (fromIndex a)

def digit (p i : Nat) : Nat := (p/16^i)%16

def renamed (p t : Nat) : Nat :=
  ((List.range 13).filter fun i => (t &&& 2^i) != 0).foldl (fun s i => s+2^(digit p i)) 0

def representative (i : Nat) : List Nat :=
  match i with
  | 0 => TenHoleOrbit1.holes
  | 1 => TenHoleOrbit2.holes
  | 2 => TenHoleOrbit3.holes
  | _ => TenHoleOrbit4.holes

/-- Check the complete permutation of thirteen labels and equality of both hole sets. -/
def relabels (holes targetHoles : List Nat) (p : Nat) : Bool :=
  let perm := (List.range 13).map (digit p)
  let image := holes.map (renamed p)
  decide (perm.Nodup ∧ digit p 0=0 ∧ digit p 1=1) &&
    perm.all (fun i => i<13) && image.all targetHoles.contains && targetHoles.all image.contains

/-- A counterexample to the complement ceiling or an explicit bijection onto one
of the four named labelled configurations. The first two vertices are fixed. -/
def explains (holes : List Nat) (e : Nat) : Bool :=
  if e<8192 then decide (ceiling holes e+ceiling holes (8191-e)<complementScore e)
  else relabels holes (representative ((e-8192)%4)) ((e-8192)/4)

theorem survivingRelabelling {holes : List Nat} {e : Nat} (w : explains holes e = true)
    (v : Nat → Int) (h : SignedBounds holes v) :
    ∃ n p : Nat, n < 4 ∧ relabels holes (representative n) p = true := by
  by_cases small : e < 8192
  · have gap : ceiling holes e + ceiling holes (8191-e) < complementScore e := by
      simpa [explains, small] using w
    have h₁ := h.cap e small
    have h₂ := h.cap (8191-e) (by omega)
    have eqn := h.complement e small
    omega
  · exact ⟨(e-8192)%4, (e-8192)/4, Nat.mod_lt _ (by decide), by simpa [explains, small] using w⟩

def verified : List (List Nat) → List Nat → Bool
  | [], [] => true
  | h::tail, e::rest => explains h e && verified tail rest
  | _, _ => false

theorem covers {hs : List (List Nat)} {es : List Nat} (valid : verified hs es = true) :
    ∀ h, h ∈ hs → ∃ e, explains h e = true := by
  induction hs generalizing es with
  | nil => simp
  | cons x xs ih =>
    cases es with
    | nil => simp [verified] at valid
    | cons e rest =>
      have both : explains x e = true ∧ verified xs rest = true := by simpa [verified] using valid
      intro h hh
      cases hh with
      | head => exact ⟨e,both.1⟩
      | tail _ htail => exact ih both.2 h htail

end FleetHelpers.TenHoleMatchingRoster

namespace FleetHelpers.TenHoleMatchingRoster
open TenHoleSubsetBounds
set_option maxRecDepth 64000
set_option maxHeartbeats 15000000

def witnesses : Nat → List Nat
  | 0 => [389,1544,1544,2592,389,3104,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388]
  | 1 => [1568,2568,389,389,2568,3104,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388]
  | 2 => [1568,389,3080,2592,3080,389,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388]
  | 3 => [388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388]
  | 4 => [388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388]
  | 5 => [388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388]
  | 6 => [648,648,648,648,648,648,648,648,648,397,6160,6160,6160,6160,5152,397,397,3104,6160,6160,397,4640,2592,397,1288,1288,1288,1288,1288,1288,1552,1552,397,397,397,397,397,397,397,397,397,397,397,397,2592,397,3104,5152,4624,397,3104,5136,4640,2592,397,2592,397,3104,397,3104,2592,397,2576,3104,2576,3104]
  | 7 => [648,648,648,648,648,648,648,648,648,6176,5136,397,5136,397,397,5136,5136,3104,1568,397,397,2592,397,3104,6176,397,4624,2312,397,2312,2312,397,3104,6160,397,4640,1568,397,397,1568,397,397,2592,397,3104,397,397,5152,4624,397,3104,1568,397,397,1552,1552,2312,2312,397,3104,1552,1552,5152,397,397,3104]
  | 8 => [648,648,648,648,648,648,648,648,648,648,648,648,648,648,648,648,648,648,648,648,648,648,648,648,648,648,648,6176,405,3080,405,3080,5152,3080,3080,405,784,784,784,14331454814218304,14331454814218305,13275907545180225,13275907545180224,453,453,5136,3080,5136,3080,5136,5136,5136,3080,3080,5136,3080,3080,6160,421,3080,6160,13143966086932545,3080,6160,6160,6160,421,3080,14265484053637184,3080,6160,13143966086932544,3080,14265484053637185,3080,405,4368,405,3080,2592,3080,4624,12076065406167105,2336,3080,14331454814218306,3080,4640,12146159272437824,14331454814218307,4384,405,405,405,3080,2592,3080,1296,1296,453,453,421,3080,4624,3080,4624,14265484045772867,421,3080,3080,10962825867765827,3080,3080,11028796687329347,11028796620236864,14265483986790466,10962825859655745,2336,3080,11028796632033345,3080,1552,1552,4368,3080,11944123881072705,3080,11948247049676864,4368,421,3080,3080,10962825867520064,3080,3080]
  | 9 => [6176,397,3088,397,3088,5152,3088,3088,397,1568,397,397,2592,397,3104,6176,2576,397,397,4360,2576,397,2576,3104,6160,2592,397,1568,397,397,1568,397,397,2592,397,3104,397,397,2576,397,2576,3104,1568,397,397,1552,1552,5152,397,4360,3104,1552,1552,5152,397,397,3104]
  | 10 => [648,648,648,648,648,648,648,648,648,6176,5128,405,5128,405,405,5128,5128,3104,784,784,784,13275923651553345,13275923651553344,14331438707845184,14331438707845185,453,453,5128,3088,5128,3088,5128,5128,5128,3088,3088,5128,3088,3088,6160,5128,421,6160,5128,12088434924267585,6160,6160,6160,5128,421,5128,12154421728307264,6160,5128,12088434924267584,5128,12154421728307265,2320,405,2320,2320,2592,405,13131596568832065,2576,2336,13275923588638786,2576,2576,14257221597767744,2592,2336,13275923651553347,405,405,5128,4640,2592,405,1296,1296,453,453,2576,421,5128,13073888381839427,5128,2576,2576,421,12154421657528387,2576,2576,2576,14195390108231744,14195390175324227,13073888184985665,12154421661460546,2336,14195390245857345,5128,4384,1552,1552,5128,421,2320,13073888381593664,2320,5128,2320,2320,2320,2320,10888592718407745,10892715949926464]
  | 11 => [405,6152,6152,6152,6152,5152,405,405,3104,784,784,784,6152,421,3088,6152,14265467947264064,3088,6152,6152,6152,421,3088,13143982193305665,3088,6152,14265467947264065,3088,13143982193305664,3088,6152,5136,421,6152,5136,12154405621934144,6152,6152,6152,5136,421,5136,12088451030640705,6152,5136,12154405621934145,5136,12088451030640704,6152,405,4640,1568,405,405,1312,14327331641190464,14327331641190465,6152,14327331645368387,4384,6152,2592,405,1568,405,405,1312,13271800478525505,13271800478525504,6152,2336,13271800482703427,1312,6152,6152,1568,1296,1296,1296,1568,405,405,1296,1296,1296,1296,1296,1296,12088451022776386,10954563416074305,13143982126458947,11024657345259584,1568,405,405,1296,13065625741404225,13143982185441346,14191250833254464,12088450963793987,1568,1568,1552,1552,1552,1552,1552,1552]
  | 12 => [776,776,776,776,776,776,776,776,776,1160,1160,1160,1160,1160,1160,6160,6160,397,4640,2592,397,1552,1552,397,397,397,397,397,397,397,397,397,397,397,397,2592,397,3104,5152,4624,397,3104,5136,4640,2592,397,2592,397,3104,397,3104,2592,397,2576,3104,2576,3104]
  | 13 => [776,776,776,776,776,776,776,776,776,1568,397,397,2592,397,3104,6176,397,4624,397,397,5152,4624,397,3104,6160,397,4640,1568,397,397,1568,397,397,2592,397,3104,2184,397,2184,2184,397,3104,1568,397,397,1552,1552,5152,397,397,3104,1552,1552,2184,2184,397,3104]
  | 14 => [776,776,776,776,776,776,776,776,776,776,776,776,776,776,776,776,776,776,776,776,776,405,405,405,3080,2592,3080,1168,1168,4624,12146175382497344,453,453,421,3080,4624,3080,4624,13065642044385347,421,3080,3080,12146175319582787,3080,3080,4640,12076081516226625,11024673585326146,10962809753528385,13131612620154947,11028780514109504,405,4240,405,3080,2592,3080,2208,3080,10892731993385026,3080,11948263155804227,4256,1552,1552,421,3080,11948263218718784,3080,11944140050114625,10962809761392704,4240,3080,3080,4240,3080,3080,2208,3080,11028780525905985,3080]
  | 15 => [1568,397,397,2592,397,3104,6176,2576,397,397,397,2576,397,2576,3104,6160,2592,397,1568,397,397,1568,397,397,2592,397,3104,397,4232,2576,397,2576,3104,1568,397,397,1552,1552,5152,397,397,3104,1552,1552,5152,397,4232,3104]
  | 16 => [776,776,776,776,776,776,405,405,5128,4640,2592,405,1168,1168,14257237707827264,2576,453,453,2576,421,5128,14257237707827267,5128,2576,2576,421,10954579530311747,2576,2576,2576,13131612678891585,2592,13073872078858305,14191267073321026,14195374002104384,12076081457489987,2192,405,2192,2192,2592,405,2208,11948263218964546,2576,2576,2208,10892731993139267,1552,1552,2192,2192,2192,2192,2192,2192,5128,421,13073872275466304,5128,10892732056053824,10888608824535105,2208,14195374139729985,5128,4256]
  | 17 => [1168,1168,1168,1568,405,405,1168,1168,1168,1168,1168,1168,1168,1168,6152,2576,421,13271784368465985,13271784368465984,6152,11024673518233667,11024673451386944,14257237649090626,10954579522201665,1568,405,405,1168,1168,6152,421,4624,14327315531130944,14327315531130945,6152,14191266939381824,14191267006228547,13065641847531585,12146175323760706,6152,6152,1568,1568,1568,405,405,11944139987445827,4256,1568,405,405,2208,10888608824780867,1568,1552,1552,1552,1552,1552,1552]
  | 18 => [1160,1160,1160,1160,1160,1160,4624,397,4624,397,2592,4624,1552,1552,2312,2312,2592,397,1552,1552,397,4640,2592,397]
  | 19 => [1160,1160,1160,1160,1160,1160,1160,1160,1160,1160,1160,1160,1160,1160,1160,1160,405,2568,2568,4640,405,2568,1296,1296,453,453,2568,4624,4624,4624,4624,2568,2568,4624,4624,2568,2568,2568,13131596581120064,2568,14257237716428865,2568,2336,11024673463429185,2568,2568,1552,1552,2568,4368,11944123881072704,4368,11948247049676865,2568,2568,421,10954579530311744,2568,2568,2568]
  | 20 => [397,2576,2576,4640,397,2576,1552,1552,397,4640,2592,4360,1552,1552,397,4640,2592,397]
  | 21 => [1160,1160,1160,1160,4616,405,4616,405,2592,4616,1296,1296,453,453,2576,4616,4616,4616,4616,2576,2576,4616,4616,2576,2576,2576,4616,12076065418455104,4616,12146175391098945,2336,4616,14191267077253185,4384,1552,1552,421,4616,2320,4616,2320,13065642044385344,2320,2320,2320,2320,10888592718407744,10892715949926465]
  | 22 => [1296,1296,14257221610055745,2576,13131612687493184,2576,4624,12146159284725825,4624,12076081524828224,1552,1552,1552,1552,1552,1552]
  | 23 => [1288,1288,1288,1288,1288,1288,1552,1552,397,4640,2592,397,1552,1552,2184,2184,2592,397]
  | 24 => [1288,1288,1288,1288,1288,1288,1288,1288,1288,1288,1288,1288,1552,1552,2568,421,11948263218718785,10954563424184384,11944140050114624,2568,2568,4240,4240,2568,2568,2568,2208,11024657357301825,2568,2568]
  | 25 => [1552,1552,397,4640,2592,397,1552,1552,397,4640,2592,4232]
  | 26 => [1288,1288,1552,1552,2192,2192,2192,2192,2192,2192,421,4616,4616,13065625938257984,10892732056053825,10888608824535104,2208,4616,14191250971125825,4256]
  | 27 => [1552,1552,1552,1552,1552,1552]
  | 28 => [1544,1544,1544,1544,2184,453,1544,1544,1544,1544,1544,1544,1544,1544,1544,1544,1544,1544]
  | 29 => [453,2312,1544,1544,1544,1544,1544,1544,1544,1544,1544,1544,1544,1544,1544,1544,1544,1544]
  | _ => []

theorem bucket00 : verified (candidates 0) (witnesses 0) = true := by decide
theorem bucket01 : verified (candidates 1) (witnesses 1) = true := by decide
theorem bucket02 : verified (candidates 2) (witnesses 2) = true := by decide
theorem bucket03 : verified (candidates 3) (witnesses 3) = true := by decide
theorem bucket04 : verified (candidates 4) (witnesses 4) = true := by decide
theorem bucket05 : verified (candidates 5) (witnesses 5) = true := by decide
theorem bucket06 : verified (candidates 6) (witnesses 6) = true := by decide
theorem bucket07 : verified (candidates 7) (witnesses 7) = true := by decide
theorem bucket08 : verified (candidates 8) (witnesses 8) = true := by decide
theorem bucket09 : verified (candidates 9) (witnesses 9) = true := by decide
theorem bucket10 : verified (candidates 10) (witnesses 10) = true := by decide
theorem bucket11 : verified (candidates 11) (witnesses 11) = true := by decide
theorem bucket12 : verified (candidates 12) (witnesses 12) = true := by decide
theorem bucket13 : verified (candidates 13) (witnesses 13) = true := by decide
theorem bucket14 : verified (candidates 14) (witnesses 14) = true := by decide
theorem bucket15 : verified (candidates 15) (witnesses 15) = true := by decide
theorem bucket16 : verified (candidates 16) (witnesses 16) = true := by decide
theorem bucket17 : verified (candidates 17) (witnesses 17) = true := by decide
theorem bucket18 : verified (candidates 18) (witnesses 18) = true := by decide
theorem bucket19 : verified (candidates 19) (witnesses 19) = true := by decide
theorem bucket20 : verified (candidates 20) (witnesses 20) = true := by decide
theorem bucket21 : verified (candidates 21) (witnesses 21) = true := by decide
theorem bucket22 : verified (candidates 22) (witnesses 22) = true := by decide
theorem bucket23 : verified (candidates 23) (witnesses 23) = true := by decide
theorem bucket24 : verified (candidates 24) (witnesses 24) = true := by decide
theorem bucket25 : verified (candidates 25) (witnesses 25) = true := by decide
theorem bucket26 : verified (candidates 26) (witnesses 26) = true := by decide
theorem bucket27 : verified (candidates 27) (witnesses 27) = true := by decide
theorem bucket28 : verified (candidates 28) (witnesses 28) = true := by decide
theorem bucket29 : verified (candidates 29) (witnesses 29) = true := by decide
theorem bucket30 : verified (candidates 30) (witnesses 30) = true := by decide
theorem bucket31 : verified (candidates 31) (witnesses 31) = true := by decide
theorem bucket32 : verified (candidates 32) (witnesses 32) = true := by decide
theorem bucket33 : verified (candidates 33) (witnesses 33) = true := by decide
theorem bucket34 : verified (candidates 34) (witnesses 34) = true := by decide
theorem bucket35 : verified (candidates 35) (witnesses 35) = true := by decide
theorem bucket36 : verified (candidates 36) (witnesses 36) = true := by decide
theorem bucket37 : verified (candidates 37) (witnesses 37) = true := by decide
theorem bucket38 : verified (candidates 38) (witnesses 38) = true := by decide
theorem bucket39 : verified (candidates 39) (witnesses 39) = true := by decide
theorem bucket40 : verified (candidates 40) (witnesses 40) = true := by decide
theorem bucket41 : verified (candidates 41) (witnesses 41) = true := by decide
theorem bucket42 : verified (candidates 42) (witnesses 42) = true := by decide
theorem bucket43 : verified (candidates 43) (witnesses 43) = true := by decide
theorem bucket44 : verified (candidates 44) (witnesses 44) = true := by decide
theorem verifiedBucket (n : Nat) (hn : n < 45) : verified (candidates n) (witnesses n) = true := by
  match n with
  | 0 => exact bucket00
  | 1 => exact bucket01
  | 2 => exact bucket02
  | 3 => exact bucket03
  | 4 => exact bucket04
  | 5 => exact bucket05
  | 6 => exact bucket06
  | 7 => exact bucket07
  | 8 => exact bucket08
  | 9 => exact bucket09
  | 10 => exact bucket10
  | 11 => exact bucket11
  | 12 => exact bucket12
  | 13 => exact bucket13
  | 14 => exact bucket14
  | 15 => exact bucket15
  | 16 => exact bucket16
  | 17 => exact bucket17
  | 18 => exact bucket18
  | 19 => exact bucket19
  | 20 => exact bucket20
  | 21 => exact bucket21
  | 22 => exact bucket22
  | 23 => exact bucket23
  | 24 => exact bucket24
  | 25 => exact bucket25
  | 26 => exact bucket26
  | 27 => exact bucket27
  | 28 => exact bucket28
  | 29 => exact bucket29
  | 30 => exact bucket30
  | 31 => exact bucket31
  | 32 => exact bucket32
  | 33 => exact bucket33
  | 34 => exact bucket34
  | 35 => exact bucket35
  | 36 => exact bucket36
  | 37 => exact bucket37
  | 38 => exact bucket38
  | 39 => exact bucket39
  | 40 => exact bucket40
  | 41 => exact bucket41
  | 42 => exact bucket42
  | 43 => exact bucket43
  | 44 => exact bucket44
  | _+45 => omega

/-- Each degree-compatible labelled matching that obeys the hereditary signed-score
conditions admits a verified relabelling to one of four explicit hole systems. -/
theorem classify (a : Nat) (ha : a < 45) (holes : List Nat) (member : holes ∈ candidates a)
    (v : Nat → Int) (h : SignedBounds holes v) :
    ∃ n p : Nat, n < 4 ∧ relabels holes (representative n) p = true := by
  obtain ⟨e, he⟩ := covers (verifiedBucket a ha) holes member
  exact survivingRelabelling he v h

end FleetHelpers.TenHoleMatchingRoster
