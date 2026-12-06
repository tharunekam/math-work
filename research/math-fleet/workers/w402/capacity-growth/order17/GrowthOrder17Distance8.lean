import GrowthSearch

namespace Erdos64BoundedCycles.GrowthOrder17Distance8

open SimpleGraph

private def blockLengthData : ℕ := 0x2f4da3a6fec78088907c7a8284939172798564a2ba9e8

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (132*i)) &&& 5444517870735015415413993718908291383295

private def blockStartData : ℕ := 0xab6886000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (12*i)) &&& 4095

private def blockData : ℕ := 0x350f909c85e437223c5c3000d43f479bcbe4f1f0c006e37223e37e23f11cb00371fa27623b0ff1be2fc4e87c01ac47b1587e43fb08fc472c034c47223b11da8006c83c4734e03544745e89d1390bc86e43f223d2ad70375708f8bf1380007b0e27e17f0df88e18317a2f184761fa27d1823983f61bb0bd5e9431ba37188e8bcc23983f61b995e8d7435c3fe1ba847e1bf8476a001b30baa0684745e44e89e85f437a1fd11d21577435211c85fa909c84e20bc41b883f426503421b90bc85e20dc41f8847788007a2b9265010dc85e308ec3fd1823983f61bb0bd21c9b43420dc417882f081b8411d5009b40d30dd85ec2fb06f611c1d1c90099906a2f108e89d1390bc86e43f223894f14035c47e1fe847e1fbaba99e1203788e8bf87eaa27308f8df17e274686657533ca40de23a2fe1fa27308ec3fc6f8bf13ab938b4332ba99e088348df88e8bcc23b0ff1be2f35686657533c35e40

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x40100000810000800401828104222

private def base (i : ℕ) : ℕ :=
  (baseData >>> (115*i)) &&& 41538374868278621028243970633760767

private def fields (i : ℕ) : DecodedGraph :=
  let block := rowBlock (i/16)
  subsetRowFields 21 (base (i/32)) (finiteRowWord block (i%16))

private def rowActions (i : ℕ) : List (Outcome × LocalWitness) :=
  let r := fields i
  sharedRanklessActions i r.pivot r.neighborhoods r.matrix r.seen (r.order+(if r.order < 17 then 1 else 0)) r.residual

private def mask (i : ℕ) : ℕ := (fields i).edgeMask

private def db (i : ℕ) : SearchRow :=
  let r := fields i
  ⟨r.order,unpackEdges r.edgeMask r.order,r.pivot,r.seen,(rowActions i).map Prod.fst⟩

private def witness (i j : ℕ) : LocalWitness :=
  ((rowActions i).map Prod.snd)[j]?.getD (.ordinary .none)

private def groupPresenceData : ℕ := 0x8a3

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0x0

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (3*i)) &&& 7

private def guardPresenceData : ℕ := 0x10000800400002000008000

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0x4688

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (3*i)) &&& 7

private def guardWordData : ℕ := 0x29936bab

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (6*i)) &&& 63

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 63) ||| (unpackChildren k (bits >>> 6) <<< 20)

private def growthGroup0Data : ℕ := 0x200200502

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (34*i)) &&& 17179869183

private def growthGroup1Data : ℕ := 0xb51c6f3418e

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (5*i)) &&& 31

private def growthGroup2Data : ℕ := 0x15501a0b116309ec88c8314824ee08ee21703dee18b004f015ee0dee09ee

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (16*i)) &&& 65535

private def growthGroup3Data : ℕ := 0x2e6798a373846

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (10*i)) &&& 1023

private def growthGroup4Data : ℕ := 0x1650060006cb0048001f4080005069040080208208060001903e0c0001c6100140030830028006

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (39*i)) &&& 549755813887

private def growthGroup5Data : ℕ := 0x133c088003906c1800031ad0300003

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (39*i)) &&& 549755813887

private def growthGroup6Data : ℕ := 0x66b06084041c32830100a171ab880620060820818080728a160c8001d3089005400d6d83822008609208120801a4104018400f5a27020211c88838120086

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (45*i)) &&& 35184372088831

private def growthGroup7Data : ℕ := 0x153ae020108e

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (45*i)) &&& 35184372088831

private def growthGroup8Data : ℕ := 0x650e17800aa0d

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (51*i)) &&& 2251799813685247

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 55 ≤ i then 7 else
    if i < 31 then
      if i < 11 then
        if i < 2 then
          (growthGroup0 (i-1)) * 8 + 1
        else
          (growthGroup1 (i-2)) * 8 + 2
      else
        if i < 26 then
          (growthGroup2 (i-11)) * 8 + 3
        else
          (growthGroup3 (i-26)) * 8 + 4
    else
      if i < 42 then
        if i < 39 then
          ((let z := growthGroup4 (i-31); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
        else
          ((let z := growthGroup5 (i-39); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
      else
        if i < 53 then
          ((let z := growthGroup6 (i-42); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
        else
          if i < 54 then
            ((let z := growthGroup7 (i-53); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
          else
            ((let z := growthGroup8 (i-54); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5

private def before : ℕ → ℕ → ℕ
  | _,0 => 0
  | m,k+1 => before m k + (if m.testBit k then 1 else 0)

private def programs (i j : ℕ) : ℕ :=
  let group := i/32
  let offset := i%32
  let rows := groupPresence group
  if !rows.testBit offset then 0 else
    let row := firstGuardRow group + before rows offset
    let neighbors := guardPresence row
    if !neighbors.testBit j then 0 else
      guardWord (firstGuard row + before neighbors j)

private def guard (i j k : ℕ) (E : EdgeList) : Bool := growthGuard programs growthWord 5 17 i j k E || localOK 8 k E (witness i j)

private theorem encoded (i : ℕ) : (db i).edges = unpackEdges (mask i) (db i).order := rfl

private theorem join {P : ℕ → Prop} {offset left right : ℕ}
    (a : ∀ j : Fin left, P (offset+j.val))
    (b : ∀ j : Fin right, P ((offset+left)+j.val)) :
    ∀ j : Fin (left+right), P (offset+j.val) := by
  intro j
  by_cases low : j.val < left
  · exact a ⟨j.val,low⟩
  · have inside : j.val-left < right := by have := j.isLt; omega
    have step := b ⟨j.val-left,inside⟩
    change P ((offset+left)+(j.val-left)) at step
    rwa [show (offset+left)+(j.val-left) = offset+j.val by omega] at step

private abbrev Good (i : ℕ) := enhancedPairedRow (growthGuard programs growthWord 5 17) db mask 8 17 i (rowActions i) = true
private abbrev Segment (offset length : ℕ) := ∀ j : Fin length, Good (offset+j.val)
private theorem append {a l r : ℕ} (hl : Segment a l) (hr : Segment (a+l) r) : Segment a (l+r) :=
  join (P := Good) (offset := a) (left := l) (right := r) hl hr

private theorem eightBlocks {a : ℕ}
    (h0 : Segment a 16)
    (h1 : Segment (a+16) 16)
    (h2 : Segment (a+32) 16)
    (h3 : Segment (a+48) 16)
    (h4 : Segment (a+64) 16)
    (h5 : Segment (a+80) 16)
    (h6 : Segment (a+96) 16)
    (h7 : Segment (a+112) 16)
    : Segment a 128 :=
  (append (append (append h0 h1) (append h2 h3)) (append (append h4 h5) (append h6 h7)))

private theorem eightPages {a : ℕ}
    (h0 : Segment a 128)
    (h1 : Segment (a+128) 128)
    (h2 : Segment (a+256) 128)
    (h3 : Segment (a+384) 128)
    (h4 : Segment (a+512) 128)
    (h5 : Segment (a+640) 128)
    (h6 : Segment (a+768) 128)
    (h7 : Segment (a+896) 128)
    : Segment a 1024 :=
  (append (append (append h0 h1) (append h2 h3)) (append (append h4 h5) (append h6 h7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page0 : Segment 0 22 :=
  by decide +kernel

private theorem allRows (i : Fin 22) : guardedRowValid db guard 17 i = true := by
  apply enhancedMaskedRow_sound (growthGuard programs growthWord 5 17) db mask witness encoded 8 17 i
  apply enhancedPairedRow_sound (growthGuard programs growthWord 5 17) db mask witness 8 17 i (rowActions i) rfl (fun _ => rfl)
  simpa using page0 i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 8) (cap : Fintype.card V ≤ 17)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G :=
  growth_search_conclude (total := 22) (root := 21) G connected (by decide)
    distance cap floor ordinary atA atB near independent smaller programs growthWord 5 db witness [0,1,2,3,4,5,6,7,8]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.GrowthOrder17Distance8

#print axioms Erdos64BoundedCycles.GrowthOrder17Distance8.complete
