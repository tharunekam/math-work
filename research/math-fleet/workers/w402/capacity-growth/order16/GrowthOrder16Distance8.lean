import GrowthSearch

namespace Erdos64BoundedCycles.GrowthOrder16Distance8

open SimpleGraph

private def blockLengthData : ℕ := 0x5e4d51695d6a7e8076828d8564a08

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (115*i)) &&& 41538374868278621028243970633760767

private def blockStartData : ℕ := 0x31c000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (11*i)) &&& 2047

private def blockData : ℕ := 0xd43e42721790dc88f170c00350fd1e6f2f93c7c3001b8dc88f8df88fc472c00dc7e89d88ec3fc6f8bf13a1f006b11f9587e43fb08fc472c034c47223b11da8006d0f11cd380d511d17a2744e42f21b90fc88faad7035c23e2fc4e0001e8e27e17f0df88e181c3fe1ba847e1bf8476a001b30baa0d4847217e909c84e20bc41b883f42650021b90bc85e20dc41f8847788007cae49941a8bc423a2744e42f21b90fc88e253c500d711f87fa11f87eeaea678480de23a2fe1fea27308f8df17e274686657533ca40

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
  sharedRanklessActions i r.pivot r.neighborhoods r.matrix r.seen (r.order+(if r.order < 16 then 1 else 0)) r.residual

private def mask (i : ℕ) : ℕ := (fields i).edgeMask

private def db (i : ℕ) : SearchRow :=
  let r := fields i
  ⟨r.order,unpackEdges r.edgeMask r.order,r.pivot,r.seen,(rowActions i).map Prod.fst⟩

private def witness (i j : ℕ) : LocalWitness :=
  ((rowActions i).map Prod.snd)[j]?.getD (.ordinary .none)

private def groupPresenceData : ℕ := 0x39

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0x0

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (3*i)) &&& 7

private def guardPresenceData : ℕ := 0x80020000002008400

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0x8d0

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (3*i)) &&& 7

private def guardWordData : ℕ := 0x1281e757

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (6*i)) &&& 63

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 63) ||| (unpackChildren k (bits >>> 6) <<< 20)

private def growthGroup0Data : ℕ := 0x6fb7aec

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (4*i)) &&& 15

private def growthGroup1Data : ℕ := 0x1d8e542fd6f472d10ec23ccec153e4ee3618986

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (14*i)) &&& 16383

private def growthGroup2Data : ℕ := 0xd5b288c43

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (9*i)) &&& 511

private def growthGroup3Data : ℕ := 0x29e008803dc2004800610400a001a89800108e

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (38*i)) &&& 274877906943

private def growthGroup4Data : ℕ := 0xcaa040102d6a812000b

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (38*i)) &&& 274877906943

private def growthGroup5Data : ℕ := 0xc9a5802240b8b48003200353040061003

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (44*i)) &&& 17592186044415

private def growthGroup6Data : ℕ := 0x3ee2cd8122403

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (50*i)) &&& 1125899906842623

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 33 ≤ i then 7 else
    if i < 23 then
      if i < 8 then
        (growthGroup0 (i-1)) * 8 + 2
      else
        if i < 19 then
          (growthGroup1 (i-8)) * 8 + 3
        else
          (growthGroup2 (i-19)) * 8 + 4
    else
      if i < 29 then
        if i < 27 then
          ((let z := growthGroup3 (i-23); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
        else
          ((let z := growthGroup4 (i-27); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
      else
        if i < 32 then
          ((let z := growthGroup5 (i-29); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
        else
          ((let z := growthGroup6 (i-32); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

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

private def guard (i j k : ℕ) (E : EdgeList) : Bool := growthGuard programs growthWord 5 16 i j k E || localOK 8 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (growthGuard programs growthWord 5 16) db mask 8 16 i (rowActions i) = true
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
private theorem page0 : Segment 0 14 :=
  by decide +kernel

private theorem allRows (i : Fin 14) : guardedRowValid db guard 16 i = true := by
  apply enhancedMaskedRow_sound (growthGuard programs growthWord 5 16) db mask witness encoded 8 16 i
  apply enhancedPairedRow_sound (growthGuard programs growthWord 5 16) db mask witness 8 16 i (rowActions i) rfl (fun _ => rfl)
  simpa using page0 i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 8) (cap : Fintype.card V ≤ 16)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G :=
  growth_search_conclude (total := 14) (root := 13) G connected (by decide)
    distance cap floor ordinary atA atB near independent smaller programs growthWord 5 db witness [0,1,2,3,4,5,6,7,8]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.GrowthOrder16Distance8

#print axioms Erdos64BoundedCycles.GrowthOrder16Distance8.complete
