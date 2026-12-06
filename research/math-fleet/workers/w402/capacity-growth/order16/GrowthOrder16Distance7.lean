import GrowthSearch

namespace Erdos64BoundedCycles.GrowthOrder16Distance7

open SimpleGraph

private def blockLengthData : ℕ := 0x146246b9ab461e3b693e86f758b5a8693adbba6b5696a8f87678

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (131*i)) &&& 2722258935367507707706996859454145691647

private def blockStartData : ℕ := 0xbf785d000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (12*i)) &&& 4095

private def blockData : ℕ := 0x6a1f21390bc87f171800350fcfe5f278f8c00371b90ff87fc3f5800dc7e89d87f8df17e273ec00d45e89d1390bc86e43f5154b803717e27000618389f85fc3f0c03717a2f61fea89cc1fb0bcf01b8bd17b0fd13983f61bb0bd1894021790bd17ed0be86f43f37262d06f0dc86f42f181fa2b501a20dd17ab42fa1bd0fd3095e80437c6e8dda60fd86ee6e2c25648371b90de86fa60fd86ee6c26a56481b8dc86f4370000f9307ec376e8c26a56c83586fcac2f617d83f03ca00d61fb0dd86f60fd8800ca12f4a451e2403587ec3761bac0fd8800c6175a504a451ea406d83f61fb0dcc1faa427181fb0bc99d694129147b902c1fb0fd86e60fc84e303f306ec2f370675a504a451e1106b5d8001f3bb03f105e180fcb3ad282522958f088020ddae600084e90bf441788372deceb4a0948a563c620d217909c84e20bc41bb301ed00690dec1fea303f306e5a603da01a43f21b90bc85e20dc41feab2ca8180f3203441fec837000364301f8b3aca8180f520690bec1b8c0fd85e4f4c078900

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x104010002002018504222

private def base (i : ℕ) : ℕ :=
  (baseData >>> (81*i)) &&& 2417851639229258349412351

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

private def groupPresenceData : ℕ := 0x27067

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0x0

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (4*i)) &&& 15

private def guardPresenceData : ℕ := 0x400000100000800804006000032000000401500002000

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0xedca85410

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (4*i)) &&& 15

private def guardWordData : ℕ := 0x1ca8dcddb7263d9af169d5cf3d7

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (7*i)) &&& 127

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 127) ||| (unpackChildren k (bits >>> 7) <<< 20)

private def growthGroup0Data : ℕ := 0x800400105400400105100200282

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (36*i)) &&& 68719476735

private def growthGroup1Data : ℕ := 0x3ad769ebfc5

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (4*i)) &&& 15

private def growthGroup2Data : ℕ := 0x73383b561d8ba8b7d37ac731a39ac1cc28d694439e146518a2863382a9819ec10c7301a97b5811ec0ad5051a86154314c063282195395e1d6f0266887b4315e34af10671233852dc2de916b78b6bc5bda68e518b70c4b433ca15cb0ae48672c4b54218a16d2c43ba235c18cf

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (17*i)) &&& 131071

private def growthGroup3Data : ℕ := 0xcb48b46b22c20c0e6aa90cc

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (12*i)) &&& 4095

private def growthGroup4Data : ℕ := 0x3c76018002de3b00c001e1c40110005cac8020105850c0480028406030000a10e0000c0b1864080802862e0410014a06010080e14980c0009

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (41*i)) &&& 2199023255551

private def growthGroup5Data : ℕ := 0xda200801059f100410014a8802400152a101800070c2009000556860240016e8802008163e1012000a

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (41*i)) &&& 2199023255551

private def growthGroup6Data : ℕ := 0xee9c801810e68ce801280038f264008240b8f264004240b4c95400c040a44850005100f3c74300510053734c005400e2c20b006100a12202816000a

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (48*i)) &&& 281474976710655

private def growthGroup7Data : ℕ := 0xd11a280c100ac36c4014400c9766c0111005

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (48*i)) &&& 281474976710655

private def growthGroup8Data : ℕ := 0x71e1be90190206830333f003121cf9eba720460439c376cd40b0205b1593d700684035ab158500d0806a868d06060142948d1a080a0285609d7e6016100a

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (55*i)) &&& 36028797018963967

private def growthGroup9Data : ℕ := 0x5eb562c0145005

private def growthGroup9 (i : ℕ) : ℕ :=
  (growthGroup9Data >>> (55*i)) &&& 36028797018963967

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 116 ≤ i then 7 else
    if i < 85 then
      if i < 15 then
        if i < 4 then
          (growthGroup0 (i-1)) * 8 + 1
        else
          (growthGroup1 (i-4)) * 8 + 2
      else
        if i < 66 then
          (growthGroup2 (i-15)) * 8 + 3
        else
          if i < 74 then
            (growthGroup3 (i-66)) * 8 + 4
          else
            ((let z := growthGroup4 (i-74); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
    else
      if i < 103 then
        if i < 93 then
          ((let z := growthGroup5 (i-85); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
        else
          ((let z := growthGroup6 (i-93); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 106 then
          ((let z := growthGroup7 (i-103); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 115 then
            ((let z := growthGroup8 (i-106); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup9 (i-115); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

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

private def guard (i j k : ℕ) (E : EdgeList) : Bool := growthGuard programs growthWord 6 16 i j k E || localOK 7 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (growthGuard programs growthWord 6 16) db mask 7 16 i (rowActions i) = true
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
private theorem page0 : Segment 0 26 :=
  by decide +kernel

private theorem allRows (i : Fin 26) : guardedRowValid db guard 16 i = true := by
  apply enhancedMaskedRow_sound (growthGuard programs growthWord 6 16) db mask witness encoded 7 16 i
  apply enhancedPairedRow_sound (growthGuard programs growthWord 6 16) db mask witness 7 16 i (rowActions i) rfl (fun _ => rfl)
  simpa using page0 i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 7) (cap : Fintype.card V ≤ 16)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G :=
  growth_search_conclude (total := 26) (root := 25) G connected (by decide)
    distance cap floor ordinary atA atB near independent smaller programs growthWord 6 db witness [0,1,2,3,4,5,6,7]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.GrowthOrder16Distance7

#print axioms Erdos64BoundedCycles.GrowthOrder16Distance7.complete
