import GrowthSearch

namespace Erdos64BoundedCycles.GrowthOrder19Distance9

open SimpleGraph

private def blockLengthData : ℕ := 0xd4aabadf0d0d00002468e96cadea2cde66acabadf2a5ebeb626d16ae45a452cbc63355b314442ede0c75ec8000638792bae3edb4cc4d889eada2d39fb58

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (147*i)) &&& 178405961588244985132285746181186892047843327

private def blockStartData : ℕ := 0x230b81d15f029bc000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (14*i)) &&& 16383

private def blockData : ℕ := 0x6a1f21390bc86e43f227c5c3001a87e9f3f9bcbe4f1f0c00dc6e44fc6fc3fe27f13cb006f13d89e437627d84fe1ff0dd300d21fa2744e42f21b90fc88e44f58563603787f89c0007240e27e17f0df87fc4f0c0dc5e8bd87e89f94c279847307ec37617b5b06e2f45ec3f0000850a27309e60fd86ec2f4837dd0d308e611f89e44f25307f4479827d84f191837d24084f21790be87fa89e85f437a1fd11e89e73d2306fac8611f1790bf685e304f1823983f61bb0bce7a460df53290c27984f2609f304f6485000949a67a460df5653393485e42fa1fe84f44f42fa1bd0fe88f44f391837d47646f13c89e62983fa23cc13ec278a02836609fc3721bb2d847a17c604f181fd83724050de1f90fec2788378880022429813d608f60fe132081a041fc837109f43fd44f42fa1bd0fe88f44f2aa904024d707f20fda07f110004641809e1811d607f155209880c9211c207f1047108fa42f106e20fc423884fd7ad54c4826205269847c5e8bd87e89c608e60fd86ec2f35640d0d309f8dd1bb11c85fa304f1823983f61bb624d590091b304fe1b90dec23882f8c09eb03fb06f1271eac80c8da1fe84f44f42fa1bd0fe88f44f36b65472f641a211f88f447d1823c604f1826b65472fa434427f13e89e304f88800233613cb11d04d6ca8e5fc8d61f909ec5309e611cc1fb0dd85ed640501ac3f0001d20909cc27983f61bb0bd1990340d61bb0dec23d2b0bec1bd83fb09e0e4cc80483587ec3fb09ec37b07f611ec27c040020c2597b726640643587ec3f5827b0dd607eb0475827c04002043330f6e4cc8148e1fe3fc6fac3f44e613cc23983f61be2fc4eb5330f6e4cc805e22711f23e3fd623a2fd309e611cc1fe37c5ef7a9987b726659402f31388f91f1fb9e84ada3ac0272c4745e309e611cc1fe37c5ee7a9987b72686659402f5134608e3047181f88478c09e0e4cc8a80c83442790bc85e20fc84e20bc41b883f108e4fae4cc8a814849c30004a485e3047db06e1813c30238c0fcc1bb0bce49f5c9995515004468847d0c09e1813c3027c3013c30278493eb9332caaa2a01880c13c609e304f8c09e00004a48d3f24fae4ccb2aa8a80a26d84711585f60dec1fd84f180db09ec37b07f611ec27b900077097af281ab04f61bac0fd608eb04f72000ea17775ed06ec11d608fb03fd6608e20be30278603f181b9433baf121bb04f5827b60479827883788800228c604f4c08eb03f3448433baf321b0279604f16023a604f906f110004651809e0c0470c07f155210ceebd49b60fd87ec37307e42718238c0fcc1bb0bdc33baf2b321b611d88eb03f308e42fd18278c11c607e60ddbe4e19dd795a91a303f108f1813c22a80d109e20fc84e20bc41b883f108e9811740d106f1813c97607f0c04f0c07e30372e6c08a483441fec11e040010946027a6047581fbb4039b022b21bb04f6c08fbb04fb06fb03fd823a9880736045a40423c83f0847000025242f106e20fc423884f24a59880736045e4d2178c11ec1b86047181f9837617973605645641a4371827d83fd0c09e1811c607e60ddb60dcd81591690

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x80002080008001000400c0a0204108880000000002000410100b02808104222

private def base (i : ℕ) : ℕ :=
  (baseData >>> (126*i)) &&& 85070591730234615865843651857942052863

private def fields (i : ℕ) : DecodedGraph :=
  let block := rowBlock (i/16)
  subsetRowFields 21 (base (i/32)) (finiteRowWord block (i%16))

private def rowActions (i : ℕ) : List (Outcome × LocalWitness) :=
  let r := fields i
  sharedRanklessActions i r.pivot r.neighborhoods r.matrix r.seen (r.order+(if r.order < 19 then 1 else 0)) r.residual

private def mask (i : ℕ) : ℕ := (fields i).edgeMask

private def db (i : ℕ) : SearchRow :=
  let r := fields i
  ⟨r.order,unpackEdges r.edgeMask r.order,r.pivot,r.seen,(rowActions i).map Prod.fst⟩

private def witness (i j : ℕ) : LocalWitness :=
  ((rowActions i).map Prod.snd)[j]?.getD (.ordinary .none)

private def groupPresenceData : ℕ := 0x61b6063011d

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0x160

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (5*i)) &&& 31

private def guardPresenceData : ℕ := 0x10200000002000201040000200000080008010000100010000400000008040080000400200000200020080

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0x149ca0f7356a4a0e520c40

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (5*i)) &&& 31

private def guardWordData : ℕ := 0xa3d6d59d59d4d1c8d0dacfcea733ccd9d8c48ec3c2

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (8*i)) &&& 255

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 255) ||| (unpackChildren k (bits >>> 8) <<< 20)

private def growthGroup0Data : ℕ := 0x2000200a0210004014050000802808400200202c000400405004044140440008028080101005011000400405

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (39*i)) &&& 549755813887

private def growthGroup1Data : ℕ := 0x20623a8b0599917ba4d

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (5*i)) &&& 31

private def growthGroup2Data : ℕ := 0x62060a89861b0615bd75a6185b4620d0a3c0622d0a940296f0d60c356e9c7c03ca3074301d120c23829f00f6c1408e0d7b845d20a74845d01183835d10d84461eb177ad19eb183b845e309434210d0e74829b26d835c1cd807c4522c0d698524c0d334e065166984cec061b0350f1053c55f00e24451e5148144d46103b0b185147182cf1137183c860a234288e0b3c83e4d0b939e5ae0a839c9d10f7c1c22d116c845b1011b42c8e0f23c348f

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (18*i)) &&& 262143

private def growthGroup3Data : ℕ := 0xba8a7c6e630a3b87a5b529a1a3b36850eb8e5310b8d53891a16e0d753382da32d7468cb885a24ea5709363e02460c6e4b83581706870cc291c16f

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (13*i)) &&& 8191

private def growthGroup4Data : ℕ := 0xcac80108048c050042010c4c2084000ef4f0440006302410004362a2888000db6b404400387ab840040a1e1e020043c907820010d18180a000224a400420128f2c20080362a282800112020300003c79880082061e60002081bdbd820020ef4460280037bbb020020e3c202040044905841000f1804200102ce880410012ccd6008083f534004020e

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (42*i)) &&& 4398046511103

private def growthGroup5Data : ℕ := 0xcd7f1200020441c2000818807c4001070607088000d

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (43*i)) &&& 8796093022207

private def growthGroup6Data : ℕ := 0x28a7d8c0a8003302f8502120060b129b0c0021a24240e050804031503c4900018605a8882020a89888702820222222300a400342c2d3814010426a64c829000db6b50205008161a1488070004028350c1a000705858585010120b0b420500410787a7420a0014f0ece82140029cd78a002088d37360f04104041c1c1c1300030c82c2c0e000402150200a0111282726048041c164a162400835b80db4041406c6c60e0610012

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (51*i)) &&& 2251799813685247

private def growthGroup7Data : ℕ := 0x1770d8e1408030fa120c340005a0a01f8a8000b907573090040d50df52304003f29b22c4401034534b38480206

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (51*i)) &&& 2251799813685247

private def growthGroup8Data : ℕ := 0x3068702801a10062e090909025020658bfbed3061040c25a4ab7a3080828083c3d58310086a9cd295e0308206981797b712840196563606a3020838d0d254346041071919568280e0107cb292d2b084061b29265e5c0e2004838686c2c1c0106858706858b0020d

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (59*i)) &&& 576460752303423487

private def growthGroup9Data : ℕ := 0xb48281c6128401958fcfafa2080c375de315c42a0405d5be494888c0206

private def growthGroup9 (i : ℕ) : ℕ :=
  (growthGroup9Data >>> (59*i)) &&& 576460752303423487

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 219 ≤ i then 7 else
    if i < 164 then
      if i < 25 then
        if i < 10 then
          (growthGroup0 (i-1)) * 8 + 1
        else
          (growthGroup1 (i-10)) * 8 + 2
      else
        if i < 102 then
          (growthGroup2 (i-25)) * 8 + 3
        else
          if i < 138 then
            (growthGroup3 (i-102)) * 8 + 4
          else
            ((let z := growthGroup4 (i-138); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
    else
      if i < 194 then
        if i < 168 then
          ((let z := growthGroup5 (i-164); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
        else
          ((let z := growthGroup6 (i-168); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 201 then
          ((let z := growthGroup7 (i-194); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 215 then
            ((let z := growthGroup8 (i-201); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup9 (i-215); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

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

private def guard (i j k : ℕ) (E : EdgeList) : Bool := growthGuard programs growthWord 6 19 i j k E || localOK 9 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (growthGuard programs growthWord 6 19) db mask 9 19 i (rowActions i) = true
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
private theorem page0 : Segment 0 54 :=
  by decide +kernel

private theorem allRows (i : Fin 54) : guardedRowValid db guard 19 i = true := by
  apply enhancedMaskedRow_sound (growthGuard programs growthWord 6 19) db mask witness encoded 9 19 i
  apply enhancedPairedRow_sound (growthGuard programs growthWord 6 19) db mask witness 9 19 i (rowActions i) rfl (fun _ => rfl)
  simpa using page0 i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 9) (cap : Fintype.card V ≤ 19)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G :=
  growth_search_conclude (total := 54) (root := 53) G connected (by decide)
    distance cap floor ordinary atA atB near independent smaller programs growthWord 6 db witness [0,1,2,3,4,5,6,7,8,9]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.GrowthOrder19Distance9

#print axioms Erdos64BoundedCycles.GrowthOrder19Distance9.complete
