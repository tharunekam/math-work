import GrowthSearch

namespace Erdos64BoundedCycles.GrowthOrder16Distance5

open SimpleGraph

private def blockLengthData : ℕ := 0x3968fa3458739e08cd1c7453451107e6359c585c2a0d4525d9000176e6f55e598d2d14ce24ce04a5e5187a00002a212a7b29726627793ca6245178b173800009986088508a4d1fe3fdf85b5e8a5011e0000634a585e42789e493b7c70404341523f8

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (146*i)) &&& 89202980794122492566142873090593446023921663

private def blockStartData : ℕ := 0x21347db57734528bc61600000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (14*i)) &&& 16383

private def blockData : ℕ := 0xd43e42f8b8c0006a1f97c7c60006a2744e42f14c001a8bd13e2fc4e5b8006e2fc4ef82f0bc6003485e89d13d0bde00690bf17a2f885617ac01a42fc5e8bd85eb00d3298af151301a0001c42000384121648038410001da0a6025a44010942c2402088000e9d543039f800109d10b2401d42c690a74995842775649d41ac48d04514476acdffe3a40003a58d1a08a288e959bffc74e8d0a12cc6a63a5cc7d41a20d8a5061c43a2206b629d1871084c501a0001d890b2401d20003a5b2af2612039e41b15a83109dd6a164803a4440d6c53a30e949655e4c240e7906c56a0c42758952c83288ed41bffc7490b2401d2c6a964194474a0dffe3a4440d6c53a30e92cabc987ec8344aa5882a0352d4400f90001d3aa8415037740003a5a98e6d8824837746a6208fe81ad02620e80d25a8801f2d232af2620b206ead32a6abaaa3a3180d720340007220001d296c400e440003a6b3abaaa3a3180d088096910042400074a16120109dd0eae6ceaeaa8e8c6034a20d0ad5a57554746301a1101a0003a50b1200f9dd0ceb4aeaa8e8c6034620690b2401d2d4aeaa8e6035480d3415d551cd4c06b901a85c8030204214e00de5314e2a1601a0006d08001a2090b48034410003541580d35512a13228000007c80007c90b1200f90000f94c8a0d0d4c883a035cc00109dd0000f900036743220e83740006cb5ad90c340d092d4034d6a125a80d35202806eb45140501a822ca74dd8324853a4ac184249d4034dd4127501a0000e942c900748000e92ca4fa06b1a429d2656109dd111949f41a68d102803400064a963120da98cc525a3101201a375692d1880901a0a58c4831a98e952c62418d4c74a9b2a5a310320692c20d00690bc85f10a983423a0034e1485e42f0014f030d4bc68459003568016502b5600594090bc45617b3f3d352f1a11e401a10bd85e92518fcf4d4bc6844c4037504a9d80d0001d22589003a40003a7600000e94b0480212a586004277400549c1a372d280d4b1200749aaa4a037415752d01bca3154869401a000ca152f00194200064a4b491a240358dc001d3aa5e003275d5a57534b491aa406b1aa5f800e952cc00748003254b3001c8a966003a54da1955d4d2d2468440637000748000e9d52f001920003a400074a7674686557534b491a5106852cc0074a92ba9a5a4988d7203414b3001d29a1995d4d2d24c468c40d6a401ad006e8c496928034c806a97800c9d04e35a00d10a74d60a21617b0bc162801a217985e4fce8b09006885ec2f2928e7e74594806e8d5c555349473f3a2c1101a22b0bd85e08140068c483298ae1105e20bd1a981012006ac6241b4c550aa00550882f6561793530202401a20bd85e0d4c080900dd3530d4c080901a0003a44b1200748000e986a6040481baa58c48306a642744c353020241ba283530201a6401a20bc417c4e41a0034417985e13906801a105ec2f0fcf09c8190069a94fcf09c81900

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x2000800080020080022010010328884000000400020100044020220651140010000080200802008040042ca22

private def base (i : ℕ) : ℕ :=
  (baseData >>> (119*i)) &&& 664613997892457936451903530140172287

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

private def groupPresenceData : ℕ := 0x1fdfee3efff07dff10f1

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0x2b500

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (6*i)) &&& 63

private def guardPresenceData : ℕ := 0x1000184200a710002000004201c8100e608013000390401c02000400051000010000082003b0004d800100000900001000008040000200ee000c208024040000200d000008000040400242017000001000008000042010210010000090800fc00080000400002800000020064100320801d0c0000201001000008014000070000c02001010009080270000300002010

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0x94908a8987827c7974706f6c6b69645f5e5c5b5958524e4b4a474644413d3c3b393635322c2b2a2827231f1918161513100d0b08040200

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (8*i)) &&& 255

private def guardWordData : ℕ := 0x28ea368c91e466fa45a2e418fc0e58a715aa388de368d634689a2300062fc06a266fa20d06b2338ca31a1d679b66c5922f7edfa589618a684a0e28a0a278966a892699a22299a65555a0881f18761c6759c0121b865f0011f0a51ef98e62a4d5179a6278e609f27e6427d1e0771d94297d417721476d3e97e789ed7c8467a8420f9e4039e17c8325594e5294404a4a5093c04a45785de08010310c11c9dd6e4624e45a4c43d0e9d5cb729c992e729d16f9cc2007c1e928fe924f8

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (10*i)) &&& 1023

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 1023) ||| (unpackChildren k (bits >>> 10) <<< 20)

private def growthGroup0Data : ℕ := 0x4400144050001150200022c02000a2

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (31*i)) &&& 2147483647

private def growthGroup1Data : ℕ := 0x8349afdcbe

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (4*i)) &&& 15

private def growthGroup2Data : ℕ := 0x39cb3bd0b3bd4b01d8e039eb3150b3154b3a52d3a5a901d84021cb021eb3950b01d2c3008c2fc8c295843818401da9059c41e9ec6c9ec6c5ec0212c021243cdac0248c3588c015cc5516834d0e6bd8e5a18e5308d01d04031e81c5cc331a93210d6a1e43252d321090190e039282d90b021ae2a9680392d68d0b6896802d2d021a92f1cf2f1ee0190d2e90b2dd282e1682dd2b0212e0152e3fd4e015ca419a90248f0150e02d0902de802deb4106b0152d0252f02d2e2a14e4112b2994e411ab02d2c0192b2896e5318d281ac0252d2792c025a9015a90112f0048e01d6c039a801c6c0112c6690b66568015cd0494e2386d0156d23c6d01d482350b01d4b0146d2294e551a80150d039cc2054c01d8a541ca019e80154e2056c021a30358f0250f4e86c3d86c4dc6d4dc6e019684dd0b1d5ee1d1ee855ee0246d0246c0198b039880390b50d684746d4110b0150b3fd0e0218d01dac4e90c4e50c4450d475cd4450e475ae0254c0256c1796c61d891794c02de4615890294b16989839a90246a0146a0246b15589019a914d2c019ac0288a1412c839ac1048913569029e46012c10c8912549019e4409895f92c025490256902dcb109890196a0f1890254f5ed830354f5e9830296a4014e4016e0194b0156a479ac00d0e0086b0356a0086f0112e0146b0086e025e34798d015ac4518e01c6d0246f015ae021cd0086c00d0f0916c021690256f0156e02d4f811ee075ee069ee0248b0294c02d490248a0188b4008b40589025ee0258e0048a021af3d9ab3d16e01d893cd2c

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (20*i)) &&& 1048575

private def growthGroup3Data : ℕ := 0x12937d863b9ae734eb2d9611256320e2c56c94290b0701282c5a0320095d02c2adc50b94c613ee5312d0280740c88025af420075100e64943fb8056810a1f18f2a9e460c8a1e9c38b8054010897d237298e731ae1616c62d8b7314e0258038c676010b7658ed2c6660c8b181c2eb85c1884313c6258c4c708ee101c1fb83b6074c0f9c1eb837586aa0d181a3676505cb028804316e5ae8b46573b2d0d240ca454816282b7052c0a18040c05221a942d28628275214b09d610b82372e0d029204a8055832e01520324065012e3ed202a8fa59f4a3e580a30f55026b01d608b410700ac

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (15*i)) &&& 32767

private def growthGroup4Data : ℕ := 0xdf812020042f7e02810010b0400e0180039d675004400f741ce0600023700300102082215c0600021c470804400f711c20110039805f804400cb5a04010802608ae000600bda36601100301603004200e0400c00180381603004200f0400c001803e749d004020c0701c011001016040044008a92a400108375602800220b6799e011003b50d4804400c07010005003c1607005000f0380e011002288af8050008030160110022bea200140086017e0110021805f804400babab20110038100280c00038ea3a01004323a79808010c4c80800500301204810200b4c130030003cd64a00c000835928030002dfe7f801200e0480a0600030e23d001200a0b10c02004363a9d004010ca6a9e012003a3aa6003000d3f0fa000842a3a04004010ca027e01800380e350022003038d6010800e769e006000e038d601004200e350020108348d0002802cc22e002400e1e01400a0010be21002400e1c81400c00101202818000a2b0a800900280a02818000a2789c0090038141e000c004258940090038141c80140041785e006003a5495002400e0300c04400281405010800b801fa02400280e0380280040401001200100e03818000d0401006000322088006000e7f9fe008043a1284005000e8020a005002a0082000820b8000c00408280601000210e02002001083b86e1001400c

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (46*i)) &&& 70368744177663

private def growthGroup5Data : ℕ := 0x23a6dc0c0002472db01800043613a02800126b9aa0600024a05480801061109d010200402565020801a04a9805000262e6980c0002456d201800042d0b3030001004a88040802c0941008800415454810400d20ca70280012f9aac021003009408082006946ac00c000987e640204016048080410032177a8040085126998090008231110204018488f206000308c444088006116a9808200b224700300018cabce048002c092140a0001b26a700880080153401100103da8e02400227c77404008500a8200900080247903000180480c0408030091c00c000601207011000c0154401040163627a02400280963c08400580a9a009000a19533010021431a20044000c6244008400188c8801100031151002100061ca08044002836008080085aec03810010a5d408020021404a26044000c0944808800184ce6010020a095cc0280014049ec04400257141c0401062e48380c000c9c9c4010041a049ec0600028090180820050120b818000a0240b024001402a040210030093dc0820060127b811000c

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (47*i)) &&& 140737488355327

private def growthGroup6Data : ℕ := 0xdf80c0300181083c4f00180050859da7600c002842e446f40e00e00080300c0581840080140801800a1040160280c0140821bb03a4000680080300c0401c00086e9b98f80c40059c871b7001108328a8f23b01880086000a0300d00081540601404a0040160581605080240601806010c016d1012520018108688a401400c0841806d9b40060421b5378de01880083d1ba6e00c40041fccb3280441063546719c051001009328cd018801862044028026004a1a2d8b006200201c0701c0340020c30140e0184016388100281500090380e03804a0040100481601300394d3fd4d009801c0701c07018200a018060180c800532ccb32c0680034092ecb9012401482abefc80881080200b0240220871fead2b400c80380501405009801c0481204803200f024090240640079384e008031003c9a25c01024041a0713600801220d8680400400a1041304c336034003c09258950224014a93daf6003010d549eb7a4011086808008e60010c2004004720008617098da02801210a014050140310070120480e007000c0501405024801c2c8b0c2018010a15c3160c0c00858701c30406400280b0240900700069324a94805800e0982600c00d007ba6019fe00488382f01001001841619064018062004014050040c010639ee849a0340030030700200046120183601000230c

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (57*i)) &&& 144115188075855871

private def growthGroup7Data : ℕ := 0x11ec0701014400c2c8d94e80d00049a8b49a4060802cab345520380019182bafe818020c0aa6b598088104156f9bf80510030b6580b5030801a594ceaf01401091fcad5700c80050fefc3ee044802a217d9f50288018d0be8f900c400b8799f6780e0004330f53dc024802a615254800b0010c8a96a50098008641dd7880490054bc9b26a0140429894e1370120214bebb0eb81180096213203c098001b0c9881e04a000e124c12f023001d06a5c96811800e604484b008a001afe24256043000d7d759d502300192a25093809800382d7975008c00652086a1601600120a48d2401a0007052468f80b00038252274809800241290ba205400117345c030124008048100281c0003a410d42c02c00480a7ea00024082a8f3ecfc00b0012b61ec7a808420a

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (57*i)) &&& 144115188075855871

private def growthGroup8Data : ℕ := 0xa3f82a0a813200e920f2704090114217241dce000a042842e436f2423980330021480400c0580d40086c2708060001c0412d6bfeff4dc0310830222ac2231803300234a4201c5781540088a8ac0589d029801c02812388f4064802809014c23040c900517c5ec4c0401c010988cac27416028821c041204932e00c84340721c8201c02c08628cf08def000c210c1d4748561600e401ca2bbe37bbc03404325d9725b96801e0070b62903203803c00302c520645100780072ccb12bcac00f0039765d4049d803208505a16c0e0081c020c73905415cd00a84147a3900c38e025082a040741a81401e0072060c38ce280b020a

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (67*i)) &&& 147573952589676412927

private def growthGroup9Data : ℕ := 0x28085e186600890854fef4326ca01580085b91b0111a012841419ae802240043082d6d3cc030080610862dc7e80800809420a

private def growthGroup9 (i : ℕ) : ℕ :=
  (growthGroup9Data >>> (67*i)) &&& 147573952589676412927

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 661 ≤ i then 7 else
    if i < 450 then
      if i < 15 then
        if i < 5 then
          (growthGroup0 (i-1)) * 8 + 1
        else
          (growthGroup1 (i-5)) * 8 + 2
      else
        if i < 243 then
          (growthGroup2 (i-15)) * 8 + 3
        else
          if i < 364 then
            (growthGroup3 (i-243)) * 8 + 4
          else
            ((let z := growthGroup4 (i-364); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
    else
      if i < 585 then
        if i < 516 then
          ((let z := growthGroup5 (i-450); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
        else
          ((let z := growthGroup6 (i-516); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 626 then
          ((let z := growthGroup7 (i-585); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 655 then
            ((let z := growthGroup8 (i-626); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup9 (i-655); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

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

private def guard (i j k : ℕ) (E : EdgeList) : Bool := growthGuard programs growthWord 8 16 i j k E || localOK 5 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (growthGuard programs growthWord 8 16) db mask 5 16 i (rowActions i) = true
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
private theorem page0 : Segment 0 87 :=
  by decide +kernel

private theorem allRows (i : Fin 87) : guardedRowValid db guard 16 i = true := by
  apply enhancedMaskedRow_sound (growthGuard programs growthWord 8 16) db mask witness encoded 5 16 i
  apply enhancedPairedRow_sound (growthGuard programs growthWord 8 16) db mask witness 5 16 i (rowActions i) rfl (fun _ => rfl)
  simpa using page0 i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 5) (cap : Fintype.card V ≤ 16)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G :=
  growth_search_conclude (total := 87) (root := 86) G connected (by decide)
    distance cap floor ordinary atA atB near independent smaller programs growthWord 8 db witness [0,1,2,3,4,5]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.GrowthOrder16Distance5

#print axioms Erdos64BoundedCycles.GrowthOrder16Distance5.complete
