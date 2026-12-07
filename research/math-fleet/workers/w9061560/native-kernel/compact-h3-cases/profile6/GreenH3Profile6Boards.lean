prelude
import GreenTerminalProfiles

set_option exponentiation.threshold 1024
namespace OMA.W315FirstRed.Window.Fast.Compressed6
open OMA.W315FirstRed

private def nodes : Nat := 0x214528623664848d7108d12552c8d4469234589f8052279d0ce565572a8232919254d2a58dac3188c446123191821770b722f4e4654129922e91708be45bc2ad5ae8f338522c91608b445793e115a11645522a641c8a741523311488ce4518cfc2c089f29822770872671ba226913231f10d22568cc8964499bdca3088f72d224111a472445b94e028888443a9ed15ac94441c03110088443f22810fb63f48084390f0877c16aa610eb050439d0610e2e7f08f98510da04740721a90d327f10b9ca10ca05a431c0b10c086642f21b90ba6a730fb0590b0857710c8310a885a42921e90a220f0052135196606425a07109329375f2115d3613909a210908220241fc13907883b70821190726f900720d4e33812419c1bd93602c41720c105a24c41520d905209963520958b8826411e88dd1634040fa36ce8081b521207103225f4702054088816409204703265507b89c901880b6382039012a1309820168c8803a1399710007ff424e0fdc5c7fba121fe58407fc3fb2018fe88203f92138fe2701337b8c8fdaecb5758db0fd25231951f98fc87e39151f855347df27aa1d8fb87ea3edb354dce4143eb88b0fab06765c1f48fa28543e71f60f9a0ef01a1f2585a4edb2e1f151a2e4e3e11f0415c7bf5001f18f787ca3dd842f0507b76071ed453f62fb0d1ec55847af82e1eb40bc7b23d51ea411bc0f7331e94c4f47717f1e8706879f04d1e88f3a69a3cd850c02f0803cb1e5551c793e0094045e760390b1e38f1a8983c51e40f107983c31e98f087b83c18c3421077fc121df5803297571a448ef0777759b3955f87743b91dc51ac76f56a9b4c47c76c3b5a41465c7678528c08eca22e3b1e038ec07683afb0b8eb877a3ada98cc570303abe83dd263651031d48ea32335031d38e9a29c3a51d50e922ef91d9088e88743413c88e4066fd2349038e7873e39d9958e7074039b1d18e68758399991606472f04a91b501872c395e07c00a208393d0f70547243911c84ce601b0031c7596aaf51201c68e3071716b8067072e56389d0cc0547103871c50e1871e3851ca0e107303831e00e087ee381a8ef02ea030531bf45246fe37d86042e86f7b2dac2ce4c6f43799c4ca906ef2941bc0dda1590a71ba598c6ea3739bec4d46e373b1b90dc271d1b01b75da06de36d1b6645b08571390c8da86d63691be0da3a011591b38d9ba1d31f1b25812478363ac168c74563611b041ff42035f1af60328a921e8ca514727035b1ae0d686ba3591b10d606ca35780c55606ab718b150d52ecf39f8598d4a5463511a8521251034fa3b0d3869b913bac481869834b1a540b384771581240786903471a48d1a90304f1a27806aaa343e848d0ae063411a0502e0ba33f1a28cf86a633dc8ddcdecbb50d8c40ceac9c33919d8ce2ae8337d8e6c43a0833519b0cd3207517199485e62f355a30c63326b283197706747151b1968cb065e32b1980ca86623291998ca06783271ab0c9b42f405985c22464832380bec48644321b0e0c8364b9418888c7863b70bac241486373829c90c686383198be0c6062f44818b742063e31581ac55e34904b1896414623b04188602062630f18a0c3b0b375bb36ce3c61830b948466c6143098d40c226f43071834d3e676305a8ac1546071988a60c086083018bd68445ff33117f70146002fdc0ad47300e2fb17d50d05f82f994761624f22f717b408682c2f58cf54dc5e82f317954a45e343e8394c5b01b53f8ce44885dc2ed943c616e862ebd1f59905d42e917451645cf3261760b985de2e51780b905f02e31868b8864a2e11c00b822bf058b120b7a277835b188b7221f39ac1e0b6b46973d16c8b605af9349128b585b62d516e8b5322f50a9044dd85a42d18a88b42845414167648059e2cd9825180597180165600e35b1a9862c3105902c78d18b1858bd0fbb1ce1c5882c3ba7c61c5842c1e818b030262bf8450afae3f27815e506c57a2bb1648ae85982b91698ae22bb440abbd24a92348d15a8ad26f22b38540aca5022b1158444e01c2af9ad8ab855b62b15b0ab22e02ab80cd09f2202a9154451ac6742f824c86f47b8561526c4e1242a38870a8854a2a1150680454c29f1538a7855429d15b8a7263783eb92f03853316d14d0a62ceb74714b415052b52714a54bb60fa3c14951cea822911498a4052e28fa88c15ae2428d14658c051c28ba45d20e7332a11448a225391af8d5c30850c2851438a121830bf85f42f050428185cc2e04ff93d14009f850627db3989f2ab627bd17c0184f4279b35d5e692148813b89da8ff47d13a4e044ea2738ccc2a44e3b1b13909c272138a13759884de26dd916c584d826b13c09aa0fa26913450bae7573290a5c084cc2651338990514263e89f4044c3762130643645625fb8dc5ce61c25d12f0972a3f35fa9a89684b625994ed9d84afb2f8c9895a40625593a89504a71718a3894ac72251a26c20229624f12809384b024d815600684024bb14c138494249916c0c7a2983aca3e516cdf47e1228913643485121890a6f0241120780848c23f11f5c8048e23d12408f049823b13108e8536239910e89846f436b0108dba0504883cce1a27e233119500446823111a88c2e4321688368c045b53411708b3647850115425201e229b2608a2a5e227115889b47512bc9b4814448223b85088ac44221112888045e21f9cbca7e52a21d10e428c43792910d781a26221910c4c4b09d55988e885a402215a82885042e2139b0cc0381421110908420de20f8d5469a23020da95c80041820b9a2882b45b14aa2908232458311038818412205994c80840790ca3bca2840393984b08003ff516b34d5be8f13830fe87f361f5510fd87e83fc1f90fc45143ef12410107d84081f510707d043c1f38c8c9f724a1f10f84c1c3df5060f75823845705d14cc243d7b050f607aa4481e90f687a2c8d1120f341fa7372ad86187903c757d858878a3121e10f04a3e13e1dfd94e15e5121ddd8e87703bc1dbb91876a4ce1d9a0d07603ca1d70f3875ba251740ea64103a7349bad700242501fe8807403a21cfb9807383a41cd0ea87329152930e551f2e961c9aab872038f90f83a871ac7c1c5b9c071208a1c38b2d013039a200e04d443821bf997dcc6ad309b80506f346d2090dd86ea6321b90de86e20e01b70df06d83841b50e586d03e41b311c06c85be1b1937c9860f9100b0dec7835c1ad0d786b364f94384b86aaa1e1a9b2886a034f1920d3462b07b552a96869301f3430d1868834a1a1938e82834019f0d5867acb7a3f0ce5d04337a0f0cd48728f70a50cc4dde2fb0a00cb865a4ef20f0ca865242a1930c945f8332191c114cd6c3218f0c8063a31709daa9863223418ba128628313512f0264c6a7336d0c3861b230185c0806103101838815ce430350ba860602c2417f0c105f831a17d0ce85f273b2ae95646cc2f41798d8c32c2ef7570bc05da3430af0ba55942ea173d98ca482e417180205c02df028a8c85b82db53ba18cccc2d816b91bc46604c16980985a02cf31a81905982d4165996e81ee1b513a0485882c33080b185827117350af6c2628215d0ae51c6c2a15bb1605682be1590b20562ae592a0ab6c1a10334b0aa45e2c0c1530aa854ba1730d93fc4b42a014fc96053829b523d81d9602971140a560c02981499514e2c28f93784f051a6eb27b0a28512122143b06850a67f7110a0850237118d09f4d8c27b08209e5c26c7413b09f84e82901390a884e02ae1370bd84da44516709a4cf68c764899904cb43507409884c026612fe06e4ae52d28d85504b025785b88a84a825a12993904a024f076809559024bd06093049289f110091502a35d123090613423f821914047824211d091847025c11b94264ee11a11908c5d4a60508e08b845b03c115c2655e20221130895cbc223a0e08a0442a4b45b823843821b4420878433407701085507b40971a084842021610708d041ab0128b0825986ea748c85584082037518da04020100ff08183fa2180fd07e44f41f7457ca054ce2140f9d0283e01ef42c07d03db02322e07a58f2ea102ba0c83c81e344a07983c01ea0efc8168226e00ed9c2409e4e80ebd0e46081d40e983c03a01d80e7c91d5741cb92707246101c72188bdf4141c332507050081c40df9074072e1f32106e837290f29e06d4e36ccc0d906c558e24a0d7b8e835a73d00906a42401aa0d3c9703481b60d106f03401cc0cf077033820a0cd09a8333445323b8383281936258cec2d21650ad063831b65775506283128d40c3808030a0e60c1b27c41660c0bf81482f81800bda0ecd1c17781f05e02e81900b991548c20b80b705c02da0031bc05a4dbc167083e0402c816361ea1c58381600afa94405327c0ad056508ea21183055745415392d80002a014f400b2002981560a5057029016a0a3b2ad0466220a18d6442413f545050027813b53ab01827286772a04d826a4b1255929493c130097926492648d1bd04a825012c09394d024812394da83824011f282844023811b3670466c2a2c208b89bd410114089c8d497811008704c821ba1b0510424810107176041601010307ad8ce4bc0ff91fb2a01fa34407d03e681ac6e07b04001eb80390eabfd24e91d48603b81da24e07590681d00e7846d0d81c80f0071b1901c2e0141003781b80f206d04281b014406b909c6380d340f9cb49fa243093033819a2a6065034019234f0ae031613c0c30a4030595a60205f02f48400bb82a031817263b65381001680b3601aa4f05c0afa2802b583c0b005502d81520613729abf06342b834028814264f41802781380a404d0298132067614d88cc1409311b024503008f1550234d04094045c2a5d768f4043021553f616041828010241917584600f807e03d01e50e407703402200e80960398a1c82c06fa1dc1ce0ac06c035d955824068033c84c8c6290031b3855f005fb15a3a4a1405c02d8ddc6e61950c901580aa1910c70145604052027957caaa5532a7012809004c0238d2c2f616d0b50108082b0757b00f807804401d9bf807214c01b81280680580198a6806002f05b01800580640158c8421b83712989980480235430098042e5000fa2e60b001c00d00a0032c4181aa14c0ba466009b0ecd64010007005001801600501c00100d40030658008360001
private def firstByte : Nat := 0x233c49be2c4900c981be404d22c05006381f6405b2052f16038b0e403ee03db0034820dc066622e0e0b18b154045220def03381dec055a04b70081818044dc2208af620721bc0696059f105c791e4049a0457103081ea4058e04d1008a881ac03d203a717288203c0622055100ac819b4042a0413003c81cb40532049516328178c038a038312338221406ba05b700bc8e80404c60469005881f1c40ca05191433818b403de03cb0030820945866056d143881a2c04360425004681d1c581a04a11637817d441e22e71181a7c83449c60593122a81aec04862c45004f81e6458b204cd191a8188403c62e61145c81ff4584a054d16408198c68120405103471c7c04fe048f17008177c036e20e1161d8228c498605bd162581b444cf6046d005c81f3405ae051f009c81904515e03d10033820a4064622e0f61e81aa4044220def61481d6c6c1a04b3107a817ec03b6208af620721740686059b105c71b1c0492044d1372882340582285d008988abc58f22693000f82024060e228d1423819a4507a040b143981cac0526049300708a1f4037e037f0009821fc06b605ab00ba88acc04c20463005581ef4059a2c61172a8e84450b203af00168b174063e0559160e819f4510a0421134181cd4054e049d007b8a1a403a20389181a72154682a0575123081acc04760443004e81e1c056a04cb125e8c044512a039d182c81fdc05fe053f00a68194c5c6a03ed103471c2c04ea047b14108172c0346036f13598

private def finishCode : Nat → Nat → Nat → Nat × Nat
  | 0, _, _ => (4095, 0)
  | fuel+1, node, tape =>
    if 4096 ≤ node then (node-4096, tape) else
    let index := 2*node+(tape &&& 1)
    let child := (nodes >>> (13*index)) &&& 8191
    finishCode fuel child (tape >>> 1)

private def readWord (tape : Nat) : Nat × Nat :=
  let code := (firstByte >>> (17*(tape &&& 255))) &&& 131071
  let node := code >>> 4
  let rest := tape >>> (code &&& 15)
  if 4096 ≤ node then (node-4096, rest) else finishCode 12 node rest

private def readTape (text : String) : Nat :=
  text.toList.foldl (fun n c =>
    let v := c.toNat
    let digit := (v-33)-(if 34<v then 1 else 0)-(if 92<v then 1 else 0)
    n*91+digit) 0

private def scanAfter (child : Board → Nat → Option Nat) (d : Nat) :
    Nat → Nat → Board → Nat → Option Nat
  | 0, _, _, tape => some tape
  | n+1, x, s, tape =>
    if s.blue.testBit x then scanAfter child d n (x+d) s tape else
    match child (addRed s x) tape with
    | none => none
    | some tailTape => scanAfter child d n (x+d) (putBlue s x) tailTape

private def compressedWalk : Nat → Board → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, s, tape =>
    let p := readWord tape
    let a := p.1 &&& 255
    let d := (p.1 >>> 8)+1
    if a+14*d<218 then scanAfter (compressedWalk fuel) d 15 a s p.2 else none

private theorem scanAfter_blue {c : Nat → Bool} (hn : ¬Goal 218 c)
    (child : Board → Nat → Option Nat)
    (hc : ∀ s i result, child s i=some result → Valid c s → False) (d n : Nat) :
    ∀ x s i result, Valid c s → (∀ t<n, x+t*d<218) →
      scanAfter child d n x s i=some result → ∀ t<n, c (x+t*d)=false := by
  induction n with
  | zero => intro x s i result hs bound h t ht; omega
  | succ n ih =>
    intro x s i result hs bound h
    have hx : x<218 := by simpa using bound 0 (by omega)
    have tailBound : ∀ t<n, x+d+t*d<218 := by
      intro t ht
      have h1 := bound (t+1) (by omega)
      simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1
    have finish (bx : c x=false) (tail : ∀ t<n, c (x+d+t*d)=false) :
        ∀ t<n+1, c (x+t*d)=false := by
      intro t ht
      cases t with
      | zero => simpa using bx
      | succ t =>
        simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          using tail t (by omega)
    by_cases hb : s.blue.testBit x=true
    · rw [scanAfter, if_pos hb] at h
      exact finish (hs.blue x hx hb) (ih (x+d) s i result hs tailBound h)
    · rw [scanAfter, if_neg hb] at h
      cases child_eq : child (addRed s x) i with
      | none =>
        rw [child_eq] at h
        cases h
      | some tailTape =>
        rw [child_eq] at h
        have bx : c x=false := by
          cases rx : c x with
          | false => rfl
          | true => exact False.elim (hc _ _ tailTape child_eq (addRed_valid hn hs hx rx))
        exact finish bx (ih (x+d) _ tailTape result (putBlue_valid hs bx) tailBound h)

private theorem compressedWalk_sound {c : Nat → Bool} (hn : ¬Goal 218 c) :
    ∀ fuel s tape result, compressedWalk fuel s tape=some result → Valid c s → False := by
  intro fuel
  induction fuel with
  | zero => intro s tape result h; cases h
  | succ fuel ih =>
    intro s tape result h hs
    let a := (readWord tape).1 &&& 255
    let d := ((readWord tape).1 >>> 8)+1
    change (if a+14*d<218 then scanAfter (compressedWalk fuel) d 15 a s (readWord tape).2 else none)=some result at h
    by_cases ok : a+14*d<218
    · rw [if_pos ok] at h
      have bound (t : Nat) (ht : t<15) : a+t*d<218 := by
        have m := Nat.mul_le_mul_right d (by omega : t≤14)
        omega
      obtain ⟨t,red⟩ := forbidden_blue_clause hn (by dsimp [d]; omega : 0<d) ok
      have blue := scanAfter_blue hn _ ih d 15 a s (readWord tape).2 result hs bound h t.val t.isLt
      simp [red] at blue
    · rw [if_neg ok] at h
      cases h

theorem packet (fuel : Nat) (text : String) {s : Board}
    (h : (compressedWalk fuel s (readTape text)).isSome=true := by decide +kernel) : Dead s := by
  intro c hn hs
  cases hsearch : compressedWalk fuel s (readTape text) with
  | none =>
    rw [hsearch] at h
    contradiction
  | some tailTape =>
    exact compressedWalk_sound hn fuel s (readTape text) tailTape hsearch hs

theorem terminal (w : Nat) {s : Board}
    (h : (walk (packedWord w) 1 s 0).1=true := by decide +kernel) : Dead s :=
  check 1 w h

theorem both (x : Nat) {s : Board} (red : Dead (addRed s x)) (blue : Dead (putBlue s x))
    (hx : x<218 := by decide) : Dead s :=
  branch x hx red blue
end OMA.W315FirstRed.Window.Fast.Compressed6

namespace OMA.W315FirstRed.Window.Fast.HuffmanProfile6
open OMA.W315FirstRed.Window.Fast.Compressed6
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def board0 : Board := boot 0x2000000000000000000000000002082000000055500000000000000 [108,110,68]
def board1 : Board := addRed board0 91
def board2 : Board := addRed board1 69
def board247055 : Board := addRed (putBlue board0 91) 94
def board82378 : Board := addRed (putBlue board1 69) 79
def board247056 : Board := addRed board247055 40
def board413156 : Board := addRed (putBlue (putBlue board0 91) 94) 100
def board4 : Board := addRed (addRed board2 53) 4
def board25076 : Board := addRed (putBlue board2 53) 54
def board94722 : Board := addRed (putBlue (putBlue board1 69) 79) 84
def board5942 : Board := addRed (putBlue (addRed board2 53) 4) 48
def board29991 : Board := addRed (putBlue (putBlue board2 53) 54) 55
def board83863 : Board := addRed (putBlue board82378 93) 101
def board94723 : Board := addRed board94722 70
def board247058 : Board := addRed (addRed board247056 22) 53
def board263121 : Board := addRed (putBlue board247056 22) 30
def board293103 : Board := addRed (addRed (putBlue board247055 40) 48) 72
def board324429 : Board := addRed (putBlue (putBlue board247055 40) 48) 72
def board413158 : Board := addRed (addRed board413156 85) 50
def board460791 : Board := addRed (putBlue board413156 85) 86
def board493451 : Board := addRed (addRed (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 70
def board570568 : Board := addRed (putBlue (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 118
def board5943 : Board := addRed board5942 34
def board10975 : Board := addRed (putBlue (putBlue (addRed board2 53) 4) 48) 59
def board29992 : Board := addRed board29991 34
def board94724 : Board := addRed board94723 4
def board108226 : Board := addRed (putBlue board94722 70) 82
def board123770 : Board := addRed (addRed (putBlue (putBlue (putBlue board1 69) 79) 84) 94) 48
def board166042 : Board := addRed (putBlue (putBlue (putBlue (putBlue board1 69) 79) 84) 94) 99
def board250551 : Board := addRed (putBlue (addRed board247056 22) 53) 55
def board270045 : Board := addRed (putBlue (putBlue board247056 22) 30) 34
def board297317 : Board := addRed (putBlue (addRed (putBlue board247055 40) 48) 72) 96
def board324430 : Board := addRed board324429 38
def board429965 : Board := addRed (putBlue (addRed board413156 85) 50) 54
def board460792 : Board := addRed board460791 34
def board474149 : Board := addRed (putBlue (putBlue board413156 85) 86) 87
def board570569 : Board := addRed board570568 73
def board13111 : Board := addRed (putBlue (putBlue (putBlue (addRed board2 53) 4) 48) 59) 81
def board33002 : Board := addRed (putBlue board29991 34) 38
def board44763 : Board := addRed (addRed (putBlue (putBlue (putBlue board2 53) 54) 55) 57) 34
def board61052 : Board := addRed (putBlue (putBlue (putBlue (putBlue board2 53) 54) 55) 57) 59
def board98806 : Board := addRed (putBlue board94723 4) 16
def board108227 : Board := addRed board108226 48
def board141122 : Board := addRed (putBlue (addRed (putBlue (putBlue (putBlue board1 69) 79) 84) 94) 48) 51
def board250552 : Board := addRed board250551 18
def board254761 : Board := addRed (putBlue (putBlue (addRed board247056 22) 53) 55) 57
def board277199 : Board := addRed (putBlue (putBlue (putBlue board247056 22) 30) 34) 38
def board328085 : Board := addRed (putBlue board324429 38) 44
def board352301 : Board := addRed (addRed (putBlue (putBlue (putBlue board247055 40) 48) 72) 96) 38
def board372481 : Board := addRed (putBlue (putBlue (putBlue (putBlue board247055 40) 48) 72) 96) 104
def board429966 : Board := addRed board429965 22
def board439209 : Board := addRed (putBlue (putBlue (addRed board413156 85) 50) 54) 74
def board464263 : Board := addRed (putBlue board460791 34) 42
def board482588 : Board := addRed (putBlue (putBlue (putBlue board413156 85) 86) 87) 93
def board495428 : Board := addRed (putBlue board493451 92) 93
def board507711 : Board := addRed (addRed (putBlue (addRed (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 70) 73) 34
def board529353 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 70) 73) 76
def board599979 : Board := addRed (addRed (putBlue (putBlue (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 118) 121) 76
def board50471 : Board := addRed (putBlue (addRed (putBlue (putBlue (putBlue board2 53) 54) 55) 57) 34) 38
def board61053 : Board := addRed board61052 44
def board68046 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue board2 53) 54) 55) 57) 59) 61
def board87578 : Board := addRed (addRed (putBlue (putBlue (putBlue board82378 93) 101) 105) 113) 53
def board101495 : Board := addRed (putBlue (putBlue board94723 4) 16) 40
def board145896 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board1 69) 79) 84) 94) 48) 51) 54
def board168122 : Board := addRed (putBlue board166042 100) 115
def board186686 : Board := addRed (addRed (putBlue (putBlue (putBlue (putBlue (putBlue board1 69) 79) 84) 94) 99) 104) 50
def board271732 : Board := addRed (putBlue board270045 36) 41
def board282053 : Board := addRed (putBlue (putBlue (putBlue (putBlue board247056 22) 30) 34) 38) 46
def board302973 : Board := addRed (putBlue (putBlue (putBlue (addRed (putBlue board247055 40) 48) 72) 96) 104) 128
def board328086 : Board := addRed board328085 22
def board357355 : Board := addRed (putBlue (addRed (putBlue (putBlue (putBlue board247055 40) 48) 72) 96) 38) 44
def board415728 : Board := addRed (putBlue (putBlue board413158 30) 45) 165
def board442360 : Board := addRed (putBlue (putBlue (putBlue (addRed board413156 85) 50) 54) 74) 78
def board464264 : Board := addRed board464263 61
def board498967 : Board := addRed (putBlue (putBlue board493451 92) 93) 95
def board511580 : Board := addRed (putBlue (addRed (putBlue (addRed (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 70) 73) 34) 40
def board533721 : Board := addRed (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 70) 73) 76) 79
def board576926 : Board := addRed (putBlue (putBlue board570568 73) 76) 79
def board605495 : Board := addRed (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 118) 121) 76) 79
def board638868 : Board := addRed (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 118) 121) 124) 79
def board16822 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue (addRed board2 53) 4) 48) 59) 81) 92) 136
def board39488 : Board := addRed (putBlue (putBlue (putBlue board29991 34) 38) 46) 50
def board53143 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board2 53) 54) 55) 57) 34) 38) 42
def board74474 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue board2 53) 54) 55) 57) 59) 61) 63
def board127678 : Board := addRed (putBlue (putBlue board123770 96) 104) 128
def board149867 : Board := addRed (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board1 69) 79) 84) 94) 48) 51) 54) 57
def board193213 : Board := addRed (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue board1 69) 79) 84) 94) 99) 104) 50) 54
def board209475 : Board := addRed (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue board1 69) 79) 84) 94) 99) 104) 119) 44
def board259810 : Board := addRed (putBlue (putBlue (putBlue (putBlue (addRed board247056 22) 53) 55) 57) 59) 61
def board273928 : Board := addRed (putBlue (putBlue board270045 36) 41) 61
def board286976 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue board247056 22) 30) 34) 38) 46) 50
def board306256 : Board := addRed (putBlue (putBlue (putBlue (putBlue (addRed (putBlue board247055 40) 48) 72) 96) 104) 128) 136
def board331311 : Board := addRed (putBlue board328085 22) 30
def board336079 : Board := addRed (addRed (putBlue (putBlue board324429 38) 44) 46) 74
def board360389 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board247055 40) 48) 72) 96) 38) 44) 46
def board377895 : Board := addRed (addRed (putBlue (putBlue (putBlue (putBlue (putBlue board247055 40) 48) 72) 96) 104) 128) 16
def board417916 : Board := addRed (putBlue (putBlue (putBlue board413158 30) 45) 165) 180
def board447280 : Board := addRed (putBlue (putBlue (putBlue (putBlue (addRed board413156 85) 50) 54) 74) 78) 82
def board490396 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue board413156 85) 86) 87) 93) 95) 96
def board501810 : Board := addRed (putBlue (putBlue (putBlue board493451 92) 93) 95) 96
def board511581 : Board := addRed board511580 22
def board518432 : Board := addRed (putBlue (putBlue (addRed (putBlue (addRed (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 70) 73) 34) 40) 46
def board533722 : Board := addRed board533721 34
def board545911 : Board := addRed (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 70) 73) 76) 79) 82
def board576927 : Board := addRed board576926 34
def board615846 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 118) 121) 76) 79) 82
def board646008 : Board := addRed (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 118) 121) 124) 79) 82
def board685663 : Board := addRed (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 118) 121) 124) 127) 82
def board21677 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue (addRed board2 53) 4) 48) 59) 81) 92) 136) 158
def board55755 : Board := addRed (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board2 53) 54) 55) 57) 34) 38) 42) 50
def board79599 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue board2 53) 54) 55) 57) 59) 61) 63) 65
def board130752 : Board := addRed (putBlue (putBlue (putBlue board123770 96) 104) 128) 136
def board161191 : Board := addRed (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board1 69) 79) 84) 94) 48) 51) 54) 57) 63
def board171936 : Board := addRed (putBlue (putBlue (putBlue board166042 100) 115) 118) 124
def board188134 : Board := addRed (putBlue board186686 76) 82
def board195767 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue board1 69) 79) 84) 94) 99) 104) 50) 54) 70
def board209476 : Board := addRed board209475 93
def board214130 : Board := addRed (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue board1 69) 79) 84) 94) 99) 104) 119) 44) 49
def board228870 : Board := addRed (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue board1 69) 79) 84) 94) 99) 104) 119) 124) 49
def board306257 : Board := addRed board306256 82
def board313289 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue (addRed (putBlue board247055 40) 48) 72) 96) 104) 128) 136) 144
def board338414 : Board := addRed (putBlue (addRed (putBlue (putBlue board324429 38) 44) 46) 74) 82
def board350068 : Board := addRed (putBlue (putBlue (putBlue (putBlue board324429 38) 44) 46) 52) 54
def board363920 : Board := addRed (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board247055 40) 48) 72) 96) 38) 44) 46) 50
def board381100 : Board := addRed (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue board247055 40) 48) 72) 96) 104) 128) 16) 24
def board386179 : Board := addRed (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue board247055 40) 48) 72) 96) 104) 128) 136) 16
def board420413 : Board := addRed (putBlue (putBlue (putBlue (putBlue board413158 30) 45) 165) 180) 195
def board457146 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue (addRed board413156 85) 50) 54) 74) 78) 82) 86
def board523224 : Board := addRed (putBlue (putBlue (putBlue (addRed (putBlue (addRed (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 70) 73) 34) 40) 46) 52
def board590809 : Board := addRed (putBlue (putBlue (putBlue (putBlue board570568 73) 76) 79) 82) 85
def board609320 : Board := addRed (putBlue board605495 70) 82
def board631432 : Board := addRed (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 118) 121) 76) 79) 82) 85
def board640433 : Board := addRed (putBlue board638868 86) 87
def board646009 : Board := addRed board646008 86
def board699042 : Board := addRed (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 118) 121) 124) 127) 82) 85
def board713670 : Board := addRed (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 118) 121) 124) 127) 130) 85
def board75072 : Board := addRed (putBlue board74474 48) 49
def board135851 : Board := addRed (putBlue (putBlue (putBlue (putBlue board123770 96) 104) 128) 136) 144
def board152024 : Board := addRed (putBlue board149867 38) 40
def board163835 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board1 69) 79) 84) 94) 48) 51) 54) 57) 63) 75
def board178943 : Board := addRed (putBlue (putBlue (putBlue (putBlue board166042 100) 115) 118) 124) 127
def board198603 : Board := addRed (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue board1 69) 79) 84) 94) 99) 104) 50) 54) 70) 82
def board218252 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue board1 69) 79) 84) 94) 99) 104) 119) 44) 49) 54
def board228871 : Board := addRed board228870 57
def board235802 : Board := addRed (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue board1 69) 79) 84) 94) 99) 104) 119) 124) 49) 54
def board243657 : Board := addRed (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue board1 69) 79) 84) 94) 99) 104) 119) 124) 134) 59
def board318986 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue (addRed (putBlue board247055 40) 48) 72) 96) 104) 128) 136) 144) 160
def board341924 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue board324429 38) 44) 46) 74) 82) 114
def board366880 : Board := addRed (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board247055 40) 48) 72) 96) 38) 44) 46) 50) 52
def board391692 : Board := addRed (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue board247055 40) 48) 72) 96) 104) 128) 136) 16) 24
def board402537 : Board := addRed (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue board247055 40) 48) 72) 96) 104) 128) 136) 144) 24
def board423914 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue board413158 30) 45) 165) 180) 195) 210
def board448896 : Board := addRed (putBlue board447280 44) 49
def board485890 : Board := addRed (putBlue (putBlue (putBlue board482588 79) 80) 81) 82
def board504827 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue board493451 92) 93) 95) 96) 98) 99
def board537942 : Board := addRed (putBlue (putBlue board533721 34) 40) 46
def board590810 : Board := addRed board590809 34
def board605789 : Board := addRed (putBlue (addRed board605495 70) 86) 87
def board617911 : Board := addRed (putBlue board615846 86) 87
def board646010 : Board := addRed board646009 93
def board650933 : Board := addRed (putBlue board646008 86) 87
def board670654 : Board := addRed (addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 118) 121) 124) 79) 82) 85) 34
def board689525 : Board := addRed (putBlue board685663 86) 87
def board699043 : Board := addRed board699042 70
def board713671 : Board := addRed board713670 46
def board131542 : Board := addRed (putBlue board130752 32) 82
def board138338 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue board123770 96) 104) 128) 136) 144) 160
def board152025 : Board := addRed board152024 30
def board181841 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue board166042 100) 115) 118) 124) 127) 133
def board222524 : Board := addRed (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue board1 69) 79) 84) 94) 99) 104) 119) 44) 49) 54) 59
def board239364 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue board1 69) 79) 84) 94) 99) 104) 119) 124) 49) 54) 59
def board344142 : Board := addRed (putBlue (putBlue (putBlue (addRed (putBlue (putBlue board324429 38) 44) 46) 74) 82) 114) 130
def board369536 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board247055 40) 48) 72) 96) 38) 44) 46) 50) 52) 54
def board398564 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue board247055 40) 48) 72) 96) 104) 128) 136) 16) 24) 32
def board402538 : Board := addRed board402537 38
def board409501 : Board := addRed (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue board247055 40) 48) 72) 96) 104) 128) 136) 144) 24) 32
def board451289 : Board := addRed (putBlue (putBlue board447280 44) 49) 59
def board527103 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (addRed (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 70) 73) 34) 40) 46) 52) 76) 82
def board542670 : Board := addRed (putBlue (putBlue (putBlue board533721 34) 40) 46) 52
def board549065 : Board := addRed (putBlue (putBlue board545911 90) 92) 93
def board561357 : Board := addRed (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 70) 73) 76) 79) 82) 85) 34) 40
def board585722 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board570568 73) 76) 79) 82) 90) 92) 99
def board622771 : Board := addRed (putBlue (putBlue board615846 86) 87) 90
def board677288 : Board := addRed (putBlue (addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 118) 121) 124) 79) 82) 85) 34) 40
def board703742 : Board := addRed (putBlue board699042 70) 76
def board718267 : Board := addRed (putBlue board713670 46) 52
def board158211 : Board := addRed (putBlue (putBlue (putBlue board149867 38) 40) 44) 50
def board200387 : Board := addRed (putBlue board198603 63) 81
def board222525 : Board := addRed board222524 42
def board404927 : Board := addRed (putBlue board402537 38) 50
def board549066 : Board := addRed board549065 85
def board563652 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 70) 73) 76) 79) 82) 85) 34) 40) 46
def board652224 : Board := addRed (putBlue board650933 38) 42
def board661935 : Board := addRed (putBlue (putBlue (putBlue board646008 86) 87) 90) 93
def board671935 : Board := addRed (putBlue board670654 76) 81
def board681610 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 118) 121) 124) 79) 82) 85) 34) 40) 52
def board686537 : Board := addRed (putBlue (putBlue (addRed board685663 86) 87) 92) 99
def board203776 : Board := addRed (putBlue (putBlue board198603 63) 81) 87
def board394996 : Board := addRed (putBlue (putBlue board391692 38) 44) 50
def board557076 : Board := addRed (putBlue (putBlue (putBlue (putBlue board545911 90) 92) 93) 98) 99
def board566914 : Board := addRed (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board0 91) 94) 100) 115) 70) 73) 76) 79) 82) 85) 34) 40) 46) 52
def board586448 : Board := addRed (putBlue board585722 84) 85
def board627723 : Board := addRed (putBlue (putBlue (putBlue (putBlue board615846 86) 87) 90) 92) 93
def board635683 : Board := addRed (putBlue (putBlue (putBlue board631432 70) 124) 130) 136
def board668232 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue board646008 86) 87) 90) 93) 98) 99
def board696858 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue board685663 86) 87) 90) 92) 98) 99
def board721206 : Board := addRed (putBlue (addRed (putBlue (putBlue board713670 46) 52) 70) 19) 37
def board552616 : Board := addRed (putBlue (putBlue (putBlue board549065 85) 99) 113) 141
def board657059 : Board := addRed (putBlue (putBlue (putBlue (putBlue board650933 38) 42) 44) 46) 48
def board709621 : Board := addRed (putBlue (addRed (putBlue (putBlue (putBlue board699042 70) 76) 130) 136) 46) 52

end OMA.W315FirstRed.Window.Fast.HuffmanProfile6
