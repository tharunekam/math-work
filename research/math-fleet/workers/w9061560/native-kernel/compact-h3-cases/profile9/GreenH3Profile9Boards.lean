prelude
import GreenTerminalProfiles

set_option exponentiation.threshold 1024
namespace OMA.W315FirstRed.Window.Fast.Compressed9
open OMA.W315FirstRed

private def nodes : Nat := 0xd91640669a43f21f491ae8b672943c65c87843b9bbc6f087443921c480e2044378c1401c86c435c99d577232433219440fa16431b0390c086842f21e90ba47842dc12d17bc03507e88c296a2042921461108544272134c1c856425d009093047080b90e480843e07211108084641fc92c63483b17320e4d5742241b20d6867a0c41983ed41082f01e20b58e883041520f1050858413c26467882311d88d904081fa1aaa1f43b05040d20710320de40baafd24290d47920490227304078cb101880b225202515aa7a403201453e71f19d200558e9051951ff8ffba063fd1fe46720a43fbc038feb8063f92008fe08143f7c89dc7601900a1fa8fd301c3f3b9ed60aafd1b01f88fc07df837e038fb87dbc02a118fb07e43ebb1549607d43e91fb0fa08243e7b86c4507cb93499f8f924ef578bb00f887c3002a39c21e3183df1f00f7ac483dd1f18f7200150c942609c7b3a23ab26cb87b03d78120f587b43d58a8e81c7a83d31ed8f4aaa5073a48cc0255712c1e78f3a1930c51e64ab479a3cb953c32218f0c31e48f207943c785a0f1878b74f1e242524fc3c31e160ec78335b1e80f038015061df8efaecf39b9944c207783bb954ca965351bd1dc8ee07743b794d8ed876b850c270ed3c043b39848ec8763038a120ec077a3af1d7416c7a23ad82be40b609302b2ad54e41f1aa1d48ea36273821d38e9a0063a51d50e907472371d58e8b0615458c9443874039f8dcc6ac73b859bb0d23073839b94bc2ea15f0ab1cc8e6073439784e0e5872b73fc8a8e52a363931cf0e4a27e39199e8e4074238fa0dc05f64b3979c2c2dc71838b1c551d0713743d170e2071a3879850e1a2f0385d81cc1a27a3831c15c1c708381c1940c2c7c37fe05d15c6fc37d1be580070037b1c70de87583791f30de2161b319440dda3583751ba648e4683731b94012123b281b86c786df0061b88db86db240c21707c6d721b1b558ce6e43691b60da2a53512ca1cdd70b6365abe0d906c7737a38d96c6c4361a9fc2146c035f1b30d7a5170a61ae6c6e71c35b1ad7052066359d1ccdf06af1b28458d586ab7291ac0d506a76321ae8d486ce351804e47469f037c1e44422131881a645b469a34b1a70d2ac1c349a9bc53ae6b5339888d1a4003459290d1068e3431a40d086a03418bf4d4703145b19f8cfaa0160819e8cf329b48a19d6cbf82e339b2f8ce066f733d88d97466b65c19b0cd0667077805c1d64043311990cc287232f19d8cba70da2d196687301832b986c87c6533191950ca2c62327d17e07251b0a81924e78647d0da910c8864372b19049bc64a31fb010c7864c31d1968c7068031bb14cc8c633434c020c6345121018b603c62b8168a60c5062e3139c546da17f5838610c4061f66a94e0c3861b56b8c38c3062230bd180c286135391844812233305c0b8c1860e305ba9583460830393d610205a301e8a0c03271a1b17f8bfa8f747794b4a145f82fb8dd449c5f366917d0be23442f717b420c5eb415995c0805e82f317e8bc86042f11890bc304531ba068bb85db808b3351e05d7198d1949f45d42e98130ba38335031738b9a309e048110b905ca2e391b0b885d82e1c1ad96a8cbb0916f8b7a4742ddb89e0345b82dba0a0b6ab0348fa46ce845b02d79c8caaa3671a916a8b505ac2d39450b485a3929b30c5ec5a02cf8098b3b2062cd8d1c32e1830bc1658b2b25f75d1648b22ced66f85dc2b458c2c51638b121422c3c938b08583a2b98b8b005982bf15f50785b22bd1700af05de2bb18d0ae86ee2b999adca2c382b7927c16056c2b5aabcde456793b8c9dd1c5642b115845c455f37a1574cc70062ad9a5c1385582abb028aa85682a9a36ce3054fb109980a9854b359e83cd8c54764c8080a885482a1150680ea4ba109bf426853bc22aba0a72e732809bfca6650c29914c45d622c29714d0a58536295b048a5053c29314f8a4a0fda20b0b8a4269f082b008a3851e28d82d0a3052228b1540a2a039511144583e52528c14351f21242851425cb6e5e2831415c5c50342a1438a03641101c8609f84fb615b28c1c84f7b0813e09e84fe27993cc62c4efb1713b48644eb20c13a592240b1131396c584e6271d0509c203340cbb2d9c223026d1365d4636826bb3ac6244d3b0d13509a04cfb0713709984cb271e06dd6b41a263b8f898ae0226113209804de25f13c097a603216a2609704b7603abad5be71b19b12c896212a25712b55444ab83e90909504a761da31c84e11c251a2a09404a424f12764184b424d883ecaaca824ba8b8928493d08a19892048f17012609184ba245144891323f501abed22264930c120890233223fc2c08fb63e23dba488f223e23b12108eb8242398be481c470237c0d458446c2358c0c27f62b29084808c8466231e0d88c306901611788ba2b622d11650b846822b8d7429045336d114468044f117b84889b80a22511241560a904b1118888454221b88504043f30e10f48e443b25b8894dda44502f10d886b47176284ec26ea2c21710c085ae3021510c885042703aa84f072222211994884240220f90d457c41c20d109083043820b110082b82b54b8b2c07c410207103547c40b4428abc554408203b0b703290138b1005d62cd74760ff87f83fb39c8b587f36581fb0fd45db0411000fc87e04021f710107da55d2ac8d8c6b43e81f386543183e38540f907c21541ef98807ba4ea1ed89187b03d753584642243d41e9c0507a231d02e84307983cb0250f38792cc958493c07883c3272d8907803bfc089a0d1443bc1dd0f1877228b400a3548343b373b83a07626c33250eb4c4c3ae1d50ea58e03b41d30ed87483ea1d110487404861cf15c073ac458060e650faaef492a47522c3941c99cecc726312a60e387183901c58c88710387b1d0e168d8383723b8c87025472a08cfc31037c1bd86042f43779470de06eb27f571ab4d2103701b70dc86da8ff3149524a7c3681b3b36ca243641b10da86c30721af0d7460035b4520df86b340d93e0d586ab64793d0d445fc34f1050d3641c34b228915069034753a0d486883961a1c925c4725b08d0cf49d263e19d0cf867224b407d8a06683337030cd866322d07c0cb58dc32b0530cb86528d727f0c949ec32310891086420639050c7863a85e18de8106326a7c18aaf062a0f41890c4452c3161870c98618340185d8364422f51410c1860aa6970b0c0499ee1f0129d04e502fba3c0be481a81617b0bf05e82fe1790c085e2667261842413f4181750bb05d02e74380bb85ca17394985705c02dfd0fd93e1582dc16d0b64a0aca616b0b548565030990b44dcc2cf0010b485982cb1490b258526e121d0b145642c616180a507e09a15fa89c83ace7b190ae49f383415b8d3460e4161590ad0562cad0050ab40542ae1550ae85502bc153a0558782a41510b005402e214f0c2053a0f7a158ba053282d402a344da4293b01e0805202941470a5851a0f321c0a25096c801430a2850b615147c1d41fc27f00ee055c0027c13dc15d167657945bafce4c2741399544a8a5291a509b84d8270135bb404d2eb75650997084263a3e09984c025f9179055c9425c12d09d84b027812b0a004a82821299a1f44341c127c87d04424b50dd110490247303886d5a824301d090485024411f093047ac21070d87e8ec237a2708d5c2023382ed12046245a11708e045823a11509404526f73900894432a8e11108860a421f233a85e06421b63908704325071b80856118213a1daa4842020f82c083588c216105a8ec04420792e99cd068204101ac051f670f38107f83fa12e0fd8c303f01f7c1d8b383e81f334507c58ac2000f708203db003230aa7c8441e7a26c8483c81e340307a03c20b20ef07a83b82260ed0a683b206d008887e4841d3a0f07503a262b813b1283981ce0e590f50164980e3072038a04731dc0883801bf805d0150801bb63006f03701c20db990dc6c1b3327947c2c81af85206b781a4ed18f06a83501a708a81a034bc0103206883401b00cfa094cdc19c0cd92ad07381d519aacc29e13c0c9aad832018fb05d1d482418c0c580d83101940c306583081980c106d0302e4f71505f503f4080bdc9ad556145d0905d82e817300d05c48220f00b7a98c08416c0b505e02d2a77384ac2d5feaf757905882c290b3999cacabc15c0ad05782b25431b78dac6bc1540a98d0c2d414f93905402981560a58bc82901471a4059028a80c0a1b23028013f14d04f581816609dbaad22690f48304d826a53d29d85b42cc13009704c825b0ab74d04a428c12a093c98c2801240918830242a5e08f9a4823a65b81e046586c11a08be89e4ae22a089a38644410f731044021a65e0858a1dc80108083045020aa5bd05040686280207f03f6816159b2d94981f00f747a9cd4a380f4079a8501e2a4e07703b4862e7007503a4cec0fa07304081c813807105f81c321b55888201baa5606da0c81b302182a0354d1c0d6069aa0e8940cf30bca0dd4c0cba3dba581900c791bd8e46a00c406180c01800cc05f02f50a606b741a9181700b741702d50840ba05903401627113838bec5dc0ac05502a442ac9d50f029814a0ec051b1601420a301a027700409e04de80489e6dfd15885812b21735d0248122448047c95454c08c045025811009804302b810a89144fc19cc3e42f18a01f80fa46300fca5dd6616203b01d4df670003901c553406fa1701e00db42403501e80d32355059bc48b80636588cd00c005fc0fa8e426005bd0184400b005c02b9c4c69e17d0a901480a230a02784b009a6ce02501254a30420230150088064021019808008001fab9413281001d82b0072a4383d9abe07c03401900c414361781500b4206e0a015d90dd5e90347e009804aaf401194c42e001fb29c9be15c01c00d008003224200b00554568b800900a002002e00700d801803c00502080100de003075800839a001
private def firstByte : Nat := 0x91e3d88a2c3900e781b64052e046d141981f1c060e050f1a048c024043a040b14487837c066e054100d8819ec683a043d162c81d5c059204b7008d8176c416583cf10567211c06ae2c0ae0df8b0746c2a0449005e81dec05da3415009f81824040a2c2d003d81f94740a20b4f2558b18c584204271d0081c24057a2867007e8a0a46006228b0018821ec50f9e49f124c81aec59020459006a81ea405fe04f900b688a64041a22af144f7200c0656053d14128a1cc048a24b6e04e899ec058a049d0084891b4416583bd1408820c4068e055900dd81a3c04f220a9005a882dbd0e1c4c91606717ec03e203f300328b1540622051f00ca8b01448b6041d004681be4502a22e0e074815f403c603a90014891e3e01a056f00e581b44051a046b006c81ee4060a050100bd818c40432288514487205c0662340700cf819e4049e2473005081d1458522c07008b8c044416583c91056720fc06aa2c0af80581a4c451e20ab142981d7c05d204e1114d8181c04063819003481f5c063220b4f41c8193c41c22075122781c0c054e04911a05816d448c2280110508217450f9e0b100e381a94050e285d134781e9c05e604f500b5818a4588e22ab144f71fc4414e052713378197c047e24b6fc0181c844566320d008381714416583bb001d820ac54ea0557163081a1c04ae20971421882dbd0e1c4c116067179458ae03f10021892c4452e051b00c3818f4045e041b00458b004587a22e0f33b8a0f4500e2c7100088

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
  if 4096 ≤ node then (node-4096, rest) else finishCode 13 node rest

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
end OMA.W315FirstRed.Window.Fast.Compressed9

namespace OMA.W315FirstRed.Window.Fast.HuffmanProfile9
open OMA.W315FirstRed.Window.Fast.Compressed9
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def board0 : Board := boot 0x2000000000000000000000000002082000001555500000000000000 [108,110,74]
def board1 : Board := addRed board0 44
def board3 : Board := addRed (addRed board1 61) 52
def board52242 : Board := addRed (putBlue board1 61) 63
def board319654 : Board := addRed (putBlue (putBlue board0 44) 46) 48
def board4 : Board := addRed board3 24
def board12930 : Board := addRed (putBlue (addRed board1 61) 52) 80
def board76787 : Board := addRed (putBlue (putBlue board1 61) 63) 65
def board138549 : Board := addRed (addRed (addRed (putBlue board0 44) 46) 48) 73
def board319655 : Board := addRed board319654 73
def board3322 : Board := addRed (putBlue board3 24) 32
def board17867 : Board := addRed (putBlue (putBlue (addRed board1 61) 52) 80) 84
def board76788 : Board := addRed board76787 73
def board145861 : Board := addRed (putBlue (addRed (addRed (putBlue board0 44) 46) 48) 73) 76
def board175666 : Board := addRed (addRed (putBlue (addRed (putBlue board0 44) 46) 48) 52) 24
def board319656 : Board := addRed board319655 57
def board6355 : Board := addRed (putBlue (putBlue board3 24) 32) 88
def board17868 : Board := addRed board17867 88
def board22292 : Board := addRed (putBlue (putBlue (putBlue (addRed board1 61) 52) 80) 84) 88
def board52617 : Board := addRed (putBlue (addRed board52242 73) 79) 88
def board61480 : Board := addRed (putBlue (putBlue board52242 73) 79) 88
def board93080 : Board := addRed (addRed (putBlue (putBlue (putBlue board1 61) 63) 65) 67) 52
def board140311 : Board := addRed (putBlue board138549 57) 59
def board145862 : Board := addRed board145861 59
def board153811 : Board := addRed (putBlue (putBlue (addRed (addRed (putBlue board0 44) 46) 48) 73) 76) 82
def board175667 : Board := addRed board175666 59
def board190554 : Board := addRed (putBlue (addRed (putBlue (addRed (putBlue board0 44) 46) 48) 52) 24) 36
def board218491 : Board := addRed (addRed (putBlue (putBlue (addRed (putBlue board0 44) 46) 48) 52) 76) 20
def board319657 : Board := addRed board319656 59
def board330394 : Board := addRed (putBlue board319655 57) 59
def board349572 : Board := addRed (addRed (putBlue board319654 73) 76) 59
def board472218 : Board := addRed (addRed (addRed (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 59
def board552797 : Board := addRed (addRed (putBlue (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 59
def board778141 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 54
def board22293 : Board := addRed board22292 67
def board33560 : Board := addRed (putBlue (putBlue (putBlue (putBlue (addRed board1 61) 52) 80) 84) 88) 96
def board57799 : Board := addRed (putBlue (addRed (putBlue board52242 73) 79) 80) 88
def board61481 : Board := addRed board61480 32
def board81551 : Board := addRed (putBlue (putBlue board76787 73) 79) 82
def board99607 : Board := addRed (putBlue (addRed (putBlue (putBlue (putBlue board1 61) 63) 65) 67) 52) 53
def board159743 : Board := addRed (putBlue (putBlue (putBlue (addRed (addRed (putBlue board0 44) 46) 48) 73) 76) 82) 85
def board175668 : Board := addRed board175667 13
def board181692 : Board := addRed (putBlue board175666 59) 61
def board190555 : Board := addRed board190554 32
def board198983 : Board := addRed (putBlue (putBlue (addRed (putBlue (addRed (putBlue board0 44) 46) 48) 52) 24) 36) 42
def board218492 : Board := addRed board218491 57
def board224157 : Board := addRed (putBlue (addRed (putBlue (putBlue (addRed (putBlue board0 44) 46) 48) 52) 76) 20) 24
def board244852 : Board := addRed (addRed (putBlue (putBlue (putBlue (addRed (putBlue board0 44) 46) 48) 52) 76) 80) 20
def board325396 : Board := addRed (putBlue board319656 59) 63
def board334459 : Board := addRed (putBlue (putBlue board319655 57) 59) 63
def board349573 : Board := addRed board349572 82
def board365928 : Board := addRed (putBlue (addRed (putBlue board319654 73) 76) 59) 63
def board395487 : Board := addRed (addRed (putBlue (putBlue board319654 73) 76) 82) 55
def board477189 : Board := addRed (putBlue (addRed (addRed (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 59) 61
def board492325 : Board := addRed (addRed (putBlue (addRed (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 76) 16
def board514411 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 76) 84
def board778142 : Board := addRed board778141 76
def board84579 : Board := addRed (putBlue (putBlue (putBlue board76787 73) 79) 82) 85
def board94690 : Board := addRed (putBlue board93080 32) 88
def board103471 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board1 61) 63) 65) 67) 52) 53) 54
def board121755 : Board := addRed (putBlue (addRed (putBlue (putBlue (putBlue (putBlue board1 61) 63) 65) 67) 69) 54) 55
def board128889 : Board := addRed (addRed (putBlue (putBlue (putBlue (putBlue (putBlue board1 61) 63) 65) 67) 69) 71) 57
def board167507 : Board := addRed (putBlue (putBlue (putBlue (putBlue (addRed (addRed (putBlue board0 44) 46) 48) 73) 76) 82) 85) 88
def board184852 : Board := addRed (putBlue (putBlue board175666 59) 61) 65
def board205194 : Board := addRed (putBlue (putBlue (putBlue (addRed (putBlue (addRed (putBlue board0 44) 46) 48) 52) 24) 36) 42) 54
def board229229 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue (addRed (putBlue board0 44) 46) 48) 52) 76) 20) 24) 28
def board244853 : Board := addRed board244852 59
def board251342 : Board := addRed (putBlue (addRed (putBlue (putBlue (putBlue (addRed (putBlue board0 44) 46) 48) 52) 76) 80) 20) 24
def board271509 : Board := addRed (addRed (putBlue (putBlue (putBlue (putBlue (addRed (putBlue board0 44) 46) 48) 52) 76) 80) 84) 24
def board320199 : Board := addRed (putBlue board319657 33) 34
def board343203 : Board := addRed (putBlue (putBlue (putBlue board319655 57) 59) 63) 65
def board354498 : Board := addRed (putBlue board349572 82) 85
def board365929 : Board := addRed board365928 14
def board375464 : Board := addRed (putBlue (putBlue (addRed (putBlue board319654 73) 76) 59) 63) 65
def board400880 : Board := addRed (putBlue (addRed (putBlue (putBlue board319654 73) 76) 82) 55) 57
def board414092 : Board := addRed (addRed (putBlue (putBlue (putBlue board319654 73) 76) 82) 85) 59
def board430997 : Board := addRed (putBlue (putBlue (putBlue (putBlue board319654 73) 76) 82) 85) 88
def board477190 : Board := addRed board477189 57
def board483550 : Board := addRed (putBlue (putBlue (addRed (addRed (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 59) 61) 65
def board498167 : Board := addRed (putBlue (addRed (putBlue (addRed (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 76) 16) 20
def board514412 : Board := addRed board514411 82
def board552799 : Board := addRed (addRed board552797 16) 24
def board570122 : Board := addRed (putBlue board552797 16) 24
def board597186 : Board := addRed (addRed (putBlue (addRed (putBlue (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 59) 61) 18
def board778143 : Board := addRed board778142 22
def board25111 : Board := addRed (putBlue (putBlue board22292 67) 82) 107
def board38072 : Board := addRed (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (addRed board1 61) 52) 80) 84) 88) 96) 100) 16
def board67323 : Board := addRed (putBlue (putBlue board61480 32) 42) 122
def board87746 : Board := addRed (putBlue (putBlue (putBlue (putBlue board76787 73) 79) 82) 85) 88
def board108234 : Board := addRed (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board1 61) 63) 65) 67) 52) 53) 54) 55
def board125459 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue board1 61) 63) 65) 67) 69) 54) 55) 57
def board128890 : Board := addRed board128889 13
def board160652 : Board := addRed (putBlue board159743 88) 94
def board171329 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue (addRed (addRed (putBlue board0 44) 46) 48) 73) 76) 82) 85) 88) 94
def board212747 : Board := addRed (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (addRed (putBlue board0 44) 46) 48) 52) 24) 36) 42) 54) 84
def board233482 : Board := addRed (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (addRed (putBlue board0 44) 46) 48) 52) 76) 20) 24) 28) 32
def board256515 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (addRed (putBlue board0 44) 46) 48) 52) 76) 80) 20) 24) 28
def board274512 : Board := addRed (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (addRed (putBlue board0 44) 46) 48) 52) 76) 80) 84) 24) 28
def board284723 : Board := addRed (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (addRed (putBlue board0 44) 46) 48) 52) 76) 80) 84) 88) 28
def board336122 : Board := addRed (putBlue board334459 82) 88
def board354499 : Board := addRed board354498 7
def board368723 : Board := addRed (putBlue board365928 14) 26
def board380597 : Board := addRed (putBlue (putBlue (putBlue (addRed (putBlue board319654 73) 76) 59) 63) 65) 67
def board406158 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue board319654 73) 76) 82) 55) 57) 59
def board414093 : Board := addRed board414092 52
def board419408 : Board := addRed (putBlue (addRed (putBlue (putBlue (putBlue board319654 73) 76) 82) 85) 59) 65
def board430998 : Board := addRed board430997 43
def board461270 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue board319654 73) 76) 82) 85) 88) 94
def board486435 : Board := addRed (putBlue (putBlue (putBlue (addRed (addRed (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 59) 61) 65) 67
def board502290 : Board := addRed (putBlue (putBlue (addRed (putBlue (addRed (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 76) 16) 20) 28
def board519369 : Board := addRed (addRed (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 76) 84) 88) 28
def board556260 : Board := addRed (putBlue (addRed board552797 16) 24) 32
def board581490 : Board := addRed (putBlue (putBlue board552797 16) 24) 32
def board597187 : Board := addRed board597186 32
def board614690 : Board := addRed (putBlue (addRed (putBlue (addRed (putBlue (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 59) 61) 18) 22
def board667837 : Board := addRed (addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 59) 61) 65) 14
def board727787 : Board := addRed (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 59) 61) 65) 67
def board788914 : Board := addRed (addRed (putBlue board778141 76) 88) 24
def board817805 : Board := addRed (putBlue (putBlue board778141 76) 88) 100
def board28183 : Board := addRed (putBlue (putBlue (putBlue board22292 67) 82) 107) 117
def board35761 : Board := addRed (putBlue (putBlue board33560 46) 94) 100
def board42958 : Board := addRed (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (addRed board1 61) 52) 80) 84) 88) 96) 100) 16) 24
def board69620 : Board := addRed (putBlue (putBlue (putBlue board61480 32) 42) 122) 152
def board111810 : Board := addRed (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board1 61) 63) 65) 67) 52) 53) 54) 55) 57
def board132271 : Board := addRed (putBlue board128889 13) 22
def board216111 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (addRed (putBlue board0 44) 46) 48) 52) 24) 36) 42) 54) 84) 90
def board239744 : Board := addRed (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (addRed (putBlue board0 44) 46) 48) 52) 76) 20) 24) 28) 32) 36
def board261588 : Board := addRed (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (addRed (putBlue board0 44) 46) 48) 52) 76) 80) 20) 24) 28) 32
def board277762 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (addRed (putBlue board0 44) 46) 48) 52) 76) 80) 84) 24) 28) 32
def board293273 : Board := addRed (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (addRed (putBlue board0 44) 46) 48) 52) 76) 80) 84) 88) 28) 32
def board315018 : Board := addRed (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (putBlue (addRed (putBlue board0 44) 46) 48) 52) 76) 80) 84) 88) 96) 36
def board386151 : Board := addRed (putBlue (putBlue (putBlue (putBlue (addRed (putBlue board319654 73) 76) 59) 63) 65) 67) 69
def board410816 : Board := addRed (putBlue (putBlue (putBlue (addRed (putBlue (putBlue board319654 73) 76) 82) 55) 57) 59) 63
def board419409 : Board := addRed board419408 52
def board426251 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board319654 73) 76) 82) 85) 59) 65) 67
def board438380 : Board := addRed (putBlue board430997 43) 49
def board505787 : Board := addRed (putBlue (putBlue (putBlue (addRed (putBlue (addRed (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 76) 16) 20) 28) 32
def board529643 : Board := addRed (putBlue (addRed (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 76) 84) 88) 28) 32
def board571841 : Board := addRed (putBlue board570122 76) 82
def board581491 : Board := addRed board581490 51
def board587766 : Board := addRed (putBlue (putBlue (putBlue board552797 16) 24) 32) 88
def board604258 : Board := addRed (putBlue board597186 32) 88
def board625169 : Board := addRed (putBlue (putBlue (addRed (putBlue (addRed (putBlue (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 59) 61) 18) 22) 26
def board667838 : Board := addRed board667837 43
def board677335 : Board := addRed (putBlue (addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 59) 61) 65) 14) 18
def board727788 : Board := addRed board727787 32
def board792041 : Board := addRed (putBlue (addRed (putBlue board778141 76) 88) 24) 28
def board45686 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (addRed board1 61) 52) 80) 84) 88) 96) 100) 16) 24) 32
def board208133 : Board := addRed (putBlue (putBlue board205194 8) 16) 32
def board235077 : Board := addRed (putBlue board233482 55) 57
def board267777 : Board := addRed (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (addRed (putBlue board0 44) 46) 48) 52) 76) 80) 20) 24) 28) 32) 36
def board286849 : Board := addRed (putBlue board284723 59) 61
def board305335 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (addRed (putBlue board0 44) 46) 48) 52) 76) 80) 84) 88) 28) 32) 36
def board397738 : Board := addRed (putBlue (putBlue (putBlue board395487 59) 63) 67) 69
def board438381 : Board := addRed board438380 15
def board461272 : Board := addRed (addRed board461270 49) 59
def board510995 : Board := addRed (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (addRed (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 76) 16) 20) 28) 32) 36
def board541038 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 76) 84) 88) 28) 32) 36
def board548389 : Board := addRed (addRed (addRed (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 76) 84) 88) 96) 36) 94
def board561524 : Board := addRed (putBlue (putBlue (putBlue (addRed board552797 16) 24) 32) 104) 120
def board593292 : Board := addRed (putBlue (putBlue (putBlue (putBlue board552797 16) 24) 32) 88) 104
def board606817 : Board := addRed (putBlue (putBlue board597186 32) 88) 120
def board625170 : Board := addRed board625169 8
def board645265 : Board := addRed (putBlue (putBlue (putBlue (addRed (putBlue (addRed (putBlue (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 59) 61) 18) 22) 26) 34
def board677336 : Board := addRed board677335 51
def board690444 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 59) 61) 65) 14) 18) 26
def board727789 : Board := addRed board727788 51
def board764388 : Board := addRed (addRed (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 59) 61) 65) 67) 69) 54
def board792042 : Board := addRed board792041 152
def board104757 : Board := addRed (putBlue (addRed (putBlue board103471 46) 88) 32) 42
def board258383 : Board := addRed (putBlue (putBlue board256515 53) 55) 57
def board289025 : Board := addRed (putBlue (putBlue board284723 59) 61) 63
def board295351 : Board := addRed (putBlue board293273 59) 61
def board305336 : Board := addRed board305335 12
def board387007 : Board := addRed (putBlue board386151 54) 55
def board450505 : Board := addRed (putBlue (putBlue (putBlue board430997 43) 49) 52) 55
def board466755 : Board := addRed (putBlue (putBlue board461270 49) 52) 55
def board523435 : Board := addRed (putBlue (putBlue board519369 22) 32) 42
def board530915 : Board := addRed (putBlue board529643 59) 61
def board541039 : Board := addRed board541038 42
def board550727 : Board := addRed (putBlue (addRed (addRed (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 76) 84) 88) 96) 36) 94) 100
def board563689 : Board := addRed (putBlue (putBlue (putBlue (putBlue (addRed board552797 16) 24) 32) 104) 120) 128
def board609374 : Board := addRed (putBlue (putBlue (putBlue board597186 32) 88) 120) 128
def board625171 : Board := addRed board625170 24
def board645266 : Board := addRed board645265 24
def board651046 : Board := addRed (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (addRed (putBlue (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 59) 61) 18) 22) 26) 34) 42
def board681449 : Board := addRed (putBlue board677335 51) 71
def board690445 : Board := addRed board690444 8
def board713199 : Board := addRed (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 59) 61) 65) 14) 18) 26) 34
def board740018 : Board := addRed (addRed (putBlue board727787 32) 88) 29
def board767059 : Board := addRed (putBlue (addRed (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 59) 61) 65) 67) 69) 54) 55
def board771905 : Board := addRed (addRed (putBlue (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 59) 61) 65) 67) 69) 71) 57
def board786482 : Board := addRed (putBlue (putBlue (putBlue (putBlue board778142 22) 102) 122) 132) 152
def board808882 : Board := addRed (putBlue (putBlue (putBlue (addRed (putBlue board778141 76) 88) 24) 28) 32) 36
def board46766 : Board := addRed (putBlue board45686 128) 136
def board298542 : Board := addRed (putBlue (putBlue board293273 59) 61) 63
def board387008 : Board := addRed board387007 14
def board442988 : Board := addRed (putBlue (putBlue board438380 15) 29) 36
def board450506 : Board := addRed board450505 12
def board455166 : Board := addRed (putBlue (putBlue (putBlue (putBlue board430997 43) 49) 52) 55) 67
def board534702 : Board := addRed (putBlue (putBlue board529643 59) 61) 63
def board567420 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue (addRed board552797 16) 24) 32) 104) 120) 128) 136
def board627570 : Board := addRed (putBlue board625170 24) 36
def board636500 : Board := addRed (putBlue (putBlue board625169 8) 16) 24
def board658583 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (addRed (putBlue (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 59) 61) 18) 22) 26) 34) 42) 54
def board699928 : Board := addRed (putBlue board690444 8) 16
def board719296 : Board := addRed (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 59) 61) 65) 14) 18) 26) 34) 42
def board734435 : Board := addRed (putBlue (putBlue board727788 51) 76) 86
def board743695 : Board := addRed (putBlue (addRed (putBlue board727787 32) 88) 29) 35
def board754390 : Board := addRed (putBlue (putBlue (putBlue board727787 32) 88) 104) 120
def board771906 : Board := addRed board771905 26
def board799748 : Board := addRed (putBlue (addRed (putBlue (putBlue (addRed (putBlue board778141 76) 88) 24) 28) 32) 42) 152
def board808883 : Board := addRed board808882 22
def board114736 : Board := addRed (putBlue (putBlue (putBlue board111810 48) 80) 84) 88
def board622580 : Board := addRed (putBlue (putBlue (putBlue (putBlue board614690 73) 76) 79) 85) 88
def board639795 : Board := addRed (putBlue (putBlue (putBlue board625169 8) 16) 24) 32
def board652565 : Board := addRed (putBlue board651046 29) 35
def board685764 : Board := addRed (putBlue (putBlue (putBlue board677335 51) 71) 76) 101
def board691407 : Board := addRed (putBlue board690445 16) 24
def board704075 : Board := addRed (putBlue (putBlue board690444 8) 16) 24
def board724097 : Board := addRed (putBlue (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (addRed (putBlue (putBlue (putBlue (putBlue board0 44) 46) 48) 50) 52) 59) 61) 65) 14) 18) 26) 34) 42) 54
def board730116 : Board := addRed (putBlue (putBlue board727789 14) 18) 22
def board748212 : Board := addRed (putBlue (putBlue (addRed (putBlue board727787 32) 88) 29) 35) 41
def board803200 : Board := addRed (putBlue (putBlue (addRed (putBlue (putBlue (addRed (putBlue board778141 76) 88) 24) 28) 32) 42) 152) 172
def board812690 : Board := addRed (putBlue board808882 22) 42
def board806009 : Board := addRed (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (addRed (putBlue board778141 76) 88) 24) 28) 32) 42) 152) 172) 182
def board662327 : Board := addRed (putBlue (putBlue board658583 24) 28) 32
def board759211 : Board := addRed (putBlue (addRed (putBlue (putBlue (putBlue (putBlue board727787 32) 88) 104) 120) 128) 8) 16
def board761957 : Board := addRed (addRed (putBlue (putBlue (putBlue (putBlue (putBlue board727787 32) 88) 104) 120) 128) 136) 16
def board458874 : Board := addRed (putBlue (putBlue (putBlue board455166 32) 42) 122) 152
def board665560 : Board := addRed (putBlue (putBlue (putBlue board658583 24) 28) 32) 36
def board620392 : Board := addRed (putBlue (putBlue (putBlue (putBlue (addRed (putBlue (putBlue (putBlue board614690 73) 76) 79) 85) 88) 94) 124) 130) 136

end OMA.W315FirstRed.Window.Fast.HuffmanProfile9
