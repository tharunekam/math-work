import FleetHelpers.LinkCertificate

namespace FleetHelpers.LinkCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure Relabel where
  link : Nat
  target : Nat
  permutation : List Nat

structure Stage where
  vertices : Nat
  base : Nat
  need : Nat
  model : LinkCase
  maps : List Relabel

inductive CaseID where
  | c0
  | c1
  | c2
  | c3
  | c4
  | c5
  | c6
  | c7
  | c8
  | c9
  | c10
  | c11
  | c12
deriving DecidableEq, Repr

def stage : CaseID → Stage
  | .c0 => ⟨6,261091,9,
    ⟨15,6,[[0,1,5],[0,2,6],[1,3,10],[1,4,11],[2,3,12],[2,4,13],[3,4,14],[5,7,10],[5,8,11],[6,7,12],[6,8,13],[7,8,14],[9,10,12],[9,11,13]],[1022,3997,4057,4060,13211,13241,13242,15481,15751,15769,18294,19182,21366,21878,23221,23371,25326,26323,26413,26862,31846,31849,31857,31879,32007]⟩,
    [⟨1022,268402627,[0,1,2,3,4,5,6]⟩,⟨3997,1876655827,[0,1,2,3,4,5,6]⟩,⟨4057,1876655827,[1,0,2,3,4,5,6]⟩,⟨4060,1878752963,[0,1,2,3,4,5,6]⟩,⟨13211,1876655827,[0,1,3,2,4,5,6]⟩,⟨13241,1876655827,[1,0,3,2,4,5,6]⟩,⟨13242,1878752963,[0,1,3,2,4,5,6]⟩,⟨15481,1878752963,[3,2,4,5,0,1,6]⟩,⟨15751,1878752963,[2,3,4,5,0,1,6]⟩,⟨15769,268402627,[2,3,4,5,0,1,6]⟩,⟨18294,1876655827,[4,5,0,1,3,2,6]⟩,⟨19182,1876655827,[4,5,0,1,2,3,6]⟩,⟨21366,1876655827,[4,5,1,0,3,2,6]⟩,⟨21878,1878752963,[4,5,0,1,3,2,6]⟩,⟨23221,22798098131,[0,1,2,3,4,5,6]⟩,⟨23371,22798098131,[0,1,3,2,5,4,6]⟩,⟨25326,1876655827,[4,5,1,0,2,3,6]⟩,⟨26323,22798098131,[0,1,3,2,4,5,6]⟩,⟨26413,22798098131,[0,1,2,3,5,4,6]⟩,⟨26862,1878752963,[4,5,0,1,2,3,6]⟩,⟨31846,268402627,[4,5,0,1,2,3,6]⟩,⟨31849,1876655827,[3,2,4,5,0,1,6]⟩,⟨31857,1876655827,[3,2,4,5,1,0,6]⟩,⟨31879,1876655827,[2,3,4,5,0,1,6]⟩,⟨32007,1876655827,[2,3,4,5,1,0,6]⟩]⟩
  | .c1 => ⟨7,268402627,13,
    ⟨21,8,[[0,1,6],[0,2,7],[1,3,12],[1,4,13],[1,5,14],[2,3,15],[2,4,16],[2,5,17],[3,4,18],[3,5,19],[4,5,20],[6,8,12],[6,9,13],[6,10,14],[7,8,15],[7,9,16],[7,10,17],[8,9,18],[8,10,19],[9,10,20],[11,12,15],[11,13,16],[11,14,17]],[259897,1044721,1046023,1046065,1569001,1570055,1570089,1831129,1831687,1831705,1946854,2020054,2056654,2093254,2093257,2093265,2093281,2093319,2093575,2094087]⟩,
    [⟨259897,3716898485156771,[0,1,2,3,4,5,6,7]⟩,⟨1044721,30738440985099171,[0,1,2,3,4,5,6,7]⟩,⟨1046023,30738440985099171,[1,0,2,3,4,5,6,7]⟩,⟨1046065,30738491954281379,[0,1,2,3,4,5,6,7]⟩,⟨1569001,30738440985099171,[0,1,2,3,5,4,6,7]⟩,⟨1570055,30738440985099171,[1,0,2,3,5,4,6,7]⟩,⟨1570089,30738491954281379,[0,1,2,3,5,4,6,7]⟩,⟨1831129,30738440985099171,[0,1,2,3,5,6,4,7]⟩,⟨1831687,30738440985099171,[1,0,2,3,5,6,4,7]⟩,⟨1831705,30738491954281379,[0,1,2,3,5,6,4,7]⟩,⟨1946854,30738491954281379,[5,6,0,1,2,3,7,4]⟩,⟨2020054,30738491954281379,[5,6,0,1,2,7,3,4]⟩,⟨2056654,30738491954281379,[5,6,0,1,7,2,3,4]⟩,⟨2093254,3716898485156771,[4,5,0,1,2,3,7,6]⟩,⟨2093257,66767238002621347,[0,1,2,3,4,5,6,7]⟩,⟨2093265,66767238002621347,[0,1,2,3,5,4,6,7]⟩,⟨2093281,66767238002621347,[0,1,2,3,5,6,4,7]⟩,⟨2093319,66767238002621347,[1,0,2,3,4,5,6,7]⟩,⟨2093575,66767238002621347,[1,0,2,3,5,4,6,7]⟩,⟨2094087,66767238002621347,[1,0,2,3,5,6,4,7]⟩]⟩
  | .c2 => ⟨7,1876655827,13,
    ⟨21,8,[[0,1,6],[0,2,7],[0,5,10],[1,3,12],[1,4,13],[2,3,15],[2,4,16],[2,5,17],[3,4,18],[3,5,19],[4,5,20],[6,8,12],[6,9,13],[7,8,15],[7,9,16],[8,9,18],[8,10,19],[9,10,20],[11,12,15],[11,13,16],[11,14,17],[12,14,19],[13,14,20]],[839414,1396206,1815769,1946854,1952998,2077894,2077897,2077905,2077922]⟩,
    [⟨839414,27350347158519187,[0,1,2,3,4,5,6,7]⟩,⟨1396206,27350347158519187,[0,1,2,3,5,4,6,7]⟩,⟨1815769,57735883567118771,[0,1,2,3,4,5,6,7]⟩,⟨1946854,66767238002621347,[4,5,1,0,2,3,7,6]⟩,⟨1952998,57735883567118771,[0,7,1,4,3,6,5,2]⟩,⟨2077894,30738440985099171,[5,4,1,0,2,3,7,6]⟩,⟨2077897,27350347158519187,[3,2,5,4,0,1,7,6]⟩,⟨2077905,27350347158519187,[3,2,5,4,1,0,7,6]⟩,⟨2077922,30738440985099171,[5,4,1,7,2,3,0,6]⟩]⟩
  | .c3 => ⟨7,1878752963,13,
    ⟨21,8,[[0,1,6],[0,2,7],[1,3,12],[1,4,13],[2,3,15],[2,4,16],[2,5,17],[3,4,18],[3,5,19],[4,5,20],[6,8,12],[6,9,13],[7,8,15],[7,9,16],[7,10,17],[8,9,18],[8,10,19],[9,10,20],[11,12,15],[11,13,16],[11,14,17],[12,14,19],[13,14,20]],[259897,839414,1396206,1946854,1952998]⟩,
    [⟨259897,30738491954281379,[0,1,7,2,5,6,4,3]⟩,⟨839414,57735883567118771,[4,5,1,0,3,2,7,6]⟩,⟨1396206,57735883567118771,[4,5,1,0,2,3,7,6]⟩,⟨1946854,30738440985099171,[5,6,1,0,2,3,7,4]⟩,⟨1952998,27350347158519187,[3,6,2,0,4,7,1,5]⟩]⟩
  | .c4 => ⟨7,22798098131,13,
    ⟨21,8,[[0,1,6],[0,2,7],[0,5,10],[1,3,12],[1,4,13],[2,3,15],[2,4,16],[2,5,17],[3,4,18],[4,5,20],[6,8,12],[6,9,13],[6,10,14],[7,8,15],[7,9,16],[8,9,18],[8,10,19],[11,12,15],[11,13,16],[11,14,17],[13,14,20],[15,17,19],[18,19,20]],[]⟩,
    []⟩
  | .c5 => ⟨8,3716898485156771,18,
    ⟨28,10,[[0,1,7],[0,2,8],[0,6,12],[1,3,14],[1,4,15],[1,5,16],[2,3,18],[2,4,19],[2,5,20],[3,4,22],[3,5,23],[3,6,24],[4,5,25],[4,6,26],[5,6,27],[7,9,14],[7,10,15],[7,11,16],[8,9,18],[8,10,19],[8,11,20],[9,10,22],[9,11,23],[9,12,24],[10,11,25],[10,12,26],[11,12,27],[13,14,18],[13,15,19],[13,16,20],[14,17,24],[15,17,26],[16,17,27],[18,21,24],[19,21,26],[20,21,27]],[266195398]⟩,
    [⟨266195398,17916298368533164046874403,[0,1,2,3,4,5,6,7,8]⟩]⟩
  | .c6 => ⟨8,30738440985099171,18,
    ⟨28,10,[[0,1,7],[0,2,8],[0,6,12],[1,3,14],[1,4,15],[1,5,16],[2,3,18],[2,4,19],[2,5,20],[3,4,22],[3,5,23],[4,5,25],[4,6,26],[5,6,27],[7,9,14],[7,10,15],[7,11,16],[7,12,17],[8,9,18],[8,10,19],[8,11,20],[8,12,21],[9,10,22],[9,11,23],[10,11,25],[13,14,18],[13,15,19],[13,16,20],[14,17,24],[15,17,26],[16,17,27],[18,21,24],[19,21,26],[20,21,27],[22,24,26],[23,24,27]],[]⟩,
    []⟩
  | .c7 => ⟨8,30738491954281379,18,
    ⟨28,10,[[0,1,7],[0,2,8],[0,6,12],[1,3,14],[1,4,15],[1,5,16],[2,3,18],[2,4,19],[2,5,20],[3,4,22],[3,5,23],[4,5,25],[4,6,26],[5,6,27],[7,9,14],[7,10,15],[7,11,16],[8,9,18],[8,10,19],[8,11,20],[9,10,22],[9,11,23],[10,11,25],[10,12,26],[11,12,27],[13,14,18],[13,15,19],[13,16,20],[14,17,24],[15,17,26],[16,17,27],[18,21,24],[19,21,26],[20,21,27],[22,24,26],[23,24,27]],[66819022]⟩,
    [⟨66819022,3607389430744597176186659,[0,1,2,3,4,5,6,7,8]⟩]⟩
  | .c8 => ⟨8,66767238002621347,18,
    ⟨28,10,[[0,1,7],[0,2,8],[0,6,12],[1,3,14],[1,4,15],[1,5,16],[2,3,18],[2,4,19],[2,5,20],[3,4,22],[3,5,23],[3,6,24],[4,5,25],[7,9,14],[7,10,15],[7,11,16],[7,12,17],[8,9,18],[8,10,19],[8,11,20],[8,12,21],[9,10,22],[9,11,23],[10,11,25],[13,14,18],[13,15,19],[13,16,20],[14,17,24],[15,17,26],[16,17,27],[18,21,24],[19,21,26],[20,21,27],[22,24,26],[23,24,27],[25,26,27]],[]⟩,
    []⟩
  | .c9 => ⟨8,27350347158519187,18,
    ⟨28,10,[[0,1,7],[0,2,8],[0,5,11],[1,3,14],[1,4,15],[1,6,17],[2,3,18],[2,4,19],[2,5,20],[2,6,21],[3,4,22],[3,5,23],[4,5,25],[4,6,26],[5,6,27],[7,9,14],[7,10,15],[7,12,17],[8,9,18],[8,10,19],[8,12,21],[9,10,22],[9,11,23],[10,11,25],[10,12,26],[11,12,27],[13,14,18],[13,15,19],[13,16,20],[13,17,21],[14,16,23],[15,16,25],[16,17,27],[18,21,24],[22,24,26],[23,24,27]],[251578825]⟩,
    [⟨251578825,3607389430744597176186659,[2,4,7,0,5,8,1,6,3]⟩]⟩
  | .c10 => ⟨8,57735883567118771,18,
    ⟨28,10,[[0,1,7],[0,2,8],[0,5,11],[0,6,12],[1,3,14],[1,4,15],[2,3,18],[2,4,19],[2,5,20],[3,4,22],[3,5,23],[3,6,24],[4,5,25],[4,6,26],[7,9,14],[7,10,15],[7,12,17],[8,9,18],[8,10,19],[8,12,21],[9,10,22],[9,11,23],[10,11,25],[11,12,27],[13,14,18],[13,15,19],[13,16,20],[14,16,23],[14,17,24],[15,16,25],[15,17,26],[18,21,24],[19,21,26],[20,21,27],[23,24,27],[25,26,27]],[]⟩,
    []⟩
  | .c11 => ⟨9,17916298368533164046874403,22,
    ⟨36,14,[[0,1,8],[0,2,9],[0,6,13],[1,3,16],[1,4,17],[1,5,18],[1,7,20],[2,3,21],[2,4,22],[2,5,23],[2,7,25],[3,4,26],[3,5,27],[3,6,28],[4,5,30],[4,6,31],[5,6,33],[6,7,35],[8,10,16],[8,11,17],[8,12,18],[8,14,20],[9,10,21],[9,11,22],[9,12,23],[9,14,25],[10,11,26],[10,12,27],[10,13,28],[11,12,30],[11,13,31],[12,13,33],[13,14,35],[15,16,21],[15,17,22],[15,18,23],[16,19,28],[16,20,29],[17,19,31],[17,20,32],[18,19,33],[18,20,34],[21,24,28],[21,25,29],[22,24,31],[22,25,32],[23,24,33],[23,25,34],[26,29,32],[27,29,34],[28,29,35],[30,32,34],[31,32,35],[33,34,35]],[]⟩,
    []⟩
  | .c12 => ⟨9,3607389430744597176186659,22,
    ⟨36,14,[[0,1,8],[0,2,9],[0,6,13],[1,3,16],[1,4,17],[1,5,18],[1,7,20],[2,3,21],[2,4,22],[2,5,23],[2,7,25],[3,4,26],[3,5,27],[3,7,29],[4,5,30],[4,6,31],[5,6,33],[6,7,35],[8,10,16],[8,11,17],[8,12,18],[8,14,20],[9,10,21],[9,11,22],[9,12,23],[9,14,25],[10,11,26],[10,12,27],[10,14,29],[11,12,30],[11,13,31],[12,13,33],[13,14,35],[15,16,21],[15,17,22],[15,18,23],[16,19,28],[17,19,31],[17,20,32],[18,19,33],[18,20,34],[19,20,35],[21,24,28],[22,24,31],[22,25,32],[23,24,33],[23,25,34],[24,25,35],[26,28,31],[26,29,32],[27,28,33],[27,29,34],[28,29,35],[30,32,34]],[]⟩,
    []⟩

private def weights : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, w => (w % 256, (w / 256) % 256) :: weights n (w / 65536)

namespace Case0
private def p0 := Certificate.leaf (weights 16 1035380468056852138203600231595752618404153633560324277703975093236731544320)
private def p1 := Certificate.leaf (weights 15 36503891202034441493748648658345679464856883652626638989517361571235072)
private def p2 := Certificate.split 4 p0 p1
private def p3 := Certificate.leaf (weights 15 50307381436849784280427041767564191012657972184345854931772769908622336)
private def p4 := Certificate.leaf (weights 15 22727364216068606708779352504637110814582065916562327038706863663284992)
private def p5 := Certificate.leaf (weights 15 22727364216068608048992430544375819819495189224353973384742014648648448)
private def p6 := Certificate.split 10 p4 p5
private def p7 := Certificate.split 11 p3 p6
private def p8 := Certificate.split 12 p2 p7
private def p9 := Certificate.leaf (weights 16 1037147422972524422223169017564729599560765190664402700576741860692621067008)
private def p10 := Certificate.leaf (weights 16 2394092789687155638809288326762403558656475926119117116858689573484301976832)
private def p11 := Certificate.split 4 p9 p10
private def p12 := Certificate.leaf (weights 16 1035380656788408885780595582770575308380339956015265596401921001088551551488)
private def p13 := Certificate.split 12 p11 p12
private def p14 := Certificate.leaf (weights 15 29629214229640003576132102032549376088844669557294655501853590422619392)
private def p15 := Certificate.leaf (weights 15 22727467469822449041754774370302926736618263095532030713799522086093568)
private def p16 := Certificate.split 5 p14 p15
private def p17 := Certificate.leaf (weights 14 241069964239442379682385309088769091803983851876531919186137514496)
private def p18 := Certificate.split 12 p16 p17
private def p19 := Certificate.split 11 p13 p18
private def p20 := Certificate.split 14 p8 p19
private def p21 := Certificate.leaf (weights 16 1938239587768357699791367448130558223547114950936012772094129633614459111168)
private def p22 := Certificate.leaf (weights 15 50280638695390537580907478959345998721668135686096457432965602642822912)
private def p23 := Certificate.split 12 p21 p22
private def p24 := Certificate.leaf (weights 13 3672133920402240275300156323943444139163403276578079222334464)
private def p25 := Certificate.leaf (weights 16 4201605159735174212091773974794339863478210094753109677029792218429595387392)
private def p26 := Certificate.leaf (weights 15 29602359185489045501052395556841483761399553200826893411269198101939200)
private def p27 := Certificate.split 11 p25 p26
private def p28 := Certificate.split 12 p24 p27
private def p29 := Certificate.split 14 p23 p28
private def p30 := Certificate.split 13 p20 p29
private def p31 := Certificate.leaf (weights 13 3672133154483312772935866936860922618295180722280782723351296)
private def p32 := Certificate.leaf (weights 15 29602361239118202113026353767498446613477751228134485796793502834688768)
private def p33 := Certificate.leaf (weights 15 22700509580086187251668902509808313759712386200627111492732154070237952)
private def p34 := Certificate.split 9 p32 p33
private def p35 := Certificate.split 4 p31 p34
private def p36 := Certificate.leaf (weights 14 661910943540968778565072431459477260466611553470069336295138724096)
private def p37 := Certificate.leaf (weights 15 36504212899832506577058385268611616794144721286707558674150342051037696)
private def p38 := Certificate.leaf (weights 11 856446962010286169635671444561518836294670270661120)
private def p39 := Certificate.split 3 p37 p38
private def p40 := Certificate.split 4 p36 p39
private def p41 := Certificate.split 8 p35 p40
private def p42 := Certificate.leaf (weights 16 5104457215825464365697555011630574086233467153407052317273929841045275805184)
private def p43 := Certificate.leaf (weights 14 346793632047329845979155680250163465664320233868713948396013093376)
private def p44 := Certificate.leaf (weights 14 346792037688296734155257343833275642217184734678586938769574855424)
private def p45 := Certificate.split 12 p43 p44
private def p46 := Certificate.leaf (weights 15 15798655865717642671022704811186792497503898826019413684788973201850880)
private def p47 := Certificate.split 14 p45 p46
private def p48 := Certificate.split 11 p42 p47
private def p49 := Certificate.leaf (weights 15 50253574259196602488625819798607103739723849390602173709603823486568192)
private def p50 := Certificate.split 9 p48 p49
private def p51 := Certificate.split 13 p41 p50
private def p52 := Certificate.split 7 p30 p51
private def cx52 : List Row := (stage .c0).model.input
private def cx51 : List Row := ((splitRow 7).flip :: cx52)
private def cx50 : List Row := ((splitRow 13).flip :: cx51)
private def cx49 : List Row := ((splitRow 9).flip :: cx50)
private def cx48 : List Row := (splitRow 9 :: cx50)
private def cx47 : List Row := ((splitRow 11).flip :: cx48)
private def cx46 : List Row := ((splitRow 14).flip :: cx47)
private def cx45 : List Row := (splitRow 14 :: cx47)
private def cx44 : List Row := ((splitRow 12).flip :: cx45)
private def cx43 : List Row := (splitRow 12 :: cx45)
private def cx42 : List Row := (splitRow 11 :: cx48)
private def cx41 : List Row := (splitRow 13 :: cx51)
private def cx40 : List Row := ((splitRow 8).flip :: cx41)
private def cx39 : List Row := ((splitRow 4).flip :: cx40)
private def cx38 : List Row := ((splitRow 3).flip :: cx39)
private def cx37 : List Row := (splitRow 3 :: cx39)
private def cx36 : List Row := (splitRow 4 :: cx40)
private def cx35 : List Row := (splitRow 8 :: cx41)
private def cx34 : List Row := ((splitRow 4).flip :: cx35)
private def cx33 : List Row := ((splitRow 9).flip :: cx34)
private def cx32 : List Row := (splitRow 9 :: cx34)
private def cx31 : List Row := (splitRow 4 :: cx35)
private def cx30 : List Row := (splitRow 7 :: cx52)
private def cx29 : List Row := ((splitRow 13).flip :: cx30)
private def cx28 : List Row := ((splitRow 14).flip :: cx29)
private def cx27 : List Row := ((splitRow 12).flip :: cx28)
private def cx26 : List Row := ((splitRow 11).flip :: cx27)
private def cx25 : List Row := (splitRow 11 :: cx27)
private def cx24 : List Row := (splitRow 12 :: cx28)
private def cx23 : List Row := (splitRow 14 :: cx29)
private def cx22 : List Row := ((splitRow 12).flip :: cx23)
private def cx21 : List Row := (splitRow 12 :: cx23)
private def cx20 : List Row := (splitRow 13 :: cx30)
private def cx19 : List Row := ((splitRow 14).flip :: cx20)
private def cx18 : List Row := ((splitRow 11).flip :: cx19)
private def cx17 : List Row := ((splitRow 12).flip :: cx18)
private def cx16 : List Row := (splitRow 12 :: cx18)
private def cx15 : List Row := ((splitRow 5).flip :: cx16)
private def cx14 : List Row := (splitRow 5 :: cx16)
private def cx13 : List Row := (splitRow 11 :: cx19)
private def cx12 : List Row := ((splitRow 12).flip :: cx13)
private def cx11 : List Row := (splitRow 12 :: cx13)
private def cx10 : List Row := ((splitRow 4).flip :: cx11)
private def cx9 : List Row := (splitRow 4 :: cx11)
private def cx8 : List Row := (splitRow 14 :: cx20)
private def cx7 : List Row := ((splitRow 12).flip :: cx8)
private def cx6 : List Row := ((splitRow 11).flip :: cx7)
private def cx5 : List Row := ((splitRow 10).flip :: cx6)
private def cx4 : List Row := (splitRow 10 :: cx6)
private def cx3 : List Row := (splitRow 11 :: cx7)
private def cx2 : List Row := (splitRow 12 :: cx8)
private def cx1 : List Row := ((splitRow 4).flip :: cx2)
private def cx0 : List Row := (splitRow 4 :: cx2)
private theorem v0 : check cx0 p0 = true := by decide +kernel
private theorem v1 : check cx1 p1 = true := by decide +kernel
private theorem v2 : check cx2 p2 = true := Bool.and_eq_true_iff.mpr ⟨v0,v1⟩
private theorem v3 : check cx3 p3 = true := by decide +kernel
private theorem v4 : check cx4 p4 = true := by decide +kernel
private theorem v5 : check cx5 p5 = true := by decide +kernel
private theorem v6 : check cx6 p6 = true := Bool.and_eq_true_iff.mpr ⟨v4,v5⟩
private theorem v7 : check cx7 p7 = true := Bool.and_eq_true_iff.mpr ⟨v3,v6⟩
private theorem v8 : check cx8 p8 = true := Bool.and_eq_true_iff.mpr ⟨v2,v7⟩
private theorem v9 : check cx9 p9 = true := by decide +kernel
private theorem v10 : check cx10 p10 = true := by decide +kernel
private theorem v11 : check cx11 p11 = true := Bool.and_eq_true_iff.mpr ⟨v9,v10⟩
private theorem v12 : check cx12 p12 = true := by decide +kernel
private theorem v13 : check cx13 p13 = true := Bool.and_eq_true_iff.mpr ⟨v11,v12⟩
private theorem v14 : check cx14 p14 = true := by decide +kernel
private theorem v15 : check cx15 p15 = true := by decide +kernel
private theorem v16 : check cx16 p16 = true := Bool.and_eq_true_iff.mpr ⟨v14,v15⟩
private theorem v17 : check cx17 p17 = true := by decide +kernel
private theorem v18 : check cx18 p18 = true := Bool.and_eq_true_iff.mpr ⟨v16,v17⟩
private theorem v19 : check cx19 p19 = true := Bool.and_eq_true_iff.mpr ⟨v13,v18⟩
private theorem v20 : check cx20 p20 = true := Bool.and_eq_true_iff.mpr ⟨v8,v19⟩
private theorem v21 : check cx21 p21 = true := by decide +kernel
private theorem v22 : check cx22 p22 = true := by decide +kernel
private theorem v23 : check cx23 p23 = true := Bool.and_eq_true_iff.mpr ⟨v21,v22⟩
private theorem v24 : check cx24 p24 = true := by decide +kernel
private theorem v25 : check cx25 p25 = true := by decide +kernel
private theorem v26 : check cx26 p26 = true := by decide +kernel
private theorem v27 : check cx27 p27 = true := Bool.and_eq_true_iff.mpr ⟨v25,v26⟩
private theorem v28 : check cx28 p28 = true := Bool.and_eq_true_iff.mpr ⟨v24,v27⟩
private theorem v29 : check cx29 p29 = true := Bool.and_eq_true_iff.mpr ⟨v23,v28⟩
private theorem v30 : check cx30 p30 = true := Bool.and_eq_true_iff.mpr ⟨v20,v29⟩
private theorem v31 : check cx31 p31 = true := by decide +kernel
private theorem v32 : check cx32 p32 = true := by decide +kernel
private theorem v33 : check cx33 p33 = true := by decide +kernel
private theorem v34 : check cx34 p34 = true := Bool.and_eq_true_iff.mpr ⟨v32,v33⟩
private theorem v35 : check cx35 p35 = true := Bool.and_eq_true_iff.mpr ⟨v31,v34⟩
private theorem v36 : check cx36 p36 = true := by decide +kernel
private theorem v37 : check cx37 p37 = true := by decide +kernel
private theorem v38 : check cx38 p38 = true := by decide +kernel
private theorem v39 : check cx39 p39 = true := Bool.and_eq_true_iff.mpr ⟨v37,v38⟩
private theorem v40 : check cx40 p40 = true := Bool.and_eq_true_iff.mpr ⟨v36,v39⟩
private theorem v41 : check cx41 p41 = true := Bool.and_eq_true_iff.mpr ⟨v35,v40⟩
private theorem v42 : check cx42 p42 = true := by decide +kernel
private theorem v43 : check cx43 p43 = true := by decide +kernel
private theorem v44 : check cx44 p44 = true := by decide +kernel
private theorem v45 : check cx45 p45 = true := Bool.and_eq_true_iff.mpr ⟨v43,v44⟩
private theorem v46 : check cx46 p46 = true := by decide +kernel
private theorem v47 : check cx47 p47 = true := Bool.and_eq_true_iff.mpr ⟨v45,v46⟩
private theorem v48 : check cx48 p48 = true := Bool.and_eq_true_iff.mpr ⟨v42,v47⟩
private theorem v49 : check cx49 p49 = true := by decide +kernel
private theorem v50 : check cx50 p50 = true := Bool.and_eq_true_iff.mpr ⟨v48,v49⟩
private theorem v51 : check cx51 p51 = true := Bool.and_eq_true_iff.mpr ⟨v41,v50⟩
private theorem v52 : check cx52 p52 = true := Bool.and_eq_true_iff.mpr ⟨v30,v51⟩
theorem reject (x : List Int) (h : Holds (stage .c0).model.input x) : False := sound p52 v52 h
end Case0

namespace Case1
private def p0 := Certificate.leaf (weights 14 141926670057598923030447105667494266627554515372598901336973640448)
private def p1 := Certificate.leaf (weights 19 300387643806315078416596717980583696252195472024259405009828334013519160854717712690119424)
private def p2 := Certificate.leaf (weights 20 36373730655345151335914951397756687774053876891327333736206242157099464448444517466354170790912)
private def p3 := Certificate.split 9 p1 p2
private def p4 := Certificate.leaf (weights 21 1836967787336571730220150857475096931958209254968158026808194803905755056794485594433290645975138816)
private def p5 := Certificate.leaf (weights 20 44717430016308342430913882613717378026451894639223929807117642963722955751239811236721340777728)
private def p6 := Certificate.split 9 p4 p5
private def p7 := Certificate.split 18 p3 p6
private def p8 := Certificate.leaf (weights 15 16230126082374119362343208082850607033552740890868417926320907635196416)
private def p9 := Certificate.split 15 p7 p8
private def p10 := Certificate.split 10 p0 p9
private def p11 := Certificate.leaf (weights 22 442635165945967760753026510919170322073478323282440767816833619030557692725995520382205911624034887469568)
private def p12 := Certificate.leaf (weights 18 4568344718283029306440700661710115157119194891028880876459535151205399225440235749888)
private def p13 := Certificate.split 7 p11 p12
private def p14 := Certificate.leaf (weights 17 69707855432969706693528765597846375415568832836804960912118208977606062725203200)
private def p15 := Certificate.leaf (weights 19 426709673316202237860583905315302184523887149414331377092923521922175245344773624343626496)
private def p16 := Certificate.split 10 p14 p15
private def p17 := Certificate.split 2 p13 p16
private def p18 := Certificate.split 13 p10 p17
private def p19 := Certificate.leaf (weights 14 142338171739251279573085293748754107905281213292475854004779287040)
private def p20 := Certificate.leaf (weights 20 36308544513318544317263210648073911566928088881704237009259973119033856934405765486446114833408)
private def p21 := Certificate.split 17 p19 p20
private def p22 := Certificate.leaf (weights 22 120386974106649852214561774495445856749724408504656995559640614769030609308035428277577815409230365131264)
private def p23 := Certificate.leaf (weights 19 300387621040432409934407949864893868042441822491184062281951673577383726135781687493198336)
private def p24 := Certificate.split 14 p22 p23
private def p25 := Certificate.leaf (weights 19 299890282626458267973900329931502074430171176601222704290890072511111332243656231752892928)
private def p26 := Certificate.split 17 p24 p25
private def p27 := Certificate.leaf (weights 19 299890312981007553490326348586740124201060039179261964313982315127826982800553375747343104)
private def p28 := Certificate.leaf (weights 21 2928465473800929618626580215799717772260203762776036257740883288968053090619656082105024933301126400)
private def p29 := Certificate.split 9 p27 p28
private def p30 := Certificate.split 10 p26 p29
private def p31 := Certificate.split 11 p21 p30
private def p32 := Certificate.leaf (weights 22 442775143567933769694094701650864707565881708562377600212732390363665049685128515133407425356312942282752)
private def p33 := Certificate.leaf (weights 19 299890297803327411376322219134356532986044888972522408266058230357055962636992529725194752)
private def p34 := Certificate.split 14 p32 p33
private def p35 := Certificate.leaf (weights 16 1063650641190593384851181844528830283132284944854259995010069291984572449280)
private def p36 := Certificate.split 16 p34 p35
private def p37 := Certificate.leaf (weights 15 16203056299872151277048088306254490930507527457535795986832706255258112)
private def p38 := Certificate.split 17 p36 p37
private def p39 := Certificate.split 18 p31 p38
private def p40 := Certificate.split 20 p18 p39
private def p41 := Certificate.leaf (weights 19 299890411632509136046218647302136702246007329365642517349864770769820623961387082031694592)
private def p42 := Certificate.leaf (weights 20 36341137087057908624426737518503597946365151335290137087052026433427386055915844745445962220544)
private def p43 := Certificate.split 5 p41 p42
private def p44 := Certificate.leaf (weights 17 40180425665604911581765607827613582841229875615742901340124480257734521158435328)
private def p45 := Certificate.leaf (weights 20 36341137087057968952106997087975817211048218683089705492926541715210745284174513264812546393088)
private def p46 := Certificate.split 5 p44 p45
private def p47 := Certificate.split 20 p43 p46
private def p48 := Certificate.leaf (weights 22 334986336369659458937608610508394860468583097828605201809328003711461812951543022594760351536625758570752)
private def p49 := Certificate.split 17 p47 p48
private def p50 := Certificate.leaf (weights 15 9382181563790108101812075453930361046556616910754209276706588475851264)
private def p51 := Certificate.leaf (weights 20 19686076810468620462804257255722662597267878361962039669886460158765264194771758454680133370368)
private def p52 := Certificate.split 5 p50 p51
private def p53 := Certificate.leaf (weights 18 4575962911872203526496838493410154557687420245175078698880616450591367733978173866496)
private def p54 := Certificate.split 14 p52 p53
private def p55 := Certificate.leaf (weights 17 69707858966798540133005268302037433693100769890382613564351378785450097981391360)
private def p56 := Certificate.split 17 p54 p55
private def p57 := Certificate.leaf (weights 15 16203162844666468475675634777906203720823071026739479091115152929522176)
private def p58 := Certificate.split 20 p56 p57
private def p59 := Certificate.split 19 p49 p58
private def p60 := Certificate.leaf (weights 14 142338178018364413895583996464054848562890066678018187345029890560)
private def p61 := Certificate.leaf (weights 20 69683724397085812525592714627882595743718733488292084071027275825808924974134596239178755803136)
private def p62 := Certificate.split 5 p60 p61
private def p63 := Certificate.leaf (weights 17 69592068644758773369128978496225926955793900845844912503670031443397259168907776)
private def p64 := Certificate.split 13 p62 p63
private def p65 := Certificate.leaf (weights 15 9355235192774087430880136087630435881773707699356694662878900449837568)
private def p66 := Certificate.leaf (weights 21 2381652825453378375453177800159806300210403298699949636229794255986661433519578355144346150748881920)
private def p67 := Certificate.split 5 p65 p66
private def p68 := Certificate.leaf (weights 21 4019979880382411734123990151428618425250099523849574229372957323475090626966547348562512122126403328)
private def p69 := Certificate.split 12 p67 p68
private def p70 := Certificate.leaf (weights 21 3473150512042065008873229393305063208818430479420111539303796138057175408701336146459330985481799936)
private def p71 := Certificate.leaf (weights 21 1834831800430949637085486260692515272132189310075587627345408313259794784511746882761075751901004288)
private def p72 := Certificate.leaf (weights 17 69823204044132874411985209628630099842159851252344489493995172971276656309240320)
private def p73 := Certificate.split 3 p71 p72
private def p74 := Certificate.split 5 p70 p73
private def p75 := Certificate.split 8 p69 p74
private def p76 := Certificate.split 9 p64 p75
private def p77 := Certificate.split 10 p59 p76
private def p78 := Certificate.split 4 p40 p77
private def cx78 : List Row := (stage .c1).model.input
private def cx77 : List Row := ((splitRow 4).flip :: cx78)
private def cx76 : List Row := ((splitRow 10).flip :: cx77)
private def cx75 : List Row := ((splitRow 9).flip :: cx76)
private def cx74 : List Row := ((splitRow 8).flip :: cx75)
private def cx73 : List Row := ((splitRow 5).flip :: cx74)
private def cx72 : List Row := ((splitRow 3).flip :: cx73)
private def cx71 : List Row := (splitRow 3 :: cx73)
private def cx70 : List Row := (splitRow 5 :: cx74)
private def cx69 : List Row := (splitRow 8 :: cx75)
private def cx68 : List Row := ((splitRow 12).flip :: cx69)
private def cx67 : List Row := (splitRow 12 :: cx69)
private def cx66 : List Row := ((splitRow 5).flip :: cx67)
private def cx65 : List Row := (splitRow 5 :: cx67)
private def cx64 : List Row := (splitRow 9 :: cx76)
private def cx63 : List Row := ((splitRow 13).flip :: cx64)
private def cx62 : List Row := (splitRow 13 :: cx64)
private def cx61 : List Row := ((splitRow 5).flip :: cx62)
private def cx60 : List Row := (splitRow 5 :: cx62)
private def cx59 : List Row := (splitRow 10 :: cx77)
private def cx58 : List Row := ((splitRow 19).flip :: cx59)
private def cx57 : List Row := ((splitRow 20).flip :: cx58)
private def cx56 : List Row := (splitRow 20 :: cx58)
private def cx55 : List Row := ((splitRow 17).flip :: cx56)
private def cx54 : List Row := (splitRow 17 :: cx56)
private def cx53 : List Row := ((splitRow 14).flip :: cx54)
private def cx52 : List Row := (splitRow 14 :: cx54)
private def cx51 : List Row := ((splitRow 5).flip :: cx52)
private def cx50 : List Row := (splitRow 5 :: cx52)
private def cx49 : List Row := (splitRow 19 :: cx59)
private def cx48 : List Row := ((splitRow 17).flip :: cx49)
private def cx47 : List Row := (splitRow 17 :: cx49)
private def cx46 : List Row := ((splitRow 20).flip :: cx47)
private def cx45 : List Row := ((splitRow 5).flip :: cx46)
private def cx44 : List Row := (splitRow 5 :: cx46)
private def cx43 : List Row := (splitRow 20 :: cx47)
private def cx42 : List Row := ((splitRow 5).flip :: cx43)
private def cx41 : List Row := (splitRow 5 :: cx43)
private def cx40 : List Row := (splitRow 4 :: cx78)
private def cx39 : List Row := ((splitRow 20).flip :: cx40)
private def cx38 : List Row := ((splitRow 18).flip :: cx39)
private def cx37 : List Row := ((splitRow 17).flip :: cx38)
private def cx36 : List Row := (splitRow 17 :: cx38)
private def cx35 : List Row := ((splitRow 16).flip :: cx36)
private def cx34 : List Row := (splitRow 16 :: cx36)
private def cx33 : List Row := ((splitRow 14).flip :: cx34)
private def cx32 : List Row := (splitRow 14 :: cx34)
private def cx31 : List Row := (splitRow 18 :: cx39)
private def cx30 : List Row := ((splitRow 11).flip :: cx31)
private def cx29 : List Row := ((splitRow 10).flip :: cx30)
private def cx28 : List Row := ((splitRow 9).flip :: cx29)
private def cx27 : List Row := (splitRow 9 :: cx29)
private def cx26 : List Row := (splitRow 10 :: cx30)
private def cx25 : List Row := ((splitRow 17).flip :: cx26)
private def cx24 : List Row := (splitRow 17 :: cx26)
private def cx23 : List Row := ((splitRow 14).flip :: cx24)
private def cx22 : List Row := (splitRow 14 :: cx24)
private def cx21 : List Row := (splitRow 11 :: cx31)
private def cx20 : List Row := ((splitRow 17).flip :: cx21)
private def cx19 : List Row := (splitRow 17 :: cx21)
private def cx18 : List Row := (splitRow 20 :: cx40)
private def cx17 : List Row := ((splitRow 13).flip :: cx18)
private def cx16 : List Row := ((splitRow 2).flip :: cx17)
private def cx15 : List Row := ((splitRow 10).flip :: cx16)
private def cx14 : List Row := (splitRow 10 :: cx16)
private def cx13 : List Row := (splitRow 2 :: cx17)
private def cx12 : List Row := ((splitRow 7).flip :: cx13)
private def cx11 : List Row := (splitRow 7 :: cx13)
private def cx10 : List Row := (splitRow 13 :: cx18)
private def cx9 : List Row := ((splitRow 10).flip :: cx10)
private def cx8 : List Row := ((splitRow 15).flip :: cx9)
private def cx7 : List Row := (splitRow 15 :: cx9)
private def cx6 : List Row := ((splitRow 18).flip :: cx7)
private def cx5 : List Row := ((splitRow 9).flip :: cx6)
private def cx4 : List Row := (splitRow 9 :: cx6)
private def cx3 : List Row := (splitRow 18 :: cx7)
private def cx2 : List Row := ((splitRow 9).flip :: cx3)
private def cx1 : List Row := (splitRow 9 :: cx3)
private def cx0 : List Row := (splitRow 10 :: cx10)
private theorem v0 : check cx0 p0 = true := by decide +kernel
private theorem v1 : check cx1 p1 = true := by decide +kernel
private theorem v2 : check cx2 p2 = true := by decide +kernel
private theorem v3 : check cx3 p3 = true := Bool.and_eq_true_iff.mpr ⟨v1,v2⟩
private theorem v4 : check cx4 p4 = true := by decide +kernel
private theorem v5 : check cx5 p5 = true := by decide +kernel
private theorem v6 : check cx6 p6 = true := Bool.and_eq_true_iff.mpr ⟨v4,v5⟩
private theorem v7 : check cx7 p7 = true := Bool.and_eq_true_iff.mpr ⟨v3,v6⟩
private theorem v8 : check cx8 p8 = true := by decide +kernel
private theorem v9 : check cx9 p9 = true := Bool.and_eq_true_iff.mpr ⟨v7,v8⟩
private theorem v10 : check cx10 p10 = true := Bool.and_eq_true_iff.mpr ⟨v0,v9⟩
private theorem v11 : check cx11 p11 = true := by decide +kernel
private theorem v12 : check cx12 p12 = true := by decide +kernel
private theorem v13 : check cx13 p13 = true := Bool.and_eq_true_iff.mpr ⟨v11,v12⟩
private theorem v14 : check cx14 p14 = true := by decide +kernel
private theorem v15 : check cx15 p15 = true := by decide +kernel
private theorem v16 : check cx16 p16 = true := Bool.and_eq_true_iff.mpr ⟨v14,v15⟩
private theorem v17 : check cx17 p17 = true := Bool.and_eq_true_iff.mpr ⟨v13,v16⟩
private theorem v18 : check cx18 p18 = true := Bool.and_eq_true_iff.mpr ⟨v10,v17⟩
private theorem v19 : check cx19 p19 = true := by decide +kernel
private theorem v20 : check cx20 p20 = true := by decide +kernel
private theorem v21 : check cx21 p21 = true := Bool.and_eq_true_iff.mpr ⟨v19,v20⟩
private theorem v22 : check cx22 p22 = true := by decide +kernel
private theorem v23 : check cx23 p23 = true := by decide +kernel
private theorem v24 : check cx24 p24 = true := Bool.and_eq_true_iff.mpr ⟨v22,v23⟩
private theorem v25 : check cx25 p25 = true := by decide +kernel
private theorem v26 : check cx26 p26 = true := Bool.and_eq_true_iff.mpr ⟨v24,v25⟩
private theorem v27 : check cx27 p27 = true := by decide +kernel
private theorem v28 : check cx28 p28 = true := by decide +kernel
private theorem v29 : check cx29 p29 = true := Bool.and_eq_true_iff.mpr ⟨v27,v28⟩
private theorem v30 : check cx30 p30 = true := Bool.and_eq_true_iff.mpr ⟨v26,v29⟩
private theorem v31 : check cx31 p31 = true := Bool.and_eq_true_iff.mpr ⟨v21,v30⟩
private theorem v32 : check cx32 p32 = true := by decide +kernel
private theorem v33 : check cx33 p33 = true := by decide +kernel
private theorem v34 : check cx34 p34 = true := Bool.and_eq_true_iff.mpr ⟨v32,v33⟩
private theorem v35 : check cx35 p35 = true := by decide +kernel
private theorem v36 : check cx36 p36 = true := Bool.and_eq_true_iff.mpr ⟨v34,v35⟩
private theorem v37 : check cx37 p37 = true := by decide +kernel
private theorem v38 : check cx38 p38 = true := Bool.and_eq_true_iff.mpr ⟨v36,v37⟩
private theorem v39 : check cx39 p39 = true := Bool.and_eq_true_iff.mpr ⟨v31,v38⟩
private theorem v40 : check cx40 p40 = true := Bool.and_eq_true_iff.mpr ⟨v18,v39⟩
private theorem v41 : check cx41 p41 = true := by decide +kernel
private theorem v42 : check cx42 p42 = true := by decide +kernel
private theorem v43 : check cx43 p43 = true := Bool.and_eq_true_iff.mpr ⟨v41,v42⟩
private theorem v44 : check cx44 p44 = true := by decide +kernel
private theorem v45 : check cx45 p45 = true := by decide +kernel
private theorem v46 : check cx46 p46 = true := Bool.and_eq_true_iff.mpr ⟨v44,v45⟩
private theorem v47 : check cx47 p47 = true := Bool.and_eq_true_iff.mpr ⟨v43,v46⟩
private theorem v48 : check cx48 p48 = true := by decide +kernel
private theorem v49 : check cx49 p49 = true := Bool.and_eq_true_iff.mpr ⟨v47,v48⟩
private theorem v50 : check cx50 p50 = true := by decide +kernel
private theorem v51 : check cx51 p51 = true := by decide +kernel
private theorem v52 : check cx52 p52 = true := Bool.and_eq_true_iff.mpr ⟨v50,v51⟩
private theorem v53 : check cx53 p53 = true := by decide +kernel
private theorem v54 : check cx54 p54 = true := Bool.and_eq_true_iff.mpr ⟨v52,v53⟩
private theorem v55 : check cx55 p55 = true := by decide +kernel
private theorem v56 : check cx56 p56 = true := Bool.and_eq_true_iff.mpr ⟨v54,v55⟩
private theorem v57 : check cx57 p57 = true := by decide +kernel
private theorem v58 : check cx58 p58 = true := Bool.and_eq_true_iff.mpr ⟨v56,v57⟩
private theorem v59 : check cx59 p59 = true := Bool.and_eq_true_iff.mpr ⟨v49,v58⟩
private theorem v60 : check cx60 p60 = true := by decide +kernel
private theorem v61 : check cx61 p61 = true := by decide +kernel
private theorem v62 : check cx62 p62 = true := Bool.and_eq_true_iff.mpr ⟨v60,v61⟩
private theorem v63 : check cx63 p63 = true := by decide +kernel
private theorem v64 : check cx64 p64 = true := Bool.and_eq_true_iff.mpr ⟨v62,v63⟩
private theorem v65 : check cx65 p65 = true := by decide +kernel
private theorem v66 : check cx66 p66 = true := by decide +kernel
private theorem v67 : check cx67 p67 = true := Bool.and_eq_true_iff.mpr ⟨v65,v66⟩
private theorem v68 : check cx68 p68 = true := by decide +kernel
private theorem v69 : check cx69 p69 = true := Bool.and_eq_true_iff.mpr ⟨v67,v68⟩
private theorem v70 : check cx70 p70 = true := by decide +kernel
private theorem v71 : check cx71 p71 = true := by decide +kernel
private theorem v72 : check cx72 p72 = true := by decide +kernel
private theorem v73 : check cx73 p73 = true := Bool.and_eq_true_iff.mpr ⟨v71,v72⟩
private theorem v74 : check cx74 p74 = true := Bool.and_eq_true_iff.mpr ⟨v70,v73⟩
private theorem v75 : check cx75 p75 = true := Bool.and_eq_true_iff.mpr ⟨v69,v74⟩
private theorem v76 : check cx76 p76 = true := Bool.and_eq_true_iff.mpr ⟨v64,v75⟩
private theorem v77 : check cx77 p77 = true := Bool.and_eq_true_iff.mpr ⟨v59,v76⟩
private theorem v78 : check cx78 p78 = true := Bool.and_eq_true_iff.mpr ⟨v40,v77⟩
theorem reject (x : List Int) (h : Holds (stage .c1).model.input x) : False := sound p78 v78 h
end Case1

namespace Case2
private def p0 := Certificate.leaf (weights 13 2096578990263747340804840897788260129343946701698238026744320)
private def p1 := Certificate.leaf (weights 22 655967539705496799701444633908205945218029952486254364123717426008571454557665637344311756731477647233536)
private def p2 := Certificate.split 19 p0 p1
private def p3 := Certificate.leaf (weights 14 137401545079264859620643621300608149613012461396670948893981213184)
private def p4 := Certificate.leaf (weights 21 6728377578744855596117014037997430683159069557789560039262478228694520284600005439917844135881542656)
private def p5 := Certificate.split 19 p3 p4
private def p6 := Certificate.split 20 p2 p5
private def p7 := Certificate.leaf (weights 22 799316680026116550609463594582927949813300493582354365990310599236166761459200665725646246312951161098240)
private def p8 := Certificate.leaf (weights 19 548054516885613885813937787903788011687353546964671052660802723586480915601796279211983872)
private def p9 := Certificate.split 19 p7 p8
private def p10 := Certificate.leaf (weights 20 27573601461492119933264380377476906048639156555553843148191287486715418028141582024771259924992)
private def p11 := Certificate.leaf (weights 19 293423077145266818757278089768927937009085867597511081384806249288332476174084240509567488)
private def p12 := Certificate.split 19 p10 p11
private def p13 := Certificate.split 13 p9 p12
private def p14 := Certificate.split 14 p6 p13
private def p15 := Certificate.leaf (weights 21 2902841549486608034488368611563970796232343946523985614276479712417569650406382181829238775431104000)
private def p16 := Certificate.leaf (weights 20 27606320852596086966168227814329796638678974509581230979126972668042389151969522134558798119680)
private def p17 := Certificate.split 19 p15 p16
private def p18 := Certificate.leaf (weights 17 68317880380910426468458680922082346347018251832154076448859500940424544212025856)
private def p19 := Certificate.split 10 p17 p18
private def p20 := Certificate.leaf (weights 21 1809207843395239779116434258365669670393366279527770661564568777156556640494148256788824526489190912)
private def p21 := Certificate.leaf (weights 22 154403614278570405919936611576842442739304843878025038165990796986544388998072184043541510605307513996288)
private def p22 := Certificate.split 16 p20 p21
private def p23 := Certificate.leaf (weights 22 297609478871300401651080086145793003077582655296628613100114938540296748248819882655662665446387198527488)
private def p24 := Certificate.split 19 p22 p23
private def p25 := Certificate.split 20 p19 p24
private def p26 := Certificate.leaf (weights 22 369422390453495900762646360601704970479775542041171117844428285001096417352986972879807999718367904730368)
private def p27 := Certificate.leaf (weights 17 68434128316771335738485923574677590644179844781045823384927475568675087601172992)
private def p28 := Certificate.split 10 p26 p27
private def p29 := Certificate.leaf (weights 19 548054509297178458973144157413134610981965970989357555441823834160561751543850263535223808)
private def p30 := Certificate.split 16 p28 p29
private def p31 := Certificate.leaf (weights 22 512768241245677044056369575631206669139172563537078831515158015036356278837282369776324383994795870192640)
private def p32 := Certificate.leaf (weights 21 2356020524719302238620715972431799690770626774864648729142949067351766631373631717746815173453218816)
private def p33 := Certificate.split 4 p31 p32
private def p34 := Certificate.leaf (weights 20 35917555452013092621601210086503395355910423332968841771430285139324382926433512310888827257856)
private def p35 := Certificate.split 10 p33 p34
private def p36 := Certificate.split 5 p30 p35
private def p37 := Certificate.split 14 p25 p36
private def p38 := Certificate.split 3 p14 p37
private def cx38 : List Row := (stage .c2).model.input
private def cx37 : List Row := ((splitRow 3).flip :: cx38)
private def cx36 : List Row := ((splitRow 14).flip :: cx37)
private def cx35 : List Row := ((splitRow 5).flip :: cx36)
private def cx34 : List Row := ((splitRow 10).flip :: cx35)
private def cx33 : List Row := (splitRow 10 :: cx35)
private def cx32 : List Row := ((splitRow 4).flip :: cx33)
private def cx31 : List Row := (splitRow 4 :: cx33)
private def cx30 : List Row := (splitRow 5 :: cx36)
private def cx29 : List Row := ((splitRow 16).flip :: cx30)
private def cx28 : List Row := (splitRow 16 :: cx30)
private def cx27 : List Row := ((splitRow 10).flip :: cx28)
private def cx26 : List Row := (splitRow 10 :: cx28)
private def cx25 : List Row := (splitRow 14 :: cx37)
private def cx24 : List Row := ((splitRow 20).flip :: cx25)
private def cx23 : List Row := ((splitRow 19).flip :: cx24)
private def cx22 : List Row := (splitRow 19 :: cx24)
private def cx21 : List Row := ((splitRow 16).flip :: cx22)
private def cx20 : List Row := (splitRow 16 :: cx22)
private def cx19 : List Row := (splitRow 20 :: cx25)
private def cx18 : List Row := ((splitRow 10).flip :: cx19)
private def cx17 : List Row := (splitRow 10 :: cx19)
private def cx16 : List Row := ((splitRow 19).flip :: cx17)
private def cx15 : List Row := (splitRow 19 :: cx17)
private def cx14 : List Row := (splitRow 3 :: cx38)
private def cx13 : List Row := ((splitRow 14).flip :: cx14)
private def cx12 : List Row := ((splitRow 13).flip :: cx13)
private def cx11 : List Row := ((splitRow 19).flip :: cx12)
private def cx10 : List Row := (splitRow 19 :: cx12)
private def cx9 : List Row := (splitRow 13 :: cx13)
private def cx8 : List Row := ((splitRow 19).flip :: cx9)
private def cx7 : List Row := (splitRow 19 :: cx9)
private def cx6 : List Row := (splitRow 14 :: cx14)
private def cx5 : List Row := ((splitRow 20).flip :: cx6)
private def cx4 : List Row := ((splitRow 19).flip :: cx5)
private def cx3 : List Row := (splitRow 19 :: cx5)
private def cx2 : List Row := (splitRow 20 :: cx6)
private def cx1 : List Row := ((splitRow 19).flip :: cx2)
private def cx0 : List Row := (splitRow 19 :: cx2)
private theorem v0 : check cx0 p0 = true := by decide +kernel
private theorem v1 : check cx1 p1 = true := by decide +kernel
private theorem v2 : check cx2 p2 = true := Bool.and_eq_true_iff.mpr ⟨v0,v1⟩
private theorem v3 : check cx3 p3 = true := by decide +kernel
private theorem v4 : check cx4 p4 = true := by decide +kernel
private theorem v5 : check cx5 p5 = true := Bool.and_eq_true_iff.mpr ⟨v3,v4⟩
private theorem v6 : check cx6 p6 = true := Bool.and_eq_true_iff.mpr ⟨v2,v5⟩
private theorem v7 : check cx7 p7 = true := by decide +kernel
private theorem v8 : check cx8 p8 = true := by decide +kernel
private theorem v9 : check cx9 p9 = true := Bool.and_eq_true_iff.mpr ⟨v7,v8⟩
private theorem v10 : check cx10 p10 = true := by decide +kernel
private theorem v11 : check cx11 p11 = true := by decide +kernel
private theorem v12 : check cx12 p12 = true := Bool.and_eq_true_iff.mpr ⟨v10,v11⟩
private theorem v13 : check cx13 p13 = true := Bool.and_eq_true_iff.mpr ⟨v9,v12⟩
private theorem v14 : check cx14 p14 = true := Bool.and_eq_true_iff.mpr ⟨v6,v13⟩
private theorem v15 : check cx15 p15 = true := by decide +kernel
private theorem v16 : check cx16 p16 = true := by decide +kernel
private theorem v17 : check cx17 p17 = true := Bool.and_eq_true_iff.mpr ⟨v15,v16⟩
private theorem v18 : check cx18 p18 = true := by decide +kernel
private theorem v19 : check cx19 p19 = true := Bool.and_eq_true_iff.mpr ⟨v17,v18⟩
private theorem v20 : check cx20 p20 = true := by decide +kernel
private theorem v21 : check cx21 p21 = true := by decide +kernel
private theorem v22 : check cx22 p22 = true := Bool.and_eq_true_iff.mpr ⟨v20,v21⟩
private theorem v23 : check cx23 p23 = true := by decide +kernel
private theorem v24 : check cx24 p24 = true := Bool.and_eq_true_iff.mpr ⟨v22,v23⟩
private theorem v25 : check cx25 p25 = true := Bool.and_eq_true_iff.mpr ⟨v19,v24⟩
private theorem v26 : check cx26 p26 = true := by decide +kernel
private theorem v27 : check cx27 p27 = true := by decide +kernel
private theorem v28 : check cx28 p28 = true := Bool.and_eq_true_iff.mpr ⟨v26,v27⟩
private theorem v29 : check cx29 p29 = true := by decide +kernel
private theorem v30 : check cx30 p30 = true := Bool.and_eq_true_iff.mpr ⟨v28,v29⟩
private theorem v31 : check cx31 p31 = true := by decide +kernel
private theorem v32 : check cx32 p32 = true := by decide +kernel
private theorem v33 : check cx33 p33 = true := Bool.and_eq_true_iff.mpr ⟨v31,v32⟩
private theorem v34 : check cx34 p34 = true := by decide +kernel
private theorem v35 : check cx35 p35 = true := Bool.and_eq_true_iff.mpr ⟨v33,v34⟩
private theorem v36 : check cx36 p36 = true := Bool.and_eq_true_iff.mpr ⟨v30,v35⟩
private theorem v37 : check cx37 p37 = true := Bool.and_eq_true_iff.mpr ⟨v25,v36⟩
private theorem v38 : check cx38 p38 = true := Bool.and_eq_true_iff.mpr ⟨v14,v37⟩
theorem reject (x : List Int) (h : Holds (stage .c2).model.input x) : False := sound p38 v38 h
end Case2

namespace Case3
private def p0 := Certificate.leaf (weights 17 38327723967796487857222572687352964691093115206926935820714710615645380887511552)
private def p1 := Certificate.leaf (weights 18 2519436005202173276475546463460857920456079746755767848102733118597769154647306600960)
private def p2 := Certificate.leaf (weights 16 1038914377877912334120755994517159189462428830170426591655675255283534332416)
private def p3 := Certificate.split 5 p1 p2
private def p4 := Certificate.split 14 p0 p3
private def p5 := Certificate.leaf (weights 20 19164587643233791041256933813955909448028295676715632335417725096628795419938001996494940472064)
private def p6 := Certificate.leaf (weights 17 68086292668202454890025426645835652312311488206598638341226456348160091362492928)
private def p7 := Certificate.split 14 p5 p6
private def p8 := Certificate.leaf (weights 18 4454514610617417771195439737921535002018426769359365679618658763706102605867686887936)
private def p9 := Certificate.split 5 p7 p8
private def p10 := Certificate.split 17 p4 p9
private def p11 := Certificate.leaf (weights 22 153843669565667817602391069912514706367154767618225303636839389577382967053401272896602984397671606846464)
private def p12 := Certificate.leaf (weights 21 2347484789647560917349254908173368240718766425686155455477216671776132080860731245738509755628979200)
private def p13 := Certificate.split 14 p11 p12
private def p14 := Certificate.leaf (weights 14 136167429217776173558259570962261087200457128992240018108293644800)
private def p15 := Certificate.leaf (weights 19 546562509232936646926318930466867645384030751197274505518707776147113920341113843486884864)
private def p16 := Certificate.split 15 p14 p15
private def p17 := Certificate.split 17 p13 p16
private def p18 := Certificate.split 19 p10 p17
private def p19 := Certificate.leaf (weights 20 69161979597914204069134907559392972539465764056536930716738136588453117234160802719358039232000)
private def p20 := Certificate.leaf (weights 22 368863543629976680572742798728234452845830217645276184955427271173469951565280259045501828649852109655552)
private def p21 := Certificate.leaf (weights 13 2084027277128919443030577730758011214417974876619435663229440)
private def p22 := Certificate.leaf (weights 20 35852369306108738914959123693784078127284528477717647350776324479920836154544575898752062129152)
private def p23 := Certificate.split 5 p21 p22
private def p24 := Certificate.split 9 p20 p23
private def p25 := Certificate.split 14 p19 p24
private def p26 := Certificate.leaf (weights 20 52474327248824275273388014628736256112626837512120551941198953131763893369082553267472268594176)
private def p27 := Certificate.leaf (weights 21 6719900314501148534625297511490968435319324589532646091045418880391585898184163155618390882346142720)
private def p28 := Certificate.split 12 p26 p27
private def p29 := Certificate.split 18 p25 p28
private def p30 := Certificate.split 10 p18 p29
private def p31 := Certificate.leaf (weights 21 1802799784381440797380026476671925428433648335515140979583317979660793134930541463934373443359802624)
private def p32 := Certificate.leaf (weights 19 420244349883733679581355382155578286740222361130231127669875554788336388583008935568540160)
private def p33 := Certificate.leaf (weights 18 4469691942941552593741123194940815778010863790458867180064932984915399398461483844096)
private def p34 := Certificate.split 9 p32 p33
private def p35 := Certificate.split 19 p31 p34
private def p36 := Certificate.leaf (weights 15 15825614987987936887535711396945990093787327541005763205542241716208128)
private def p37 := Certificate.split 10 p35 p36
private def p38 := Certificate.leaf (weights 21 2347459758931429960507086647782349787947297425438531342002373983916153841953879022553723674210403072)
private def p39 := Certificate.leaf (weights 21 3441085153916502305210256206677966008528048871789885942809443971333211258556212263959913046464333312)
private def p40 := Certificate.split 10 p38 p39
private def p41 := Certificate.split 12 p37 p40
private def p42 := Certificate.leaf (weights 14 136167429217680391125476115982632128227410055445990618124901220864)
private def p43 := Certificate.leaf (weights 18 8339852395081243896407708783824770188033907818028185112854902936569073363074173436928)
private def p44 := Certificate.split 16 p42 p43
private def p45 := Certificate.leaf (weights 21 2347484659656222600627851273609013035054230021713346788193990563035399089331725649382294813956703232)
private def p46 := Certificate.leaf (weights 20 35819520608975163038694495347055878585887585912637829930876813561013949368845918593297053451264)
private def p47 := Certificate.split 9 p45 p46
private def p48 := Certificate.split 19 p44 p47
private def p49 := Certificate.split 17 p41 p48
private def p50 := Certificate.leaf (weights 21 6719833402953445752690080045548887814812906082105243083982092656184604884758983814671974430157116416)
private def p51 := Certificate.leaf (weights 19 291435658570177122259232960926317507713380987423313511740805706102044370417317158414516736)
private def p52 := Certificate.split 13 p50 p51
private def p53 := Certificate.leaf (weights 18 4446955239874250307485802830747291276947532572068788780633208006511847890952392868864)
private def p54 := Certificate.leaf (weights 21 2345348639773094659898430461418530700486988281843580642670699247020902990073000538658562465102627840)
private def p55 := Certificate.split 16 p53 p54
private def p56 := Certificate.split 17 p52 p55
private def p57 := Certificate.split 18 p49 p56
private def p58 := Certificate.split 20 p30 p57
private def cx58 : List Row := (stage .c3).model.input
private def cx57 : List Row := ((splitRow 20).flip :: cx58)
private def cx56 : List Row := ((splitRow 18).flip :: cx57)
private def cx55 : List Row := ((splitRow 17).flip :: cx56)
private def cx54 : List Row := ((splitRow 16).flip :: cx55)
private def cx53 : List Row := (splitRow 16 :: cx55)
private def cx52 : List Row := (splitRow 17 :: cx56)
private def cx51 : List Row := ((splitRow 13).flip :: cx52)
private def cx50 : List Row := (splitRow 13 :: cx52)
private def cx49 : List Row := (splitRow 18 :: cx57)
private def cx48 : List Row := ((splitRow 17).flip :: cx49)
private def cx47 : List Row := ((splitRow 19).flip :: cx48)
private def cx46 : List Row := ((splitRow 9).flip :: cx47)
private def cx45 : List Row := (splitRow 9 :: cx47)
private def cx44 : List Row := (splitRow 19 :: cx48)
private def cx43 : List Row := ((splitRow 16).flip :: cx44)
private def cx42 : List Row := (splitRow 16 :: cx44)
private def cx41 : List Row := (splitRow 17 :: cx49)
private def cx40 : List Row := ((splitRow 12).flip :: cx41)
private def cx39 : List Row := ((splitRow 10).flip :: cx40)
private def cx38 : List Row := (splitRow 10 :: cx40)
private def cx37 : List Row := (splitRow 12 :: cx41)
private def cx36 : List Row := ((splitRow 10).flip :: cx37)
private def cx35 : List Row := (splitRow 10 :: cx37)
private def cx34 : List Row := ((splitRow 19).flip :: cx35)
private def cx33 : List Row := ((splitRow 9).flip :: cx34)
private def cx32 : List Row := (splitRow 9 :: cx34)
private def cx31 : List Row := (splitRow 19 :: cx35)
private def cx30 : List Row := (splitRow 20 :: cx58)
private def cx29 : List Row := ((splitRow 10).flip :: cx30)
private def cx28 : List Row := ((splitRow 18).flip :: cx29)
private def cx27 : List Row := ((splitRow 12).flip :: cx28)
private def cx26 : List Row := (splitRow 12 :: cx28)
private def cx25 : List Row := (splitRow 18 :: cx29)
private def cx24 : List Row := ((splitRow 14).flip :: cx25)
private def cx23 : List Row := ((splitRow 9).flip :: cx24)
private def cx22 : List Row := ((splitRow 5).flip :: cx23)
private def cx21 : List Row := (splitRow 5 :: cx23)
private def cx20 : List Row := (splitRow 9 :: cx24)
private def cx19 : List Row := (splitRow 14 :: cx25)
private def cx18 : List Row := (splitRow 10 :: cx30)
private def cx17 : List Row := ((splitRow 19).flip :: cx18)
private def cx16 : List Row := ((splitRow 17).flip :: cx17)
private def cx15 : List Row := ((splitRow 15).flip :: cx16)
private def cx14 : List Row := (splitRow 15 :: cx16)
private def cx13 : List Row := (splitRow 17 :: cx17)
private def cx12 : List Row := ((splitRow 14).flip :: cx13)
private def cx11 : List Row := (splitRow 14 :: cx13)
private def cx10 : List Row := (splitRow 19 :: cx18)
private def cx9 : List Row := ((splitRow 17).flip :: cx10)
private def cx8 : List Row := ((splitRow 5).flip :: cx9)
private def cx7 : List Row := (splitRow 5 :: cx9)
private def cx6 : List Row := ((splitRow 14).flip :: cx7)
private def cx5 : List Row := (splitRow 14 :: cx7)
private def cx4 : List Row := (splitRow 17 :: cx10)
private def cx3 : List Row := ((splitRow 14).flip :: cx4)
private def cx2 : List Row := ((splitRow 5).flip :: cx3)
private def cx1 : List Row := (splitRow 5 :: cx3)
private def cx0 : List Row := (splitRow 14 :: cx4)
private theorem v0 : check cx0 p0 = true := by decide +kernel
private theorem v1 : check cx1 p1 = true := by decide +kernel
private theorem v2 : check cx2 p2 = true := by decide +kernel
private theorem v3 : check cx3 p3 = true := Bool.and_eq_true_iff.mpr ⟨v1,v2⟩
private theorem v4 : check cx4 p4 = true := Bool.and_eq_true_iff.mpr ⟨v0,v3⟩
private theorem v5 : check cx5 p5 = true := by decide +kernel
private theorem v6 : check cx6 p6 = true := by decide +kernel
private theorem v7 : check cx7 p7 = true := Bool.and_eq_true_iff.mpr ⟨v5,v6⟩
private theorem v8 : check cx8 p8 = true := by decide +kernel
private theorem v9 : check cx9 p9 = true := Bool.and_eq_true_iff.mpr ⟨v7,v8⟩
private theorem v10 : check cx10 p10 = true := Bool.and_eq_true_iff.mpr ⟨v4,v9⟩
private theorem v11 : check cx11 p11 = true := by decide +kernel
private theorem v12 : check cx12 p12 = true := by decide +kernel
private theorem v13 : check cx13 p13 = true := Bool.and_eq_true_iff.mpr ⟨v11,v12⟩
private theorem v14 : check cx14 p14 = true := by decide +kernel
private theorem v15 : check cx15 p15 = true := by decide +kernel
private theorem v16 : check cx16 p16 = true := Bool.and_eq_true_iff.mpr ⟨v14,v15⟩
private theorem v17 : check cx17 p17 = true := Bool.and_eq_true_iff.mpr ⟨v13,v16⟩
private theorem v18 : check cx18 p18 = true := Bool.and_eq_true_iff.mpr ⟨v10,v17⟩
private theorem v19 : check cx19 p19 = true := by decide +kernel
private theorem v20 : check cx20 p20 = true := by decide +kernel
private theorem v21 : check cx21 p21 = true := by decide +kernel
private theorem v22 : check cx22 p22 = true := by decide +kernel
private theorem v23 : check cx23 p23 = true := Bool.and_eq_true_iff.mpr ⟨v21,v22⟩
private theorem v24 : check cx24 p24 = true := Bool.and_eq_true_iff.mpr ⟨v20,v23⟩
private theorem v25 : check cx25 p25 = true := Bool.and_eq_true_iff.mpr ⟨v19,v24⟩
private theorem v26 : check cx26 p26 = true := by decide +kernel
private theorem v27 : check cx27 p27 = true := by decide +kernel
private theorem v28 : check cx28 p28 = true := Bool.and_eq_true_iff.mpr ⟨v26,v27⟩
private theorem v29 : check cx29 p29 = true := Bool.and_eq_true_iff.mpr ⟨v25,v28⟩
private theorem v30 : check cx30 p30 = true := Bool.and_eq_true_iff.mpr ⟨v18,v29⟩
private theorem v31 : check cx31 p31 = true := by decide +kernel
private theorem v32 : check cx32 p32 = true := by decide +kernel
private theorem v33 : check cx33 p33 = true := by decide +kernel
private theorem v34 : check cx34 p34 = true := Bool.and_eq_true_iff.mpr ⟨v32,v33⟩
private theorem v35 : check cx35 p35 = true := Bool.and_eq_true_iff.mpr ⟨v31,v34⟩
private theorem v36 : check cx36 p36 = true := by decide +kernel
private theorem v37 : check cx37 p37 = true := Bool.and_eq_true_iff.mpr ⟨v35,v36⟩
private theorem v38 : check cx38 p38 = true := by decide +kernel
private theorem v39 : check cx39 p39 = true := by decide +kernel
private theorem v40 : check cx40 p40 = true := Bool.and_eq_true_iff.mpr ⟨v38,v39⟩
private theorem v41 : check cx41 p41 = true := Bool.and_eq_true_iff.mpr ⟨v37,v40⟩
private theorem v42 : check cx42 p42 = true := by decide +kernel
private theorem v43 : check cx43 p43 = true := by decide +kernel
private theorem v44 : check cx44 p44 = true := Bool.and_eq_true_iff.mpr ⟨v42,v43⟩
private theorem v45 : check cx45 p45 = true := by decide +kernel
private theorem v46 : check cx46 p46 = true := by decide +kernel
private theorem v47 : check cx47 p47 = true := Bool.and_eq_true_iff.mpr ⟨v45,v46⟩
private theorem v48 : check cx48 p48 = true := Bool.and_eq_true_iff.mpr ⟨v44,v47⟩
private theorem v49 : check cx49 p49 = true := Bool.and_eq_true_iff.mpr ⟨v41,v48⟩
private theorem v50 : check cx50 p50 = true := by decide +kernel
private theorem v51 : check cx51 p51 = true := by decide +kernel
private theorem v52 : check cx52 p52 = true := Bool.and_eq_true_iff.mpr ⟨v50,v51⟩
private theorem v53 : check cx53 p53 = true := by decide +kernel
private theorem v54 : check cx54 p54 = true := by decide +kernel
private theorem v55 : check cx55 p55 = true := Bool.and_eq_true_iff.mpr ⟨v53,v54⟩
private theorem v56 : check cx56 p56 = true := Bool.and_eq_true_iff.mpr ⟨v52,v55⟩
private theorem v57 : check cx57 p57 = true := Bool.and_eq_true_iff.mpr ⟨v49,v56⟩
private theorem v58 : check cx58 p58 = true := Bool.and_eq_true_iff.mpr ⟨v30,v57⟩
theorem reject (x : List Int) (h : Holds (stage .c3).model.input x) : False := sound p58 v58 h
end Case3

namespace Case4
private def p0 := Certificate.leaf (weights 22 153003173601537744612190045793229504579896803296420139787397254479718597143727179352351380439764524139520)
private def p1 := Certificate.leaf (weights 21 1787830829207971159161829773477592222118402123074165595443981419954978089474053304823218300990325504)
private def p2 := Certificate.split 20 p0 p1
private def p3 := Certificate.leaf (weights 19 417753810418485690791818930178117360615675645651795720910285847543323557086663607727555584)
private def p4 := Certificate.leaf (weights 19 290439092224453949064976892462826966209481622743459165981513819416281906218334937998754304)
private def p5 := Certificate.split 14 p3 p4
private def p6 := Certificate.leaf (weights 20 27377913719661763851134369629481093121234810608751713084099523453149578464828763504393240773632)
private def p7 := Certificate.leaf (weights 19 290439092194811615931909366504359765351010117004311713039313454863623976455641430843523584)
private def p8 := Certificate.split 14 p6 p7
private def p9 := Certificate.split 15 p5 p8
private def p10 := Certificate.leaf (weights 18 8309526331533131205129785857827171899331550506941278256644918230526719419082797548544)
private def p11 := Certificate.leaf (weights 19 289941761399377997708846742298974288504621992801648445756230178360980193460002436428136960)
private def p12 := Certificate.split 14 p10 p11
private def p13 := Certificate.split 18 p9 p12
private def p14 := Certificate.leaf (weights 17 96919418679890937297065442176079464401122344470502962017213084570883547654587136)
private def p15 := Certificate.split 16 p13 p14
private def p16 := Certificate.split 19 p2 p15
private def p17 := Certificate.leaf (weights 21 3428293806113591128398521086397178400159768160324747741850835624582576223625065642737861064407452416)
private def p18 := Certificate.leaf (weights 17 67391974784085201961768737042947279065887680197248409195656448032365925663572480)
private def p19 := Certificate.leaf (weights 17 67391974784247067776834395363687362860495003845374312238625051037763904590643712)
private def p20 := Certificate.split 16 p18 p19
private def p21 := Certificate.split 20 p17 p20
private def p22 := Certificate.leaf (weights 18 8286760564202644404468785302863329008396415648856891708821289736658650893978383221760)
private def p23 := Certificate.split 19 p21 p22
private def p24 := Certificate.split 17 p16 p23
private def p25 := Certificate.leaf (weights 14 134110466916694923148545994831981719983440241678611292691363856896)
private def p26 := Certificate.leaf (weights 15 15690810318038077522112244624764292562824361799968326389661747120243200)
private def p27 := Certificate.split 17 p25 p26
private def p28 := Certificate.leaf (weights 15 8789064382629905646791572514446766702665471092812700632211374299218432)
private def p29 := Certificate.leaf (weights 22 117307278085281928162876114669749680675685649259307550850006507002560099412559884161852749845207734878976)
private def p30 := Certificate.split 16 p28 p29
private def p31 := Certificate.split 1 p27 p30
private def p32 := Certificate.leaf (weights 22 188840761963064075392316246587637571306519378922586859615571102726024471572575979798426258548409992546304)
private def p33 := Certificate.leaf (weights 22 296347967063677244274916803595336555986679323497820098250855826926166006394892685542155941243649150486528)
private def p34 := Certificate.split 5 p32 p33
private def p35 := Certificate.split 19 p31 p34
private def p36 := Certificate.leaf (weights 18 8286761258981696445461544587023280626111760502501561683405058169209431619139794961920)
private def p37 := Certificate.leaf (weights 20 43935196263650115019332196122259301290806735765032832293763380423621517032618865809157508891904)
private def p38 := Certificate.split 20 p36 p37
private def p39 := Certificate.split 10 p35 p38
private def p40 := Certificate.split 8 p24 p39
private def cx40 : List Row := (stage .c4).model.input
private def cx39 : List Row := ((splitRow 8).flip :: cx40)
private def cx38 : List Row := ((splitRow 10).flip :: cx39)
private def cx37 : List Row := ((splitRow 20).flip :: cx38)
private def cx36 : List Row := (splitRow 20 :: cx38)
private def cx35 : List Row := (splitRow 10 :: cx39)
private def cx34 : List Row := ((splitRow 19).flip :: cx35)
private def cx33 : List Row := ((splitRow 5).flip :: cx34)
private def cx32 : List Row := (splitRow 5 :: cx34)
private def cx31 : List Row := (splitRow 19 :: cx35)
private def cx30 : List Row := ((splitRow 1).flip :: cx31)
private def cx29 : List Row := ((splitRow 16).flip :: cx30)
private def cx28 : List Row := (splitRow 16 :: cx30)
private def cx27 : List Row := (splitRow 1 :: cx31)
private def cx26 : List Row := ((splitRow 17).flip :: cx27)
private def cx25 : List Row := (splitRow 17 :: cx27)
private def cx24 : List Row := (splitRow 8 :: cx40)
private def cx23 : List Row := ((splitRow 17).flip :: cx24)
private def cx22 : List Row := ((splitRow 19).flip :: cx23)
private def cx21 : List Row := (splitRow 19 :: cx23)
private def cx20 : List Row := ((splitRow 20).flip :: cx21)
private def cx19 : List Row := ((splitRow 16).flip :: cx20)
private def cx18 : List Row := (splitRow 16 :: cx20)
private def cx17 : List Row := (splitRow 20 :: cx21)
private def cx16 : List Row := (splitRow 17 :: cx24)
private def cx15 : List Row := ((splitRow 19).flip :: cx16)
private def cx14 : List Row := ((splitRow 16).flip :: cx15)
private def cx13 : List Row := (splitRow 16 :: cx15)
private def cx12 : List Row := ((splitRow 18).flip :: cx13)
private def cx11 : List Row := ((splitRow 14).flip :: cx12)
private def cx10 : List Row := (splitRow 14 :: cx12)
private def cx9 : List Row := (splitRow 18 :: cx13)
private def cx8 : List Row := ((splitRow 15).flip :: cx9)
private def cx7 : List Row := ((splitRow 14).flip :: cx8)
private def cx6 : List Row := (splitRow 14 :: cx8)
private def cx5 : List Row := (splitRow 15 :: cx9)
private def cx4 : List Row := ((splitRow 14).flip :: cx5)
private def cx3 : List Row := (splitRow 14 :: cx5)
private def cx2 : List Row := (splitRow 19 :: cx16)
private def cx1 : List Row := ((splitRow 20).flip :: cx2)
private def cx0 : List Row := (splitRow 20 :: cx2)
private theorem v0 : check cx0 p0 = true := by decide +kernel
private theorem v1 : check cx1 p1 = true := by decide +kernel
private theorem v2 : check cx2 p2 = true := Bool.and_eq_true_iff.mpr ⟨v0,v1⟩
private theorem v3 : check cx3 p3 = true := by decide +kernel
private theorem v4 : check cx4 p4 = true := by decide +kernel
private theorem v5 : check cx5 p5 = true := Bool.and_eq_true_iff.mpr ⟨v3,v4⟩
private theorem v6 : check cx6 p6 = true := by decide +kernel
private theorem v7 : check cx7 p7 = true := by decide +kernel
private theorem v8 : check cx8 p8 = true := Bool.and_eq_true_iff.mpr ⟨v6,v7⟩
private theorem v9 : check cx9 p9 = true := Bool.and_eq_true_iff.mpr ⟨v5,v8⟩
private theorem v10 : check cx10 p10 = true := by decide +kernel
private theorem v11 : check cx11 p11 = true := by decide +kernel
private theorem v12 : check cx12 p12 = true := Bool.and_eq_true_iff.mpr ⟨v10,v11⟩
private theorem v13 : check cx13 p13 = true := Bool.and_eq_true_iff.mpr ⟨v9,v12⟩
private theorem v14 : check cx14 p14 = true := by decide +kernel
private theorem v15 : check cx15 p15 = true := Bool.and_eq_true_iff.mpr ⟨v13,v14⟩
private theorem v16 : check cx16 p16 = true := Bool.and_eq_true_iff.mpr ⟨v2,v15⟩
private theorem v17 : check cx17 p17 = true := by decide +kernel
private theorem v18 : check cx18 p18 = true := by decide +kernel
private theorem v19 : check cx19 p19 = true := by decide +kernel
private theorem v20 : check cx20 p20 = true := Bool.and_eq_true_iff.mpr ⟨v18,v19⟩
private theorem v21 : check cx21 p21 = true := Bool.and_eq_true_iff.mpr ⟨v17,v20⟩
private theorem v22 : check cx22 p22 = true := by decide +kernel
private theorem v23 : check cx23 p23 = true := Bool.and_eq_true_iff.mpr ⟨v21,v22⟩
private theorem v24 : check cx24 p24 = true := Bool.and_eq_true_iff.mpr ⟨v16,v23⟩
private theorem v25 : check cx25 p25 = true := by decide +kernel
private theorem v26 : check cx26 p26 = true := by decide +kernel
private theorem v27 : check cx27 p27 = true := Bool.and_eq_true_iff.mpr ⟨v25,v26⟩
private theorem v28 : check cx28 p28 = true := by decide +kernel
private theorem v29 : check cx29 p29 = true := by decide +kernel
private theorem v30 : check cx30 p30 = true := Bool.and_eq_true_iff.mpr ⟨v28,v29⟩
private theorem v31 : check cx31 p31 = true := Bool.and_eq_true_iff.mpr ⟨v27,v30⟩
private theorem v32 : check cx32 p32 = true := by decide +kernel
private theorem v33 : check cx33 p33 = true := by decide +kernel
private theorem v34 : check cx34 p34 = true := Bool.and_eq_true_iff.mpr ⟨v32,v33⟩
private theorem v35 : check cx35 p35 = true := Bool.and_eq_true_iff.mpr ⟨v31,v34⟩
private theorem v36 : check cx36 p36 = true := by decide +kernel
private theorem v37 : check cx37 p37 = true := by decide +kernel
private theorem v38 : check cx38 p38 = true := Bool.and_eq_true_iff.mpr ⟨v36,v37⟩
private theorem v39 : check cx39 p39 = true := Bool.and_eq_true_iff.mpr ⟨v35,v38⟩
private theorem v40 : check cx40 p40 = true := Bool.and_eq_true_iff.mpr ⟨v24,v39⟩
theorem reject (x : List Int) (h : Holds (stage .c4).model.input x) : False := sound p40 v40 h
end Case4

namespace Case5
private def p0 := Certificate.leaf (weights 21 756150036055297848808242191821216941679964094772660732606262707307655453666485916779142308373266944)
private def p1 := Certificate.leaf (weights 26 1577777528868295412699824253797970554808064999201097900798873257554979459930623413898400113615884694463579064524992103384064)
private def p2 := Certificate.leaf (weights 20 19914224841753192426387069106909848091002459003852983276107245717475412949866071727717574836736)
private def p3 := Certificate.split 12 p1 p2
private def p4 := Certificate.split 17 p0 p3
private def p5 := Certificate.leaf (weights 26 2894745062176318660111128906413755201103546494896818345465943567126965080682086094843980387275291674736315688735959028925440)
private def p6 := Certificate.split 26 p4 p5
private def p7 := Certificate.leaf (weights 23 10275025964613642412933034768240057752090386000386797336334767851452812649430204267975017029845836630551757824)
private def p8 := Certificate.split 27 p6 p7
private def p9 := Certificate.leaf (weights 27 319849459349112029327126725081836863865770058370938584894460507256314093194628308560267207675007946940668606130846259016852637696)
private def p10 := Certificate.leaf (weights 21 1302970963299999791389995868463248838871096591560504044518880251462060210477295566901728641837761024)
private def p11 := Certificate.split 27 p9 p10
private def p12 := Certificate.leaf (weights 25 24035570089403918298545308703818691278958866658896691948317273537128688730870820262280324447993697706313162848766854144)
private def p13 := Certificate.leaf (weights 20 19881759083557096080335572533136653603031910198855116738882566887790490198536928136417545093632)
private def p14 := Certificate.split 5 p12 p13
private def p15 := Certificate.split 6 p11 p14
private def p16 := Certificate.leaf (weights 24 673980677196108194034356179324760121087351807461255833812003629840211110574224611560039843717205257818854918261248)
private def p17 := Certificate.leaf (weights 26 5541531131903887358236677102700519823628891723624079942161080983465463641713755136449070051516150053535259073626400241028096)
private def p18 := Certificate.leaf (weights 20 19881760076283695649381458341215847457613685513886277828848055486244207660551993180216027578880)
private def p19 := Certificate.split 10 p17 p18
private def p20 := Certificate.split 11 p16 p19
private def p21 := Certificate.split 12 p15 p20
private def p22 := Certificate.split 21 p8 p21
private def p23 := Certificate.leaf (weights 23 10275026244583871465528159905786718879037757769795364902972460270556078721543897812002708363002812467473613824)
private def p24 := Certificate.leaf (weights 23 5577833569648134087478523887193077040934456083285151421911100102454836919611209486093494856050601683429949952)
private def p25 := Certificate.split 12 p23 p24
private def p26 := Certificate.leaf (weights 20 19816572937645180571721037762148424949857110563036158183735025014285136926940960479854679098880)
private def p27 := Certificate.leaf (weights 22 85390951830121168854870115281287891345475297807086507318932635863277407605121617245917696926868656162304)
private def p28 := Certificate.leaf (weights 20 19881631768808604818192939574007878369477100139076099810638966216891863607984083459514656948736)
private def p29 := Certificate.split 11 p27 p28
private def p30 := Certificate.leaf (weights 22 85250972047398022146690055394017936480347541417631969187496973027690290851136650462997228550957498958336)
private def p31 := Certificate.split 20 p29 p30
private def p32 := Certificate.split 26 p26 p31
private def p33 := Certificate.split 27 p25 p32
private def p34 := Certificate.split 24 p22 p33
private def cx34 : List Row := (stage .c5).model.input
private def cx33 : List Row := ((splitRow 24).flip :: cx34)
private def cx32 : List Row := ((splitRow 27).flip :: cx33)
private def cx31 : List Row := ((splitRow 26).flip :: cx32)
private def cx30 : List Row := ((splitRow 20).flip :: cx31)
private def cx29 : List Row := (splitRow 20 :: cx31)
private def cx28 : List Row := ((splitRow 11).flip :: cx29)
private def cx27 : List Row := (splitRow 11 :: cx29)
private def cx26 : List Row := (splitRow 26 :: cx32)
private def cx25 : List Row := (splitRow 27 :: cx33)
private def cx24 : List Row := ((splitRow 12).flip :: cx25)
private def cx23 : List Row := (splitRow 12 :: cx25)
private def cx22 : List Row := (splitRow 24 :: cx34)
private def cx21 : List Row := ((splitRow 21).flip :: cx22)
private def cx20 : List Row := ((splitRow 12).flip :: cx21)
private def cx19 : List Row := ((splitRow 11).flip :: cx20)
private def cx18 : List Row := ((splitRow 10).flip :: cx19)
private def cx17 : List Row := (splitRow 10 :: cx19)
private def cx16 : List Row := (splitRow 11 :: cx20)
private def cx15 : List Row := (splitRow 12 :: cx21)
private def cx14 : List Row := ((splitRow 6).flip :: cx15)
private def cx13 : List Row := ((splitRow 5).flip :: cx14)
private def cx12 : List Row := (splitRow 5 :: cx14)
private def cx11 : List Row := (splitRow 6 :: cx15)
private def cx10 : List Row := ((splitRow 27).flip :: cx11)
private def cx9 : List Row := (splitRow 27 :: cx11)
private def cx8 : List Row := (splitRow 21 :: cx22)
private def cx7 : List Row := ((splitRow 27).flip :: cx8)
private def cx6 : List Row := (splitRow 27 :: cx8)
private def cx5 : List Row := ((splitRow 26).flip :: cx6)
private def cx4 : List Row := (splitRow 26 :: cx6)
private def cx3 : List Row := ((splitRow 17).flip :: cx4)
private def cx2 : List Row := ((splitRow 12).flip :: cx3)
private def cx1 : List Row := (splitRow 12 :: cx3)
private def cx0 : List Row := (splitRow 17 :: cx4)
private theorem v0 : check cx0 p0 = true := by decide +kernel
private theorem v1 : check cx1 p1 = true := by decide +kernel
private theorem v2 : check cx2 p2 = true := by decide +kernel
private theorem v3 : check cx3 p3 = true := Bool.and_eq_true_iff.mpr ⟨v1,v2⟩
private theorem v4 : check cx4 p4 = true := Bool.and_eq_true_iff.mpr ⟨v0,v3⟩
private theorem v5 : check cx5 p5 = true := by decide +kernel
private theorem v6 : check cx6 p6 = true := Bool.and_eq_true_iff.mpr ⟨v4,v5⟩
private theorem v7 : check cx7 p7 = true := by decide +kernel
private theorem v8 : check cx8 p8 = true := Bool.and_eq_true_iff.mpr ⟨v6,v7⟩
private theorem v9 : check cx9 p9 = true := by decide +kernel
private theorem v10 : check cx10 p10 = true := by decide +kernel
private theorem v11 : check cx11 p11 = true := Bool.and_eq_true_iff.mpr ⟨v9,v10⟩
private theorem v12 : check cx12 p12 = true := by decide +kernel
private theorem v13 : check cx13 p13 = true := by decide +kernel
private theorem v14 : check cx14 p14 = true := Bool.and_eq_true_iff.mpr ⟨v12,v13⟩
private theorem v15 : check cx15 p15 = true := Bool.and_eq_true_iff.mpr ⟨v11,v14⟩
private theorem v16 : check cx16 p16 = true := by decide +kernel
private theorem v17 : check cx17 p17 = true := by decide +kernel
private theorem v18 : check cx18 p18 = true := by decide +kernel
private theorem v19 : check cx19 p19 = true := Bool.and_eq_true_iff.mpr ⟨v17,v18⟩
private theorem v20 : check cx20 p20 = true := Bool.and_eq_true_iff.mpr ⟨v16,v19⟩
private theorem v21 : check cx21 p21 = true := Bool.and_eq_true_iff.mpr ⟨v15,v20⟩
private theorem v22 : check cx22 p22 = true := Bool.and_eq_true_iff.mpr ⟨v8,v21⟩
private theorem v23 : check cx23 p23 = true := by decide +kernel
private theorem v24 : check cx24 p24 = true := by decide +kernel
private theorem v25 : check cx25 p25 = true := Bool.and_eq_true_iff.mpr ⟨v23,v24⟩
private theorem v26 : check cx26 p26 = true := by decide +kernel
private theorem v27 : check cx27 p27 = true := by decide +kernel
private theorem v28 : check cx28 p28 = true := by decide +kernel
private theorem v29 : check cx29 p29 = true := Bool.and_eq_true_iff.mpr ⟨v27,v28⟩
private theorem v30 : check cx30 p30 = true := by decide +kernel
private theorem v31 : check cx31 p31 = true := Bool.and_eq_true_iff.mpr ⟨v29,v30⟩
private theorem v32 : check cx32 p32 = true := Bool.and_eq_true_iff.mpr ⟨v26,v31⟩
private theorem v33 : check cx33 p33 = true := Bool.and_eq_true_iff.mpr ⟨v25,v32⟩
private theorem v34 : check cx34 p34 = true := Bool.and_eq_true_iff.mpr ⟨v22,v33⟩
theorem reject (x : List Int) (h : Holds (stage .c5).model.input x) : False := sound p34 v34 h
end Case5

namespace Case6
private def p0 := Certificate.leaf (weights 28 74873356544091810748953637763484604316570783066583942640616163536880086342053093150788727308545917362825654906336479195680875137344000)
private def p1 := Certificate.leaf (weights 26 4211671301551764586946552676106730323239067150908333357879772914820336723208691099703868064656900796521679223886181495277056)
private def p2 := Certificate.split 21 p0 p1
private def p3 := Certificate.leaf (weights 25 44091189442009060663690175368433486106205930122252698035338241847077212363436919579182559998569921894652944810472704000)
private def p4 := Certificate.leaf (weights 17 70402152122039517287293743288456751475555511103481119028110775504715655346717184)
private def p5 := Certificate.leaf (weights 23 5577833710183265128867833795581973409079937149719938476981673898500262267785278898336946329990158232494080512)
private def p6 := Certificate.split 11 p4 p5
private def p7 := Certificate.split 17 p3 p6
private def p8 := Certificate.split 13 p2 p7
private def p9 := Certificate.leaf (weights 21 2388052182239541706576075796900166481584811009945970276658420563294784302693011633712224161855769600)
private def p10 := Certificate.leaf (weights 28 35124449951389410960628338469963988317032218839495797804702035089656654847001525147104684800950744626277901642132880696038922404305408)
private def p11 := Certificate.leaf (weights 26 4211712595330432636989320701174239069168660264944611065689312131202395584055171394193981953612352251761834505471613212886528)
private def p12 := Certificate.split 11 p10 p11
private def p13 := Certificate.split 26 p9 p12
private def p14 := Certificate.split 27 p8 p13
private def cx14 : List Row := (stage .c6).model.input
private def cx13 : List Row := ((splitRow 27).flip :: cx14)
private def cx12 : List Row := ((splitRow 26).flip :: cx13)
private def cx11 : List Row := ((splitRow 11).flip :: cx12)
private def cx10 : List Row := (splitRow 11 :: cx12)
private def cx9 : List Row := (splitRow 26 :: cx13)
private def cx8 : List Row := (splitRow 27 :: cx14)
private def cx7 : List Row := ((splitRow 13).flip :: cx8)
private def cx6 : List Row := ((splitRow 17).flip :: cx7)
private def cx5 : List Row := ((splitRow 11).flip :: cx6)
private def cx4 : List Row := (splitRow 11 :: cx6)
private def cx3 : List Row := (splitRow 17 :: cx7)
private def cx2 : List Row := (splitRow 13 :: cx8)
private def cx1 : List Row := ((splitRow 21).flip :: cx2)
private def cx0 : List Row := (splitRow 21 :: cx2)
private theorem v0 : check cx0 p0 = true := by decide +kernel
private theorem v1 : check cx1 p1 = true := by decide +kernel
private theorem v2 : check cx2 p2 = true := Bool.and_eq_true_iff.mpr ⟨v0,v1⟩
private theorem v3 : check cx3 p3 = true := by decide +kernel
private theorem v4 : check cx4 p4 = true := by decide +kernel
private theorem v5 : check cx5 p5 = true := by decide +kernel
private theorem v6 : check cx6 p6 = true := Bool.and_eq_true_iff.mpr ⟨v4,v5⟩
private theorem v7 : check cx7 p7 = true := Bool.and_eq_true_iff.mpr ⟨v3,v6⟩
private theorem v8 : check cx8 p8 = true := Bool.and_eq_true_iff.mpr ⟨v2,v7⟩
private theorem v9 : check cx9 p9 = true := by decide +kernel
private theorem v10 : check cx10 p10 = true := by decide +kernel
private theorem v11 : check cx11 p11 = true := by decide +kernel
private theorem v12 : check cx12 p12 = true := Bool.and_eq_true_iff.mpr ⟨v10,v11⟩
private theorem v13 : check cx13 p13 = true := Bool.and_eq_true_iff.mpr ⟨v9,v12⟩
private theorem v14 : check cx14 p14 = true := Bool.and_eq_true_iff.mpr ⟨v8,v13⟩
theorem reject (x : List Int) (h : Holds (stage .c6).model.input x) : False := sound p14 v14 h
end Case6

namespace Case7
private def p0 := Certificate.leaf (weights 22 156644471878338004244463395848393785719481333700108461356700673441550619903647915838117745383762825380864)
private def p1 := Certificate.leaf (weights 26 2892162772587199478144022987455859829849727813924545720968407627847217057962415779495399859653901209282134747216149081031680)
private def p2 := Certificate.leaf (weights 22 85110981592920428829573552732212307676203398457103301823947661189354187950993859249401321434874109821440)
private def p3 := Certificate.split 12 p1 p2
private def p4 := Certificate.split 21 p0 p3
private def p5 := Certificate.leaf (weights 19 301879575569203029293912605788610432894051686922060080371194806094840782472765742564575232)
private def p6 := Certificate.leaf (weights 20 19881759083435676958704950223519150925476090999119507221305324461920080814850792403895505191424)
private def p7 := Certificate.leaf (weights 19 303371568016640773104399139230069843768420221838617030157384543624729604546424717053133312)
private def p8 := Certificate.split 20 p6 p7
private def p9 := Certificate.leaf (weights 26 4216867086361975147346530264458846933541621173821360591765451787431870711545720399532737470850691861040321336719943323944448)
private def p10 := Certificate.split 13 p8 p9
private def p11 := Certificate.leaf (weights 22 85390951830121168854870115281284357597425024945570203013756555848394872876700537651844877327012072588800)
private def p12 := Certificate.leaf (weights 20 19881631768808604818192939574007878356922800885869910226837638524960507513020840731374012924416)
private def p13 := Certificate.split 11 p11 p12
private def p14 := Certificate.leaf (weights 22 85250972047398022146690055394017936426426825324774831477322356548753930192965242107659004907710226432512)
private def p15 := Certificate.split 20 p13 p14
private def p16 := Certificate.split 24 p10 p15
private def p17 := Certificate.split 26 p5 p16
private def p18 := Certificate.split 27 p4 p17
private def cx18 : List Row := (stage .c7).model.input
private def cx17 : List Row := ((splitRow 27).flip :: cx18)
private def cx16 : List Row := ((splitRow 26).flip :: cx17)
private def cx15 : List Row := ((splitRow 24).flip :: cx16)
private def cx14 : List Row := ((splitRow 20).flip :: cx15)
private def cx13 : List Row := (splitRow 20 :: cx15)
private def cx12 : List Row := ((splitRow 11).flip :: cx13)
private def cx11 : List Row := (splitRow 11 :: cx13)
private def cx10 : List Row := (splitRow 24 :: cx16)
private def cx9 : List Row := ((splitRow 13).flip :: cx10)
private def cx8 : List Row := (splitRow 13 :: cx10)
private def cx7 : List Row := ((splitRow 20).flip :: cx8)
private def cx6 : List Row := (splitRow 20 :: cx8)
private def cx5 : List Row := (splitRow 26 :: cx17)
private def cx4 : List Row := (splitRow 27 :: cx18)
private def cx3 : List Row := ((splitRow 21).flip :: cx4)
private def cx2 : List Row := ((splitRow 12).flip :: cx3)
private def cx1 : List Row := (splitRow 12 :: cx3)
private def cx0 : List Row := (splitRow 21 :: cx4)
private theorem v0 : check cx0 p0 = true := by decide +kernel
private theorem v1 : check cx1 p1 = true := by decide +kernel
private theorem v2 : check cx2 p2 = true := by decide +kernel
private theorem v3 : check cx3 p3 = true := Bool.and_eq_true_iff.mpr ⟨v1,v2⟩
private theorem v4 : check cx4 p4 = true := Bool.and_eq_true_iff.mpr ⟨v0,v3⟩
private theorem v5 : check cx5 p5 = true := by decide +kernel
private theorem v6 : check cx6 p6 = true := by decide +kernel
private theorem v7 : check cx7 p7 = true := by decide +kernel
private theorem v8 : check cx8 p8 = true := Bool.and_eq_true_iff.mpr ⟨v6,v7⟩
private theorem v9 : check cx9 p9 = true := by decide +kernel
private theorem v10 : check cx10 p10 = true := Bool.and_eq_true_iff.mpr ⟨v8,v9⟩
private theorem v11 : check cx11 p11 = true := by decide +kernel
private theorem v12 : check cx12 p12 = true := by decide +kernel
private theorem v13 : check cx13 p13 = true := Bool.and_eq_true_iff.mpr ⟨v11,v12⟩
private theorem v14 : check cx14 p14 = true := by decide +kernel
private theorem v15 : check cx15 p15 = true := Bool.and_eq_true_iff.mpr ⟨v13,v14⟩
private theorem v16 : check cx16 p16 = true := Bool.and_eq_true_iff.mpr ⟨v10,v15⟩
private theorem v17 : check cx17 p17 = true := Bool.and_eq_true_iff.mpr ⟨v5,v16⟩
private theorem v18 : check cx18 p18 = true := Bool.and_eq_true_iff.mpr ⟨v4,v17⟩
theorem reject (x : List Int) (h : Holds (stage .c7).model.input x) : False := sound p18 v18 h
end Case7

namespace Case8
private def p0 := Certificate.leaf (weights 22 49275093485678876921964493483109125381220920682376102961122051121795720052120295111020022866436499243776)
private def p1 := Certificate.leaf (weights 27 189538760164570589009021214637912257365059089278760312220230168320090480695942610907609765635891175519629120027383089471961498624)
private def p2 := Certificate.split 21 p0 p1
private def p3 := Certificate.leaf (weights 26 5533784106134532532536618116436874357392781299337738821047328989662585361143514899618632006105302016529946991794382444759040)
private def p4 := Certificate.split 24 p2 p3
private def p5 := Certificate.leaf (weights 25 84439459448041861496859763689986411664642543283337011327306727666499648715985939375012391785007786509615683450748077056)
private def p6 := Certificate.leaf (weights 25 44091189441880586105591495706421948549141851435092693182897803929038665199295595488457846723337734202616864634793165824)
private def p7 := Certificate.split 25 p5 p6
private def p8 := Certificate.split 26 p4 p7
private def p9 := Certificate.leaf (weights 25 84439460049268762546974887623952682074674917142391678345595642582376353115792456713953916016511109085350652957557851136)
private def p10 := Certificate.leaf (weights 24 672778049120591036484385017382576226041164408653216217030420245525195638240382472495518325876968115257881349129216)
private def p11 := Certificate.split 25 p9 p10
private def p12 := Certificate.leaf (weights 28 35124449951389410960628338460789853866889527051295492124102809042381538763685457232833895341857027251841334557361975689247247833307648)
private def p13 := Certificate.leaf (weights 26 2228514427603264662563361711945408603156545817411869555047425191652775013555062220904730130528788198720735212750645099561728)
private def p14 := Certificate.split 11 p12 p13
private def p15 := Certificate.split 26 p11 p14
private def p16 := Certificate.split 27 p8 p15
private def cx16 : List Row := (stage .c8).model.input
private def cx15 : List Row := ((splitRow 27).flip :: cx16)
private def cx14 : List Row := ((splitRow 26).flip :: cx15)
private def cx13 : List Row := ((splitRow 11).flip :: cx14)
private def cx12 : List Row := (splitRow 11 :: cx14)
private def cx11 : List Row := (splitRow 26 :: cx15)
private def cx10 : List Row := ((splitRow 25).flip :: cx11)
private def cx9 : List Row := (splitRow 25 :: cx11)
private def cx8 : List Row := (splitRow 27 :: cx16)
private def cx7 : List Row := ((splitRow 26).flip :: cx8)
private def cx6 : List Row := ((splitRow 25).flip :: cx7)
private def cx5 : List Row := (splitRow 25 :: cx7)
private def cx4 : List Row := (splitRow 26 :: cx8)
private def cx3 : List Row := ((splitRow 24).flip :: cx4)
private def cx2 : List Row := (splitRow 24 :: cx4)
private def cx1 : List Row := ((splitRow 21).flip :: cx2)
private def cx0 : List Row := (splitRow 21 :: cx2)
private theorem v0 : check cx0 p0 = true := by decide +kernel
private theorem v1 : check cx1 p1 = true := by decide +kernel
private theorem v2 : check cx2 p2 = true := Bool.and_eq_true_iff.mpr ⟨v0,v1⟩
private theorem v3 : check cx3 p3 = true := by decide +kernel
private theorem v4 : check cx4 p4 = true := Bool.and_eq_true_iff.mpr ⟨v2,v3⟩
private theorem v5 : check cx5 p5 = true := by decide +kernel
private theorem v6 : check cx6 p6 = true := by decide +kernel
private theorem v7 : check cx7 p7 = true := Bool.and_eq_true_iff.mpr ⟨v5,v6⟩
private theorem v8 : check cx8 p8 = true := Bool.and_eq_true_iff.mpr ⟨v4,v7⟩
private theorem v9 : check cx9 p9 = true := by decide +kernel
private theorem v10 : check cx10 p10 = true := by decide +kernel
private theorem v11 : check cx11 p11 = true := Bool.and_eq_true_iff.mpr ⟨v9,v10⟩
private theorem v12 : check cx12 p12 = true := by decide +kernel
private theorem v13 : check cx13 p13 = true := by decide +kernel
private theorem v14 : check cx14 p14 = true := Bool.and_eq_true_iff.mpr ⟨v12,v13⟩
private theorem v15 : check cx15 p15 = true := Bool.and_eq_true_iff.mpr ⟨v11,v14⟩
private theorem v16 : check cx16 p16 = true := Bool.and_eq_true_iff.mpr ⟨v8,v15⟩
theorem reject (x : List Int) (h : Holds (stage .c8).model.input x) : False := sound p16 v16 h
end Case8

namespace Case9
private def p0 := Certificate.leaf (weights 24 672778131721115614041636574250189941675914422234197241488958810788288715644682271236307605844286740011089873929216)
private def p1 := Certificate.leaf (weights 21 1296554267242220554284241497075422757046310722792505759443585923009323744472870965474780251773010432)
private def p2 := Certificate.split 27 p0 p1
private def p3 := Certificate.leaf (weights 21 1298690417377286228994283644079027841526605941534574952688716912882934273997294751544541085182264320)
private def p4 := Certificate.leaf (weights 28 103277883903972405798928445846130670256212073060791244738978852624221501609605808743523294763379373933944879894434630548520417794008064)
private def p5 := Certificate.split 1 p3 p4
private def p6 := Certificate.leaf (weights 24 673379422807790700612129565980320242047924456311691577122514330699002998376545978469970655635261146941860222141696)
private def p7 := Certificate.leaf (weights 27 189708695437341445731308289816334736625358281723491981649294501903102813312223819036622097611150356686400828037668967340704858624)
private def p8 := Certificate.leaf (weights 22 156924448532136641381116087938065559145899423572819134334033424847413265387278345509229313474849499317248)
private def p9 := Certificate.split 12 p7 p8
private def p10 := Certificate.split 24 p6 p9
private def p11 := Certificate.split 11 p5 p10
private def p12 := Certificate.split 5 p2 p11
private def cx12 : List Row := (stage .c9).model.input
private def cx11 : List Row := ((splitRow 5).flip :: cx12)
private def cx10 : List Row := ((splitRow 11).flip :: cx11)
private def cx9 : List Row := ((splitRow 24).flip :: cx10)
private def cx8 : List Row := ((splitRow 12).flip :: cx9)
private def cx7 : List Row := (splitRow 12 :: cx9)
private def cx6 : List Row := (splitRow 24 :: cx10)
private def cx5 : List Row := (splitRow 11 :: cx11)
private def cx4 : List Row := ((splitRow 1).flip :: cx5)
private def cx3 : List Row := (splitRow 1 :: cx5)
private def cx2 : List Row := (splitRow 5 :: cx12)
private def cx1 : List Row := ((splitRow 27).flip :: cx2)
private def cx0 : List Row := (splitRow 27 :: cx2)
private theorem v0 : check cx0 p0 = true := by decide +kernel
private theorem v1 : check cx1 p1 = true := by decide +kernel
private theorem v2 : check cx2 p2 = true := Bool.and_eq_true_iff.mpr ⟨v0,v1⟩
private theorem v3 : check cx3 p3 = true := by decide +kernel
private theorem v4 : check cx4 p4 = true := by decide +kernel
private theorem v5 : check cx5 p5 = true := Bool.and_eq_true_iff.mpr ⟨v3,v4⟩
private theorem v6 : check cx6 p6 = true := by decide +kernel
private theorem v7 : check cx7 p7 = true := by decide +kernel
private theorem v8 : check cx8 p8 = true := by decide +kernel
private theorem v9 : check cx9 p9 = true := Bool.and_eq_true_iff.mpr ⟨v7,v8⟩
private theorem v10 : check cx10 p10 = true := Bool.and_eq_true_iff.mpr ⟨v6,v9⟩
private theorem v11 : check cx11 p11 = true := Bool.and_eq_true_iff.mpr ⟨v5,v10⟩
private theorem v12 : check cx12 p12 = true := Bool.and_eq_true_iff.mpr ⟨v2,v11⟩
theorem reject (x : List Int) (h : Holds (stage .c9).model.input x) : False := sound p12 v12 h
end Case9

namespace Case10
private def p0 := Certificate.leaf (weights 24 672778131688219954801095570621607359907909300258538841417854040315686065700985264514306234439741461294016444302848)
private def p1 := Certificate.leaf (weights 24 980610983904722615413922917068141679215183648525975417394061585518849898291331747849837199443861990283157214135808)
private def p2 := Certificate.split 16 p0 p1
private def p3 := Certificate.leaf (weights 18 2678795215385997319505928456001714647578197584876704105030878948198691884032050921984)
private def p4 := Certificate.leaf (weights 28 29468074818590975997128145629724481972821954409329686550706512992381136146465824360957070762663358099470362175222216100738862055295488)
private def p5 := Certificate.split 17 p3 p4
private def p6 := Certificate.leaf (weights 27 362831305487941721579444634058626473721713022919410310909398336188123793680194792707910187064152050257083726722598119816963360768)
private def p7 := Certificate.split 26 p5 p6
private def p8 := Certificate.leaf (weights 27 276017474515463351262202690455492968551201755101447824391781489471734710424199789510443727814767036169843355490712953861999494656)
private def p9 := Certificate.split 11 p7 p8
private def p10 := Certificate.split 27 p2 p9
private def p11 := Certificate.leaf (weights 21 1296562610947547582651496439896044353769078459000956769348591252459969192469639664731876999865369600)
private def p12 := Certificate.leaf (weights 20 19816445123630754827500172330196309150632868556642408329926445224885332726498565797603505668608)
private def p13 := Certificate.leaf (weights 24 1596868612848840521917504365055047168573720694758999183797160236652872252455917781642647778887117730771097706629632)
private def p14 := Certificate.split 25 p12 p13
private def p15 := Certificate.split 27 p11 p14
private def p16 := Certificate.leaf (weights 27 362832627640069347788747422415148406242291988540721354667785328570808770910152689527208713892896305485920876438210693741515182080)
private def p17 := Certificate.leaf (weights 25 84478865061755409366736045540592300238534382889345931368205479705804727037586864125008922232425084488133689759882086400)
private def p18 := Certificate.split 24 p16 p17
private def p19 := Certificate.leaf (weights 22 85111513453301256758202601921471069744086323658883891540520420527172124103375259483159722454045960504320)
private def p20 := Certificate.leaf (weights 24 365548919204004980580288894749539412583963003891813407184655883579558245360906770857091891242046718680465678598656)
private def p21 := Certificate.split 24 p19 p20
private def p22 := Certificate.split 25 p18 p21
private def p23 := Certificate.split 26 p15 p22
private def p24 := Certificate.split 20 p10 p23
private def cx24 : List Row := (stage .c10).model.input
private def cx23 : List Row := ((splitRow 20).flip :: cx24)
private def cx22 : List Row := ((splitRow 26).flip :: cx23)
private def cx21 : List Row := ((splitRow 25).flip :: cx22)
private def cx20 : List Row := ((splitRow 24).flip :: cx21)
private def cx19 : List Row := (splitRow 24 :: cx21)
private def cx18 : List Row := (splitRow 25 :: cx22)
private def cx17 : List Row := ((splitRow 24).flip :: cx18)
private def cx16 : List Row := (splitRow 24 :: cx18)
private def cx15 : List Row := (splitRow 26 :: cx23)
private def cx14 : List Row := ((splitRow 27).flip :: cx15)
private def cx13 : List Row := ((splitRow 25).flip :: cx14)
private def cx12 : List Row := (splitRow 25 :: cx14)
private def cx11 : List Row := (splitRow 27 :: cx15)
private def cx10 : List Row := (splitRow 20 :: cx24)
private def cx9 : List Row := ((splitRow 27).flip :: cx10)
private def cx8 : List Row := ((splitRow 11).flip :: cx9)
private def cx7 : List Row := (splitRow 11 :: cx9)
private def cx6 : List Row := ((splitRow 26).flip :: cx7)
private def cx5 : List Row := (splitRow 26 :: cx7)
private def cx4 : List Row := ((splitRow 17).flip :: cx5)
private def cx3 : List Row := (splitRow 17 :: cx5)
private def cx2 : List Row := (splitRow 27 :: cx10)
private def cx1 : List Row := ((splitRow 16).flip :: cx2)
private def cx0 : List Row := (splitRow 16 :: cx2)
private theorem v0 : check cx0 p0 = true := by decide +kernel
private theorem v1 : check cx1 p1 = true := by decide +kernel
private theorem v2 : check cx2 p2 = true := Bool.and_eq_true_iff.mpr ⟨v0,v1⟩
private theorem v3 : check cx3 p3 = true := by decide +kernel
private theorem v4 : check cx4 p4 = true := by decide +kernel
private theorem v5 : check cx5 p5 = true := Bool.and_eq_true_iff.mpr ⟨v3,v4⟩
private theorem v6 : check cx6 p6 = true := by decide +kernel
private theorem v7 : check cx7 p7 = true := Bool.and_eq_true_iff.mpr ⟨v5,v6⟩
private theorem v8 : check cx8 p8 = true := by decide +kernel
private theorem v9 : check cx9 p9 = true := Bool.and_eq_true_iff.mpr ⟨v7,v8⟩
private theorem v10 : check cx10 p10 = true := Bool.and_eq_true_iff.mpr ⟨v2,v9⟩
private theorem v11 : check cx11 p11 = true := by decide +kernel
private theorem v12 : check cx12 p12 = true := by decide +kernel
private theorem v13 : check cx13 p13 = true := by decide +kernel
private theorem v14 : check cx14 p14 = true := Bool.and_eq_true_iff.mpr ⟨v12,v13⟩
private theorem v15 : check cx15 p15 = true := Bool.and_eq_true_iff.mpr ⟨v11,v14⟩
private theorem v16 : check cx16 p16 = true := by decide +kernel
private theorem v17 : check cx17 p17 = true := by decide +kernel
private theorem v18 : check cx18 p18 = true := Bool.and_eq_true_iff.mpr ⟨v16,v17⟩
private theorem v19 : check cx19 p19 = true := by decide +kernel
private theorem v20 : check cx20 p20 = true := by decide +kernel
private theorem v21 : check cx21 p21 = true := Bool.and_eq_true_iff.mpr ⟨v19,v20⟩
private theorem v22 : check cx22 p22 = true := Bool.and_eq_true_iff.mpr ⟨v18,v21⟩
private theorem v23 : check cx23 p23 = true := Bool.and_eq_true_iff.mpr ⟨v15,v22⟩
private theorem v24 : check cx24 p24 = true := Bool.and_eq_true_iff.mpr ⟨v10,v23⟩
theorem reject (x : List Int) (h : Holds (stage .c10).model.input x) : False := sound p24 v24 h
end Case10

namespace Case11
private def p0 := Certificate.leaf (weights 28 4292150056442701357701473066650956896777767146071524462134391337174851810425677549639384671046962717486865200787217394345499800175360)
private def p1 := Certificate.leaf (weights 28 7131363823222415773909167945999292127607319757313258946172340867154172382265867491327827244941318263369758179346035782217003838800384)
private def p2 := Certificate.split 29 p0 p1
private def p3 := Certificate.leaf (weights 35 184393002762799752880457168523754503128514215001938795253422135772289251634589658623815396286398723399069334104415843610716617310105333945052494602527163892837776428032)
private def p4 := Certificate.split 25 p2 p3
private def p5 := Certificate.leaf (weights 30 55018194614574176322853766655333485767311054939957958136488070070997300018682519842859209281742561118514401152956550190855416204653441709048832)
private def p6 := Certificate.leaf (weights 30 55017639309932909365048692840984848910340155179073363559890085070797810914609973278094570353612418002098442806029865475017231448591292187083776)
private def p7 := Certificate.split 25 p5 p6
private def p8 := Certificate.leaf (weights 29 1211652453237525231099577493314044014796184993004357148663768332687829295326527274480858375889257396842348530617987604223463563459148448768)
private def p9 := Certificate.leaf (weights 29 467361059562027196382720675925982836365021061725923122632915375543734200962084041360864997878524189826918915660462632661731405613506822656)
private def p10 := Certificate.split 30 p8 p9
private def p11 := Certificate.split 31 p7 p10
private def p12 := Certificate.split 32 p4 p11
private def p13 := Certificate.leaf (weights 28 12809919803225718393623383461410024060887164932342283262854982917115097802753192308844321892229013686480423990874652791359190593505280)
private def p14 := Certificate.leaf (weights 32 445796712857634716206778711266431549210177400383162711965306914040978831338446971955484323041311495645943430047903846790530790894435587464586368733218816)
private def p15 := Certificate.split 32 p13 p14
private def p16 := Certificate.leaf (weights 29 1211652331238366355516149271937693068583264089931775777688839375414306634687329332059899413716149864852638239687680800052039380831385487872)
private def p17 := Certificate.leaf (weights 30 55065457308399659219090432770676527454841162187451231541224389510857172568711840481715092293096992859173580274781520184204408310871956018759680)
private def p18 := Certificate.leaf (weights 27 109155121258969094871090468667412690364837241801129166838514880845425441538876114342552948657525121763534116470484163366507054336)
private def p19 := Certificate.leaf (weights 31 3611891844150437077734424229505009615120239116678021231530154682920368182838153735334801263650456028100993451793124136787636630029603435908517921792)
private def p20 := Certificate.split 20 p18 p19
private def p21 := Certificate.split 13 p17 p20
private def p22 := Certificate.split 24 p16 p21
private def p23 := Certificate.split 25 p15 p22
private def p24 := Certificate.leaf (weights 27 108985847032238033062102426474958421843299742240993748939636889525030826666513184393438228522731660297277290938894749255772210688)
private def p25 := Certificate.leaf (weights 27 195631775003853505146883712118784857225295871906775941740940453867152602970165149890884382351032294462380379583679968863116657664)
private def p26 := Certificate.split 25 p24 p25
private def p27 := Certificate.leaf (weights 29 1211646774721656022718669536876452426804892928667057324843751558392273150587607945905693033366077197292506729729394387711209856284900787712)
private def p28 := Certificate.split 32 p26 p27
private def p29 := Certificate.leaf (weights 32 236299710758128136684368751458243333092908406921449420065592408787592285993314513582296702498449826137869549278037223693965416230274041769048421720721408)
private def p30 := Certificate.leaf (weights 26 1662992405439593930227106309789235768226049921037587283870018077255093010583321014345403776691836907323432847353023454840320)
private def p31 := Certificate.leaf (weights 31 3608794103552716695775218612222202615679379890449536276945922408725098247661532583162409342885651861537190059980591898111403075184208336433629430784)
private def p32 := Certificate.split 25 p30 p31
private def p33 := Certificate.split 28 p29 p32
private def p34 := Certificate.split 31 p28 p33
private def p35 := Certificate.split 33 p23 p34
private def p36 := Certificate.split 35 p12 p35
private def p37 := Certificate.leaf (weights 29 654161251327485950001743856201215772305973810330046652603934058144807806551708599133452649551778298152510762801931909580709484012826067968)
private def p38 := Certificate.leaf (weights 30 55065457308144655852470910557181492797303842013761896481365644592184353235847871791206990237940701507515989241008202578332416351718190755152896)
private def p39 := Certificate.split 32 p37 p38
private def p40 := Certificate.leaf (weights 29 1211646819173215741656743733223551445093956375453488547519242307068447409135181359403487603623032464811368030531054050694342062860981569024)
private def p41 := Certificate.split 12 p39 p40
private def p42 := Certificate.leaf (weights 27 109154457620908041173864454080051028869070215290402918213442623299985505458125049558878641297346408332123372708185036323654140928)
private def p43 := Certificate.leaf (weights 28 12832104883915643202392457153458551654483406477936984977638863135217799172007022943096230642026958564075069364892211958468093625304064)
private def p44 := Certificate.split 7 p42 p43
private def p45 := Certificate.leaf (weights 33 18932052711167492774074393026799014883264270580044340955223821762894517907538916217493109607528310969219699689937470964463766909152086859486458883794096162048)
private def p46 := Certificate.split 21 p44 p45
private def p47 := Certificate.leaf (weights 18 2944393899039838259255740255845897784179195982558233310135463408179429256491142545920)
private def p48 := Certificate.leaf (weights 28 7142455855872520713446107156546139199555222968192592791396153544231184625125357186561136754305834579503634932187935082745781498741248)
private def p49 := Certificate.split 12 p47 p48
private def p50 := Certificate.split 13 p46 p49
private def p51 := Certificate.split 14 p41 p50
private def p52 := Certificate.leaf (weights 29 1211652464328204007582561116983099088683944228704327655877208860112052280302398493961636560896371525540604229589121230802538086231045112832)
private def p53 := Certificate.leaf (weights 29 467361059518704240168722477350108176402089098538513779288864471949013704766063151036848436183384523402217400173532147802820652902121538048)
private def p54 := Certificate.split 30 p52 p53
private def p55 := Certificate.leaf (weights 32 655499946936399142262167031851665943189781083485243520315360531684638942513550234826208358481424727845877159477893371794902779254812557666446241960104960)
private def p56 := Certificate.leaf (weights 28 12820926037447467144736849612952368786698404457694129441082609085000654256246854506802983942499295325681812730051542822680606170743808)
private def p57 := Certificate.split 14 p55 p56
private def p58 := Certificate.leaf (weights 25 25375253934540344485999121925563461323892375462658117921043843876407254272409634766341079244281826839646619942879560704)
private def p59 := Certificate.leaf (weights 29 468814825694418645635971701278047690969198832899194438037198895897882323142333333186372302965641285136158739927240574447092909770983670784)
private def p60 := Certificate.leaf (weights 31 2013556776740434187454304656743807988817146268672135234841727575691257167005263190033822411696249566389181412328507743727498534719466240521441182208)
private def p61 := Certificate.split 14 p59 p60
private def p62 := Certificate.split 29 p58 p61
private def p63 := Certificate.split 31 p57 p62
private def p64 := Certificate.split 32 p54 p63
private def p65 := Certificate.split 33 p51 p64
private def p66 := Certificate.leaf (weights 31 3608770000693875809723442315542383953587336340779877645606626949816670926156215412306003912550911622554666056577334682905381958407934919996390573568)
private def p67 := Certificate.leaf (weights 28 12821007098686786047317171301585265007839756564234752892342832264623984673367681669959946817266237789350740294385583887117252856710144)
private def p68 := Certificate.split 31 p66 p67
private def p69 := Certificate.leaf (weights 25 25375232290059980931105916377210205308520622196960267678413211798201998665435679577066291419292103662029020151123346432)
private def p70 := Certificate.leaf (weights 27 368923669660697269559620153427402319079675810917852290318495740140622436221450510984961049321441877063147136053059636391051331584)
private def p71 := Certificate.split 31 p69 p70
private def p72 := Certificate.split 33 p68 p71
private def p73 := Certificate.leaf (weights 30 103795518632106397874149421757992108718496389921659297887155874345411523682197865914221479424696380769032761492765731424074819417913137452617728)
private def p74 := Certificate.leaf (weights 29 839508264603220619847629231527039633642635858739328948704354725806944082595995939830639141160348582803533228796376684416750452258319172608)
private def p75 := Certificate.split 6 p73 p74
private def p76 := Certificate.split 19 p72 p75
private def p77 := Certificate.leaf (weights 33 42945855502309548255555746361242748073638759607242647693386789636671104294258789931542494420458121118659678332419048348226191642068407283161904371702631046144)
private def p78 := Certificate.leaf (weights 27 108985883194375012849734134431118994711979208324133018924290754047390057473655888083337298271222740922648437869827773709890421760)
private def p79 := Certificate.leaf (weights 29 1584526452596469804634013955818506800242799425101015350120973484164128390190092731580523503021555396031999623488316046052539739822562019328)
private def p80 := Certificate.split 31 p78 p79
private def p81 := Certificate.split 33 p77 p80
private def p82 := Certificate.leaf (weights 22 90151013891710659573703513942372648732479011742507035299464190162661025574186302479200745402168571463168)
private def p83 := Certificate.leaf (weights 34 3715174782839909150071209716660830692040773656118393061814882383142974006324230737212419687945667799351737646866181254273610801426417079727759948072906610528292864)
private def p84 := Certificate.split 5 p82 p83
private def p85 := Certificate.leaf (weights 25 25414502627904458032208658365085344775845513399687023944331204292759762318882520110443249891309594485168238139344486912)
private def p86 := Certificate.leaf (weights 30 30724249143581374892470186090254709134888563384568573259136385021655810328375785476205765016489962245781748595189658506703647158202048656310784)
private def p87 := Certificate.split 25 p85 p86
private def p88 := Certificate.leaf (weights 27 195633135829877663667154831398630571755502982849279462142155816456124741401398293350235043565882972014774632576512765851808629760)
private def p89 := Certificate.split 14 p87 p88
private def p90 := Certificate.split 29 p84 p89
private def p91 := Certificate.split 19 p81 p90
private def p92 := Certificate.split 32 p76 p91
private def p93 := Certificate.split 35 p65 p92
private def p94 := Certificate.split 34 p36 p93
private def cx94 : List Row := (stage .c11).model.input
private def cx93 : List Row := ((splitRow 34).flip :: cx94)
private def cx92 : List Row := ((splitRow 35).flip :: cx93)
private def cx91 : List Row := ((splitRow 32).flip :: cx92)
private def cx90 : List Row := ((splitRow 19).flip :: cx91)
private def cx89 : List Row := ((splitRow 29).flip :: cx90)
private def cx88 : List Row := ((splitRow 14).flip :: cx89)
private def cx87 : List Row := (splitRow 14 :: cx89)
private def cx86 : List Row := ((splitRow 25).flip :: cx87)
private def cx85 : List Row := (splitRow 25 :: cx87)
private def cx84 : List Row := (splitRow 29 :: cx90)
private def cx83 : List Row := ((splitRow 5).flip :: cx84)
private def cx82 : List Row := (splitRow 5 :: cx84)
private def cx81 : List Row := (splitRow 19 :: cx91)
private def cx80 : List Row := ((splitRow 33).flip :: cx81)
private def cx79 : List Row := ((splitRow 31).flip :: cx80)
private def cx78 : List Row := (splitRow 31 :: cx80)
private def cx77 : List Row := (splitRow 33 :: cx81)
private def cx76 : List Row := (splitRow 32 :: cx92)
private def cx75 : List Row := ((splitRow 19).flip :: cx76)
private def cx74 : List Row := ((splitRow 6).flip :: cx75)
private def cx73 : List Row := (splitRow 6 :: cx75)
private def cx72 : List Row := (splitRow 19 :: cx76)
private def cx71 : List Row := ((splitRow 33).flip :: cx72)
private def cx70 : List Row := ((splitRow 31).flip :: cx71)
private def cx69 : List Row := (splitRow 31 :: cx71)
private def cx68 : List Row := (splitRow 33 :: cx72)
private def cx67 : List Row := ((splitRow 31).flip :: cx68)
private def cx66 : List Row := (splitRow 31 :: cx68)
private def cx65 : List Row := (splitRow 35 :: cx93)
private def cx64 : List Row := ((splitRow 33).flip :: cx65)
private def cx63 : List Row := ((splitRow 32).flip :: cx64)
private def cx62 : List Row := ((splitRow 31).flip :: cx63)
private def cx61 : List Row := ((splitRow 29).flip :: cx62)
private def cx60 : List Row := ((splitRow 14).flip :: cx61)
private def cx59 : List Row := (splitRow 14 :: cx61)
private def cx58 : List Row := (splitRow 29 :: cx62)
private def cx57 : List Row := (splitRow 31 :: cx63)
private def cx56 : List Row := ((splitRow 14).flip :: cx57)
private def cx55 : List Row := (splitRow 14 :: cx57)
private def cx54 : List Row := (splitRow 32 :: cx64)
private def cx53 : List Row := ((splitRow 30).flip :: cx54)
private def cx52 : List Row := (splitRow 30 :: cx54)
private def cx51 : List Row := (splitRow 33 :: cx65)
private def cx50 : List Row := ((splitRow 14).flip :: cx51)
private def cx49 : List Row := ((splitRow 13).flip :: cx50)
private def cx48 : List Row := ((splitRow 12).flip :: cx49)
private def cx47 : List Row := (splitRow 12 :: cx49)
private def cx46 : List Row := (splitRow 13 :: cx50)
private def cx45 : List Row := ((splitRow 21).flip :: cx46)
private def cx44 : List Row := (splitRow 21 :: cx46)
private def cx43 : List Row := ((splitRow 7).flip :: cx44)
private def cx42 : List Row := (splitRow 7 :: cx44)
private def cx41 : List Row := (splitRow 14 :: cx51)
private def cx40 : List Row := ((splitRow 12).flip :: cx41)
private def cx39 : List Row := (splitRow 12 :: cx41)
private def cx38 : List Row := ((splitRow 32).flip :: cx39)
private def cx37 : List Row := (splitRow 32 :: cx39)
private def cx36 : List Row := (splitRow 34 :: cx94)
private def cx35 : List Row := ((splitRow 35).flip :: cx36)
private def cx34 : List Row := ((splitRow 33).flip :: cx35)
private def cx33 : List Row := ((splitRow 31).flip :: cx34)
private def cx32 : List Row := ((splitRow 28).flip :: cx33)
private def cx31 : List Row := ((splitRow 25).flip :: cx32)
private def cx30 : List Row := (splitRow 25 :: cx32)
private def cx29 : List Row := (splitRow 28 :: cx33)
private def cx28 : List Row := (splitRow 31 :: cx34)
private def cx27 : List Row := ((splitRow 32).flip :: cx28)
private def cx26 : List Row := (splitRow 32 :: cx28)
private def cx25 : List Row := ((splitRow 25).flip :: cx26)
private def cx24 : List Row := (splitRow 25 :: cx26)
private def cx23 : List Row := (splitRow 33 :: cx35)
private def cx22 : List Row := ((splitRow 25).flip :: cx23)
private def cx21 : List Row := ((splitRow 24).flip :: cx22)
private def cx20 : List Row := ((splitRow 13).flip :: cx21)
private def cx19 : List Row := ((splitRow 20).flip :: cx20)
private def cx18 : List Row := (splitRow 20 :: cx20)
private def cx17 : List Row := (splitRow 13 :: cx21)
private def cx16 : List Row := (splitRow 24 :: cx22)
private def cx15 : List Row := (splitRow 25 :: cx23)
private def cx14 : List Row := ((splitRow 32).flip :: cx15)
private def cx13 : List Row := (splitRow 32 :: cx15)
private def cx12 : List Row := (splitRow 35 :: cx36)
private def cx11 : List Row := ((splitRow 32).flip :: cx12)
private def cx10 : List Row := ((splitRow 31).flip :: cx11)
private def cx9 : List Row := ((splitRow 30).flip :: cx10)
private def cx8 : List Row := (splitRow 30 :: cx10)
private def cx7 : List Row := (splitRow 31 :: cx11)
private def cx6 : List Row := ((splitRow 25).flip :: cx7)
private def cx5 : List Row := (splitRow 25 :: cx7)
private def cx4 : List Row := (splitRow 32 :: cx12)
private def cx3 : List Row := ((splitRow 25).flip :: cx4)
private def cx2 : List Row := (splitRow 25 :: cx4)
private def cx1 : List Row := ((splitRow 29).flip :: cx2)
private def cx0 : List Row := (splitRow 29 :: cx2)
private theorem v0 : check cx0 p0 = true := by decide +kernel
private theorem v1 : check cx1 p1 = true := by decide +kernel
private theorem v2 : check cx2 p2 = true := Bool.and_eq_true_iff.mpr ⟨v0,v1⟩
private theorem v3 : check cx3 p3 = true := by decide +kernel
private theorem v4 : check cx4 p4 = true := Bool.and_eq_true_iff.mpr ⟨v2,v3⟩
private theorem v5 : check cx5 p5 = true := by decide +kernel
private theorem v6 : check cx6 p6 = true := by decide +kernel
private theorem v7 : check cx7 p7 = true := Bool.and_eq_true_iff.mpr ⟨v5,v6⟩
private theorem v8 : check cx8 p8 = true := by decide +kernel
private theorem v9 : check cx9 p9 = true := by decide +kernel
private theorem v10 : check cx10 p10 = true := Bool.and_eq_true_iff.mpr ⟨v8,v9⟩
private theorem v11 : check cx11 p11 = true := Bool.and_eq_true_iff.mpr ⟨v7,v10⟩
private theorem v12 : check cx12 p12 = true := Bool.and_eq_true_iff.mpr ⟨v4,v11⟩
private theorem v13 : check cx13 p13 = true := by decide +kernel
private theorem v14 : check cx14 p14 = true := by decide +kernel
private theorem v15 : check cx15 p15 = true := Bool.and_eq_true_iff.mpr ⟨v13,v14⟩
private theorem v16 : check cx16 p16 = true := by decide +kernel
private theorem v17 : check cx17 p17 = true := by decide +kernel
private theorem v18 : check cx18 p18 = true := by decide +kernel
private theorem v19 : check cx19 p19 = true := by decide +kernel
private theorem v20 : check cx20 p20 = true := Bool.and_eq_true_iff.mpr ⟨v18,v19⟩
private theorem v21 : check cx21 p21 = true := Bool.and_eq_true_iff.mpr ⟨v17,v20⟩
private theorem v22 : check cx22 p22 = true := Bool.and_eq_true_iff.mpr ⟨v16,v21⟩
private theorem v23 : check cx23 p23 = true := Bool.and_eq_true_iff.mpr ⟨v15,v22⟩
private theorem v24 : check cx24 p24 = true := by decide +kernel
private theorem v25 : check cx25 p25 = true := by decide +kernel
private theorem v26 : check cx26 p26 = true := Bool.and_eq_true_iff.mpr ⟨v24,v25⟩
private theorem v27 : check cx27 p27 = true := by decide +kernel
private theorem v28 : check cx28 p28 = true := Bool.and_eq_true_iff.mpr ⟨v26,v27⟩
private theorem v29 : check cx29 p29 = true := by decide +kernel
private theorem v30 : check cx30 p30 = true := by decide +kernel
private theorem v31 : check cx31 p31 = true := by decide +kernel
private theorem v32 : check cx32 p32 = true := Bool.and_eq_true_iff.mpr ⟨v30,v31⟩
private theorem v33 : check cx33 p33 = true := Bool.and_eq_true_iff.mpr ⟨v29,v32⟩
private theorem v34 : check cx34 p34 = true := Bool.and_eq_true_iff.mpr ⟨v28,v33⟩
private theorem v35 : check cx35 p35 = true := Bool.and_eq_true_iff.mpr ⟨v23,v34⟩
private theorem v36 : check cx36 p36 = true := Bool.and_eq_true_iff.mpr ⟨v12,v35⟩
private theorem v37 : check cx37 p37 = true := by decide +kernel
private theorem v38 : check cx38 p38 = true := by decide +kernel
private theorem v39 : check cx39 p39 = true := Bool.and_eq_true_iff.mpr ⟨v37,v38⟩
private theorem v40 : check cx40 p40 = true := by decide +kernel
private theorem v41 : check cx41 p41 = true := Bool.and_eq_true_iff.mpr ⟨v39,v40⟩
private theorem v42 : check cx42 p42 = true := by decide +kernel
private theorem v43 : check cx43 p43 = true := by decide +kernel
private theorem v44 : check cx44 p44 = true := Bool.and_eq_true_iff.mpr ⟨v42,v43⟩
private theorem v45 : check cx45 p45 = true := by decide +kernel
private theorem v46 : check cx46 p46 = true := Bool.and_eq_true_iff.mpr ⟨v44,v45⟩
private theorem v47 : check cx47 p47 = true := by decide +kernel
private theorem v48 : check cx48 p48 = true := by decide +kernel
private theorem v49 : check cx49 p49 = true := Bool.and_eq_true_iff.mpr ⟨v47,v48⟩
private theorem v50 : check cx50 p50 = true := Bool.and_eq_true_iff.mpr ⟨v46,v49⟩
private theorem v51 : check cx51 p51 = true := Bool.and_eq_true_iff.mpr ⟨v41,v50⟩
private theorem v52 : check cx52 p52 = true := by decide +kernel
private theorem v53 : check cx53 p53 = true := by decide +kernel
private theorem v54 : check cx54 p54 = true := Bool.and_eq_true_iff.mpr ⟨v52,v53⟩
private theorem v55 : check cx55 p55 = true := by decide +kernel
private theorem v56 : check cx56 p56 = true := by decide +kernel
private theorem v57 : check cx57 p57 = true := Bool.and_eq_true_iff.mpr ⟨v55,v56⟩
private theorem v58 : check cx58 p58 = true := by decide +kernel
private theorem v59 : check cx59 p59 = true := by decide +kernel
private theorem v60 : check cx60 p60 = true := by decide +kernel
private theorem v61 : check cx61 p61 = true := Bool.and_eq_true_iff.mpr ⟨v59,v60⟩
private theorem v62 : check cx62 p62 = true := Bool.and_eq_true_iff.mpr ⟨v58,v61⟩
private theorem v63 : check cx63 p63 = true := Bool.and_eq_true_iff.mpr ⟨v57,v62⟩
private theorem v64 : check cx64 p64 = true := Bool.and_eq_true_iff.mpr ⟨v54,v63⟩
private theorem v65 : check cx65 p65 = true := Bool.and_eq_true_iff.mpr ⟨v51,v64⟩
private theorem v66 : check cx66 p66 = true := by decide +kernel
private theorem v67 : check cx67 p67 = true := by decide +kernel
private theorem v68 : check cx68 p68 = true := Bool.and_eq_true_iff.mpr ⟨v66,v67⟩
private theorem v69 : check cx69 p69 = true := by decide +kernel
private theorem v70 : check cx70 p70 = true := by decide +kernel
private theorem v71 : check cx71 p71 = true := Bool.and_eq_true_iff.mpr ⟨v69,v70⟩
private theorem v72 : check cx72 p72 = true := Bool.and_eq_true_iff.mpr ⟨v68,v71⟩
private theorem v73 : check cx73 p73 = true := by decide +kernel
private theorem v74 : check cx74 p74 = true := by decide +kernel
private theorem v75 : check cx75 p75 = true := Bool.and_eq_true_iff.mpr ⟨v73,v74⟩
private theorem v76 : check cx76 p76 = true := Bool.and_eq_true_iff.mpr ⟨v72,v75⟩
private theorem v77 : check cx77 p77 = true := by decide +kernel
private theorem v78 : check cx78 p78 = true := by decide +kernel
private theorem v79 : check cx79 p79 = true := by decide +kernel
private theorem v80 : check cx80 p80 = true := Bool.and_eq_true_iff.mpr ⟨v78,v79⟩
private theorem v81 : check cx81 p81 = true := Bool.and_eq_true_iff.mpr ⟨v77,v80⟩
private theorem v82 : check cx82 p82 = true := by decide +kernel
private theorem v83 : check cx83 p83 = true := by decide +kernel
private theorem v84 : check cx84 p84 = true := Bool.and_eq_true_iff.mpr ⟨v82,v83⟩
private theorem v85 : check cx85 p85 = true := by decide +kernel
private theorem v86 : check cx86 p86 = true := by decide +kernel
private theorem v87 : check cx87 p87 = true := Bool.and_eq_true_iff.mpr ⟨v85,v86⟩
private theorem v88 : check cx88 p88 = true := by decide +kernel
private theorem v89 : check cx89 p89 = true := Bool.and_eq_true_iff.mpr ⟨v87,v88⟩
private theorem v90 : check cx90 p90 = true := Bool.and_eq_true_iff.mpr ⟨v84,v89⟩
private theorem v91 : check cx91 p91 = true := Bool.and_eq_true_iff.mpr ⟨v81,v90⟩
private theorem v92 : check cx92 p92 = true := Bool.and_eq_true_iff.mpr ⟨v76,v91⟩
private theorem v93 : check cx93 p93 = true := Bool.and_eq_true_iff.mpr ⟨v65,v92⟩
private theorem v94 : check cx94 p94 = true := Bool.and_eq_true_iff.mpr ⟨v36,v93⟩
theorem reject (x : List Int) (h : Holds (stage .c11).model.input x) : False := sound p94 v94 h
end Case11

namespace Case12
private def p0 := Certificate.leaf (weights 29 468087809515877954235116867151780446677773838028649859028648511407827837470168649494112957791216394742913871543074228556859383432773436928)
private def p1 := Certificate.leaf (weights 24 695023683062112479681898173927581391291466468479979096593331033893638268529772039468914662108637298273370970915840)
private def p2 := Certificate.split 29 p0 p1
private def p3 := Certificate.leaf (weights 22 90010446712520044524371255261998388110794592440753196820337872580470497098419715275073794303019353965056)
private def p4 := Certificate.split 34 p2 p3
private def p5 := Certificate.leaf (weights 28 29834284170816351248851087991999822136652002396590851129130332168010721195805017942825020823616114932181916625672698955201309845817856)
private def p6 := Certificate.split 9 p4 p5
private def p7 := Certificate.leaf (weights 31 6796074412765989373813498214367192091275008603018901771545925824221126078860823770482803872984654418584705188858438811329225451283692158905317656576)
private def p8 := Certificate.split 32 p6 p7
private def p9 := Certificate.leaf (weights 31 6799196209332719581020113365736641585281742371743162569012300640435011308728318630695300789132757118951736087172471976497132993890377032888970446848)
private def p10 := Certificate.leaf (weights 34 1463912416231976938553569914682403501939025780263859972450513002356373894954551609441244144075957996413165084100925035349441197402213395753554081902264303508063744)
private def p11 := Certificate.split 32 p9 p10
private def p12 := Certificate.leaf (weights 31 3602524931279724733071540116909385585944856225865019779903990073454265659610582223309860100510458455717545840382902920584653063380640724582003706880)
private def p13 := Certificate.leaf (weights 28 12821011328182266548261416338583849515537173344712138029198670191497028600802399172019551998443478768223665781744591266733390494238720)
private def p14 := Certificate.leaf (weights 33 56688439024328081691292370045113191554995993115084992289172866579428069994692939958202651846182257951569937159130484785940137816737790002779093584774080565248)
private def p15 := Certificate.split 29 p13 p14
private def p16 := Certificate.leaf (weights 30 201397795681646759439803390347851778636837393840678435029287446711041866356356295886994487142768721128286246034085831799295296954058794197911552)
private def p17 := Certificate.leaf (weights 30 55113092864756993724762746072296028057417890830075701721845680058231164753649936072064592700279230298640220136646981428364047734237174939321344)
private def p18 := Certificate.leaf (weights 26 1665564844224147939630906910093805081630542172314049435133309591124162322773003364246947674469958521514741526687516209512960)
private def p19 := Certificate.split 14 p17 p18
private def p20 := Certificate.split 32 p16 p19
private def p21 := Certificate.split 34 p15 p20
private def p22 := Certificate.split 31 p12 p21
private def p23 := Certificate.split 33 p11 p22
private def p24 := Certificate.split 35 p8 p23
private def p25 := Certificate.leaf (weights 26 1660400304906645035728304530912094554785582867548685588321999265338414250129401284271079089610139384086304488047478181005056)
private def p26 := Certificate.leaf (weights 30 55065460936659849796290043081464113065542996869003498629700604989130813865120391652761319045248933553875383338469556328769411233140072425522688)
private def p27 := Certificate.leaf (weights 25 25414504431337423717033259623175328237701891817521469653784591153807554964562962465218558013583654761329508283523859200)
private def p28 := Certificate.leaf (weights 25 25414657140906180887472206706022138388816689277289595508489914889563547323566168632513912065043881140964238026621387264)
private def p29 := Certificate.split 34 p27 p28
private def p30 := Certificate.split 28 p26 p29
private def p31 := Certificate.split 29 p25 p30
private def p32 := Certificate.leaf (weights 28 12821010483311392175380244668150792144778795680367571680182172732995756424776176677983234580280720176745614314605562301060428159059968)
private def p33 := Certificate.leaf (weights 30 55065820721961379482637262567807285729726915023167155269388891110867060844342235190111979353711617535078327883599674706341951457598404607149056)
private def p34 := Certificate.split 33 p32 p33
private def p35 := Certificate.leaf (weights 25 25414646922186434122619420896615938635860147155022693274197161934610824453217124500277666328538083893527191918963917824)
private def p36 := Certificate.leaf (weights 26 1665564725857601666947129485338086768214246446842587478541811338633745063598600602648788439591719432262047379581403096285696)
private def p37 := Certificate.split 32 p35 p36
private def p38 := Certificate.leaf (weights 32 341253714955264578779111112002399931545055174993028893719950736950696804722281123127959510656734206736374611250211727124579542620467631480237196019041792)
private def p39 := Certificate.split 33 p37 p38
private def p40 := Certificate.split 34 p34 p39
private def p41 := Certificate.split 35 p31 p40
private def p42 := Certificate.leaf (weights 30 55017822472980890144553167262737484317244785399808017658630528402619776364378673450945716587381509570099888839192393071379263039566624468305920)
private def p43 := Certificate.leaf (weights 23 3577905996182714924378087640198599789654831667407029063192276397919830349450840442195766218991455774491869696)
private def p44 := Certificate.leaf (weights 30 30772072953974157384601285185698357222628981431940115717698795577426316572873653543420095701932268563170336529629825308589559293467421665460736)
private def p45 := Certificate.split 5 p43 p44
private def p46 := Certificate.leaf (weights 24 387794507205562114967777647290649678838258849300447846643373597158175736345281472814528316631568262749632898073088)
private def p47 := Certificate.split 33 p45 p46
private def p48 := Certificate.leaf (weights 25 25375099416887370601589697075323131310252403076232865643400323847630477739743150101911637241140327466042405050631913984)
private def p49 := Certificate.split 35 p47 p48
private def p50 := Certificate.split 34 p42 p49
private def p51 := Certificate.leaf (weights 24 387193335313343277094290205813793128636400905042211674539915220874224424001371466215319391774968685102380494160896)
private def p52 := Certificate.leaf (weights 34 1015775032754345897302787750952451855165353723616548126780764795466699871285141418332624775811724579820224727343219306707556547766409212885609443462084187417281536)
private def p53 := Certificate.split 12 p51 p52
private def p54 := Certificate.leaf (weights 24 386592025844523230036607027106760779282571692583015906590856379660241293686703255664869323914920473773916559573504)
private def p55 := Certificate.split 35 p53 p54
private def p56 := Certificate.split 13 p50 p55
private def p57 := Certificate.split 14 p41 p56
private def p58 := Certificate.leaf (weights 31 3605636152720248764649221664555959213632844720978036713844509935615980411537582831085961950650549469886601639631642985626323509846432876411639368192)
private def p59 := Certificate.leaf (weights 26 1660410352417020304801265704619621098069585978543158194746848428941590377409565003661263565201907505563086104874736358064640)
private def p60 := Certificate.split 14 p58 p59
private def p61 := Certificate.leaf (weights 29 467360748975468344673112189486428246339138076129623341779153882157136489354967138349294391534248000878689010472817261500828402606317569024)
private def p62 := Certificate.leaf (weights 31 3605648394672999413831530797130770518111002174655359211413398851970104745698752809231946098568742210176807981799698769043155225129365087442815747072)
private def p63 := Certificate.split 25 p61 p62
private def p64 := Certificate.split 29 p60 p63
private def p65 := Certificate.leaf (weights 33 15472730240861097524021454049401905896714079251631364048817176803372199928455902834275284456323735955526548246097673014785330836888801439572268802627304753152)
private def p66 := Certificate.leaf (weights 32 236299713879685965969966361742641947644180692935797038510115216711365089619273814784111128739267100319570065025028504638247933039799509995538095485814784)
private def p67 := Certificate.leaf (weights 30 55018196074029784786288575616415930077006302684291724700067447702491417323792797917157761074971762118364211150429394902538141493228397995820032)
private def p68 := Certificate.split 31 p66 p67
private def p69 := Certificate.split 33 p65 p68
private def p70 := Certificate.split 35 p64 p69
private def p71 := Certificate.split 21 p57 p70
private def p72 := Certificate.split 19 p24 p71
private def cx72 : List Row := (stage .c12).model.input
private def cx71 : List Row := ((splitRow 19).flip :: cx72)
private def cx70 : List Row := ((splitRow 21).flip :: cx71)
private def cx69 : List Row := ((splitRow 35).flip :: cx70)
private def cx68 : List Row := ((splitRow 33).flip :: cx69)
private def cx67 : List Row := ((splitRow 31).flip :: cx68)
private def cx66 : List Row := (splitRow 31 :: cx68)
private def cx65 : List Row := (splitRow 33 :: cx69)
private def cx64 : List Row := (splitRow 35 :: cx70)
private def cx63 : List Row := ((splitRow 29).flip :: cx64)
private def cx62 : List Row := ((splitRow 25).flip :: cx63)
private def cx61 : List Row := (splitRow 25 :: cx63)
private def cx60 : List Row := (splitRow 29 :: cx64)
private def cx59 : List Row := ((splitRow 14).flip :: cx60)
private def cx58 : List Row := (splitRow 14 :: cx60)
private def cx57 : List Row := (splitRow 21 :: cx71)
private def cx56 : List Row := ((splitRow 14).flip :: cx57)
private def cx55 : List Row := ((splitRow 13).flip :: cx56)
private def cx54 : List Row := ((splitRow 35).flip :: cx55)
private def cx53 : List Row := (splitRow 35 :: cx55)
private def cx52 : List Row := ((splitRow 12).flip :: cx53)
private def cx51 : List Row := (splitRow 12 :: cx53)
private def cx50 : List Row := (splitRow 13 :: cx56)
private def cx49 : List Row := ((splitRow 34).flip :: cx50)
private def cx48 : List Row := ((splitRow 35).flip :: cx49)
private def cx47 : List Row := (splitRow 35 :: cx49)
private def cx46 : List Row := ((splitRow 33).flip :: cx47)
private def cx45 : List Row := (splitRow 33 :: cx47)
private def cx44 : List Row := ((splitRow 5).flip :: cx45)
private def cx43 : List Row := (splitRow 5 :: cx45)
private def cx42 : List Row := (splitRow 34 :: cx50)
private def cx41 : List Row := (splitRow 14 :: cx57)
private def cx40 : List Row := ((splitRow 35).flip :: cx41)
private def cx39 : List Row := ((splitRow 34).flip :: cx40)
private def cx38 : List Row := ((splitRow 33).flip :: cx39)
private def cx37 : List Row := (splitRow 33 :: cx39)
private def cx36 : List Row := ((splitRow 32).flip :: cx37)
private def cx35 : List Row := (splitRow 32 :: cx37)
private def cx34 : List Row := (splitRow 34 :: cx40)
private def cx33 : List Row := ((splitRow 33).flip :: cx34)
private def cx32 : List Row := (splitRow 33 :: cx34)
private def cx31 : List Row := (splitRow 35 :: cx41)
private def cx30 : List Row := ((splitRow 29).flip :: cx31)
private def cx29 : List Row := ((splitRow 28).flip :: cx30)
private def cx28 : List Row := ((splitRow 34).flip :: cx29)
private def cx27 : List Row := (splitRow 34 :: cx29)
private def cx26 : List Row := (splitRow 28 :: cx30)
private def cx25 : List Row := (splitRow 29 :: cx31)
private def cx24 : List Row := (splitRow 19 :: cx72)
private def cx23 : List Row := ((splitRow 35).flip :: cx24)
private def cx22 : List Row := ((splitRow 33).flip :: cx23)
private def cx21 : List Row := ((splitRow 31).flip :: cx22)
private def cx20 : List Row := ((splitRow 34).flip :: cx21)
private def cx19 : List Row := ((splitRow 32).flip :: cx20)
private def cx18 : List Row := ((splitRow 14).flip :: cx19)
private def cx17 : List Row := (splitRow 14 :: cx19)
private def cx16 : List Row := (splitRow 32 :: cx20)
private def cx15 : List Row := (splitRow 34 :: cx21)
private def cx14 : List Row := ((splitRow 29).flip :: cx15)
private def cx13 : List Row := (splitRow 29 :: cx15)
private def cx12 : List Row := (splitRow 31 :: cx22)
private def cx11 : List Row := (splitRow 33 :: cx23)
private def cx10 : List Row := ((splitRow 32).flip :: cx11)
private def cx9 : List Row := (splitRow 32 :: cx11)
private def cx8 : List Row := (splitRow 35 :: cx24)
private def cx7 : List Row := ((splitRow 32).flip :: cx8)
private def cx6 : List Row := (splitRow 32 :: cx8)
private def cx5 : List Row := ((splitRow 9).flip :: cx6)
private def cx4 : List Row := (splitRow 9 :: cx6)
private def cx3 : List Row := ((splitRow 34).flip :: cx4)
private def cx2 : List Row := (splitRow 34 :: cx4)
private def cx1 : List Row := ((splitRow 29).flip :: cx2)
private def cx0 : List Row := (splitRow 29 :: cx2)
private theorem v0 : check cx0 p0 = true := by decide +kernel
private theorem v1 : check cx1 p1 = true := by decide +kernel
private theorem v2 : check cx2 p2 = true := Bool.and_eq_true_iff.mpr ⟨v0,v1⟩
private theorem v3 : check cx3 p3 = true := by decide +kernel
private theorem v4 : check cx4 p4 = true := Bool.and_eq_true_iff.mpr ⟨v2,v3⟩
private theorem v5 : check cx5 p5 = true := by decide +kernel
private theorem v6 : check cx6 p6 = true := Bool.and_eq_true_iff.mpr ⟨v4,v5⟩
private theorem v7 : check cx7 p7 = true := by decide +kernel
private theorem v8 : check cx8 p8 = true := Bool.and_eq_true_iff.mpr ⟨v6,v7⟩
private theorem v9 : check cx9 p9 = true := by decide +kernel
private theorem v10 : check cx10 p10 = true := by decide +kernel
private theorem v11 : check cx11 p11 = true := Bool.and_eq_true_iff.mpr ⟨v9,v10⟩
private theorem v12 : check cx12 p12 = true := by decide +kernel
private theorem v13 : check cx13 p13 = true := by decide +kernel
private theorem v14 : check cx14 p14 = true := by decide +kernel
private theorem v15 : check cx15 p15 = true := Bool.and_eq_true_iff.mpr ⟨v13,v14⟩
private theorem v16 : check cx16 p16 = true := by decide +kernel
private theorem v17 : check cx17 p17 = true := by decide +kernel
private theorem v18 : check cx18 p18 = true := by decide +kernel
private theorem v19 : check cx19 p19 = true := Bool.and_eq_true_iff.mpr ⟨v17,v18⟩
private theorem v20 : check cx20 p20 = true := Bool.and_eq_true_iff.mpr ⟨v16,v19⟩
private theorem v21 : check cx21 p21 = true := Bool.and_eq_true_iff.mpr ⟨v15,v20⟩
private theorem v22 : check cx22 p22 = true := Bool.and_eq_true_iff.mpr ⟨v12,v21⟩
private theorem v23 : check cx23 p23 = true := Bool.and_eq_true_iff.mpr ⟨v11,v22⟩
private theorem v24 : check cx24 p24 = true := Bool.and_eq_true_iff.mpr ⟨v8,v23⟩
private theorem v25 : check cx25 p25 = true := by decide +kernel
private theorem v26 : check cx26 p26 = true := by decide +kernel
private theorem v27 : check cx27 p27 = true := by decide +kernel
private theorem v28 : check cx28 p28 = true := by decide +kernel
private theorem v29 : check cx29 p29 = true := Bool.and_eq_true_iff.mpr ⟨v27,v28⟩
private theorem v30 : check cx30 p30 = true := Bool.and_eq_true_iff.mpr ⟨v26,v29⟩
private theorem v31 : check cx31 p31 = true := Bool.and_eq_true_iff.mpr ⟨v25,v30⟩
private theorem v32 : check cx32 p32 = true := by decide +kernel
private theorem v33 : check cx33 p33 = true := by decide +kernel
private theorem v34 : check cx34 p34 = true := Bool.and_eq_true_iff.mpr ⟨v32,v33⟩
private theorem v35 : check cx35 p35 = true := by decide +kernel
private theorem v36 : check cx36 p36 = true := by decide +kernel
private theorem v37 : check cx37 p37 = true := Bool.and_eq_true_iff.mpr ⟨v35,v36⟩
private theorem v38 : check cx38 p38 = true := by decide +kernel
private theorem v39 : check cx39 p39 = true := Bool.and_eq_true_iff.mpr ⟨v37,v38⟩
private theorem v40 : check cx40 p40 = true := Bool.and_eq_true_iff.mpr ⟨v34,v39⟩
private theorem v41 : check cx41 p41 = true := Bool.and_eq_true_iff.mpr ⟨v31,v40⟩
private theorem v42 : check cx42 p42 = true := by decide +kernel
private theorem v43 : check cx43 p43 = true := by decide +kernel
private theorem v44 : check cx44 p44 = true := by decide +kernel
private theorem v45 : check cx45 p45 = true := Bool.and_eq_true_iff.mpr ⟨v43,v44⟩
private theorem v46 : check cx46 p46 = true := by decide +kernel
private theorem v47 : check cx47 p47 = true := Bool.and_eq_true_iff.mpr ⟨v45,v46⟩
private theorem v48 : check cx48 p48 = true := by decide +kernel
private theorem v49 : check cx49 p49 = true := Bool.and_eq_true_iff.mpr ⟨v47,v48⟩
private theorem v50 : check cx50 p50 = true := Bool.and_eq_true_iff.mpr ⟨v42,v49⟩
private theorem v51 : check cx51 p51 = true := by decide +kernel
private theorem v52 : check cx52 p52 = true := by decide +kernel
private theorem v53 : check cx53 p53 = true := Bool.and_eq_true_iff.mpr ⟨v51,v52⟩
private theorem v54 : check cx54 p54 = true := by decide +kernel
private theorem v55 : check cx55 p55 = true := Bool.and_eq_true_iff.mpr ⟨v53,v54⟩
private theorem v56 : check cx56 p56 = true := Bool.and_eq_true_iff.mpr ⟨v50,v55⟩
private theorem v57 : check cx57 p57 = true := Bool.and_eq_true_iff.mpr ⟨v41,v56⟩
private theorem v58 : check cx58 p58 = true := by decide +kernel
private theorem v59 : check cx59 p59 = true := by decide +kernel
private theorem v60 : check cx60 p60 = true := Bool.and_eq_true_iff.mpr ⟨v58,v59⟩
private theorem v61 : check cx61 p61 = true := by decide +kernel
private theorem v62 : check cx62 p62 = true := by decide +kernel
private theorem v63 : check cx63 p63 = true := Bool.and_eq_true_iff.mpr ⟨v61,v62⟩
private theorem v64 : check cx64 p64 = true := Bool.and_eq_true_iff.mpr ⟨v60,v63⟩
private theorem v65 : check cx65 p65 = true := by decide +kernel
private theorem v66 : check cx66 p66 = true := by decide +kernel
private theorem v67 : check cx67 p67 = true := by decide +kernel
private theorem v68 : check cx68 p68 = true := Bool.and_eq_true_iff.mpr ⟨v66,v67⟩
private theorem v69 : check cx69 p69 = true := Bool.and_eq_true_iff.mpr ⟨v65,v68⟩
private theorem v70 : check cx70 p70 = true := Bool.and_eq_true_iff.mpr ⟨v64,v69⟩
private theorem v71 : check cx71 p71 = true := Bool.and_eq_true_iff.mpr ⟨v57,v70⟩
private theorem v72 : check cx72 p72 = true := Bool.and_eq_true_iff.mpr ⟨v24,v71⟩
theorem reject (x : List Int) (h : Holds (stage .c12).model.input x) : False := sound p72 v72 h
end Case12

theorem reject (id : CaseID) (x : List Int) : Holds (stage id).model.input x → False := by
  cases id with
  | c0 => exact Case0.reject x
  | c1 => exact Case1.reject x
  | c2 => exact Case2.reject x
  | c3 => exact Case3.reject x
  | c4 => exact Case4.reject x
  | c5 => exact Case5.reject x
  | c6 => exact Case6.reject x
  | c7 => exact Case7.reject x
  | c8 => exact Case8.reject x
  | c9 => exact Case9.reject x
  | c10 => exact Case10.reject x
  | c11 => exact Case11.reject x
  | c12 => exact Case12.reject x

#print axioms reject
end FleetHelpers.LinkCases
