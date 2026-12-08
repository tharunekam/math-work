module
prelude
public import WitegRankScan
public import Init.Data.Nat.Gcd

@[expose] public section

/-! Rank correspondence for the three exclusion tables of witeg4. The table
bit for a base w ≡ 1 (mod 4) is at (w - 2629) / 4. The registered mask uses a
different index, the number of smaller eligible primes. This file checks the
correspondence throughout the full interval. Tree exclusions are a separate
mathematical obligation. -/
namespace WitegMaskTables

def registeredMask : Nat := 41052635689485834813971285855901189572338478006321352080933449704945434978069522636355609905368100562036191471001453253100706221379242085802983987080689543369098284324750464725765652269848353584891745007563673530422903720067220211671925723380881913117354216816927164818680950060727273027762785493662014245184228543245738413903755429886336282238629731702032
def trial : Nat := 18532718694937347965436097530510785296823609396441045793117318330092082290386068409865488609988797000768975161352971551183449189831128213401843942132763743125584936372389347993692214687901085347282697877066265401639080576328353511479745865318400000000000000000000000000000000000000

def eligible (w : Nat) : Bool :=
  decide (2626 ≤ w ∧ w % 4 = 1 ∧ Nat.gcd w trial = 1)

def baseTable : Nat := 645032541859120523936743771798941809359561876205535006912079437142434883464893894627774037186025200789880623259834754441482735623858287549553014249884265983802843621862066671423868698896348930076029846260493690282289324446028052986136219601024758393924734455021149173825064064787942012541235790821713283990928248144085143424198069579313337069513699834073390883953139366212365644198277063668734478241183343894115332667759148331003953299127190404629680471627582375303786352656581647391819011463335552857346918898524727855857037361916966200865755804514570255403576798166896733878105459812619877604614424299333462603482239657800829028052444347052047255749498398956322363718380954502392032653452967534670876165366784995402438219306610273581549365706503106599872565519113161476306036224583352310396480767221472391384616295443219770711838148192802499151966696941573348438550380797503413409680087249851467727349162046656948526405709570365073399778143089002083531326639272413499439062394806026213212095747977775951876688776280184852676129347004643996926705250343212285535445808549134465889956480582123976083481536874306160784692017819316386750011168771473076416602533199823041562819774149733603310679176285068433063640752815920900110795212868697277835451932677921842507873815423299012792012430419321864056580299839196055764491411218278422488149467398307422642461469581414398940716378269364352236164001804652647306182274787493728359657496713665961307934624708646283741103397725585653910832806323136487891366950866128992209618436775580824278552027553547925427359591493386225556932273063869868804349643125832050867878744486748115447229231299369788010668438363887824274470369937720687474648289410
def residueTable : Nat := 294630006769092595365860984047051438987014437596546232092467089990258849087639615988611126289850506400268282614390197087259907250923122863722894711503286922910369649558164724435608910480795062606978340141732033586857462321683207953912545142243357650702078573406575979686150312519788963248039001972419624186160583761813725945420939971068415250196509882440800777551704432345256068802290304024542912979786920948209509767415488701104402324666351333716092308271472740879342948281598048702892685638943616083508837707016405326346296874756236678043206000845791571355692434162509008498571624334606035407647294778875988893935658220648995086973199438025099950689417100302073342706344083912366862238342580425749210254157132580737124013211533451466999966204366971284811348079918720888436778010122305202623376121377390283693699144786957053561879820903324001864840906681737307843694118200508533629181128382808323299048588142368607132146608175636268047182734904557125891180783356280446292204705558729011772586172017251231614580684270822856654250839251013578333812402267075550007708275408896334427059766372861712024486002919479287578192652893449108176103889032336091300563344905305638582562414006617409742971330138581651353571701399076495975238210241558265251400756451924312651506184033749850015435861332375508181413853664978200218871387586009582308976625405469650395643866545847492211084379182356851015460439776869993103354312532237574232447923875266550980580840439907961240631501035101126337503723337873479888067656561145436505009858788245161664438516381775720759762331219331477373976065052329580274639298086600704
def strongerTable : Nat := 3364079978905018034028047035241140001435032084528696626157640088026247255296845787652810213679377848790930595258558351136882377815924510994511420568382449984215399335417497267285711726392819737436031736752299952171372293054102783517554352715952173203669180680717661539277593066209234045344523019841541651190225534067609487271653475361937125001461755975631370510097637455151519866152920909535622412154107585656965438873844471929258589427654214386499926588312520981718422608890962453348842182179997833737155902509950288804623976685363404609424699906995559365980071366480306640591687528955743235824233199749518762856014348072255635530678480633231603166541739217017215655715391210826016275558757172785368497412982550150470430729250333126531425589788538881468224161458563320709985325383131311105375423520226272257009064494369488082685243918232455207257996109275352704056725015476157069354561811082214249625980771160508364891985300412292939762945776140723363625551244608546457880894356317681287390359997216872314658178015029174519397780524672023054879623596538169404086538989299750411568060398338315468338987716460401657155302529401143411330006579973563992579950594119425022726478516141628827209708067997073374812364781476027461767754858990457585493194588579189979185244894706599655532035750429595613311179804555698123260164119086099957142497736303848091594813462234521344579790247614361665697468203350758790108277127451778563599833894588688605625443188591606168594954352563481573363846569665340768004549380940032691667280138145486574570339732385247088202318888143211873214395239449260023671676007740705044526793194731959962787055181514517970780422144

def tableIndex (w : Nat) : Nat := (w - 2629) / 4

def kept (w : Nat) : Bool :=
  !(baseTable.testBit (tableIndex w) || residueTable.testBit (tableIndex w) ||
    strongerTable.testBit (tableIndex w))

private abbrev audit := WitegRankScan.scan eligible kept registeredMask

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private theorem block0 : audit 384 0 0 = some 0 := by decide +kernel
private theorem block1 : audit 384 384 0 = some 0 := by decide +kernel
private theorem block2 : audit 384 768 0 = some 0 := by decide +kernel
private theorem block3 : audit 384 1152 0 = some 0 := by decide +kernel
private theorem block4 : audit 384 1536 0 = some 0 := by decide +kernel
private theorem block5 : audit 384 1920 0 = some 0 := by decide +kernel
private theorem block6 : audit 384 2304 0 = some 3 := by decide +kernel
private theorem block7 : audit 384 2688 3 = some 29 := by decide +kernel
private theorem block8 : audit 384 3072 29 = some 50 := by decide +kernel
private theorem block9 : audit 384 3456 50 = some 75 := by decide +kernel
private theorem block10 : audit 384 3840 75 = some 96 := by decide +kernel
private theorem block11 : audit 384 4224 96 = some 119 := by decide +kernel
private theorem block12 : audit 384 4608 119 = some 141 := by decide +kernel
private theorem block13 : audit 384 4992 141 = some 160 := by decide +kernel
private theorem block14 : audit 384 5376 160 = some 185 := by decide +kernel
private theorem block15 : audit 384 5760 185 = some 205 := by decide +kernel
private theorem block16 : audit 384 6144 205 = some 228 := by decide +kernel
private theorem block17 : audit 384 6528 228 = some 250 := by decide +kernel
private theorem block18 : audit 384 6912 250 = some 268 := by decide +kernel
private theorem block19 : audit 384 7296 268 = some 294 := by decide +kernel
private theorem block20 : audit 384 7680 294 = some 315 := by decide +kernel
private theorem block21 : audit 384 8064 315 = some 337 := by decide +kernel
private theorem block22 : audit 384 8448 337 = some 359 := by decide +kernel
private theorem block23 : audit 384 8832 359 = some 380 := by decide +kernel
private theorem block24 : audit 384 9216 380 = some 400 := by decide +kernel
private theorem block25 : audit 384 9600 400 = some 422 := by decide +kernel
private theorem block26 : audit 384 9984 422 = some 442 := by decide +kernel
private theorem block27 : audit 384 10368 442 = some 459 := by decide +kernel
private theorem block28 : audit 384 10752 459 = some 477 := by decide +kernel
private theorem block29 : audit 384 11136 477 = some 495 := by decide +kernel
private theorem block30 : audit 384 11520 495 = some 514 := by decide +kernel
private theorem block31 : audit 384 11904 514 = some 537 := by decide +kernel
private theorem block32 : audit 384 12288 537 = some 562 := by decide +kernel
private theorem block33 : audit 384 12672 562 = some 584 := by decide +kernel
private theorem block34 : audit 384 13056 584 = some 600 := by decide +kernel
private theorem block35 : audit 384 13440 600 = some 622 := by decide +kernel
private theorem block36 : audit 384 13824 622 = some 641 := by decide +kernel
private theorem block37 : audit 384 14208 641 = some 659 := by decide +kernel
private theorem block38 : audit 384 14592 659 = some 679 := by decide +kernel
private theorem block39 : audit 384 14976 679 = some 701 := by decide +kernel
private theorem block40 : audit 384 15360 701 = some 720 := by decide +kernel
private theorem block41 : audit 384 15744 720 = some 740 := by decide +kernel
private theorem block42 : audit 384 16128 740 = some 761 := by decide +kernel
private theorem block43 : audit 384 16512 761 = some 775 := by decide +kernel
private theorem block44 : audit 384 16896 775 = some 792 := by decide +kernel
private theorem block45 : audit 384 17280 792 = some 813 := by decide +kernel
private theorem block46 : audit 384 17664 813 = some 832 := by decide +kernel
private theorem block47 : audit 384 18048 832 = some 857 := by decide +kernel
private theorem block48 : audit 384 18432 857 = some 877 := by decide +kernel
private theorem block49 : audit 384 18816 877 = some 892 := by decide +kernel
private theorem block50 : audit 384 19200 892 = some 915 := by decide +kernel
private theorem block51 : audit 384 19584 915 = some 935 := by decide +kernel
private theorem block52 : audit 384 19968 935 = some 957 := by decide +kernel
private theorem block53 : audit 384 20352 957 = some 973 := by decide +kernel
private theorem block54 : audit 384 20736 973 = some 991 := by decide +kernel
private theorem block55 : audit 384 21120 991 = some 1008 := by decide +kernel
private theorem block56 : audit 384 21504 1008 = some 1030 := by decide +kernel
private theorem block57 : audit 384 21888 1030 = some 1048 := by decide +kernel
private theorem block58 : audit 384 22272 1048 = some 1067 := by decide +kernel
private theorem block59 : audit 384 22656 1067 = some 1088 := by decide +kernel
private theorem block60 : audit 384 23040 1088 = some 1106 := by decide +kernel
private theorem block61 : audit 384 23424 1106 = some 1127 := by decide +kernel
private theorem block62 : audit 384 23808 1127 = some 1153 := by decide +kernel
private theorem block63 : audit 384 24192 1153 = some 1168 := by decide +kernel
private theorem block64 : audit 384 24576 1168 = some 1183 := by decide +kernel
private theorem block65 : audit 30 24960 1183 = some 1185 := by decide +kernel

private theorem tail65 : audit 30 24960 1183 = some 1185 := block65
private theorem tail64 : audit 414 24576 1168 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 30) block64 tail65
private theorem tail63 : audit 798 24192 1153 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 414) block63 tail64
private theorem tail62 : audit 1182 23808 1127 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 798) block62 tail63
private theorem tail61 : audit 1566 23424 1106 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 1182) block61 tail62
private theorem tail60 : audit 1950 23040 1088 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 1566) block60 tail61
private theorem tail59 : audit 2334 22656 1067 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 1950) block59 tail60
private theorem tail58 : audit 2718 22272 1048 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 2334) block58 tail59
private theorem tail57 : audit 3102 21888 1030 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 2718) block57 tail58
private theorem tail56 : audit 3486 21504 1008 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 3102) block56 tail57
private theorem tail55 : audit 3870 21120 991 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 3486) block55 tail56
private theorem tail54 : audit 4254 20736 973 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 3870) block54 tail55
private theorem tail53 : audit 4638 20352 957 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 4254) block53 tail54
private theorem tail52 : audit 5022 19968 935 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 4638) block52 tail53
private theorem tail51 : audit 5406 19584 915 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 5022) block51 tail52
private theorem tail50 : audit 5790 19200 892 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 5406) block50 tail51
private theorem tail49 : audit 6174 18816 877 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 5790) block49 tail50
private theorem tail48 : audit 6558 18432 857 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 6174) block48 tail49
private theorem tail47 : audit 6942 18048 832 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 6558) block47 tail48
private theorem tail46 : audit 7326 17664 813 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 6942) block46 tail47
private theorem tail45 : audit 7710 17280 792 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 7326) block45 tail46
private theorem tail44 : audit 8094 16896 775 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 7710) block44 tail45
private theorem tail43 : audit 8478 16512 761 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 8094) block43 tail44
private theorem tail42 : audit 8862 16128 740 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 8478) block42 tail43
private theorem tail41 : audit 9246 15744 720 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 8862) block41 tail42
private theorem tail40 : audit 9630 15360 701 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 9246) block40 tail41
private theorem tail39 : audit 10014 14976 679 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 9630) block39 tail40
private theorem tail38 : audit 10398 14592 659 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 10014) block38 tail39
private theorem tail37 : audit 10782 14208 641 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 10398) block37 tail38
private theorem tail36 : audit 11166 13824 622 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 10782) block36 tail37
private theorem tail35 : audit 11550 13440 600 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 11166) block35 tail36
private theorem tail34 : audit 11934 13056 584 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 11550) block34 tail35
private theorem tail33 : audit 12318 12672 562 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 11934) block33 tail34
private theorem tail32 : audit 12702 12288 537 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 12318) block32 tail33
private theorem tail31 : audit 13086 11904 514 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 12702) block31 tail32
private theorem tail30 : audit 13470 11520 495 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 13086) block30 tail31
private theorem tail29 : audit 13854 11136 477 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 13470) block29 tail30
private theorem tail28 : audit 14238 10752 459 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 13854) block28 tail29
private theorem tail27 : audit 14622 10368 442 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 14238) block27 tail28
private theorem tail26 : audit 15006 9984 422 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 14622) block26 tail27
private theorem tail25 : audit 15390 9600 400 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 15006) block25 tail26
private theorem tail24 : audit 15774 9216 380 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 15390) block24 tail25
private theorem tail23 : audit 16158 8832 359 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 15774) block23 tail24
private theorem tail22 : audit 16542 8448 337 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 16158) block22 tail23
private theorem tail21 : audit 16926 8064 315 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 16542) block21 tail22
private theorem tail20 : audit 17310 7680 294 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 16926) block20 tail21
private theorem tail19 : audit 17694 7296 268 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 17310) block19 tail20
private theorem tail18 : audit 18078 6912 250 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 17694) block18 tail19
private theorem tail17 : audit 18462 6528 228 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 18078) block17 tail18
private theorem tail16 : audit 18846 6144 205 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 18462) block16 tail17
private theorem tail15 : audit 19230 5760 185 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 18846) block15 tail16
private theorem tail14 : audit 19614 5376 160 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 19230) block14 tail15
private theorem tail13 : audit 19998 4992 141 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 19614) block13 tail14
private theorem tail12 : audit 20382 4608 119 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 19998) block12 tail13
private theorem tail11 : audit 20766 4224 96 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 20382) block11 tail12
private theorem tail10 : audit 21150 3840 75 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 20766) block10 tail11
private theorem tail9 : audit 21534 3456 50 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 21150) block9 tail10
private theorem tail8 : audit 21918 3072 29 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 21534) block8 tail9
private theorem tail7 : audit 22302 2688 3 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 21918) block7 tail8
private theorem tail6 : audit 22686 2304 0 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 22302) block6 tail7
private theorem tail5 : audit 23070 1920 0 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 22686) block5 tail6
private theorem tail4 : audit 23454 1536 0 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 23070) block4 tail5
private theorem tail3 : audit 23838 1152 0 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 23454) block3 tail4
private theorem tail2 : audit 24222 768 0 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 23838) block2 tail3
private theorem tail1 : audit 24606 384 0 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 24222) block1 tail2
private theorem tail0 : audit 24990 0 0 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 24606) block0 tail1

/-- The exact registered bit equals the complement of the three published
table memberships at every eligible base, with a zero-based prime rank. -/
theorem mask_eq_kept {w : Nat} (bound : w ≤ 24989) (hw : eligible w = true) :
    registeredMask.testBit (WitegRankScan.rank eligible w) = kept w := by
  exact WitegRankScan.sound (a := 0) (n := 24990) (last := 1185)
    tail0 (Nat.zero_le _) (by omega) hw

/-- Eliminating every relevant table row suffices for the mask assertion. -/
theorem surviving_bit {w : Nat} (bound : w ≤ 24989) (hw : eligible w = true)
    (base : baseTable.testBit (tableIndex w) = false)
    (residue : residueTable.testBit (tableIndex w) = false)
    (stronger : strongerTable.testBit (tableIndex w) = false) :
    registeredMask.testBit (WitegRankScan.rank eligible w) = true := by
  rw [mask_eq_kept bound hw]
  simp [kept, base, residue, stronger]

end WitegMaskTables
