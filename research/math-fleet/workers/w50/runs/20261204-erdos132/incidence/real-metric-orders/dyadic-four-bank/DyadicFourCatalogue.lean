import Init

namespace Erdos132.DyadicFourCatalogue

structure Chart where
  n : Nat
  k : Nat
  word : Nat

def chart (j : Fin 86) : Chart  :=
  match j.val with
  | 0 => ⟨11,5,1785892508777487562287439215625790629995356894307⟩
  | 1 => ⟨11,5,1472919972779721380346908619717246206329939107849⟩
  | 2 => ⟨11,5,12457017911045120938578837187169481910316497110243⟩
  | 3 => ⟨11,5,11462931589027605481919313400737782241398728201⟩
  | 4 => ⟨11,6,8165933957745074882629637427251781853989800620292⟩
  | 5 => ⟨11,6,8177063167416306090725534339166132634788056008859⟩
  | 6 => ⟨11,6,7400863702052133000145368726964119876524088247451⟩
  | 7 => ⟨11,6,8131435831850744389844275191314791943523436857499⟩
  | 8 => ⟨11,6,6679553489110135801047361361077830869432983494693⟩
  | 9 => ⟨11,6,951542974648772844190772589328691710541095322825⟩
  | 10 => ⟨11,6,15624828628917475102378039099958365304435912578605⟩
  | 11 => ⟨11,6,24995932998476161110522218223616127734251082777426⟩
  | 12 => ⟨11,6,29612965877866408563405677525557902464863473907776⟩
  | 13 => ⟨11,6,20484151671741978317520595529600768271988613206180⟩
  | 14 => ⟨11,6,9638274083499317887796391785487025146379383622173⟩
  | 15 => ⟨11,6,8131479050092997995070476335816407114990836400283⟩
  | 16 => ⟨11,6,8547832979611118453092514132483265861755196582683⟩
  | 17 => ⟨11,6,9822363987662206733184701857723241555258073163045⟩
  | 18 => ⟨11,6,7423900322757810740495923789273805565221143388196⟩
  | 19 => ⟨11,6,8061120769988077934494441269685077435691785803373⟩
  | 20 => ⟨11,6,7320353867808317731807905549975409182624396695817⟩
  | 21 => ⟨11,6,12108257604349712966978407768085747406261860442188⟩
  | 22 => ⟨11,6,12457040598255383839633022900908537822984581032621⟩
  | 23 => ⟨11,6,127965912598913635123792530055317624033260876930⟩
  | 24 => ⟨11,6,17769619377435696867169762628797951276121397166153⟩
  | 25 => ⟨11,6,8894675237786919903414656928415180184418099701451⟩
  | 26 => ⟨11,6,12073496272257444827121013180624198763881112272978⟩
  | 27 => ⟨11,6,13337630042231085234193742714732175200020593481993⟩
  | 28 => ⟨11,6,8038438130663925501144769156033197561558365767324⟩
  | 29 => ⟨11,6,19778888610629206488170786647955361826055016517856⟩
  | 30 => ⟨11,6,5869046705062468710717454772389981518983747971169⟩
  | 31 => ⟨11,6,5868887549469871558023466103651148409565275368109⟩
  | 32 => ⟨11,6,13929959841533649449483807740668312465801856522061⟩
  | 33 => ⟨11,6,24879806971045948455462910415827219831226396317293⟩
  | 34 => ⟨11,6,13929959841532964308421937903788007760931737932139⟩
  | 35 => ⟨11,6,753587527733306201838925020119040274228851848809⟩
  | 36 => ⟨11,6,730773566545673340655511401408588267603632698029⟩
  | 37 => ⟨11,6,13930004737120367202432213124584159563157242487075⟩
  | 38 => ⟨11,6,7320353428991071846701398038313016954424226285395⟩
  | 39 => ⟨11,6,1497205217615391790034463159351666362924453115563⟩
  | 40 => ⟨11,6,11418428676837184746116545105693693717588062893⟩
  | 41 => ⟨11,6,13930004731602746897453117130113081113076436674057⟩
  | 42 => ⟨11,6,7341807473331124411468487632558350283044197079067⟩
  | 43 => ⟨11,6,950910265843467095620477121936040455457202274377⟩
  | 44 => ⟨11,6,7341787306740729059217755900448747882945142855277⟩
  | 45 => ⟨11,6,916723234342823086083237463449133583103653347401⟩
  | 46 => ⟨11,6,5846012479254780704419989529181505123389855239012⟩
  | 47 => ⟨11,6,13895683890260327032014332492809638752888172683555⟩
  | 48 => ⟨11,6,12422814154065328867550099570731597386843991458989⟩
  | 49 => ⟨11,6,12457087573632537965841668805482801225843719291101⟩
  | 50 => ⟨11,6,12422766710438570417231256378037243260165216143189⟩
  | 51 => ⟨11,6,12434427920306611797514763112915728791647871178333⟩
  | 52 => ⟨11,6,730779054615699479724734622804914715259574760193⟩
  | 53 => ⟨11,6,12422830879620739069371481381832306490841644508761⟩
  | 54 => ⟨11,6,7341762191256886506841822374961583928570037477732⟩
  | 55 => ⟨11,6,13896062714199780531560454477211186918015113474669⟩
  | 56 => ⟨11,6,1472941963262140462446324408245935453450747349165⟩
  | 57 => ⟨11,6,7330701021562648677334181764379751990930503217773⟩
  | 58 => ⟨11,6,12434360321172564917875761138969505155394501133021⟩
  | 59 => ⟨11,6,12457040598255383840197207068414539773978193433323⟩
  | 60 => ⟨11,6,12434449916306185454450571528348727503786925426340⟩
  | 61 => ⟨11,6,12422830884989327103606432370262784315636438533347⟩
  | 62 => ⟨11,6,5868842572384668215896408017580037107013709510427⟩
  | 63 => ⟨11,6,8072557595173888334104001397355695381045393766057⟩
  | 64 => ⟨11,6,8061273766540610492592375225855836242793973483172⟩
  | 65 => ⟨11,6,7307686608972590870981099824340163866932323336925⟩
  | 66 => ⟨11,6,91366851352442530096345427762235139249185793739⟩
  | 67 => ⟨11,6,200799435396218602778216862486478711093831265⟩
  | 68 => ⟨12,5,123006759256888699730208147236708914285364801430723829769⟩
  | 69 => ⟨12,6,158130939636615065289591151706862997011228724095068785362075⟩
  | 70 => ⟨12,6,13580128572693790904753681633301152187733168657051236608795⟩
  | 71 => ⟨12,6,107951575230270692671509574360465046888479916588465113287197⟩
  | 72 => ⟨12,6,182985050156136086143188696934582835382384656390447972754725⟩
  | 73 => ⟨12,6,13461467816251196983102533595932483542806493413339910723849⟩
  | 74 => ⟨12,6,13437543537199835952934305670843427667889758273134272588461⟩
  | 75 => ⟨12,6,153105602169172662047723876001166743590757097166127495413833⟩
  | 76 => ⟨12,6,264741910063466721101501786796490224236259872891986604307053⟩
  | 77 => ⟨12,6,13657840507699615091048101776513549550317810852943978672749⟩
  | 78 => ⟨12,6,101316345246046748377433342229189464368407759172471070395236⟩
  | 79 => ⟨12,6,114569965804146115951683205090349905300845953392811683415716⟩
  | 80 => ⟨12,6,50330799992784570481994136156540799588929371308479784190025⟩
  | 81 => ⟨12,6,57278601319440029405431453933894028434054287388443303786267⟩
  | 82 => ⟨12,6,63066046842813834942047637807071495976083258646677162665481⟩
  | 83 => ⟨13,6,11816151470277162317298857676312493870551131532973973890881902918780059⟩
  | 84 => ⟨13,6,453386624163605208189072350047048900549967342824962003068977693502235⟩
  | 85 => ⟨13,6,4475681954441702943070792694318191168464308950365921070440340496089161⟩
  | _ => ⟨0,0,0⟩

def digit (c : Chart) (i j : Nat) : Nat  :=
  let a := min i j
  let b := max i j
  let e := a*(2*c.n-a-1)/2+(b-a-1)
  (c.word >>> (3*e)) % 8

/-- Seven denotes absence of an internal hue. Otherwise it is the zero-based
position in the strictly increasing measured-squared-length list of this shape. -/
def screen (c : Chart) (a b : Nat) : Bool  :=  Id.run do
  if a == b || (a != 7 && a >= c.k) || (b != 7 && b+1 != c.k) then return false
  if b != 7 && a != 7 && a >= b then return false
  let active  :=  (if a == 7 then 0 else 1)+(if b == 7 then 0 else 1)
  if 4+active<c.k then return false
  let V := List.range c.n
  let fibre (i:Nat) := V.filter (fun j => i == j || (let d := digit c i j; d == a || d == b))
  let blocks := V.map fibre
  if !(blocks.all (fun B => B.length≤4)) || 4<blocks.eraseDups.length then return false
  if !(blocks.all (fun B => B.all (fun j => fibre j == B))) then return false
  return 8*c.n < (blocks.map (fun B => c.n-B.length)).sum

def listed (j : Fin 86) (a b : Nat) : Bool  :=
  match j.val with
  | 1 => a == 2 && b == 7
  | 2 => a == 2 && b == 7
  | 3 => a == 2 && b == 7
  | 42 => a == 2 && b == 5
  | 65 => a == 2 && b == 5
  | 68 => a == 2 && b == 7
  | 69 => a == 2 && b == 5
  | 75 => a == 2 && b == 5
  | 80 => a == 2 && b == 5
  | 81 => a == 2 && b == 5
  | 83 => a == 2 && b == 5
  | 85 => a == 2 && b == 5
  | _ => false

def checked (j : Fin 86) : Bool  :=
  (List.range 8).all fun a => (List.range 8).all (fun b => screen (chart j) a b  ==  listed j a b)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem case0 : checked 0 = true  :=  by decide +kernel
private theorem case1 : checked 1 = true  :=  by decide +kernel
private theorem case2 : checked 2 = true  :=  by decide +kernel
private theorem case3 : checked 3 = true  :=  by decide +kernel
private theorem case4 : checked 4 = true  :=  by decide +kernel
private theorem case5 : checked 5 = true  :=  by decide +kernel
private theorem case6 : checked 6 = true  :=  by decide +kernel
private theorem case7 : checked 7 = true  :=  by decide +kernel
private theorem case8 : checked 8 = true  :=  by decide +kernel
private theorem case9 : checked 9 = true  :=  by decide +kernel
private theorem case10 : checked 10 = true  :=  by decide +kernel
private theorem case11 : checked 11 = true  :=  by decide +kernel
private theorem case12 : checked 12 = true  :=  by decide +kernel
private theorem case13 : checked 13 = true  :=  by decide +kernel
private theorem case14 : checked 14 = true  :=  by decide +kernel
private theorem case15 : checked 15 = true  :=  by decide +kernel
private theorem case16 : checked 16 = true  :=  by decide +kernel
private theorem case17 : checked 17 = true  :=  by decide +kernel
private theorem case18 : checked 18 = true  :=  by decide +kernel
private theorem case19 : checked 19 = true  :=  by decide +kernel
private theorem case20 : checked 20 = true  :=  by decide +kernel
private theorem case21 : checked 21 = true  :=  by decide +kernel
private theorem case22 : checked 22 = true  :=  by decide +kernel
private theorem case23 : checked 23 = true  :=  by decide +kernel
private theorem case24 : checked 24 = true  :=  by decide +kernel
private theorem case25 : checked 25 = true  :=  by decide +kernel
private theorem case26 : checked 26 = true  :=  by decide +kernel
private theorem case27 : checked 27 = true  :=  by decide +kernel
private theorem case28 : checked 28 = true  :=  by decide +kernel
private theorem case29 : checked 29 = true  :=  by decide +kernel
private theorem case30 : checked 30 = true  :=  by decide +kernel
private theorem case31 : checked 31 = true  :=  by decide +kernel
private theorem case32 : checked 32 = true  :=  by decide +kernel
private theorem case33 : checked 33 = true  :=  by decide +kernel
private theorem case34 : checked 34 = true  :=  by decide +kernel
private theorem case35 : checked 35 = true  :=  by decide +kernel
private theorem case36 : checked 36 = true  :=  by decide +kernel
private theorem case37 : checked 37 = true  :=  by decide +kernel
private theorem case38 : checked 38 = true  :=  by decide +kernel
private theorem case39 : checked 39 = true  :=  by decide +kernel
private theorem case40 : checked 40 = true  :=  by decide +kernel
private theorem case41 : checked 41 = true  :=  by decide +kernel
private theorem case42 : checked 42 = true  :=  by decide +kernel
private theorem case43 : checked 43 = true  :=  by decide +kernel
private theorem case44 : checked 44 = true  :=  by decide +kernel
private theorem case45 : checked 45 = true  :=  by decide +kernel
private theorem case46 : checked 46 = true  :=  by decide +kernel
private theorem case47 : checked 47 = true  :=  by decide +kernel
private theorem case48 : checked 48 = true  :=  by decide +kernel
private theorem case49 : checked 49 = true  :=  by decide +kernel
private theorem case50 : checked 50 = true  :=  by decide +kernel
private theorem case51 : checked 51 = true  :=  by decide +kernel
private theorem case52 : checked 52 = true  :=  by decide +kernel
private theorem case53 : checked 53 = true  :=  by decide +kernel
private theorem case54 : checked 54 = true  :=  by decide +kernel
private theorem case55 : checked 55 = true  :=  by decide +kernel
private theorem case56 : checked 56 = true  :=  by decide +kernel
private theorem case57 : checked 57 = true  :=  by decide +kernel
private theorem case58 : checked 58 = true  :=  by decide +kernel
private theorem case59 : checked 59 = true  :=  by decide +kernel
private theorem case60 : checked 60 = true  :=  by decide +kernel
private theorem case61 : checked 61 = true  :=  by decide +kernel
private theorem case62 : checked 62 = true  :=  by decide +kernel
private theorem case63 : checked 63 = true  :=  by decide +kernel
private theorem case64 : checked 64 = true  :=  by decide +kernel
private theorem case65 : checked 65 = true  :=  by decide +kernel
private theorem case66 : checked 66 = true  :=  by decide +kernel
private theorem case67 : checked 67 = true  :=  by decide +kernel
private theorem case68 : checked 68 = true  :=  by decide +kernel
private theorem case69 : checked 69 = true  :=  by decide +kernel
private theorem case70 : checked 70 = true  :=  by decide +kernel
private theorem case71 : checked 71 = true  :=  by decide +kernel
private theorem case72 : checked 72 = true  :=  by decide +kernel
private theorem case73 : checked 73 = true  :=  by decide +kernel
private theorem case74 : checked 74 = true  :=  by decide +kernel
private theorem case75 : checked 75 = true  :=  by decide +kernel
private theorem case76 : checked 76 = true  :=  by decide +kernel
private theorem case77 : checked 77 = true  :=  by decide +kernel
private theorem case78 : checked 78 = true  :=  by decide +kernel
private theorem case79 : checked 79 = true  :=  by decide +kernel
private theorem case80 : checked 80 = true  :=  by decide +kernel
private theorem case81 : checked 81 = true  :=  by decide +kernel
private theorem case82 : checked 82 = true  :=  by decide +kernel
private theorem case83 : checked 83 = true  :=  by decide +kernel
private theorem case84 : checked 84 = true  :=  by decide +kernel
private theorem case85 : checked 85 = true  :=  by decide +kernel

theorem all (j : Fin 86) : checked j = true  :=  by
  match j with
  | ⟨0,_⟩ => exact case0
  | ⟨1,_⟩ => exact case1
  | ⟨2,_⟩ => exact case2
  | ⟨3,_⟩ => exact case3
  | ⟨4,_⟩ => exact case4
  | ⟨5,_⟩ => exact case5
  | ⟨6,_⟩ => exact case6
  | ⟨7,_⟩ => exact case7
  | ⟨8,_⟩ => exact case8
  | ⟨9,_⟩ => exact case9
  | ⟨10,_⟩ => exact case10
  | ⟨11,_⟩ => exact case11
  | ⟨12,_⟩ => exact case12
  | ⟨13,_⟩ => exact case13
  | ⟨14,_⟩ => exact case14
  | ⟨15,_⟩ => exact case15
  | ⟨16,_⟩ => exact case16
  | ⟨17,_⟩ => exact case17
  | ⟨18,_⟩ => exact case18
  | ⟨19,_⟩ => exact case19
  | ⟨20,_⟩ => exact case20
  | ⟨21,_⟩ => exact case21
  | ⟨22,_⟩ => exact case22
  | ⟨23,_⟩ => exact case23
  | ⟨24,_⟩ => exact case24
  | ⟨25,_⟩ => exact case25
  | ⟨26,_⟩ => exact case26
  | ⟨27,_⟩ => exact case27
  | ⟨28,_⟩ => exact case28
  | ⟨29,_⟩ => exact case29
  | ⟨30,_⟩ => exact case30
  | ⟨31,_⟩ => exact case31
  | ⟨32,_⟩ => exact case32
  | ⟨33,_⟩ => exact case33
  | ⟨34,_⟩ => exact case34
  | ⟨35,_⟩ => exact case35
  | ⟨36,_⟩ => exact case36
  | ⟨37,_⟩ => exact case37
  | ⟨38,_⟩ => exact case38
  | ⟨39,_⟩ => exact case39
  | ⟨40,_⟩ => exact case40
  | ⟨41,_⟩ => exact case41
  | ⟨42,_⟩ => exact case42
  | ⟨43,_⟩ => exact case43
  | ⟨44,_⟩ => exact case44
  | ⟨45,_⟩ => exact case45
  | ⟨46,_⟩ => exact case46
  | ⟨47,_⟩ => exact case47
  | ⟨48,_⟩ => exact case48
  | ⟨49,_⟩ => exact case49
  | ⟨50,_⟩ => exact case50
  | ⟨51,_⟩ => exact case51
  | ⟨52,_⟩ => exact case52
  | ⟨53,_⟩ => exact case53
  | ⟨54,_⟩ => exact case54
  | ⟨55,_⟩ => exact case55
  | ⟨56,_⟩ => exact case56
  | ⟨57,_⟩ => exact case57
  | ⟨58,_⟩ => exact case58
  | ⟨59,_⟩ => exact case59
  | ⟨60,_⟩ => exact case60
  | ⟨61,_⟩ => exact case61
  | ⟨62,_⟩ => exact case62
  | ⟨63,_⟩ => exact case63
  | ⟨64,_⟩ => exact case64
  | ⟨65,_⟩ => exact case65
  | ⟨66,_⟩ => exact case66
  | ⟨67,_⟩ => exact case67
  | ⟨68,_⟩ => exact case68
  | ⟨69,_⟩ => exact case69
  | ⟨70,_⟩ => exact case70
  | ⟨71,_⟩ => exact case71
  | ⟨72,_⟩ => exact case72
  | ⟨73,_⟩ => exact case73
  | ⟨74,_⟩ => exact case74
  | ⟨75,_⟩ => exact case75
  | ⟨76,_⟩ => exact case76
  | ⟨77,_⟩ => exact case77
  | ⟨78,_⟩ => exact case78
  | ⟨79,_⟩ => exact case79
  | ⟨80,_⟩ => exact case80
  | ⟨81,_⟩ => exact case81
  | ⟨82,_⟩ => exact case82
  | ⟨83,_⟩ => exact case83
  | ⟨84,_⟩ => exact case84
  | ⟨85,_⟩ => exact case85
  | ⟨n+86,h⟩ => omega

theorem rich_iff_listed (j : Fin 86) {a b : Nat} (ha : a<8) (hb : b<8) :
    screen (chart j) a b = listed j a b  :=  by
  have t  :=  List.all_eq_true.mp (all j) a (List.mem_range.mpr ha)
  have w  :=  List.all_eq_true.mp t b (List.mem_range.mpr hb)
  exact beq_iff_eq.mp w

#print axioms all
#print axioms rich_iff_listed

end Erdos132.DyadicFourCatalogue
