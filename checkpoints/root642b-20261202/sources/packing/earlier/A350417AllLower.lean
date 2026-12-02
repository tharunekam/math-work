module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Dedup

/-! Constructive lower bounds for the 61 heights listed in OEIS A350417.
Each row contains a finite placement certificate. The last theorem proves that
all 61 represented packings attain their listed heights with no voids.
Antoine Beaulieu introduced the sequence in 2021, with a correction to width 19
and extensions from width 21 by Pontus von Brömssen in 2022.
Source: https://oeis.org/A350417 -/

@[expose] public section

namespace A350417
namespace Lower
abbrev NatPositions := Nat → Nat × Nat

def inColumn (p : NatPositions) (i : Nat) (sizes : List Nat) : List Nat :=
  sizes.filter (fun s => (p s).1 ≤ i && i < (p s).1+s)

def chain (p : NatPositions) (base : Nat) : List Nat → Bool
  | [] => true
  | s :: rest => ((p s).2 == base) && chain p (base+s) rest

def check (n T : Nat) (sizes : List Nat) (p : NatPositions) : Bool :=
  sizes.all (fun s => 0 < s && s ≤ n && (p s).1+s ≤ n) &&
  sizes.all (fun s => sizes.all (fun t => s == t ||
    (p s).1+s ≤ (p t).1 || (p t).1+t ≤ (p s).1 ||
    (p s).2+s ≤ (p t).2 || (p t).2+t ≤ (p s).2)) &&
  (List.range n).all (fun i => chain p 0 (inColumn p i sizes) &&
    T ≤ (inColumn p i sizes).foldl (·+·) 0)
end Lower
namespace Lower
def listedHeight (n : Nat) : Nat := [0, 1, 2, 4, 5, 7, 8, 12, 12, 16, 15, 20, 24, 26, 25, 30, 29, 35, 33, 40, 40, 47, 46, 61, 51, 73, 56, 63, 61, 71, 71, 82, 82, 90, 83, 96, 95, 108, 99, 108, 111, 127, 102, 146, 144, 130, 150, 150, 161, 144, 160, 175, 173, 186, 162, 183, 179, 200, 182, 202, 197, 226][n]!
def rowData1 : List Nat × Nat := ([1], 0)
def rowData2 : List Nat × Nat := ([2], 0)
def rowData3 : List Nat × Nat := ([3, 1, 2], 51811188736)
def rowData4 : List Nat × Nat := ([4, 1, 3], 1130297957548032)
def rowData5 : List Nat × Nat := ([5, 2, 3], 1416256875921408)
def rowData6 : List Nat × Nat := ([6, 2, 4], 27814231401719398400)
def rowData7 : List Nat × Nat := ([7, 3, 4, 2, 1, 5], 833530184171900131901440)
def rowData8 : List Nat × Nat := ([8, 3, 5, 2, 1], 608004686921455625076736)
def rowData9 : List Nat × Nat := ([9, 4, 5, 3, 1, 6], 17389873773985675488087031808)
def rowData10 : List Nat × Nat := ([10, 4, 6, 3, 1], 12456771691429939850134994944)
def rowData11 : List Nat × Nat := ([11, 5, 6, 4, 1, 7], 346082328748014622923310254587904)
def rowData12 : List Nat × Nat := ([12, 5, 7, 3, 2, 1, 8, 4], 6334847140891890598742261467458879488)
def rowData13 : List Nat × Nat := ([13, 6, 7, 5, 1, 8, 3, 2], 6672367052112657426848793100786155520)
def rowData14 : List Nat × Nat := ([14, 6, 8, 4, 2, 10, 3, 1], 1968040768453779275970102300731525553132191744)
def rowData15 : List Nat × Nat := ([15, 7, 8, 6, 1, 9, 4, 2], 125739355832612344163802168370243360096256)
def rowData16 : List Nat × Nat := ([16, 7, 9, 5, 2, 11, 4, 1], 36651720836396830143967228049534559855945124478976)
def rowData17 : List Nat × Nat := ([17, 8, 9, 7, 1, 10, 4, 3], 2329127319689804333809109440926905627887910912)
def rowData18 : List Nat × Nat := ([18, 8, 10, 6, 2, 12, 5, 1], 672711667260570675289133875263632354444644712833957888)
def rowData19 : List Nat × Nat := ([19, 8, 11, 5, 3, 2, 12, 7, 6, 1], 721004246933796340217688883036729552109960901904400384)
def rowData20 : List Nat × Nat := ([20, 9, 11, 7, 2, 5, 8, 12, 4, 3, 1], 862058177293585751264984568686563705685119429233655808)
def rowData21 : List Nat × Nat := ([21, 10, 11, 9, 1, 12, 5, 4, 16, 3, 2], 76054009548031955630401641533283366278473563922862684815665661647929344)
def rowData22 : List Nat × Nat := ([22, 10, 12, 8, 2, 5, 9, 1, 4, 6, 3, 16], 74355532908001465084228415936868355558990803900820052309990674103664640)
def rowData23 : List Nat × Nat := ([23, 11, 12, 10, 1, 13, 6, 4, 2, 15, 8, 5, 3], 5068154050342329367421484770107235625672765392994827345615491596288)
def rowData24 : List Nat × Nat := ([24, 11, 13, 9, 2, 15, 5, 4, 1, 3, 6], 3911364342235589204156521488960069067024714292198625241056558530560)
def rowData25 : List Nat × Nat := ([25, 12, 13, 11, 1, 14, 7, 4, 3, 15, 10, 8, 2, 17], 1897593753064924351545410011743247272450731531628976421834790365681650155520)
def rowData26 : List Nat × Nat := ([26, 12, 14, 7, 3, 2, 1, 15, 4, 11, 10, 5], 4230760543633579505697760731829461780364942179900407986537738960896)
def rowData27 : List Nat × Nat := ([27, 13, 14, 12, 1, 15, 8, 4, 19, 5, 3], 425907388969410332874267064265042978847081628255033834164738350654416262005851881472)
def rowData28 : List Nat × Nat := ([28, 13, 15, 11, 2, 17, 6, 5, 1, 4, 7, 14, 3], 1220449612966191482509895337298093312604604840243194795266478406993351639040)
def rowData29 : List Nat × Nat := ([29, 14, 15, 13, 1, 16, 9, 4, 8, 12, 6, 3, 11], 76272766401313034922543082955827137184284588122896272776542526926700544)
def rowData30 : List Nat × Nat := ([30, 13, 17, 9, 4, 5, 16, 14, 6, 10, 11, 3, 7, 2], 853910317013316611387359721245703468080229781361309056761236868279996252160)
def rowData31 : List Nat × Nat := ([31, 14, 17, 11, 3, 8, 12, 15, 4, 16, 10, 5, 21, 9, 1], 155133021072723206890025362306819137678688548870467397209110462680622838847067034069350105088)
def rowData32 : List Nat × Nat := ([32, 15, 8, 9, 7, 1, 10, 18, 4, 14, 21, 11, 6, 5, 3, 2], 132407338461763364520225588561672168373685774109459515087118787774305424955151664893240115200)
def rowData33 : List Nat × Nat := ([33, 14, 19, 9, 5, 4, 20, 13, 10, 3, 7, 16, 17, 8, 6, 2], 6490708851085674024374581460399538257512647342452110596342825494488749041887694941061120)
def rowData34 : List Nat × Nat := ([34, 14, 20, 9, 5, 4, 1, 3, 18, 16, 7, 11, 10, 6, 13], 4254444899101230128161121643198572632345961721781678657519689721749378938664268890062848)
def rowData35 : List Nat × Nat := ([35, 17, 18, 16, 1, 19, 12, 4, 8, 15, 13, 7, 22, 10, 3], 2910386632684632419592428803361030546504993820440845486357498735334453252911442216979854807793664)
def rowData36 : List Nat × Nat := ([36, 16, 20, 11, 5, 1, 19, 6, 17, 7, 12, 15, 2, 9, 4, 8, 13], 4507418804494336309933183905534961935940836665132129719649120849900855194721277121396736)
def rowData37 : List Nat × Nat := ([37, 18, 19, 17, 1, 20, 13, 4, 9, 15, 16, 6, 21, 11, 5, 3, 2], 185886528674130542124881376896763461141732916569368558662593979769135228538165846207641174016)
def rowData38 : List Nat × Nat := ([38, 18, 20, 16, 2, 9, 13, 5, 4, 17, 21, 6, 11, 12, 8, 1, 7], 146671349834886553661626751436037534946681059782467224400188216675713528768922144341434368000)
def rowData39 : List Nat × Nat := ([39, 19, 20, 18, 1, 21, 14, 4, 10, 15, 17, 7, 2, 13, 9, 6, 3, 12, 5], 120762925080323031369190910663776577653970286450374935014220498588444616116340709264552394752)
def rowData40 : List Nat × Nat := ([40, 18, 22, 14, 4, 10, 16, 17, 7, 1, 15, 8, 2, 6, 19, 21, 11, 5, 3], 1344568608321048094399826035025887080032577334919826775448222378332951784517087302158193554489344)
def rowData41 : List Nat × Nat := ([41, 17, 24, 11, 6, 5, 1, 4, 21, 20, 3, 18, 23, 8, 10, 15, 14, 2, 12, 26], 303582008789423311204389101874862180308990292375989870549680305959986206534447813050577433548761575080306667683840)
def rowData42 : List Nat × Nat := ([42, 18, 24, 12, 6, 5, 25, 1, 4, 10, 3, 7, 17, 14, 11, 9, 8], 9727106427243414101878601944421307243151987553015433215860630689738897234634751505134018798834682659664494592)
def rowData43 : List Nat × Nat := ([43, 20, 23, 17, 3, 14, 12, 2, 10, 25, 8, 18, 24, 1, 19, 4, 15, 28, 9, 6], 83277558568314545670033738002168645182268376734604189726191108804459776884525831463479301561007898064192292659498522640384)
def rowData44 : List Nat × Nat := ([44, 19, 25, 13, 6, 7, 24, 20, 3, 21, 23, 5, 16, 17, 11, 27, 9, 8], 5132726969929889179192675949657465994561515062052083195862297156015653291910095469994368471907489735098936134582927360)
def rowData45 : List Nat × Nat := ([45, 22, 23, 21, 1, 24, 13, 8, 7, 17, 5, 3, 10, 18, 12, 15, 16, 2, 14, 9, 6], 612175030885986449264521743754225189959691484967332560846928900006055658208463760156072849669242882441216)
def rowData46 : List Nat × Nat := ([46, 21, 25, 17, 4, 13, 16, 27, 3, 19, 5, 14, 15, 8, 9, 7, 1, 24, 22, 18, 6, 20, 2], 3309768527298437807371472559039030429305590163415273119353257764549383159549874321079878967508002920445933305952829440)
def rowData47 : List Nat × Nat := ([47, 22, 25, 19, 3, 11, 17, 5, 6, 23, 1, 24, 21, 2, 26, 14, 7, 33, 10, 4], 106104963620435679556312680502046811271221196207407844512254043420853873348877421378007644195153524159715129261298014145730141051353995946606592)
def rowData48 : List Nat × Nat := ([48, 20, 28, 12, 8, 4, 13, 19, 16, 7, 6, 25, 23, 22, 1, 26, 17, 5, 31, 14, 3], 415279376106670355145314760883806433566379855806196495579524306588038730690771529748008654849853894815625496893510932027389628137177088)
def rowData49 : List Nat × Nat := ([49, 19, 30, 12, 7, 3, 4, 2, 1, 15, 20, 14, 24, 5, 25, 18, 6, 31, 10, 8], 352869578699549342417201741045574616690263573892806641702335012090891743583619262199241648617676284242194797217101998905417061141544960)
def rowData50 : List Nat × Nat := ([50, 24, 26, 22, 2, 28, 14, 8, 6, 30, 20, 16, 4, 15, 19, 13, 3, 18, 10, 9, 12, 1], 18076506766033253656182411047104472630567651524017372742152631794026534470802465080733945658648511325315660432497958044115085230080)
def rowData51 : List Nat × Nat := ([51, 22, 29, 15, 7, 8, 28, 23, 3, 25, 26, 4, 21, 30, 10, 11, 9, 1, 12, 24, 6, 13, 2], 23741527365264835265547410854871313684336061815514973519229601538923688628845800566138051425514628962344899755216562031658963419136)
def rowData52 : List Nat × Nat := ([52, 25, 27, 23, 2, 29, 15, 8, 7, 30, 22, 21, 1, 31, 12, 9, 3, 6, 26, 5, 11, 4], 392761892761711776792868230936684455158267225201527731070352826692796002776263379997144285785860679023120490860141713733889770869047296)
def rowData53 : List Nat × Nat := ([53, 26, 27, 25, 1, 28, 21, 4, 17, 15, 2, 13, 29, 11, 24, 23, 6, 30, 14, 9], 27790295865752795675252330565987262933370040456226836202838633447824544669446255157551980324770677727513827053542533601897049636864)
def rowData54 : List Nat × Nat := ([54, 26, 28, 24, 2, 30, 16, 8, 13, 25, 11, 5, 6, 12, 17, 18, 19, 10, 7, 3, 21, 1, 20, 9, 4], 14274916663447765990908727073485475828617551050586364335731468827204991654609076086782571971614628757346666499245076671160852709376)
def rowData55 : List Nat × Nat := ([55, 27, 28, 21, 6, 5, 23, 11, 4, 7, 25, 30, 17, 8, 9, 29, 26, 16, 13, 14, 12, 3, 10, 19], 18438071645186854568398877530272126587439863454514249438348703783551193482807474972306563694146177657562162167333427285532637921280)
def rowData56 : List Nat × Nat := ([56, 27, 29, 25, 2, 31, 17, 8, 9, 30, 26, 5, 12, 13, 24, 7, 18, 1, 14, 3, 11, 20, 4, 21], 242462410905791157547793169084423805474232407658802237380561949355714733762627148613985461450973125264402038914211574159670503191248896)
def rowData57 : List Nat × Nat := ([57, 27, 30, 13, 11, 3, 8, 25, 2, 17, 15, 31, 26, 5, 21, 20, 16, 4, 33, 24, 18, 6, 1, 32, 7], 121475911603578222036811593477728951076644947830138145356143175992560430522176933621359848541263064429119123540091560539617550954405244740960256)
def rowData58 : List Nat × Nat := ([58, 28, 30, 26, 2, 32, 18, 8, 10, 7, 11, 12, 3, 4, 31, 14, 1, 13, 27, 15, 16, 5, 22, 9, 6, 21], 4112822609980968015187106896142328600509177190222220266256563698177981719029108137512583758472361489011632305014165353967396828524068945920)
def rowData59 : List Nat × Nat := ([59, 28, 31, 25, 3, 14, 20, 8, 6, 26, 33, 11, 15, 24, 9, 7, 4, 19, 16, 23, 1, 36, 13, 10], 571036444766351517252152374913020864818940276714737268484931708459046345661024691617079172220565101514741319169478524301147808747000548608171046767462563840)
def rowData60 : List Nat × Nat := ([60, 28, 15, 17, 13, 2, 19, 33, 8, 27, 23, 7, 3, 1, 5, 21, 4, 16, 31, 29, 11, 18, 22, 9, 20, 12, 6], 67068816919541929540602752319769955841891114820373997179830091644321429437823171989727452778489662021131102522017082459095901686216273354571776)
def rowData61 : List Nat × Nat := ([61, 27, 34, 20, 7, 13, 28, 21, 12, 9, 3, 31, 30, 5, 26, 35, 10, 16, 4, 6, 39, 22, 14, 8], 2859955900060074338525639221470038463071928957293872248498841026709432931949382940260581440923809567599651092531084764361168387834847961822695799208173971268079703818240)
def witnessData : Nat → List Nat × Nat
  | 1 => rowData1
  | 2 => rowData2
  | 3 => rowData3
  | 4 => rowData4
  | 5 => rowData5
  | 6 => rowData6
  | 7 => rowData7
  | 8 => rowData8
  | 9 => rowData9
  | 10 => rowData10
  | 11 => rowData11
  | 12 => rowData12
  | 13 => rowData13
  | 14 => rowData14
  | 15 => rowData15
  | 16 => rowData16
  | 17 => rowData17
  | 18 => rowData18
  | 19 => rowData19
  | 20 => rowData20
  | 21 => rowData21
  | 22 => rowData22
  | 23 => rowData23
  | 24 => rowData24
  | 25 => rowData25
  | 26 => rowData26
  | 27 => rowData27
  | 28 => rowData28
  | 29 => rowData29
  | 30 => rowData30
  | 31 => rowData31
  | 32 => rowData32
  | 33 => rowData33
  | 34 => rowData34
  | 35 => rowData35
  | 36 => rowData36
  | 37 => rowData37
  | 38 => rowData38
  | 39 => rowData39
  | 40 => rowData40
  | 41 => rowData41
  | 42 => rowData42
  | 43 => rowData43
  | 44 => rowData44
  | 45 => rowData45
  | 46 => rowData46
  | 47 => rowData47
  | 48 => rowData48
  | 49 => rowData49
  | 50 => rowData50
  | 51 => rowData51
  | 52 => rowData52
  | 53 => rowData53
  | 54 => rowData54
  | 55 => rowData55
  | 56 => rowData56
  | 57 => rowData57
  | 58 => rowData58
  | 59 => rowData59
  | 60 => rowData60
  | 61 => rowData61
  | _ => ([], 0)
def witnessSizes (n : Nat) : List Nat := (witnessData n).1
def witnessPositions (n : Nat) : NatPositions := fun size =>
  let z := (witnessData n).2 / 16384^size
  (z % 64, (z / 64) % 256)
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
theorem checked_1 : check 1 (listedHeight 1) (witnessSizes 1) (witnessPositions 1) = true := by
  decide +kernel

theorem checked_2 : check 2 (listedHeight 2) (witnessSizes 2) (witnessPositions 2) = true := by
  decide +kernel

theorem checked_3 : check 3 (listedHeight 3) (witnessSizes 3) (witnessPositions 3) = true := by
  decide +kernel

theorem checked_4 : check 4 (listedHeight 4) (witnessSizes 4) (witnessPositions 4) = true := by
  decide +kernel

theorem checked_5 : check 5 (listedHeight 5) (witnessSizes 5) (witnessPositions 5) = true := by
  decide +kernel

theorem checked_6 : check 6 (listedHeight 6) (witnessSizes 6) (witnessPositions 6) = true := by
  decide +kernel

theorem checked_7 : check 7 (listedHeight 7) (witnessSizes 7) (witnessPositions 7) = true := by
  decide +kernel

theorem checked_8 : check 8 (listedHeight 8) (witnessSizes 8) (witnessPositions 8) = true := by
  decide +kernel

theorem checked_9 : check 9 (listedHeight 9) (witnessSizes 9) (witnessPositions 9) = true := by
  decide +kernel

theorem checked_10 : check 10 (listedHeight 10) (witnessSizes 10) (witnessPositions 10) = true := by
  decide +kernel

theorem checked_11 : check 11 (listedHeight 11) (witnessSizes 11) (witnessPositions 11) = true := by
  decide +kernel

theorem checked_12 : check 12 (listedHeight 12) (witnessSizes 12) (witnessPositions 12) = true := by
  decide +kernel

theorem checked_13 : check 13 (listedHeight 13) (witnessSizes 13) (witnessPositions 13) = true := by
  decide +kernel

theorem checked_14 : check 14 (listedHeight 14) (witnessSizes 14) (witnessPositions 14) = true := by
  decide +kernel

theorem checked_15 : check 15 (listedHeight 15) (witnessSizes 15) (witnessPositions 15) = true := by
  decide +kernel

theorem checked_16 : check 16 (listedHeight 16) (witnessSizes 16) (witnessPositions 16) = true := by
  decide +kernel

theorem checked_17 : check 17 (listedHeight 17) (witnessSizes 17) (witnessPositions 17) = true := by
  decide +kernel

theorem checked_18 : check 18 (listedHeight 18) (witnessSizes 18) (witnessPositions 18) = true := by
  decide +kernel

theorem checked_19 : check 19 (listedHeight 19) (witnessSizes 19) (witnessPositions 19) = true := by
  decide +kernel

theorem checked_20 : check 20 (listedHeight 20) (witnessSizes 20) (witnessPositions 20) = true := by
  decide +kernel

theorem checked_21 : check 21 (listedHeight 21) (witnessSizes 21) (witnessPositions 21) = true := by
  decide +kernel

theorem checked_22 : check 22 (listedHeight 22) (witnessSizes 22) (witnessPositions 22) = true := by
  decide +kernel

theorem checked_23 : check 23 (listedHeight 23) (witnessSizes 23) (witnessPositions 23) = true := by
  decide +kernel

theorem checked_24 : check 24 (listedHeight 24) (witnessSizes 24) (witnessPositions 24) = true := by
  decide +kernel

theorem checked_25 : check 25 (listedHeight 25) (witnessSizes 25) (witnessPositions 25) = true := by
  decide +kernel

theorem checked_26 : check 26 (listedHeight 26) (witnessSizes 26) (witnessPositions 26) = true := by
  decide +kernel

theorem checked_27 : check 27 (listedHeight 27) (witnessSizes 27) (witnessPositions 27) = true := by
  decide +kernel

theorem checked_28 : check 28 (listedHeight 28) (witnessSizes 28) (witnessPositions 28) = true := by
  decide +kernel

theorem checked_29 : check 29 (listedHeight 29) (witnessSizes 29) (witnessPositions 29) = true := by
  decide +kernel

theorem checked_30 : check 30 (listedHeight 30) (witnessSizes 30) (witnessPositions 30) = true := by
  decide +kernel

theorem checked_31 : check 31 (listedHeight 31) (witnessSizes 31) (witnessPositions 31) = true := by
  decide +kernel

theorem checked_32 : check 32 (listedHeight 32) (witnessSizes 32) (witnessPositions 32) = true := by
  decide +kernel

theorem checked_33 : check 33 (listedHeight 33) (witnessSizes 33) (witnessPositions 33) = true := by
  decide +kernel

theorem checked_34 : check 34 (listedHeight 34) (witnessSizes 34) (witnessPositions 34) = true := by
  decide +kernel

theorem checked_35 : check 35 (listedHeight 35) (witnessSizes 35) (witnessPositions 35) = true := by
  decide +kernel

theorem checked_36 : check 36 (listedHeight 36) (witnessSizes 36) (witnessPositions 36) = true := by
  decide +kernel

theorem checked_37 : check 37 (listedHeight 37) (witnessSizes 37) (witnessPositions 37) = true := by
  decide +kernel

theorem checked_38 : check 38 (listedHeight 38) (witnessSizes 38) (witnessPositions 38) = true := by
  decide +kernel

theorem checked_39 : check 39 (listedHeight 39) (witnessSizes 39) (witnessPositions 39) = true := by
  decide +kernel

theorem checked_40 : check 40 (listedHeight 40) (witnessSizes 40) (witnessPositions 40) = true := by
  decide +kernel

theorem checked_41 : check 41 (listedHeight 41) (witnessSizes 41) (witnessPositions 41) = true := by
  decide +kernel

theorem checked_42 : check 42 (listedHeight 42) (witnessSizes 42) (witnessPositions 42) = true := by
  decide +kernel

theorem checked_43 : check 43 (listedHeight 43) (witnessSizes 43) (witnessPositions 43) = true := by
  decide +kernel

theorem checked_44 : check 44 (listedHeight 44) (witnessSizes 44) (witnessPositions 44) = true := by
  decide +kernel

theorem checked_45 : check 45 (listedHeight 45) (witnessSizes 45) (witnessPositions 45) = true := by
  decide +kernel

theorem checked_46 : check 46 (listedHeight 46) (witnessSizes 46) (witnessPositions 46) = true := by
  decide +kernel

theorem checked_47 : check 47 (listedHeight 47) (witnessSizes 47) (witnessPositions 47) = true := by
  decide +kernel

theorem checked_48 : check 48 (listedHeight 48) (witnessSizes 48) (witnessPositions 48) = true := by
  decide +kernel

theorem checked_49 : check 49 (listedHeight 49) (witnessSizes 49) (witnessPositions 49) = true := by
  decide +kernel

theorem checked_50 : check 50 (listedHeight 50) (witnessSizes 50) (witnessPositions 50) = true := by
  decide +kernel

theorem checked_51 : check 51 (listedHeight 51) (witnessSizes 51) (witnessPositions 51) = true := by
  decide +kernel

theorem checked_52 : check 52 (listedHeight 52) (witnessSizes 52) (witnessPositions 52) = true := by
  decide +kernel

theorem checked_53 : check 53 (listedHeight 53) (witnessSizes 53) (witnessPositions 53) = true := by
  decide +kernel

theorem checked_54 : check 54 (listedHeight 54) (witnessSizes 54) (witnessPositions 54) = true := by
  decide +kernel

theorem checked_55 : check 55 (listedHeight 55) (witnessSizes 55) (witnessPositions 55) = true := by
  decide +kernel

theorem checked_56 : check 56 (listedHeight 56) (witnessSizes 56) (witnessPositions 56) = true := by
  decide +kernel

theorem checked_57 : check 57 (listedHeight 57) (witnessSizes 57) (witnessPositions 57) = true := by
  decide +kernel

theorem checked_58 : check 58 (listedHeight 58) (witnessSizes 58) (witnessPositions 58) = true := by
  decide +kernel

theorem checked_59 : check 59 (listedHeight 59) (witnessSizes 59) (witnessPositions 59) = true := by
  decide +kernel

theorem checked_60 : check 60 (listedHeight 60) (witnessSizes 60) (witnessPositions 60) = true := by
  decide +kernel

theorem checked_61 : check 61 (listedHeight 61) (witnessSizes 61) (witnessPositions 61) = true := by
  decide +kernel

theorem all_checked : (List.range 61).all (fun k =>
    check (k+1) (listedHeight (k+1)) (witnessSizes (k+1)) (witnessPositions (k+1))) = true := by
  have hrange : List.range 61 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] := by decide +kernel
  rw [hrange]
  simp only [List.all_cons, List.all_nil, Nat.reduceAdd, checked_1, checked_2, checked_3, checked_4, checked_5, checked_6, checked_7, checked_8, checked_9, checked_10, checked_11, checked_12, checked_13, checked_14, checked_15, checked_16, checked_17, checked_18, checked_19, checked_20, checked_21, checked_22, checked_23, checked_24, checked_25, checked_26, checked_27, checked_28, checked_29, checked_30, checked_31, checked_32, checked_33, checked_34, checked_35, checked_36, checked_37, checked_38, checked_39, checked_40, checked_41, checked_42, checked_43, checked_44, checked_45, checked_46, checked_47, checked_48, checked_49, checked_50, checked_51, checked_52, checked_53, checked_54, checked_55, checked_56, checked_57, checked_58, checked_59, checked_60, checked_61, Bool.true_and]
#print axioms all_checked
end Lower
end A350417

namespace A350417

abbrev Skyline := Nat → Nat
abbrev Positions := Nat → ℝ × ℝ

def spans (p : Positions) (s : Nat) (x : ℝ) : Prop :=
  (p s).1 ≤ x ∧ x < (p s).1 + s

def occupies (p : Positions) (s : Nat) (x y : ℝ) : Prop :=
  spans p s x ∧ (p s).2 ≤ y ∧ y < (p s).2 + s

def column (i : Nat) (x : ℝ) : Prop :=
  (i : ℝ) ≤ x ∧ x < (i : ℝ) + 1

structure Packing (n T : Nat) (h : Skyline) (available tiles : Finset Nat)
    (p : Positions) : Prop where
  inventory : tiles ⊆ available
  bounds : ∀ s ∈ tiles, 0 < s ∧ 0 ≤ (p s).1 ∧ (p s).1 + s ≤ n
  above : ∀ s ∈ tiles, ∀ i < n, ∀ x, column i x → spans p s x → (h i : ℝ) ≤ (p s).2
  disjoint : ∀ s ∈ tiles, ∀ t ∈ tiles, s ≠ t → ∀ x y,
    occupies p s x y → ¬ occupies p t x y
  filled : ∀ i < n, ∀ x, column i x → ∀ y, (h i : ℝ) ≤ y → y < T →
    ∃ s ∈ tiles, occupies p s x y

/-- One square of each integer size from 1 through n. -/
def stock (n : Nat) : Finset Nat := (Finset.range (n+1)).erase 0

/-- Every point directly beneath any square and above the floor is occupied. -/
def NoVoids (tiles : Finset Nat) (p : Positions) : Prop :=
  ∀ s ∈ tiles, ∀ x, spans p s x → ∀ y, 0 ≤ y → y < (p s).2 →
    ∃ t ∈ tiles, occupies p t x y

/-- A source-legal packing attaining T completely filled rows. -/
def Achievable (n T : Nat) : Prop :=
  ∃ tiles p, Packing n T (fun _ => 0) (stock n) tiles p ∧ NoVoids tiles p

namespace Lower

def realPositions (p : NatPositions) : Positions := fun s => ((p s).1, (p s).2)

def natSpan (p : NatPositions) (i s : Nat) : Prop :=
  (p s).1 ≤ i ∧ i < (p s).1 + s

def separate (p : NatPositions) (s t : Nat) : Prop :=
  (p s).1 + s ≤ (p t).1 ∨ (p t).1 + t ≤ (p s).1 ∨
  (p s).2 + s ≤ (p t).2 ∨ (p t).2 + t ≤ (p s).2

def Certified (n T : Nat) (sizes : List Nat) (p : NatPositions) : Prop :=
  (∀ s ∈ sizes, 0 < s ∧ s ≤ n ∧ (p s).1+s ≤ n) ∧
  (∀ s ∈ sizes, ∀ t ∈ sizes, s ≠ t → separate p s t) ∧
  (∀ i : Fin n, chain p 0 (inColumn p i sizes) = true ∧
    T ≤ (inColumn p i sizes).sum)

theorem check_sound {n T : Nat} {sizes : List Nat} {p : NatPositions}
    (h : check n T sizes p = true) : Certified n T sizes p := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true_iff, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq, and_assoc, or_assoc] at h
  refine ⟨h.1, fun s hs t ht hne => (h.2.1 s hs t ht).resolve_left hne, ?_⟩
  intro i
  obtain ⟨hc, ht⟩ := h.2.2 i (List.mem_range.mpr i.isLt)
  exact ⟨hc, by simpa only [List.sum_eq_foldl_nat] using ht⟩

theorem mem_inColumn {p : NatPositions} {i s : Nat} {sizes : List Nat} :
    s ∈ inColumn p i sizes ↔ s ∈ sizes ∧ natSpan p i s := by
  simp [inColumn, natSpan]

theorem chain_end {p : NatPositions} {base : Nat} {sizes : List Nat}
    (hc : chain p base sizes = true) {s : Nat} (hs : s ∈ sizes) :
    (p s).2+s ≤ base+sizes.sum := by
  induction sizes generalizing base with
  | nil => simp at hs
  | cons a rest ih =>
    simp only [chain, Bool.and_eq_true, beq_iff_eq] at hc
    rcases List.mem_cons.mp hs with rfl | hs
    · simp only [List.sum_cons]
      omega
    · have h := ih hc.2 hs
      simp only [List.sum_cons]
      omega

theorem chain_cover {p : NatPositions} {base : Nat} {sizes : List Nat}
    (hc : chain p base sizes = true) {y : ℝ} (hy : (base : ℝ) ≤ y)
    (ht : y < (base+sizes.sum : Nat)) :
    ∃ s ∈ sizes, ((p s).2 : ℝ) ≤ y ∧ y < (p s).2+s := by
  induction sizes generalizing base with
  | nil => simp only [List.sum_nil, Nat.add_zero] at ht; exact (not_lt_of_ge hy ht).elim
  | cons a rest ih =>
    simp only [chain, Bool.and_eq_true, beq_iff_eq] at hc
    by_cases hsplit : y < (base+a : Nat)
    · refine ⟨a, List.mem_cons_self, ?_, ?_⟩
      · simpa only [hc.1] using hy
      · simpa only [hc.1, Nat.cast_add] using hsplit
    · have hy' : ((base+a : Nat) : ℝ) ≤ y := le_of_not_gt hsplit
      have ht' : y < ((base+a)+rest.sum : Nat) := by
        simpa only [List.sum_cons, Nat.add_assoc] using ht
      obtain ⟨s, hs, h1, h2⟩ := ih hc.2 hy' ht'
      exact ⟨s, List.mem_cons_of_mem a hs, h1, h2⟩

theorem span_of_natSpan {p : NatPositions} {i s : Nat} {x : ℝ}
    (hx : column i x) (hs : natSpan p i s) : spans (realPositions p) s x := by
  obtain ⟨hx1,hx2⟩ := hx
  obtain ⟨hs1,hs2⟩ := hs
  have h1 : ((p s).1 : ℝ) ≤ i := by exact_mod_cast hs1
  have h2 : (i : ℝ)+1 ≤ (p s).1+s := by exact_mod_cast hs2
  exact ⟨le_trans h1 hx1, lt_of_lt_of_le hx2 h2⟩

theorem natSpan_of_span {p : NatPositions} {i s : Nat} {x : ℝ}
    (hx : column i x) (hs : spans (realPositions p) s x) : natSpan p i s := by
  obtain ⟨hx1,hx2⟩ := hx
  obtain ⟨hs1,hs2⟩ := hs
  dsimp [realPositions] at hs1 hs2
  constructor
  · by_contra! h
    have h' : (i:ℝ)+1 ≤ (p s).1 := by exact_mod_cast h
    exact (not_lt_of_ge (le_trans h' hs1)) hx2
  · by_contra! h
    have h' : ((p s).1:ℝ)+s ≤ i := by exact_mod_cast h
    exact (not_lt_of_ge (le_trans h' hx1)) hs2

private theorem in_strip_column {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : Nat, x < n → ∃ i < n, column i x := by
  intro n
  induction n with
  | zero => simp only [Nat.cast_zero, not_lt_of_ge hx, false_implies]
  | succ n ih =>
    intro hn
    by_cases h : x < n
    · obtain ⟨i, hi, H⟩ := ih h
      exact ⟨i, Nat.lt_trans hi (Nat.lt_succ_self _), H⟩
    · exact ⟨n,Nat.lt_succ_self _, le_of_not_gt h, by simpa only [Nat.cast_succ] using hn⟩

theorem certified_achievable {n T : Nat} {sizes : List Nat} {p : NatPositions}
    (hc : Certified n T sizes p) : Achievable n T := by
  obtain ⟨hb, hd, hf⟩ := hc
  have covered (i : Nat) (hi : i < n) (x : ℝ) (hx : column i x) (y : ℝ)
      (hy : 0 ≤ y) (ht : y < ((inColumn p i sizes).sum : ℝ)) :
      ∃ s ∈ sizes.toFinset, occupies (realPositions p) s x y := by
    obtain ⟨s, hs, h1, h2⟩ := chain_cover (hf ⟨i, hi⟩).1 (by simpa using hy) (by simpa using ht)
    obtain ⟨hmem,hspan⟩ := mem_inColumn.mp hs
    exact ⟨s, List.mem_toFinset.mpr hmem, span_of_natSpan hx hspan, h1, h2⟩
  refine ⟨sizes.toFinset, realPositions p, ?_, ?_⟩
  · constructor
    · intro s hs
      have h := hb s (List.mem_toFinset.mp hs)
      apply Finset.mem_erase.mpr
      exact ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    · intro s hs
      have h := hb s (List.mem_toFinset.mp hs)
      refine ⟨h.1, Nat.cast_nonneg _, ?_⟩
      dsimp [realPositions]
      exact_mod_cast h.2.2
    · intro s hs i hi x hx hspan
      simpa only [realPositions, Nat.cast_zero] using
        (Nat.cast_nonneg (p s).2 : (0 : ℝ) ≤ ((p s).2 : ℝ))
    · intro s hs t ht hne x y hso hto
      have hsep := hd s (List.mem_toFinset.mp hs) t (List.mem_toFinset.mp ht) hne
      simp only [occupies, spans, realPositions] at hso hto
      rcases hsep with h | h | h | h
      · have h' : ((p s).1:ℝ)+s ≤ (p t).1 := by exact_mod_cast h
        exact (not_lt_of_ge (le_trans h' hto.1.1)) hso.1.2
      · have h' : ((p t).1:ℝ)+t ≤ (p s).1 := by exact_mod_cast h
        exact (not_lt_of_ge (le_trans h' hso.1.1)) hto.1.2
      · have h' : ((p s).2:ℝ)+s ≤ (p t).2 := by exact_mod_cast h
        exact (not_lt_of_ge (le_trans h' hto.2.1)) hso.2.2
      · have h' : ((p t).2:ℝ)+t ≤ (p s).2 := by exact_mod_cast h
        exact (not_lt_of_ge (le_trans h' hso.2.1)) hto.2.2
    · intro i hi x hx y hy hyt
      have ht : (T:ℝ) ≤ (inColumn p i sizes).sum := by exact_mod_cast (hf ⟨i,hi⟩).2
      exact covered i hi x hx y (by simpa using hy) (lt_of_lt_of_le hyt ht)
  · intro s hs x hspan y hy hys
    have hb' := hb s (List.mem_toFinset.mp hs)
    have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) hspan.1
    have hxn : x < n := by
      have h : ((p s).1:ℝ)+s ≤ n := by exact_mod_cast hb'.2.2
      exact lt_of_lt_of_le hspan.2 h
    obtain ⟨i,hi,hx⟩ := in_strip_column hx0 n hxn
    have hscol : s ∈ inColumn p i sizes := mem_inColumn.mpr
      ⟨List.mem_toFinset.mp hs, natSpan_of_span hx hspan⟩
    have hend : (p s).2+s ≤ (inColumn p i sizes).sum := by
      simpa only [Nat.zero_add] using chain_end (hf ⟨i,hi⟩).1 hscol
    have hbound : ((p s).2:ℝ) ≤ (inColumn p i sizes).sum := by
      have : (p s).2 ≤ (inColumn p i sizes).sum := by omega
      exact_mod_cast this
    exact covered i hi x hx y hy (lt_of_lt_of_le hys hbound)

/-- Every height listed in the source table is attained by a legal packing. -/
theorem all_lower (n : Nat) (hn : 1 ≤ n ∧ n ≤ 61) : Achievable n (listedHeight n) := by
  have hmem : n-1 ∈ List.range 61 := List.mem_range.mpr (by omega)
  have hc := List.all_eq_true.mp all_checked (n-1) hmem
  rw [Nat.sub_add_cancel hn.1] at hc
  exact certified_achievable (check_sound hc)

#print axioms all_lower
end Lower
end A350417
