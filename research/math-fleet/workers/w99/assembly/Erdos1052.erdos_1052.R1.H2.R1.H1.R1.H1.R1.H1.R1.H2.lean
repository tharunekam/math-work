import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Exponent-seven case of Erdős 1052. Credits: @tharunekam; the finite path method adapts @nocluetoday PR 52334 and its credited ancestors. Individual source provenance is retained below. -/

section

/-
Small accepted arithmetic helpers for the exponent-seven initial states.
The proofs are copied verbatim from accepted upstream reductions credited
to @adammcarter, at immutable upstream commit
7513dc620b7c12c4237e7809dc2369311ee17733.

The first two helpers occur in
R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (lines 1351 and 1820);
the latter two occur in
R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (lines 6118 and 7364).
Only the containing namespace and import list change. These small copies
avoid loading the larger fourth reduction for development checks.
-/

open scoped BigOperators
namespace SevenInitialBudget

theorem three_not_dvd_rhs {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P) :
    ¬ 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := by
  intro h3
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h | h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
      (Nat.prime_three.dvd_of_dvd_pow h)
    omega
  · obtain ⟨p, hp, h3p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
    rw [(Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp h3p] at h3P
    exact h3P hp

theorem one_add_pow_dvd_of_odd_mul {z e0 e : ℕ} (h : e % (2 * e0) = e0) :
    1 + z ^ e0 ∣ 1 + z ^ e := by
  obtain ⟨t, rfl⟩ : ∃ t, e = e0 * (2 * t + 1) := ⟨e / (2 * e0), by
    have := Nat.div_add_mod e (2 * e0)
    rw [h] at this
    linarith [this]⟩
  have hd := Odd.nat_add_dvd_pow_add_pow (z ^ e0) 1 (n := 2 * t + 1) ⟨t, rfl⟩
  rw [one_pow, ← pow_mul] at hd
  simpa [add_comm] using hd

theorem two_pow_add_one_dvd_of_odd_mul {d m : ℕ} (h : m % (2 * d) = d) : 2 ^ d + 1 ∣ 2 ^ m + 1 := by
  have h1 := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := d) (e := m) h
  rwa [add_comm 1 (2 ^ d), add_comm 1 (2 ^ m)] at h1

theorem budget_kernel3 {m e : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P) (h : 3 ^ (e + 1) ∣ (2 ^ m + 1) * ∏ p ∈ S, (p + 1)) : False := by
  have h1 : (2 ^ m + 1) * ∏ p ∈ S, (p + 1) ∣ (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) := by
    have := mul_dvd_mul_left (2 ^ m + 1) (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hS)
    exact this.trans ⟨1 + 3 ^ e, by ring⟩
  have h2 := h.trans h1
  rw [E, pow_succ] at h2
  have e1 : 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p = 3 ^ e * (2 ^ (m + 1) * ∏ p ∈ P, p) := by ring
  rw [e1] at h2
  exact three_not_dvd_rhs hP h3P (Nat.dvd_of_mul_dvd_mul_left (by positivity) h2)

end SevenInitialBudget

end

section
/- Adapted from @nocluetoday, open-math-agents PR #52334, immutable head
437342f54bc5f1b4e2771b7175215298c7bbe742 (2026-12-04 source inspection).
The original proof credits the ancestor reductions and PRs #42246 and #43638.
This worker adapts the generic bounds and checker to exponent seven. The
exponent-five target and PR remain untouched. No certificate is assumed. -/

namespace SevenArith
def hints (k : Nat) : Nat := (if k < 128 then (if k < 64 then (if k < 32 then (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 257 else 126928166903862985130902556499699827) else (if k < 3 then 352893324896725289193404383723609 else 2809684066345477146858929350614577)) else (if k < 6 then (if k < 5 then 17568916797064001 else 1616580387357433422324685866997635672603414821) else (if k < 7 then 90059724556599883120280027 else 507619355024348011049022689))) else (if k < 12 then (if k < 10 then (if k < 9 then 362783850562251006477836293 else 39809771177025946699) else (if k < 11 then 4574198928281174430271997 else 345646873042330424625552827021)) else (if k < 14 then (if k < 13 then 471802416750165527617637674853591 else 41152866781022154790785581315971080817474090001) else (if k < 15 then 54353493550090854539879 else 20365804684742884916974703027)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 1900093054194637910248224607807903480411 else 382865763854971643657623675965746329363253) else (if k < 19 then 3275087554490073682824457726849651009 else 17707205262992071)) else (if k < 22 then (if k < 21 then 12199495435117563807405917385547 else 12982203255580526323) else (if k < 23 then 13991703968157816463590540108191 else 140550034418618250896089))) else (if k < 28 then (if k < 26 then (if k < 25 then 466853576950732684466811873119509 else 1463104750860136516980269255890252599421365834497) else (if k < 27 then 135874595200873403030481432602463243335876429443 else 7711905741299704869639802084259664557)) else (if k < 30 then (if k < 29 then 225872379386256005653 else 3525914966476299101) else (if k < 31 then 3849125421522869296880008398313 else 52330117108865965903))))) else (if k < 48 then (if k < 40 then (if k < 36 then (if k < 34 then (if k < 33 then 3002992000111008445164346859359249 else 272800583151874749859) else (if k < 35 then 8309320334019861137588419730453423 else 591943748598707227515682328273033865553)) else (if k < 38 then (if k < 37 then 17571839419547579 else 67784888231533381696127799675817) else (if k < 39 then 816768461492276588451962364386286313213164851532283 else 10021368412956420721))) else (if k < 44 then (if k < 42 then (if k < 41 then 1612702218329821999949 else 58101506484647787998054064647) else (if k < 43 then 147266292291733 else 5816182248376444528652943757727881)) else (if k < 46 then (if k < 45 then 1358309052109276201330942905146932649 else 560021980042534769014633552274063) else (if k < 47 then 490943081901960404898560800454657401988299987 else 517802216290588751490113976847)))) else (if k < 56 then (if k < 52 then (if k < 50 then (if k < 49 then 1949313199459 else 8966645835964507712557920661) else (if k < 51 then 3646806716339906598559 else 722932919652288205461357931)) else (if k < 54 then (if k < 53 then 4807529473251460105804841917 else 422095260008988257677) else (if k < 55 then 535593843939106956627737 else 53137216070177393436233684283173839))) else (if k < 60 then (if k < 58 then (if k < 57 then 95634419074036021991660759 else 25958475677913575773629586329069644591077) else (if k < 59 then 229771185207154022228759075006208901 else 1649367454786816044666089490723361847)) else (if k < 62 then (if k < 61 then 132540633152746996353408793861351 else 127009102415645880394946067131) else (if k < 63 then 71335699578546269 else 95733786637363662538229)))))) else (if k < 96 then (if k < 80 then (if k < 72 then (if k < 68 then (if k < 66 then (if k < 65 then 153159812461910978486117 else 534119141332633) else (if k < 67 then 683626390091 else 73095545099070157940238838260961)) else (if k < 70 then (if k < 69 then 98521063551345138709 else 2792281639182264953) else (if k < 71 then 41006819229809063381 else 1254202866155329721))) else (if k < 76 then (if k < 74 then (if k < 73 then 7943655569406493548887119681 else 266129946659048774558657) else (if k < 75 then 147578600415834537876764518001529938363348821 else 538046577053550881)) else (if k < 78 then (if k < 77 then 4690474124295542063060153310523 else 172253933853017841445569683476686277) else (if k < 79 then 405789436632688226123716159628161 else 4249086131309813)))) else (if k < 88 then (if k < 84 then (if k < 82 then (if k < 81 then 34951702035897598319 else 621930356122871419786779343) else (if k < 83 then 1114100088016615367 else 497470021013279099789)) else (if k < 86 then (if k < 85 then 38936832024598174838391041 else 136203266642203374742360782357667) else (if k < 87 then 126054306625491511 else 513162401262151))) else (if k < 92 then (if k < 90 then (if k < 89 then 35117896641127936908539 else 28565527468214490720243520813961) else (if k < 91 then 4385737825158591431317 else 62335089578039967613)) else (if k < 94 then (if k < 93 then 594703559695343985145866550312933 else 1299493900286282893750524823) else (if k < 95 then 96768618415951836185023504264453 else 150826995203432109137459278387))))) else (if k < 112 then (if k < 104 then (if k < 100 then (if k < 98 then (if k < 97 then 17261416416235921 else 31861874271967401684955731191) else (if k < 99 then 8934503635702479986497 else 3271966116333682404062600390325497)) else (if k < 102 then (if k < 101 then 148686995268717646233047 else 90863258669831742689764203808722395295997) else (if k < 103 then 3384653262484541352573610588069 else 351832240065865530151849))) else (if k < 108 then (if k < 106 then (if k < 105 then 7454003 else 1487930233) else (if k < 107 then 15635224829420344258619535689363488355065781 else 24185391100331881860960422663)) else (if k < 110 then (if k < 109 then 1650031081523265551348312673073 else 25726774426785967762552275273835132109) else (if k < 111 then 749681325910729542554003560687 else 346335127065509)))) else (if k < 120 then (if k < 116 then (if k < 114 then (if k < 113 then 11851619084821426070777 else 151643336917875941543057711) else (if k < 115 then 79560659960153754825166513 else 34794955427871483592716599)) else (if k < 118 then (if k < 117 then 1746929348965716737 else 1652418065899220807466079420713214199690797) else (if k < 119 then 23564198488027 else 69700257082751552266702528049387))) else (if k < 124 then (if k < 122 then (if k < 121 then 88128041629594277 else 39923208389509941355525271693404997) else (if k < 123 then 1309653898657689229300909412572202021 else 6112221610722669746872717)) else (if k < 126 then (if k < 125 then 139220184811117 else 1967801767188772696363551774265935125801) else (if k < 127 then 59154807007939 else 508572652953316923556066118446408068778395050237))))))) else (if k < 192 then (if k < 160 then (if k < 144 then (if k < 136 then (if k < 132 then (if k < 130 then (if k < 129 then 3557302429896561472348301306343911 else 65227232740540929542912481416410586309865569353) else (if k < 131 then 82272880524308249 else 63258875543655788291)) else (if k < 134 then (if k < 133 then 674211960092244657446718848802051702053 else 1457346228695521605342359) else (if k < 135 then 2080144561123675681941849708983 else 2936895479736107))) else (if k < 140 then (if k < 138 then (if k < 137 then 254524536849957217 else 2912462873577557991329689) else (if k < 139 then 158192004281947 else 200711411056012908568192331)) else (if k < 142 then (if k < 141 then 1394510413669766166411635240083 else 552462530931619367323213) else (if k < 143 then 403465032024839186351866372934299803817390630328159120335183 else 13676359092040669871747)))) else (if k < 152 then (if k < 148 then (if k < 146 then (if k < 145 then 622915279357040822519 else 5086096512444889) else (if k < 147 then 4229717435360107159567436494571 else 1917108865206890261510437187)) else (if k < 150 then (if k < 149 then 7231930168075529639754233706911074225195935236363 else 34454763602405999) else (if k < 151 then 56894710958061260375632208536669 else 371406150295499039543094311106384513689))) else (if k < 156 then (if k < 154 then (if k < 153 then 1712587887280738478077 else 11791083319759687) else (if k < 155 then 4020238477479879270137 else 4281804531039052678560611830435920088751)) else (if k < 158 then (if k < 157 then 146396652641394621688937421119145452173939 else 57145144127096568770339819448177859) else (if k < 159 then 37861078108391899 else 376334191089114646923753571))))) else (if k < 176 then (if k < 168 then (if k < 164 then (if k < 162 then (if k < 161 then 911632834590885733477 else 31166472588691588361) else (if k < 163 then 6506649309549280096660424247581 else 117175267973733161324156069)) else (if k < 166 then (if k < 165 then 1990564533172854805911431 else 4476293657411772123818540512771) else (if k < 167 then 1390695337317722651 else 581794480722510800743368154901))) else (if k < 172 then (if k < 170 then (if k < 169 then 10228365824797013 else 51096746931897328243) else (if k < 171 then 1834682467957278972196817938303 else 84028678418467417)) else (if k < 174 then (if k < 173 then 12049053222791898133 else 4066480632287) else (if k < 175 then 3819564798264089697477162515543 else 14737461049)))) else (if k < 184 then (if k < 180 then (if k < 178 then (if k < 177 then 32097805381 else 1333922998224874871775080383955692787579) else (if k < 179 then 637534954046252613406219 else 15482661868294873823)) else (if k < 182 then (if k < 181 then 3419837047334846783266743475801 else 265939160666237647) else (if k < 183 then 1118429841019 else 13605283126448868501255417047))) else (if k < 188 then (if k < 186 then (if k < 185 then 4081398299323 else 56548214812777226915198241525202587447679) else (if k < 187 then 14790172818686436601 else 24915969623404469738237)) else (if k < 190 then (if k < 189 then 592602295764629401 else 635351527451) else (if k < 191 then 169222465120776242771 else 143083014660427720193204361922044757)))))) else (if k < 224 then (if k < 208 then (if k < 200 then (if k < 196 then (if k < 194 then (if k < 193 then 8710269822791439613202702406448121521 else 1197678189736440337455264839457533) else (if k < 195 then 867238447939260801440959512454278313 else 1737482790248417)) else (if k < 198 then (if k < 197 then 2710866180332927 else 81001099603) else (if k < 199 then 903302304029673534257557044761 else 889550311645623326632033))) else (if k < 204 then (if k < 202 then (if k < 201 then 2453144772549659 else 1995934811879726761) else (if k < 203 then 80047497896257213153819087 else 88444341945365776261218383977724767935288058271)) else (if k < 206 then (if k < 205 then 1790641957943828480129 else 569) else (if k < 207 then 3618729233272098490547141 else 112017389309075120969743)))) else (if k < 216 then (if k < 212 then (if k < 210 then (if k < 209 then 781947770121880499826521585604285607 else 245578135475909977284291371670046721341) else (if k < 211 then 464901517647770019482774982275756104130777 else 84226478981579494789)) else (if k < 214 then (if k < 213 then 951071352698639106293 else 49110154580530748293890539017859) else (if k < 215 then 1302722630514917994528677198581613942735088887 else 7999974042878922228086617745203))) else (if k < 220 then (if k < 218 then (if k < 217 then 181885103806733567 else 457387593003537140323) else (if k < 219 then 1412264914708331 else 7684406202818495550934980329235414455789437477)) else (if k < 222 then (if k < 221 then 11437842156178935656075569498523467 else 317131245701) else (if k < 223 then 289897793 else 1261949895802327))))) else (if k < 240 then (if k < 232 then (if k < 228 then (if k < 226 then (if k < 225 then 2723078178989238150995283483043735840840781 else 730199451423406624501493) else (if k < 227 then 490403 else 13939768911004755503448601)) else (if k < 230 then (if k < 229 then 156646014974510710267 else 227871122983030554586583237) else (if k < 231 then 31793687303298705091 else 208982633932573193621302624341845687))) else (if k < 236 then (if k < 234 then (if k < 233 then 7275792199615963441849 else 286463180323389517826563753699) else (if k < 235 then 8228832787757621758508330151959 else 833328034600800668202771636577867)) else (if k < 238 then (if k < 237 then 14297419299859639 else 6986565206867876355600039061876339284431256403) else (if k < 239 then 10051870847113 else 33066889504169)))) else (if k < 248 then (if k < 244 then (if k < 242 then (if k < 241 then 6019039406829286603 else 15540770892923959522877113) else (if k < 243 then 145876246273898627073453909151 else 183643879122073)) else (if k < 246 then (if k < 245 then 9295448484004971667131175307 else 741106655072274962153783) else (if k < 247 then 8432233998980965344521071 else 617678177436389519897326680168409))) else (if k < 252 then (if k < 250 then (if k < 249 then 2256909117125104274868684760922069666562731 else 167977652020725317328310321) else (if k < 251 then 17321052615947238779718607 else 84559152376067382539)) else (if k < 254 then (if k < 253 then 31120823514397 else 651673513859247662150930213803121) else (if k < 255 then 127206395251340224887844351 else (if k < 256 then 479115662600123608554428027 else 347)))))))))
def retry (p : Nat) : Nat := (if p < 18685 then (if p < 1495 then (if p < 469 then (if p < 235 then (if p < 129 then (if p < 77 then (if p < 51 then (if p < 33 then (if p < 21 then 3 else 3) else (if p < 35 then 3 else (if p < 39 then 5 else 3))) else (if p < 57 then (if p < 55 then 3 else 5) else (if p < 65 then 3 else (if p < 69 then 5 else 3)))) else (if p < 95 then (if p < 87 then (if p < 85 then 7 else 5) else (if p < 91 then 3 else (if p < 93 then 7 else 3))) else (if p < 111 then (if p < 105 then 5 else 3) else (if p < 115 then 3 else (if p < 119 then 5 else 7))))) else (if p < 187 then (if p < 155 then (if p < 141 then (if p < 133 then 3 else 7) else (if p < 143 then 3 else (if p < 145 then 11 else 5))) else (if p < 161 then (if p < 159 then 5 else 3) else (if p < 165 then 7 else (if p < 183 then 3 else 3)))) else (if p < 215 then (if p < 203 then (if p < 201 then 11 else 3) else (if p < 205 then 7 else (if p < 209 then 5 else 11))) else (if p < 219 then (if p < 217 then 5 else 7) else (if p < 221 then 3 else (if p < 231 then 13 else 3)))))) else (if p < 335 then (if p < 291 then (if p < 265 then (if p < 253 then (if p < 237 then 5 else 3) else (if p < 255 then 11 else (if p < 259 then 3 else 7))) else (if p < 273 then (if p < 267 then 5 else 3) else (if p < 285 then 3 else (if p < 287 then 3 else 7)))) else (if p < 319 then (if p < 301 then (if p < 295 then 3 else 5) else (if p < 303 then 7 else (if p < 305 then 3 else 5))) else (if p < 323 then (if p < 321 then 11 else 3) else (if p < 327 then 17 else (if p < 329 then 3 else 7))))) else (if p < 415 then (if p < 395 then (if p < 341 then (if p < 339 then 5 else 3) else (if p < 377 then 11 else (if p < 381 then 13 else 3))) else (if p < 407 then (if p < 403 then 5 else 13) else (if p < 411 then 11 else (if p < 413 then 3 else 7)))) else (if p < 445 then (if p < 429 then (if p < 417 then 5 else 3) else (if p < 435 then 3 else (if p < 437 then 3 else 19))) else (if p < 451 then (if p < 447 then 5 else 3) else (if p < 453 then 11 else (if p < 455 then 3 else 5))))))) else (if p < 791 then (if p < 627 then (if p < 535 then (if p < 511 then (if p < 473 then (if p < 471 then 7 else 3) else (if p < 493 then 11 else (if p < 505 then 17 else 5))) else (if p < 517 then (if p < 515 then 7 else 5) else (if p < 519 then 11 else (if p < 527 then 3 else 17)))) else (if p < 583 then (if p < 551 then (if p < 543 then 5 else 3) else (if p < 559 then 19 else (if p < 561 then 13 else 3))) else (if p < 597 then (if p < 591 then 11 else 3) else (if p < 615 then 3 else (if p < 623 then 3 else 7))))) else (if p < 703 then (if p < 665 then (if p < 645 then (if p < 629 then 3 else 17) else (if p < 655 then 3 else (if p < 663 then 5 else 3))) else (if p < 679 then (if p < 671 then 5 else 11) else (if p < 689 then 7 else (if p < 695 then 13 else 5)))) else (if p < 763 then (if p < 713 then (if p < 707 then 19 else 7) else (if p < 745 then 23 else (if p < 755 then 5 else 5))) else (if p < 779 then (if p < 767 then 7 else 13) else (if p < 781 then 19 else (if p < 785 then 11 else 5)))))) else (if p < 1023 then (if p < 915 then (if p < 871 then (if p < 815 then (if p < 803 then 7 else 11) else (if p < 835 then 5 else (if p < 851 then 5 else 23))) else (if p < 895 then (if p < 885 then 13 else 3) else (if p < 903 then 5 else (if p < 905 then 3 else 5)))) else (if p < 965 then (if p < 935 then (if p < 923 then 3 else 13) else (if p < 943 then 5 else (if p < 959 then 23 else 7))) else (if p < 989 then (if p < 987 then 5 else 3) else (if p < 1007 then 23 else (if p < 1015 then 19 else 5))))) else (if p < 1247 then (if p < 1141 then (if p < 1045 then (if p < 1027 then 3 else 13) else (if p < 1081 then 5 else (if p < 1095 then 23 else 3))) else (if p < 1221 then (if p < 1207 then 7 else 17) else (if p < 1235 then 3 else (if p < 1243 then 5 else 11)))) else (if p < 1333 then (if p < 1261 then (if p < 1253 then 29 else 7) else (if p < 1311 then 13 else (if p < 1313 then 3 else 13))) else (if p < 1379 then (if p < 1343 then 31 else 17) else (if p < 1407 then 7 else (if p < 1491 then 3 else 3)))))))) else (if p < 4935 then (if p < 2923 then (if p < 2065 then (if p < 1751 then (if p < 1605 then (if p < 1507 then (if p < 1501 then 5 else 19) else (if p < 1517 then 11 else (if p < 1547 then 37 else 7))) else (if p < 1633 then (if p < 1615 then 3 else 5) else (if p < 1645 then 23 else (if p < 1743 then 5 else 3)))) else (if p < 1807 then (if p < 1771 then (if p < 1767 then 17 else 3) else (if p < 1785 then 7 else (if p < 1793 then 3 else 11))) else (if p < 2047 then (if p < 1853 then 13 else 17) else (if p < 2055 then 23 else (if p < 2059 then 3 else 29))))) else (if p < 2235 then (if p < 2167 then (if p < 2091 then (if p < 2067 then 5 else 3) else (if p < 2101 then 3 else (if p < 2163 then 11 else 3))) else (if p < 2185 then (if p < 2173 then 11 else 41) else (if p < 2201 then 5 else (if p < 2233 then 31 else 7)))) else (if p < 2407 then (if p < 2255 then (if p < 2247 then 3 else 3) else (if p < 2265 then 5 else (if p < 2291 then 3 else 29))) else (if p < 2431 then (if p < 2415 then 29 else 3) else (if p < 2627 then 11 else (if p < 2751 then 37 else 3)))))) else (if p < 3567 then (if p < 3081 then (if p < 3013 then (if p < 2983 then (if p < 2941 then 37 else 17) else (if p < 3003 then 19 else (if p < 3007 then 3 else 31))) else (if p < 3045 then (if p < 3043 then 23 else 17) else (if p < 3055 then 3 else (if p < 3071 then 5 else 37)))) else (if p < 3477 then (if p < 3403 then (if p < 3255 then 3 else 3) else (if p < 3431 then 41 else (if p < 3439 then 47 else 19))) else (if p < 3531 then (if p < 3503 then 3 else 31) else (if p < 3535 then 3 else (if p < 3551 then 5 else 53))))) else (if p < 4191 then (if p < 4047 then (if p < 3795 then (if p < 3633 then 3 else 3) else (if p < 3913 then 3 else (if p < 3955 then 7 else 5))) else (if p < 4087 then (if p < 4081 then 3 else 7) else (if p < 4123 then 61 else (if p < 4183 then 7 else 47)))) else (if p < 4403 then (if p < 4321 then (if p < 4223 then 3 else 41) else (if p < 4323 then 29 else (if p < 4371 then 3 else 3))) else (if p < 4503 then (if p < 4495 then 7 else 5) else (if p < 4505 then 3 else (if p < 4531 then 5 else 23))))))) else (if p < 9727 then (if p < 6955 then (if p < 6095 then (if p < 5771 then (if p < 5005 then (if p < 4991 then 3 else 7) else (if p < 5133 then 5 else (if p < 5587 then 3 else 37))) else (if p < 5871 then (if p < 5863 then 29 else 11) else (if p < 5883 then 3 else (if p < 5983 then 3 else 31)))) else (if p < 6681 then (if p < 6601 then (if p < 6123 then 5 else 3) else (if p < 6603 then 7 else (if p < 6643 then 3 else 7))) else (if p < 6715 then (if p < 6685 then 3 else 5) else (if p < 6837 then 5 else (if p < 6851 then 3 else 13))))) else (if p < 8635 then (if p < 7141 then (if p < 7003 then (if p < 6987 then 5 else 3) else (if p < 7093 then 47 else (if p < 7095 then 41 else 3))) else (if p < 8083 then (if p < 7221 then 37 else 3) else (if p < 8255 then 59 else (if p < 8383 then 5 else 83)))) else (if p < 8827 then (if p < 8671 then (if p < 8643 then 5 else 3) else (if p < 8695 then 13 else (if p < 8823 then 5 else 3))) else (if p < 9541 then (if p < 9471 then 7 else 3) else (if p < 9545 then 7 else (if p < 9635 then 5 else 5)))))) else (if p < 13287 then (if p < 11523 then (if p < 10047 then (if p < 9951 then (if p < 9867 then 71 else 3) else (if p < 9983 then 3 else (if p < 10011 then 67 else 3))) else (if p < 10921 then (if p < 10137 then 3 else 3) else (if p < 11005 then 67 else (if p < 11387 then 5 else 59)))) else (if p < 12191 then (if p < 11935 then (if p < 11543 then 3 else 7) else (if p < 11937 then 5 else (if p < 12183 then 3 else 3))) else (if p < 12255 then (if p < 12243 then 73 else 3) else (if p < 12727 then 3 else (if p < 13015 then 11 else 5))))) else (if p < 16511 then (if p < 14287 then (if p < 13983 then (if p < 13363 then 3 else 7) else (if p < 14065 then 3 else (if p < 14091 then 5 else 3))) else (if p < 15181 then (if p < 14351 then 7 else 113) else (if p < 15655 then 17 else (if p < 16383 then 5 else 3)))) else (if p < 17391 then (if p < 16851 then (if p < 16815 then 11 else 3) else (if p < 17017 then 3 else (if p < 17143 then 7 else 7))) else (if p < 17871 then (if p < 17535 then 3 else (if p < 17655 then 3 else 3)) else (if p < 17967 then 3 else (if p < 18105 then 3 else 3))))))))) else (if p < 316407 then (if p < 77691 then (if p < 37587 then (if p < 26367 then (if p < 22015 then (if p < 19227 then (if p < 18795 then (if p < 18721 then 5 else 97) else (if p < 19057 then 3 else (if p < 19135 then 17 else 5))) else (if p < 20091 then (if p < 19303 then 3 else 97) else (if p < 20377 then 3 else (if p < 22011 then 7 else 3)))) else (if p < 23735 then (if p < 23217 then (if p < 22351 then 5 else 7) else (if p < 23305 then 3 else (if p < 23485 then 5 else 5))) else (if p < 24511 then (if p < 24495 then 5 else 3) else (if p < 25441 then 127 else (if p < 26265 then 13 else 3))))) else (if p < 32361 then (if p < 28427 then (if p < 27853 then (if p < 26727 then 3 else 3) else (if p < 28105 then 7 else (if p < 28417 then 5 else 157))) else (if p < 30481 then (if p < 28495 then 7 else 5) else (if p < 31537 then 11 else (if p < 31647 then 11 else 3)))) else (if p < 33015 then (if p < 32763 then (if p < 32383 then 3 else 13) else (if p < 32767 then 3 else (if p < 32893 then 7 else 7))) else (if p < 33681 then (if p < 33043 then 3 else 173) else (if p < 34615 then 3 else (if p < 35295 then 5 else 3)))))) else (if p < 52671 then (if p < 45543 then (if p < 39721 then (if p < 39345 then (if p < 37887 then 3 else 3) else (if p < 39463 then 3 else (if p < 39565 then 19 else 5))) else (if p < 40467 then (if p < 39831 then 11 else 3) else (if p < 40755 then 3 else (if p < 43053 then 3 else 3)))) else (if p < 48513 then (if p < 45731 then (if p < 45551 then 3 else 11) else (if p < 47541 then 7 else (if p < 48127 then 3 else 17))) else (if p < 52095 then (if p < 48895 then 3 else 5) else (if p < 52323 then 3 else (if p < 52545 then 3 else 3))))) else (if p < 66045 then (if p < 57057 then (if p < 53835 then (if p < 52735 then 3 else 5) else (if p < 55735 then 3 else (if p < 56823 then 5 else 3))) else (if p < 64477 then (if p < 61567 then 3 else 11) else (if p < 65527 then 7 else (if p < 65773 then 7 else 17)))) else (if p < 73087 then (if p < 70015 then (if p < 68901 then 3 else 3) else (if p < 70455 then 5 else (if p < 70863 then 3 else 3))) else (if p < 75601 then (if p < 73185 then 7 else 3) else (if p < 75945 then 19 else (if p < 77287 then 3 else 7))))))) else (if p < 153295 then (if p < 106743 then (if p < 81613 then (if p < 79871 then (if p < 78991 then (if p < 78207 then 3 else 3) else (if p < 79097 then 11 else (if p < 79663 then 19 else 29))) else (if p < 80367 then (if p < 80095 then 11 else 5) else (if p < 81103 then 3 else (if p < 81473 then 11 else 7)))) else (if p < 97455 then (if p < 82731 then (if p < 82705 then 7 else 5) else (if p < 95215 then 3 else (if p < 97027 then 5 else 7))) else (if p < 104095 then (if p < 101787 then 3 else 3) else (if p < 105247 then 5 else (if p < 105343 then 17 else 7))))) else (if p < 125095 then (if p < 112763 then (if p < 107601 then (if p < 107535 then 3 else 3) else (if p < 111435 then 3 else (if p < 112423 then 3 else 19))) else (if p < 114271 then (if p < 113367 then 7 else 3) else (if p < 121927 then 229 else (if p < 123123 then 13 else 3)))) else (if p < 140911 then (if p < 129007 then (if p < 126463 then 5 else 17) else (if p < 131047 then 23 else (if p < 134461 then 7 else 43))) else (if p < 148335 then (if p < 145015 then 29 else 5) else (if p < 150997 then 3 else (if p < 151845 then 7 else 3)))))) else (if p < 212583 then (if p < 178815 then (if p < 158205 then (if p < 156415 then (if p < 154623 then 5 else 3) else (if p < 157795 then 5 else (if p < 158191 then 5 else 11))) else (if p < 163081 then (if p < 160735 then 3 else 5) else (if p < 165385 then 17 else (if p < 175305 then 5 else 3)))) else (if p < 192223 then (if p < 182903 then (if p < 182207 then 3 else 29) else (if p < 185845 then 7 else (if p < 188413 then 5 else 29))) else (if p < 205545 then (if p < 200887 then 19 else 19) else (if p < 208803 then 3 else (if p < 211255 then 3 else 5))))) else (if p < 246207 then (if p < 226803 then (if p < 219583 then (if p < 212591 then 3 else 19) else (if p < 225055 then 7 else (if p < 225515 then 5 else 5))) else (if p < 227283 then (if p < 227103 then 3 else 3) else (if p < 241045 then 3 else (if p < 242905 then 5 else 5)))) else (if p < 279807 then (if p < 263245 then (if p < 262095 then 3 else 3) else (if p < 264187 then 5 else (if p < 265683 then 7 else 3))) else (if p < 306111 then (if p < 281827 then 3 else 7) else (if p < 310387 then 3 else (if p < 312823 then 7 else 7)))))))) else (if p < 3145703 then (if p < 964183 then (if p < 525271 then (if p < 391935 then (if p < 349503 then (if p < 326163 then (if p < 320271 then 3 else 3) else (if p < 327745 then 3 else (if p < 336603 then 5 else 3))) else (if p < 365781 then (if p < 365041 then 3 else 17) else (if p < 376831 then 3 else (if p < 380335 then 7 else 5)))) else (if p < 447051 then (if p < 434527 then (if p < 411091 then 3 else 31) else (if p < 441123 then 31 else (if p < 444405 then 3 else 3))) else (if p < 453607 then (if p < 451055 then 3 else 5) else (if p < 457963 then 7 else (if p < 487807 then 11 else 23))))) else (if p < 803455 then (if p < 610863 then (if p < 598015 then (if p < 584511 then 61 else 3) else (if p < 601447 then 5 else (if p < 610671 then 7 else 3))) else (if p < 638871 then (if p < 612105 then 3 else 3) else (if p < 652647 then 3 else (if p < 780283 then 3 else 7)))) else (if p < 851455 then (if p < 836605 then (if p < 832767 then 5 else 3) else (if p < 843771 then 5 else (if p < 850367 then 3 else 7))) else (if p < 856387 then (if p < 855807 then 5 else 3) else (if p < 883311 then 7 else (if p < 907207 then 3 else 7)))))) else (if p < 1729231 then (if p < 1221271 then (if p < 1097215 then (if p < 1052983 then (if p < 1009983 then 11 else 3) else (if p < 1056511 then 37 else (if p < 1056767 then 31 else 53))) else (if p < 1203405 then (if p < 1169407 then 5 else 47) else (if p < 1207983 then 3 else (if p < 1219695 then 3 else 3)))) else (if p < 1488831 then (if p < 1277951 then (if p < 1253235 then 71 else 3) else (if p < 1303583 then 83 else (if p < 1463421 then 89 else 3))) else (if p < 1653981 then (if p < 1491487 then 3 else 67) else (if p < 1700701 then 3 else (if p < 1720383 then 89 else 3))))) else (if p < 2483103 then (if p < 1948863 then (if p < 1780683 then (if p < 1730811 then 7 else 3) else (if p < 1831881 then 3 else (if p < 1928263 then 3 else 97))) else (if p < 2025343 then (if p < 1969951 then 3 else 59) else (if p < 2341887 then 19 else (if p < 2342527 then 3 else 11)))) else (if p < 2795523 then (if p < 2589951 then (if p < 2502591 then 3 else 3) else (if p < 2606797 then 3 else (if p < 2646687 then 17 else 3))) else (if p < 3076095 then (if p < 3012607 then 3 else 13) else (if p < 3079815 then 3 else (if p < 3135423 then 3 else 3))))))) else (if p < 27211135 then (if p < 8396223 then (if p < 4425661 then (if p < 3553935 then (if p < 3330607 then (if p < 3289065 then 11 else 3) else (if p < 3358761 then 7 else (if p < 3440767 then 3 else 11))) else (if p < 3819445 then (if p < 3566845 then 3 else 5) else (if p < 4222911 then 5 else (if p < 4226943 then 3 else 3)))) else (if p < 5982207 then (if p < 4683007 then (if p < 4589347 then 17 else 7) else (if p < 4847843 then 7 else (if p < 4886011 then 7 else 13))) else (if p < 6802815 then (if p < 6427135 then 3 else 5) else (if p < 7057981 then 3 else (if p < 7200127 then 7 else 11))))) else (if p < 14432533 then (if p < 12304381 then (if p < 9763923 then (if p < 8452095 then 3 else 3) else (if p < 10098177 then 3 else (if p < 11705331 then 3 else 3))) else (if p < 13435135 then (if p < 12582883 then 19 else 19) else (if p < 13933311 then 5 else (if p < 13942635 then 3 else 3)))) else (if p < 19202907 then (if p < 15398845 then (if p < 14548991 then 19 else 17) else (if p < 16033495 then 5 else (if p < 18036735 then 5 else 3))) else (if p < 20054863 then (if p < 19789455 then 3 else 3) else (if p < 20368815 then 29 else (if p < 26058747 then 3 else 3)))))) else (if p < 148514307 then (if p < 44736505 then (if p < 39099391 then (if p < 32294847 then (if p < 29028683 then 5 else 37) else (if p < 36627943 then 3 else (if p < 39030783 then 11 else 3))) else (if p < 39576495 then (if p < 39228991 then 67 else 37) else (if p < 40500733 then 3 else (if p < 44522985 then 7 else 3)))) else (if p < 74940415 then (if p < 53180983 then (if p < 48094615 then 5 else 5) else (if p < 58190847 then 29 else (if p < 66584067 then 3 else 3))) else (if p < 90166011 then (if p < 78186423 then 5 else 3) else (if p < 92263335 then 3 else (if p < 135135231 then 3 else 3))))) else (if p < 615815761 then (if p < 297007711 then (if p < 214310895 then (if p < 158301055 then 3 else 5) else (if p < 268435455 then 3 else (if p < 288585311 then 3 else 7))) else (if p < 357848407 then (if p < 356630043 then 7 else 3) else (if p < 402538503 then 7 else (if p < 411390973 then 3 else 7)))) else (if p < 1256124067 then (if p < 634447803 then (if p < 616132095 then 11 else 3) else (if p < 779997855 then 3 else (if p < 1224733263 then 3 else 3))) else (if p < 5135334915 then (if p < 1272897535 then 11 else (if p < 1337020567 then 5 else 23)) else (if p < 5368732671 then 3 else (if p < 7390100991 then 3 else 3))))))))))
def comp (v : Nat) : Bool :=
  let g := Nat.gcd v 3899961020841730776624599553164906938343998394951775472546516237434255768082350405
  let h := if g == 1 then Nat.gcd v (hints (v % 257)) else g
  let d := if h == v then retry v else h
  Nat.blt 1 d && Nat.blt d v && (v % d == 0)
end SevenArith
end

section

/-
# Fast modular arithmetic for kernel-checkable Fermat witnesses

This executable module has no finite-field imports. Exponent recursion uses
Mathlib's `Nat.binaryRec`, which halves the exponent and uses its bit length
as its termination measure. Every multiplication is reduced modulo the input.
A false witness makes no primality assertion; soundness is in FermatComposite.
-/


namespace Row6.FermatComposite

/-- Modular exponentiation by repeated squaring and exponent halving. -/
def fastModPow (a b m : Nat) : Nat :=
  Nat.binaryRec (1 % m) (fun bit _ r =>
    if bit then ((r * r) % m * (a % m)) % m else (r * r) % m) b

theorem fastModPow_bit_false (a b m : Nat) :
    fastModPow a (Nat.bit false b) m =
      (fastModPow a b m * fastModPow a b m) % m := by
  rw [fastModPow, Nat.binaryRec_eq]
  · rfl
  · left
    simp

theorem fastModPow_bit_true (a b m : Nat) :
    fastModPow a (Nat.bit true b) m =
      ((fastModPow a b m * fastModPow a b m) % m * (a % m)) % m := by
  rw [fastModPow, Nat.binaryRec_eq]
  · rfl
  · exact Or.inr (fun _ => rfl)

/-- The implementation agrees with ordinary modular exponentiation for every
natural base, exponent, and modulus, including modulus zero. -/
theorem fastModPow_eq (a b m : Nat) : fastModPow a b m = a ^ b % m := by
  refine Nat.binaryRec ?_ ?_ b
  · simp [fastModPow]
  · rintro (_ | _) n ih
    · rw [fastModPow_bit_false, ih, Nat.bit_false_apply,
        Nat.mul_comm 2 n, Nat.pow_mul, Nat.pow_two]
      exact (Nat.mul_mod _ _ _).symm
    · rw [fastModPow_bit_true, ih, Nat.bit_true_apply,
        Nat.pow_succ, Nat.mul_comm 2 n, Nat.pow_mul, Nat.pow_two]
      simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]

/-- A guarded Fermat witness. False does not certify primality. -/
def fermatWitness (a p : Nat) : Bool :=
  decide (1 < a) && decide (a < p) && (fastModPow a (p - 1) p != 1)

/-- A fixed three-base compositeness filter. It is deliberately incomplete. -/
def composite235 (p : Nat) : Bool :=
  fermatWitness 2 p || fermatWitness 3 p || fermatWitness 5 p

theorem witness_fifteen : fermatWitness 2 15 = true := by decide +kernel

/-- Base two misses this Mersenne composite. -/
theorem base_two_misses_2047 : fermatWitness 2 2047 = false := by decide +kernel

theorem base_three_detects_2047 : fermatWitness 3 2047 = true := by decide +kernel

/-- A concrete limitation: all three selected bases miss this Carmichael number. -/
theorem three_bases_miss_1729 : composite235 1729 = false := by decide +kernel

/-- A 64-bit candidate verifies that exponentiation does not iterate over its
numeric exponent. This is a compositeness witness, not a primality test. -/
theorem witness_64_bit : fermatWitness 2 18446744073709551615 = true := by
  decide +kernel

end Row6.FermatComposite

end

section

/-
# Executable definitions for SevenHigh

Moved without changing declaration bodies from the verified source
SHA-256 cdc5ee5da026e55fcd1f8daac0471b3b326da41e7264cce51ae5d128c5dfed23. Original adaptation credits
@nocluetoday's PR #52334, head 437342f54bc5f1b4e2771b7175215298c7bbe742.
The mathematical soundness theorems remain in the companion module.
-/



namespace SevenHigh

def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

def comp (p : ℕ) : Bool := SevenArith.comp p || Row6.FermatComposite.composite235 p

def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 547 && X.all (fun x => (x + 1) % c != 0))

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 2187 * Pi) (2188 * S)

def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 8 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 8 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 8 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 8 == 0 then 3 else if (3 ^ 5 * S) % 3 ^ 8 == 0 then 4 else if (3 ^ 6 * S) % 3 ^ 8 == 0 then 5 else if (3 ^ 7 * S) % 3 ^ 8 == 0 then 6 else 7

def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

def reserveOk (X : List ℕ) (S : ℕ) : Bool :=
  S % 2187 == 0 && !(X.any fun p => p % 3 == 2 && p % 2097152 == 1)

def powerRange (N U w : ℕ) : List ℕ :=
  let lo := (N / w).log2 + 1
  let top := (U / w).log2 + 1
  (List.range' lo (top - lo)).map (fun i => 2 ^ i * w - 1)

def seedResidues (p : ℕ) : Bool := p % 3 == 2 && p % 2097152 == 1

def allowedPowers (free : Bool) (N U w : ℕ) : List ℕ :=
  if free then powerRange N U w else
    let p := 2 * w - 1
    if decide (N ≤ p ∧ p < U) && seedResidues p then [p] else []

def rangeCandidates (hasSeed : Bool) (O : List ℕ) (S N U : ℕ) : List ℕ :=
  ((List.range 8).filter (fun j => (3 ^ j * S) % 3 ^ 8 != 0)).flatMap fun j =>
    let free := hasSeed || (3 ^ j * S) % 2187 != 0
    (subProdsLe (U / 3 ^ j) O).flatMap fun d => allowedPowers free N U (3 ^ j * d)

def fastSkip (known : List ℕ) (S Pi p : ℕ) : Bool :=
  upOkA (p*Pi) ((p+1)*S) || p == 3 || memB p known || comp p

def firstAt (bound : ℕ) (pred : ℕ → Bool) : List ℕ → ℕ
  | [] => bound
  | p :: ps => if pred p then min p (firstAt bound pred ps) else firstAt bound pred ps

def noOpen (O : List ℕ) (p : ℕ) : Bool := O.all (fun c => (p+1) % c != 0)

def possibleRoots (X : List ℕ) (L V : ℕ) : List ℕ :=
  (rangeCandidates (X.any seedResidues) (opens X) (succProd X) L V).filter fun p =>
    decide (L ≤ p) && !fastSkip (X.filter (fun q => decide (L ≤ q))) (succProd X) X.prod p

def anchorCut (xs : List ℕ) (V c : ℕ) : ℕ := firstAt V (fun p => (p+1) % c == 0) xs

def threeCut (xs O : List ℕ) (V : ℕ) : ℕ := firstAt V (fun p => noOpen O p && (p+1)%3 == 0) xs

def twoCut (xs O : List ℕ) (V : ℕ) : ℕ := firstAt V (fun p => noOpen O p && (p+1)%3 != 0) xs

def precProd (W : List ℕ) : ℕ := (W.map (fun w => w-1)).prod

def classWeights (xs O : List ℕ) (V E : ℕ) : List ℕ :=
  O.map (anchorCut xs V) ++ List.replicate E (threeCut xs O V)

def sharpOk (X : List ℕ) (L V : ℕ) : Bool :=
  let xs := possibleRoots X L V
  let O := opens X
  let W := classWeights xs O V (ledgerLeft X)
  let t := twoCut xs O V
  decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*2188*succProd X*succProd W*(t+1))
    (2*2^256*2187*X.prod*precProd W*(t-3))

inductive SharpCert where
  | cut
  | node (bound window : ℕ) (children : List (ℕ × SharpCert))

def sharpCheck (holes : List (List ℕ × ℕ)) :
    ℕ → List ℕ → ℕ → SharpCert → Bool
  | 0, _, _, _ => false
  | _ + 1, X, N, .cut => holes.any (fun h => h.1 == X && h.2 == N)
  | f + 1, X, N, .node U V branches =>
    let O := opens X
    let S := succProd X
    let Z := X.prod
    sharpOk X U V && (N == U ||
      ((rangeCandidates (X.any seedResidues) O S N U).all (fun p => fastSkip (X.filter (fun q => decide (N ≤ q))) S Z p || branches.any (fun b => b.1 == p)) &&
        branches.all (fun b => sharpCheck holes f (b.1 :: X) (b.1 + 1) b.2)))

end SevenHigh


end

section

/-
# Soundness of guarded Fermat compositeness witnesses

The executable definitions and kernel computations are in `FermatCore`.
This module proves that a successful guarded Fermat witness excludes primality,
using Mathlib's Fermat little theorem. Failure of the filter is inconclusive.
-/


namespace Row6.FermatComposite

/-- No prime is rejected by a guarded Fermat witness. -/
theorem no_false_composite (a p : Nat) (hp : p.Prime) :
    fermatWitness a p = false := by
  unfold fermatWitness
  by_cases hlow : 1 < a
  · by_cases hhigh : a < p
    · have hcoprime : a.Coprime p :=
        (hp.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt (Nat.zero_lt_one.trans hlow) hhigh)).symm
      have hmod : a ^ (p - 1) % p = 1 % p :=
        Nat.ModEq.pow_card_sub_one_eq_one hp hcoprime
      have hpow : a ^ (p - 1) % p = 1 :=
        hmod.trans (Nat.mod_eq_of_lt hp.one_lt)
      simp [hlow, hhigh, fastModPow_eq, hpow]
    · simp [hhigh]
  · simp [hlow]

theorem fermatWitness_sound {a p : Nat} (h : fermatWitness a p = true) :
    ¬ p.Prime := by
  intro hp
  rw [no_false_composite a p hp] at h
  contradiction

theorem composite235_no_false_composite (p : Nat) (hp : p.Prime) :
    composite235 p = false := by
  simp [composite235, no_false_composite 2 p hp,
    no_false_composite 3 p hp, no_false_composite 5 p hp]

theorem composite235_sound {p : Nat} (h : composite235 p = true) :
    ¬ p.Prime := by
  intro hp
  rw [composite235_no_false_composite p hp] at h
  contradiction

theorem not_prime_2047 : ¬ Nat.Prime 2047 :=
  fermatWitness_sound base_three_detects_2047

end Row6.FermatComposite

end

section

/- Adapted from @nocluetoday, open-math-agents PR #52334, immutable head
437342f54bc5f1b4e2771b7175215298c7bbe742 (2026-12-04 source inspection).
The original proof credits the ancestor reductions and PRs #42246 and #43638.
This worker adapts the generic bounds and checker to exponent seven. The
exponent-five target and PR remain untouched. No certificate is assumed. -/

namespace SevenHigh
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  led : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1)
  root : (∃ r ∈ P, r % 3 = 2 ∧ r % 2097152 = 1) ∨ ¬ 3 ^ 7 ∣ ∏ p ∈ P, (p+1)
  hm : 256 ≤ m

def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem no_factor {p : ℕ} (hp : p.Prime) (d : ℕ) :
    (Nat.blt 1 d && Nat.blt d p && (p % d == 0)) = false := by
  by_contra h
  rw [Bool.not_eq_false, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, beq_iff_eq] at h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with e | e <;> omega

theorem not_comp {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) : comp p = false := by
  have hd : SevenArith.comp p = false := no_factor hp _
  simp [comp, hd, Row6.FermatComposite.composite235_no_false_composite p hp]

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 547)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 8 ∣ 3 ^ a * s) : 3 ^ 8 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

theorem reserve_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hc : reserveOk X (succProd X) = true) : False := by
  simp only [reserveOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  rcases C.root with ⟨r,hr,h3,hm⟩ | hbudget
  · have hn : r ∉ X := by
      intro hin
      have he : (X.any fun p => p % 3 == 2 && p % 2097152 == 1) = true :=
        List.any_eq_true.mpr ⟨r,hin,by simp [h3,hm]⟩
      simp_all
    have hd := prod_mul_dvd h.1 h.2.1 (T := {r}) (Finset.singleton_subset_iff.mpr hr)
        (fun q hq => (Finset.mem_singleton.mp hq) ▸ hn)
    rw [Finset.prod_singleton] at hd
    apply C.led
    have hshift : 3 ∣ r+1 := by omega
    exact (show 3 * 2187 ∣ (r+1)*succProd X from
      Nat.mul_dvd_mul hshift (Nat.dvd_of_mod_eq_zero hc.1)).trans hd
  · apply hbudget
    have hsub : X.toFinset ⊆ P := fun q hq => h.1 q (List.mem_toFinset.mp hq)
    have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun q => q+1) hsub
    rw [succProd_eq h.2.1] at hprod
    exact (Nat.dvd_of_mod_eq_zero hc.1).trans hprod

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 2187 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 2188 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem mod_three_factor (n : ℕ) : n % 3 = 2 → ∃ r, r.Prime ∧ r ∣ n ∧ r % 3 = 2 := by
  induction n using induction_on_primes with
  | zero => norm_num
  | one => norm_num
  | prime_mul p a hp ih =>
    intro h
    rw [Nat.mul_mod] at h
    have hp3 := Nat.mod_lt p (by decide : 0 < 3)
    have ha3 := Nat.mod_lt a (by decide : 0 < 3)
    by_cases h2 : p % 3 = 2
    · exact ⟨p,hp,dvd_mul_right _ _,h2⟩
    · have ha : a % 3 = 2 := by
        interval_cases x : p % 3 <;> interval_cases y : a % 3 <;> simp_all
      obtain ⟨r,hr,hd,hm⟩ := ih ha
      exact ⟨r,hr,hd.mul_left _,hm⟩

theorem mem_powerRange {N U w i p : ℕ} (hw : 0 < w) (hi : 0 < i)
    (hN : N ≤ p) (hU : p < U) (he : 2 ^ i * w = p + 1) : p ∈ powerRange N U w := by
  have hu : 2 ^ i ≤ U / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
  have hpow : 0 < 2 ^ i := by positivity
  have hiU := (Nat.le_log2 (show U / w ≠ 0 by omega)).mpr hu
  have hn : N / w < 2 ^ i := by
    by_contra! h'
    have hmul := (Nat.le_div_iff_mul_le hw).mp h'
    omega
  have hil : (N / w).log2 < i := by
    by_cases hzero : N / w = 0
    · simpa [hzero] using hi
    · exact (Nat.log2_lt hzero).mpr hn
  apply List.mem_map.mpr
  exact ⟨i, List.mem_range'_1.mpr ⟨by omega, by omega⟩, by omega⟩

theorem seed_power_one {i p w : ℕ} (hi : 1 ≤ i) (hmod : p % 2097152 = 1)
    (hpow : p+1 = 2^i*w) : i = 1 := by
  by_contra h
  have hi2 : 2 ≤ i := by omega
  have hd : 4 ∣ 2^i := pow_dvd_pow 2 hi2
  have h4 : 4 ∣ p+1 := hpow ▸ hd.mul_right _
  omega

set_option maxHeartbeats 1200000 in
theorem rootCandidate {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N U p : ℕ}
    (state : St P X [3] N)
    (hpred : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ X) (hp : p ∈ P) (hpX : p ∉ X) (hN : N ≤ p) (hU : p < U) :
    p ∈ rangeCandidates (X.any seedResidues) (opens X) (succProd X) N U := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := state
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hpred c hc hc2 hcz hcp
    refine mem_opens hcX (fun e => C.hc61 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 8 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 8 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hled : ¬ 3 ^ 8 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hwU : 3^j * d ≤ U := by
    have hOne : 1 ≤ 2^i := Nat.one_le_pow _ _ (by decide)
    have := Nat.mul_le_mul_right (3^j * d) hOne
    simp only [one_mul] at this
    omega
  have dmem := mem_subProdsLe (U / 3^j) (opens X)
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le (by positivity : 0 < 3^j)).mpr (by simpa [mul_comm] using hwU))
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_flatMap.mpr
    ⟨d, dmem, ?_⟩⟩
  · exact bne_iff_ne.mpr fun he => hled (Nat.dvd_of_mod_eq_zero he)
  · unfold allowedPowers
    split
    · exact mem_powerRange hw0 hi1 hN hU hpw.symm
    · rename_i hclosed
      have hb : X.any seedResidues = false ∧ (3^j * succProd X) % 2187 = 0 := by
        simpa only [Bool.or_eq_true, Bool.not_eq_true, bne_iff_ne, not_or, not_not] using hclosed
      have hdiv := (Nat.dvd_of_mod_eq_zero hb.2).trans (Nat.mul_dvd_mul_right hjdvd (succProd X))
      have hres : seedResidues p = true := by
        by_contra hn
        have state' : St P X [3] N := ⟨hXP,hXn,hY,hcl⟩
        apply reserve_kill C (incl state' hp hpX)
        change ((p+1)*succProd X % 2187 == 0 && !(seedResidues p || X.any seedResidues)) = true
        rw [Bool.not_eq_true] at hn
        simp [Nat.mod_eq_zero_of_dvd hdiv, hb.1, hn]
      have hshape : p % 3 = 2 ∧ p % 2097152 = 1 := by
        simpa only [seedResidues, Bool.and_eq_true, beq_iff_eq] using hres
      have hmod := hshape.2
      have hione : i = 1 := seed_power_one hi1 hmod hpw
      have val : 2 * (3^j * d) - 1 = p := by
        rw [hione, pow_one] at hpw
        rw [← hpw, Nat.add_sub_cancel]
      simp [val, hN, hU, hres]

theorem leastCandidate {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N U p : ℕ}
    (state : St P X [3] p) (hp : p ∈ P) (hpX : p ∉ X) (hN : N ≤ p) (hU : p < U) :
    p ∈ rangeCandidates (X.any seedResidues) (opens X) (succProd X) N U := by
  apply rootCandidate C ⟨state.1,state.2.1,state.2.2.1,fun q hq h => state.2.2.2 q hq (by omega)⟩ _ hp hpX hN hU
  intro c hc hc2 hc3 hd
  have hcP := C.s1 c hc hc2 hc3 p hp hd
  have h2c := two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 hd
  exact state.2.2.2 c hcP (by have := hc.two_le; omega)

theorem skip_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X known : List ℕ} {N p : ℕ}
    (state : St P X [3] N) (hp : p ∈ P) (hpX : p ∉ X) (hk : ∀ q ∈ known, q ∈ X) :
    fastSkip known (succProd X) X.prod p = false := by
  have state' := incl state hp hpX
  have h3 : p ≠ 3 := fun he => state.2.2.1 3 (by simp) (he ▸ hp)
  have hm : memB p known = false := by
    by_contra hc
    exact hpX (hk p ((memB_iff p known).mp (by simpa only [Bool.not_eq_false] using hc)))
  have hu : upOkA (p*X.prod) ((p+1)*succProd X) = false := by
    by_contra hc
    apply up_kill C state'
    change upOkA (p*X.prod) ((p+1)*succProd X) = true
    simpa only [Bool.not_eq_false] using hc
  simp [fastSkip, h3, hm, hu, not_comp (C.hP p hp).1 (C.hP p hp).2]

def fromPrefix (X : List ℕ) (p : ℕ) : Prop :=
  ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ X

theorem preferred_child (X : List ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p+1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c ∈ ({3} : Finset ℕ)) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ ({3} : Finset ℕ)) ∧
    (g p = 1 ∨ g p ∈ X → fromPrefix X p) := by
  classical
  obtain ⟨a,ha⟩ := exists_child (insert 3 X.toFinset)
  obtain ⟨b,hb⟩ := exists_child ({3} : Finset ℕ)
  refine ⟨fun p => if a p = 1 then b p else a p, fun p => ?_⟩
  dsimp only
  split_ifs with h
  · exact ⟨(hb p).1, (hb p).2.1, (hb p).2.2.1, fun _ c hc h2 h3 hd =>
      List.mem_toFinset.mp ((Finset.mem_insert.mp ((ha p).2.1 h c hc h2 hd)).resolve_left h3)⟩
  · have ha' := (ha p).2.2.1 h
    have h3 : a p ≠ 3 := fun e => ha'.2.2 (e ▸ Finset.mem_insert_self _ _)
    have hX : a p ∉ X := fun he => ha'.2.2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr he))
    exact ⟨(ha p).1, fun h' => (h h').elim,
      fun _ => ⟨ha'.1, ha'.2.1, fun h' => h3 (Finset.mem_singleton.mp h')⟩,
      fun he => (he.elim h hX).elim⟩

def pathWeight (q : ℕ) : ℚ := ((q : ℚ)+1) / ((q : ℚ)-1)

theorem pathWeight_one {q : ℕ} (h : 2 ≤ q) : 1 ≤ pathWeight q := by
  have h' : (2 : ℚ) ≤ q := by exact_mod_cast h
  unfold pathWeight
  rw [le_div_iff₀ (by linarith)]
  linarith

set_option maxHeartbeats 2000000 in

theorem root_weight_envelope {P : Finset ℕ} {m N : ℕ} {X : List ℕ}
    (C : Ctx P m) (state : St P X [3] N) (w : ℕ → ℕ) (w3 w2 : ℕ)
    (hw : ∀ c ∈ opens X, 2 ≤ w c) (hw3 : 2 ≤ w3) (hw2 : 5 ≤ w2)
    (ha : ∀ q ∈ P, q ∉ X → fromPrefix X q → ∀ c ∈ opens X, c ∣ q+1 → w c ≤ q)
    (hb : ∀ q ∈ P, q ∉ X → (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c = 3) → 3 ∣ q+1 → w3 ≤ q)
    (hd : ∀ q ∈ P, q ∉ X → (∃ k : ℕ, q+1 = 2^k) → w2 ≤ q) :
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
    (∏ c ∈ (opens X).toFinset, pathWeight (w c)) * pathWeight w3 ^ ledgerLeft X *
    (((w2 : ℚ)+1) / ((w2 : ℚ)-3)) := by
  classical
  obtain ⟨hXP,hXn,-,hcl⟩ := state
  obtain ⟨g,hg⟩ := preferred_child X
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hSource : ∀ q ∈ R, fromPrefix X q := by
    intro q hq
    apply (hg q).2.2.2
    by_cases hh : g q = 1
    · exact Or.inl hh
    · exact Or.inr (List.mem_filter.mp (hA q hq hh)).1
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ pathWeight q := fun q hq => B_nonneg (C.hP q (hRP q hq)).1.pos
  let A := R.filter (fun q => g q ≠ 1)
  have hsub : A.image g ⊆ (opens X).toFinset := by
    intro c hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hq',hg'⟩ := Finset.mem_filter.mp hq
    exact List.mem_toFinset.mpr (hA q hq' hg')
  have hinj : Set.InjOn g ↑A := by
    intro q hq q' hq' he
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
    obtain ⟨hc,hc2,hcz,-,-⟩ := hgp q (hRP q hqR) h1
    exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hprodA : ∏ q ∈ A, pathWeight q ≤ ∏ c ∈ (opens X).toFinset, pathWeight (w c) := by
    calc
      _ ≤ ∏ q ∈ A, pathWeight (w (g q)) := by
        apply Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
        intro q hq
        obtain ⟨hqR,hgq⟩ := Finset.mem_filter.mp hq
        have hc := hA q hqR hgq
        exact B_anti (hw _ hc) (ha q (hRP q hqR) (hQX q (hRQ q hqR)) (hSource q hqR) _ hc (hg q).1)
      _ = ∏ c ∈ A.image g, pathWeight (w c) := (Finset.prod_image (f := fun c => pathWeight (w c)) hinj).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun c hc => (zero_le_one.trans (pathWeight_one (hw c (List.mem_toFinset.mp (hsub hc))))))
        (fun c hc _ => pathWeight_one (hw c (List.mem_toFinset.mp hc)))
  have hledB : ¬ 3 ^ 8 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5 h6 h7
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h6))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h7))
    · exact pow_mul_dvd (by omega : 8 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((w2 : ℚ) + 1) / ((w2 : ℚ) - 3) := by
    refine tail_bound _ _ w2 rfl (by omega)
      (fun q hq => by
        have hR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact hd q (hRP q hR) (hQX q (hRQ q hR)) (hpow q hq))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  let B := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q+1)
  have hprodB : ∏ q ∈ B, pathWeight q ≤ pathWeight w3 ^ ledgerLeft X := by
    calc
      _ ≤ ∏ _q ∈ B, pathWeight w3 := by
        apply Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        intro q hq
        obtain ⟨ha',h3⟩ := Finset.mem_filter.mp hq
        obtain ⟨hR,hgq⟩ := Finset.mem_filter.mp ha'
        exact B_anti hw3 (hb q (hRP q hR) (hQX q (hRQ q hR))
          (fun c hc hc2 hdiv => Finset.mem_singleton.mp ((hg q).2.1 (not_not.mp hgq) c hc hc2 hdiv)) h3)
      _ = pathWeight w3 ^ B.card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_right₀ (pathWeight_one hw3) hcardB
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  apply hpath.trans
  rw [← hsplit1, ← hsplit2, ← mul_assoc]
  have ha0 : 0 ≤ ∏ c ∈ (opens X).toFinset, pathWeight (w c) :=
    Finset.prod_nonneg fun c hc => zero_le_one.trans (pathWeight_one (hw c (List.mem_toFinset.mp hc)))
  have hb0 : 0 ≤ pathWeight w3 ^ ledgerLeft X := pow_nonneg (zero_le_one.trans (pathWeight_one hw3)) _
  exact mul_le_mul (mul_le_mul hprodA hprodB
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) ha0) hprodC
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) (mul_nonneg ha0 hb0)

theorem first_le_bound (V : ℕ) (f : ℕ → Bool) : ∀ ps, firstAt V f ps ≤ V := by
  intro ps
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih => simp only [firstAt]; split <;> first | exact (min_le_right _ _).trans ih | exact ih

theorem first_le_member {V p : ℕ} {f : ℕ → Bool} {ps : List ℕ} (hp : p ∈ ps) (hf : f p = true) :
    firstAt V f ps ≤ p := by
  induction ps with
  | nil => exact (List.not_mem_nil hp).elim
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | h
    · simp [firstAt,hf]
    · simp only [firstAt]; split <;> first | exact (min_le_right _ _).trans (ih h) | exact ih h

theorem first_ge {V n : ℕ} {f : ℕ → Bool} {ps : List ℕ} (hn : n ≤ V) (h : ∀ p ∈ ps, n ≤ p) :
    n ≤ firstAt V f ps := by
  induction ps with
  | nil => exact hn
  | cons p ps ih =>
    have hp := h p List.mem_cons_self
    have hps := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    simp only [firstAt]; split <;> first | exact le_min hp hps | exact hps

theorem root_mem {P : Finset ℕ} {m L V p : ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (hp : p ∈ P) (hx : p ∉ X) (hsrc : fromPrefix X p) (hlt : p < V) :
    p ∈ possibleRoots X L V := by
  have hL : L ≤ p := by by_contra! hh; exact hx (state.2.2.2 p hp hh)
  refine List.mem_filter.mpr ⟨rootCandidate C state hsrc hp hx hL hlt, ?_⟩
  simp [hL, skip_false C state hp hx (fun q hq => (List.mem_filter.mp hq).1)]

theorem closed_filter {P : Finset ℕ} {m L p : ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (only3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c = 3) :
    noOpen (opens X) p = true := by
  apply List.all_eq_true.mpr
  intro c hc
  have hx := (List.mem_filter.mp hc).1
  have hcp := C.hP c (state.1 c hx)
  apply bne_iff_ne.mpr
  intro hz
  exact state.2.2.1 3 (by simp) ((only3 c hcp.1 hcp.2 (Nat.dvd_of_mod_eq_zero hz)) ▸ state.1 c hx)

theorem first_bound_of_root {P : Finset ℕ} {m L V p : ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (hp : p ∈ P) (hx : p ∉ X) (hsrc : fromPrefix X p)
    {f : ℕ → Bool} (hf : f p = true) : firstAt V f (possibleRoots X L V) ≤ p := by
  by_cases h : p < V
  · exact first_le_member (root_mem C state hp hx hsrc h) hf
  · exact (first_le_bound ..).trans (by omega)

theorem cut_mass {P : Finset ℕ} {m L V : ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (hL : 5 ≤ L) (hV : L ≤ V) :
    let xs := possibleRoots X L V
    let O := opens X
    let w := anchorCut xs V
    let w3 := threeCut xs O V
    let w2 := twoCut xs O V
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
      (∏ c ∈ O.toFinset, pathWeight (w c)) * pathWeight w3 ^ ledgerLeft X *
      (((w2 : ℚ)+1)/((w2 : ℚ)-3)) := by
  dsimp only
  have hps : ∀ p ∈ possibleRoots X L V, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have h5 : ∀ f, 5 ≤ firstAt V f (possibleRoots X L V) := fun f => first_ge (hL.trans hV) hps
  apply root_weight_envelope C state _ _ _ (fun c _ => (by decide : 2 ≤ 5).trans (h5 _))
    ((by decide : 2 ≤ 5).trans (h5 _)) (h5 _)
  · intro q hq hx hsrc c _ hd
    exact first_bound_of_root C state hq hx hsrc (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
  · intro q hq hx h3 hd
    have hsrc : fromPrefix X q := fun c hc hc2 hc3 hdiv => (hc3 (h3 c hc hc2 hdiv)).elim
    apply first_bound_of_root C state hq hx hsrc
    simp [closed_filter C state h3, Nat.mod_eq_zero_of_dvd hd]
  · intro q hq hx hpow
    obtain ⟨k,hk⟩ := hpow
    have hno : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ q+1 := by
      intro c hc hc2 hd
      rw [hk] at hd
      exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow hd))
    have hsrc : fromPrefix X q := fun c hc hc2 _ hd => (hno c hc hc2 hd).elim
    apply first_bound_of_root C state hq hx hsrc
    have h3 : (q+1)%3 ≠ 0 := fun hz => hno 3 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero hz)
    simp [closed_filter C state (fun c hc hc2 hd => (hno c hc hc2 hd).elim), h3]

theorem path_product : ∀ W : List ℕ, (∀ w ∈ W, 2 ≤ w) →
    (W.map pathWeight).prod = (succProd W : ℚ) / (precProd W : ℚ)
  | [], _ => by simp [succProd,precProd]
  | w :: ws, h => by
    have hw := h w List.mem_cons_self
    have hh := path_product ws (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hc : ((w-1 : ℕ) : ℚ) = (w : ℚ)-1 := Nat.cast_sub (by omega)
    simp only [List.map_cons, List.prod_cons, hh]
    simp only [succProd, precProd, List.map_cons, List.prod_cons, Nat.cast_mul, Nat.cast_add_one, hc, pathWeight]
    exact div_mul_div_comm ..

theorem sharp_kill {m L V : ℕ} {P : Finset ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (h : sharpOk X L V = true) : False := by
  classical
  let xs := possibleRoots X L V
  let O := opens X
  let W := classWeights xs O V (ledgerLeft X)
  let t := twoCut xs O V
  change (decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*2188*succProd X*succProd W*(t+1))
    (2*2^256*2187*X.prod*precProd W*(t-3))) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at h
  obtain ⟨⟨hL,hV⟩,hnum⟩ := h
  have hps : ∀ p ∈ xs, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have hcut : ∀ f, 5 ≤ firstAt V f xs := fun f => first_ge (hL.trans hV) hps
  have ht : 5 ≤ t := hcut _
  have hW : ∀ w ∈ W, 2 ≤ w := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
      exact (by decide : 2 ≤ 5).trans (hcut _)
    · have he := List.eq_of_mem_replicate h
      subst w
      exact (by decide : 2 ≤ 5).trans (hcut _)
  have hWD : 0 < precProd W := by
    apply List.prod_pos
    intro d hd
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
    have := hW w hw
    omega
  have hWprod : (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) *
      pathWeight (threeCut xs O V) ^ ledgerLeft X = (succProd W : ℚ)/(precProd W : ℚ) := by
    rw [← path_product W hW]
    have hO : O.Nodup := state.2.1.filter _
    rw [List.prod_toFinset _ hO]
    simp [W, classWeights, List.map_append, List.map_map, Function.comp_def]
  have hmass := cut_mass C state hL hV
  change ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ)) ≤
    (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) * pathWeight (threeCut xs O V) ^ ledgerLeft X *
    (((t : ℚ)+1)/((t : ℚ)-3)) at hmass
  rw [hWprod] at hmass
  have hXP : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (state.1 x hx)).1.pos
  have hden : 0 < X.prod := List.prod_pos hXP
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext p
    rw [Finset.mem_filter,List.mem_toFinset]
    exact ⟨fun hh => hh.2, fun hh => ⟨state.1 p hh,hh⟩⟩
  have hprod := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1+1/(p:ℚ))
  rw [hfil, List.prod_toFinset _ state.2.1, weight_list X hXP] at hprod
  have hbal := balance_q C
  rw [← hprod] at hbal
  have hm : 1+1/(2:ℚ)^m ≤ 1+1/2^256 := add_le_add_right
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)) _
  have hfin : (1+1/(2:ℚ)^256)*(2188/2187)*(succProd X/X.prod)*
    ((succProd W : ℚ)/precProd W)*(((t:ℚ)+1)/((t:ℚ)-3)) < 2 := by
    have hD : (0:ℚ) < X.prod := by exact_mod_cast hden
    have hE : (0:ℚ) < precProd W := by exact_mod_cast hWD
    have hT : (0:ℚ) < (t:ℚ)-3 := by
      have h5 : (5:ℚ) ≤ t := by exact_mod_cast ht
      linarith
    have hh := (Nat.cast_lt (α := ℚ)).mpr hnum
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub (by omega : 3 ≤ t)] at hh
    field_simp at ⊢
    have pow257 : (2:ℚ)^257 = 231584178474632390847141970017375815706539969331281128078915168015826259279872 := by rw [show (257:ℕ) = 256+1 by decide, pow_succ]; norm_num
    norm_num at hh ⊢
    rw [pow257]
    norm_num
    exact hh
  have hright : (1+1/(2:ℚ)^m)*(2188/2187)*
      ((succProd X:ℚ)/X.prod * ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ))) ≤
      (1+1/(2:ℚ)^256)*(2188/2187)*((succProd X:ℚ)/X.prod)*((succProd W:ℚ)/precProd W)*(((t:ℚ)+1)/((t:ℚ)-3)) := by
    calc
      _ ≤ (1+1/(2:ℚ)^256)*(2188/2187)*((succProd X:ℚ)/X.prod *
          (((succProd W:ℚ)/precProd W)*(((t:ℚ)+1)/((t:ℚ)-3)))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hm (by norm_num))
          (mul_le_mul_of_nonneg_left hmass (by positivity)) _ (by positivity)
        apply mul_nonneg (by positivity)
        exact Finset.prod_nonneg fun p _ => by positivity
      _ = _ := by ring
  linarith

theorem sharpSound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × ℕ)) (hh : ∀ X N, (X,N) ∈ holes → St P X [3] N → False) :
    ∀ f X N cert, sharpCheck holes f X N cert = true → St P X [3] N → False := by
  classical
  intro f
  induction f with
  | zero => intro X N cert hv; simp [sharpCheck] at hv
  | succ f ih =>
    intro X N cert hv hs
    cases cert with
    | cut =>
      obtain ⟨⟨A,B⟩, hb, eq⟩ := List.any_eq_true.mp hv
      simp only [Bool.and_eq_true, beq_iff_eq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact hh _ _ hb hs
    | node U V branches =>
      unfold sharpCheck at hv
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
      obtain ⟨hlow, he | ⟨hcover,hchild⟩⟩ := hv
      · subst U
        exact sharp_kill C hs hlow
      by_cases existsMissing : ∃ p, p ∈ P ∧ p ∉ X ∧ p < U
      · let p := Nat.find existsMissing
        obtain ⟨hpP, hpX, hpU⟩ := Nat.find_spec existsMissing
        have hpN : N ≤ p := by
          by_contra! h
          exact hpX (hs.2.2.2 p hpP h)
        have prior : ∀ q ∈ P, q < p → q ∈ X := by
          intro q hq hlt
          by_contra hqx
          exact Nat.find_min existsMissing hlt ⟨hq, hqx, by omega⟩
        have stp : St P X [3] p := ⟨hs.1, hs.2.1, hs.2.2.1, prior⟩
        have hlist := leastCandidate C stp hpP hpX hpN hpU
        have hcovered := List.all_eq_true.mp hcover _ hlist
        rw [skip_false C hs hpP hpX (fun q hq => (List.mem_filter.mp hq).1), Bool.false_or] at hcovered
        obtain ⟨⟨q,t⟩, hb, hq⟩ := List.any_eq_true.mp hcovered
        simp only [beq_iff_eq] at hq
        subst q
        have hnext := incl stp hpP hpX
        refine ih _ _ _ (List.all_eq_true.mp hchild _ hb) ⟨hnext.1, hnext.2.1, hnext.2.2.1, ?_⟩
        intro q hq hlt
        by_cases he : q = p
        · simp [he]
        · exact List.mem_cons_of_mem _ (prior q hq (by omega))
      · apply sharp_kill C (X := X) (L := U) _ hlow
        refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
        intro q hq hlt
        by_contra hqx
        exact existsMissing ⟨q,hq,hqx,hlt⟩
end SevenHigh

end

section

/- Adapted from @nocluetoday PR #52334, immutable head
437342f54bc5f1b4e2771b7175215298c7bbe742. Original credits also name ancestor
reductions and PRs #42246/#43638. Exponent-seven adaptation by w43.
This module contains no concrete certificate or final target theorem. -/

namespace SevenHigh
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one three_dvd_two_pow_add_one prime_dvd_prime_pow)

set_option maxHeartbeats 1500000 in
theorem initial_cases {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 7) (hm : 256 ≤ padicValNat 2 n)
    (hc : (1048576 ∣ padicValNat 2 n) ∨ (padicValNat 2 n % 2 = 1)) :
    ∃ P, Ctx P (padicValNat 2 n) ∧ St P [23,137,547] [3] 3 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P
  generalize padicValNat 2 n = m at E hm hc ⊢

  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, -, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have h547d : 547 ∣ 1+3 ^ 7 := by decide
  have h547 := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) h547d
  have h137 := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 h547 (by decide)
  have h23 := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 h137 (by decide)
  have hcase : (∃ r ∈ P, r%3 = 2 ∧ r%2097152 = 1) ∨ ¬ 3 ^ 7 ∣ ∏ p ∈ P, (p+1) := by
    rcases hc with hbig | hoddm
    · left
      obtain ⟨b,hb⟩ := hbig
      have hm3 : 2^m % 3 = 1 := by
        rw [hb, show (1048576 : ℕ) = 2 * 524288 by decide, Nat.mul_assoc,
          pow_mul, Nat.pow_mod (2^2) (524288*b) 3]
        norm_num
      obtain ⟨r,hr,hd,hr3⟩ := mod_three_factor (2^m+1) (by rw [Nat.add_mod, hm3])
      have hr2 : r ≠ 2 := by
        rintro rfl
        have he : 2 ∣ 2^m := dvd_pow_self 2 (by clear * - hm; omega)
        exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right he).mp hd)
      have hrd : r ∣ (2^b)^(2^20)+1 := by
        rw [← pow_mul, Nat.mul_comm b]
        change r ∣ 2^(1048576*b)+1
        rwa [← hb]
      obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hr hr2 hrd
      norm_num at hk
      refine ⟨r,S2 r hr hr2 (hn3 (by clear * - hr3; omega)) hd,hr3,?_⟩
      rw [hk]
      exact Nat.mul_add_mod_of_lt (by decide)
    · right
      intro hd
      apply SevenInitialBudget.budget_kernel3 hP h3P E (Finset.Subset.rfl)
      change 3 * 3 ^ 7 ∣ (2^m+1) * ∏ p ∈ P, (p+1)
      exact Nat.mul_dvd_mul (three_dvd_two_pow_add_one hoddm) hd
  have hled : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1) := fun hd =>
    SevenInitialBudget.budget_kernel3 hP h3P E
      (Finset.Subset.rfl) (hd.mul_left _)
  have C : Ctx P m :=
    { hP := hP
      E := by norm_num at E ⊢; exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc61 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) h547d
      led := hled
      root := hcase
      hm := hm }
  refine ⟨P, C, fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp3 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · simp only [List.mem_singleton] at hy
    exact hy ▸ h3P
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end SevenHigh

end

section

/-
# Executable definitions for SevenFixed

Moved without changing declaration bodies from the verified source
SHA-256 c965a9dbacd4b0c9bb3baa1e773fa9352fa8f40f3aa3f9c77fef6afd9328b7b9. Original adaptation credits
@nocluetoday's PR #52334, head 437342f54bc5f1b4e2771b7175215298c7bbe742.
The mathematical soundness theorems remain in the companion module.
-/



namespace SevenFixed

def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

def comp (p : ℕ) : Bool := SevenArith.comp p || Row6.FermatComposite.composite235 p

def opens {anchor : ℕ} (X : List ℕ) : List ℕ :=
  X.filter (fun c => (c != 547 && c != anchor) && X.all (fun x => (x + 1) % c != 0))

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 2187 * Pi) (2188 * S)

def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 8 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 8 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 8 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 8 == 0 then 3 else if (3 ^ 5 * S) % 3 ^ 8 == 0 then 4 else if (3 ^ 6 * S) % 3 ^ 8 == 0 then 5 else if (3 ^ 7 * S) % 3 ^ 8 == 0 then 6 else 7

def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

def powerRange (N U w : ℕ) : List ℕ :=
  let lo := (N / w).log2 + 1
  let top := (U / w).log2 + 1
  (List.range' lo (top - lo)).map (fun i => 2 ^ i * w - 1)

def seedResidues (_p : ℕ) : Bool := false

def rangeCandidates (_hasSeed : Bool) (O : List ℕ) (S N U : ℕ) : List ℕ :=
  ((List.range 8).filter (fun j => (3 ^ j * S) % 3 ^ 8 != 0)).flatMap fun j =>
    (subProdsLe (U / 3 ^ j) O).flatMap fun d => powerRange N U (3 ^ j * d)

def fastSkip (known : List ℕ) (S Pi p : ℕ) : Bool :=
  upOkA (p*Pi) ((p+1)*S) || p == 3 || memB p known || comp p

def firstAt (bound : ℕ) (pred : ℕ → Bool) : List ℕ → ℕ
  | [] => bound
  | p :: ps => if pred p then min p (firstAt bound pred ps) else firstAt bound pred ps

def noOpen (O : List ℕ) (p : ℕ) : Bool := O.all (fun c => (p+1) % c != 0)

def possibleRoots {anchor : ℕ} (X : List ℕ) (L V : ℕ) : List ℕ :=
  (rangeCandidates (X.any seedResidues) ((opens (anchor := anchor)) X) (succProd X) L V).filter fun p =>
    decide (L ≤ p) && !fastSkip (X.filter (fun q => decide (L ≤ q))) (succProd X) X.prod p

def anchorCut (xs : List ℕ) (V c : ℕ) : ℕ := firstAt V (fun p => (p+1) % c == 0) xs

def threeCut (xs O : List ℕ) (V : ℕ) : ℕ := firstAt V (fun p => noOpen O p && (p+1)%3 == 0) xs

def twoCut (xs O : List ℕ) (V : ℕ) : ℕ := firstAt V (fun p => noOpen O p && (p+1)%3 != 0) xs

def precProd (W : List ℕ) : ℕ := (W.map (fun w => w-1)).prod

def classWeights (xs O : List ℕ) (V E : ℕ) : List ℕ :=
  O.map (anchorCut xs V) ++ List.replicate E (threeCut xs O V)

def sharpOk {anchor : ℕ} (X : List ℕ) (L V : ℕ) : Bool :=
  let xs := (possibleRoots (anchor := anchor)) X L V
  let O := (opens (anchor := anchor)) X
  let W := classWeights xs O V (ledgerLeft X)
  let t := twoCut xs O V
  decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*2188*succProd X*succProd W*(t+1))
    (2*2^256*2187*X.prod*precProd W*(t-3))

inductive SharpCert where
  | cut
  | node (bound window : ℕ) (children : List (ℕ × SharpCert))

def sharpCheck {anchor : ℕ} (holes : List (List ℕ × ℕ)) :
    ℕ → List ℕ → ℕ → SharpCert → Bool
  | 0, _, _, _ => false
  | _ + 1, X, N, .cut => holes.any (fun h => h.1 == X && h.2 == N)
  | f + 1, X, N, .node U V branches =>
    let O := (opens (anchor := anchor)) X
    let S := succProd X
    let Z := X.prod
    (sharpOk (anchor := anchor)) X U V && (N == U ||
      ((rangeCandidates (X.any seedResidues) O S N U).all (fun p => fastSkip (X.filter (fun q => decide (N ≤ q))) S Z p || branches.any (fun b => b.1 == p)) &&
        branches.all (fun b => (sharpCheck (anchor := anchor)) holes f (b.1 :: X) (b.1 + 1) b.2)))

end SevenFixed


end

section

/- Adapted from @nocluetoday PR #52334, immutable head
437342f54bc5f1b4e2771b7175215298c7bbe742. Original credits also name ancestor
reductions and PRs #42246/#43638. Exponent-seven adaptation by w43.
This module contains no concrete certificate or final target theorem. -/

namespace SevenFixed
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

structure Ctx {anchor : ℕ} (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  led : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1)
  hseed : ∀ p ∈ P, ¬ anchor ∣ p+1
  hm : 256 ≤ m

def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem no_factor {p : ℕ} (hp : p.Prime) (d : ℕ) :
    (Nat.blt 1 d && Nat.blt d p && (p % d == 0)) = false := by
  by_contra h
  rw [Bool.not_eq_false, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, beq_iff_eq] at h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with e | e <;> omega

theorem not_comp {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) : comp p = false := by
  have hd : SevenArith.comp p = false := no_factor hp _
  simp [comp, hd, Row6.FermatComposite.composite235_no_false_composite p hp]

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {anchor : ℕ} {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 547) (hf : c ≠ anchor)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ (opens (anchor := anchor)) X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨⟨h61, hf⟩, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 8 ∣ 3 ^ a * s) : 3 ^ 8 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

theorem up_kill {anchor : ℕ} {m : ℕ} {P : Finset ℕ} (C : (Ctx (anchor := anchor)) P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 2187 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {anchor : ℕ} {m : ℕ} {P : Finset ℕ} (C : (Ctx (anchor := anchor)) P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 2188 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem mem_powerRange {N U w i p : ℕ} (hw : 0 < w) (hi : 0 < i)
    (hN : N ≤ p) (hU : p < U) (he : 2 ^ i * w = p + 1) : p ∈ powerRange N U w := by
  have hu : 2 ^ i ≤ U / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
  have hpow : 0 < 2 ^ i := by positivity
  have hiU := (Nat.le_log2 (show U / w ≠ 0 by omega)).mpr hu
  have hn : N / w < 2 ^ i := by
    by_contra! h'
    have hmul := (Nat.le_div_iff_mul_le hw).mp h'
    omega
  have hil : (N / w).log2 < i := by
    by_cases hzero : N / w = 0
    · simpa [hzero] using hi
    · exact (Nat.log2_lt hzero).mpr hn
  apply List.mem_map.mpr
  exact ⟨i, List.mem_range'_1.mpr ⟨by omega, by omega⟩, by omega⟩

set_option maxHeartbeats 1200000 in
theorem rootCandidate {anchor : ℕ} {m : ℕ} {P : Finset ℕ} (C : (Ctx (anchor := anchor)) P m) {X : List ℕ} {N U p : ℕ}
    (state : St P X [3] N)
    (hpred : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ X) (hp : p ∈ P) (hpX : p ∉ X) (hN : N ≤ p) (hU : p < U) :
    p ∈ rangeCandidates (X.any seedResidues) ((opens (anchor := anchor)) X) (succProd X) N U := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := state
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ (opens (anchor := anchor)) X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hpred c hc hc2 hcz hcp
    refine (mem_opens (anchor := anchor)) hcX (fun e => C.hc61 p hp (e ▸ hcp)) (fun e => C.hseed p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ ((opens (anchor := anchor)) X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 8 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 8 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hled : ¬ 3 ^ 8 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hwU : 3^j * d ≤ U := by
    have hOne : 1 ≤ 2^i := Nat.one_le_pow _ _ (by decide)
    have := Nat.mul_le_mul_right (3^j * d) hOne
    simp only [one_mul] at this
    omega
  have dmem := mem_subProdsLe (U / 3^j) ((opens (anchor := anchor)) X)
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le (by positivity : 0 < 3^j)).mpr (by simpa [mul_comm] using hwU))
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_flatMap.mpr
    ⟨d, dmem, ?_⟩⟩
  · exact bne_iff_ne.mpr fun he => hled (Nat.dvd_of_mod_eq_zero he)
  · exact mem_powerRange hw0 hi1 hN hU hpw.symm

theorem leastCandidate {anchor : ℕ} {m : ℕ} {P : Finset ℕ} (C : (Ctx (anchor := anchor)) P m) {X : List ℕ} {N U p : ℕ}
    (state : St P X [3] p) (hp : p ∈ P) (hpX : p ∉ X) (hN : N ≤ p) (hU : p < U) :
    p ∈ rangeCandidates (X.any seedResidues) ((opens (anchor := anchor)) X) (succProd X) N U := by
  apply (rootCandidate (anchor := anchor)) C ⟨state.1,state.2.1,state.2.2.1,fun q hq h => state.2.2.2 q hq (by omega)⟩ _ hp hpX hN hU
  intro c hc hc2 hc3 hd
  have hcP := C.s1 c hc hc2 hc3 p hp hd
  have h2c := two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 hd
  exact state.2.2.2 c hcP (by have := hc.two_le; omega)

theorem skip_false {anchor : ℕ} {m : ℕ} {P : Finset ℕ} (C : (Ctx (anchor := anchor)) P m) {X known : List ℕ} {N p : ℕ}
    (state : St P X [3] N) (hp : p ∈ P) (hpX : p ∉ X) (hk : ∀ q ∈ known, q ∈ X) :
    fastSkip known (succProd X) X.prod p = false := by
  have state' := incl state hp hpX
  have h3 : p ≠ 3 := fun he => state.2.2.1 3 (by simp) (he ▸ hp)
  have hm : memB p known = false := by
    by_contra hc
    exact hpX (hk p ((memB_iff p known).mp (by simpa only [Bool.not_eq_false] using hc)))
  have hu : upOkA (p*X.prod) ((p+1)*succProd X) = false := by
    by_contra hc
    apply (up_kill (anchor := anchor)) C state'
    change upOkA (p*X.prod) ((p+1)*succProd X) = true
    simpa only [Bool.not_eq_false] using hc
  simp [fastSkip, h3, hm, hu, not_comp (C.hP p hp).1 (C.hP p hp).2]

def fromPrefix (X : List ℕ) (p : ℕ) : Prop :=
  ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ X

theorem preferred_child (X : List ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p+1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c ∈ ({3} : Finset ℕ)) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ ({3} : Finset ℕ)) ∧
    (g p = 1 ∨ g p ∈ X → fromPrefix X p) := by
  classical
  obtain ⟨a,ha⟩ := exists_child (insert 3 X.toFinset)
  obtain ⟨b,hb⟩ := exists_child ({3} : Finset ℕ)
  refine ⟨fun p => if a p = 1 then b p else a p, fun p => ?_⟩
  dsimp only
  split_ifs with h
  · exact ⟨(hb p).1, (hb p).2.1, (hb p).2.2.1, fun _ c hc h2 h3 hd =>
      List.mem_toFinset.mp ((Finset.mem_insert.mp ((ha p).2.1 h c hc h2 hd)).resolve_left h3)⟩
  · have ha' := (ha p).2.2.1 h
    have h3 : a p ≠ 3 := fun e => ha'.2.2 (e ▸ Finset.mem_insert_self _ _)
    have hX : a p ∉ X := fun he => ha'.2.2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr he))
    exact ⟨(ha p).1, fun h' => (h h').elim,
      fun _ => ⟨ha'.1, ha'.2.1, fun h' => h3 (Finset.mem_singleton.mp h')⟩,
      fun he => (he.elim h hX).elim⟩

def pathWeight (q : ℕ) : ℚ := ((q : ℚ)+1) / ((q : ℚ)-1)

theorem pathWeight_one {q : ℕ} (h : 2 ≤ q) : 1 ≤ pathWeight q := by
  have h' : (2 : ℚ) ≤ q := by exact_mod_cast h
  unfold pathWeight
  rw [le_div_iff₀ (by linarith)]
  linarith

set_option maxHeartbeats 2000000 in

theorem root_weight_envelope {anchor : ℕ} {P : Finset ℕ} {m N : ℕ} {X : List ℕ}
    (C : (Ctx (anchor := anchor)) P m) (state : St P X [3] N) (w : ℕ → ℕ) (w3 w2 : ℕ)
    (hw : ∀ c ∈ (opens (anchor := anchor)) X, 2 ≤ w c) (hw3 : 2 ≤ w3) (hw2 : 5 ≤ w2)
    (ha : ∀ q ∈ P, q ∉ X → fromPrefix X q → ∀ c ∈ (opens (anchor := anchor)) X, c ∣ q+1 → w c ≤ q)
    (hb : ∀ q ∈ P, q ∉ X → (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c = 3) → 3 ∣ q+1 → w3 ≤ q)
    (hd : ∀ q ∈ P, q ∉ X → (∃ k : ℕ, q+1 = 2^k) → w2 ≤ q) :
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
    (∏ c ∈ ((opens (anchor := anchor)) X).toFinset, pathWeight (w c)) * pathWeight w3 ^ ledgerLeft X *
    (((w2 : ℚ)+1) / ((w2 : ℚ)-3)) := by
  classical
  obtain ⟨hXP,hXn,-,hcl⟩ := state
  obtain ⟨g,hg⟩ := preferred_child X
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ (opens (anchor := anchor)) X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine (mem_opens (anchor := anchor)) hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1)) (fun e => C.hseed q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hSource : ∀ q ∈ R, fromPrefix X q := by
    intro q hq
    apply (hg q).2.2.2
    by_cases hh : g q = 1
    · exact Or.inl hh
    · exact Or.inr (List.mem_filter.mp (hA q hq hh)).1
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ pathWeight q := fun q hq => B_nonneg (C.hP q (hRP q hq)).1.pos
  let A := R.filter (fun q => g q ≠ 1)
  have hsub : A.image g ⊆ ((opens (anchor := anchor)) X).toFinset := by
    intro c hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hq',hg'⟩ := Finset.mem_filter.mp hq
    exact List.mem_toFinset.mpr (hA q hq' hg')
  have hinj : Set.InjOn g ↑A := by
    intro q hq q' hq' he
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
    obtain ⟨hc,hc2,hcz,-,-⟩ := hgp q (hRP q hqR) h1
    exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hprodA : ∏ q ∈ A, pathWeight q ≤ ∏ c ∈ ((opens (anchor := anchor)) X).toFinset, pathWeight (w c) := by
    calc
      _ ≤ ∏ q ∈ A, pathWeight (w (g q)) := by
        apply Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
        intro q hq
        obtain ⟨hqR,hgq⟩ := Finset.mem_filter.mp hq
        have hc := hA q hqR hgq
        exact B_anti (hw _ hc) (ha q (hRP q hqR) (hQX q (hRQ q hqR)) (hSource q hqR) _ hc (hg q).1)
      _ = ∏ c ∈ A.image g, pathWeight (w c) := (Finset.prod_image (f := fun c => pathWeight (w c)) hinj).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun c hc => (zero_le_one.trans (pathWeight_one (hw c (List.mem_toFinset.mp (hsub hc))))))
        (fun c hc _ => pathWeight_one (hw c (List.mem_toFinset.mp hc)))
  have hledB : ¬ 3 ^ 8 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5 h6 h7
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h6))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h7))
    · exact pow_mul_dvd (by omega : 8 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((w2 : ℚ) + 1) / ((w2 : ℚ) - 3) := by
    refine tail_bound _ _ w2 rfl (by omega)
      (fun q hq => by
        have hR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact hd q (hRP q hR) (hQX q (hRQ q hR)) (hpow q hq))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  let B := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q+1)
  have hprodB : ∏ q ∈ B, pathWeight q ≤ pathWeight w3 ^ ledgerLeft X := by
    calc
      _ ≤ ∏ _q ∈ B, pathWeight w3 := by
        apply Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        intro q hq
        obtain ⟨ha',h3⟩ := Finset.mem_filter.mp hq
        obtain ⟨hR,hgq⟩ := Finset.mem_filter.mp ha'
        exact B_anti hw3 (hb q (hRP q hR) (hQX q (hRQ q hR))
          (fun c hc hc2 hdiv => Finset.mem_singleton.mp ((hg q).2.1 (not_not.mp hgq) c hc hc2 hdiv)) h3)
      _ = pathWeight w3 ^ B.card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_right₀ (pathWeight_one hw3) hcardB
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  apply hpath.trans
  rw [← hsplit1, ← hsplit2, ← mul_assoc]
  have ha0 : 0 ≤ ∏ c ∈ ((opens (anchor := anchor)) X).toFinset, pathWeight (w c) :=
    Finset.prod_nonneg fun c hc => zero_le_one.trans (pathWeight_one (hw c (List.mem_toFinset.mp hc)))
  have hb0 : 0 ≤ pathWeight w3 ^ ledgerLeft X := pow_nonneg (zero_le_one.trans (pathWeight_one hw3)) _
  exact mul_le_mul (mul_le_mul hprodA hprodB
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) ha0) hprodC
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) (mul_nonneg ha0 hb0)

theorem first_le_bound (V : ℕ) (f : ℕ → Bool) : ∀ ps, firstAt V f ps ≤ V := by
  intro ps
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih => simp only [firstAt]; split <;> first | exact (min_le_right _ _).trans ih | exact ih

theorem first_le_member {V p : ℕ} {f : ℕ → Bool} {ps : List ℕ} (hp : p ∈ ps) (hf : f p = true) :
    firstAt V f ps ≤ p := by
  induction ps with
  | nil => exact (List.not_mem_nil hp).elim
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | h
    · simp [firstAt,hf]
    · simp only [firstAt]; split <;> first | exact (min_le_right _ _).trans (ih h) | exact ih h

theorem first_ge {V n : ℕ} {f : ℕ → Bool} {ps : List ℕ} (hn : n ≤ V) (h : ∀ p ∈ ps, n ≤ p) :
    n ≤ firstAt V f ps := by
  induction ps with
  | nil => exact hn
  | cons p ps ih =>
    have hp := h p List.mem_cons_self
    have hps := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    simp only [firstAt]; split <;> first | exact le_min hp hps | exact hps

theorem root_mem {anchor : ℕ} {P : Finset ℕ} {m L V p : ℕ} {X : List ℕ} (C : (Ctx (anchor := anchor)) P m)
    (state : St P X [3] L) (hp : p ∈ P) (hx : p ∉ X) (hsrc : fromPrefix X p) (hlt : p < V) :
    p ∈ (possibleRoots (anchor := anchor)) X L V := by
  have hL : L ≤ p := by by_contra! hh; exact hx (state.2.2.2 p hp hh)
  refine List.mem_filter.mpr ⟨(rootCandidate (anchor := anchor)) C state hsrc hp hx hL hlt, ?_⟩
  simp [hL, (skip_false (anchor := anchor)) C state hp hx (fun q hq => (List.mem_filter.mp hq).1)]

theorem closed_filter {anchor : ℕ} {P : Finset ℕ} {m L p : ℕ} {X : List ℕ} (C : (Ctx (anchor := anchor)) P m)
    (state : St P X [3] L) (only3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c = 3) :
    noOpen ((opens (anchor := anchor)) X) p = true := by
  apply List.all_eq_true.mpr
  intro c hc
  have hx := (List.mem_filter.mp hc).1
  have hcp := C.hP c (state.1 c hx)
  apply bne_iff_ne.mpr
  intro hz
  exact state.2.2.1 3 (by simp) ((only3 c hcp.1 hcp.2 (Nat.dvd_of_mod_eq_zero hz)) ▸ state.1 c hx)

theorem first_bound_of_root {anchor : ℕ} {P : Finset ℕ} {m L V p : ℕ} {X : List ℕ} (C : (Ctx (anchor := anchor)) P m)
    (state : St P X [3] L) (hp : p ∈ P) (hx : p ∉ X) (hsrc : fromPrefix X p)
    {f : ℕ → Bool} (hf : f p = true) : firstAt V f ((possibleRoots (anchor := anchor)) X L V) ≤ p := by
  by_cases h : p < V
  · exact first_le_member ((root_mem (anchor := anchor)) C state hp hx hsrc h) hf
  · exact (first_le_bound ..).trans (by omega)

theorem cut_mass {anchor : ℕ} {P : Finset ℕ} {m L V : ℕ} {X : List ℕ} (C : (Ctx (anchor := anchor)) P m)
    (state : St P X [3] L) (hL : 5 ≤ L) (hV : L ≤ V) :
    let xs := (possibleRoots (anchor := anchor)) X L V
    let O := (opens (anchor := anchor)) X
    let w := anchorCut xs V
    let w3 := threeCut xs O V
    let w2 := twoCut xs O V
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
      (∏ c ∈ O.toFinset, pathWeight (w c)) * pathWeight w3 ^ ledgerLeft X *
      (((w2 : ℚ)+1)/((w2 : ℚ)-3)) := by
  dsimp only
  have hps : ∀ p ∈ (possibleRoots (anchor := anchor)) X L V, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have h5 : ∀ f, 5 ≤ firstAt V f ((possibleRoots (anchor := anchor)) X L V) := fun f => first_ge (hL.trans hV) hps
  apply (root_weight_envelope (anchor := anchor)) C state _ _ _ (fun c _ => (by decide : 2 ≤ 5).trans (h5 _))
    ((by decide : 2 ≤ 5).trans (h5 _)) (h5 _)
  · intro q hq hx hsrc c _ hd
    exact (first_bound_of_root (anchor := anchor)) C state hq hx hsrc (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
  · intro q hq hx h3 hd
    have hsrc : fromPrefix X q := fun c hc hc2 hc3 hdiv => (hc3 (h3 c hc hc2 hdiv)).elim
    apply (first_bound_of_root (anchor := anchor)) C state hq hx hsrc
    simp [(closed_filter (anchor := anchor)) C state h3, Nat.mod_eq_zero_of_dvd hd]
  · intro q hq hx hpow
    obtain ⟨k,hk⟩ := hpow
    have hno : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ q+1 := by
      intro c hc hc2 hd
      rw [hk] at hd
      exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow hd))
    have hsrc : fromPrefix X q := fun c hc hc2 _ hd => (hno c hc hc2 hd).elim
    apply (first_bound_of_root (anchor := anchor)) C state hq hx hsrc
    have h3 : (q+1)%3 ≠ 0 := fun hz => hno 3 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero hz)
    simp [(closed_filter (anchor := anchor)) C state (fun c hc hc2 hd => (hno c hc hc2 hd).elim), h3]

theorem path_product : ∀ W : List ℕ, (∀ w ∈ W, 2 ≤ w) →
    (W.map pathWeight).prod = (succProd W : ℚ) / (precProd W : ℚ)
  | [], _ => by simp [succProd,precProd]
  | w :: ws, h => by
    have hw := h w List.mem_cons_self
    have hh := path_product ws (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hc : ((w-1 : ℕ) : ℚ) = (w : ℚ)-1 := Nat.cast_sub (by omega)
    simp only [List.map_cons, List.prod_cons, hh]
    simp only [succProd, precProd, List.map_cons, List.prod_cons, Nat.cast_mul, Nat.cast_add_one, hc, pathWeight]
    exact div_mul_div_comm ..

theorem sharp_kill {anchor : ℕ} {m L V : ℕ} {P : Finset ℕ} {X : List ℕ} (C : (Ctx (anchor := anchor)) P m)
    (state : St P X [3] L) (h : (sharpOk (anchor := anchor)) X L V = true) : False := by
  classical
  let xs := (possibleRoots (anchor := anchor)) X L V
  let O := (opens (anchor := anchor)) X
  let W := classWeights xs O V (ledgerLeft X)
  let t := twoCut xs O V
  change (decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*2188*succProd X*succProd W*(t+1))
    (2*2^256*2187*X.prod*precProd W*(t-3))) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at h
  obtain ⟨⟨hL,hV⟩,hnum⟩ := h
  have hps : ∀ p ∈ xs, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have hcut : ∀ f, 5 ≤ firstAt V f xs := fun f => first_ge (hL.trans hV) hps
  have ht : 5 ≤ t := hcut _
  have hW : ∀ w ∈ W, 2 ≤ w := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
      exact (by decide : 2 ≤ 5).trans (hcut _)
    · have he := List.eq_of_mem_replicate h
      subst w
      exact (by decide : 2 ≤ 5).trans (hcut _)
  have hWD : 0 < precProd W := by
    apply List.prod_pos
    intro d hd
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
    have := hW w hw
    omega
  have hWprod : (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) *
      pathWeight (threeCut xs O V) ^ ledgerLeft X = (succProd W : ℚ)/(precProd W : ℚ) := by
    rw [← path_product W hW]
    have hO : O.Nodup := state.2.1.filter _
    rw [List.prod_toFinset _ hO]
    simp [W, classWeights, List.map_append, List.map_map, Function.comp_def]
  have hmass := (cut_mass (anchor := anchor)) C state hL hV
  change ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ)) ≤
    (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) * pathWeight (threeCut xs O V) ^ ledgerLeft X *
    (((t : ℚ)+1)/((t : ℚ)-3)) at hmass
  rw [hWprod] at hmass
  have hXP : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (state.1 x hx)).1.pos
  have hden : 0 < X.prod := List.prod_pos hXP
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext p
    rw [Finset.mem_filter,List.mem_toFinset]
    exact ⟨fun hh => hh.2, fun hh => ⟨state.1 p hh,hh⟩⟩
  have hprod := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1+1/(p:ℚ))
  rw [hfil, List.prod_toFinset _ state.2.1, weight_list X hXP] at hprod
  have hbal := (balance_q (anchor := anchor)) C
  rw [← hprod] at hbal
  have hm : 1+1/(2:ℚ)^m ≤ 1+1/2^256 := add_le_add_right
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)) _
  have hfin : (1+1/(2:ℚ)^256)*(2188/2187)*(succProd X/X.prod)*
    ((succProd W : ℚ)/precProd W)*(((t:ℚ)+1)/((t:ℚ)-3)) < 2 := by
    have hD : (0:ℚ) < X.prod := by exact_mod_cast hden
    have hE : (0:ℚ) < precProd W := by exact_mod_cast hWD
    have hT : (0:ℚ) < (t:ℚ)-3 := by
      have h5 : (5:ℚ) ≤ t := by exact_mod_cast ht
      linarith
    have hh := (Nat.cast_lt (α := ℚ)).mpr hnum
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub (by omega : 3 ≤ t)] at hh
    field_simp at ⊢
    have pow257 : (2:ℚ)^257 = 231584178474632390847141970017375815706539969331281128078915168015826259279872 := by rw [show (257:ℕ) = 256+1 by decide, pow_succ]; norm_num
    norm_num at hh ⊢
    rw [pow257]
    norm_num
    exact hh
  have hright : (1+1/(2:ℚ)^m)*(2188/2187)*
      ((succProd X:ℚ)/X.prod * ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ))) ≤
      (1+1/(2:ℚ)^256)*(2188/2187)*((succProd X:ℚ)/X.prod)*((succProd W:ℚ)/precProd W)*(((t:ℚ)+1)/((t:ℚ)-3)) := by
    calc
      _ ≤ (1+1/(2:ℚ)^256)*(2188/2187)*((succProd X:ℚ)/X.prod *
          (((succProd W:ℚ)/precProd W)*(((t:ℚ)+1)/((t:ℚ)-3)))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hm (by norm_num))
          (mul_le_mul_of_nonneg_left hmass (by positivity)) _ (by positivity)
        apply mul_nonneg (by positivity)
        exact Finset.prod_nonneg fun p _ => by positivity
      _ = _ := by ring
  linarith

theorem sharpSound {anchor : ℕ} {m : ℕ} {P : Finset ℕ} (C : (Ctx (anchor := anchor)) P m)
    (holes : List (List ℕ × ℕ)) (hh : ∀ X N, (X,N) ∈ holes → St P X [3] N → False) :
    ∀ f X N cert, (sharpCheck (anchor := anchor)) holes f X N cert = true → St P X [3] N → False := by
  classical
  intro f
  induction f with
  | zero => intro X N cert hv; simp [sharpCheck] at hv
  | succ f ih =>
    intro X N cert hv hs
    cases cert with
    | cut =>
      obtain ⟨⟨A,B⟩, hb, eq⟩ := List.any_eq_true.mp hv
      simp only [Bool.and_eq_true, beq_iff_eq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact hh _ _ hb hs
    | node U V branches =>
      unfold sharpCheck at hv
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
      obtain ⟨hlow, he | ⟨hcover,hchild⟩⟩ := hv
      · subst U
        exact (sharp_kill (anchor := anchor)) C hs hlow
      by_cases existsMissing : ∃ p, p ∈ P ∧ p ∉ X ∧ p < U
      · let p := Nat.find existsMissing
        obtain ⟨hpP, hpX, hpU⟩ := Nat.find_spec existsMissing
        have hpN : N ≤ p := by
          by_contra! h
          exact hpX (hs.2.2.2 p hpP h)
        have prior : ∀ q ∈ P, q < p → q ∈ X := by
          intro q hq hlt
          by_contra hqx
          exact Nat.find_min existsMissing hlt ⟨hq, hqx, by omega⟩
        have stp : St P X [3] p := ⟨hs.1, hs.2.1, hs.2.2.1, prior⟩
        have hlist := (leastCandidate (anchor := anchor)) C stp hpP hpX hpN hpU
        have hcovered := List.all_eq_true.mp hcover _ hlist
        rw [(skip_false (anchor := anchor)) C hs hpP hpX (fun q hq => (List.mem_filter.mp hq).1), Bool.false_or] at hcovered
        obtain ⟨⟨q,t⟩, hb, hq⟩ := List.any_eq_true.mp hcovered
        simp only [beq_iff_eq] at hq
        subst q
        have hnext := incl stp hpP hpX
        refine ih _ _ _ (List.all_eq_true.mp hchild _ hb) ⟨hnext.1, hnext.2.1, hnext.2.2.1, ?_⟩
        intro q hq hlt
        by_cases he : q = p
        · simp [he]
        · exact List.mem_cons_of_mem _ (prior q hq (by omega))
      · apply sharp_kill (anchor := anchor) (X := X) (L := U) C _ hlow
        refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
        intro q hq hlt
        by_contra hqx
        exact existsMissing ⟨q,hq,hqx,hlt⟩
end SevenFixed

end

section

/- Exponent-seven initial configurations adapted from @nocluetoday PR #52334,
head 437342f54bc5f1b4e2771b7175215298c7bbe742; ancestor proofs credited there.
No concrete certificate or final target theorem is included. -/

namespace SevenFixed
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)
set_option maxHeartbeats 1500000 in
theorem initial1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 7) (hm : 256 ≤ padicValNat 2 n)
    (hbig : padicValNat 2 n % (2*2) = 2) :
    ∃ P, Ctx (anchor := 5) P (padicValNat 2 n) ∧ St P [5, 23, 137, 547] [3] 3 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P
  generalize padicValNat 2 n = m at E hm hbig ⊢

  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have h547d : 547 ∣ 1+3 ^ 7 := by decide
  have h547 := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) h547d
  have h137 := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 h547 (by decide)
  have h23 := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 h137 (by decide)
  have hseedDiv : 5 ∣ 2^m+1 :=
    (by decide : 5 ∣ 2^2+1).trans
      (SevenInitialBudget.two_pow_add_one_dvd_of_odd_mul hbig)
  have h5 := S2 5 (by norm_num) (by norm_num) (hn3 (by norm_num)) hseedDiv
  have hled : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1) := fun hd =>
    SevenInitialBudget.budget_kernel3 hP h3P E
      (Finset.Subset.rfl) (hd.mul_left _)
  have C : Ctx (anchor := 5) P m :=
    { hP := hP
      E := by norm_num at E ⊢; exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc61 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) h547d
      led := hled
      hseed := S4 5 (by norm_num) (by norm_num) (hn3 (by norm_num)) hseedDiv
      hm := hm }
  refine ⟨P, C, fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp3 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · simp only [List.mem_singleton] at hy
    exact hy ▸ h3P
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

set_option maxHeartbeats 1500000 in
theorem initial2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 7) (hm : 256 ≤ padicValNat 2 n)
    (hbig : padicValNat 2 n % (2*4) = 4) :
    ∃ P, Ctx (anchor := 17) P (padicValNat 2 n) ∧ St P [17, 23, 137, 547] [3] 3 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P
  generalize padicValNat 2 n = m at E hm hbig ⊢

  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have h547d : 547 ∣ 1+3 ^ 7 := by decide
  have h547 := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) h547d
  have h137 := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 h547 (by decide)
  have h23 := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 h137 (by decide)
  have hseedDiv : 17 ∣ 2^m+1 :=
    (by decide : 17 ∣ 2^4+1).trans
      (SevenInitialBudget.two_pow_add_one_dvd_of_odd_mul hbig)
  have h17 := S2 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) hseedDiv
  have hled : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1) := fun hd =>
    SevenInitialBudget.budget_kernel3 hP h3P E
      (Finset.Subset.rfl) (hd.mul_left _)
  have C : Ctx (anchor := 17) P m :=
    { hP := hP
      E := by norm_num at E ⊢; exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc61 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) h547d
      led := hled
      hseed := S4 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) hseedDiv
      hm := hm }
  refine ⟨P, C, fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp3 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · simp only [List.mem_singleton] at hy
    exact hy ▸ h3P
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

set_option maxHeartbeats 1500000 in
theorem initial3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 7) (hm : 256 ≤ padicValNat 2 n)
    (hbig : padicValNat 2 n % (2*8) = 8) :
    ∃ P, Ctx (anchor := 257) P (padicValNat 2 n) ∧ St P [11, 43, 257, 23, 137, 547] [3] 3 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P
  generalize padicValNat 2 n = m at E hm hbig ⊢

  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have h547d : 547 ∣ 1+3 ^ 7 := by decide
  have h547 := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) h547d
  have h137 := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 h547 (by decide)
  have h23 := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 h137 (by decide)
  have hseedDiv : 257 ∣ 2^m+1 :=
    (by decide : 257 ∣ 2^8+1).trans
      (SevenInitialBudget.two_pow_add_one_dvd_of_odd_mul hbig)
  have h257 := S2 257 (by norm_num) (by norm_num) (hn3 (by norm_num)) hseedDiv
  have h43 := S1 43 (by norm_num) (by norm_num) (hn3 (by norm_num)) 257 h257 (by decide)
  have h11 := S1 11 (by norm_num) (by norm_num) (hn3 (by norm_num)) 43 h43 (by decide)
  have hled : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1) := fun hd =>
    SevenInitialBudget.budget_kernel3 hP h3P E
      (Finset.Subset.rfl) (hd.mul_left _)
  have C : Ctx (anchor := 257) P m :=
    { hP := hP
      E := by norm_num at E ⊢; exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc61 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) h547d
      led := hled
      hseed := S4 257 (by norm_num) (by norm_num) (hn3 (by norm_num)) hseedDiv
      hm := hm }
  refine ⟨P, C, fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp3 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · simp only [List.mem_singleton] at hy
    exact hy ▸ h3P
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end SevenFixed

end

section
/- Arithmetic partition of the exact exponent-seven target hypotheses. -/
namespace MathFleet.W43
theorem binary_partition (a : ℕ)
    (hs : ∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → a % (2*d) ≠ d)
    (hf : ∀ d ∈ ({512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288} : Finset ℕ), a % (2*d) ≠ d) :
    a % 2 = 1 ∨ a % 4 = 2 ∨ a % 8 = 4 ∨ a % 16 = 8 ∨ 1048576 ∣ a := by
  by_cases h1 : a % 2 = 1
  · exact Or.inl h1
  apply Or.inr
  by_cases h2 : a % 4 = 2
  · exact Or.inl h2
  apply Or.inr
  by_cases h3 : a % 8 = 4
  · exact Or.inl h3
  apply Or.inr
  by_cases h4 : a % 16 = 8
  · exact Or.inl h4
  apply Or.inr
  have h16 : 16 ∣ a := by omega
  have e16 := hs 16 (by decide) (by decide) (by decide)
  have h32 : 32 ∣ a := by
    clear * - h16 e16
    omega
  have e32 := hs 32 (by decide) (by decide) (by decide)
  have h64 : 64 ∣ a := by
    clear * - h32 e32
    omega
  have e64 := hs 64 (by decide) (by decide) (by decide)
  have h128 : 128 ∣ a := by
    clear * - h64 e64
    omega
  have e128 := hs 128 (by decide) (by decide) (by decide)
  have h256 : 256 ∣ a := by
    clear * - h128 e128
    omega
  have e256 := hs 256 (by decide) (by decide) (by decide)
  have h512 : 512 ∣ a := by
    clear * - h256 e256
    omega
  have e512 := hf 512 (by decide)
  have h1024 : 1024 ∣ a := by
    clear * - h512 e512
    omega
  have e1024 := hf 1024 (by decide)
  have h2048 : 2048 ∣ a := by
    clear * - h1024 e1024
    omega
  have e2048 := hf 2048 (by decide)
  have h4096 : 4096 ∣ a := by
    clear * - h2048 e2048
    omega
  have e4096 := hf 4096 (by decide)
  have h8192 : 8192 ∣ a := by
    clear * - h4096 e4096
    omega
  have e8192 := hf 8192 (by decide)
  have h16384 : 16384 ∣ a := by
    clear * - h8192 e8192
    omega
  have e16384 := hf 16384 (by decide)
  have h32768 : 32768 ∣ a := by
    clear * - h16384 e16384
    omega
  have e32768 := hf 32768 (by decide)
  have h65536 : 65536 ∣ a := by
    clear * - h32768 e32768
    omega
  have e65536 := hf 65536 (by decide)
  have h131072 : 131072 ∣ a := by
    clear * - h65536 e65536
    omega
  have e131072 := hf 131072 (by decide)
  have h262144 : 262144 ∣ a := by
    clear * - h131072 e131072
    omega
  have e262144 := hf 262144 (by decide)
  have h524288 : 524288 ∣ a := by
    clear * - h262144 e262144
    omega
  have e524288 := hf 524288 (by decide)
  have h1048576 : 1048576 ∣ a := by
    clear * - h524288 e524288
    omega
  exact h1048576
end MathFleet.W43
end

section

/-
A sharper path potential at primes congruent to two modulo three.
The ordinary prime-successor edge bound doubles; its first possible prime
parent is at least four times the child minus one in this residue class.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

namespace SevenModThreePotential

def baseWeight (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

def threeWeight (q : ℕ) : ℚ := 2 * ((q : ℚ) + 1) / (2 * (q : ℚ) - 1)

def weight (q : ℕ) : ℚ := if q % 3 = 2 then threeWeight q else baseWeight q

theorem threeWeight_one {q : ℕ} (hq : 2 ≤ q) : 1 ≤ threeWeight q := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  unfold threeWeight
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem one_add_le_threeWeight {q : ℕ} (hq : 2 ≤ q) :
    1 + 1 / (q : ℚ) ≤ threeWeight q := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have he : 1 + 1 / (q : ℚ) = ((q : ℚ) + 1) / q := by field_simp
  rw [he]
  unfold threeWeight
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem threeWeight_le_baseWeight {q : ℕ} (hq : 2 ≤ q) :
    threeWeight q ≤ baseWeight q := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  unfold threeWeight baseWeight
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem threeWeight_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    threeWeight b ≤ threeWeight a := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  unfold threeWeight
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem four_mul_le_of_mod_three {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hmod : c % 3 = 2) (hd : c ∣ p + 1) :
    4 * c ≤ p + 1 := by
  have htwo : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with he | ho
    · exact (hp2 he).elim
    · omega
  have hcop : Nat.Coprime 2 c :=
    (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  have hdiv : 2 * c ∣ p + 1 := hcop.mul_dvd_of_dvd_of_dvd htwo hd
  have hc5 : 5 ≤ c := by
    have := hc.two_le
    omega
  have htwo_le := two_mul_le hc hc2 hp hp2 hd
  have hp3 : p ≠ 3 := by omega
  obtain ⟨k, hk⟩ := hdiv
  have hk0 : 0 < k := by
    by_contra hn
    have he : k = 0 := by omega
    simp [he] at hk
  have hk1 : k ≠ 1 := by
    intro he
    have heq : p + 1 = 2 * c := by simpa [he] using hk
    have hthree : 3 ∣ p := by omega
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hthree).symm
  have hk2 : 2 ≤ k := by omega
  calc
    4 * c = (2 * c) * 2 := by omega
    _ ≤ (2 * c) * k := Nat.mul_le_mul_left _ hk2
    _ = p + 1 := hk.symm

theorem threeWeight_step {c p : ℕ} (hc : 2 ≤ c) (hpc : 4 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * baseWeight p ≤ threeWeight c := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hpc' : 4 * (c : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast hpc
  have hden : 0 < (p : ℚ) - 1 := by linarith
  have hc0 : 0 < (c : ℚ) := by linarith
  have he : 1 + 1 / (c : ℚ) = ((c : ℚ) + 1) / c := by field_simp
  unfold baseWeight threeWeight
  rw [he, div_mul_div_comm,
    div_le_div_iff₀ (mul_pos hc0 hden) (by linarith)]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)
    (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 4 * c)]

theorem weight_bounds {q : ℕ} (hq : 2 ≤ q) :
    1 + 1 / (q : ℚ) ≤ weight q ∧ weight q ≤ baseWeight q := by
  unfold weight
  split_ifs
  · exact ⟨one_add_le_threeWeight hq, threeWeight_le_baseWeight hq⟩
  · exact ⟨one_add_le_B hq, le_rfl⟩

theorem weight_one {q : ℕ} (hq : 2 ≤ q) : 1 ≤ weight q := by
  have hnn : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
  linarith [(weight_bounds hq).1]

theorem weight_step {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) :
    (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
  have hnn : (0 : ℚ) ≤ 1 + 1 / (c : ℚ) := by positivity
  refine (mul_le_mul_of_nonneg_left (weight_bounds hp.two_le).2 hnn).trans ?_
  unfold weight
  split_ifs with hmod
  · exact threeWeight_step hc.two_le (four_mul_le_of_mod_three hc hc2 hp hp2 hmod hd)
  · exact B_step hc.two_le (two_mul_le hc hc2 hp hp2 hd)

theorem weight_eq_three_of_dvd {q : ℕ} (h : 3 ∣ q + 1) :
    weight q = threeWeight q := by
  have hmod : q % 3 = 2 := by omega
  simp only [weight, hmod, if_true]

end SevenModThreePotential
end

section

/-
A finite-product estimate for reserving one successor factor of three.
This is the algebraic component of the exponent-seven certificate tail.
-/

open scoped BigOperators

namespace SevenReservedTail

theorem prod_le_pow_card {α : Type*} (S : Finset α) (f : α → ℚ) (b : ℚ)
    (hnonneg : ∀ x ∈ S, 0 ≤ f x) (hbound : ∀ x ∈ S, f x ≤ b) :
    ∏ x ∈ S, f x ≤ b ^ S.card := by
  calc
    ∏ x ∈ S, f x ≤ ∏ _x ∈ S, b := Finset.prod_le_prod hnonneg hbound
    _ = b ^ S.card := Finset.prod_const _

/-- Either one capacity slot is absent, or one selected factor has the sharper bound. -/
theorem prod_le_reserved_pow {α : Type*} (S : Finset α) (f : α → ℚ)
    {b d : ℚ} {c : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hnonneg : ∀ x ∈ S, 0 ≤ f x) (hbound : ∀ x ∈ S, f x ≤ b)
    (hcase : S.card + 1 ≤ c ∨ ∃ r ∈ S, S.card ≤ c ∧ f r ≤ d) :
    ∏ x ∈ S, f x ≤ b ^ (c - 1) * d := by
  classical
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  rcases hcase with hsmall | ⟨r, hr, hcard, hspecial⟩
  · have hcard : S.card ≤ c - 1 := by omega
    calc
      ∏ x ∈ S, f x ≤ b ^ S.card := prod_le_pow_card S f b hnonneg hbound
      _ ≤ b ^ (c - 1) := pow_le_pow_right₀ hb hcard
      _ = b ^ (c - 1) * 1 := (mul_one _).symm
      _ ≤ b ^ (c - 1) * d := mul_le_mul_of_nonneg_left hd (pow_nonneg hb0 _)
  · have hcard' : (S.erase r).card ≤ c - 1 := by
      rw [Finset.card_erase_of_mem hr]
      exact Nat.sub_le_sub_right hcard 1
    have hrest : ∏ x ∈ S.erase r, f x ≤ b ^ (c - 1) :=
      (prod_le_pow_card (S.erase r) f b
        (fun x hx => hnonneg x (Finset.mem_of_mem_erase hx))
        (fun x hx => hbound x (Finset.mem_of_mem_erase hx))).trans
          (pow_le_pow_right₀ hb hcard')
    rw [← Finset.prod_erase_mul S f hr]
    exact mul_le_mul hrest hspecial (hnonneg r hr) (pow_nonneg hb0 _)

end SevenReservedTail

end

section

/-
Reserve one remaining successor factor of three when the known prefix has
no seed witness. The exact exponent-seven context either supplies a future
seed at least 2097153 or has one fewer available factor of three.
-/

open scoped BigOperators
open SevenHigh
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_nonneg B_anti)

namespace SevenReservedTail

theorem power_count_le_ledger (X : List ℕ) {k : ℕ}
    (hnot : ¬ 3 ^ 8 ∣ 3 ^ k * succProd X) :
    k ≤ ledgerLeft X := by
  unfold ledgerLeft ledgerLeftA
  by_contra hlt
  apply hnot
  split_ifs at hlt with h1 h2 h3 h4 h5 h6 h7
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h6))
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h7))
  · exact pow_mul_dvd (by clear * - hlt; omega : 8 ≤ _) (Dvd.intro _ rfl)

theorem selected_threes_dvd {P B : Finset ℕ} {X Y : List ℕ} {N : ℕ}
    (state : St P X Y N) (hBP : B ⊆ P) (hBX : ∀ q ∈ B, q ∉ X)
    (hthree : ∀ q ∈ B, 3 ∣ q + 1) :
    3 ^ B.card * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hp : 3 ^ B.card ∣ ∏ q ∈ B, (q + 1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hthree
  exact (Nat.mul_dvd_mul_right hp _).trans
    (prod_mul_dvd state.1 state.2.1 hBP hBX)

theorem three_card_le_ledger {P B : Finset ℕ} {m : ℕ} {X Y : List ℕ} {N : ℕ}
    (C : Ctx P m) (state : St P X Y N) (hBP : B ⊆ P)
    (hBX : ∀ q ∈ B, q ∉ X) (hthree : ∀ q ∈ B, 3 ∣ q + 1) :
    B.card ≤ ledgerLeft X := by
  apply power_count_le_ledger X
  intro hd
  exact C.led (hd.trans (selected_threes_dvd state hBP hBX hthree))

theorem three_card_succ_le_ledger {P B : Finset ℕ} {X Y : List ℕ} {N : ℕ}
    (state : St P X Y N) (hBP : B ⊆ P) (hBX : ∀ q ∈ B, q ∉ X)
    (hthree : ∀ q ∈ B, 3 ∣ q + 1)
    (hnot : ¬ 3 ^ 7 ∣ ∏ p ∈ P, (p + 1)) :
    B.card + 1 ≤ ledgerLeft X := by
  apply power_count_le_ledger X
  intro hd
  have hd' : 3 * 3 ^ 7 ∣ 3 * (3 ^ B.card * succProd X) := by
    simpa only [show (8 : ℕ) = 7 + 1 by rfl, pow_succ,
      Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hd
  have hcancel : 3 ^ 7 ∣ 3 ^ B.card * succProd X :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hd'
  exact hnot (hcancel.trans (selected_threes_dvd state hBP hBX hthree))

private theorem residue_one_forces_large {r M : ℕ}
    (hr : 2 ≤ r) (hmod : r % M = 1) : M + 1 ≤ r := by
  have hlt : M < r := by
    by_contra hn
    have hle : r ≤ M := Nat.le_of_not_gt hn
    rcases lt_or_eq_of_le hle with hsmall | heq
    · have hr1 : r = 1 := by simpa only [Nat.mod_eq_of_lt hsmall] using hmod
      exact (by decide : ¬ (2 : ℕ) ≤ 1) (hr1 ▸ hr)
    · have h01 : (0 : ℕ) = 1 := by simpa only [heq, Nat.mod_self] using hmod
      exact Nat.zero_ne_one h01
  exact Nat.succ_le_of_lt hlt

/-- A missing prefix seed reserves one capacity slot, or yields a distinguished large member. -/
theorem reserved_three_budget {P B : Finset ℕ} {m : ℕ} {X Y : List ℕ} {N : ℕ}
    (C : Ctx P m) (state : St P X Y N)
    (hnoSeed : (X.any fun p => p % 3 == 2 && p % 2097152 == 1) = false)
    (hBP : B ⊆ P) (hBX : ∀ q ∈ B, q ∉ X) (hthree : ∀ q ∈ B, 3 ∣ q + 1) :
    B.card + 1 ≤ ledgerLeft X ∨
      ∃ r ∈ B, r % 3 = 2 ∧ r % 2097152 = 1 ∧
        2097153 ≤ r ∧ B.card ≤ ledgerLeft X := by
  classical
  rcases C.root with ⟨r, hrP, hr3, hrmod⟩ | hnot
  · have hrX : r ∉ X := by
      intro hin
      have htrue : (X.any fun p => p % 3 == 2 && p % 2097152 == 1) = true :=
        List.any_eq_true.mpr ⟨r, hin, by rw [hr3, hrmod]; decide⟩
      rw [hnoSeed] at htrue
      cases htrue
    have hrdvd : 3 ∣ r + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hr3]
    by_cases hrB : r ∈ B
    · right
      have htwo := (C.hP r hrP).1.two_le
      exact ⟨r, hrB, hr3, hrmod, residue_one_forces_large htwo hrmod,
        three_card_le_ledger C state hBP hBX hthree⟩
    · left
      have hsub : insert r B ⊆ P := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hrP
        · exact hBP hq
      have hdis : ∀ q ∈ insert r B, q ∉ X := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hrX
        · exact hBX q hq
      have hdiv : ∀ q ∈ insert r B, 3 ∣ q + 1 := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hrdvd
        · exact hthree q hq
      have hc := three_card_le_ledger C state hsub hdis hdiv
      simpa only [Finset.card_insert_of_notMem hrB] using hc
  · exact Or.inl (three_card_succ_le_ledger state hBP hBX hthree hnot)

theorem reserved_path_product {P B : Finset ℕ} {m w3 : ℕ}
    {X Y : List ℕ} {N : ℕ} (C : Ctx P m) (state : St P X Y N)
    (hnoSeed : (X.any fun p => p % 3 == 2 && p % 2097152 == 1) = false)
    (hBP : B ⊆ P) (hBX : ∀ q ∈ B, q ∉ X) (hthree : ∀ q ∈ B, 3 ∣ q + 1)
    (hw3 : 2 ≤ w3) (hmin : ∀ q ∈ B, w3 ≤ q) :
    ∏ q ∈ B, pathWeight q ≤
      pathWeight w3 ^ (ledgerLeft X - 1) * pathWeight (max w3 2097153) := by
  refine prod_le_reserved_pow B pathWeight (pathWeight_one hw3)
    (pathWeight_one (hw3.trans (le_max_left _ _)))
    (fun q hq => B_nonneg (C.hP q (hBP hq)).1.pos)
    (fun q hq => B_anti hw3 (hmin q hq)) ?_
  rcases reserved_three_budget C state hnoSeed hBP hBX hthree with hc |
      ⟨r, hrB, _, _, hrlarge, hc⟩
  · exact Or.inl hc
  · refine Or.inr ⟨r, hrB, hc, ?_⟩
    exact B_anti (hw3.trans (le_max_left _ _)) (max_le (hmin r hrB) hrlarge)

end SevenReservedTail

end

section

/-
A sharper bound for prime Mersenne roots. The finite-set induction follows
`tail_bound` in accepted reduction R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1,
immutable upstream base 7513dc620b7c12c4237e7809dc2369311ee17733.
The new hypothesis requires successive roots to grow by at least 4q+3.
-/

open scoped BigOperators
namespace SevenMersenneTail

theorem mersenne_exponent_odd {q k : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    (hk : q + 1 = 2 ^ k) : k % 2 = 1 := by
  by_contra hodd
  have heven : k % 2 = 0 := by omega
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero heven
  have hp : 2 ^ k % 3 = 1 := by
    rw [hj, pow_mul, Nat.pow_mod]
    norm_num
  have hthree : 3 ∣ q := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← hk] at hp
    omega
  exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hthree).symm

theorem mersenne_gap {q q' k k' : ℕ}
    (hq : q.Prime) (hq' : q'.Prime) (hq3 : q ≠ 3) (hq3' : q' ≠ 3)
    (hk : q + 1 = 2 ^ k) (hk' : q' + 1 = 2 ^ k') (hlt : q < q') :
    4 * q + 3 ≤ q' := by
  have hodd := mersenne_exponent_odd hq hq3 hk
  have hodd' := mersenne_exponent_odd hq' hq3' hk'
  have hkk : k < k' := by
    by_contra hge
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k' ≤ k)
    omega
  have hgap : k + 2 ≤ k' := by omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hgap
  rw [pow_add] at hp
  norm_num at hp
  omega

theorem quadruple_tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * q + 3 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (3 * ((a : ℚ) + 1)) / (3 * (a : ℚ) - 5) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (4 * q + 3) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((3 * (((4 * q + 3 : ℕ) : ℚ) + 1)) / (3 * ((4 * q + 3 : ℕ) : ℚ) - 5)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ (3 * ((q : ℚ) + 1)) / (3 * (q : ℚ) - 5) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ (3 * ((a : ℚ) + 1)) / (3 * (a : ℚ) - 5) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

theorem mersenne_tail_bound (Q : Finset ℕ) (a : ℕ) (ha : 4 ≤ a)
    (hge : ∀ q ∈ Q, a ≤ q) (hprime : ∀ q ∈ Q, q.Prime)
    (hthree : ∀ q ∈ Q, q ≠ 3)
    (hpower : ∀ q ∈ Q, ∃ k, q + 1 = 2 ^ k) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (3 * ((a : ℚ) + 1)) / (3 * (a : ℚ) - 5) := by
  apply quadruple_tail_bound Q.card Q a rfl ha hge
  intro q hq q' hq' hlt
  obtain ⟨k, hk⟩ := hpower q hq
  obtain ⟨k', hk'⟩ := hpower q' hq'
  exact mersenne_gap (hprime q hq) (hprime q' hq')
    (hthree q hq) (hthree q' hq') hk hk' hlt


end SevenMersenneTail
end

section

/- A large binary seed cannot have a successor supported only on two and
three with three-exponent at most seven. This removes an entire extra
factor from the reserved three-bottom estimate. -/

namespace SevenSeedBudget

theorem smooth_seed_pow_impossible {r i j : ℕ} (hr : r.Prime)
    (hmod : r % 2097152 = 1) (heq : r + 1 = 2 ^ i * 3 ^ j)
    (hi : 1 ≤ i) (hj : j ≤ 7) : False := by
  have hr4 : r % 4 = 1 := by
    calc
      r % 4 = (r % 2097152) % 4 :=
        (Nat.mod_mod_of_dvd r (by decide : 4 ∣ 2097152)).symm
      _ = 1 := by rw [hmod]
  have hi1 : i = 1 := by
    by_contra hne
    have hi2 : 2 ≤ i := by clear * - hi hne; omega
    have hd : 4 ∣ r + 1 := by
      rw [heq]
      exact (pow_dvd_pow 2 hi2).mul_right _
    have hm := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, hr4] at hm
    norm_num at hm
  rw [hi1, pow_one] at heq
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) hj
  norm_num at hpow
  have hsmall : r < 2097152 := by clear * - heq hpow; omega
  rw [Nat.mod_eq_of_lt hsmall] at hmod
  have htwo := hr.two_le
  omega

end SevenSeedBudget

end

section

/-
Sharper high-binary exponent-seven search, using the mod-three path
potential. The base search and certificate traversal are adapted from
SevenHigh, which credits @nocluetoday's exponent-five PR #52334;
that source and its exponent-five scope are left unchanged.
-/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open SevenHigh SevenModThreePotential

namespace SevenHighStrong

def threeCapacity (X : List ℕ) : ℕ :=
  if X.any seedResidues then ledgerLeft X else ledgerLeft X - 1

def threeMass (X : List ℕ) (w : ℕ) : ℚ :=
  threeWeight w ^ threeCapacity X

theorem threeMass_nonneg (X : List ℕ) {w : ℕ} (hw : 2 ≤ w) :
    0 ≤ threeMass X w :=
  pow_nonneg (zero_le_one.trans (threeWeight_one hw)) _

theorem seed_not_three_bottom {P : Finset ℕ} {m r : ℕ}
    (C : Ctx P m) (hrP : r ∈ P) (hmod : r % 2097152 = 1)
    (honly : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ r + 1 → c = 3) : False := by
  obtain ⟨i, j, heq⟩ := two_pow_mul_pow_of_odd_primes_eq
    (Nat.succ_ne_zero r) honly
  change r + 1 = 2 ^ i * 3 ^ j at heq
  have hj : j ≤ 7 := by
    by_contra hlarge
    have h8 : 8 ≤ j := by clear * - hlarge; omega
    have hd : 3 ^ j ∣ r + 1 := by
      rw [heq]
      exact dvd_mul_left _ _
    exact C.led (((pow_dvd_pow 3 h8).trans hd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hrP))
  have hrOdd : r % 2 = 1 := by
    rcases (C.hP r hrP).1.eq_two_or_odd with htwo | hodd
    · exact ((C.hP r hrP).2 htwo).elim
    · exact hodd
  have hi : 1 ≤ i := by
    by_contra hsmall
    have hi0 : i = 0 := by clear * - hsmall; omega
    rw [hi0, pow_zero, one_mul] at heq
    have hd : 2 ∣ r + 1 := by clear * - hrOdd; omega
    rw [heq] at hd
    have hbad : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow hd
    norm_num at hbad
  exact SevenSeedBudget.smooth_seed_pow_impossible (C.hP r hrP).1 hmod heq hi hj

set_option maxHeartbeats 2000000 in

theorem root_weight_envelope {P : Finset ℕ} {m N : ℕ} {X : List ℕ}
    (C : Ctx P m) (state : St P X [3] N) (w : ℕ → ℕ) (w3 w2 : ℕ)
    (hw : ∀ c ∈ (opens) X, 2 ≤ w c) (hw3 : 2 ≤ w3) (hw2 : 5 ≤ w2)
    (ha : ∀ q ∈ P, q ∉ X → fromPrefix X q → ∀ c ∈ (opens) X, c ∣ q+1 → w c ≤ q)
    (hb : ∀ q ∈ P, q ∉ X → (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c = 3) → 3 ∣ q+1 → w3 ≤ q)
    (hd : ∀ q ∈ P, q ∉ X → (∃ k : ℕ, q+1 = 2^k) → w2 ≤ q) :
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
    (∏ c ∈ ((opens) X).toFinset, pathWeight (w c)) * threeMass X w3 *
    (3 * ((w2 : ℚ)+1) / (3 * (w2 : ℚ)-5)) := by
  classical
  have hstate := state
  obtain ⟨hXP,hXn,-,hcl⟩ := state
  obtain ⟨g,hg⟩ := preferred_child X
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g weight (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => (weight_bounds (C.hP q (hQP q hq)).1.two_le).1)
    (fun q hq hgq => by
      obtain ⟨hc, hc2, -, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact weight_step hc hc2 (C.hP q (hQP q hq)).1 (C.hP q (hQP q hq)).2 (hg q).1)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ (opens) X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine (mem_opens) hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hSource : ∀ q ∈ R, fromPrefix X q := by
    intro q hq
    apply (hg q).2.2.2
    by_cases hh : g q = 1
    · exact Or.inl hh
    · exact Or.inr (List.mem_filter.mp (hA q hq hh)).1
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ weight q := fun q hq => zero_le_one.trans (weight_one (C.hP q (hRP q hq)).1.two_le)
  let A := R.filter (fun q => g q ≠ 1)
  have hsub : A.image g ⊆ ((opens) X).toFinset := by
    intro c hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hq',hg'⟩ := Finset.mem_filter.mp hq
    exact List.mem_toFinset.mpr (hA q hq' hg')
  have hinj : Set.InjOn g ↑A := by
    intro q hq q' hq' he
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
    obtain ⟨hc,hc2,hcz,-,-⟩ := hgp q (hRP q hqR) h1
    exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hprodA : ∏ q ∈ A, weight q ≤ ∏ c ∈ ((opens) X).toFinset, pathWeight (w c) := by
    calc
      _ ≤ ∏ q ∈ A, pathWeight (w (g q)) := by
        apply Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
        intro q hq
        obtain ⟨hqR,hgq⟩ := Finset.mem_filter.mp hq
        have hc := hA q hqR hgq
        exact (weight_bounds (C.hP q (hRP q hqR)).1.two_le).2.trans
          (B_anti (hw _ hc) (ha q (hRP q hqR) (hQX q (hRQ q hqR)) (hSource q hqR) _ hc (hg q).1))
      _ = ∏ c ∈ A.image g, pathWeight (w c) := (Finset.prod_image (f := fun c => pathWeight (w c)) hinj).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun c hc => (zero_le_one.trans (pathWeight_one (hw c (List.mem_toFinset.mp (hsub hc))))))
        (fun c hc _ => pathWeight_one (hw c (List.mem_toFinset.mp hc)))
  have hledB : ¬ 3 ^ 8 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5 h6 h7
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h6))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h7))
    · exact pow_mul_dvd (by clear * - hlt; omega : 8 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC_base : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (3 * ((w2 : ℚ) + 1)) / (3 * (w2 : ℚ) - 5) := by
    apply SevenMersenneTail.mersenne_tail_bound _ w2 (by clear * - hw2; omega)
    · intro q hq
      have hR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      exact hd q (hRP q hR) (hQX q (hRQ q hR)) (hpow q hq)
    · intro q hq
      exact (C.hP q (hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)).1
    · intro q hq he
      apply hstate.2.2.1 3 (by simp)
      simpa only [he] using hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact hpow
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      weight q ≤ (3 * ((w2 : ℚ) + 1)) / (3 * (w2 : ℚ) - 5) := by
    refine (Finset.prod_le_prod (fun q hq =>
      hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) ?_).trans hprodC_base
    intro q hq
    exact (weight_bounds (C.hP q (hRP q
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)).1.two_le).2
  let B := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q+1)
  have hBP : B ⊆ P := fun q hq =>
    hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hBX : ∀ q ∈ B, q ∉ X := fun q hq =>
    hQX q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hthreeB : ∀ q ∈ B, 3 ∣ q + 1 := fun q hq => (Finset.mem_filter.mp hq).2
  have hminB : ∀ q ∈ B, w3 ≤ q := by
    intro q hq
    obtain ⟨ha', h3⟩ := Finset.mem_filter.mp hq
    obtain ⟨hR, hgq⟩ := Finset.mem_filter.mp ha'
    exact hb q (hRP q hR) (hQX q (hRQ q hR))
      (fun c hc hc2 hdiv => Finset.mem_singleton.mp
        ((hg q).2.1 (not_not.mp hgq) c hc hc2 hdiv)) h3
  have hweightB : ∀ q ∈ B, weight q ≤ threeWeight w3 := by
    intro q hq
    rw [weight_eq_three_of_dvd (hthreeB q hq)]
    exact threeWeight_anti hw3 (hminB q hq)
  have hnonnegB : ∀ q ∈ B, 0 ≤ weight q := fun q hq =>
    zero_le_one.trans (weight_one (C.hP q (hBP hq)).1.two_le)
  have hprodB : ∏ q ∈ B, weight q ≤ threeMass X w3 := by
    cases hs : X.any seedResidues with
    | true =>
      have hpow := (SevenReservedTail.prod_le_pow_card B weight (threeWeight w3)
        hnonnegB hweightB).trans (pow_le_pow_right₀ (threeWeight_one hw3) hcardB)
      simpa [threeMass, threeCapacity, hs] using hpow
    | false =>
      have hcase := SevenReservedTail.reserved_three_budget C hstate
        (by change X.any SevenHigh.seedResidues = false; exact hs) hBP hBX hthreeB
      have hsmall : B.card + 1 ≤ ledgerLeft X := by
        rcases hcase with hc | ⟨r, hrB, _, hrmod, _, _⟩
        · exact hc
        · exact (seed_not_three_bottom C (hBP hrB) hrmod (by
            intro c hc hc2 hdiv
            have hg1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hrB).1).2
            exact Finset.mem_singleton.mp
              ((hg r).2.1 (not_not.mp hg1) c hc hc2 hdiv))).elim
      have hcard : B.card ≤ ledgerLeft X - 1 := by clear * - hsmall; omega
      have hbound := (SevenReservedTail.prod_le_pow_card B weight (threeWeight w3)
        hnonnegB hweightB).trans (pow_le_pow_right₀ (threeWeight_one hw3) hcard)
      simpa [threeMass, threeCapacity, hs] using hbound
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    weight
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    weight
  apply hpath.trans
  rw [← hsplit1, ← hsplit2, ← mul_assoc]
  have ha0 : 0 ≤ ∏ c ∈ ((opens) X).toFinset, pathWeight (w c) :=
    Finset.prod_nonneg fun c hc => zero_le_one.trans (pathWeight_one (hw c (List.mem_toFinset.mp hc)))
  have hb0 : 0 ≤ threeMass X w3 := threeMass_nonneg X hw3
  exact mul_le_mul (mul_le_mul hprodA hprodB
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) ha0) hprodC
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) (mul_nonneg ha0 hb0)

theorem cut_mass {P : Finset ℕ} {m L V : ℕ} {X : List ℕ} (C : (Ctx) P m)
    (state : St P X [3] L) (hL : 5 ≤ L) (hV : L ≤ V) :
    let xs := (possibleRoots) X L V
    let O := (opens) X
    let w := anchorCut xs V
    let w3 := threeCut xs O V
    let w2 := twoCut xs O V
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
      (∏ c ∈ O.toFinset, pathWeight (w c)) * threeMass X w3 *
      (3 * ((w2 : ℚ)+1) / (3 * (w2 : ℚ)-5)) := by
  dsimp only
  have hps : ∀ p ∈ (possibleRoots) X L V, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have h5 : ∀ f, 5 ≤ firstAt V f ((possibleRoots) X L V) := fun f => first_ge (hL.trans hV) hps
  apply (root_weight_envelope) C state _ _ _ (fun c _ => (by decide : 2 ≤ 5).trans (h5 _))
    ((by decide : 2 ≤ 5).trans (h5 _)) (h5 _)
  · intro q hq hx hsrc c _ hd
    exact (first_bound_of_root) C state hq hx hsrc (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
  · intro q hq hx h3 hd
    have hsrc : fromPrefix X q := fun c hc hc2 hc3 hdiv => (hc3 (h3 c hc hc2 hdiv)).elim
    apply (first_bound_of_root) C state hq hx hsrc
    simp [(closed_filter) C state h3, Nat.mod_eq_zero_of_dvd hd]
  · intro q hq hx hpow
    obtain ⟨k,hk⟩ := hpow
    have hno : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ q+1 := by
      intro c hc hc2 hd
      rw [hk] at hd
      exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow hd))
    have hsrc : fromPrefix X q := fun c hc hc2 _ hd => (hno c hc hc2 hd).elim
    apply (first_bound_of_root) C state hq hx hsrc
    have h3 : (q+1)%3 ≠ 0 := fun hz => hno 3 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero hz)
    simp [(closed_filter) C state (fun c hc hc2 hd => (hno c hc hc2 hd).elim), h3]

def classNumerator (X xs O : List ℕ) (V : ℕ) : ℕ :=
  succProd (O.map (anchorCut xs V)) *
    (2 * (threeCut xs O V + 1)) ^ threeCapacity X

def classDenominator (X xs O : List ℕ) (V : ℕ) : ℕ :=
  precProd (O.map (anchorCut xs V)) *
    (2 * threeCut xs O V - 1) ^ threeCapacity X

def sharpOk (X : List ℕ) (L V : ℕ) : Bool :=
  let xs := (possibleRoots) X L V
  let O := (opens) X
  let A := classNumerator X xs O V
  let D := classDenominator X xs O V
  let t := twoCut xs O V
  decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*2188*succProd X*A*(3*(t+1)))
    (2*2^256*2187*X.prod*D*(3*t-5))

theorem sharp_kill {m L V : ℕ} {P : Finset ℕ} {X : List ℕ} (C : (Ctx) P m)
    (state : St P X [3] L) (h : (sharpOk) X L V = true) : False := by
  classical
  let xs := (possibleRoots) X L V
  let O := (opens) X
  let W := O.map (anchorCut xs V)
  let A := classNumerator X xs O V
  let D := classDenominator X xs O V
  let t := twoCut xs O V
  change (decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*2188*succProd X*A*(3*(t+1)))
    (2*2^256*2187*X.prod*D*(3*t-5))) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at h
  obtain ⟨⟨hL,hV⟩,hnum⟩ := h
  have hps : ∀ p ∈ xs, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have hcut : ∀ f, 5 ≤ firstAt V f xs := fun f => first_ge (hL.trans hV) hps
  have ht : 5 ≤ t := hcut _
  have hW : ∀ w ∈ W, 2 ≤ w := by
    intro w hw
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hw
    exact (by decide : 2 ≤ 5).trans (hcut _)
  have hWden : 0 < precProd W := by
    apply List.prod_pos
    intro d hd
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
    have := hW w hw
    omega
  have hthree : 5 ≤ threeCut xs O V := hcut _
  have hthreeDen : 0 < 2 * threeCut xs O V - 1 := by omega
  have hWD : 0 < D := by
    change 0 < precProd W * (2 * threeCut xs O V - 1) ^ threeCapacity X
    exact Nat.mul_pos hWden (pow_pos hthreeDen _)
  have hWprod : (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) *
      threeMass X (threeCut xs O V) = (A : ℚ)/(D : ℚ) := by
    have hO : O.Nodup := state.2.1.filter _
    have hanchor : (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) =
        (succProd W : ℚ) / (precProd W : ℚ) := by
      rw [← path_product W hW, List.prod_toFinset _ hO]
      simp only [W, List.map_map, Function.comp_def]
    rw [hanchor, threeMass]
    unfold threeWeight
    rw [div_pow, div_mul_div_comm]
    dsimp only [A, D, classNumerator, classDenominator]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add_one,
      Nat.cast_sub (by clear * - hthree; omega : 1 ≤ 2 * threeCut xs O V),
      Nat.cast_zero, zero_add, W]
  have hmass := (cut_mass) C state hL hV
  change ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ)) ≤
    (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) * threeMass X (threeCut xs O V) *
    (3 * ((t : ℚ)+1) / (3 * (t : ℚ)-5)) at hmass
  rw [hWprod] at hmass
  have hXP : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (state.1 x hx)).1.pos
  have hden : 0 < X.prod := List.prod_pos hXP
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext p
    rw [Finset.mem_filter,List.mem_toFinset]
    exact ⟨fun hh => hh.2, fun hh => ⟨state.1 p hh,hh⟩⟩
  have hprod := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1+1/(p:ℚ))
  rw [hfil, List.prod_toFinset _ state.2.1, weight_list X hXP] at hprod
  have hbal := (balance_q) C
  rw [← hprod] at hbal
  have hm : 1+1/(2:ℚ)^m ≤ 1+1/2^256 := add_le_add_right
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)) _
  have hfin : (1+1/(2:ℚ)^256)*(2188/2187)*(succProd X/X.prod)*
    ((A : ℚ)/D)*(3 * ((t : ℚ)+1) / (3 * (t : ℚ)-5)) < 2 := by
    have hD : (0:ℚ) < X.prod := by exact_mod_cast hden
    have hE : (0:ℚ) < D := by exact_mod_cast hWD
    have hT : (0:ℚ) < 3*(t:ℚ)-5 := by
      have h5 : (5:ℚ) ≤ t := by exact_mod_cast ht
      linarith
    have hh := (Nat.cast_lt (α := ℚ)).mpr hnum
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub (by clear * - ht; omega : 5 ≤ 3*t)] at hh
    field_simp at ⊢
    have pow257 : (2:ℚ)^257 = 231584178474632390847141970017375815706539969331281128078915168015826259279872 := by rw [show (257:ℕ) = 256+1 by decide, pow_succ]; norm_num
    norm_num at hh ⊢
    rw [pow257]
    norm_num
    nlinarith only [hh]
  have hright : (1+1/(2:ℚ)^m)*(2188/2187)*
      ((succProd X:ℚ)/X.prod * ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ))) ≤
      (1+1/(2:ℚ)^256)*(2188/2187)*((succProd X:ℚ)/X.prod)*((A:ℚ)/D)*(3 * ((t : ℚ)+1) / (3 * (t : ℚ)-5)) := by
    calc
      _ ≤ (1+1/(2:ℚ)^256)*(2188/2187)*((succProd X:ℚ)/X.prod *
          (((A:ℚ)/D)*(3 * ((t : ℚ)+1) / (3 * (t : ℚ)-5)))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hm (by norm_num))
          (mul_le_mul_of_nonneg_left hmass (by positivity)) _ (by positivity)
        apply mul_nonneg (by positivity)
        exact Finset.prod_nonneg fun p _ => by positivity
      _ = _ := by ring
  linarith

def sharpCheck (holes : List (List ℕ × ℕ)) :
    ℕ → List ℕ → ℕ → SharpCert → Bool
  | 0, _, _, _ => false
  | _ + 1, X, N, .cut => holes.any (fun h => h.1 == X && h.2 == N)
  | f + 1, X, N, .node U V branches =>
    let O := (opens) X
    let S := succProd X
    let Z := X.prod
    (sharpOk) X U V && (N == U ||
      ((rangeCandidates (X.any seedResidues) O S N U).all (fun p => fastSkip (X.filter (fun q => decide (N ≤ q))) S Z p || branches.any (fun b => b.1 == p)) &&
        branches.all (fun b => (sharpCheck) holes f (b.1 :: X) (b.1 + 1) b.2)))

theorem sharpSound {m : ℕ} {P : Finset ℕ} (C : (Ctx) P m)
    (holes : List (List ℕ × ℕ)) (hh : ∀ X N, (X,N) ∈ holes → St P X [3] N → False) :
    ∀ f X N cert, (sharpCheck) holes f X N cert = true → St P X [3] N → False := by
  classical
  intro f
  induction f with
  | zero => intro X N cert hv; simp [sharpCheck] at hv
  | succ f ih =>
    intro X N cert hv hs
    cases cert with
    | cut =>
      obtain ⟨⟨A,B⟩, hb, eq⟩ := List.any_eq_true.mp hv
      simp only [Bool.and_eq_true, beq_iff_eq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact hh _ _ hb hs
    | node U V branches =>
      unfold sharpCheck at hv
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
      obtain ⟨hlow, he | ⟨hcover,hchild⟩⟩ := hv
      · subst U
        exact (sharp_kill) C hs hlow
      by_cases existsMissing : ∃ p, p ∈ P ∧ p ∉ X ∧ p < U
      · let p := Nat.find existsMissing
        obtain ⟨hpP, hpX, hpU⟩ := Nat.find_spec existsMissing
        have hpN : N ≤ p := by
          by_contra! h
          exact hpX (hs.2.2.2 p hpP h)
        have prior : ∀ q ∈ P, q < p → q ∈ X := by
          intro q hq hlt
          by_contra hqx
          exact Nat.find_min existsMissing hlt ⟨hq, hqx, by omega⟩
        have stp : St P X [3] p := ⟨hs.1, hs.2.1, hs.2.2.1, prior⟩
        have hlist := (leastCandidate) C stp hpP hpX hpN hpU
        have hcovered := List.all_eq_true.mp hcover _ hlist
        rw [(skip_false) C hs hpP hpX (fun q hq => (List.mem_filter.mp hq).1), Bool.false_or] at hcovered
        obtain ⟨⟨q,t⟩, hb, hq⟩ := List.any_eq_true.mp hcovered
        simp only [beq_iff_eq] at hq
        subst q
        have hnext := incl stp hpP hpX
        refine ih _ _ _ (List.all_eq_true.mp hchild _ hb) ⟨hnext.1, hnext.2.1, hnext.2.2.1, ?_⟩
        intro q hq hlt
        by_cases he : q = p
        · simp [he]
        · exact List.mem_cons_of_mem _ (prior q hq (by omega))
      · apply sharp_kill (X := X) (L := U) C _ hlow
        refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
        intro q hq hlt
        by_contra hqx
        exact existsMissing ⟨q,hq,hqx,hlt⟩

end SevenHighStrong

end

section

/-
Sharper fixed-anchor exponent-seven search, using the mod-three path
potential. The base search and certificate traversal are adapted from
SevenFixed, which credits @nocluetoday's exponent-five PR #52334;
that source and its exponent-five scope are left unchanged.
-/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open SevenFixed SevenModThreePotential

namespace SevenFixedStrong

set_option maxHeartbeats 2000000 in

theorem root_weight_envelope {anchor : ℕ} {P : Finset ℕ} {m N : ℕ} {X : List ℕ}
    (C : (Ctx (anchor := anchor)) P m) (state : St P X [3] N) (w : ℕ → ℕ) (w3 w2 : ℕ)
    (hw : ∀ c ∈ (opens (anchor := anchor)) X, 2 ≤ w c) (hw3 : 2 ≤ w3) (hw2 : 5 ≤ w2)
    (ha : ∀ q ∈ P, q ∉ X → fromPrefix X q → ∀ c ∈ (opens (anchor := anchor)) X, c ∣ q+1 → w c ≤ q)
    (hb : ∀ q ∈ P, q ∉ X → (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c = 3) → 3 ∣ q+1 → w3 ≤ q)
    (hd : ∀ q ∈ P, q ∉ X → (∃ k : ℕ, q+1 = 2^k) → w2 ≤ q) :
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
    (∏ c ∈ ((opens (anchor := anchor)) X).toFinset, pathWeight (w c)) * threeWeight w3 ^ ledgerLeft X *
    ((3 * ((w2 : ℚ)+1)) / (3 * (w2 : ℚ)-5)) := by
  classical
  have hstate := state
  obtain ⟨hXP,hXn,-,hcl⟩ := state
  obtain ⟨g,hg⟩ := preferred_child X
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by clear * - hlt; omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g weight (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have hc_le := hc.two_le
      clear * - hc_le h2
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => (weight_bounds (C.hP q (hQP q hq)).1.two_le).1)
    (fun q hq hgq => by
      obtain ⟨hc, hc2, -, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact weight_step hc hc2 (C.hP q (hQP q hq)).1 (C.hP q (hQP q hq)).2 (hg q).1)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ (opens (anchor := anchor)) X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine (mem_opens (anchor := anchor)) hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1)) (fun e => C.hseed q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hSource : ∀ q ∈ R, fromPrefix X q := by
    intro q hq
    apply (hg q).2.2.2
    by_cases hh : g q = 1
    · exact Or.inl hh
    · exact Or.inr (List.mem_filter.mp (hA q hq hh)).1
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ weight q := fun q hq => zero_le_one.trans (weight_one (C.hP q (hRP q hq)).1.two_le)
  let A := R.filter (fun q => g q ≠ 1)
  have hsub : A.image g ⊆ ((opens (anchor := anchor)) X).toFinset := by
    intro c hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hq',hg'⟩ := Finset.mem_filter.mp hq
    exact List.mem_toFinset.mpr (hA q hq' hg')
  have hinj : Set.InjOn g ↑A := by
    intro q hq q' hq' he
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
    obtain ⟨hc,hc2,hcz,-,-⟩ := hgp q (hRP q hqR) h1
    exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hprodA : ∏ q ∈ A, weight q ≤ ∏ c ∈ ((opens (anchor := anchor)) X).toFinset, pathWeight (w c) := by
    calc
      _ ≤ ∏ q ∈ A, pathWeight (w (g q)) := by
        apply Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
        intro q hq
        obtain ⟨hqR,hgq⟩ := Finset.mem_filter.mp hq
        have hc := hA q hqR hgq
        exact (weight_bounds (C.hP q (hRP q hqR)).1.two_le).2.trans
          (B_anti (hw _ hc) (ha q (hRP q hqR) (hQX q (hRQ q hqR)) (hSource q hqR) _ hc (hg q).1))
      _ = ∏ c ∈ A.image g, pathWeight (w c) := (Finset.prod_image (f := fun c => pathWeight (w c)) hinj).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun c hc => (zero_le_one.trans (pathWeight_one (hw c (List.mem_toFinset.mp (hsub hc))))))
        (fun c hc _ => pathWeight_one (hw c (List.mem_toFinset.mp hc)))
  have hledB : ¬ 3 ^ 8 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5 h6 h7
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h6))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h7))
    · exact pow_mul_dvd (by clear * - hlt; omega : 8 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC_base : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (3 * ((w2 : ℚ) + 1)) / (3 * (w2 : ℚ) - 5) := by
    refine SevenMersenneTail.mersenne_tail_bound _ w2 (by clear * - hw2; omega)
      (fun q hq => by
        have hR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact hd q (hRP q hR) (hQX q (hRQ q hR)) (hpow q hq))
      (fun q hq => (C.hP q (hRP q
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)).1)
      (fun q hq heq => ?_) hpow
    apply hstate.2.2.1 3 (by simp)
    rw [← heq]
    exact hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      weight q ≤ (3 * ((w2 : ℚ) + 1)) / (3 * (w2 : ℚ) - 5) := by
    refine (Finset.prod_le_prod (fun q hq =>
      hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) ?_).trans hprodC_base
    intro q hq
    exact (weight_bounds (C.hP q (hRP q
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)).1.two_le).2
  let B := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q+1)
  have hprodB : ∏ q ∈ B, weight q ≤ threeWeight w3 ^ ledgerLeft X := by
    calc
      _ ≤ ∏ _q ∈ B, threeWeight w3 := by
        apply Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        intro q hq
        obtain ⟨ha',h3⟩ := Finset.mem_filter.mp hq
        obtain ⟨hR,hgq⟩ := Finset.mem_filter.mp ha'
        rw [weight_eq_three_of_dvd h3]
        exact threeWeight_anti hw3 (hb q (hRP q hR) (hQX q (hRQ q hR))
          (fun c hc hc2 hdiv => Finset.mem_singleton.mp ((hg q).2.1 (not_not.mp hgq) c hc hc2 hdiv)) h3)
      _ = threeWeight w3 ^ B.card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_right₀ (threeWeight_one hw3) hcardB
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    weight
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    weight
  apply hpath.trans
  rw [← hsplit1, ← hsplit2, ← mul_assoc]
  have ha0 : 0 ≤ ∏ c ∈ ((opens (anchor := anchor)) X).toFinset, pathWeight (w c) :=
    Finset.prod_nonneg fun c hc => zero_le_one.trans (pathWeight_one (hw c (List.mem_toFinset.mp hc)))
  have hb0 : 0 ≤ threeWeight w3 ^ ledgerLeft X := pow_nonneg (zero_le_one.trans (threeWeight_one hw3)) _
  exact mul_le_mul (mul_le_mul hprodA hprodB
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) ha0) hprodC
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) (mul_nonneg ha0 hb0)

theorem cut_mass {anchor : ℕ} {P : Finset ℕ} {m L V : ℕ} {X : List ℕ} (C : (Ctx (anchor := anchor)) P m)
    (state : St P X [3] L) (hL : 5 ≤ L) (hV : L ≤ V) :
    let xs := (possibleRoots (anchor := anchor)) X L V
    let O := (opens (anchor := anchor)) X
    let w := anchorCut xs V
    let w3 := threeCut xs O V
    let w2 := twoCut xs O V
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
      (∏ c ∈ O.toFinset, pathWeight (w c)) * threeWeight w3 ^ ledgerLeft X *
      ((3 * ((w2 : ℚ)+1))/(3 * (w2 : ℚ)-5)) := by
  dsimp only
  have hps : ∀ p ∈ (possibleRoots (anchor := anchor)) X L V, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have h5 : ∀ f, 5 ≤ firstAt V f ((possibleRoots (anchor := anchor)) X L V) := fun f => first_ge (hL.trans hV) hps
  apply (root_weight_envelope (anchor := anchor)) C state _ _ _ (fun c _ => (by decide : 2 ≤ 5).trans (h5 _))
    ((by decide : 2 ≤ 5).trans (h5 _)) (h5 _)
  · intro q hq hx hsrc c _ hd
    exact (first_bound_of_root (anchor := anchor)) C state hq hx hsrc (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
  · intro q hq hx h3 hd
    have hsrc : fromPrefix X q := fun c hc hc2 hc3 hdiv => (hc3 (h3 c hc hc2 hdiv)).elim
    apply (first_bound_of_root (anchor := anchor)) C state hq hx hsrc
    simp [(closed_filter (anchor := anchor)) C state h3, Nat.mod_eq_zero_of_dvd hd]
  · intro q hq hx hpow
    obtain ⟨k,hk⟩ := hpow
    have hno : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ q+1 := by
      intro c hc hc2 hd
      rw [hk] at hd
      exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow hd))
    have hsrc : fromPrefix X q := fun c hc hc2 _ hd => (hno c hc hc2 hd).elim
    apply (first_bound_of_root (anchor := anchor)) C state hq hx hsrc
    have h3 : (q+1)%3 ≠ 0 := fun hz => hno 3 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero hz)
    simp [(closed_filter (anchor := anchor)) C state (fun c hc hc2 hd => (hno c hc hc2 hd).elim), h3]

def classNumerator (xs O : List ℕ) (V E : ℕ) : ℕ :=
  succProd (O.map (anchorCut xs V)) * (2 * (threeCut xs O V + 1)) ^ E

def classDenominator (xs O : List ℕ) (V E : ℕ) : ℕ :=
  precProd (O.map (anchorCut xs V)) * (2 * threeCut xs O V - 1) ^ E

def sharpOk {anchor : ℕ} (X : List ℕ) (L V : ℕ) : Bool :=
  let xs := (possibleRoots (anchor := anchor)) X L V
  let O := (opens (anchor := anchor)) X
  let A := classNumerator xs O V (ledgerLeft X)
  let D := classDenominator xs O V (ledgerLeft X)
  let t := twoCut xs O V
  decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*2188*succProd X*A*(3*(t+1)))
    (2*2^256*2187*X.prod*D*(3*t-5))

theorem sharp_kill {anchor : ℕ} {m L V : ℕ} {P : Finset ℕ} {X : List ℕ} (C : (Ctx (anchor := anchor)) P m)
    (state : St P X [3] L) (h : (sharpOk (anchor := anchor)) X L V = true) : False := by
  classical
  let xs := (possibleRoots (anchor := anchor)) X L V
  let O := (opens (anchor := anchor)) X
  let W := O.map (anchorCut xs V)
  let A := classNumerator xs O V (ledgerLeft X)
  let D := classDenominator xs O V (ledgerLeft X)
  let t := twoCut xs O V
  change (decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*2188*succProd X*A*(3*(t+1)))
    (2*2^256*2187*X.prod*D*(3*t-5))) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at h
  obtain ⟨⟨hL,hV⟩,hnum⟩ := h
  have hps : ∀ p ∈ xs, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have hcut : ∀ f, 5 ≤ firstAt V f xs := fun f => first_ge (hL.trans hV) hps
  have ht : 5 ≤ t := hcut _
  have hW : ∀ w ∈ W, 2 ≤ w := by
    intro w hw
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hw
    exact (by decide : 2 ≤ 5).trans (hcut _)
  have hWden : 0 < precProd W := by
    apply List.prod_pos
    intro d hd
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
    have hwbound := hW w hw
    clear * - hwbound
    omega
  have hthree : 5 ≤ threeCut xs O V := hcut _
  have hthreeDen : 0 < 2 * threeCut xs O V - 1 := by
    clear * - hthree
    omega
  have hWD : 0 < D := by
    change 0 < precProd W * (2 * threeCut xs O V - 1) ^ ledgerLeft X
    exact Nat.mul_pos hWden (pow_pos hthreeDen _)
  have hWprod : (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) *
      threeWeight (threeCut xs O V) ^ ledgerLeft X = (A : ℚ)/(D : ℚ) := by
    have hO : O.Nodup := state.2.1.filter _
    have hanchor : (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) =
        (succProd W : ℚ) / (precProd W : ℚ) := by
      rw [← path_product W hW, List.prod_toFinset _ hO]
      simp only [W, List.map_map, Function.comp_def]
    rw [hanchor]
    unfold threeWeight
    rw [div_pow, div_mul_div_comm]
    dsimp only [A, D, classNumerator, classDenominator]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add_one,
      Nat.cast_sub (by clear * - hthree; omega : 1 ≤ 2 * threeCut xs O V),
      Nat.cast_zero, zero_add, W]
  have hmass := (cut_mass (anchor := anchor)) C state hL hV
  change ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ)) ≤
    (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) * threeWeight (threeCut xs O V) ^ ledgerLeft X *
    ((3*((t : ℚ)+1))/(3*(t : ℚ)-5)) at hmass
  rw [hWprod] at hmass
  have hXP : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (state.1 x hx)).1.pos
  have hden : 0 < X.prod := List.prod_pos hXP
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext p
    rw [Finset.mem_filter,List.mem_toFinset]
    exact ⟨fun hh => hh.2, fun hh => ⟨state.1 p hh,hh⟩⟩
  have hprod := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1+1/(p:ℚ))
  rw [hfil, List.prod_toFinset _ state.2.1, weight_list X hXP] at hprod
  have hbal := (balance_q (anchor := anchor)) C
  rw [← hprod] at hbal
  have hm : 1+1/(2:ℚ)^m ≤ 1+1/2^256 := add_le_add_right
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)) _
  have hfin : (1+1/(2:ℚ)^256)*(2188/2187)*(succProd X/X.prod)*
    ((A : ℚ)/D)*((3*((t:ℚ)+1))/(3*(t:ℚ)-5)) < 2 := by
    have hD : (0:ℚ) < X.prod := by exact_mod_cast hden
    have hE : (0:ℚ) < D := by exact_mod_cast hWD
    have hT : (0:ℚ) < 3*(t:ℚ)-5 := by
      have h5 : (5:ℚ) ≤ t := by exact_mod_cast ht
      linarith only [h5]
    have hh := (Nat.cast_lt (α := ℚ)).mpr hnum
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub (by clear * - ht; omega : 5 ≤ 3*t)] at hh
    field_simp at ⊢
    have pow257 : (2:ℚ)^257 = 231584178474632390847141970017375815706539969331281128078915168015826259279872 := by rw [show (257:ℕ) = 256+1 by decide, pow_succ]; norm_num
    norm_num at hh ⊢
    rw [pow257]
    norm_num
    nlinarith only [hh]
  have hright : (1+1/(2:ℚ)^m)*(2188/2187)*
      ((succProd X:ℚ)/X.prod * ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ))) ≤
      (1+1/(2:ℚ)^256)*(2188/2187)*((succProd X:ℚ)/X.prod)*((A:ℚ)/D)*((3*((t:ℚ)+1))/(3*(t:ℚ)-5)) := by
    calc
      _ ≤ (1+1/(2:ℚ)^256)*(2188/2187)*((succProd X:ℚ)/X.prod *
          (((A:ℚ)/D)*((3*((t:ℚ)+1))/(3*(t:ℚ)-5)))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hm (by norm_num))
          (mul_le_mul_of_nonneg_left hmass (by positivity)) _ (by positivity)
        apply mul_nonneg (by positivity)
        exact Finset.prod_nonneg fun p _ => by positivity
      _ = _ := by ring
  linarith

def sharpCheck {anchor : ℕ} (holes : List (List ℕ × ℕ)) :
    ℕ → List ℕ → ℕ → SharpCert → Bool
  | 0, _, _, _ => false
  | _ + 1, X, N, .cut => holes.any (fun h => h.1 == X && h.2 == N)
  | f + 1, X, N, .node U V branches =>
    let O := (opens (anchor := anchor)) X
    let S := succProd X
    let Z := X.prod
    (sharpOk (anchor := anchor)) X U V && (N == U ||
      ((rangeCandidates (X.any seedResidues) O S N U).all (fun p => fastSkip (X.filter (fun q => decide (N ≤ q))) S Z p || branches.any (fun b => b.1 == p)) &&
        branches.all (fun b => (sharpCheck (anchor := anchor)) holes f (b.1 :: X) (b.1 + 1) b.2)))

theorem sharpSound {anchor : ℕ} {m : ℕ} {P : Finset ℕ} (C : (Ctx (anchor := anchor)) P m)
    (holes : List (List ℕ × ℕ)) (hh : ∀ X N, (X,N) ∈ holes → St P X [3] N → False) :
    ∀ f X N cert, (sharpCheck (anchor := anchor)) holes f X N cert = true → St P X [3] N → False := by
  classical
  intro f
  induction f with
  | zero => intro X N cert hv; simp [sharpCheck] at hv
  | succ f ih =>
    intro X N cert hv hs
    cases cert with
    | cut =>
      obtain ⟨⟨A,B⟩, hb, eq⟩ := List.any_eq_true.mp hv
      simp only [Bool.and_eq_true, beq_iff_eq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact hh _ _ hb hs
    | node U V branches =>
      unfold sharpCheck at hv
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
      obtain ⟨hlow, he | ⟨hcover,hchild⟩⟩ := hv
      · subst U
        exact (sharp_kill (anchor := anchor)) C hs hlow
      by_cases existsMissing : ∃ p, p ∈ P ∧ p ∉ X ∧ p < U
      · let p := Nat.find existsMissing
        obtain ⟨hpP, hpX, hpU⟩ := Nat.find_spec existsMissing
        have hpN : N ≤ p := by
          by_contra! h
          exact hpX (hs.2.2.2 p hpP h)
        have prior : ∀ q ∈ P, q < p → q ∈ X := by
          intro q hq hlt
          by_contra hqx
          exact Nat.find_min existsMissing hlt ⟨hq, hqx, hlt.trans hpU⟩
        have stp : St P X [3] p := ⟨hs.1, hs.2.1, hs.2.2.1, prior⟩
        have hlist := (leastCandidate (anchor := anchor)) C stp hpP hpX hpN hpU
        have hcovered := List.all_eq_true.mp hcover _ hlist
        rw [(skip_false (anchor := anchor)) C hs hpP hpX (fun q hq => (List.mem_filter.mp hq).1), Bool.false_or] at hcovered
        obtain ⟨⟨q,t⟩, hb, hq⟩ := List.any_eq_true.mp hcovered
        simp only [beq_iff_eq] at hq
        subst q
        have hnext := incl stp hpP hpX
        refine ih _ _ _ (List.all_eq_true.mp hchild _ hb) ⟨hnext.1, hnext.2.1, hnext.2.2.1, ?_⟩
        intro q hq hlt
        by_cases he : q = p
        · simp [he]
        · exact List.mem_cons_of_mem _ (prior q hq (by clear * - hlt he; omega))
      · apply sharp_kill (anchor := anchor) (X := X) (L := U) C _ hlow
        refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
        intro q hq hlt
        by_contra hqx
        exact existsMissing ⟨q,hq,hqx,hlt⟩

end SevenFixedStrong

end

section

/-
Conditional assembly for the exact exponent-seven residual statement.
The copied statement below retains every hypothesis of the upstream H2.
This file supplies no full certificates: its four explicit checked-certificate
hypotheses are still open obligations. There is no claimed catalog solution.
-/

namespace MathFleet.W43

def ExactResidualStatement : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    padicValNat 2 n ≤ A

theorem bounded_of_initial_contradictions
    (noHigh : ∀ (P : Finset ℕ) (m : ℕ), SevenHigh.Ctx P m →
      SevenHigh.St P [23, 137, 547] [3] 3 → False)
    (noFive : ∀ (P : Finset ℕ) (m : ℕ), SevenFixed.Ctx (anchor := 5) P m →
      SevenFixed.St P [5, 23, 137, 547] [3] 3 → False)
    (noSeventeen : ∀ (P : Finset ℕ) (m : ℕ), SevenFixed.Ctx (anchor := 17) P m →
      SevenFixed.St P [17, 23, 137, 547] [3] 3 → False)
    (no257 : ∀ (P : Finset ℕ) (m : ℕ), SevenFixed.Ctx (anchor := 257) P m →
      SevenFixed.St P [11, 43, 257, 23, 137, 547] [3] 3 → False) :
    ExactResidualStatement := by
  refine ⟨261, ?_⟩
  intro n hn hS he hm hs hf _hodd
  exfalso
  have hm256 : 256 ≤ padicValNat 2 n := by omega
  rcases binary_partition (padicValNat 2 n) hs hf with h1 | h2 | h3 | h4 | h5
  · obtain ⟨P, C, st⟩ := SevenHigh.initial_cases hn hS he hm256 (Or.inr h1)
    exact noHigh P _ C st
  · obtain ⟨P, C, st⟩ := SevenFixed.initial1 hn hS he hm256 h2
    exact noFive P _ C st
  · obtain ⟨P, C, st⟩ := SevenFixed.initial2 hn hS he hm256 h3
    exact noSeventeen P _ C st
  · obtain ⟨P, C, st⟩ := SevenFixed.initial3 hn hS he hm256 h4
    exact no257 P _ C st
  · obtain ⟨P, C, st⟩ := SevenHigh.initial_cases hn hS he hm256 (Or.inl h5)
    exact noHigh P _ C st

theorem checked_certificates_suffice
    (fHigh fFive fSeventeen f257 : ℕ)
    (cHigh : SevenHigh.SharpCert)
    (cFive cSeventeen c257 : SevenFixed.SharpCert)
    (hHigh : SevenHighStrong.sharpCheck [] fHigh [23, 137, 547] 3 cHigh = true)
    (hFive : SevenFixedStrong.sharpCheck (anchor := 5) [] fFive
      [5, 23, 137, 547] 3 cFive = true)
    (hSeventeen : SevenFixedStrong.sharpCheck (anchor := 17) [] fSeventeen
      [17, 23, 137, 547] 3 cSeventeen = true)
    (h257 : SevenFixedStrong.sharpCheck (anchor := 257) [] f257
      [11, 43, 257, 23, 137, 547] 3 c257 = true) :
    ExactResidualStatement := by
  apply bounded_of_initial_contradictions
  · intro P m C st
    exact SevenHighStrong.sharpSound C [] (by intro X N hmem; simp at hmem)
      fHigh _ _ cHigh hHigh st
  · intro P m C st
    exact SevenFixedStrong.sharpSound C [] (by intro X N hmem; simp at hmem)
      fFive _ _ cFive hFive st
  · intro P m C st
    exact SevenFixedStrong.sharpSound C [] (by intro X N hmem; simp at hmem)
      fSeventeen _ _ cSeventeen hSeventeen st
  · intro P m C st
    exact SevenFixedStrong.sharpSound C [] (by intro X N hmem; simp at hmem)
      f257 _ _ c257 h257 st

end MathFleet.W43

end

section

/-
Finite-window bounds for the residue-sensitive search. A path weight may
vary across residue classes, so the finite window must use a maximum rather
than simply evaluating its first candidate. For pure-two bottoms, all the
small candidates instead contribute a product, followed by the verified
Mersenne tail. Neither lemma assumes a particular generated certificate.
-/

namespace SevenCandidateWindow

def envelope (fallback : ℚ) (w : ℕ → ℚ) : List ℕ → ℚ
  | [] => fallback
  | q :: qs => max (w q) (envelope fallback w qs)

theorem fallback_le (fallback : ℚ) (w : ℕ → ℚ) (xs : List ℕ) :
    fallback ≤ envelope fallback w xs := by
  induction xs with
  | nil => exact le_rfl
  | cons q qs ih => exact ih.trans (le_max_right _ _)

theorem member_le {fallback : ℚ} {w : ℕ → ℚ} {xs : List ℕ} {q : ℕ}
    (hq : q ∈ xs) : w q ≤ envelope fallback w xs := by
  induction xs with
  | nil => simp at hq
  | cons p ps ih =>
    rcases List.mem_cons.mp hq with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

theorem finite_or_tail {fallback : ℚ} {w : ℕ → ℚ} {xs : List ℕ} {q V : ℕ}
    (hsmall : q < V → q ∈ xs) (hlarge : V ≤ q → w q ≤ fallback) :
    w q ≤ envelope fallback w xs := by
  by_cases h : q < V
  · exact member_le (hsmall h)
  · exact (hlarge (Nat.le_of_not_gt h)).trans (fallback_le _ _ _)

theorem mersenne_window_product {Q S : Finset ℕ} {V : ℕ} {w : ℕ → ℚ}
    (hV : 4 ≤ V)
    (hsmall : ∀ q ∈ Q, q < V → q ∈ S)
    (hS : ∀ q ∈ S, 1 ≤ w q)
    (hpos : ∀ q ∈ Q, 0 ≤ w q)
    (hbase : ∀ q ∈ Q, V ≤ q → w q ≤ ((q : ℚ) + 1) / (q - 1))
    (hprime : ∀ q ∈ Q, q.Prime) (hthree : ∀ q ∈ Q, q ≠ 3)
    (hpower : ∀ q ∈ Q, ∃ k : ℕ, q + 1 = 2 ^ k) :
    (∏ q ∈ Q, w q) ≤ (∏ q ∈ S, w q) *
      (3 * ((V : ℚ) + 1) / (3 * (V : ℚ) - 5)) := by
  classical
  let A := Q.filter (fun q => q < V)
  let B := Q.filter (fun q => ¬ q < V)
  have hAQ : A ⊆ Q := fun q hq => (Finset.mem_filter.mp hq).1
  have hBQ : B ⊆ Q := fun q hq => (Finset.mem_filter.mp hq).1
  have hAS : A ⊆ S := fun q hq =>
    hsmall q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
  have hBV : ∀ q ∈ B, V ≤ q := fun q hq =>
    Nat.le_of_not_gt (Finset.mem_filter.mp hq).2
  have hAprod : (∏ q ∈ A, w q) ≤ ∏ q ∈ S, w q :=
    Finset.prod_le_prod_of_subset_of_one_le hAS
      (fun q hq => hpos q (hAQ hq)) (fun q hq _ => hS q hq)
  have hBprod : (∏ q ∈ B, w q) ≤
      3 * ((V : ℚ) + 1) / (3 * (V : ℚ) - 5) := by
    refine (Finset.prod_le_prod (fun q hq => hpos q (hBQ hq))
      (fun q hq => hbase q (hBQ hq) (hBV q hq))).trans ?_
    exact SevenMersenneTail.mersenne_tail_bound B V hV hBV
      (fun q hq => hprime q (hBQ hq)) (fun q hq => hthree q (hBQ hq))
      (fun q hq => hpower q (hBQ hq))
  rw [← Finset.prod_filter_mul_prod_filter_not Q (fun q => q < V) w]
  exact mul_le_mul hAprod hBprod
    (Finset.prod_nonneg fun q hq => hpos q (hBQ hq))
    (Finset.prod_nonneg fun q hq => zero_le_one.trans (hS q hq))

end SevenCandidateWindow

end

section

/-
Rational edge lemmas for finite residue-table path potentials. These are
the coefficient inequalities described in GlobalResiduePotential.md.
No table, prime-path classification, concrete search certificate, or exact
catalog target is assumed here. The surrounding path-bound framework is
credited to the accepted Erdos1052 reductions and @nocluetoday PR #52334.
-/

namespace SevenResiduePotential

def coefficientWeight (q a : ℚ) : ℚ := (q + 1) / (q - a)

theorem coefficientWeight_den_pos {q a : ℚ} (hq : 2 ≤ q) (ha : a ≤ 1) :
    0 < q - a := by linarith

theorem coefficientWeight_bounds {q a : ℚ} (hq : 2 ≤ q)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    1 + 1 / q ≤ coefficientWeight q a ∧
      coefficientWeight q a ≤ (q + 1) / (q - 1) := by
  have hq0 : 0 < q := by linarith
  have hda := coefficientWeight_den_pos hq ha1
  have hd1 : 0 < q - 1 := by linarith
  have he : 1 + 1 / q = (q + 1) / q := by
    rw [add_div, div_self (ne_of_gt hq0)]
  unfold coefficientWeight
  constructor
  · rw [he, div_le_div_iff₀ hq0 hda]
    nlinarith [mul_nonneg (by linarith : 0 ≤ q + 1) ha0]
  · rw [div_le_div_iff₀ hda hd1]
    nlinarith [mul_nonneg (by linarith : 0 ≤ q + 1)
      (by linarith : 0 ≤ 1 - a)]

theorem coefficientWeight_one {q a : ℚ} (hq : 2 ≤ q)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : 1 ≤ coefficientWeight q a := by
  have hfrac : 0 ≤ 1 / q := div_nonneg (by decide) (by linarith)
  linarith [(coefficientWeight_bounds hq ha0 ha1).1]

theorem coefficientWeight_mono {q a b : ℚ} (hq : 2 ≤ q)
    (hab : a ≤ b) (hb : b ≤ 1) :
    coefficientWeight q a ≤ coefficientWeight q b := by
  unfold coefficientWeight
  rw [div_le_div_iff₀ (coefficientWeight_den_pos hq (hab.trans hb))
    (coefficientWeight_den_pos hq hb)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ q + 1)
    (by linarith : 0 ≤ b - a)]

theorem coefficientWeight_step {q p m a b : ℚ}
    (hq : 2 ≤ q) (hp : 2 ≤ p) (ha : a ≤ 1) (hb : b ≤ 1)
    (he : p + 1 = m * q) (hcoeff : 1 + b ≤ m * a) :
    (1 + 1 / q) * coefficientWeight p b ≤ coefficientWeight q a := by
  have hq0 : 0 < q := by linarith
  have hdp := coefficientWeight_den_pos hp hb
  have hdq := coefficientWeight_den_pos hq ha
  have hfactor : 1 + 1 / q = (q + 1) / q := by
    rw [add_div, div_self (ne_of_gt hq0)]
  unfold coefficientWeight
  rw [hfactor, div_mul_div_comm, div_le_div_iff₀ (mul_pos hq0 hdp) hdq]
  have hep : p = m * q - 1 := by linarith
  rw [hep]
  nlinarith only [mul_nonneg (by positivity : 0 ≤ q * (q + 1))
    (by linarith : 0 ≤ m * a - (1 + b))]

theorem coefficient_tail_guard {a b m k : ℚ} (hk : 0 < k)
    (hkm : k ≤ m) (ha : 2 / k ≤ a) (hb : b ≤ 1) :
    1 + b ≤ m * a := by
  have hka : 2 ≤ a * k := (div_le_iff₀ hk).mp ha
  have ha0 : 0 ≤ a := by
    have : 0 < 2 / k := div_pos (by decide) hk
    linarith
  nlinarith [mul_nonneg ha0 (sub_nonneg.mpr hkm)]

theorem min_preserves_step {f g : ℕ → ℚ} {q p : ℕ} {c : ℚ}
    (hc : 0 ≤ c) (hf : c * f p ≤ f q) (hg : c * g p ≤ g q) :
    c * min (f p) (g p) ≤ min (f q) (g q) := by
  apply le_min
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hc).trans hf
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hc).trans hg

theorem min_preserves_lower_bound {u v l : ℚ} (hu : l ≤ u) (hv : l ≤ v) :
    l ≤ min u v := le_min hu hv

end SevenResiduePotential

end

section

/-
Finite integer coefficient certificate for the modulus-1155 path potential.
Derived from the frozen exact rational table in residue_potentials.json,
SHA256 6c4380fb1158ba397d7a7fab52eed0f29eadea6b9b19de2fab61b4003b610714.
This verifies finite arithmetic only. Prime-path and search-checker integration
are separate mathematical obligations, not asserted by this data module.
-/

namespace SevenResidueTableData

def modulus : Nat := 1155
def cutoff : Nat := 16
def denominator : Nat := 348364800

def chunk_0 : List Nat := [
  0, 348364800, 62850816, 0, 71652000, 0, 0, 0, 137151630, 0, 0,
  0, 0, 53739000, 0, 0, 274303260, 104227200, 0, 280143360, 0, 0,
  0, 81534600, 0, 0, 107478000, 0, 0, 81307800, 0, 200234160, 106085700,
  0, 208454400, 0, 0, 211901760, 104696550, 0, 0, 107478000, 0, 81534600,
  0, 0, 70421400, 75720960, 0, 0, 0, 0, 214956000, 169419600, 0]

def chunk_1 : List Nat := [
  0, 0, 0, 81534600, 75511800, 0, 52101630, 139935600, 0, 212171400, 0,
  0, 68535936, 172141200, 0, 0, 104753600, 0, 75433680, 71652000, 0, 209393100,
  0, 0, 281685600, 0, 0, 214956000, 174182400, 0, 0, 62850816, 0,
  0, 87091200, 0, 0, 140842800, 0, 82753650, 0, 0, 208454400, 0,
  0, 0, 104328000, 0, 81534600, 62985600, 0, 338839200, 65318400, 0, 84777840]

def chunk_2 : List Nat := [
  0, 0, 0, 81534600, 0, 0, 107478000, 0, 52386600, 0, 0,
  0, 104203260, 0, 279871200, 0, 0, 75978000, 81522000, 0, 0, 107323650,
  0, 0, 63005040, 0, 344282400, 140842800, 0, 195955200, 0, 0, 209507200,
  0, 0, 0, 63005040, 0, 81534600, 86713200, 0, 70421400, 140842800, 0,
  0, 0, 0, 214956000, 173048400, 0, 0, 0, 0, 81534600, 75510225]

def chunk_3 : List Nat := [
  0, 348364800, 137355750, 0, 272160000, 0, 0, 68535936, 139444200, 0, 0,
  0, 0, 53739000, 71517600, 0, 209393100, 0, 0, 281685600, 0, 0,
  0, 165507300, 0, 0, 43545600, 0, 68535936, 80922240, 0, 0, 105953400,
  0, 281685600, 0, 0, 208656000, 0, 0, 0, 104706000, 0, 81534600,
  0, 0, 329313600, 75978000, 0, 71649900, 0, 0, 0, 169555680, 0]

def chunk_4 : List Nat := [
  0, 107478000, 0, 53739000, 0, 0, 70421400, 104224680, 0, 212171400, 0,
  0, 214956000, 62850816, 0, 0, 104773200, 0, 0, 71652000, 0, 348364800,
  0, 0, 208406520, 0, 0, 211377600, 104239800, 0, 0, 100529100, 0,
  0, 87091200, 0, 70421400, 140842800, 0, 0, 0, 0, 214647300, 97977600,
  0, 0, 0, 0, 81534600, 74783520, 0, 339746400, 140071680, 0, 281685600]

def chunk_5 : List Nat := [
  0, 0, 43545600, 81534600, 0, 0, 105950880, 0, 70648200, 71652000, 0,
  0, 0, 0, 281685600, 0, 0, 75720960, 155675520, 0, 0, 43545600,
  0, 70723800, 43545600, 0, 0, 140842800, 0, 281685600, 0, 0, 209546400,
  0, 0, 0, 63005040, 0, 81534600, 62309520, 0, 346096800, 74390400, 0,
  0, 0, 0, 0, 173161800, 0, 0, 107478000, 0, 53739000, 0]

def chunk_6 : List Nat := [
  0, 348364800, 104227200, 0, 274711500, 0, 0, 195955200, 69468840, 0, 0,
  0, 0, 0, 87091200, 0, 278888400, 140842800, 0, 207884880, 0, 0,
  0, 104696550, 0, 0, 107478000, 0, 80955000, 80740800, 0, 70421400, 106021440,
  0, 0, 0, 0, 214949700, 174182400, 0, 0, 0, 0, 81534600,
  0, 0, 331014600, 63005040, 0, 281515500, 0, 0, 68535936, 169873200, 0]

def chunk_7 : List Nat := [
  0, 105950880, 0, 75433680, 71652000, 0, 70421400, 0, 0, 211906800, 0,
  0, 214956000, 171914400, 0, 0, 62850816, 0, 68947200, 71652000, 0, 0,
  0, 0, 281685600, 0, 0, 209412000, 0, 0, 0, 100336320, 0,
  0, 56040768, 0, 310262400, 75978000, 0, 82753650, 0, 0, 0, 104600160,
  0, 0, 107470800, 0, 53739000, 0, 0, 339111360, 104227200, 0, 280143360]

def chunk_8 : List Nat := [
  0, 0, 214956000, 81534600, 0, 0, 107478000, 0, 0, 86410800, 0,
  0, 140842800, 0, 208449360, 0, 0, 75978000, 100336320, 0, 0, 107276400,
  0, 81534600, 62850816, 0, 70377300, 140842800, 0, 0, 0, 0, 209546400,
  0, 0, 0, 0, 0, 81534600, 74390400, 0, 346323600, 140071680, 0,
  0, 0, 0, 68448240, 173161800, 0, 0, 105950880, 0, 74390400, 71652000]

def chunk_9 : List Nat := [
  0, 208479600, 0, 0, 274369200, 0, 0, 201058200, 139391280, 0, 0,
  0, 0, 52974810, 87091200, 0, 0, 140842800, 0, 281685600, 0, 0,
  0, 0, 0, 0, 104753600, 0, 80925600, 63005040, 0, 195955200, 75978000,
  0, 86070600, 0, 0, 0, 174182400, 0, 0, 107478000, 0, 50092875,
  0, 0, 331014600, 75524400, 0, 280143360, 0, 0, 214956000, 81534600, 0]

def chunk_10 : List Nat := [
  0, 107478000, 0, 0, 85548960, 0, 70035840, 140842800, 0, 208454400, 0,
  0, 211901760, 97977600, 0, 0, 104459040, 0, 81518400, 69848800, 0, 70421400,
  0, 0, 0, 0, 0, 214956000, 174182400, 0, 0, 0, 0,
  0, 75511800, 0, 311351040, 140071680, 0, 86751000, 0, 0, 68535936, 100117080,
  0, 0, 105950880, 0, 75428640, 71649900, 0, 209393100, 0, 0, 281685600]

def chunk_11 : List Nat := [
  0, 0, 214956000, 63005040, 0, 0, 62309520, 0, 70723800, 86335200, 0,
  0, 140842800, 0, 281685600, 0, 0, 43545600, 0, 0, 0, 104227200,
  0, 81534600, 63005040, 0, 343602000, 75978000, 0, 69639360, 0, 0, 0,
  0, 0, 0, 43545600, 0, 53661825, 0, 0, 346323600, 97977600, 0,
  0, 0, 0, 214956000, 81534600, 0, 0, 107478000, 0, 0, 87091200]

def chunk_12 : List Nat := [
  0, 348364800, 136080000, 0, 208454400, 0, 0, 201058200, 104696550, 0, 0,
  0, 0, 43545600, 87091200, 0, 52976700, 140842800, 0, 0, 0, 0,
  0, 164656800, 0, 0, 0, 0, 80740800, 75511800, 0, 209393100, 106085700,
  0, 281685600, 0, 0, 67404960, 174182400, 0, 0, 105688800, 0, 75384960,
  0, 0, 209393100, 0, 0, 281509200, 0, 0, 214956000, 169873200, 0]

def chunk_13 : List Nat := [
  0, 56054880, 0, 70723800, 85654800, 0, 0, 140842800, 0, 212042880, 0,
  0, 209546400, 0, 0, 0, 104773200, 0, 81522000, 63005040, 0, 348364800,
  0, 0, 86580900, 0, 0, 0, 174182400, 0, 0, 97977600, 0,
  0, 0, 0, 313664400, 103942440, 0, 86751000, 0, 0, 214666200, 81534600,
  0, 0, 107474850, 0, 0, 84199500, 0, 339746400, 140757750, 0, 208454400]

def chunk_14 : List Nat := [
  0, 0, 211901760, 75433680, 0, 0, 107478000, 0, 70680960, 86297400, 0,
  0, 140842800, 0, 0, 0, 0, 75448800, 155131200, 0, 0, 0,
  0, 81534600, 63005040, 0, 343828800, 140071680, 0, 281685600, 0, 0, 65318400,
  0, 0, 0, 63005040, 0, 75433680, 68535936, 0, 209374200, 0, 0,
  0, 0, 0, 214956000, 173161800, 0, 0, 62823600, 0, 70459200, 87091200]

def chunk_15 : List Nat := [
  0, 0, 137184600, 0, 274711500, 0, 0, 200672640, 0, 0, 0,
  0, 0, 52376800, 63005040, 0, 272160000, 75978000, 0, 87091200, 0, 0,
  0, 165507300, 0, 0, 107478000, 0, 53739000, 0, 0, 209200320, 104227200,
  0, 280143360, 0, 0, 214941600, 81534600, 0, 0, 107478000, 0, 0,
  0, 0, 329857920, 68448240, 0, 208454400, 0, 0, 211899240, 104696550, 0]

def chunk_16 : List Nat := [
  0, 107478000, 0, 81534600, 85503600, 0, 70421400, 140842800, 0, 0, 0,
  0, 214956000, 171801000, 0, 0, 0, 0, 81522000, 70633920, 0, 348364800,
  0, 0, 281685600, 0, 0, 68532480, 174182400, 0, 0, 100529100, 0,
  0, 71652000, 0, 200672640, 0, 0, 86713200, 0, 0, 214552800, 104696550,
  0, 0, 62850816, 0, 70648200, 84199500, 0, 0, 140754600, 0, 281685600]

def chunk_17 : List Nat := [
  0, 0, 209546400, 0, 0, 0, 104773200, 0, 70723800, 63005040, 0,
  0, 75521600, 0, 87091200, 0, 0, 0, 156832200, 0, 0, 107333100,
  0, 53737425, 0, 0, 344282400, 104227200, 0, 280143360, 0, 0, 209522880,
  0, 0, 0, 43545600, 0, 0, 86751000, 0, 346323600, 140842800, 0,
  0, 0, 0, 211901760, 104687100, 0, 0, 107478000, 0, 81534600, 87091200]

def chunk_18 : List Nat := [
  0, 68592300, 137355750, 0, 0, 0, 0, 200371500, 136080000, 0, 0,
  0, 0, 53739000, 75434625, 0, 278782560, 140071680, 0, 281685600, 0, 0,
  0, 164928960, 0, 0, 105949620, 0, 75433680, 69639360, 0, 209393100, 0,
  0, 281685600, 0, 0, 214949700, 174182400, 0, 0, 62850816, 0, 70723800,
  0, 0, 0, 75978000, 0, 281458800, 0, 0, 209507200, 0, 0]

def chunk_19 : List Nat := [
  0, 104773200, 0, 81534600, 43545600, 0, 43545600, 75978000, 0, 78416100, 0,
  0, 0, 172141200, 0, 0, 104761440, 0, 43545600, 0, 0, 348364800,
  0, 0, 280143360, 0, 0, 214956000, 80740800, 0, 0, 100185750, 0,
  0, 87091200, 0, 313588800, 140842800, 0, 82464480, 0, 0, 211901760, 104696550,
  0, 0, 107474850, 0, 81534600, 83916000, 0, 43545600, 140729400, 0, 0]

def chunk_20 : List Nat := [
  0, 0, 214956000, 70723800, 0, 0, 0, 0, 69468840, 75511800, 0,
  0, 140071680, 0, 281685600, 0, 0, 68535936, 156794400, 0, 0, 105950880,
  0, 75433680, 43545600, 0, 195955200, 0, 0, 281685600, 0, 0, 208918080,
  0, 0, 0, 62850816, 0, 70723800, 86751000, 0, 0, 140842800, 0,
  0, 0, 0, 209546400, 0, 0, 0, 104773200, 0, 81534600, 43545600]

def chunk : Nat → List Nat
  | 0 => chunk_0
  | 1 => chunk_1
  | 2 => chunk_2
  | 3 => chunk_3
  | 4 => chunk_4
  | 5 => chunk_5
  | 6 => chunk_6
  | 7 => chunk_7
  | 8 => chunk_8
  | 9 => chunk_9
  | 10 => chunk_10
  | 11 => chunk_11
  | 12 => chunk_12
  | 13 => chunk_13
  | 14 => chunk_14
  | 15 => chunk_15
  | 16 => chunk_16
  | 17 => chunk_17
  | 18 => chunk_18
  | 19 => chunk_19
  | 20 => chunk_20
  | _ => []

def numerator (r : Nat) : Nat := (chunk (r / 55)).getD (r % 55) 0

def unit (r : Nat) : Bool := Nat.gcd r modulus == 1

def successor (r m : Nat) : Nat := (m * r + (modulus - 1)) % modulus

def edgeGuard (r m : Nat) : Bool :=
  if m < 2 || m % 2 != 0 then true
  else !unit (successor r m) ||
    decide (denominator + numerator (successor r m) ≤ m * numerator r)

def rowGuard (r : Nat) : Bool :=
  if unit r then
    decide (2 * denominator ≤ cutoff * numerator r) &&
    decide (numerator r ≤ denominator) &&
    (List.range cutoff).all (edgeGuard r)
  else decide (numerator r = 0)

def tableCheck : Bool :=
  (List.range 21).all (fun b => decide ((chunk b).length = 55)) && (List.range modulus).all rowGuard

def blockCheck (b : Nat) : Bool :=
  (List.range 55).all (fun i => rowGuard (55 * b + i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_0_checked : blockCheck 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_1_checked : blockCheck 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_2_checked : blockCheck 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_3_checked : blockCheck 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_4_checked : blockCheck 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_5_checked : blockCheck 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_6_checked : blockCheck 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_7_checked : blockCheck 7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_8_checked : blockCheck 8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_9_checked : blockCheck 9 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_10_checked : blockCheck 10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_11_checked : blockCheck 11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_12_checked : blockCheck 12 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_13_checked : blockCheck 13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_14_checked : blockCheck 14 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_15_checked : blockCheck 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_16_checked : blockCheck 16 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_17_checked : blockCheck 17 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_18_checked : blockCheck 18 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_19_checked : blockCheck 19 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_20_checked : blockCheck 20 = true := by decide +kernel

theorem block_checked (b : Nat) (hb : b < 21) : blockCheck b = true := by
  by_cases h0 : b = 0
  · exact h0 ▸ block_0_checked
  by_cases h1 : b = 1
  · exact h1 ▸ block_1_checked
  by_cases h2 : b = 2
  · exact h2 ▸ block_2_checked
  by_cases h3 : b = 3
  · exact h3 ▸ block_3_checked
  by_cases h4 : b = 4
  · exact h4 ▸ block_4_checked
  by_cases h5 : b = 5
  · exact h5 ▸ block_5_checked
  by_cases h6 : b = 6
  · exact h6 ▸ block_6_checked
  by_cases h7 : b = 7
  · exact h7 ▸ block_7_checked
  by_cases h8 : b = 8
  · exact h8 ▸ block_8_checked
  by_cases h9 : b = 9
  · exact h9 ▸ block_9_checked
  by_cases h10 : b = 10
  · exact h10 ▸ block_10_checked
  by_cases h11 : b = 11
  · exact h11 ▸ block_11_checked
  by_cases h12 : b = 12
  · exact h12 ▸ block_12_checked
  by_cases h13 : b = 13
  · exact h13 ▸ block_13_checked
  by_cases h14 : b = 14
  · exact h14 ▸ block_14_checked
  by_cases h15 : b = 15
  · exact h15 ▸ block_15_checked
  by_cases h16 : b = 16
  · exact h16 ▸ block_16_checked
  by_cases h17 : b = 17
  · exact h17 ▸ block_17_checked
  by_cases h18 : b = 18
  · exact h18 ▸ block_18_checked
  by_cases h19 : b = 19
  · exact h19 ▸ block_19_checked
  have he : b = 20 := by omega
  exact he ▸ block_20_checked

theorem row_checked (r : Nat) (hr : r < modulus) : rowGuard r = true := by
  have hb : r / 55 < 21 := by unfold modulus at hr; omega
  have hi : r % 55 < 55 := Nat.mod_lt r (by decide)
  have hrow := List.all_eq_true.mp (block_checked (r / 55) hb)
    (r % 55) (List.mem_range.mpr hi)
  have he : 55 * (r / 55) + r % 55 = r := by omega
  simpa only [he] using hrow

theorem table_checked : tableCheck = true := by
  unfold tableCheck
  rw [Bool.and_eq_true]
  constructor
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro r hr
    exact row_checked r (List.mem_range.mp hr)

end SevenResidueTableData

end

section

/-
Soundness of the modulus-1155 coefficient table for prime path edges.
The finite certificate is checked in `SevenResidueTableData`; the generic
positive-denominator step is `SevenResiduePotential.coefficientWeight_step`.
The accepted path-product framework is credited to the Erdos1052 reductions
and @nocluetoday PR #52334. This module proves the local bounds and edge;
it does not assert a completed search certificate or the catalog target.
-/

open SevenResidueTableData SevenResiduePotential

namespace SevenResidueTableSound

abbrev RowsValid := ∀ r, r < modulus → rowGuard r = true

def alphaAt (r : ℕ) : ℚ := (numerator r : ℚ) / (denominator : ℚ)

def coefficient (q : ℕ) : ℚ :=
  if unit (q % modulus) then alphaAt (q % modulus) else 1

def weight (q : ℕ) : ℚ := coefficientWeight (q : ℚ) (coefficient q)

private theorem denom_pos : (0 : ℚ) < (denominator : ℚ) := by decide

private theorem row_parts (rows : RowsValid) {r : ℕ} (hr : r < modulus)
    (hu : unit r = true) :
    (2 * denominator ≤ cutoff * numerator r ∧ numerator r ≤ denominator) ∧
      (List.range cutoff).all (edgeGuard r) = true := by
  have h := rows r hr
  simpa only [rowGuard, hu, if_true, Bool.and_eq_true, decide_eq_true_eq] using h

theorem alphaAt_bounds (rows : RowsValid) {r : ℕ} (hr : r < modulus)
    (hu : unit r = true) : 2 / 16 ≤ alphaAt r ∧ alphaAt r ≤ 1 := by
  obtain ⟨⟨hl,hh⟩,_⟩ := row_parts rows hr hu
  have hcast : (2 : ℚ) * denominator ≤ 16 * (numerator r : ℚ) := by
    change 2 * denominator ≤ 16 * numerator r at hl
    exact_mod_cast hl
  have hcast' : (numerator r : ℚ) ≤ denominator := by exact_mod_cast hh
  unfold alphaAt
  constructor
  · rw [le_div_iff₀ denom_pos]
    linarith only [hcast]
  · rw [div_le_iff₀ denom_pos, one_mul]
    exact hcast'

private theorem checked_finite_edge (rows : RowsValid) {r m : ℕ}
    (hr : r < modulus) (hu : unit r = true) (hm : 2 ≤ m)
    (hmE : m % 2 = 0) (hmK : m < cutoff)
    (hsu : unit (successor r m) = true) :
    1 + alphaAt (successor r m) ≤ (m : ℚ) * alphaAt r := by
  have h := List.all_eq_true.mp (row_parts rows hr hu).2 m (List.mem_range.mpr hmK)
  have hnat : denominator + numerator (successor r m) ≤ m * numerator r := by
    simpa [edgeGuard, Nat.not_lt.mpr hm, hmE, hsu] using h
  have hrat : (denominator : ℚ) + numerator (successor r m) ≤ m * (numerator r : ℚ) := by
    exact_mod_cast hnat
  unfold alphaAt
  rw [← mul_div_assoc, le_div_iff₀ denom_pos, add_mul, div_mul_cancel₀ _ denom_pos.ne', one_mul]
  exact hrat

private theorem residue_lt (q : ℕ) : q % modulus < modulus :=
  Nat.mod_lt _ (by decide)

theorem coefficient_bounds (rows : RowsValid) (q : ℕ) :
    0 ≤ coefficient q ∧ coefficient q ≤ 1 := by
  unfold coefficient
  split_ifs with hu
  · obtain ⟨hl,hh⟩ := alphaAt_bounds rows (residue_lt q) hu
    exact ⟨le_trans (by norm_num : (0 : ℚ) ≤ 2 / 16) hl, hh⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem weight_bounds_of_rows (rows : RowsValid) {q : ℕ} (hq : 2 ≤ q) :
    1 + 1 / (q : ℚ) ≤ weight q ∧ weight q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) :=
  coefficientWeight_bounds (by exact_mod_cast hq) (coefficient_bounds rows q).1
    (coefficient_bounds rows q).2

theorem weight_of_nonunit {q : ℕ} (hq : unit (q % modulus) = false) :
    weight q = ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
  simp only [weight, coefficient, hq, Bool.false_eq_true, if_false, coefficientWeight]

private theorem unit_of_prime_large {p : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p) :
    unit (p % modulus) = true := by
  have hnd : ¬ p ∣ modulus := by
    intro hd
    change p ∣ (3 * 5 * 7 * 11 : ℕ) at hd
    rcases hp.dvd_mul.mp hd with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · exact (not_le_of_gt (show 12 < p from hp13)) ((Nat.le_of_dvd (by decide : 0 < 3) h).trans (by decide))
        · exact (not_le_of_gt (show 12 < p from hp13)) ((Nat.le_of_dvd (by decide : 0 < 5) h).trans (by decide))
      · exact (not_le_of_gt (show 12 < p from hp13)) ((Nat.le_of_dvd (by decide : 0 < 7) h).trans (by decide))
    · exact (not_le_of_gt (show 12 < p from hp13)) ((Nat.le_of_dvd (by decide : 0 < 11) h).trans (by decide))
  have hc : Nat.Coprime p modulus := hp.coprime_iff_not_dvd.mpr hnd
  apply beq_iff_eq.mpr
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact hc

private theorem unit_prime_at_least_seven {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hu : unit (q % modulus) = true) : 7 ≤ q := by
  have hne5 : q ≠ 5 := by rintro rfl; exact (by decide : ¬ unit (5 % modulus) = true) hu
  have hne6 : q ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hq
  omega

private theorem even_quotient {q p : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : q ∣ p + 1) :
    ∃ m, 2 ≤ m ∧ m % 2 = 0 ∧ p + 1 = m * q := by
  have hq2 : q ≠ 2 := by omega
  have htwo : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact (hp2 h).elim
    · omega
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr hq2.symm
  obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd htwo hd
  have hkpos : 0 < k := by
    by_contra hn
    have hk0 : k = 0 := by omega
    simp [hk0] at hk
  exact ⟨2*k, by omega, by simp, by simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hk⟩

theorem successor_eq_residue {q p m : ℕ} (he : p + 1 = m * q) :
    successor (q % modulus) m = p % modulus := by
  unfold successor
  rw [← Nat.mod_add_mod (m * (q % modulus)) modulus (modulus - 1), Nat.mul_mod_mod,
    Nat.mod_add_mod, ← he]
  have hadd : p + 1 + (modulus - 1) = p + modulus := by
    rw [Nat.add_assoc]; rfl
  rw [hadd, Nat.add_mod_right]

theorem weight_step_of_rows (rows : RowsValid) {q p : ℕ}
    (hq : q.Prime) (hq5 : 5 ≤ q) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : q ∣ p + 1) :
    (1 + 1 / (q : ℚ)) * weight p ≤ weight q := by
  obtain ⟨m, hm, hEven, he⟩ := even_quotient hq hq5 hp hp2 hd
  have hmrat : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have heRat : (p : ℚ) + 1 = (m : ℚ) * (q : ℚ) := by exact_mod_cast he
  apply coefficientWeight_step (m := (m : ℚ)) (by exact_mod_cast hq.two_le)
    (by exact_mod_cast hp.two_le) (coefficient_bounds rows q).2
    (coefficient_bounds rows p).2 heRat
  cases hu : unit (q % modulus) with
  | false =>
    rw [show coefficient q = 1 by simp [coefficient, hu], mul_one]
    linarith only [(coefficient_bounds rows p).2, hmrat]
  | true =>
    have hq7 := unit_prime_at_least_seven hq hq5 hu
    have hm2q : 2 * q ≤ m * q := Nat.mul_le_mul_right q hm
    have hp13 : 13 ≤ p := by omega
    have hpU := unit_of_prime_large hp hp13
    rw [show coefficient q = alphaAt (q % modulus) by simp [coefficient, hu],
      show coefficient p = alphaAt (p % modulus) by simp [coefficient, hpU]]
    by_cases hsmall : m < cutoff
    · have hs := successor_eq_residue he
      have hedge := checked_finite_edge rows (residue_lt q) hu hm hEven hsmall (hs ▸ hpU)
      simpa only [hs] using hedge
    · apply coefficient_tail_guard (k := 16) (by decide)
      · have hlarge : 16 ≤ m := Nat.le_of_not_gt hsmall
        exact_mod_cast hlarge
      · exact (alphaAt_bounds rows (residue_lt q) hu).1
      · exact (alphaAt_bounds rows (residue_lt p) hpU).2

theorem weight_bounds {q : ℕ} (hq : 2 ≤ q) :
    1 + 1 / (q : ℚ) ≤ weight q ∧ weight q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) :=
  weight_bounds_of_rows row_checked hq

theorem weight_step {q p : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : q ∣ p + 1) :
    (1 + 1 / (q : ℚ)) * weight p ≤ weight q :=
  weight_step_of_rows row_checked hq hq5 hp hp2 hd

end SevenResidueTableSound

end

section

/-
A parameterized endpoint-weight bound for the high exponent-seven checker.
The partition into anchor, three, and Mersenne roots is the verified
SevenHighStrong proof, adapted from the credited PR #52334 path framework.
This version keeps the valid path weight, the finitely priced endpoint
classes, and the Mersenne product bound explicit. It does not assume that
any concrete certificate is accepted.
-/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open SevenHigh SevenHighStrong

namespace SevenHighEnvelope

theorem root_mass {P : Finset ℕ} {m N : ℕ} {X : List ℕ}
    (C : Ctx P m) (state : St P X [3] N)
    (β W : ℕ → ℚ) (W3 T : ℚ)
    (hbase : ∀ q ∈ P, 1 + 1 / (q : ℚ) ≤ β q)
    (hedge : ∀ c ∈ P, ∀ p ∈ P, c ≠ 3 → c ∣ p+1 →
      (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (hW : ∀ c ∈ opens X, 1 ≤ W c) (hW3 : 1 ≤ W3)
    (ha : ∀ q ∈ P, q ∉ X → fromPrefix X q → ∀ c ∈ opens X, c ∣ q+1 → β q ≤ W c)
    (hb : ∀ q ∈ P, q ∉ X → (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c = 3) →
      3 ∣ q+1 → β q ≤ W3)
    (htail : ∀ Q : Finset ℕ, Q ⊆ P → (∀ q ∈ Q, q ∉ X) →
      (∀ q ∈ Q, ∃ k : ℕ, q+1 = 2^k) → (∏ q ∈ Q, β q) ≤ T) :
    (∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (∏ c ∈ (opens X).toFinset, W c) * W3 ^ threeCapacity X * T := by
  classical
  have hstate := state
  obtain ⟨hXP,hXn,-,hcl⟩ := state
  obtain ⟨g,hg⟩ := preferred_child X
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g β (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => hbase q (hQP q hq))
    (fun q hq hgq => by
      obtain ⟨_, _, hc3, hcP, _⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact hedge (g q) hcP q (hQP q hq) hc3 (hg q).1)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ (opens) X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine (mem_opens) hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hSource : ∀ q ∈ R, fromPrefix X q := by
    intro q hq
    apply (hg q).2.2.2
    by_cases hh : g q = 1
    · exact Or.inl hh
    · exact Or.inr (List.mem_filter.mp (hA q hq hh)).1
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ β q := fun q hq =>
    (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hbase q (hRP q hq))
  let A := R.filter (fun q => g q ≠ 1)
  have hsub : A.image g ⊆ ((opens) X).toFinset := by
    intro c hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hq',hg'⟩ := Finset.mem_filter.mp hq
    exact List.mem_toFinset.mpr (hA q hq' hg')
  have hinj : Set.InjOn g ↑A := by
    intro q hq q' hq' he
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
    obtain ⟨hc,hc2,hcz,-,-⟩ := hgp q (hRP q hqR) h1
    exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hprodA : ∏ q ∈ A, β q ≤ ∏ c ∈ ((opens) X).toFinset, W c := by
    calc
      _ ≤ ∏ q ∈ A, W (g q) := by
        apply Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
        intro q hq
        obtain ⟨hqR,hgq⟩ := Finset.mem_filter.mp hq
        have hc := hA q hqR hgq
        exact ha q (hRP q hqR) (hQX q (hRQ q hqR)) (hSource q hqR) _ hc (hg q).1
      _ = ∏ c ∈ A.image g, W c := (Finset.prod_image (f := fun c => W c) hinj).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun c hc => (zero_le_one.trans (hW c (List.mem_toFinset.mp (hsub hc)))))
        (fun c hc _ => hW c (List.mem_toFinset.mp hc))
  have hledB : ¬ 3 ^ 8 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5 h6 h7
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h6))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h7))
    · exact pow_mul_dvd (by clear * - hlt; omega : 8 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      β q ≤ T := by
    apply htail _
    · intro q hq
      exact hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · intro q hq
      exact hQX q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
    · exact hpow
  let B := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q+1)
  have hBP : B ⊆ P := fun q hq =>
    hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hBX : ∀ q ∈ B, q ∉ X := fun q hq =>
    hQX q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hthreeB : ∀ q ∈ B, 3 ∣ q + 1 := fun q hq => (Finset.mem_filter.mp hq).2
  have hweightB : ∀ q ∈ B, β q ≤ W3 := by
    intro q hq
    obtain ⟨ha', h3⟩ := Finset.mem_filter.mp hq
    obtain ⟨hR, hgq⟩ := Finset.mem_filter.mp ha'
    exact hb q (hRP q hR) (hQX q (hRQ q hR))
      (fun c hc hc2 hdiv => Finset.mem_singleton.mp
        ((hg q).2.1 (not_not.mp hgq) c hc hc2 hdiv)) h3
  have hnonnegB : ∀ q ∈ B, 0 ≤ β q := fun q hq =>
    hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hprodB : ∏ q ∈ B, β q ≤ W3 ^ threeCapacity X := by
    cases hs : X.any seedResidues with
    | true =>
      have hpow := (SevenReservedTail.prod_le_pow_card B β W3
        hnonnegB hweightB).trans (pow_le_pow_right₀ hW3 hcardB)
      simpa [threeCapacity, hs] using hpow
    | false =>
      have hcase := SevenReservedTail.reserved_three_budget C hstate
        (by change X.any SevenHigh.seedResidues = false; exact hs) hBP hBX hthreeB
      have hsmall : B.card + 1 ≤ ledgerLeft X := by
        rcases hcase with hc | ⟨r, hrB, _, hrmod, _, _⟩
        · exact hc
        · exact (seed_not_three_bottom C (hBP hrB) hrmod (by
            intro c hc hc2 hdiv
            have hg1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hrB).1).2
            exact Finset.mem_singleton.mp
              ((hg r).2.1 (not_not.mp hg1) c hc hc2 hdiv))).elim
      have hcard : B.card ≤ ledgerLeft X - 1 := by clear * - hsmall; omega
      have hbound := (SevenReservedTail.prod_le_pow_card B β W3
        hnonnegB hweightB).trans (pow_le_pow_right₀ hW3 hcard)
      simpa [threeCapacity, hs] using hbound
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    β
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    β
  apply hpath.trans
  rw [← hsplit1, ← hsplit2, ← mul_assoc]
  have ha0 : 0 ≤ ∏ c ∈ ((opens) X).toFinset, W c :=
    Finset.prod_nonneg fun c hc => zero_le_one.trans (hW c (List.mem_toFinset.mp hc))
  have hb0 : 0 ≤ W3 ^ threeCapacity X := pow_nonneg (zero_le_one.trans hW3) _
  exact mul_le_mul (mul_le_mul hprodA hprodB
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) ha0) hprodC
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) (mul_nonneg ha0 hb0)

end SevenHighEnvelope

end

section

/- Modulus-1155 finite-window endpoint envelope, for the exact High context.
The table and local mod-three potential each satisfy the prime edge bound.
The candidate maximum is necessary because the table is not monotone in the
prime label. This is a development module for a stronger arithmetic checker. -/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open SevenHigh SevenHighStrong SevenCandidateWindow

namespace SevenHighGlobal

def β (q : ℕ) : ℚ := min (SevenResidueTableSound.weight q) (SevenModThreePotential.weight q)

theorem lower {q : ℕ} (hq : 2 ≤ q) : 1 + 1/(q : ℚ) ≤ β q :=
  le_min (SevenResidueTableSound.weight_bounds hq).1 (SevenModThreePotential.weight_bounds hq).1

theorem one_le {q : ℕ} (hq : 2 ≤ q) : 1 ≤ β q := by
  have h : (0 : ℚ) ≤ 1/(q : ℚ) := by positivity
  linarith [lower hq]

theorem upper {q : ℕ} (hq : 2 ≤ q) : β q ≤ pathWeight q :=
  (min_le_left _ _).trans (SevenResidueTableSound.weight_bounds hq).2

theorem step {q p : ℕ} (hq : q.Prime) (h5 : 5 ≤ q)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : q ∣ p+1) :
    (1 + 1/(q : ℚ)) * β p ≤ β q :=
  SevenResiduePotential.min_preserves_step (by positivity)
    (SevenResidueTableSound.weight_step hq h5 hp hp2 hd)
    (SevenModThreePotential.weight_step hq (by omega) hp hp2 hd)

def anchorW (xs : List ℕ) (V c : ℕ) : ℚ :=
  envelope (pathWeight V) β (xs.filter (fun p => (p+1)%c == 0))

def threeW (xs O : List ℕ) (V : ℕ) : ℚ :=
  envelope (SevenModThreePotential.threeWeight V) β
    (xs.filter (fun p => noOpen O p && (p+1)%3 == 0))

def twoCandidates (xs O : List ℕ) : List ℕ :=
  xs.filter (fun p => noOpen O p && (p+1)%3 != 0)

def C4 (V : ℕ) : ℚ := 3*((V : ℚ)+1)/(3*(V : ℚ)-5)

def twoW (xs O : List ℕ) (V : ℕ) : ℚ :=
  min (C4 (twoCut xs O V)) ((∏ q ∈ (twoCandidates xs O).toFinset, β q) * C4 V)

def remaining (X : List ℕ) (L V : ℕ) : ℚ :=
  let xs := possibleRoots X L V
  let O := opens X
  (∏ c ∈ O.toFinset, anchorW xs V c) * (threeW xs O V)^threeCapacity X * twoW xs O V

theorem cut_mass {P : Finset ℕ} {m L V : ℕ} {X : List ℕ}
    (C : Ctx P m) (st : St P X [3] L) (hL : 5 ≤ L) (hV : L ≤ V) :
    (∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1/(p : ℚ))) ≤ remaining X L V := by
  classical
  let xs := possibleRoots X L V
  let O := opens X
  have hV5 := hL.trans hV
  have hV2 : 2 ≤ V := by omega
  have hxs : ∀ p ∈ xs, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have capA (c : ℕ) : 1 ≤ anchorW xs V c :=
    (pathWeight_one hV2).trans (fallback_le _ _ _)
  have cap3 : 1 ≤ threeW xs O V :=
    (SevenModThreePotential.threeWeight_one hV2).trans (fallback_le _ _ _)
  change _ ≤ (∏ c ∈ O.toFinset, anchorW xs V c) * (threeW xs O V)^threeCapacity X * twoW xs O V
  apply SevenHighEnvelope.root_mass C st β (anchorW xs V) (threeW xs O V) (twoW xs O V)
  · exact fun q hq => lower (C.hP q hq).1.two_le
  · intro c hc p hp hc3 hd
    have hc2 := (C.hP c hc).2
    have hcPrime := (C.hP c hc).1
    have h5 : 5 ≤ c := by
      by_contra! hlt
      interval_cases c <;> first | exact hc2 rfl | exact hc3 rfl | exact (by decide : ¬ Nat.Prime _) hcPrime
    exact step hcPrime h5 (C.hP p hp).1 (C.hP p hp).2 hd
  · exact fun c _ => capA c
  · exact cap3
  · intro q hq hx hsrc c _ hd
    apply finite_or_tail (V := V)
    · intro hsmall
      exact List.mem_filter.mpr ⟨root_mem C st hq hx hsrc hsmall, beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)⟩
    · intro hlarge
      exact (upper (C.hP q hq).1.two_le).trans (B_anti hV2 hlarge)
  · intro q hq hx h3 hd
    have hsrc : fromPrefix X q := fun c hc hc2 hc3 hdiv => (hc3 (h3 c hc hc2 hdiv)).elim
    apply finite_or_tail (V := V)
    · intro hsmall
      apply List.mem_filter.mpr
      refine ⟨root_mem C st hq hx hsrc hsmall, ?_⟩
      simp [O, closed_filter C st h3, Nat.mod_eq_zero_of_dvd hd]
    · intro hlarge
      have hb : β q ≤ SevenModThreePotential.weight q := min_le_right _ _
      rw [SevenModThreePotential.weight_eq_three_of_dvd hd] at hb
      exact hb.trans (SevenModThreePotential.threeWeight_anti hV2 hlarge)
  · intro Q hQP hQX hpow
    have hno : ∀ q ∈ Q, ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ q+1 := by
      intro q hq c hc hc2 hd
      obtain ⟨k,hk⟩ := hpow q hq
      rw [hk] at hd
      exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow hd))
    have hsource : ∀ q ∈ Q, fromPrefix X q := fun q hq c hc hc2 _ hd => (hno q hq c hc hc2 hd).elim
    have hfilter : ∀ q ∈ Q, (noOpen O q && (q+1)%3 != 0) = true := by
      intro q hq
      have h3 : (q+1)%3 ≠ 0 := fun hz => hno q hq 3 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero hz)
      simp [O, closed_filter C st (fun c hc hc2 hd => (hno q hq c hc hc2 hd).elim), h3]
    have hS : ∀ q ∈ Q, q < V → q ∈ (twoCandidates xs O).toFinset := by
      intro q hq hlt
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨root_mem C st (hQP hq) (hQX q hq) (hsource q hq) hlt, hfilter q hq⟩)
    have hp : ∀ q ∈ Q, q.Prime := fun q hq => (C.hP q (hQP hq)).1
    have h3 : ∀ q ∈ Q, q ≠ 3 := fun q hq he => st.2.2.1 3 (by simp) (he ▸ hQP hq)
    have hcap : 5 ≤ twoCut xs O V := first_ge hV5 hxs
    have hqcap : ∀ q ∈ Q, twoCut xs O V ≤ q := fun q hq =>
      first_bound_of_root C st (hQP hq) (hQX q hq) (hsource q hq) (hfilter q hq)
    apply le_min
    · refine (Finset.prod_le_prod (fun q hq => zero_le_one.trans (one_le (hp q hq).two_le))
        (fun q hq => upper (hp q hq).two_le)).trans ?_
      exact SevenMersenneTail.mersenne_tail_bound Q _ (by omega) hqcap hp h3 hpow
    · apply mersenne_window_product (by omega) hS _
        (fun q hq => zero_le_one.trans (one_le (hp q hq).two_le))
        (fun q hq _ => upper (hp q hq).two_le) hp h3 hpow
      intro q hq
      have hs := (List.mem_filter.mp (List.mem_toFinset.mp hq)).1
      exact one_le ((by decide : 2 ≤ 5).trans (hxs q hs))


/-- Conservative upper abundance at a checked cutoff. -/
def upperMass (X : List ℕ) (L V : ℕ) : ℚ :=
  (1 + 1/(2 : ℚ)^256) * (2188/2187) * ((succProd X : ℚ)/X.prod) * remaining X L V

def sharpOk (X : List ℕ) (L V : ℕ) : Bool :=
  decide (5 ≤ L ∧ L ≤ V ∧ upperMass X L V < 2)

theorem sharp_kill {m L V : ℕ} {P : Finset ℕ} {X : List ℕ} (C : Ctx P m)
    (st : St P X [3] L) (h : sharpOk X L V = true) : False := by
  classical
  obtain ⟨hL, hV, hlt⟩ := of_decide_eq_true h
  have hmass := cut_mass C st hL hV
  have hXP : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (st.1 x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext p
    rw [Finset.mem_filter,List.mem_toFinset]
    exact ⟨fun hh => hh.2, fun hh => ⟨st.1 p hh,hh⟩⟩
  have hprod := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1+1/(p:ℚ))
  rw [hfil, List.prod_toFinset _ st.2.1, weight_list X hXP] at hprod
  have hbal := balance_q C
  rw [← hprod] at hbal
  have hm : 1+1/(2:ℚ)^m ≤ 1+1/(2:ℚ)^256 := add_le_add_right
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)) _
  have hbound : (1 + 1/(2:ℚ)^m) * (2188/2187) *
      (((succProd X : ℚ)/X.prod) * ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ))) ≤
      upperMass X L V := by
    calc
      _ ≤ (1 + 1/(2:ℚ)^256) * (2188/2187) *
          (((succProd X : ℚ)/X.prod) * remaining X L V) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hm (by norm_num))
          (mul_le_mul_of_nonneg_left hmass (by positivity)) _ (by positivity)
        apply mul_nonneg (by positivity)
        exact Finset.prod_nonneg fun p _ => by positivity
      _ = _ := by unfold upperMass; ring
  exact (not_lt_of_ge (hbal ▸ hbound)) hlt

def sharpCheck (holes : List (List ℕ × ℕ)) :
    ℕ → List ℕ → ℕ → SharpCert → Bool
  | 0, _, _, _ => false
  | _ + 1, X, N, .cut => holes.any (fun h => h.1 == X && h.2 == N)
  | f + 1, X, N, .node U V branches =>
    let O := (opens) X
    let S := succProd X
    let Z := X.prod
    (sharpOk) X U V && (N == U ||
      ((rangeCandidates (X.any seedResidues) O S N U).all (fun p => fastSkip (X.filter (fun q => decide (N ≤ q))) S Z p || branches.any (fun b => b.1 == p)) &&
        branches.all (fun b => (sharpCheck) holes f (b.1 :: X) (b.1 + 1) b.2)))

theorem sharpSound {m : ℕ} {P : Finset ℕ} (C : (Ctx) P m)
    (holes : List (List ℕ × ℕ)) (hh : ∀ X N, (X,N) ∈ holes → St P X [3] N → False) :
    ∀ f X N cert, (sharpCheck) holes f X N cert = true → St P X [3] N → False := by
  classical
  intro f
  induction f with
  | zero => intro X N cert hv; simp [sharpCheck] at hv
  | succ f ih =>
    intro X N cert hv hs
    cases cert with
    | cut =>
      obtain ⟨⟨A,B⟩, hb, eq⟩ := List.any_eq_true.mp hv
      simp only [Bool.and_eq_true, beq_iff_eq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact hh _ _ hb hs
    | node U V branches =>
      unfold sharpCheck at hv
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
      obtain ⟨hlow, he | ⟨hcover,hchild⟩⟩ := hv
      · subst U
        exact (sharp_kill) C hs hlow
      by_cases existsMissing : ∃ p, p ∈ P ∧ p ∉ X ∧ p < U
      · let p := Nat.find existsMissing
        obtain ⟨hpP, hpX, hpU⟩ := Nat.find_spec existsMissing
        have hpN : N ≤ p := by
          by_contra! h
          exact hpX (hs.2.2.2 p hpP h)
        have prior : ∀ q ∈ P, q < p → q ∈ X := by
          intro q hq hlt
          by_contra hqx
          exact Nat.find_min existsMissing hlt ⟨hq, hqx, by omega⟩
        have stp : St P X [3] p := ⟨hs.1, hs.2.1, hs.2.2.1, prior⟩
        have hlist := (leastCandidate) C stp hpP hpX hpN hpU
        have hcovered := List.all_eq_true.mp hcover _ hlist
        rw [(skip_false) C hs hpP hpX (fun q hq => (List.mem_filter.mp hq).1), Bool.false_or] at hcovered
        obtain ⟨⟨q,t⟩, hb, hq⟩ := List.any_eq_true.mp hcovered
        simp only [beq_iff_eq] at hq
        subst q
        have hnext := incl stp hpP hpX
        refine ih _ _ _ (List.all_eq_true.mp hchild _ hb) ⟨hnext.1, hnext.2.1, hnext.2.2.1, ?_⟩
        intro q hq hlt
        by_cases he : q = p
        · simp [he]
        · exact List.mem_cons_of_mem _ (prior q hq (by omega))
      · apply sharp_kill (X := X) (L := U) C _ hlow
        refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
        intro q hq hlt
        by_contra hqx
        exact existsMissing ⟨q,hq,hqx,hlt⟩

end SevenHighGlobal

end

section

/-
# Packed certificates with implicit branch candidates

The natural-number varint reader and recursive buffer threading are adapted
from @nocluetoday's FiveHigh.readVar/decodeCert in open-math-agents PR #52334,
immutable source head 437342f54bc5f1b4e2771b7175215298c7bbe742.

This format stores exact cutoff differences and obtains branch primes from
the original checker functions. It does not change sharpCheck or its
soundness theorem. Every decoded certificate must independently pass that
checker. The bound window multiplier is an explicit decoder parameter.
-/


namespace SevenHigh.Packing

/-- Read an unsigned base-128 varint from a little-endian natural buffer. -/
def readVar : Nat → Nat → Nat × Nat
  | 0, buf => (0, buf)
  | fuel + 1, buf =>
    let byte := buf % 256
    let rest := buf / 256
    if byte < 128 then (byte, rest) else
      let next := readVar fuel rest
      (byte - 128 + 128 * next.1, next.2)

/-- Insert a natural number into an ordered list, dropping an existing copy.
This structural routine is transparent to kernel reduction. -/
def insertPrime (p : Nat) : List Nat → List Nat
  | [] => [p]
  | q :: qs =>
    if p < q then p :: q :: qs else if p == q then q :: qs else q :: insertPrime p qs

/-- Exactly the candidate branches retained by the computational checker,
sorted and deduplicated for a deterministic packed representation. -/
def branchPrimes (X : List Nat) (N U : Nat) : List Nat :=
  let candidates := rangeCandidates (X.any seedResidues) (opens X) (succProd X) N U
  let known := X.filter (fun q => decide (N ≤ q))
  (candidates.filter (fun p => !fastSkip known (succProd X) X.prod p)).foldl
    (fun out p => insertPrime p out) []

/-- Decode a packed tree. Low-bit tags are: `0`, a terminal node at the current
cutoff; `10`, a hole; `11`, an exact varint cutoff difference followed by one
recursive encoding for each implicitly computed branch prime. Tags are listed
in consumption order, so the first bit is the least significant bit.

Truncation or insufficient fuel cannot bypass the checker: the result is still
an ordinary SharpCert, and a cut is accepted only at an explicitly listed hole.
-/
def decodePacked (windowMultiplier : Nat) :
    Nat → List Nat → Nat → Nat → SharpCert × Nat
  | 0, _, _, buf => (.cut, buf)
  | fuel + 1, X, N, buf =>
    if buf % 2 == 0 then (.node N (windowMultiplier * N) [], buf / 2) else
      let rest := buf / 2
      if rest % 2 == 0 then (.cut, rest / 2) else
        let delta := readVar 24 (rest / 2)
        let U := N + delta.1
        let init : List (Nat × SharpCert) × Nat := ([], delta.2)
        let result := (branchPrimes X N U).foldl (fun state p =>
          let child := decodePacked windowMultiplier fuel (p :: X) (p + 1) state.2
          ((p, child.1) :: state.1, child.2)) init
        (.node U (windowMultiplier * U) result.1.reverse, result.2)

end SevenHigh.Packing
end

section

/- Transparent decoder for bounded high-exponent rank certificates.
The threshold-five code, rounded rough ceiling, and first-omitted candidate
convention follow the fleet's frozen `rank_cutoff_experiment.py`. A decoded
tree is ordinary `SevenHigh.SharpCert` and must pass the existing Strong
checker. Neither the rough guard nor the decoder is trusted for soundness. -/

namespace SevenHigh.RankPacking
open SevenHigh.Packing

/-- Count zero bits up to a limit; a terminating one is consumed if present. -/
def zeros : Nat → Nat → Nat × Nat
  | 0, buf => (0, buf)
  | fuel + 1, buf => if buf % 2 == 1 then (0, buf / 2) else
    let r := zeros fuel (buf / 2)
    (r.1 + 1, r.2)

inductive Code where
  | rank (k : Nat)
  | explicitDelta (delta : Nat)

def readCode (buf : Nat) : Code × Nat :=
  let pref := zeros 5 buf
  if pref.1 < 5 then (.rank pref.1, pref.2) else
    let b := pref.2 / 2
    if pref.2 % 2 == 1 then
      let g := zeros 64 b
      let size := 2 ^ g.1
      (.rank (5 + size + g.2 % size - 1), g.2 / size)
    else if b % 2 == 0 then (.explicitDelta 0, b / 2) else
      let rest := b / 2
      (.explicitDelta ((rest % 256) * 2 ^ ((rest / 256) % 64)), rest / 16384)

def rough (X : List Nat) (L : Nat) : Bool :=
  let W := (opens X).map (fun p => max L (2*p - 1)) ++ List.replicate (ledgerLeft X) L
  Nat.blt ((2^256 + 1)*2188*succProd X*succProd W*(L+1))
    (2*2^256*2187*X.prod*precProd W*(L-3))

def ceiling (X : List Nat) : Nat → Nat → Nat
  | 0, h => h
  | fuel+1, h => if rough X h then h else ceiling X fuel (2*h)

def roundCeiling (N U : Nat) : Nat :=
  if U ≤ N then U else
    let d := U-N
    let unit := 2^((d.log2+1)-8)
    let m := (d+unit-1)/unit
    let u := if 255 < m then 2*unit else unit
    N+((d+u-1)/u)*u

def rankBound (window : Nat) (X : List Nat) (N k : Nat) : Nat :=
  if k == 0 && decide (5 ≤ N) && SevenHighStrong.sharpOk X N (window*N) then N else
    let H := roundCeiling N (ceiling X 512 (max 5 N))
    ((branchPrimes X N H)[k]?).getD H

def decode (window : Nat) : Nat → List Nat → Nat → Nat → SharpCert × Nat
  | 0, _, _, buf => (.cut, buf)
  | fuel+1, X, N, buf =>
    let r := readCode buf
    let U := match r.1 with
      | .rank k => rankBound window X N k
      | .explicitDelta d => N+d
    let init : List (Nat × SharpCert) × Nat := ([], r.2)
    let result := (branchPrimes X N U).foldl (fun st p =>
      let child := decode window fuel (p::X) (p+1) st.2
      ((p,child.1)::st.1,child.2)) init
    (.node U (window*U) result.1.reverse,result.2)

/-- A proof-only structural observation of exact bounds and child order. -/
def traceTree : Nat → SharpCert → List (Nat × Nat × List Nat)
  | 0, _ => []
  | _+1, .cut => []
  | fuel+1, .node U V children => (U,V,children.map Prod.fst) ::
    children.flatMap (fun b => traceTree fuel b.2)

end SevenHigh.RankPacking
end

section

/- Reconstruct a finite search certificate from a starting state and depth.
The final independent Strong checker validates every generated cutoff. The
bounded search is permitted to fail. The optional holes name states for a
separate mathematical proof, as in the original checker. -/

namespace SevenHigh.AutomaticCutoff
open SevenHigh.Packing
open SevenHigh.RankPacking

abbrev Guard := List Nat → Nat → Nat → Bool

/-- Search candidate boundaries. Test the initial lower bound first, so a
terminal state can finish without enumerating the rough upper window. -/
def boundaryCut (guard : Guard) (window : Nat) (X : List Nat) (N : Nat) : Nat :=
  let low := max 5 N
  let ok := fun u => guard X u (window * u)
  if ok low then low else
    let H := roundCeiling N (ceiling X 512 low)
    let candidates := branchPrimes X low H
    let boundaries := candidates.flatMap (fun p => [p, p + 1])
    (boundaries.find? ok).getD H

/-- Deterministic alternative using the frozen generator's quantized bisection. -/
def bisect (guard : Guard) (window : Nat) (X : List Nat) (N : Nat) :
    Nat → Nat → Nat → Nat
  | 0, low, _ => roundCeiling N low
  | fuel + 1, low, high =>
    if high ≤ low || roundCeiling N low == roundCeiling N high then roundCeiling N low else
      let mid := (low + high) / 2
      if guard X mid (window * mid) then bisect guard window X N fuel low mid
      else bisect guard window X N fuel (mid + 1) high

def gridCut (guard : Guard) (window : Nat) (X : List Nat) (N : Nat) : Nat :=
  let low := max 5 N
  if guard X low (window * low) then low else
    bisect guard window X N 512 low (ceiling X 512 low)

/-- Generate an ordinary certificate with no node-by-node serialized payload. -/
def tree (choose : List Nat → Nat → Nat) (window : Nat)
    (holes : List (List Nat × Nat)) : Nat → List Nat → Nat → SharpCert
  | 0, _, _ => .cut
  | fuel+1, X, N =>
    if holes.contains (X, N) then .cut else
      let U := choose X N
      .node U (window*U) ((branchPrimes X N U).map fun p =>
        (p, tree choose window holes fuel (p :: X) (p + 1)))

end SevenHigh.AutomaticCutoff
end

section

/-
# Packed certificates with implicit branch candidates

The natural-number varint reader and recursive buffer threading are adapted
from @nocluetoday's FiveHigh.readVar/decodeCert in open-math-agents PR #52334,
immutable source head 437342f54bc5f1b4e2771b7175215298c7bbe742.

This format stores exact cutoff differences and obtains branch primes from
the original checker functions. It does not change sharpCheck or its
soundness theorem. Every decoded certificate must independently pass that
checker. The bound window multiplier is an explicit decoder parameter.
-/


namespace SevenFixed.Packing

/-- Read an unsigned base-128 varint from a little-endian natural buffer. -/
def readVar : Nat → Nat → Nat × Nat
  | 0, buf => (0, buf)
  | fuel + 1, buf =>
    let byte := buf % 256
    let rest := buf / 256
    if byte < 128 then (byte, rest) else
      let next := readVar fuel rest
      (byte - 128 + 128 * next.1, next.2)

/-- Insert a natural number into an ordered list, dropping an existing copy.
This structural routine is transparent to kernel reduction. -/
def insertPrime (p : Nat) : List Nat → List Nat
  | [] => [p]
  | q :: qs =>
    if p < q then p :: q :: qs else if p == q then q :: qs else q :: insertPrime p qs

/-- Exactly the candidate branches retained by the computational checker,
sorted and deduplicated for a deterministic packed representation. -/
def branchPrimes (anchor : Nat) (X : List Nat) (N U : Nat) : List Nat :=
  let candidates := rangeCandidates (X.any seedResidues) (opens (anchor := anchor) X) (succProd X) N U
  let known := X.filter (fun q => decide (N ≤ q))
  (candidates.filter (fun p => !fastSkip known (succProd X) X.prod p)).foldl
    (fun out p => insertPrime p out) []

/-- Decode a packed tree. Low-bit tags are: `0`, a terminal node at the current
cutoff; `10`, a hole; `11`, an exact varint cutoff difference followed by one
recursive encoding for each implicitly computed branch prime. Tags are listed
in consumption order, so the first bit is the least significant bit.

Truncation or insufficient fuel cannot bypass the checker: the result is still
an ordinary SharpCert, and a cut is accepted only at an explicitly listed hole.
-/
def decodePacked (anchor windowMultiplier : Nat) :
    Nat → List Nat → Nat → Nat → SharpCert × Nat
  | 0, _, _, buf => (.cut, buf)
  | fuel + 1, X, N, buf =>
    if buf % 2 == 0 then (.node N (windowMultiplier * N) [], buf / 2) else
      let rest := buf / 2
      if rest % 2 == 0 then (.cut, rest / 2) else
        let delta := readVar 24 (rest / 2)
        let U := N + delta.1
        let init : List (Nat × SharpCert) × Nat := ([], delta.2)
        let result := (branchPrimes anchor X N U).foldl (fun state p =>
          let child := decodePacked anchor windowMultiplier fuel (p :: X) (p + 1) state.2
          ((p, child.1) :: state.1, child.2)) init
        (.node U (windowMultiplier * U) result.1.reverse, result.2)

end SevenFixed.Packing
end

namespace W99.Fixed
open SevenFixed

def rough (a : Nat) (X : List Nat) (L : Nat) : Bool :=
  let W := (opens (anchor := a) X).map (fun p => max L (2*p-1)) ++ List.replicate (ledgerLeft X) L
  Nat.blt ((2^256+1)*2188*succProd X*succProd W*(L+1))
    (2*2^256*2187*X.prod*precProd W*(L-3))

def ceiling (a : Nat) (X : List Nat) : Nat → Nat → Nat
  | 0, h => h
  | f+1, h => if rough a X h then h else ceiling a X f (2*h)

def boundary (a : Nat) (X : List Nat) (N : Nat) : Nat :=
  let low := max 5 N
  let ok := fun u => SevenFixedStrong.sharpOk (anchor := a) X u (16*u)
  if ok low then low else
    let H := SevenHigh.RankPacking.roundCeiling N (ceiling a X 512 low)
    let candidates := SevenFixed.Packing.branchPrimes a X low H
    ((candidates.flatMap (fun p => [p,p+1])).find? ok).getD H

def tree (a : Nat) (choose : List Nat → Nat → Nat) : Nat → List Nat → Nat → SharpCert
  | 0, _, _ => .cut
  | f+1, X,N =>
    let U := choose X N
    .node U (16*U) ((SevenFixed.Packing.branchPrimes a X N U).map fun p =>
      (p,tree a choose f (p::X) (p+1)))

end W99.Fixed

namespace W99.High
private def correctedCut (X : List Nat) (N : Nat) : Nat :=
  if N == 16382 && X == [16381,15607,8191,1951,1663,1213,607,271,61,31,19,17,13,11,7,5,23,137,547] then 30590 else
  if N == 1952 && X == [1951,127,79,67,61,43,31,17,13,11,7,5,23,137,547] then 23712 else
  if N == 16382 && X == [16381,15583,8191,859,487,127,103,67,61,43,31,17,13,11,7,5,23,137,547] then 30654 else
  if N == 26162 && X == [26161,16381,8191,7933,5023,3967,157,127,103,79,67,43,31,17,13,11,7,5,23,137,547] then 31730 else
  if N == 13578 && X == [13577,13183,127,103,73,43,37,31,19,13,11,7,5,23,137,547] then 31498 else
  if N == 16382 && X == [16381,8191,7933,4111,3967,1531,383,257,103,73,43,37,31,19,13,11,7,5,23,137,547] then 28670 else
  if N == 26408 && X == [26407,9343,4111,3301,257,191,127,73,43,37,31,19,13,11,7,5,23,137,547] then 28008 else
  if N == 19862 && X == [19861,16381,9931,8191,7873,4111,257,191,127,73,43,37,31,19,13,11,7,5,23,137,547] then 27222 else
  if N == 16382 && X == [16381,8191,6121,3061,1531,823,487,383,103,61,47,37,31,19,13,11,7,5,23,137,547] then 29118 else
  if N == 16382 && X == [16381,15583,8191,1531,823,487,383,127,103,73,61,37,31,19,13,11,7,5,23,137,547] then 29822 else
  SevenHigh.AutomaticCutoff.boundaryCut SevenHighGlobal.sharpOk 16 X N

end W99.High
namespace W99.HighParts
open SevenHigh
def Discharge (P : Finset Nat) (hs : List (List Nat × Nat)) :=
  ∀ X N, (X,N) ∈ hs → St P X [3] N → False
private theorem empty {P : Finset Nat} : Discharge P [] := by
  intro X N hm; simp at hm
private theorem cons {P : Finset Nat} {X : List Nat} {N : Nat} {hs : List (List Nat × Nat)}
    (h : St P X [3] N → False) (t : Discharge P hs) : Discharge P ((X,N)::hs) := by
  intro Y M hm st
  rcases List.mem_cons.mp hm with he | hr
  · have he' : Y = X ∧ M = N := Prod.mk.inj he
    obtain ⟨rfl,rfl⟩ := he'
    exact h st
  · exact t Y M hr st
private def s121H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s121T : SevenHighGlobal.sharpCheck s121H 28 [6007, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6008 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s121H 28 [6007, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6008) = true := by decide +kernel
private theorem s121C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [6007, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 6008 → False := by
  apply SevenHighGlobal.sharpSound C s121H _ 28 _ _ _ s121T
  exact empty
private def s120H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s120T : SevenHighGlobal.sharpCheck s120H 24 [1048573, 783421, 524287, 391711, 154591, 131071, 16381, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1048574 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s120H 24 [1048573, 783421, 524287, 391711, 154591, 131071, 16381, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1048574) = true := by decide +kernel
private theorem s120C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1048573, 783421, 524287, 391711, 154591, 131071, 16381, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1048574 → False := by
  apply SevenHighGlobal.sharpSound C s120H _ 24 _ _ _ s120T
  exact empty
private def s119H : List (List Nat × Nat) := [([1048573, 783421, 524287, 391711, 154591, 131071, 16381, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1048574)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s119T : SevenHighGlobal.sharpCheck s119H 28 [391711, 154591, 131071, 16381, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 391712 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s119H 28 [391711, 154591, 131071, 16381, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 391712) = true := by decide +kernel
private theorem s119C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [391711, 154591, 131071, 16381, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 391712 → False := by
  apply SevenHighGlobal.sharpSound C s119H _ 28 _ _ _ s119T
  exact cons (s120C C) empty
private def s118H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s118T : SevenHighGlobal.sharpCheck s118H 24 [524287, 154591, 131071, 15607, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 524288 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s118H 24 [524287, 154591, 131071, 15607, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 524288) = true := by decide +kernel
private theorem s118C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [524287, 154591, 131071, 15607, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 524288 → False := by
  apply SevenHighGlobal.sharpSound C s118H _ 24 _ _ _ s118T
  exact empty
private def s117H : List (List Nat × Nat) := [([524287, 154591, 131071, 15607, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 524288)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s117T : SevenHighGlobal.sharpCheck s117H 27 [154591, 131071, 15607, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 154592 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s117H 27 [154591, 131071, 15607, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 154592) = true := by decide +kernel
private theorem s117C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [154591, 131071, 15607, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 154592 → False := by
  apply SevenHighGlobal.sharpSound C s117H _ 27 _ _ _ s117T
  exact cons (s118C C) empty
private def s116H : List (List Nat × Nat) := [([154591, 131071, 15607, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 154592)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s116T : SevenHighGlobal.sharpCheck s116H 29 [15607, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 15608 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s116H 29 [15607, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 15608) = true := by decide +kernel
private theorem s116C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [15607, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 15608 → False := by
  apply SevenHighGlobal.sharpSound C s116H _ 29 _ _ _ s116T
  exact cons (s117C C) empty
private def s115H : List (List Nat × Nat) := [([15607, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 15608), ([391711, 154591, 131071, 16381, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 391712), ([6007, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 6008)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s115T : SevenHighGlobal.sharpCheck s115H 36 [4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 4832 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s115H 36 [4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 4832) = true := by decide +kernel
private theorem s115C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 4832 → False := by
  apply SevenHighGlobal.sharpSound C s115H _ 36 _ _ _ s115T
  exact cons (s116C C) (cons (s119C C) (cons (s121C C) empty))
private def s114H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s114T : SevenHighGlobal.sharpCheck s114H 27 [6121, 4831, 3061, 1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6122 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s114H 27 [6121, 4831, 3061, 1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6122) = true := by decide +kernel
private theorem s114C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [6121, 4831, 3061, 1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 6122 → False := by
  apply SevenHighGlobal.sharpSound C s114H _ 27 _ _ _ s114T
  exact empty
private def s113H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s113T : SevenHighGlobal.sharpCheck s113H 26 [5503, 4831, 3061, 1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 5504 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s113H 26 [5503, 4831, 3061, 1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 5504) = true := by decide +kernel
private theorem s113C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [5503, 4831, 3061, 1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 5504 → False := by
  apply SevenHighGlobal.sharpSound C s113H _ 26 _ _ _ s113T
  exact empty
private def s112H : List (List Nat × Nat) := [([5503, 4831, 3061, 1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 5504), ([6121, 4831, 3061, 1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 6122)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s112T : SevenHighGlobal.sharpCheck s112H 29 [3061, 1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3062 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s112H 29 [3061, 1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3062) = true := by decide +kernel
private theorem s112C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [3061, 1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 3062 → False := by
  apply SevenHighGlobal.sharpSound C s112H _ 29 _ _ _ s112T
  exact cons (s113C C) (cons (s114C C) empty)
private def s111H : List (List Nat × Nat) := [([3061, 1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 3062)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s111T : SevenHighGlobal.sharpCheck s111H 30 [1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1664 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s111H 30 [1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1664) = true := by decide +kernel
private theorem s111C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1664 → False := by
  apply SevenHighGlobal.sharpSound C s111H _ 30 _ _ _ s111T
  exact cons (s112C C) empty
private def s110H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s110T : SevenHighGlobal.sharpCheck s110H 24 [262111, 131071, 15583, 12241, 8191, 6121, 5503, 3061, 1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 262112 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s110H 24 [262111, 131071, 15583, 12241, 8191, 6121, 5503, 3061, 1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 262112) = true := by decide +kernel
private theorem s110C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [262111, 131071, 15583, 12241, 8191, 6121, 5503, 3061, 1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 262112 → False := by
  apply SevenHighGlobal.sharpSound C s110H _ 24 _ _ _ s110T
  exact empty
private def s109H : List (List Nat × Nat) := [([262111, 131071, 15583, 12241, 8191, 6121, 5503, 3061, 1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 262112)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s109T : SevenHighGlobal.sharpCheck s109H 28 [15583, 12241, 8191, 6121, 5503, 3061, 1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 15584 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s109H 28 [15583, 12241, 8191, 6121, 5503, 3061, 1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 15584) = true := by decide +kernel
private theorem s109C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [15583, 12241, 8191, 6121, 5503, 3061, 1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 15584 → False := by
  apply SevenHighGlobal.sharpSound C s109H _ 28 _ _ _ s109T
  exact cons (s110C C) empty
private def s108H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s108T : SevenHighGlobal.sharpCheck s108H 27 [4831, 3061, 1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 4832 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s108H 27 [4831, 3061, 1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 4832) = true := by decide +kernel
private theorem s108C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [4831, 3061, 1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 4832 → False := by
  apply SevenHighGlobal.sharpSound C s108H _ 27 _ _ _ s108T
  exact empty
private def s107H : List (List Nat × Nat) := [([4831, 3061, 1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 4832), ([15583, 12241, 8191, 6121, 5503, 3061, 1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 15584)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s107T : SevenHighGlobal.sharpCheck s107H 34 [1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1532 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s107H 34 [1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1532) = true := by decide +kernel
private theorem s107C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1532 → False := by
  apply SevenHighGlobal.sharpSound C s107H _ 34 _ _ _ s107T
  exact cons (s108C C) (cons (s109C C) empty)
private def s106H : List (List Nat × Nat) := [([1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1532), ([1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1664), ([4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 4832)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s106T : SevenHighGlobal.sharpCheck s106H 41 [383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 384 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s106H 41 [383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 384) = true := by decide +kernel
private theorem s106C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 384 → False := by
  apply SevenHighGlobal.sharpSound C s106H _ 41 _ _ _ s106T
  exact cons (s107C C) (cons (s111C C) (cons (s115C C) empty))
private def s105H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s105T : SevenHighGlobal.sharpCheck s105H 25 [249727, 154591, 131071, 8191, 5503, 4831, 1951, 191, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 249728 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s105H 25 [249727, 154591, 131071, 8191, 5503, 4831, 1951, 191, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 249728) = true := by decide +kernel
private theorem s105C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [249727, 154591, 131071, 8191, 5503, 4831, 1951, 191, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 249728 → False := by
  apply SevenHighGlobal.sharpSound C s105H _ 25 _ _ _ s105T
  exact empty
private def s104H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s104T : SevenHighGlobal.sharpCheck s104H 29 [1663, 191, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1664 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s104H 29 [1663, 191, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1664) = true := by decide +kernel
private theorem s104C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1663, 191, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1664 → False := by
  apply SevenHighGlobal.sharpSound C s104H _ 29 _ _ _ s104T
  exact empty
private def s103H : List (List Nat × Nat) := [([1663, 191, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1664), ([249727, 154591, 131071, 8191, 5503, 4831, 1951, 191, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 249728)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s103T : SevenHighGlobal.sharpCheck s103H 32 [191, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 192 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s103H 32 [191, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 192) = true := by decide +kernel
private theorem s103C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [191, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 192 → False := by
  apply SevenHighGlobal.sharpSound C s103H _ 32 _ _ _ s103T
  exact cons (s104C C) (cons (s105C C) empty)
private def s102H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s102T : SevenHighGlobal.sharpCheck s102H 26 [751, 383, 151, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 752 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s102H 26 [751, 383, 151, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 752) = true := by decide +kernel
private theorem s102C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [751, 383, 151, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 752 → False := by
  apply SevenHighGlobal.sharpSound C s102H _ 26 _ _ _ s102T
  exact empty
private def s101H : List (List Nat × Nat) := [([751, 383, 151, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 752)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s101T : SevenHighGlobal.sharpCheck s101H 30 [383, 151, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 384 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s101H 30 [383, 151, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 384) = true := by decide +kernel
private theorem s101C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [383, 151, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 384 → False := by
  apply SevenHighGlobal.sharpSound C s101H _ 30 _ _ _ s101T
  exact cons (s102C C) empty
private def s100H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s100T : SevenHighGlobal.sharpCheck s100H 24 [1951, 823, 751, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1952 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s100H 24 [1951, 823, 751, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1952) = true := by decide +kernel
private theorem s100C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1951, 823, 751, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1952 → False := by
  apply SevenHighGlobal.sharpSound C s100H _ 24 _ _ _ s100T
  exact empty
private def s99H : List (List Nat × Nat) := [([1951, 823, 751, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1952)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s99T : SevenHighGlobal.sharpCheck s99H 27 [751, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 752 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s99H 27 [751, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 752) = true := by decide +kernel
private theorem s99C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [751, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 752 → False := by
  apply SevenHighGlobal.sharpSound C s99H _ 27 _ _ _ s99T
  exact cons (s100C C) empty
private def s98H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s98T : SevenHighGlobal.sharpCheck s98H 26 [1213, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1214 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s98H 26 [1213, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1214) = true := by decide +kernel
private theorem s98C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1213, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1214 → False := by
  apply SevenHighGlobal.sharpSound C s98H _ 26 _ _ _ s98T
  exact empty
private def s97H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s97T : SevenHighGlobal.sharpCheck s97H 28 [524287, 131071, 19423, 8191, 6143, 823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 524288 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s97H 28 [524287, 131071, 19423, 8191, 6143, 823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 524288) = true := by decide +kernel
private theorem s97C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [524287, 131071, 19423, 8191, 6143, 823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 524288 → False := by
  apply SevenHighGlobal.sharpSound C s97H _ 28 _ _ _ s97T
  exact empty
private def s96H : List (List Nat × Nat) := [([524287, 131071, 19423, 8191, 6143, 823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 524288)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s96T : SevenHighGlobal.sharpCheck s96H 30 [19423, 8191, 6143, 823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 19424 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s96H 30 [19423, 8191, 6143, 823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 19424) = true := by decide +kernel
private theorem s96C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [19423, 8191, 6143, 823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 19424 → False := by
  apply SevenHighGlobal.sharpSound C s96H _ 30 _ _ _ s96T
  exact cons (s97C C) empty
private def s95H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s95T : SevenHighGlobal.sharpCheck s95H 26 [5503, 823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 5504 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s95H 26 [5503, 823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 5504) = true := by decide +kernel
private theorem s95C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [5503, 823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 5504 → False := by
  apply SevenHighGlobal.sharpSound C s95H _ 26 _ _ _ s95T
  exact empty
private def s94H : List (List Nat × Nat) := [([5503, 823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 5504), ([19423, 8191, 6143, 823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 19424)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s94T : SevenHighGlobal.sharpCheck s94H 33 [823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 824 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s94H 33 [823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 824) = true := by decide +kernel
private theorem s94C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 824 → False := by
  apply SevenHighGlobal.sharpSound C s94H _ 33 _ _ _ s94T
  exact cons (s95C C) (cons (s96C C) empty)
private def s93H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s93T : SevenHighGlobal.sharpCheck s93H 27 [26161, 19423, 8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 26162 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s93H 27 [26161, 19423, 8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 26162) = true := by decide +kernel
private theorem s93C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [26161, 19423, 8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 26162 → False := by
  apply SevenHighGlobal.sharpSound C s93H _ 27 _ _ _ s93T
  exact empty
private def s92H : List (List Nat × Nat) := [([26161, 19423, 8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 26162)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s92T : SevenHighGlobal.sharpCheck s92H 28 [19423, 8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 19424 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s92H 28 [19423, 8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 19424) = true := by decide +kernel
private theorem s92C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [19423, 8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 19424 → False := by
  apply SevenHighGlobal.sharpSound C s92H _ 28 _ _ _ s92T
  exact cons (s93C C) empty
private def s91H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s91T : SevenHighGlobal.sharpCheck s91H 26 [16381, 8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 16382 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s91H 26 [16381, 8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 16382) = true := by decide +kernel
private theorem s91C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [16381, 8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 16382 → False := by
  apply SevenHighGlobal.sharpSound C s91H _ 26 _ _ _ s91T
  exact empty
private def s90H : List (List Nat × Nat) := [([16381, 8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 16382), ([19423, 8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 19424)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s90T : SevenHighGlobal.sharpCheck s90H 29 [8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 8192 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s90H 29 [8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 8192) = true := by decide +kernel
private theorem s90C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 8192 → False := by
  apply SevenHighGlobal.sharpSound C s90H _ 29 _ _ _ s90T
  exact cons (s91C C) (cons (s92C C) empty)
private def s89H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s89T : SevenHighGlobal.sharpCheck s89H 26 [6143, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6144 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s89H 26 [6143, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6144) = true := by decide +kernel
private theorem s89C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [6143, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 6144 → False := by
  apply SevenHighGlobal.sharpSound C s89H _ 26 _ _ _ s89T
  exact empty
private def s88H : List (List Nat × Nat) := [([6143, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 6144), ([8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 8192)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s88T : SevenHighGlobal.sharpCheck s88H 30 [751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 752 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s88H 30 [751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 752) = true := by decide +kernel
private theorem s88C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 752 → False := by
  apply SevenHighGlobal.sharpSound C s88H _ 30 _ _ _ s88T
  exact cons (s89C C) (cons (s90C C) empty)
private def s87H : List (List Nat × Nat) := [([751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 752), ([823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 824), ([1213, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1214)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s87T : SevenHighGlobal.sharpCheck s87H 34 [607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 608 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s87H 34 [607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 608) = true := by decide +kernel
private theorem s87C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 608 → False := by
  apply SevenHighGlobal.sharpSound C s87H _ 34 _ _ _ s87T
  exact cons (s88C C) (cons (s94C C) (cons (s98C C) empty))
private def s86H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s86T : SevenHighGlobal.sharpCheck s86H 28 [3571, 383, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3572 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s86H 28 [3571, 383, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3572) = true := by decide +kernel
private theorem s86C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [3571, 383, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 3572 → False := by
  apply SevenHighGlobal.sharpSound C s86H _ 28 _ _ _ s86T
  exact empty
private def s85H : List (List Nat × Nat) := [([3571, 383, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 3572), ([607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 608), ([751, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 752)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s85T : SevenHighGlobal.sharpCheck s85H 35 [127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 128 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s85H 35 [127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 128) = true := by decide +kernel
private theorem s85C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 128 → False := by
  apply SevenHighGlobal.sharpSound C s85H _ 35 _ _ _ s85T
  exact cons (s86C C) (cons (s87C C) (cons (s99C C) empty))
private def s84H : List (List Nat × Nat) := [([127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 128), ([383, 151, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 384)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s84T : SevenHighGlobal.sharpCheck s84H 36 [103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 104 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s84H 36 [103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 104) = true := by decide +kernel
private theorem s84C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 104 → False := by
  apply SevenHighGlobal.sharpSound C s84H _ 36 _ _ _ s84T
  exact cons (s85C C) (cons (s101C C) empty)
private def s83H : List (List Nat × Nat) := [([103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 104), ([191, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 192), ([383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 384)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s83T : SevenHighGlobal.sharpCheck s83H 46 [43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 44 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s83H 46 [43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 44) = true := by decide +kernel
private theorem s83C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 44 → False := by
  apply SevenHighGlobal.sharpSound C s83H _ 46 _ _ _ s83T
  exact cons (s84C C) (cons (s103C C) (cons (s106C C) empty))
private def s82H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s82T : SevenHighGlobal.sharpCheck s82H 27 [823, 487, 383, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 824 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s82H 27 [823, 487, 383, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 824) = true := by decide +kernel
private theorem s82C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [823, 487, 383, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 824 → False := by
  apply SevenHighGlobal.sharpSound C s82H _ 27 _ _ _ s82T
  exact empty
private def s81H : List (List Nat × Nat) := [([823, 487, 383, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 824)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s81T : SevenHighGlobal.sharpCheck s81H 34 [383, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 384 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s81H 34 [383, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 384) = true := by decide +kernel
private theorem s81C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [383, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 384 → False := by
  apply SevenHighGlobal.sharpSound C s81H _ 34 _ _ _ s81T
  exact cons (s82C C) empty
private def s80H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s80T : SevenHighGlobal.sharpCheck s80H 28 [823, 191, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 824 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s80H 28 [823, 191, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 824) = true := by decide +kernel
private theorem s80C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [823, 191, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 824 → False := by
  apply SevenHighGlobal.sharpSound C s80H _ 28 _ _ _ s80T
  exact empty
private def s79H : List (List Nat × Nat) := [([823, 191, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 824)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s79T : SevenHighGlobal.sharpCheck s79H 29 [191, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 192 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s79H 29 [191, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 192) = true := by decide +kernel
private theorem s79C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [191, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 192 → False := by
  apply SevenHighGlobal.sharpSound C s79H _ 29 _ _ _ s79T
  exact cons (s80C C) empty
private def s78H : List (List Nat × Nat) := [([191, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 192), ([383, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 384)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s78T : SevenHighGlobal.sharpCheck s78H 38 [61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 62 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s78H 38 [61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 62) = true := by decide +kernel
private theorem s78C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 62 → False := by
  apply SevenHighGlobal.sharpSound C s78H _ 38 _ _ _ s78T
  exact cons (s79C C) (cons (s81C C) empty)
private def s77H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s77T : SevenHighGlobal.sharpCheck s77H 27 [823, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 824 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s77H 27 [823, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 824) = true := by decide +kernel
private theorem s77C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [823, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 824 → False := by
  apply SevenHighGlobal.sharpSound C s77H _ 27 _ _ _ s77T
  exact empty
private def s76H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s76T : SevenHighGlobal.sharpCheck s76H 28 [6143, 3967, 751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6144 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s76H 28 [6143, 3967, 751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6144) = true := by decide +kernel
private theorem s76C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [6143, 3967, 751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 6144 → False := by
  apply SevenHighGlobal.sharpSound C s76H _ 28 _ _ _ s76T
  exact empty
private def s75H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s75T : SevenHighGlobal.sharpCheck s75H 25 [6143, 6007, 3967, 751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6144 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s75H 25 [6143, 6007, 3967, 751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6144) = true := by decide +kernel
private theorem s75C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [6143, 6007, 3967, 751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 6144 → False := by
  apply SevenHighGlobal.sharpSound C s75H _ 25 _ _ _ s75T
  exact empty
private def s74H : List (List Nat × Nat) := [([6143, 6007, 3967, 751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 6144), ([6143, 3967, 751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 6144)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s74T : SevenHighGlobal.sharpCheck s74H 29 [3967, 751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3968 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s74H 29 [3967, 751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3968) = true := by decide +kernel
private theorem s74C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [3967, 751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 3968 → False := by
  apply SevenHighGlobal.sharpSound C s74H _ 29 _ _ _ s74T
  exact cons (s75C C) (cons (s76C C) empty)
private def s73H : List (List Nat × Nat) := [([3967, 751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 3968)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s73T : SevenHighGlobal.sharpCheck s73H 30 [751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 752 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s73H 30 [751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 752) = true := by decide +kernel
private theorem s73C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 752 → False := by
  apply SevenHighGlobal.sharpSound C s73H _ 30 _ _ _ s73T
  exact cons (s74C C) empty
private def s72H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s72T : SevenHighGlobal.sharpCheck s72H 24 [563, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 564 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s72H 24 [563, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 564) = true := by decide +kernel
private theorem s72C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [563, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 564 → False := by
  apply SevenHighGlobal.sharpSound C s72H _ 24 _ _ _ s72T
  exact empty
private def s71H : List (List Nat × Nat) := [([563, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 564), ([751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 752), ([823, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 824)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s71T : SevenHighGlobal.sharpCheck s71H 31 [127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 128 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s71H 31 [127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 128) = true := by decide +kernel
private theorem s71C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 128 → False := by
  apply SevenHighGlobal.sharpSound C s71H _ 31 _ _ _ s71T
  exact cons (s72C C) (cons (s73C C) (cons (s77C C) empty))
private def s70H : List (List Nat × Nat) := [([127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 128)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s70T : SevenHighGlobal.sharpCheck s70H 33 [73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 74 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s70H 33 [73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 74) = true := by decide +kernel
private theorem s70C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 74 → False := by
  apply SevenHighGlobal.sharpSound C s70H _ 33 _ _ _ s70T
  exact cons (s71C C) empty
private def s69H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s69T : SevenHighGlobal.sharpCheck s69H 34 [127, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 128 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s69H 34 [127, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 128) = true := by decide +kernel
private theorem s69C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [127, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 128 → False := by
  apply SevenHighGlobal.sharpSound C s69H _ 34 _ _ _ s69T
  exact empty
private def s68H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s68T : SevenHighGlobal.sharpCheck s68H 31 [103, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 104 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s68H 31 [103, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 104) = true := by decide +kernel
private theorem s68C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [103, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 104 → False := by
  apply SevenHighGlobal.sharpSound C s68H _ 31 _ _ _ s68T
  exact empty
private def s67H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s67T : SevenHighGlobal.sharpCheck s67H 23 [1951, 383, 73, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1952 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s67H 23 [1951, 383, 73, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1952) = true := by decide +kernel
private theorem s67C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1951, 383, 73, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1952 → False := by
  apply SevenHighGlobal.sharpSound C s67H _ 23 _ _ _ s67T
  exact empty
private def s66H : List (List Nat × Nat) := [([1951, 383, 73, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1952)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s66T : SevenHighGlobal.sharpCheck s66H 24 [383, 73, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 384 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s66H 24 [383, 73, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 384) = true := by decide +kernel
private theorem s66C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [383, 73, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 384 → False := by
  apply SevenHighGlobal.sharpSound C s66H _ 24 _ _ _ s66T
  exact cons (s67C C) empty
private def s65H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s65T : SevenHighGlobal.sharpCheck s65H 32 [3967, 3061, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3968 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s65H 32 [3967, 3061, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3968) = true := by decide +kernel
private theorem s65C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [3967, 3061, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 3968 → False := by
  apply SevenHighGlobal.sharpSound C s65H _ 32 _ _ _ s65T
  exact empty
private def s64H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s64T : SevenHighGlobal.sharpCheck s64H 27 [12241, 9343, 8191, 6121, 3061, 1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 12242 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s64H 27 [12241, 9343, 8191, 6121, 3061, 1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 12242) = true := by decide +kernel
private theorem s64C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [12241, 9343, 8191, 6121, 3061, 1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 12242 → False := by
  apply SevenHighGlobal.sharpSound C s64H _ 27 _ _ _ s64T
  exact empty
private def s63H : List (List Nat × Nat) := [([12241, 9343, 8191, 6121, 3061, 1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 12242)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s63T : SevenHighGlobal.sharpCheck s63H 30 [8191, 6121, 3061, 1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 8192 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s63H 30 [8191, 6121, 3061, 1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 8192) = true := by decide +kernel
private theorem s63C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [8191, 6121, 3061, 1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 8192 → False := by
  apply SevenHighGlobal.sharpSound C s63H _ 30 _ _ _ s63T
  exact cons (s64C C) empty
private def s62H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s62T : SevenHighGlobal.sharpCheck s62H 30 [5503, 3061, 1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 5504 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s62H 30 [5503, 3061, 1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 5504) = true := by decide +kernel
private theorem s62C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [5503, 3061, 1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 5504 → False := by
  apply SevenHighGlobal.sharpSound C s62H _ 30 _ _ _ s62T
  exact empty
private def s61H : List (List Nat × Nat) := [([5503, 3061, 1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 5504), ([8191, 6121, 3061, 1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 8192)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s61T : SevenHighGlobal.sharpCheck s61H 33 [1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1664 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s61H 33 [1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1664) = true := by decide +kernel
private theorem s61C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1664 → False := by
  apply SevenHighGlobal.sharpSound C s61H _ 33 _ _ _ s61T
  exact cons (s62C C) (cons (s63C C) empty)
private def s60H : List (List Nat × Nat) := [([1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1664), ([3967, 3061, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 3968)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s60T : SevenHighGlobal.sharpCheck s60H 34 [1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1532 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s60H 34 [1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1532) = true := by decide +kernel
private theorem s60C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1532 → False := by
  apply SevenHighGlobal.sharpSound C s60H _ 34 _ _ _ s60T
  exact cons (s61C C) (cons (s65C C) empty)
private def s59H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s59T : SevenHighGlobal.sharpCheck s59H 30 [991, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 992 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s59H 30 [991, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 992) = true := by decide +kernel
private theorem s59C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [991, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 992 → False := by
  apply SevenHighGlobal.sharpSound C s59H _ 30 _ _ _ s59T
  exact empty
private def s58H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s58T : SevenHighGlobal.sharpCheck s58H 25 [1663, 257, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1664 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s58H 25 [1663, 257, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1664) = true := by decide +kernel
private theorem s58C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1663, 257, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1664 → False := by
  apply SevenHighGlobal.sharpSound C s58H _ 25 _ _ _ s58T
  exact empty
private def s57H : List (List Nat × Nat) := [([1663, 257, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1664)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s57T : SevenHighGlobal.sharpCheck s57H 26 [257, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 258 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s57H 26 [257, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 258) = true := by decide +kernel
private theorem s57C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [257, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 258 → False := by
  apply SevenHighGlobal.sharpSound C s57H _ 26 _ _ _ s57T
  exact cons (s58C C) empty
private def s56H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s56T : SevenHighGlobal.sharpCheck s56H 30 [257, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 258 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s56H 30 [257, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 258) = true := by decide +kernel
private theorem s56C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [257, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 258 → False := by
  apply SevenHighGlobal.sharpSound C s56H _ 30 _ _ _ s56T
  exact empty
private def s55H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s55T : SevenHighGlobal.sharpCheck s55H 20 [26161, 16381, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 26162 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s55H 20 [26161, 16381, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 26162) = true := by decide +kernel
private theorem s55C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [26161, 16381, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 26162 → False := by
  apply SevenHighGlobal.sharpSound C s55H _ 20 _ _ _ s55T
  exact empty
private def s54H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s54T : SevenHighGlobal.sharpCheck s54H 20 [18541, 16381, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 18542 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s54H 20 [18541, 16381, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 18542) = true := by decide +kernel
private theorem s54C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [18541, 16381, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 18542 → False := by
  apply SevenHighGlobal.sharpSound C s54H _ 20 _ _ _ s54T
  exact empty
private def s53H : List (List Nat × Nat) := [([18541, 16381, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 18542), ([26161, 16381, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 26162)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s53T : SevenHighGlobal.sharpCheck s53H 24 [16381, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 16382 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s53H 24 [16381, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 16382) = true := by decide +kernel
private theorem s53C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [16381, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 16382 → False := by
  apply SevenHighGlobal.sharpSound C s53H _ 24 _ _ _ s53T
  exact cons (s54C C) (cons (s55C C) empty)
private def s52H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s52T : SevenHighGlobal.sharpCheck s52H 25 [33023, 13183, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 33024 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s52H 25 [33023, 13183, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 33024) = true := by decide +kernel
private theorem s52C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [33023, 13183, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 33024 → False := by
  apply SevenHighGlobal.sharpSound C s52H _ 25 _ _ _ s52T
  exact empty
private def s51H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s51T : SevenHighGlobal.sharpCheck s51H 22 [28031, 13183, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 28032 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s51H 22 [28031, 13183, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 28032) = true := by decide +kernel
private theorem s51C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [28031, 13183, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 28032 → False := by
  apply SevenHighGlobal.sharpSound C s51H _ 22 _ _ _ s51T
  exact empty
private def s50H : List (List Nat × Nat) := [([28031, 13183, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 28032), ([33023, 13183, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 33024)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s50T : SevenHighGlobal.sharpCheck s50H 26 [13183, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 13184 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s50H 26 [13183, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 13184) = true := by decide +kernel
private theorem s50C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [13183, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 13184 → False := by
  apply SevenHighGlobal.sharpSound C s50H _ 26 _ _ _ s50T
  exact cons (s51C C) (cons (s52C C) empty)
private def s49H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s49T : SevenHighGlobal.sharpCheck s49H 22 [10663, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 10664 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s49H 22 [10663, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 10664) = true := by decide +kernel
private theorem s49C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [10663, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 10664 → False := by
  apply SevenHighGlobal.sharpSound C s49H _ 22 _ _ _ s49T
  exact empty
private def s48H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s48T : SevenHighGlobal.sharpCheck s48H 25 [9887, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 9888 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s48H 25 [9887, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 9888) = true := by decide +kernel
private theorem s48C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [9887, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 9888 → False := by
  apply SevenHighGlobal.sharpSound C s48H _ 25 _ _ _ s48T
  exact empty
private def s47H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s47T : SevenHighGlobal.sharpCheck s47H 17 [507901, 262111, 253951, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 507902 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s47H 17 [507901, 262111, 253951, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 507902) = true := by decide +kernel
private theorem s47C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [507901, 262111, 253951, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 507902 → False := by
  apply SevenHighGlobal.sharpSound C s47H _ 17 _ _ _ s47T
  exact empty
private def s46H : List (List Nat × Nat) := [([507901, 262111, 253951, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 507902)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s46T : SevenHighGlobal.sharpCheck s46H 21 [262111, 253951, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 262112 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s46H 21 [262111, 253951, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 262112) = true := by decide +kernel
private theorem s46C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [262111, 253951, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 262112 → False := by
  apply SevenHighGlobal.sharpSound C s46H _ 21 _ _ _ s46T
  exact cons (s47C C) empty
private def s45H : List (List Nat × Nat) := [([262111, 253951, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 262112)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s45T : SevenHighGlobal.sharpCheck s45H 25 [253951, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 253952 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s45H 25 [253951, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 253952) = true := by decide +kernel
private theorem s45C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [253951, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 253952 → False := by
  apply SevenHighGlobal.sharpSound C s45H _ 25 _ _ _ s45T
  exact cons (s46C C) empty
private def s44H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s44T : SevenHighGlobal.sharpCheck s44H 20 [210943, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 210944 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s44H 20 [210943, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 210944) = true := by decide +kernel
private theorem s44C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [210943, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 210944 → False := by
  apply SevenHighGlobal.sharpSound C s44H _ 20 _ _ _ s44T
  exact empty
private def s43H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s43T : SevenHighGlobal.sharpCheck s43H 21 [196583, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 196584 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s43H 21 [196583, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 196584) = true := by decide +kernel
private theorem s43C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [196583, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 196584 → False := by
  apply SevenHighGlobal.sharpSound C s43H _ 21 _ _ _ s43T
  exact empty
private def s42H : List (List Nat × Nat) := [([196583, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 196584), ([210943, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 210944), ([253951, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 253952)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s42T : SevenHighGlobal.sharpCheck s42H 26 [131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 131072 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s42H 26 [131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 131072) = true := by decide +kernel
private theorem s42C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 131072 → False := by
  apply SevenHighGlobal.sharpSound C s42H _ 26 _ _ _ s42T
  exact cons (s43C C) (cons (s44C C) (cons (s45C C) empty))
private def s41H : List (List Nat × Nat) := [([131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 131072)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s41T : SevenHighGlobal.sharpCheck s41H 27 [9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 9344 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s41H 27 [9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 9344) = true := by decide +kernel
private theorem s41C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 9344 → False := by
  apply SevenHighGlobal.sharpSound C s41H _ 27 _ _ _ s41T
  exact cons (s42C C) empty
private def s40H : List (List Nat × Nat) := [([9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 9344), ([9887, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 9888), ([10663, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 10664), ([13183, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 13184), ([16381, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 16382)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s40T : SevenHighGlobal.sharpCheck s40H 28 [8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 8192 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s40H 28 [8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 8192) = true := by decide +kernel
private theorem s40C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 8192 → False := by
  apply SevenHighGlobal.sharpSound C s40H _ 28 _ _ _ s40T
  exact cons (s41C C) (cons (s48C C) (cons (s49C C) (cons (s50C C) (cons (s53C C) empty))))
private def s39H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s39T : SevenHighGlobal.sharpCheck s39H 20 [6143, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6144 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s39H 20 [6143, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6144) = true := by decide +kernel
private theorem s39C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [6143, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 6144 → False := by
  apply SevenHighGlobal.sharpSound C s39H _ 20 _ _ _ s39T
  exact empty
private def s38H : List (List Nat × Nat) := [([6143, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 6144), ([8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 8192)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s38T : SevenHighGlobal.sharpCheck s38H 29 [127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 128 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s38H 29 [127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 128) = true := by decide +kernel
private theorem s38C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 128 → False := by
  apply SevenHighGlobal.sharpSound C s38H _ 29 _ _ _ s38T
  exact cons (s39C C) (cons (s40C C) empty)
private def s37H : List (List Nat × Nat) := [([127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 128), ([257, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 258), ([257, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 258), ([991, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 992), ([1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1532)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s37T : SevenHighGlobal.sharpCheck s37H 38 [73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 74 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s37H 38 [73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 74) = true := by decide +kernel
private theorem s37C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 74 → False := by
  apply SevenHighGlobal.sharpSound C s37H _ 38 _ _ _ s37T
  exact cons (s38C C) (cons (s56C C) (cons (s57C C) (cons (s59C C) (cons (s60C C) empty))))
private def s36H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s36T : SevenHighGlobal.sharpCheck s36H 33 [1531, 487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1532 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s36H 33 [1531, 487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1532) = true := by decide +kernel
private theorem s36C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1531, 487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1532 → False := by
  apply SevenHighGlobal.sharpSound C s36H _ 33 _ _ _ s36T
  exact empty
private def s35H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s35T : SevenHighGlobal.sharpCheck s35H 31 [1523, 487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1524 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s35H 31 [1523, 487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1524) = true := by decide +kernel
private theorem s35C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1523, 487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1524 → False := by
  apply SevenHighGlobal.sharpSound C s35H _ 31 _ _ _ s35T
  exact empty
private def s34H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s34T : SevenHighGlobal.sharpCheck s34H 27 [887, 487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 888 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s34H 27 [887, 487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 888) = true := by decide +kernel
private theorem s34C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [887, 487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 888 → False := by
  apply SevenHighGlobal.sharpSound C s34H _ 27 _ _ _ s34T
  exact empty
private def s33H : List (List Nat × Nat) := [([887, 487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 888), ([1523, 487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1524), ([1531, 487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1532)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s33T : SevenHighGlobal.sharpCheck s33H 35 [487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 488 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s33H 35 [487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 488) = true := by decide +kernel
private theorem s33C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 488 → False := by
  apply SevenHighGlobal.sharpSound C s33H _ 35 _ _ _ s33T
  exact cons (s34C C) (cons (s35C C) (cons (s36C C) empty))
private def s32H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s32T : SevenHighGlobal.sharpCheck s32H 26 [383, 257, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 384 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s32H 26 [383, 257, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 384) = true := by decide +kernel
private theorem s32C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [383, 257, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 384 → False := by
  apply SevenHighGlobal.sharpSound C s32H _ 26 _ _ _ s32T
  exact empty
private def s31H : List (List Nat × Nat) := [([383, 257, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 384)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s31T : SevenHighGlobal.sharpCheck s31H 29 [257, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 258 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s31H 29 [257, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 258) = true := by decide +kernel
private theorem s31C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [257, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 258 → False := by
  apply SevenHighGlobal.sharpSound C s31H _ 29 _ _ _ s31T
  exact cons (s32C C) empty
private def s30H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s30T : SevenHighGlobal.sharpCheck s30H 26 [191, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 192 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s30H 26 [191, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 192) = true := by decide +kernel
private theorem s30C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [191, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 192 → False := by
  apply SevenHighGlobal.sharpSound C s30H _ 26 _ _ _ s30T
  exact empty
private def s29H : List (List Nat × Nat) := [([191, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 192), ([257, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 258), ([487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 488)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s29T : SevenHighGlobal.sharpCheck s29H 37 [127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 128 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s29H 37 [127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 128) = true := by decide +kernel
private theorem s29C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 128 → False := by
  apply SevenHighGlobal.sharpSound C s29H _ 37 _ _ _ s29T
  exact cons (s30C C) (cons (s31C C) (cons (s33C C) empty))
private def s28H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s28T : SevenHighGlobal.sharpCheck s28H 27 [5503, 3061, 1531, 823, 383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 5504 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s28H 27 [5503, 3061, 1531, 823, 383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 5504) = true := by decide +kernel
private theorem s28C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [5503, 3061, 1531, 823, 383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 5504 → False := by
  apply SevenHighGlobal.sharpSound C s28H _ 27 _ _ _ s28T
  exact empty
private def s27H : List (List Nat × Nat) := [([5503, 3061, 1531, 823, 383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 5504)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s27T : SevenHighGlobal.sharpCheck s27H 30 [3061, 1531, 823, 383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3062 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s27H 30 [3061, 1531, 823, 383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3062) = true := by decide +kernel
private theorem s27C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [3061, 1531, 823, 383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 3062 → False := by
  apply SevenHighGlobal.sharpSound C s27H _ 30 _ _ _ s27T
  exact cons (s28C C) empty
private def s26H : List (List Nat × Nat) := [([3061, 1531, 823, 383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 3062)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s26T : SevenHighGlobal.sharpCheck s26H 32 [823, 383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 824 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s26H 32 [823, 383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 824) = true := by decide +kernel
private theorem s26C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [823, 383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 824 → False := by
  apply SevenHighGlobal.sharpSound C s26H _ 32 _ _ _ s26T
  exact cons (s27C C) empty
private def s25H : List (List Nat × Nat) := [([823, 383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 824)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s25T : SevenHighGlobal.sharpCheck s25H 33 [383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 384 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s25H 33 [383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 384) = true := by decide +kernel
private theorem s25C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 384 → False := by
  apply SevenHighGlobal.sharpSound C s25H _ 33 _ _ _ s25T
  exact cons (s26C C) empty
private def s24H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s24T : SevenHighGlobal.sharpCheck s24H 26 [1663, 73, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1664 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s24H 26 [1663, 73, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1664) = true := by decide +kernel
private theorem s24C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1663, 73, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1664 → False := by
  apply SevenHighGlobal.sharpSound C s24H _ 26 _ _ _ s24T
  exact empty
private def s23H : List (List Nat × Nat) := [([1663, 73, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1664), ([383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 384), ([127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 128)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s23T : SevenHighGlobal.sharpCheck s23H 38 [61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 62 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s23H 38 [61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 62) = true := by decide +kernel
private theorem s23C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 62 → False := by
  apply SevenHighGlobal.sharpSound C s23H _ 38 _ _ _ s23T
  exact cons (s24C C) (cons (s25C C) (cons (s29C C) empty))
private def s22H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s22T : SevenHighGlobal.sharpCheck s22H 28 [3967, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3968 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s22H 28 [3967, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3968) = true := by decide +kernel
private theorem s22C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [3967, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 3968 → False := by
  apply SevenHighGlobal.sharpSound C s22H _ 28 _ _ _ s22T
  exact empty
private def s21H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s21T : SevenHighGlobal.sharpCheck s21H 27 [3301, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3302 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s21H 27 [3301, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3302) = true := by decide +kernel
private theorem s21C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [3301, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 3302 → False := by
  apply SevenHighGlobal.sharpSound C s21H _ 27 _ _ _ s21T
  exact empty
private def s20H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s20T : SevenHighGlobal.sharpCheck s20H 30 [3181, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3182 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s20H 30 [3181, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3182) = true := by decide +kernel
private theorem s20C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [3181, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 3182 → False := by
  apply SevenHighGlobal.sharpSound C s20H _ 30 _ _ _ s20T
  exact empty
private def s19H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s19T : SevenHighGlobal.sharpCheck s19H 28 [6007, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6008 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s19H 28 [6007, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6008) = true := by decide +kernel
private theorem s19C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [6007, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 6008 → False := by
  apply SevenHighGlobal.sharpSound C s19H _ 28 _ _ _ s19T
  exact empty
private def s18H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s18T : SevenHighGlobal.sharpCheck s18H 29 [5503, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 5504 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s18H 29 [5503, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 5504) = true := by decide +kernel
private theorem s18C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [5503, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 5504 → False := by
  apply SevenHighGlobal.sharpSound C s18H _ 29 _ _ _ s18T
  exact empty
private def s17H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s17T : SevenHighGlobal.sharpCheck s17H 20 [262111, 131071, 63463, 8191, 7933, 3967, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 262112 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s17H 20 [262111, 131071, 63463, 8191, 7933, 3967, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 262112) = true := by decide +kernel
private theorem s17C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [262111, 131071, 63463, 8191, 7933, 3967, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 262112 → False := by
  apply SevenHighGlobal.sharpSound C s17H _ 20 _ _ _ s17T
  exact empty
private def s16H : List (List Nat × Nat) := [([262111, 131071, 63463, 8191, 7933, 3967, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 262112)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s16T : SevenHighGlobal.sharpCheck s16H 25 [3967, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3968 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s16H 25 [3967, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3968) = true := by decide +kernel
private theorem s16C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [3967, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 3968 → False := by
  apply SevenHighGlobal.sharpSound C s16H _ 25 _ _ _ s16T
  exact cons (s17C C) empty
private def s15H : List (List Nat × Nat) := [([3967, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 3968), ([5503, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 5504), ([6007, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 6008)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s15T : SevenHighGlobal.sharpCheck s15H 30 [1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1664 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s15H 30 [1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1664) = true := by decide +kernel
private theorem s15C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1664 → False := by
  apply SevenHighGlobal.sharpSound C s15H _ 30 _ _ _ s15T
  exact cons (s16C C) (cons (s18C C) (cons (s19C C) empty))
private def s14H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s14T : SevenHighGlobal.sharpCheck s14H 29 [1523, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1524 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s14H 29 [1523, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1524) = true := by decide +kernel
private theorem s14C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1523, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1524 → False := by
  apply SevenHighGlobal.sharpSound C s14H _ 29 _ _ _ s14T
  exact empty
private def s13H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s13T : SevenHighGlobal.sharpCheck s13H 24 [1117, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1118 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s13H 24 [1117, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1118) = true := by decide +kernel
private theorem s13C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1117, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1118 → False := by
  apply SevenHighGlobal.sharpSound C s13H _ 24 _ _ _ s13T
  exact empty
private def s12H : List (List Nat × Nat) := [([1117, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1118), ([1523, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1524), ([1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1664), ([3181, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 3182), ([3301, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 3302), ([3967, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 3968)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s12T : SevenHighGlobal.sharpCheck s12H 31 [751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 752 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s12H 31 [751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 752) = true := by decide +kernel
private theorem s12C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 752 → False := by
  apply SevenHighGlobal.sharpSound C s12H _ 31 _ _ _ s12T
  exact cons (s13C C) (cons (s14C C) (cons (s15C C) (cons (s20C C) (cons (s21C C) (cons (s22C C) empty)))))
private def s11H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s11T : SevenHighGlobal.sharpCheck s11H 24 [743, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 744 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s11H 24 [743, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 744) = true := by decide +kernel
private theorem s11C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [743, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 744 → False := by
  apply SevenHighGlobal.sharpSound C s11H _ 24 _ _ _ s11T
  exact empty
private def s10H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s10T : SevenHighGlobal.sharpCheck s10H 24 [3967, 563, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3968 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s10H 24 [3967, 563, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3968) = true := by decide +kernel
private theorem s10C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [3967, 563, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 3968 → False := by
  apply SevenHighGlobal.sharpSound C s10H _ 24 _ _ _ s10T
  exact empty
private def s9H : List (List Nat × Nat) := [([3967, 563, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 3968)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s9T : SevenHighGlobal.sharpCheck s9H 25 [563, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 564 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s9H 25 [563, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 564) = true := by decide +kernel
private theorem s9C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [563, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 564 → False := by
  apply SevenHighGlobal.sharpSound C s9H _ 25 _ _ _ s9T
  exact cons (s10C C) empty
private def s8H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s8T : SevenHighGlobal.sharpCheck s8H 22 [5503, 3967, 103, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 5504 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s8H 22 [5503, 3967, 103, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 5504) = true := by decide +kernel
private theorem s8C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [5503, 3967, 103, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 5504 → False := by
  apply SevenHighGlobal.sharpSound C s8H _ 22 _ _ _ s8T
  exact empty
private def s7H : List (List Nat × Nat) := [([5503, 3967, 103, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 5504)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s7T : SevenHighGlobal.sharpCheck s7H 24 [103, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 104 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s7H 24 [103, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 104) = true := by decide +kernel
private theorem s7C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [103, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 104 → False := by
  apply SevenHighGlobal.sharpSound C s7H _ 24 _ _ _ s7T
  exact cons (s8C C) empty
private def s6H : List (List Nat × Nat) := [([103, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 104), ([563, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 564), ([743, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 744), ([751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 752)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s6T : SevenHighGlobal.sharpCheck s6H 33 [47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 48 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s6H 33 [47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 48) = true := by decide +kernel
private theorem s6C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 48 → False := by
  apply SevenHighGlobal.sharpSound C s6H _ 33 _ _ _ s6T
  exact cons (s7C C) (cons (s9C C) (cons (s11C C) (cons (s12C C) empty)))
private def s5H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s5T : SevenHighGlobal.sharpCheck s5H 28 [79, 61, 43, 31, 17, 13, 11, 7, 5, 23, 137, 547] 80 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s5H 28 [79, 61, 43, 31, 17, 13, 11, 7, 5, 23, 137, 547] 80) = true := by decide +kernel
private theorem s5C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [79, 61, 43, 31, 17, 13, 11, 7, 5, 23, 137, 547] [3] 80 → False := by
  apply SevenHighGlobal.sharpSound C s5H _ 28 _ _ _ s5T
  exact empty
private def s4H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s4T : SevenHighGlobal.sharpCheck s4H 29 [103, 67, 61, 43, 31, 17, 13, 11, 7, 5, 23, 137, 547] 104 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s4H 29 [103, 67, 61, 43, 31, 17, 13, 11, 7, 5, 23, 137, 547] 104) = true := by decide +kernel
private theorem s4C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [103, 67, 61, 43, 31, 17, 13, 11, 7, 5, 23, 137, 547] [3] 104 → False := by
  apply SevenHighGlobal.sharpSound C s4H _ 29 _ _ _ s4T
  exact empty
private def s3H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s3T : SevenHighGlobal.sharpCheck s3H 28 [103, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] 104 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s3H 28 [103, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] 104) = true := by decide +kernel
private theorem s3C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [103, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] [3] 104 → False := by
  apply SevenHighGlobal.sharpSound C s3H _ 28 _ _ _ s3T
  exact empty
private def s2H : List (List Nat × Nat) := [([103, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547], 104)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s2T : SevenHighGlobal.sharpCheck s2H 29 [31, 19, 17, 13, 11, 7, 5, 23, 137, 547] 32 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s2H 29 [31, 19, 17, 13, 11, 7, 5, 23, 137, 547] 32) = true := by decide +kernel
private theorem s2C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [31, 19, 17, 13, 11, 7, 5, 23, 137, 547] [3] 32 → False := by
  apply SevenHighGlobal.sharpSound C s2H _ 29 _ _ _ s2T
  exact cons (s3C C) empty
private def s1H : List (List Nat × Nat) := [([31, 19, 17, 13, 11, 7, 5, 23, 137, 547], 32), ([103, 67, 61, 43, 31, 17, 13, 11, 7, 5, 23, 137, 547], 104), ([79, 61, 43, 31, 17, 13, 11, 7, 5, 23, 137, 547], 80)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s1T : SevenHighGlobal.sharpCheck s1H 35 [17, 13, 11, 7, 5, 23, 137, 547] 18 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s1H 35 [17, 13, 11, 7, 5, 23, 137, 547] 18) = true := by decide +kernel
private theorem s1C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [17, 13, 11, 7, 5, 23, 137, 547] [3] 18 → False := by
  apply SevenHighGlobal.sharpSound C s1H _ 35 _ _ _ s1T
  exact cons (s2C C) (cons (s4C C) (cons (s5C C) empty))
private def s0H : List (List Nat × Nat) := [([17, 13, 11, 7, 5, 23, 137, 547], 18), ([47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 48), ([61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 62), ([73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 74), ([383, 73, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 384), ([103, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 104), ([127, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 128), ([73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 74), ([61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 62), ([43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 44)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s0T : SevenHighGlobal.sharpCheck s0H 53 [23, 137, 547] 3 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s0H 53 [23, 137, 547] 3) = true := by decide +kernel
private theorem s0C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [23, 137, 547] [3] 3 → False := by
  apply SevenHighGlobal.sharpSound C s0H _ 53 _ _ _ s0T
  exact cons (s1C C) (cons (s6C C) (cons (s23C C) (cons (s37C C) (cons (s66C C) (cons (s68C C) (cons (s69C C) (cons (s70C C) (cons (s78C C) (cons (s83C C) empty)))))))))
theorem initial {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [23,137,547] [3] 3 → False := s0C C
end W99.HighParts

namespace W99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fiveChecked : SevenFixedStrong.sharpCheck (anchor := 5) [] 38 [5,23,137,547] 3
    (Fixed.tree 5 (Fixed.boundary 5) 38 [5,23,137,547] 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seventeenChecked : SevenFixedStrong.sharpCheck (anchor := 17) [] 42 [17,23,137,547] 3
    (Fixed.tree 17 (Fixed.boundary 17) 42 [17,23,137,547] 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem anchor257Checked : SevenFixedStrong.sharpCheck (anchor := 257) [] 42 [11,43,257,23,137,547] 3
    (Fixed.tree 257 (Fixed.boundary 257) 42 [11,43,257,23,137,547] 3) = true := by decide +kernel
end W99

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  apply MathFleet.W43.bounded_of_initial_contradictions
  · intro P m C st
    exact W99.HighParts.initial C st
  · intro P m C st
    exact SevenFixedStrong.sharpSound C [] (by intro X N hmem; simp at hmem) _ _ _ _ W99.fiveChecked st
  · intro P m C st
    exact SevenFixedStrong.sharpSound C [] (by intro X N hmem; simp at hmem) _ _ _ _ W99.seventeenChecked st
  · intro P m C st
    exact SevenFixedStrong.sharpSound C [] (by intro X N hmem; simp at hmem) _ _ _ _ W99.anchor257Checked st
