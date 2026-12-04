import OMAStatements.S_oeis_a401119
import Mathlib

/-! Source-preserving bounded research integration for oeis-a401119 (@max-otc). Joint degree-eight and degree-twelve projection, normalized finite arithmetic, and the exact 361-representative cover. -/

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

def twelvePositiveOrbits : Finset (Finset ℕ) := {orbit 12 73, orbit 12 731, orbit 12 2047}

theorem twelve_positive_card : twelvePositiveOrbits.card = 3 := by decide +kernel

def twelveClassReps : List ℕ := [41, 59, 89, 97, 101, 157, 187, 209, 251, 283, 307, 341, 367, 397, 461, 479, 671]

def twelveCodeWords : List ℕ := [
  1809258296079412344106219713829877779620847892857050250063801125845680128256,
  8861847575716419609587286877400039595850412575730613738143098123355291651,
  10601109348716622118380405212039391840151819381785624680681103348427915265,
  452313010345006485854787787646537477413013268247650197959845169917933406720,
  5976912336320659698987711222372850353155816144462689264598092863896551426,
  904625897470511542896622387190033008561262569693496250533987787660851150848,
  43874346312577251048352061185801326574616413851246497811057816650124844794624,
  3540609987750686749329203754206245190957372336500670718810545738202873856,
  96255436191999984490119761443797770351969727820950757719176644658435,
  1356952376243323134602054245088959690801417551925766152014982910742750036480,
  41410795663129222882714609020206229390087625244912062935174482774458368,
  3171490481382512188389615578181775237577083468824462548391473712887379265282,
  1267117502997732855960557360822772998206666041781912863291869526818816,
  151948847781565635828399404027964503195324379603058548875028445402578485248,
  98607734685281634587544358268955801334286605667627060666313702158989524992256,
  483203124938093380270351646935609713157241889805544076218616708923195392,
  8848038870475795859066061056056940205685270530585622911103760009051635713,
  315940095172941616282698821583316714881557960861217069455198126086,
  99961139590821771592631655814749555206682311880435120563586309747503215612928,
  1766847066012525326319447988257490920276234449869324239746682727459454983,
  104031955363081520616919049031625366445509957688868799291336848456695303635712,
  84130196738236779481791621905976916417094700151257537576366746705226039951616,
  324727167828054157098769141016603748095521872213056690478183656233927704579,
  7067415219420158591078934578735555114137182639142813297888989050828751361,
  452347465235005356964229312490557056231840765632004552879375419628301846016,
  41410583393336425725628044339549984493274647467810786577023634153603072,
  906392544863192958332065727372682312729345916337373386584444880737559117824,
  23050754400413919911426486803528431010994038216686038228789333622980608,
  3533694214711629549578870836796272710166494076050115016946265549109854208,
  386939588066307776568705795665460258806149365603370911922021635899841865475,
  1356952349327236231121420523807108882674481238874221582497064151694629143040,
  27607330531749430377065147573754068694523380213108451766118786185297925,
  5300595219695572294277534016244865592943217172382271501825594218862608386,
  904625858927453335820655221793399499200782729576165304740341277314286419968,
  20705239451779314348346245397762158703130981651827813328118767241134087,
  30757273726304257118125933815189614502981739838710713127226435823887437529344,
  386497796244630789375901486391422621853110187384680897433803738536291584,
  392253851873494926030357851607650867884199180513196403493095194969501859841,
  452316731131526546947950612387190690175830209288888336568106979503646967044,
  2713911654151600033998033856411729980198015420216723788531124191926048261632,
  527795599339566835155188288735752010735965208175171198733053394944,
  3574331612046671523855769855453782671208329303108896200180585827591729971243,
  6901746351611427056102417325572405016455649742784826500010534408159232,
  330400401851566663737758242747841091441363888833525665370595601096602812419,
  1501820032021584614694058063563520246722361696773198525408484641763009495553,
  452317809296962500377204766963272466597383273124479370688683939111299449856,
  5328148285035316224953666668862678210736664608266387059135130471198031874,
  135221286226271996140084331144322007434037791919503483747867801157638,
  64680737509167184919346682832354958943291020825160670791716903775229211771648,
  3540595878371847493484659516013747335658861486280079245890341067963760640,
  82775461251486428771864788132678897341060417771630533839466956604416,
  1356952349245507362018768777781811209209638316144898348325755874118820102656,
  1021458775261884723313643732601447532057542171947886736919654646232907776,
  2266864838136242316576058252336588254106013200561624842083961184396387550466,
  904625805007592140304780558248156517862136597018211960145918889046243803136,
  20705450076886568710917625954322423248208563662087906602353213521199104,
  3169723634844300083206414336796998509833865406577326919838134625154776432896,
  48393104269142459075633555386397237294290680609672680445657519978119168,
  210254800771979660824398781280033402624919735964423600932081979305283289089,
  452318779771536381667271485195842627916085731327207506055084272509939381047,
  1810031345590146221583395497287891676421992144368391451996848415191578379264,
  1766860335361262985782647511803832244746091067987215999765697675430789125,
  10601217399029085031038222630254991999363869878577346048190822567701905414,
  11760134063166982978452215416004690412638620495817657314816863813044000653568,
  12788935981425667074858114296153699791807665810572271181284937218280914947,
  1356938572709745851102109417738004986625456033156742576259405017415233307136,
  453147959894110893443579080054505698643274137845276965459072769566783328256,
  6301294414619828751199867232200425923459668204202354677577133522797395970,
  906395497714792936663746776407250731789301967250136509484435716435165052932,
  2713897796739050082802983800041825475767937455900831960976313063052352160512,
  6902274554688801093004210833790094663206814866182687904791879712112640,
  121912448101583875711324718975410037223531079498539869369730989530848167683,
  13830452649889906671780668154411994574393355409410962476444021706063872,
  339385314947500621301107691233724817854510318483597281919298961427,
  83683177583018521584921309678241736150655306853941045903685181391142700211202,
  6012069340903035185043946962000876661592800894419459343693703721058304,
  8854940773969263429105485867217093198131412656482883737637856191317409797,
  3533694550811666327375530804066350132652403952349387025052987024170024960,
  80879841611273354090820588964585190811814465241917718693382950692608,
  12381732948610547200025056005254146968102668862888647062420522864297902081,
  452313037302893064705384860291077344106413199000222716430600674097806442496,
  30306437828797406693343320140695651219237370617518053822215982138768226483968,
  1766868021924438951186858582767678907823516629951258731594501747585843244,
  2268637886093696841470556848760117126621605052777472055556318544228020912900,
  2713877091570359847067929465765409556684709469012757126443750438244783751424,
  41411005464954004172267479121056041000831603235196817062169245014491136,
  1356938545749807218641690918665320367695757291976313468732129854570725638657,
  53380694404172143265087568133838903161511590135987132684062808598380544,
  5300541299647444730867614912062814666334446319016841844265947833905119234,
  906394781906884547133540290900462064820854711042585203421592743920239902787,
  1809278596919664084800106604780402448530732039702038066066069031710607344384,
  3540608724004304050752151585623339265183589158358898145862757180600614912,
  10601163689761081064104922084054331698943499219765465948441767873884454915,
  1356938572711809143907223105695029748123408593339571008156847950425970114560,
  862718295817083586512893317247359284173786663268669629961291759259484167,
  15830949700519635922397992858824148558811761730745175073821901542608619985408,
  904625697167836003500542368818474144892712315917198667690735695863717363712,
  254425977538711973066214586248736356317272312647977567076050173646638153807,
  2265097957265853531702995799894880499412974187278799570649482950332590850304,
  34589612398319078105163112401672930453213936130316814686106721961641472,
  13803494339091054760824892529606185509998336658164591190275014667862016,
  315940095160770324594114585511800467664681372177947430641071032155,
  48366144320868321734543933365181544177741828711006586036822987312922624,
  1766847803198554451996314141637631367966015734717071289530793895911292966,
  30228992200721965533052105791933559778240121754352233534004884415001185485568,
  1809258296140707388866434638900150381671113215084758684089395917311170445568,
  8861842310101836181728213590291737643935578199985361555593222505776939011,
  10601109348811431462991685642578110681717827618509963141703341024479281153,
  452312848585326482947596685648802823417570342302892364206513697856558217472,
  6218473458458329431547927677775553705281507160398406919982465641980362754,
  904625899471445084599208934453396931831725928463105783497129712700203466752,
  15378657557070508952524001398087132323941239746906480216271226543919215608576,
  6911645702251396914998143707395830808488822487299018161149006965768192,
  7067493044845354471449802654093360238386542614718846979634060437005272323,
  13830549850362814764966927146469426459002009854262212246308616832811520,
  41410795663129222862136666011188606698840592942528762295032091066236928,
  3171490481382520223088074036665307099845701614401572914138647642281609266946,
  3235193609699729561069187198848689000485609704742574948425143024680960,
  233223812761782691128561387649679362182092113932765190292535335742086578232,
  14929857697377353793032480178733548749109589828457755630039854067843250257920,
  1559875555037421336378126983177318634359494667078063744139199734203352064,
  8848038863482401490451309521317477888305134595141215418183757540014161921,
  135115673430912060786836068902803278137730046103173906675106238693382,
  14474011208584424190085553722159808728677703292770363086108693341726652467968,
  1766847066012525301850229059590535656131813995763097696472139173826920455,
  14021698495011509330627541153778125607861725270847359581273704451493326750464,
  13569392359247222895553052916307727969970031014767207887916798479448408195328,
  47884318997464807294824388093192782616727632971327752522239210497484521475]

def twelveReductionCode (d : ℕ) : ℕ :=
  ((twelveCodeWords.getD (d / 32) 0) / 256^(d%32)) % 256

def twelveReducedIntegerTest (d : ℕ) : Prop :=
  let c := twelveReductionCode d
  if c = 0 then d.gcd 4095 ≠ 1
  else if c < 4 then d%7 = 2^(c-1)
  else if c < 8 then d%15 = 2^(c-4)
  else if c < 14 then d%63 = 2^(c-8)
  else if c < 38 then orbit 12 d ∈ twelvePositiveOrbits
  else
    let k := (c-38)/12
    let j := (c-38)%12
    let r := twelveClassReps.getD k 0
    k < twelveClassReps.length ∧
      (d = (2^j*r)%4095 ∨ (d*r)%4095 = 2^j)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem twelve_reduction_table : ∀ d : Fin 4095, twelveReducedIntegerTest d.val := by
  unfold twelveReducedIntegerTest
  decide +kernel

theorem twelve_reduced_unit_cover (d : ℕ) (hd : d < 4095) (hu : d.gcd 4095 = 1) :
    (∃ j < 3, d%7 = 2^j) ∨ (∃ j < 4, d%15 = 2^j) ∨ (∃ j < 6, d%63 = 2^j) ∨
    orbit 12 d ∈ twelvePositiveOrbits ∨
    ∃ r ∈ twelveClassReps, ∃ j < 12, d = (2^j*r)%4095 ∨ (d*r)%4095=2^j := by
  obtain h := twelve_reduction_table ⟨d,hd⟩
  change twelveReducedIntegerTest d at h
  let c := twelveReductionCode d
  change (if c=0 then _ else _) at h
  split at h
  next => exact (h hu).elim
  next h0 =>
    split at h
    next h4 => exact Or.inl ⟨c-1, by change c < 4 at h4; omega, h⟩
    next hc4 =>
      split at h
      next h8 => exact Or.inr (Or.inl ⟨c-4, by change c < 8 at h8; omega, h⟩)
      next hc8 =>
        split at h
        next h14 => exact Or.inr (Or.inr (Or.inl ⟨c-8, by change c < 14 at h14; omega, h⟩))
        next hc14 =>
          split at h
          next h38 => exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          next hc38 =>
            obtain ⟨hk,hr⟩ := h
            let k := (c-38)/12
            let j := (c-38)%12
            have hkr : twelveClassReps.getD k 0 ∈ twelveClassReps := by
              rw [List.getD_eq_getElem _ _ hk]
              exact List.getElem_mem _
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_,hkr,j,Nat.mod_lt _ (by decide),hr⟩)))

end

section

variable {K : Type*} [Field K]

def differenceFiber (d : ℕ) (a b : K) : Set K :=
  {x : K | (x + a) ^ d + x ^ d = b}

theorem difference_scale (d : ℕ) (a x : K) :
    (a * x + a) ^ d + (a * x) ^ d =
      a ^ d * ((x + 1) ^ d + x ^ d) := by
  rw [show a * x + a = a * (x + 1) by ring]
  rw [mul_pow, mul_pow, mul_add]

def fiberScalingEquiv (d : ℕ) (a b : K) (ha : a ≠ 0) :
    differenceFiber d (1 : K) b ≃ differenceFiber d a (a ^ d * b) where
  toFun x := by
    refine ⟨a * (x : K), ?_⟩
    change (a * (x : K) + a) ^ d + (a * (x : K)) ^ d = a ^ d * b
    rw [difference_scale]
    exact congrArg (fun z : K => a ^ d * z) x.property
  invFun y := by
    refine ⟨a⁻¹ * (y : K), ?_⟩
    change (a⁻¹ * (y : K) + 1) ^ d + (a⁻¹ * (y : K)) ^ d = b
    have hs := difference_scale d a (a⁻¹ * (y : K))
    have hc : a * (a⁻¹ * (y : K)) = (y : K) := by
      simp [ha]
    rw [hc] at hs
    have hy : ((y : K) + a) ^ d + (y : K) ^ d = a ^ d * b := y.property
    exact mul_left_cancel₀ (pow_ne_zero d ha) (hs.symm.trans hy)
  left_inv := by
    intro x
    apply Subtype.ext
    change a⁻¹ * (a * (x : K)) = (x : K)
    simp [ha]
  right_inv := by
    intro y
    apply Subtype.ext
    change a * (a⁻¹ * (y : K)) = (y : K)
    simp [ha]

theorem ncard_differenceFiber_scale (d : ℕ) (a b : K) (ha : a ≠ 0) :
    (differenceFiber d a (a ^ d * b)).ncard =
      (differenceFiber d (1 : K) b).ncard := by
  exact (Set.ncard_congr' (fiberScalingEquiv d a b ha)).symm

theorem ncard_differenceFiber_normalize (d : ℕ) (a b : K) (ha : a ≠ 0) :
    (differenceFiber d a b).ncard =
      (differenceFiber d (1 : K) ((a ^ d)⁻¹ * b)).ncard := by
  have h := ncard_differenceFiber_scale d a ((a ^ d)⁻¹ * b) ha
  have hc : a ^ d * ((a ^ d)⁻¹ * b) = b := by
    simp [pow_ne_zero d ha]
  rw [hc] at h
  exact h

theorem diffUnif_eq_normalized (n d : ℕ) :
    OMA.S_oeis_a401119.diffUnif n d =
      sSup {m : ℕ | ∃ b : GaloisField 2 n,
        m = Set.ncard {x : GaloisField 2 n | (x + 1) ^ d + x ^ d = b}} := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply congrArg sSup
  ext m
  constructor
  · rintro ⟨a, ha, b, rfl⟩
    exact ⟨(a ^ d)⁻¹ * b, ncard_differenceFiber_normalize d a b ha⟩
  · rintro ⟨b, rfl⟩
    exact ⟨1, one_ne_zero, b, rfl⟩

theorem diffUnif_le_card (n d : ℕ) :
    OMA.S_oeis_a401119.diffUnif n d ≤ Nat.card (GaloisField 2 n) := by
  unfold OMA.S_oeis_a401119.diffUnif
  refine csSup_le ?_ ?_
  · exact ⟨Set.ncard {x : GaloisField 2 n | (x + 1) ^ d + x ^ d = 0},
      1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    exact Set.ncard_le_card _

theorem diffUnif_le_pow (n d : ℕ) (hn : n ≠ 0) :
    OMA.S_oeis_a401119.diffUnif n d ≤ 2 ^ n := by
  rw [← GaloisField.card 2 n hn]
  exact diffUnif_le_card n d

variable [CharP K 2]

theorem difference_frobenius (d k : ℕ) (a x : K) :
    (x + a) ^ (2 ^ k * d) + x ^ (2 ^ k * d) =
      iterateFrobenius K 2 k ((x + a) ^ d + x ^ d) := by
  rw [map_add]
  simp only [iterateFrobenius_def, ← pow_mul, Nat.mul_comm d]

theorem differenceFiber_frobenius (d k : ℕ) (a b : K) :
    differenceFiber (2 ^ k * d) a (iterateFrobenius K 2 k b) =
      differenceFiber d a b := by
  ext x
  change (x + a) ^ (2 ^ k * d) + x ^ (2 ^ k * d) =
      iterateFrobenius K 2 k b ↔ (x + a) ^ d + x ^ d = b
  rw [difference_frobenius]
  exact (iterateFrobenius K 2 k).injective.eq_iff

theorem diffUnif_frobenius (n d k : ℕ) :
    OMA.S_oeis_a401119.diffUnif n (2 ^ k * d) =
      OMA.S_oeis_a401119.diffUnif n d := by
  have hsurj : Function.Surjective (iterateFrobenius (GaloisField 2 n) 2 k) :=
    Finite.injective_iff_surjective.mp
      (iterateFrobenius (GaloisField 2 n) 2 k).injective
  unfold OMA.S_oeis_a401119.diffUnif
  apply congrArg sSup
  ext m
  constructor
  · rintro ⟨a, ha, b, rfl⟩
    obtain ⟨c, rfl⟩ := hsurj b
    exact ⟨a, ha, c, congrArg Set.ncard (differenceFiber_frobenius d k a c)⟩
  · rintro ⟨a, ha, b, rfl⟩
    exact ⟨a, ha, iterateFrobenius (GaloisField 2 n) 2 k b,
      (congrArg Set.ncard (differenceFiber_frobenius d k a b)).symm⟩

theorem diffUnif_congr (n d e : ℕ)
    (h : ∀ x : GaloisField 2 n, x ^ d = x ^ e) :
    OMA.S_oeis_a401119.diffUnif n d = OMA.S_oeis_a401119.diffUnif n e := by
  unfold OMA.S_oeis_a401119.diffUnif
  simp_rw [h]

theorem galoisField_pow_mod (n d : ℕ) (hn : n ≠ 0) (hd : d ≠ 0)
    (hr : d % (2 ^ n - 1) ≠ 0) (x : GaloisField 2 n) :
    x ^ d = x ^ (d % (2 ^ n - 1)) := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  by_cases hx : x = 0
  · simp [hx, hd, hr]
  have hp : x ^ (2 ^ n - 1) = 1 := by
    simpa only [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn] using
      (FiniteField.pow_card_sub_one_eq_one x hx)
  calc
    x ^ d = x ^ (d % (2 ^ n - 1) + (2 ^ n - 1) * (d / (2 ^ n - 1))) :=
      congrArg (fun e : ℕ => x ^ e) (Nat.mod_add_div d (2 ^ n - 1)).symm
    _ = x ^ (d % (2 ^ n - 1)) := by
      rw [pow_add, pow_mul, hp, one_pow, mul_one]

theorem diffUnif_mod (n d : ℕ) (hn : n ≠ 0) (hd : d ≠ 0)
    (hr : d % (2 ^ n - 1) ≠ 0) :
    OMA.S_oeis_a401119.diffUnif n d =
      OMA.S_oeis_a401119.diffUnif n (d % (2 ^ n - 1)) := by
  exact diffUnif_congr n d (d % (2 ^ n - 1)) (galoisField_pow_mod n d hn hd hr)

theorem diffUnif_shift_mod (n d k : ℕ) (hn : n ≠ 0) (hd : d ≠ 0)
    (hr : (2 ^ k * d) % (2 ^ n - 1) ≠ 0) :
    OMA.S_oeis_a401119.diffUnif n ((2 ^ k * d) % (2 ^ n - 1)) =
      OMA.S_oeis_a401119.diffUnif n d := by
  calc
    OMA.S_oeis_a401119.diffUnif n ((2 ^ k * d) % (2 ^ n - 1)) =
        OMA.S_oeis_a401119.diffUnif n (2 ^ k * d) :=
      (diffUnif_mod n (2 ^ k * d) hn
        (Nat.mul_ne_zero (pow_ne_zero k (by decide)) hd) hr).symm
    _ = OMA.S_oeis_a401119.diffUnif n d := diffUnif_frobenius n d k


def inversePowerFiberEquiv (d e : ℕ)
    (hinv : ∀ x : K, (x ^ d) ^ e = x)
    (hrev : ∀ x : K, (x ^ e) ^ d = x) (a b : K) :
    differenceFiber d a b ≃ differenceFiber e b a where
  toFun x := by
    refine ⟨(x : K) ^ d, ?_⟩
    change ((x : K) ^ d + b) ^ e + ((x : K) ^ d) ^ e = a
    have hs : (x : K) ^ d + b = ((x : K) + a) ^ d :=
      (add_comm _ _).trans (CharTwo.add_eq_iff_eq_add.mp x.property).symm
    rw [hs, hinv, hinv]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  invFun y := by
    refine ⟨(y : K) ^ e, ?_⟩
    change ((y : K) ^ e + a) ^ d + ((y : K) ^ e) ^ d = b
    have hs : (y : K) ^ e + a = ((y : K) + b) ^ e :=
      (add_comm _ _).trans (CharTwo.add_eq_iff_eq_add.mp y.property).symm
    rw [hs, hrev, hrev]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  left_inv := by
    intro x
    apply Subtype.ext
    exact hinv (x : K)
  right_inv := by
    intro y
    apply Subtype.ext
    exact hrev (y : K)

omit [CharP K 2] in
theorem power_injective_of_inverse (d e : ℕ)
    (hinv : ∀ x : K, (x ^ d) ^ e = x) :
    Function.Injective (fun x : K => x ^ d) := by
  intro x y h
  have hh := congrArg (fun z : K => z ^ e) h
  simpa only [hinv] using hh

theorem differenceFiber_zero_eq_empty_of_injective (d : ℕ)
    (hinj : Function.Injective (fun x : K => x ^ d)) (a : K) (ha : a ≠ 0) :
    differenceFiber d a 0 = ∅ := by
  ext x
  constructor
  · intro hx
    have heq : (x + a) ^ d = x ^ d := CharTwo.add_eq_zero.mp hx
    have hxa : x + a = x := hinj heq
    have ha0 : a = 0 := add_left_cancel (hxa.trans (add_zero x).symm)
    exact (ha ha0).elim
  · intro hx
    exact hx.elim

theorem ncard_differenceFiber_le_diffUnif (n d : ℕ) (a b : GaloisField 2 n)
    (ha : a ≠ 0) :
    (differenceFiber d a b).ncard ≤ OMA.S_oeis_a401119.diffUnif n d := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply le_csSup
  · refine ⟨Nat.card (GaloisField 2 n), ?_⟩
    rintro m ⟨u, hu, v, rfl⟩
    exact Set.ncard_le_card _
  · exact ⟨a, ha, b, rfl⟩

theorem diffUnif_le_of_power_inverse (n d e : ℕ)
    (hinv : ∀ x : GaloisField 2 n, (x ^ d) ^ e = x)
    (hrev : ∀ x : GaloisField 2 n, (x ^ e) ^ d = x) :
    OMA.S_oeis_a401119.diffUnif n d ≤ OMA.S_oeis_a401119.diffUnif n e := by
  apply csSup_le
  · exact ⟨(differenceFiber d (1 : GaloisField 2 n) 0).ncard,
      1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    by_cases hb : b = 0
    · subst b
      change (differenceFiber d a 0).ncard ≤ _
      rw [differenceFiber_zero_eq_empty_of_injective d
        (power_injective_of_inverse d e hinv) a ha, Set.ncard_empty]
      exact Nat.zero_le _
    · calc
        (differenceFiber d a b).ncard = (differenceFiber e b a).ncard :=
          Set.ncard_congr' (inversePowerFiberEquiv d e hinv hrev a b)
        _ ≤ OMA.S_oeis_a401119.diffUnif n e :=
          ncard_differenceFiber_le_diffUnif n e b a hb

theorem diffUnif_eq_of_power_inverse (n d e : ℕ)
    (hinv : ∀ x : GaloisField 2 n, (x ^ d) ^ e = x)
    (hrev : ∀ x : GaloisField 2 n, (x ^ e) ^ d = x) :
    OMA.S_oeis_a401119.diffUnif n d = OMA.S_oeis_a401119.diffUnif n e :=
  le_antisymm (diffUnif_le_of_power_inverse n d e hinv hrev)
    (diffUnif_le_of_power_inverse n e d hrev hinv)

theorem power_comp_mod_inverse (n d e : ℕ) (hn : n ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hde : (d * e) % (2 ^ n - 1) = 1)
    (x : GaloisField 2 n) :
    (x ^ d) ^ e = x := by
  calc
    (x ^ d) ^ e = x ^ (d * e) := (pow_mul x d e).symm
    _ = x ^ ((d * e) % (2 ^ n - 1)) :=
      galoisField_pow_mod n (d * e) hn (Nat.mul_ne_zero hd he) (by omega) x
    _ = x := by rw [hde, pow_one]

theorem diffUnif_eq_of_mod_inverse (n d e : ℕ) (hn : n ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hde : (d * e) % (2 ^ n - 1) = 1) :
    OMA.S_oeis_a401119.diffUnif n d = OMA.S_oeis_a401119.diffUnif n e := by
  apply diffUnif_eq_of_power_inverse n d e
  · exact power_comp_mod_inverse n d e hn hd he hde
  · apply power_comp_mod_inverse n e d hn he hd
    simpa only [Nat.mul_comm e d] using hde

end

section

def kasamiExponent (k : ℕ) : ℕ :=
  2 ^ (2 * k) - 2 ^ k + 1

theorem kasami_exponent_positive (k : ℕ) : 0 < kasamiExponent k := by
  unfold kasamiExponent
  omega

theorem kasami_exponent_add (k : ℕ) :
    kasamiExponent k + 2 ^ k = 2 ^ (2 * k) + 1 := by
  have hle : 2 ^ k ≤ 2 ^ (2 * k) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ 2 * k)
  unfold kasamiExponent
  omega

end

section

open OMA.S_oeis_a401119

theorem differenceFiber_map_le {K L : Type*} [Field K] [Field L] [Finite L]
    (f : K →+* L) (d : ℕ) (a b : K) :
    (differenceFiber d a b).ncard ≤ (differenceFiber d (f a) (f b)).ncard := by
  apply Set.ncard_le_ncard_of_injOn f
  · intro x hx
    change (f x + f a) ^ d + f x ^ d = f b
    have h : (x + a) ^ d + x ^ d = b := hx
    simpa only [map_add, map_pow] using congrArg f h
  · exact f.injective.injOn

theorem galoisField_subfield_embeds {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) :
    Nonempty (GaloisField 2 t →ₐ[ZMod 2] GaloisField 2 n) := by
  apply FiniteField.nonempty_algHom_of_finrank_dvd
  rw [GaloisField.finrank 2 ht, GaloisField.finrank 2 hn]
  exact hdiv

theorem diffUnif_subfield_le {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) (d : ℕ) :
    diffUnif t d ≤ diffUnif n d := by
  obtain ⟨f⟩ := galoisField_subfield_embeds ht hn hdiv
  apply csSup_le
  · exact ⟨(differenceFiber d (1 : GaloisField 2 t) 0).ncard,
      1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    calc
      (differenceFiber d a b).ncard ≤ (differenceFiber d (f a) (f b)).ncard :=
        differenceFiber_map_le f.toRingHom d a b
      _ ≤ diffUnif n d :=
        ncard_differenceFiber_le_diffUnif n d (f a) (f b) ((map_ne_zero f).mpr ha)

theorem diffUnif_subfield_mod_le {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) (d : ℕ) (hd : d ≠ 0) (hr : d % (2 ^ t - 1) ≠ 0) :
    diffUnif t (d % (2 ^ t - 1)) ≤ diffUnif n d := by
  rw [← diffUnif_mod t d ht hd hr]
  exact diffUnif_subfield_le ht hn hdiv d

theorem diffUnif_linear (t : ℕ) (ht : t ≠ 0) :
    diffUnif t 1 = 2 ^ t := by
  apply le_antisymm (diffUnif_le_pow t 1 ht)
  have hset : differenceFiber 1 (1 : GaloisField 2 t) 1 = Set.univ := by
    ext x
    change ((x + 1) ^ 1 + x ^ 1 = 1) ↔ x ∈ Set.univ
    simp only [pow_one, Set.mem_univ, iff_true]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  have h := ncard_differenceFiber_le_diffUnif t 1 (1 : GaloisField 2 t) 1 one_ne_zero
  rwa [hset, Set.ncard_univ, GaloisField.card 2 t ht] at h

theorem linear_subfield_obstruction {t n d : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) (hd : d ≠ 0) (hr : d % (2 ^ t - 1) = 1) :
    2 ^ t ≤ diffUnif n d := by
  have h := diffUnif_subfield_mod_le ht hn hdiv d hd (by omega)
  rwa [hr, diffUnif_linear t ht] at h

theorem nonadmissible_of_linear_subfield {t n d : ℕ} (ht : 3 ≤ t) (hn : n ≠ 0)
    (hdiv : t ∣ n) (hd : d ≠ 0) (hr : d % (2 ^ t - 1) = 1) :
    diffUnif n d ≠ 4 := by
  have h := linear_subfield_obstruction (by omega) hn hdiv hd hr
  have height : 8 ≤ 2 ^ t := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
  omega

end

section

/-- Coefficients of a polynomial-basis word in GF(2)[X]/(1+X+...+X^12). -/
def phi13Decode (a : ℕ) (i : Fin 12) : ZMod 2 := (a / 2^i.val : ℕ)

def phi13Convolution (u v : Fin 12 → ZMod 2) : Fin 23 → ZMod 2 :=
  ![u 0*v 0, u 0*v 1+u 1*v 0, u 0*v 2+u 1*v 1+u 2*v 0, u 0*v 3+u 1*v 2+u 2*v 1+u 3*v 0, u 0*v 4+u 1*v 3+u 2*v 2+u 3*v 1+u 4*v 0, u 0*v 5+u 1*v 4+u 2*v 3+u 3*v 2+u 4*v 1+u 5*v 0, u 0*v 6+u 1*v 5+u 2*v 4+u 3*v 3+u 4*v 2+u 5*v 1+u 6*v 0, u 0*v 7+u 1*v 6+u 2*v 5+u 3*v 4+u 4*v 3+u 5*v 2+u 6*v 1+u 7*v 0, u 0*v 8+u 1*v 7+u 2*v 6+u 3*v 5+u 4*v 4+u 5*v 3+u 6*v 2+u 7*v 1+u 8*v 0, u 0*v 9+u 1*v 8+u 2*v 7+u 3*v 6+u 4*v 5+u 5*v 4+u 6*v 3+u 7*v 2+u 8*v 1+u 9*v 0, u 0*v 10+u 1*v 9+u 2*v 8+u 3*v 7+u 4*v 6+u 5*v 5+u 6*v 4+u 7*v 3+u 8*v 2+u 9*v 1+u 10*v 0, u 0*v 11+u 1*v 10+u 2*v 9+u 3*v 8+u 4*v 7+u 5*v 6+u 6*v 5+u 7*v 4+u 8*v 3+u 9*v 2+u 10*v 1+u 11*v 0, u 1*v 11+u 2*v 10+u 3*v 9+u 4*v 8+u 5*v 7+u 6*v 6+u 7*v 5+u 8*v 4+u 9*v 3+u 10*v 2+u 11*v 1, u 2*v 11+u 3*v 10+u 4*v 9+u 5*v 8+u 6*v 7+u 7*v 6+u 8*v 5+u 9*v 4+u 10*v 3+u 11*v 2, u 3*v 11+u 4*v 10+u 5*v 9+u 6*v 8+u 7*v 7+u 8*v 6+u 9*v 5+u 10*v 4+u 11*v 3, u 4*v 11+u 5*v 10+u 6*v 9+u 7*v 8+u 8*v 7+u 9*v 6+u 10*v 5+u 11*v 4, u 5*v 11+u 6*v 10+u 7*v 9+u 8*v 8+u 9*v 7+u 10*v 6+u 11*v 5, u 6*v 11+u 7*v 10+u 8*v 9+u 9*v 8+u 10*v 7+u 11*v 6, u 7*v 11+u 8*v 10+u 9*v 9+u 10*v 8+u 11*v 7, u 8*v 11+u 9*v 10+u 10*v 9+u 11*v 8, u 9*v 11+u 10*v 10+u 11*v 9, u 10*v 11+u 11*v 10, u 11*v 11]

/-- Linear reduction: coefficient 12 adds to all twelve low coefficients;
degrees 13..22 wrap around since zeta^13=1. -/
def phi13Mul (u v : Fin 12 → ZMod 2) : Fin 12 → ZMod 2 :=
  let c:=phi13Convolution u v
  ![c 0+c 12+c 13, c 1+c 12+c 14, c 2+c 12+c 15, c 3+c 12+c 16, c 4+c 12+c 17, c 5+c 12+c 18, c 6+c 12+c 19, c 7+c 12+c 20, c 8+c 12+c 21, c 9+c 12+c 22, c 10+c 12, c 11+c 12]

variable {K : Type*} [Field K]

def phi13Eval (ι : ZMod 2 →+* K) (ζ : K) (v : Fin 12 → ZMod 2) : K :=
  ι (v 0)+ι (v 1)*ζ+ι (v 2)*ζ^2+ι (v 3)*ζ^3+ι (v 4)*ζ^4+ι (v 5)*ζ^5+ι (v 6)*ζ^6+ι (v 7)*ζ^7+ι (v 8)*ζ^8+ι (v 9)*ζ^9+ι (v 10)*ζ^10+ι (v 11)*ζ^11

def phi13WordVal (ι : ZMod 2 →+* K) (ζ : K) (a : ℕ) : K := phi13Eval ι ζ (phi13Decode a)

theorem phi13_eval_add (ι : ZMod 2 →+* K) (ζ : K) (u v : Fin 12 → ZMod 2) :
    phi13Eval ι ζ (u+v)=phi13Eval ι ζ u+phi13Eval ι ζ v := by
  simp only [phi13Eval, Pi.add_apply, map_add]
  ring

theorem phi13_pow_thirteen [CharP K 2] (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) : ζ^13=1 := by
  have h2 : (1:K)+1=0 := CharTwo.add_self_eq_zero _
  calc
    ζ^13=ζ*ζ^12 := by ring
    _=ζ*(1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) := congrArg (ζ*·) hζ
    _=ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11+ζ^12 := by ring
    _=1 := by rw [hζ]; linear_combination (ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11)*h2

set_option maxHeartbeats 1500000 in
theorem phi13_eval_mul [CharP K 2] (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) (u v : Fin 12 → ZMod 2) :
    phi13Eval ι ζ (phi13Mul u v)=phi13Eval ι ζ u*phi13Eval ι ζ v := by
  let c:=phi13Convolution u v
  have h13:=phi13_pow_thirteen ζ hζ
  have h14 : ζ^14=ζ := by
    calc
      _=ζ^13*ζ^1 := by ring
      _=_ := by simp only [h13,one_mul,pow_one]
  have h15 : ζ^15=ζ^2 := by
    calc
      _=ζ^13*ζ^2 := by ring
      _=_ := by rw [h13,one_mul]
  have h16 : ζ^16=ζ^3 := by
    calc
      _=ζ^13*ζ^3 := by ring
      _=_ := by rw [h13,one_mul]
  have h17 : ζ^17=ζ^4 := by
    calc
      _=ζ^13*ζ^4 := by ring
      _=_ := by rw [h13,one_mul]
  have h18 : ζ^18=ζ^5 := by
    calc
      _=ζ^13*ζ^5 := by ring
      _=_ := by rw [h13,one_mul]
  have h19 : ζ^19=ζ^6 := by
    calc
      _=ζ^13*ζ^6 := by ring
      _=_ := by rw [h13,one_mul]
  have h20 : ζ^20=ζ^7 := by
    calc
      _=ζ^13*ζ^7 := by ring
      _=_ := by rw [h13,one_mul]
  have h21 : ζ^21=ζ^8 := by
    calc
      _=ζ^13*ζ^8 := by ring
      _=_ := by rw [h13,one_mul]
  have h22 : ζ^22=ζ^9 := by
    calc
      _=ζ^13*ζ^9 := by ring
      _=_ := by rw [h13,one_mul]
  calc
    phi13Eval ι ζ (phi13Mul u v)=ι (c 0)+ι (c 1)*ζ+ι (c 2)*ζ^2+ι (c 3)*ζ^3+ι (c 4)*ζ^4+ι (c 5)*ζ^5+ι (c 6)*ζ^6+ι (c 7)*ζ^7+ι (c 8)*ζ^8+ι (c 9)*ζ^9+ι (c 10)*ζ^10+ι (c 11)*ζ^11+ι (c 12)*ζ^12+ι (c 13)*ζ^13+ι (c 14)*ζ^14+ι (c 15)*ζ^15+ι (c 16)*ζ^16+ι (c 17)*ζ^17+ι (c 18)*ζ^18+ι (c 19)*ζ^19+ι (c 20)*ζ^20+ι (c 21)*ζ^21+ι (c 22)*ζ^22 := by
      change ι (c 0+c 12+c 13)+ι (c 1+c 12+c 14)*ζ+ι (c 2+c 12+c 15)*ζ^2+ι (c 3+c 12+c 16)*ζ^3+ι (c 4+c 12+c 17)*ζ^4+ι (c 5+c 12+c 18)*ζ^5+ι (c 6+c 12+c 19)*ζ^6+ι (c 7+c 12+c 20)*ζ^7+ι (c 8+c 12+c 21)*ζ^8+ι (c 9+c 12+c 22)*ζ^9+ι (c 10+c 12)*ζ^10+ι (c 11+c 12)*ζ^11=_
      rw [hζ,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22]
      simp only [map_add]
      ring
    _ = phi13Eval ι ζ u*phi13Eval ι ζ v := by
      change ι (u 0*v 0)+ι (u 0*v 1+u 1*v 0)*ζ+ι (u 0*v 2+u 1*v 1+u 2*v 0)*ζ^2+ι (u 0*v 3+u 1*v 2+u 2*v 1+u 3*v 0)*ζ^3+ι (u 0*v 4+u 1*v 3+u 2*v 2+u 3*v 1+u 4*v 0)*ζ^4+ι (u 0*v 5+u 1*v 4+u 2*v 3+u 3*v 2+u 4*v 1+u 5*v 0)*ζ^5+ι (u 0*v 6+u 1*v 5+u 2*v 4+u 3*v 3+u 4*v 2+u 5*v 1+u 6*v 0)*ζ^6+ι (u 0*v 7+u 1*v 6+u 2*v 5+u 3*v 4+u 4*v 3+u 5*v 2+u 6*v 1+u 7*v 0)*ζ^7+ι (u 0*v 8+u 1*v 7+u 2*v 6+u 3*v 5+u 4*v 4+u 5*v 3+u 6*v 2+u 7*v 1+u 8*v 0)*ζ^8+ι (u 0*v 9+u 1*v 8+u 2*v 7+u 3*v 6+u 4*v 5+u 5*v 4+u 6*v 3+u 7*v 2+u 8*v 1+u 9*v 0)*ζ^9+ι (u 0*v 10+u 1*v 9+u 2*v 8+u 3*v 7+u 4*v 6+u 5*v 5+u 6*v 4+u 7*v 3+u 8*v 2+u 9*v 1+u 10*v 0)*ζ^10+ι (u 0*v 11+u 1*v 10+u 2*v 9+u 3*v 8+u 4*v 7+u 5*v 6+u 6*v 5+u 7*v 4+u 8*v 3+u 9*v 2+u 10*v 1+u 11*v 0)*ζ^11+ι (u 1*v 11+u 2*v 10+u 3*v 9+u 4*v 8+u 5*v 7+u 6*v 6+u 7*v 5+u 8*v 4+u 9*v 3+u 10*v 2+u 11*v 1)*ζ^12+ι (u 2*v 11+u 3*v 10+u 4*v 9+u 5*v 8+u 6*v 7+u 7*v 6+u 8*v 5+u 9*v 4+u 10*v 3+u 11*v 2)*ζ^13+ι (u 3*v 11+u 4*v 10+u 5*v 9+u 6*v 8+u 7*v 7+u 8*v 6+u 9*v 5+u 10*v 4+u 11*v 3)*ζ^14+ι (u 4*v 11+u 5*v 10+u 6*v 9+u 7*v 8+u 8*v 7+u 9*v 6+u 10*v 5+u 11*v 4)*ζ^15+ι (u 5*v 11+u 6*v 10+u 7*v 9+u 8*v 8+u 9*v 7+u 10*v 6+u 11*v 5)*ζ^16+ι (u 6*v 11+u 7*v 10+u 8*v 9+u 9*v 8+u 10*v 7+u 11*v 6)*ζ^17+ι (u 7*v 11+u 8*v 10+u 9*v 9+u 10*v 8+u 11*v 7)*ζ^18+ι (u 8*v 11+u 9*v 10+u 10*v 9+u 11*v 8)*ζ^19+ι (u 9*v 11+u 10*v 10+u 11*v 9)*ζ^20+ι (u 10*v 11+u 11*v 10)*ζ^21+ι (u 11*v 11)*ζ^22=_
      simp only [phi13Eval,map_add,map_mul]
      ring

theorem phi13Word_one (ι : ZMod 2 →+* K) (ζ : K) : phi13WordVal ι ζ 1=1 := by
  change ι (1)+ι (0)*ζ+ι (0)*ζ^2+ι (0)*ζ^3+ι (0)*ζ^4+ι (0)*ζ^5+ι (0)*ζ^6+ι (0)*ζ^7+ι (0)*ζ^8+ι (0)*ζ^9+ι (0)*ζ^10+ι (0)*ζ^11=1
  simp

theorem phi13_add_words (ι : ZMod 2 →+* K) (ζ : K) (a b c : ℕ)
    (h : ∀ i : Fin 12, phi13Decode c i=(phi13Decode a+phi13Decode b) i) :
    phi13WordVal ι ζ a+phi13WordVal ι ζ b=phi13WordVal ι ζ c := by
  unfold phi13WordVal
  rw [←phi13_eval_add,←funext h]

theorem phi13_mul_words [CharP K 2] (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) (a b c : ℕ)
    (h : ∀ i : Fin 12, phi13Decode c i=phi13Mul (phi13Decode a) (phi13Decode b) i) :
    phi13WordVal ι ζ a*phi13WordVal ι ζ b=phi13WordVal ι ζ c := by
  unfold phi13WordVal
  rw [←phi13_eval_mul ι ζ hζ,←funext h]

theorem phi13_ne_words [CharP K 2] (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) (a b c t : ℕ)
    (hadd : ∀ i : Fin 12, phi13Decode c i=(phi13Decode a+phi13Decode b) i)
    (hmul : ∀ i : Fin 12, phi13Decode 1 i=phi13Mul (phi13Decode c) (phi13Decode t) i) :
    phi13WordVal ι ζ a≠phi13WordVal ι ζ b := by
  intro he
  have hz := phi13_add_words ι ζ a b c hadd
  rw [he,CharTwo.add_self_eq_zero] at hz
  have h1 := phi13_mul_words ι ζ hζ c t 1 hmul
  rw [←hz,zero_mul,phi13Word_one] at h1
  exact zero_ne_one h1

end

section

theorem odd_automorphism_four_slots_fixed {K : Type*} [Field K] [CharP K 2] [Finite K]
    (σ : K →+* K) (S : Set K) (hcard : S.ncard ≤ 4)
    (hpair : ∀ y ∈ S, y + 1 ∈ S) (hmap : ∀ y ∈ S, σ y ∈ S)
    {x : K} (hx : x ∈ S) {m : ℕ} (hm : Odd m)
    (hperiod : (σ : K → K)^[m] x = x) : σ x = x := by
  classical
  by_cases hfix : σ x = x
  · exact hfix
  have htwo : σ (σ x) = x ∨ σ (σ x) = x + 1 := by
    by_cases hshift : σ x = x + 1
    · left
      calc
        σ (σ x) = σ (x + 1) := congrArg σ hshift
        _ = (x + 1) + 1 := by rw [map_add, map_one, hshift]
        _ = x := CharTwo.add_cancel_right x 1
    have hneq (z : K) : z ≠ z + 1 := by
      intro h
      exact zero_ne_one (add_left_cancel ((add_zero z).trans h))
    have hcom : x ≠ σ x + 1 := by
      intro h
      apply hshift
      calc
        σ x = (σ x + 1) + 1 := (CharTwo.add_cancel_right (σ x) 1).symm
        _ = x + 1 := congrArg (fun y : K => y + 1) h.symm
    have hcard4 : ({x, x + 1, σ x, σ x + 1} : Set K).ncard = 4 := by
      have h0 : x ∉ ({x + 1, σ x, σ x + 1} : Set K) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hneq x, fun h => hfix h.symm, hcom⟩
      have h1 : x + 1 ∉ ({σ x, σ x + 1} : Set K) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h => hshift h.symm, fun h => hfix (add_right_cancel h).symm⟩
      rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1,
        Set.ncard_pair (hneq (σ x))]
    have hsub : ({x, x + 1, σ x, σ x + 1} : Set K) ⊆ S := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with h | h | h | h
      · rw [h]; exact hx
      · rw [h]; exact hpair x hx
      · rw [h]; exact hmap x hx
      · rw [h]; exact hpair (σ x) (hmap x hx)
    have hS : ({x, x + 1, σ x, σ x + 1} : Set K) = S :=
      Set.eq_of_subset_of_ncard_le hsub (hcard.trans hcard4.ge)
    have hret : σ (σ x) ∈ ({x, x + 1, σ x, σ x + 1} : Set K) := by
      rw [hS]
      exact hmap (σ x) (hmap x hx)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hret
    rcases hret with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hfix (σ.injective h))
    · apply False.elim
      apply hshift
      apply σ.injective
      simpa only [map_add, map_one] using h
  have hfour : Function.IsPeriodicPt (σ : K → K) 4 x := by
    change σ (σ (σ (σ x))) = x
    rcases htwo with h | h
    · exact (congrArg (fun z : K => σ (σ z)) h).trans h
    · calc
        σ (σ (σ (σ x))) = σ (σ (x + 1)) := congrArg (fun z : K => σ (σ z)) h
        _ = x := by rw [map_add, map_one, map_add, map_one, h, CharTwo.add_cancel_right]
  have hp : Function.IsPeriodicPt (σ : K → K) m x := hperiod
  have hcop : m.Coprime 4 := hm.coprime_two_right.mul_right hm.coprime_two_right
  have hg := hp.gcd hfour
  rw [show m.gcd 4 = 1 from hcop] at hg
  exact hg

theorem odd_relative_frobenius_iterate {K : Type*} [Field K] [CharP K 2]
    (e r : ℕ) (x : K) :
    ((iterateFrobenius K 2 e : K → K)^[r]) x = iterateFrobenius K 2 (e * r) x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih, Nat.mul_succ, iterateFrobenius_add_apply]

theorem odd_relative_derivative_descent {n e m d : ℕ} (hn : n ≠ 0)
    (hnm : e * m = n) (hm : Odd m) (hdu : OMA.S_oeis_a401119.diffUnif n d ≤ 4)
    (b x : GaloisField 2 n) (hb : b ^ (2 ^ e) = b)
    (hx : (x + 1) ^ d + x ^ d = b) : x ^ (2 ^ e) = x := by
  classical
  let K := GaloisField 2 n
  let σ := iterateFrobenius K 2 e
  let S := differenceFiber d (1 : K) b
  have hcard : S.ncard ≤ 4 :=
    (ncard_differenceFiber_le_diffUnif n d 1 b one_ne_zero).trans hdu
  have hpair (y : K) (hy : y ∈ S) : y + 1 ∈ S := by
    change ((y + 1) + 1) ^ d + (y + 1) ^ d = b
    rw [CharTwo.add_cancel_right, add_comm]
    exact hy
  have hmap (y : K) (hy : y ∈ S) : σ y ∈ S := by
    change (σ y + 1) ^ d + (σ y) ^ d = b
    have hh := congrArg σ (show (y + 1) ^ d + y ^ d = b from hy)
    simp only [map_add, map_pow, map_one] at hh
    exact hh.trans (by simpa only [σ, iterateFrobenius_def] using hb)
  have hp : (σ : K → K)^[m] x = x := by
    let : Fintype K := Fintype.ofFinite _
    have hc : Fintype.card K = 2 ^ n := by
      simpa only [K, Nat.card_eq_fintype_card] using GaloisField.card 2 n hn
    change ((iterateFrobenius K 2 e : K → K)^[m]) x = x
    rw [odd_relative_frobenius_iterate, hnm, iterateFrobenius_def, ← hc]
    exact FiniteField.pow_card x
  have hf := odd_automorphism_four_slots_fixed σ S hcard hpair hmap
    (show x ∈ S from hx) hm hp
  simpa only [σ, iterateFrobenius_def] using hf

theorem diffUnif_gt_four_of_odd_descent_witness {n e m d : ℕ} (hn : n ≠ 0)
    (hnm : e * m = n) (hm : Odd m) (b x : GaloisField 2 n)
    (hb : b ^ (2 ^ e) = b) (hx : (x + 1) ^ d + x ^ d = b)
    (hout : x ^ (2 ^ e) ≠ x) : 4 < OMA.S_oeis_a401119.diffUnif n d := by
  by_contra h
  exact hout (odd_relative_derivative_descent hn hnm hm (Nat.le_of_not_gt h) b x hb hx)

end

section

variable {K : Type*} [Field K] [CharP K 2]

/-- Composition step for a short, explicitly checked powering chain. -/
theorem phi13_pow_step (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11)
    (u a b c p q : ℕ) (hp : (phi13WordVal ι ζ u)^p=phi13WordVal ι ζ a)
    (hq : (phi13WordVal ι ζ u)^q=phi13WordVal ι ζ b)
    (hm : ∀ i : Fin 12, phi13Decode c i=phi13Mul (phi13Decode a) (phi13Decode b) i) :
    (phi13WordVal ι ζ u)^(p+q)=phi13WordVal ι ζ c := by
  rw [pow_add,hp,hq]
  exact phi13_mul_words ι ζ hζ a b c hm

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_479 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^479+x^479=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 130)^1=V 130 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 130 130 130 6 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_3 := phi13_pow_step ι ζ hζ 130 6 130 780 2 1 p0_2 p0_1 (by decide +kernel)
  have p0_6 := phi13_pow_step ι ζ hζ 130 780 780 120 3 3 p0_3 p0_3 (by decide +kernel)
  have p0_7 := phi13_pow_step ι ζ hζ 130 120 130 782 6 1 p0_6 p0_1 (by decide +kernel)
  have p0_14 := phi13_pow_step ι ζ hζ 130 782 782 124 7 7 p0_7 p0_7 (by decide +kernel)
  have p0_28 := phi13_pow_step ι ζ hζ 130 124 124 2735 14 14 p0_14 p0_14 (by decide +kernel)
  have p0_29 := phi13_pow_step ι ζ hζ 130 2735 130 756 28 1 p0_28 p0_1 (by decide +kernel)
  have p0_58 := phi13_pow_step ι ζ hζ 130 756 756 2765 29 29 p0_29 p0_29 (by decide +kernel)
  have p0_59 := phi13_pow_step ι ζ hζ 130 2765 130 3278 58 1 p0_58 p0_1 (by decide +kernel)
  have p0_118 := phi13_pow_step ι ζ hζ 130 3278 3278 3369 59 59 p0_59 p0_59 (by decide +kernel)
  have p0_119 := phi13_pow_step ι ζ hζ 130 3369 130 3814 118 1 p0_118 p0_1 (by decide +kernel)
  have p0_238 := phi13_pow_step ι ζ hζ 130 3814 3814 2377 119 119 p0_119 p0_119 (by decide +kernel)
  have p0_239 := phi13_pow_step ι ζ hζ 130 2377 130 2504 238 1 p0_238 p0_1 (by decide +kernel)
  have p0_478 := phi13_pow_step ι ζ hζ 130 2504 2504 3509 239 239 p0_239 p0_239 (by decide +kernel)
  have p0_479 := phi13_pow_step ι ζ hζ 130 3509 130 476 478 1 p0_478 p0_1 (by decide +kernel)
  have p1_1 : (V 131)^1=V 131 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 131 131 131 7 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_3 := phi13_pow_step ι ζ hζ 131 7 131 905 2 1 p1_2 p1_1 (by decide +kernel)
  have p1_6 := phi13_pow_step ι ζ hζ 131 905 905 107 3 3 p1_3 p1_3 (by decide +kernel)
  have p1_7 := phi13_pow_step ι ζ hζ 131 107 131 2755 6 1 p1_6 p1_1 (by decide +kernel)
  have p1_14 := phi13_pow_step ι ζ hζ 131 2755 2755 3544 7 7 p1_7 p1_7 (by decide +kernel)
  have p1_28 := phi13_pow_step ι ζ hζ 131 3544 3544 3125 14 14 p1_14 p1_14 (by decide +kernel)
  have p1_29 := phi13_pow_step ι ζ hζ 131 3125 131 3823 28 1 p1_28 p1_1 (by decide +kernel)
  have p1_58 := phi13_pow_step ι ζ hζ 131 3823 3823 2312 29 29 p1_29 p1_29 (by decide +kernel)
  have p1_59 := phi13_pow_step ι ζ hζ 131 2312 131 195 58 1 p1_58 p1_1 (by decide +kernel)
  have p1_118 := phi13_pow_step ι ζ hζ 131 195 195 4088 59 59 p1_59 p1_59 (by decide +kernel)
  have p1_119 := phi13_pow_step ι ζ hζ 131 4088 131 3127 118 1 p1_118 p1_1 (by decide +kernel)
  have p1_238 := phi13_pow_step ι ζ hζ 131 3127 3127 1941 119 119 p1_119 p1_119 (by decide +kernel)
  have p1_239 := phi13_pow_step ι ζ hζ 131 1941 131 545 238 1 p1_238 p1_1 (by decide +kernel)
  have p1_478 := phi13_pow_step ι ζ hζ 131 545 545 1057 239 239 p1_239 p1_239 (by decide +kernel)
  have p1_479 := phi13_pow_step ι ζ hζ 131 1057 131 780 478 1 p1_478 p1_1 (by decide +kernel)
  have p2_1 : (V 272)^1=V 272 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 272 272 272 264 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_3 := phi13_pow_step ι ζ hζ 272 264 272 1911 2 1 p2_2 p2_1 (by decide +kernel)
  have p2_6 := phi13_pow_step ι ζ hζ 272 1911 1911 2626 3 3 p2_3 p2_3 (by decide +kernel)
  have p2_7 := phi13_pow_step ι ζ hζ 272 2626 272 1655 6 1 p2_6 p2_1 (by decide +kernel)
  have p2_14 := phi13_pow_step ι ζ hζ 272 1655 1655 2634 7 7 p2_7 p2_7 (by decide +kernel)
  have p2_28 := phi13_pow_step ι ζ hζ 272 2634 2634 3483 14 14 p2_14 p2_14 (by decide +kernel)
  have p2_29 := phi13_pow_step ι ζ hζ 272 3483 272 730 28 1 p2_28 p2_1 (by decide +kernel)
  have p2_58 := phi13_pow_step ι ζ hζ 272 730 730 3737 29 29 p2_29 p2_29 (by decide +kernel)
  have p2_59 := phi13_pow_step ι ζ hζ 272 3737 272 3868 58 1 p2_58 p2_1 (by decide +kernel)
  have p2_118 := phi13_pow_step ι ζ hζ 272 3868 3868 1016 59 59 p2_59 p2_59 (by decide +kernel)
  have p2_119 := phi13_pow_step ι ζ hζ 272 1016 272 1950 118 1 p2_118 p2_1 (by decide +kernel)
  have p2_238 := phi13_pow_step ι ζ hζ 272 1950 1950 510 119 119 p2_119 p2_119 (by decide +kernel)
  have p2_239 := phi13_pow_step ι ζ hζ 272 510 272 495 238 1 p2_238 p2_1 (by decide +kernel)
  have p2_478 := phi13_pow_step ι ζ hζ 272 495 495 2976 239 239 p2_239 p2_239 (by decide +kernel)
  have p2_479 := phi13_pow_step ι ζ hζ 272 2976 272 1447 478 1 p2_478 p2_1 (by decide +kernel)
  have p3_1 : (V 273)^1=V 273 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 273 273 273 265 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_3 := phi13_pow_step ι ζ hζ 273 265 273 1902 2 1 p3_2 p3_1 (by decide +kernel)
  have p3_6 := phi13_pow_step ι ζ hζ 273 1902 1902 2819 3 3 p3_3 p3_3 (by decide +kernel)
  have p3_7 := phi13_pow_step ι ζ hζ 273 2819 273 1937 6 1 p3_6 p3_1 (by decide +kernel)
  have p3_14 := phi13_pow_step ι ζ hζ 273 1937 1937 427 7 7 p3_7 p3_7 (by decide +kernel)
  have p3_28 := phi13_pow_step ι ζ hζ 273 427 427 1103 14 14 p3_14 p3_14 (by decide +kernel)
  have p3_29 := phi13_pow_step ι ζ hζ 273 1103 273 3999 28 1 p3_28 p3_1 (by decide +kernel)
  have p3_58 := phi13_pow_step ι ζ hζ 273 3999 3999 1023 29 29 p3_29 p3_29 (by decide +kernel)
  have p3_59 := phi13_pow_step ι ζ hζ 273 1023 273 785 58 1 p3_58 p3_1 (by decide +kernel)
  have p3_118 := phi13_pow_step ι ζ hζ 273 785 785 297 59 59 p3_59 p3_59 (by decide +kernel)
  have p3_119 := phi13_pow_step ι ζ hζ 273 297 273 1359 118 1 p3_118 p3_1 (by decide +kernel)
  have p3_238 := phi13_pow_step ι ζ hζ 273 1359 1359 3874 119 119 p3_119 p3_119 (by decide +kernel)
  have p3_239 := phi13_pow_step ι ζ hζ 273 3874 273 131 238 1 p3_238 p3_1 (by decide +kernel)
  have p3_478 := phi13_pow_step ι ζ hζ 273 131 131 7 239 239 p3_239 p3_239 (by decide +kernel)
  have p3_479 := phi13_pow_step ι ζ hζ 273 7 273 1911 478 1 p3_478 p3_1 (by decide +kernel)
  have p4_1 : (V 544)^1=V 544 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 544 544 544 1056 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_3 := phi13_pow_step ι ζ hζ 544 1056 544 1094 2 1 p4_2 p4_1 (by decide +kernel)
  have p4_6 := phi13_pow_step ι ζ hζ 544 1094 1094 3947 3 3 p4_3 p4_3 (by decide +kernel)
  have p4_7 := phi13_pow_step ι ζ hζ 544 3947 544 1126 6 1 p4_6 p4_1 (by decide +kernel)
  have p4_14 := phi13_pow_step ι ζ hζ 544 1126 1126 2923 7 7 p4_7 p4_7 (by decide +kernel)
  have p4_28 := phi13_pow_step ι ζ hζ 544 2923 2923 2450 14 14 p4_14 p4_14 (by decide +kernel)
  have p4_29 := phi13_pow_step ι ζ hζ 544 2450 544 2351 28 1 p4_28 p4_1 (by decide +kernel)
  have p4_58 := phi13_pow_step ι ζ hζ 544 2351 2351 1629 29 29 p4_29 p4_29 (by decide +kernel)
  have p4_59 := phi13_pow_step ι ζ hζ 544 1629 544 3644 58 1 p4_58 p4_1 (by decide +kernel)
  have p4_118 := phi13_pow_step ι ζ hζ 544 3644 3644 2032 59 59 p4_59 p4_59 (by decide +kernel)
  have p4_119 := phi13_pow_step ι ζ hζ 544 2032 544 391 118 1 p4_118 p4_1 (by decide +kernel)
  have p4_238 := phi13_pow_step ι ζ hζ 544 391 391 31 119 119 p4_119 p4_119 (by decide +kernel)
  have p4_239 := phi13_pow_step ι ζ hζ 544 31 544 542 238 1 p4_238 p4_1 (by decide +kernel)
  have p4_478 := phi13_pow_step ι ζ hζ 544 542 542 372 239 239 p4_239 p4_239 (by decide +kernel)
  have p4_479 := phi13_pow_step ι ζ hζ 544 372 544 1686 478 1 p4_478 p4_1 (by decide +kernel)
  have p5_1 : (V 545)^1=V 545 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 545 545 545 1057 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_3 := phi13_pow_step ι ζ hζ 545 1057 545 583 2 1 p5_2 p5_1 (by decide +kernel)
  have p5_6 := phi13_pow_step ι ζ hζ 545 583 583 4042 3 3 p5_3 p5_3 (by decide +kernel)
  have p5_7 := phi13_pow_step ι ζ hζ 545 4042 545 633 6 1 p5_6 p5_1 (by decide +kernel)
  have p5_14 := phi13_pow_step ι ζ hζ 545 633 633 2718 7 7 p5_7 p5_7 (by decide +kernel)
  have p5_28 := phi13_pow_step ι ζ hζ 545 2718 2718 886 14 14 p5_14 p5_14 (by decide +kernel)
  have p5_29 := phi13_pow_step ι ζ hζ 545 886 545 386 28 1 p5_28 p5_1 (by decide +kernel)
  have p5_58 := phi13_pow_step ι ζ hζ 545 386 386 14 29 29 p5_29 p5_29 (by decide +kernel)
  have p5_59 := phi13_pow_step ι ζ hζ 545 14 545 561 58 1 p5_58 p5_1 (by decide +kernel)
  have p5_118 := phi13_pow_step ι ζ hζ 545 561 561 1313 59 59 p5_59 p5_59 (by decide +kernel)
  have p5_119 := phi13_pow_step ι ζ hζ 545 1313 545 854 118 1 p5_118 p5_1 (by decide +kernel)
  have p5_238 := phi13_pow_step ι ζ hζ 545 854 854 3779 119 119 p5_119 p5_119 (by decide +kernel)
  have p5_239 := phi13_pow_step ι ζ hζ 545 3779 545 4030 238 1 p5_238 p5_1 (by decide +kernel)
  have p5_478 := phi13_pow_step ι ζ hζ 545 4030 4030 2046 239 239 p5_239 p5_239 (by decide +kernel)
  have p5_479 := phi13_pow_step ι ζ hζ 545 2046 545 1094 478 1 p5_478 p5_1 (by decide +kernel)
  have a0 : V 130+1=V 131 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 130 1 131 (by decide +kernel)
  have d0 : (V 130+1)^479+(V 130)^479=V 720 := by
    rw [a0]
    change (phi13WordVal ι ζ 131)^479+(phi13WordVal ι ζ 130)^479=phi13WordVal ι ζ 720
    rw [p1_479,p0_479]
    exact phi13_add_words ι ζ 780 476 720 (by decide +kernel)
  have d1 : (V 131+1)^479+(V 131)^479=V 720 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 272+1=V 273 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 272 1 273 (by decide +kernel)
  have d2 : (V 272+1)^479+(V 272)^479=V 720 := by
    rw [a2]
    change (phi13WordVal ι ζ 273)^479+(phi13WordVal ι ζ 272)^479=phi13WordVal ι ζ 720
    rw [p3_479,p2_479]
    exact phi13_add_words ι ζ 1911 1447 720 (by decide +kernel)
  have d3 : (V 273+1)^479+(V 273)^479=V 720 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 544+1=V 545 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 544 1 545 (by decide +kernel)
  have d4 : (V 544+1)^479+(V 544)^479=V 720 := by
    rw [a4]
    change (phi13WordVal ι ζ 545)^479+(phi13WordVal ι ζ 544)^479=phi13WordVal ι ζ 720
    rw [p5_479,p4_479]
    exact phi13_add_words ι ζ 1094 1686 720 (by decide +kernel)
  have d5 : (V 545+1)^479+(V 545)^479=V 720 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 130,V 131,V 272,V 273,V 544,V 545]
  have hmem (i : Fin 6) : (f i+1)^479+(f i)^479=V 720 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 131 130 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 272 130 402 1522 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 272 131 403 1837 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 273 130 403 1837 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 273 131 402 1522 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 273 272 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 544 130 674 1357 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 544 131 675 952 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 544 272 816 1849 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 544 273 817 3900 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 545 130 675 952 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 545 131 674 1357 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 545 272 817 3900 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 545 273 816 1849 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 545 544 1 1 (by decide +kernel) (by decide +kernel)
  have hinj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ne1_0 e)
      | exact False.elim (ne1_0 e.symm)
      | exact False.elim (ne2_0 e)
      | exact False.elim (ne2_0 e.symm)
      | exact False.elim (ne2_1 e)
      | exact False.elim (ne2_1 e.symm)
      | exact False.elim (ne3_0 e)
      | exact False.elim (ne3_0 e.symm)
      | exact False.elim (ne3_1 e)
      | exact False.elim (ne3_1 e.symm)
      | exact False.elim (ne3_2 e)
      | exact False.elim (ne3_2 e.symm)
      | exact False.elim (ne4_0 e)
      | exact False.elim (ne4_0 e.symm)
      | exact False.elim (ne4_1 e)
      | exact False.elim (ne4_1 e.symm)
      | exact False.elim (ne4_2 e)
      | exact False.elim (ne4_2 e.symm)
      | exact False.elim (ne4_3 e)
      | exact False.elim (ne4_3 e.symm)
      | exact False.elim (ne5_0 e)
      | exact False.elim (ne5_0 e.symm)
      | exact False.elim (ne5_1 e)
      | exact False.elim (ne5_1 e.symm)
      | exact False.elim (ne5_2 e)
      | exact False.elim (ne5_2 e.symm)
      | exact False.elim (ne5_3 e)
      | exact False.elim (ne5_3 e.symm)
      | exact False.elim (ne5_4 e)
      | exact False.elim (ne5_4 e.symm)
  exact ⟨V 720,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_461 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^461+x^461=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 772)^1=V 772 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 772 772 772 56 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_3 := phi13_pow_step ι ζ hζ 772 56 772 2274 2 1 p0_2 p0_1 (by decide +kernel)
  have p0_6 := phi13_pow_step ι ζ hζ 772 2274 2274 2553 3 3 p0_3 p0_3 (by decide +kernel)
  have p0_7 := phi13_pow_step ι ζ hζ 772 2553 772 3125 6 1 p0_6 p0_1 (by decide +kernel)
  have p0_14 := phi13_pow_step ι ζ hζ 772 3125 3125 1937 7 7 p0_7 p0_7 (by decide +kernel)
  have p0_28 := phi13_pow_step ι ζ hζ 772 1937 1937 427 14 14 p0_14 p0_14 (by decide +kernel)
  have p0_56 := phi13_pow_step ι ζ hζ 772 427 427 1103 28 28 p0_28 p0_28 (by decide +kernel)
  have p0_57 := phi13_pow_step ι ζ hζ 772 1103 772 90 56 1 p0_56 p0_1 (by decide +kernel)
  have p0_114 := phi13_pow_step ι ζ hζ 772 90 90 3771 57 57 p0_57 p0_57 (by decide +kernel)
  have p0_115 := phi13_pow_step ι ζ hζ 772 3771 772 2188 114 1 p0_114 p0_1 (by decide +kernel)
  have p0_230 := phi13_pow_step ι ζ hζ 772 2188 2188 594 115 115 p0_115 p0_115 (by decide +kernel)
  have p0_460 := phi13_pow_step ι ζ hζ 772 594 594 3803 230 230 p0_230 p0_230 (by decide +kernel)
  have p0_461 := phi13_pow_step ι ζ hζ 772 3803 772 2313 460 1 p0_460 p0_1 (by decide +kernel)
  have p1_1 : (V 773)^1=V 773 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 773 773 773 57 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_3 := phi13_pow_step ι ζ hζ 773 57 773 3039 2 1 p1_2 p1_1 (by decide +kernel)
  have p1_6 := phi13_pow_step ι ζ hζ 773 3039 3039 3200 3 3 p1_3 p1_3 (by decide +kernel)
  have p1_7 := phi13_pow_step ι ζ hζ 773 3200 773 466 6 1 p1_6 p1_1 (by decide +kernel)
  have p1_14 := phi13_pow_step ι ζ hζ 773 466 466 3825 7 7 p1_7 p1_7 (by decide +kernel)
  have p1_28 := phi13_pow_step ι ζ hζ 773 3825 3825 2140 14 14 p1_14 p1_14 (by decide +kernel)
  have p1_56 := phi13_pow_step ι ζ hζ 773 2140 2140 3247 28 28 p1_28 p1_28 (by decide +kernel)
  have p1_57 := phi13_pow_step ι ζ hζ 773 3247 773 4029 56 1 p1_56 p1_1 (by decide +kernel)
  have p1_114 := phi13_pow_step ι ζ hζ 773 4029 4029 2043 57 57 p1_57 p1_57 (by decide +kernel)
  have p1_115 := phi13_pow_step ι ζ hζ 773 2043 773 2728 114 1 p1_114 p1_1 (by decide +kernel)
  have p1_230 := phi13_pow_step ι ζ hζ 773 2728 2728 1634 115 115 p1_115 p1_115 (by decide +kernel)
  have p1_460 := phi13_pow_step ι ζ hζ 773 1634 1634 2907 230 230 p1_230 p1_230 (by decide +kernel)
  have p1_461 := phi13_pow_step ι ζ hζ 773 2907 773 3033 460 1 p1_460 p1_1 (by decide +kernel)
  have p2_1 : (V 1090)^1=V 1090 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 1090 1090 1090 3963 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_3 := phi13_pow_step ι ζ hζ 1090 3963 1090 3527 2 1 p2_2 p2_1 (by decide +kernel)
  have p2_6 := phi13_pow_step ι ζ hζ 1090 3527 3527 3424 3 3 p2_3 p2_3 (by decide +kernel)
  have p2_7 := phi13_pow_step ι ζ hζ 1090 3424 1090 886 6 1 p2_6 p2_1 (by decide +kernel)
  have p2_14 := phi13_pow_step ι ζ hζ 1090 886 886 2755 7 7 p2_7 p2_7 (by decide +kernel)
  have p2_28 := phi13_pow_step ι ζ hζ 1090 2755 2755 3544 14 14 p2_14 p2_14 (by decide +kernel)
  have p2_56 := phi13_pow_step ι ζ hζ 1090 3544 3544 3125 28 28 p2_28 p2_28 (by decide +kernel)
  have p2_57 := phi13_pow_step ι ζ hζ 1090 3125 1090 180 56 1 p2_56 p2_1 (by decide +kernel)
  have p2_114 := phi13_pow_step ι ζ hζ 1090 180 180 1298 57 57 p2_57 p2_57 (by decide +kernel)
  have p2_115 := phi13_pow_step ι ζ hζ 1090 1298 1090 1548 114 1 p2_114 p2_1 (by decide +kernel)
  have p2_230 := phi13_pow_step ι ζ hζ 1090 1548 1548 240 115 115 p2_115 p2_115 (by decide +kernel)
  have p2_460 := phi13_pow_step ι ζ hζ 1090 240 240 2813 230 230 p2_230 p2_230 (by decide +kernel)
  have p2_461 := phi13_pow_step ι ζ hζ 1090 2813 1090 15 460 1 p2_460 p2_1 (by decide +kernel)
  have p3_1 : (V 1091)^1=V 1091 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 1091 1091 1091 3962 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_3 := phi13_pow_step ι ζ hζ 1091 3962 1091 1791 2 1 p3_2 p3_1 (by decide +kernel)
  have p3_6 := phi13_pow_step ι ζ hζ 1091 1791 1791 2568 3 3 p3_3 p3_3 (by decide +kernel)
  have p3_7 := phi13_pow_step ι ζ hζ 1091 2568 1091 690 6 1 p3_6 p3_1 (by decide +kernel)
  have p3_14 := phi13_pow_step ι ζ hζ 1091 690 690 1318 7 7 p3_7 p3_7 (by decide +kernel)
  have p3_28 := phi13_pow_step ι ζ hζ 1091 1318 1318 1180 14 14 p3_14 p3_14 (by decide +kernel)
  have p3_56 := phi13_pow_step ι ζ hζ 1091 1180 1180 466 28 28 p3_28 p3_28 (by decide +kernel)
  have p3_57 := phi13_pow_step ι ζ hζ 1091 466 1091 304 56 1 p3_56 p3_1 (by decide +kernel)
  have p3_114 := phi13_pow_step ι ζ hζ 1091 304 304 1288 57 57 p3_57 p3_57 (by decide +kernel)
  have p3_115 := phi13_pow_step ι ζ hζ 1091 1288 1091 3507 114 1 p3_114 p3_1 (by decide +kernel)
  have p3_230 := phi13_pow_step ι ζ hζ 1091 3507 3507 1935 115 115 p3_115 p3_115 (by decide +kernel)
  have p3_460 := phi13_pow_step ι ζ hζ 1091 1935 1935 255 230 230 p3_230 p3_230 (by decide +kernel)
  have p3_461 := phi13_pow_step ι ζ hζ 1091 255 1091 735 460 1 p3_460 p3_1 (by decide +kernel)
  have p4_1 : (V 2096)^1=V 2096 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 2096 2096 2096 1792 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_3 := phi13_pow_step ι ζ hζ 2096 1792 2096 3643 2 1 p4_2 p4_1 (by decide +kernel)
  have p4_6 := phi13_pow_step ι ζ hζ 2096 3643 3643 2021 3 3 p4_3 p4_3 (by decide +kernel)
  have p4_7 := phi13_pow_step ι ζ hζ 2096 2021 2096 2829 6 1 p4_6 p4_1 (by decide +kernel)
  have p4_14 := phi13_pow_step ι ζ hζ 2096 2829 2829 633 7 7 p4_7 p4_7 (by decide +kernel)
  have p4_28 := phi13_pow_step ι ζ hζ 2096 633 633 2718 14 14 p4_14 p4_14 (by decide +kernel)
  have p4_56 := phi13_pow_step ι ζ hζ 2096 2718 2718 886 28 28 p4_28 p4_28 (by decide +kernel)
  have p4_57 := phi13_pow_step ι ζ hζ 2096 886 2096 2431 56 1 p4_56 p4_1 (by decide +kernel)
  have p4_114 := phi13_pow_step ι ζ hζ 2096 2431 2431 2210 57 57 p4_57 p4_57 (by decide +kernel)
  have p4_115 := phi13_pow_step ι ζ hζ 2096 2210 2096 3140 114 1 p4_114 p4_1 (by decide +kernel)
  have p4_230 := phi13_pow_step ι ζ hζ 2096 3140 3140 3439 115 115 p4_115 p4_115 (by decide +kernel)
  have p4_460 := phi13_pow_step ι ζ hζ 2096 3439 3439 2338 230 230 p4_230 p4_230 (by decide +kernel)
  have p4_461 := phi13_pow_step ι ζ hζ 2096 2338 2096 1061 460 1 p4_460 p4_1 (by decide +kernel)
  have p5_1 : (V 2097)^1=V 2097 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 2097 2097 2097 1793 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_3 := phi13_pow_step ι ζ hζ 2097 1793 2097 266 2 1 p5_2 p5_1 (by decide +kernel)
  have p5_6 := phi13_pow_step ι ζ hζ 2097 266 266 76 3 3 p5_3 p5_3 (by decide +kernel)
  have p5_7 := phi13_pow_step ι ζ hζ 2097 76 2097 3359 6 1 p5_6 p5_1 (by decide +kernel)
  have p5_14 := phi13_pow_step ι ζ hζ 2097 3359 3359 989 7 7 p5_7 p5_7 (by decide +kernel)
  have p5_28 := phi13_pow_step ι ζ hζ 2097 989 989 3716 14 14 p5_14 p5_14 (by decide +kernel)
  have p5_56 := phi13_pow_step ι ζ hζ 2097 3716 3716 690 28 28 p5_28 p5_28 (by decide +kernel)
  have p5_57 := phi13_pow_step ι ζ hζ 2097 690 2097 3965 56 1 p5_56 p5_1 (by decide +kernel)
  have p5_114 := phi13_pow_step ι ζ hζ 2097 3965 3965 2054 57 57 p5_57 p5_57 (by decide +kernel)
  have p5_115 := phi13_pow_step ι ζ hζ 2097 2054 2097 1364 114 1 p5_114 p5_1 (by decide +kernel)
  have p5_230 := phi13_pow_step ι ζ hζ 2097 1364 1364 3687 115 115 p5_115 p5_115 (by decide +kernel)
  have p5_460 := phi13_pow_step ι ζ hζ 2097 3687 3687 2378 230 230 p5_230 p5_230 (by decide +kernel)
  have p5_461 := phi13_pow_step ι ζ hζ 2097 2378 2097 1781 460 1 p5_460 p5_1 (by decide +kernel)
  have a0 : V 772+1=V 773 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 772 1 773 (by decide +kernel)
  have d0 : (V 772+1)^461+(V 772)^461=V 720 := by
    rw [a0]
    change (phi13WordVal ι ζ 773)^461+(phi13WordVal ι ζ 772)^461=phi13WordVal ι ζ 720
    rw [p1_461,p0_461]
    exact phi13_add_words ι ζ 3033 2313 720 (by decide +kernel)
  have d1 : (V 773+1)^461+(V 773)^461=V 720 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 1090+1=V 1091 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 1090 1 1091 (by decide +kernel)
  have d2 : (V 1090+1)^461+(V 1090)^461=V 720 := by
    rw [a2]
    change (phi13WordVal ι ζ 1091)^461+(phi13WordVal ι ζ 1090)^461=phi13WordVal ι ζ 720
    rw [p3_461,p2_461]
    exact phi13_add_words ι ζ 735 15 720 (by decide +kernel)
  have d3 : (V 1091+1)^461+(V 1091)^461=V 720 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 2096+1=V 2097 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 2096 1 2097 (by decide +kernel)
  have d4 : (V 2096+1)^461+(V 2096)^461=V 720 := by
    rw [a4]
    change (phi13WordVal ι ζ 2097)^461+(phi13WordVal ι ζ 2096)^461=phi13WordVal ι ζ 720
    rw [p5_461,p4_461]
    exact phi13_add_words ι ζ 1781 1061 720 (by decide +kernel)
  have d5 : (V 2097+1)^461+(V 2097)^461=V 720 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 772,V 773,V 1090,V 1091,V 2096,V 2097]
  have hmem (i : Fin 6) : (f i+1)^461+(f i)^461=V 720 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 773 772 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 1090 772 1862 809 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 1090 773 1863 1329 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 1091 772 1863 1329 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 1091 773 1862 809 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 1091 1090 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 2096 772 2868 1224 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 2096 773 2869 2580 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 2096 1090 3186 4024 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 2096 1091 3187 1916 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 2097 772 2869 2580 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 2097 773 2868 1224 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 2097 1090 3187 1916 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 2097 1091 3186 4024 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 2097 2096 1 1 (by decide +kernel) (by decide +kernel)
  have hinj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ne1_0 e)
      | exact False.elim (ne1_0 e.symm)
      | exact False.elim (ne2_0 e)
      | exact False.elim (ne2_0 e.symm)
      | exact False.elim (ne2_1 e)
      | exact False.elim (ne2_1 e.symm)
      | exact False.elim (ne3_0 e)
      | exact False.elim (ne3_0 e.symm)
      | exact False.elim (ne3_1 e)
      | exact False.elim (ne3_1 e.symm)
      | exact False.elim (ne3_2 e)
      | exact False.elim (ne3_2 e.symm)
      | exact False.elim (ne4_0 e)
      | exact False.elim (ne4_0 e.symm)
      | exact False.elim (ne4_1 e)
      | exact False.elim (ne4_1 e.symm)
      | exact False.elim (ne4_2 e)
      | exact False.elim (ne4_2 e.symm)
      | exact False.elim (ne4_3 e)
      | exact False.elim (ne4_3 e.symm)
      | exact False.elim (ne5_0 e)
      | exact False.elim (ne5_0 e.symm)
      | exact False.elim (ne5_1 e)
      | exact False.elim (ne5_1 e.symm)
      | exact False.elim (ne5_2 e)
      | exact False.elim (ne5_2 e.symm)
      | exact False.elim (ne5_3 e)
      | exact False.elim (ne5_3 e.symm)
      | exact False.elim (ne5_4 e)
      | exact False.elim (ne5_4 e.symm)
  exact ⟨V 720,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

end

section

open OMA.S_oeis_a401119

theorem diffUnif_frobenius_exponent (t j : ℕ) (ht : t ≠ 0) :
    diffUnif t (2 ^ j) = 2 ^ t := by
  have h := diffUnif_frobenius t 1 j
  simpa only [Nat.mul_one, diffUnif_linear t ht] using h

theorem frobenius_subfield_obstruction {t n d j : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) (hd : d ≠ 0) (hr : d % (2 ^ t - 1) = 2 ^ j) :
    2 ^ t ≤ diffUnif n d := by
  have hp : 2 ^ j ≠ 0 := pow_ne_zero j (by decide)
  have h := diffUnif_subfield_mod_le ht hn hdiv d hd (hr.symm ▸ hp)
  rwa [hr, diffUnif_frobenius_exponent t j ht] at h

theorem four_le_diffUnif_of_coprime_even {n d : ℕ} (hn : 0 < n)
    (heven : Even n) (hd : d ≠ 0) (hcop : Nat.gcd d (2 ^ n - 1) = 1) :
    4 ≤ diffUnif n d := by
  have htwo : 2 ∣ n := even_iff_two_dvd.mp heven
  have hthree : 3 ∣ 2 ^ n - 1 := by
    have h := Nat.pow_sub_one_mod_pow_sub_one 2 2 n
    have hmod := Nat.even_iff.mp heven
    norm_num [hmod] at h
    exact Nat.dvd_of_mod_eq_zero h
  have hnot : ¬ 3 ∣ d := by
    intro h
    have hh := Nat.dvd_gcd h hthree
    rw [hcop] at hh
    norm_num at hh
  have hrem : d % 3 = 1 ∨ d % 3 = 2 := by
    have hlt := Nat.mod_lt d (by decide : 0 < 3)
    have hne : d % 3 ≠ 0 := fun hz => hnot (Nat.dvd_of_mod_eq_zero hz)
    omega
  rcases hrem with h | h
  · exact frobenius_subfield_obstruction (t := 2) (j := 0)
      (by decide) (by omega) htwo hd h
  · exact frobenius_subfield_obstruction (t := 2) (j := 1)
      (by decide) (by omega) htwo hd h

theorem diffUnif_four_iff_le_four_of_coprime_even {n d : ℕ} (hn : 0 < n)
    (heven : Even n) (hd : d ≠ 0) (hcop : Nat.gcd d (2 ^ n - 1) = 1) :
    diffUnif n d = 4 ↔ diffUnif n d ≤ 4 := by
  constructor
  · intro h
    exact h.le
  · intro h
    exact le_antisymm h (four_le_diffUnif_of_coprime_even hn heven hd hcop)

end

end MathFleet.W23.A401119
