import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Classification of the five repeated factors when the fresh primes are simple

The private Lucas certificates come from @gdyan2022's accepted upstream PR #81811
(Apache-2.0), which credits Asher Lanzone's earlier first-child argument.
-/
namespace E1052FiveRank

/-- Each entry records one binary digit and its reduced residue. All arithmetic
checked by the kernel involves only the displayed residues and the modulus. -/
private def checkPow (n b target result : ℕ) : List (Bool × ℕ) → ℕ → ℕ → Bool
  | [], e, r => (e == target) && (r == result)
  | (false,v)::xs, e, r => ((r*r)%n == v) && checkPow n b target result xs (e+e) v
  | (true,v)::xs, e, r => ((r*r*b)%n == v) && checkPow n b target result xs (e+e+1) v

private theorem mod_to_residue {n x y : ℕ} (h : x % n = y) : x ≡ y [MOD n] := by
  change x % n = y % n
  rw [← h, Nat.mod_mod]

private theorem scan_sound (n b target result : ℕ) (steps : List (Bool × ℕ)) {e r : ℕ}
    (hr : b^e ≡ r [MOD n]) (hc : checkPow n b target result steps e r = true) :
    b^target ≡ result [MOD n] := by
  induction steps generalizing e r with
  | nil =>
    have ends : e = target ∧ r = result := by
      simpa only [checkPow, Bool.and_eq_true, beq_iff_eq] using hc
    obtain ⟨rfl,rfl⟩ := ends
    exact hr
  | cons entry rest ih =>
    rcases entry with ⟨bit,v⟩
    cases bit with
    | false =>
      have step : (r*r)%n = v ∧ checkPow n b target result rest (e+e) v = true := by
        simpa only [checkPow, Bool.and_eq_true, beq_iff_eq] using hc
      apply ih (e := e+e) (r := v) _ step.2
      rw [pow_add]
      exact (hr.mul hr).trans (mod_to_residue step.1)
    | true =>
      have step : (r*r*b)%n = v ∧ checkPow n b target result rest (e+e+1) v = true := by
        simpa only [checkPow, Bool.and_eq_true, beq_iff_eq] using hc
      apply ih (e := e+e+1) (r := v) _ step.2
      rw [pow_succ, pow_add]
      exact ((hr.mul hr).mul (Nat.ModEq.refl b)).trans (mod_to_residue step.1)

private theorem checked_pow {n b k r : ℕ} (steps : List (Bool × ℕ))
    (hc : checkPow n b k r steps 0 1 = true) : b^k ≡ r [MOD n] :=
  scan_sound n b k r steps (by simpa only [pow_zero] using (show 1 ≡ 1 [MOD n] from rfl)) hc

private theorem checked_ne_one {n b k r : ℕ} (steps : List (Bool × ℕ))
    (hc : checkPow n b k r steps 0 1 = true) (hne : r % n ≠ 1 % n) :
    ¬ b^k ≡ 1 [MOD n] :=
  fun h => hne ((checked_pow steps hc).symm.trans h)

private theorem prime_mem_factors {q : ℕ} (hq : q.Prime) (L : List ℕ)
    (hp : ∀ p ∈ L, Nat.Prime p) (hd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons p L ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hp p List.mem_cons_self)).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => hp r (List.mem_cons_of_mem p hr)) h))

private theorem lucas_nat (n b : ℕ) (L : List ℕ) (hs : L.prod = n-1)
    (hp : ∀ p ∈ L, Nat.Prime p) (hfull : b^(n-1) ≡ 1 [MOD n])
    (hshort : ∀ q ∈ L, ¬ b^((n-1)/q) ≡ 1 [MOD n]) : n.Prime := by
  apply lucas_primality n (b : ZMod n)
  · simpa only [Nat.cast_pow, Nat.cast_one] using
      ((ZMod.natCast_eq_natCast_iff (b^(n-1)) 1 n).2 hfull)
  · intro q hq hd
    have hmem : q ∈ L := prime_mem_factors hq L hp (hs.symm ▸ hd)
    intro he
    apply hshort q hmem
    apply (ZMod.natCast_eq_natCast_iff (b^((n-1)/q)) 1 n).1
    simpa only [Nat.cast_pow, Nat.cast_one] using he

set_option maxRecDepth 4096 in
private theorem prime_131032285291 : Nat.Prime 131032285291 := by
  apply lucas_nat 131032285291 2 [2, 3, 3, 5, 32363, 44987]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · exact checked_pow [
        (true,2), (true,8), (true,128), (true,32768),
        (false,1073741824), (true,10224186214), (false,45872309948), (false,76645447164),
        (false,100483589615), (false,44680787997), (false,54279369640), (true,72246322653),
        (false,36378158049), (false,16561272935), (false,39363595877), (true,49116212798),
        (false,26813240803), (false,16150692718), (false,110304989702), (true,6762095005),
        (false,31117505617), (false,126490900400), (false,66559839329), (false,95566702946),
        (false,34815738911), (false,91987772081), (false,116434234147), (false,26277216992),
        (false,114543291628), (false,30297604348), (true,30075801805), (true,70465667901),
        (false,36551922291), (true,39452439889), (false,22000751759), (true,131032285290),
        (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact checked_ne_one (r := 131032285290) [
        (true,2), (true,8), (true,128), (true,32768),
        (false,1073741824), (true,10224186214), (false,45872309948), (false,76645447164),
        (false,100483589615), (false,44680787997), (false,54279369640), (true,72246322653),
        (false,36378158049), (false,16561272935), (false,39363595877), (true,49116212798),
        (false,26813240803), (false,16150692718), (false,110304989702), (true,6762095005),
        (false,31117505617), (false,126490900400), (false,66559839329), (false,95566702946),
        (false,34815738911), (false,91987772081), (false,116434234147), (false,26277216992),
        (false,114543291628), (false,30297604348), (true,30075801805), (true,70465667901),
        (false,36551922291), (true,39452439889), (false,22000751759), (true,131032285290)] (by rfl) (by decide)
    · exact checked_ne_one (r := 85938292266) [
        (true,2), (false,4), (true,32), (false,1024),
        (false,1048576), (false,51253345448), (true,36765592226), (false,71221826003),
        (true,99810798828), (false,113529630499), (true,23061197633), (true,113744214960),
        (false,71373688421), (true,104759199047), (true,7634555569), (false,72998703523),
        (false,10984032067), (false,107830362952), (false,22756995422), (false,72455065993),
        (true,92222335496), (false,94350604724), (true,9199771130), (false,57340295924),
        (true,99493631806), (false,44708717379), (true,110635980822), (false,24762496091),
        (true,89130851560), (true,11586525568), (false,99733512138), (false,9566432313),
        (true,54939458542), (true,26530541450), (true,85938292267), (false,85938292266)] (by rfl) (by decide)
    · exact checked_ne_one (r := 115636734432) [
        (true,2), (true,8), (false,64), (false,4096),
        (false,16777216), (false,17627905588), (true,48190192228), (true,83121592222),
        (false,14494825446), (true,35805478058), (false,6525728266), (false,34623478699),
        (false,52988010791), (false,114894134184), (false,89813355508), (false,127776446726),
        (true,9964828924), (true,75490407529), (false,76366612105), (true,7373316041),
        (true,38903792058), (false,124115223866), (false,19746975729), (true,59538103740),
        (true,93752450611), (false,62836953617), (false,76026776462), (true,25927894210),
        (true,107471462787), (true,19415557755), (false,80277947527), (false,51205273656),
        (false,19236633761), (true,25855956681), (false,115636734432)] (by rfl) (by decide)
    · exact checked_ne_one (r := 7259680624) [
        (true,2), (true,8), (true,128), (true,32768),
        (false,1073741824), (true,10224186214), (true,91744619896), (true,89034436148),
        (false,10367756101), (false,91437369476), (false,15380186525), (true,2786455391),
        (true,107577901795), (true,66368294443), (true,14290971556), (false,118691302394),
        (true,44269389111), (true,39782658288), (true,48755304391), (true,51790195367),
        (true,126203679749), (false,7259680624)] (by rfl) (by decide)
    · exact checked_ne_one (r := 130833803359) [
        (true,2), (false,4), (true,32), (true,2048),
        (false,4194304), (false,33859815422), (false,119865819743), (true,111793433594),
        (true,51215987446), (true,106037951205), (false,115001441719), (false,21100513558),
        (false,102952026124), (true,121859383632), (true,124890657028), (false,53330931904),
        (false,61808524748), (true,128584658671), (true,115468153780), (true,90781572606),
        (true,645191149), (false,130833803359)] (by rfl) (by decide)

set_option maxRecDepth 4096 in
private theorem prime_6813678835133 : Nat.Prime 6813678835133 := by
  apply lucas_nat 6813678835133 2 [2, 2, 13, 131032285291]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_131032285291
  · exact checked_pow [
        (true,2), (true,8), (false,64), (false,4096),
        (false,16777216), (true,4228288940406), (true,3297957540570), (false,5595332429574),
        (false,2341774586237), (true,6714025922359), (false,1662120815301), (false,100450394080),
        (true,864128043874), (true,5228153008814), (false,6795396417428), (true,211265529491),
        (true,6369831324642), (true,4905445350754), (false,884384102195), (true,2025124375592),
        (true,685978177148), (true,2883624036148), (false,110763435213), (true,1203607222155),
        (false,1042652820831), (false,6016154478320), (false,2725518029409), (false,1336825924622),
        (false,1397316237474), (false,3644672138010), (true,5562951751159), (false,6101261224204),
        (true,4722953742481), (false,5582649012551), (true,5465157377407), (true,3995672770731),
        (false,2751087331346), (true,2747764905690), (true,3593375761812), (true,1585141838992),
        (true,3170283677983), (false,6813678835132), (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl
    · exact checked_ne_one (r := 6813678835132) [
        (true,2), (true,8), (false,64), (false,4096),
        (false,16777216), (true,4228288940406), (true,3297957540570), (false,5595332429574),
        (false,2341774586237), (true,6714025922359), (false,1662120815301), (false,100450394080),
        (true,864128043874), (true,5228153008814), (false,6795396417428), (true,211265529491),
        (true,6369831324642), (true,4905445350754), (false,884384102195), (true,2025124375592),
        (true,685978177148), (true,2883624036148), (false,110763435213), (true,1203607222155),
        (false,1042652820831), (false,6016154478320), (false,2725518029409), (false,1336825924622),
        (false,1397316237474), (false,3644672138010), (true,5562951751159), (false,6101261224204),
        (true,4722953742481), (false,5582649012551), (true,5465157377407), (true,3995672770731),
        (false,2751087331346), (true,2747764905690), (true,3593375761812), (true,1585141838992),
        (true,3170283677983), (false,6813678835132)] (by rfl) (by decide)
    · exact checked_ne_one (r := 3815668333637) [
        (true,2), (true,8), (true,128), (true,32768),
        (false,1073741824), (true,5513579830023), (false,6263421722778), (false,1044959349342),
        (false,1997712909328), (false,133663520749), (false,396367984770), (true,3247980609949),
        (false,1508027721857), (false,4889429849998), (false,1398640699967), (true,2888937250148),
        (false,2202442093049), (false,3271107508637), (false,6126394053748), (true,3047181381298),
        (false,4518439802382), (false,555631936783), (false,3344492530026), (false,6159893759962),
        (false,4197590019803), (false,2865168221330), (false,3133591729743), (false,2909299981940),
        (false,4532950325586), (false,1665986269123), (true,603238428107), (true,5070089874123),
        (false,2747181029590), (true,4547288191570), (false,2364606332572), (true,1764691345401),
        (true,73513331980), (false,5554357624761), (false,3815668333637)] (by rfl) (by decide)
    · exact checked_ne_one (r := 6571596182716) [
        (true,2), (true,8), (false,64), (true,8192),
        (false,67108864), (false,6571596182716)] (by rfl) (by decide)

set_option maxRecDepth 4096 in
private theorem prime_1827937 : Nat.Prime 1827937 := by
  apply lucas_nat 1827937 7 [2, 2, 2, 2, 2, 3, 3, 11, 577]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · exact checked_pow [
        (true,7), (true,343), (false,117649), (true,1037659),
        (true,662560), (true,1082925), (true,1788138), (true,1284902),
        (false,558511), (false,743945), (true,109076), (false,1359780),
        (false,1330349), (false,1579031), (true,1324602), (true,420726),
        (false,259744), (false,1446740), (false,1128931), (false,1827936),
        (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact checked_ne_one (r := 1827936) [
        (true,7), (true,343), (false,117649), (true,1037659),
        (true,662560), (true,1082925), (true,1788138), (true,1284902),
        (false,558511), (false,743945), (true,109076), (false,1359780),
        (false,1330349), (false,1579031), (true,1324602), (true,420726),
        (false,259744), (false,1446740), (false,1128931), (false,1827936)] (by rfl) (by decide)
    · exact checked_ne_one (r := 1678229) [
        (true,7), (false,49), (false,2401), (true,138993),
        (false,1415833), (true,1808014), (false,263600), (false,1418756),
        (true,1720470), (true,1750861), (false,1742463), (false,1368424),
        (false,1710488), (false,654999), (true,606345), (false,1290215),
        (false,46687), (false,775065), (false,1678230), (false,1678229)] (by rfl) (by decide)
    · exact checked_ne_one (r := 1719328) [
        (true,7), (false,49), (true,16807), (false,972951),
        (false,1742148), (false,478159), (true,136680), (false,1734197),
        (false,294441), (true,745115), (false,714089), (false,1794401),
        (true,1546350), (false,815320), (false,960917), (false,1040583),
        (false,1595073), (false,1719328)] (by rfl) (by decide)
    · exact checked_ne_one (r := 398608) [
        (true,7), (true,343), (false,117649), (false,148237),
        (false,577492), (true,620441), (true,1503935), (false,702031),
        (false,978958), (false,643656), (false,264971), (false,398608)] (by rfl) (by decide)

set_option maxRecDepth 4096 in
private theorem prime_1642657 : Nat.Prime 1642657 := by
  apply lucas_nat 1642657 5 [2, 2, 2, 2, 2, 3, 71, 241]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · exact checked_pow [
        (true,5), (true,125), (false,15625), (false,1027389),
        (true,676329), (false,77393), (false,549027), (false,1444572),
        (true,882644), (false,780660), (false,1003286), (false,369307),
        (false,1134853), (true,1390123), (false,548445), (true,333920),
        (false,651897), (false,1191453), (false,711664), (false,1642656),
        (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact checked_ne_one (r := 1642656) [
        (true,5), (true,125), (false,15625), (false,1027389),
        (true,676329), (false,77393), (false,549027), (false,1444572),
        (true,882644), (false,780660), (false,1003286), (false,369307),
        (false,1134853), (true,1390123), (false,548445), (true,333920),
        (false,651897), (false,1191453), (false,711664), (false,1642656)] (by rfl) (by decide)
    · exact checked_ne_one (r := 1042936) [
        (true,5), (false,25), (false,625), (false,390625),
        (false,1481895), (true,847658), (false,1273309), (true,1046125),
        (true,1634942), (false,385573), (true,831319), (false,840006),
        (true,975290), (true,961540), (true,960774), (false,505897),
        (false,886038), (false,1418690), (false,1042937), (false,1042936)] (by rfl) (by decide)
    · exact checked_ne_one (r := 851820) [
        (true,5), (false,25), (true,3125), (true,1191072),
        (false,1358960), (true,184528), (false,1588488), (false,495159),
        (true,542619), (true,1409893), (false,966522), (false,524497),
        (false,1335219), (false,1282721), (false,851820)] (by rfl) (by decide)
    · exact checked_ne_one (r := 389986) [
        (true,5), (true,125), (false,15625), (true,208974),
        (false,96331), (true,1460840), (false,592021), (true,341610),
        (false,1396163), (false,694920), (false,573569), (false,1552400),
        (false,389986)] (by rfl) (by decide)

set_option maxRecDepth 4096 in
private theorem prime_2020468111 : Nat.Prime 2020468111 := by
  apply lucas_nat 2020468111 15 [2, 3, 5, 41, 1642657]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_1642657
  · exact checked_pow [
        (true,15), (true,3375), (true,170859375), (true,605176256),
        (false,1455020323), (false,193507733), (false,171169395), (false,151478589),
        (true,201894243), (true,321557700), (false,1629308771), (true,111487020),
        (true,885042979), (false,655360993), (true,1219877501), (true,831657865),
        (true,1842536551), (true,1616632652), (false,296065069), (false,1393731236),
        (true,1829320741), (false,130518410), (true,317999792), (true,638017497),
        (false,1669239375), (false,784729914), (false,1035023437), (true,204423235),
        (true,1419429421), (true,2020468110), (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact checked_ne_one (r := 2020468110) [
        (true,15), (true,3375), (true,170859375), (true,605176256),
        (false,1455020323), (false,193507733), (false,171169395), (false,151478589),
        (true,201894243), (true,321557700), (false,1629308771), (true,111487020),
        (true,885042979), (false,655360993), (true,1219877501), (true,831657865),
        (true,1842536551), (true,1616632652), (false,296065069), (false,1393731236),
        (true,1829320741), (false,130518410), (true,317999792), (true,638017497),
        (false,1669239375), (false,784729914), (false,1035023437), (true,204423235),
        (true,1419429421), (true,2020468110)] (by rfl) (by decide)
    · exact checked_ne_one (r := 303610636) [
        (true,15), (false,225), (true,759375), (false,816978990),
        (false,247553050), (false,1400714372), (false,1544396436), (false,1336413972),
        (true,1298778500), (false,778819967), (false,1865901414), (true,165351613),
        (false,1621987890), (false,992022392), (true,1483747821), (false,432619568),
        (true,1718060103), (false,1902188518), (false,1481039001), (false,428202766),
        (false,447309763), (true,1424397432), (true,1286385499), (true,1105753701),
        (false,1572462452), (true,265439391), (true,370398801), (false,1474416236),
        (true,303610637), (false,303610636)] (by rfl) (by decide)
    · exact checked_ne_one (r := 768847112) [
        (true,15), (true,3375), (false,11390625), (false,1978142760),
        (false,1429931828), (false,490171328), (false,1215284802), (false,1106309616),
        (true,182783991), (false,1492398166), (true,1241426817), (false,1701136389),
        (true,782165476), (true,1536699339), (true,721621251), (true,1288222429),
        (true,1767042410), (true,402729987), (false,1397665079), (true,1934405311),
        (false,1802746765), (true,210179833), (false,950237336), (true,25317349),
        (true,1651068744), (false,214591108), (true,1832367554), (true,1686335114),
        (false,768847112)] (by rfl) (by decide)
    · exact checked_ne_one (r := 1141969197) [
        (true,15), (false,225), (true,759375), (true,131876184),
        (true,1038213907), (false,1816109910), (true,729524576), (true,322063076),
        (true,891926408), (true,970228350), (true,90659462), (true,1817809778),
        (true,1273200397), (true,583294168), (false,1906686302), (false,1123439767),
        (true,826482545), (false,1700284114), (true,1242890508), (true,480268547),
        (false,1159247277), (true,799101569), (true,1813035105), (true,738396560),
        (true,949601748), (false,1141969197)] (by rfl) (by decide)
    · exact checked_ne_one (r := 1992014272) [
        (true,15), (false,225), (false,50625), (true,54465266),
        (true,689992907), (false,661755051), (false,1817913015), (true,752420461),
        (true,924266180), (true,813120482), (false,1992014272)] (by rfl) (by decide)

set_option maxRecDepth 4096 in
private theorem prime_11051587 : Nat.Prime 11051587 := by
  apply lucas_nat 11051587 2 [2, 3, 3, 3, 7, 13, 13, 173]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · exact checked_pow [
        (true,2), (false,4), (true,32), (false,1024),
        (true,2097152), (false,1154932), (false,7683246), (false,7155863),
        (true,3602221), (false,7340118), (true,365037), (false,3026910),
        (false,9616381), (false,10425789), (true,9251331), (false,10623025),
        (false,10115078), (true,1377109), (false,10023442), (false,8896062),
        (false,1922259), (false,3652805), (true,11051586), (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact checked_ne_one (r := 11051586) [
        (true,2), (false,4), (true,32), (false,1024),
        (true,2097152), (false,1154932), (false,7683246), (false,7155863),
        (true,3602221), (false,7340118), (true,365037), (false,3026910),
        (false,9616381), (false,10425789), (true,9251331), (false,10623025),
        (false,10115078), (true,1377109), (false,10023442), (false,8896062),
        (false,1922259), (false,3652805), (true,11051586)] (by rfl) (by decide)
    · exact checked_ne_one (r := 2300645) [
        (true,2), (true,8), (true,128), (false,16384),
        (false,3197368), (false,2088944), (false,1062947), (false,8379451),
        (true,4018506), (true,9900817), (false,4129038), (true,6176308),
        (true,2171167), (false,119735), (false,2561886), (false,9698958),
        (false,3932204), (true,5316115), (false,4623173), (true,7072554),
        (true,2300646), (false,2300645)] (by rfl) (by decide)
    · exact checked_ne_one (r := 3931084) [
        (true,2), (true,8), (false,64), (false,4096),
        (false,5725629), (false,7606126), (false,6707427), (false,2989639),
        (true,7037664), (false,10690392), (true,6738567), (true,10583847),
        (true,6982696), (false,10909770), (false,9224736), (true,8461534),
        (false,5975874), (true,10310921), (true,3844513), (true,7590065),
        (false,3931084)] (by rfl) (by decide)
    · exact checked_ne_one (r := 9828796) [
        (true,2), (true,8), (false,64), (false,4096),
        (true,399671), (true,5591073), (true,7578457), (true,3223584),
        (true,3038371), (false,9319692), (false,4321290), (false,1206223),
        (true,9736423), (true,188987), (false,8408572), (false,8024504),
        (true,3061223), (false,3574949), (true,1382883), (false,9828796)] (by rfl) (by decide)
    · exact checked_ne_one (r := 3080915) [
        (true,2), (true,8), (true,128), (true,32768),
        (true,3475770), (false,1073372), (false,10557221), (true,5894076),
        (true,8322491), (false,2105067), (false,7493034), (false,4263664),
        (true,6826561), (false,882253), (true,3115611), (false,3080915)] (by rfl) (by decide)

set_option maxRecDepth 4096 in
private theorem prime_2084307205027 : Nat.Prime 2084307205027 := by
  apply lucas_nat 2084307205027 3 [2, 3, 17, 43, 43, 11051587]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_11051587
  · exact checked_pow [
        (true,3), (true,27), (true,2187), (true,14348907),
        (false,1629026002003), (false,665127224291), (true,1941365817046), (false,478617216819),
        (true,582880272899), (false,1334642761678), (true,227798300537), (false,1792096320354),
        (false,1556470516667), (true,7480392454), (false,1258390987696), (true,159845408671),
        (false,842855682292), (false,1237324988350), (true,1541586316221), (true,785265342499),
        (false,1901050151284), (false,439393620672), (false,525617598497), (true,94686082434),
        (true,1186742752578), (true,813146158468), (true,767287323809), (true,498600689691),
        (true,158573519593), (true,81118892337), (false,1449644507949), (true,924278257341),
        (true,1177782054986), (true,1945573395441), (false,505357004502), (true,1182328716305),
        (false,1135153364924), (false,4989867633), (false,1540140540306), (true,2084307205026),
        (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact checked_ne_one (r := 2084307205026) [
        (true,3), (true,27), (true,2187), (true,14348907),
        (false,1629026002003), (false,665127224291), (true,1941365817046), (false,478617216819),
        (true,582880272899), (false,1334642761678), (true,227798300537), (false,1792096320354),
        (false,1556470516667), (true,7480392454), (false,1258390987696), (true,159845408671),
        (false,842855682292), (false,1237324988350), (true,1541586316221), (true,785265342499),
        (false,1901050151284), (false,439393620672), (false,525617598497), (true,94686082434),
        (true,1186742752578), (true,813146158468), (true,767287323809), (true,498600689691),
        (true,158573519593), (true,81118892337), (false,1449644507949), (true,924278257341),
        (true,1177782054986), (true,1945573395441), (false,505357004502), (true,1182328716305),
        (false,1135153364924), (false,4989867633), (false,1540140540306), (true,2084307205026)] (by rfl) (by decide)
    · exact checked_ne_one (r := 816249997081) [
        (true,3), (false,9), (true,243), (false,59049),
        (false,3486784401), (false,1578880279097), (false,1171029771404), (true,1590142500507),
        (true,494696349965), (true,1119961764172), (false,927780951258), (false,1448901824776),
        (false,1534379818077), (false,966773164865), (true,989859662530), (true,93986376666),
        (false,285947806410), (true,594042273077), (true,1191832418411), (true,1438405458835),
        (false,1181295313307), (true,785690347897), (true,1292721884078), (false,1521564955987),
        (true,1902919585133), (false,2008021330100), (true,725855700702), (false,585841143995),
        (true,1656485187693), (false,936541944589), (false,1098782988286), (true,717875926771),
        (false,1566271255114), (false,832201705002), (true,842047602557), (true,625698703355),
        (false,237206148913), (true,1812223872666), (true,816249997082), (false,816249997081)] (by rfl) (by decide)
    · exact checked_ne_one (r := 531963867805) [
        (true,3), (true,27), (true,2187), (false,4782969),
        (false,2033720404691), (true,333420594237), (false,474550547195), (false,1420338945109),
        (false,1597531528224), (true,646724675868), (false,867252438541), (true,1957843576328),
        (true,1168068377170), (true,854253990816), (true,206827774865), (true,837141210000),
        (false,1725621233334), (false,1488433274745), (true,598827334286), (true,426732771510),
        (true,926364742565), (true,1075739362049), (true,93054646557), (false,1148095176742),
        (false,599285192038), (false,695146128824), (false,1696482912525), (true,929652879248),
        (true,156100842154), (true,6357263579), (false,135118158161), (false,1037824690446),
        (false,1458549040644), (false,1735838582861), (false,1420476506769), (true,459395031403),
        (false,531963867805)] (by rfl) (by decide)
    · exact checked_ne_one (r := 463518304029) [
        (true,3), (false,9), (true,243), (true,177147),
        (false,31381059609), (true,155382095603), (false,1245444864071), (false,1721696719038),
        (true,280882095270), (false,1450422155888), (false,1173543988796), (true,1003260652084),
        (false,966888141303), (false,1223117970041), (true,697382227095), (false,896706219119),
        (true,9063124308), (false,1358987218996), (true,544318597858), (true,179113378254),
        (true,2037883853060), (true,600611446557), (true,409070897095), (true,848345660761),
        (true,264978930025), (true,74245335885), (true,847456832264), (true,632881610464),
        (true,808063600654), (true,1177269531373), (true,1434623978185), (false,1573930422958),
        (false,103448468881), (true,233762897054), (true,1286250761935), (false,463518304029)] (by rfl) (by decide)
    · exact checked_ne_one (r := 1133227405150) [
        (true,3), (false,9), (true,243), (true,177147),
        (true,94143178827), (false,466146286809), (false,787467751504), (false,1893158710296),
        (false,1502824077552), (false,1563909010779), (true,742915068762), (false,715891697593),
        (true,1718490133026), (true,949839432881), (false,575725354464), (true,369127104917),
        (true,536851034950), (false,1133227405150)] (by rfl) (by decide)

set_option maxRecDepth 4096 in
private theorem prime_1396485827368091 : Nat.Prime 1396485827368091 := by
  apply lucas_nat 1396485827368091 2 [2, 5, 67, 2084307205027]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_2084307205027
  · exact checked_pow [
        (true,2), (false,4), (false,16), (true,512),
        (true,524288), (true,549755813888), (true,579835015536841), (false,1209659756390380),
        (true,317979421161650), (true,351141630551875), (false,295938906751101), (false,1142306108198148),
        (false,593621844047266), (false,472381507803972), (true,724977637244500), (true,27637558991797),
        (false,709308504043323), (false,791852471623234), (false,451228299299887), (true,232161492689360),
        (false,1382949180150026), (true,605801969059358), (true,9315391985266), (false,511733120762733),
        (false,1391938590956870), (false,143046357386678), (true,876293871646892), (true,1054290518288794),
        (false,1341219104483814), (true,142273528277761), (false,867393588018781), (true,226749148252059),
        (true,1266902929984833), (false,960926955147726), (false,1028963845873877), (true,1189308323840892),
        (false,593369978915286), (false,1208276265582121), (true,973860977369545), (false,1229637577920261),
        (true,1247909606208490), (false,1345983271932989), (false,1253801743961885), (true,850324280539659),
        (false,62131789335389), (false,997495615438283), (true,434386057632699), (true,1355965772529689),
        (false,962274219497575), (true,1396485827368090), (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact checked_ne_one (r := 1396485827368090) [
        (true,2), (false,4), (false,16), (true,512),
        (true,524288), (true,549755813888), (true,579835015536841), (false,1209659756390380),
        (true,317979421161650), (true,351141630551875), (false,295938906751101), (false,1142306108198148),
        (false,593621844047266), (false,472381507803972), (true,724977637244500), (true,27637558991797),
        (false,709308504043323), (false,791852471623234), (false,451228299299887), (true,232161492689360),
        (false,1382949180150026), (true,605801969059358), (true,9315391985266), (false,511733120762733),
        (false,1391938590956870), (false,143046357386678), (true,876293871646892), (true,1054290518288794),
        (false,1341219104483814), (true,142273528277761), (false,867393588018781), (true,226749148252059),
        (true,1266902929984833), (false,960926955147726), (false,1028963845873877), (true,1189308323840892),
        (false,593369978915286), (false,1208276265582121), (true,973860977369545), (false,1229637577920261),
        (true,1247909606208490), (false,1345983271932989), (false,1253801743961885), (true,850324280539659),
        (false,62131789335389), (false,997495615438283), (true,434386057632699), (true,1355965772529689),
        (false,962274219497575), (true,1396485827368090)] (by rfl) (by decide)
    · exact checked_ne_one (r := 1346772324616554) [
        (true,2), (true,8), (true,128), (true,32768),
        (true,2147483648), (true,979632915902844), (true,834145611091344), (false,747974267229293),
        (false,289186245066896), (false,438306253229757), (false,26469511896552), (false,162129742695454),
        (false,933506099307077), (true,700520937156548), (false,1152083905126027), (false,691177826428082),
        (true,95144298664816), (true,81222412335640), (true,793571976862705), (true,1107804410730002),
        (false,850207543604413), (false,1118087380721689), (false,62633869761330), (false,886649086925402),
        (false,259860532937622), (true,228968039266676), (false,806737520490417), (true,757035724074238),
        (false,550151975468990), (true,673807591443060), (false,545633060434320), (true,1280644392113847),
        (true,177561471372842), (false,366548039996181), (true,802695457927586), (true,1336625482789617),
        (false,1136543898906366), (true,699846005451960), (true,1304905587393676), (true,1326824340114012),
        (false,1071284087480341), (true,407035196491771), (false,777628591060971), (true,460371616210123),
        (false,99573551328965), (false,678730141633781), (true,1347612536304716), (false,1346772324616554)] (by rfl) (by decide)
    · exact checked_ne_one (r := 330049883806726) [
        (true,2), (false,4), (false,16), (true,512),
        (false,262144), (true,137438953472), (true,472641509523581), (true,1362296112109638),
        (true,693659646151287), (false,170832726660665), (true,126371012000287), (false,1310879370944515),
        (false,905757680029921), (true,669462521446128), (true,69132199754470), (true,1033256145039022),
        (false,668838874858532), (false,1036316803965414), (true,366194647769611), (true,961020399084692),
        (true,922738777599869), (true,5778942724080), (true,1377000426257841), (true,1243805843079042),
        (false,411259616606275), (false,970971197436957), (true,1061057270258336), (true,773057672717263),
        (true,1338282528740330), (true,1074272667063499), (true,1234019482944459), (false,1238737895588326),
        (true,337056492397342), (false,186688125888539), (true,479724949278101), (false,286070931850369),
        (false,183333130693627), (false,804461650966216), (true,1336070580016490), (false,274015008207367),
        (true,635780290305462), (true,859210970580764), (true,727628719972571), (true,201258195215396),
        (false,330049883806726)] (by rfl) (by decide)
    · exact checked_ne_one (r := 662764787696835) [
        (true,2), (false,4), (true,32), (false,1024),
        (false,1048576), (true,2199023255552), (true,898445284380910), (true,702573747810247),
        (true,158345398225810), (false,662764787696835)] (by rfl) (by decide)

set_option maxRecDepth 4096 in
private theorem prime_595163623 : Nat.Prime 595163623 := by
  apply lucas_nat 595163623 3 [2, 3, 6173, 16069]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · exact checked_pow [
        (true,3), (false,9), (false,81), (false,6561),
        (true,129140163), (true,139812108), (false,64934232), (true,425296525),
        (true,273792277), (true,58402573), (true,87147763), (false,179197788),
        (false,466905125), (true,349755327), (false,407613089), (true,226497753),
        (true,588620901), (true,202755027), (true,409120565), (false,397850800),
        (false,258259893), (true,460271174), (true,114590909), (true,178972405),
        (true,36905433), (false,459572417), (false,43127307), (true,367124285),
        (true,595163622), (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact checked_ne_one (r := 595163622) [
        (true,3), (false,9), (false,81), (false,6561),
        (true,129140163), (true,139812108), (false,64934232), (true,425296525),
        (true,273792277), (true,58402573), (true,87147763), (false,179197788),
        (false,466905125), (true,349755327), (false,407613089), (true,226497753),
        (true,588620901), (true,202755027), (true,409120565), (false,397850800),
        (false,258259893), (true,460271174), (true,114590909), (true,178972405),
        (true,36905433), (false,459572417), (false,43127307), (true,367124285),
        (true,595163622)] (by rfl) (by decide)
    · exact checked_ne_one (r := 44477195) [
        (true,3), (false,9), (true,243), (true,177147),
        (true,107326393), (true,469465062), (false,529987793), (true,336673026),
        (false,126697052), (false,383811902), (true,422196177), (true,1200276),
        (false,366508516), (false,97241841), (true,383446003), (false,516683187),
        (true,365866953), (false,110000850), (false,489907589), (false,524388315),
        (true,535269957), (false,96121228), (true,440871402), (false,436448059),
        (false,191715954), (false,183562142), (true,44477196), (false,44477195)] (by rfl) (by decide)
    · exact checked_ne_one (r := 89657013) [
        (true,3), (false,9), (true,243), (true,177147),
        (true,107326393), (true,469465062), (false,529987793), (false,112224342),
        (false,278594616), (true,366904810), (false,432890881), (false,248805267),
        (true,405225629), (true,61146517), (true,299841159), (true,244566573),
        (false,89657013)] (by rfl) (by decide)
    · exact checked_ne_one (r := 191009797) [
        (true,3), (false,9), (false,81), (true,19683),
        (false,387420489), (false,419436324), (false,584408088), (false,174897338),
        (true,214756228), (false,111340622), (true,538226241), (false,287078579),
        (true,299051030), (true,279993081), (true,351598507), (false,191009797)] (by rfl) (by decide)

set_option maxRecDepth 4096 in
private theorem prime_2324748392237119 : Nat.Prime 2324748392237119 := by
  apply lucas_nat 2324748392237119 3 [2, 3, 509, 1279, 595163623]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_595163623
  · exact checked_pow [
        (true,3), (false,9), (false,81), (false,6561),
        (false,43046721), (true,909563782081285), (false,743897546121720), (false,2079434382218108),
        (false,1179020786264150), (false,274972787921591), (true,1199368990004422), (false,942365725669343),
        (false,1064481361998218), (true,1825611346895743), (false,1852264301867963), (true,432398256041533),
        (true,781504031199786), (false,165077116658522), (false,941187752441578), (false,1080589023300199),
        (true,992188961189773), (false,212598099162554), (true,1060108837053179), (false,1139594987323696),
        (true,198756203750814), (false,465902528344249), (true,679449423590093), (false,2138308644801595),
        (false,190006634432382), (false,2323508539463381), (false,1140576671177304), (true,214786113163544),
        (true,632788832735575), (true,98904015848637), (false,954357808271762), (false,1145034145922590),
        (true,229471814966508), (false,563286790931085), (false,236377142110694), (false,1475110679938813),
        (true,908413089881336), (false,2043582063210832), (false,199158974243308), (false,206398877042251),
        (false,1215829729843812), (false,494404199777196), (true,1327498435653492), (true,1116001046208456),
        (true,1959466332699499), (true,2112117803229654), (true,2324748392237118), (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact checked_ne_one (r := 2324748392237118) [
        (true,3), (false,9), (false,81), (false,6561),
        (false,43046721), (true,909563782081285), (false,743897546121720), (false,2079434382218108),
        (false,1179020786264150), (false,274972787921591), (true,1199368990004422), (false,942365725669343),
        (false,1064481361998218), (true,1825611346895743), (false,1852264301867963), (true,432398256041533),
        (true,781504031199786), (false,165077116658522), (false,941187752441578), (false,1080589023300199),
        (true,992188961189773), (false,212598099162554), (true,1060108837053179), (false,1139594987323696),
        (true,198756203750814), (false,465902528344249), (true,679449423590093), (false,2138308644801595),
        (false,190006634432382), (false,2323508539463381), (false,1140576671177304), (true,214786113163544),
        (true,632788832735575), (true,98904015848637), (false,954357808271762), (false,1145034145922590),
        (true,229471814966508), (false,563286790931085), (false,236377142110694), (false,1475110679938813),
        (true,908413089881336), (false,2043582063210832), (false,199158974243308), (false,206398877042251),
        (false,1215829729843812), (false,494404199777196), (true,1327498435653492), (true,1116001046208456),
        (true,1959466332699499), (true,2112117803229654), (true,2324748392237118)] (by rfl) (by decide)
    · exact checked_ne_one (r := 2005802508725921) [
        (true,3), (false,9), (true,243), (true,177147),
        (false,31381059609), (false,508986790913124), (false,1820524729822881), (false,234823348234144),
        (false,56358159148233), (false,873316354735167), (true,1234632731221553), (true,163922105808154),
        (false,1388275041924576), (false,443438363629796), (true,1197796965879551), (false,149393638690958),
        (false,1648750326353792), (false,630533930526457), (false,1754168559331826), (false,51505053325399),
        (true,1982425593460996), (true,277312711218270), (true,1721111465660832), (false,174138605952524),
        (false,276950795577048), (false,1322045369688806), (true,655925376333269), (false,1675443422996419),
        (true,1117792418339440), (true,277824449391411), (false,817348668185700), (true,1403181527188610),
        (false,216669999337571), (false,2232738288942615), (false,2056610528241476), (false,935465910728345),
        (true,1634204190836219), (false,2122230458732304), (true,1065107566660172), (true,1512100293362519),
        (false,346036663597401), (true,1069850247163995), (false,2145655336635226), (true,199835139978824),
        (true,2115749864110981), (false,1601866931147342), (true,1383368705736308), (false,2218433097733387),
        (true,2005802508725922), (false,2005802508725921)] (by rfl) (by decide)
    · exact checked_ne_one (r := 1502591593600936) [
        (true,3), (false,9), (false,81), (false,6561),
        (false,43046721), (true,909563782081285), (false,743897546121720), (false,2079434382218108),
        (true,1212313966555331), (true,450020097171600), (true,234598232066894), (false,536469367715569),
        (true,1162372744403916), (true,854152866210436), (false,1732172254106003), (false,2097345128491893),
        (true,1843643771850678), (true,1822501839134679), (true,1681838316213046), (false,2145127799056231),
        (true,214786993475466), (true,738973260438594), (true,1066973728594831), (false,1747554471610564),
        (false,1167356717606343), (false,610587861588167), (false,877850348961622), (false,2047415266024600),
        (false,1122183745130858), (true,459289940182859), (true,603208793630120), (false,2146499251843328),
        (true,115918459861759), (true,659436537163783), (false,2086622430512573), (true,802884827520439),
        (false,1628526091342175), (false,1906649572043119), (true,1196787164406615), (false,193752370957515),
        (true,553731057910748), (true,512090988782876), (false,1502591593600936)] (by rfl) (by decide)
    · exact checked_ne_one (r := 1249622923650948) [
        (true,3), (true,27), (false,729), (true,1594323),
        (false,2541865828329), (false,1123643928503680), (true,12147893347577), (true,1504605503346679),
        (true,135509935952649), (false,1993064640187233), (false,484943870424716), (true,1764964773063103),
        (true,196325490246895), (false,1296516716712200), (false,26269668869095), (true,1289754596344585),
        (true,1525596928561503), (false,134288961893196), (false,1963468028361320), (true,2082202908927090),
        (false,2198609427850338), (true,1185668890389074), (true,1416567277637054), (false,596900059808153),
        (false,742619974691091), (false,580713707317858), (true,585496389336009), (false,114011823511065),
        (false,2038043069697308), (false,1101959974602930), (false,801787532299019), (false,2175052526560800),
        (true,1021549503140147), (true,1549859245215423), (true,1823154684284786), (false,938292116899443),
        (false,778078725560530), (false,2147785933065238), (false,129249888291049), (true,1451321685194788),
        (false,1249622923650948)] (by rfl) (by decide)
    · exact checked_ne_one (r := 1891116689477193) [
        (true,3), (true,27), (true,2187), (false,4782969),
        (true,68630377364883), (true,150221042913377), (true,560729584700946), (false,1939014671062692),
        (false,2299473949772163), (true,489244864685948), (true,1808246937004283), (false,1780524796548315),
        (true,434716030726213), (false,1773592072781777), (false,1729179435555706), (false,1939264044030361),
        (false,720556777878043), (true,798888860388453), (false,621713070256291), (false,1087620251157172),
        (true,497273238074361), (false,1891116689477193)] (by rfl) (by decide)

set_option maxRecDepth 4096 in
private theorem prime_6858383112618019943789085627966716441736433191317 : Nat.Prime 6858383112618019943789085627966716441736433191317 := by
  apply lucas_nat 6858383112618019943789085627966716441736433191317 2 [2, 2, 11, 13, 1827937, 2020468111, 1396485827368091, 2324748392237119]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_1827937
    · exact prime_2020468111
    · exact prime_1396485827368091
    · exact prime_2324748392237119
  · exact checked_pow [
        (true,2), (false,4), (false,16), (true,512),
        (false,262144), (true,137438953472), (true,37778931862957161709568), (false,1427247692705959881058285969449495136382746624),
        (false,6858383112618019943767290204918946458006671673749), (false,5091967273769795627087536628342975904881754535322), (true,6842547394963485484007941249895064534190658694560), (false,1478721004013216303234483296215710825114792229638),
        (true,2110091282388936209252051830120759959657725498615), (false,293062779483409649977535761581793249631760683458), (true,6412687313402203485343784076783195441124003744026), (false,6085102163296003982339591978801578966587747644600),
        (true,2770214238434828464709110711528592294762841277175), (false,2113667136232540326556116313369726287459961379625), (false,4660215604646242481554346338022146342559436716367), (true,5367685526325020060544688803616706571601414547010),
        (false,1718697287315364975635199525316314168043129653969), (false,526348954207298333763534774860459976094746826827), (false,864934595398588527090291476159851213512902960169), (true,5218840424963971542024116741959794206024025640671),
        (false,2450083770364060695298305442015195598720846380507), (false,5810837529904480132756892798544287540028739256854), (false,1050718013589928028505354732853414356310256241080), (true,1033431987773631723522595071060735538332181803434),
        (true,4675971763825293042623708810308946608590605319556), (true,76349700108334996284371335362016510264326863753), (true,883441584225531340108220040918615929825508852051), (true,5063449918940471770236361235612911299735974501037),
        (true,6545460781302322086928289856153419839570710981124), (true,1188080433889405700747034083091123992425557874437), (true,3955631572205125163281845143702792623924471302829), (true,2043298322665521199044050093897892660066160550369),
        (false,4621508034382648855709282204246108098926110123391), (true,1227036693368836347234753011854956978820435876142), (false,2541785997406602631619916609144143859300085095968), (false,3515835002654960056988895652056444697352608964941),
        (true,5875501935719604882862934168853060419065423108791), (false,4930331977222421118963509348239986204162434069191), (false,5405432031967843779400623738313603078608083120876), (true,4948414691207255386460789863415053735382131075527),
        (true,1113589241099222709815359558997970437139249376539), (false,5061984549441695137915319990236629362187048623121), (false,1748762998555937823907098672481816632938027351481), (false,909874935122593002457801108801297641728814958001),
        (true,3392655557272281147953175791141657465857471061941), (true,4529133271802060097018398284870263044373797259430), (false,3608950446959234212921481617118170958558658166796), (false,452918623608166850064990304033770351767148242750),
        (false,2637344285589352107855743371343860288572647924893), (false,150806164239886096735499336483799045126596697373), (true,2472894622417944481196729890631767880635958412902), (false,942590368418111495099768889189080972925714821159),
        (false,4271017120402318743929176854826930467083203263458), (false,3599115665772876322908133102000848114937980886122), (true,917936988851604774282583456680169962928038567002), (false,6647451496513674990606250522776510273172104639780),
        (true,183753803939339722840823337975149962556654632409), (true,4898343998247642994100383938341422263804307754055), (false,296107735748169442347548916591642791319302831897), (false,269390819264537933208079287861268532576759951035),
        (false,360558723710737198118148527399765032539386238366), (false,3760638502828720608438248635356426555280471236862), (true,3546014754574972219966228609580137750537617079348), (false,2405448114804078836309808202633562037971376937148),
        (true,4224541556345239645555788858676817461118530110856), (true,5400907529747580805862354174456693018354044103508), (true,211774816310345312055135149017926404261566140265), (false,2817089833668703544865540745128170817669277103267),
        (false,767158305837534629263198932326350141459550146554), (true,6159814433545152018757377346283633818275874985896), (false,5816899737473326543360851000187472847211212455575), (true,96214830103963171814733998308313616234185720824),
        (true,3881833054953575423543684327373688443815744974726), (false,6391257628160709015594089468445728861208670923390), (false,3272898614353071594151852972738144203055868852106), (true,1869524157445604446919938820469854581875440276367),
        (false,959113770751915784329685084325931133272049629208), (true,1026151437049835739186882091679622426203241022732), (true,4964953703817432522841326447217373937945747258949), (true,2036296543270434561134374770892667436389019808118),
        (false,2671374165713145744679126076372413668914631007185), (true,2684482491153526420242944433717027650268479466834), (true,4439143986860088220122266639589430889219341007642), (true,3849254431093603394904012517869688555634527173560),
        (false,4195046735748288435396711919303422600761864948820), (false,2368140690557224878447098517928686667741958811917), (true,3653688647360248330687128201396289548189584825737), (true,4870977968795264144146423464299740210334590128549),
        (true,1842570244305305057080550826963496026807459994485), (true,1241877898150997776407534006970978745030202532405), (true,4558026651061800861935688453646017263828408531466), (true,4164314173974240168148315183231756115846617510501),
        (true,3013389105139571932997017387776245023602046768177), (true,1774338794553155511933741253582118565240736527012), (false,5528657695455229863531876608888282200153745976233), (true,6469724967851655091456685729097214546435727143357),
        (false,4570751997766902933300698428262822188837855383963), (true,956611913255007157054803903718359979502320967208), (false,3443805696427001065185228405206890988096755355206), (true,3321778458889137734047748387640885030063623965353),
        (true,3265309359087394856458730834377919765522112552222), (true,2327776281631498886579795377793074096030904143688), (false,3039734264808172842340301479185273428620110980835), (true,3850699711219270149208048374695822214839848612316),
        (false,6283758471526031132051415291244093711207301574064), (true,5552844756483555394259774065223945553427048175477), (false,6353625321184315413647105002619117877788161514118), (false,615905789768972869347819417630676468194290806652),
        (false,977408665926276114578645881977160932514502680293), (false,6703937353545172126617374092068870237418109294697), (false,3157382192868213263250050372023035592536541286656), (true,6776700308946234918977578834060357603982552497332),
        (true,4219903613870863568063772699291189244621316603854), (true,2835804767734007213835459473993468343164340117558), (true,4904072078468529743725809959483806220315401422936), (false,485676894932887199779190489543648482518386442271),
        (false,2816876061256673497167611563124795951554216075549), (false,6837852249533577078433793119144866652536037683432), (false,1542241553427281980534235062907792237832274203283), (false,1967402955635420121178950497785114064462156503485),
        (true,3797147428952069152696292077803881343611414843585), (false,3838052500230097670713774798513641036899973071668), (true,5162950606561442258699876201846997288797046269233), (true,4245574256360691655952139728818137297818353415492),
        (true,2662270990866285065327941657081135874539703874172), (false,5642785848727384093626292246374943285665085275338), (true,3357074348961485937243919369044044908445938016831), (true,200920920023629419616655614319767362970525866061),
        (true,1855268027071386874533374115798234781206181569408), (false,3402886423906163518296911378738360524354700023512), (false,6141284839183179926248937930642804939603022415037), (false,6838200832849753105569532300042043207855364117342),
        (true,3118286953264742271398715308274675507508154816419), (false,1545719499085049930080106783772978800254892777270), (false,1024607322163091722090649536607509052593017784759), (true,6701918596906202226677085591179012561319334268491),
        (false,6661632057340125510782724795508876702478806578182), (false,1173370667970293810005878936269693244315671645083), (true,6140321449132508060675223155241104514043298982605), (false,3739397080459300533996786378155755577443564228258),
        (true,1237588610226814048644722010122051425421789156845), (false,5418513245085552232735838932954160266531369949924), (true,4271453288065778249495417341854627308261263960483), (false,4290037184290379902698209365042202202978118580079),
        (true,1211985918352994457165123207654260141172908433823), (false,4596154272642706691234495536106946604354442009540), (false,1492040546531351644176551311929367275068001681740), (true,3552245285922152636107292907717075539374263588236),
        (false,2663908029216379742940409054309960611782375100904), (false,270009709136276726983884792642365417272072535546), (true,5445518266144553111843410226023073202614378301857), (true,3408278781721204076760659704337389665865124752562),
        (false,2347947690810715302931096678080452205033364521367), (false,2153249281738895704833770313539580625891241305438), (true,3888988705731733641928112206239236851658243143674), (false,2555872243136971928008437152323016457430910926178),
        (true,1746638626344076087772211323320683526874611338960), (false,6858383112618019943789085627966716441736433191316), (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked_ne_one (r := 6858383112618019943789085627966716441736433191316) [
        (true,2), (false,4), (false,16), (true,512),
        (false,262144), (true,137438953472), (true,37778931862957161709568), (false,1427247692705959881058285969449495136382746624),
        (false,6858383112618019943767290204918946458006671673749), (false,5091967273769795627087536628342975904881754535322), (true,6842547394963485484007941249895064534190658694560), (false,1478721004013216303234483296215710825114792229638),
        (true,2110091282388936209252051830120759959657725498615), (false,293062779483409649977535761581793249631760683458), (true,6412687313402203485343784076783195441124003744026), (false,6085102163296003982339591978801578966587747644600),
        (true,2770214238434828464709110711528592294762841277175), (false,2113667136232540326556116313369726287459961379625), (false,4660215604646242481554346338022146342559436716367), (true,5367685526325020060544688803616706571601414547010),
        (false,1718697287315364975635199525316314168043129653969), (false,526348954207298333763534774860459976094746826827), (false,864934595398588527090291476159851213512902960169), (true,5218840424963971542024116741959794206024025640671),
        (false,2450083770364060695298305442015195598720846380507), (false,5810837529904480132756892798544287540028739256854), (false,1050718013589928028505354732853414356310256241080), (true,1033431987773631723522595071060735538332181803434),
        (true,4675971763825293042623708810308946608590605319556), (true,76349700108334996284371335362016510264326863753), (true,883441584225531340108220040918615929825508852051), (true,5063449918940471770236361235612911299735974501037),
        (true,6545460781302322086928289856153419839570710981124), (true,1188080433889405700747034083091123992425557874437), (true,3955631572205125163281845143702792623924471302829), (true,2043298322665521199044050093897892660066160550369),
        (false,4621508034382648855709282204246108098926110123391), (true,1227036693368836347234753011854956978820435876142), (false,2541785997406602631619916609144143859300085095968), (false,3515835002654960056988895652056444697352608964941),
        (true,5875501935719604882862934168853060419065423108791), (false,4930331977222421118963509348239986204162434069191), (false,5405432031967843779400623738313603078608083120876), (true,4948414691207255386460789863415053735382131075527),
        (true,1113589241099222709815359558997970437139249376539), (false,5061984549441695137915319990236629362187048623121), (false,1748762998555937823907098672481816632938027351481), (false,909874935122593002457801108801297641728814958001),
        (true,3392655557272281147953175791141657465857471061941), (true,4529133271802060097018398284870263044373797259430), (false,3608950446959234212921481617118170958558658166796), (false,452918623608166850064990304033770351767148242750),
        (false,2637344285589352107855743371343860288572647924893), (false,150806164239886096735499336483799045126596697373), (true,2472894622417944481196729890631767880635958412902), (false,942590368418111495099768889189080972925714821159),
        (false,4271017120402318743929176854826930467083203263458), (false,3599115665772876322908133102000848114937980886122), (true,917936988851604774282583456680169962928038567002), (false,6647451496513674990606250522776510273172104639780),
        (true,183753803939339722840823337975149962556654632409), (true,4898343998247642994100383938341422263804307754055), (false,296107735748169442347548916591642791319302831897), (false,269390819264537933208079287861268532576759951035),
        (false,360558723710737198118148527399765032539386238366), (false,3760638502828720608438248635356426555280471236862), (true,3546014754574972219966228609580137750537617079348), (false,2405448114804078836309808202633562037971376937148),
        (true,4224541556345239645555788858676817461118530110856), (true,5400907529747580805862354174456693018354044103508), (true,211774816310345312055135149017926404261566140265), (false,2817089833668703544865540745128170817669277103267),
        (false,767158305837534629263198932326350141459550146554), (true,6159814433545152018757377346283633818275874985896), (false,5816899737473326543360851000187472847211212455575), (true,96214830103963171814733998308313616234185720824),
        (true,3881833054953575423543684327373688443815744974726), (false,6391257628160709015594089468445728861208670923390), (false,3272898614353071594151852972738144203055868852106), (true,1869524157445604446919938820469854581875440276367),
        (false,959113770751915784329685084325931133272049629208), (true,1026151437049835739186882091679622426203241022732), (true,4964953703817432522841326447217373937945747258949), (true,2036296543270434561134374770892667436389019808118),
        (false,2671374165713145744679126076372413668914631007185), (true,2684482491153526420242944433717027650268479466834), (true,4439143986860088220122266639589430889219341007642), (true,3849254431093603394904012517869688555634527173560),
        (false,4195046735748288435396711919303422600761864948820), (false,2368140690557224878447098517928686667741958811917), (true,3653688647360248330687128201396289548189584825737), (true,4870977968795264144146423464299740210334590128549),
        (true,1842570244305305057080550826963496026807459994485), (true,1241877898150997776407534006970978745030202532405), (true,4558026651061800861935688453646017263828408531466), (true,4164314173974240168148315183231756115846617510501),
        (true,3013389105139571932997017387776245023602046768177), (true,1774338794553155511933741253582118565240736527012), (false,5528657695455229863531876608888282200153745976233), (true,6469724967851655091456685729097214546435727143357),
        (false,4570751997766902933300698428262822188837855383963), (true,956611913255007157054803903718359979502320967208), (false,3443805696427001065185228405206890988096755355206), (true,3321778458889137734047748387640885030063623965353),
        (true,3265309359087394856458730834377919765522112552222), (true,2327776281631498886579795377793074096030904143688), (false,3039734264808172842340301479185273428620110980835), (true,3850699711219270149208048374695822214839848612316),
        (false,6283758471526031132051415291244093711207301574064), (true,5552844756483555394259774065223945553427048175477), (false,6353625321184315413647105002619117877788161514118), (false,615905789768972869347819417630676468194290806652),
        (false,977408665926276114578645881977160932514502680293), (false,6703937353545172126617374092068870237418109294697), (false,3157382192868213263250050372023035592536541286656), (true,6776700308946234918977578834060357603982552497332),
        (true,4219903613870863568063772699291189244621316603854), (true,2835804767734007213835459473993468343164340117558), (true,4904072078468529743725809959483806220315401422936), (false,485676894932887199779190489543648482518386442271),
        (false,2816876061256673497167611563124795951554216075549), (false,6837852249533577078433793119144866652536037683432), (false,1542241553427281980534235062907792237832274203283), (false,1967402955635420121178950497785114064462156503485),
        (true,3797147428952069152696292077803881343611414843585), (false,3838052500230097670713774798513641036899973071668), (true,5162950606561442258699876201846997288797046269233), (true,4245574256360691655952139728818137297818353415492),
        (true,2662270990866285065327941657081135874539703874172), (false,5642785848727384093626292246374943285665085275338), (true,3357074348961485937243919369044044908445938016831), (true,200920920023629419616655614319767362970525866061),
        (true,1855268027071386874533374115798234781206181569408), (false,3402886423906163518296911378738360524354700023512), (false,6141284839183179926248937930642804939603022415037), (false,6838200832849753105569532300042043207855364117342),
        (true,3118286953264742271398715308274675507508154816419), (false,1545719499085049930080106783772978800254892777270), (false,1024607322163091722090649536607509052593017784759), (true,6701918596906202226677085591179012561319334268491),
        (false,6661632057340125510782724795508876702478806578182), (false,1173370667970293810005878936269693244315671645083), (true,6140321449132508060675223155241104514043298982605), (false,3739397080459300533996786378155755577443564228258),
        (true,1237588610226814048644722010122051425421789156845), (false,5418513245085552232735838932954160266531369949924), (true,4271453288065778249495417341854627308261263960483), (false,4290037184290379902698209365042202202978118580079),
        (true,1211985918352994457165123207654260141172908433823), (false,4596154272642706691234495536106946604354442009540), (false,1492040546531351644176551311929367275068001681740), (true,3552245285922152636107292907717075539374263588236),
        (false,2663908029216379742940409054309960611782375100904), (false,270009709136276726983884792642365417272072535546), (true,5445518266144553111843410226023073202614378301857), (true,3408278781721204076760659704337389665865124752562),
        (false,2347947690810715302931096678080452205033364521367), (false,2153249281738895704833770313539580625891241305438), (true,3888988705731733641928112206239236851658243143674), (false,2555872243136971928008437152323016457430910926178),
        (true,1746638626344076087772211323320683526874611338960), (false,6858383112618019943789085627966716441736433191316)] (by rfl) (by decide)
    · exact checked_ne_one (r := 1524114007898601288920271074361284289461691778415) [
        (true,2), (true,8), (false,64), (true,8192),
        (true,134217728), (false,18014398509481984), (true,649037107316853453566312041152512), (false,6049699904913421606928996353714912622418911152633),
        (false,6491479111105522411198879141162074996421477390821), (true,3518620834150822264747575940924918016706311166414), (true,6708636052930199760857062285243177084151880036138), (false,5494507826515859928799597557304747536118794490785),
        (true,2313068555235359050117168861056887248815596521524), (true,5835128742784926705235968404857562606224163192538), (false,6767448532812695646617519298801221199795841035858), (false,6027745415391724243312238734760902512826369746087),
        (false,2893361627773798863964604158476719515382412898955), (true,5011222605422200079661237853853381732708120190683), (true,2886975744212260425824176928317000532971045393601), (true,5138082139963347126715778832168128770781174371092),
        (false,2026298837003718535080926154260245403169303565445), (true,886065125494276072297241141138546073002980328845), (false,4114383795507735905436555267397869451495986357165), (true,2724904237239242267490668510718188406799390210311),
        (true,1245641648823705127808695905578384512895816116031), (true,5917730886862657808200081625545505731200026468203), (true,2757863856441381202969763802068726542781170773383), (true,761235563135793454518558383208826255882291634670),
        (true,1043054873392622644763126183948611247989074997621), (true,3649199066642456692779436048046582910565133901024), (true,789340123555645773138592324160853524506984558283), (true,5675454959987169399386176543797134418400674399565),
        (true,1404270588572042770471039694347307622594307478849), (true,4124579228971874191106225203369223591971197952300), (true,843214818490630584079642920602287664899455976050), (false,5174794351931071496396399062994048647682201074017),
        (true,3218946936090784617379291564495986354947020479028), (true,2955241749815648775959149583844702817080922996096), (true,5205570470841061447980635014018247593042243941171), (true,3915217589544610550280090325992191467985325229775),
        (false,3385993439477189876177020234141229226077884207881), (true,473173433914215025778678002019938960505223436617), (true,5691036518297727785581893695216385274024465767459), (false,1236746622217016426899926660428020067413953110682),
        (true,4264324517516680703723954054807107333617094167719), (false,389165185698136519063204575688308478562690757956), (false,536582854153708229095789831485101926665086150470), (true,3482712358964669420957366640531798091647906135184),
        (true,3565776537174025125696374639025496395798881196892), (true,5977955869681875645426726664686232923501156448026), (false,5592526416980727065305960654745640647837112600664), (true,3353090725084629741115808173079746252125449552389),
        (false,1008685652275189614159422986999098038075811823785), (true,1324530292955116266255617484428097174798726190403), (false,6544514506947767147130522704999781761532986767255), (false,3244722913971073324445234509899065893870837262705),
        (true,3702312246503671433509153636010020937542362768683), (false,5751283176738978986247337822807405471157225811221), (false,4298727456918971376600524723701547005559191143388), (true,5299207811884247352222634701749810131786868516609),
        (true,632429956884824061432952466422656381924203622825), (true,2769315674075694370816153942985619013581695637837), (false,2419598692896166058572750230746210102081880298395), (true,2010196338793316927426638559624542886398241046294),
        (false,2162488347811870484636483062643311609988018244171), (true,6532579443094771823264509595904731153037808737325), (false,5138491476396932489279193804433019023600584943768), (true,2929078579943312292723269475354716047620038668898),
        (true,242949203592547083161965911855807334888814672557), (false,2491033924705567248449310539539868156264935086922), (true,6514476064650384216595540940462082297658067342544), (false,1029672578771434669438942053155045960563980797914),
        (true,6043962569451776153121866473244779536292762481024), (false,2527686736035922455171271677364217120063561630456), (true,2345976970049266079298940434510563528665834170598), (true,6385681449182173866961075953862000922380944808986),
        (false,2315505985867715410792669326025269430921280883646), (false,1819050784762829787980575355125029504418103993903), (false,3243779680318771629085946078915168895222885917873), (false,3993460836960120109830502861928412352876084237070),
        (true,5056258229115300282789336191015290518212864303), (false,2412929653451441718142401021494055653529038457050), (true,2969500321609617641835593174268141358006400241326), (false,6597796381638335493353635317416692398172949682136),
        (true,4079442156076719219952789743861329578707474821539), (true,1140601624115987509710693444069153096276560346883), (false,154955343235418663732483707714191396071872766618), (true,5647802190198428335847240096526832588352079092267),
        (false,4793964722938934552998227096594460121440448804484), (true,4980755866436584106267573322045260535393530082099), (true,2201996772075601166424061977271782254620309466607), (true,1867825535267747804797222224790847401384547999019),
        (false,1449395028422974422413686706095183099116691997053), (true,3547642450302979244819371183426429827113891359920), (false,5527950337382371344546828080637784913234816465981), (false,4286984593580402869438152372434392456212992854764),
        (false,666214898711621029931258675331308342692163528236), (false,3084508437915669593023648625166821581204487304661), (false,3848074860446461201367765842624799002884826151988), (true,6775625478445128387503946092843520754164979603470),
        (true,1305859347846669155160390483634844974368379122701), (true,3399484926763002521858213035595831139831238945492), (true,3740395708919332487029262220252455863429766271236), (true,463154710859122531295543105102189186844921849352),
        (true,5956542652399230168979129901168488260038437161693), (true,77509134368750430091626159748090009523535392980), (false,5744117775378748608789410926112555816478017441755), (false,5739953740454950477476545153983405738708708857582),
        (false,5474423405429629956225519608281920967153950901410), (false,2608464303012878188430206930919908248627390141916), (false,5150673833248929631592674174028581389195823057088), (false,2480221918267615509656860480895447668506337805442),
        (false,895660275413774506983168152078374837045169766190), (false,695089072222098555698846362727530538062744730770), (true,2605345569271875268759089651630982349657220673654), (false,1018599531927548095486425198208533881178883380595),
        (true,5160416662410983748353471378957431265729624975860), (false,365223281292692549297620320517369416284857220589), (true,1962787437183975644692721069842071577032315745305), (true,4168064103034745139153168768507936223020600922836),
        (true,1723048363155977487386532633934803903000757200949), (false,2580679127290017731549445232019607502612653809596), (true,4194519885966898157052888340057115335386559152723), (true,143682484078182908449623209313650709917847527201),
        (false,633105187274866223205578140210458748478580302943), (false,5146129154715600576950350024376597990882201483366), (true,806839926379281888882271089728690416892592197854), (true,1669527210475092501891348312097387263278945991332),
        (true,6431103569156575908647232053442672119314274748860), (true,6097411396392250121557977790784906464916283502199), (true,5950032378096280952821795718009641544416235149486), (true,3652759287696958875003452174552412851037099523084),
        (false,5076032933298527106036334673232280301563682092730), (true,1766696697527273252214882338894244839755987625878), (false,1485194887677252848128013064227609910540032074782), (true,3326003181540674214602431019115142487071068279403),
        (false,5499043728749400465637225418295754900901743204345), (false,725870898704700727205892816138714469581498684348), (true,3848941520049244708141943059433111189769612425769), (true,4205737708108689275221884368341512767420955648187),
        (false,2523772377405968729001737122204319568446024137486), (false,4552984450566580378290636749552371481912444930069), (true,4167193662564089665390154434854101857151736365720), (false,5590454655510255407544868342651936576429977346627),
        (false,3956665572111463591029968782423270642163802335216), (true,4663323634543163428568576622802079470902297904088), (true,3171924430498908837939128586757259036966920615416), (false,1699175230618947500645126747519212107038120541059),
        (true,1673290124103254136190852448100828116211506323330), (false,6394340988564645541954204065775411294978710447471), (true,497977281765776237168179831463960499961133623400), (false,2031733505280125915077969262315002360519052750114),
        (false,737789175867794477539659694088086916603877604924), (true,2130287535899835076463759794455977132711487883459), (true,3926019223620077306861063538178760423064224769476), (true,699944441334335184235987448214515483452797188784),
        (true,5419656983041554100326472953625049809074584339687), (false,5616203821543648988612204229088134161493660365707), (false,1524114007898601288920271074361284289461691778415)] (by rfl) (by decide)
    · exact checked_ne_one (r := 3540869497961368556541634824948595480874734220533) [
        (true,2), (false,4), (true,32), (true,2048),
        (true,8388608), (false,70368744177664), (false,4951760157141521099596496896), (false,1950816979663177464435353413516598331683737688024),
        (true,851019315141847219442697814245901153905289106218), (true,1357259384719901392006541424942646510793092701887), (false,3315448686845880089165688346619557768084260074384), (true,5810080940553134220023800643729598854223117060063),
        (false,1809292915080290866927679665490797970346896373883), (false,675317351717799467105769838579041336170951015303), (false,2534261690388535307440712937903906596050692187558), (true,76206078723326927590713796568582952062153956197),
        (true,694525176336403410784573401938942626478767097461), (true,4672177690245613919369222262119401274364307246458), (true,557103916416083674354835106897512484351348186760), (false,5306198810889852224127043986534988146289768449433),
        (true,6749996867766066267713603212567576759502106619493), (true,5282454875227946652895364308563060422521791442572), (false,1933306037148683613833399893268111638359503580984), (true,4304804946785437909896772745694495841971025200562),
        (true,6413754167697037839440645345851222310155876082267), (false,1760729425502353210203653302584608869807349641458), (true,4901212126167650561329566072758166067398559435768), (true,5366866505291964912233670318287197696481756571797),
        (false,2532136092582777721034834283469259740915576258333), (false,3356588671283987868701144284215546075047751100975), (false,4904853478466974820931716044057614938182912833613), (true,4116397504830825623254479361199312833002404399598),
        (false,3900093248514056270551232741649390175985714195449), (false,4819761942635018327534357052804294986478589242255), (true,5943557713272669685731492140712926301574271455125), (false,5915357991620153413039961904800424058125979137089),
        (true,553514877469205836562781882247928591877430115004), (true,4471509018397931153400963366761276557345398638923), (false,4083819744213188961792360371824805835534115457486), (true,5572573771233203942785412852884259086481653682664),
        (false,6460190202129974304147676170969762414916566172332), (false,1528055626652667281835329415346701502324522738514), (false,3618291675014964603777426646031191853823406998885), (false,4513154152844390515519113554304811493983553260162),
        (true,2038334230675650927901156396280271205941942844477), (false,6025899686620559919540279810196247617155792178446), (true,3958727132446341063204760939429587610081665811556), (false,3865359248194356384579797476571424987801624868947),
        (true,1997681247432910929246514800087444817252018860050), (true,2118141552401191028000171185338508322237493948370), (false,634458463486010941901127054383120160500921049638), (false,6726028620098027491074413826522948750980047136145),
        (false,1870751430644694223699578411751581733034702453198), (true,6034692367502902893104761546514117607154094101170), (true,772636353675485312032812914272663158413062783045), (true,2948291624145377433352955371699888842445139151070),
        (true,2331573264773233899531122653236689331174436945940), (false,3612468591789540825166886014492068462619212656108), (false,5500619978476902911804492026404406087778035036350), (true,5493729419856581352399078670558270381547180049530),
        (true,4111851696398964783219392905833232609651490373630), (false,449306330268798290057648375462336433582780237158), (false,3431458828069262511160377846660868144424979932166), (false,2496987100801648667427473280093577122614139389954),
        (true,5823528515480747781341968334965930424082666619073), (true,1648515950932112061728588470595215043655155400741), (false,5775160639684777192723575023400286744623923130362), (true,3260485946207614750036292934577963025356647197244),
        (false,1696328511308512422582509432742865267769117957962), (true,6091555557126112034414065206630609475666507214435), (true,5751430709760911122022060287634910577897865981701), (false,6339532413913053313752532314784057756202791192221),
        (true,557660741145720433247262190136313437847521213159), (false,1864798560050249003501088590616769809464038897210), (false,1817162852929170204884294351986522513614903753898), (true,2617866216933807627947879223282375556077081936644),
        (false,5841064967831058033802185902206596624403009998661), (true,2625445376096369820849945074812897730430571880562), (false,5812985728734137079979962071838241385755179007969), (true,6110219943264869806396309845829900352768095305843),
        (false,465808047253389017410098939592330626531932480073), (true,6302621060297476653207951790065097451436206508674), (true,250632376071367561356574925504104471097298642388), (true,5311713254281100746903762625932388591911229490437),
        (true,4810220502623426494521154277288553931940425092915), (true,3802456764840511854223321000431177846153470049204), (true,2625920816538963780475993113314537344536890908451), (true,1479470487461133288780105648382942027509740117448),
        (false,5825291677997149690640307615863976900824814318451), (false,89812130339107058497804394234574221437592546147), (false,1125382281786051069867707527100880357216420908066), (true,6147416887198970859560942549505496793787070108289),
        (false,77554983985587427574904968169800837692426425625), (false,2027741096083086024886630179978137223916276151810), (true,5064003837409526111147275605090565774197211967699), (true,3053441872740123571043058940805273217070203222029),
        (false,1354675941851472663975542721606641218236740532042), (true,4416433624004690833505154794346538910970290631712), (true,6848312692661202298340845979224487372202636551232), (true,2607940549478188205122290741477381266518506282954),
        (true,2463452798429281799169610665888472343503559416615), (true,4533031517385747897490665951262667377897708459645), (false,148635874491664226629614962694153895502168508023), (true,3037507725408212634056475500087766436134923019394),
        (false,1964928567201281354712175774397012742560055116106), (true,1969838434574684328221562156080052910020693567782), (false,6847796365649734307272210071201289053606064747954), (true,4971455013707398475682834380574853896519435663096),
        (false,2027205894973019071786126073824246261915886830695), (false,4460748070135972525041797874966265187257353889309), (true,3996466372310306909911230922906979141527851116257), (true,5294458177177357965271562629628116800920167604212),
        (true,3400613506160169655457631220852311238470400742869), (true,2604934077439342375431121944932725632283350909407), (false,4127410510501238220915907532661622355971262874442), (true,593235052417745314008232986984899853686779511653),
        (false,2133797763979441734261801279535959766773884752969), (true,4567096173598211994742269182058491659062307529452), (true,3735483502119101098953477539527052046825688225766), (false,40204312681531602966143235804108912684355188450),
        (false,5495556992083414886314468466348427177326402824018), (false,6028953314832684216592409230032680599257676189095), (true,2620687201460440240446438621457213798753463568188), (true,1496025064781424464821051822964511155757465352294),
        (false,6259237921138667812260914407595665194847107442564), (true,4769060859430746830343869984796881846675146229333), (false,850959194596752353081478220368456771173262852223), (true,3119754700173135889939622494913178942649527920705),
        (true,3863754393655290284617360835961854581828333035384), (true,4748479040369256054982256227125847694325510330182), (false,4074302299998723420375959566579180365109627398311), (false,1509448780900994551343507936325134972562529611155),
        (true,3385032606986360131081407789345797035145311550817), (true,3083892579267104609576538455560868129779783959027), (true,1118056257860808794161590070871672755541391565393), (true,220988010297284296568583475299702922450855633556),
        (false,3421903485404950305351806313476289136261359369299), (true,1125768989327773276190731574851675524380171268388), (true,6801976632406996031559645997481309762280850962217), (true,1075002373153534077018336995388644926244480534832),
        (true,6716890365321220860455077987127080773232949501157), (false,6824488883770238382906723511011591857402757812601), (false,1666557301115769707057538088652139490984939404138), (true,2053767675388342852486699492195979316390670851672),
        (false,2232016100296663352345439966526262517031560580351), (true,6108550122033741277875524087361222447640971093663), (true,5152405612101331702074105557570031915096641777457), (false,2079975842514229640909260818146116587242484105170),
        (true,1068217840580228804910825492308306932230485749385), (true,5030687683482516711503595912851331451298308982470), (false,1028604291856180063454764759518624769820617650410), (true,1302242352853550883925369131947378893114640951070),
        (true,1646116664072845062296553644817170151383447329770), (true,182446438140768808302253926637650530351847863773), (false,4958307960553172912045808945877134166527235107867), (false,2913795772244122175585072558270242008415275791255),
        (true,2075188902673451074180268758281914944652233036214), (false,2097124370871636337116596689928836743811114126000), (false,3540869497961368556541634824948595480874734220533)] (by rfl) (by decide)
    · exact checked_ne_one (r := 4668866237735447058593323283527768643875903511473) [
        (true,2), (false,4), (true,32), (false,1024),
        (true,2097152), (true,8796093022208), (false,77371252455336267181195264), (false,5800632304464961978210407218918511316529953201272),
        (false,6858382729188882770667136547276766402125220891029), (true,4458100087894201759037984114728933349615522014813), (false,3457740390758978199113568213024121923173594682401), (false,1192785320846491845447090063991383729396464683951),
        (true,936382528633155875484398641404003322756917459215), (false,5833492370263051995734113052425267759775154324016), (false,2382298186524815898239763919821149873278052579102), (false,5857880008978178535591496093262028259292454161259),
        (false,665653590722326153070040983754038661258808196257), (true,5756051291194693964046828403989018897682656069493), (false,1922884077087018645167833410265101658422076567134), (true,4399296554843501269416856392882008457071794738704),
        (false,5760598226711152002980272969844666508918278907853), (false,5209746383735652598464849065735696266352226382430), (false,23958952119412503841375865604428611079803843018), (false,864424682416003413191306443927441017481349119658),
        (false,4026758458834733256893123740793054963912951400973), (false,2868413890329952525346415090325470070137353493447), (true,884347171897408142582960509008552203939064760559), (true,3350385646864515909496521010297701779992937635223),
        (false,5903305511726801038068658563751449173908576210447), (false,5007046853772900550856025060483929584533923541854), (false,1958767076876488279697659359697930014665763847095), (true,2466510431387266197454715421514660796155848289750),
        (false,2081989593250570823459331294375034064659516763455), (false,3530257216915423403229230510966669327504762699863), (false,1361537668356648602807468073282485456147267515970), (false,3308636884557568632939045916109872481277396220969),
        (true,2446074621340691126439006732840793728997585685609), (true,2981314825791842095253045511226266777082545964546), (true,6181514567342805597244915025873642893220022500638), (false,735816229608448595190704434927615118112678632976),
        (false,5645879340065030811987203510083604822916199692149), (false,2856993430787516662633897739921556063927668700540), (true,3219387798153147330832675474076257720632125129375), (true,3854924828491417033761445593819113560028414210037),
        (false,2688429339425139494180959207588366314126858922675), (true,365407276415911638418989463145696381219965913131), (true,3177353374738857329464929596273674811750186237544), (true,4603504436809966636769474970065195349024852257367),
        (false,3150971358946486927214072539852534436773064518672), (true,6623004671838191271285085190443385624573708360442), (true,6413758200986741735803965605025561204965938176081), (false,1341192981571358531575277894288638288555574272173),
        (true,4695241436090557041174844242702131243389314853042), (true,6217422676812167903528816948779251941927056825351), (false,1857940618747239187615254760934524857407258170220), (true,6847226766161528511042011682922805823248949829295),
        (false,6345206360786616052963749069054950445612628333413), (false,3793943913336084394342610365781442882100529212408), (true,6095763467786431221250894933040142080447262166681), (true,1562266168640390213688345791704307504709468347301),
        (true,973551798596362431641510323942250262857466723354), (false,6402427383791863555669286367516216915634207441981), (true,807654318133927379487081362849430778103417291244), (true,3749635466194658382777719643064551538627998828452),
        (false,5916426998046689524236347663022925214576757015770), (false,5179031538372733081420095723516258443211365199205), (true,3686034282678796358330034093182057463057577471281), (false,909729555468938165087498556989046305062531822427),
        (false,5589426702038193455874086042911971506998517010546), (false,391019813649037454642397954452031048366553769999), (true,641482046516702047894493390117526733231257135499), (true,4010258325449381262329765346900450005250178506272),
        (false,4405033386035017365411430385997613518273611833806), (true,5382443386977437764343591843969555947485435836974), (true,5826173688685172771644655415101936548690890775782), (false,5508475656314339904228164203490640783867079130536),
        (true,2166044718764351014750664686666951507889270133012), (false,2043903519667354628318594842934132250875157460734), (true,3966135274407588561983191634206194909690730045253), (false,3739850526220156921365812712775029145155490982759),
        (true,4282243359805538872291317904549419799605872078680), (false,6706943558961894982982935664160057166326464071353), (false,154340593333690223894535091773564398242341912930), (false,5988830640124990947804551514690449814525604817768),
        (false,2670092691186296897585632546481795335653933999399), (false,5009519188786699530134461478369251548784101231363), (false,2823083009418448831103146707215731451572591083321), (true,2666076510186854597545951330746867158727704476417),
        (false,482398049550319499046050280263690795983325104773), (false,6750545815537164155547941220021563895048648688472), (true,1339476895652816706615980561806572148830544982448), (true,120128101815309662598765978852675995377601265291),
        (true,2936225619764132876190123891984106872047371736074), (true,2371638162502665353460071576719218734012290404633), (false,6525268645998185378389908359795623720791381482461), (true,4301620673895439328033535688535644371588287273124),
        (true,3538008810958907682434366798458895154052918926370), (true,4591364046580774197215873751632805377618931883913), (false,3936906499684578246424542996034931109252310808296), (false,4818522150099867793220047673594703239202670127491),
        (true,5129004693649701740232503857229696571313740966941), (true,5731143070875711223275247875560029022704746438735), (false,3971284804368306394709895226704627138222844575325), (true,538766352590563286649934439319264469210762128173),
        (true,1624988049787187864753326242185531915288263524862), (true,2563644725553386265298482368445404194205632372609), (true,1598039863787370198351213688433256341575410253944), (false,288820487298420487355029190866022624599204053364),
        (false,154265167358737542891931301014638374059469822604), (false,1415257144138746136447898400478370024801939838311), (false,559147751268133664348839761826423572285378469252), (true,1328737025894772977113961692464742399533216438053),
        (false,1705203191771238014816045775850159075405192761028), (false,718399926713837510540042787489257499009902054509), (false,6291179511400438078456732468187938035229964188297), (false,3086720098020341251493591612002003840285887039785),
        (true,6117643759082743750093356994255376535480122694934), (true,6216526985637346206925039463328311612170566565064), (false,6822587748120231695624997561743734037351137611736), (false,5341679684518139759023601091728316924359976842570),
        (false,1124979521459483222178565993817489414191540338505), (true,1005370585707329379509149450553930596356519725724), (true,335076194611289498169455404845025259186678709790), (true,2187078258978042024984113002733736253482161986276),
        (false,2813843798412436870213511939104728195935575965122), (false,1954516196374919795918265680661546491735390677868), (true,5760701043481011295369740603479327731557073700342), (false,6269114185710256622700503804510181102067215333595),
        (true,2587028415528161884646354735997715722835467252669), (true,912845035726965146603212883546472777232718871760), (false,4452469394193165683847015345851281967142225043905), (false,180028012672303309987348565783081371945213873530),
        (true,5425781903678928884040366484234572599180455466337), (false,899727704414759824189225556944377934598126932660), (false,3879015801188138225314123449631683352157140748493), (false,3535777471943045616021868055281883947497102849444),
        (false,1102155978884549515782434740268340437813757441614), (true,731975798356676090357431539712846209909597880385), (false,5269149829344383100462476499522212816424916493607), (true,2851048021636486822548985528860493556812917313485),
        (false,4111855815264209304436861412939159799054352095645), (false,4668866237735447058593323283527768643875903511473)] (by rfl) (by decide)
    · exact checked_ne_one (r := 2493740922664954647196195741816734576505684472984) [
        (true,2), (false,4), (false,16), (true,512),
        (true,524288), (true,549755813888), (true,604462909807314587353088), (true,730750818665451459101842416358141509827966271488),
        (true,6858383112618008516710326758737486732529910499733), (false,1630236176743804282685948603684765784188743028176), (false,4623343645702080213105698663578794471583660492946), (true,3134283751329565194540694336211420775545147213316),
        (true,684862628926402735060917877102177177326398968518), (false,1180822211111131945587003403169883486202451505115), (true,6668295364577158464140592938704511053894793842459), (true,1901694458120140687291844695016878711466416143746),
        (false,1625673183712962131240178988587573714310633115416), (false,6146260160976617497382869309310580080983190135651), (true,5415080513766313719581305569155223597985734669734), (true,6762244927958630503222151566462737991628714130499),
        (true,5495439610564411332377798484897886282982922097260), (true,3697790528905432679464288108846251430186672118638), (false,1636757779110893456792822016575970021347193153462), (false,5291179591757893964414846588493297809486289915371),
        (false,3051469235602980708762695654110310179428765410561), (true,6697752565005916546162974916542839962784799040402), (true,3450110962491566770707040767814534733667127679709), (true,3983792219118035790820359273850212437239333121726),
        (false,6069929557188611159354205849117222581248235611077), (true,34011825097792202224226848470392686017659589058), (true,1573805899206352989462394377016596087483083310482), (true,6779526707861969675110294609885976142458053157975),
        (true,4823086134166525559019027660482349461615816462889), (true,283548648192160745010200757861630693664996619936), (true,1085398680956917128830005266104880424258672084652), (false,299811943669459101585913050793051037300499609089),
        (true,3300728849556615343519726898056480281220383417182), (false,2381536803857731534841954265860328559854857354544), (true,2617058834705307651638795773757495271877664987543), (true,6512552751391216122656044475790510853657440260885),
        (true,6593807866823681389420726705402559266655158159186), (false,6347394019821951815327342671536888242320062897727), (false,3900228005473650342269621313592421410431522783754), (true,5978865784264162913345074068801833418321637717584),
        (false,30816188832751101784636815952469967817412469446), (true,2628825067296734110912340000825568870355327108235), (true,6152251327300965380883086268036705090828704093811), (true,2112347481289193971083361670994323371596980891902),
        (true,3652505951911253302839852237539256235483070902308), (false,1505284476080213694618595859058504884629010512547), (false,2735119809790233781304578027947890680702830249998), (false,2182805721418881904762606107696731247754559172328),
        (false,4480684285994711414082470002859119133567004182350), (false,6584080253922772876808032922759242582516619425025), (false,1375236120757683918330746477037788262613291056126), (true,3897965109331573880173069079317132967657900136313),
        (true,1067217112820840180247150426698262391905145103373), (true,4218296065725028275918884186736474387556549327547), (false,6116418368190898188227286307919005010701592915404), (false,5297598416919490449374587674513191855758219363051),
        (true,622035579929142821795182151587825866073963729119), (true,5296372459490566761945978665831394836231466161196), (true,5480687262360513558815598317909027320803230034760), (false,2566360162690518958177621133058472772326965784300),
        (false,949859793707971893501445755115234894052743080158), (true,449992709410769468991104006537181793553399189146), (false,5516108745677920812981441993940481349389363682109), (false,2029734859061202104864747308062794059754035027629),
        (false,4891097007935053949718746399072737101640382824952), (true,1404203393209281066256803504745203905491275139551), (true,3865735494393310518028988941959668261276636526301), (true,1364873512343644192003447248160094618525465381528),
        (true,2147614150898627196490399012291023699889318132255), (false,5755697808663912200585938608937054683722428088637), (true,1485816252935703834426497886974389386600428095338), (false,1566786987028449953883494281582749574524701819779),
        (true,6815617055326070658373837261569926288722691695159), (true,3613156946428243533283142274670983418914177936091), (false,5778719788244356525283567010569374822258477466084), (true,3893920232422964644198698769867187373425099682020),
        (false,1707932389466155194102481969375033113176762863754), (false,2063905104624487521829277123655842193597538562687), (true,3680389314378029506735686275031529870175392564357), (true,2705514397602084426300480265253676142113907742182),
        (false,6384141821862804073676915908859410533539274072006), (false,2941131618998952828207922078458079919097144211416), (false,3820832939373663679955145827672895423479457208641), (false,1140573432463236936570343097669976836477117870109),
        (false,6150070616761081632863161563404036207241057357746), (false,5806142493758560105434288159496065811271657074794), (false,2733631123105589051497794614052985029959408356594), (true,6387835508830350049515301546264674376651680439425),
        (false,4001467646005977373487926736277810991851295723639), (true,6393053932740239946286124811486398645018273392737), (true,1321267788050177607942817291276016134250521343411), (false,1901579015857915991186278718445144536947246449340),
        (false,5494532944786927629725277363747238330839495434697), (true,2478401656503303532077859696845221648209421602193), (false,5057067988099890694972096736079544881428030211773), (true,4851106081527336950947123508173462577107766757379),
        (true,1709275146119844417769830805004347247589616411883), (true,2664855383848437346050628641535072756601945180327), (false,6203228470855880435159618938983701932373637149999), (true,3565869186500889349913869695755359456055777345983),
        (false,21642420250583059322222589801146626078911068369), (false,1987941926827946279573438202401741823453716690313), (false,1608712046600588771987049936411290268492394094495), (true,4967745113668955076051159473514243036512831344719),
        (false,6126934966006517422898925508615463586996909070272), (true,6398953997804537020885235736982718264576886518543), (true,1549928376628169030660472759534134299767112611022), (false,2884254054324218073478147337486236395758708320098),
        (true,4330116478876246700811130201832499275656094810234), (false,6118460023288808639640969225998184086336122429754), (false,1551271099974189683162154362343887014366377859997), (false,4115007049350395486333429026036158334088485816394),
        (false,2287304953474470230930630071838692681843769345717), (true,253745625742549602569553401838034118198322272132), (false,2409382438310500302861978038147720700217626123497), (true,4232146839576440654780515811298558634134242636049),
        (true,1248192005303944321017116090755741508488151942853), (false,1573486079183942880065917085812510711735978055255), (true,81505871683560932966376759639457186030536819884), (true,5688218226019952222682085549984402645351512640420),
        (false,2284636088214609248660962824958523992300349935699), (false,5363799882534272707493514237150213409453554427752), (true,5080024535855282671718883457863252176011526745447), (false,2000703879788257591182813826839731171905659134),
        (true,736807911617934676007993684125085194712447414938), (true,2459440055799345027683141940100681352044694788729), (false,3380366892017416960183511764356378239446764258646), (false,2493740922664954647196195741816734576505684472984)] (by rfl) (by decide)
    · exact checked_ne_one (r := 6473569865026091891118402395272311181649418015168) [
        (true,2), (true,8), (true,128), (true,32768),
        (false,1073741824), (false,1152921504606846976), (true,2658455991569831745807614120560689152), (false,6373641435102659403328406846400221224404297205166),
        (false,6389502851475728310430394116523761843936420352356), (false,5679955290813620893574950151955038346784442970283), (true,6650405022360470720435919211236961215243941063726), (false,6430432133571856156197968507764658110160897761282),
        (false,3841334833669248852469225856069492507681190220044), (false,4087645508219367648263543589892914882865966403275), (true,2092601972957699586336713653998489851494874085170), (true,1194761847247077268074096422483727867119527855208),
        (true,5503303280035956348576350778621509066647860847758), (false,5135319579831781281143928749260862532397709736262), (true,1107558041069254589975495936456664236611102208667), (true,2596142234900445689388605985143027982810792651609),
        (false,3381355798613798817781569827585453351426660454701), (true,4763481986648819805162095375252715424910982427735), (true,551532097391452848976373197110298115665371855432), (false,1381805594407962591513628580405550032738447455515),
        (true,3325572250173068596357252959336812949079086551883), (true,6763195386673602398386040936814070501910309520546), (true,928786226512966318489555439081027478635878836202), (true,3053664910116390584361401942145412218188183875867),
        (false,6051116411922976244757109471846453580564980116801), (false,2220160448002946529986774718487712819451142640730), (true,4325926216297754187407263055892382670139246099774), (false,3234420384128021495652172112081407551328254093081),
        (true,1088001785179929357950724389779527838695757306331), (true,2441927079921258008797419709823143741064113144679), (false,1441317210120617018004985842259139623823538120623), (false,5063682846184815043556244954795654887551821464375),
        (true,4569536902468677397364460271665430508439988368837), (true,5552666029871186964900818843683806126355569907558), (true,5184928214130315289632466126794850521633132139571), (true,2906974918232122178359087362999685884820530159437),
        (false,5104666358288291795552924986630357256552617110965), (false,3749102913295937573449427798789718683773926244839), (true,4590550853240112000524408709977860417555700381529), (true,3713604182698564193984943200865677311632258680318),
        (false,3505183590962538518637505328683264716322730352744), (true,2011321580546184563536881645300663855638845066132), (true,3617241880111205141295048937251111611356509896102), (false,4466441418462862007810642128446814776623797038663),
        (false,5465963698893215676514761815225872113640370673585), (false,1940914436727196058381542897061427849836521370699), (true,5106746926608548606526825000000081190206684306938), (false,552792464311955297175398141193307558385322384740),
        (false,133681637815773456799899668893637971431178677279), (false,6011868506902898811651306821726581579758722851487), (true,2314271338813055896349089181214934583711889900868), (true,4066817425104477502114954489907464192350099857485),
        (true,192449647398712767033949121877379967660010565924), (true,2440364505798807960297025543154534580031589957644), (true,4064316055655512536759246340235809524876544785810), (true,238218461954680837376791336853591993191303682326),
        (true,3712963210605543223056503194167101700895619784959), (false,770048153735649074457746263532894541354455643391), (true,1214892268182919418267720456138587846050138604649), (true,3472051440129954630033564641787933205052712119534),
        (true,2255187327775663397474121534467889199081196592174), (false,3347338014987356527237988871425523631302325274567), (false,6852757339307584373353188845799989710148730826092), (true,6456446173235396911353567978909418108577021660208),
        (true,6041966058418117678671733452899627351452427549278), (true,1500372694563895294547390785465854115082033441580), (true,1810374454497127214777645614956488022053387920344), (true,1335038195173105465030532965242633102618885968010),
        (false,5735923100490785446829901490238611565551342742634), (false,1085634293446518806906735541897488875745418995837), (false,3189914913532316399332766949890453862431684961730), (true,2877275411795289736699932520341760431927849463270),
        (false,4933156187425850083743361832043636750748206245469), (false,3060482234183348261382901277468954147670818278964), (true,4511328582063682867788587335343845792249494819042), (false,1362166270820234582271836910818704795071158248699),
        (false,104180809991001409380032398582960222793272322086), (true,1655991010567902340466983621086601879221066487217), (false,5174501606222591879475601453698591028932275095413), (true,1565953332359915035400386346843112395861040126428),
        (false,2962811415855255103791050757512920416885743792391), (false,6426021942840234382188325913576972542812999726347), (true,5321331018705379757225594286883114104157959746174), (false,3332250695243132385664265870830219375610147977443),
        (true,5814793613121064826731778299165522647052233812119), (true,5833297916044910517650984540394873428937082720054), (true,5629440318185667379856568674115606954000345734312), (true,5709061385417851116895560138772846560851767947636),
        (true,902203590322152937493043133994683884121768770951), (false,3682251720433913623490640702963530325933637980300), (true,3414116383335016990345440073831829453890298914154), (false,2435091477620730559180817072318519150813491741716),
        (true,5752825977165803931944286669771444919688057651323), (false,593409969666840235589102116132510256731853895800), (false,372911359173249647157159309488373536669760161800), (true,6507147259470138711589910861574599176993432571404),
        (false,2170382453749838603908347322805358730776389677169), (false,5725672601232675379403638458002757207989214844895), (true,4932646326756883604232172568344830788611051226275), (true,1802715279018760341781342078327591540515182068119),
        (true,2678423624704940747912763705877243612246290485886), (true,1823937627964301127919892683889829504919414890813), (true,6670747509477781858353186847716754574352009075157), (true,5513688901078702714377176522025488534112011375117),
        (true,3335265650980811726020419183557078936381730587445), (true,4439072096944526384383410182343364947870762270189), (false,6718534487733682900197964717867782479888929889305), (false,6473569865026091891118402395272311181649418015168)] (by rfl) (by decide)
    · exact checked_ne_one (r := 4303883149006320675026614258590116262887128323907) [
        (true,2), (false,4), (false,16), (true,512),
        (false,262144), (false,68719476736), (false,4722366482869645213696), (true,44601490397061246283071436545296723011960832),
        (false,6858383112618019943789064343373896353861697096085), (true,761212168293984127664020500618003030243965013804), (true,4191606800210484129157770220393543930351703962804), (true,6152440880992856904237325040178630844309976372317),
        (false,1247556808018134958483228612348315318302764001856), (true,300450579773297828516373327253042959164590628943), (false,3540373530007456717123716647302164480143640837079), (false,1349463351151746991787224463375616981583429212004),
        (false,1462218760432549934958805959108149022351746370618), (true,4185257260476959703716259503356362364755773467974), (false,2775157153888557765520776225307553176540622750494), (false,3474957475480645011582462532302985929814806130481),
        (false,3721692019891897803188629915914186359448107618027), (true,3918857217671080294390964896037507199953723318970), (false,1553472916215730556271773335039698945179080872401), (true,4322130118913993989435535293911309473823928412309),
        (true,5351500200374051879049794095472280669015540456579), (true,89545959695042486580509531989866830956107622752), (false,3075918003780132119300029519726066007139974300542), (false,1733684073763230380830206410774993486709393490642),
        (true,1811422131871726505634243264625451739508064763277), (true,5562352126335944860940338838273869645691333187979), (false,1270361463780782678716402186663080298472624591388), (false,247693427405908762942009461688989817962176351296),
        (false,4759551255808442022059127660985329651685135567682), (false,6598893021439510058965185625743530884640834881192), (true,2195014705972800512521848860675069038501685663498), (true,319255549530712189430777964306495876051583950466),
        (false,6480438453647815979157076256637848182994123983680), (false,4500272287658805717782062584919390123276705135055), (true,1552297803746742144460762855009617307531278027055), (false,888146857538054937160654659374997786618681982886),
        (true,5514669625148904580901656407980235278381109817889), (false,3858762157407893386447689489969000606871240244070), (true,3430459223308117808565462168475003150831901906598), (false,6659919677709399105884525815530943349315751442304),
        (false,3951428335927540419534617989499888158280501239420), (false,1008188964794850346473009660217557278623790042688), (false,1528030881447685269527687941166657129865104029967), (true,3006769182655472310553075543850548700537198418204),
        (true,4092460695316840997228016402768860029945337738939), (false,4225629129068619627324949383883016859056919185509), (false,4904862999195782006540023679888175179409236632373), (false,1873458652859449090049593732202964238159022609257),
        (false,4601563958111625132723096377496785369073687832827), (true,254183577845423654846465886708138850205885825414), (true,4141453753222407248340726275511243019639075352653), (true,3436648525872342938611486000511246243043170464630),
        (false,6467563972520045765330037069279793213040020765611), (false,5964898604549746346620820279623688015778346206022), (false,3759832624151114968986583529477939731690148411791), (false,5764708819468246113498642831619907216846842290184),
        (true,5497902434466025203644071427791301380521016377803), (true,73879350619251104115688297746621097344163068192), (false,638676375706894569552588729698436036516373455683), (false,1284069503055891597586068391926467652683356409503),
        (false,6202847078647104319039338033374247186883944862060), (true,373881810977498469182818128700776337327610359173), (true,1300043404450159613109668607051912821011756356104), (false,2047928228711044970866978562958783599454237142836),
        (true,2507529119828014511568624843708014210506786294571), (false,3286686421615713144130685029091475738854588251656), (true,5186867903427114490958460419494732486260873495557), (true,2668705246434471244289461293803606823758149328500),
        (true,1679301329077244830917656448041074860420054659056), (false,505337652360608343919674038688225974027069420092), (true,5296698986167809916174209625206536240062247038047), (false,4200707618225001936667014358274492787203444278696),
        (true,1410856443691402770201919151931480092338599992623), (false,2727446256974929588978741417862416704410792951518), (false,2392295278227627361820909723613640699491195842907), (false,2483895333503700052669414309240291593291783204998),
        (true,6039220498416926264743872448133234264487056765445), (false,6331938593588348790351904575624472055398692500513), (true,119328185972627390447778278503209195545292837987), (true,1054365687803775857450280581776296579841580724328),
        (true,3998747342557356283437464594129784589414222819568), (true,6231425290853806114969163683175226623363984250951), (false,3926495480532154686675822301838537138372375928510), (true,4765753232745492422625922793038038088144852146242),
        (true,1509128097156476767762452654451555711227615130046), (false,2813690379506525684773899350376022646175709274870), (false,4389857659898684485289564874896321889101832698701), (true,3559696312348622896318750733344201666005678700412),
        (true,5452882937268932035212356068187039667590859620203), (false,4929288924205110799000372311420720193139920539923), (false,1736099890308620263871523504596583861449192346041), (false,271445460524382893023172511087920414792231877448),
        (false,4037193025093326633301338937984191440760589124854), (true,251945834355392229486057010414779072857035854640), (true,4779166185352001065204676739218574767922610663684), (true,6309562959162115921851670471460318684783677780629),
        (false,4864373350048328757558253413527043234404321646470), (false,6333933057255317758872098258972215458964912995679), (false,1874521902865158041983176383465013375021277598596), (true,2505804771760420876883573486376321747439695091272),
        (false,1715337005966400702475099104991672435850912287235), (true,872183001595794265218924189665572419724670177124), (true,849291243375122579940005971799630164813901280531), (false,6678054337962426194520023036692320012154287526597),
        (true,3774226760680125394191689531338522198752351429149), (true,835256588639020597042454731364172206283374271053), (false,4982764438876724897940979058479646956005541244660), (false,4303883149006320675026614258590116262887128323907)] (by rfl) (by decide)

set_option maxRecDepth 4096 in
private theorem prime_876769 : Nat.Prime 876769 := by
  apply lucas_nat 876769 7 [2, 2, 2, 2, 2, 3, 9133]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · exact checked_pow [
        (true,7), (true,343), (false,117649), (true,775293),
        (false,603440), (true,50871), (true,86178), (false,414254),
        (false,763991), (false,466170), (false,258098), (false,299291),
        (true,861341), (true,301188), (true,407927), (false,695281),
        (false,313121), (false,67216), (false,876768), (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl
    · exact checked_ne_one (r := 876768) [
        (true,7), (true,343), (false,117649), (true,775293),
        (false,603440), (true,50871), (true,86178), (false,414254),
        (false,763991), (false,466170), (false,258098), (false,299291),
        (true,861341), (true,301188), (true,407927), (false,695281),
        (false,313121), (false,67216), (false,876768)] (by rfl) (by decide)
    · exact checked_ne_one (r := 792741) [
        (true,7), (false,49), (false,2401), (false,504187),
        (true,97906), (true,839051), (true,190366), (false,597648),
        (true,642797), (false,70731), (true,213129), (true,502485),
        (false,115374), (true,370426), (false,196207), (false,13597),
        (false,756919), (false,792742), (false,792741)] (by rfl) (by decide)
    · exact checked_ne_one (r := 26380) [
        (true,7), (true,343), (false,117649), (false,611767),
        (false,370180), (false,375083), (false,26380)] (by rfl) (by decide)

set_option maxRecDepth 4096 in
private theorem prime_31618624099079 : Nat.Prime 31618624099079 := by
  apply lucas_nat 31618624099079 17 [2, 1789, 10079, 876769]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_876769
  · exact checked_pow [
        (true,17), (true,4913), (true,410338673), (false,8653231805254),
        (false,29811966287254), (true,14862457745061), (true,4108714066219), (false,25297419394666),
        (false,2834385564113), (false,26801673176476), (false,26019835922413), (false,14282587724438),
        (true,4808449917959), (true,9266202782122), (true,804314394996), (false,25341901140522),
        (false,23408107380729), (true,16100950039396), (false,11176648568583), (false,5414077765246),
        (false,24005578802457), (true,14738819957571), (true,28605940465690), (false,12725075358421),
        (true,23139207359032), (true,15204693828154), (false,22990308600227), (true,22075563563564),
        (true,21097081938344), (true,12527885582963), (false,16671810773432), (false,2520881211141),
        (true,3289197804443), (false,21040832096117), (false,24823112310493), (true,22660411879898),
        (true,16448949618245), (false,4889930823925), (false,26826448477984), (false,20476681526842),
        (false,24258527556131), (false,11033877839043), (true,8501155160698), (true,31618624099078),
        (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact checked_ne_one (r := 31618624099078) [
        (true,17), (true,4913), (true,410338673), (false,8653231805254),
        (false,29811966287254), (true,14862457745061), (true,4108714066219), (false,25297419394666),
        (false,2834385564113), (false,26801673176476), (false,26019835922413), (false,14282587724438),
        (true,4808449917959), (true,9266202782122), (true,804314394996), (false,25341901140522),
        (false,23408107380729), (true,16100950039396), (false,11176648568583), (false,5414077765246),
        (false,24005578802457), (true,14738819957571), (true,28605940465690), (false,12725075358421),
        (true,23139207359032), (true,15204693828154), (false,22990308600227), (true,22075563563564),
        (true,21097081938344), (true,12527885582963), (false,16671810773432), (false,2520881211141),
        (true,3289197804443), (false,21040832096117), (false,24823112310493), (true,22660411879898),
        (true,16448949618245), (false,4889930823925), (false,26826448477984), (false,20476681526842),
        (false,24258527556131), (false,11033877839043), (true,8501155160698), (true,31618624099078)] (by rfl) (by decide)
    · exact checked_ne_one (r := 29562617958060) [
        (true,17), (false,289), (false,83521), (false,6975757441),
        (false,2912687891165), (false,21825723468242), (true,4070995297610), (true,15410683709112),
        (true,19651188473550), (false,3020083529071), (true,24701164764513), (false,1920071431176),
        (true,31027893737234), (true,19176537582694), (true,7308419631655), (false,26575506776804),
        (false,22598798325143), (true,4983098526951), (false,5493233103833), (false,14635125572416),
        (true,30004761954228), (true,8813504446979), (true,28324605664609), (false,28231031359083),
        (true,26391460477893), (false,4417208169139), (false,20237207321500), (true,4871399992056),
        (true,23767323508852), (true,13822881620615), (true,15834389369268), (true,26892875061277),
        (true,5640926359339), (true,14051404776577), (false,29562617958060)] (by rfl) (by decide)
    · exact checked_ne_one (r := 2567499220655) [
        (true,17), (false,289), (true,1419857), (true,2653272208554),
        (true,3334006254827), (false,4054991590629), (true,6071584516812), (false,22546930201694),
        (true,14443364126880), (true,20528826459152), (true,18343750809300), (true,5208564339246),
        (true,30459636926126), (true,25470267418604), (false,19323141526029), (false,19145593317898),
        (false,28017559539151), (false,25323086576411), (false,26976147684753), (false,195439981199),
        (true,8906012419074), (false,2459563693352), (false,7602872174077), (false,17034335881756),
        (true,3145862911321), (false,29950444780580), (true,19660981290023), (true,13750813365299),
        (true,10224873224514), (false,31505148237773), (true,10707497286524), (false,2567499220655)] (by rfl) (by decide)
    · exact checked_ne_one (r := 2430134149481) [
        (true,17), (false,289), (false,83521), (false,6975757441),
        (true,17897070050726), (false,15527886605217), (false,17829466540002), (true,23473726707440),
        (true,21105153538487), (false,30697981914428), (false,12361888027864), (true,24122831922643),
        (false,5057342506850), (false,18500626673024), (false,24429545202180), (true,26145647498524),
        (false,29880636777013), (true,18663960628044), (true,20209164400590), (true,11596132316127),
        (false,18826062153605), (false,4580144067325), (false,21075592012233), (true,27357037304831),
        (true,15569205871140), (false,2430134149481)] (by rfl) (by decide)

set_option maxRecDepth 4096 in
private theorem prime_10608557 : Nat.Prime 10608557 := by
  apply lucas_nat 10608557 2 [2, 2, 7, 223, 1699]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · exact checked_pow [
        (true,2), (false,4), (true,32), (false,1024),
        (false,1048576), (false,8954625), (false,378275), (true,7517618),
        (true,3800309), (true,4422401), (false,2567754), (true,9035550),
        (true,1157624), (true,8984601), (true,8333599), (true,3261615),
        (true,8111175), (false,8282383), (true,52800), (false,8398066),
        (true,1865104), (true,6878348), (false,10608556), (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact checked_ne_one (r := 10608556) [
        (true,2), (false,4), (true,32), (false,1024),
        (false,1048576), (false,8954625), (false,378275), (true,7517618),
        (true,3800309), (true,4422401), (false,2567754), (true,9035550),
        (true,1157624), (true,8984601), (true,8333599), (true,3261615),
        (true,8111175), (false,8282383), (true,52800), (false,8398066),
        (true,1865104), (true,6878348), (false,10608556)] (by rfl) (by decide)
    · exact checked_ne_one (r := 1882900) [
        (true,2), (false,4), (true,32), (true,2048),
        (true,8388608), (false,233922), (false,565078), (false,6188941),
        (true,22412), (true,7391130), (true,2550901), (true,6612611),
        (true,6953035), (true,702819), (true,8440011), (true,8171527),
        (true,9514369), (false,8070552), (true,2616263), (false,154743),
        (false,1882900)] (by rfl) (by decide)
    · exact checked_ne_one (r := 5714002) [
        (true,2), (false,4), (true,32), (true,2048),
        (true,8388608), (false,233922), (false,565078), (true,1769325),
        (true,89648), (true,1563953), (false,8258618), (true,6434540),
        (false,5972303), (true,10260512), (false,6818199), (false,5714002)] (by rfl) (by decide)
    · exact checked_ne_one (r := 7016811) [
        (true,2), (true,8), (false,64), (false,4096),
        (false,6168659), (false,935688), (true,7473939), (true,8334110),
        (false,5463114), (false,9523932), (true,3967005), (false,2699616),
        (false,7016811)] (by rfl) (by decide)

set_option maxRecDepth 4096 in
private theorem prime_100297 : Nat.Prime 100297 := by
  apply lucas_nat 100297 13 [2, 2, 2, 3, 3, 7, 199]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · exact checked_pow [
        (true,13), (true,2197), (false,12553), (false,11222),
        (false,60549), (false,25160), (true,64247), (true,3444),
        (true,38279), (true,57099), (true,38262), (false,45632),
        (false,13407), (true,100228), (false,4761), (false,100296),
        (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact checked_ne_one (r := 100296) [
        (true,13), (true,2197), (false,12553), (false,11222),
        (false,60549), (false,25160), (true,64247), (true,3444),
        (true,38279), (true,57099), (true,38262), (false,45632),
        (false,13407), (true,100228), (false,4761), (false,100296)] (by rfl) (by decide)
    · exact checked_ne_one (r := 62984) [
        (true,13), (false,169), (false,28561), (false,15220),
        (false,62627), (false,26944), (true,81959), (false,86700),
        (true,2306), (false,1895), (false,80630), (true,92056),
        (true,68859), (false,21206), (false,62985), (false,62984)] (by rfl) (by decide)
    · exact checked_ne_one (r := 30832) [
        (true,13), (true,2197), (false,12553), (true,45589),
        (true,32331), (true,77248), (true,82387), (true,37228),
        (true,59900), (true,7180), (true,96943), (false,16052),
        (false,3711), (false,30832)] (by rfl) (by decide)
    · exact checked_ne_one (r := 98505) [
        (true,13), (true,2197), (true,62892), (true,81969),
        (true,71509), (true,33126), (false,82696), (false,78065),
        (false,98505)] (by rfl) (by decide)

set_option maxRecDepth 4096 in
private theorem prime_1604753 : Nat.Prime 1604753 := by
  apply lucas_nat 1604753 3 [2, 2, 2, 2, 100297]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl
    · norm_num1
    · exact prime_100297
  · exact checked_pow [
        (true,3), (true,27), (false,729), (false,531441),
        (false,1032246), (false,1488564), (true,499702), (true,1147000),
        (true,1186620), (true,122782), (true,1109526), (false,194798),
        (false,271366), (true,196123), (false,1511225), (false,1582934),
        (true,1580866), (false,901454), (false,1280470), (false,1604752),
        (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl
    · exact checked_ne_one (r := 1604752) [
        (true,3), (true,27), (false,729), (false,531441),
        (false,1032246), (false,1488564), (true,499702), (true,1147000),
        (true,1186620), (true,122782), (true,1109526), (false,194798),
        (false,271366), (true,196123), (false,1511225), (false,1582934),
        (true,1580866), (false,901454), (false,1280470), (false,1604752)] (by rfl) (by decide)
    · exact checked_ne_one (r := 1323143) [
        (true,3), (false,9), (false,81), (false,6561),
        (false,1323143)] (by rfl) (by decide)

set_option maxRecDepth 4096 in
private theorem prime_41723579 : Nat.Prime 41723579 := by
  apply lucas_nat 41723579 2 [2, 13, 1604753]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_1604753
  · exact checked_pow [
        (true,2), (false,4), (false,16), (true,512),
        (true,524288), (true,5936984), (true,24807797), (true,34282829),
        (false,32920661), (false,39599079), (true,20736192), (false,13650039),
        (true,34849393), (false,18253935), (false,13870644), (true,39435243),
        (true,11180160), (false,20698031), (true,39755419), (false,36711240),
        (true,4165827), (true,11037339), (true,30359762), (false,23967013),
        (true,41723578), (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl
    · exact checked_ne_one (r := 41723578) [
        (true,2), (false,4), (false,16), (true,512),
        (true,524288), (true,5936984), (true,24807797), (true,34282829),
        (false,32920661), (false,39599079), (true,20736192), (false,13650039),
        (true,34849393), (false,18253935), (false,13870644), (true,39435243),
        (true,11180160), (false,20698031), (true,39755419), (false,36711240),
        (true,4165827), (true,11037339), (true,30359762), (false,23967013),
        (true,41723578)] (by rfl) (by decide)
    · exact checked_ne_one (r := 37940) [
        (true,2), (true,8), (false,64), (false,4096),
        (false,16777216), (false,35638120), (true,11219512), (true,38797663),
        (true,30658198), (true,31776152), (true,37228701), (false,36128556),
        (false,40689146), (true,17448910), (false,35704459), (false,11944909),
        (true,962281), (false,13334214), (false,27934985), (false,29010479),
        (true,30332457), (false,37940)] (by rfl) (by decide)
    · exact checked_ne_one (r := 25385285) [
        (true,2), (true,8), (false,64), (true,8192),
        (false,25385285)] (by rfl) (by decide)

set_option maxRecDepth 4096 in
private theorem prime_83447159 : Nat.Prime 83447159 := by
  apply lucas_nat 83447159 11 [2, 41723579]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · norm_num1
    · exact prime_41723579
  · exact checked_pow [
        (true,11), (false,121), (false,14641), (true,21427239),
        (true,71357130), (true,41362134), (true,6957244), (true,2018329),
        (false,11991338), (false,48105076), (true,430974), (false,68659901),
        (true,63337308), (false,62596974), (false,56438511), (true,34372813),
        (true,12721203), (false,13765668), (true,14695422), (false,21567214),
        (true,72901947), (true,18635959), (true,18021462), (false,4228645),
        (true,22002605), (true,83447158), (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl
    · exact checked_ne_one (r := 83447158) [
        (true,11), (false,121), (false,14641), (true,21427239),
        (true,71357130), (true,41362134), (true,6957244), (true,2018329),
        (false,11991338), (false,48105076), (true,430974), (false,68659901),
        (true,63337308), (false,62596974), (false,56438511), (true,34372813),
        (true,12721203), (false,13765668), (true,14695422), (false,21567214),
        (true,72901947), (true,18635959), (true,18021462), (false,4228645),
        (true,22002605), (true,83447158)] (by rfl) (by decide)
    · exact checked_ne_one (r := 121) [(true,11),(false,121)] (by rfl) (by decide)

set_option maxRecDepth 4096 in
private theorem prime_25353082741699 : Nat.Prime 25353082741699 := by
  apply lucas_nat 25353082741699 2 [2, 3, 3, 16879, 83447159]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_83447159
  · exact checked_pow [
        (true,2), (false,4), (true,32), (true,2048),
        (true,8388608), (false,19662578694266), (false,1193087719055), (false,25208523792939),
        (false,10688332956642), (true,14189167933430), (true,6513831412083), (true,22225654131826),
        (false,13978413663033), (true,8925283942479), (true,22469071700736), (true,22493910279206),
        (true,14215606351622), (true,14688147098024), (false,25018711321185), (false,4207418781361),
        (true,18302364444070), (false,3942485461368), (true,18936328152107), (true,22239662764734),
        (true,15157347978629), (true,18313249188353), (true,5114979806431), (false,18019258281853),
        (true,1491197602528), (true,19442774803112), (false,17450198924720), (true,4300361772182),
        (false,4932275311620), (false,8331667097719), (false,25217080720985), (true,1257106025410),
        (true,7033545082125), (true,22915933049334), (true,17558651084778), (false,20682322778404),
        (false,19110181578454), (false,22420369749124), (false,5404817178605), (true,25353082741698),
        (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact checked_ne_one (r := 25353082741698) [
        (true,2), (false,4), (true,32), (true,2048),
        (true,8388608), (false,19662578694266), (false,1193087719055), (false,25208523792939),
        (false,10688332956642), (true,14189167933430), (true,6513831412083), (true,22225654131826),
        (false,13978413663033), (true,8925283942479), (true,22469071700736), (true,22493910279206),
        (true,14215606351622), (true,14688147098024), (false,25018711321185), (false,4207418781361),
        (true,18302364444070), (false,3942485461368), (true,18936328152107), (true,22239662764734),
        (true,15157347978629), (true,18313249188353), (true,5114979806431), (false,18019258281853),
        (true,1491197602528), (true,19442774803112), (false,17450198924720), (true,4300361772182),
        (false,4932275311620), (false,8331667097719), (false,25217080720985), (true,1257106025410),
        (true,7033545082125), (true,22915933049334), (true,17558651084778), (false,20682322778404),
        (false,19110181578454), (false,22420369749124), (false,5404817178605), (true,25353082741698)] (by rfl) (by decide)
    · exact checked_ne_one (r := 11446870217152) [
        (true,2), (true,8), (true,128), (true,32768),
        (false,1073741824), (true,5486938911601), (false,9370442474109), (true,16083826714159),
        (true,23981283520599), (true,22749026234922), (true,10657642328061), (true,13916405828938),
        (false,21846017495259), (true,22609863191296), (false,9521412004729), (true,5053121785207),
        (false,8134428414934), (false,650717897617), (false,23262297041929), (false,2955137772923),
        (true,5537849302112), (true,1335787649769), (true,7060355748226), (true,20418650548019),
        (true,11744417967238), (true,6538983274496), (true,3617779360273), (false,2613183051527),
        (false,13984390946646), (true,9135175328419), (true,5322874819356), (false,12048414774030),
        (true,12520095873991), (true,13474087974436), (false,16157389965406), (true,18533050773675),
        (false,10618260405410), (false,14815267038679), (true,6646535289172), (false,10081788027418),
        (true,2076783126656), (true,11446870217153), (false,11446870217152)] (by rfl) (by decide)
    · exact checked_ne_one (r := 16882630707669) [
        (true,2), (false,4), (true,32), (true,2048),
        (false,4194304), (false,17592186044416), (true,9656541993019), (true,6333753218276),
        (false,22441973922789), (false,19637441534982), (false,18425946565705), (false,19485549169300),
        (true,4448603950361), (true,17634868807390), (true,13913229090710), (false,22158303463896),
        (true,16291169052389), (true,24974983573107), (true,23504397704501), (false,14325601316295),
        (false,6091172082979), (true,2572763157084), (false,11852482870597), (false,12838187753525),
        (true,5433100490485), (false,23151925059173), (true,17663022415119), (true,6019046028752),
        (true,13599259361276), (true,22159713180862), (false,16882630707669)] (by rfl) (by decide)
    · exact checked_ne_one (r := 18800649653813) [
        (true,2), (false,4), (false,16), (true,512),
        (false,262144), (true,137438953472), (false,23340945544764), (false,12743862720961),
        (false,10239584431115), (true,12007698484730), (false,14771448403575), (true,21616811526127),
        (true,20198466104549), (false,9831409114931), (false,10888961305570), (true,16694619427785),
        (true,1661096731879), (true,3109600727681), (false,18800649653813)] (by rfl) (by decide)

set_option maxRecDepth 4096 in
private theorem prime_10948139 : Nat.Prime 10948139 := by
  apply lucas_nat 10948139 2 [2, 23, 29, 29, 283]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · exact checked_pow [
        (true,2), (false,4), (true,32), (false,1024),
        (false,1048576), (true,1952290), (true,798531), (true,9544507),
        (false,10437679), (false,3703400), (false,10857279), (false,642794),
        (true,2721152), (true,7751688), (true,6028692), (false,9941197),
        (false,3142296), (false,7068906), (true,3403740), (false,4868271),
        (true,3984436), (false,9044420), (true,10948138), (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact checked_ne_one (r := 10948138) [
        (true,2), (false,4), (true,32), (false,1024),
        (false,1048576), (true,1952290), (true,798531), (true,9544507),
        (false,10437679), (false,3703400), (false,10857279), (false,642794),
        (true,2721152), (true,7751688), (true,6028692), (false,9941197),
        (false,3142296), (false,7068906), (true,3403740), (false,4868271),
        (true,3984436), (false,9044420), (true,10948138)] (by rfl) (by decide)
    · exact checked_ne_one (r := 2307381) [
        (true,2), (true,8), (true,128), (false,16384),
        (true,412101), (false,10650172), (false,5873938), (false,10932371),
        (false,7770766), (true,8359894), (true,9347881), (false,1213769),
        (true,8669791), (true,2189373), (false,7071732), (false,2437508),
        (true,10340447), (true,6728649), (false,2307381)] (by rfl) (by decide)
    · exact checked_ne_one (r := 7332951) [
        (true,2), (false,4), (true,32), (true,2048),
        (true,8388608), (false,7732585), (false,3766729), (false,6622391),
        (false,7350681), (true,4018091), (false,9871205), (true,2418921),
        (false,656386), (true,933858), (true,659821), (false,56567),
        (false,2968901), (true,9085246), (false,7332951)] (by rfl) (by decide)
    · exact checked_ne_one (r := 1301661) [
        (true,2), (false,4), (false,16), (true,512),
        (false,262144), (true,6964605), (true,7829328), (true,7903701),
        (false,6791695), (false,5708943), (false,625616), (true,9768551),
        (true,2987773), (true,6806198), (true,3298491), (false,1301661)] (by rfl) (by decide)

set_option maxRecDepth 4096 in
private theorem prime_6130957841 : Nat.Prime 6130957841 := by
  apply lucas_nat 6130957841 3 [2, 2, 2, 2, 5, 7, 10948139]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_10948139
  · exact checked_pow [
        (true,3), (false,9), (true,243), (true,177147),
        (false,726270404), (true,828300129), (true,772910430), (false,367983571),
        (true,4034452055), (false,4054861899), (true,3784383859), (true,2467478880),
        (false,2600466262), (true,3351692080), (true,4613144363), (true,5712664258),
        (false,4089693917), (true,1924331462), (true,2317400671), (true,2440927097),
        (true,5401284660), (true,1029744790), (true,654896862), (true,2809948347),
        (false,440901811), (false,4059335901), (false,243730409), (false,260283370),
        (true,3403687730), (false,2684540604), (false,2710930934), (false,6130957840),
        (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact checked_ne_one (r := 6130957840) [
        (true,3), (false,9), (true,243), (true,177147),
        (false,726270404), (true,828300129), (true,772910430), (false,367983571),
        (true,4034452055), (false,4054861899), (true,3784383859), (true,2467478880),
        (false,2600466262), (true,3351692080), (true,4613144363), (true,5712664258),
        (false,4089693917), (true,1924331462), (true,2317400671), (true,2440927097),
        (true,5401284660), (true,1029744790), (true,654896862), (true,2809948347),
        (false,440901811), (false,4059335901), (false,243730409), (false,260283370),
        (true,3403687730), (false,2684540604), (false,2710930934), (false,6130957840)] (by rfl) (by decide)
    · exact checked_ne_one (r := 3284402022) [
        (true,3), (false,9), (false,81), (true,19683),
        (false,387420489), (false,1686732968), (true,2316672882), (false,4790301694),
        (false,1850536978), (false,5651999382), (true,5949419217), (false,927753909),
        (true,1725595634), (true,1871606129), (false,916824724), (false,5536681775),
        (false,1198345592), (true,2352336125), (true,3987514058), (false,2444351044),
        (false,2362774313), (true,725970207), (false,2151557504), (true,1533042114),
        (true,3886177568), (false,302102080), (true,4421280849), (false,5746670792),
        (false,1239015376), (false,4023850157), (false,3284402022)] (by rfl) (by decide)
    · exact checked_ne_one (r := 4274928338) [
        (true,3), (true,27), (false,729), (true,1594323),
        (false,3649282155), (false,2859819028), (false,1528068459), (false,856015438),
        (true,3327918575), (true,4163032189), (false,4468081741), (true,5465084186),
        (false,4674269299), (false,4608850512), (false,2296538924), (true,2498214876),
        (true,5771282830), (false,3149691328), (true,185577504), (true,4509177394),
        (false,2823955853), (true,5658079157), (false,2244556245), (true,5682318376),
        (true,5673558763), (true,4456790589), (false,5237840714), (false,5801161892),
        (false,5518394887), (false,4274928338)] (by rfl) (by decide)
    · exact checked_ne_one (r := 5120004739) [
        (true,3), (false,9), (false,81), (false,6561),
        (true,129140163), (true,4649549550), (false,2129455313), (false,2714621024),
        (false,3444796058), (false,5120004739)] (by rfl) (by decide)

set_option maxRecDepth 4096 in
private theorem prime_220714482277 : Nat.Prime 220714482277 := by
  apply lucas_nat 220714482277 5 [2, 2, 3, 3, 6130957841]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_6130957841
  · exact checked_pow [
        (true,5), (true,125), (false,15625), (false,244140625),
        (true,183465199720), (true,62309850208), (false,25514970479), (true,116189056616),
        (true,165332116861), (false,134491729391), (false,215179107782), (false,185217494351),
        (true,134774847836), (true,78983194103), (true,107718455536), (false,186685996083),
        (false,86606280914), (true,191201430203), (true,17750429058), (false,76433753935),
        (true,191075523054), (true,126509244116), (true,1652556442), (false,127601781180),
        (true,164200940974), (true,176675832957), (true,201661408956), (false,104360209076),
        (true,76064568790), (false,468248529), (false,21789103426), (true,49794071839),
        (true,1044397934), (false,45991215342), (false,101593424569), (true,158431813191),
        (false,220714482276), (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl
    · exact checked_ne_one (r := 220714482276) [
        (true,5), (true,125), (false,15625), (false,244140625),
        (true,183465199720), (true,62309850208), (false,25514970479), (true,116189056616),
        (true,165332116861), (false,134491729391), (false,215179107782), (false,185217494351),
        (true,134774847836), (true,78983194103), (true,107718455536), (false,186685996083),
        (false,86606280914), (true,191201430203), (true,17750429058), (false,76433753935),
        (true,191075523054), (true,126509244116), (true,1652556442), (false,127601781180),
        (true,164200940974), (true,176675832957), (true,201661408956), (false,104360209076),
        (true,76064568790), (false,468248529), (false,21789103426), (true,49794071839),
        (true,1044397934), (false,45991215342), (false,101593424569), (true,158431813191),
        (false,220714482276)] (by rfl) (by decide)
    · exact checked_ne_one (r := 166694823829) [
        (true,5), (false,25), (false,625), (false,390625),
        (true,100796006294), (false,64797450946), (false,200062316099), (true,28556978327),
        (false,66394511660), (false,117535785057), (false,206301494703), (false,205464521956),
        (true,59470743848), (false,112419208801), (false,110980260645), (true,192393150226),
        (true,156526489647), (false,176047690511), (false,183378975606), (true,136155692651),
        (true,182821609262), (true,92088836846), (true,156767093250), (true,158591364305),
        (false,138223566359), (true,176553591072), (false,5210507759), (false,99469427401),
        (false,217461164561), (true,20935444226), (true,65329629747), (false,147108965367),
        (false,27281593201), (true,199736789786), (true,170377450433), (false,166694823830),
        (false,166694823829)] (by rfl) (by decide)
    · exact checked_ne_one (r := 74934897711) [
        (true,5), (false,25), (false,625), (true,1953125),
        (false,62551066916), (false,74934897711)] (by rfl) (by decide)

set_option maxRecDepth 4096 in
private theorem prime_9243081088796207 : Nat.Prime 9243081088796207 := by
  apply lucas_nat 9243081088796207 5 [2, 20939, 220714482277]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_220714482277
  · exact checked_pow [
        (true,5), (false,25), (false,625), (false,390625),
        (false,152587890625), (false,1908979803751421), (true,8733361854372260), (true,2297903807823519),
        (false,1767017410257153), (true,5857626917776061), (false,7573347424531280), (true,2642083192631494),
        (true,7210883824873785), (false,7977914990330791), (true,2974835909303874), (false,5061090979768600),
        (false,6543598476626481), (false,4711644459931182), (true,5486313720984679), (false,791414052692543),
        (false,2350822753383487), (false,4916294513891618), (true,6363335317912940), (false,5782667738450885),
        (false,8082825976575155), (false,1915665606575036), (false,352840323977008), (true,5655528421172546),
        (false,7881169668178785), (false,8784023200110256), (true,7246616346268785), (true,5211174463752752),
        (true,15429539393432), (false,2672880157505469), (true,1923104704864369), (true,1958137595439818),
        (false,7098818469739337), (true,7845903571972963), (true,1147691064188706), (false,4479851567313117),
        (false,5407441014808977), (false,5717085515532604), (false,372588724614146), (true,2570943598446291),
        (true,1113465796109391), (false,7501827147331191), (false,692452664702233), (false,8636044180825997),
        (true,604285994796704), (false,504127266309177), (true,2160296988020153), (true,3813546513681460),
        (true,9243081088796206), (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl
    · exact checked_ne_one (r := 9243081088796206) [
        (true,5), (false,25), (false,625), (false,390625),
        (false,152587890625), (false,1908979803751421), (true,8733361854372260), (true,2297903807823519),
        (false,1767017410257153), (true,5857626917776061), (false,7573347424531280), (true,2642083192631494),
        (true,7210883824873785), (false,7977914990330791), (true,2974835909303874), (false,5061090979768600),
        (false,6543598476626481), (false,4711644459931182), (true,5486313720984679), (false,791414052692543),
        (false,2350822753383487), (false,4916294513891618), (true,6363335317912940), (false,5782667738450885),
        (false,8082825976575155), (false,1915665606575036), (false,352840323977008), (true,5655528421172546),
        (false,7881169668178785), (false,8784023200110256), (true,7246616346268785), (true,5211174463752752),
        (true,15429539393432), (false,2672880157505469), (true,1923104704864369), (true,1958137595439818),
        (false,7098818469739337), (true,7845903571972963), (true,1147691064188706), (false,4479851567313117),
        (false,5407441014808977), (false,5717085515532604), (false,372588724614146), (true,2570943598446291),
        (true,1113465796109391), (false,7501827147331191), (false,692452664702233), (false,8636044180825997),
        (true,604285994796704), (false,504127266309177), (true,2160296988020153), (true,3813546513681460),
        (true,9243081088796206)] (by rfl) (by decide)
    · exact checked_ne_one (r := 3274814531707971) [
        (true,5), (true,125), (false,15625), (false,244140625),
        (true,2244629035474501), (true,3288836224466746), (false,6744043339623319), (true,7205778505676880),
        (true,5845010070518585), (false,5135827574449744), (false,582242032145157), (false,2116014684782142),
        (true,5145825031244776), (true,8881493376498858), (true,1789386343215034), (false,8506832089874066),
        (false,1373686138362183), (true,664110340733072), (true,3484314389179734), (false,6311934001277303),
        (true,2995550809640288), (true,3441249971930639), (true,4485490030724346), (false,8541782631835705),
        (true,8313473954445319), (true,2001853375923075), (true,9013945800143030), (false,8958735163984791),
        (true,7514551023685647), (false,9056530981060693), (false,275313289143245), (true,6000061336436625),
        (true,720903451931699), (false,3719523613267251), (false,3677429767370513), (true,6207957820079026),
        (false,3284953583039067), (true,631288429680692), (false,3274814531707971)] (by rfl) (by decide)
    · exact checked_ne_one (r := 8281156340241577) [
        (true,5), (false,25), (true,3125), (false,9765625),
        (false,95367431640625), (false,425920676032193), (true,6014947352354144), (true,2844772659777323),
        (true,2082546467429479), (false,7357796113668678), (false,6026499446998880), (true,40354611613886),
        (false,4395609754618895), (true,1625090382115821), (true,554284162164901), (false,8281156340241577)] (by rfl) (by decide)

set_option maxRecDepth 4096 in
private theorem prime_1057372046781162536274034354686893329625329 : Nat.Prime 1057372046781162536274034354686893329625329 := by
  apply lucas_nat 1057372046781162536274034354686893329625329 11 [2, 2, 2, 2, 3, 8861, 10608557, 25353082741699, 9243081088796207]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_10608557
    · exact prime_25353082741699
    · exact prime_9243081088796207
  · exact checked_pow [
        (true,11), (true,1331), (false,1771561), (false,3138428376721),
        (false,9849732675807611094711841), (false,852800390538471220059221606516629296067667), (true,456113944659357520445787095962623144741958), (false,786828401976051255551026207926018619304957),
        (false,677495505350241792399288965056883347580917), (false,738252723611436670205446054525103950333994), (true,767507712888345648016581820603147879022706), (true,575375280910056045069995704246626811230833),
        (false,416730200168320224703976458661790648635021), (true,243104559007909910808497941894993365029663), (false,419973027205662205458297116776721200626671), (true,967217371198927107758503162048295489363469),
        (false,70754924463448956334446952202375704811071), (true,183822549498239958415749246644767480700176), (true,258898248802159113797523831455097407083552), (false,118425676687177338505690272743204415287483),
        (false,7939371745549937664675612118961468753424), (true,5449301715718087613487893897937423840315), (false,42475632931669661498080319174076937462545), (true,806453753886032386499739796521147518621465),
        (false,1010208118444609819640048829765786797249432), (false,150388516784923258757967861938287270655660), (false,150481091292157951694267751696510886111174), (false,491876866218847089989191831262631192094549),
        (true,514143216814425022582973658368259794373575), (false,1045861061340382349465344580914192105300833), (true,539849204576834978757942329963823963747324), (true,492458996653192738006400359012827994905208),
        (true,54404905231390337573736976191674180247513), (false,483886146551607296312213069749031204201287), (false,307450273407383729822267255242549796897879), (true,1033245291576268530132020407789958890671894),
        (true,349404092541825893009647054151829155628645), (false,643366073619229937812590130303915396263005), (true,52990906050402469414265871817704763855748), (true,917871022040250430141857525965640915035607),
        (false,236201522737569721962380164299733989070131), (false,1036598688018743105975215630112671065119173), (true,181002948602835754417838362199367170427093), (false,123657195248576745935572536451938897114432),
        (true,931063755456450114960447491860477335164686), (true,562869825036798074185392605329956726081040), (true,895353057755297123686078322502545695698055), (false,375249694444899886210985416725085543408853),
        (true,359540958818745105912640267898155198335023), (false,18378060286652761120511643828842340139322), (false,696703830336362528503485704912262624478262), (true,839304958843451632361017903047237260574721),
        (false,940863811302334911827859511519444538773997), (false,714664511246610078480275762617129619694198), (true,737173688824734497867991144668166458056829), (false,234435600401614459430149948747124248104212),
        (false,933230550175174387625803269181295805646837), (true,601476511070018482502836375096647341395849), (false,803091661554496273624109057613370407077403), (true,188863443318141404848695112168778655469308),
        (false,493227513143459789791736650708877600414951), (true,792957075711138977572562017850334721580119), (false,903232908346449974706319206609106509651824), (true,265862262667210662253880846042285348109397),
        (false,417846655510486618550260485781508935390870), (true,252773363584839665073519884984193022756053), (false,985147355850233052022915576667129998540217), (true,964536839668230889086167846328131889674731),
        (false,156818292777560341112838894897461959981122), (false,854412805835810571453786731817970445627278), (false,99147888441917954481141322013131200852423), (false,540525742700902171523497146341935354091117),
        (false,432433573520800782194688107085634669673931), (false,292803338911656542692611228173009495952241), (false,266634839883098306068885662999591753302508), (false,401234436176626198422633502903223539675355),
        (false,229913558028291229634744928742714552768351), (true,736609051911296760059302443796277925410766), (false,797590462231714804954115194007273835208125), (true,934675811608920619419832459324459020159473),
        (true,635806585511980088761862620930473601907), (false,654087408388329090252286623958746560542342), (true,145350808535046803199880913840146875650800), (false,397338015928762511580866573291657213146815),
        (false,876404950334102433089170956119315665306218), (true,657563659857814612360218494326422947152519), (false,377917557936264745093282697931239150085803), (true,83362976446210786993304571707002034843775),
        (false,353129384431395003078270496469421972511390), (true,235852461789328915914396859855106549472308), (false,192039935993230562258486969713266019830227), (false,1029737061567154561878867046453855947438776),
        (false,776316310686280952084589132856433229687479), (false,374473290679119158241735228585489824091940), (false,483064556420195694830106249122726505739044), (false,2905739022814612852205837624957768690033),
        (true,869798560493004064180908944962416190847709), (true,517014603745525292767251405251154145571531), (false,547188904373346180702220862074043808659007), (false,575762100289322822661342892627457398790417),
        (true,102610145795228386799836553157537878961094), (true,539332015872207783074374025464257795772953), (false,908195186114450642867514628797941768494112), (false,644793903051466068152635415119375814974861),
        (false,525784874195057688465697653273332206058801), (false,83922089533121337148869502689501758234701), (true,116096295474432018667762039788927717152353), (true,186272268123989626634306462655740613310248),
        (false,924125681675397985534037618841194435569099), (true,142999632056809778826392525636481616159740), (false,174405817631249631240122794472553607293018), (true,1043647021407948977403747791776790085571095),
        (false,962268501442655995461664377182206983565802), (true,673849395741605055930483458124056756065262), (false,5867460292385043577331703608435706980278), (true,93466377979839805075711952057133603484600),
        (true,891935235452987681982454446579439849466324), (true,1040148794578297626005638171166356279178947), (true,546177694408781131046288674207564161168360), (false,263482108859447147760128487788887004385594),
        (true,924116612506656941989320799900957374154622), (true,533990321226434707660579165821671023418675), (true,635982107350253617807062788232869516929630), (false,819626591557738978160320551410837050123240),
        (false,78467935177322254339643358604490121982278), (false,71547844474055076151054121340948216412299), (true,461914789782178449216981120996575193550223), (true,592209961260825419148741383733156939515103),
        (false,686149519622812910974851760558760683232482), (false,275017728151331636200151026434836165794118), (false,598710995843568208118390979803862484028884), (false,1004688752233512109812291068414432670493795),
        (true,788304972135490634714110293714817593312380), (true,604869625523607806598670255575490954466136), (true,786052735627248672126008751370706025785526), (true,745434289341219342206918035271832640135577),
        (false,428224696043133201757451711857122629471868), (false,838774473247076114748862975242793348779181), (false,1057372046781162536274034354686893329625328), (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked_ne_one (r := 1057372046781162536274034354686893329625328) [
        (true,11), (true,1331), (false,1771561), (false,3138428376721),
        (false,9849732675807611094711841), (false,852800390538471220059221606516629296067667), (true,456113944659357520445787095962623144741958), (false,786828401976051255551026207926018619304957),
        (false,677495505350241792399288965056883347580917), (false,738252723611436670205446054525103950333994), (true,767507712888345648016581820603147879022706), (true,575375280910056045069995704246626811230833),
        (false,416730200168320224703976458661790648635021), (true,243104559007909910808497941894993365029663), (false,419973027205662205458297116776721200626671), (true,967217371198927107758503162048295489363469),
        (false,70754924463448956334446952202375704811071), (true,183822549498239958415749246644767480700176), (true,258898248802159113797523831455097407083552), (false,118425676687177338505690272743204415287483),
        (false,7939371745549937664675612118961468753424), (true,5449301715718087613487893897937423840315), (false,42475632931669661498080319174076937462545), (true,806453753886032386499739796521147518621465),
        (false,1010208118444609819640048829765786797249432), (false,150388516784923258757967861938287270655660), (false,150481091292157951694267751696510886111174), (false,491876866218847089989191831262631192094549),
        (true,514143216814425022582973658368259794373575), (false,1045861061340382349465344580914192105300833), (true,539849204576834978757942329963823963747324), (true,492458996653192738006400359012827994905208),
        (true,54404905231390337573736976191674180247513), (false,483886146551607296312213069749031204201287), (false,307450273407383729822267255242549796897879), (true,1033245291576268530132020407789958890671894),
        (true,349404092541825893009647054151829155628645), (false,643366073619229937812590130303915396263005), (true,52990906050402469414265871817704763855748), (true,917871022040250430141857525965640915035607),
        (false,236201522737569721962380164299733989070131), (false,1036598688018743105975215630112671065119173), (true,181002948602835754417838362199367170427093), (false,123657195248576745935572536451938897114432),
        (true,931063755456450114960447491860477335164686), (true,562869825036798074185392605329956726081040), (true,895353057755297123686078322502545695698055), (false,375249694444899886210985416725085543408853),
        (true,359540958818745105912640267898155198335023), (false,18378060286652761120511643828842340139322), (false,696703830336362528503485704912262624478262), (true,839304958843451632361017903047237260574721),
        (false,940863811302334911827859511519444538773997), (false,714664511246610078480275762617129619694198), (true,737173688824734497867991144668166458056829), (false,234435600401614459430149948747124248104212),
        (false,933230550175174387625803269181295805646837), (true,601476511070018482502836375096647341395849), (false,803091661554496273624109057613370407077403), (true,188863443318141404848695112168778655469308),
        (false,493227513143459789791736650708877600414951), (true,792957075711138977572562017850334721580119), (false,903232908346449974706319206609106509651824), (true,265862262667210662253880846042285348109397),
        (false,417846655510486618550260485781508935390870), (true,252773363584839665073519884984193022756053), (false,985147355850233052022915576667129998540217), (true,964536839668230889086167846328131889674731),
        (false,156818292777560341112838894897461959981122), (false,854412805835810571453786731817970445627278), (false,99147888441917954481141322013131200852423), (false,540525742700902171523497146341935354091117),
        (false,432433573520800782194688107085634669673931), (false,292803338911656542692611228173009495952241), (false,266634839883098306068885662999591753302508), (false,401234436176626198422633502903223539675355),
        (false,229913558028291229634744928742714552768351), (true,736609051911296760059302443796277925410766), (false,797590462231714804954115194007273835208125), (true,934675811608920619419832459324459020159473),
        (true,635806585511980088761862620930473601907), (false,654087408388329090252286623958746560542342), (true,145350808535046803199880913840146875650800), (false,397338015928762511580866573291657213146815),
        (false,876404950334102433089170956119315665306218), (true,657563659857814612360218494326422947152519), (false,377917557936264745093282697931239150085803), (true,83362976446210786993304571707002034843775),
        (false,353129384431395003078270496469421972511390), (true,235852461789328915914396859855106549472308), (false,192039935993230562258486969713266019830227), (false,1029737061567154561878867046453855947438776),
        (false,776316310686280952084589132856433229687479), (false,374473290679119158241735228585489824091940), (false,483064556420195694830106249122726505739044), (false,2905739022814612852205837624957768690033),
        (true,869798560493004064180908944962416190847709), (true,517014603745525292767251405251154145571531), (false,547188904373346180702220862074043808659007), (false,575762100289322822661342892627457398790417),
        (true,102610145795228386799836553157537878961094), (true,539332015872207783074374025464257795772953), (false,908195186114450642867514628797941768494112), (false,644793903051466068152635415119375814974861),
        (false,525784874195057688465697653273332206058801), (false,83922089533121337148869502689501758234701), (true,116096295474432018667762039788927717152353), (true,186272268123989626634306462655740613310248),
        (false,924125681675397985534037618841194435569099), (true,142999632056809778826392525636481616159740), (false,174405817631249631240122794472553607293018), (true,1043647021407948977403747791776790085571095),
        (false,962268501442655995461664377182206983565802), (true,673849395741605055930483458124056756065262), (false,5867460292385043577331703608435706980278), (true,93466377979839805075711952057133603484600),
        (true,891935235452987681982454446579439849466324), (true,1040148794578297626005638171166356279178947), (true,546177694408781131046288674207564161168360), (false,263482108859447147760128487788887004385594),
        (true,924116612506656941989320799900957374154622), (true,533990321226434707660579165821671023418675), (true,635982107350253617807062788232869516929630), (false,819626591557738978160320551410837050123240),
        (false,78467935177322254339643358604490121982278), (false,71547844474055076151054121340948216412299), (true,461914789782178449216981120996575193550223), (true,592209961260825419148741383733156939515103),
        (false,686149519622812910974851760558760683232482), (false,275017728151331636200151026434836165794118), (false,598710995843568208118390979803862484028884), (false,1004688752233512109812291068414432670493795),
        (true,788304972135490634714110293714817593312380), (true,604869625523607806598670255575490954466136), (true,786052735627248672126008751370706025785526), (true,745434289341219342206918035271832640135577),
        (false,428224696043133201757451711857122629471868), (false,838774473247076114748862975242793348779181), (false,1057372046781162536274034354686893329625328)] (by rfl) (by decide)
    · exact checked_ne_one (r := 160474962978667992703038656428413028193196) [
        (true,11), (false,121), (false,14641), (false,214358881),
        (false,45949729863572161), (false,2111377674535255285545615254209921), (false,575907998595623275558061552938416784349191), (true,652660676605240926200949982713908354984004),
        (false,798898914526390220920410766333440623132195), (true,999895154287395284702500034486124929001038), (true,511761180125303364883213083182711406073936), (true,330845761431299830293972399403622460476647),
        (true,378508146582183986551732360412199917634625), (false,236138601902530809486426287852512302286302), (false,279907106822320225655273122013253643345732), (false,206587620918299888795058775286979210245693),
        (true,519940396353487422884965679279226613096702), (true,720656135833095618612671590304770809707636), (true,509232429131893788961312753503395010090834), (false,353802484182115766150941705621941703332932),
        (true,568015379025494972591267484377662651770437), (true,426371122795957273300575507192576824271688), (true,87844881661978353145553648126143402737485), (false,224977957292146024176253964954537532424467),
        (false,996801507176418529627459442672137435373142), (false,265706515776341415893618093288960918205534), (false,1001744583021808713091860678551804650129358), (false,59461944929192801882837717596888331340807),
        (false,19548327299900732379011963771715526526681), (true,365923583377178916575652663309455460971294), (true,793844993825083999008192351930903517485172), (true,758974704420905746145620473625239290475705),
        (true,921967845812023602722167852590313998604331), (false,157388363879186811722519451090553450327690), (true,886318176730854979678648826395380001405808), (true,844696101668747245326965941881811513240410),
        (true,91857418515770533798684168672341175417293), (true,686553875816490389787325953885541047801007), (false,692460589965090881417573733747213493836523), (false,1030553857905247144018584721186581764914656),
        (true,663503747634041177346259254588204946788224), (true,229990081991766292009807983024037406655041), (false,761312818436132373108667656626722558613540), (false,680228135523232791929503752484207255053677),
        (true,943534500604579829386315940005046022649424), (false,44841698929538677929689940999093900837239), (false,542022328539683090527861775825280891647537), (true,1000412817870680181828173732733992665278947),
        (true,630796325917428614128995922001201336572416), (false,61417290999383309899599891236657263086202), (true,446056309386749956448188409111012005797942), (true,818639285239012297062338178700592627632750),
        (false,921006979634559482585654111224569726087049), (true,173891253775043579030794164913506693502888), (true,877476584440667866842291960836882163949939), (false,609467963009536635962173783942811574025083),
        (true,514368381769118924669033111371234201836393), (true,1027265093003544807087267240815690826774832), (true,988918996126768573890238049187075647989501), (false,103009446585453434568093069715693412591030),
        (false,718321942172859942370789039624837050792026), (false,821422531842718492359401704499131665093966), (true,170459095418207441571933189274214497625202), (true,89662293699185077580509798451716154159865),
        (true,641233428500793443841755216288585363584192), (false,831203311693291568826596017890201848343688), (false,24138383878025930876655359704457932372115), (false,309644712698977200301111183340893582458372),
        (true,823820314774477650801103761933742152406222), (false,464754756345853037009158544977966567468520), (true,575244895795367300649110900169770759585010), (false,787323802541141159624820970082473451270453),
        (true,1042825050597555369073923681425140319875041), (false,1013345153915408412940435906915142729573645), (true,378482616441071957309284883070149523229995), (false,626540144259332274731144242162591398980983),
        (true,219981133990972972591816252914405078361087), (true,649070576114047798913513017857877326507631), (true,859394034692641833666389654852227466724171), (false,981701868643821875531797315514102964307136),
        (false,818301377494474042410801839039553536939818), (true,887713804460336763355028952867771803117471), (true,462871405713691079391673236080536134570714), (false,251205550409837093101769024575952571587286),
        (true,498088030874944979107148929280105107501893), (true,386304191152007106592285651831564133860473), (true,726616285789153077962602140588466826233434), (false,497007367826883151327474374209115817557727),
        (false,1002532595404149686650785239650723343276905), (false,977097895889897247205504418738587034465491), (true,581045454247751083711311157124892592364654), (false,211327019364374970003010051937035176061793),
        (true,195991907349306293858903425954716477807580), (false,416010848988239902846612759127484319100145), (true,82387292902238324563203156233267177370458), (true,568375825194670502397858164595788065405408),
        (false,348330370109509419321744451515078154245006), (false,525054998807753933288218595660331197511998), (true,156146852669377658185798933435026871382199), (true,712652156542434764975069997868419708320196),
        (false,596884700813022731441182467132905412414516), (false,102430395369600814638145665838627055067554), (true,9120184021550269907853918130812081301485), (false,158264720010474259093093831849019590582955),
        (true,465193646510515608212886231091410829645623), (true,569895365733130421313914843287987311932021), (false,32008822222090672941700749963409578104783), (false,925850777757213118193969601153144397861855),
        (true,191490880575494593405536381086920857287441), (true,161176834558794694667757672678132182012065), (true,56154059353145354003269545274021418220263), (false,299415520291481784963115262457976695080628),
        (false,859229830495431856899157732775137909711091), (false,696357869749337092816005686254006873408859), (true,418445508984601310880376111449528638740372), (true,736993948502091223396798248136650841383095),
        (true,194267440753438878783192574341275475250640), (true,205729200974299082945608590080606959895886), (true,366567176792169954380532270376066919052523), (true,317977686012727561121569188901958800689),
        (false,378556394668520740401540453272722387936818), (true,94214830048025251238722661587890125829231), (false,926244008991718160126884701860899426532509), (false,108646466515250576685867478034770650376647),
        (false,583693492246309985609891285977179189103483), (false,976973811793320811714728874231868938789677), (true,786960710155988244044038381594833226667201), (false,88571649579897954630106803831420992424595),
        (false,79156816665893639298028762521814752184541), (false,400287134868361795272341445450303149072838), (false,578271034669427973847766140643417087477537), (false,142840747397367696971822749288292707006389),
        (true,547207208864058534897799110263300828116083), (false,339860413259515605568682720518925129818434), (true,719159094432740751300020118005410555561119), (false,972944476471809609079641600575787548398342),
        (false,284516556880641956833289158934800289049134), (false,160474962978667992703038656428413028193197), (false,160474962978667992703038656428413028193196)] (by rfl) (by decide)
    · exact checked_ne_one (r := 15232208216323023451556138488548192984933) [
        (true,11), (false,121), (true,161051), (true,285311670611),
        (false,81402749386839761113321), (false,914362605876651607161350601184521971337527), (true,273517415439988253639415254609373462655970), (true,117320393949612374743368592228215695652516),
        (true,926810175287958602491457851206587553586960), (false,335503133823850862087062621828385423146288), (false,595984389480937223094386251340882330111286), (false,1010021674752496559077417599899165206926483),
        (true,519248151074907901254156398627972673752195), (false,329139672446166575902376099558173396413390), (true,771782022100908233145463571005870565737356), (true,1019531562631387993081778701707302547941841),
        (true,215689536579525270510969567226134638748076), (true,869817884943361863008645238676121389673326), (false,673485677141677645348577126473382662773083), (false,375674114308617837849412835039864944295881),
        (false,263158495501970861307844103194195761028728), (false,928710473150583758380701741093964560029667), (true,1012347111789743443782335784838233713201096), (true,779276300344702038164420750274666628796349),
        (false,621235853914591660320718139741635381382169), (false,586359761589860952691314538188544581349154), (true,51869984085356775621508006034419514684192), (false,490508818022165860119888658667429542124657),
        (false,741270569249425867372521770848338470952038), (false,383613757760391427974193607789787614081265), (true,764945682916826351102358240945456945909061), (true,518877839489545607370365551148708605878217),
        (true,669783272803252471903229184404793540754861), (true,770115992423252868441235427849605866607415), (true,891080823170869846712497968904025447097994), (true,733440507996108658452390725700679601184046),
        (false,926093622691533947242077684094291444016421), (false,23349113126726254184938115120025916028739), (true,2433865424130630878275686943800490429423), (true,812907647611347308363350910301374841906229),
        (true,705315235727076070775522124929712428917646), (false,427110118106124430029593273129953444366066), (false,997875247709858499269393028578508362707006), (true,123131096582667296370782027055350715803318),
        (false,266124197444149356343994327296273858652395), (false,120937852971253916683232051982379837627814), (true,992580980489812980431539036710412411075736), (false,334169834046339159459288705459455942640306),
        (false,1023996321007156778101106744520072757310716), (true,640592712684479603436285760555306947438621), (true,628937040347614990575833583029778132701314), (false,536018116605620889095915126539504751369412),
        (false,835142661628181017015817818977665085595611), (true,920918373536330972642963496856980879376401), (false,925515968344627288378376007511130128288314), (true,226792251412269483091013849210496084197382),
        (true,466059455097103496514852939030904169794600), (false,35737841726841768154981711967312502472134), (true,681154507910671761512586299218760184505064), (true,792055708913332489562388276260862072263162),
        (false,598542694185903593011882443017967068482272), (true,889138042777740803452084491151934500766800), (true,390810295110225704654382671744894872654456), (false,93846781706070988039347779601874781976900),
        (true,609564306343730977748871730599628048117031), (true,652726417438476901188289266892039958936183), (false,599760313635255082700286012988968382032179), (true,87147885684392582310071771805122370227814),
        (true,1008035046192492324570281024037519984123496), (false,876283059736709124914516424606953558413166), (false,689961392078774132670768541798600022499112), (true,689284276993865430413792942312256155980624),
        (false,594062747298708519574866214548330109345109), (true,304232807885071551644451586680976890434769), (false,839866238951145404635532000512742389281577), (true,275201343876581427516546990619836381507048),
        (false,657962376779253139332668682769754550331232), (true,354262295016596570337363791767616477195605), (false,179116086778902961739656270851400941035608), (true,827960247456109190607513791046736583712973),
        (true,206866907787359913124935151517675234762199), (true,549927440348828706006677974088160547387610), (true,455652221499665835314997570651942926550853), (true,154721697620171155002054844491014186792803),
        (false,723655282104682834895663726659057049506128), (true,961811975882477052927845778889071608140192), (true,548469571039164205057007166835783210512393), (true,33920900244316480962683689079792931625030),
        (true,1030694740461367817345537976189932037060833), (true,825168304857882045498395209098775093240545), (true,245822532716003973626610726595109940406799), (true,124625436158017595407140685835897500057027),
        (true,352086628842133584562749600320668186092242), (false,325970462895654548436989204704625905287169), (false,726132892198344625160855479572313194544312), (false,473600853281654404691225200178761049208642),
        (true,98562537440924527689953594137495221515389), (false,840393658210287578872857693749414222762022), (true,477596452722392703563361438624418290613179), (false,131910509145013118782524655854007004604975),
        (false,555237800360071305237954808998572020605827), (true,185272236971549981277728862282813223319385), (false,960212077725030827301064123623036215986190), (true,170318858365512633376423990825778771472743),
        (true,736600577671498051810482653592015479863537), (true,259576916730874077750026478461768491420114), (true,773681034052234331914279928992741283185479), (false,472671311119974333708157952694157595881691),
        (true,129845010278544141867421798749165728163035), (false,649198446993076298959695181119401754624105), (false,419011148065983830937735807450447793642959), (false,245012418074209477975090321954877265499919),
        (true,763643205503681073962467279688331421969371), (true,298623359231276336815633058654469953196226), (false,667219799298330119986509867604099035388455), (true,140239034328938781199461419809424979981741),
        (false,227758458832301546679637299118853906278460), (false,890755795801282807692720512574005517798404), (true,53410299183412092006779816320810799653087), (true,742984002436272908821029200882438759865637),
        (false,32262938101714479009423542765407310539437), (true,600673079339484894768380030057708804415237), (true,719832928789197591725024580786344535858803), (false,717084556270740783782400139526540800689797),
        (false,777950709586705010130093424375528692788810), (false,884648383721170174813425720742124241589561), (false,15232208216323023451556138488548192984933)] (by rfl) (by decide)
    · exact checked_ne_one (r := 851240748266619279167998037388979638769636) [
        (true,11), (false,121), (false,14641), (true,2357947691),
        (true,61159090448414546291), (false,3740434344477351388916475705363381856681), (false,736617961447235252523779555454913168882619), (true,630704609403117290925138501858736184714847),
        (true,590593624966746625822012460316804026456914), (false,58156108338297888587387532187978429511326), (false,37986550376448320555018132066695660987399), (true,699902641145615016698246066787956325205822),
        (false,366914468312472176440336042660405601979941), (false,212390987374169963183999359423194048348048), (false,736107948542701972375522043050319020060982), (true,400981702830913129282638533915523917134113),
        (true,800497878461724954583336336639159336458944), (false,691094319036954131367204725957188014020300), (false,346191488072839204463035669975321206729639), (false,796904482963374892991909772711961994237810),
        (false,85000470210412700196294990819163363042672), (true,110162770171746637886461400985696866007395), (false,182617610513372512085639503468067026756012), (true,12818331795094040752022587685500579218666),
        (true,766073525748359766424686492885072380809551), (false,341106933462153910684223292521602225504382), (false,292148920488066274736678889156871268732587), (false,499264167573602283829272555200392604770266),
        (true,1042435854599663532108934836395226058780973), (false,939361924829196889052874318104109532309122), (false,26959093077220996598789751344929299023114), (false,309484028729594535932102577860173309222557),
        (true,239106538772856781987186809940553400687364), (true,1004701977429070902285554205079991845119261), (true,152594038647955700038330736307320452975043), (true,572084039134155573505381379900531842652013),
        (true,1024686200568206132258911899946945970312920), (false,198527936732878021758195393061942849067303), (false,711951956926017834597155899576995407991959), (false,258976668568383097938569054901242505986076),
        (false,700553789563795562986787975613308088311964), (false,1016690843847662230130377308161509322067896), (false,558594943238203763524890366601476699547848), (true,326367385527569673829287118888158461717321),
        (true,1029880609397218397871653124052116885277852), (false,521329913437689296867424171055184276440421), (true,1044965906276712066519648784436761488672317), (true,789936545148463846663807158754726101172706),
        (true,569885735717828145266189534791660548005993), (true,314237288397024749757349240257832650087685), (true,151673368566021830634342900174403166288890), (true,943003169361702070729054983363053054122028),
        (true,9029633413125999888596218342017758473370), (false,749684285080239828051544028014982306706135), (true,529641601155270355442036848304178275035807), (true,723806160778141287943715009085206083477249),
        (false,953737955954126821513458013773269387399398), (true,915909973901850306830965528252402881327272), (true,515601479114018741982310984214403051759344), (false,615381969700552231286242009994313362383971),
        (true,515136791474755611414645093701570403654404), (true,176358183584809002156435835279958762759922), (false,101607777428040734865819046085898640231164), (true,1048109281944041206979094509311011194829661),
        (false,617509041581738323804799190948891878209140), (true,970172363303882350109671976464147832904418), (false,580896338020873939958752703701094746892084), (false,115679025464494071974318997042586442635547),
        (true,787251994808727409272728621418070799999480), (false,964276779306087976369724173751239217889172), (false,259863108074658546944609994673344238875587), (false,509369317354642627775066498845516528034950),
        (true,190384227679677098772783925645872723769706), (true,495413359824705097808497069624995916350781), (true,954331424865621448738562063449085845584212), (true,481924299971539138226105011147285857614118),
        (true,730875309489234423894315605768634555838662), (true,1015569351047474915912015275159725078595868), (false,185697816419745601625322816510408737548731), (true,65809300269281750220175451504963272952466),
        (false,682981419807301508330777300351832370941896), (true,495607469340498400874537377480152009028228), (true,240161998703998670852051054366162937559108), (true,847764690192595146291009213140819889929113),
        (false,827483774143453748463111841497456767576567), (false,184895698937376063355234571990671364682894), (false,165711171822770274339048298439674171543773), (false,342463748897719965538173197887573823892068),
        (false,405482540244477371306141999293244799063093), (false,605815255917061532206444127665240071377723), (true,19817389918736538754420794692518289426939), (false,922616709162358635418581193597151361369993),
        (false,73335026506211236804755797011350175646713), (true,398102933665274499127807886643277688067815), (true,511815113204025916195687600568779007666771), (false,375090114493210527015664446991693435206835),
        (true,874807044629128672981870526722932558174418), (true,618423741075673314530317132670409396125802), (false,805352510993163267402668402391409125189732), (true,651146548823257179787363485919147217171077),
        (true,95810397810904416293739158637777687894839), (false,935759758005143695887785326050909995734721), (true,846757662430787395820317949702629243103279), (false,431941625976949168338965101892499353796519),
        (true,648444740523304505805203088714486569589776), (false,932444937806927476533284102117403437006298), (false,442554098390251653996702319449421787649921), (true,570785015469856546285804848540827253028797),
        (false,151749779346698271323249127393666786225346), (true,131608842870236880381664874393601953095498), (false,836222475691248441751207508221188275784954), (true,715826377611684211402559650437160309161716),
        (true,499237004434024531433123071230107099827992), (false,243079682426018680465221913438866363711835), (false,225438118343431372204220523786381988078510), (false,617883953446947167240508716346266893089635),
        (false,851240748266619279167998037388979638769636)] (by rfl) (by decide)
    · exact checked_ne_one (r := 548463805533731029726519354001654982196398) [
        (true,11), (false,121), (false,14641), (false,214358881),
        (false,45949729863572161), (true,23225154419887808141001767796309131), (true,996184261212903505379054167721969320035025), (false,414201528850999659988535342962367134122972),
        (true,365782540312379418777204234703465399460794), (true,505230848241842635600729700879525029572670), (false,435988841404342540348727466915274708440687), (false,194803221435006735096002969376620252818809),
        (false,529760326319566126567638085541190714159620), (false,803101727092510844757266995740247409602966), (true,46134997112314188130155440954971934623790), (false,1000399787024847497146802099759592305682849),
        (false,374221324613757267627595590231263780716301), (true,734318919894287486397136535347738416951086), (false,888753176500376838971686004204307636390377), (false,536097039936576330506505981905581065142270),
        (false,526470170288757684750450292022371808714575), (true,417025506423667357721619226130390730954603), (true,146384870599355996860088817815153383358629), (false,499489257287666035805333408375808390318292),
        (true,117598850197922880189865899159232871988467), (true,862706874531899308462127851822593246008646), (false,464692529702674263806716801531319060233897), (false,628032501749594750435563104713234561186678),
        (false,97007981747948713448029731622576369807427), (true,547674013010730004980016855011321774203711), (false,800512059267937632198144691872328882786319), (true,305642436353867996370474469319564540589451),
        (true,504826277082077429976033000681904100358346), (false,898498065630945945310803489094878126205935), (false,416819009437294911246735996724553667111225), (true,94016694391396147145157780221869882170878),
        (true,595720857977336363010903012301228569231570), (false,825404480245147309363266418802438282805854), (true,583600805707039076247459345539048777806902), (true,503543450983048309691695532031472826434335),
        (true,534669043761860955214938915628432623483416), (false,622144155347561827623760510757001514051079), (true,863371832327336163675804296892954899479633), (true,308114592524250815360183654137264081656343),
        (false,153965903550976123511061640586121902387914), (true,13979922827863963717742850175330418196663), (false,805189219690446401150355115949518130025534), (true,517315328265531257834130910699691350825432),
        (false,1034401503493626020871287098871146604714288), (true,654079622619755566151835404569495716408655), (false,114851764794478819615069268077891943632690), (false,624563438107806487740400876115621350611434),
        (false,1026070612514049996742929367639149532259386), (true,429014693951663806744799641724038946557056), (false,316442608672020433392774341649966633729097), (true,579541971365765420283325617566295098837206),
        (true,568928805768696483548119118622780674470952), (false,936367827808113486922792440875659648563332), (false,463552252635775098172361699743204815320438), (false,694862942481370642912222298911340878227051),
        (true,210373294334181628114947552017656121003983), (false,484161042656230484793571167623765836197971), (true,21937428802712855526006467820081491607732), (false,1014991969871214861515669637796163402743145),
        (true,956526778226448821524279998935241924672280), (false,843865297032429625582894195601615155381590), (true,332712202984113912578114045012189430812020), (false,359657764810552670865738499278071055491745),
        (false,640153950497671533313218319446343030185978), (false,733162093951945648249325895756271085777858), (true,1012734676879717615844876578693619837171125), (false,83014419986242415726698576041919197239677),
        (true,448685134534823628827718054571318153197015), (false,796721921750476319871635953965762705264188), (false,494906295894273114133765863625716412133245), (false,976774884387662427694383577287211520684197),
        (true,12326073640449431013535182466543814074525), (true,810302147856616506078968070433417024485479), (false,905927268079662221715158756725433481340198), (false,466130217881897962349764428481299019450307),
        (true,1000607930014228548980970210063445366004253), (false,161342044890942294191452292997220573301715), (true,16410691734430592261375361799305258304224), (false,368407794113864167421930049868519380651414),
        (true,329691554078922679633335257508459063956356), (true,962312810241816956896555187223813869810451), (false,623860570069497855905420549996834809718201), (false,84241959854753133478525977646231366916820),
        (false,453274973548127686767429733130051285961437), (true,930478644905405318518587617630133448139821), (false,1008955846413231638619840221298349430302080), (true,284146162088163392818358067166269577204025),
        (false,599024859760537268939737185884117275911785), (false,1042122579949943230760223202815176318685865), (false,541942848979497870851756650973059474884510), (false,548463805533731029726519354001654982196398)] (by rfl) (by decide)
    · exact checked_ne_one (r := 295674233794780180395211982415116020361957) [
        (true,11), (false,121), (true,161051), (true,285311670611),
        (true,895430243255237372246531), (true,1038774623486372416618142286671414781120087), (false,133805122316975705194953838229422015418330), (true,166839497483145694596836020969485271235376),
        (false,927046767823070421240652709303893843484342), (true,448244773009241873227854943074522463770184), (false,685120770464774681881623288484360858324602), (false,155855035292258017158483874566099403252386),
        (false,276590936772486664690052391845960136264217), (false,532575984178949250580430517363254687132236), (false,312286298289069556812052007337115641761165), (false,311222794942895947739212077052187363754908),
        (true,1052054480104716420809860112940548513227396), (false,29229833543662955073840929697217326782934), (false,1015438973993711072744300419485993929362596), (true,997088121866738039451260824792353887169692),
        (true,261267046605429189049563157489025967039151), (true,560079954739287974574152758096206710494931), (false,930949353570470466356242455922616433976638), (true,582343013700672570004165204307987246347704),
        (true,955963415642901171167832445463847172728229), (false,416531790125456902676021938731814954867604), (false,974694049213753889504712542059775289468286), (false,601349825212648094639130264715788435927809),
        (true,389336844571168611055566874488916362399618), (false,104832109034278072375565280971905678833962), (false,217961890076895371811816379619989471111794), (true,195799198921393041866867336876375575094057),
        (false,892484377551848983090197536829839447110576), (true,1050037147673729697852940607647479522780605), (false,414835096097950576901371674796690927679873), (true,962796789587217187355458784961540963713818),
        (false,638085398052615045806872182290165841967410), (false,438431163968768703934128751223637556111569), (false,838764203889961219740033412335926008466506), (false,30860336689618005268374071389294561120547),
        (false,334343546052718301936088048106497649329427), (false,258593561029084892467717578960789986536668), (false,180125208200335287304634619352185258814673), (true,920241363534852948414784982979854769568307),
        (false,947654094282177673816755768952468524950301), (true,897994886221056100980666784447765263280092), (false,304472737657903110126213194723536042350806), (true,13505580295452236921730186544248390873360),
        (false,110735006473766401342076144203145336629057), (true,189651868169276378148420363506950346798510), (true,470158273732977231759414552251804576546384), (true,792159304070233790232400478723010656300137),
        (false,428640146264571628316682902483311777770512), (true,988902777286992054726047940033936780679832), (false,922086205728630233899705417308180351005985), (false,98729283030510225031798192821602203175905),
        (true,975179033412451163465995923926375908670538), (true,667018993964151101180164688059241082082058), (false,379812823579514692381864579931624946422998), (false,113592920463697174146500248285108976384428),
        (false,395679735811577628464624725518026776472164), (true,986475796977204067129989156167660765124376), (true,1043399798490292671239938123285300905304476), (true,728815107383949366537151989130178815262867),
        (false,471085127092200849289793789463043243743875), (true,750960661654699019339977486025554882076933), (false,221408204102247830341325580383761421525831), (false,908318560895487893441886235917207753632314),
        (false,759605841556223261805945792204649743200644), (false,438256656299220515944558690244069762400721), (true,526562220874955597202244708836400579762712), (true,327903812262766661306171937793409333093006),
        (false,638501458634895042656207973918022358115963), (false,131508717983503958174882918958806557768949), (true,336821018623902678601779925167493593781861), (false,882130366767864162038454159856834814591128),
        (false,396162288866971256762590115742447653688969), (true,382047911469539240625903481114762688408653), (false,657605124589265584066241877054954209542464), (false,449831978121282390671608043341810206522373),
        (false,876116213862770843775961634392329445060595), (false,714091059224441708507601680316968136810116), (true,837351907937312881158605570231710042304005), (false,566471563448111243765229837541034063099341),
        (false,805716689797696134040961432651768590346226), (false,464724557963005245262205449141724522084143), (false,295674233794780180395211982415116020361957)] (by rfl) (by decide)

set_option maxRecDepth 4096 in
private theorem prime_93461639715357977769163558199606896584051237541638188580280321 : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321 := by
  apply lucas_nat 93461639715357977769163558199606896584051237541638188580280321 43 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 13, 31618624099079, 1057372046781162536274034354686893329625329]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_31618624099079
    · exact prime_1057372046781162536274034354686893329625329
  · exact checked_pow [
        (true,43), (true,79507), (true,271818611107), (false,73885357344138503765449),
        (true,234738979284454785993966072483842088719065378843), (false,43327711838864980780817246473705137465089091201507126611639728), (false,32950118267100968729859892028916781671514873005390937774272453), (false,44611914316914845954250832715902729152612291528620713496673297),
        (true,75336175045862004819169571090351651226131042009976924807564898), (false,31867691815090479946511867693921222613552074642057415312980945), (true,60575214087950230767093785584333295788104419154015110647536942), (false,37475343050681690801861875204107212949245239696512540904451031),
        (false,69966398347009996819358393805311240194853043314175387432768456), (true,88175106300109749588858338731841314141260506928908082291027818), (false,87501853715666667146134974771311718789214300712377522495341573), (true,33895995531683432616344842093909408475804936870761418215556628),
        (false,70597826252271069379221069792492358918580244201233998731552885), (false,27442888827190772121177531500224912031979235370820821730941293), (true,35041452994367589873713454425697388599272892527387526351604476), (true,57667802927044986567704083961160467819728800660776515779091098),
        (false,88826752547531120622080253618950431326647708960673918000587306), (false,58256825776144507283641012532715482502283454791616403146726596), (false,86818788942220799618634073758365158135727670999860935740448681), (true,27403064735257717563972764700876260986034012251116215702637521),
        (false,22538489441629048566131357163619401767099601331285783217903130), (true,41513225610908605438815829075124729461662252686159346379583319), (true,11752443215713261466928997192614132395222725415289914407531575), (false,64979136035947510609768033976886830536257729118105492762112039),
        (false,81341293627044515369612766802554638483057895846133805400681809), (false,52532041433096696198203677215589368077171310274367741359796858), (false,46651271565766282359493458617199956656261393430541106837515443), (true,85242236722819716653263944092000824426050625559670598189341545),
        (false,54193104995591925227850047857776201305129142889208481893740728), (true,57144890592937848777705222145386928084268906983840015647491950), (true,55252843236846737155423678313788341289010687826090115200415776), (false,43170142108368790297448044480422154452579124149387318000266199),
        (true,48382474066416891239668487920125471643514579407055059455817324), (false,17330696221576870704305203657124508174283972840762616320754876), (true,32558282363165358935858275385284135216871563679657337954347988), (false,57569978284274670551941150059949601370867948706832960977397627),
        (false,33265765656628926683929408249262783434465944427185047749149291), (false,40678514822217905766793910058776754292617097814312981245361364), (true,49528544556067489850700185381245653603844572155531887214818872), (true,19538247163990030987825744523748884262215730794855443913903226),
        (true,60652275846594053962450401157863110392138934773666608323382141), (true,78490797985809422527772024608970961462231998110894312239378109), (false,63224214159984869746527617296039043116045939803905870836775244), (true,54319745332119142513452089212063286130625746928763973864249602),
        (false,61829829681627463809189366967765532525759347513646373335809022), (true,20856132112221258132299264156487134284306391853157323820012442), (true,65420536418487063207167955141878713113342061944806297760657730), (true,76873427863495305948641078399537454294832705436502062846953950),
        (false,74612351935997033809979591849876267288386884637678445989746681), (false,49698913917315922391018543323351357158222525153494918706668302), (false,69908730707580574490080293698281485451170772820784385818402688), (true,50710391618095303593503989619219872523217570502273819122276571),
        (true,42149502905409882028573083767557270954489009829262989960335128), (true,53772389389167556738179347789641525432154470056001638822909797), (false,37425073240684448651279656201818702913393790379077482412821932), (false,21113067056013802910621850937242232187796365714624168137584885),
        (false,55783254509317120223253949965336369135904688655275546415084033), (false,79323369724733377610693769214722486153722344093732883340394768), (false,70882508530525490441637801934486591814691450887283331692296789), (true,90708224102007302199214271902742288820957304713490317801745286),
        (true,69645243383588982777281197317428720079477460923701371740206122), (true,18697575108910790669802300898890012409826093718319912627641524), (false,22726320790189579630762961769689811593657524561601144843592683), (false,72406045762102621588790151073765718495206998831089974880697967),
        (true,45363004009250764042129220054769148445905377469738713982302826), (true,57537190419329774708162957908313411254707315993159096528419616), (true,42561766466824661509114549954132372478720367062808180023415691), (true,53734646026886542784462971571222312796672011671302491518051062),
        (true,64314253105534149299674585993443474780688159979452826107930377), (false,11772527814704285206894133081107457438043078963636362748701786), (false,51947216229795602682612454839441728875609552838029893739065762), (false,81565915240092833526293769580146227609691943485581444008611074),
        (true,87239137569238889431196978310219451503260731435194509830758791), (true,46023187844451914655334906009403854059345324777745226070529987), (false,38471827354337161845397970525037048708263654417531991355348733), (true,28478239307385437118162556041591463421270598512659483933072152),
        (true,5226961781400531611073113348611875724972132647374421507261044), (false,84511697495971679371834629589978003903069775938698684272723144), (true,3512587412304593938296722449561478884376420836549569399439337), (true,66019846613627593455632749106476229077028366681098048814719210),
        (true,69913736718165219890919380667768696092343418655558815004557494), (false,22028742761513842025357859965633547170811517084669475657893652), (true,17636109815674866314455034255986362002052510635678071459723363), (true,52772054939595025223331679254417796764983236754897042295760505),
        (true,4837309644574614489743405959217152335094573613142867718583342), (false,18953785474353925400740005215576645719341770080744340053387139), (false,6366335915910597491631041324670998433456231148021699833145435), (false,11798975432788050924039812036999994724381751838427155548542224),
        (true,28249385918756280668575579846507560922225123708659188377899203), (true,8293229811690090383813655868341713813001618284932233288322952), (false,86747728725871148470748653220371724421655092049625284159834531), (true,45117481838082481305348274622469796104925901841619533180666218),
        (true,25331627038289290760285572575145219301069154663027574276211609), (false,55746748468594318141403064074784038984015520365962136072723786), (false,48552465476515874548206657152229903601297764115221993103987666), (false,50207913159330394312674730448592695469269022656061030552408769),
        (true,19577656694620041937172269635504065872243124044316216936258696), (true,22377855606721791449294183451553439316332798646929457465730733), (false,34368096418710713417978030091241702971466583619472493628238283), (true,15007016994919450470459116192188390890834176459397335119429265),
        (true,17425066834920217455289102254247610573823377501417451590759398), (true,15148148947462244465986105005616420059122599822045294102102991), (true,68286108551111865105108701877406438324201250284854753196871686), (true,91463661856140487476375440125748633671332283219632965379250258),
        (false,8898604368432354651576972528228866566676949149129929910270061), (false,60896971091028613469459696009451045420733233859047205161739679), (true,51466586757256528765414674144283010051387950900860016664282874), (false,6674075601847071951855048333741950653744075202845653039652614),
        (true,44711732618480413138278534962738454414953018486011058715322727), (false,81724075963122468912642254630041161823797608511498432173943971), (true,73126362900504810421366767197512056615961912351990880626232239), (false,8327060403115514224026057140736246444477626947201726743037091),
        (true,92866710233371212836490176189423914870032124579166023778771775), (true,38995567363719300230718876117468535250341307683284798144808057), (false,2830170406477403040648855576784758689643334506443561157838751), (false,53619000265979701210945167202619303984653602628842891021314395),
        (true,2793654642259374834876648690210748985510761173486304973444759), (false,24306777315644785951963765130801680827200906234266204188666444), (false,49577564111737924345353306689998076255182365484047285703202735), (true,14870377552058022877887164271008603237532053991716448670904987),
        (false,88934623482030274256269247607984483942481238889691210519171875), (true,60124313622594895730296717574173950215468384125097870232838631), (true,69012643838603520842207035468142404864641348069526166959333861), (false,59430044947476369303391834800629236749128954962082228884739983),
        (false,28206865001360697442065685005654463076342752784205263726629408), (false,5360229008560562395218528638549714552762725662907569865415243), (false,14103466739531763816731993742487239869863192922380417470173706), (true,68477808943611792071432331636004303875132007720277195954228663),
        (true,3216212075942555701083415266331560405154825594871363977132231), (false,36674503581956227591550154389893194159298255791137663707265671), (true,68075579950786130254049551256605289684065948369978197996989621), (true,27429845375540569976378553704728960846803779807978333632316199),
        (false,59826079670234859706532473198265748915992132721487716197169579), (true,63909287482069332159532294587611990893906349952797412568847708), (false,14573567005257163619976319353932796649766554477756019781521387), (false,76981927113678138673755175790014982212023658251997241291315486),
        (false,61818901203987799423354407510386568983899155680228108012555382), (false,60281284351816864121671291717903853619162761941453541969149963), (false,59386793705036427354577362086422480580103476632483466332157660), (true,55769751773076383940942680768579989781828501582147635309710539),
        (false,41616500928539467674981282545309247483374170408094441653585480), (false,90387206923744627586441872624782436403335464511890356649703398), (true,75255964405342311757092703636776244164442691605975310564246114), (false,42713765492046608691189104930195828525538210495810832982907211),
        (false,9806556922937425353373382681847961865450225217337020979528707), (true,19422245609853769245529823660752496590826965011780963557776036), (true,5065868069688316571397195248185089984292548362874683583352317), (false,40361884445128041082406471931245899954649634067583688473758055),
        (true,69715210130855060624061289545446556810775491339092996733039306), (true,84630068193148704826785218008888190361662303033311874354116848), (true,10860243990584228244794631152814179785367344720452073367230594), (false,29434116865531454730613556323433857399187482157087862896885453),
        (true,89671791122903759412503620802904861477727067955133908939401289), (false,2113639745889998676647281666744293354989351862274291958182637), (true,83664693452439256067983922565663144043292171239294059070776783), (false,13739426524475589166801652807657867573919092706799006081588753),
        (true,62762063186687510227783027646208784120683873269961609703833661), (false,2598426336247719772661936067513237544158364337241701838178705), (false,9348251668464459699579836155937780504119711077602853530335696), (false,22139073842104794367162184807012202696786737724243324613130164),
        (false,90430400060342170047250475280796909957085763083441370802352357), (false,70595579863595190804948854254409326869396065339219906185354619), (true,92097857303852161879061536551889784395880868838979790408114669), (false,42308151687513077498230241751487695871746807589526787936548214),
        (true,42487691354349169686556732761839569986877905562646038564206979), (true,9069420003318436902149757385474894426222455070125737096243418), (true,2547259443895071002689245406173948980365090846655407720108680), (false,8625387777825920336892778285683218875604119193830339969288715),
        (true,63312342352313726044867118317052729097505325280503925266279690), (false,92162772845978812428390445679593160706920062913281745251140804), (false,59221409911412163212701846927119541827715887479663909466684258), (false,36099880311217569374570333451572575636896200946011238226925317),
        (true,41276762137885643853628468777230379837715514388517664127863151), (false,25099174753339429682492357462955103745426510469074493578106051), (true,37955389056008265254945845955248556685322811299404935622673136), (true,44295692451072062454444662562299306257330831233154095696955664),
        (false,54740387932075206432608571514934718116703357369701541384554044), (false,81529308053552740635272289044984829542916230944984819694068824), (true,85597107909326600686293080351788956617888646969154218250465741), (false,1008307464450891299146605208994682848637494293218610487682584),
        (false,59092046819697512458081887739653257529001955675876199288083638), (true,11233278663220602827704202633448356292308292497490407850333662), (false,34446375173091065407851830239891861208989936136412972125871766), (false,62119565168359104383649716511057285729952925924196241848009065),
        (false,71105283643988258447211810369501320626879549506005766574546233), (true,17672907817150580857381876387018518534894619823126906326040363), (false,19096061085426605647660201628588776362564948430294452348335394), (false,47981919288822127853241964926834364471414984568880988270191313),
        (false,28242756905194531748471776012122809885812141481509261090796461), (true,58132453827046845565075636102010071928537949758087731880009021), (true,55207733899627365011513929368834903557054998952593422294738195), (false,93536104789177786765035829293842113257704804843520),
        (false,42039622299070288951820771244689693303340741740588817850636289), (false,93461639715357954933200474904248799651475726349716006456334337), (false,93461639715357977769163558199606896584051237537134588952909825), (false,20282409603651670423947251286016),
        (false,37529580468869599462088062840910039909479016241842211516030972), (false,93461639715356516267526227296688692899218521258618532647737345), (false,93461639715357977769163558199606896584051219094894114870728705), (false,340282366920938463463374607431768211456),
        (false,93461639715357977769163558199606896584051237541638188580280320), (false,1)] (by rfl)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked_ne_one (r := 93461639715357977769163558199606896584051237541638188580280320) [
        (true,43), (true,79507), (true,271818611107), (false,73885357344138503765449),
        (true,234738979284454785993966072483842088719065378843), (false,43327711838864980780817246473705137465089091201507126611639728), (false,32950118267100968729859892028916781671514873005390937774272453), (false,44611914316914845954250832715902729152612291528620713496673297),
        (true,75336175045862004819169571090351651226131042009976924807564898), (false,31867691815090479946511867693921222613552074642057415312980945), (true,60575214087950230767093785584333295788104419154015110647536942), (false,37475343050681690801861875204107212949245239696512540904451031),
        (false,69966398347009996819358393805311240194853043314175387432768456), (true,88175106300109749588858338731841314141260506928908082291027818), (false,87501853715666667146134974771311718789214300712377522495341573), (true,33895995531683432616344842093909408475804936870761418215556628),
        (false,70597826252271069379221069792492358918580244201233998731552885), (false,27442888827190772121177531500224912031979235370820821730941293), (true,35041452994367589873713454425697388599272892527387526351604476), (true,57667802927044986567704083961160467819728800660776515779091098),
        (false,88826752547531120622080253618950431326647708960673918000587306), (false,58256825776144507283641012532715482502283454791616403146726596), (false,86818788942220799618634073758365158135727670999860935740448681), (true,27403064735257717563972764700876260986034012251116215702637521),
        (false,22538489441629048566131357163619401767099601331285783217903130), (true,41513225610908605438815829075124729461662252686159346379583319), (true,11752443215713261466928997192614132395222725415289914407531575), (false,64979136035947510609768033976886830536257729118105492762112039),
        (false,81341293627044515369612766802554638483057895846133805400681809), (false,52532041433096696198203677215589368077171310274367741359796858), (false,46651271565766282359493458617199956656261393430541106837515443), (true,85242236722819716653263944092000824426050625559670598189341545),
        (false,54193104995591925227850047857776201305129142889208481893740728), (true,57144890592937848777705222145386928084268906983840015647491950), (true,55252843236846737155423678313788341289010687826090115200415776), (false,43170142108368790297448044480422154452579124149387318000266199),
        (true,48382474066416891239668487920125471643514579407055059455817324), (false,17330696221576870704305203657124508174283972840762616320754876), (true,32558282363165358935858275385284135216871563679657337954347988), (false,57569978284274670551941150059949601370867948706832960977397627),
        (false,33265765656628926683929408249262783434465944427185047749149291), (false,40678514822217905766793910058776754292617097814312981245361364), (true,49528544556067489850700185381245653603844572155531887214818872), (true,19538247163990030987825744523748884262215730794855443913903226),
        (true,60652275846594053962450401157863110392138934773666608323382141), (true,78490797985809422527772024608970961462231998110894312239378109), (false,63224214159984869746527617296039043116045939803905870836775244), (true,54319745332119142513452089212063286130625746928763973864249602),
        (false,61829829681627463809189366967765532525759347513646373335809022), (true,20856132112221258132299264156487134284306391853157323820012442), (true,65420536418487063207167955141878713113342061944806297760657730), (true,76873427863495305948641078399537454294832705436502062846953950),
        (false,74612351935997033809979591849876267288386884637678445989746681), (false,49698913917315922391018543323351357158222525153494918706668302), (false,69908730707580574490080293698281485451170772820784385818402688), (true,50710391618095303593503989619219872523217570502273819122276571),
        (true,42149502905409882028573083767557270954489009829262989960335128), (true,53772389389167556738179347789641525432154470056001638822909797), (false,37425073240684448651279656201818702913393790379077482412821932), (false,21113067056013802910621850937242232187796365714624168137584885),
        (false,55783254509317120223253949965336369135904688655275546415084033), (false,79323369724733377610693769214722486153722344093732883340394768), (false,70882508530525490441637801934486591814691450887283331692296789), (true,90708224102007302199214271902742288820957304713490317801745286),
        (true,69645243383588982777281197317428720079477460923701371740206122), (true,18697575108910790669802300898890012409826093718319912627641524), (false,22726320790189579630762961769689811593657524561601144843592683), (false,72406045762102621588790151073765718495206998831089974880697967),
        (true,45363004009250764042129220054769148445905377469738713982302826), (true,57537190419329774708162957908313411254707315993159096528419616), (true,42561766466824661509114549954132372478720367062808180023415691), (true,53734646026886542784462971571222312796672011671302491518051062),
        (true,64314253105534149299674585993443474780688159979452826107930377), (false,11772527814704285206894133081107457438043078963636362748701786), (false,51947216229795602682612454839441728875609552838029893739065762), (false,81565915240092833526293769580146227609691943485581444008611074),
        (true,87239137569238889431196978310219451503260731435194509830758791), (true,46023187844451914655334906009403854059345324777745226070529987), (false,38471827354337161845397970525037048708263654417531991355348733), (true,28478239307385437118162556041591463421270598512659483933072152),
        (true,5226961781400531611073113348611875724972132647374421507261044), (false,84511697495971679371834629589978003903069775938698684272723144), (true,3512587412304593938296722449561478884376420836549569399439337), (true,66019846613627593455632749106476229077028366681098048814719210),
        (true,69913736718165219890919380667768696092343418655558815004557494), (false,22028742761513842025357859965633547170811517084669475657893652), (true,17636109815674866314455034255986362002052510635678071459723363), (true,52772054939595025223331679254417796764983236754897042295760505),
        (true,4837309644574614489743405959217152335094573613142867718583342), (false,18953785474353925400740005215576645719341770080744340053387139), (false,6366335915910597491631041324670998433456231148021699833145435), (false,11798975432788050924039812036999994724381751838427155548542224),
        (true,28249385918756280668575579846507560922225123708659188377899203), (true,8293229811690090383813655868341713813001618284932233288322952), (false,86747728725871148470748653220371724421655092049625284159834531), (true,45117481838082481305348274622469796104925901841619533180666218),
        (true,25331627038289290760285572575145219301069154663027574276211609), (false,55746748468594318141403064074784038984015520365962136072723786), (false,48552465476515874548206657152229903601297764115221993103987666), (false,50207913159330394312674730448592695469269022656061030552408769),
        (true,19577656694620041937172269635504065872243124044316216936258696), (true,22377855606721791449294183451553439316332798646929457465730733), (false,34368096418710713417978030091241702971466583619472493628238283), (true,15007016994919450470459116192188390890834176459397335119429265),
        (true,17425066834920217455289102254247610573823377501417451590759398), (true,15148148947462244465986105005616420059122599822045294102102991), (true,68286108551111865105108701877406438324201250284854753196871686), (true,91463661856140487476375440125748633671332283219632965379250258),
        (false,8898604368432354651576972528228866566676949149129929910270061), (false,60896971091028613469459696009451045420733233859047205161739679), (true,51466586757256528765414674144283010051387950900860016664282874), (false,6674075601847071951855048333741950653744075202845653039652614),
        (true,44711732618480413138278534962738454414953018486011058715322727), (false,81724075963122468912642254630041161823797608511498432173943971), (true,73126362900504810421366767197512056615961912351990880626232239), (false,8327060403115514224026057140736246444477626947201726743037091),
        (true,92866710233371212836490176189423914870032124579166023778771775), (true,38995567363719300230718876117468535250341307683284798144808057), (false,2830170406477403040648855576784758689643334506443561157838751), (false,53619000265979701210945167202619303984653602628842891021314395),
        (true,2793654642259374834876648690210748985510761173486304973444759), (false,24306777315644785951963765130801680827200906234266204188666444), (false,49577564111737924345353306689998076255182365484047285703202735), (true,14870377552058022877887164271008603237532053991716448670904987),
        (false,88934623482030274256269247607984483942481238889691210519171875), (true,60124313622594895730296717574173950215468384125097870232838631), (true,69012643838603520842207035468142404864641348069526166959333861), (false,59430044947476369303391834800629236749128954962082228884739983),
        (false,28206865001360697442065685005654463076342752784205263726629408), (false,5360229008560562395218528638549714552762725662907569865415243), (false,14103466739531763816731993742487239869863192922380417470173706), (true,68477808943611792071432331636004303875132007720277195954228663),
        (true,3216212075942555701083415266331560405154825594871363977132231), (false,36674503581956227591550154389893194159298255791137663707265671), (true,68075579950786130254049551256605289684065948369978197996989621), (true,27429845375540569976378553704728960846803779807978333632316199),
        (false,59826079670234859706532473198265748915992132721487716197169579), (true,63909287482069332159532294587611990893906349952797412568847708), (false,14573567005257163619976319353932796649766554477756019781521387), (false,76981927113678138673755175790014982212023658251997241291315486),
        (false,61818901203987799423354407510386568983899155680228108012555382), (false,60281284351816864121671291717903853619162761941453541969149963), (false,59386793705036427354577362086422480580103476632483466332157660), (true,55769751773076383940942680768579989781828501582147635309710539),
        (false,41616500928539467674981282545309247483374170408094441653585480), (false,90387206923744627586441872624782436403335464511890356649703398), (true,75255964405342311757092703636776244164442691605975310564246114), (false,42713765492046608691189104930195828525538210495810832982907211),
        (false,9806556922937425353373382681847961865450225217337020979528707), (true,19422245609853769245529823660752496590826965011780963557776036), (true,5065868069688316571397195248185089984292548362874683583352317), (false,40361884445128041082406471931245899954649634067583688473758055),
        (true,69715210130855060624061289545446556810775491339092996733039306), (true,84630068193148704826785218008888190361662303033311874354116848), (true,10860243990584228244794631152814179785367344720452073367230594), (false,29434116865531454730613556323433857399187482157087862896885453),
        (true,89671791122903759412503620802904861477727067955133908939401289), (false,2113639745889998676647281666744293354989351862274291958182637), (true,83664693452439256067983922565663144043292171239294059070776783), (false,13739426524475589166801652807657867573919092706799006081588753),
        (true,62762063186687510227783027646208784120683873269961609703833661), (false,2598426336247719772661936067513237544158364337241701838178705), (false,9348251668464459699579836155937780504119711077602853530335696), (false,22139073842104794367162184807012202696786737724243324613130164),
        (false,90430400060342170047250475280796909957085763083441370802352357), (false,70595579863595190804948854254409326869396065339219906185354619), (true,92097857303852161879061536551889784395880868838979790408114669), (false,42308151687513077498230241751487695871746807589526787936548214),
        (true,42487691354349169686556732761839569986877905562646038564206979), (true,9069420003318436902149757385474894426222455070125737096243418), (true,2547259443895071002689245406173948980365090846655407720108680), (false,8625387777825920336892778285683218875604119193830339969288715),
        (true,63312342352313726044867118317052729097505325280503925266279690), (false,92162772845978812428390445679593160706920062913281745251140804), (false,59221409911412163212701846927119541827715887479663909466684258), (false,36099880311217569374570333451572575636896200946011238226925317),
        (true,41276762137885643853628468777230379837715514388517664127863151), (false,25099174753339429682492357462955103745426510469074493578106051), (true,37955389056008265254945845955248556685322811299404935622673136), (true,44295692451072062454444662562299306257330831233154095696955664),
        (false,54740387932075206432608571514934718116703357369701541384554044), (false,81529308053552740635272289044984829542916230944984819694068824), (true,85597107909326600686293080351788956617888646969154218250465741), (false,1008307464450891299146605208994682848637494293218610487682584),
        (false,59092046819697512458081887739653257529001955675876199288083638), (true,11233278663220602827704202633448356292308292497490407850333662), (false,34446375173091065407851830239891861208989936136412972125871766), (false,62119565168359104383649716511057285729952925924196241848009065),
        (false,71105283643988258447211810369501320626879549506005766574546233), (true,17672907817150580857381876387018518534894619823126906326040363), (false,19096061085426605647660201628588776362564948430294452348335394), (false,47981919288822127853241964926834364471414984568880988270191313),
        (false,28242756905194531748471776012122809885812141481509261090796461), (true,58132453827046845565075636102010071928537949758087731880009021), (true,55207733899627365011513929368834903557054998952593422294738195), (false,93536104789177786765035829293842113257704804843520),
        (false,42039622299070288951820771244689693303340741740588817850636289), (false,93461639715357954933200474904248799651475726349716006456334337), (false,93461639715357977769163558199606896584051237537134588952909825), (false,20282409603651670423947251286016),
        (false,37529580468869599462088062840910039909479016241842211516030972), (false,93461639715356516267526227296688692899218521258618532647737345), (false,93461639715357977769163558199606896584051219094894114870728705), (false,340282366920938463463374607431768211456),
        (false,93461639715357977769163558199606896584051237541638188580280320)] (by rfl) (by decide)
    · exact checked_ne_one (r := 28371365154748204329598688902694283949698693760514773870340218) [
        (true,43), (false,1849), (false,3418801), (true,502592611936843),
        (true,10861771343660416614908294685907), (false,24516437006604634404776555490407711340937550612604707204132328), (true,67965849817864778694307322693054348677837290384837764753295601), (true,9142037737959204689146509376780108789881114581383365934088313),
        (false,37542629946554880944378958324974993343138787951388466992267988), (false,7800715834609568966941195246161566954835212393051144735204698), (false,91666534388522357435002276025025479875979935185876595065980273), (true,78815812480861005702793597167710187681170975374101991156566493),
        (true,58164595951918315982186812647918055484710505284534935011797755), (false,43401531005826271536105298217986078162924758957584255415288894), (false,75604011890144625554959444941608349612113900262571871573606310), (false,2990465792234223098064941909366916145523594152979867906501318),
        (true,21953131316122786522191255982829213363388552639395770953514795), (true,45686827245533928928942543521321272860465569550813445041312739), (false,92186606381569491950006685160553496909283944328075985998589790), (false,44288223500495261484191545578067518695996597694855157506340785),
        (true,26870338452393432629995139116933962468625461439024594377035388), (false,89515838276462004559330254250295731391445119096206812691180461), (true,70352738578299223727931973875180623008975947712488648602244175), (true,92103995445946857853613659387445055311708512168457912758247845),
        (true,36400420989677208038971347316593084266018331715960043101276754), (false,90643763074135813743795963784261026732463352790578807819194605), (false,41870899366806675891033183100846524867409896850973246030649036), (true,22041502038723933617130263481121412823710850966838656359052202),
        (false,56151965561421886150658160690847276408328018070821036561494149), (true,6932266212085713128613572035854749036519422674193641775939142), (true,57103278400638544506599023421896582749234302577654991814807187), (false,73446140416783424804033821769926590228772748554209839866859319),
        (false,87154509237189600382983586042871178150918107158814508958236575), (true,79686122009317244470081486332874788750631019838618834456776166), (false,54514683604437218599028113896260707245291766296804784036465410), (false,2761034344950011734282654488108176220240072108445131527807191),
        (false,91600652632465341273315531000694768043433131271392273625723212), (true,59682759313002608319973103360782505425911000613002341890451018), (true,1053504853572654922158727425996857942984498419762026178043075), (false,60986690089281623632426280482965849709555641953438956577216748),
        (true,81604077678334985592653965918413840718465207928701652340347622), (true,27538968385046010870489277646435344388361848165201204359694058), (false,64793971942236720477008902223254566216187089993441838957622858), (true,31311885661155939019231654715031132135113048647258737656378989),
        (false,78409292720760577226415973061525551040212076614245686481933987), (false,10110999732133754536256037522705880344204153184998010364490577), (true,20190623296494170118006907579302873896946855793066952329046375), (true,35145999702691513994444627188860159702773275802348650834491258),
        (true,2270854788435311090493967647866942363274758226958824540618272), (false,47533869366871503437862381136055707731277664366711687579832013), (true,41867348758137441157082939494489033834383004697544590856079564), (false,31609942403073232469734323592659619560938400857794534306712554),
        (false,46382241326922061862733093949218833850171022227745075486912620), (false,20773942402764627914648154529486638105081281913090656475230253), (false,54552475996494482972703567449329310831006575306461461775456612), (true,68139611191225709821661321689306964218599206933877895842487757),
        (false,46348411772851019701632615748801897234653064205762075779482473), (false,76096987373069823485369543604194163752363341106967125682622250), (true,58500415688371949056943995927257081083613428088351283646102124), (false,74070271818400890315567755077612698688962668603549910710857115),
        (true,80761587503643792334380093873181416377922128019295551707190498), (false,34842036439900011906140649657065191487822046201525390726479682), (true,34818206832013346212348738378790705805445262626197644767481591), (true,32455143779200943322568196070322954641058508171926469111335776),
        (true,55855305104970530382736345367831073525768387006459443309211832), (true,75089154198467893229609754054760473611702671393251569947146914), (false,48008033891186978027730008889982758515407715950304645730566809), (true,71495806506024084839685707160194949577158972586071356949638356),
        (true,14109853613617781594874832952686031939933474989911788643228254), (true,31511323572131368275270938636400791945135289992092556244681787), (true,50391733725427127776603895141108136605362711104023826501377844), (true,18652041433770115033404751538207686414522054168274709923056862),
        (true,33767420117453672349226424958099135598898569887198755254269978), (false,7445413726870076251267626934571596152707007156387819310364761), (true,73165506230629739123472711571669334703576831872732855303096328), (true,72874897922331487339648690038722710206679713687268192186529627),
        (false,78677914217373260878251302276634100779115098157096863513110013), (false,3476011665628217130586078050755923588417097894707630346303843), (true,19271423857054695622732731027482523775798961420809096317258722), (true,19147776578734219322275341501313594642591582247693894012177483),
        (true,15308876687116391316304482931279123701993284506135099499844708), (true,52503631578235697703661386068389593540610688006173220088535583), (false,86300644017147290997050410643912176379907378414031347463952893), (true,11086927132299848072007582206350534526710296518865808560921681),
        (false,29393904753904987096689708125092480046003022647764443426732375), (false,13779020405570692148486327957373996410408310033510923284077405), (true,42581716571770089303256001661506650403462056703785514153657038), (false,336558830207815479444270163840463618957300292819376684027111),
        (false,84917491965924082301955916276764667782852250789036502959238150), (true,79970035858209918546569026268211787967461857096867780560111180), (false,67049730391103246172486720994605794319184565080777489780954027), (true,72393195733942108109891959293106994714969863829679908843524840),
        (true,74247179391990010269915562453637927561610989404640055645168908), (true,40955345885677139435092083509184781689781460958976780093423937), (true,85130949606198748965058458812233867153429237696453533029734489), (false,28181163267585430010720958111796117424843487200916214847288903),
        (false,56426543042409219072046375850643033658988383010951941528942664), (true,51761994644162751112789408235295457309659250336678350780704535), (false,74061419584752415577481474028889580390723335612719354726878130), (true,89018189448146085798447505216378073272525447203219546218669154),
        (true,15282237009612981489234436455404282336300234707850080339169081), (true,67788962970563520757510825323597204402955821140787202959574409), (true,43878615859707696534854116427397036530639458310197708137868425), (false,84076597876411826660692177906004687572585096581665748825778788),
        (true,54463770739305239120736984971339743647063318670397813588641733), (false,90834220970919576707002520500139653438951364813030547781929245), (true,65266352683388976567760046814550923351942695751069182172999387), (false,8990753703172858157762480684998606431991502150559290326384934),
        (false,39152798300392370788476097224019152287274285725550074360551638), (false,9355724887498066445818089257577956675739382067476230535056894), (false,16727352001423477473025794699219908136797397026828046572246261), (true,58492275335199733361583307661398256127750053705577042543577146),
        (true,22047009850983464124480006034842021475452437240521938555008886), (true,66708067373566414519261576643011447026248770834706284537503622), (false,44865398669056863842086248907538831975244772865149027537024319), (false,62733937437538204722204055229095743074821916686150306912322840),
        (true,75964451317213561653316441185588593344205473270951936981106814), (false,5178152716000508175781992145486522090075096704722266972316775), (false,45696576041736826393324440844822944269497139871421566271610866), (false,73163662989330991912846547669796249528128909493232948083874667),
        (false,26218707340708073863955244796186048177229535295037608731012442), (true,72371683473899621722188715703750078952924583049474318387681372), (true,7948807057841593850941705432475574872685108982403421189002457), (false,9914106853004174766790109327791242044898820276757048994624175),
        (false,90038588203678177871907842880104301451561599890591047626037099), (true,30292669460444347437121323101506741181997064335808816423156953), (false,41514616688403878422593637779099794639856066853274470687585637), (false,71666564181807681259406487062540630086065119666003742297720176),
        (false,7820930583605339434642103938963871033982012990473394621100348), (false,57036228411704514311051725877742447498552351137533859830273692), (false,45342527535290745956124791614737748892572889833878574570139340), (true,34396910652052427355399737619565303734017473557440095553938933),
        (false,43249085665356962280945321117278046595393177074577126799723918), (false,66670509177473234661260154093908235931801941288584535368691439), (true,79037814618925776439019082223560594896831473451431695486562235), (false,92175451750803085639772254394701687283545160397650799596941429),
        (false,46862603217858519778494972664566942420708277563326987621749646), (false,57989856595998968911609634984325559098973190072842199389350761), (true,72492232347747085442402708858189887030110872441564090190409590), (false,56028783729054250357592209073847894910902014299227650087413601),
        (true,3767089626339174155687916120757020630071571032195209489357657), (false,18987375422405800293314180536006310891764156002283743048218043), (true,73475264662407774916797842635419885746964013466546942047385757), (true,29288126834523330302433691915713156344691184280726797815811641),
        (false,83693261831943029900750937453714504735296683877086657499511073), (true,73076103396889801570579093199795257663978426005053819134880400), (true,21199121052344793158764094760178932736105599953496132126842380), (false,4292265319166813418141598243437941547393365227933470307154253),
        (true,1007237167615345170097882983273678667330067821999120401996265), (true,22942621706584712744787559631009350630175868116187729877472512), (true,36922840758931134828867993322818310764919626086162410175396505), (true,70168832753708232044958643138350983048670634119477736942353415),
        (false,67871081473994797203580989697335480398162542380526259580010304), (true,55220014822950871433537627320270780105187554422141493526341084), (false,27479210576741967059704449954484305347700828776287232445827121), (false,5212613354872987808235186637834843509122284536846824126361525),
        (false,21551950465547443854609940717363076655140019491675214971878730), (true,80585926500155937367098005976823149567601881173552015133511216), (true,75961969030564950727399490728945774530525619193392923530380963), (true,90973430731185506205906055021758453232957745930442407423198373),
        (false,86245914608875435743539009743148410098962194090348939793591531), (false,84172094647277400422209955116096232691635963566842786682619632), (false,54323963916403837955705544172581177792370652753727961446258163), (false,23296864348607016398028290848846857963584653935532474536844022),
        (false,45977167051963454920647282234143519051401427853027506742971679), (false,14977367844041992950032467893574514420743744326371138849267054), (false,80733314166198964532628928128608640014442569408778147796884485), (true,87559130730891542376151174369424575508326421502916146748372688),
        (true,83591336026169624288129382439648541313662665052313717262163362), (true,16433830272952545885455311761558317779404982844652334069662585), (true,50609349831328019020988568779922141185961929235693319690454391), (true,36013634642896438437205385005929834554074449529887227510812989),
        (false,28634611163939080258143777312507493639097137890282951987913798), (false,3298311479625089320859900479690646242955160690041357084062525), (false,4403468146106417489098622768644522996497460057707955338785822), (false,23312440624920757874391610123019062308936878797830349390989386),
        (false,7513742874296216977725755082808324331139805978395601682013616), (true,50614316047912902888981337657988278506241115232063182949583812), (true,31875534328002029347805719672027682669379202045877991145073772), (true,55885766647260978991264618217913405798615849848931674025952404),
        (false,52373863028739270796743136675066403634380731789707694731988316), (true,2470849791796011166011987894719359618796637963307696601265946), (true,11565025525409142098580684316951570651275697194590172726349275), (false,40394196703165899923893840224070479456835449585852492892822220),
        (true,75608867539916767820749630877329294064163346700427250691324658), (true,25091228128782820789056116913845866884197932205620526231846626), (false,79954913800426185812455327939522673523828090558075957500205022), (true,80152115640697125529151060805361036008834824091418712247593842),
        (true,15436810528727503290323756011654545754638728988609758160176949), (false,63887774947051932340362740947027536402824711593908382185198756), (false,40500452451782962671088130451737253300950186761677786124333497), (false,85583344041948502863725761689030226888764533791198688754773333),
        (false,92199816578340879164568838984491867758670634294901664917654208), (true,90040867806005393975804357373217108043945781345411640369609204), (false,22530615017335332071512115929137082706980626390496295422455863), (false,87707776630729847651184811023997073411896550541994946252184677),
        (false,30526995561491598197292066065185327012427339828470062309470203), (false,53155097730913039973934326368065188140998874147173919045810518), (false,50770218505822453884411322698086407780811231287558061813173769), (false,11507726169256260235957494351219646344309373999286484656191288),
        (false,28646342530608415020004706061134411465658121772242060657600491), (false,9326806256386839660477198092580940999520848480039007510445399), (false,6008017055789284495564020964761766704553191327155611513520245), (false,28371365154748204329598688902694283949698693760514773870340219),
        (false,28371365154748204329598688902694283949698693760514773870340218)] (by rfl) (by decide)
    · exact checked_ne_one (r := 75553568294268011048847627173077906074914357778134682555963481) [
        (true,43), (false,1849), (true,147008443), (true,929293739471222707),
        (true,37134234731477575983465092780473537507), (false,28225789409915520678155537460558189032615798841558216613920663), (true,82557456938561545085093441470191887136547799421733541545942496), (false,57189844957326517091007436559696446057364032541229849524637560),
        (false,39760346306653487482100992395366171006644135064848380613819274), (false,23816397242101004800032283558938571478291338685292182144785472), (false,58744181112388530011991404362702003472263871804289781347206987), (true,40091714509818122283418071184943516422409079553660385634113147),
        (true,73125570915866542861059230953927982901549499699775030865477886), (true,19161265577517542075362595887988734147936800169033568784859845), (false,36585787356320519130478453597014331912081704017595391651009874), (true,60425755900406751700690425273457053616654119452115923431446337),
        (true,29795829484970735046453333932089869717262302947936288973035008), (true,79402695526295808001899180384877727110435552509434817606055691), (false,78510591293725545806269529321856944212407959578609982617880014), (false,80288078962381639913028362676936887051164304144407074746422969),
        (false,67107986545384834677270266561229570830869638441237785159131902), (false,33182238254940365629284359475842503482587608461821534460546081), (false,35563561140142886751725141991290585536277910361564750431459489), (true,1222716463183804510768817463704283032525107297958476356181775),
        (false,21370673303026645124510625748825642760656707049098395297065100), (false,71234037212052499661208472863520900923690079118484765975410203), (false,60307809238465604216419576751781573586997658556552195394085079), (true,53761944585978541267019903960990220685490906878407694413086809),
        (true,20963707333601784535059076786545291213551987654119708607438916), (false,26800835903922954629081040908913822747839758018630715013285736), (true,93278533718542738225108366262620637548913642628752605996854045), (false,81923926222924233073937740715489560047200789298251190396817129),
        (true,92999113003259753018481062996681026361347478370449404074244833), (false,23903911168964448237945266479724366689600051938501787095500767), (true,13957732713440804186420136012065345506044675009311980641019398), (true,45957983198829512493522473128940216265748500507263228131517136),
        (true,12620622373632792579428411372511718815403702926575290562377), (false,2371392120915830917169935865533446379603150911704303084980768), (true,36275500027555330239259428147697382316228036833673929224337590), (true,91850101020699044288385513028022503083552298411484105251895764),
        (false,19665942951200431573733586647515527708249731043692083635865933), (true,66520482138260011647293456799122934313909036179913075715084815), (true,82387889208656095461431110050437928442751373587121212826211976), (false,49189011225311668040982653292388287029287476904377174804319876),
        (false,48133435284379519965585611165602824654702843365372571069222643), (true,57932330076215828777712653159021738963890907474712440448647416), (false,87758632529843612829235300107878017483589092315937492833174143), (false,64434848885073514267958180790602864965310019805768250942304025),
        (false,37236225212128677208228125285565301470876466838009661038251951), (true,75167526379105429727564750533704375685215361048613538129793352), (false,48841606015848463060757805905551371407835232158523256717605150), (true,1138398327254985308099373132960774860285462925353104558394587),
        (true,88073739241960231827708980985919342703986470644683448682042583), (false,45731920240777147320575467700288940894384510352094049727830056), (true,16539773889849120236638621403850255312517462385282763849748356), (true,30898032620458377844519367933297797501797020730392127262049896),
        (false,31774105230061437958082116754728779596784694535308941908639346), (false,48009962238760679914831179102563591027800297922731493973553982), (false,7126336732230278771061940405687885336592202515237238074817427), (false,2170585948359698373941688228456895220448928442485844996372033),
        (false,13145729769268638503813018499436809135377812179562277855616182), (false,33386597573837330584678262657356024811830604417507232076878943), (false,90869392495408665811775578121168353337363011890069932360906887), (true,29697627395424324141091193015544416760257685479592704054993150),
        (false,88659617278175995031829648029519164489562839723796026520939539), (true,85189316961722619363039176584532775851673443681802598673104932), (true,92882913409976018382431938223204032758654361678925366209944666), (true,68839812184898496135958921482900392620217638894768204349187786),
        (false,44134027779093651112573466673688903547319010530984916998320007), (false,66577207084449578695282938122809611499680762469666077624732185), (true,12738204101202415368398511611865523713957675892143124337821314), (false,90182717224794998569437739233376236079535350724046174597911380),
        (true,91512148639786867275572632125539928390418502728183883954922525), (true,47849978331940581743921457400352999743201936346482883303936190), (false,78353850199211138930207709267394496280044991128897309756200355), (true,66283004440156847489870487180810753593815519156127144579258686),
        (false,63770650401695981206546274583637365471663878516960507823982071), (true,42436240222835714699581236889038891200896426193087387850897408), (true,5918937838322222853578402915058412112428375838407430137347469), (true,79867934744829597737100241197239683971427876457498171277011815),
        (true,32001523155109423900097691435384766672205989527811076723305661), (true,84964546651214055754528637314901818299479304517808920414602365), (false,42697566274056206220004772650133726286467458324095870228441579), (false,63755152857857263771621731429541674945246070588385381684575369),
        (true,16171859049881255992713455821044521637826978718264000263792539), (false,31946185201148589564330527998213910356589683884482684158031405), (false,68221898183514705437294201060889144094049586178996492239729584), (true,42050205275201802858888754550163620456799328558934067347927226),
        (false,6673634412673798910266166269104765066179726000456553808795011), (false,61831473119628983239357138995439916202139596095815550661202180), (true,62667754281474869265487628808956180983967131660503245616248778), (true,29815967052705155243254760357291566320226886473819756516885795),
        (true,81364341544188981197797330806287782340853948020760211047451922), (true,82558106056276514600786004156873337349554758611461926977679164), (true,25095682961294850474898155358391640140839980570096598659654461), (false,58903271443678888069786740502107896445585446866497534949426005),
        (false,4211765561355433106822230637452932864766083861532419381553162), (false,28138657058616026033707755157063633627832879767556977188026584), (false,78582600308210738517249698165785876963865695375392975538192873), (false,35777211243286779609883439825689300276101657362345501602308356),
        (true,27394265743288229892979625577816981537260416108918447698621025), (false,58830126480811576246522315512093772241906996019165441585730073), (true,23400828382463391782820406406243536118311355643448570272354872), (true,67925925725730456193396773982656059191675570669226256759783950),
        (false,40503681281406084974378371883930840591656764867074432010602785), (false,29869105481506181174676948551819762159443412899524552519582196), (true,91400788943489577134380671241105548112114396200540035237278006), (false,85943966966253064721289994592138102198169179498412329407442956),
        (true,43334238453674197002261036899644340172342850084580151729408569), (false,16900568700124317006053623828345918857323563145646399385944196), (false,596094879125164563615750253449159020312358367607816966862672), (false,42361332115031128085613874114039396318225701822639278930780169),
        (true,64572316478504821328272345712148662435786936453836025478176354), (false,4087138198994110698426568193204614621051780889079500535440567), (false,23210138584518280227080364908528384398193635867379747984350963), (false,34503463466087672615042526181136341142782616597673956824865267),
        (true,44141944810200832965436056524730060014313416389120661868646928), (false,41076236695600477915256603837888064832468395890111127614805164), (true,73200995638785190433496737372612517990174778888406614622854239), (false,34568200895222882828619377912321797162442291094094056318899910),
        (false,61146841928294649558238620182832348983555627188528991281837527), (false,142837461550019765079869413623546594047728233046489230759060), (false,3607118800388648943477306684056549275652946237658155248621277), (true,19075356147735499327139322782951820807905035492491690873183469),
        (false,8142528810334941116163342831861223144322722007412995446384288), (false,44636425169715443753975826560129950259967970005547441365678115), (false,25512791141444580932590392196806183314125387319681431653231393), (true,48447880504503500656953743954068215209348288749037543695126013),
        (true,92991352696907008344991347060359700144362888820033360263718931), (false,92918929703678787689027830183769728268561613307777045547057925), (true,44876594585514121184199667270790644396613976843989168405290541), (false,6780942566218976506195740123460217372655537804510133142714201),
        (true,40942722406642543253341335634846288136936264314729546637820799), (true,17644154787149902954090703070306455709561574366896728032341126), (true,1696304526376884788237297482471657483179756285438489081367420), (true,83482572848259744481347674552843709581031863863486808316135419),
        (false,27630957819637116734657566677122649173889024243641079739077201), (true,68787603101107035664904935326359055768719379660894670803787596), (true,89707107565894255923158654484698098283898240003666695338496539), (false,24632851579440028869787405460559112936426719211420485554938636),
        (false,70241777716699292757352921906537024949387385861479116644520104), (true,84857868393666432573932002524975446945612288193011247727300110), (true,81836546270056971602401908582548631116904828656714267566541568), (true,21330637757007894635055591995577870887433183983347536564675649),
        (false,91985130917014460286230533329700293213880934012450245356946931), (true,26371510684372932312272509924510376418354443452163065501280494), (false,92230290308958003323466144568496008959362003274192734975578916), (true,37041239861075002865979915124426942950763144745872008349575847),
        (false,84594792372613629869452954677516973327988368904460822658094683), (false,67728417200249927407267787430388007096141793295036714948175992), (true,85564269599405560907263571573139871383366681429419222155749832), (false,62865066584307527504652197901122345184689835424338214670892965),
        (false,20124505103009007525463283306139514294694484492334715935033622), (true,74469267223310018721709910161085768509993752584324096221990805), (false,7226662466647815329557771256343061139323260052753718455186373), (true,48053288086142731408260869205371271182733378222608316390801532),
        (false,58477048567670571495824887140717553511340553887828097264317434), (true,16238996197905561181787934380175602252415147306344697847609386), (false,11570069948354703829524991411792702020540738583408297694550552), (true,39062517724568616924587640683238577991696795528462192870283302),
        (false,64590230720853070692765200019115259858509762926000367280685269), (false,41618844154666671658171829391860690938971678404782295223357574), (true,26157723389102771406850040637875678499057518931130307487702178), (true,73953763185500652744876889767301640889152685750308306138272067),
        (false,32891624523330388421244955055034152933386592823460433305256641), (true,16129266624738499701103673169723477815994104514634882921007630), (false,60472471113030715718672920257377188138133326352863257478049496), (true,73060610258590425694373119525535573855994591217925115665403937),
        (true,29596814726815105788525309899267442541767415423063021804613955), (false,65951556596125466547176537284580847219282911245142864882668294), (false,15340301598379906232034190989308322426882840810209205020798721), (false,57359099874168111056223502795006835742944065090579155195095854),
        (false,55963011490451315299597663616557218575998462518139767796237538), (true,20798167707775554930648014868136238390793876313445517040562216), (true,22701567074040485927650999764280416604739486238956064577279451), (false,26330048919616898048844394348178120202930996211115388324045207),
        (true,73424249484018551874257885199741190634703642569967092845180438), (true,42599534817395930095623066806645983972403433912491260388294576), (true,21952192054639365174965940023847392593401512705060179545089855), (true,89747140303394917836971309074043652191219777864866243064605855),
        (false,49990375293484331972947249197173643147088772362158552962768931), (true,66136617335850565412150732360175070612117591713316226299182006), (false,63781118986675553554768136178582114998185198232376622463407238), (true,45000744277578327859974733878559667151343201736644172230190578),
        (false,14952301052555399370863548994396545575945354264806677376864153), (false,37337933789419510969624021669820015956328462598470368539402192), (false,42350578500045057488219175916633486148381469651600311668009251), (false,29130292639539752091167067555820648983131436721138676472521284),
        (false,77793987991653810268459142848613081175929980079968668105330827), (false,23621274957391502669013622434284341492518369832415149737792415), (true,17344112157282583882911030132329735085250040622502183415182815), (true,38203018125347569182500690017802835319491262044609841546961423),
        (true,58748248058800311722856888084354390906959923271866888739897560), (false,91802861643993583758052161529134633940162253449699330741414730), (false,52290137178586880650676939923065685038911512118427909840325874), (false,11652243127761296884330312762423065958829887843477980506809588),
        (false,74230569197622393655675430951020469892504177468039908524855051), (false,77616508484748190578458753541141027023003756880526546756736776), (false,22720432430307771931451468701213764720446634380056179033235675), (false,91985072494095360021329599854040485426892643354209179061559807),
        (false,50102741457930501523632608830433130210105065530710318857840639), (false,70811851489026120267994257113987621337454508994358908117502962), (false,36298019092106125327476822545429848530015835375039061487626446), (false,75553568294268011048847627173077906074914357778134682555963481)] (by rfl) (by decide)
    · exact checked_ne_one (r := 72135576560597045413906449855946325664771283489110656611815884) [
        (true,43), (false,1849), (false,3418801), (false,11688200277601),
        (false,136614025729312093462315201), (true,802525857116673306810957202573831816754829436253827243), (false,83455132131992758027144311837777485152229926695780518122633292), (false,25894874273606436090592905545691746285723093931322135980863597),
        (true,76173118972037936858385250159029480624229840942963035358322873), (true,44427425205290077574114648736345804850903912568624425573654291), (true,20436926234611056397395622304499769116395301165386266565870639), (true,75300889199210635495377286384214200367176854769031811492513723),
        (false,20602534558012903664783768850544780016550971965779316216541795), (false,47980443794426335429324924608041012398364476388940469899919135), (false,11960500199341378822144271204608903498551644426277772065165084), (false,23568164974950438111089070442792286814454566605293234524801090),
        (true,767093244647878165322468986955320863441719119890636096026654), (false,23647761540894918412789375855516148884432002317011386713363533), (true,37212738847302502491589763091560909915028124560732001017482778), (false,89720213731891188541529361184421032303492694780743355814829811),
        (true,87953977726666491075806291515232230478039393507849394188102595), (true,39477749558457061878961906783649571998152744258826866348722548), (true,18393241144472285791022103793057294516411138398957808901964875), (false,83596400964751161046201469370530098382452133313224675521106595),
        (true,76650348960839405624624359763697301495957873810576547561941792), (false,50902459039459850794522229511744418404312343447248978038117095), (false,22262914961897996677547149971727458211262017512833346612175445), (false,38151062948285528106988441502527658545992744705734681931717283),
        (false,13111796211072317783216436850656220139995389291987231992907604), (false,84320984618749402429409271953343978046497031889650893503123851), (false,71743376745059488199778014614006223352699073395372490725111098), (false,90035407203514351694433027752836569173909627813882811653559896),
        (true,45465005563926649854094454798758183462922168405775916403962534), (true,11816298335915005476655093250513354059230251443136376148616418), (false,42501683256657149348441101180116306618547198197149879565290760), (false,2986303235111941057116433708444218322744922807575813472882272),
        (true,42519070887401056765381668309897235335617609300255033057616584), (true,57400455011017316554878638804873065210747595489898981473396968), (true,59045803128798132892091306180156972959374259666083022256203087), (false,53797389278721151648483204562091657166649151741827894126109747),
        (true,84240478025303349663087042196980645235563450718453699368128901), (true,13412703142361524434925123891826967225077028026005505328983683), (true,24054671168668897439170286612328219167873592684941383363814293), (true,73236567947656853829059052206211467810220429743116527514886723),
        (true,92984454259138263945930991744646733105129911484905319136335989), (true,60269017785795546467335424905558341123750230978338322690221416), (true,87268124762904208405713390198338473718417886422920935647632588), (false,18105502649532546751713367167740341104366401161827498893256637),
        (true,20087681364156444584203063540535663398777527453719032220046652), (false,9804887292716989698677107109335046862380638097383425605784164), (false,3451604464881670537904268259892835335913215006950442459562426), (false,85193796287449761345785261940042075520737140994544122851904948),
        (true,69846064453265930375273350908028713021738264596860647988365569), (false,41725878325304110029730708253505565951207563297871087450037272), (true,51478130404399885537263395425228815688879961549051018705145729), (false,53791866631542794861470500406631341099925257727899518893686097),
        (false,89455371138764843584167045598079425558086270335413127041433811), (false,89463230264819507977873938703985374489230542402295468479022066), (true,79784021359415870449669169553616703897902922669948083254894588), (false,41902806698722347779063126280906141119731235030249157819260101),
        (false,64209961984630766840007484115083035643632724421981209520574014), (true,76715152263855773625192675475288295212926194901296945086316284), (false,28418619791201174505423100904642954295567277178185428354576778), (true,17638099795947517154188183741502942561444096168988460387370301),
        (true,75307882866442187424349952770281406557172055295333110444868100), (false,9189848518679065069697893115357960554125421376324615094587542), (false,61288462426695786138957179563003641742195611380913871687165479), (true,79138156173932083519004717112442080546124499985974158166842705),
        (true,53537603168391010179931279519188829594153123982471728694381292), (false,93050243535623900851920806054020599414830444682814110197853531), (true,90596334323647204475139606570999369514041106908142368666164858), (true,86751047033118966196574518123245525292364085360196636253167744),
        (false,84037571129098685409402277437479319722973769573146405353434630), (false,92167168007354352031833183891835549904459519895781418928500719), (true,30661199116018474670879326368621750803446215022704781656056971), (false,35110486037115152572588266720342993016302712728986698532674435),
        (true,68028914220455906017450707869886193891960287850441663765983957), (true,30392122781440196660845213979099370162559512259176153246060174), (false,37334276867493044660287010281190754140512364662494505396915695), (false,7205816027270811134276395955798435705094768000017178331302772),
        (false,44902933597940008681312028519478792400820925939571097212142200), (true,40786294677706211994872978791947815941335831657590505730027585), (true,24433300791301854522506105026988343196942373639032078016927746), (false,21216208019544721473390002426724683169060385026668244979739851),
        (true,23317579376271952844372661492410210728347690879080742661043702), (false,49317944551463976134093435728185794491389302618165469492273102), (true,60793134379766726877053084025881060602813829827273163559843088), (true,73519023607690420390108193428706659804276300814288897434440345),
        (false,83969711951018508711039001986146614138500475956838349870565299), (false,22994855691323995062303629760140269504593041209612262631457317), (true,33245730197363117341493334257615775421032920260148578013438912), (false,89440449728725723226240020458032227555087053932954257561821190),
        (true,78736109871719574988327726139544733892341746908015062729711485), (true,48849254418276702584932044377567572408736738977817875601432437), (false,68811533321781454051447723377151394519538629709651411624366376), (false,64048900171264402156976037999249284130271940082045533068759729),
        (false,65789721535466159481927801091407557598422648415484705145812739), (true,69487702851619292167863877024088022469829656352764037985185474), (false,10418115334860379837323323843218006885485568685925520218544172), (true,86343401543775781609611201386057046165188178414919826611231096),
        (false,12129539362755386896249629163599788928572194552345920329746167), (false,41435257706329030424287821293322631050570130452972298673118524), (false,31330812271235647223752017683783860419786920814960062577464935), (true,75609522254524940138093334861152021795142717382910373750421572),
        (false,92727411038158211763339343867954034829776368273067802659571995), (false,54743726421567144588874153905946522788097306907660199172730154), (false,4292436018221836240989805250163874186250059199538225459119352), (true,72298739549852019119088221565826867002192692956726338975955081),
        (true,27499362448995260640222018110320821600580584740646311923200444), (true,49823226617179148753960555709237114228885607662963191014734271), (false,72369706617665790090099755803149095556919860428555095246242183), (false,86965734707965643053537314490629374772678131141117011890674594),
        (true,33047093065821098007980895717986353738256974078045742891932954), (true,72479038305806161439850580391981614492939969601888214818769627), (true,79431018714731119648737246982197682542628026977826810289413724), (true,82941205713811714955265888548784341885541027832748493137139386),
        (false,32822889738582152741562850117790383024473818933739346952921793), (true,83807843832450958998258549310836359325777815504976916808379882), (false,4774348106922784361998817671429944456239145002050724923580203), (false,48036252860428836942998339673331109099338948835827472744523497),
        (true,77983418635277724845683300524083195685058680815604263573831412), (true,8182740014035318416964449910736592509458591077086403336611718), (true,66765103844368871230733816569875834262179676745193753917821448), (false,61060912047785623309191549960679246842478336981642974872105212),
        (true,4886732498984598252041001855886492024265202536923496400975243), (false,81955293954838800590281939562589001391538266454002489478440089), (false,8751297828867423241888386225519521912558720728191121977345801), (false,16315900700903869976732144941051802729421390022100948657921199),
        (false,1566767672334590612511640738621481460282329117894018020880483), (false,23773981953835664566953536997387366399298497174248727059870205), (false,41532632200965254804647441751828495696956965030213185505888719), (false,91698613762607718415284408398054100357329161599867133696906906),
        (true,6972576870260023935345371074325635194733072602125930512681868), (true,20650157909764733755099544554286987537749150895288434764954601), (true,46061221083524437797971737082684713746112936000207759181905717), (true,54470327622498485065319851573016147162254845386521133920820646),
        (true,12688580750007267355833718341400763587302323132989333244977035), (false,88705574751278331103701049356395517610147445675711742696107206), (false,15559212494604747416939943837528318988158849445245082747666056), (true,26843943633658732288492682822575737375051887200965215891198749),
        (false,51057925702405988577004868825345051533614342687120041046964668), (false,30677491491185328827344112839189270521961200373227881534892846), (true,68298246731375508621112653441668070731724786468507213541913176), (false,32549748803552069853520254299820834432479857253608158201884239),
        (true,14068799928329392211029453732489464951928289829354436116865764), (true,1779940837767129166085852149919898480230798929213927322778690), (true,35369787499068110722378712025298840056132323667137307998421195), (true,24482278551504004234345942081361701622769749157550205011255736),
        (false,3239438091322037865241424420111824581211323546719798694453176), (false,17827749649939121026062491369667500942015034814635551193032404), (false,27599030161042337027358879507985107331403221820240894920230537), (true,33260511260668694101247772548651851835622643741366915367594908),
        (true,50761135297847153074779687827167082596106328731144320816509917), (false,30289657787360687242859821500518777972734436137694537220951162), (true,7208987167681680900912498105982706009028757520554098203884637), (false,55750987456446573476475225447940497714478954301032710410257830),
        (true,90712334327203176925279623643442162841324839336452383848792380), (false,32674996292356265308789802908836603280303507740339633778514088), (true,19324779805390261524712466945900886721149092983442440252509100), (false,59366761683098427022074945442904295523740793329816274019581216),
        (true,68687824102431993689537511790907622403423299532869966262454867), (false,43679435151546281690765338898328131861613178470087410639416792), (false,28065409771540735788847435188455101498880132980040512803431030), (true,85827709766979929333765650437640302872438212904627929256909294),
        (false,92503332828475093325540417937540739529249013473967118939850771), (false,71409282469425795193950653417652845983126300900195735883409773), (true,59967050757135702195603718517069012699709515563649592667903221), (true,90077115309268378657645087609237222980485870310235946774081328),
        (true,56276563048205575991576914549308459409745689647039499652553799), (true,74210393071834364143214205827770635608927403062034370595632731), (true,73009160368400760006058850527002841933068802966488216564024292), (true,41663830799672989570351303660362507664404949295288568760671950),
        (false,14213797696020148596184158020907439019694129584746709027058025), (false,10553412570551014225783393671097122596852956529725996223361428), (true,78447217500079196099652252933755770023451195829104444637955926), (false,32576141869963731538495105710620627882124317701475886933973300),
        (true,47626804200704587578379653258549919097733077387681486881233047), (false,91308775031540475354577874765852899046651683233347846380986903), (true,63858866040653874842804559512370082871232690567678617534688788), (false,59829831873401316521139830998294586684107881924876297367860643),
        (true,44530750171098223454482258893923133521970855395662383351208073), (true,79224049979541162382602424855279572157285396669759821167667042), (true,23775491252086063214288052111610333691939370475240746149081740), (true,13888193439604871822135532139039509885103981443221626981913536),
        (false,26599682877252461011194458846664980269356307893574943976967608), (false,90355536147293663326006207800768653423208021114725444647401164), (false,46772603927252140755909615554825530955127826588473714851621724), (false,15859826290269603885173492469111555814392913314233882221892858),
        (false,33005317063195006466555028497267880063952037101834080903599278), (false,74698638224677878576807946788759896674445853145659035139796171), (true,20661137426028448766410478098542644782475103767800316633411900), (false,85921171058976896577680138473730310154015443350124484180862314),
        (true,42399340983724233624636702986585878038960500994485403869610113), (false,11162475475554498315785054796763214171070782901234789265764819), (false,2101495164586403232514303557390421020019314663755532872390683), (false,72093982785811577122309201363542255999683749944871509941950657),
        (false,54498374159255357891451935484739364396487560004265076045604355), (false,55686044701200116200442825715501890976954516118316691356776498), (false,89605071135276379982512703542026503483032854653953919137280613), (false,75272481346409637496136566496853694620261402539733446629099661),
        (false,29823490954750275028902821477709832583294406599175189794035087), (false,80248748167227414970998540288115291339034468212908341923313685), (false,50774670318163314480187344277445437765966314892469227010154914), (false,72135576560597045413906449855946325664771283489110656611815884)] (by rfl) (by decide)
    · exact checked_ne_one (r := 52413399219389955318298865482450002459232661006166653981543094) [
        (true,43), (false,1849), (false,3418801), (false,11688200277601),
        (true,5874403106360420018879553643), (true,1483870309808728944293459867559015029179679627633326572307), (true,60911178112914238585540803935510361404540340885060929380559431), (true,25411343531450954025569963342207713306957388368838324706481170),
        (false,22709405030946875419503448010557871989566410504535989502739100), (false,64139540046979417613702040196863076374829846254020665505344687), (true,55088883658342964264287571556302550931223723411006279518410969), (false,68903712883678403422084245624325154596246574698709598478816137),
        (true,18914772373132644800479096623264834833712635764019420785020296), (false,28616982254752224214030310881276881351646062152127670516455665), (true,34712247473334327467353964143118372017573969087076227721920368), (false,43709993413975827500486595242703804946386648744312910259667742),
        (true,29403431600146716453927297217079065066693236959807946707391237), (false,44562046431465743529324789672910655694112578812364929772328306), (false,85770593882154835662904180555729379440675893339623102369934172), (true,45223494360236550683594489332437183525616614291199352463970511),
        (false,77655474820685930480017705559512308656810675426257203792013923), (true,39955539480597878946842458450161057531400455067501449252529149), (false,91132412120815489099109680588031963357832363101525862959176331), (false,30512797245724532241186524659098509667766326802199684376046522),
        (true,45050499500787480361427555386349073983491599112917980442574803), (false,32859402021387183194686206453306368280169318818703608461231349), (false,90099230064514775764931540645216718892657927927603542690236507), (false,66612317350836286551220155644444823716292673653568054472625276),
        (true,57161442290987901647982439185986815885603253698784513232713796), (false,56835629726278893078948512156000030926208884105776214799707592), (true,87737521609270176121485252162935541554113407435091825108538061), (false,77464076214257799580694249930068826222219101646398086542720242),
        (true,33091051843100798377877361743823266507967439108261327197267914), (false,14423319019402424529102733663937738032364766470039923283806662), (true,1023715878328874483290396879719241746602710866693335274772444), (true,85548353560208296543349502274900443131707110749637678969494366),
        (false,91730527452316230106335929746226815072855983540643314957418793), (true,14852843439314440208435334086500158112124003134989515697926980), (true,5353883316367485123738836533132014150271824012762491197761960), (true,60904448259833733347189405388730966047182706608600643483377380),
        (true,72261565150128721048455651504670622023519836311677075751075420), (false,61976164948433599006560636134973280063640736472679856067062013), (false,64693294432489290068651991177444714519198402107550368904257524), (false,30144905280862719352403198778300156064505810787900927035167937),
        (true,91339978997390101239290252789207925295931907360441386357384584), (false,11494004613153820210614023349013067568409640581443381937634675), (false,73593707308966878502689826975001299899404223078496974458643915), (false,45315712597742491164763285177440059456099475188074984402484464),
        (false,33917350657797514057199551299144646454363902461101343865067467), (true,68410882553517602704749980671518726662569406065191499429037371), (false,23864602176240982051158836128697863918074583472563961880463300), (false,39804521600016909538764667026215103121313990672036560036369603),
        (false,26440376162472396482505633776016557925148847937643119391633441), (true,42110582547042978197062237559165262675451530887410544612583316), (true,29594244647233192145852736079374393769468943187786197671031571), (false,42735748740065402730035751090680236583314042282476141994006022),
        (false,72209484523766782662715410973876475163242153952577192003833507), (false,14055009398295217927971877628211987885056427909626483158772353), (false,5494587659221838464677772441768446039573423556132469875343581), (false,92905865007610924700901370723343058088572570750078451859940330),
        (false,52479498252566530401825249811142755864863366644121619163378099), (false,64979168376814967454290713996628155185328255943449181144719338), (false,90568671816058021136185509451416843214770761976766868293790420), (true,64115762241468349723651312540120514323500308629764994626036916),
        (false,28462504550600679135667326534868338584540070520844921276876989), (false,74885538191625397340228893536520761611362144895287647787472467), (false,38868824320858799750882503779180569391083616034672020382092890), (true,32945098426440885873636548380112585153150805941878477764010954),
        (true,70904705947865249601578660285322322205728567483991343292156545), (true,33285664094204515710957004320607208181161853617065054878776602), (false,42999834685537682598725186028768303754722473166610083014783318), (true,17883846413479435727517477139362799307377125211785921777546701),
        (false,66862873754861449561528417115222291081980895854571587181190891), (true,77999618733910914580024334498490435181298916505816365346747888), (false,90322320593884930041145438070892351131566201452240364259915296), (false,5225810527355105618549091572764499489171400635287403646677947),
        (false,10344759948632772742649935172734474254609444094868373391601120), (false,9068321503954566155282891009744902496087648255265443005815770), (true,25373711720082599748073453365959987750025456676571681305940502), (true,93416421743409671669347514410520575856983497225770645630777146),
        (true,11179350227453942988418676164018845160436479037626198914008036), (false,21800722436788556765493837398589791309691223607552560110628335), (false,46489999705982515845426356253692901332468840915533896476884449), (false,69568849191920780473636740170640944233497365584288023810304592),
        (false,9689396434948520919688289856202881242166773319747992275619508), (true,46323426944517866907367884581952061145577342635274036833940222), (true,29948389942389397339099167969669247587968421589002972904574771), (true,28489831675850916493107863558907029484053308544245307176311205),
        (false,27162227211107024773607522867450730295297721507929541327929997), (false,32097782783155446445772562972605686208832956799047848496635235), (false,13115081113126305631694140747686332357522956787087435711549146), (true,64131717098803639371368812400311681859682471421324645132937175),
        (true,16930036356965899660572772175947789520086355767494304404877107), (true,63263354260669733327050000676898480438435636592409738710849846), (false,3439977578069493625543963397847546863252296201242534455664524), (false,29966923160022450258408240757889657414582555702721135265902135),
        (false,3753619649159084632335979909060016201234699339107580791137854), (false,14497695987314680465975058445269965314300794575271669723074293), (false,53792755082680678874108563624327570817413809076879362131555162), (false,81759232610624870110620916821887074332665974167098193281263008),
        (true,90228975648951147601549985283379633265659861316950716749331275), (false,5876308821934671949952472193750862594547412930412256736039477), (false,72961013062609203811469071095616179767285730214693226510238845), (false,85116310895850246500685107915425330525759596353168373959756149),
        (true,10112411503302036234948719849775070255436619019832378422220833), (false,41454387520497843546104039884253508235038357405513197753067042), (false,55507291439136698118859506795329301770960622279411668744034422), (true,42313350906799589042090069354183148973678658026670965726280264),
        (false,72688711689527525640594409665479739839518408006367148055682164), (true,34073432813443255854776441859655615495393317473047886352680092), (false,35146839932529523070415049268076924829805049160349700845041324), (true,73931713372124505147283901144694530457340054611250640406220316),
        (false,7822165705543991944246369467339779584990645704204401705092913), (true,6332419729831533399051724007516311533435723535900177150139093), (false,2590575909607377619042771372101318920930113230429136304301264), (true,24198260472788959659803234650548974018709038981347788692774173),
        (false,47948599061512227475246790499855640769879131858837763086880601), (true,79137336536414001786637658335904563513869750682041944952884913), (true,22164295800618448753210429776883370597157429704129711942719492), (false,21364966678286334600370733190622534498870463935551948717578343),
        (true,60237937693933329810031944368814594937608184774440937184477604), (false,11940936118918824521165503940467680036773340689797541126236762), (false,68297514423726310456154036261120488220775157307873973653862210), (false,39183612595697506424206640565997537431159735896402562414664698),
        (false,85268331202892039384221204802063429822212392144593247590145265), (false,83036314545750833208644018515960454380126930787701063722342138), (true,53705417974258489159987150647807771826949514853564971089505302), (true,53696388252700112116511153739837232704525499426384984958157617),
        (true,35282052590632961483716893823692703159445684258563385704460140), (true,42211651136779060623717438421338404008199913166540380548329061), (false,91737573431486571264879298958783564157594403983983522923764517), (false,43977848181156054205195895303025036988753168676582901131918154),
        (false,12026870508469597208835097130063796427369666277166905508877741), (false,66138091948254411162738594429238290582473551580816410480278758), (true,14193734450027212684936353064456711231653665502581187500041057), (false,88382430876758063411127635426424416540780180773062728733186551),
        (false,13848615366756403403287143141831579697880685929276490530441429), (false,21118609107173304575822054676649824606241507547107394702609957), (false,59786518959250121959452087845061665607945627403250389955964284), (false,76657984416726244398893348913086474137059119255252559818445923),
        (false,4710589149013079340225423577318304749632288563065562898083838), (false,91868831951160842268856062438865589252271129382816509354404275), (false,45296254674488694295715266672399996305516385091012954696305237), (false,39627441974062925165928015096611924512343651348931161653108937),
        (true,40719394486241823414485145341277412637111616486855106490771466), (false,5460459432171418004269043174522652779141283621817179921251924), (true,41174219930658126523289809056966682320895020229844436039569443), (true,47059097059544718634306933894123555791256640550430512765231735),
        (false,88831086971362373802482586682635332943915397186876630108632044), (true,62158112539792357727265426670116861890674014336216802888631645), (false,58734317954471406760194989536615208195491432736895487080416827), (true,8707084808928191765610584691630016788464260189125415614536951),
        (false,64982369626852680941259492622120773506458343145799911221433417), (true,8781136442980420842139125319593627290823965502781359907909270), (true,82179664643251403508581384615065182993854971837057023935417267), (true,66692880435231306129342938829377419535624269338856464293979409),
        (true,3359054587170926461093659194219519600080928834530858026043851), (true,3161899094361633334084948837763258509665328960580236529361462), (false,25067324168996108681387594628162043677189552315002115358897066), (false,82596606042130087081479246784769060615401088794138667955322978),
        (true,4526539639914200487667895273741121007821567806895214554458980), (false,7794497131930931592115074145865420423178353204132721862937773), (false,16765750732279671728933703098893898991282728140404125268980412), (true,81784183403177998336251772490684387462840985687334498281528217),
        (true,29076635384396452168126050494549896290417187033136270460805835), (true,22755254777726050227838786880591158409252797154403414247614465), (true,19476109234682077779380858436282343266023294512697162606634003), (true,57008346949074568051298696826876556552339917853442630238410821),
        (false,63067755105689570062487725753384932889002837521487872983174103), (true,68927959054294598950922241589662408491926701677285602243781859), (false,33107795811206215873376967854219583623621893716430899808943034), (true,89622051568654473349874206176503118764974616059942785502006728),
        (false,62635013433572732946957720665814284460158680996445682018511607), (true,66411790033976491636066107276681218571263268945456596088299256), (false,30250840753387940289995754137698760213586411136789305014833898), (false,57481080399600609579081402674700583782062800945540148118085771),
        (false,32757709794108349431700475588461576696261101555223082645200348), (false,64124077466592986492831656819649321984641035618003242988653751), (false,93167991348461106064894947210120322709355410417758767713183766), (true,15262416888915511261535394135258437475487535210939391428912664),
        (true,89971621168162726372729065201370593436256956975532751712180602), (true,81656779854007447898238927026315461904535114410394501160043349), (true,54228060867516181726902677698126859046977132257920661848423315), (false,9654540629938243971323992506001645160094669940516614527012288),
        (true,71294727896071710176233870023906461096460492603667954635217017), (true,31336239471136795321358730333170199104663728966435107112656820), (true,80951825002015112813129054964990716609663521790473567847490541), (false,92170682286985137462799784522694515707113110573099369613058037),
        (true,8409091220604796496386276147148803365227852527605134023174694), (true,63783128287886685120284985312630294475462991202580166129636156), (true,53554255549359238285677277429783599242428463604965359274624083), (true,74297193999608721152276848421176984021685378906755372749264233),
        (false,56807560913231491985286939765420564882144257390993034448086824), (false,29812196602077356557670904455836998876713633339604999722166866), (false,92913959375346103528991609913841327905746330980890013186731772), (false,87849296692338635103273640726448933057448516076176422355073740),
        (false,17172620932263884181994720259553920182721773088007491764148258), (false,60189231666458522034647767933173573082133398196314832459924921), (false,5592667884188027526042726784991506099021666687700702324697874), (false,41735502341842344953443232049983925353249136364361456197715001),
        (false,14506585497456091839616508728817152495062113048419918181799436), (false,90303517357873749673070656659520687856804976359821686528290435), (false,52413399219389955318298865482450002459232661006166653981543094)] (by rfl) (by decide)
    · exact checked_ne_one (r := 63221658741807049267040691066550635688362357051848172807468675) [
        (true,43), (false,1849), (false,3418801), (false,11688200277601),
        (false,136614025729312093462315201), (false,18663392025969146670022260524972832947786731075670401), (false,87592761016296381965504828076558638382222267900926513325672336), (true,59153396141104587089918749356257490972522269076014773663756234),
        (false,16896129565315376512571881076584986966761152705616818948889784), (true,43126894155554077021331458437567527834650936883301864091225476), (true,78705286926940586352639350666992351720488765171822889339871116), (true,43503241045253448546511823502946424998534144790573110695850971),
        (false,56013924494056743124929554057655887910104099456467853215202081), (false,55034853388008357106019616501466554155019450419617355878681931), (false,32931988059462029065813438847153371024137244496481080610481669), (false,14283975553303160327025726827643923846089055322608459486424232),
        (true,80849668799502935678069981553071154454864432360984865446911008), (true,19845654949883695494153907479251926918853041366411951597429253), (false,18994005344970316940234692915171200408109362886870368277612940), (true,32372578868278931870056856145864561283469933216031599008594534),
        (false,84570282562013624916485502023501648576945037803478398932909112), (true,80359296259034459946215803328578807513001734680899620172254308), (true,10891571884838646701123437002651831659575119191721058588362719), (false,43280602305328892429478298527345551917657028971265719137319542),
        (false,21586567305505698010566815878961108177382765560349672602807901), (true,48045481538788825830942306790351922958489956322725541612004132), (true,9650884105986688353739298717976876031281762817677118207784795), (true,86737077114413384762216086404166886776318269897943987995435221),
        (true,13195480531735825353375145337814353267749630210835290377802309), (false,35798259165262558329715131097746442067808380111141327382469559), (false,34422906018036041803416692273018468284027558469620393834406584), (false,60330507688103057615610379698921183421319850858836880219668115),
        (true,2003138145382141308806284313267293828939096112009216865153632), (true,1204883950110341184507532118982529639124768445705091232593608), (false,52660511643871285991621757534698446563917863373495264093446146), (true,79098828237448443872837161281805640258831531164975907340352764),
        (true,53502789688923834989762153766096563050175228379302073568870682), (true,57040119953191864043884641021860797462111153551081979649056800), (false,74439140449669816081862519238258285603570790945021213490914180), (false,82905417756220185431460926863812852225289362475078294486868893),
        (false,57130624860820932343498538374245412792416407889164529337541379), (true,39505694043862307888269457213697030819816821267620742107725046), (false,48581088258921308433789204271374638396374542482252863157744984), (false,7881948476924203067926080339272842817740060642164476772028911),
        (true,23786105683490668335001872591905647565781451606708691704189419), (true,10190657596569449803074909183769969181321166149393356070228719), (false,33127340946641146305883710903204928870931823817950125446664991), (true,3558608696942678086367004349156689197915293289163618389676945),
        (true,60279304815957258698608201752436775182163534403920660156127131), (true,92280995369053329102750367690195508225445301239503678708235990), (true,17385148717971106382010720217966003168662228118881402838828453), (false,25136773466182213589713099221510561636605013175273824898074526),
        (true,60089021344525650347234252860072387139066952857944773587507366), (false,63243117742723804405108493183826825125203280821273282192239400), (true,53322661156876885939112456755610152068310251302656772871457814), (false,71103140433474089863952362414807618933087209295373678594912212),
        (false,92784111327936073922960467409872554410642383745029924118387781), (true,10519532146135048895649981992659266016871877346705206331437675), (false,50812561869589367328942593577571971281985183119219139512517254), (false,90544187476875549402785726459674693340518330443325433905955780),
        (true,27267621574269077869913067325853431525950148696316601050456976), (false,43271103905461961147736248194706604177744962331273052603059347), (false,59848982328352341957323466091281762192221092765594120598461106), (false,77084003312836866850078929891303287560250404332736671660395360),
        (false,56056200049093165197825260375685472727489701088599724917825572), (false,87064890981584025407162483759206228022014268965677802611940506), (false,42583191659513204892755390320062198771783278454436845733064657), (true,53710144354756372230929023357208688292422269106226104144445591),
        (true,30592425822314537322848722275124438828302170149960068003476194), (true,59056219908862788004166957284528166040090713555961377379800157), (false,47411984405163958802802992621736175068900139889082306085880323), (false,81422039415515164465011510885103354251672341775105124421714875),
        (false,9485381745064625274551643262408032290351139400301218723572317), (true,31184212600765406848145638843628127253102175481190441439890327), (true,43800090182800335637688813161058274081169335644363584883732156), (true,58089510563698030572358080459899378493801693044046530063104561),
        (false,89061095285906941347497311243014851176504365068422262367255445), (true,72095905552979349763117701970697668750151316099579065340143150), (false,92705716338667314889904624147991181378874848197184810002998638), (true,46815490411568930009641762494159274372779916717302654370252331),
        (true,14555513866560598705421416296088918336813785007939158164753159), (true,34831668451154564555554736595489971124457723449048931314276348), (false,62174263923444629861727449473616932025126320523393804431009409), (false,50615828993663760533709455341719042003552078683630113059521771),
        (false,61954462870288961044870194954212720340608083792362155803760122), (false,86094434846696819068938251992883404229956203635153480198799136), (true,37673385183162573744939884504749364155383551713953887808288833), (true,11490701130690518404950435660418923812468066394952479265002919),
        (false,46471762314506885396005866364404478507792410008781155056153628), (true,8277099046097979539301979035031777021116063767977084384515212), (false,76961666915635118773134970603962413621424471734938944393801723), (false,89950119204931877143165673989318006539885011592926896580062612),
        (false,60900826097126559009562206027593861790513022308645547683196760), (true,39068706845884684473838233836681746937121945282950930423505983), (false,27920163393757434743221202595376816501307833492849295402936511), (false,16979084043134109476390426832809980064509198693195030485132366),
        (false,91078205760007287278074623282673406353155662445161585794101306), (true,67554582051437918805672932646385018126418106205646395607668689), (false,38589508531275313932978156328448796550064271146319736027176022), (true,21178507611899160639819266316383104561746158770974379224968432),
        (false,74494286018701032048537088009456969945814524964457912190918), (false,80432986276253486291770041103213520052928439597114043437165512), (false,90303245883988649232154697058854435136199252168776736560460131), (false,44186840351006619142323464677670240115409082002585279913686121),
        (false,23147077079167853267456528515295381765455084436172472385319919), (false,38979712299432757367268776803967062664167376641319186960027303), (false,51439359131056075024275226620731325402403018180549626251206712), (true,40775043356946950482481866101511336727174459960511725468425558),
        (true,92317140937654677667463221880822204395394193005304872116163002), (false,40634576620057518983545282565400781997767573789581823913888282), (true,71701772972267012675009736845362090172210818422614440121005324), (true,76229354084597670246635523772144475765782574075988053680422340),
        (false,83317208288820436536319163614276833059314543268970077443306758), (false,22623066787403353556526937456181192274478674765631994145231933), (false,63494718714669878231575239488477455526872422746255139924151611), (true,74607396575194063794578151021540864041378200020880365412333019),
        (false,81802353107767434251225801555492143287257834330909524551514146), (false,69761748059391382038104112507718664999329063720201781090302927), (true,92782658074928224017906999290407624008096764924437430122830538), (false,88057071447322502494559476637137685299449826469769210473474043),
        (false,19585141770665194644289321499347061453037625396045698328941784), (true,15809434961047503604011873138454167310820515004479001671883904), (false,13015133428099144866472649485601707015908574319293206302712796), (true,61672561031158114973141183804052099274179137016255185576992269),
        (true,64127061928448390443370273232805049295279806764586306141880920), (true,44910259696845381087388306030974851331767902390044634772634933), (true,44411068377491322512990496478483261212913416224116478261589451), (false,39524334934052153656451331986333721717251658862711104260521066),
        (false,40638566644043685021817596843460701890975097957309845299297049), (false,6151746733574027639025128756914982726114810265186751619768975), (false,51382482565261157614953688029427453229489530250114600289318586), (true,62125419372804046940047146463464780505970907929495047057094923),
        (false,31102574406492895955807080628499602290031410213627289745166859), (true,64209630100765073096466905644542651654880069790276639325908757), (false,40083575409988846464794226788904019815096531790808063008982420), (true,51786283984334756573539379698154979213755425257216517461707586),
        (true,41928022369156332428917711608942907515107705245278262117093704), (true,59517104724360443946317850387097129844320166320383937152370857), (true,57376091241675810969738357461499850024731058514537486510562178), (false,63283304924834745657923878721229464297376056999549742581755376),
        (true,25104148461441616856069102230350819542689121775608798731734920), (false,78803189751191225206888276048825064368141477822551337485644866), (true,52451364140158961597887548577026923826471676923612897707576736), (false,19796041085481541230462783740107956088321443863555745689150991),
        (false,50285082086091834292007579322674831852999912940492645756345426), (false,6226202427414284729449146135061415506614774569782933947765483), (false,77893584154655786817729723788439828466697350944930154753390613), (false,241658182626430741905568506887950706441090399347281873424341),
        (true,65935064960504144757733113343244674919472481162638330430713173), (false,35803412175835369631391571384044483577924287484517967519685498), (true,64592696446396972669134873466299753810557484270826509545855644), (false,29833367433482814870190836063925413441144755124462628534742975),
        (false,51341491564451514838911657261386740606441136881709036908345825), (false,12705512071766355911972494388085575735345636709788054420603071), (false,7332774111969535672099517565034293261453486661743787084437954), (false,25352305146337313333575333490369196393970915412330995073481159),
        (false,81339384185307667387089629741333778986643828499696128198753133), (false,90386969030038476936094222623707055272072640265667243150910854), (false,21296539798538432561820415332251147574806648331138238745110394), (false,47517831842774290695477317346551358872314693672141578854697294),
        (false,73986611454633633801184093506489838270278665095504200440042578), (false,63221658741807049267040691066550635688362357051848172807468675)] (by rfl) (by decide)
    · exact checked_ne_one (r := 68100028649975611360377716467323995260385345866945090957664176) [
        (true,43), (false,1849), (false,3418801), (true,502592611936843),
        (true,10861771343660416614908294685907), (false,24516437006604634404776555490407711340937550612604707204132328), (false,1580601158554994853355984248675682527391564892670645691937107), (true,89726096556245738098947789244823700132764103705240220711699112),
        (false,86153558408725251580598031482074584093494487941195488847736021), (true,84913094557580848053006640189640346845925958074121041848645584), (false,74055839776371451153777568860891151737026870895608098707059324), (true,57207819513854479967034987610054981189243005026478244395508037),
        (false,62563364759445083903295111607522023891747297829936700960064660), (true,2011073536755595539279955742218183251790130038621694517948198), (false,1592562137757582294457789873207101332416702917475495149543749), (true,81729956467721674128636103314855257619165572905205820958196425),
        (false,72163774664004603944471356765285151720437153282640221851688110), (true,80981943854391936833851853955909142613683427551559104092060080), (false,68958441898306589519176409203681975359664893041679138076351397), (false,255049155863414095444726352079039858587324788539924268247728),
        (false,26912196988157065318507441750991272594937545076200940654032192), (false,82526360315451517606049875572517127357596079308325614877096872), (true,69322469274299501832741270878148365573576057724646001478202314), (true,27732979236880955169335510039852224154157682080148078366121264),
        (true,84159359637354022526972529786609406254917681288463094539471303), (true,21513790829298826364232951064756465888528768223602634142095252), (true,81772766645176753645773996307345428870787349410186717507280961), (true,18956644610101695045527498532794573767125731694662974237191765),
        (true,41983358341337811618594092396734841854596752839661666111480089), (false,86672592134138620818887604345106972454807213784928417927171193), (true,16241320266627424222776256587179769109309916691657553417324407), (false,34099321747267200385001461890386876379963542749257159693519421),
        (true,78841333667322860446855973574363836640736571371957923889240564), (true,10334964116603759422991246305780374170029910817360196281309250), (false,26518234801366803018483007651809848666766308265973277334660537), (false,89066057449221625586312570936171636667803999510531284177377406),
        (false,49017245960310969423446500028178715820138364204676351148886116), (true,69502410184534499614129930219833207745935448839281448082754000), (true,11821640856374916783010871514030055338695914808260229233261864), (false,69342153189854262678931093037349308804496263902606959792869715),
        (true,31307960415926279975486455083981247323298493787633723809922321), (true,38964785525825894345677917718420155407558880369583504658836810), (true,52376171078245706571589022385115782117758096498183023761159314), (true,31305415071386792311004783014345311569934693434785719684813455),
        (false,77235700899434504479844354836834545540335547171068142140731507), (true,29930124149718843240343385608312783553075524866026704153352976), (false,5488600891653192139920249927302397167274603808878421249171440), (false,29383123977005445959970085785157495991822400451466621379207334),
        (false,8179573834004578491960253377790545397210770726658883830786844), (true,11376699643952467940730861981657086357978006435924248955519641), (false,25693450226650246226670242792974459318716622159421315903690113), (true,25660752101955310406152136056284918065769893966457356959385237),
        (false,69089305135346253566622337557107572137307649313563992839025279), (false,21895966701571508661128446175117869135429445947084920301812504), (true,58538810684382620261543821942796282497406430976072878099113247), (true,48978525989798049281904308481618808114280152015308439085296672),
        (false,14539652205230674798450363267442404147317826951085738838890837), (false,78769915923554058846297896745698749998477660792313780549013099), (false,78507075111440193739261083539624166568219629916480845274657001), (false,3760429065654315951427217770930997403319965888727623404011453),
        (false,30683565060919717692097355936579530430030747287280802153069076), (false,12467723965203488973736400551333100307859522937687978698223323), (false,36473148852833513951248416655338683552216657257953455079593247), (false,11581536079535811685241052970842523191006361060304493291566679),
        (false,1758749300937503592087355718888446525059583098985408294467041), (false,4602681084371800270798452240776799704015108421082232726413999), (false,68100028649975611360377716467323995260385345866945090957664176)] (by rfl) (by decide)

end E1052FiveRank

namespace E1052FiveRank.F8Support

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1

theorem large_seed_residue {p a : ℕ} (hp : p.Prime) (hne : p ≠ 2)
    (ha : a % 512 = 256) (hd : p ∣ 2 ^ a + 1) : p % 512 = 1 := by
  have hm : a = (a / 256) * 256 := by omega
  have hd' : p ∣ (2 ^ (a / 256)) ^ (2 ^ 8) + 1 := by
    rw [← Nat.pow_mul]
    simpa only [show (2 : ℕ) ^ 8 = 256 from rfl, ← hm] using hd
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt (n := 8) hp hne hd'
  change p = k * 512 + 1 at hk
  omega

theorem forced_f8_support {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hfloor : ∀ q ∈ S, 128 ≤ q) (h3 : 3 ∣ n) (h5 : 5 ∣ n)
    (ha : padicValNat 2 n % 512 = 256)
    (hP : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321) (hR : Nat.Prime 6813678835133) (hV : Nat.Prime 6858383112618019943789085627966716441736433191317) :
    93461639715357977769163558199606896584051237541638188580280321 ∈ S ∨ ({6813678835133, 6858383112618019943789085627966716441736433191317} : Finset ℕ) ⊆ S := by
  have h2n := even_two_of_48 (n := n) (by omega : 48 ≤ padicValNat 2 n)
  have seed := ufac hn Nat.prime_two h2n
  rw [Nat.factorization_def n Nat.prime_two] at seed
  have hpF : 93461639715357977769163558199606896584051237541638188580280321 ∣ 2 ^ 256 + 1 := by decide +kernel
  have hpn : 93461639715357977769163558199606896584051237541638188580280321 ∣ n :=
    odd_dvd_of_two_mul hP (by decide +kernel) ((hpF.trans (layer (d := 256) ha)).trans seed)
  by_cases inside : 93461639715357977769163558199606896584051237541638188580280321 ∈ S
  · exact Or.inl inside
  · have pos := hP.factorization_pos_of_dvd hn.2.ne' hpn
    have less : ¬2 ≤ n.factorization 93461639715357977769163558199606896584051237541638188580280321 := fun h => inside
      ((hS _).mpr ⟨hP, by decide +kernel, (hP.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    have h1 : n.factorization 93461639715357977769163558199606896584051237541638188580280321 = 1 := by omega
    have succ : 93461639715357977769163558199606896584051237541638188580280321 + 1 ∣ 2*n := by simpa only [h1, pow_one] using ufac hn hP hpn
    have mark {x : ℕ} (hx : x.Prime) (hx2 : x ≠ 2) (hx5 : x ≠ 5)
        (hres : 3 ∣ 1+x) (hd : x ∣ 93461639715357977769163558199606896584051237541638188580280321+1) : x ∈ S :=
      mem_S_of_mod3_two hn hS hfloor h3 h5 hx hx2 hx5 (odd_dvd_of_two_mul hx hx2 (hd.trans succ)) hres
    refine Or.inr (Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_))
    · exact mark hR (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact mark hV (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cardinality_dichotomy {S : Finset ℕ} {a : ℕ} (ha : a % 512 = 256)
    (marked : ({13313, 39937, 1238926361552897} : Finset ℕ) ⊆ S)
    (allprime : ∀ z ∈ S, z.Prime ∧ z ≠ 2)
    (old : ∃ z ∈ S, z ∉ ({13313, 39937, 1238926361552897} : Finset ℕ) ∧ z % 3 = 2 ∧ z ∣ 2 ^ a + 1)
    (new : 93461639715357977769163558199606896584051237541638188580280321 ∈ S ∨ ({6813678835133, 6858383112618019943789085627966716441736433191317} : Finset ℕ) ⊆ S) :
    5 ≤ S.card ∧ (93461639715357977769163558199606896584051237541638188580280321 ∉ S → 6 ≤ S.card) := by
  obtain ⟨z,hz,oldoutside,hz3,hzdvd⟩ := old
  have hz512 := large_seed_residue (allprime z hz).1 (allprime z hz).2 ha hzdvd
  have five (hP : 93461639715357977769163558199606896584051237541638188580280321 ∈ S) : 5 ≤ S.card := by
    let T : Finset ℕ := {93461639715357977769163558199606896584051237541638188580280321, 13313, 39937, 1238926361552897}
    have hT : T ⊆ S := Finset.insert_subset hP marked
    have out : z ∉ T := by
      intro hm
      rcases Finset.mem_insert.mp hm with eq | inside
      · subst z
        exact (by decide +kernel : ¬ 93461639715357977769163558199606896584051237541638188580280321 % 3 = 2) hz3
      · exact oldoutside inside
    have hC : T.card = 4 := by decide +kernel
    have bound := Finset.card_le_card (Finset.insert_subset hz hT)
    rw [Finset.card_insert_of_notMem out, hC] at bound
    exact bound
  have six (hRV : ({6813678835133, 6858383112618019943789085627966716441736433191317} : Finset ℕ) ⊆ S) : 6 ≤ S.card := by
    let T : Finset ℕ := {6813678835133, 6858383112618019943789085627966716441736433191317, 13313, 39937, 1238926361552897}
    have hT : T ⊆ S := Finset.insert_subset (hRV (by simp)) (Finset.insert_subset (hRV (by simp)) marked)
    have out : z ∉ T := by
      intro hm
      rcases Finset.mem_insert.mp hm with eq | inside
      · subst z
        exact (by decide +kernel : ¬ 6813678835133 % 512 = 1) hz512
      rcases Finset.mem_insert.mp inside with eq | more
      · subst z
        exact (by decide +kernel : ¬ 6858383112618019943789085627966716441736433191317 % 512 = 1) hz512
      · exact oldoutside more
    have hC : T.card = 5 := by decide +kernel
    have bound := Finset.card_le_card (Finset.insert_subset hz hT)
    rw [Finset.card_insert_of_notMem out, hC] at bound
    exact bound
  rcases new with hp | hrv
  · exact ⟨five hp, fun no => (no hp).elim⟩
  · exact ⟨by have := six hrv; omega, fun _ => six hrv⟩

end E1052FiveRank.F8Support

namespace E1052FiveRank

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1

private theorem residual_progression {p : ℕ} (hp : p.Prime) (hne : p ≠ 2)
    (h3 : p % 3 = 2) (h512 : p % 512 = 1) (hbig : p ∣ 2 ^ 3328 + 1)
    (hc : p ∣ ((2 ^ 3328 + 1) / ((2 ^ 256 + 1) * 13313 * 39937) : ℕ)) : p % 39936 = 13313 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hzero : (2 : ZMod p) ^ 3328 + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff (2 ^ 3328 + 1) p).mpr hbig
  have hneg : (2 : ZMod p) ^ 3328 = -1 := by linear_combination hzero
  obtain ⟨t, ht⟩ := (ZMod.exists_sq_eq_two_iff hne).mpr (Or.inl (by omega))
  have twice : p ∣ (t.val ^ 13) ^ (2 ^ 9) + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, ZMod.natCast_zmod_val, ← pow_mul]
    change t ^ 6656 + 1 = 0
    calc
      t ^ 6656 + 1 = (t*t) ^ 3328 + 1 := by rw [← pow_two, ← pow_mul]
      _ = 0 := by rw [← ht]; exact hzero
  obtain ⟨j, hj⟩ := Nat.pow_pow_add_primeFactors_one_lt (n := 9) hp hne twice
  change p = j * 1024 + 1 at hj
  have dyadic : 1024 ∣ p-1 := ⟨j, by omega⟩
  have hthirteen : ((2 : ZMod p)^512)^13 = 1 := by
    calc
      ((2 : ZMod p)^512)^13 = ((2 : ZMod p)^3328)^2 := by simp only [← pow_mul]
      _ = 1 := by rw [hneg]; norm_num
  have nontrivial : (2 : ZMod p)^512 ≠ 1 := by
    intro h
    have divisor : p ∣ 2 ^ 512 - 1 := by
      apply (ZMod.natCast_eq_zero_iff _ p).mp
      rw [Nat.cast_sub (by decide +kernel : 1 ≤ 2 ^ 512)]
      simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] using h
    have both := Nat.dvd_gcd hc divisor
    rw [show Nat.gcd ((2 ^ 3328 + 1) / ((2 ^ 256 + 1) * 13313 * 39937) : ℕ) (2 ^ 512 - 1) = 1 by decide +kernel] at both
    exact hp.not_dvd_one both
  have nonzero : (2 : ZMod p)^512 ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 13 ≠ 0)] at hthirteen
    exact zero_ne_one hthirteen
  have ord : orderOf ((2 : ZMod p)^512) = 13 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp (orderOf_dvd_of_pow_eq_one hthirteen) with h | h
    · exact (nontrivial (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have oddPart : 13 ∣ p-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one nonzero
  have combined := Nat.lcm_dvd dyadic oddPart
  change 13312 ∣ p-1 at combined
  obtain ⟨k,hk⟩ := combined
  have formula : p = 13312*k+1 := by have := hp.one_lt; omega
  have congruence : (k%3+1)%3 = 2 := by
    calc
      (k%3+1)%3 = (13312*k+1)%3 := by
        rw [Nat.add_mod (13312*k) 1 3, Nat.mul_mod 13312 k 3]
        simp
      _ = 2 := formula ▸ h3
  have modk : k%3 = 1 := by omega
  have kr : k = 3*(k/3)+1 := by omega
  have pr : p = 39936*(k/3)+13313 := by omega
  rw [pr, Nat.add_mod, Nat.mul_mod]
  norm_num

theorem classify_five {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hfloor : ∀ q ∈ S, 128 ≤ q) (h3 : 3 ∣ n) (h5 : 5 ∣ n)
    (marked : ({13313, 39937, 1238926361552897} : Finset ℕ) ⊆ S)
    (ha : padicValNat 2 n % 512 = 256) (h13 : 13 ∣ padicValNat 2 n) :
    (S.card = 5 ∧ (∃ u : ℕ, u.Prime ∧ u % 39936 = 13313 ∧ u ∣ ((2 ^ 3328 + 1) / ((2 ^ 256 + 1) * 13313 * 39937) : ℕ) ∧ S = {u, 93461639715357977769163558199606896584051237541638188580280321, 13313, 39937, 1238926361552897})) ∨ 6 ≤ S.card := by
  classical
  have force := E1052FiveRank.F8Support.forced_f8_support hn hS hfloor h3 h5 ha
    prime_93461639715357977769163558199606896584051237541638188580280321 prime_6813678835133 prime_6858383112618019943789085627966716441736433191317
  have h2n := even_two_of_48 (n := n) (by omega : 48 ≤ padicValNat 2 n)
  have seed := ufac hn Nat.prime_two h2n
  rw [Nat.factorization_def _ Nat.prime_two] at seed
  obtain ⟨u, hu, hu2, hu5, h3u, hd, sep⟩ := exists_prime_cofactor_3328
  have hdu := hd.trans (seed_3328_dvd ha h13)
  have hun := odd_dvd_of_two_mul hu hu2 (hdu.trans seed)
  have hum := mem_S_of_mod3_two hn hS hfloor h3 h5 hu hu2 hu5 hun (dvd_one_add_of_mod3_two h3u)
  have outside : u ∉ ({13313, 39937, 1238926361552897} : Finset ℕ) := by
    intro mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with h | h | h <;> subst u <;> exact sep (by decide +kernel)
  have hold : ∃ z ∈ S, z ∉ ({13313, 39937, 1238926361552897} : Finset ℕ) ∧ z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1 :=
    ⟨u, hum, outside, h3u, hdu⟩
  have allprime (z : ℕ) (hz : z ∈ S) : z.Prime ∧ z ≠ 2 :=
    ⟨((hS z).mp hz).1, ((hS z).mp hz).2.1⟩
  obtain ⟨five, six⟩ := E1052FiveRank.F8Support.cardinality_dichotomy ha marked allprime hold force
  by_cases large : 6 ≤ S.card
  · exact Or.inr large
  · have size : S.card = 5 := by omega
    have hP : 93461639715357977769163558199606896584051237541638188580280321 ∈ S := by by_contra absent; exact large (six absent)
    have outsideP : u ≠ 93461639715357977769163558199606896584051237541638188580280321 := by
      intro e
      exact (by decide +kernel : ¬ 93461639715357977769163558199606896584051237541638188580280321 % 3 = 2) (e ▸ h3u)
    have outsideFour : u ∉ ({93461639715357977769163558199606896584051237541638188580280321, 13313, 39937, 1238926361552897} : Finset ℕ) := by
      intro h
      rcases Finset.mem_insert.mp h with equal | hm
      · exact outsideP equal
      · exact outside hm
    have fixedCard : ({93461639715357977769163558199606896584051237541638188580280321, 13313, 39937, 1238926361552897} : Finset ℕ).card = 4 := by decide +kernel
    have supportCard : (insert u ({93461639715357977769163558199606896584051237541638188580280321, 13313, 39937, 1238926361552897} : Finset ℕ)).card = 5 := by rw [Finset.card_insert_of_notMem outsideFour, fixedCard]
    have supportSub : insert u ({93461639715357977769163558199606896584051237541638188580280321, 13313, 39937, 1238926361552897} : Finset ℕ) ⊆ S := Finset.insert_subset hum (Finset.insert_subset hP marked)
    have eqS : S = {u, 93461639715357977769163558199606896584051237541638188580280321, 13313, 39937, 1238926361552897} := (Finset.eq_of_subset_of_card_le supportSub (by omega)).symm
    have noNamed (z : ℕ) (hz : z ∈ ({13313, 39937, 1238926361552897} : Finset ℕ)) : ¬u ∣ z := by
      intro h
      have e := (Nat.prime_dvd_prime_iff_eq hu (allprime z (marked hz)).1).mp h
      exact outside (e.symm ▸ hz)
    have noP : ¬u ∣ 93461639715357977769163558199606896584051237541638188580280321 := fun h => outsideP ((Nat.prime_dvd_prime_iff_eq hu prime_93461639715357977769163558199606896584051237541638188580280321).mp h)
    have hAB : ¬u ∣ 93461639715357977769163558199606896584051237541638188580280321 * 1238926361552897 * 13313 * 39937 := by
      intro h
      rcases hu.dvd_mul.mp h with h | h
      · rcases hu.dvd_mul.mp h with h | h
        · rcases hu.dvd_mul.mp h with h | h
          · exact noP h
          · exact noNamed 1238926361552897 (by simp) h
        · exact noNamed 13313 (by simp) h
      · exact noNamed 39937 (by simp) h
    have factorization : 2 ^ 3328 + 1 = (93461639715357977769163558199606896584051237541638188580280321 * 1238926361552897 * 13313 * 39937) * ((2 ^ 3328 + 1) / ((2 ^ 256 + 1) * 13313 * 39937) : ℕ) := by decide +kernel
    have hproduct : u ∣ (93461639715357977769163558199606896584051237541638188580280321 * 1238926361552897 * 13313 * 39937) * ((2 ^ 3328 + 1) / ((2 ^ 256 + 1) * 13313 * 39937) : ℕ) := factorization ▸ hd
    have residual := (hu.dvd_mul.mp hproduct).resolve_left hAB
    have mod512 := E1052FiveRank.F8Support.large_seed_residue hu hu2 ha hdu
    have progression := residual_progression hu hu2 h3u mod512 hd residual
    exact Or.inl ⟨size, u, hu, progression, residual, eqS⟩

end E1052FiveRank

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-- The repeated support has exactly five classified members. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
  ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
  (∀ z ∈ S, 5815 ≤ z ∧ S.card + 3 ≤ z) →
  ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
  3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
  (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
    ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
    (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
    ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
  (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
  (∀ U : Finset ℕ, U ⊆ n.primeFactors →
    (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ q ∈ U, n.factorization q = 1) →
    4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
  5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
  4 ≤ S.card → S.card ≤ 16 →
  ({13313, 39937, 1238926361552897} : Finset ℕ) ⊆ S →
  (∃ r ∈ S, r ∉ ({13313, 39937, 1238926361552897} : Finset ℕ) ∧
    r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2 ^ padicValNat 2 n + 1) →
  13313 ∣ 2 ^ padicValNat 2 n + 1 →
  padicValNat 2 n % 512 = 256 → 13 ∣ padicValNat 2 n →
  (n.factorization 1238926361552897 % 16 = 8 ∨ 64 ∣ n.factorization 1238926361552897) →
  n.factorization 13313 % 128 = 64 →
  n.factorization 39937 % 128 = 64 →
  ∀ p q r s : ℕ, [p,q,r,s].Nodup →
  p ∣ ((13313 ^ 64 + 1) / 2 : ℕ) → q ∣ ((13313 ^ 64 + 1) / 2 : ℕ) → r ∣ ((39937 ^ 64 + 1) / 2 : ℕ) → s ∣ ((39937 ^ 64 + 1) / 2 : ℕ) →
  (∀ x ∈ [p,q,r,s], x.Prime ∧ x ∣ n ∧ 12582913 < x ∧ x % 128 = 1 ∧ ¬x ∣ (2 * 3 * 5 * 7 * 19 * 31 * 223 * 607 * (2 ^ 3328 + 1) : ℕ)) →
  (∀ x ∈ [p,q,r,s], n.factorization x = 1 ∧ x+1 ∣ 2*n) →
  S.card = 5 → (∃ u : ℕ, u.Prime ∧ u % 39936 = 13313 ∧ u ∣ (2^3328+1)/((2^256+1)*13313*39937) ∧ S = {u, 93461639715357977769163558199606896584051237541638188580280321, 13313, 39937, 1238926361552897}) →
  padicValNat 2 n ≤ A

/-- At least six odd primes repeat. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 5815 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    4 ≤ S.card → S.card ≤ 16 →
    ({13313, 39937, 1238926361552897} : Finset ℕ) ⊆ S →
    (∃ r ∈ S, r ∉ ({13313, 39937, 1238926361552897} : Finset ℕ) ∧
      r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2 ^ padicValNat 2 n + 1) →
    13313 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n % 512 = 256 → 13 ∣ padicValNat 2 n →
    (n.factorization 1238926361552897 % 16 = 8 ∨ 64 ∣ n.factorization 1238926361552897) →
    n.factorization 13313 % 128 = 64 →
    n.factorization 39937 % 128 = 64 →
    ∀ p q r s : ℕ, [p,q,r,s].Nodup →
    p ∣ ((13313 ^ 64 + 1) / 2 : ℕ) → q ∣ ((13313 ^ 64 + 1) / 2 : ℕ) → r ∣ ((39937 ^ 64 + 1) / 2 : ℕ) → s ∣ ((39937 ^ 64 + 1) / 2 : ℕ) →
    (∀ x ∈ [p,q,r,s], x.Prime ∧ x ∣ n ∧ 12582913 < x ∧ x % 128 = 1 ∧ ¬x ∣ (2 * 3 * 5 * 7 * 19 * 31 * 223 * 607 * (2 ^ 3328 + 1) : ℕ)) →
    (∀ x ∈ [p,q,r,s], n.factorization x = 1 ∧ x+1 ∣ 2*n) →
    6 ≤ S.card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  rintro ⟨A1, step1⟩ ⟨A2, step2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hnsf S hS hfloor hadm h3 h5 h7 h19 h31 h223 h607 hEnl hSmall hBudget hthick h4 h16 hmarked hr h13 ha513 h13a hF hA hB
  intro p q r s hnodup hpa hqa hrb hsb all simple
  rcases E1052FiveRank.classify_five hn hS (fun z hz => le_trans (by decide : 128 ≤ 5815) (hfloor z hz).1)
      h3 h5 hmarked ha513 h13a with ⟨size, classified⟩ | six
  · exact (step1 n hn hnsf S hS hfloor hadm h3 h5 h7 h19 h31 h223 h607 hEnl hSmall hBudget hthick h4 h16 hmarked hr h13 ha513 h13a hF hA hB p q r s hnodup hpa hqa hrb hsb all simple size classified).trans (le_max_left _ _)
  · exact (step2 n hn hnsf S hS hfloor hadm h3 h5 h7 h19 h31 h223 h607 hEnl hSmall hBudget hthick h4 h16 hmarked hr h13 ha513 h13a hF hA hB p q r s hnodup hpa hqa hrb hsb all simple six).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
