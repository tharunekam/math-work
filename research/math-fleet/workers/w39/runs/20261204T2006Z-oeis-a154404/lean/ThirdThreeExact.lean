import ThirdThreeUpper
import PrattSteps
import WitnessLower

namespace HouZengExactN436077899932483

open HouZengCertificate HouZengPratt OMA.S_oeis_a154404

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private theorem prime2 : Nat.Prime 2 := by norm_num
private theorem prime3 : Nat.Prime 3 := by norm_num
private theorem prime5 : Nat.Prime 5 := by norm_num
private theorem prime7 : Nat.Prime 7 := by norm_num
private theorem prime11 : Nat.Prime 11 := by norm_num
private theorem prime13 : Nat.Prime 13 := by norm_num
private theorem prime23 : Nat.Prime 23 := by norm_num
private theorem prime37 : Nat.Prime 37 := by norm_num
private theorem prime43 : Nat.Prime 43 := by norm_num
private theorem prime59 : Nat.Prime 59 := by norm_num
private theorem prime167 : Nat.Prime 167 := by norm_num
private theorem prime193 : Nat.Prime 193 := by norm_num
private theorem prime577 : Nat.Prime 577 := by norm_num
private theorem prime757 : Nat.Prime 757 := by norm_num
private theorem prime19489 : Nat.Prime 19489 := by norm_num
private theorem prime26267 : Nat.Prime 26267 := by norm_num
private theorem prime45641 : Nat.Prime 45641 := by norm_num
private theorem power91283_1 : (2 : ZMod 91283) ^ 91282 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (true, 32), (true, 2048), (false, 86569), (false, 40027), (true, 14309), (false, 90995), (false, 82944), (true, 53833), (false, 30488), (false, 74638), (true, 24240), (false, 80212), (false, 65255), (true, 91282), (false, 1)]
  exact chain_sound 91283 2 0 1 steps (by simp) (by decide)

private theorem power91283_2 : (2 : ZMod 91283) ^ 45641 = (91282 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (true, 32), (true, 2048), (false, 86569), (false, 40027), (true, 14309), (false, 90995), (false, 82944), (true, 53833), (false, 30488), (false, 74638), (true, 24240), (false, 80212), (false, 65255), (true, 91282)]
  exact chain_sound 91283 2 0 1 steps (by simp) (by decide)

private theorem power91283_45641 : (2 : ZMod 91283) ^ 2 = (4 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4)]
  exact chain_sound 91283 2 0 1 steps (by simp) (by decide)

theorem prime91283 : Nat.Prime 91283 := by
  apply lucas_primality 91283 (2 : ZMod 91283) power91283_1
  intro q hq hd
  change q ∣ (2 * 45641) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime45641] at hd
  rcases hd with h | h
  · subst q
    change (2 : ZMod 91283) ^ 45641 ≠ 1
    rw [power91283_2]
    decide
  · subst q
    change (2 : ZMod 91283) ^ 2 ≠ 1
    rw [power91283_45641]
    decide

private theorem power467737_1 : (10 : ZMod 467737) ^ 467736 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 10), (true, 1000), (true, 177523), (false, 167417), (false, 247638), (true, 19373), (false, 188055), (false, 23929), (false, 86953), (true, 426988), (true, 146510), (false, 261433), (false, 79838), (false, 254145), (true, 190161), (true, 374877), (false, 248005), (false, 467736), (false, 1)]
  exact chain_sound 467737 10 0 1 steps (by simp) (by decide)

private theorem power467737_2 : (10 : ZMod 467737) ^ 233868 = (467736 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 10), (true, 1000), (true, 177523), (false, 167417), (false, 247638), (true, 19373), (false, 188055), (false, 23929), (false, 86953), (true, 426988), (true, 146510), (false, 261433), (false, 79838), (false, 254145), (true, 190161), (true, 374877), (false, 248005), (false, 467736)]
  exact chain_sound 467737 10 0 1 steps (by simp) (by decide)

private theorem power467737_3 : (10 : ZMod 467737) ^ 155912 = (421792 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 10), (false, 100), (false, 10000), (true, 446031), (true, 457296), (false, 31760), (false, 256628), (false, 93047), (false, 400076), (true, 350335), (false, 423425), (false, 461155), (false, 290920), (false, 242672), (true, 209782), (false, 48668), (false, 421793), (false, 421792)]
  exact chain_sound 467737 10 0 1 steps (by simp) (by decide)

private theorem power467737_19489 : (10 : ZMod 467737) ^ 24 = (356721 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 10), (true, 1000), (false, 64526), (false, 277639), (false, 356721)]
  exact chain_sound 467737 10 0 1 steps (by simp) (by decide)

theorem prime467737 : Nat.Prime 467737 := by
  apply lucas_primality 467737 (10 : ZMod 467737) power467737_1
  intro q hq hd
  change q ∣ (2 * (2 * (2 * (3 * 19489)))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime3, Nat.prime_dvd_prime_iff_eq hq prime19489] at hd
  rcases hd with h | h | h | h | h
  · subst q
    change (10 : ZMod 467737) ^ 233868 ≠ 1
    rw [power467737_2]
    decide
  · subst q
    change (10 : ZMod 467737) ^ 233868 ≠ 1
    rw [power467737_2]
    decide
  · subst q
    change (10 : ZMod 467737) ^ 233868 ≠ 1
    rw [power467737_2]
    decide
  · subst q
    change (10 : ZMod 467737) ^ 155912 ≠ 1
    rw [power467737_3]
    decide
  · subst q
    change (10 : ZMod 467737) ^ 24 ≠ 1
    rw [power467737_19489]
    decide

private theorem power1733623_1 : (10 : ZMod 1733623) ^ 1733622 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 10), (true, 1000), (false, 1000000), (true, 1392282), (false, 343697), (false, 290212), (true, 1323580), (true, 85563), (true, 1104023), (false, 1527427), (false, 1419964), (true, 765671), (true, 715476), (true, 1468753), (true, 346983), (true, 320981), (true, 1075579), (false, 1020242), (true, 1382944), (true, 1733622), (false, 1)]
  exact chain_sound 1733623 10 0 1 steps (by simp) (by decide)

private theorem power1733623_2 : (10 : ZMod 1733623) ^ 866811 = (1733622 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 10), (true, 1000), (false, 1000000), (true, 1392282), (false, 343697), (false, 290212), (true, 1323580), (true, 85563), (true, 1104023), (false, 1527427), (false, 1419964), (true, 765671), (true, 715476), (true, 1468753), (true, 346983), (true, 320981), (true, 1075579), (false, 1020242), (true, 1382944), (true, 1733622)]
  exact chain_sound 1733623 10 0 1 steps (by simp) (by decide)

private theorem power1733623_3 : (10 : ZMod 1733623) ^ 577874 = (1674197 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 10), (false, 100), (false, 10000), (false, 1183489), (true, 93687), (true, 940823), (false, 1620481), (true, 399320), (false, 1286106), (false, 1602706), (false, 663911), (true, 74758), (false, 1291635), (true, 843890), (false, 540799), (true, 1447649), (false, 930897), (false, 431829), (true, 1674198), (false, 1674197)]
  exact chain_sound 1733623 10 0 1 steps (by simp) (by decide)

private theorem power1733623_11 : (10 : ZMod 1733623) ^ 157602 = (1408028 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 10), (false, 100), (false, 10000), (true, 1433152), (true, 700585), (false, 1199334), (false, 1171472), (true, 1048837), (true, 198308), (true, 386451), (true, 351676), (false, 1077779), (true, 694584), (false, 455632), (false, 898797), (false, 668046), (true, 1027621), (false, 1408028)]
  exact chain_sound 1733623 10 0 1 steps (by simp) (by decide)

private theorem power1733623_26267 : (10 : ZMod 1733623) ^ 66 = (442756 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 10), (false, 100), (false, 10000), (false, 1183489), (false, 182731), (true, 1725695), (false, 442756)]
  exact chain_sound 1733623 10 0 1 steps (by simp) (by decide)

theorem prime1733623 : Nat.Prime 1733623 := by
  apply lucas_primality 1733623 (10 : ZMod 1733623) power1733623_1
  intro q hq hd
  change q ∣ (2 * (3 * (11 * 26267))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime3, Nat.prime_dvd_prime_iff_eq hq prime11, Nat.prime_dvd_prime_iff_eq hq prime26267] at hd
  rcases hd with h | h | h | h
  · subst q
    change (10 : ZMod 1733623) ^ 866811 ≠ 1
    rw [power1733623_2]
    decide
  · subst q
    change (10 : ZMod 1733623) ^ 577874 ≠ 1
    rw [power1733623_3]
    decide
  · subst q
    change (10 : ZMod 1733623) ^ 157602 ≠ 1
    rw [power1733623_11]
    decide
  · subst q
    change (10 : ZMod 1733623) ^ 66 ≠ 1
    rw [power1733623_26267]
    decide

private theorem power5379739_1 : (3 : ZMod 5379739) ^ 5379738 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (false, 59049), (false, 713529), (true, 3822294), (false, 2068488), (false, 1685969), (false, 4153270), (false, 2765910), (true, 849450), (false, 2429386), (true, 431839), (true, 4947675), (false, 2356796), (true, 350776), (false, 3791507), (false, 1964809), (true, 1796328), (true, 5177806), (false, 3894608), (true, 5379738), (false, 1)]
  exact chain_sound 5379739 3 0 1 steps (by simp) (by decide)

private theorem power5379739_2 : (3 : ZMod 5379739) ^ 2689869 = (5379738 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (false, 59049), (false, 713529), (true, 3822294), (false, 2068488), (false, 1685969), (false, 4153270), (false, 2765910), (true, 849450), (false, 2429386), (true, 431839), (true, 4947675), (false, 2356796), (true, 350776), (false, 3791507), (false, 1964809), (true, 1796328), (true, 5177806), (false, 3894608), (true, 5379738)]
  exact chain_sound 5379739 3 0 1 steps (by simp) (by decide)

private theorem power5379739_3 : (3 : ZMod 5379739) ^ 1793246 = (3152042 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (true, 27), (false, 729), (true, 1594323), (true, 363613), (false, 1948105), (true, 3956771), (false, 1004726), (true, 1150219), (true, 1201853), (true, 4414761), (false, 3516974), (false, 4828137), (true, 3223604), (true, 1626474), (false, 956033), (true, 3500096), (true, 885069), (true, 4637174), (true, 3152043), (false, 3152042)]
  exact chain_sound 5379739 3 0 1 steps (by simp) (by decide)

private theorem power5379739_7 : (3 : ZMod 5379739) ^ 768534 = (2452192 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (true, 177147), (true, 3126066), (false, 3502334), (true, 1660968), (true, 765739), (true, 1590143), (false, 2114103), (true, 5151875), (false, 2141407), (false, 4352656), (false, 2607596), (false, 2562075), (true, 5054422), (false, 924881), (true, 3773137), (true, 5098175), (false, 2452192)]
  exact chain_sound 5379739 3 0 1 steps (by simp) (by decide)

private theorem power5379739_13 : (3 : ZMod 5379739) ^ 413826 = (1113600 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (true, 27), (false, 729), (false, 531441), (true, 1235899), (false, 3942626), (true, 3639573), (false, 3320541), (false, 2262621), (false, 2701678), (false, 912393), (true, 520767), (false, 245560), (false, 3598888), (false, 4207094), (false, 2729191), (false, 3540204), (true, 2720373), (false, 1113600)]
  exact chain_sound 5379739 3 0 1 steps (by simp) (by decide)

private theorem power5379739_59 : (3 : ZMod 5379739) ^ 91182 = (4942782 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (true, 177147), (false, 1042022), (false, 986897), (true, 4802496), (false, 4586606), (false, 1694680), (false, 4295423), (false, 4609145), (true, 3945787), (false, 1396419), (true, 2983388), (true, 4563554), (true, 3039216), (false, 4942782)]
  exact chain_sound 5379739 3 0 1 steps (by simp) (by decide)

private theorem power5379739_167 : (3 : ZMod 5379739) ^ 32214 = (3559468 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (true, 27), (true, 2187), (true, 3589429), (true, 2553958), (false, 4636780), (true, 5246497), (true, 875592), (true, 375939), (false, 4388191), (true, 1225033), (false, 758344), (true, 1468403), (true, 2418671), (false, 3559468)]
  exact chain_sound 5379739 3 0 1 steps (by simp) (by decide)

theorem prime5379739 : Nat.Prime 5379739 := by
  apply lucas_primality 5379739 (3 : ZMod 5379739) power5379739_1
  intro q hq hd
  change q ∣ (2 * (3 * (7 * (13 * (59 * 167))))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime3, Nat.prime_dvd_prime_iff_eq hq prime7, Nat.prime_dvd_prime_iff_eq hq prime13, Nat.prime_dvd_prime_iff_eq hq prime59, Nat.prime_dvd_prime_iff_eq hq prime167] at hd
  rcases hd with h | h | h | h | h | h
  · subst q
    change (3 : ZMod 5379739) ^ 2689869 ≠ 1
    rw [power5379739_2]
    decide
  · subst q
    change (3 : ZMod 5379739) ^ 1793246 ≠ 1
    rw [power5379739_3]
    decide
  · subst q
    change (3 : ZMod 5379739) ^ 768534 ≠ 1
    rw [power5379739_7]
    decide
  · subst q
    change (3 : ZMod 5379739) ^ 413826 ≠ 1
    rw [power5379739_13]
    decide
  · subst q
    change (3 : ZMod 5379739) ^ 91182 ≠ 1
    rw [power5379739_59]
    decide
  · subst q
    change (3 : ZMod 5379739) ^ 32214 ≠ 1
    rw [power5379739_167]
    decide

private theorem power1957947083_1 : (5 : ZMod 1957947083) ^ 1957947082 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (true, 125), (true, 78125), (false, 229674376), (true, 1138565458), (false, 1598264179), (false, 1298448707), (true, 1016320411), (false, 513578842), (true, 934403029), (true, 1565620633), (false, 240347658), (false, 81844584), (true, 1605819786), (true, 1726222942), (true, 1116585126), (true, 561905953), (true, 567953335), (false, 1781940840), (false, 1323789807), (true, 407949190), (true, 1871175063), (false, 49849750), (true, 574678642), (true, 1687833563), (false, 1575932630), (false, 778773283), (true, 1848370038), (false, 682910778), (true, 1957947082), (false, 1)]
  exact chain_sound 1957947083 5 0 1 steps (by simp) (by decide)

private theorem power1957947083_2 : (5 : ZMod 1957947083) ^ 978973541 = (1957947082 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (true, 125), (true, 78125), (false, 229674376), (true, 1138565458), (false, 1598264179), (false, 1298448707), (true, 1016320411), (false, 513578842), (true, 934403029), (true, 1565620633), (false, 240347658), (false, 81844584), (true, 1605819786), (true, 1726222942), (true, 1116585126), (true, 561905953), (true, 567953335), (false, 1781940840), (false, 1323789807), (true, 407949190), (true, 1871175063), (false, 49849750), (true, 574678642), (true, 1687833563), (false, 1575932630), (false, 778773283), (true, 1848370038), (false, 682910778), (true, 1957947082)]
  exact chain_sound 1957947083 5 0 1 steps (by simp) (by decide)

private theorem power1957947083_7 : (5 : ZMod 1957947083) ^ 279706726 = (732108328 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (false, 25), (false, 625), (false, 390625), (false, 1825965234), (true, 868620121), (false, 1148301080), (true, 687676374), (false, 954243417), (true, 1435444034), (false, 929535676), (true, 202552303), (true, 1095818316), (true, 1225845551), (true, 317709961), (true, 1670180194), (true, 1911423585), (true, 797390373), (true, 1872886758), (false, 252830318), (false, 1731213393), (false, 172076069), (true, 1902257257), (true, 1295905103), (false, 717578885), (false, 341362630), (true, 78330959), (true, 729558424), (false, 732108328)]
  exact chain_sound 1957947083 5 0 1 steps (by simp) (by decide)

private theorem power1957947083_13 : (5 : ZMod 1957947083) ^ 150611314 = (100270608 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (false, 25), (false, 625), (false, 390625), (true, 1298037838), (true, 178085112), (true, 1481818944), (true, 1436549971), (true, 839576359), (false, 1597233648), (true, 18697611), (false, 1373649339), (false, 197444794), (false, 1177633562), (true, 926243416), (false, 1635740885), (false, 842057557), (true, 277578484), (false, 1761884455), (true, 306819989), (false, 688379774), (true, 1340333258), (true, 155419856), (true, 1225128381), (false, 878784799), (false, 798166973), (true, 1471144111), (false, 100270608)]
  exact chain_sound 1957947083 5 0 1 steps (by simp) (by decide)

private theorem power1957947083_23 : (5 : ZMod 1957947083) ^ 85128134 = (1260133939 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (false, 25), (true, 3125), (false, 9765625), (false, 1703068944), (false, 459003428), (true, 800450699), (false, 458117397), (false, 449695473), (true, 1181374430), (false, 1169255535), (true, 897828564), (true, 1754905910), (true, 1129560617), (true, 356876117), (false, 1450542859), (false, 949360304), (true, 944460701), (true, 1765203738), (true, 1646405464), (true, 1904839390), (false, 366826583), (false, 1951652450), (false, 1387433101), (true, 1351332468), (true, 248223473), (false, 1260133939)]
  exact chain_sound 1957947083 5 0 1 steps (by simp) (by decide)

private theorem power1957947083_467737 : (5 : ZMod 1957947083) ^ 4186 = (1477471497 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (false, 25), (false, 625), (false, 390625), (false, 1825965234), (false, 1348492274), (true, 229660216), (false, 1916457764), (true, 1723925334), (true, 1083714547), (false, 1650685102), (true, 1876309861), (false, 1477471497)]
  exact chain_sound 1957947083 5 0 1 steps (by simp) (by decide)

theorem prime1957947083 : Nat.Prime 1957947083 := by
  apply lucas_primality 1957947083 (5 : ZMod 1957947083) power1957947083_1
  intro q hq hd
  change q ∣ (2 * (7 * (13 * (23 * 467737)))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime7, Nat.prime_dvd_prime_iff_eq hq prime13, Nat.prime_dvd_prime_iff_eq hq prime23, Nat.prime_dvd_prime_iff_eq hq prime467737] at hd
  rcases hd with h | h | h | h | h
  · subst q
    change (5 : ZMod 1957947083) ^ 978973541 ≠ 1
    rw [power1957947083_2]
    decide
  · subst q
    change (5 : ZMod 1957947083) ^ 279706726 ≠ 1
    rw [power1957947083_7]
    decide
  · subst q
    change (5 : ZMod 1957947083) ^ 150611314 ≠ 1
    rw [power1957947083_13]
    decide
  · subst q
    change (5 : ZMod 1957947083) ^ 85128134 ≠ 1
    rw [power1957947083_23]
    decide
  · subst q
    change (5 : ZMod 1957947083) ^ 4186 ≠ 1
    rw [power1957947083_467737]
    decide

private theorem power435648572747561_1 : (3 : ZMod 435648572747561) ^ 435648572747560 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (true, 27), (false, 729), (false, 531441), (false, 282429536481), (true, 10715349175585), (true, 275100879675816), (false, 389055612001639), (false, 210255930149717), (false, 319779052297792), (false, 59572072747169), (true, 157473548556911), (true, 129106370276725), (true, 258918249540019), (false, 151676282920921), (false, 103729637957910), (false, 148716107629831), (false, 274051978263245), (true, 307269481797246), (false, 145067796361419), (true, 215959654080696), (false, 364424544462430), (true, 430674596900227), (true, 36780863339051), (false, 308041687919580), (false, 268833231800320), (true, 389751679042098), (true, 254138799641195), (false, 309884950562833), (true, 97609985164596), (true, 5617838744146), (false, 85296872963949), (false, 257347447464199), (true, 166559377418173), (true, 382891926506187), (true, 2434998454276), (false, 411350316847768), (true, 122637493554585), (true, 228922172289538), (true, 424459982623593), (true, 228969549236166), (false, 362688650876315), (false, 326336732913336), (true, 80053597137335), (false, 121959126552645), (true, 314849487106946), (false, 252400343696595), (false, 435648572747560), (false, 1)]
  exact chain_sound 435648572747561 3 0 1 steps (by simp) (by decide)

private theorem power435648572747561_2 : (3 : ZMod 435648572747561) ^ 217824286373780 = (435648572747560 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (true, 27), (false, 729), (false, 531441), (false, 282429536481), (true, 10715349175585), (true, 275100879675816), (false, 389055612001639), (false, 210255930149717), (false, 319779052297792), (false, 59572072747169), (true, 157473548556911), (true, 129106370276725), (true, 258918249540019), (false, 151676282920921), (false, 103729637957910), (false, 148716107629831), (false, 274051978263245), (true, 307269481797246), (false, 145067796361419), (true, 215959654080696), (false, 364424544462430), (true, 430674596900227), (true, 36780863339051), (false, 308041687919580), (false, 268833231800320), (true, 389751679042098), (true, 254138799641195), (false, 309884950562833), (true, 97609985164596), (true, 5617838744146), (false, 85296872963949), (false, 257347447464199), (true, 166559377418173), (true, 382891926506187), (true, 2434998454276), (false, 411350316847768), (true, 122637493554585), (true, 228922172289538), (true, 424459982623593), (true, 228969549236166), (false, 362688650876315), (false, 326336732913336), (true, 80053597137335), (false, 121959126552645), (true, 314849487106946), (false, 252400343696595), (false, 435648572747560)]
  exact chain_sound 435648572747561 3 0 1 steps (by simp) (by decide)

private theorem power435648572747561_5 : (3 : ZMod 435648572747561) ^ 87129714549512 = (405838223346029 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (false, 81), (true, 19683), (true, 1162261467), (true, 152129321163845), (true, 209791870570866), (false, 14841295828290), (false, 358232582361189), (true, 335725387419559), (true, 428801581701243), (true, 38968950974438), (true, 755937273252), (true, 426051023204161), (false, 134211832037425), (false, 232167781435723), (true, 18226195253335), (true, 416759937143152), (true, 318877108260664), (false, 286543123872980), (true, 425241729661385), (true, 241885623646293), (true, 235416532684979), (true, 186870692288579), (false, 342373072324038), (true, 415667490442071), (false, 196656259679965), (true, 175948938777003), (true, 364970911060365), (true, 418890114496501), (true, 231876424469163), (false, 114616293760575), (true, 63509196556830), (true, 141577029947874), (false, 275380518607787), (false, 425258431884173), (false, 317763823856619), (true, 10181940245812), (true, 232575798735249), (false, 28612781322451), (false, 199151243974040), (false, 101645991242484), (false, 186400166575319), (true, 382128509913299), (false, 155060760897755), (false, 225992845899112), (false, 405838223346029)]
  exact chain_sound 435648572747561 3 0 1 steps (by simp) (by decide)

private theorem power435648572747561_43 : (3 : ZMod 435648572747561) ^ 10131362156920 = (55072045726976 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (false, 81), (true, 19683), (false, 387420489), (false, 231526271838137), (true, 141918386298687), (true, 265200571442064), (false, 31939893973158), (true, 213933732015166), (true, 168660282631642), (false, 193085458031992), (true, 279666727411047), (true, 237595931790719), (true, 410607989335155), (false, 184554178324849), (false, 364965375838180), (true, 123557971133174), (false, 237793583952242), (false, 174761193867213), (false, 53342036730802), (false, 231237520488107), (true, 48544149063599), (true, 205650364925375), (true, 177943523111596), (true, 239787813603349), (true, 237747301489597), (false, 151589467077567), (false, 137537077167853), (false, 54173316120516), (false, 265214931733038), (true, 189737322999359), (false, 365728818119071), (false, 129533473005773), (false, 81359145470487), (true, 314710822879783), (false, 230089026770068), (true, 189957700088030), (true, 204163546972977), (true, 249187405130026), (true, 332180987192591), (false, 30231695532983), (false, 318817989701644), (false, 55072045726976)]
  exact chain_sound 435648572747561 3 0 1 steps (by simp) (by decide)

private theorem power435648572747561_193 : (3 : ZMod 435648572747561) ^ 2257246490920 = (316279113277067 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (false, 81), (false, 6561), (false, 43046721), (false, 110425897861597), (true, 294039597395595), (true, 385831147986932), (false, 376608788708065), (true, 18211495150596), (true, 411935575271496), (false, 420526406044056), (false, 396053156792576), (false, 231173303880822), (true, 59443412403463), (true, 408060669610705), (true, 252517347715689), (false, 420074539746414), (false, 221114433572781), (true, 291339034187508), (true, 375132514637026), (false, 87510108020645), (false, 20171357716148), (false, 361229126935046), (false, 203804930328357), (false, 189230964711606), (false, 73106632227629), (false, 193216629463606), (false, 335792466503777), (true, 155901914755108), (false, 55287663151998), (false, 337173359590063), (false, 329771440447011), (true, 334863930775028), (false, 243638834863520), (false, 433388707313744), (true, 197049053142902), (false, 104202950933377), (true, 173661511853116), (false, 257467694491895), (false, 340057946387307), (false, 316279113277067)]
  exact chain_sound 435648572747561 3 0 1 steps (by simp) (by decide)

private theorem power435648572747561_757 : (3 : ZMod 435648572747561) ^ 575493491080 = (208788391630628 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (false, 81), (false, 6561), (false, 43046721), (true, 331277693584791), (false, 10821646691663), (true, 422940322649461), (true, 29735379071985), (true, 189899606562656), (true, 173010615521858), (true, 176557845294841), (true, 61692574407285), (true, 267805586677564), (true, 435126236194065), (false, 234353347421425), (false, 178549934044341), (false, 249304228102804), (false, 9131512645073), (true, 296437878143136), (false, 132823996917358), (true, 300071926587554), (false, 380707635132122), (true, 248559536193151), (true, 370049216117209), (true, 239685293886372), (false, 286150061623791), (false, 5692903479156), (true, 18412876012705), (false, 410972573078087), (false, 116987912238169), (true, 255074415970544), (true, 231999340596346), (false, 402982518029715), (false, 323587425285371), (false, 272405538668706), (true, 249370877470659), (false, 934037282457), (false, 253824618165620), (false, 208788391630628)]
  exact chain_sound 435648572747561 3 0 1 steps (by simp) (by decide)

private theorem power435648572747561_1733623 : (3 : ZMod 435648572747561) ^ 251293720 = (59446060493919 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (true, 27), (true, 2187), (false, 4782969), (true, 68630377364883), (true, 168925839660093), (true, 49093892936100), (true, 107636436667413), (true, 184989192518510), (false, 163593028886643), (true, 12315962469581), (false, 129650892149174), (false, 244051212364545), (true, 45213053408991), (true, 19973937366622), (true, 28840909682982), (false, 157005121798591), (false, 114671965602661), (false, 253694359940532), (false, 277438302337084), (false, 60174997232617), (false, 405397237659279), (false, 148132045042272), (true, 220637589364174), (true, 13152050861059), (false, 60891415532092), (false, 56152640370957), (false, 59446060493919)]
  exact chain_sound 435648572747561 3 0 1 steps (by simp) (by decide)

theorem prime435648572747561 : Nat.Prime 435648572747561 := by
  apply lucas_primality 435648572747561 (3 : ZMod 435648572747561) power435648572747561_1
  intro q hq hd
  change q ∣ (2 * (2 * (2 * (5 * (43 * (193 * (757 * 1733623))))))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime5, Nat.prime_dvd_prime_iff_eq hq prime43, Nat.prime_dvd_prime_iff_eq hq prime193, Nat.prime_dvd_prime_iff_eq hq prime757, Nat.prime_dvd_prime_iff_eq hq prime1733623] at hd
  rcases hd with h | h | h | h | h | h | h | h
  · subst q
    change (3 : ZMod 435648572747561) ^ 217824286373780 ≠ 1
    rw [power435648572747561_2]
    decide
  · subst q
    change (3 : ZMod 435648572747561) ^ 217824286373780 ≠ 1
    rw [power435648572747561_2]
    decide
  · subst q
    change (3 : ZMod 435648572747561) ^ 217824286373780 ≠ 1
    rw [power435648572747561_2]
    decide
  · subst q
    change (3 : ZMod 435648572747561) ^ 87129714549512 ≠ 1
    rw [power435648572747561_5]
    decide
  · subst q
    change (3 : ZMod 435648572747561) ^ 10131362156920 ≠ 1
    rw [power435648572747561_43]
    decide
  · subst q
    change (3 : ZMod 435648572747561) ^ 2257246490920 ≠ 1
    rw [power435648572747561_193]
    decide
  · subst q
    change (3 : ZMod 435648572747561) ^ 575493491080 ≠ 1
    rw [power435648572747561_757]
    decide
  · subst q
    change (3 : ZMod 435648572747561) ^ 251293720 ≠ 1
    rw [power435648572747561_1733623]
    decide

private theorem power436077890219927_1 : (5 : ZMod 436077890219927) ^ 436077890219926 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (true, 125), (false, 15625), (false, 244140625), (false, 298051705480553), (true, 420090018975495), (true, 83201079374312), (false, 156723652108374), (false, 429601994759867), (true, 285339462699557), (false, 256401374438472), (false, 2950022249802), (true, 344836934688512), (true, 399072357085009), (true, 377355211474842), (false, 132622529084455), (false, 195024014743156), (false, 120216880310029), (true, 180182938898261), (false, 280029036707576), (false, 206968357298123), (true, 414609378221164), (false, 208606526972017), (true, 245504684772971), (true, 365368957547309), (true, 423218904034304), (false, 284342194413061), (true, 396641360110376), (true, 56065770982186), (true, 181657794685932), (true, 142194252943118), (false, 248514327833122), (true, 344888971975668), (true, 205454206022942), (false, 61278390956446), (true, 352441537636661), (false, 311209636431873), (true, 215626620304176), (true, 325744000295052), (true, 272493995271942), (true, 215118229934654), (true, 380381663509998), (false, 83240238268781), (false, 341100677276369), (true, 27063967525908), (false, 266280657627764), (true, 255011575777154), (true, 436077890219926), (false, 1)]
  exact chain_sound 436077890219927 5 0 1 steps (by simp) (by decide)

private theorem power436077890219927_2 : (5 : ZMod 436077890219927) ^ 218038945109963 = (436077890219926 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (true, 125), (false, 15625), (false, 244140625), (false, 298051705480553), (true, 420090018975495), (true, 83201079374312), (false, 156723652108374), (false, 429601994759867), (true, 285339462699557), (false, 256401374438472), (false, 2950022249802), (true, 344836934688512), (true, 399072357085009), (true, 377355211474842), (false, 132622529084455), (false, 195024014743156), (false, 120216880310029), (true, 180182938898261), (false, 280029036707576), (false, 206968357298123), (true, 414609378221164), (false, 208606526972017), (true, 245504684772971), (true, 365368957547309), (true, 423218904034304), (false, 284342194413061), (true, 396641360110376), (true, 56065770982186), (true, 181657794685932), (true, 142194252943118), (false, 248514327833122), (true, 344888971975668), (true, 205454206022942), (false, 61278390956446), (true, 352441537636661), (false, 311209636431873), (true, 215626620304176), (true, 325744000295052), (true, 272493995271942), (true, 215118229934654), (true, 380381663509998), (false, 83240238268781), (false, 341100677276369), (true, 27063967525908), (false, 266280657627764), (true, 255011575777154), (true, 436077890219926)]
  exact chain_sound 436077890219927 5 0 1 steps (by simp) (by decide)

private theorem power436077890219927_193 : (5 : ZMod 436077890219927) ^ 2259470933782 = (424206517241963 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (false, 25), (false, 625), (false, 390625), (false, 152587890625), (false, 191932973805530), (true, 403856245491668), (true, 217278703826305), (true, 171929209476384), (false, 344104334051194), (false, 154549525329661), (false, 271253431178281), (false, 145318958567096), (true, 104231555752629), (false, 31200130973727), (false, 209358663078372), (true, 293897649937446), (false, 74712040975637), (true, 162527166496817), (true, 414936416178144), (true, 114836758373142), (true, 352356368002238), (false, 172476154737759), (true, 133334037428425), (true, 87921716967249), (false, 128374320997896), (false, 63882431848312), (true, 253174954801703), (false, 52284354926407), (true, 421280683253397), (true, 62664120463344), (true, 108924499692134), (true, 366688172470121), (true, 374929536887689), (false, 140600169477266), (false, 59101630467196), (false, 98663224933546), (true, 404697103613278), (false, 431580154894802), (true, 73997077769898), (true, 398336970283514), (false, 424206517241963)]
  exact chain_sound 436077890219927 5 0 1 steps (by simp) (by decide)

private theorem power436077890219927_577 : (5 : ZMod 436077890219927) ^ 755767574038 = (367886075390135 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (false, 25), (true, 3125), (false, 9765625), (true, 40759267983198), (true, 410009875030381), (true, 164078251917609), (true, 424455644619651), (true, 421863860201262), (true, 276885822186191), (true, 182809939602400), (true, 241479412708585), (false, 239432974371017), (true, 333377386238775), (true, 130018337865511), (true, 283465534383186), (false, 123097971940229), (true, 60332505265567), (false, 27984602923422), (false, 396458395460583), (false, 383150905340198), (false, 187486659252753), (false, 270258905620738), (true, 111792531420511), (true, 214413766635912), (true, 535846255037), (true, 293770970806268), (true, 183294305595850), (true, 267013808801027), (true, 38932257801533), (true, 156808992464658), (false, 68108772189204), (false, 299854746932534), (false, 432552889656001), (false, 144535578014196), (true, 162415723903817), (false, 162533842060127), (true, 99414611355204), (true, 6775060007122), (false, 367886075390135)]
  exact chain_sound 436077890219927 5 0 1 steps (by simp) (by decide)

private theorem power436077890219927_1957947083 : (5 : ZMod 436077890219927) ^ 222722 = (55186641299135 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (true, 125), (false, 15625), (true, 1220703125), (true, 189842516375330), (false, 186859736441605), (false, 298829838648012), (true, 316672366297222), (true, 236555291834288), (false, 228903152040459), (false, 384537779020512), (false, 414377572525560), (false, 193999905321677), (false, 380958928175766), (false, 61354965325597), (false, 172915711250372), (true, 260544956381470), (false, 55186641299135)]
  exact chain_sound 436077890219927 5 0 1 steps (by simp) (by decide)

theorem prime436077890219927 : Nat.Prime 436077890219927 := by
  apply lucas_primality 436077890219927 (5 : ZMod 436077890219927) power436077890219927_1
  intro q hq hd
  change q ∣ (2 * (193 * (577 * 1957947083))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime193, Nat.prime_dvd_prime_iff_eq hq prime577, Nat.prime_dvd_prime_iff_eq hq prime1957947083] at hd
  rcases hd with h | h | h | h
  · subst q
    change (5 : ZMod 436077890219927) ^ 218038945109963 ≠ 1
    rw [power436077890219927_2]
    decide
  · subst q
    change (5 : ZMod 436077890219927) ^ 2259470933782 ≠ 1
    rw [power436077890219927_193]
    decide
  · subst q
    change (5 : ZMod 436077890219927) ^ 755767574038 ≠ 1
    rw [power436077890219927_577]
    decide
  · subst q
    change (5 : ZMod 436077890219927) ^ 222722 ≠ 1
    rw [power436077890219927_1957947083]
    decide

private theorem power436077899041657_1 : (5 : ZMod 436077899041657) ^ 436077899041656 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (true, 125), (false, 15625), (false, 244140625), (false, 298050505725273), (true, 251588686995234), (true, 271118122439455), (false, 265964747087695), (false, 149037761113579), (true, 273796557123949), (false, 310733990209653), (false, 11985379507314), (true, 296885941776686), (true, 315120162467781), (true, 369798511298250), (false, 77774516696050), (false, 90444961000169), (false, 374346027939868), (true, 206549221478946), (false, 433167335244579), (false, 435517136438584), (true, 360458807680711), (true, 125172876958230), (false, 352405961528670), (false, 398920514000393), (false, 363412614859873), (true, 197311386105019), (false, 339187541891463), (false, 254173429089324), (false, 4930463103026), (true, 344058952803036), (false, 192849152767446), (false, 131190882461321), (false, 203490970963675), (true, 301075232955757), (false, 370765303747401), (false, 208698398185231), (true, 392816264983037), (false, 162921449997886), (true, 67408102961253), (true, 303454813524042), (false, 404964441601660), (true, 299802736684973), (true, 215846302611236), (true, 179328895725692), (true, 253943642038890), (false, 413814759738466), (false, 436077899041656), (false, 1)]
  exact chain_sound 436077899041657 5 0 1 steps (by simp) (by decide)

private theorem power436077899041657_2 : (5 : ZMod 436077899041657) ^ 218038949520828 = (436077899041656 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (true, 125), (false, 15625), (false, 244140625), (false, 298050505725273), (true, 251588686995234), (true, 271118122439455), (false, 265964747087695), (false, 149037761113579), (true, 273796557123949), (false, 310733990209653), (false, 11985379507314), (true, 296885941776686), (true, 315120162467781), (true, 369798511298250), (false, 77774516696050), (false, 90444961000169), (false, 374346027939868), (true, 206549221478946), (false, 433167335244579), (false, 435517136438584), (true, 360458807680711), (true, 125172876958230), (false, 352405961528670), (false, 398920514000393), (false, 363412614859873), (true, 197311386105019), (false, 339187541891463), (false, 254173429089324), (false, 4930463103026), (true, 344058952803036), (false, 192849152767446), (false, 131190882461321), (false, 203490970963675), (true, 301075232955757), (false, 370765303747401), (false, 208698398185231), (true, 392816264983037), (false, 162921449997886), (true, 67408102961253), (true, 303454813524042), (false, 404964441601660), (true, 299802736684973), (true, 215846302611236), (true, 179328895725692), (true, 253943642038890), (false, 413814759738466), (false, 436077899041656)]
  exact chain_sound 436077899041657 5 0 1 steps (by simp) (by decide)

private theorem power436077899041657_3 : (5 : ZMod 436077899041657) ^ 145359299680552 = (253064405153731 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (false, 25), (false, 625), (false, 390625), (false, 152587890625), (true, 348928086024028), (false, 423506909783235), (false, 64247067954190), (false, 280252536260919), (false, 9483589200628), (true, 140881753097686), (true, 87372972442966), (false, 313400586498484), (true, 10725076233528), (false, 27354870043721), (false, 61287885132332), (false, 145312954266491), (false, 25112642423981), (false, 46361743357346), (true, 330420993729999), (true, 334732348685370), (false, 15506903358879), (false, 222756088662882), (true, 114620303913840), (false, 316234647271599), (true, 67710331182699), (true, 9273007131420), (false, 166655415878131), (true, 81175485104715), (true, 97396772668466), (false, 190132571307931), (false, 130572010116287), (false, 53429295990679), (false, 430073290343579), (false, 211917178911821), (true, 195198642762733), (true, 350765137173984), (false, 59432854919715), (false, 98991031377426), (true, 20699141892839), (false, 98340077680854), (false, 148823762362601), (true, 226331742489259), (false, 364808383833756), (true, 186876138451252), (false, 406711270084255), (false, 253064405153732), (false, 253064405153731)]
  exact chain_sound 436077899041657 5 0 1 steps (by simp) (by decide)

private theorem power436077899041657_37 : (5 : ZMod 436077899041657) ^ 11785889163288 = (160404016524160 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (false, 25), (true, 3125), (false, 9765625), (true, 40759259161468), (false, 243860772377842), (true, 159363901968923), (true, 186546920224529), (true, 33823897402164), (false, 361428726054061), (false, 326901203718187), (false, 44744523129595), (false, 2772472208964), (false, 367270430075543), (false, 339199223240289), (true, 237896537209707), (true, 8572671234103), (true, 307081466476968), (false, 23777504135761), (true, 77238712984751), (true, 235339579539478), (false, 283327616215134), (true, 193802350409325), (true, 233022685785150), (true, 186103087620333), (true, 54882917352662), (false, 91987259135987), (false, 141097236650371), (true, 401322458333778), (false, 333375105070743), (true, 207113253026737), (false, 243236634734756), (true, 233571115967663), (false, 261557112158513), (false, 135560828024190), (false, 352006616550639), (false, 336230554006469), (false, 431087410394287), (false, 356482072927358), (true, 385532327739233), (true, 345979134166818), (false, 139381040465297), (false, 350218327037321), (false, 160404016524160)]
  exact chain_sound 436077899041657 5 0 1 steps (by simp) (by decide)

private theorem power436077899041657_91283 : (5 : ZMod 436077899041657) ^ 4777208232 = (239037685827141 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (false, 25), (false, 625), (false, 390625), (true, 762939453125), (true, 1644169767560), (true, 398747380222037), (false, 26731265168459), (false, 289392685120770), (true, 312684156169792), (false, 158321281732938), (true, 425371108805438), (true, 298594926015030), (true, 368883930178587), (true, 114974976404130), (true, 88025266003057), (false, 366474518121837), (false, 202254965053078), (true, 262992563724884), (true, 212530127772781), (false, 99119315744730), (true, 315636311660491), (false, 308269256911446), (false, 62074738447995), (true, 240391299279691), (true, 356635569523282), (false, 201304376445592), (true, 51780979200352), (false, 115897319217621), (true, 21328228105369), (false, 375570595199643), (false, 184696073167027), (false, 239037685827141)]
  exact chain_sound 436077899041657 5 0 1 steps (by simp) (by decide)

private theorem power436077899041657_5379739 : (5 : ZMod 436077899041657) ^ 81059304 = (262485073310690 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (false, 25), (false, 625), (true, 1953125), (true, 19073486328125), (false, 205521220945000), (true, 182872361174566), (false, 319787132631453), (true, 405176813133229), (false, 276908020808987), (false, 37231970263759), (true, 102879429018773), (true, 167045765551712), (false, 317756685106113), (true, 233380526094514), (true, 315181769663935), (true, 91882589865643), (false, 406832246505755), (true, 31937924797999), (true, 67878104239115), (true, 134929643540387), (true, 269937207523991), (false, 117968469547946), (true, 351210343941107), (false, 193105296101953), (false, 372185543533421), (false, 262485073310690)]
  exact chain_sound 436077899041657 5 0 1 steps (by simp) (by decide)

theorem prime436077899041657 : Nat.Prime 436077899041657 := by
  apply lucas_primality 436077899041657 (5 : ZMod 436077899041657) power436077899041657_1
  intro q hq hd
  change q ∣ (2 * (2 * (2 * (3 * (37 * (91283 * 5379739)))))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime3, Nat.prime_dvd_prime_iff_eq hq prime37, Nat.prime_dvd_prime_iff_eq hq prime91283, Nat.prime_dvd_prime_iff_eq hq prime5379739] at hd
  rcases hd with h | h | h | h | h | h | h
  · subst q
    change (5 : ZMod 436077899041657) ^ 218038949520828 ≠ 1
    rw [power436077899041657_2]
    decide
  · subst q
    change (5 : ZMod 436077899041657) ^ 218038949520828 ≠ 1
    rw [power436077899041657_2]
    decide
  · subst q
    change (5 : ZMod 436077899041657) ^ 218038949520828 ≠ 1
    rw [power436077899041657_2]
    decide
  · subst q
    change (5 : ZMod 436077899041657) ^ 145359299680552 ≠ 1
    rw [power436077899041657_3]
    decide
  · subst q
    change (5 : ZMod 436077899041657) ^ 11785889163288 ≠ 1
    rw [power436077899041657_37]
    decide
  · subst q
    change (5 : ZMod 436077899041657) ^ 4777208232 ≠ 1
    rw [power436077899041657_91283]
    decide
  · subst q
    change (5 : ZMod 436077899041657) ^ 81059304 ≠ 1
    rw [power436077899041657_5379739]
    decide

theorem count_ge : 3 ≤ a 436077899932483 := by
  let hits : Finset (ℕ × ℕ × ℕ) := {(436077890219927, 22, 15), (436077899041657, 30, 11), (435648572747561, 54, 23)}
  have hc : hits.card = 3 := by decide
  have h : hits.card ≤ a 436077899932483 := by
    apply count_ge_witnesses 436077899932483 hits
    intro x hx
    simp only [hits, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨prime436077890219927, ⟨218038945109963, by decide⟩, by decide, by decide,
        by decide, by decide, ?_⟩
      change 436077890219927 + Nat.fib 22 + catalan 15 = 436077899932483
      rw [← Nat.fastFib_eq, ← catalanValue_eq]
      decide
    · refine ⟨prime436077899041657, ⟨218038949520828, by decide⟩, by decide, by decide,
        by decide, by decide, ?_⟩
      change 436077899041657 + Nat.fib 30 + catalan 11 = 436077899932483
      rw [← Nat.fastFib_eq, ← catalanValue_eq]
      decide
    · refine ⟨prime435648572747561, ⟨217824286373780, by decide⟩, by decide, by decide,
        by decide, by decide, ?_⟩
      change 435648572747561 + Nat.fib 54 + catalan 23 = 436077899932483
      rw [← Nat.fastFib_eq, ← catalanValue_eq]
      decide
  exact hc.symm.le.trans h

theorem count_eq : a 436077899932483 = 3 :=
  le_antisymm HouZengUpperN436077899932483.count_le count_ge

end HouZengExactN436077899932483
