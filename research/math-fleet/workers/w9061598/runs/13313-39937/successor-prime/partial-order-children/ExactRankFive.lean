import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Classification of the five repeated factors when the fresh primes are simple

The Lucas witness bases and factorizations are adapted from @gdyan2022's accepted
upstream PR #81811 (Apache-2.0), which credits Asher Lanzone. The partial-order
proof uses square-root bounds and verifies only the selected prime factors.
-/
namespace E1052FiveRank

private def hexOK (m b target result : ℕ) :
    List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], e, r => decide (e = target ∧ r = result)
  | (digit, next) :: tail, e, r =>
      decide ((r ^ 16 * b ^ digit) % m = next) &&
        hexOK m b target result tail (16 * e + digit) next

private theorem hexOK_sound (m b target result : ℕ) (steps : List (ℕ × ℕ)) :
    ∀ e r, hexOK m b target result steps e r = true →
      (r : ZMod m) = (b : ZMod m) ^ e →
      (b : ZMod m) ^ target = (result : ZMod m) := by
  induction steps with
  | nil =>
    intro e r checked invariant
    have h : e = target ∧ r = result := of_decide_eq_true checked
    simpa only [← h.1, ← h.2] using invariant.symm
  | cons state tail ih =>
    obtain ⟨digit, next⟩ := state
    intro e r checked invariant
    have both : decide ((r ^ 16 * b ^ digit) % m = next) = true ∧
        hexOK m b target result tail (16 * e + digit) next = true :=
      Bool.and_eq_true_iff.mp checked
    have step : (r ^ 16 * b ^ digit) % m = next := of_decide_eq_true both.1
    apply ih (16 * e + digit) next both.2
    calc
      (next : ZMod m) = (((r ^ 16 * b ^ digit) % m : ℕ) : ZMod m) :=
        congrArg (fun z : ℕ => (z : ZMod m)) step.symm
      _ = (r : ZMod m) ^ 16 * (b : ZMod m) ^ digit := by
        simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow]
      _ = (b : ZMod m) ^ (16 * e + digit) := by
        rw [invariant, pow_add, Nat.mul_comm 16 e, pow_mul]

private theorem hex_certificate (m b e r : ℕ) (steps : List (ℕ × ℕ))
    (certificate : hexOK m b e r steps 0 1 = true) :
    (b : ZMod m) ^ e = (r : ZMod m) :=
  hexOK_sound m b e r steps 0 1 certificate (by simp)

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

private theorem square_root_order (n k : ℕ) (hn : 1 < n) (hk : 0 < k)
    (bound : n < k ^ 2) (x : ZMod n) (full : x ^ k = 1)
    (short : ∀ q : ℕ, q.Prime → q ∣ k →
      ∃ y : ZMod n, (x ^ (k / q) - 1) * y = 1) : n.Prime := by
  by_contra hc
  let p := n.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let f : ZMod n →+* ZMod p := ZMod.castHom (Nat.minFac_dvd n) (ZMod p)
  have hf : (f x) ^ k = 1 := by simpa only [map_pow, map_one] using congrArg f full
  have hr : ∀ q : ℕ, q.Prime → q ∣ k → (f x) ^ (k / q) ≠ 1 := by
    intro q hq hqk hbad
    obtain ⟨y, hy⟩ := short q hq hqk
    have eq := congrArg f hy
    simp only [map_mul, map_sub, map_pow, map_one, hbad, sub_self, zero_mul] at eq
    exact zero_ne_one eq
  have ord := orderOf_eq_of_pow_and_pow_div_prime hk hf hr
  have hkp : k ≤ p := by
    calc
      k = orderOf (f x) := ord.symm
      _ ≤ Fintype.card (ZMod p) := orderOf_le_card_univ
      _ = p := ZMod.card p
  have hs : p^2 ≤ n := Nat.minFac_sq_le_self (by omega) hc
  have hh : k * k ≤ p * p := Nat.mul_le_mul hkp hkp
  exact (Nat.not_lt.mpr (Nat.le_trans (by simpa only [pow_two] using hh) hs)) bound

private theorem prime_1642657 : Nat.Prime 1642657 := by
  apply square_root_order 1642657 2272 (by decide +kernel) (by decide +kernel) (by decide +kernel) (1409893 : ZMod 1642657)
  · exact hex_certificate 1642657 1409893 2272 1 [(8, 1335219), (14, 651897), (0, 1)] (by decide +kernel)
  · intro q hq hdiv
    have hmem : q ∈ ([2, 2, 2, 2, 2, 71] : List ℕ) := prime_mem_factors hq _ (by
      intro p h
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at h
      rcases h with rfl | rfl
      · norm_num1
      · norm_num1
      ) (show q ∣ ([2, 2, 2, 2, 2, 71] : List ℕ).prod from (by simpa only [show ([2, 2, 2, 2, 2, 71] : List ℕ).prod = 2272 from by decide +kernel] using hdiv))
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hmem
    rcases hmem with rfl | rfl
    · refine ⟨(821328 : ZMod 1642657), ?_⟩
      change ((1409893 : ZMod 1642657) ^ 1136 - 1) * 821328 = 1
      rw [show (1409893 : ZMod 1642657) ^ 1136 = 1642656 from hex_certificate 1642657 1409893 1136 1642656 [(4, 524497), (7, 333920), (0, 1642656)] (by decide +kernel)]
      decide +kernel
    · refine ⟨(230744 : ZMod 1642657), ?_⟩
      change ((1409893 : ZMod 1642657) ^ 32 - 1) * 230744 = 1
      rw [show (1409893 : ZMod 1642657) ^ 32 = 851820 from hex_certificate 1642657 1409893 32 851820 [(2, 966522), (0, 851820)] (by decide +kernel)]
      decide +kernel

private theorem prime_10948139 : Nat.Prime 10948139 := by
  apply square_root_order 10948139 19343 (by decide +kernel) (by decide +kernel) (by decide +kernel) (2051115 : ZMod 10948139)
  · exact hex_certificate 10948139 2051115 19343 1 [(4, 957490), (11, 5075324), (8, 3433930), (15, 1)] (by decide +kernel)
  · intro q hq hdiv
    have hmem : q ∈ ([23, 29, 29] : List ℕ) := prime_mem_factors hq _ (by
      intro p h
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at h
      rcases h with rfl | rfl
      · norm_num1
      · norm_num1
      ) (show q ∣ ([23, 29, 29] : List ℕ).prod from (by simpa only [show ([23, 29, 29] : List ℕ).prod = 19343 from by decide +kernel] using hdiv))
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hmem
    rcases hmem with rfl | rfl
    · refine ⟨(9141595 : ZMod 10948139), ?_⟩
      change ((2051115 : ZMod 10948139) ^ 841 - 1) * 9141595 = 1
      rw [show (2051115 : ZMod 10948139) ^ 841 = 2307381 from hex_certificate 10948139 2051115 841 2307381 [(3, 4064863), (4, 2774811), (9, 2307381)] (by decide +kernel)]
      decide +kernel
    · refine ⟨(8909799 : ZMod 10948139), ?_⟩
      change ((2051115 : ZMod 10948139) ^ 667 - 1) * 8909799 = 1
      rw [show (2051115 : ZMod 10948139) ^ 667 = 7332951 from hex_certificate 10948139 2051115 667 7332951 [(2, 9473417), (9, 2230843), (11, 7332951)] (by decide +kernel)]
      decide +kernel

private theorem prime_595163623 : Nat.Prime 595163623 := by
  apply square_root_order 595163623 32138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (351598507 : ZMod 595163623)
  · exact hex_certificate 595163623 351598507 32138 1 [(7, 238650907), (13, 83735370), (8, 299236266), (10, 1)] (by decide +kernel)
  · intro q hq hdiv
    have hmem : q ∈ ([2, 16069] : List ℕ) := prime_mem_factors hq _ (by
      intro p h
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at h
      rcases h with rfl | rfl
      · norm_num1
      · norm_num1
      ) (show q ∣ ([2, 16069] : List ℕ).prod from (by simpa only [show ([2, 16069] : List ℕ).prod = 32138 from by decide +kernel] using hdiv))
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hmem
    rcases hmem with rfl | rfl
    · refine ⟨(297581811 : ZMod 595163623), ?_⟩
      change ((351598507 : ZMod 595163623) ^ 16069 - 1) * 297581811 = 1
      rw [show (351598507 : ZMod 595163623) ^ 16069 = 595163622 from hex_certificate 595163623 351598507 16069 595163622 [(3, 456955120), (14, 274260330), (12, 383478757), (5, 595163622)] (by decide +kernel)]
      decide +kernel
    · refine ⟨(531924758 : ZMod 595163623), ?_⟩
      change ((351598507 : ZMod 595163623) ^ 2 - 1) * 531924758 = 1
      rw [show (351598507 : ZMod 595163623) ^ 2 = 191009797 from hex_certificate 595163623 351598507 2 191009797 [(2, 191009797)] (by decide +kernel)]
      decide +kernel

private theorem prime_2020468111 : Nat.Prime 2020468111 := by
  apply square_root_order 2020468111 1642657 (by decide +kernel) (by decide +kernel) (by decide +kernel) (1992014272 : ZMod 2020468111)
  · exact hex_certificate 2020468111 1992014272 1642657 1 [(1, 1992014272), (9, 537033123), (1, 1093487805), (0, 496052304), (10, 1054944204), (1, 1)] (by decide +kernel)
  · intro q hq hdiv
    have hmem : q ∈ ([1642657] : List ℕ) := prime_mem_factors hq _ (by
      intro p h
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at h
      rcases h with rfl
      · exact prime_1642657
      ) (show q ∣ ([1642657] : List ℕ).prod from (by simpa only [show ([1642657] : List ℕ).prod = 1642657 from by decide +kernel] using hdiv))
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hmem
    rcases hmem with rfl
    · refine ⟨(1937787867 : ZMod 2020468111), ?_⟩
      change ((1992014272 : ZMod 2020468111) ^ 1 - 1) * 1937787867 = 1
      rw [show (1992014272 : ZMod 2020468111) ^ 1 = 1992014272 from hex_certificate 2020468111 1992014272 1 1992014272 [(1, 1992014272)] (by decide +kernel)]
      decide +kernel

private theorem prime_131032285291 : Nat.Prime 131032285291 := by
  apply square_root_order 131032285291 404883 (by decide +kernel) (by decide +kernel) (by decide +kernel) (21367206207 : ZMod 131032285291)
  · exact hex_certificate 131032285291 21367206207 404883 1 [(6, 69655509191), (2, 69956931435), (13, 11156168143), (9, 59483240772), (3, 1)] (by decide +kernel)
  · intro q hq hdiv
    have hmem : q ∈ ([3, 3, 44987] : List ℕ) := prime_mem_factors hq _ (by
      intro p h
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at h
      rcases h with rfl | rfl
      · norm_num1
      · norm_num1
      ) (show q ∣ ([3, 3, 44987] : List ℕ).prod from (by simpa only [show ([3, 3, 44987] : List ℕ).prod = 404883 from by decide +kernel] using hdiv))
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hmem
    rcases hmem with rfl | rfl
    · refine ⟨(58708759438 : ZMod 131032285291), ?_⟩
      change ((21367206207 : ZMod 131032285291) ^ 134961 - 1) * 58708759438 = 1
      rw [show (21367206207 : ZMod 131032285291) ^ 134961 = 85938292266 from hex_certificate 131032285291 21367206207 134961 85938292266 [(2, 5834120463), (0, 49555890181), (15, 32086305921), (3, 42389561939), (1, 85938292266)] (by decide +kernel)]
      decide +kernel
    · refine ⟨(63672994572 : ZMod 131032285291), ?_⟩
      change ((21367206207 : ZMod 131032285291) ^ 9 - 1) * 63672994572 = 1
      rw [show (21367206207 : ZMod 131032285291) ^ 9 = 130833803359 from hex_certificate 131032285291 21367206207 9 130833803359 [(9, 130833803359)] (by decide +kernel)]
      decide +kernel

private theorem prime_6813678835133 : Nat.Prime 6813678835133 := by
  apply square_root_order 6813678835133 131032285291 (by decide +kernel) (by decide +kernel) (by decide +kernel) (6571596182716 : ZMod 6813678835133)
  · exact hex_certificate 6813678835133 6571596182716 131032285291 1 [(1, 6571596182716), (14, 6005904524985), (8, 3087162559393), (2, 1823701942179), (2, 5005526073226), (2, 2725518029409), (0, 6188315293146), (0, 1199451313858), (6, 4456082741957), (11, 1)] (by decide +kernel)
  · intro q hq hdiv
    have hmem : q ∈ ([131032285291] : List ℕ) := prime_mem_factors hq _ (by
      intro p h
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at h
      rcases h with rfl
      · exact prime_131032285291
      ) (show q ∣ ([131032285291] : List ℕ).prod from (by simpa only [show ([131032285291] : List ℕ).prod = 131032285291 from by decide +kernel] using hdiv))
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hmem
    rcases hmem with rfl
    · refine ⟨(4479446558932 : ZMod 6813678835133), ?_⟩
      change ((6571596182716 : ZMod 6813678835133) ^ 1 - 1) * 4479446558932 = 1
      rw [show (6571596182716 : ZMod 6813678835133) ^ 1 = 6571596182716 from hex_certificate 6813678835133 6571596182716 1 6571596182716 [(1, 6571596182716)] (by decide +kernel)]
      decide +kernel

private theorem prime_2324748392237119 : Nat.Prime 2324748392237119 := by
  apply square_root_order 2324748392237119 595163623 (by decide +kernel) (by decide +kernel) (by decide +kernel) (1891116689477193 : ZMod 2324748392237119)
  · exact hex_certificate 2324748392237119 1891116689477193 595163623 1 [(2, 1488217735280122), (3, 986651057493357), (7, 1366370598637258), (9, 862600802431494), (7, 212182638159775), (9, 2166112938751306), (14, 672063515971840), (7, 1)] (by decide +kernel)
  · intro q hq hdiv
    have hmem : q ∈ ([595163623] : List ℕ) := prime_mem_factors hq _ (by
      intro p h
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at h
      rcases h with rfl
      · exact prime_595163623
      ) (show q ∣ ([595163623] : List ℕ).prod from (by simpa only [show ([595163623] : List ℕ).prod = 595163623 from by decide +kernel] using hdiv))
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hmem
    rcases hmem with rfl
    · refine ⟨(633359619604186 : ZMod 2324748392237119), ?_⟩
      change ((1891116689477193 : ZMod 2324748392237119) ^ 1 - 1) * 633359619604186 = 1
      rw [show (1891116689477193 : ZMod 2324748392237119) ^ 1 = 1891116689477193 from hex_certificate 2324748392237119 1891116689477193 1 1891116689477193 [(1, 1891116689477193)] (by decide +kernel)]
      decide +kernel

private theorem prime_6858383112618019943789085627966716441736433191317 : Nat.Prime 6858383112618019943789085627966716441736433191317 := by
  apply square_root_order 6858383112618019943789085627966716441736433191317 4697079992613618890012209 (by decide +kernel) (by decide +kernel) (by decide +kernel) (5879024806802733918095832479966682723892868226116 : ZMod 6858383112618019943789085627966716441736433191317)
  · exact hex_certificate 6858383112618019943789085627966716441736433191317 5879024806802733918095832479966682723892868226116 4697079992613618890012209 1 [(3, 1751397410309062629110916472795008245056477001723), (14, 272205831587124557480315883634943945493757811800), (2, 4290039670670004108482104513269650566877541383970), (10, 6723736767332691594996750770081410176350122149031), (5, 1398078856604873424605675373803634185606787636411), (3, 6257286758522916234094164417067480211216458938600), (7, 2339261156189115011019521446279252124866575139638), (7, 2360940932673581665178071631578630345068309811232), (4, 6541740675194141216433894480499065431909597707359), (2, 440539427050654187764003510428495885375822042921), (13, 2451211872726663855421991352400116371419986809217), (11, 2368410208687170558169792535150655182172750996850), (6, 1525668905944798613847847265268044561083300800031), (1, 5973762599591477255747162873369696793405631021494), (6, 2960478499605351384930905163925345411782093273122), (10, 2108480383733124846178242653490724806349138312970), (3, 478088771058852992979205334670794913138650871750), (7, 5041470066664391784671345423576456862146951684381), (6, 6342988134551718059599872725170213159458694036394), (3, 4642563176312247160822141922383264514519767288126), (1, 1)] (by decide +kernel)
  · intro q hq hdiv
    have hmem : q ∈ ([2020468111, 2324748392237119] : List ℕ) := prime_mem_factors hq _ (by
      intro p h
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at h
      rcases h with rfl | rfl
      · exact prime_2020468111
      · exact prime_2324748392237119
      ) (show q ∣ ([2020468111, 2324748392237119] : List ℕ).prod from (by simpa only [show ([2020468111, 2324748392237119] : List ℕ).prod = 4697079992613618890012209 from by decide +kernel] using hdiv))
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hmem
    rcases hmem with rfl | rfl
    · refine ⟨(2789996293688610540563117529421574777025564024505 : ZMod 6858383112618019943789085627966716441736433191317), ?_⟩
      change ((5879024806802733918095832479966682723892868226116 : ZMod 6858383112618019943789085627966716441736433191317) ^ 2324748392237119 - 1) * 2789996293688610540563117529421574777025564024505 = 1
      rw [show (5879024806802733918095832479966682723892868226116 : ZMod 6858383112618019943789085627966716441736433191317) ^ 2324748392237119 = 2493740922664954647196195741816734576505684472984 from hex_certificate 6858383112618019943789085627966716441736433191317 5879024806802733918095832479966682723892868226116 2324748392237119 2493740922664954647196195741816734576505684472984 [(8, 3930838777640786531304294274711224728279008824157), (4, 5871331781371805549186675483450982165238630843700), (2, 2491086819388952339417606439303979138439480981158), (5, 1052329448777482160688137379414928528351306066678), (8, 2920517679200202627613794441015600270466095035326), (10, 2733176600416008301185094584283182976153994783909), (10, 2767384164298023983410553024185359860903026742432), (1, 792114556725889210697603359686054894659788354218), (12, 4881680993989599695725956530949300240196176987953), (8, 1462498491020501095791679886951626282883323778494), (8, 6689064352835373214963588393851673648090131593281), (3, 2443408320930067646365330661473417125646353949552), (15, 2493740922664954647196195741816734576505684472984)] (by decide +kernel)]
      decide +kernel
    · refine ⟨(2858202275715555718001686073008943487537372299538 : ZMod 6858383112618019943789085627966716441736433191317), ?_⟩
      change ((5879024806802733918095832479966682723892868226116 : ZMod 6858383112618019943789085627966716441736433191317) ^ 2020468111 - 1) * 2858202275715555718001686073008943487537372299538 = 1
      rw [show (5879024806802733918095832479966682723892868226116 : ZMod 6858383112618019943789085627966716441736433191317) ^ 2020468111 = 4303883149006320675026614258590116262887128323907 from hex_certificate 6858383112618019943789085627966716441736433191317 5879024806802733918095832479966682723892868226116 2020468111 4303883149006320675026614258590116262887128323907 [(7, 5361948143968678706711104611668333223230662891106), (8, 438512588245606942549261113324704980207743674276), (6, 6238174130367533156161731234256367812153659140592), (13, 1121019748979322015077808110390754647215090324211), (14, 6513640151058481187339725872565934779173898916478), (5, 3132143696317165951069614993846127701251345566140), (8, 6216238849656856039594113721128135552956452501714), (15, 4303883149006320675026614258590116262887128323907)] (by decide +kernel)]
      decide +kernel

private theorem prime_6130957841 : Nat.Prime 6130957841 := by
  apply square_root_order 6130957841 10948139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (5120004739 : ZMod 6130957841)
  · exact hex_certificate 6130957841 5120004739 10948139 1 [(10, 5009065988), (7, 621027528), (0, 2930009338), (14, 2532338627), (2, 3894806993), (11, 1)] (by decide +kernel)
  · intro q hq hdiv
    have hmem : q ∈ ([10948139] : List ℕ) := prime_mem_factors hq _ (by
      intro p h
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at h
      rcases h with rfl
      · exact prime_10948139
      ) (show q ∣ ([10948139] : List ℕ).prod from (by simpa only [show ([10948139] : List ℕ).prod = 10948139 from by decide +kernel] using hdiv))
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hmem
    rcases hmem with rfl
    · refine ⟨(4885285082 : ZMod 6130957841), ?_⟩
      change ((5120004739 : ZMod 6130957841) ^ 1 - 1) * 4885285082 = 1
      rw [show (5120004739 : ZMod 6130957841) ^ 1 = 5120004739 from hex_certificate 6130957841 5120004739 1 5120004739 [(1, 5120004739)] (by decide +kernel)]
      decide +kernel

private theorem prime_220714482277 : Nat.Prime 220714482277 := by
  apply square_root_order 220714482277 6130957841 (by decide +kernel) (by decide +kernel) (by decide +kernel) (74934897711 : ZMod 220714482277)
  · exact hex_certificate 220714482277 74934897711 6130957841 1 [(1, 74934897711), (6, 110671140642), (13, 51491844045), (6, 78177086818), (14, 181706325874), (15, 3280563394), (14, 203076053636), (1, 37153965778), (1, 1)] (by decide +kernel)
  · intro q hq hdiv
    have hmem : q ∈ ([6130957841] : List ℕ) := prime_mem_factors hq _ (by
      intro p h
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at h
      rcases h with rfl
      · exact prime_6130957841
      ) (show q ∣ ([6130957841] : List ℕ).prod from (by simpa only [show ([6130957841] : List ℕ).prod = 6130957841 from by decide +kernel] using hdiv))
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hmem
    rcases hmem with rfl
    · refine ⟨(35711267860 : ZMod 220714482277), ?_⟩
      change ((74934897711 : ZMod 220714482277) ^ 1 - 1) * 35711267860 = 1
      rw [show (74934897711 : ZMod 220714482277) ^ 1 = 74934897711 from hex_certificate 220714482277 74934897711 1 74934897711 [(1, 74934897711)] (by decide +kernel)]
      decide +kernel

private theorem prime_9243081088796207 : Nat.Prime 9243081088796207 := by
  apply square_root_order 9243081088796207 220714482277 (by decide +kernel) (by decide +kernel) (by decide +kernel) (8281156340241577 : ZMod 9243081088796207)
  · exact hex_certificate 9243081088796207 8281156340241577 220714482277 1 [(3, 2871313614175404), (3, 4617806805695065), (6, 3150478015230352), (3, 828158038900389), (9, 3508531264566492), (11, 9055188396893922), (11, 3345978866882170), (10, 4585012206549253), (6, 1819383811127053), (5, 1)] (by decide +kernel)
  · intro q hq hdiv
    have hmem : q ∈ ([220714482277] : List ℕ) := prime_mem_factors hq _ (by
      intro p h
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at h
      rcases h with rfl
      · exact prime_220714482277
      ) (show q ∣ ([220714482277] : List ℕ).prod from (by simpa only [show ([220714482277] : List ℕ).prod = 220714482277 from by decide +kernel] using hdiv))
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hmem
    rcases hmem with rfl
    · refine ⟨(4361103532154624 : ZMod 9243081088796207), ?_⟩
      change ((8281156340241577 : ZMod 9243081088796207) ^ 1 - 1) * 4361103532154624 = 1
      rw [show (8281156340241577 : ZMod 9243081088796207) ^ 1 = 8281156340241577 from hex_certificate 9243081088796207 8281156340241577 1 8281156340241577 [(1, 8281156340241577)] (by decide +kernel)]
      decide +kernel

private theorem prime_1057372046781162536274034354686893329625329 : Nat.Prime 1057372046781162536274034354686893329625329 := by
  apply square_root_order 1057372046781162536274034354686893329625329 1310447064445171043632 (by decide +kernel) (by decide +kernel) (by decide +kernel) (541065724058524517930312460399466853486230 : ZMod 1057372046781162536274034354686893329625329)
  · exact hex_certificate 1057372046781162536274034354686893329625329 541065724058524517930312460399466853486230 1310447064445171043632 1 [(4, 341715916516586134920933376880518336807229), (7, 613732677414051235534603490912370590082342), (0, 455682831009979645764287466416612495738023), (10, 944273997426842150959808171061241626173905), (1, 242131028149241081545056548878678197694055), (11, 706191411330413278335380787800156219667475), (3, 103308703209153861046077589146172139123317), (6, 944267484508521394298385444288963459244142), (1, 949663372988924206972104367445753836141571), (1, 1052030313114089393400067971301600063752749), (1, 508651048286595264536661106656701705985652), (7, 990207045919207645272518696380195697322442), (13, 796641953735050551464953230010571175939085), (8, 525031678054616890260898957269826757524958), (8, 360780542069199003286712795971268390723453), (13, 629910868937349306388344664533601491014899), (3, 745434289341219342206918035271832640135577), (0, 1)] (by decide +kernel)
  · intro q hq hdiv
    have hmem : q ∈ ([2, 2, 2, 2, 8861, 9243081088796207] : List ℕ) := prime_mem_factors hq _ (by
      intro p h
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at h
      rcases h with rfl | rfl | rfl
      · norm_num1
      · norm_num1
      · exact prime_9243081088796207
      ) (show q ∣ ([2, 2, 2, 2, 8861, 9243081088796207] : List ℕ).prod from (by simpa only [show ([2, 2, 2, 2, 8861, 9243081088796207] : List ℕ).prod = 1310447064445171043632 from by decide +kernel] using hdiv))
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hmem
    rcases hmem with rfl | rfl | rfl
    · refine ⟨(528686023390581268137017177343446664812664 : ZMod 1057372046781162536274034354686893329625329), ?_⟩
      change ((541065724058524517930312460399466853486230 : ZMod 1057372046781162536274034354686893329625329) ^ 655223532222585521816 - 1) * 528686023390581268137017177343446664812664 = 1
      rw [show (541065724058524517930312460399466853486230 : ZMod 1057372046781162536274034354686893329625329) ^ 655223532222585521816 = 1057372046781162536274034354686893329625328 from hex_certificate 1057372046781162536274034354686893329625329 541065724058524517930312460399466853486230 655223532222585521816 1057372046781162536274034354686893329625328 [(2, 154579752597209993068705673713857557261664), (3, 418055715872732073640571772980291519958951), (8, 331854343754829011334989163208652953457835), (5, 734887449918068266217510547059567745403305), (0, 194395355730585720377642183387374343095414), (13, 807853080193127917049278186543264031726585), (9, 550826336206443082940453002469617097139933), (11, 698059549218307167420664173611693303678705), (0, 45600997961234333006689373693837653285081), (8, 479292922510401416862635222131232621036527), (8, 642937893114163113466104631613513216930386), (11, 185910802893068641759313139139829316604841), (14, 837618166456828432479606729563698390030447), (12, 890096037943756588985956533661423746432653), (4, 429575673845091884176667858360011170391068), (6, 181501279839159616904533596907196065174651), (9, 1026938698545392165503857287105186705550716), (8, 1057372046781162536274034354686893329625328)] (by decide +kernel)]
      decide +kernel
    · refine ⟨(606912502905831037632166416624814095665176 : ZMod 1057372046781162536274034354686893329625329), ?_⟩
      change ((541065724058524517930312460399466853486230 : ZMod 1057372046781162536274034354686893329625329) ^ 147889297420739312 - 1) * 606912502905831037632166416624814095665176 = 1
      rw [show (541065724058524517930312460399466853486230 : ZMod 1057372046781162536274034354686893329625329) ^ 147889297420739312 = 15232208216323023451556138488548192984933 from hex_certificate 1057372046781162536274034354686893329625329 541065724058524517930312460399466853486230 147889297420739312 15232208216323023451556138488548192984933 [(2, 154579752597209993068705673713857557261664), (0, 868870713074258087692365970841048650461965), (13, 266276441603222083808115938320530241666734), (6, 32384760511803098738238437390844365395950), (8, 477887173109744879397547400247409327283712), (8, 1054337884668498705920099143935429033596696), (8, 648913560577938166429644567220039681833775), (4, 802012087912751870660888936771176609970285), (14, 651893241563930789559172445966320404359858), (13, 212797484183508061082231007642254381961299), (8, 925681871192675603519051254584470072397305), (6, 926680636014422444482895518501367831522336), (2, 374068212861298429800253428085310958045104), (15, 719832928789197591725024580786344535858803), (0, 15232208216323023451556138488548192984933)] (by decide +kernel)]
      decide +kernel
    · refine ⟨(88736009367184085791590709278195752027383 : ZMod 1057372046781162536274034354686893329625329), ?_⟩
      change ((541065724058524517930312460399466853486230 : ZMod 1057372046781162536274034354686893329625329) ^ 141776 - 1) * 88736009367184085791590709278195752027383 = 1
      rw [show (541065724058524517930312460399466853486230 : ZMod 1057372046781162536274034354686893329625329) ^ 141776 = 295674233794780180395211982415116020361957 from hex_certificate 1057372046781162536274034354686893329625329 541065724058524517930312460399466853486230 141776 295674233794780180395211982415116020361957 [(2, 154579752597209993068705673713857557261664), (2, 173855404757899836301251740199463627017854), (9, 837072592986203293676543101699740463987439), (13, 837351907937312881158605570231710042304005), (0, 295674233794780180395211982415116020361957)] (by decide +kernel)]
      decide +kernel

private theorem prime_93461639715357977769163558199606896584051237541638188580280321 : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321 := by
  apply square_root_order 93461639715357977769163558199606896584051237541638188580280321 1057372046781162536274034354686893329625329 (by decide +kernel) (by decide +kernel) (by decide +kernel) (68100028649975611360377716467323995260385345866945090957664176 : ZMod 93461639715357977769163558199606896584051237541638188580280321)
  · exact hex_certificate 93461639715357977769163558199606896584051237541638188580280321 68100028649975611360377716467323995260385345866945090957664176 1057372046781162536274034354686893329625329 1 [(12, 36575859347696029480207147645126882913077937648623005100681245), (2, 54000601313477012867892331986784321007341972595486311571415296), (3, 5043783826603449093252888409303600385269280809570898095679793), (5, 87242496095448883572605288830615117482179780352312627975351766), (6, 18152051450240504507407608237064102944932643831505835061378100), (5, 60447617949851427367088600302324142629165536294041738623248935), (0, 59761477998921021624789043218915687535511798281726200053528482), (11, 80774635564076681312572380346557198582448992892917880454247030), (9, 59739291130791202822766931619717200349596576049355132139693051), (11, 39988553527958402950418821585094558563386897330880136267316714), (2, 16582417133609981661447619939409265137177441467118544237845600), (14, 62306999840027051643701381487633707318232753763689690325395895), (9, 42120576383750868782110703546096357777816254957487119552081904), (2, 8908011698022688718837855692511687194839920547290511084187063), (5, 23273559313994236057862950264212255133651825365822492758284707), (5, 83564714472912965948569012683679279231983136639603838702709038), (5, 12289957147415618743814206265455780658763019630195187651956857), (0, 10827573019221953713673749139740141416391496061543964120802100), (0, 38373307678819595993337655922004080925964173666088260398076212), (5, 11263191283938474746352151383880601367975458324931046066804192), (10, 44038081616623474384288614038326135636009400054659946977597795), (5, 33019590010652395847710523125015946052836720097744859459211438), (4, 41349099552769515774296738387896836787185531392500295719918480), (0, 41263037472135464952006918870959005660882511545557788886754249), (12, 67153225699359076090707751843492111305807599395751109830684806), (12, 43909289485590479655626996884269654511665971599292863197552877), (3, 13250148986729583958571454349071074163463039736621771605878457), (5, 59763679652264340448800393458160334393414315849862293693441365), (5, 57074952703699868599937134179638328338638749348231950486754991), (14, 87193008767670826989780164091508850615483060905537255284593602), (14, 74149911177170196980215683678001024075265299926326207023860617), (3, 70380910872297891360369508920483452390488945598480153119601984), (0, 16327274845390617898733011185582474534558583630026871727515739), (15, 16768040295878705136821729233606783973612119729505372577126469), (1, 1)] (by decide +kernel)
  · intro q hq hdiv
    have hmem : q ∈ ([1057372046781162536274034354686893329625329] : List ℕ) := prime_mem_factors hq _ (by
      intro p h
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at h
      rcases h with rfl
      · exact prime_1057372046781162536274034354686893329625329
      ) (show q ∣ ([1057372046781162536274034354686893329625329] : List ℕ).prod from (by simpa only [show ([1057372046781162536274034354686893329625329] : List ℕ).prod = 1057372046781162536274034354686893329625329 from by decide +kernel] using hdiv))
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hmem
    rcases hmem with rfl
    · refine ⟨(52679644298923803075828997595752654264604779810585611227770272 : ZMod 93461639715357977769163558199606896584051237541638188580280321), ?_⟩
      change ((68100028649975611360377716467323995260385345866945090957664176 : ZMod 93461639715357977769163558199606896584051237541638188580280321) ^ 1 - 1) * 52679644298923803075828997595752654264604779810585611227770272 = 1
      rw [show (68100028649975611360377716467323995260385345866945090957664176 : ZMod 93461639715357977769163558199606896584051237541638188580280321) ^ 1 = 68100028649975611360377716467323995260385345866945090957664176 from hex_certificate 93461639715357977769163558199606896584051237541638188580280321 68100028649975611360377716467323995260385345866945090957664176 1 68100028649975611360377716467323995260385345866945090957664176 [(1, 68100028649975611360377716467323995260385345866945090957664176)] (by decide +kernel)]
      decide +kernel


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
  have h2n := even_two_of_48 (n := n) ((by omega : ∀ a : ℕ, a % 512 = 256 → 48 ≤ a) _ ha)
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
    have h1 : n.factorization 93461639715357977769163558199606896584051237541638188580280321 = 1 := (by omega : ∀ k : ℕ, 0 < k → ¬2 ≤ k → k = 1) _ pos less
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
  have h2n := even_two_of_48 (n := n) ((by omega : ∀ a : ℕ, a % 512 = 256 → 48 ≤ a) _ ha)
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
