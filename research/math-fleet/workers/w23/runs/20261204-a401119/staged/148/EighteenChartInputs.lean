import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

def packed18BitTable : ℕ := 0x15757555dd555f3eef4dfe73755cd5f534fb4d36f2fdacba9d2df7cb6ff2d9d4afab2babcadcb2ae6caa6b2a6dca7bd29ddca73329cb4a6af2996c9feb27acc9e5f277f49de7276f49cf7273749cbb272cc9bbf26e9c9b9526ccc9ab526654997726594995b25e94977f25c9c96e525abc96ad2575c954b254d494cd252dc933724cbc92e71ff4c7f4f1f7547bfd1edcc79f91e7ac79cd1e53c794b1e49478fd1dfcc77c91dd9476bd1d7d474ff1d354749b1cfcc73671cafc72ad1bfdc6ff51bf346fb91be546f791bdac6f491bc946ecb1b9f46e3f1b7546d9d1b5546d491b4ac6cfd1b3646cd71b32c6c9b1b1fc6c771af746bc91adec6b331ab4c6a991a79469df1a71c69b51a6b4698f1a5f469731a3fc68d519fe467ed19fac67e719e64676d19da466dd19a3c6635197cc65cb196dc65ad193e464db191b463cd18d54634f18cdc632918c945fd517cec5f2d17b4c5ebd17adc5e9f17a345e69177945db3175e45d59173bc5ce9172545c5d16fcc5bd516e745b7316d5c5ae916b2c5aa316a3c59a7165a4595f15f6457d715d64575515b7456db15b3c56ad158cc562f156dc55a91555455391546c54c71529c545914f9c53e314f6c53d514ddc536514d5c532d14c5c52df14b6452af14a645297149bc523f147f451ef1478c51d31465c515f13fdc4feb13e944f7b13dd44ee913b4c4ea913a6c4e551393c4df3137b44d9f135944d59134ec4d1b1339c4cdb132bc4c5d1316c4c5712fd44beb12f7c4bdd12ecc4ba712e2c4b7712d4c4b4d12cdc4b3512b744ad51297c4a57128d449fd127cc49e51274c49bd126ec495b124f4492b1245448eb123a448e5122b447ed11fa4477d11dac475d11d1c474511ce4471b11bcc46ed11b9446df11ad4469f11a64467511914462d117d445e31176445cd1168c459d115dc45731147c44e71137444cf1124c447d111a4445f111143ffb0ffc43fdf0fe2c3f670fd643f530fcf43f1f0fc443ee70fb6c3eb90fac43e8f0f9943e5d0f9343e3f0f8b43e230f79c3dd90f64c3d7b0f5b43d690f5143d370f4c43d270f3c43cd30f31c3cb30f2a43c970f23c3c650f17c3c490efd43bf30efbc3be70eeb43b930ecfc3b390ec8c3af90ebcc3ae50eb3c3ac90eaec3aa30ea443a670e93c3a3d0e8cc3a270e89439fd0e7bc39e90e77c39cd0e71439a90e69c39a30e5f4396b0e51c39290e494391d0e3ec38f30e38c38d50e32438b90e2ac38a70e264388f0dffc37f70dfc437d90dec437af0dd7437570dc5436eb0db7436d10db2c36b50d9b4364d0d8a435ef0d75435ab0d59435470d4d434fd0d3cc34e50d2a434930d1a434670d18c33eb0cf5c33910ce2433590cd3c33250cbbc32e90ca9c329b0ca5432870c9bc326b0c97432530c91c32330c8a431ff0c7c431ed0c79431df0c72431c70c6ac31990c5cc316f0c59c31490c4dc312d0c46c31130c3dc30f50bfec2ff90bfd42fdd0bf2c2f990bddc2f6f0bd4c2f3f0bca42eff0bbe42ef10bbac2ea90ba5c2e6d0b9542e490b90c2e390b8b42e1f0b8642df50b7942dd30b6442d710b4bc2d2b0b48c2cf90b3cc2cdb0b33c2cb10b2b42c950b2242c6b0b1442c4b0aff42bed0af7c2bdb0af342bc30aed42b8d0ae2c2b550abc42ae30ab5c2ad10aaec2ab90a9cc2a670a94c2a490a8dc2a2f0a8a429f50a7a429e30a76c29d50a6c429ab0a5dc294d0a4b429170a3e428ed0a3ac28bd0a294288b0a1bc286909fc4279d09dcc275f09d54274909d1c26f509bcc26ef09af426ad099d42671099a42659099342647098bc2623098742615097e425f3097ac25e50973c25b1095e425750953c2543093f424fb093dc24ef0934c24b50929c2479091ac24550913c242908fec23f308fb423d108ee4239f08e64238f08df4237508d64235708d2c234508cbc232d08bfc22f108b9c22db08af422b108abc22ab08a8c229d08a1c225b0895c224f08924223f088cc2231088b422250887c21fb087d421df0876421b3086bc2189086142177084c421290848c210d07f941fe107f4c1fc907ef41f9107e341f7f07da41f6307d2c1f3107bdc1eeb07b741ed707afc1eb307ab41e91079b41e67079641e4f078941e190785c1e13077bc1ded077841ddb077441db7076c41d87075f41d53074cc1d1d0743c1d09073fc1cf3073c41cc70730c1cb5072ac1c9f072741c91071d41c73071bc1c49070b41c1f06fdc1bf506fc41be306f2c1bbf06e8c1b9d06e541b8f06de41b7706dcc1b6506d6c1b4f06d341b3106c8c1afb06be41aed06b0c1ab306a9c1aa106a4c1a7b069bc1a690697c1a53069441a4d068fc1a35068a41a270688c1a15067fc19fd067e419f1067ac19d50674c19c7066dc19a5065fc1955065241943064e419270647c18fd063d418e50636418c5062ec18a906284187f061dc18710619c185b0615417f305fa417bf05e94179f05e54178305dd4175f05d74174b05cd4173305bf416ed05b8416db05b3416c305adc16b105aa4168d059e4166105954164f059141639058dc1633058ac16250586c160f0583415fb057c415df0575c15bb056d415a705674158f05564153b054dc152f054a415130543414ff053d414e70532c14bd052e414ab0525414770517414570513414230505413f904fac13e704f3c13c304e64139704e4c137b04da4136104d44133704c34130704bf412f104bbc12e304b7412c504ae412b304a5c128f049b4125f0491c1243048d4122b0487c121d0486412110482c11f5047cc11ef0479c11e10472c11b70467c118d0460c117704564114d0451c11390448c11150441410f70433410c9042ec10b10429410a30425c107b041e410750413c0ffd03fec0ff703fa40fd103f140fa303e6c0f9503dfc0f7d03de40f7103dac0f6103d540f5303d3c0f2903bfc0efb03bcc0ec903ae40ead03a9c0e99039f40e75039bc0e590395c0e45038ec0e2f038a40e210386c0dff037dc0ddb037340dbd036ac0d93036140d79035740d5b0353c0d3f034cc0d2d034940d090341c0cfb033ac0cdf0332c0caf032140c7d031dc0c6d031840c35030a40c0d02ffc0bdd02f140bab02e940b9b02e240b7b02d940b6302d5c0b5102cec0b3902c440b0b02c0c0afd02bcc0ae702b840ad302b240abb02adc0aaf02aa40a93029fc0a67029540a4b028fc0a3d028e40a31028840a150284c0a07027dc09eb0279409dd0270409bf026ec09ad0268c09950264409830257c0941024f40935024bc09130242c0905023b408e10234408c3022fc08b10229c089b0221c087d021bc085d0214c082902074081b01ffc07df01f24079f01e74079901e2c078101dd4076f01d9c075701cf4072d01c4c070301bdc06f501ba406e301b3406cb01afc06b901a74069501a140679019cc06650196c064d019240641018ec06310189406230187c0617018440607017ec05f9017d405ed0179c05d10170c05bd016940593015f4055f0154c054d014fc05290146c05150142c04fd0133c04c1012dc04ab012a4049d01204047f011ec0455010e4042d010ac041f01064040f00ff403d700f2c03af00ea403a100e6c038500e0c037f00ddc037100d9c035b00d64035500cf4032f00c1c030500c0402f900b5c02cf00acc02ad00a7c028700a0c027b009d4026b0097c025d00964024b009040235008cc022f0085c020b008240205007f401f70078401df0074c01c3006c401990062c0187005fc01630058401550053c0145004e40133004ac010f0043401090039400c7002e400b5002b4008b0020c007d001cc006700184003b000bc001f

def eighteenReferenceExponent (i:ℕ) : ℕ := (packed18BitTable >>> (18*i))%262144

def eighteenNormalizedPositive : Finset ℕ := ([5,13,17,216268,41590,96808,241,257,46261,87722,258047,5116,125026]:List ℕ).toFinset

def eighteenSurvivingOrbits : Finset (Finset ℕ) := eighteenNormalizedPositive.image (orbit 18)

end

section

variable {K : Type*} [Field K]

def differenceFiber (d : ℕ) (a b : K) : Set K :=
  {x : K | (x + a) ^ d + x ^ d = b}

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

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

theorem ncard_differenceFiber_le_diffUnif (n d : ℕ) (a b : GaloisField 2 n)
    (ha : a ≠ 0) :
    (differenceFiber d a b).ncard ≤ OMA.S_oeis_a401119.diffUnif n d := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply le_csSup
  · refine ⟨Nat.card (GaloisField 2 n), ?_⟩
    rintro m ⟨u, hu, v, rfl⟩
    exact Set.ncard_le_card _
  · exact ⟨a, ha, b, rfl⟩

omit [CharP K 2] in
theorem power_injective_of_inverse (d e : ℕ)
    (hinv : ∀ x : K, (x ^ d) ^ e = x) :
    Function.Injective (fun x : K => x ^ d) := by
  intro x y h
  have hh := congrArg (fun z : K => z ^ e) h
  simpa only [hinv] using hh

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

end

section

open OMA.S_oeis_a401119

theorem diffUnif_eq_of_frobenius_or_inverse_residue {t d r j : ℕ} (ht : 2 ≤ t)
    (hd : d ≠ 0) (hr : r ≠ 0) (hj : j < t)
    (h : d = (2 ^ j * r) % (2 ^ t - 1) ∨
      (d * r) % (2 ^ t - 1) = 2 ^ j) : diffUnif t d = diffUnif t r := by
  rcases h with h | h
  · rw [h] at hd ⊢
    exact diffUnif_shift_mod t r j (by omega) hr hd
  · have hfour : 4 ≤ 2 ^ t := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ht
    have hone : 2 ^ t % (2 ^ t - 1) = 1 := by
      have hp : Nat.ModEq (2 ^ t - 1) (2 ^ t) 1 := Nat.modEq_sub (by omega)
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ t - 1)] using hp
    have hm : (d * (2 ^ (t - j) * r)) % (2 ^ t - 1) = 1 := by
      calc
        _ = ((d * r) * 2 ^ (t - j)) % (2 ^ t - 1) := by ac_rfl
        _ = (((d * r) % (2 ^ t - 1)) * 2 ^ (t - j)) % (2 ^ t - 1) :=
          (Nat.mod_mul_mod _ _ _).symm
        _ = 1 := by rw [h, ← pow_add, show j + (t - j) = t by omega, hone]
    exact (diffUnif_eq_of_mod_inverse t d (2 ^ (t - j) * r) (by omega) hd
      (Nat.mul_ne_zero (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hr) hm).trans
        (diffUnif_frobenius t r (t - j))

theorem power_period (n : ℕ) :
    Nat.ModEq (2 ^ n - 1) (2 ^ n) 1 := by
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  exact Nat.modEq_sub (by omega)

theorem two_coprime_mersenne {n : ℕ} (hn : 0 < n) :
    Nat.Coprime 2 (2 ^ n - 1) := by
  apply Nat.coprime_of_mul_modEq_one (2 ^ (n - 1))
  rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  exact power_period n

theorem orbit_member_coprime {n d e : ℕ} (hn : 0 < n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    Nat.gcd e (2 ^ n - 1) = 1 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
  have hprod : Nat.Coprime (2 ^ k * d) (2 ^ n - 1) :=
    Nat.coprime_mul_iff_left.mpr ⟨(two_coprime_mersenne hn).pow_left k, hd⟩
  exact (Nat.mod_modEq (2 ^ k * d) (2 ^ n - 1)).gcd_eq.trans hprod

theorem orbit_member_Icc {n d e : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    e ∈ Finset.Icc 1 (2 ^ n - 2) := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hlt : e < 2 ^ n - 1 := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
    exact Nat.mod_lt _ (by omega)
  have hcop := orbit_member_coprime (by omega : 0 < n) hd he
  have hne : e ≠ 0 := by
    intro he0
    rw [he0, Nat.gcd_zero_left] at hcop
    omega
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

end

end MathFleet.W23.A401119
