import Mathlib.Tactic

/-! A width-optimal 467-family cover on all masked nonunits up to 10^17.
The bit-sieve and prefix soundness are taken from the individually accepted
stock source, Git blob 4ad8376080b3ef3fe8676209c38dd35a551238f7.
This certificate uses a smaller family bank and a rebuilt residual assignment. -/

namespace SierpinskiSharpCardinalityResidueFamilies

abbrev Family := Nat × Nat × Nat

def certifiedAt (period residue : Nat) (t : Family) : Bool :=
  let a := t.1
  let d := t.2.1
  let f := t.2.2
  decide (0<a ∧ 0<d ∧ 0<f ∧ f ∣ 5*a^2*d+1 ∧
    5*a*d ∣ 278460*period ∧ 5*a*d ∣ 278460*residue+1+f)

def valid (period mask : Nat) (families : List Family) : Bool :=
  (List.range period).all (fun residue =>
    mask.testBit residue || families.any (certifiedAt period residue))

theorem lift {k period mask : Nat} {families : List Family} (positive : 0<period)
    (certificate : valid period mask families = true)
    (occupied : mask.testBit (k%period) = false) :
    ∃ t ∈ families, 0<t.1 ∧ 0<t.2.1 ∧ 0<t.2.2 ∧ t.2.2 ∣ 5*t.1^2*t.2.1+1 ∧
      5*t.1*t.2.1 ∣ 278460*k+1+t.2.2 := by
  change (List.range period).all (fun r => mask.testBit r || families.any (certifiedAt period r)) = true at certificate
  have hit := List.all_eq_true.mp certificate (k%period) (List.mem_range.mpr (Nat.mod_lt _ positive))
  change (mask.testBit (k%period) || families.any (certifiedAt period (k%period))) = true at hit
  rw [occupied, Bool.false_or] at hit
  obtain ⟨⟨a,d,f⟩,hm,pass⟩ := List.any_eq_true.mp hit
  change decide (0<a ∧ 0<d ∧ 0<f ∧ f ∣ 5*a^2*d+1 ∧
    5*a*d ∣ 278460*period ∧ 5*a*d ∣ 278460*(k%period)+1+f) = true at pass
  obtain ⟨ha,hd,hf,hdiv,⟨u,hu⟩,⟨v,hv⟩⟩ := of_decide_eq_true pass
  refine ⟨(a,d,f),hm,ha,hd,hf,hdiv,⟨v+u*(k/period),?_⟩⟩
  change 278460*k+1+f = (5*a*d)*(v+u*(k/period))
  calc
    278460*k+1+f = 278460*(k%period+period*(k/period))+1+f := by rw [Nat.mod_add_div]
    _ = (278460*(k%period)+1+f)+(278460*period)*(k/period) := by
      simp only [Nat.mul_add, Nat.mul_assoc]
      omega
    _ = (5*a*d)*(v+u*(k/period)) := by
      rw [hv,hu]
      simp only [Nat.mul_add,Nat.mul_assoc]

def families3850 : List Family := [(5,1,14),(5,1,9),(49,1,174),(49,1,69),(325,1,4094),(325,1,129),(15,5,29),(25,2,329),(25,2,19),(50,6,179),(15,5,194),(50,6,419),(44,2,1019),(44,2,19),(49,11,34),(49,11,3884),(110,1,129),(110,1,469),(165,1,4694),(1,110,29)]

def mask3850 : Nat := 0x2850108409080a14802102421204200942808481080050a00108101004210042048424084010050101001080a14042102420284000840108481080210a021004210142800400484010a40108121090010048140424084202840008409000a14002100421204200942808401084050a021081210142800420404240040128501080210802100401024002052008409084810802502021204210142808420084050a4010810100021004a140424084200050100409080a14802102021204000940008481084050a021080210142900420484200840128101090010808140421004202842008409004810000108021204210142808400484050a4010812109021004a140424004002850108409080210800102401204200842808480084050202100121014210042008424084010850108021080a14042002420005200040908481080250a021204010140000420484050a4010802101021004a140420084202850108409080814002102421204200942800401004010802108121010290040048404084012850109021080a14042100420285200840908001080050a00120421004280842048405024010010109021004a100424084002850108401080a14802102421004200140808481084050a02108001014010042048424084000840101021

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
theorem checked3850 : valid 3850 mask3850 families3850 = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
theorem count3850 : ((List.range 3850).filter (fun r => !mask3850.testBit r)).length = 3198 := by decide +kernel

def families1936 : List Family := [(44,2,1019),(44,2,19),(88,2,299),(32,2,19),(121,6,1469),(88,2,259),(32,2,539),(11,33,149),(121,6,299),(11,33,134),(121,1,294),(121,1,249),(11,22,29),(11,22,459)]

def mask1936 : Nat := 0xd55f3f57fb5d1f57f55fff55ff5fd75ffd1ff75d7e4fd55b7f57ff5d5f47fd5fcf55fe5f475ffd5ff75d7f5fd55f7f47ff5d5f13fd5eff55ff5fd75bfd5ff35d7f1fd15f7f57ff5d5f57fd5fff51ff5fd74cfd5fb75d7f5fd55e7f57fc5d5f47f45fff55ff5fd75ffd5ff75c7f5fd55b3f57ef5d5f57fd5fbf55ff1fd75bfd1ff7557f5fd55f7f57ff5d1f57fd5ecf55fb5fd75ffd5fe75d7f4fd55e7f47ff5d5f57fd5fff55ff5fc75ffd5fb35d7e5fd55f7f57fb5d5f53fd5fbf51ff5f575ffd5ff75d7f5fd15f7f57ec5d5f17fd5fff55fe5fd75cfd5fe7547f5fd55f7f57ff5d5f57fc5fff55fb1fd74ffd5ff75d7f1f

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
theorem checked1936 : valid 1936 mask1936 families1936 = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
theorem count1936 : ((List.range 1936).filter (fun r => !mask1936.testBit r)).length = 516 := by decide +kernel

def families3875 : List Family := [(5,1,14),(5,1,9),(325,1,4094),(325,1,129),(15,5,29),(25,2,329),(25,2,19),(50,6,179),(15,5,194),(50,6,419),(31,15,74),(31,15,974),(125,1,449),(125,1,174),(75,15,854),(75,15,494)]

def mask3875 : Nat := 0x425004010852109429004a1480250a4212802108429080a1484250a400285210940108421484250a421205200942908480084210a4212852109429004a048425004210812109429084a1480250a4212800108429084a1404250a401285210940108421480250a4212852009429084a0084210a4212852101429004a148405004210852109429084a1480240a4212802108029084a1484250a40128521094010842148425024212852009429084a0084210a0212852109428004a148425004210852109429004a1480250a4012802108429084a1484250a400285210940108021484250a421285200942908480084210a4212052109429004a148425004210812109429084a0480250a4212802108429084a1404250a401285010940108421484250a4212852009429084a0080210a4212852109429004a148405004210852101429084a1480250a4212802108029084a1484240a40128521094010842148425024212852009409084a0084210a4212852109428004a148425000210852109429084a1480250a4012802108429004a1484250a401285210940108021484250a4202852009429084a0084210a42120521094290048148425004210852109429084a0480250a4212802108429084a1484250a401285010940108421404250a4212852009429

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
theorem checked3875 : valid 3875 mask3875 families3875 = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
theorem count3875 : ((List.range 3875).filter (fun r => !mask3875.testBit r)).length = 2960 := by decide +kernel

def survives (k : Nat) : Bool :=
  mask3850.testBit (k%3850) && mask1936.testBit (k%1936) && mask3875.testBit (k%3875)

theorem covered_or_survives (k : Nat) :
    (∃ a d f : Nat, 0<a ∧ 0<d ∧ 0<f ∧ f ∣ 5*a^2*d+1 ∧ 5*a*d ∣ 278460*k+1+f) ∨
    survives k = true := by
  by_cases h0 : mask3850.testBit (k%3850) = false
  · obtain ⟨⟨a,d,f⟩,_,properties⟩ := lift (by decide : 0<3850) checked3850 h0
    exact Or.inl ⟨a,d,f,properties⟩
  by_cases h1 : mask1936.testBit (k%1936) = false
  · obtain ⟨⟨a,d,f⟩,_,properties⟩ := lift (by decide : 0<1936) checked1936 h1
    exact Or.inl ⟨a,d,f,properties⟩
  by_cases h2 : mask3875.testBit (k%3875) = false
  · obtain ⟨⟨a,d,f⟩,_,properties⟩ := lift (by decide : 0<3875) checked3875 h2
    exact Or.inl ⟨a,d,f,properties⟩
  have yes {b : Bool} (h : b ≠ false) : b = true := by cases b <;> simp_all
  exact Or.inr (by simp [survives, yes h0, yes h1, yes h2])

end SierpinskiSharpCardinalityResidueFamilies

namespace SierpinskiSharpCardinalityBitmap

def fastBit (m i : ℕ) : Bool := decide (m / 2^i % 2 = 1)

lemma fastBit_eq (m i : ℕ) : fastBit m i = m.testBit i :=
  Nat.testBit_eq_decide_div_mod_eq.symm


lemma periodic_bit {q mask stride K r B : ℕ} (hq : 0 < q) (hqK : q ≤ K)
    (hperiod : B >>> q = B % 2^(K-q))
    (hlow : ∀ i : ℕ, i < q → B.testBit i = mask.testBit ((r+(stride%q)*i)%q)) :
    ∀ i : ℕ, i < K → B.testBit i = mask.testBit ((r+stride*i)%q) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hsmall : i < q
    · rw [hlow i hsmall]
      congr 1
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    · have hqi : q ≤ i := by omega
      have hdec : i-q < i := by omega
      have hb : B.testBit i = B.testBit (i-q) := by
        have h := congrArg (fun v : ℕ => v.testBit (i-q)) hperiod
        simpa only [Nat.testBit_shiftRight, Nat.add_sub_of_le hqi,
          Nat.testBit_mod_two_pow, show decide (i-q < K-q) = true by simp [show i-q < K-q by omega],
          Bool.true_and] using h
      rw [hb, ih (i-q) hdec (by omega)]
      congr 1
      have he : r+stride*i = r+stride*(i-q)+q*stride := by
        calc
          r+stride*i = r+stride*((i-q)+q) := by rw [Nat.sub_add_cancel hqi]
          _ = r+stride*(i-q)+q*stride := by ring
      rw [he, Nat.add_mul_mod_self_left]

lemma periodic_for_residue {q mask stride K r B t : ℕ}
    (hq : 0 < q) (hqK : q ≤ K) (ht : t < K)
    (hperiod : B >>> q = B % 2^(K-q))
    (hlow : ∀ i : ℕ, i < q → B.testBit i = mask.testBit ((r%q+(stride%q)*i)%q)) :
    B.testBit t = mask.testBit ((r+stride*t)%q) := by
  rw [periodic_bit hq hqK hperiod hlow t ht]
  congr 1
  simp only [Nat.add_mod, Nat.mod_mod]

def bitMask : List ℕ → ℕ
  | [] => 0
  | i::is => (1 <<< i) ||| bitMask is

lemma bitMask_spec (xs : List ℕ) (i : ℕ) : (bitMask xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [bitMask]
  | cons a xs ih =>
    rw [bitMask, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def intersection : List ℕ → ℕ → ℕ
  | [], cap => cap
  | b::bs, cap => if cap = 0 then 0 else intersection bs (b &&& cap)

lemma intersection_bit {bs : List ℕ} {cap i : ℕ} (hc : cap.testBit i = true)
    (hb : ∀ b ∈ bs, b.testBit i = true) :
    (intersection bs cap).testBit i = true := by
  induction bs generalizing cap with
  | nil => exact hc
  | cons b bs ih =>
    have hnonzero : cap ≠ 0 := by
      intro h
      simp [h] at hc
    rw [intersection, if_neg hnonzero]
    apply ih
    · simp only [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hb b (by simp), hc⟩
    · intro a ha
      exact hb a (by simp [ha])

end SierpinskiSharpCardinalityBitmap

namespace SierpinskiSharpCardinalityBitmap

structure BasisPattern where
  q : ℕ
  mask : ℕ
  inv : ℕ
  basis : ℕ

def basisRow (_M W : ℕ) (e : BasisPattern) (r : ℕ) : ℕ :=
  (e.basis / 2^((e.inv*r)%e.q)) % 2^W

def basisValid (M W : ℕ) (e : BasisPattern) : Bool :=
  decide (0<e.q ∧ e.q≤W ∧ (M*e.inv)%e.q=1 ∧
    e.basis >>> e.q = e.basis % (1 <<< W)) &&
  (List.range e.q).all (fun i =>
    decide (e.basis.testBit i = e.mask.testBit (((M%e.q)*i)%e.q)))

lemma basisRow_sound {M W : ℕ} {e : BasisPattern}
    (hv : basisValid M W e = true) {r t : ℕ} (ht : t<W) :
    (basisRow M W e r).testBit t = e.mask.testBit ((r+M*t)%e.q) := by
  have h := Bool.and_eq_true_iff.mp hv
  have hp : 0<e.q ∧ e.q≤W ∧ (M*e.inv)%e.q=1 ∧
      e.basis >>> e.q = e.basis % (1 <<< W) := of_decide_eq_true h.1
  let d := (e.inv*r)%e.q
  have hd : d<e.q := Nat.mod_lt _ hp.1
  have hperiod : e.basis >>> e.q = e.basis % 2^((W+e.q)-e.q) := by
    simpa only [Nat.add_sub_cancel,Nat.shiftLeft_eq,one_mul] using hp.2.2.2
  have hlow : ∀ i : ℕ, i<e.q →
      e.basis.testBit i = e.mask.testBit ((0+(M%e.q)*i)%e.q) := by
    intro i hi
    simpa only [Nat.zero_add] using
      (of_decide_eq_true (List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)))
  have hb := periodic_bit hp.1 (show e.q≤W+e.q by omega) hperiod hlow
    (d+t) (show d+t<W+e.q by omega)
  have hinv : (M*d)%e.q = r%e.q := by
    dsimp [d]
    calc
      (M*((e.inv*r)%e.q))%e.q = ((M*e.inv)*r)%e.q := by
        simp only [Nat.mul_mod,Nat.mod_mod,Nat.mul_assoc]
      _ = r%e.q := by rw [Nat.mul_mod,hp.2.2.1]; simp
  have hr : (basisRow M W e r).testBit t = e.basis.testBit (d+t) := by
    simp only [basisRow,← Nat.shiftRight_eq_div_pow,Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight,ht,decide_true,Bool.true_and,d]
  rw [hr,hb]
  congr 1
  calc
    (0+M*(d+t))%e.q = ((M*d)%e.q+(M*t)%e.q)%e.q := by
      rw [Nat.zero_add,Nat.mul_add,Nat.add_mod]
    _ = (r%e.q+(M*t)%e.q)%e.q := by rw [hinv]
    _ = (r+M*t)%e.q := (Nat.add_mod r (M*t) e.q).symm

end SierpinskiSharpCardinalityBitmap



namespace SierpinskiSharpCardinalityFiniteRange

private def families : List (ℕ × ℕ × ℕ) :=
  [(5,1,14),(5,1,9),(49,1,174),(49,1,69),(325,1,4094),(325,1,129),(15,5,29),(25,2,329),(25,2,19),(50,6,179),(15,5,194),(50,6,419),(44,2,1019),(44,2,19),(31,15,74),(31,15,974),(49,11,34),(88,2,299),(184,2,19),(335,2,499),(77,23,34),(59,10,249),(59,10,699),(370,1,2749),(370,1,249),(32,2,19),(92,19,1299),(49,11,3884),(125,1,449),(125,1,174),(75,15,854),(184,2,17819),(53,5,949),(725,2,8099),(75,15,494),(201,10,4499),(121,6,1469),(2369,1,209409),(1,1897,34),(359,1,1374),(1059,2,6449),(35,19,104),(967,1,654),(1096,2,46379),(201,10,449),(335,2,2249),(950,1,369),(67,30,749),(95,1,654),(53,5,74),(950,1,12229),(3,667,134),(35,19,1119),(201,5,13649),(95,1,69),(95,5,74),(23,23,454),(201,5,74),(19,43,144),(88,2,259),(725,2,649),(95,5,3049),(426,5,30449),(95,10,619),(426,5,149),(3,667,224),(32,2,539),(1185,1,9374),(319,2,3929),(11,33,149),(121,6,299),(341,1,109),(46,31,3009),(95,10,729),(1335,1,9149),(11,33,134),(415,1,174),(551,1,94),(121,1,294),(1335,1,974),(86,19,4419),(8,73,39),(319,2,259),(415,1,49),(415,1,4949),(415,1,17574),(157,7,25374),(645,2,9929),(341,1,5334),(44,47,5759),(1702,1,229),(251,7,34),(110,1,129),(713,1,18969),(121,1,249),(283,2,4739),(11,22,29),(509,1,9),(1406,1,143249),(97,5,349),(11,165,1349),(107,15,1274),(517,1,24749),(1561,1,69),(1875,1,117974),(382,1,9),(259,7,69054),(43,31,419),(1702,1,63249),(16,118,759),(193,1,3449),(131,1,6129),(281,1,2269),(1015,1,69),(1185,1,749),(1,307,384),(2,622,319),(191,6,37739),(107,10,2299),(113,10,6449),(41,19,144),(298,6,2339),(13,179,584),(4,473,79),(489,2,59),(53,43,4194),(1431,1,76409),(1346,1,4509),(2309,1,9),(1,571,84),(1058,2,19),(32,58,3759),(1169,1,174),(713,1,134),(1015,1,74654),(485,1,574),(212,10,99),(46,31,109),(843,2,59),(1403,1,149),(27,67,89),(7,163,384),(1130,1,42849),(131,1,9),(640,2,299),(645,2,419),(3,274,59),(19,43,294),(16,67,2199),(278,6,899),(94,19,1529),(8,151,1239),(107,10,249),(1,1891,394),(11,22,459),(157,6,25499),(538,2,152339),(278,2,13099),(116,11,3719),(167,1,9),(1,179,4),(167,1,549),(2187,1,134),(47,43,924),(61,19,429),(127,5,5449),(131,1,189),(1965,1,7574),(1111,2,409),(86,19,159),(97,5,674),(337,2,59),(1,223,4),(6,334,1019),(845,1,3054),(55,41,2074),(341,1,254),(8,73,599),(173,1,10689),(1875,1,149),(211,2,1489),(845,1,1169),(1,239,299),(1191,1,13934),(278,2,59),(302,1,69),(814,1,17529),(1705,1,58374),(124,2,859),(124,2,179),(421,1,3489),(422,1,8169),(107,15,674),(1,669,239),(181,1,2374),(59,23,34),(569,2,4699),(958,2,12419),(5,127,324),(1,179,224),(167,1,254),(298,6,1139),(807,1,149),(2114,1,1889),(181,1,69),(19,43,539),(1,1558,49),(35,43,944),(23,23,134),(537,1,2534),(640,2,13699),(149,14,3709),(13,149,649),(241,7,6474),(5,251,74),(454,1,7989),(61,19,264),(157,1,369),(394,1,11249),(939,2,299),(723,1,186689),(1,1918,69),(779,1,189),(687,1,1769),(886,1,36009),(313,1,34989),(19,43,924),(47,43,514),(277,1,129),(1866,1,7349),(131,1,1589),(671,1,54),(1,151,4),(1,753,269),(1,2323,264),(542,1,50649),(149,14,419),(517,1,54),(1346,1,7749),(149,1,9),(319,1,1229),(269,1,3849),(1121,1,1854),(227,1,69),(83,11,34),(1,1038,179),(1,2117,134),(485,1,2049),(110,1,469),(5,127,49),(1,466,259),(1,1897,279),(1,1465,74),(1,191,239),(1,131,164),(703,2,9169),(173,1,509),(313,1,109),(199,2,139),(6,227,29),(7,163,104),(467,1,14),(27,67,2744),(1,163,4),(13,179,259),(597,1,127289),(257,1,9),(1,934,519),(157,5,2249),(317,2,19),(1,727,909),(298,1,89),(2150,1,2229),(1,358,9),(526,1,369),(1,197,29),(1981,1,284374),(1,394,9),(173,1,3054),(386,2,78419),(1,263,4),(1077,2,55499),(514,2,59),(1,1918,139),(71,19,1814),(1705,1,249),(471,1,14),(1,543,194),(193,5,2074),(1,501,14),(263,6,629),(1643,1,71414),(8,151,39),(353,6,2309),(1227,1,14),(1,1607,574),(922,1,22489),(341,1,2289),(1,2099,2624),(139,1,54),(1,1726,9),(1,1803,14),(313,1,749),(131,1,14),(1671,1,31094),(1,167,19),(53,11,4544),(4,223,939),(1,167,209),(496,2,139),(879,1,133214),(4,409,39),(298,2,19),(223,1,29),(1,519,44),(1,502,279),(271,1,26229),(239,1,31734),(1437,1,254),(1,619,24),(2021,1,1449),(131,1,9534),(887,2,19),(995,1,174),(11,41,79),(509,1,1449),(16,118,199),(1,547,114),(877,1,69),(139,1,1789),(2,827,119),(311,1,134),(394,1,69),(733,1,309),(4,271,219),(293,7,34),(382,1,81069),(1,163,204),(521,2,89),(1,1761,74),(1699,1,69),(538,2,19),(6,173,209),(1,167,44),(1169,1,734),(431,1,849),(1,1762,89),(61,19,3399),(131,1,54),(271,1,14),(11,73,1299),(16,106,3479),(446,5,14249),(61,19,104),(1,1843,144),(1,991,84),(1739,1,129),(31,47,404),(227,1,3734),(723,1,14),(563,1,54),(1129,1,14),(1,1299,29),(383,1,9),(633,2,12179),(1,239,4),(412,2,89339),(458,2,8099),(2187,1,178469),(313,1,214),(3,307,314),(8,151,59),(32,58,79),(786,1,329),(43,43,404),(7,199,34),(44,47,79),(179,2,49),(1633,1,609),(2,211,9),(1,1559,1949),(157,10,649),(961,2,59),(1293,1,14),(1,523,654),(921,1,47654),(917,1,60934),(4,157,79),(317,5,33949),(1,1583,4),(1,823,84),(503,1,2369),(1,262,69),(149,7,22854),(2,607,1349),(1,1502,29),(61,22,89),(1,737,194),(1,908,239),(2,466,39),(1454,1,1174509),(831,1,246629),(193,1,20694),(614,2,198419),(3,149,14),(3,647,29),(1883,1,69),(3,628,59),(2,211,469),(5,451,24),(1934,1,49),(4,214,439),(5,277,199),(573,2,59),(573,2,55649),(1,1021,69),(5,219,944),(6,157,479),(373,1,9),(1111,1,32654),(431,1,1094),(411,1,854),(2,398,19),(1418,1,9),(453,1,73289),(1279,1,9149),(2,157,349),(1093,1,663694),(786,1,9389),(2326,1,26289),(373,1,77294),(502,1,29),(1,1179,134),(662,1,243469),(849,1,14189),(905,1,83574),(165,1,4694),(1,151,14),(1931,1,81414),(2,151,159),(1,313,174),(5,277,174),(446,1,9),(411,1,14),(1,1154,199),(3,131,44),(253,2,33689),(789,1,14),(831,1,14),(571,1,181134),(1,1084,139),(3,149,479),(671,1,94),(1,151,84),(1,501,179),(1,211,24),(2049,1,14),(1,347,124),(771,2,179),(22,46,19),(386,1,29),(1,110,29),(537,1,102989),(1,772,39),(2,787,1749),(1,251,314),(259,7,34)]

private def validFamily (t : ℕ × ℕ × ℕ) : Bool :=
  decide (0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.2.2 ∣ 5*t.1^2*t.2.1+1)

private def fits (n : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  decide (5*t.1*t.2.1 ∣ n+t.2.2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem all_valid : families.all validFamily = true := by decide +kernel

def good (n : ℕ) : Bool := decide (n = 1) || families.any (fits n)

private def familyBank : Array (ℕ × ℕ × ℕ) := families.toArray

def ownerHit (n id : ℕ) : Bool :=
  if n=1 then true else
    if h : id < familyBank.size then fits n familyBank[id] else false

theorem ownerHit_sound {n id : ℕ} (ok : ownerHit n id = true) : good n = true := by
  by_cases unit : n=1
  · simp [good,unit]
  · by_cases range : id < familyBank.size
    · have fit : fits n familyBank[id] = true := by simpa [ownerHit,unit,range] using ok
      have member : familyBank[id] ∈ families := by
        simp [familyBank]
      apply Bool.or_eq_true_iff.mpr
      exact Or.inr (List.any_eq_true.mpr ⟨_,member,fit⟩)
    · simp [ownerHit,unit,range] at ok

def masks : List (ℕ × ℕ) := [(23,4178),(43,340798646),(29,6588774),(19,7558),(59,2323434605418366),(47,18835637523434),(11,1594),(89,46407209737292398989844478),(37,12048781294),(31,1916651182),(67,3660145826484698782),(41,1867241186814),(83,1257535800131598351022014),(53,1235138021096878),(73,801827491959699061758),(97,13273208295288282532824480766),(107,1534246092520493449164376367102),(127,4624538610445492180189527913733283838),(103,216860567636961622674791858174),(109,131160268505048864256579317530622),(101,2182831581441917915888233737982),(61,2273613226524528638),(113,2086600993532990144149029168045694),(79,90262783041439694060286),(71,1904538357533391683582)]

def passes (tests : List (ℕ × ℕ)) (n : ℕ) : Bool :=
  tests.all (fun v => v.2.testBit (n % v.1))


lemma good_prime {n : ℕ} (hp : n.Prime) (hg : good n = true) :
    ∃ a d f : ℕ, 0 < a ∧ 0 < d ∧ 0 < f ∧ f ∣ 5*a^2*d+1 ∧ 5*a*d ∣ n+f := by
  have h : n = 1 ∨ families.any (fits n) = true := by
    simpa only [good, Bool.or_eq_true, decide_eq_true_eq] using hg
  rcases h with h | h
  · exact (hp.ne_one h).elim
  · obtain ⟨⟨a,d,f⟩, mem, hm⟩ := List.any_eq_true.mp h
    have hv := List.all_eq_true.mp all_valid (a,d,f) mem
    change decide (0<a ∧ 0<d ∧ 0<f ∧ f ∣ 5*a^2*d+1) = true at hv
    change decide (5*a*d ∣ n+f) = true at hm
    obtain ⟨ha,hd,hf,hfac⟩ := of_decide_eq_true hv
    exact ⟨a,d,f,ha,hd,hf,hfac,of_decide_eq_true hm⟩

private theorem sub3850 : SierpinskiSharpCardinalityResidueFamilies.families3850.all (fun t => decide (t ∈ families)) = true := by
  set_option maxRecDepth 20000 in decide +kernel

private theorem sub1936 : SierpinskiSharpCardinalityResidueFamilies.families1936.all (fun t => decide (t ∈ families)) = true := by
  set_option maxRecDepth 20000 in decide +kernel

private theorem sub3875 : SierpinskiSharpCardinalityResidueFamilies.families3875.all (fun t => decide (t ∈ families)) = true := by
  set_option maxRecDepth 20000 in decide +kernel

private theorem true_of_mask_zero {k Q M : ℕ} {ts : List SierpinskiSharpCardinalityResidueFamilies.Family} (hq : 0<Q)
    (valid : SierpinskiSharpCardinalityResidueFamilies.valid Q M ts = true)
    (subset : ts.all (fun t => decide (t ∈ families)) = true) (zero : M.testBit (k%Q) = false) :
    good (278460*k+1) = true := by
  obtain ⟨t,hm,_,_,_,_,hf⟩ := SierpinskiSharpCardinalityResidueFamilies.lift hq valid zero
  have full : t ∈ families := of_decide_eq_true (List.all_eq_true.mp subset t hm)
  change (decide (278460*k+1 = 1) || families.any (fits (278460*k+1))) = true
  apply Bool.or_eq_true_iff.mpr
  apply Or.inr
  exact List.any_eq_true.mpr ⟨t,full,decide_eq_true_eq.mpr hf⟩

theorem alive_of_failure (k : ℕ) (bad : good (278460*k+1) ≠ true) : SierpinskiSharpCardinalityResidueFamilies.survives k = true := by
  have yes {b : Bool} (h : b ≠ false) : b = true := by cases b <;> simp_all
  have h0 : SierpinskiSharpCardinalityResidueFamilies.mask3850.testBit (k%3850) = true :=
    yes (fun z => bad (true_of_mask_zero (by decide : 0<3850) SierpinskiSharpCardinalityResidueFamilies.checked3850 sub3850 z))
  have h1 : SierpinskiSharpCardinalityResidueFamilies.mask1936.testBit (k%1936) = true :=
    yes (fun z => bad (true_of_mask_zero (by decide : 0<1936) SierpinskiSharpCardinalityResidueFamilies.checked1936 sub1936 z))
  have h2 : SierpinskiSharpCardinalityResidueFamilies.mask3875.testBit (k%3875) = true :=
    yes (fun z => bad (true_of_mask_zero (by decide : 0<3875) SierpinskiSharpCardinalityResidueFamilies.checked3875 sub3875 z))
  simp [SierpinskiSharpCardinalityResidueFamilies.survives,h0,h1,h2]
end SierpinskiSharpCardinalityFiniteRange
namespace SierpinskiSharpCardinalityBitmap

def stride : ℕ := 8952879122460
def bound : ℕ := 100000000000000000
def width : ℕ := 11264

def pat47 : BasisPattern := ⟨47,18835637523434,7,0x2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid47 : basisValid stride width pat47 = true := by decide +kernel

def pat11 : BasisPattern := ⟨11,1594,5,0x27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid11 : basisValid stride width pat11 = true := by decide +kernel

def pat89 : BasisPattern := ⟨89,46407209737292398989844478,27,0x17b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid89 : basisValid stride width pat89 = true := by decide +kernel

def pat37 : BasisPattern := ⟨37,12048781294,7,0xa575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852ba⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid37 : basisValid stride width pat37 = true := by decide +kernel

def pat31 : BasisPattern := ⟨31,1916651182,12,0xf0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid31 : basisValid stride width pat31 = true := by decide +kernel

def pat67 : BasisPattern := ⟨67,3660145826484698782,4,0x3f156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid67 : basisValid stride width pat67 = true := by decide +kernel

def pat41 : BasisPattern := ⟨41,1867241186814,34,0x1f897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid41 : basisValid stride width pat41 = true := by decide +kernel

def pat83 : BasisPattern := ⟨83,1257535800131598351022014,70,0x72af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656da⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid83 : basisValid stride width pat83 = true := by decide +kernel

def pat53 : BasisPattern := ⟨53,1235138021096878,12,0xacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffda⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid53 : basisValid stride width pat53 = true := by decide +kernel

def pat73 : BasisPattern := ⟨73,801827491959699061758,62,0x16eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid73 : basisValid stride width pat73 = true := by decide +kernel

def pat97 : BasisPattern := ⟨97,13273208295288282532824480766,24,0x1fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfde⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid97 : basisValid stride width pat97 = true := by decide +kernel

def pat107 : BasisPattern := ⟨107,1534246092520493449164376367102,8,0x7ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f8⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid107 : basisValid stride width pat107 = true := by decide +kernel

def pat127 : BasisPattern := ⟨127,4624538610445492180189527913733283838,36,0x275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7e⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid127 : basisValid stride width pat127 = true := by decide +kernel

def pat103 : BasisPattern := ⟨103,216860567636961622674791858174,61,0x3fbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid103 : basisValid stride width pat103 = true := by decide +kernel

def pat109 : BasisPattern := ⟨109,131160268505048864256579317530622,95,0x1e6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f58⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid109 : basisValid stride width pat109 = true := by decide +kernel

def pat101 : BasisPattern := ⟨101,2182831581441917915888233737982,46,0x67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fba⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid101 : basisValid stride width pat101 = true := by decide +kernel

def pat61 : BasisPattern := ⟨61,2273613226524528638,42,0x1df5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fa⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid61 : basisValid stride width pat61 = true := by decide +kernel

def pat113 : BasisPattern := ⟨113,2086600993532990144149029168045694,107,0xf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid113 : basisValid stride width pat113 = true := by decide +kernel

def pat79 : BasisPattern := ⟨79,90262783041439694060286,28,0x6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid79 : basisValid stride width pat79 = true := by decide +kernel

def pat71 : BasisPattern := ⟨71,1904538357533391683582,56,0x3fdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid71 : basisValid stride width pat71 = true := by decide +kernel

def tables : List BasisPattern := [pat47,pat11,pat89,pat37,pat31,pat67,pat41,pat83,pat53,pat73,pat97,pat107,pat127,pat103,pat109,pat101,pat61,pat113,pat79,pat71]

lemma tables_valid : tables.all (basisValid stride width) = true := by
  simp only [tables,List.all_cons,List.all_nil,valid47,valid11,valid89,valid37,valid31,valid67,valid41,valid83,valid53,valid73,valid97,valid107,valid127,valid103,valid109,valid101,valid61,valid113,valid79,valid71,Bool.true_and]

end SierpinskiSharpCardinalityBitmap

namespace SierpinskiSharpCardinalityBitmap

private def screen3850 : BasisPattern := ⟨3850,SierpinskiSharpCardinalityResidueFamilies.mask3850,151,
  0x14290800048421024012850009021084810042508020085210040900420480010a40120421090000848140405024200802108409004a108020084012040108428080014840102421001200902900481004240802128501014200802048401024010852001021084810042502020285210040908420080250a4012040108020004a1404010a42000121004090048148024084212040109420080a14040100421081200142900401084040802028501014090802048421024012802009021004810042108000285210040908400480250a4012042109020084a1404050042008101084010042108004084010040101428080a1484010242108120094090048108424080012840100429000204802102401005200902108481004240a0202850100401084204002508401004210102008421404010a42008121084090048148024004212040109428000a1004010240108120084290048108424080212050101429080204042100401285000902008401004050a02008521004090802048025024012042109000084a1004050a4000802108409004a1480200842120401014280808148401024210810009401004810042408021084010142908020484010240128520090010848100425020202802100409004200802108401204200802008481404050a4200012108409004a14002408421204010942008021484010240108120004290048108424000212050101409080200842102401284200802100481004210a020005210040908400480240a4012040109020084a1404050802008121004090042148004084212040109408080a14840102421080200942900481004200800128501004290800048401024012052009021084810042508020285010040108420480050a4010042101020080a140405024200812108409004a008024084012040108420000a1484010242100120094290048108424080212850101401080204042100401084200102100401004050a02028521004090842048025024012042109020004a1004010a40008120084090040148024084212040109028080a1404010042108100094210040108404080210850100429080204842102401205200900108481004250a000284010040900420480210a401204210902008481404050a4200810108401004a14002408021004010142808021484010242008120094090048108424000212840101429000200842102401285200802108481004050a0202052100409084204002500401204010902008421004050a4200812100409004a148024004212040109408080a00840102401080200842100481080200802120501014290800048421024012850009021084810042508020085210040900420480010a40120421090000848140405024200802108409004a108020084012040108428080014840102421001200902900481004240802128501014200802048401024010852001021084810042502020285210040908420080250a4012040108020004a1404010a42000121004090048148024084212040109420080a14040100421081200142900401084040802028501014090802048421024012802009021004810042108000285210040908400480250a4012042109020084a1404050042008101084010042108004084010040101428080a1484010242108120094090048108424080012840100429000204802102401005200902108481004240a0202850100401084204002508401004210102008421404010a42008121084090048148024004212040109428000a1004010240108120084290048108424080212050101429080204042100401285000902008401004050a02008521004090802048025024012042109000084a1004050a4000802108409004a1480200842120401014280808148401024210810009401004810042408021084010142908020484010240128520090010848100425020202802100409004200802108401204200802008481404050a4200012108409004a14002408421204010942008021484010240108120004290048108424000212050101409080200842102401284200802100481004210a020005210040908400480240a4012040109020084a1404050802008121004090042148004084212040109408080a14840102421080200942900481004200800128501004290800048401024012052009021084810042508020285010040108420480050a4010042101020080a140405024200812108409004a008024084012040108420000a1484010242100120094290048108424080212850101401080204042100401084200102100401004050a02028521004090842048025024012042109020004a1004010a40008120084090040148024084212040109028080a1404010042108100094210040108404080210850100429080204842102401205200900108481004250a000284010040900420480210a401204210902008481404050a4200810108401004a14002408021004010142808021484010242008120094090048108424000212840101429000200842102401285200802108481004050a0202052100409084204002500401204010902008421004050a4200812100409⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 50000000 in
private theorem screenValid3850 : basisValid 32151401 width screen3850 = true := by decide +kernel

private def screen1936 : BasisPattern := ⟨1936,SierpinskiSharpCardinalityResidueFamilies.mask1936,1625,
  0x5dff5df757f65ffb5b7d5f3d4ffd579757df5fcf5d6f5dfd5df757f75fff5f7d5f7d57fd17d656df5fcf597f5def5df757f35fdb5f7d5f7d57fd57d757df5fdf5d7f4dff1db757f35eff5f795f7d5ffc57d657df5fdf5d7f5dff5df757f75f7f5b7d4f6d5ffc579757de5fdf5d7f1dfd1df757f75f7f5f7d5f7d5ffd57d756df5bdb5d7f1def5df717f75fff4f7d4f7d5dfd57d757df5fdf5d7f5df75db756f65fff4f795f7d4ffd57d753df5bdf5d7f5df75df757f75fff5f7d5f6d5fbd17d753de5fdf597f5dff5cf756f75fdf5f7d5f7d5ffd57d757df5fdb5d6f4dff5cf717f75eff5f7d5f3d5dbd57d757df5fdf5d7f5dff5df757f65ffb5b7d5f3d4ffd579757df5fcf5d6f5dfd5df757f75fff5f7d5f7d57fd17d656df5fcf597f5def5df757f35fdb5f7d5f7d57fd57d757df5fdf5d7f4dff1db757f35eff5f795f7d5ffc57d657df5fdf5d7f5dff5df757f75f7f5b7d4f6d5ffc579757de5fdf5d7f1dfd1df757f75f7f5f7d5f7d5ffd57d756df5bdb5d7f1def5df717f75fff4f7d4f7d5dfd57d757df5fdf5d7f5df75db756f65fff4f795f7d4ffd57d753df5bdf5d7f5df75df757f75fff5f7d5f6d5fbd17d753de5fdf597f5dff5cf756f75fdf5f7d5f7d5ffd57d757df5fdb5d6f4dff5cf717f75eff5f7d5f3d5dbd57d757df5fdf5d7f5dff5df757f65ffb5b7d5f3d4ffd579757df5fcf5d6f5dfd5df757f75fff5f7d5f7d57fd17d656df5fcf597f5def5df757f35fdb5f7d5f7d57fd57d757df5fdf5d7f4dff1db757f35eff5f795f7d5ffc57d657df5fdf5d7f5dff5df757f75f7f5b7d4f6d5ffc579757de5fdf5d7f1dfd1df757f75f7f5f7d5f7d5ffd57d756df5bdb5d7f1def5df717f75fff4f7d4f7d5dfd57d757df5fdf5d7f5df75db756f65fff4f795f7d4ffd57d753df5bdf5d7f5df75df757f75fff5f7d5f6d5fbd17d753de5fdf597f5dff5cf756f75fdf5f7d5f7d5ffd57d757df5fdb5d6f4dff5cf717f75eff5f7d5f3d5dbd57d757df5fdf5d7f5dff5df757f65ffb5b7d5f3d4ffd579757df5fcf5d6f5dfd5df757f75fff5f7d5f7d57fd17d656df5fcf597f5def5df757f35fdb5f7d5f7d57fd57d757df5fdf5d7f4dff1db757f35eff5f795f7d5ffc57d657df5fdf5d7f5dff5df757f75f7f5b7d4f6d5ffc579757de5fdf5d7f1dfd1df757f75f7f5f7d5f7d5ffd57d756df5bdb5d7f1def5df717f75fff4f7d4f7d5dfd57d757df5fdf5d7f5df75db756f65fff4f795f7d4ffd57d753df5bdf5d7f5df75df757f75fff5f7d5f6d5fbd17d753de5fdf597f5dff5cf756f75fdf5f7d5f7d5ffd57d757df5fdb5d6f4dff5cf717f75eff5f7d5f3d5dbd57d757df5fdf5d7f5dff5df757f65ffb5b7d5f3d4ffd579757df5fcf5d6f5dfd5df757f75fff5f7d5f7d57fd17d656df5fcf597f5def5df757f35fdb5f7d5f7d57fd57d757df5fdf5d7f4dff1db757f35eff5f795f7d5ffc57d657df5fdf5d7f5dff5df757f75f7f5b7d4f6d5ffc579757de5fdf5d7f1dfd1df757f75f7f5f7d5f7d5ffd57d756df5bdb5d7f1def5df717f75fff4f7d4f7d5dfd57d757df5fdf5d7f5df75db756f65fff4f795f7d4ffd57d753df5bdf5d7f5df75df757f75fff5f7d5f6d5fbd17d753de5fdf597f5dff5cf756f75fdf5f7d5f7d5ffd57d757df5fdb5d6f4dff5cf717f75eff5f7d5f3d5dbd57d757df5fdf5d7f5dff5df757f65ffb5b7d5f3d4ffd579757df5fcf5d6f5dfd5df757f75fff5f7d5f7d57fd17d656df5fcf597f5def5df757f35fdb5f7d5f7d57fd57d757df5fdf5d7f4dff1db757f35eff5f795f7d5ffc57d657df5fdf5d7f5dff5df757f75f7f5b7d4f6d5ffc579757de5fdf5d7f1dfd1df757f75f7f5f7d5f7d5ffd57d756df5bdb5d7f1def5df717f75fff4f7d4f7d5dfd57d757df5fdf5d7f5df75db756f65fff4f795f7d4ffd57d753df5bdf5d7f5df75df757f75fff5f7d5f6d5fbd17d753de5fdf597f5dff5cf756f75fdf5f7d5f7d5ffd57d757df5fdb5d6f4dff5cf717f75eff5f7d5f3d5dbd57d757df5fdf5d7f5dff5df757f65ffb5b7d5f3d4ffd579757df5fcf5d6f5dfd5df757f75fff5f7d5f7d57fd17d656df5fcf597f5def5df757f35fdb5f7d5f7d57fd57d757df5fdf5d7f4dff1db757f35eff5f795f7d5ffc57d657df5fdf5d7f5dff5df757f75f7f5b7d4f6d5ffc579757de5fdf5d7f1dfd1df757f75f7f5f7d5f7d5ffd57d756df5bdb5d7f1def5df717f75fff4f7d4f7d5dfd57d757df5fdf5d7f5df75db756f65fff4f795f7d4ffd57d753df5bdf5d7f5df75df757f75fff5f7d5f6d5fbd17d753de5fdf597f⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 50000000 in
private theorem screenValid1936 : basisValid 32151401 width screen1936 = true := by decide +kernel

private def screen3875 : BasisPattern := ⟨3875,SierpinskiSharpCardinalityResidueFamilies.mask3875,2851,
  0x2852101409084a1484050a4210842009429084a0484240a4212852108021004a1484250242128521094090842108025024212812109429084a148421080012852109408084a1484250a4210842009429004a0484250a4012852108421004a14842502420285210942908021080250a42128121094290848148421084012052109409084a1484250a4210802009429084a0484250a4212852108421004a14042502421285010942908421080250a4212812009429084a148021084012852109409084a1484050a4210842001429084a0484250a4212852108021004a1484240242128521094290842108025024212812109409084a148421084012852109408084a1484250a0210842009429084a0484250a4012852108421004a14842502421285210942908021080250a4202812109429084a14842108401205210940908481484250a4210842009429084a0484250a4212812108421004a14842502421285010942908421000250a4212812109429084a148021084012852009409084a1484250a4210842001429084a0484050a4212852108421004a14842402421285210902908421080250a4212812109409084a148421004012852109409084a1484250a0210842009428084a0484250a4212852108421004a14842502401285210942908421080250a4202812109429080a14842108401285210940908481484250a4210042009429084a0484250a4212812108421004a04842502421285210942908421000250a4212810109429084a148421084012852009409084a1480250a4210842009429084a0484050a4212852100421004a14842502421285210902908421080240a4212812109429084a148421004012852109409084a1484250a4210842009428084a0484250a0212852108421004a14842502401285210942900421080250a4212812109429080a148421084002852109409084a1484250a421004200942908480484250a4212852108421004a04842502421281210942908421080250a4212810109429084a140421084012852109409084a1480250a4210842009429084a0484250a4212852100421004a14840502421285210942908421080240a4212812109029084a148421084012852109409084a148425024210842009429084a0484250a0212852108420004a14842502421285210942900421080250a4012812109429084a148421084002852109409080a1484250a421084200942908480484250a4212052108421004a14842502421281210942908420080250a4212812109429084a140421084012850109409084a1484250a4210842009429084a0480250a4212852108421004a14840502421285210142908421080250a4212812109029084a148420084012852109409084a148425024210842009409084a0484250a4212852108420004a14842502021285210942908421080250a4012812109429004a148421084012852109409080a1484250a4200842009429084a0484250a4212052108421004814842502421285210942908420080250a4212812109429084a148421084012850109409084a1404250a4210842009429084a0480250a4212852008421004a14842502421285210142908421080050a4212812109429084a148420084012852109009084a1484250a4210842009409084a048425024212852108421004a14842502021285210942808421080250a4212812109429004a148421084012852109409084a1484250a4200842009429080a0484250a4212852108421004814842502421205210942908421080250a4212812109429084a048421084012852109409084a1404250a4210840009429084a0484250a4212852008421004a14802502421285210942908421080050a4212812101429084a148421084012852109009084a1484240a4210842009429084a048425024212852108401004a14842502421285210942808421080250a0212812109429084a148421084012852109409004a1484250a4210842009429080a0484250a4202852108421004a14842502421205210942908401080250a4212812109429084a048421084012812109409084a1484250a4210840009429084a0404250a4212852108421004a14802502421285200942908421080250a4212812101429084a148401084012852109409084a1484240a4210842009029084a0484250a4212852108401004a14842502421285210942908421080250a0212812109428084a148421084012852109409004a1484250a4010842009429084a0484250a4202852108421000a14842502421285210942908401080250a4212012109429084a148421084012812109409084a0484250a4210842009429084a0404250a4212850108421004a14842502421285200942908421080250a4212812109429084a148401084012852101409084a1484250a4210842009029084a0484240a4212852108421004a14842502421285210940908421080250a4212812109428084a148421080012852109409084a1484250a4010842009429004a0484250a4212852108421000a14842502420285210942908421080250a42120121094290848148421084012852109409084a0484250a4210802009429⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 50000000 in
private theorem screenValid3875 : basisValid 32151401 width screen3875 = true := by decide +kernel

private def screens : List BasisPattern := [screen3850,screen1936,screen3875]

private def screenPairs : List (ℕ × ℕ) := [(3850,SierpinskiSharpCardinalityResidueFamilies.mask3850),(1936,SierpinskiSharpCardinalityResidueFamilies.mask1936),(3875,SierpinskiSharpCardinalityResidueFamilies.mask3875)]

private theorem screens_pairs : screens.map (fun e => (e.q,e.mask)) = screenPairs := by rfl

private theorem screens_valid : screens.all (basisValid 32151401 width) = true := by
  simp only [screens,List.all_cons,List.all_nil,screenValid3850,screenValid1936,screenValid3875,Bool.true_and]

private def basisRowFast (W : ℕ) (e : BasisPattern) (r : ℕ) : ℕ :=
  (e.basis >>> ((e.inv*r)%e.q)) &&& ((1 <<< W)-1)

private theorem basisRowFast_eq (M W : ℕ) (e : BasisPattern) (r : ℕ) :
    basisRowFast W e r = basisRow M W e r := by
  simp only [basisRowFast,basisRow,Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]

private def screenRows (r : ℕ) : List ℕ :=
  if r%278460=1 then screens.map (fun e => basisRowFast width e (r/278460)) else []

def bitmap (r : ℕ) : ℕ :=
  intersection ((tables.map (fun e => basisRowFast width e r)) ++ screenRows r)
    ((1 <<< ((bound-r)/stride+1))-1)

/-- Read the highest set bit, then remove it. The finite comparison in
`verified` checks the enumerated list against the whole original bitmap. -/
def seekTop (bits : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | steps+1, acc =>
    let trial := acc + (1 <<< steps)
    if bits >>> trial = 0 then seekTop bits steps acc else seekTop bits steps trial

private def collectPositions : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel+1, bits =>
    if bits=0 then [] else
    let i := seekTop bits 14 0
    i :: collectPositions fuel (bits % 2^i)

def positions (r : ℕ) : List ℕ := collectPositions 4 (bitmap r)

private def displacements : Array ℕ := #[
  0xc000000d004060000400802014000000100c010040000008004010000100806000020000b000020000000000000010140100402004000080000401000060080000c05004010080200400000030000b03c040080301c02000000000100400004020040000c04008010000d0000601400004000080300002000060080100001030030000400c01004000000300000008040040100802014020040000400,
  0x401000040000400000000050340001003000030000003800004000100000400000000000100c0101002000000000000400008010080b0140300001000050000e00c01008000040100001008000000400004000040000000000000000000a00000000040000200001000020000001c00010010080000000000000040000c0000c0000000014000040000001014010140000800000020000200c020180200006,
  0x30020000700002000010000000000000010040300001000000240200004000040000100805000000000300c0001000020000000000c0002800004070040000001000030000900000004000141900800004000000002c010000000400008000000000c020000300400000020040003000004030400600400000000000b0040000000000020000000008000000000000001004000000001000000020000000403,
  0x400602001004010000000c0000400000000000000400004010041300001000000080200003010010040100402008000000000002004010000300c02014010080003800020000140901000000000000001c00000000140000000000000040a000040180100c00004000000101800000000000201c00000010080200c0000802000000040d00002000040180100c0000401000050040000001000000080601c00,
  0xc010100000c0500c000000201009020020080001401004020040000c0000000004010000200002000010180c0100000400000000000100401004000100c00800000090080000807000000080000806000000100100c000000001807004010000100400008000280100807000000240100400004000040c010000000600000000050040403c0300800020000000000402004000100300c00004040180000c01,
  0x100000024010000000006000010000100002004000100000002008030000a0000300005004000000000000000050040001c010040000000004000000000c000000000802000020000101c00004010000c0000000007034020000300c000080100000004000040001404000000080000002000000080300005000000000400400000030040001c0000000000010000100c0000000010060040000001,
  0x406010070000200401010030040001c0000403000000080200000004000000600805000030000800401000030000001808004010000b0000200000000010000100407000010000000801000010000900c01008000041000000000040000100804000040000000402014060000200002000000000301401000000440000001008110040000c0000803000000200000403020020000101c000000000400,
  0x1000000020040100802008020040100c0303402008010580000c02004000040100400018010080102c05008010440000402000000000000c010040000002000030080101801008000000000000000000040201401000000080300802004030000000400000000080000c000000101c060000c004000000002c0001c00010000040100001004020040300003004010180000002000010000000001,
  0x2000000000300400000010000500c0000c000080d0340000001000040040000001000060480201000074000000200000000010000008400008010040700001000000080000003024000180200401008080300001804000000000d004000040300004000020000200c0100000010050000300800008010000501402018070040000400000010000004000000000040300802008010080500000,
  0x100003000010080000001000040000000400000000140200c000000300004000100000100801000010040101801004000040100c0500c120180000800024000000400008000020080101c000000000000008040000000c05000030000100c000080201000028090040000403004000040104804000020000000801000020040000002000010000100000000010040100c0f0000000000018030000200000,
  0xa00402024050100301001004000100001c10010000001200402000000040101c01000040100200802000020040000007010010000000c010000000004000000000101801008050000200004004000040500802000070000a000000000000802000010040500000000020080100003014000140101c04004000040000c0600002000010080000006000010000800c02000000080400000004000080100404,
  0x80200000000000080300401000000040300801004010040900400004000000100800018000000401800000000100300c02000000000003c00000010000601c02000000000100002000010000200000028060040b01c0100c01000080000900001000020140c00004000020000000400038040180000c000080e0200200000004000240200c0001c01004020000600401000000000900000000030040200000,
  0x100802018050000002c0000001000000080201800004000000000800010000000000001004050200700000010010200000c0000000000080000000c050000000c0100000000000000000007000030040000005000040040300c00000020000002809000010080000002000000000000004028030000800401004000000000c04000000040400c02000020000400003000000000a04800018020100100401,
  0x1008010000000c0900400010020000200001010010140302800004060080500001008030080600001014030000100000000010000000000000060000000402004000080000400000140040c0000000c0600801000020000301002004070040000000004000000000403000020040001402000010100100005000030040000003004010000300c090000000800000000000001002000000000300c0000401,
  0x803000010140902800000010040000000008080040202c05024000040200400000000000000c0800800010010000000401004000000a0000000801000010000a000000040102c0000400004000040000003014040140300001008000100001801000000000300400000010040100801000000040008400004000040003400004010000e00c0000000004010001201007008030000300400000010000000001,
  0x140a0000200c000500b000020040000000000010040100003000050000e0000004c03008010000300802014010000303803000000140600000000000180000001008040000000802000000040100000000010000400000000000180002001008010040002802008000140000003000000040000400000040000800c010000001002000010000000002004000040000006028050000701005004060000000403,
  0x30000200001030020000c0240700404010010040000001000010080f004040080000800000010040502401000000000000800004020000d02802024030000000002008020080200005014020000001c010000200002000010080102c030080700001000020040000813008000140002000008030000000c000000300000000020000a00400024030080b0000400c0000c06010000040a004000040200000,
  0xc00000010200200025004010040000001070010300701c03008000200e0040400001010020040900400008020000300000000070000200801004000000301001028000000000400004000040301c0001c040000000002008000000700804004000180001002008030280200417034040000000000000000040001803000000000301003000000040500002004020000100401000000040101c000001200002,
  0x20000000000008010000400c06000000080c004000080201c01008000000500c0501403010060300103009004030100102404004030000100c06000010040000001000030100300004038000000000402000000100002000000030080000400008010000000800008040040b0040001000010020180002000008000000000003004010000100801050000000501402000000080000002008000000300002,
  0x800008040000100001000070000000004004110000700002000000180400008000000040400000000090080200c0100c0000c000540000000050000000302c010200a00000004050000000000000020180d0000200c0000c01008060040000c0900000000010000100c01000070040b0000000c000040100401018000000600800014000200a014000000300c010080000c0000c0001000000000280400003,
  0x80000c020100100800018070000100004000000180200000008040000200000018000100000004000000080000800000020100200c010000b0180500000000010080000005000010080200003004000180600400000000000d000080200400001000050080200000008020180000400000000000402c0a01000000050040300c00004000080301400000010080300404000010040500400004050000200002,
  0x5c01000020280000400000000000001c0000c0600c030140003007004000040500400000020000c004030000000005000000040f00c000000300805004000040700c0202c04010110000400c00010010040000000004040100200c0200404018000000401002008000040200002014000080200402008000040000c03030000080001c000000000404000000040001401000020040101003018000200100000,
  0x4020000000400014050000a0000200002004010000200405008000300c0000204c080100500400000130040000c0200800004030080200801004020000102404000050000000001000000040d0180201c07000020000000001000000040000408008060100300c00014010040400c000100200402008000000300000000010080100801010000041001008010030000002c21000020140a0180100001,
  0x700700001000040000003800020000000000c0300402000000000100400000000040001c0200004000060000a02c00008010000a0001500017008000000101400004000040000c000180c000040240000403004000000700c06014000040300000020090000000c000000000006000010000000c0400407000010000000805018030000100009020030040100c0100c0200006000060040003400,
  0x280200000c020080e0140400417000010040100406014000000101807004030000000c0100c000040000002000000000e0000000407020020100300c0000c0a000000280001c0e00000008000000000402000000000100c0200c00000000000200c07000090000302c02004090200800c00000010000000407004000000202000024000040002c00008020000000c01020020000000000000000000101000,
  0x3034020000400c050100000406004110040301c0a038010000000c0200c000000901400000070040a02c000000200c040180300002004010040000414000000500000000008070200101c01000000000101c02000030000000001034020000600005018020180c00c1400001008100000a000040080000c00000020100400401020070280000000008020040c01800018000100200401000090000100405,
  0x400000c010040100803008000140500401058060100000c0500802014000080501c0d00c04000040040b00400000020200001c0000c0301806024020000001001000020100300404000020000002c00004030000301c00018020580100c02000010080000408038040240000801004000081b0040506c07010060001000000010000000000000014030140300c050000100000004010000102405014010000a,
  0x18000280a00001008010000100815014000000200400014000040400c00000050000d000040000001002010030240000001004000380400405004030180000000000080140700401004000040a00402014000040400c0500801008040100000400004040000101401000000140200c0a028080000200c040040000c0701802004090000000c000000401c0200400000000000101c0100001000000000000400,
  0x40201c0200002000010000202c0301c04000000040b0040000c030000000000010020000200001010000280200c000000000402028020180001802000010000000000004010080200007004010000001000010030000000c00004050300800402008030000000006004010040100c00008040200100412000060080000402000000100d0080200404024040000401001000010141501405000050000200000,
  0xc0d0200c00c0300000008020040d00002000040080200001008170000204c05008090080900002004000200200002018000040100000004080000100400018030140000004000080040308400004130140b004010040004403020000000400410018000140a00c0a0000301002000020001000404014000040e0000000c04004060100200c0b00005000000040200000004050040000403004050000300000,
  0x10040040600406028060040200c0300400008010400000c0201400000000240e02c0100000050010080400c0001c00008010200200000000040000a004000000300c06004030000300802000000000000002024020040001c060000000405004080040500c00000030040701c070000400400004040180100401004160100001808008040000001800000020000700c000380300000000000040c0040100407,
  0x2000050140300402004070000b004000080000c02008020140400004000000000100c02000000100100801
]

private def tags : Array ℕ := #[
  0x8c482f0000b8000001a0503c00015000000000000194000000000006000048185b000000000b45a001bd4506d0000000000000360002f1740005c000d000124000f00070000714000f42f0d4000f4700006c18c0018d191ec3308c2913ca4160f5164340f04a0d0170501f000360000008c000c433059940d80007c00085a80003a190001982010417000300003204c2c000000000000000000320008600000,
  0x780a450000000013c000000000000000000000503000000508620f05200000001aa230184403d13c2e07c3e144310c41a2b4c718c000006600000000000e84f26c000f40000000000d3000000540006000060410dc0008c000000000000214000008b46400000000000000000000000483e64800000330ccb104813000000f0153c81400000000000002e6584d068671ac32000000000014c0013c5300033,
  0x980011c00000002141200016054002f400000c90001f16c62000000000011c002a40034c5807d880001313000000390000000038000000f000000000bc4116800000ad0008f000000bc23000000fc31000dc0000005800000000009564049134590bc00000dd5c800000500001507c3800035000171684d0d80000029001290e800000000001f0000016c000801408c3a0d4502441f0005a134500000000067,
  0xf400060000dc000b0000fc4410434001510002c1d8000d8000000000000000000004c0d82308104050004a43100000154ac0000000000294000001f0d432000130580000000058000001a3381507cd000000058000008a0007000000001052a8200001800047000341e433000000bc000012f0004905031000290b43200018214161203c0b4000000004c671000000000000000003c30017230000002d00000,
  0x58000b40005c54080690d82900012001a100000000a70e40005c3300000000cf00000000bd000170f8000003f0002e0c03e0003c0003300000054142501a06800000160d90b0e4000000055c850541f0c4480b44427400060000b416000000581707c170cc66000120001636c00049d205c3204800000210000007d05000150482f000000002d000182b4440600006053050170e40000014000a4050482904c,
  0xd85a0a464060520588608c4a000b01341a0005b4a41527d9105c0000000000120001a1341805c34150620482d05814000890c075061c3000b40001f054000000005c0006820000db1008205013000bd0002d3d800000000001700000050000003d0c800144ab1a00070c0000000000002d98008c004d82e000000009e000005a06c0003008c12120592140005c2008c4924ccf32015000353c000084370002f,
  0x840000023000006643100031080002500008c18000002282c068d11e8330004d000ed000000f800050000bc6a0482c0e800000000b000000260a4961947c0b4140c4000b80000031068a90b01521455240000f0000000000000000000d400584000002f18400068151480000000000121b4000bd51080000002b05015000320b455164990a5014108700000000000002000018000000003e0d816001c004c3f,
  0x24c170fc000003c0dc125f800128001f81423432100ce07c340dc3005c31318f008c332447e0a4360e4ae458a90001f0b08972d5a0000000000000000000006893000000f418080001105613062000000dc1513400000cc4d43422c000d400001ca1241425c2c0011b00000000000dc0000030000000001400000000000000000000000cc388380003c048342e8380e8170b5271243c05c170dc000d0e60005f,
  0x54140001f08c16058410980005451000000cc120001500078304440b81805000130160585400000110304849f000000004314c2d338230001a1243c1e829058000003d16400218820bc2c07d0716814000940014925000058620003105431110120b4fb324000543f17400150003641f0cc2e0802118c721203604c12068132bcf700027334321304415039000510e5060b44430c140d81f708000f017,
  0x310000000000000204003805400001240001f0d42e1c000000000003007c2e050551d8d1154230007b23c00124296b8000001413c4f0504f08400000001a800001510801405400000551ec3c0d491048301dc0000000000000d03100054050120546404800000000000000000000004cc000000008000080000000000015000940480029c0010c000b01205c210003e104490541f048000a4650000000000,
  0x509112012048000802b000000000004c00000e82d814000002f4140f097000446e8861d416080720484d13d1313459000000b00031c000600063c00000131483700000000000c400000b121012100bc000820d4005ec000002d20854084000005315000000151348d0d4000000000000000001ec0000000000846ec2c0000000000000000b00005c006c8000504c0602305c001dc0000000000000000000000,
  0x6000000000003e0015d0000005c000001500033000a705c1214c001a84f00000000001904d04902000470003a000000b8510006c19c000005605017000000bc00000720003f050000009e0c00000000000271a400068f400000054000d8000e4000002c07c00058903c0b11f0630a415050321ec2e0e420000001b4004580016c365e4b30003f080000000000000000004f8000000000023000d70b81744400,
  0x58c1f048170003609800000120d012000320e400160000000005c57000440b000000301684c000310f4213f44700039000000000000058104340e436000000000027800000182440000000000de144001504834436000150001800000000b600015000003ec001040004c000482d0a4a2198000000014c00054ef000de000d0000140681204823000000003124412000310a4002a0000003013c001900000076,
  0x124000000d0b80d83600020060000000039000000d2000000f412174150003f00000000166f800000000b8480001500048000000002f0dc00000000a4004c4000000000000000000500000000130000000000000130001341200017000470001505c000004d00089000001f8bd0001f100001880000000000000501504800000000004a000210543a2500000000000ae0488d00000000350f41211040,
  0x500002f15049000290000000032000000002c0d40005c1a72400000003981f0b81f1605f05c000bc3d0000010c000012a0c03d2a4001284c1502005c000584a00000000002c000130000f8160007b110003ec390e42f0e8980007e0002c00000000000005d000000000000000000000000000016000000001a0bc2100018068000000007c472a0560fc20060391902107cec1884c0c4380680000000,
  0x1a0001204c210003a000000f41413c3622400604000000000037000560002c00000060790002e0543021852058a5000000001626048000000003f000350010710c1a05417000001901f2208800000194f1000b1000002c4153e4210b0143114111013050211e8000c4150fc1a1302c0580007c8664812060f0000334c4646240000047048000b000144530000000000000150d00000049054000000000000,
  0x368440695d1b0550000006800000000000000000000002b4000483500000000000000025c004501400000085890012000032054000d8000d00011c000b8000001f408000000000000000000b0a90d02300000060000000000000000000504d0580005858218820001a0c4172c01f07c1500055050130f4181a00000030184003b400000130d8000bc180000000000000000b4573e8b30000005c000003905c30,
  0x14000000001200000414000001822c2f0000000000000000000014400000ef208a704c00104860005843800000000540015c3600000000a1000160000000000000000001800026084130007c0005300000000002d40006000000000003d3d8002543608c00060140003f0982107c17168a50002f3a949120153280005455048d00c0f70f04c0fd3e1b0160fc000dc1f0486f0d039000430004d0505100000,
  0x110370003a0684100000000002cc1a06968000000000000041001910002d000160000007c00000000000044c00000001d0000541f1547004879000000e06f0000000000220120000000000558001b8b60b44f5d0372240005c0000000240002e9031b400241cb000c911016050000000007c35068170d800000001100004818050330b53f050000c034250f90f0720604d00025000cd000002a8584cc1700017,
  0x5c4114c29068000000007c1a0004f08012000300005900012000120dc00464780000008c160c4000000000023140130482924c002e0140006a05c370c016634470e4e26c4130683812434100df0541f16417000000000029c00000006d49200000000000000007c002241800000168000000005058058180007e0502f174000c01733d5a04c3a000001b0003200000039001cc13c150598f0501a000000e017,
  0xc3000000000000000154001041a0003f0c82d270d208c0000000068000683f0001623c000c0005ec900e429050e54a4430480000000000000005300012000302e443084000004c2f014200151697505c000000039c1f0001500000000001b98605d0a0582007c3408c140b0000003c0d46f000410a400000160013600000000000f4bf000160000014c00000170000000017144140485d050150b01f0b02d,
  0xd30001f4c00008000000440e45400016000430c81421c00214000bc00234ed1601411c492741f000de07c722d4000001400030054161c03e1401607c5f000180b4531486208c001a8904c416000380b0001440000000000d7000ba0840007c00000870005432c403680000000000000003d00013685040681f354000000053c00000000001f00049000000d00006000000950d42e084140005311c3a,
  0x480766780005837000001c000228171a4ae278230540005c000001858c000502e05c14000120015e058000000000013000f705c0014c0017c0000000058001344d3741808c00000130bc16000000000000000000000c415060d20000000000000000c4000b400084000f41a07c2f000000000007c332b4000011460c0024c7c2ec0000000000002fc332382e4b8000489b0580007c000b000000000000000000,
  0xf000000000c816050140b8000dc000004a000000fc91124000000000000000005f813000330003110c0000000000000000015043000000cc16000f530417000160000000000000a1128120601300015000000004d00021050001d80000016124210005a44091140000d41211000000000000000020001c800000000000003809400000181242d0007e000d20601400018000857101f00000000dc0983607c34,
  0x135054a400194000001205400000331d42114466000000000042541000000000000000050001c8000004d06800000000e417000000002d100001000000000000004c4481000000033000000f800000000cd5c24000000480bc000c800318000001600000000000000010400148000001400000000311280005800001aa000000000011c9d1b0000000000000048001cc18000000000000000110550483f,
  0x7c3c2f029130290e41f0001f05c14400bc060bc0fc0007c000000000000000000480000000224131a02c448006ac310843a5e4000002d530380608d11000054320006a07c3600000000000001800015000001343713c000fc3115c001480008c0013ca707c2e000000c400000001b0470d400000006603211c004e0320001a00000000004e47e0494200012000760b8140fc89000585080011c00,
  0x163007b060000c85d0a41f080002189c00000000000d81a198002d4a00e4003f847000001a01711cae1ac5d000291dc00068000d0f4148000000000000001406c056120000002e00025000f7130330c0140003906000000000000000000000a700000000000002905c210481f08c2e18c000ddd1048000000000000000000dc3d0d0473b420000980001a0000022400000000000005c00000bc278f200000,
  0x2e0002981a0481500000000000540000000000000c8000002e00000000000000000000128000002000000000000000000000000000004d048000680008054080000000000000000000003221c0000015050a80e513000120009704c12318000b030058001ac1410c9f060170d8e90d4000f09f0b41219c120001259cad000880d0000509100041068340b8410504034c0007c490003704c12048000000028000,
  0x1440000062080000f0a2248870d59d00000000536707e10000000000bc00000002a816000000006c27c000000000000000002581505000448000544f0004c0540004829418180003e0c44311000000396fc000c80011c140d433051332b15e09c00648000005d0000006830000002bc000005207c650b800054144984439c8700012134130a40000013000000d8000d415270c60f0290008305000000370b400,
  0x813d0583a0001200000000000bc2c000320545d0600000000000000600005c21128000989d00000000002e4b7000000003e08c0008c0005c2f278640d878000000c4000cc410002100000000000013b000b300000000000001f00000000160dc00000d600000048390000005c12001a200000000150000000029000310000005c00000000004114029054640000006000000000000013430000000001600000,
  0x4843f1a0e20499c38c13120120c02c6f800000001680007c3f0005500014164181ec17211bd1344700033000201401a11c0000000000000e000000510001600000000000012005c0035000055ae000cc1bc0000000000143942d0000005093084170c833058831d8ab0008c0000000000000001f8410000000000000000000000000000000003a00020174000d01426034084ed0b07c11c18068000000000000,
  0x4c3515415000340d837000521100000014000000000000058000140a400000001d41707c00000000000000000050002c4b3098170a42d000000b090068000580018800000d90680000000000000bc13000001b05a000000600023c001d800000000006200017000281a8141348505000000640000018c000001a1401427c000001a07c0018c250001f0b82300000000121a01a060000bc0005c000000000015,
  0x6916c143dc00000000e8000007344571000003a013000000e42005c002ec0038443000850003a17c912a815058571745304c490d400408830d0810f800134000600000000000e200188000000bc200543305c340801f0e00000000000000000005c210f40000023000000c815000560000000000000000010507c0000000000001d8000000033c38000210006a650003700000000050440007705c2007c9c,
  0x124a00d4000003915000000002b8000502e5608200000000000d81227c3e150000000000012000161dce6000000b4000c8000004d07c00050340b852000000c42c00000000000000000021000161201545c3c168000001200035000003ec000e451000310d000068310001a00000284310bc15000001d82c000aa0511f3380000000000000000000000000150841300000000e50000000000080660002f16441,
  0x14dcf00037000000000005c000002f35800000000015a000002601219800000122086a000000600007c3c00000254120982f0c437058000b82d1280000037000300019e3dcc739cb7000000d4c30002f55c000c0000004c000000d4000000000000048c205800000000fc1f0a4a10f81f120000001207c16060ec000e50002008c650d0170003304c9f4740000000000171c826244000d41707c500c81700000,
  0xc8000c400000cd0601400000000000480007c140bcc31f8352245704c000c0391045a4190e104130dc1514836000000d400048540d0260484c158000008e1000005c370000005849000000000000000000320480000000000da000001f8b00000013c20000000fc4100000000000bc120b0300004a0c812248000000011c2d0000005c000000000000000000000000000000720000000031,
  0x2f0e40004c00000310b00000000000350000004d02000160cc00000850006624c00000140b80006037000431d8340542914000000301a0000001a07c1a6f41a0001f000000000000000104120e8002c82f22c160682537c00001650f82e000230600008400000000000000000050e60e48504ccb38c130484c0d5c80b01f0503a07c332d437328e80682e00000000000000007c00000180000000000,
  0x16c00000000003c1a016000ad0003d0003d30c0000032408140c800048141a83214400000304c8146242d0d000158001f8000541605429110003946c00041000000005a34453000413d4230d800510000d8000001804c0000016000000001f0000006800000000000008d7400031000180000000034000170000000000000000002e0005a0000015015000a31e89400000059260800000016128120a42000033,
  0x3ac3623c0000014050000004933c3d001a80000014418000000680000000000380b81408c1f0b400000003c80000032058521ec5f0c8722b4dc000cd00015051990486c0c41407c39194320d4aa0005923c000e03800013000120002d0000000000000004a400000000b893000130003200000000003dccc06800048000012e000000cc14000000d4150007e3a000060200007a104000008a1d000000000c800,
  0x2b2501600000000000003e2d400000000d89300000384be0500000000000270502f00038000001242d0008f0001f00041000000e800054000dc000000000149000161540000000000ab000002e8150000000000000141c04d0000000000000694141f30413244340b01726c170004f000af0006a000002b800000003840007c000001a0000006018000000001813c1a0d9090001f0000014c002159d06018,
  0x3780004c2327c3a2d0001e81f0b0342945100051054000003e000002f4000c0ce2c4000000020c3100000000003dc7c000890d80000030000000b07208c415606c00000000000a5a60000004c27124370000024c00058000d029000000017300054000202785d05ce90d00000000000001442e0b4000985d0001304d1d001620017832c0008c00000000000000000000320485d04800110290b8120d8330b800,
  0xb03f000140002d130001f4180b415060000011d00000128e22803f3c04f0bc440481f000540000000033048000bc14061342d5ad1a41611d2515451048172b02063c16324170cc5100000000000000000000000120c80000000150004b0000000010c5100058000002889732844000000dc16000000000008c000002e0003200000448000000000000000980f454120000000027800000270d8511001200000,
  0x60170941244c9207c510602d000002ac1f1683005800000950001a000cc1102f514180a4120c41f0000000000000120d8430e83f194521c4610544f1404853017000000dc2f0003d1e800050330e400000000680005c000002e208280d01f080000000000000000140cc000503204c000bc7600000000000013200000000000a8000001204c23000003304d0004c04c1f04c0007c721043a000320f4000004f,
  0x60200682f1302d058000a417000000bc0072c00000000003f00037140530e4171f02d05c1a2e40000000684000005a0a04d0843c0010d0001200000000170c41a0bc2f634820dcbc21800100000010c00098000000006e04c330b4314703900020000180b83e0b84407c1721c1400033128000013451c13001000003f1ec000000010400000000002c000000003107c00000000f400080323a87b1e4230a444,
  0x5c4c0b06a05c160b077060410582c0cd3263c21110700c800148360c11a110000605a1101a0e02e2f42e05c443613d07c8f0002e3d0cd00032048410b01f25015000201986c07c390001f10c00048131c018058000600005c000580000000000000001200000058b200075068374555c0509305400000390c01805400000000001f000000000000041000350000000000264000002c00000000000000000000,
  0x370bc29050231b4540f1060d8ba04800050002b12414800000000010300014000000e838000310580015c2d00012068000580000000000001ac710000000000048d819400000000500000000000000000005c1400000068430000042d210e9b708000260350600000030000b1000184b81208cb073814060000d4250bc000000008104084b2000d5000000001300000000000f43f000ad0e0380bc491bd87,
  0x4103105c000b46e2c017564512302a0cc9e050000b0001300025c760d0380a400000bd0005d000000f82e324160003c1c820000ae0682c001430fc7c00074068000009b00000358001b0d50800039c6c00000288332e853000770000034012000000541a0001f0d8000000011c2f00000058350fc1807c1f128c90e80048400000000000000000000000e4000000000000000122d4180ac12000000504305413,
  0xb03d04800000902b0160cc296f40005c15060c233436050000f05205030000000d44c174000003f00000000000c4363e44a0e800190004b4000bc900518b000000a400000001f59200000274940f8000485d000000542300000000140686809c00000000fc00360582943921c0004c290601300083000152e4320a5d0174150c0001903a05d5f0000007c120008f148171285a2dc14058292205b,
  0x4800000150000014833050294ac000484131c00068000fc1824c15000001500000058000360603905cef00023000410005a7048f168160d00000020000a36cc140f43300000054560000005909058360d40005430000430480000000148000001a0003f000145e94005c000610d0003a0005105034000430a400000531ec410f01813c12054c3000001343a0d4e2000370002f000004f000058300000000000,
  0x380830541500000000130000004c00000000006312859198371a4000680000000000150b02f08c000006300000000000004110c000c00000012000141d8002f00000015001b5558170001300016080230000039420000000004805881000360e4f000000000480dc0004c37000db080000000000014350aa2412c0001304c000d400001360001700000048331044300000000180000000017000001dc9f60800,
  0x14521400000001b03c0b4000007700016000000f831000e600036000ac0005000031098554f000000003ac000a40006836158b9050000c054058000003c0d07420c003e5c02f45b09c4808c33128f61b82c049890009e0681f14423085084a43608c000bc290003f00000000000001600000050000d8000602f0a4200000018800150650588d0c40000035060720d02e06068278002204a0e8890b10613c1a,
  0xd40005c00048003c8120543a00027001144ec500007b0bc2c0003004c4f05000000ab5cc4d04c6647c630605a05c3532cc5000000001625400358000002c0008b00012168180e4590dc00000000d40035c00000000a41832430000230b400364340002d0c800080001d8000544c0c814000000b4bb56c67050170001a0480000000000000b00005800134a906885000000000059c001a4490000014400,
  0x7b188000d41219c1200000000000e4900007d1c40000000000971c8000000000101000000007209c000000000018058720b8230b071130314fc000b8f30502e11c20098000493704c000c40000000000001680004800000000000000000000400003f0001a0e41a08c7611c0000000048000d0000d420000a90c41500000000000002e0000004800050000001a000000000000000000000f8000d800,
  0x15c721f017000000000006800144161dc0000000000000f4852ecfe000000682f0d456050130a41226c1a358140f5550005f15c710dc1415086050376f8390e433000000542e00032000000001200015000130b80000030000000a800000a904814224140d4120fc00000231a81547012050000b81f0fc00140001e4001200006000000003a11d46c32590320003110432000202080018c91430001000064800,
  0x4c4107c1f0dc1a0541f124480d4391f800000390002f0001400000000000004a3b4120000000091054bb0d8b523c000007c04db32c053001c60005007c0012433128000003a0508a0cc2b748755e4310008504823048343153b0000000058000000b4720005d0001449400100170f03a0000005c0010c3e1ad110003d2bc000680008034000fd084173444748c0043400050000b4002e40015c3f141ba18c32,
  0xe4390001f0003400038324000480000000134790008b00015130000000000034000000001400000000210b416058485b4660001504812048391c45828c2116000000320d4b3290322c4771d84315020000000d0410d0b112450000000dc000008c140120e818214b00000015c00000530003e23cb12ec694c418130ff1d8000f4581440000000000230000000000000000008205c140bc491243615017,
  0x5814000130d44053c00060000c54955c000001300064000180d8555240030c290000000000050730bc6f0001206017000000000000000084520001600038000000000000000000000bc00000000fc320000004812000410c45200014234e000014360160bcec410000000000000000321f4001b000060000000042000000171b4210a438048770dc140003d14030048200a4c508000000120001612834,
  0x140001305c00169130004c000170011e2a4000005a1608908c000000017c2f3780000000000000540010021000120000000000050000b597260140000000000000160bc13000131000010d770d0000002d468342f4000682105417000000e43600014124000e4000d4000e4000000000000194540009e45c000801400000000000d000348ca00000000000c8000609215c00000000c0000541a00097,
  0x1c8550d42c000180cc16061433140000000000170b41a001bf248b9104cf0e0004e426220290003639c2d0b83c0ccf00cc003342f124a11250a0001600091000160cc0004c441a0121e42d0c45a11c004a0380ccd9000951c432054201401614c65054206bcb42942031c00428546dc160b4380001200000000001281206812051ce21c0004c1a00043000000000000000000001105008400058003180006000,
  0x54000007700000000001104a0f800054001500000000300a50005d000400003107c4c0d81a000000000019835190130001312400134000000004c000012f2a412084ac0e95309c000000000160000000000005d82000000683230c1a11c1f2c40005434000150002c174000601800000000000000005c2300000000320601708c00000d9508000f800001260002104c4d06814000000501205c001d03100014,
  0xcc000dc670bc0000000000002381f000150c494000000000005015104000c03700000000001607d14418048003f4ac054140d8390000006800058000000004c000500048c18084160b83e0000008dba07c2f3040005c170c4760d852000390b40000033054000fc000006c04c000d0210d818384000e4000f400000000000000017000000000000000000141d800000722d000408140012f2b8000543e00059,
  0xa41208400000a5000312cc180000000096000000682e3c86225400001170f4490d0470c00000000000130c000000000543f0000000018000880000000020000290001419000068000485172c000c8140f01f0e0000000010400000350f000000660000007c290c887000155cc000803700000000000002d0d000000000000000000058311602c0cc12001700004008d3a058000d8001e400060000680000000,
  0x481541428c68000161306c08c0006800281941280000000000393a0000003529800054510c800000000d46c04c00000b22885a0000006061000001e0340481a000000005310c1600029000000005300000000980501206000000200483700000000300d8003804a000ec1a8511004a05c000011e000000000005c370f4000681a0d4000681f07c00000006d400000000000000000080000d03106800000a8,
  0x150000780d418000000002337835000160001a0840000000000000003d21c2f0e8bc0e000000003e8320b000054140a400265be0e8295e0840e02d1b44721c212359a10c43104e7144720543165c3915400134493c4000c41348c000000009c000000000018000000000000000000000006a000000f80011c00294000001814800001bb198000dc000503c07c0007c230b000048002bc1f0683805c180d013,
  0x130003014c5800000000000e4000007707c160800000000000ce07c2e1ec3d0dc3307c000cc0000000000000000000000270f01948d0ac72000000e800000000601205400058001f17f0000007d3513d88000006cc49050001c42f0000016000000000003d2943f00000000230004f0940007c00000000fc00000000001800084000480d4000001a000000000000000000005a4000003000000135760001f,
  0x54370000004800000001305d0c00000000000002ec2607c33000270001600000000000000000035000000f00010c3205015000490594e1e431000cb00134000e80542e0f014000160007b000000d00007c0000041000000cc1700000000780000005800104000b88e000000601f00052174320e06a00000000000d444000330f841048412c01530017084161740025000000002ac0072c330941800000,
  0xd4c3000230002f15413000000003e07c3d524320841746c000000000000000140011b000000000000000000af000140003f000e2000302201f65c4037420000000c02e1f03c00000000005d4000001705c000d4740d00029c943203f0480004c5d000140803c1292f000000b015000000000000000000860000072c002d00016413000000001f0003f6e000054360d81700031050000000007c000000004c21,
  0x2e87e00000058000d41a4dc00094000bc0000000000361c45100000000413fc2d16000000001b8002383c0950607c000001800000048000000024c150000000031000180a4850e8520bc290502f120212c42508015354120007a1000053c18058350fc150601f20c00244500e02f00000000000003e0600007c77399910504f00017134520b42c0001307c0008000050000005200012000170002d054e900090,
  0x1a8000170d0000000004c0007c1f0002605014050000007b0c800000172c40005037128490000000000000000002d000000000043c3908c580c4873803c0e400050000000007c2000000000000000030c0008ca0000000003f000000000000033000000007a08000000000c42f0e8ab000003701812036694000a4000000000000000bd4606524400060000d81405c0000000000000004c000000000015400,
  0x500018c140003200039148140002f0000045800208000485a21c000f4000541a000000001617c00050400003f19400000a61f016060141d8bd164230b8000a4130006d00000001531680006800000000000000000000000000005896000740f03d000230013e000150014e0f50a344360d4136e4320483e0e0da00000000000b4000c8000003400000000003400000000000000d40061c00000000000000000,
  0x2102e000000000006000000160548b0004d000000b00000016000000b04a1d48f0002d0006800030164005182d000380004f110290580000000000000001f24c000002d42400000fc0d000000821d4000c1310000000030068340001a000000fc37110310481704c946bc360c8a3050007001a060160c8851c415000141c44d11c160c000000003183e15c530bc3f0fc3207c66000005341a000000c04c,
  0x19857050000001863c34000390000072c001003305c180cc4405c340a4000006105ce63040005851198000002e00000001720b8000000000000000000002f3f800164000000072c230001200000000000518d060345d4000000014800000002041705c00000122942c2a400000940002e000000000000000000000848511c133c8c808415080000c000168000001f000002d0000e400000000002d09c1700000,
  0x1a1d8003902d2103c000300d4000b40005c473b400000000003a158000803813c15000000000000000148000001600000058362f0360000000000068f5000003dc00280362301a0e47e048000546d000310603f0e01a05c2c0003e050171c8334e436000003c40005c310a4330001f0004007d170581407c2f0000005c3408c12054a705816100830c07a6a05a1a800000fc1c8000000000000,
  0x3ac210b40014c120cc1f5f07e4ec171241849032150523083407c1211c000f4120000000000124000e41407c1613d09068c80008e04800510000843e384230a4c30000072c000dc4d00000000000541f084de00000000a70000000000060000006809c39060142ec350000000021000001e0000001406837000004682e0504304c4c0d831050122b5020482e00000000150003c05800000000003a0000000000,
  0x849f208312cc000e00000000000cc0002c0e814000c0000000000000034364180008623800000003fc0030c0004c001bc930dc3300014000000800005421000dc0ac000d4120c01800000000000000000018608170002908c00264d40d45035000000000609713c1f00054000354901a0005204852000311914400015000170684900000224c41541f1ec000803f1b01f124fd07c1410c7b0bc122a8260d849,
  0x58290510a4281a05000111641580000000000a500000288001b0000608f3640000000000a40005020c000000000000000340c5880000006083104340c4000003e174000480005000000000003500000000000003a0001400000000000b4000b8170580011c000583a0503606864330650b414000003681211c3a00020000310d4b4000540bc15000000002c000eb000200fc000dc320494c1dc730604005020,
  0x1b00000000000000c00000000000972cc21608000014817d373dd0600000100000000007cfc00000000361640000051410120b039000000840008016000001303100000214360d0250c17700000048180e812094500c000000000001511d45000003240028cef0e88407c641b42900075000ed000000001823c170c831060001bc75100160602d0006d0a4000001a17400000130f01726417000000503a00044,
  0x5c13000c60001620cbb0c8181114b0601f0d970000160009e0697f0009d00000058000f400050a722814054aa0d0000584015015000000bc0016000104f1048001b41800000350000f4000c800000320c0001ac006cc003880043036000130000045c00000200a4001d4000001500049000000000000000218490003319400000cd1d400000143618300000000000c01a0d8000000000071001bb1e0180001f,
  0x4c000e8002ac7104c3a07c23000560004d2400045000000000540006000058160000005c0000050000a40a8930000018c2d0009711c000003014000000122b8470bc00000000003306800000002fc000d40000000000000f8000800007c00000000b412000140002d47400000340f1060000010c120fc00110550001500000000000e42f0e43206033124000500004cfc0001600000000001240000000,
  0xe47a260150d821000160541a104d4000000e0160cc12000000a4ba0584106830000000000000000000002c80004800000000000006800424490000015c261e0543e82d0481700000000cf00054174310002104c2109400000000bc1f00014000001040005400000000c02e35c3200012058650f4000001200079000000bc00240660c4181006c168370b4120f40011c270c84f0003700012000005f42107c14,
  0x10c17000005980014800000160001f060850e4000000000000000000bc31000291240000000000000e000000000bc490cc2f2443d07c1204c3514135054000000000000068f311c00000481e8001341a2840000000000000d58165400000a119c0000000058150dc9e144146dccb120000000014c00000001441a00015000620000014d1d00000000000e1470008c000330f4000c41325c0000047,
  0x509f0e41f000150553a000270000000118000bd2d16604800000471901f0008600050001031cc14000000008f0001a124004204100000000170002d000130b000000120b43c00000000320009e14835000000583f001370e000000920000012489374f0048502408345413128000011e2c8186d4000000012000000260000033c000d4000500000015000b0000300d0000c43004c0030800000000fc140b000,
  0x1980004c006e0ae000c404820000210003405c180000053c000f8de0e8002a836058001040041c000f4000003f0541700000000335843407ce505c6300000000000b800000120f84f28c1307c0000000000340c800060210b42a0c82c0000000012634bc000a30fc003cc121306e05818094b400040000001341f1ec5100091230170bc2f054000a4560000004c4807c1a39c1700000000000003e000000001a,
  0x50000e0003499c1f00047449335ae1b400100000d000050410d40050c5a00000000000002904843000812781f000370000014c0026c0005c380d00004c000484d00000675660003905c8e124574d0200501617c332f0006a014001440008500000048170000000000068000002e5e4000508c0009100000054000002c22400110cd000411e40005c000a40014400000210000000000058000003300000,
  0x7c0005cb605c0000000000000000005c50001914e8400dc346f0000000004c0005c412182c0bc00080ed0e0d10946a0002c0e43f18c3262c4c058a70542321c9d0003000000054000001a00000000000b40000015128200485000000000170006f000000003c21034000000000000000000000000000000124000d800000000000000017128352244906093194001948900000001310010e09400061c60c000,
  0x23896048320c0180e4000000006800000000000000000000000002900014148ad0000016c000000000000000000f8000d800000000013b001091484f06800001460004325400000000000000000000180c45d2a4361406d07c43224d92743d5c5620480008c000003c4cdba0001f0842f0d45800000128001682d25033558180e8351240010c7a000001a800000a70a0a8134bd0000000000000000004400145,
  0x1f0c4120004f00013000500c413084320502f000203fc0005400000166a4141a01f66431110000000005cf5154000501800029000001d82c0002e0016d058161c81407c35060391003a000150540013014000000000000000100bb00000000000003c2f41f0006d1a8580d0510bc3005485000000007b00000000002e400000d7000ea000000d43f0bc3d000410000000012000000013a000000f4160b014,
  0x14c000000034c930004f0008b0001f00087060000000013c00000001000000109000491c81a00000050000015c44c4c000330003e0002c1684f04800190434e14d000bf244540003200013000000000000000080b00014600052000000006e000000000004818154490981216023154370004c050384283608c120b80000016048b10012f0b400000510a4581981400000000310b1620000020c001405800012,
  0x140684f0000032400000000d800104e621841000000001419c250006514c00000001200000054000001283e10c3500000125c7000000001205c844001a3940000000000000dd5613c2f0a4000001a168530005b1d43700000000640015200000210000000008c5114c663988e000003a4120501a00000000001242d104000000029800000000d8000e4150581413c1a45d150804f0b4b11ec00000002e400,
  0x18c320c43530c302ec372f8b23782310c360cc1f2302f05d3f0001514c00000000a400000001e400000000a077050160bd4f06800230140001200035000001983f1203a0000000000000330005900000000002b50004800001bd0003f0d8000001f000003441f2bc0004c540006400016058002440000000134330943c0f4360004900000000000b0000000000000210002d4000000006853000000000000000,
  0x380000000000388000b0cd0002f3fc95000881e4001c8210001a000000f80000000000000000008c12000000003a14000058150508300012000000000005800110d5000e40b0350d020001750b0000b8001543500000050c9000000483d0487c0f0440cc00000350004f05817080000003900012000000842c55c1f27436058000001200000000000bd350f0000680000000000e60000000000000290a85a,
  0x7c0024c2d05415000120b40000000000aa050f20810a0b0401e449168144c01f0fc3808417058361041f05879524230d83d1e0000002c000000680004d4f050270d80005cf505000000151c400000000003d0002f04800000290007b04c3e124001743c0008e00000000002347b238b505800000000d41705cd9001792bc1621c00000000482900020000000004800061000002a85100000000350009d0b800,
  0x5ca9000d20f08c000890006456c18000000000000014000000b82010020060005001f1b44400000054c70544f1402d13c120a877000000800000000069111d8007080013400000002ec000003c0000007c6304800000af08c47068000001813c6f100ff000000000018c2f1e81a0502906000060000dc3d0000005000060000503f21c00001340f8760008d0000000000174000000000078068000000000035,
  0xb036048fd0480041800048000001f1741600000000e71b0000000004c20000713682f00000000150dc390001704c000b0000d41a194480fce00c83a0b800000000006f36c31000000f018378640542c0d000084141451100000000000000000049000180c8160fc000000037433059320000018c140602e04800000390c82d054210006400000068140000005c120dc3a548121ec13054000503d08c362cc00,
  0x15509c000000005ce8000200004133c000007a0c82d0d8000fc18000001a03a000170004c0009800000248000000010440300000c8490000000000000000001a0000000041104003f40000000054000f0000000000021158f960800000001302f000001403400023000000000007c00000000000000062000360605100000000001500000000000000005a1d013058352742004800000160003120c0022c00,
  0x104150000004800000000c866000000e8e940c6305c001b03c0d03f00000000480546405c4f1546d0fd38060130002d050001740007c000a4001d47f00000000f22c012000000f079000180d42300013000130011d21863000121c400290000002f0482f00018000000cc3d0cc8d07c000002900000058290c030084000b82e000005d00000000000001304f054000003f05c0000000230001c8000c01a00000,
  0x4c1307c000000000000000ec52434050290002f0e80007cc21b47e1f8370bc14120311b80033857000a404814284310001237400000000003a00000000000003905000000001340015000000000d02c00015054891b430000921887205c0000000000000004f0c1170000000000000000001200000190000000011c511ecc40b4e6058180000000000000000006404800048000002d050000d05a00000,
  0x260fe1d0300000000000160120004a000000003000000000000540004c000000000000000b811000000370d435058000007e0d8140584d05c001b4002a86d0582d07c216f833000000002005052060f9000000cc400001f0000000000000330581f3099b3a81505c2e080383701f08400054170a4000005a00044000530000000000048000001f00000000000dc68068000005813c4a00000000000b80000026,
  0x5205c0004c001b4000dc000000000000000003b4850480000014000000000000000000000d4140005b0002e08432000170000000012080000000004812000006286200000000000b4000000000000000000b0000d43f000000684100000000002c8001000000000000000c0501902f00000000001dc4100073068d40005506866000000940005800000160942e31d7414c341581800000000000001800000,
  0x6800000a00002000018000003a000000000b800000000000000000000000003d0f81266c3600000000ef080000b87e0000000000000004103400000000000002e0003c00000000571ec312c4871e80000020344320fc00058390848200031410256c8001cc4804c003800004834048000540000076000140003f000000002f21800000140bc530600024cec0f47b0001f0d8650540000000110000484408000,
  0x1700000000000001400066000005d4000000004ce70c8130001456400001340e000128000003c000630541a000000001a00051000000000006000000000540007c0000000058230d434050000000000015060c70542e0d40007dae23cbd1950a0fc000bc1407c6d048160019300000148000601a000320000044c800000000000000000001f000001c800000002a11d0c01f0841f050c05e84a05c2c54012,
  0x7c1432c1f000000480026412058140f4fe0f93300000150000a400190000000000015000000f01a0584f000532a80008c4100035000000003c0fc001d000000ab0000005c0000000058004946a0e412000001a416000001f04f158000f01a0840031c0010c000b400000160c05d060391d8000001600000000ed04c000011108c20228155205706015000bd1605f0009e00041000001240000000,
  0x50320b01807c0004c000581f04800000000000000000104002f8000002e07c0000023050003bc124f82f0502e190160004807c3a07c20000a605cae0842c000c000000000000001207c0000012068ed000001d40011c18134482186c0d81805000104c100000060320f43f000af050372f400000000fc0011c1671c1404c8500013080dd29c362a87c00000000bc148000d800000005042c000173343100000,
  0x681f1ed32058311298c0600008c0051d56000490696a21400000c04edce05c37000120840000000000000d400000131f8000b417000130000000000224120b04f45814000006341327c313784c0502f0cc000d0146000000000048290000000000000170a4170007305c0016400058390bc6804cb8198160001a000000b4501dc843dc001bc120000000000050290001f528db0d00000000000000003516c00,
  0x51b73a8ca048000d0416a80000000000004a0120b4160001f234414e4141043200043050151602d0c4342f0003144c0b8003086c000470003907c90000130606f134dd0e4000003c050000c80000000084c90000004841438180016c000bb70caf05c000002d00000001600d03400017000000a0490b40007c2d3041a000002e4000001805c00000003ac4100000001a50bc003181429415068ba0000004c00,
  0x1be06831000140004a000000009b0d8175d4000003f1042f0004008000000b000014130000005d000000f0b9050490f486068120f0333701f238751e80029400000f900000048311c82705c0014000068000e4000000028c000b84d0002713c000b03e0001a07c4160c001989c5ac000b416058bc14ca8054490001f0543c1dc20000c80a0170003e188000008306041000003bc000004c348322f46200000,
  0x1d4000dc000001f05c440e4180b4171bc1305c000f82f0d83e058541e8160c800000150010b05400494000d832128126d80013c12128180f09e14c1800023000001501407c1200036000000c4a6000161e800000000001f58800068000006404820000002f400000000010c41835000ef0581f050c4214400b85a0602d000140804c30000001ba0d8300004f05400000001280000000050320004a0004f1ac51,
  0x23838068000cd4e0e80055000000000009d00000000004680033c780b1100003300000000000e40005c00000301b0530b4001402c2180008c0005c140004300000000a3000000bc000000000000000000500000000000000005d0000000032000000d035001a6058000500008c0011c0007c950a52f1484747cc800017250650f86a134000e829000000000000018168120011c7146f2c47100000084140f815,
  0x34058870d4136200000049158002d4480584c0f0200b4890d036110003a431000000a4141008f000000001833c1504c5a00000000880004f07ca107c00000002e4842181f2e0170e47314c000001f19800000000000017c003c000058300f00044429000130dc001a4d7000000e40016ca8000000000000000001030002e0004a000280804108400000510003f068000c8140501300000060381f823,
  0x200005800162068000000000064000000503118caf1fd4604c8c0d0000f5440b01305c000002300000000000009d0cc2800026000d8000000008f10502048173514c20855628150016f04815190001243a058140002c00000448650000007d01104941043d374000f00009c2e00000000310000005400058140804f0e4500c414054943cd6e05c3c1344300000590000e41800031000000007a0c0ed16492,
  0x27c005dca0080390000000017000430d8000a4153400000035084300b0140480005c00000000c81a0c04c0c81a0540005800000140e92e000663c8000b400000980000000015000391b0163c8000c0560500000000300204a04d0006c07c34280de08439000162c80048400160200000020400000001040000000000000a4000b43700012000000bc5d000002a1be04800000000b0000506c0d40036c0000000,
  0xc4130000012800000000d8330686c0c45205498230d408c332a800715560dc000a438000000501a05c1718c000003a0002300000001a5000000003f000211040000000130210683e11c4c2646d0a438068000001808c000002d07cc81281f08d4a208df000001b0160000000015134180d4e70b89d04c4a0c41200037134002f01600017000000c8330002146c000002f0e0300d80000025000002c43d,
  0x50d2b1c8153443f00015730000000005c2631c004540000000000000f41800033000170c414000000b82c05449000000e4000001706000000000500014400000000dc41000e80000000000164000000005400000000005a08c170602356c3d050000f413068000000008c870004c0dc39250000007a0b8441f8000b0140000004c170002c0000021400000003e56f2e04c05c0033940000000b4a5000520e800,
  0x230000cc00000000007a0542e1740007c2307c000842c000000b8af0dc7604c00080282601a14400000234000000000000004d4000000000000000000000015000000000000013c00218120b42100020000940a46d0503300030048000b83d000aa0000000000110002940008014000150006418c5f00000208430d12518c180d023250160000000000680410540015015154540001800000058000680044820,
  0x410e8384a434000000009d000121c0000581f000000d4cd1491e000630600038c120005111c00000000cc00000000006600013000120f43c060000d4130480018c000007763000564c5000343e8150a41f00000080000d8130002d0983d07c00135b507c510fdb7234716fc4d2f0170c05361000000150002f000000a5c108012000001b030068212104a000c7000140840010065080001e4000015e,
  0x16f048000001f2bd6b0000000000000210c00000074378210000000000000000b040069c7000b514c332d400000000000000000000000cc000d47b4fc000c8150682e6b041000000e8000a4000002d0601a000000000000000050160000004800000000851d160bb0585608c530b0160503a08c2007c2904813001ce0002c000000fc141243a0541f000160f039060161541500000000000001810000,
  0x5433000000000040c001910c000180008c140000001a05c0000000000410dc350f8710a4880003c1c98e1f83904800234541ac170000000000000000a4150001605c000000000000000153284a00000000000a40025454000002a400000000c00008c000001a06800000001dc4c0484d00000000a90b0180501f000af1000000000690430001800000218000006c2d418000000000000000000000002300000,
  0xf44c0f82f05cba124120502d07d70000291100011000000330d49e0500000035000e33f4150b84a00000000b32e0360bc8e068000001f0583537c361d43700049000000004405c12000000b8000000031c00000000d0d61699e0d85700000000720000008400220001f8000003f000210003f00182300000000060c1f0e43a00000000120a40005000000002d05200000058000000010c00000822ac0000114,
  0xeb000f7060000bc000000008c00068001c86430c000000010400000000002900000000120000046c53000683041f145ba07c4d0008e060180602600000214000c43f05c440c0290482c1681a068520d06518c0005000054002dc15000000004f15c15000000481429c0000000000340000005814000403d4480602c000000000013c1a218f508c122540000000060000d0160f40000000000000b4000f000,
  0x1a50b8580a4470cc330c07e2bc2e0c8000004000000001cf07d940d41420c392c4331543d000000001f150f5110000f0380582f260000dc00000000c0290d0300dc3f0801a0fc00000000001a000af000000000000052000000006d110820000000012081c51003305418000880009b4d4000cc43154001ac000c80000000000000cc6862043240000012a00000000000b8000e879278130b4001b000,
  0x508316885000bd0a4260000014800069a5058000000000054000170cc2800000220b441c0005c000004a0000006812000000000052457048340d812144004602f0e4000000011cb60d0290598d1b19f084362d4203d41505c2f0481f0d8140cc1f0000007c35000000601f2d8000001a3404c05c49068160000000000084000d02f0c400134000802c0003508c1f05c0005ce1000000000007c1400000,
  0x3200000000142b44a000140000008430000000002d1504d0c80000040000164ac002f0380c400000340c0000000000000001a50c5572140000041144521581613020080530508c0dc3904c3e049b107c5500017050000001a000da000750e52d0b8411984d0000069c0000000000000003000054058541540047016100920cc13104f5128ac104120f4520001f0000007c00000150cc3f1547b1240005418,
  0x686a0009f1ece20dc000003500000058140007b1c83f000aa000a90e00007c2000000000610e0152c02d0c8330b41805800000000f80004800000000009226000000660f8120e4491e01524c15000000603c68430124130dc000b80000000000210000019c003b400080001680007c2f000210dc001900005c30000000005a0b40000000000002981500000000c6000000d0393647f0001f000000d41500000,
  0x1043c0003e000175b0152483d06837000330bc00000000007315c480004000000000000000034013151030003914c13190aa0000000000000001f000260000019c0007805465544000e86d1943d05812000373b491544640000015138130000509c35c000c49e0002f2e4000001206014000150504f0001600012000000d0290682f00000420000000013c1500021440a34c812218170acc40b43d0bc00000a0,
  0xf01a1bc651dc2e140360016b0680016000000000002118480068000018f000230586604c4005c000f0160b00008c1807c00250161f87a0cc0020c345595c06000104930f4170483f00013000150fc000003e0b0182a49e1a034214000002e0c430048c0000440f40000000418a006831094dd00015060c905400080e605c000005800000001350680005441000cf00036000120cc00000000001500000,
  0x54000000005c000500004c16048000c42f104341441709800000162f8b807c00000000000051014504130003d300003b4402e87b06800000171dc3d19800000000001306800000000008a128150a4000818e000181c00000000000bb0005d1240007d8300000060350c02f0b000060b9000310b82c2d4361d02f0485108c1a000790500000047001851340010c1f054481580000000000000c823084000d000,
  0x4c0008e0005f144000000000000000000001a0009200000165aa058493841600000000000010f3806900039000000fc201f00000098061120000000088258330c05d08000000150006a0d41723000000000005000000048000001821c170482921924670002608805dbc1ec000a03f05000000ac000370c00005800308000c89400000000006f800000000000000000318000990904800000001f8ff,
  0x3780004c00000000004d0000008c290f8140003d0015c000000000000000058200000013c0005c00000f10000000014000300e8000004a001931bc160b4720001f0008f05000058000e06c18c000dc000008520c0000047080510603e058000003405413000c5050000bc000003800032594000003305c3a0e8140dc320fc0013c000a400340361d8260b85d080000f4340c8314d8413752204c1f3583407d26,
  0xe45205029168520d48307c7b0b0310000000000000002e000000001bc000000000013000120003000000000410000000067124301444811d39514f90000060c3c0e41518c160d8004180005c00000120d4002c44907ce60001a000002b0410000000000144001f8821686a228250e04c001350d03600000054002cc000000009c2b0cc120c8340000015c2019c150500005417000000010c0004407c0016800,
  0x4c000000000000000200b000120000000017c000000009c250000000000134006f896000000680000013000206fc30048120c800214762242300017000410c4150002d3481207c00000b2000390f0540c8330dcc3054000803806815000000001405000000001c8320d9161500004c002f43638c000d8000540006800000000b4000000000000000000002317c55000000f4000a80004c141907833432,
  0x101cb0605113d05000b20b0321344f060ee0b043060000b4001f400000006482813c000843700000000000001505c120008b2080000044104001050c048926003f00000000000000000000000000001450c00134130e029080790c8e2048e22ac9814c000d8290000000000000000686900065000000002d000000009b05c2c0512d059c70000017c51144130001800000000980483c0001400000000170f000,
  0x3dc00000000dd800001a0a43c0e04d0b433214410481404d9d3643710000000000b4210cc8c100002307206885000146042c0000000000000000803f0cc511ec44050000c0820000000049000140d83600054000000001a000000009100017000000e4162146f000bc00000388000001410c0029c000000000000000000008e0b41200016000000500000023000840016e4e40007c330981f0801605031,
  0xc4000cc00080002c444000320dc4c150160f5981a182094160a0160a4000004f0000020c00380310606e2a8180dc2918c1411c1f0cc91149c5000181e05505c0000057174341302c048182508f000001202015c00000000000005c00000000001400057534000680000000000003204904c150603005c000004100077230310000000013000001f84d000120003600053598000d82921400000000001200000,
  0x5dc5d0000000000048000000049c643a4d0000000d8000001700000214000009800000000007380000017080001d81324800000144d53a41c1600000000002d0bf0008f43c2c050f5140120c82c0001205d3d08c1a1cd6d048002f400000341880007c4d000000b8311f8521503108c000001a0cc230001507c6b000142401a05c201445d048410000000000110350d80019c2e6dc3606000000001404d47416,
  0x500000000338890000005812000000007b0cc590e00005818000000f4fc000000000000000000d40482c08c000000018c3300012060001241f000005843135400000000000007c00048150011a000000000005000058000bc1705c1411c18148140004f0b5bb0bc00000000000015018000001d00007c1413471000000002f00000000000007b0000005800000000000000000000001b00013c930e44f2c800,
  0x7c14248440607210c0023012124f000000000413a03e28c007301704800000360484a0d47033c1a000000007c0001867800000004ac12000000e434048572e83f33c521242f00032000001f8154c0006c000000000e000000000006f00030000170541227c00000550006805598000370541200000060000004100000150120cc4015c1200039110000004710cb10582633c9c00000084000003d000bd19416,
  0xc58300012000000b43704c510fcdc1ec13059885045200035280002e030000152e816000580002c0000005c000a42f0601f0001a0004f000200002605c0000000000c7000002140005c84000210583d0001a05c00000160503c0603004cc2048372483011c000582000000000120000000000160001254700000000c70004000029490180006c0c0000dc3d00000000000003a001be410310486a0d80018830,
  0x5c5316d2b334000cc000013a0d000000862f00058400054163bc00000000841405c001343108000144000480007c000f0000cc000001a04866000000001a0e0350c814000261b01a0e86541800050000002000067000001587b08c200546e00000000150b8000000000000000770b4000000000012000580b800048311948a2f81f00041058350cc140008f00000000330f0000001400000000a715c130003a,
  0x7c3f000000840005c140689415c580b4200c813050cc080551400007c1f0502e1cc3804800054441c41f10c330bc001605a0001500020000000003d0000000000000720003f0b8bc054231a8751b81a18c3f0c0000d4000f03800129000000002f0b000060000c4820c400284203f01500000001b80001a0009c058000000019c002180000017000000004c0001307c001010f00000158410d0140000000000,
  0x6b0549d000003c0980c05006016000bd2840000000000001d43a0000005c000000005000128412803a10c8506031080161445a454860c4380b9ba0c0001441200000000000b4000000000015000000001405c0040c0008c17000004580006048000170007c3b84d05c861f817000490014300000000001ec0034833000000000008c1f0000007c2f148b5048330000012400000380001600000,
  0x168120b06c0500005854168900484004d3d000b800030000000000007c000d43100000000b3000c20000028800000001a0120d08e0604100000050150005a0002000000060a81d8320a00004c001dc350bc8e00000000ce05800000000a4411a8162cc0021c000002100014000000003628043000210001a0503308439158820601508c14000000000000014000400001808c001840004c0000000000000c800,
  0x174001d4000d0006f8630c4000004f1ec440000066c000005d00000000830001566c0000000000000514e04c0005800000001e430000861508a104002f46500016190320cc12050000cc00000000d416068000e414050006382f00018104a10580007c850c05d72c1a32c32060cb0fce458030304370005a2c8000c400000330007b068001288e04c330682905000000000000000000000000000000000,
  0x16050000003d05000000000000013018000290c80014c000a0ad0010d1009e000a90005a0000000000000000000000000000160b40052c410003c498000003407c9b0006c00000000230582936c1704841058003f4380f4400483721c3607c490f8530f45b00012060170001604d2157800060d400000050350d04a298140005926c510003415000195ac054f7084d5000000000010421000000b01300000,
  0x43000000000000000060000004f0cd2306800000170009e0cc470680000031058185603000000238210011e050000000011c00000000009c00000001510000060435000ca000181a83e0b03c230000005005400304406841505c2507c000b4290bc33000170c8000b814080490e85117c3200000000000001a130f0048e80003a0001841c00131260001505829148330d4000004a0540005c12225330b1a3,
  0x13040060000547100000001be00000000480000000037000000f4000681205400130000001500037000320d07100032100000003200000000160d00000000194000008b000562e85500082068002f400234000480015035120000f812154003b8353f81521c3d37c0004c35000000fc000001414414290cd000001043416012000150b83204c12000000d800000180d012000960001400000128000584a0003f,
  0xc400000170f17a174002480000000000001202300000000ff054000002c000000fc000014107c002f4150680000040000000000000000000000543c000160a434000170fc1a000000000008c350e5694600000000001b104c37060332ec17060000005a000000000045c490d4002f467069b50541720c300f40000061000000e4000003c0f8440f0d4000160601a0d80007c000000000000000000003d00000,
  0xae61c000004d0006605c0000000000000000034849000000009400000000000001f0000046061100000018205c1700044001cb2fc0006000220000000000000000000001a0dc0000020000005698c0c40000000148330003c0000008d3200014110000001f000000004900000184000f4a90d800050000b4550003d000141d831298bb2282f00040000001283a099c50b4005501f00015000310b0d100036,
  0xae12818000000001f000355a84c18c31130000d4000000000000000182dc0012800000000dc000000007c2100000001d007c2c000180c813000a40000004800048000002f07c163d8410e8003542141800060d8084980bd2f110570006506800000001300005c391ac170000000000000000f8e7068000d00012875000bf00000000000000043c210000019829000003680000021000210000000089,
  0xf800000290003f154000c40007c0000000684000000034400048001ec201e0130c4910602e00000000360d0150cc0000000000570500008c430680033415000000e8000f80000000000000000006800000000000000044000b20003f0002d08c4c0bc120f813154621f8151052204c140dc1826c152702300040050530602908000054000001a0502f00116000330001763800058000582900000000871c800,
  0x6029144303008600017000120000007c00160150c816000000003600000000cd0f56d1305805c00000000d4181b0180501a00000000230601508000000000010c0481704c0072c120c80000012120003e80000000000b61e00016c000583418c0000015000000005d35034000d40e421000d32c0000013a0000035c173b800001260000000000000130d000130003200057c000000000000128170003004800,
  0x140a4560549d1884900033080000d8000003000062048000005a04851124000004300018000130000048849060363ac000008600057000331f800068005e0000e8180001410c000681832d4f150181e4390e41806815168411f0003b035060000a4340c400000ba73dbe05cc71ed310fc2e0c93c0f40043c950b48e0d0170bc32058003b8001ac1f0801f000000542e0481a0000020c7b0000013c004c464,
  0xd000000000c0170000025000048000003400021000870c02c00000000820000027d99048890007b0003d000710003a0003e0004a05c0072c140000008c5208039000001c8410580007c00608000000030c365743e1743300000000311000019c000681500000194501b0001b00030c00000522b8350c80000000054760d41f0504812800000910000040866000120b89905054000ba0d45d06816,
  0xf4000000011c33000002c4180e44f098384e8770dc2c2a46c080000580000000000360003918c000fc000007400000060db000000a4180009300000000000b40000000000290013d000000000019000290120001407c00000000001a3604306035238da3b42005814080260502813c3759c6307c002e8134bc15000000b800190210008a00040000200008700035000001bc00000000482d00000,
  0xdd1505c320009e00000000000000004800224580d400080f1000670000023c2d47800000000cc544dc5825017128c200000050e0000000e400000000f40000176000540015f000000e800000000e4004881f140120d4000c83a0e4de0997d12017160500cd900482c0b0e6068140f41a0c02100020001cc06866061bd07cc605c851289e13451000143ec170fc000dc1a0b416000171347300000000000fcd0,
  0x584940c3d0c8210000000000150000000000043050780c8400e4000840000032000ad0d40000000110002c80017400000df00000168712101600030564000483605c001d0b2000004f5a80d0004444c0001f130000614d000001241f1bd7211c3d05d2040c18060170688c468002bc00000000b400000520003c29c000bca670c5806855000000f40005c16058150003e08c1f060000481204c6d0a4140c07b,
  0x2a40005000000524d47240c90000003f000358830504d05436458366d43304c500e0130fc000b400540000f82307c2f2d84d05c14110f22441f000180c06400000000000a400000000543f000d50c432068000e4000002c34db705c390c06f0d8340bc472781a000000b400000160fc0007c000000005030068330688b11c002182d0d81608c402e80000000000000809f000310cc3904c290bc140c82d36c16,
  0x370c8db00020050001297900000000360487107c3200000000171a8720f43d198440584c00020000350004108400000000f0ac05030
]

private def field (pages : Array ℕ) (bits i : ℕ) : ℕ :=
  let page := pages[i/128]?.getD 0
  (page >>> (bits*(i%128))) % (1 <<< bits)

private def assigned (n : ℕ) : ℕ :=
  let k := n/278460
  let delta := field displacements 10 (k%4003)
  field tags 10 ((k%20011+delta)%20011)

def verified (r : ℕ) : Bool :=
  decide (bitmap r = bitMask (positions r)) &&
    (positions r).all (fun t =>
      SierpinskiSharpCardinalityFiniteRange.ownerHit (r+stride*t) (assigned (r+stride*t)))

def headMasks : List (ℕ × ℕ) := [(23,4178),(43,340798646),(29,6588774),(19,7558),(59,2323434605418366)]

def tailMasks : List (ℕ × ℕ) := [(47,18835637523434),(11,1594),(89,46407209737292398989844478),(37,12048781294),(31,1916651182),(67,3660145826484698782),(41,1867241186814),(83,1257535800131598351022014),(53,1235138021096878),(73,801827491959699061758),(97,13273208295288282532824480766),(107,1534246092520493449164376367102),(127,4624538610445492180189527913733283838),(103,216860567636961622674791858174),(109,131160268505048864256579317530622),(101,2182831581441917915888233737982),(61,2273613226524528638),(113,2086600993532990144149029168045694),(79,90262783041439694060286),(71,1904538357533391683582)]

def scan : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _m, r => verified r
  | (q,mask)::rest, m, r => (List.range q).all (fun t =>
      let r' := r+m*t
      if fastBit mask (r'%q) then scan rest (m*q) r' else true)



end SierpinskiSharpCardinalityBitmap

namespace SierpinskiSharpCardinalityBitmap

lemma tables_tests : tables.map (fun e => (e.q,e.mask)) = tailMasks := by rfl

lemma row_sound {e : BasisPattern} (he : e ∈ tables) {r t : ℕ} (ht : t < width) :
    (basisRow stride width e r).testBit t = e.mask.testBit ((r+stride*t)%e.q) := by
  exact basisRow_sound (List.all_eq_true.mp tables_valid e he) ht

lemma verified_sound {n r : ℕ} (hn : n ≤ bound) (hm : n % stride = r)
    (hp : SierpinskiSharpCardinalityFiniteRange.passes tailMasks n = true) (hc : verified r = true) :
    SierpinskiSharpCardinalityFiniteRange.good n = true := by
  by_cases hg : SierpinskiSharpCardinalityFiniteRange.good n = true
  · exact hg
  let t := n/stride
  have heq : n = r+stride*t := by
    have h := (Nat.mod_add_div n stride).symm
    simpa only [hm] using h
  have ht : t < width := by
    have hn' : n ≤ 100000000000000000 := hn
    change n / 8952879122460 < 11264
    omega
  have hcap : t < (bound-r)/stride+1 := by
    have hn' : n ≤ 100000000000000000 := hn
    change n = r+8952879122460*t at heq
    change t < (100000000000000000-r)/8952879122460+1
    omega
  have hb : (bitmap r).testBit t = true := by
    apply intersection_bit
    · simp only [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one, hcap, decide_true]
    · intro B hB
      rcases List.mem_append.mp hB with hB | hB
      · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hB
        rw [basisRowFast_eq stride width e r,row_sound he ht, ← heq]
        have hmem : (e.q,e.mask) ∈ tailMasks := by
          rw [← tables_tests]
          exact List.mem_map.mpr ⟨e,he,rfl⟩
        exact List.all_eq_true.mp hp (e.q,e.mask) hmem
      · by_cases cls : r%278460=1
        · simp only [screenRows,if_pos cls] at hB
          obtain ⟨e,he,rfl⟩ := List.mem_map.mp hB
          rw [basisRowFast_eq 32151401 width e (r/278460),basisRow_sound (List.all_eq_true.mp screens_valid e he) ht]
          have repr : n = 278460*(r/278460 + 32151401*t) + 1 := by
            have decomp := Nat.mod_add_div r 278460
            change n = r+8952879122460*t at heq
            omega
          have bad : SierpinskiSharpCardinalityFiniteRange.good (278460*(r/278460+32151401*t)+1) ≠ true := by simpa only [← repr] using hg
          have certified := SierpinskiSharpCardinalityFiniteRange.alive_of_failure (r/278460+32151401*t) bad
          have possible : SierpinskiSharpCardinalityFiniteRange.passes screenPairs (r/278460+32151401*t) = true := by
            simpa only [SierpinskiSharpCardinalityFiniteRange.passes,screenPairs,SierpinskiSharpCardinalityResidueFamilies.survives,List.all_cons,List.all_nil,Bool.and_true,Bool.and_assoc] using certified
          have member : (e.q,e.mask) ∈ screenPairs := by
            rw [← screens_pairs]
            exact List.mem_map.mpr ⟨e,he,rfl⟩
          exact List.all_eq_true.mp possible (e.q,e.mask) member
        · simp [screenRows,cls] at hB
  have hv : bitmap r = bitMask (positions r) ∧
      (positions r).all (fun t =>
      SierpinskiSharpCardinalityFiniteRange.ownerHit (r+stride*t) (assigned (r+stride*t))) = true := by
    simpa only [verified, Bool.and_eq_true, decide_eq_true_eq] using hc
  rw [hv.1] at hb
  have hg := List.all_eq_true.mp hv.2 t ((bitMask_spec _ _).mp hb)
  simpa only [← heq] using SierpinskiSharpCardinalityFiniteRange.ownerHit_sound hg

lemma scan_sound (n : ℕ) (hn : n ≤ bound) (tests : List (ℕ × ℕ)) :
    ∀ m r : ℕ, 0 < m → r < m → (∀ e ∈ tests, 0 < e.1) →
      m*(tests.map (fun e => e.1)).prod = stride → scan tests m r = true →
      n%m = r → SierpinskiSharpCardinalityFiniteRange.passes (tests++tailMasks) n = true →
      SierpinskiSharpCardinalityFiniteRange.good n = true := by
  induction tests with
  | nil =>
    intro m r hm hr hpos hprod hc hmod hp
    have heq : m = stride := by simpa using hprod
    apply verified_sound hn
    · simpa only [heq] using hmod
    · simpa only [List.nil_append] using hp
    · simpa only [scan] using hc
  | cons e tests ih =>
    rcases e with ⟨q,mask⟩
    intro m r hm hr hpos hprod hc hmod hp
    have hq : 0 < q := hpos (q,mask) (by simp)
    let t := n/m%q
    let r' := r+m*t
    have ht : t < q := Nat.mod_lt _ hq
    have hsplit : n = m*q*(n/m/q)+r' := by
      have h₁ := Nat.mod_add_div n m
      have h₂ := Nat.mod_add_div (n/m) q
      dsimp [r',t]
      rw [hmod] at h₁
      calc
        n = r+m*(n/m) := h₁.symm
        _ = r+m*((n/m)%q+q*(n/m/q)) := by rw [h₂]
        _ = m*q*(n/m/q)+(r+m*((n/m)%q)) := by ring
    have hlt : r' < m*q := by dsimp [r']; nlinarith
    have hmod' : n%(m*q) = r' := by
      rw [hsplit, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hrem : r'%q = n%q := by
      rw [← hmod', Nat.mod_mod_of_dvd _ (dvd_mul_left q m)]
    have hp' : mask.testBit (n%q) = true ∧
        SierpinskiSharpCardinalityFiniteRange.passes (tests++tailMasks) n = true := by
      simpa only [SierpinskiSharpCardinalityFiniteRange.passes, List.cons_append, List.all_cons,
        Bool.and_eq_true] using hp
    have hrow : scan tests (m*q) r' = true := by
      rw [scan] at hc
      have h := List.all_eq_true.mp hc t (List.mem_range.mpr ht)
      simpa only [r',fastBit_eq,hrem,hp'.1,if_true] using h
    apply ih (m*q) r' (Nat.mul_pos hm hq) hlt
      (fun e he => hpos e (by simp only [List.mem_cons]; exact Or.inr he))
    · simpa only [List.map_cons, List.prod_cons, mul_assoc] using hprod
    · exact hrow
    · exact hmod'
    · exact hp'.2

end SierpinskiSharpCardinalityBitmap

namespace SierpinskiSharpCardinalityBitmap

def walk (leaf : ℕ → Bool) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _m, r => leaf r
  | (q,mask)::rest,m,r => (List.range q).all (fun t =>
      let r' := r+m*t
      if fastBit mask (r'%q) then walk leaf rest (m*q) r' else true)

lemma walk_sound (n : ℕ) (tail : List (ℕ × ℕ)) (target : ℕ) (leaf : ℕ → Bool)
    (Q : Prop) (hleaf : ∀ r : ℕ, n%target = r →
      SierpinskiSharpCardinalityFiniteRange.passes tail n = true → leaf r = true → Q)
    (tests : List (ℕ × ℕ)) :
    ∀ m r : ℕ, 0 < m → r < m → (∀ e ∈ tests, 0 < e.1) →
      m*(tests.map (fun e => e.1)).prod = target → walk leaf tests m r = true →
      n%m = r → SierpinskiSharpCardinalityFiniteRange.passes (tests++tail) n = true → Q := by
  induction tests with
  | nil =>
    intro m r hm hr hpos hprod hc hmod hp
    have heq : m = target := by simpa using hprod
    apply hleaf r
    · simpa only [heq] using hmod
    · simpa only [List.nil_append] using hp
    · simpa only [walk] using hc
  | cons e tests ih =>
    rcases e with ⟨q,mask⟩
    intro m r hm hr hpos hprod hc hmod hp
    have hq : 0 < q := hpos (q,mask) (by simp)
    let t := n/m%q
    let r' := r+m*t
    have ht : t < q := Nat.mod_lt _ hq
    have hsplit : n = m*q*(n/m/q)+r' := by
      have h₁ := Nat.mod_add_div n m
      have h₂ := Nat.mod_add_div (n/m) q
      dsimp [r',t]
      rw [hmod] at h₁
      calc
        n = r+m*(n/m) := h₁.symm
        _ = r+m*((n/m)%q+q*(n/m/q)) := by rw [h₂]
        _ = m*q*(n/m/q)+(r+m*((n/m)%q)) := by ring
    have hlt : r' < m*q := by dsimp [r']; nlinarith
    have hmod' : n%(m*q) = r' := by
      rw [hsplit, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hrem : r'%q = n%q := by
      rw [← hmod', Nat.mod_mod_of_dvd _ (dvd_mul_left q m)]
    have hp' : mask.testBit (n%q) = true ∧
        SierpinskiSharpCardinalityFiniteRange.passes (tests++tail) n = true := by
      simpa only [SierpinskiSharpCardinalityFiniteRange.passes, List.cons_append, List.all_cons,
        Bool.and_eq_true] using hp
    have hrow : walk leaf tests (m*q) r' = true := by
      rw [walk] at hc
      have h := List.all_eq_true.mp hc t (List.mem_range.mpr ht)
      simpa only [r',fastBit_eq,hrem,hp'.1,if_true] using h
    apply ih (m*q) r' (Nat.mul_pos hm hq) hlt
      (fun e he => hpos e (by simp only [List.mem_cons]; exact Or.inr he))
    · simpa only [List.map_cons, List.prod_cons, mul_assoc] using hprod
    · exact hrow
    · exact hmod'
    · exact hp'.2

end SierpinskiSharpCardinalityBitmap

namespace SierpinskiSharpCardinalityBitmap

def prefixMod : ℕ := 7986511260

def prefixMasks := headMasks.take 3

def restMasks := headMasks.drop 3

private def residuesPart0 : List ℕ := [1, 12809161, 16150681, 24782941]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart0 : residuesPart0.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart1 : List ℕ := [41769001, 69615001, 75462661, 101637901]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart1 : residuesPart1.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart2 : List ℕ := [144242281, 147305341, 152317621, 192137401]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart2 : residuesPart2.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart3 : List ℕ := [216363421, 216920341, 227501821, 236134081]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart3 : residuesPart3.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart4 : List ℕ := [261195481, 280966141, 287370721, 300179881]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart4 : residuesPart4.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart5 : List ℕ := [333038161, 338050441, 351416521, 387616321]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart5 : residuesPart5.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart6 : List ℕ := [395691661, 408500821, 421866901, 422702281]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart6 : residuesPart6.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart7 : List ℕ := [472546621, 499557241, 511531021, 515707921]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart7 : residuesPart7.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart8 : List ℕ := [542997001, 563603041, 608435101, 626813461]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart8 : residuesPart8.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart9 : List ℕ := [650204101, 652431781, 685290061, 695036161]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart9 : residuesPart9.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart10 : List ℕ := [697263841, 703111501, 722882161, 742931281]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart10 : residuesPart10.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart11 : List ℕ := [747943561, 755740441, 767157301, 767714221]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart11 : residuesPart11.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart12 : List ℕ := [771891121, 818393941, 819786241, 831760021]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart12 : residuesPart12.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart13 : List ℕ := [835936921, 838164601, 844012261, 888844321]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart13 : residuesPart13.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart14 : List ℕ := [890236621, 914462641, 925601041, 959294701]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart14 : residuesPart14.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart15 : List ℕ := [970433101, 978508441, 998279101, 1029745081]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart15 : residuesPart15.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart16 : List ℕ := [1030302001, 1043111161, 1050351121, 1066501801]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart16 : residuesPart16.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart17 : List ℕ := [1095183181, 1111333861, 1114396921, 1119409201]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart17 : residuesPart17.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart18 : List ℕ := [1143356761, 1164241261, 1165633561, 1189859581]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart18 : residuesPart18.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart19 : List ℕ := [1191251881, 1203225661, 1236083941, 1258639201]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart19 : residuesPart19.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart20 : List ℕ := [1261702261, 1277852941, 1305142021, 1306534321]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart20 : residuesPart20.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart21 : List ℕ := [1322685001, 1325748061, 1329089581, 1341898741]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart21 : residuesPart21.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart22 : List ℕ := [1376984701, 1388958481, 1393135381, 1401767641]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart22 : residuesPart22.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart23 : List ℕ := [1452447361, 1463585761, 1466648821, 1510088581]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart23 : residuesPart23.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart24 : List ℕ := [1511480881, 1536263821, 1537099201, 1553249881]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart24 : residuesPart24.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart25 : List ℕ := [1581095881, 1638180181, 1652381641, 1668532321]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart25 : residuesPart25.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart26 : List ℕ := [1694150641, 1721996641, 1738982701, 1764601021]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart26 : residuesPart26.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart27 : List ℕ := [1772676361, 1799686981, 1809433081, 1811660761]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart27 : residuesPart27.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart28 : List ℕ := [1857328201, 1873478881, 1879883461, 1888515721]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart28 : residuesPart28.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart29 : List ℕ := [1952561521, 1985419801, 1997393581, 2003241241]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart29 : residuesPart29.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart30 : List ℕ := [2039997961, 2048073301, 2072020861, 2074248541]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart30 : residuesPart30.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart31 : List ℕ := [2080096201, 2084830021, 2119915981, 2131889761]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart31 : residuesPart31.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart32 : List ℕ := [2144142001, 2144698921, 2188974061, 2195378641]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart32 : residuesPart32.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart33 : List ℕ := [2208744721, 2244944521, 2265829021, 2278638181]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart33 : residuesPart33.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart34 : List ℕ := [2279195101, 2350480861, 2395312921, 2400325201]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart34 : residuesPart34.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart35 : List ℕ := [2419538941, 2427335821, 2430677341, 2439309601]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart35 : residuesPart35.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart36 : List ℕ := [2443486501, 2464371001, 2484141661, 2491381621]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart36 : residuesPart36.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart37 : List ℕ := [2503355401, 2536213681, 2542618261, 2554592041]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart37 : residuesPart37.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart38 : List ℕ := [2566844281, 2577982681, 2580210361, 2613068641]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart38 : residuesPart38.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart39 : List ℕ := [2622814741, 2625042421, 2625877801, 2630890081]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart39 : residuesPart39.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart40 : List ℕ := [2650660741, 2675722141, 2695492801, 2714706541]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart40 : residuesPart40.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart41 : List ℕ := [2746172521, 2747564821, 2763715501, 2765943181]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart41 : residuesPart41.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart42 : List ℕ := [2766778561, 2771790841, 2811610621, 2816622901]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart42 : residuesPart42.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart43 : List ℕ := [2853379621, 2855607301, 2887073281, 2900439361]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart43 : residuesPart43.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart44 : List ℕ := [2914083901, 2926057681, 2930234581, 2957523661]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart44 : residuesPart44.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart45 : List ℕ := [2978129701, 2994280381, 3021569461, 3022961761]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart45 : residuesPart45.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart46 : List ℕ := [3039112441, 3041340121, 3047187781, 3093412141]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart46 : residuesPart46.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart47 : List ℕ := [3115967401, 3117638161, 3119030461, 3162470221]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart47 : residuesPart47.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart48 : List ℕ := [3163862521, 3173608621, 3181683961, 3186417781]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart48 : residuesPart48.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart49 : List ℕ := [3188645461, 3232920601, 3234312901, 3246286681]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart49 : residuesPart49.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart50 : List ℕ := [3250463581, 3304763281, 3320913961, 3367416781]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart50 : residuesPart50.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart51 : List ℕ := [3368809081, 3374378281, 3380225941, 3393035101]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart51 : residuesPart51.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart52 : List ℕ := [3394427401, 3464877781, 3481028461, 3508874461]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart52 : residuesPart52.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart53 : List ℕ := [3509709841, 3525860521, 3528923581, 3545074261]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart53 : residuesPart53.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart54 : List ℕ := [3565958761, 3580160221, 3596310901, 3621929221]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart54 : residuesPart54.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart55 : List ℕ := [3666761281, 3692379601, 3700454941, 3714656401]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart55 : residuesPart55.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart56 : List ℕ := [3727465561, 3737211661, 3739439341, 3740274721]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart56 : residuesPart56.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart57 : List ℕ := [3756425401, 3784271401, 3807662041, 3816294301]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart57 : residuesPart57.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart58 : List ℕ := [3880340101, 3897326161, 3913198381, 3925172161]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart58 : residuesPart58.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart59 : List ℕ := [3931019821, 3931576741, 3942158221, 3967776541]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart59 : residuesPart59.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart60 : List ℕ := [3975851881, 4002027121, 4014836281, 4047694561]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart60 : residuesPart60.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart61 : List ℕ := [4052706841, 4071920581, 4083058981, 4116752641]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart61 : residuesPart61.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart62 : List ℕ := [4123157221, 4136523301, 4155737041, 4200569101]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart62 : residuesPart62.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart63 : List ℕ := [4230364321, 4278259441, 4288005541, 4303042381]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart63 : residuesPart63.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart64 : List ℕ := [4323091501, 4347317521, 4367088181, 4399946461]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart64 : residuesPart64.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart65 : List ℕ := [4411920241, 4416097141, 4419160201, 4424172481]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart65 : residuesPart65.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart66 : List ℕ := [4463992261, 4470396841, 4481813701, 4482370621]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart66 : residuesPart66.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart67 : List ℕ := [4494622861, 4507988941, 4550593321, 4552821001]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart67 : residuesPart67.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart68 : List ℕ := [4558668661, 4603500721, 4609905301, 4623271381]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart68 : residuesPart68.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart69 : List ℕ := [4667546521, 4673951101, 4693721761, 4694557141]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart69 : residuesPart69.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart70 : List ℕ := [4744401481, 4757767561, 4771412101, 4781158201]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart70 : residuesPart70.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart71 : List ℕ := [4783385881, 4814851861, 4825990261, 4829053321]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart71 : residuesPart71.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart72 : List ℕ := [4834065601, 4841862481, 4853836261, 4858013161]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart72 : residuesPart72.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart73 : List ℕ := [4878897661, 4898668321, 4905908281, 4917882061]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart73 : residuesPart73.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart74 : List ℕ := [4922058961, 4950740341, 4957144921, 4966891021]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart74 : residuesPart74.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart75 : List ℕ := [4969118701, 4973295601, 4974966361, 5014786141]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart75 : residuesPart75.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart76 : List ℕ := [5019798421, 5021190721, 5043745981, 5045416741]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart76 : residuesPart76.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart77 : List ℕ := [5056555141, 5090248801, 5091641101, 5103614881]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart77 : residuesPart77.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart78 : List ℕ := [5116424041, 5129233201, 5160699181, 5162091481]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart78 : residuesPart78.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart79 : List ℕ := [5178242161, 5181305221, 5197455901, 5224744981]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart79 : residuesPart79.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart80 : List ℕ := [5226137281, 5242287961, 5250363301, 5302156861]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart80 : residuesPart80.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart81 : List ℕ := [5322205981, 5344761241, 5352836581, 5367038041]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart81 : residuesPart81.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart82 : List ℕ := [5392656361, 5408807041, 5436096121, 5436653041]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart82 : residuesPart82.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart83 : List ℕ := [5437488421, 5453639101, 5507938801, 5524089481]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart83 : residuesPart83.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart84 : List ℕ := [5549707801, 5571984601, 5594539861, 5596210621]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart84 : residuesPart84.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart85 : List ℕ := [5597602921, 5664990241, 5667217921, 5700076201]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart85 : residuesPart85.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart86 : List ℕ := [5712049981, 5724302221, 5735440621, 5783335741]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart86 : residuesPart86.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart87 : List ℕ := [5788904941, 5799486421, 5808118681, 5825104741]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart87 : residuesPart87.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart88 : List ℕ := [5852950741, 5858798401, 5859355321, 5895555121]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart88 : residuesPart88.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart89 : List ℕ := [5903630461, 5940387181, 5943450241, 5959600921]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart89 : residuesPart89.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart90 : List ℕ := [5980485421, 6010837561, 6044531221, 6071541841]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart90 : residuesPart90.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart91 : List ℕ := [6083515621, 6134195341, 6145333741, 6158142901]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart91 : residuesPart91.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart92 : List ℕ := [6160370581, 6170952061, 6179027401, 6206038021]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart92 : residuesPart92.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart93 : List ℕ := [6218011801, 6230820961, 6250870081, 6275096101]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart93 : residuesPart93.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart94 : List ℕ := [6294866761, 6319928161, 6327725041, 6339698821]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart94 : residuesPart94.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart95 : List ℕ := [6343875721, 6346103401, 6351951061, 6391770841]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart95 : residuesPart95.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart96 : List ℕ := [6403744621, 6410149201, 6467233501, 6478371901]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart96 : residuesPart96.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart97 : List ℕ := [6480599581, 6481434961, 6486447241, 6526267021]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart97 : residuesPart97.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart98 : List ℕ := [6531279301, 6537683881, 6550493041, 6551049961]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart98 : residuesPart98.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart99 : List ℕ := [6570263701, 6601729681, 6615095761, 6622335721]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart99 : residuesPart99.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart100 : List ℕ := [6667167781, 6672180061, 6699190681, 6708936781]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart100 : residuesPart100.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart101 : List ℕ := [6711164461, 6753768841, 6755996521, 6761844181]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart101 : residuesPart101.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart102 : List ℕ := [6781614841, 6814473121, 6826446901, 6830623801]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart102 : residuesPart102.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart103 : List ℕ := [6833686861, 6849837541, 6877126621, 6878518921]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart103 : residuesPart103.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart104 : List ℕ := [6884923501, 6894669601, 6896897281, 6897732661]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart104 : residuesPart104.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart105 : List ℕ := [6901074181, 6902744941, 6947577001, 6948969301]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart105 : residuesPart105.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart106 : List ℕ := [6960943081, 6973195321, 6986561401, 7018027381]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart106 : residuesPart106.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart107 : List ℕ := [7019419681, 7082073181, 7088477761, 7089034681]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart107 : residuesPart107.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart108 : List ℕ := [7109083801, 7125234481, 7172294221, 7202089441]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart108 : residuesPart108.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart109 : List ℕ := [7224366241, 7248592261, 7249984561, 7259730661]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart109 : residuesPart109.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart110 : List ℕ := [7272539821, 7280615161, 7293424321, 7294816621]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart110 : residuesPart110.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart111 : List ℕ := [7320434941, 7332408721, 7336585621, 7365267001]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart111 : residuesPart111.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart112 : List ℕ := [7381417681, 7387822261, 7429312801, 7435717381]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart112 : residuesPart112.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart113 : List ℕ := [7445463481, 7451868061, 7453538821, 7460500321]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart113 : residuesPart113.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart114 : List ℕ := [7522318441, 7592768821, 7594996501, 7595831881]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart114 : residuesPart114.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart115 : List ℕ := [7611982561, 7627854781, 7639271641, 7639828561]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart115 : residuesPart115.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart116 : List ℕ := [7640663941, 7652080801, 7656814621, 7716683521]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart116 : residuesPart116.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart117 : List ℕ := [7752883321, 7780729321, 7786576981, 7797715381]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart117 : residuesPart117.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart118 : List ℕ := [7800778441, 7823333701, 7831409041, 7868165761]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart118 : residuesPart118.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart119 : List ℕ := [7870393441, 7915225501, 7938616141, 7972309801]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart119 : residuesPart119.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

lemma append_scans (xs ys : List ℕ)
    (hx : xs.all (fun r => scan restMasks prefixMod r) = true)
    (hy : ys.all (fun r => scan restMasks prefixMod r) = true) :
    (xs++ys).all (fun r => scan restMasks prefixMod r) = true := by
  simp only [List.all_append,hx,hy,Bool.true_and]

def residues : List ℕ := ((((((residuesPart0 ++ (residuesPart1 ++ residuesPart2)) ++ ((residuesPart3 ++ residuesPart4) ++ (residuesPart5 ++ residuesPart6))) ++ (((residuesPart7 ++ residuesPart8) ++ (residuesPart9 ++ residuesPart10)) ++ ((residuesPart11 ++ residuesPart12) ++ (residuesPart13 ++ residuesPart14)))) ++ (((residuesPart15 ++ (residuesPart16 ++ residuesPart17)) ++ ((residuesPart18 ++ residuesPart19) ++ (residuesPart20 ++ residuesPart21))) ++ (((residuesPart22 ++ residuesPart23) ++ (residuesPart24 ++ residuesPart25)) ++ ((residuesPart26 ++ residuesPart27) ++ (residuesPart28 ++ residuesPart29))))) ++ ((((residuesPart30 ++ (residuesPart31 ++ residuesPart32)) ++ ((residuesPart33 ++ residuesPart34) ++ (residuesPart35 ++ residuesPart36))) ++ (((residuesPart37 ++ residuesPart38) ++ (residuesPart39 ++ residuesPart40)) ++ ((residuesPart41 ++ residuesPart42) ++ (residuesPart43 ++ residuesPart44)))) ++ (((residuesPart45 ++ (residuesPart46 ++ residuesPart47)) ++ ((residuesPart48 ++ residuesPart49) ++ (residuesPart50 ++ residuesPart51))) ++ (((residuesPart52 ++ residuesPart53) ++ (residuesPart54 ++ residuesPart55)) ++ ((residuesPart56 ++ residuesPart57) ++ (residuesPart58 ++ residuesPart59)))))) ++ (((((residuesPart60 ++ (residuesPart61 ++ residuesPart62)) ++ ((residuesPart63 ++ residuesPart64) ++ (residuesPart65 ++ residuesPart66))) ++ (((residuesPart67 ++ residuesPart68) ++ (residuesPart69 ++ residuesPart70)) ++ ((residuesPart71 ++ residuesPart72) ++ (residuesPart73 ++ residuesPart74)))) ++ (((residuesPart75 ++ (residuesPart76 ++ residuesPart77)) ++ ((residuesPart78 ++ residuesPart79) ++ (residuesPart80 ++ residuesPart81))) ++ (((residuesPart82 ++ residuesPart83) ++ (residuesPart84 ++ residuesPart85)) ++ ((residuesPart86 ++ residuesPart87) ++ (residuesPart88 ++ residuesPart89))))) ++ ((((residuesPart90 ++ (residuesPart91 ++ residuesPart92)) ++ ((residuesPart93 ++ residuesPart94) ++ (residuesPart95 ++ residuesPart96))) ++ (((residuesPart97 ++ residuesPart98) ++ (residuesPart99 ++ residuesPart100)) ++ ((residuesPart101 ++ residuesPart102) ++ (residuesPart103 ++ residuesPart104)))) ++ (((residuesPart105 ++ (residuesPart106 ++ residuesPart107)) ++ ((residuesPart108 ++ residuesPart109) ++ (residuesPart110 ++ residuesPart111))) ++ (((residuesPart112 ++ residuesPart113) ++ (residuesPart114 ++ residuesPart115)) ++ ((residuesPart116 ++ residuesPart117) ++ (residuesPart118 ++ residuesPart119)))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem all_chunks : residues.all (fun r => scan restMasks prefixMod r) = true := by
  exact (append_scans (((((residuesPart0 ++ (residuesPart1 ++ residuesPart2)) ++ ((residuesPart3 ++ residuesPart4) ++ (residuesPart5 ++ residuesPart6))) ++ (((residuesPart7 ++ residuesPart8) ++ (residuesPart9 ++ residuesPart10)) ++ ((residuesPart11 ++ residuesPart12) ++ (residuesPart13 ++ residuesPart14)))) ++ (((residuesPart15 ++ (residuesPart16 ++ residuesPart17)) ++ ((residuesPart18 ++ residuesPart19) ++ (residuesPart20 ++ residuesPart21))) ++ (((residuesPart22 ++ residuesPart23) ++ (residuesPart24 ++ residuesPart25)) ++ ((residuesPart26 ++ residuesPart27) ++ (residuesPart28 ++ residuesPart29))))) ++ ((((residuesPart30 ++ (residuesPart31 ++ residuesPart32)) ++ ((residuesPart33 ++ residuesPart34) ++ (residuesPart35 ++ residuesPart36))) ++ (((residuesPart37 ++ residuesPart38) ++ (residuesPart39 ++ residuesPart40)) ++ ((residuesPart41 ++ residuesPart42) ++ (residuesPart43 ++ residuesPart44)))) ++ (((residuesPart45 ++ (residuesPart46 ++ residuesPart47)) ++ ((residuesPart48 ++ residuesPart49) ++ (residuesPart50 ++ residuesPart51))) ++ (((residuesPart52 ++ residuesPart53) ++ (residuesPart54 ++ residuesPart55)) ++ ((residuesPart56 ++ residuesPart57) ++ (residuesPart58 ++ residuesPart59)))))) (((((residuesPart60 ++ (residuesPart61 ++ residuesPart62)) ++ ((residuesPart63 ++ residuesPart64) ++ (residuesPart65 ++ residuesPart66))) ++ (((residuesPart67 ++ residuesPart68) ++ (residuesPart69 ++ residuesPart70)) ++ ((residuesPart71 ++ residuesPart72) ++ (residuesPart73 ++ residuesPart74)))) ++ (((residuesPart75 ++ (residuesPart76 ++ residuesPart77)) ++ ((residuesPart78 ++ residuesPart79) ++ (residuesPart80 ++ residuesPart81))) ++ (((residuesPart82 ++ residuesPart83) ++ (residuesPart84 ++ residuesPart85)) ++ ((residuesPart86 ++ residuesPart87) ++ (residuesPart88 ++ residuesPart89))))) ++ ((((residuesPart90 ++ (residuesPart91 ++ residuesPart92)) ++ ((residuesPart93 ++ residuesPart94) ++ (residuesPart95 ++ residuesPart96))) ++ (((residuesPart97 ++ residuesPart98) ++ (residuesPart99 ++ residuesPart100)) ++ ((residuesPart101 ++ residuesPart102) ++ (residuesPart103 ++ residuesPart104)))) ++ (((residuesPart105 ++ (residuesPart106 ++ residuesPart107)) ++ ((residuesPart108 ++ residuesPart109) ++ (residuesPart110 ++ residuesPart111))) ++ (((residuesPart112 ++ residuesPart113) ++ (residuesPart114 ++ residuesPart115)) ++ ((residuesPart116 ++ residuesPart117) ++ (residuesPart118 ++ residuesPart119)))))) (append_scans ((((residuesPart0 ++ (residuesPart1 ++ residuesPart2)) ++ ((residuesPart3 ++ residuesPart4) ++ (residuesPart5 ++ residuesPart6))) ++ (((residuesPart7 ++ residuesPart8) ++ (residuesPart9 ++ residuesPart10)) ++ ((residuesPart11 ++ residuesPart12) ++ (residuesPart13 ++ residuesPart14)))) ++ (((residuesPart15 ++ (residuesPart16 ++ residuesPart17)) ++ ((residuesPart18 ++ residuesPart19) ++ (residuesPart20 ++ residuesPart21))) ++ (((residuesPart22 ++ residuesPart23) ++ (residuesPart24 ++ residuesPart25)) ++ ((residuesPart26 ++ residuesPart27) ++ (residuesPart28 ++ residuesPart29))))) ((((residuesPart30 ++ (residuesPart31 ++ residuesPart32)) ++ ((residuesPart33 ++ residuesPart34) ++ (residuesPart35 ++ residuesPart36))) ++ (((residuesPart37 ++ residuesPart38) ++ (residuesPart39 ++ residuesPart40)) ++ ((residuesPart41 ++ residuesPart42) ++ (residuesPart43 ++ residuesPart44)))) ++ (((residuesPart45 ++ (residuesPart46 ++ residuesPart47)) ++ ((residuesPart48 ++ residuesPart49) ++ (residuesPart50 ++ residuesPart51))) ++ (((residuesPart52 ++ residuesPart53) ++ (residuesPart54 ++ residuesPart55)) ++ ((residuesPart56 ++ residuesPart57) ++ (residuesPart58 ++ residuesPart59))))) (append_scans (((residuesPart0 ++ (residuesPart1 ++ residuesPart2)) ++ ((residuesPart3 ++ residuesPart4) ++ (residuesPart5 ++ residuesPart6))) ++ (((residuesPart7 ++ residuesPart8) ++ (residuesPart9 ++ residuesPart10)) ++ ((residuesPart11 ++ residuesPart12) ++ (residuesPart13 ++ residuesPart14)))) (((residuesPart15 ++ (residuesPart16 ++ residuesPart17)) ++ ((residuesPart18 ++ residuesPart19) ++ (residuesPart20 ++ residuesPart21))) ++ (((residuesPart22 ++ residuesPart23) ++ (residuesPart24 ++ residuesPart25)) ++ ((residuesPart26 ++ residuesPart27) ++ (residuesPart28 ++ residuesPart29)))) (append_scans ((residuesPart0 ++ (residuesPart1 ++ residuesPart2)) ++ ((residuesPart3 ++ residuesPart4) ++ (residuesPart5 ++ residuesPart6))) (((residuesPart7 ++ residuesPart8) ++ (residuesPart9 ++ residuesPart10)) ++ ((residuesPart11 ++ residuesPart12) ++ (residuesPart13 ++ residuesPart14))) (append_scans (residuesPart0 ++ (residuesPart1 ++ residuesPart2)) ((residuesPart3 ++ residuesPart4) ++ (residuesPart5 ++ residuesPart6)) (append_scans residuesPart0 (residuesPart1 ++ residuesPart2) checkedPart0 (append_scans residuesPart1 residuesPart2 checkedPart1 checkedPart2)) (append_scans (residuesPart3 ++ residuesPart4) (residuesPart5 ++ residuesPart6) (append_scans residuesPart3 residuesPart4 checkedPart3 checkedPart4) (append_scans residuesPart5 residuesPart6 checkedPart5 checkedPart6))) (append_scans ((residuesPart7 ++ residuesPart8) ++ (residuesPart9 ++ residuesPart10)) ((residuesPart11 ++ residuesPart12) ++ (residuesPart13 ++ residuesPart14)) (append_scans (residuesPart7 ++ residuesPart8) (residuesPart9 ++ residuesPart10) (append_scans residuesPart7 residuesPart8 checkedPart7 checkedPart8) (append_scans residuesPart9 residuesPart10 checkedPart9 checkedPart10)) (append_scans (residuesPart11 ++ residuesPart12) (residuesPart13 ++ residuesPart14) (append_scans residuesPart11 residuesPart12 checkedPart11 checkedPart12) (append_scans residuesPart13 residuesPart14 checkedPart13 checkedPart14)))) (append_scans ((residuesPart15 ++ (residuesPart16 ++ residuesPart17)) ++ ((residuesPart18 ++ residuesPart19) ++ (residuesPart20 ++ residuesPart21))) (((residuesPart22 ++ residuesPart23) ++ (residuesPart24 ++ residuesPart25)) ++ ((residuesPart26 ++ residuesPart27) ++ (residuesPart28 ++ residuesPart29))) (append_scans (residuesPart15 ++ (residuesPart16 ++ residuesPart17)) ((residuesPart18 ++ residuesPart19) ++ (residuesPart20 ++ residuesPart21)) (append_scans residuesPart15 (residuesPart16 ++ residuesPart17) checkedPart15 (append_scans residuesPart16 residuesPart17 checkedPart16 checkedPart17)) (append_scans (residuesPart18 ++ residuesPart19) (residuesPart20 ++ residuesPart21) (append_scans residuesPart18 residuesPart19 checkedPart18 checkedPart19) (append_scans residuesPart20 residuesPart21 checkedPart20 checkedPart21))) (append_scans ((residuesPart22 ++ residuesPart23) ++ (residuesPart24 ++ residuesPart25)) ((residuesPart26 ++ residuesPart27) ++ (residuesPart28 ++ residuesPart29)) (append_scans (residuesPart22 ++ residuesPart23) (residuesPart24 ++ residuesPart25) (append_scans residuesPart22 residuesPart23 checkedPart22 checkedPart23) (append_scans residuesPart24 residuesPart25 checkedPart24 checkedPart25)) (append_scans (residuesPart26 ++ residuesPart27) (residuesPart28 ++ residuesPart29) (append_scans residuesPart26 residuesPart27 checkedPart26 checkedPart27) (append_scans residuesPart28 residuesPart29 checkedPart28 checkedPart29))))) (append_scans (((residuesPart30 ++ (residuesPart31 ++ residuesPart32)) ++ ((residuesPart33 ++ residuesPart34) ++ (residuesPart35 ++ residuesPart36))) ++ (((residuesPart37 ++ residuesPart38) ++ (residuesPart39 ++ residuesPart40)) ++ ((residuesPart41 ++ residuesPart42) ++ (residuesPart43 ++ residuesPart44)))) (((residuesPart45 ++ (residuesPart46 ++ residuesPart47)) ++ ((residuesPart48 ++ residuesPart49) ++ (residuesPart50 ++ residuesPart51))) ++ (((residuesPart52 ++ residuesPart53) ++ (residuesPart54 ++ residuesPart55)) ++ ((residuesPart56 ++ residuesPart57) ++ (residuesPart58 ++ residuesPart59)))) (append_scans ((residuesPart30 ++ (residuesPart31 ++ residuesPart32)) ++ ((residuesPart33 ++ residuesPart34) ++ (residuesPart35 ++ residuesPart36))) (((residuesPart37 ++ residuesPart38) ++ (residuesPart39 ++ residuesPart40)) ++ ((residuesPart41 ++ residuesPart42) ++ (residuesPart43 ++ residuesPart44))) (append_scans (residuesPart30 ++ (residuesPart31 ++ residuesPart32)) ((residuesPart33 ++ residuesPart34) ++ (residuesPart35 ++ residuesPart36)) (append_scans residuesPart30 (residuesPart31 ++ residuesPart32) checkedPart30 (append_scans residuesPart31 residuesPart32 checkedPart31 checkedPart32)) (append_scans (residuesPart33 ++ residuesPart34) (residuesPart35 ++ residuesPart36) (append_scans residuesPart33 residuesPart34 checkedPart33 checkedPart34) (append_scans residuesPart35 residuesPart36 checkedPart35 checkedPart36))) (append_scans ((residuesPart37 ++ residuesPart38) ++ (residuesPart39 ++ residuesPart40)) ((residuesPart41 ++ residuesPart42) ++ (residuesPart43 ++ residuesPart44)) (append_scans (residuesPart37 ++ residuesPart38) (residuesPart39 ++ residuesPart40) (append_scans residuesPart37 residuesPart38 checkedPart37 checkedPart38) (append_scans residuesPart39 residuesPart40 checkedPart39 checkedPart40)) (append_scans (residuesPart41 ++ residuesPart42) (residuesPart43 ++ residuesPart44) (append_scans residuesPart41 residuesPart42 checkedPart41 checkedPart42) (append_scans residuesPart43 residuesPart44 checkedPart43 checkedPart44)))) (append_scans ((residuesPart45 ++ (residuesPart46 ++ residuesPart47)) ++ ((residuesPart48 ++ residuesPart49) ++ (residuesPart50 ++ residuesPart51))) (((residuesPart52 ++ residuesPart53) ++ (residuesPart54 ++ residuesPart55)) ++ ((residuesPart56 ++ residuesPart57) ++ (residuesPart58 ++ residuesPart59))) (append_scans (residuesPart45 ++ (residuesPart46 ++ residuesPart47)) ((residuesPart48 ++ residuesPart49) ++ (residuesPart50 ++ residuesPart51)) (append_scans residuesPart45 (residuesPart46 ++ residuesPart47) checkedPart45 (append_scans residuesPart46 residuesPart47 checkedPart46 checkedPart47)) (append_scans (residuesPart48 ++ residuesPart49) (residuesPart50 ++ residuesPart51) (append_scans residuesPart48 residuesPart49 checkedPart48 checkedPart49) (append_scans residuesPart50 residuesPart51 checkedPart50 checkedPart51))) (append_scans ((residuesPart52 ++ residuesPart53) ++ (residuesPart54 ++ residuesPart55)) ((residuesPart56 ++ residuesPart57) ++ (residuesPart58 ++ residuesPart59)) (append_scans (residuesPart52 ++ residuesPart53) (residuesPart54 ++ residuesPart55) (append_scans residuesPart52 residuesPart53 checkedPart52 checkedPart53) (append_scans residuesPart54 residuesPart55 checkedPart54 checkedPart55)) (append_scans (residuesPart56 ++ residuesPart57) (residuesPart58 ++ residuesPart59) (append_scans residuesPart56 residuesPart57 checkedPart56 checkedPart57) (append_scans residuesPart58 residuesPart59 checkedPart58 checkedPart59)))))) (append_scans ((((residuesPart60 ++ (residuesPart61 ++ residuesPart62)) ++ ((residuesPart63 ++ residuesPart64) ++ (residuesPart65 ++ residuesPart66))) ++ (((residuesPart67 ++ residuesPart68) ++ (residuesPart69 ++ residuesPart70)) ++ ((residuesPart71 ++ residuesPart72) ++ (residuesPart73 ++ residuesPart74)))) ++ (((residuesPart75 ++ (residuesPart76 ++ residuesPart77)) ++ ((residuesPart78 ++ residuesPart79) ++ (residuesPart80 ++ residuesPart81))) ++ (((residuesPart82 ++ residuesPart83) ++ (residuesPart84 ++ residuesPart85)) ++ ((residuesPart86 ++ residuesPart87) ++ (residuesPart88 ++ residuesPart89))))) ((((residuesPart90 ++ (residuesPart91 ++ residuesPart92)) ++ ((residuesPart93 ++ residuesPart94) ++ (residuesPart95 ++ residuesPart96))) ++ (((residuesPart97 ++ residuesPart98) ++ (residuesPart99 ++ residuesPart100)) ++ ((residuesPart101 ++ residuesPart102) ++ (residuesPart103 ++ residuesPart104)))) ++ (((residuesPart105 ++ (residuesPart106 ++ residuesPart107)) ++ ((residuesPart108 ++ residuesPart109) ++ (residuesPart110 ++ residuesPart111))) ++ (((residuesPart112 ++ residuesPart113) ++ (residuesPart114 ++ residuesPart115)) ++ ((residuesPart116 ++ residuesPart117) ++ (residuesPart118 ++ residuesPart119))))) (append_scans (((residuesPart60 ++ (residuesPart61 ++ residuesPart62)) ++ ((residuesPart63 ++ residuesPart64) ++ (residuesPart65 ++ residuesPart66))) ++ (((residuesPart67 ++ residuesPart68) ++ (residuesPart69 ++ residuesPart70)) ++ ((residuesPart71 ++ residuesPart72) ++ (residuesPart73 ++ residuesPart74)))) (((residuesPart75 ++ (residuesPart76 ++ residuesPart77)) ++ ((residuesPart78 ++ residuesPart79) ++ (residuesPart80 ++ residuesPart81))) ++ (((residuesPart82 ++ residuesPart83) ++ (residuesPart84 ++ residuesPart85)) ++ ((residuesPart86 ++ residuesPart87) ++ (residuesPart88 ++ residuesPart89)))) (append_scans ((residuesPart60 ++ (residuesPart61 ++ residuesPart62)) ++ ((residuesPart63 ++ residuesPart64) ++ (residuesPart65 ++ residuesPart66))) (((residuesPart67 ++ residuesPart68) ++ (residuesPart69 ++ residuesPart70)) ++ ((residuesPart71 ++ residuesPart72) ++ (residuesPart73 ++ residuesPart74))) (append_scans (residuesPart60 ++ (residuesPart61 ++ residuesPart62)) ((residuesPart63 ++ residuesPart64) ++ (residuesPart65 ++ residuesPart66)) (append_scans residuesPart60 (residuesPart61 ++ residuesPart62) checkedPart60 (append_scans residuesPart61 residuesPart62 checkedPart61 checkedPart62)) (append_scans (residuesPart63 ++ residuesPart64) (residuesPart65 ++ residuesPart66) (append_scans residuesPart63 residuesPart64 checkedPart63 checkedPart64) (append_scans residuesPart65 residuesPart66 checkedPart65 checkedPart66))) (append_scans ((residuesPart67 ++ residuesPart68) ++ (residuesPart69 ++ residuesPart70)) ((residuesPart71 ++ residuesPart72) ++ (residuesPart73 ++ residuesPart74)) (append_scans (residuesPart67 ++ residuesPart68) (residuesPart69 ++ residuesPart70) (append_scans residuesPart67 residuesPart68 checkedPart67 checkedPart68) (append_scans residuesPart69 residuesPart70 checkedPart69 checkedPart70)) (append_scans (residuesPart71 ++ residuesPart72) (residuesPart73 ++ residuesPart74) (append_scans residuesPart71 residuesPart72 checkedPart71 checkedPart72) (append_scans residuesPart73 residuesPart74 checkedPart73 checkedPart74)))) (append_scans ((residuesPart75 ++ (residuesPart76 ++ residuesPart77)) ++ ((residuesPart78 ++ residuesPart79) ++ (residuesPart80 ++ residuesPart81))) (((residuesPart82 ++ residuesPart83) ++ (residuesPart84 ++ residuesPart85)) ++ ((residuesPart86 ++ residuesPart87) ++ (residuesPart88 ++ residuesPart89))) (append_scans (residuesPart75 ++ (residuesPart76 ++ residuesPart77)) ((residuesPart78 ++ residuesPart79) ++ (residuesPart80 ++ residuesPart81)) (append_scans residuesPart75 (residuesPart76 ++ residuesPart77) checkedPart75 (append_scans residuesPart76 residuesPart77 checkedPart76 checkedPart77)) (append_scans (residuesPart78 ++ residuesPart79) (residuesPart80 ++ residuesPart81) (append_scans residuesPart78 residuesPart79 checkedPart78 checkedPart79) (append_scans residuesPart80 residuesPart81 checkedPart80 checkedPart81))) (append_scans ((residuesPart82 ++ residuesPart83) ++ (residuesPart84 ++ residuesPart85)) ((residuesPart86 ++ residuesPart87) ++ (residuesPart88 ++ residuesPart89)) (append_scans (residuesPart82 ++ residuesPart83) (residuesPart84 ++ residuesPart85) (append_scans residuesPart82 residuesPart83 checkedPart82 checkedPart83) (append_scans residuesPart84 residuesPart85 checkedPart84 checkedPart85)) (append_scans (residuesPart86 ++ residuesPart87) (residuesPart88 ++ residuesPart89) (append_scans residuesPart86 residuesPart87 checkedPart86 checkedPart87) (append_scans residuesPart88 residuesPart89 checkedPart88 checkedPart89))))) (append_scans (((residuesPart90 ++ (residuesPart91 ++ residuesPart92)) ++ ((residuesPart93 ++ residuesPart94) ++ (residuesPart95 ++ residuesPart96))) ++ (((residuesPart97 ++ residuesPart98) ++ (residuesPart99 ++ residuesPart100)) ++ ((residuesPart101 ++ residuesPart102) ++ (residuesPart103 ++ residuesPart104)))) (((residuesPart105 ++ (residuesPart106 ++ residuesPart107)) ++ ((residuesPart108 ++ residuesPart109) ++ (residuesPart110 ++ residuesPart111))) ++ (((residuesPart112 ++ residuesPart113) ++ (residuesPart114 ++ residuesPart115)) ++ ((residuesPart116 ++ residuesPart117) ++ (residuesPart118 ++ residuesPart119)))) (append_scans ((residuesPart90 ++ (residuesPart91 ++ residuesPart92)) ++ ((residuesPart93 ++ residuesPart94) ++ (residuesPart95 ++ residuesPart96))) (((residuesPart97 ++ residuesPart98) ++ (residuesPart99 ++ residuesPart100)) ++ ((residuesPart101 ++ residuesPart102) ++ (residuesPart103 ++ residuesPart104))) (append_scans (residuesPart90 ++ (residuesPart91 ++ residuesPart92)) ((residuesPart93 ++ residuesPart94) ++ (residuesPart95 ++ residuesPart96)) (append_scans residuesPart90 (residuesPart91 ++ residuesPart92) checkedPart90 (append_scans residuesPart91 residuesPart92 checkedPart91 checkedPart92)) (append_scans (residuesPart93 ++ residuesPart94) (residuesPart95 ++ residuesPart96) (append_scans residuesPart93 residuesPart94 checkedPart93 checkedPart94) (append_scans residuesPart95 residuesPart96 checkedPart95 checkedPart96))) (append_scans ((residuesPart97 ++ residuesPart98) ++ (residuesPart99 ++ residuesPart100)) ((residuesPart101 ++ residuesPart102) ++ (residuesPart103 ++ residuesPart104)) (append_scans (residuesPart97 ++ residuesPart98) (residuesPart99 ++ residuesPart100) (append_scans residuesPart97 residuesPart98 checkedPart97 checkedPart98) (append_scans residuesPart99 residuesPart100 checkedPart99 checkedPart100)) (append_scans (residuesPart101 ++ residuesPart102) (residuesPart103 ++ residuesPart104) (append_scans residuesPart101 residuesPart102 checkedPart101 checkedPart102) (append_scans residuesPart103 residuesPart104 checkedPart103 checkedPart104)))) (append_scans ((residuesPart105 ++ (residuesPart106 ++ residuesPart107)) ++ ((residuesPart108 ++ residuesPart109) ++ (residuesPart110 ++ residuesPart111))) (((residuesPart112 ++ residuesPart113) ++ (residuesPart114 ++ residuesPart115)) ++ ((residuesPart116 ++ residuesPart117) ++ (residuesPart118 ++ residuesPart119))) (append_scans (residuesPart105 ++ (residuesPart106 ++ residuesPart107)) ((residuesPart108 ++ residuesPart109) ++ (residuesPart110 ++ residuesPart111)) (append_scans residuesPart105 (residuesPart106 ++ residuesPart107) checkedPart105 (append_scans residuesPart106 residuesPart107 checkedPart106 checkedPart107)) (append_scans (residuesPart108 ++ residuesPart109) (residuesPart110 ++ residuesPart111) (append_scans residuesPart108 residuesPart109 checkedPart108 checkedPart109) (append_scans residuesPart110 residuesPart111 checkedPart110 checkedPart111))) (append_scans ((residuesPart112 ++ residuesPart113) ++ (residuesPart114 ++ residuesPart115)) ((residuesPart116 ++ residuesPart117) ++ (residuesPart118 ++ residuesPart119)) (append_scans (residuesPart112 ++ residuesPart113) (residuesPart114 ++ residuesPart115) (append_scans residuesPart112 residuesPart113 checkedPart112 checkedPart113) (append_scans residuesPart114 residuesPart115 checkedPart114 checkedPart115)) (append_scans (residuesPart116 ++ residuesPart117) (residuesPart118 ++ residuesPart119) (append_scans residuesPart116 residuesPart117 checkedPart116 checkedPart117) (append_scans residuesPart118 residuesPart119 checkedPart118 checkedPart119)))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner0_0 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner0_1 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 12809161 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner0_2 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 57641221 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner0_3 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 64045801 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner0_4 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 89664121 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner0_5 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 134496181 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner0_6 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 147305341 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner0_7 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 160114501 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner0_8 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 192137401 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner0_9 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 204946561 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner0_10 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 224160301 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner0_11 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 268992361 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem prefix_piece0 : walk (fun r => decide (r ∈ residues)) [(43,340798646),(29,6588774)] (278460*23) 1 = true := by
  change (List.range 43).all (fun t =>
    if fastBit 340798646 ((1+278460*23*t)%43) then
      walk (fun r => decide (r ∈ residues)) [(29,6588774)]
        (278460*23*43) (1+278460*23*t) else true) = true
  apply List.all_eq_true.mpr
  intro t ht
  have ht' : t < 43 := List.mem_range.mp ht
  interval_cases t
  · exact prefix_inner0_0
  · rfl
  · exact prefix_inner0_1
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner0_2
  · exact prefix_inner0_3
  · rfl
  · rfl
  · rfl
  · exact prefix_inner0_4
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner0_5
  · rfl
  · exact prefix_inner0_6
  · rfl
  · exact prefix_inner0_7
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner0_8
  · rfl
  · exact prefix_inner0_9
  · rfl
  · rfl
  · exact prefix_inner0_10
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner0_11

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner1_0 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 9746101 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner1_1 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 16150681 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner1_2 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 41769001 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner1_3 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 86601061 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner1_4 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 99410221 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner1_5 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 112219381 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner1_6 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 144242281 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner1_7 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 157051441 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner1_8 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 176265181 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner1_9 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 221097241 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner1_10 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 227501821 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner1_11 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 240310981 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem prefix_piece1 : walk (fun r => decide (r ∈ residues)) [(43,340798646),(29,6588774)] (278460*23) 3341521 = true := by
  change (List.range 43).all (fun t =>
    if fastBit 340798646 ((3341521+278460*23*t)%43) then
      walk (fun r => decide (r ∈ residues)) [(29,6588774)]
        (278460*23*43) (3341521+278460*23*t) else true) = true
  apply List.all_eq_true.mpr
  intro t ht
  have ht' : t < 43 := List.mem_range.mp ht
  interval_cases t
  · rfl
  · exact prefix_inner1_0
  · exact prefix_inner1_1
  · rfl
  · rfl
  · rfl
  · exact prefix_inner1_2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner1_3
  · rfl
  · exact prefix_inner1_4
  · rfl
  · exact prefix_inner1_5
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner1_6
  · rfl
  · exact prefix_inner1_7
  · rfl
  · rfl
  · exact prefix_inner1_8
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner1_9
  · exact prefix_inner1_10
  · rfl
  · exact prefix_inner1_11
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner2_0 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 17821441 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner2_1 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 62653501 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner2_2 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 75462661 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner2_3 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 88271821 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner2_4 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 120294721 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner2_5 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 133103881 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner2_6 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 152317621 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner2_7 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 197149681 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner2_8 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 203554261 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner2_9 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 216363421 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner2_10 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 261195481 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner2_11 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 267600061 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem prefix_piece2 : walk (fun r => decide (r ∈ residues)) [(43,340798646),(29,6588774)] (278460*23) 5012281 = true := by
  change (List.range 43).all (fun t =>
    if fastBit 340798646 ((5012281+278460*23*t)%43) then
      walk (fun r => decide (r ∈ residues)) [(29,6588774)]
        (278460*23*43) (5012281+278460*23*t) else true) = true
  apply List.all_eq_true.mpr
  intro t ht
  have ht' : t < 43 := List.mem_range.mp ht
  interval_cases t
  · rfl
  · rfl
  · exact prefix_inner2_0
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner2_1
  · rfl
  · exact prefix_inner2_2
  · rfl
  · exact prefix_inner2_3
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner2_4
  · rfl
  · exact prefix_inner2_5
  · rfl
  · rfl
  · exact prefix_inner2_6
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner2_7
  · exact prefix_inner2_8
  · rfl
  · exact prefix_inner2_9
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner2_10
  · exact prefix_inner2_11
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner3_0 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 5569201 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner3_1 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 11973781 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner3_2 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 24782941 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner3_3 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 69615001 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner3_4 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 76019581 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner3_5 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 101637901 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner3_6 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 146469961 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner3_7 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 159279121 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner3_8 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 172088281 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner3_9 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 204111181 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner3_10 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 216920341 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner3_11 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 236134081 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem prefix_piece3 : walk (fun r => decide (r ∈ residues)) [(43,340798646),(29,6588774)] (278460*23) 5569201 = true := by
  change (List.range 43).all (fun t =>
    if fastBit 340798646 ((5569201+278460*23*t)%43) then
      walk (fun r => decide (r ∈ residues)) [(29,6588774)]
        (278460*23*43) (5569201+278460*23*t) else true) = true
  apply List.all_eq_true.mpr
  intro t ht
  have ht' : t < 43 := List.mem_range.mp ht
  interval_cases t
  · exact prefix_inner3_0
  · exact prefix_inner3_1
  · rfl
  · exact prefix_inner3_2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner3_3
  · exact prefix_inner3_4
  · rfl
  · rfl
  · rfl
  · exact prefix_inner3_5
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner3_6
  · rfl
  · exact prefix_inner3_7
  · rfl
  · exact prefix_inner3_8
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner3_9
  · rfl
  · exact prefix_inner3_10
  · rfl
  · rfl
  · exact prefix_inner3_11
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem prefix_checked : walk (fun r => decide (r ∈ residues)) prefixMasks 278460 1 = true := by
  change (List.range 23).all (fun t =>
    if fastBit 4178 ((1+278460*t)%23) then
      walk (fun r => decide (r ∈ residues)) [(43,340798646),(29,6588774)]
        (278460*23) (1+278460*t) else true) = true
  apply List.all_eq_true.mpr
  intro t ht
  have ht' : t < 23 := List.mem_range.mp ht
  interval_cases t
  · exact prefix_piece0
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_piece1
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_piece2
  · rfl
  · exact prefix_piece3
  · rfl
  · rfl

end SierpinskiSharpCardinalityBitmap

namespace SierpinskiSharpCardinalityBitmap

lemma checked_good {n : ℕ} (hn : n ≤ bound) (hbase : n%278460 = 1)
    (hp : SierpinskiSharpCardinalityFiniteRange.passes (headMasks++tailMasks) n = true) :
    SierpinskiSharpCardinalityFiniteRange.good n = true := by
  have heq : prefixMasks++restMasks = headMasks := List.take_append_drop 3 headMasks
  have hp' : SierpinskiSharpCardinalityFiniteRange.passes (prefixMasks++(restMasks++tailMasks)) n = true := by
    simpa only [← List.append_assoc,heq] using hp
  have hpos : ∀ e ∈ prefixMasks, 0 < e.1 := by
    have h : prefixMasks.all (fun e => decide (0 < e.1)) = true := by decide +kernel
    intro e he
    exact of_decide_eq_true (List.all_eq_true.mp h e he)
  have hmem : n%prefixMod ∈ residues := by
    apply walk_sound n (restMasks++tailMasks) prefixMod (fun r => decide (r ∈ residues))
      (n%prefixMod ∈ residues) (fun r hm _ hc => ?_) prefixMasks 278460 1
      (by decide) (by decide) hpos (by decide +kernel) prefix_checked hbase hp'
    simpa only [hm] using (of_decide_eq_true hc)
  have hrest : SierpinskiSharpCardinalityFiniteRange.passes (restMasks++tailMasks) n = true := by
    have hsplit : SierpinskiSharpCardinalityFiniteRange.passes prefixMasks n = true ∧
        SierpinskiSharpCardinalityFiniteRange.passes (restMasks++tailMasks) n = true := by
      simpa only [SierpinskiSharpCardinalityFiniteRange.passes,List.all_append,Bool.and_eq_true] using hp'
    exact hsplit.2
  have hpos' : ∀ e ∈ restMasks, 0 < e.1 := by
    have h : restMasks.all (fun e => decide (0 < e.1)) = true := by decide +kernel
    intro e he
    exact of_decide_eq_true (List.all_eq_true.mp h e he)
  exact scan_sound n hn restMasks prefixMod (n%prefixMod) (by decide)
    (Nat.mod_lt _ (by decide)) hpos' (by decide +kernel)
    (List.all_eq_true.mp all_chunks _ hmem) rfl hrest

end SierpinskiSharpCardinalityBitmap

namespace SierpinskiSharpCardinalityTypeI

/-- The least denominator also supplies two of its own divisors, with an exact
weighted sum divisible by its offset from p/5. -/
theorem ordered_certificate {p a d f e v : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hf : 0 < f) (hfit : p+f = 5*a*d*v) (hfac : f*e = 5*a^2*d+1)
    (hlarge : 10*a^2*d < p) (hoff : f ≤ 2*p) :
    let h := v*e-a
    let X := a*v*d
    let Y := h*v*d
    let Z := a*h*d*p
    0<X ∧ X<Y ∧ Y<Z ∧ p<5*X ∧ 5*X≤3*p ∧ 5*X-p=f ∧
      v ∣ X ∧ a ∣ X ∧ v+p*a=f*h ∧ 5*X*Y*Z=p*(X*Y+X*Z+Y*Z) := by
  let h := v*e-a
  let X := a*v*d
  let Y := h*v*d
  let Z := a*h*d*p
  change 0<X ∧ X<Y ∧ Y<Z ∧ p<5*X ∧ 5*X≤3*p ∧ 5*X-p=f ∧
      v ∣ X ∧ a ∣ X ∧ v+p*a=f*h ∧ 5*X*Y*Z=p*(X*Y+X*Z+Y*Z)
  have he : 0<e := by
    by_contra! he
    have ez : e=0 := by omega
    simp [ez] at hfac
  have hva : 2*a < v := by
    by_contra! bad
    have cmp := Nat.mul_le_mul_left (5*a*d) bad
    nlinarith only [cmp,hfit,hlarge,Nat.zero_le f]
  have hv : 0<v := by omega
  have grow : v ≤ v*e := by
    simpa using Nat.mul_le_mul_left v (show 1 ≤ e by omega)
  have add : h+a=v*e := Nat.sub_add_cancel (by omega)
  have hha : a<h := by omega
  have hpos : 0<h := by omega
  have hX : 5*X=p+f := by dsimp [X]; nlinarith only [hfit]
  have one : 1 ≤ a*d := Nat.mul_pos ha hd
  have modulus : 5 ≤ 5*a*d := by nlinarith only [one]
  have c := Nat.mul_le_mul_right v modulus
  have small : v<p := by omega
  have cap : p ≤ a*p := by
    simpa using Nat.mul_le_mul_right p (show 1≤a by omega)
  have weight : f*h=v+p*a := by
    have s := congrArg (fun n : ℕ => n*a) hfit
    have t := congrArg (fun n : ℕ => n*v) hfac
    have u := congrArg (fun n : ℕ => f*n) add
    nlinarith only [s,t,u]
  refine ⟨by dsimp [X]; positivity, ?_, ?_, by omega, by omega, by omega,
    ⟨a*d, by dsimp [X]; ring⟩, ⟨v*d, by dsimp [X]; ring⟩, weight.symm, ?_⟩
  · have cmp := Nat.mul_lt_mul_of_pos_right hha (Nat.mul_pos hv hd)
    simpa only [X,Y,Nat.mul_assoc] using cmp
  · have cmp := Nat.mul_lt_mul_of_pos_right (small.trans_le cap) (Nat.mul_pos hpos hd)
    simpa only [Y,Z,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using cmp
  · calc
      5*X*Y*Z = (p+f)*(Y*Z) := by rw [←hX]; ring
      _ = p*(Y*Z)+(f*h)*(a*h*v*d^2*p) := by dsimp [Y,Z]; ring
      _ = p*(X*Y+X*Z+Y*Z) := by rw [weight]; dsimp [X,Y,Z]; ring

end SierpinskiSharpCardinalityTypeI

namespace SierpinskiSharpCardinalityFiniteRange



set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem bounded_families :
    families.all (fun t => decide
      (0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.2.2 ∣ 5*t.1^2*t.2.1+1 ∧
       10*t.1^2*t.2.1 ≤ 56121610 ∧ t.2.2 ≤ 1174509)) = true := by decide +kernel

/-- The numeric family bounds remain part of the extracted witness, including
when the masked input is composite. -/
theorem bounded_parameters {p : ℕ} (hn : p ≠ 1) (hg : good p = true) :
    ∃ a d f : ℕ, 0<a ∧ 0<d ∧ 0<f ∧ f ∣ 5*a^2*d+1 ∧ 5*a*d ∣ p+f ∧
      10*a^2*d ≤ 56121610 ∧ f ≤ 1174509 := by
  have h : p = 1 ∨ families.any (fits p) = true := by
    simpa only [good, Bool.or_eq_true, decide_eq_true_eq] using hg
  obtain ⟨⟨a,d,f⟩,mem,hit⟩ := List.any_eq_true.mp (h.resolve_left hn)
  have hv := List.all_eq_true.mp bounded_families (a,d,f) mem
  change decide (0<a ∧ 0<d ∧ 0<f ∧ f ∣ 5*a^2*d+1 ∧
    10*a^2*d ≤ 56121610 ∧ f ≤ 1174509) = true at hv
  change decide (5*a*d ∣ p+f) = true at hit
  obtain ⟨ha,hd,hf,hdiv,hsize,hoff⟩ := of_decide_eq_true hv
  exact ⟨a,d,f,ha,hd,hf,hdiv,of_decide_eq_true hit,hsize,hoff⟩

end SierpinskiSharpCardinalityFiniteRange

namespace SierpinskiSharpCardinalityBitmap

/-- All 25 canonical masks and a single congruence suffice for these bounded,
ordered witnesses throughout the finite interval; no primality test is needed. -/
theorem ordered_window {p : ℕ} (hl : 56121610 < p) (hu : p ≤ bound)
    (base : p%278460 = 1)
    (masks : SierpinskiSharpCardinalityFiniteRange.passes (headMasks++tailMasks) p = true) :
    ∃ x y z u w : ℕ, 0<x ∧ x<y ∧ y<z ∧ 5*x*y*z=p*(x*y+x*z+y*z) ∧
      p<5*x ∧ 5*x≤3*p ∧ u ∣ x ∧ w ∣ x ∧ (5*x-p) ∣ u+p*w := by
  have good := checked_good hu base masks
  obtain ⟨a,d,f,ha,hd,hf,hdiv,hnum,hsize,hoff⟩ :=
    SierpinskiSharpCardinalityFiniteRange.bounded_parameters (by omega) good
  obtain ⟨e,he⟩ := hdiv
  obtain ⟨v,hv⟩ := hnum
  obtain ⟨xx,xy,yz,below,above,offset,dv,da,weight,fraction⟩ :=
    SierpinskiSharpCardinalityTypeI.ordered_certificate ha hd hf hv he.symm (hsize.trans_lt hl) (by omega)
  refine ⟨_,_,_,v,a,xx,xy,yz,fraction,below,above,dv,da,?_⟩
  rw [offset]
  exact ⟨v*e-a,weight⟩

end SierpinskiSharpCardinalityBitmap


namespace SierpinskiSharpCardinalityFiniteRange

def widthBank : List (Nat × Nat × Nat) := families

theorem bank_size : widthBank.length=467 := by decide +kernel

set_option maxRecDepth 20000 in
private theorem bank_widths : widthBank.all (fun t => decide (5*t.1*t.2.1≤11845))=true := by
  decide +kernel

theorem bounded_cover {p : Nat} (nonunit : 1<p) (cap : p≤10^17)
    (base : p%278460=1)
    (masks : passes (SierpinskiSharpCardinalityBitmap.headMasks++SierpinskiSharpCardinalityBitmap.tailMasks) p=true) :
    ∃ t ∈ widthBank, 0<t.1 ∧ 0<t.2.1 ∧ 0<t.2.2 ∧ t.2.2 ∣ 5*t.1^2*t.2.1+1 ∧
      5*t.1*t.2.1 ∣ p+t.2.2 ∧ 5*t.1*t.2.1≤11845 := by
  have yes := SierpinskiSharpCardinalityBitmap.checked_good (n:=p) cap base masks
  have choice : p=1 ∨ families.any (fits p)=true := by
    simpa only [good,Bool.or_eq_true,decide_eq_true_eq] using yes
  have active := choice.resolve_left (by omega)
  obtain ⟨t,mem,fit⟩ := List.any_eq_true.mp active
  have standard := List.all_eq_true.mp all_valid t mem
  change decide (0<t.1 ∧ 0<t.2.1 ∧ 0<t.2.2 ∧ t.2.2 ∣ 5*t.1^2*t.2.1+1)=true at standard
  change decide (5*t.1*t.2.1 ∣ p+t.2.2)=true at fit
  have widthTest := List.all_eq_true.mp bank_widths t mem
  obtain ⟨ha,hd,hf,hdiv⟩ := of_decide_eq_true standard
  exact ⟨t,mem,ha,hd,hf,hdiv,of_decide_eq_true fit,of_decide_eq_true widthTest⟩

end SierpinskiSharpCardinalityFiniteRange
#print axioms SierpinskiSharpCardinalityFiniteRange.bank_size
#print axioms SierpinskiSharpCardinalityFiniteRange.bounded_cover
