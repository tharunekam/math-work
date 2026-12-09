import Mathlib.Tactic

/-! A width-optimal 462-family cover on all masked nonunits up to 10^17.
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

def families3850 : List Family := [(5,1,14),(5,1,9),(49,1,174),(49,1,69),(325,1,4094),(325,1,129),(15,5,29),(25,2,329),(25,2,19),(50,6,179),(15,5,194),(50,6,419),(44,2,1019),(44,2,19),(10,22,19),(10,22,579),(110,1,469),(49,11,34),(110,1,129),(49,11,3884)]

def mask3850 : Nat := 0x2850108409080a14802102421204200942808481080050a00108101004210042048424084010050101001080a14042102420284000840108481080210a021004210142800400484010a40108121090010048140424084202840008409000a14002100421204200942808401084050a021081210142800420404240040128501080210802100401024002052008409084810802502021204210142808420084050a4010810100021004a140424084200050100409080a14802102021204000940008481084050a021080210142900420484200840128101090010808140421004202842008409004810000108021204210142808400484050a4010812109021004a140424004002850108409080210800102401204200842808480084050202100121014210042008424084010850108021080a14042002420005200040908481080250a021204010140000420484050a4010802101021004a140420084202850108409080814002102421204200942800401004010802108121010290040048404084012850109021080a14042100420285200840908001080050a00120421004280842048405024010010109021004a100424084002850108401080a14802102421004200140808481084050a02108001014010042048424084000840101021

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
theorem checked3850 : valid 3850 mask3850 families3850 = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
theorem count3850 : ((List.range 3850).filter (fun r => !mask3850.testBit r)).length = 3198 := by decide +kernel

def families1936 : List Family := [(44,2,1019),(44,2,19),(88,2,299),(32,2,19),(88,2,259),(32,2,539),(11,33,149),(121,1,294),(11,33,134),(121,1,249),(121,6,299),(11,22,29),(121,6,1469)]

def mask1936 : Nat := 0xd55f7f57fb5d1f57f55fff55ff5fd75ffd1ff75d7e4fd55b7f57ff5d5f47fd5fdf55fe5f475ffd5ff75d7f5fd55f7f47ff5d5f13fd5eff55ff5fd75bfd5ff75d7f1fd15f7f57ff5d5f57fd5fff51ff5fd74cfd5fb75d7f5fd55e7f57fd5d5f47f45fff55ff5fd75ffd5ff75c7f5fd55b3f57ef5d5f57fd5fbf55ff5fd75bfd1ff7557f5fd55f7f57ff5d1f57fd5ecf55fb5fd75ffd5fe75d7f5fd55e7f47ff5d5f57fd5fff55ff5fc75ffd5fb35d7e5fd55f7f57fb5d5f57fd5fbf51ff5f575ffd5ff75d7f5fd15f7f57ec5d5f17fd5fff55fe5fd75dfd5fe7547f5fd55f7f57ff5d5f57fc5fff55fb1fd74ffd5ff75d7f1f

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
theorem checked1936 : valid 1936 mask1936 families1936 = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
theorem count1936 : ((List.range 1936).filter (fun r => !mask1936.testBit r)).length = 508 := by decide +kernel

def families3875 : List Family := [(5,1,14),(5,1,9),(325,1,4094),(325,1,129),(15,5,29),(25,2,329),(25,2,19),(50,6,179),(15,5,194),(50,6,419),(125,1,174),(75,15,494),(31,15,974),(125,1,449),(75,15,854),(31,15,74)]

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
  [(5,1,14),(5,1,9),(49,1,174),(49,1,69),(325,1,4094),(325,1,129),(15,5,29),(25,2,329),(25,2,19),(50,6,179),(15,5,194),(50,6,419),(44,2,1019),(44,2,19),(88,2,299),(184,2,19),(335,2,499),(77,23,34),(32,2,19),(92,19,1299),(184,2,17819),(2369,1,209409),(1,1897,34),(359,1,1374),(1059,2,6449),(967,1,654),(1096,2,46379),(88,2,259),(32,2,539),(253,2,33689),(22,46,19),(43,31,419),(1,1891,394),(807,1,149),(3,191,614),(167,1,9),(31,47,404),(44,47,5759),(149,7,22854),(458,2,8099),(1077,2,55499),(11,33,149),(263,6,629),(2,709,29),(2,827,119),(517,1,24749),(1,543,194),(786,1,9389),(5,127,324),(514,2,59),(995,1,174),(4,157,79),(597,1,127289),(10,22,19),(1,1618,279),(453,1,14),(1,772,39),(11,183,89),(157,6,25499),(1561,1,69),(35,19,104),(877,1,69),(259,7,69054),(43,43,404),(313,1,109),(496,2,139),(1058,2,19),(298,2,19),(239,1,31734),(426,5,149),(409,2,34139),(1,163,4),(32,58,79),(127,5,5449),(485,1,2049),(149,1,7929),(645,2,9929),(1,1726,9),(1129,1,14),(278,2,59),(1,307,384),(46,31,3009),(412,2,89339),(1866,1,7349),(121,1,294),(1,501,14),(8,151,1239),(2,622,319),(13,179,584),(278,6,899),(1335,1,9149),(5,127,49),(2326,1,26289),(125,1,174),(1454,1,1174509),(341,1,2289),(1,167,44),(223,1,29),(509,1,9),(157,7,25374),(259,7,34),(313,1,34989),(6,157,59),(95,1,654),(13,149,649),(157,10,1899),(10,22,579),(211,2,1489),(1,1843,144),(394,1,11249),(2,373,829),(124,2,179),(16,118,199),(1,223,9),(921,1,47654),(1,1038,179),(4,473,79),(277,7,174),(271,1,14),(583,1,13174),(1,1699,4),(13,179,259),(485,1,574),(1,727,909),(2021,1,14094),(1981,1,112769),(6,227,29),(1,358,9),(173,1,509),(11,33,134),(2049,1,14),(849,1,14189),(1,466,259),(1,753,269),(1015,1,74654),(394,1,69),(1,647,4),(831,1,246629),(2,1051,539),(786,1,329),(526,1,69),(167,1,549),(131,1,9534),(2,211,9),(1,1918,139),(95,1,69),(121,11,34),(331,1,39129),(173,1,3054),(1,547,114),(1151,1,174),(313,1,214),(2,607,1349),(1,2117,134),(7,163,384),(3,149,14),(917,1,69),(7,199,34),(1,263,4),(1437,1,254),(61,19,264),(779,1,189),(422,1,8169),(421,1,3489),(1,1918,69),(1,394,9),(5,274,699),(1185,1,749),(75,15,494),(1,607,69),(97,5,674),(687,1,1769),(6,173,209),(5,277,199),(1346,1,7749),(35,19,1119),(137,9,854),(19,43,924),(32,58,3759),(3,274,59),(61,19,429),(1,487,4),(1,1021,69),(201,10,449),(1702,1,63249),(124,2,859),(97,5,349),(302,1,50669),(1121,1,1854),(939,2,299),(319,2,259),(640,2,13699),(2309,1,9),(4,214,439),(845,1,3054),(2187,1,178469),(2150,1,2229),(1954,1,147989),(1059,2,1739),(19,43,144),(3,647,29),(415,1,49),(1,223,4),(5,73,169),(3,667,224),(1705,1,58374),(1,898,499),(1875,1,117974),(509,1,1449),(61,31,1299),(1,262,19),(843,2,59),(1643,1,71414),(1,1897,279),(4,271,219),(2,271,139),(241,7,6474),(1,191,239),(517,1,54),(723,1,186689),(1,1803,14),(1,179,64),(149,14,419),(1,502,279),(831,1,14),(341,1,5334),(121,1,249),(3,131,44),(1,167,209),(1,451,24),(1699,1,69),(94,19,1529),(269,2,619),(1,979,204),(845,1,1169),(227,1,3734),(1875,1,149),(640,2,299),(31,15,974),(370,1,249),(121,6,299),(11,165,1349),(27,67,2744),(471,1,14),(1346,1,4509),(1,908,239),(4,223,939),(211,1,24734),(1,1761,74),(1981,1,284374),(337,2,59),(212,10,99),(1130,1,42849),(5,251,74),(2,193,429),(302,1,69),(4,409,39),(251,7,34),(671,1,54),(319,1,1229),(725,2,649),(2187,1,134),(1,331,184),(353,6,2309),(1403,1,149),(1671,1,31094),(1,431,14),(23,23,134),(179,2,49),(789,1,14),(281,1,2269),(1,458,79),(131,1,9),(55,41,2074),(1185,1,9374),(139,1,1789),(1,619,24),(386,2,78419),(1931,1,81414),(1814,1,69),(319,2,3929),(107,10,2299),(1,211,24),(16,106,3479),(1,131,4),(95,10,619),(11,22,29),(2,151,159),(1335,1,974),(125,1,449),(167,1,254),(626,1,217709),(107,15,1274),(1,1154,199),(1,1762,89),(879,1,133214),(1191,1,13934),(86,19,159),(1702,1,229),(382,1,9),(2114,1,1889),(538,2,1259),(1,151,54),(293,7,34),(573,2,59),(298,1,89),(563,1,54),(2,466,39),(1965,1,7574),(1,151,4),(227,1,69),(761,1,2814),(1,523,654),(1739,1,129),(181,1,69),(44,47,79),(95,5,3049),(489,2,59),(19,43,294),(23,23,454),(269,1,3849),(538,2,152339),(1,179,4),(431,1,849),(1,1502,29),(538,2,19),(703,2,9169),(131,1,189),(347,1,9),(201,5,74),(1705,1,249),(53,11,4544),(1,137,49),(113,10,6449),(3,386,29),(157,1,13694),(274,1,9),(502,1,609),(415,1,4949),(1,669,239),(107,15,674),(446,5,14249),(1169,1,174),(1111,2,409),(3,379,104),(53,5,74),(41,19,144),(7,163,104),(191,6,37739),(11,55,94),(157,10,649),(11,41,79),(75,15,854),(341,1,109),(713,1,18969),(3,628,479),(8,73,599),(278,2,13099),(283,2,4739),(1431,1,76409),(1015,1,69),(6,334,1019),(2021,1,1449),(59,23,34),(1,519,44),(1,179,224),(53,5,949),(95,10,729),(1,1315,274),(11,73,1299),(2,823,1829),(46,31,109),(542,1,50649),(8,151,39),(1,2323,264),(59,10,249),(121,6,1469),(110,1,469),(86,19,4419),(1,1465,74),(1,163,204),(43,43,984),(415,1,17574),(107,10,249),(199,2,139),(713,1,134),(2203,1,1733289),(1297,1,62769),(16,118,759),(1169,1,734),(1,1558,49),(950,1,12229),(454,1,7989),(298,6,2339),(298,6,1139),(67,22,25989),(59,10,699),(67,30,749),(49,11,34),(201,5,13649),(415,1,174),(193,1,3449),(293,1,7949),(1,1607,574),(61,19,104),(95,5,74),(181,1,2374),(526,1,369),(31,15,74),(645,2,419),(958,2,12419),(1,167,19),(905,1,83574),(370,1,2749),(110,1,129),(467,1,14),(149,14,3709),(1,239,4),(1,239,299),(1175,1,549),(1,1483,309),(335,2,2249),(814,1,17529),(341,1,254),(10,166,219),(3,307,314),(83,11,34),(8,73,39),(537,1,2534),(53,43,4194),(1227,1,14),(725,2,8099),(131,1,6129),(277,1,129),(201,10,4499),(1,131,164),(61,19,3399),(1,571,84),(16,67,2199),(27,67,89),(1,197,29),(47,43,514),(313,1,749),(49,11,3884),(950,1,369),(3,667,134),(149,1,9),(19,43,539),(131,1,1589),(1923,1,29),(551,1,94),(426,5,30449),(116,11,3719),(886,1,36009),(47,43,924),(157,5,2249),(193,5,2074),(382,1,81069),(1,934,519),(723,1,14),(317,2,19),(3,394,119)]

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
  0x5dff5df757f65ffb5b7d5f3d5ffd579757df5fcf5d6f5dfd5df757f75fff5f7d5f7d57fd17d656df5fcf5d7f5def5df757f35fdb5f7d5f7d57fd57d757df5fdf5d7f4dff1db757f35fff5f795f7d5ffc57d657df5fdf5d7f5dff5df757f75f7f5b7d4f6d5ffc57d757de5fdf5d7f1dfd1df757f75f7f5f7d5f7d5ffd57d756df5bdb5d7f1dff5df717f75fff4f7d4f7d5dfd57d757df5fdf5d7f5df75db756f65fff4f7d5f7d4ffd57d753df5bdf5d7f5df75df757f75fff5f7d5f6d5fbd17d753df5fdf597f5dff5cf756f75fdf5f7d5f7d5ffd57d757df5fdb5d6f4dff5cf757f75eff5f7d5f3d5dbd57d757df5fdf5d7f5dff5df757f65ffb5b7d5f3d5ffd579757df5fcf5d6f5dfd5df757f75fff5f7d5f7d57fd17d656df5fcf5d7f5def5df757f35fdb5f7d5f7d57fd57d757df5fdf5d7f4dff1db757f35fff5f795f7d5ffc57d657df5fdf5d7f5dff5df757f75f7f5b7d4f6d5ffc57d757de5fdf5d7f1dfd1df757f75f7f5f7d5f7d5ffd57d756df5bdb5d7f1dff5df717f75fff4f7d4f7d5dfd57d757df5fdf5d7f5df75db756f65fff4f7d5f7d4ffd57d753df5bdf5d7f5df75df757f75fff5f7d5f6d5fbd17d753df5fdf597f5dff5cf756f75fdf5f7d5f7d5ffd57d757df5fdb5d6f4dff5cf757f75eff5f7d5f3d5dbd57d757df5fdf5d7f5dff5df757f65ffb5b7d5f3d5ffd579757df5fcf5d6f5dfd5df757f75fff5f7d5f7d57fd17d656df5fcf5d7f5def5df757f35fdb5f7d5f7d57fd57d757df5fdf5d7f4dff1db757f35fff5f795f7d5ffc57d657df5fdf5d7f5dff5df757f75f7f5b7d4f6d5ffc57d757de5fdf5d7f1dfd1df757f75f7f5f7d5f7d5ffd57d756df5bdb5d7f1dff5df717f75fff4f7d4f7d5dfd57d757df5fdf5d7f5df75db756f65fff4f7d5f7d4ffd57d753df5bdf5d7f5df75df757f75fff5f7d5f6d5fbd17d753df5fdf597f5dff5cf756f75fdf5f7d5f7d5ffd57d757df5fdb5d6f4dff5cf757f75eff5f7d5f3d5dbd57d757df5fdf5d7f5dff5df757f65ffb5b7d5f3d5ffd579757df5fcf5d6f5dfd5df757f75fff5f7d5f7d57fd17d656df5fcf5d7f5def5df757f35fdb5f7d5f7d57fd57d757df5fdf5d7f4dff1db757f35fff5f795f7d5ffc57d657df5fdf5d7f5dff5df757f75f7f5b7d4f6d5ffc57d757de5fdf5d7f1dfd1df757f75f7f5f7d5f7d5ffd57d756df5bdb5d7f1dff5df717f75fff4f7d4f7d5dfd57d757df5fdf5d7f5df75db756f65fff4f7d5f7d4ffd57d753df5bdf5d7f5df75df757f75fff5f7d5f6d5fbd17d753df5fdf597f5dff5cf756f75fdf5f7d5f7d5ffd57d757df5fdb5d6f4dff5cf757f75eff5f7d5f3d5dbd57d757df5fdf5d7f5dff5df757f65ffb5b7d5f3d5ffd579757df5fcf5d6f5dfd5df757f75fff5f7d5f7d57fd17d656df5fcf5d7f5def5df757f35fdb5f7d5f7d57fd57d757df5fdf5d7f4dff1db757f35fff5f795f7d5ffc57d657df5fdf5d7f5dff5df757f75f7f5b7d4f6d5ffc57d757de5fdf5d7f1dfd1df757f75f7f5f7d5f7d5ffd57d756df5bdb5d7f1dff5df717f75fff4f7d4f7d5dfd57d757df5fdf5d7f5df75db756f65fff4f7d5f7d4ffd57d753df5bdf5d7f5df75df757f75fff5f7d5f6d5fbd17d753df5fdf597f5dff5cf756f75fdf5f7d5f7d5ffd57d757df5fdb5d6f4dff5cf757f75eff5f7d5f3d5dbd57d757df5fdf5d7f5dff5df757f65ffb5b7d5f3d5ffd579757df5fcf5d6f5dfd5df757f75fff5f7d5f7d57fd17d656df5fcf5d7f5def5df757f35fdb5f7d5f7d57fd57d757df5fdf5d7f4dff1db757f35fff5f795f7d5ffc57d657df5fdf5d7f5dff5df757f75f7f5b7d4f6d5ffc57d757de5fdf5d7f1dfd1df757f75f7f5f7d5f7d5ffd57d756df5bdb5d7f1dff5df717f75fff4f7d4f7d5dfd57d757df5fdf5d7f5df75db756f65fff4f7d5f7d4ffd57d753df5bdf5d7f5df75df757f75fff5f7d5f6d5fbd17d753df5fdf597f5dff5cf756f75fdf5f7d5f7d5ffd57d757df5fdb5d6f4dff5cf757f75eff5f7d5f3d5dbd57d757df5fdf5d7f5dff5df757f65ffb5b7d5f3d5ffd579757df5fcf5d6f5dfd5df757f75fff5f7d5f7d57fd17d656df5fcf5d7f5def5df757f35fdb5f7d5f7d57fd57d757df5fdf5d7f4dff1db757f35fff5f795f7d5ffc57d657df5fdf5d7f5dff5df757f75f7f5b7d4f6d5ffc57d757de5fdf5d7f1dfd1df757f75f7f5f7d5f7d5ffd57d756df5bdb5d7f1dff5df717f75fff4f7d4f7d5dfd57d757df5fdf5d7f5df75db756f65fff4f7d5f7d4ffd57d753df5bdf5d7f5df75df757f75fff5f7d5f6d5fbd17d753df5fdf597f⟩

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
  0xc0000010000040000400802014000000100c0100800000020040100001008060000200002000020000000006000000080400401004000100200401000060080000c050040100802004000000d0000503c040080301402000000000400400004020040000c0400801000070000400000004000040600003000060080100001020030000400c010040000003000000080201c0100803014020040000000,
  0x401000040000400801000000340001002000020000003800004000080000400000000100100c0100002000000040000400008010040200c0300001000050000e00c01008000040100001008030000400004004040240000000000000000700000000030000200001000020000001c00010010080000000000000040200c0000c01000000100000c00000010140101400008000000200002004000180200005,
  0x30000000700400000010000000002000010040100001000000240200004004050000100804000000000300c0001003000000000100c0002800004100040000001000030000100000004000041b014070040000000000010000001803008000000000c030040301400000020040001c0000403040060040000000000030040000000000020000000008000000000000001004000000000c00000020000001412,
  0x380602001004010000000c0000400000000000000400004010040a0000100000004020040000c0100401008030040000000000020040100004010020140100000028000140001409010000000000000010000000001c0000000000000040a000040180100c00000000040101800000000000201c00000040080200c0000802000000040000402000040180500c0000801000050040000001000000080502000,
  0xc010100000c0700c00000020100802c020080001001004020040000c0000000004010000200002000010180c0100000400000000040500401004000040c008000000800800008070040000000008060000001c0100c04000000240c004010000100400008000280100803000000180100400004000080c00400000030000000005004020440300803020000140000402000000100300c00004020180000401,
  0x240100000000060100100001000020080001c0000002004000000900003000050040000000000000000500400020000040000000004000000000c000000100802000020040501000004010000c0000000007034030000300c00008010000000400004000140000000008000000200000004040000200000000040040000003004000100002800000010080100c0000000010040040000001,
  0x406010040000200c0102003004000000000400000000080200000000000000600805000030000800401000030000002408004010000b0000200000008010000100404000010140000000000040000700800008000041000000000040000101c040000500400004020080a0000200004000000240301400000000080000001008040040400c0000803000000200000403020010000101c000000000400,
  0x10000000b0040100802008020000100c0503002008010480001402004000040100c00018010200102c05008010440000402000000000000c0100c00000020000300801018010080100000000000000000c0201401000000080300801068010000000000000000000000c000000101c0600c0600401008000000000000010000040100001004010040200003004010180000002000010000000000,
  0x2008010000300400000010280500c0001802008050380000001000040040001001000000140201003074000000200000000010000008800008010000701001000000100000003020000180200001008080300000404000000000d004000040300004000050000200c0100000010050000000800008090000001402018080040000400000010000104000000000000300802008000080500800,
  0x100003000010080000002000050000000400000000140200c0000003000100001000000010010000100401004010040000401000100081001800014000440001804000080080300802020000000000000008010000000c05008030000200c0000002018000280500400004030040000401000040000200000008010000200400000050000100001000000000100401008090080000000018030000400000,
  0x300402024050100301001004000100001c05010000001200002000000040101c030000401002008020000200400000070100100400000020000000004000000000101801008050040200004004000041e008020000900008000010000000402000010040300000008020000100003020000140101004004000140000c0400002000010080300006018010080800c02000000080400000008000080100404,
  0x80200000000000280300401000000040300801004010280900400004000040101000018000000100c00000000280000c020000000c0200000004010100301c020000000c0100002004010000200000020060040a01c0100c0100008000090000100c020040c000040000900c0000400034040180000c000080e01c0200000004000240200c0001c01004020000d00401004000000900800000050040200000,
  0x10080200c050040002c0000001000000080201800004000000000800010000000000004004050240800000004010200000c00000000000400000004050000000c0000000000000000000008000030000000005000090040300c00000020000001007000030080000002000010000000004018000000800401004000000000c04000050040c00c00000020000400001000000000404800010020100100800,
  0x1008010040000c190040101002000020080303c1b01403048000040600c0500003008030080900401000030000100000000010000000000000060000000402004000080e02c000000e004000000000c0100801000000000301002004090040000000004000000000003018020040001402000010600200005004030040000003004010000300c090000000400000000000001000000010000300c0200401,
  0x8030000101409028000000100400000000080400402004050240000402004000000000400024090080001801000000000100400000070000000801000040000d0000000c010280000400000000140000403008040100300001008000100001001000000000000400000010040100001000000040000400004000040003400004010240f00c0000000008010000a01000008030000000400000010000000001,
  0x40400004010000500b000020040100000000010040000001000060000e0000004c04008010000300802004010000302c00008000140600000000000180000001008040000500801000000040100000000050000400000000000000002001008010040001802008000140000003000010140800400000010000900c010000001002000010000000002030000000000006024050000601005004020000000401,
  0x8000000200001024020000c024070080201001024000000103c0100801004070080100800000060040400001000000000000400004020000d020030240300800000020080b008020000500406004000280100002000020000000801008020080700001010020040000813014000100902000008030000000c000000300000000020000a00001014070080d0000401000034060100000409004010000200000,
  0xc010000101402000130040101000004010700303c0001c0602000020040080400001010040080a004000080200003000000000a000020080102c00000090180102c0000000004000040000c0301c0001c040000000002008000000700804004000180901402008020280000417034040000000000000030000001802000000000301000000000040500000004010000100401000020040101c030002b00002,
  0xc0000000000008010000400c06000000040c004010000200c010080000005000040140301006030010400a0040301c0100804004030000200c090000100400000010000301003000040200000000004020000000800020000000300000004000080100000008040080901c0b0040000c00010020080002000008000000000003000010000100801050000000500002000000080000002008000000200002,
  0x80001004000030000400013000000000400415000020000200000018000000b0000000404000000000900c0200c0100c0000c000540000000028000000402c0100c0a000000040300000010010000201c0d000020040000c0100806004000000900000000010000100c010040700811004000000000401004010180c0000600800014000200a014000000800c01008000080000c0000800000000140400003,
  0x80000c0201001008000180200002000090000000002000000080400402000000180001001000000000000800008000000000c020100000016018020000000001008000000200001004020000300400004060040000000000090000802004000050000500802004000000d0180000400000010001102c0101000000050080300800004040080300000000010080300404000010040100400004050000200002,
  0x4401000010340000404000000000001c0000c0100c03014000380f004000040500400000010000c0040000009000050000000403014000000300805004010040100c0202c04000080040200c00010010040001002004000140200c0200c030100001004000020000000402000020140000802004020080000401008030000001c0000400000000040400000004000140100002004010040c018000280100001,
  0x10020000000400014050000a0000200002010010000600409008000040c00002008080100600400008110040000002008000040000802008010040200001024010000500000000030000000400018020180500002000000000100000010000040c004040080200400014010040400c000100501002008000000300000000010080100801014000040401015010030000003006000020000a0180100005,
  0xc0700000000040080004000014000000000c0000403000000000008400000010040001c0300002000060001202c000000a0100a0000f0000a008010000200000004000040000c000180d0000000c000040300000000070080600c16004000041d020090000000c0000000000020000100000020040000700001000000100501803000010000a02003004020000100c0200006000060040003c00,
  0xc0200000c050040e014040040200001004010040603c000000102c0b004030000000c01000000040000002000000000e000000040101c02010000000000806000000280001c0b00009008030000000401000000000100c0200c00000000000100c07008090001b02c0200c0c018060100000001000000040000000000010340b024000040002c00008020000000801010010000000000000000000302000,
  0x1010020000000005010000040d01800004030200a02801000000000200c000000501c00000040080a024000000600408018030000200401004000041501c00004000000000c070240101c01000000000006c030000701c0000003008020000600001018020000c00c1000001010100000a0000a0080000c00000010100000401020070280000000030020000b01800018000100005801000060000100005,
  0x400100c010040102002008000140500401010060100000c070080201400008010341a01c03000040041b00400000020200001c0000c16018040240202000010010000203c030040f000020000000c00008030000301c01018020000400c02000010080000408038040080000c03004000140f0100506c070100500010000000380200000000000140301402004050000100001000010080102402018010080a,
  0xc000280a01c0100801000010081401000000050040001400004040040000403000090000e0000001002010030680000001004000580402405004030140000000000080140700406004000040a0040201400004020440503c0100804010000100000401000010080100400014040100a018150000200c040040000c0501802004020000000c020000201c0500401008000000c01c0100001000000000100400,
  0x80201c020000c00c0e000000440201801000000040a0040000c030000000000010020000500001014000780400c0000000004030280201800018020000100000008000040300c0200007004010000001001010000000000800004090000801c020080300c0000006004010000000c00008090200100400000090080000402004000100d0080200402024000000603c050000101c2003002000050001300400,
  0xc000200c0000200000018010040c00002000040000200001008060000204c050080a0080900002004000240200001018040040100000004050181000400018030140000000000020041a0000e0041300c0b0040100400038000200000402004030100700c0a00c030000001402004020002a0040001400004020000000c06004060100200c0a00005000000040000000040140040000419004020000300000,
  0x1005004060040603c09004020280300400008010140000c020000000003000020100100000050010080400c0002000008030200200000000040000a004000001700c0606406000030080200000000000080206c020040000c060000000804004080200400c01000030040701c030000400400004040000100c0100016010000180b0080300001018000000500c0500c0002c0300000008000300d0040100c09,
  0x2000050140201c02004070000f004000080001802028020140400004000000000101c00000000100100001
]

private def tags : Array ℕ := #[
  0x17c512e442000000e0450442f0001e0000000000000000000026c000740003c1e64800000002ac7f000e33e4400000000000000910012c16c00000002bc0021800284b122800000bb374dd3cc00168c2000b8290002e8751d01e2f83c480550dc28094474105a2bd2d04414000502340029c000001e1f81e244000500029d2e000643c4000b4b7331540004c00092040000000000000000c917cc40008600000,
  0x15a0f147000000017d0000000000000000000004467000432d400078be000000014f6dcef31049381186ac130501e1401e5a4272e800000260000000000291200e8000ec0000000001a00000026c00074003bc1d5b00007400000000000045400001080a0000000000000000000000003c1e3f800001804747303c10000003b4b8250110000000000000330885804c3b07c6f000000000016c00000c904c53,
  0x580058400000001900f000262e4000a00000083000144049500000000005852900000000e168014270100740000055000000008a000001982d000003b02d000004402a00000000002949400000290a20001d00000108000000000000178594883a63400000a46a4000957a0013c0501d000da0001e198c4244000002f000320cc0000000000140006e3f0592ac11564c7168232e414000007093d000000003b,
  0x740007400198002dc004611d11caf0017c000430c4000b400000000000000000000be14c000455b6c87017c9700000364a60000000000000000004913cb9000102d014000000740000013618450510b00037548000000000022000000008e1006800095000900002d624b100000000c90012f000530441e0003c10c421449c0008d0785108c00000000401d07800000000000000104128be4c0000005100000,
  0x2f81d00000354384ac001e43c0000f000e000000000b0674005247700000000d4000000006f0019d0f80011c6700068001c3000fe0007c000000001351013044002dc1d245ca26800000001806512c142a851410c9594ef00000148000c4003947e0512d03dbd0c0ef03c932f42d000640000f09c0000047000000519f0001d03c633240000045000bc0791815c000cc110441d07400000000c000044252d11b,
  0x244980f01d3bcb0168260745a001a7240130010117c1e08c891400003c0000013000132881e674425491003cc9050110017319cf53bc4b0000000014420000000029cac04c000441d380371ac101bc00265a5000000004b000fc00000000110010511c006acda22c000000000000001a249d38234000005100000001c4000004c8480005103c8e0e0253dc000a96e4d0701fc004197700038078676bc443bc4a,
  0x16800001b2000000dc000005732400128006c8160000034c2d04cc1000870cc47000da000002a800044006343e03cb709400000000a8000f016044e711c304ed1c56400000004a400000132dc1d29097104f10fc0000000000000000038c0065000001091880004c551bc00000000000f160002e86e2cc00000110005726c8322c25074200f0403901a000000000000033000ef0003b0001024414000e047400,
  0x6753e47400000316540f1f0261400012c111b43d11586050af3cc670a8e1000306c86f57c1e0f0912f0c2250fa000142dc1d079260000000000000000000004c69000002ac73548001d063500c10001e1145639400104d73bcaf3cc0058c00001820001107486000900000000000548000006300000000110000000000000000007100000074aa4e83e03ca45390e31c0000193108450755a654570b4e059824,
  0x1f00000000050c90444a4901d058004ec30000001080f001770010354d18188ef0440051d205b82600000460671542300000000a1448c9000d31d013619041603c074000007f094002184246048050470c011360000004838c3b001b3000bc2e05a4600f5fcd50f4003851d1e0c6548000505b078a72e0455a86f078250400f000104441d00017200eb460e43b14904c7a49cf222c631e41121c1435c0033562,
  0x1270000000000000452001d0000016d7500014074d0438ba0000000067050e10447946473000a500074198005bc3c1b800000110741d0001e6bc1100000000000f8e54b01107800000251d0ba4199903c671d8000000000000144750007a0440f5dc1d03c00000000000000000000003d800000005b800438003280000000001b603c002c400448001c00f650f20001d331153bc1403c000f0420000000000,
  0x44d71440f03c005b81a0000000000040000013529411000001bc114101d118001c459280b1168a703c4f0c1b819025000000e08000000154004cc00000102f9950000000000564000004a5580f2e445108001140023c002f800108fc1c400000b80001e0001f13c9a410000000000000000001d00000031000002984a0000000000078002dc002c400000000446907817178003b00000000000000000000000,
  0x980000000000db00076000002f0005dcba00000000005980f12534074f5000000000f0dc8f279800003200000000002f831000b80cc0018c00044e9000001b400000a70006f044000002b0b40000000000174ac0004cf7000001040024400524000006f050005606440d64434110f01e2dc2a1d1bc0f84500000535010880035c0010c260004a33c0000000000000000027c0000000000a73c5885ac001fc00,
  0x11814000650589103c000000003c0f0003a49c0038400000001144c2dc4f000000000010d8a168a210c1d19ceb0003100000244000002d2bccc16c00000000000071000000003bc0066400000a11a0003b05134891000623546100000001a20001d00000000000e0000400003cc50f1050b40011400000003241e000a10010b0001103c0003cbe00000000832700f04c000f0453e00000067210003c40000119,
  0x5d4001444f18c910006900000001b116800000bf00000378004887303c9b0000000064074006340026c42000850005100000000002240000000084004ec00000000000000000044000000f120000018d000001080023c000019d000600016e2ac00001c2000aa000002186f00014114001000000000000000440003c000f8000005a001125dc4a6d8000009a03cc200000000af0001f2100f39445,
  0x17a0007a260ac0003c0000000090000000001e3c4000c81343c0000000298146f014384471a57a369180000000000001a84f000168df5499019c4e414000b4230000015400000d515800404ba00074394000005a5249431d7f0009e000b700000000000010700000000000000000000000df0000004c0058813100d20001e04c0000000050c255c631a1121b4ed3398d050de2ec253740004c0000074,
  0x130000f0414e000c7000003c81148091444000ac0000000000e12dc5f000670000029c006f03a624140bcbe3cc49000000016e3585100000000000014d04c474484b18d9d000003c4003ec2a0000028d400004b00000001c7078282dc115908e1e800045af0b8004cc6f2f813250515d990050863f80f04d0300101304a4098000003703cc92dc006ac1000000000000001d2bc000007e13c000000000000,
  0x1b40004c7617cc240c0004c000000000000000000000f28400000700000000000000000000038c11000000cc26001c8000681141d0e4002bc0038d6d07800000143ac000000000000000370001d2bd04000003bc000000000000000000453b0bc0029ce12184200013050b269c143741e0008e000100743313c000445612800368132441000000000006340000000000742104c000ec0000067400001494bc67,
  0x11000000000f0000067c00000764208b0000000000000000000044400001be10830040001d086000e11ec00000005dc00130910019d0008d00033000000000000000000b100016078100004a3240000000000003a8003bc00000000005a2640000000074ef224110006c058490505a2741e078405d91309c0f0851d1297e0790b1304a0003d27c721641d44c0f4c0af051b00001d00112000820447e00000,
  0x3853f26d0304c1d00000000133b13204c00000000000000037000890001d00042000000500000000000000c800000000003429c1420d0e000e00000f07c7a00000000003ec000000000113098006440f46048120005ec900a800000000000012c7e0c0da3741e000001d58c044000a8000504804c22244000000003c32628b90441e1691404400000af2605b2204f128d900015000800001e2a84a000490006b,
  0x2985517c3c04c00000cc05013000b14480f000000002519c280000f0d00003ce9000002785611000000000004103c102843c4f8000bc111443e0019507c4200069518b14181004c45308af19cab3bc140941300000000d94d000000000dc4b00000000000000007414000ef000004a800044000442d128000408c3bca758800000a714d2619cc7000001d000488000002d0014e14d340f93304413000003c81f,
  0x16b0000000000000005f800330130011d2194104ca4055a50007d0000004d8c000001a0001580023c380b43c0445317c1d03c000000000000000c90000f000673fcf32dd2e000e52e4113000013c8b108000000000000409180500005000001700cc8b0741e118af274111010400000121b00006b0f0000015b0002f00000000001805b0001d00000000a7000aa00098000b42e81103c112dc9c2dc140001e,
  0x50e31e8004240036c0000118411520001e0011261c11000006040010800268431281e5844c1fc1405024000a73a80000011000110b5770781e568e7050ea11413118440dc48164000f8ed000ec66c4707c000980000000620000009b0f800050000007a000611a0451b46400000000000008d000105441404c4a36000000004bc000000000014000bb000002bc00114000000063c596bc112347258444,
  0x344001bc0033ca6078000005b34d034386f234cc0c00042c00000be6a011001ae348110000f00171000aa00000000000004a04000190ba4c400000000cc005787429070278000001042d6700000000000000000000000452a8bf000000004a000002712e0c0001040000013050e10000000000050005a51d000f90cc0021436334000000000000288740784b6e8000003a03cb7050002dc00000000000000000,
  0x3b0000000046119044110a800654000005a000000009307c3300000000003440000000040b20004a448000000000000000003651200000198c10007354d5000043000000005a000000000f22c101d41f000000003300095044000980003cb11307100021310275e8000b0001d400000000000000061000820000000000000da05400000ef469a559c000009c3bc11000ef0004f3a4140000000070058910507e,
  0x1259f17c001f0000000f5dc000003412c300b47700000000000d08e0780000000000000440029c00000a104c00000005243a00000001a51140011400000000000066c5100034000e90000014400000001041e3b40000027250003ac000c000000300000000000000000ec002b800000110005a000e3000002d0000000000000000b807c4453c00000000000f000001404500000000a3000001d00003c95,
  0x50662e43c3843c0dc14000144cc80044b9368614740005000000000000000000000000400f0b0b70001d090003184f0b45143000001a51a4cc0e822144005502d0003e050730000000000000ef0003400000468002384a1d041130001bc006c80008844050db0000028400000002e042098f700000000c4000c110cb1000000000004c9e088de03c960000f000760cc110008e000bf1900058400,
  0x60004b05213400311620f0145b800218a62700000000108130b400000ea18000001616cc0033c2a260c207d62000000003c04d4d145aa22c000000000000000002301e144000e16a000150004a09c80130110009a330000000000000000000012c00000000000003c320de03c14681bc09c00000c503c0000106000000000047cba280bf3688b0013500013000005cc000004600000000002e400318bc00000,
  0x13c001841303c2a000007140034800000000000061c00001b30000000000000000000016800000a700000000000000000000000000001303c001f8001007938c00000000000000000000001e800460b704426525b80000f03c560407a0c0002dc676300007c00044910c92b08c4b1bc00118236940f0ec0f0000f72c1e0005210000044313319904caf1209e044456812905010000aa0000f0000f0000050800,
  0xe80025d1c00000128640747a15930000002b4c90002e114000000036400000001cd47000000007908c000c40039c000000007977044000f0005dcf20786c2740003c00224000b4740e9113b000000884340004400274b163cba044441117105c003f8000007e0000004c67000004440000000051242e0002f8116b8e53dc7a0000f2e4100f0000001000000244000781d5043013c3c231c2164000019504400,
  0x4240029c590000f00000000002f03a0004c5dd620a05a00000000001f40008daf124000587900000000003fd2800000000ac075246c86f1c400710f12440007400000000001d4d88c000000000037c00000ec000000000000014000000000012cf50004a0000003c7d000000740f0012d0000000040000000003c00092000000580000000000a45e83c0789d000000bc00000000000034867000000001500000,
  0x1551d2fc4a6e4ad0400f1440f0dcb707400000004a8000511d0017e00074044cc094b04d0e314d61001bd000641bc13584000000000000074000012e000260000000000001c804c001a0001b46e0013023400000000001114da5000000453e0fc6361ca62d0b2090700011c00000000000000018423000000000000000000002f000000002e400000c758800234110c53d36833110520006b04c000000000044,
  0x41201645c000af24458000be0c400000110000000000000da000110e000000005709d05000000000000000000044b159016079110f07a000ed2dc0004c00630000c0000017d04c0000000000001a410000002e0b2000003bc0021c0036800000000015e000130441807cf11846404400000000013a1f800000130c01108c0007800050002e8150001410830000000000f07413120000b800000000003b00177,
  0x12b40411128000000026c00000500e097000004d410000000781d30400078001951200034000885993b2a8511e4410745b0416f548b017c00280374884b07c0010c0000000000b10009c0000050887480996753f548142bc000000000000000004f1af4f00000025000001981d000630000000000000000019f0500046400000000003e0001e3d8005b4bf0000026c0036c00000000442e000780d16e0506d,
  0x5bc8b63c00001491d0003080061400000f30441e00000000002440f08c9d54800000000000f000141f42a000000980061c000ed1505000044af0002500000164420000000000000000005b001121447b4550409800000000005a03c00000d51090f0014d088130000000013155262343f07800000001a447000aa0442e0740000000000000000000000000003f000040470000014c00000003d42d0004a09463,
  0x108380000000000000000d800000d3120000000000126000002b40f0b43e0000f10800000003bc00051040002d0780f0585a198334fc004a8000c8000019500038000b51296d10d280000063cad0018d1800017c000019000000410000000f000000005f114000000021c140f08d70c14078000000f05000120de000531c000001240bc9a040b1414005282326c002988b0b016000000bc9d0503410c1300000,
  0x54c002f80053c7a0c011000000000003c000401412c47044c708c4c000001304a330103c87b330140e0281f49103c6319000001032bc1603cb3000000004a114002f0b2000001b4860000000000000000004c03c00000000006d0000059da7000cc48089000002880000000078006340f2cc670005a24c0f194000000018cc7000000780000000000000000000000000000009c0000012d0b,
  0x1d000b91200004000001592b4000000000089000000412d000e863c00000710b40000037000112e4001041d36400464af3803c0b4000006700000000130501d38c1304c14000000001d000000000f330ab448804204304c150000000024121ac000b21600000106000000019000000045c010c1f041355441003d2c10882144140446b050213a8001847b04c42000000000000000050000004d0000000000,
  0x33400000000010333c1d000e50004b0012c5300000074600113100003c11395ab0f8000006752c110982d2bc0018c00210002b0be3303c1580014cb80006c6b000000001c82f0002a1cc300e80057c0023000000cc04000000b000000000140000004c00000000000032448000570001300000000610003200000000e500000000420012a000000006b000421605e0003c078a65b800000681680f2640000000,
  0x5d060440000001104400000c41981e000004b8006acef0000004c000008d00000128114b81446000000002f0112a987128be1d14d61c6d5a40000079078001e8e503c2e28011051493614f078000e80007c004913f000100000f0005f00000000000000017c00000002153e000100014000000000001293a04c0003c00000dd000003d811000002f84900167088003bc6600058330000001e15c000000031000,
  0x1a4ccdb0000007800000583a80000000244270000019421044000000000017044430013f00000230b30004300014000000002d31c002700036c00000000008a0007d3fc000000000099000002c177000000010e000117080000000000000001e67d5305010414af2dd7a0e8300008d000d20003e078003080000000098000500000013000003bc450000004cec238000dc1e00014000000b800605302e4ef,
  0x3c00040a008cb41ac66160142dc490011a0001e368001bc44000000000012065000bb000002a4c900000000001287a001362440000067000002dca72e0cc614b800000000000f1c1000000401700000200000904c124002bc3c00000001cd00000000795516255c852bc00000000b4004f4000840005874000100403b0006c0013b000772a800238000000000000000c203d6203d180003c6f00f2441e2f800,
  0x2dd3c16811000d1640001fc341b414230000001d0000040c1450870000492b44b03c4300152000000012003c0029c11050e43a85c0018c4ad614d8cf03cbb41c6c4cd61360ac0b4ca000000009b00000000000000f07c00000002780013400000834495f000990000041456084000000000103000aa000001e800000600000000000338001f800000000005f374a5144001bc002c40005c1e0d03e2840000000,
  0x1d8130540f6e0b3695010e814000003681419cba0f80000059000130cc534600018c740f00f23814000000012e0000f0b83331d1d1c0be1c4a12aca61885121ca600000160b20007e1e8000443b1bc000000004c0038c0000041108182bc005b80000014000000001152c0000187040113f0270000000000000000014b000000640003c00040e7000004e81d000000401404000050a7330c70003f1b11d000cd,
  0x74130f000104dd6300024c2600000634000781000000000ea0003212cad2c860234510dc1339000000001c4000012a0608d00023001cc0000f000420008e2ec136358d62c3a144b9128001144b000220017f00000000d9040b107559299450009d0007c0f9186f0000504512011001bd16800000e4118100002f000401d0000000012000000000006900000001110500000000330000dc1e0a84661d3e0f031,
  0x2ece12dc1d0506f41590240402dc2d6f54b4cc1e284c21ad1d2709113031380371112a46013074610cd476207428064050000011f6a8482dc4f03c6510c146d8d5000b80b4b30500017c141d00003c1022c60230002e800164003500000000000000000f000000750300000181302948c0444904c005244c04cef124000000000000050000000000025000ba000000000008000000550000000000000000016e,
  0x101903c368f13c8f20b4892001103c00044003284826c00000000007e00011000000dcc700072618001301d0000f04c0007800000000000007d5d00000000a003c0026c0004400000000000000000000003c4110000004c9b0011f7280022c55534003d4003bce50003a00061000005444046da703cdd17c00044150000063c002c55b4204a3603800000000102f400000000b4cc35c00000300ed2007916,
  0x29559115aa3e9915399d50c370c019604b7044000000008000158a22bce10f0000006f4f8000000022cef0a8740005320d99000c204ca7000324741d0005704c000003a000003f4002e0d8324001d8002e14d1c10c240bb00000000002380f000005dc000001404c63000004a8001680023d3c47414050141698a2c000078000000000000000000000029c00000000000003c4a394700680f000000008b1a411,
  0x785b0000f0004a329710003c38cdc2447411cad10c9104400074002f81100058129535886d00067000000000031c8f16c1e000000a000370003344404544000000f000000006b41e000004d9b670c0f0001d00000490aa001032801104ca505c000000032c9a00000001491e8490403c3bc10000430003a1b0720f10f0981e19c003c4252111b04400050000004c03c33168874a0946303c0c101,
  0x3c0000014000000f0000451b1c00003c215b40004cb2474cc0a0140000020c00000e1000912f4453adbe00084000480012a3a09d0847200000000da71800670111901e000af2944d000000001404c340bc001146763d1003c00000002f80000013474115dc0024d6a0000004dcc3f46d0004b044250009f07c383301e1d000078ef03c00000000016b110c714446001150018d000000740004c670000000000,
  0x714323f813000000001004055000000000000053168250b5954ac0004c00000003d400208b933000000770000000000000cc3940019c000000f000113cc002e4005b82e000372b0000012c040bf001b20000014c4f000000e851121b5000002441e00000000514440004049000892340000010000111a04f13c000004d040000946b00000001270003a03c250740000000000bb0000000084000005342309800,
  0x190d050800000002e10427400000001582d0009b000000002e0009100076000fb00062058444300000000198510f00004c2518c000440010cb80c000000da0d0001942d16ce01bd0105cff39c1e6c89915caa03c2600014120135f1c40b079148721680014c3c0011d00000330000006f0000004400244003bd8d0f0b90000033400000a23849a564001f84a09ca70000010877238003ec5a31d3a074f26f013,
  0x190000000003c002f00f614470401737c3321d6200074564b70004c0011104400000fa1182d0404b0b849348de6743e2503f000000006f1640016c000006f420000000f31813088250c400000002e8006203c000ef0000062826000b014400274002bcb61540024000000004642261c11078cd2ad710003b04524000130000f00000000006d03035c001552904c2a000000000072c004acbb0000007400,
  0x7453c002e40f0ec0f0000000000524ed001ad35c0000000000561a4000000000040000000780005c000000000043154a7195132404f21d50451363c869045bc4284d0580003d000400000000000000000037c0003c00000000000004c4500000524a20000004c00098643cc001800003c0026c7c00034044002f07400000000000009b0000003c000000000013000000000000000000731440000000,
  0x1308013c14000000000004c002384353400000000000022c21079b30000004d8d1884b044100f00f0e8133f4114f145001061316840c11074260441d07543140d10000018567000600000003c000004a000106f0000003703c00064005cc0007811000110e00f0b400001200f8b832c0f0440038c000500047c7307800144003bc005280033973240c24e400000382c0c20009c0e8000bc2371c00114003f800,
  0x50cc1b491168132b0142e0511d1010740000074000000001100000000000005a3680f000000002140830198ea0ac000013d0000035ca74697a0001d05010130c50bc000001d044700a81a190903040016c0003c5820c51000df03c00000e1000003cc000019a44c1141ca71141e3202e00000674001ec4a38c7f07cb21240004c0025caf000fe061ac3641f3500073000044002640000000130582d44b0ecbe,
  0x74004801400000000af000456280003c00000003cd1a00108001750000064000000af000000001100000000325d400078516842d0008903cd903c220dc377187409d12000230805b2d0bb16d4d350af4700000000380af331645bc2d0000f2e80003d380003a31c65604390000013000000c900048440eb3352b66c1464146464004f0e161172000000015c0000000000000002f84243c110502e0401d450d3,
  0x570110001063c000001d2dc00564d218000000100741d000ef00084078000f0595ac000000004450194300000f0016d000000000000000530b000014000d20000000000000000000063400000000bd870000003c0f000cc284be00011099c5378112818c3040056c0000000000003fc26000002e0000fc0000000000001e4c9074430f13f03c73158110002d1840f0c4670f19a2a80003c000007b16831,
  0x1100010348004a9b80006000094000f312c00000ba384732b00000000091332840000000000000b400114d90000f0000000000044000ec663481100000000000018c0015000010114104489d2bc002011c0c4001180004cb911459000004905f000112f83e5240029800000000000040c000b80000070454690000000011000002bc002fc2100000000002b000094b3098130000019c0004c1e11455,
  0xa0720a81e000ef298741e8326680000000001592a81300000434b3330641a0ff184163ec3c000914084a2881d16903108006fcf14a48d218bb000001c599000fd09c00461890fc0f04146564fc10c003a41d1cc2f0004a0bc74105645b8b114ca714ce368c6b1252a5b400468ed47c000783e4080f00000000001680f04c0f044dd1e8000401307912000000000000000000001d0c229800050000c0003bc00,
  0x110000014d0006f000004605a0000016c003f414000003581d0000000162114a7000732441300000000000002d04030000100b4000dc4c00000040000011332c0f190ca31cf805c000000000155000001000004cd20000004d875ac1308414590005dcaf000f900000110001142f0000000000000002fc230009561c0007cc75880000000338004f460001ae000ac041c2000110001104c0f1940015cbb00011,
  0x6f4002b83b6340000000050003f000000301641d00000000000448f3300019d4c0000000000384562c41403c3d3641d2f8002443f000130440018800000000415e04400350ef0018c2648e000000787105077000000786b275192443a00149694000009d2dc0026800000b80400008cb11c0ef19400168004b400000000000000104000000000000000000112f000000a71ac00600110013730800079c300025,
  0xf00f588000002600159084ef00000000e70000004c4b2f12d16400000e9470261607019c00000000001019c00000005dd1d0000000051000fb000000003f0003c000113c40004c0003d4c0780041011051873e400000003300000031410000002d000000503c1c07a0004a38c000f8920000000000000302bc0030c000000000000001593189c6f40f00061000451144863000244000b800000130000062400,
  0x512f411718cf000aa0ccb80000004c5a509b226c00000000001e4d400000c751c000502f4600000000000b8040000791b414cb0000004c62000002d0af03c1300000000001d49b0003c25000000000000010cb10440f3bc000008203ce3000000003a244001983b000de0f83b1145a0b0000007500000000001b86034c0004c130501404cf100000000000dc000000000000000000e0000902604c0000157,
  0x569c9000002144a00000000ba190b3000cc000136bc000005b000000000010d8d31cb111427000000dc001cc00304112dc3c0001d0003c0813b551561c4601902f1d07c3845a11d021d88e2ac271989e09800075402089a04110350000000005c0000000000001e4000000000000000000003e00102144000000012400000ef08c00000140b400654000442c07814050470780003c00000130bd3f0c0752bc10,
  0x1000067270e10000000000524000001e0018c2f8140000000186050b51d13c3a400050000780000000000000005b504000003229041068200000031c00000000780f26c00358004f50a00000050411249c0000067073044004b58d0000000000000001253c1b030000004f8000002e0540005000000004740000000000ef000970001e63c0000013000000000000000000001380000047000001543f00014,
  0x1646f0000003c00000000786100067000000000000016050cd00017000271b4000000000000000eb000000a0003c4430453b0004c0001435989000220006f0c8e407910410110001300074000af000000500039c89000002ec00000000011c0000004c000007a148fc0000007814000be4d8513383e000000000032118000584485a03c1d3cc310e86f328b251c00650000000016c002381e0543400000,
  0xa4000b9229715f8102200000030050ac1b02d10d49240000000000000000110000000000000000000000061000110011d000b10004c3ec141981e290f8000000d1bc34cdb00000001c722c000006004c00304310f8004d03709cb003c00040b2000115b10416913000002dc4a0000000000000000008600000000001ac00094100001e0001448d1d00091000915dcce00068044000000005000000000401e,
  0x295670bc0027026000130880005400368000016800091001ab00000000cc518e10ec000000011c00250530540005071000ef0000003c000000049d4d0000036800114ef0f111168be6343c04484144bf590152e1772500f00000160004bcef0bc250dc14334142c8003a8493f0690000000000001c3351c00500007889534110001d5c0be13cb700010050005b80004400000250000f0019d5787414885000cc,
  0x12e0004f2bc000000004000050140001604411044000004a61c00044315900000048168c20000000000000000000026c000001e4c457000e11007a1289d16c0000000050110007f000000000000000118001ad42000000011d00000000000007a000000005800000000003e45a0bcfa0016e36cef078422c0000f00000000000001bcda0886f0000004c00244112c800000000000000102000000000000000,
  0x44002e811000ff000742f8110002500000250001080003c431e8003d40033c0000013000ef08000044451800049011000b14f4000883b0c44a095362f8000f0100018400000000f83900004c000000000000000000000000000098e70001e12cfe0009f0000000014000662ecce6b091078101d4dd03d5c1d06d0004a000001200021800000af000000000009800000000000012c004cc00000000000000000,
  0x3c9bc000000000037c00000135dd080002f0007400000000b7000000745a14910000005707000067094001c1430011d000d538c3a270360000000000000143580033433000005217b2bc00000424a40013c380001f0002604caf0001300000474602900f3801d041b61a4410d0be044b9718133bd034d964001773ec115a090000a119c000004c0c1134742d238f770c6e05000000000ac136400000027,
  0xb4260440000133000a43bc0000000079491087a444000e5182dc650f02c0004f0011511ce3534be0b40000115000000011a698000000000000000000005f6cc0009400000000001e0000f000aa000000458b000af22ce10000009414000000008404c000000f000004a4491b4a60003a0000000000000001680000110144102f1222881d6bc0019c000000005027000001ac0000000524000005a05cd500000,
  0x78004641320c006c400200000006710c00120002001f1540012c000000018cc7168261c0a000000000000000013400000eb00000284281548e000000000004c730000000022508910f4131916703ce900184001590001e30413674500008e0003b29c4218470000422a41e1253d0f0bd2bc1400031051152241105161000000501108c0f5dc940018c114b204c003ac580f92e0017b29c0000000001b3,
  0xc0694000740f42c142216737d9d130130749f4a48f238980500f584002ec0f0001d0011c000005d4110516f2a83404d221c00003c004ec0011c9a194aa0984a0000007800429be00000000000001404ca1000bb00000000000005b13c0011c2705d493bc112c07a000000001e0000009c000001104cf3000100c451044f603c302452d0440f5a5250004304c0000177000aa22c000000063cc70000000000,
  0x2dc23108b210cbe2fc00000000004b0004a2dc110009f2180000000000af2b855000001dc0000146000005acde04000574f7468f80001100000001770d027000db068001100f17c003bc00000000000000071348140f0000b80008068240481a000000000001e12c56001450011c54413050be03ca3000300755f33013000b004d670002e0c49d190141d03f2e88c24c142302d00011050742f80f058913641d,
  0xec3c0440047c13044000ad3918c000000000049000000c00035c001c0902500000000000b40000010c002c80000000000af2f84b000005647a3304116c000007e3200003c0000000044000001d00000000000008700011000000000007400470c75640007c0005c480449104cf10a81e1c0110006d31c004313a5b80f0001d0a800189525640000000000640009e0006b09c000940f1c0871e8500981d0456e,
  0x2e000000000000019c0000000000563b034348000003d498e9128003a00011400000000517b0000000091094000015b0e00f089ab000003ac000b4b7000000e8323f8000009117c151209d0000003cef31c1503d7a19c0000000000591687100000278001201e168f2050f16103c0015c0009d00000000593599d30868168a96c108114a509000001080f000000130740000010410ba080b2248000444500100,
  0x248100003000074074414301e58c9330c1424518000203bc1104d0a001652380005c001140018c004d0112e0b10b4003308e1f400000002c400310003314003c000782f000001a0004f04c000002604c19c0007c00074002c40022c000001000000430dd000440f15c00000000bb0011000000000000000021886001150011a000001e832000112803300000000000001315467000a600168001550c0ef00014,
  0x1d00004000240003e8440402f050000a063000b300000000f9000ef46c000005a12474000000000030442000b4064ab000001b8f30005548800000671bc000f80f00148000000000004c510000000000288002e800000000000007c003240005000000002840f04522000004500000000410702bc000940f224001d17e0007400000000000007008d2d3bd6f250f9044000417b00131000000000021800000c1,
  0x2f858190e5245af0018c2c81307468000004fcbe2bc0f000000f1863943404c3a0000000000000000000066c0003c00000000000004c000d0000002d548003cc162119503d640016f001504640054841000bf041af05400001b223014000110000033067050000000000000620c20000f2248b4f0490000f0001e000005e87a0fd180b414110b82851b4100f3740011c1713120001650000f000000005a57811,
  0x1451b000003ac001f000000e1000143bc7a184000000000000000003785a0003c5880000000000002a8000000031d4f6a8513493c0500f040e1530415dc00000000000004d365840000051160002cc1323400000000000063c72320000008d0ec00000000ac5b5851f0bc0047d070bc110000026c00000002ec13000005b0b1000001a41d0000000027000950004b000514f00029c10098000005a,
  0x442307414001225dd4300017000000009e0006f1aceb03cf1001610500000030100b4140001f8110000013110000131e410120000000000014000c9000002dc000000f3d8ce00000000c4000ca1e848001003bcb9000491540000000000003b41d2906403c7c3fcb22941016800000f31d4370dc000000014400000160000032c000e8000440000000129a72bc0019c001bc370400000196078000b8111ec00,
  0xb4000400048cc2000004702d35c0f080af3bc0000000270001d01d0740023891050002857f11c0012800000e500000000001d05b5205905053550ba0000000000001bc0006370c1003cad0500000086000af0780019565694191bc2d000000000f62cb9001c63a8004d80f528c2114ef0546b0004500171000141d14b000606ad04634e14700008c56000510400005013408b90000000000001c30000000013,
  0x44000d0002fc774f4000753a32c6e611b503cc20ec110c400160000c83900000000000003c40cb1000ed710140000000000324000e8001693f1d0000400003c00000754c0eb0001e39c801644c3509b044b917c1e39000190110011300000000e503c14000000000004c000009a43000045b70019900000114000004a074402641e000b9624002f8000b4003fc0000134000000000020c000000000000,
  0x50d029da267400000000000000000268be49089078452c438494000000004000564ca218381a4004808b4fc000543e238a4448802e90e510000a9346b02d1e931000003bc0019c000001300000000004f84009c9c1680003c70000000009f001b000000000a1110002bc0000000000000000000000000485bc000bc000000000000000b71689b1a0a53bceb0b8004901d000005615f0007b054003bc0019c00,
  0x3f0e703c8419cef3c4000000004c0000000000000000000000000000443c00169000b1404000000000000000005ac0015c0000000000df0d0001b4b104c000004b001120a800000000000000000000002a9622e891198730508b43c8725d2e0786c03c00188000506e3d8710000029844274320005b168000c8484c11d2b01331c1e27c002c858000000f80000134060736646f000000000000000000f200000,
  0x5a03c0005023000100002b078100bcc40441d0002d51800050000008a000c91d014394110f80020c002f87358800044ef0003c000002156e29c732dd5856400050110018f3bd3d0d8c70006f3dc00078110000000000000001141e00000000c1050201488f2ac2a0f800000af131ab0bd0b0000000074000000000027c0011c0000176000001151d6353c00000000000000f000001816c00028000952dc11,
  0x3240000000680440006442000000140007a04c000000043400000000dc00000340016f0841300000280110013b08800000660cd92000db1a40003c004811210d70000a210043000c2000100000000000000c90017100070000250000000191000000016f03c001157e0580f3682a5980004590654532a4910840f3c8000018c03d64001920f800000480e8e10b411000000004f2dc6c000002c800430e10000f,
  0x4c11000a100000628000000010c00001c0218cc000002c0110ec1500064324000009b14400001521f800168003698a000003840003cd70011a675002001314c0000000000000000014d8d2992a000131043c00097164e400000324f1001a40000055800000000cc00325c00b4463680016c0f044130000000000001501200042c001f4000009100000218ac1641116413454a5108c61a5641c4ff0000000000,
  0x2e84c564b00f0573d8001a41e24db20744b274146dc83075140004a20000000000f000000003940000000060df0458c000e904d0c6dc110000f000be000000b51d144c700000000000001e00025000000000014c8003c00000e30011d24400000140000014c1412c00041520000039518074003a80000000078ba0547d000ba000260000000000268002180000000558003a8000000004c59000000000000000,
  0x440000000000098002dc1d001891b0003b45962400215af00013000003b4000000000000000000000f000000006616c001fcf3044b20000f2bd29000005f8000ccd80001d07842628cd0008b180000bc002009000000044000000003c5103c1e1450114400001464800f20c793cc00001492dc910004f00119180145940040c000000f00000000a9000414100004c000000000048000000005133400064d4,
  0x51344f8930781e000001e800000001a4bc0e17c5b81104d890fd6f04445424142e4a70e01d4f08f3311305814001892446f0002f000b700013000000412f0001713c004147304400000645a011000000013c0002603c000003c0007404153074005883e00038000000009a10c001e0a104c000008b0c99d264000010c444480e4000000003c3c0007c000000ec0000062000000748e000004e4000016533800,
  0x374b5000760f9b70003a000f16d0ef000000000000000044005848d1152f050005a8142ac33088140013f2f01e000d84800f0654d0000011400001190007f04c0035c002f400000003340000104000140003003c0044413055610000000014394381141e00000000002e8d2160130443c3bc003bc003281e000000440021c000449c1e800000e40889b0009a00000000000c800000000015a04c000000003c00,
  0x2b09103cd903c000780000000000145895f00000001022e00000000040740005f1b4a4000003c4be00085000230400013c000e89d04c5144c4a211c56f0000e400000500003700000410b70789a118a12bc00000112c90f1fc000000000000001290004252c1617c00000002905a0744800000138111c92f03c001ac360d0805dc2d0000024c00000130000f3b011464c71dc0f16410074000441e5849120000,
  0x14505c004d4004b40000051000783785e00021244a70b40023800000001e8930019d000640017f1e4000000000000120455500011cb80000000000000000001300000000b0330001800000103368000bc00000000007118c1d07800000003ec6d00000430af00000000000000005000000003640000000628bb3bc9100000000000780000000000002f4c16301015c1d5940003c000018c0006f28c0f20c00,
  0x271770000003c000004c0002d000000a8851f896460001384a2bc2600000000002dcf1144c3041842704b3bc43000430440058800050000f000444f4000000002642c0f000000001d2547363ccc2701000010000b449c6f03c864c400000000012203c460005f000004c13c0bc9a05000000220000004c3c19c670b80014446000000000000000120001d92033c000003323000000003e8001f0000b81300000,
  0x40100500000000000000006444caf000250449716c00050c10d967234640bc111442a4c0006184c000b403c11234570000f1c000000000000000070000000011c04400000002e4001a000000002bc25001065dd6d5b467338b1000a748c00000000000000070130870000000000000000000f3c4000000000070120001d0a12b01e1bc440000000000000000001d0000003c000006603c111652a00000,
  0x5d80015c673ac00000000e00f0005a000000006700000000001f4000400000000000000004f08800000a737d8a14c000007f244113c80042c140001e0b85f331c20009e074b207400000be044b73bc5b00000078450001400000000000011d2dc1465918274c1144491ac1d238141d000349200f0000012a0011800000000c90000003c000001400000000004d8cf04c00000bd0785a00000000002740000016,
  0x632a8100780061000000000000000000000001001e03c000001100000000000000000000088001cc11001bc6bd8700163000000000f19000000d103c0f000002600000000000000f800000000000000000000002e905000131e85a00000000002a40011400000000000019caa0d13b0000000000000271545004c680003804c2d000000540019015000004382d2984815c680f8ef0000000000000ef00000,
  0x4c0003c48000890002e0000012000000004300000000000000000000000000bb0740f30491000006f8002e000201670000000000000002ec00000000000000000190373184c0006417c001a01d160000009a6b1571b000100432900020cc326c151080014031040003040003c8003c0054c000010b000110011d000000004321800000113041d3bc00238de38c5200014244d625c000000f1a06526c3400000,
  0x220000000000000110002d0000022c1d0000000187040100001150c60000e40000016800000f4000ba0001300019000130003b00000000003bc00000000003e000140000013ce43842a04400000001bc3737022000550006f0506e2158d49053474b2044640502b03cab0002f000be000ef0001300093000006e0c00000000000000000001420c0000000000000504b19c633954a045540502e674aa72400,
  0x50114b0140000003c000800f2e0111c06951800000f84a4000f0003c40000000000000000007813114f9000c92a8004b81d0018f00104000004742621000000fa0f40000000000001800020c3e47c0f000004acbe000002c8e718c00410136bc005b4000b8000e4003844519d101d8004640000047000001205b04000000396c83d1985a0c84c051661bc003840000087000cc000000940000000,
  0x45502dc45050000400004c1403c000000000000000002c40028c00000260500000000044ed0740f27d8d0449c0744b0001e0505a000141294707c4b2ecb75500000000120003680f050000000f00013000004700058400108860005a244cd0455333066000000e0b22c8b831d110444a00000000002f927468102884224151044105504b4d0912a93d00000000b92f80024400000002384a000660741e00000,
  0x4cda1d0a90e559168953bc00078002c0ac1440004c882ac000002f37cdd0000003c586bcd200000000004000000010274001bc6b0001000000000003040f2c063250110000038c1008cf6284fd0458d3487a19811000000000f43c330000000000000004442200013390000940017c492783c0404f0b446000e933c0009cce00070128001900f14000000000443c000140b0bd2bc0000000000000009340400,
  0x451f1bc2103c00280cc2a40000000000004dc000bc0f2e4140441d184110a0250002b0789a14c331b4af3b0006699000000080430016117c10050000015b05992170a42c0001ec5a0440040000000002380003c001bd8a331cd00000000cd12c6614400000a600000331552bcaf00083000000616f2b8000503010c13000000c0000001d17800000005d063000000003a12414000110c01304c280000004000,
  0x781d04cb9000110003e000000001e2441d22ccc0000047400128000c000075a70000014c130016204400044ff1303f000302180f36dbd410143f15c0d000124000005b0000005c9a29c0f168000e00000013524000000071800231c20c400180a505c8e00104050130cc1d0b5414b9a50418c3bcb90dc4f16800000145854c000b11281e06000001462fc000001d21c4b000005d400000552fcf70009a4142b,
  0x190136540000000051180c8002b4212b0104fc4c2a8681fc5827822168cf050000640f0010c2f80041c8b0dc915d41d458001dc002c4ef0000003cc93f04700011000370500f000910000010800191151600000000000141b00004c000002803d0d0006f00000000000000037c693c8116f814470a73b4456f0243bd24000115b8695500000071000671d049000000000007936000000444c00041000b907430,
  0x741d04c003d8382e112398000000000000000000000009c001b53110cc400051000000000000000674000c8672e031000642dd7a508263c400460110000000000000310000029c000000000000000000440000000000000016200000001870005a000af0003600075044006c80007c00050260b985210e40b9220000037d3c2a8e9490000003c1103e000000740003cf6000002ec6d5916847014414112d413,
  0xaf0d0fd2701028400000000780018037310be1d84a108ff0dc911d00021452000000f0114404500000090536a0710400000000000fb084ba0508d050000000012000218142401344c270a800000140b4000002f000002d80040c004606740c001fc3c000102a8003904a00000168004055704c00000000007e000003a8580005a000cc0f984060000001d0000004c002e41104410000d23bd3f59d95,
  0xb1000e10006c04c00000003d06911400044002e911000700415e2bc3f000a926c104fc00000ac0000000000000002441800016000a0440000000f12087594f61a000108242608b0002703ca43c400218b407c11000b721c00074d7000000504033034330e41a4002340005c9c000000009b000005dce500011109203bc222c41142c1e4d85218d045608b000004e400410b0000fc000000002819c70094b3,
  0x8c322744a5b834000000005500112244000f00042c00001100b46758c1103c0016000000001f413094232ac13540002380000011001ba0002d08c006941e000bc0000000014000532e0142f00000064044000002d198632c4a9000b8050af508946bc72000a752c00154da07800000002e400000001200000000000000f0002e0c1000000600f0e4400000055c1d03c00000002dc00044b81d00021c0000000,
  0x34810000001280000000001472441313959508fa07468261bd2a83e2f8ac2ec000f13f00000044131a4300cc00000c6000001c400000b00000021d1d0b91b04000000006409804d3f29c1e080610f10304c000001e1bc000502a050390cc006c800078ab000002e02c00000000e41bc203bd0223860040430f80f0007f1249a2e56c000000000031051001af0f40000087238672440007815000000013c,
  0xc8606b014000bc000b1538000000047c160780017c000000000000118ef0006c000745501100000094521d51f000002e80011cb93bc0000000044001e8000008c428cc00000000000000009400000001f40000000000410781313db26d0c9044004f01004c000000012c7a0007a278002d000234580ecd92e4002dc1100000040e10004200000158001e40016c27105901bc0047d6a00000694490006531c00,
  0x368002b00000000000581683807400050ac0500025042000000cd110b51904000378185fc131f000001b220000000000000010400000000000000000000005480000000000000dc002180f6947e4c43a000000f000044510b48003c004082f000aa6c800000001d0001240007c110002d000f12e83700000109122bd072e865094000bc2d00000000005741d0e4005481d17cf300052000006300029c1365ca4,
  0x5e31c0011caf17c00180000000f240600001400000079bf0f800000ba050f36e40f000610b4000000034c00000000b410000000000f3302f0ec0010c1003c002e94d000000e4000012750caf2109509414000003b40024410000740593c05000708000dd084751f268144355d0881e12ca55308300000000bf0000f0f0b50c5680000013c4b04ca75585a0011c000110e0000c83a5b80014c00000e0,
  0x2703c002a414000360000000000340000c4000005707838000000000000000114001651a00061074513a813000000000000000000be585400007422c005505204d4f0bc4a000000000008c000007f144130000000000000c7044e30000003c00000000e94a3841e6301e1548309879044000e0ba0503c03c10000dd000b70000047411458c7098140016e2fc311d4321d0cc0000000000000ef11400,
  0x37c00144000007d1f8003c5c70005a000c64b400000136741e0000000039001202287d0f06f1b8da168493b4f503c002681d07c4a0000000000000000f04f00119074000000000000000000845a00026000000f000164bc000001e4000006700000160000001304c0000103415900e40f000004a4002dcef044140011111400000000009d45ca50000021800000b83a82d000000000000000000000004f00000,
  0x232ec271a5a65bcbc044c3050740003c25cf246000000003d088044000018f155b9168ef1bc5a0000013cec24400324fc04c0000014114e42ac910e05b0016f00000001186f00f04c000000000000154af00000000771a1a31044c00000000a70000007800338000c05800000000803491d0000055000124000cc14000f1000000000f0f0000440000000000be0000007400000003e4003e4421ac002c049,
  0x1740004a1dc0063400000000000004c001088b5ac0000000124001cc000003c000000000000000240002a87c0fc1426c1d05074000403bcb013c1608d3819c00000902dd1803c3c03cb70f41304ca60b4d32e80004400394004a0bf0000000041130000000003c113693500000000220000063011000451cc00098b7144000000007813218556c80f16400000003bc00140aa4f00000000001192e0000000f,
  0xb4000001e6f0000f1611605a1706f298512b0000002e00000000380509b330110007d1ec000e8715900019d7f1c426460a50002e180a71d800468140000019c230bc00548635b8132e0000000000013000b000000000000008f00118000fc4d431000000000f0d0bb0f823074ef000370003a10400108001280007c0016400000000000007517271122e400000e900000000004040031c3a128100f40027400,
  0x44992fcf200000000160f0001880004cb0050000000000068000f90e418000000cc6b11c00324000005a0000f04c0000000000000b44c03d1313c0003c002789d17dab000001289d2bc3c3cd8b2e0b629c9167c1d1cc8f3a8b303c141241114414000000513e000003bc1436400000000bd0b1a4c20006004c00000004bc9504d8d240001e4004a927000b76c814050000c86500000000000501100000,
  0x42000001cc110005a0001100000078671a0000009316c70210000004500000074001e51c148890007419c001800041400000b01c0600000000000408be18d8c3f06443cc9045b7330490419503d060501e0007404400000130006d0007e2f0dc0b42d2c52e00000520000000000000000670015213cfb59c0054014114b33f41033073168ca3300f4f0be00014000141103100069270001d070474001bc18,
  0x4c3e000231d0b13c80063c0000000074110007429cc1000aa0012907400000be0000000062180b50c14c61c140c8ef17caa000000a00003c003946f0009b5fc000002d70c0003c7f294894f874410000001358c67080101840018400000000017e000da0ec00000000012a480000502b00000230bb3c4006744c000000008e0c400000000000051c6d00000000300000010826544f4000140001e5057700000,
  0x330680003417d5d39c7c0785704c00000910d80000000078501304500000000000000000000078105487e00000324b81a0aa0001000000000004f40014c00000ad0015a5dc665f0b32d10b4908703c0f0012a3690f5f0f1000001ac43264000442207400165c40001d3fc000001100000001770441e0004b0000f04c451783c00137000001e400000001c0002e530310f21980f218a7068934484a59c0000122,
  0x7c0004db000089269012100020d5104c0038400000aa00000188c004cb8000830942d37400040455c0451e8001c0ef2bd46050000d12055058000002c9bd2b1822c400075343dc2103c51000100001411c00001c31d81d3a1c433caf25c00000bd3e46703d54000e30bc00000003c94204c1d054a42e000120a5050001bd5f1e80000000384000007a04c41000cc0008f000800000f25000000000007d00000,
  0x53800294002900004490040be0000013d89058af330480000013c3428c0f05000000000000057c1123810000252d800184203407404c000003947cb30b400000000001004c0000000231731689a000003d50e00059000000f000180cd00030130000001d000003605019c1e268143bcff0006d4401d3a8910c08f03c1f5481300189044000002f001830a000198144cc5118c0000000000000d11229c002bc00,
  0xa2000a6000bc4401e000000000000000000000006004c000954f4890219413000000000000131714500014900000474b73ec00000473319700000000fb0a0ad0d0ab07c005dc000003e1d00032800000001c0001280003cc10bcbe000fe03c3c218482b4f30741d00000494181d10e000ca000110012019c003340022c00308ec0000000000074000000000000000000c0000583403c000000000167,
  0x2840004000000ce000000003c4c40070c110012b000e80000000000158002e000000004800007400000430000000011000671b8e80005a000ff0c413000a70001449910044003bc4b000b81a4001c400001812c800465893793d2fc66050000006005010000000440019000000f30001f090000004a000c767411190002cc004804f2f83c07891464165052c1980029caf3782e43c3b25c2a040143f49b0501d,
  0x1bcbe0443c4a8a223cb20507417d5900000000000000013c00000006c000000000001010c0f000000000000048000000003b144673616f4b0613403f3c8000cc56449770758c2440000000000000a80f590b2000da050690001300000328aa0000000000000000c4422083e2b01518059000412bc914e4002c4003b0000000005c1a46c0f100af10875130000ec14045040000000000001c70500009c0012c00,
  0x40000000000000000172dc00144000000013dc20000005c150000000000000000008b0001d04c10000cb000ba4346703c0f38400079190744b000304307a28049001a516c0f05000000000003040d520cc1e6556b13c00114bc04c1d0000000011044000000029d0b1cc941c000040001bc9131400244004040004c000000058400000000000000166000420017e000000788606400000110bdbf04074,
  0x1141e2745f0799f000432dd8736894074ae07841075ad00000000003f800061950c00043c000006b000000bca72ac0f001080a00000118168004e01d03cb3001000000000000000000000000000078110c8002f4104d03c24189310b103c1d3e84f2fc001703c00000000000000004d2b00124000000001f000000003a1295e200110e11a37000001ab09c100001e000000000003c4400011000001981e27400,
  0x12800000003f93804c003301d0a17c1203942ccc03c11041300ac3c11400000752801e104001141e0780004ca7604111c8b70000000000000000e03717c411d0bf0458b19c000000000025000110bc6e4bd81000000001300000001990009b620004f0000003f000b9000002c40000011328004d000000000000000000000fc1a00f001040000004400001390007f058001841400087050524c0840441d,
  0xb40068c0022000074900f090558df5498c33c4b074d20546f060e51f8000005000000000b2000ad1281e2a8402e83c2e811584141294e08cbb000a34e85b1d80013000000af0f8b703c1d1b8aa32800144310e800000000001e1440004400000000004c5c80004c00000000000025499040982c44c09c1d00000000b32c45b00000000100000059c1d0000f000911fc001c4001543c00000324000000f00000,
  0x274c30010b0001e03d930007000000000003c40024400000ca0000007800001480000000000374000013a0b400464102cc00000000444111c80000700007e1aca22300f4c426044730c00f1bcab000000e44413c13141a103c001bcaf0009a0000000027050284152059c141901d32400000136f559001770441f694d91041347cb71616203ccc0000000000130a2244000ec0000000240a400074378900745b,
  0x44000000059186000000000f2c400000740bc251200052422000001697b0000000000000000006803cb743400000002e8b20000f104005bc1400000318bb360000000000000000000511200031000000000f0440005000118c428411610450941100033410a90006f0000015c000007500000044003a0140ed3e074000000000000000000007400000400000000000000000b0000002e0000753e001194e400,
  0x50112ac3d084a73ac001cc0f31103000005388b4d4bc164001c05a03c000001f03c5a5850e70413000000013d0004225800000001dc0f00000074af03c4c574bc6984f0dc00000594c80059c41424001d40000000128000000000000001b00019d1d00f08c00000671c05b0781d5dc1e3dc0f000003bc00000cc7200013c0f604441300f000a42e4000005a0788b0941617d4100000074cf000001bc0029cac,
  0x4fc330000f0012e6941e04023238db1d01029c1d140000018f0000013c20000ef69873000e1000b70000025c790b46b3bc1400013000000016e000160c0000000000080000000780011156000660e4cd000134f000000002accd044670403f03c502cc421fcba4816e5dc000000f000000000009800308950000000000114005d43c1c0ef000b814400000580004c00000000840001d56d5303c3e21c001cc3e,
  0x1241d404ce2fc00584005b00019800000660b8003a00005113364005cc000447c1f400284a40b40009c0f0e000050003800000000000130000f0000004c6d000fe38c11124162181331c7a37400000002f411000280000018c485fd1954991000000003a08c0000000000001253e00000000002600003c8b0782703c002c4d328c140010b100dd384110011000000000b2410000001100000000a410810180c7,
  0x502f000001c00029cb8001b60f89e04c99694100453a0b41108414050500442318c2403c00114745a01422c390b8002e8c40013b000f1000000001e0000000000000000b8a75a5773cd040f95c0e8130791d1309a0001d1fc000005f000000004a07400074001844256400000da2342d0017b00123000130008b3d400000000ec001bc610000000010000000007a05000115310000018c79250110000000000,
  0x1f169650000040cf21197a3bc1d0006f2340000000000000001e000901140000023044001686b104b4449813b448124002dd2a294865653f2887119c0046c0f00000000002600000000001770000000011654000e40029c28000002500005851000900013d2b82129086390b9000005bc3200000000001c4002fcb2000000000010c1400000050bf1e80f26c270000047c000013f000002dc00,
  0x3c0013c61044000e889140ed03c4513c10000440006700000000000518f0008000000000ec191960000041400000000740f000fc0c0cc0c0000457700000000002f8ef5715710c000600004000534721cc00000000014333430000000f0000f84a3b0301e8000000000011000cd0009142c9b00028000130454f0794918c42074132c011000000000000011000450003a0c4620780004000000000012200000,
  0x2a8004b0002bc000747054800000001247424000304000014d000000005600022304000007f00000044d60400063000000005782600086548b03300011c7f000ba0740f16c7c0000004400000dd3653b04ce523811044f5000c13303a3947c0006705000000b104c00000743bd2c439b155467084005088f3755900000078b204c7404d2c0e8fc0443e0403c00000000000000000000000000000000066,
  0x16834044001a45b0440000000000002fc5a0003c13000324005a418001cc1144a000a3001290000000000000000000000000000423ec96000cc000746b800000af00014000830e8006ac770003c2f44203c481147a0001d190d903c6d05025234c929c2639c4503cd9180d800000040553dca73bc6800000044ae0005a0010320c680e8112bcaf094004202f13c4a348bb1d400000000cc00000900001000000,
  0xbe00000000000000004c000007a078d404c00001520002b2647604c00001590b4c6614000007419c9b0001e04400000003a80000000000c20000000000001811c97c0002100019001192dc3e3d41e000e86dc0054c4558c7a4b815050000d03c634ff000a5130006f0a20446f2ec382fc4c000000000004d0f0750303c00000300003d11c0022c001c4000503c094d80c00000000084005840f358f62dd8c,
  0x3f0453bc0027c005a0000001d00000000510000000074000001080004c0f11c000bc003550b0d95f0000000000230c2114006300000000000002bc00000000dc0000024000636987a10c0004c6f108002680003c00548001440f001695f8002b92e6ccab1e82e63c0004022000003300008c1d044112d1bf0000003caf384002a8b55380f041990000013c00000ef2bc0f000e7000110005a098001f45a00090,
  0x29c00000e34107d46c002cc0000000000000c821000000010f1c4000006800000474000008e050000c17704c0000045000000000000000000000d070000330f0470005f2001300000000001d8745244e278000000041800041643bdbd30456050000002a0000000000454c40f8001bc3b04c370501d2c8674f000000620000036800000002c8e521c680018c074132440005000000000000000000000c10001d,
  0x5ccb00002d000660000057c00000000000000000110be00000001b60000000000000140000017c6211400305631c54e001180001e28800000003ec000000000000000000000017c00000fe00000001260e55904c761841d00000000000bc71000111d00000000050000011f0001d188000450f2440048000198b8000e900000464114d8cd34d8d0004500000168a6058bb158e6000140012a001592ddac00091,
  0x5a000720005b0000000014000e10001d1e047640002f8000000000000000ef4a000168000007d00000000000505100000001500501f0000008810000b40000003c1e03c00000f20518c26448160603602707c0020ca02dd7f078b0460480001e04c0000000640000789f0019d0000000000000005444304c002bc000d0e4000a2000000000000069000b0000000b43c0019100000000000017f0d0cb00000,
  0x13c000003c000eb4f8002cc00050000000058c000000032c7403cc65a0483081010cea1c8a1000002a87321cb900000044000004c074000004104c006fc14000002e4005940000000000000004504c0012c000000019400000de0011d000c7588a763410094000b00f0842a1942a040112381e0e93c1901d00045044003343c1440013c00078130442d00094000b2000e5394a404c300003c000000007a29c00,
  0x1203c6ac6737886000140000f00000050000b50f00187000b10000000000000ab095a107437338ae0005b2f4132186f04491000000c01d3bc0000000000000012d03ca4040000780f2c4000000f0bc001c000000ba3b5a2338b1000002bc1f000000005b000000010011c00000682104b0008b11c000016c000006207d2b800000000740000000000102bc00640004880046c000000000000148470002e03c00,
  0xf011074630001e1a45f0742a184671c80000000000b903d120012a03dab3e40000000000c15d0101cc000a84c2340000000000860004c0b8f60000004c504ec0031cef000110940004cbb4b038078344d013344c10d0ad0742d0c8380a0743bcaf0f0ba3f800001a60001d1a0c11d14f2d8ae4f4cb000003d85928ce12bc1310cb1078002b80007c141c81400000104cc03c13000002ac00430741e80007440,
  0x148000000019c000007a6d84403c00000af000000002619c51000640004200000088e503d7300073000240013b000c7000b90005a26c0007811000000b4875b81e000001e46b4e8000500034800000005ac911d8a758889000000015907c000ec0004ca7000004917a2e0892e000000003082f0009e13000000004c8404a414044511680000199000006002d0000f5a02007400045a62381300090,
  0x11400490004f400000004c05f3c5200588d5b0265407a4a4b807800434000000000066245202100047400000570001400048000000f0600013e00000000002e800000000003c000440000000000088002d00f00011050000001e000132e822060281946d36827058455b8110441411d193a0ba380001d41000084000006f000075af0007300045001200007a4e8c7000006c0000000003da51ac00,
  0x5d0a5098510014b00000000000000003c00000931bd735b8002403b00000440fe3cc9d000000b85a400ac0780000196001030445b000640000000000210000003f000750011b0000031c0000000524000a8141bc0f5e8000e8c71f0a10595e144e73842f6f45e4dc562dc1303c114f01319cde001190014e04c2d0cce31c8300501e168304c9ab00011355072b00023c13694990012070850000000000008d0b,
  0x4c712f49761cff000000010e34800000000005f0455a61c1e5247500000000c2000000740000000460001540009800000435a40000069380435a000188002dc912dc0f0016d15c001112e2bc001fcba0001464033120000e8000b5c86a446584a7600141f94310c1e04c9c0c400120000000000000000002f9040cc006354712cba04c71000002901409061094550001d114003bc0003c0f0401e0f01113074,
  0x1986e04400000be0e0331f8ab000005ec003f4b2044c90f891180910dc7f0402d3301012c0044c0072400420ec051200a8d0124114606c3fc140004219c9b00000000000f000094435dc00394d80bc0004c0052400000b7210003b08219d1f244aa5f8af69c13524005f8000003a194000500019c000001104c5104c590b40021800244ec078450c00000000000005b8230008b3dc7e3043c040112c42d3accc,
  0xaa1bcbd0456e000580010c000000009103ccb051870000029c00000140f93c0b4c15d44a001540001f000cc584000002c4100004467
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
       10*t.1^2*t.2.1 ≤ 56121610 ∧ t.2.2 ≤ 1733289)) = true := by decide +kernel

/-- The numeric family bounds remain part of the extracted witness, including
when the masked input is composite. -/
theorem bounded_parameters {p : ℕ} (hn : p ≠ 1) (hg : good p = true) :
    ∃ a d f : ℕ, 0<a ∧ 0<d ∧ 0<f ∧ f ∣ 5*a^2*d+1 ∧ 5*a*d ∣ p+f ∧
      10*a^2*d ≤ 56121610 ∧ f ≤ 1733289 := by
  have h : p = 1 ∨ families.any (fits p) = true := by
    simpa only [good, Bool.or_eq_true, decide_eq_true_eq] using hg
  obtain ⟨⟨a,d,f⟩,mem,hit⟩ := List.any_eq_true.mp (h.resolve_left hn)
  have hv := List.all_eq_true.mp bounded_families (a,d,f) mem
  change decide (0<a ∧ 0<d ∧ 0<f ∧ f ∣ 5*a^2*d+1 ∧
    10*a^2*d ≤ 56121610 ∧ f ≤ 1733289) = true at hv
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

theorem bank_size : widthBank.length=462 := by decide +kernel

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
