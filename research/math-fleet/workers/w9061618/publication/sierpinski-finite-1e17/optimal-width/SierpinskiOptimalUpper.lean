import Mathlib.Tactic

/-! A width-optimal 494-family cover on all masked nonunits up to 10^17.
The bit-sieve and prefix soundness are taken from the individually accepted
stock source, Git blob 4ad8376080b3ef3fe8676209c38dd35a551238f7.
This certificate uses a smaller family bank and a rebuilt residual assignment. -/

namespace SierpinskiOptimalResidueFamilies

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

def families3850 : List Family := [(5,1,14),(5,1,9),(49,1,174),(49,1,69),(15,5,29),(15,5,194),(25,2,19),(25,2,329),(44,2,19),(49,11,34),(1,110,19),(44,2,1019),(1,110,29),(110,1,129),(325,1,4094),(110,1,469),(325,1,129),(50,6,419),(50,6,179),(49,11,3884)]

def mask3850 : Nat := 0x2850108409080a14802102421204200942808481080050a00108101004210042048424084010050101001080a14042102420284000840108481080210a021004210142800400484010a40108121090010048140424084202840008409000a14002100421204200942808401084050a021081210142800420404240040128501080210802100401024002052008409084810802502021204210142808420084050a4010810100021004a140424084200050100409080a14802102021204000940008481084050a021080210142900420484200840128101090010808140421004202842008409004810000108021204210142808400484050a4010812109021004a140424004002850108409080210800102401204200842808480084050202100121014210042008424084010850108021080a14042002420005200040908481080250a021204010140000420484050a4010802101021004a140420084202850108409080814002102421204200942800401004010802108121010290040048404084012850109021080a14042100420285200840908001080050a00120421004280842048405024010010109021004a100424084002850108401080a14802102421004200140808481084050a02108001014010042048424084000840101021

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
theorem checked3850 : valid 3850 mask3850 families3850 = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
theorem count3850 : ((List.range 3850).filter (fun r => !mask3850.testBit r)).length = 3198 := by decide +kernel

def families1936 : List Family := [(44,2,19),(32,2,539),(32,2,19),(44,2,1019),(11,33,134),(11,33,149),(88,2,299),(88,2,259),(121,1,294),(121,1,249),(11,22,29),(11,22,459),(121,6,299),(121,6,1469)]

def mask1936 : Nat := 0xd55f3f57fb5d1f57f55fff55ff5fd75ffd1ff75d7e4fd55b7f57ff5d5f47fd5fcf55fe5f475ffd5ff75d7f5fd55f7f47ff5d5f13fd5eff55ff5fd75bfd5ff35d7f1fd15f7f57ff5d5f57fd5fff51ff5fd74cfd5fb75d7f5fd55e7f57fc5d5f47f45fff55ff5fd75ffd5ff75c7f5fd55b3f57ef5d5f57fd5fbf55ff1fd75bfd1ff7557f5fd55f7f57ff5d1f57fd5ecf55fb5fd75ffd5fe75d7f4fd55e7f47ff5d5f57fd5fff55ff5fc75ffd5fb35d7e5fd55f7f57fb5d5f53fd5fbf51ff5f575ffd5ff75d7f5fd15f7f57ec5d5f17fd5fff55fe5fd75cfd5fe7547f5fd55f7f57ff5d5f57fc5fff55fb1fd74ffd5ff75d7f1f

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
theorem checked1936 : valid 1936 mask1936 families1936 = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
theorem count1936 : ((List.range 1936).filter (fun r => !mask1936.testBit r)).length = 516 := by decide +kernel

def families3875 : List Family := [(5,1,14),(5,1,9),(15,5,29),(15,5,194),(25,2,19),(25,2,329),(31,15,974),(31,15,74),(325,1,4094),(125,1,449),(325,1,129),(125,1,174),(50,6,419),(50,6,179),(310,1,16569),(75,15,854)]

def mask3875 : Nat := 0x425024010852109429004a1480250a4212812108429080a1484250a400285210940908421484250a421205200942908480084210a4212852109429004a048425024210812109429084a1480250a4212810108429084a1404250a401285210940908421480250a4212852009429084a0484210a4212852101429004a148405024210852109429084a1480240a4212812108021084a1484250a40128521094090842148425024212852009429084a0484210a0212852109428004a148425024210852109429004a1480250a4012812108429084a1484250a400285210940908021484250a421285200942908480484210a4212042109429004a148425024210812109429084a0480250a4212812108429084a1404250a401285010940908421484250a4212852009429084a0480210a4212852109429004a148405024210852101429084a1480250a4212812108029084a1484240840128521094090842148425024212852009409084a0484210a4212852109428004a148425020210852109429084a1480250a4012812108429004a1484250a401285210940908021484250a4202852009429084a0484210a42120521094290048108425024210852109429084a0480250a4212812108429084a1484250a401285010940908421404250a4212852009429

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
theorem checked3875 : valid 3875 mask3875 families3875 = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
theorem count3875 : ((List.range 3875).filter (fun r => !mask3875.testBit r)).length = 2934 := by decide +kernel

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

end SierpinskiOptimalResidueFamilies

namespace SierpinskiOptimalBitmap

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

end SierpinskiOptimalBitmap

namespace SierpinskiOptimalBitmap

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

end SierpinskiOptimalBitmap



namespace SierpinskiOptimalFiniteRange

private def families : List (ℕ × ℕ × ℕ) :=
  [(5,1,14),(5,1,9),(49,1,174),(49,1,69),(44,2,19),(44,2,1019),(15,5,29),(50,6,179),(25,2,19),(325,1,4094),(15,5,194),(325,1,129),(50,6,419),(25,2,329),(184,2,19),(88,2,299),(77,23,34),(88,2,259),(184,2,17819),(31,15,974),(31,15,74),(92,19,1299),(49,11,34),(253,2,33689),(253,2,19),(49,11,3884),(32,2,19),(32,2,539),(370,1,2749),(370,1,249),(75,15,854),(75,15,494),(59,10,699),(59,10,249),(125,1,174),(125,1,449),(950,1,12229),(35,19,104),(35,19,1119),(95,1,69),(95,10,619),(95,1,654),(53,5,949),(950,1,369),(53,5,74),(3,667,224),(3,667,134),(201,5,13649),(335,2,2249),(201,10,449),(67,30,749),(201,5,74),(95,10,729),(335,2,499),(201,10,4499),(725,2,8099),(95,5,74),(121,6,299),(121,6,1469),(95,5,3049),(725,2,649),(551,1,94),(8,73,39),(319,2,3929),(11,33,149),(1702,1,229),(1,110,29),(1335,1,974),(1335,1,9149),(415,1,174),(415,1,4949),(11,33,134),(46,31,109),(341,1,5334),(319,2,259),(1702,1,63249),(4,473,79),(110,1,129),(110,1,469),(426,5,30449),(426,5,149),(1,110,19),(86,19,4419),(1185,1,749),(415,1,49),(713,1,134),(713,1,18969),(19,43,144),(1185,1,9374),(124,2,179),(8,73,599),(124,2,859),(415,1,17574),(16,67,2199),(517,1,24749),(1015,1,74654),(517,1,54),(121,1,294),(485,1,574),(217,7,48474),(341,1,109),(97,5,349),(23,23,454),(11,22,29),(121,1,249),(27,67,2744),(485,1,2049),(107,10,2299),(113,10,6449),(1431,1,76409),(11,165,1349),(19,43,539),(107,15,1274),(131,1,9),(1,262,19),(1015,1,69),(116,11,3719),(107,10,249),(645,2,9929),(1,519,59),(59,23,34),(27,67,89),(814,1,189),(86,19,159),(645,2,419),(1406,1,69),(11,22,459),(44,47,5759),(11,41,314),(565,1,49),(1,137,14),(5,127,49),(19,43,294),(4,214,439),(139,1,1789),(149,1,7929),(97,5,674),(46,31,3009),(411,1,854),(113,10,99),(1058,2,19),(1,151,4),(3,131,44),(1,394,9),(3,274,209),(1130,1,42849),(107,15,674),(131,1,1589),(212,10,99),(181,1,2374),(139,2,19),(137,6,3779),(845,1,1169),(32,58,3759),(131,1,6129),(149,1,12334),(302,1,6609),(1,501,14),(298,2,19),(845,1,3054),(7,131,34),(7,163,384),(298,6,2339),(1,131,164),(139,1,54),(278,2,13099),(814,1,17529),(16,118,759),(2114,1,1889),(55,41,2074),(1146,2,16859),(163,1,9489),(537,1,2534),(137,6,149),(149,7,22854),(259,7,69054),(11,165,74),(6,334,1019),(35,43,944),(2150,1,2229),(149,1,9),(1,151,14),(1,151,84),(157,1,369),(1,519,44),(2,466,39),(496,2,139),(6,227,29),(1,1558,49),(278,6,2579),(1875,1,117974),(13,179,584),(131,1,54),(131,1,14),(1,179,224),(302,1,69),(319,1,414),(179,2,49),(35,43,279),(149,14,3709),(1146,2,779),(167,1,549),(173,1,3054),(181,1,69),(241,1,174),(1,277,14),(341,1,254),(19,43,84),(3,274,59),(514,2,59),(7,163,104),(640,2,13699),(131,1,9534),(173,1,509),(1,197,29),(1,211,44),(211,1,24734),(1,223,9),(233,1,19389),(2,151,159),(193,2,419),(211,2,1489),(4,157,79),(1,1918,69),(131,1,189),(139,1,9),(1,151,9),(157,1,9),(167,1,9),(1,223,4),(1,239,299),(319,1,1229),(341,1,2289),(179,2,6539),(382,1,9),(3,131,134),(1,458,79),(23,23,134),(283,2,4739),(5,127,324),(386,2,78419),(779,1,189),(1169,1,174),(633,2,12179),(251,7,34),(94,19,1529),(13,149,649),(47,43,924),(2021,1,3654),(157,1,13694),(173,1,10689),(193,1,3449),(1,211,24),(298,1,89),(193,2,889),(394,1,11249),(502,1,609),(127,5,5449),(386,2,19),(807,1,149),(19,43,924),(879,1,133214),(1,1038,179),(61,19,429),(8,151,1239),(278,6,899),(241,7,6474),(913,2,12649),(939,2,299),(1,167,209),(1,197,34),(313,1,34989),(199,2,2849),(422,1,8169),(1,451,24),(509,1,9),(278,2,59),(317,2,19),(1,898,499),(6,157,59),(538,2,152339),(1346,1,7749),(1403,1,149),(1767,1,21269),(10,177,269),(1,1897,279),(44,47,79),(353,6,2309),(167,1,254),(1,179,4),(193,1,20694),(1,277,99),(1,277,154),(1,307,64),(1,307,384),(401,1,54),(2,233,79),(1,499,104),(526,1,20049),(269,2,1169),(1,669,239),(671,1,41689),(337,2,59),(723,1,14),(734,1,29),(489,2,59),(569,2,4699),(2,626,19),(1,1297,69),(703,2,9169),(11,139,384),(298,6,1139),(1965,1,7574),(2114,1,11829),(1111,2,409),(53,43,4194),(173,1,14),(1,179,64),(1,179,14),(1,191,239),(191,1,14),(281,1,2269),(310,1,16569),(1,313,174),(2,193,39),(1,419,4),(431,1,849),(2,233,59),(491,1,3609),(257,2,299),(1,523,654),(542,1,50649),(2,307,89),(779,1,349),(3,263,44),(11,73,1299),(6,157,479),(157,6,25499),(193,5,2074),(1,1038,29),(1059,1,400529),(1121,1,1854),(1151,1,174),(1191,1,13934),(6,277,119),(1705,1,58374),(1,1795,374),(32,58,79),(16,118,199),(1,139,4),(1,139,174),(139,1,10734),(1,151,54),(1,167,4),(239,1,2214),(241,1,29),(1,262,69),(1,263,4),(281,1,29),(298,1,4989),(1,311,389),(313,1,214),(1,331,184),(331,1,39129),(346,1,66509),(191,2,89),(454,1,114509),(1,466,9),(1,467,4),(467,1,14),(471,1,14),(1,487,4),(1,501,179),(502,1,43449),(1,543,194),(53,11,34),(1,683,14),(687,1,1334),(1,727,909),(743,1,31014),(786,1,329),(786,1,9389),(2,398,19),(1,809,289),(409,2,34139),(1,934,519),(193,5,449),(6,173,209),(1129,1,14),(1214,1,829),(640,2,299),(1346,1,49),(1346,1,47929),(5,277,199),(2,709,29),(31,47,404),(1471,1,1202134),(1561,1,69),(1642,1,9),(843,2,59),(1866,1,7349),(1875,1,149),(1,1891,394),(1931,1,81414),(1954,1,147989),(1059,2,6449),(113,19,864),(1,2181,779),(2187,1,134),(2273,1,854),(7,337,139),(1,137,49),(1,167,19),(173,1,49),(1,193,14),(193,1,9),(211,1,9),(223,1,174),(1,227,4),(227,1,69),(227,1,3734),(257,1,14),(269,1,94),(269,1,3849),(271,1,14),(271,1,26229),(277,1,129),(313,1,14),(317,1,35889),(347,1,54),(347,1,11149),(347,1,66894),(1,358,9),(1,358,199),(359,1,1374),(73,5,4594),(1,367,9),(373,1,9),(373,1,77294),(1,382,39),(191,2,4099),(1,383,479),(394,1,69),(397,1,27174),(409,1,9),(422,1,109),(1,431,154),(431,1,1094),(1,439,244),(454,1,129),(457,1,15134),(1,502,279),(502,1,29),(503,1,14214),(5,107,19),(1,547,144),(562,1,32229),(1,571,84),(571,1,54),(293,2,409),(597,1,14),(1,647,4),(647,1,29),(1,661,19),(661,1,242734),(706,1,2169),(1,727,404),(733,1,8694),(1,739,24),(1,751,939),(761,1,59094),(773,1,6654),(821,1,609),(821,1,5534),(849,1,14189),(1,955,24),(482,2,179),(967,1,654),(1,971,1214),(526,2,19),(1111,1,32654),(61,19,3399),(1202,1,49),(1279,1,9149),(1283,1,14),(1297,1,62769),(43,31,419),(1346,1,4509),(79,19,579),(1,1523,34),(1646,1,669),(1,1897,34),(1096,2,46379),(2369,1,209409)]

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

private theorem sub3850 : SierpinskiOptimalResidueFamilies.families3850.all (fun t => decide (t ∈ families)) = true := by
  set_option maxRecDepth 20000 in decide +kernel

private theorem sub1936 : SierpinskiOptimalResidueFamilies.families1936.all (fun t => decide (t ∈ families)) = true := by
  set_option maxRecDepth 20000 in decide +kernel

private theorem sub3875 : SierpinskiOptimalResidueFamilies.families3875.all (fun t => decide (t ∈ families)) = true := by
  set_option maxRecDepth 20000 in decide +kernel

private theorem true_of_mask_zero {k Q M : ℕ} {ts : List SierpinskiOptimalResidueFamilies.Family} (hq : 0<Q)
    (valid : SierpinskiOptimalResidueFamilies.valid Q M ts = true)
    (subset : ts.all (fun t => decide (t ∈ families)) = true) (zero : M.testBit (k%Q) = false) :
    good (278460*k+1) = true := by
  obtain ⟨t,hm,_,_,_,_,hf⟩ := SierpinskiOptimalResidueFamilies.lift hq valid zero
  have full : t ∈ families := of_decide_eq_true (List.all_eq_true.mp subset t hm)
  change (decide (278460*k+1 = 1) || families.any (fits (278460*k+1))) = true
  apply Bool.or_eq_true_iff.mpr
  apply Or.inr
  exact List.any_eq_true.mpr ⟨t,full,decide_eq_true_eq.mpr hf⟩

theorem alive_of_failure (k : ℕ) (bad : good (278460*k+1) ≠ true) : SierpinskiOptimalResidueFamilies.survives k = true := by
  have yes {b : Bool} (h : b ≠ false) : b = true := by cases b <;> simp_all
  have h0 : SierpinskiOptimalResidueFamilies.mask3850.testBit (k%3850) = true :=
    yes (fun z => bad (true_of_mask_zero (by decide : 0<3850) SierpinskiOptimalResidueFamilies.checked3850 sub3850 z))
  have h1 : SierpinskiOptimalResidueFamilies.mask1936.testBit (k%1936) = true :=
    yes (fun z => bad (true_of_mask_zero (by decide : 0<1936) SierpinskiOptimalResidueFamilies.checked1936 sub1936 z))
  have h2 : SierpinskiOptimalResidueFamilies.mask3875.testBit (k%3875) = true :=
    yes (fun z => bad (true_of_mask_zero (by decide : 0<3875) SierpinskiOptimalResidueFamilies.checked3875 sub3875 z))
  simp [SierpinskiOptimalResidueFamilies.survives,h0,h1,h2]
end SierpinskiOptimalFiniteRange
namespace SierpinskiOptimalBitmap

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

end SierpinskiOptimalBitmap

namespace SierpinskiOptimalBitmap

private def screen3850 : BasisPattern := ⟨3850,SierpinskiOptimalResidueFamilies.mask3850,151,
  (10440103880185943046544594580312890046264657546318385101086208982676948897880389824987983228541769706507601554837257431797743246145931523772611819355566832476538492709258877783545740202864138098697071127740218289878347709737185406405520966644400981314225907870876619292324372859007071099034747220700968819613269589212669801279705050214225364691165787062462596000782682974162767076856446180549150269880263601908138600544910166675054753206939434846810140833976453820069429613868080170182539508640493545259340332323501988057540656894553777467543456613265098628618413782108928929143666774612227824511014772792751603410479482442636880645552724338453816447859377445685959143419910812863928150786657379077529048158142678752269721251302420491139575785082576167544267986010445435669670601988842407257028556388420315769266987592884477776197999302187521220215707425502198610412601791577375031538725329143206124439510176243509402083632169378870847612556743647124947761680303010925668746971177593060756366431127655589791255734781377115552759340452258776715637092601392122311864889634583571426796702422865892183949065963797122389824058257334715608231461980232431294219273 * ((2^15400-1) / (2^3850-1))) % 2^15114⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 50000000 in
private theorem screenValid3850 : basisValid 32151401 width screen3850 = true := by decide +kernel

private def screen1936 : BasisPattern := ⟨1936,SierpinskiOptimalResidueFamilies.mask1936,1625,
  (2285325155171654306883557053173448936328267684623598678309461933889859608248810845006755584315198149312239748012505807330425722391637032342872910052297012791598559088888627936196183134605870671791017660763082481166386626273673335261828517919228689379731024768094384040913087174408376339567017756641759232420786922107945755413191079700634569440549644328669401157524933401760983465155977643382299354076095910161190697738299667147833745390594984587270024549015199321183225301652361431594429362341133118342974753192354282905377826502884097261384657110037140336592682692316540296589433215 * ((2^13552-1) / (2^1936-1))) % 2^13200⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 50000000 in
private theorem screenValid1936 : basisValid 32151401 width screen1936 = true := by decide +kernel

private def screen3875 : BasisPattern := ⟨3875,SierpinskiOptimalResidueFamilies.mask3875,2851,
  0x2852101409084a1484050a4210852009429084a0484240a4212852108029004a1484250242128521094090842148025024212812109429084a1484210a0012852109408084a1484250a4210852009429004a0484250a4012852108429004a10842502420285210942908021480250a421281210942908481484210a4012052109409084a1484250a4210812009429084a0484250a4212852108429004a14042502421285010942908421480250a4212812009429084a1480210a4012852109401084a1484050a4210852001429084a0484250a4212852108029004a1484240242128521094290842148025024212812109409084a1484210a4012852109408084a1484250a0210852009429084a0484250a4012852108429004a14842502421284210942908021480250a4202812109429084a1484210a401205210940908481484250a4210852009429084a0484250a4212812108429004a14842502421285010942908421400250a4212812109429084a1480210a4012852009409084a148425084210852001429084a0484050a4212852108429004a14842402421285210902908421480250a4212812109409084a148421024012852109409084a1484250a0210852009428084a0484250a4212852108429004a14842502401285210942908421080250a4202812109429080a1484210a401285210940908481484250a4210052009429084a0484250a4212812108429004a04842502421285210942908421400250a4212810109429084a1484210a4012852009409084a1480250a4210852009421084a0484050a4212852100429004a14842502421285210902908421480240a4212812109429084a148421024012852109409084a1484250a4210852009428084a0484250a0212852108429004a14842502401285210942900421480250a4212802109429080a1484210a4002852109409084a1484250a421005200942908480484250a4212852108429004a04842502421281210942908421480250a4212810109429084a1404210a4012852109409084a1480250a4210852009429084a048425084212852100429004a14840502421285210942908421480240a4212812109029084a1484210a4012852109409084a148425024210852009429084a0484250a0212852108428004a14842502421285210942900421480250a4012812109429084a1084210a4002852109409080a1484250a421085200942908480484250a4212052108429004a14842502421281210942908420480250a4212812109429084a1404210a4012850109409084a1484250a4210852009429084a0480250a4212852108421004a14840502421285210142908421480250a4212812109029084a1484200a4012852109409084a148425024210852009409084a0484250a4212852108428004a14842502021285210942908421480250a4012812109429004a1484210a4012842109409080a1484250a4200852009429084a0484250a4212052108429004814842502421285210942908420480250a4212812109429084a1484210a4012850109409084a1404250a4210852009429084a0480250a4212852008429004a14842500421285210142908421480050a4212812109429084a1484200a4012852109009084a1484250a4210852009409084a048425024212852108429004a14842502021285210942808421480250a4212812109429004a1484210a4012852109409084a1084250a4200852009429080a0484250a4212852108429004814842502421205210942908421480250a4212812109429084a0484210a4012852109409084a1404250a4210850009429084a0484250a4212852008429004a14802502421285210942108421480050a4212812101429084a1484210a4012852109009084a1484240a4210852009429084a048425024212852108409004a14842502421285210942808421480250a0212812109429084a1484210a4012852109409004a1484250a4210842009429080a0484250a4202852108429004a14842502421205210942908401480250a4212812109429084a0484210a4012812109409084a1484250a4210850009429084a0404250a4212852108429004a1480250242128520094290842148025084212812101429084a1484010a4012852109409084a1484240a4210852009029084a0484250a4212852108409004a14842502421285210942908421480250a0212812109428084a1484210a4012852109409004a1484250a4010852009429084a0084250a4202852108429000a14842502421285210942908401480250a4212012109429084a1484210a4012812109409084a0484250a4210852009429084a0404250a4212850108429004a14842502421285200942908421480250a4212812109421084a1484010a4012852101409084a1484250a4210852009029084a0484240a4212852108429004a14842502421285210940908421480250a4212812109428084a1484210a0012852109409084a1484250a4010852009429004a0484250a4212842108429000a14842502420285210942908421480250a421201210942908481484210a4012852109409084a0484250a4210812009429⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 50000000 in
private theorem screenValid3875 : basisValid 32151401 width screen3875 = true := by decide +kernel

private def screens : List BasisPattern := [screen3850,screen1936,screen3875]

private def screenPairs : List (ℕ × ℕ) := [(3850,SierpinskiOptimalResidueFamilies.mask3850),(1936,SierpinskiOptimalResidueFamilies.mask1936),(3875,SierpinskiOptimalResidueFamilies.mask3875)]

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
  0x5000010080b00c02000030180000802000020040001c010000003801004010000b000020000100001010020000104c0000c040100001c010040301801004060040000400000010000200c0002400000030000100000010000180400000010020200001c0601c000040301000000040140101802014000000a000010000300c0000001018020200101400008020000003c000000000804000060140000801,
  0x40000004000020040a00401004010340a014040040000800008020080000c000280c04000014040000000004000030780200800008010000000c0202c0000000014000100901802004080040101404000080040000c010000000400000000000e0080100c04000050000a004000100400400008010000500001068040000000c0000402004050280001c0001c15008000080101403000050140900001,
  0x10040101c0001000004020000400809000020000d0040001c020040000c040080e010000000904002004000040801c040100700c04018070040001402000010080700c030040000c000100002800000090080000000024020000001805000000000000400000250100103c02000000040000004004010000400c000040002000000000500000c030140105400000000080500000000000000000400,
  0x4090000100008010010000d0000301001004020000100400000010000501002038010180d0000801800000020000d00c01028020080500000008040000c0000103c00018010080002404008020040101c0000005014010240e0100000c010040001000000020040403c010080e00400024060000000c00004000080000c0e008010300e0040201c00008060080001c06024000001300c03008010040700005,
  0x140001001024000000c00401010070180a0000500401010070000100001038020000b00403000050040001c04000060100c01801000070100200002000040000000000004020100100c0000000000010000b0000000001000000100000c00048000a813000050080103000018030000600405004000000100805024000000c000040000102000000040000801805008000000103c0400801000000000c00001,
  0x540005403000050400000000014050080002001028000080300401018000000300c05000000040a00400000010300000000010000040302000000040000600005000050140100005000000000600000008000000100801008000100000401004030140100000004010140400000014000740001c06000010080200400018020000d0040903c030000100c020140a00405000000000300005000000100000c01,
  0xc0100400000010080001006000020340002000014070140708c0003000004010100901000000000000f07000018020040002000000060200c03401000030040201009008020100000000064010080a0380200401008000000300000000000000000800034000000a05c00000000000201c000000101c010040b00805004000140000408008000000f004010080001008004010180000803000060240101c02,
  0x1c0300c00000090540103801004040040b004000000401007000040040000c000640600000000000100000c030000601804004010140d000080000101c06030000100000000000030000001c0c0040000c0000005010020000100400010000041b0080800806030020000000007004010200200c040100100c00004010000000800010050200300400030050140100004008030040100c000000c0000100003,
  0x700c04000020000901c120000003000008010240100401000040000101004004000000400c010000600400010000000900c0300001018010040100c04008030180100c01004000040300c000040000c000000e018160040701c0000005040000040c0040200c0401c000000000002018020100000402000000040001c04044010140002001008030040201c0600c000140000c000440a000000400000013,
  0x18000280001402010000040100801004040000200401000020180206806014020000a0040102c0500804038020000102c000000500803030000140104406014000300800000008040000000c0300802004010100000005000010000001016000010000000c00020070240402807018000000600002000140001900000000020081501000010000080001c0000c0000c00010030040102c000640005800,
  0x40601c0300c03010010100503002004070000f00000004000000204c04000080040100000000010180000400008000040200004008030200101800000020080000005000070400400c0001001004080000300c000100d01402010070140000004000000980f0080e000100080004c0002c01004010400700001000000000301c00000000040500801004000300e004010100600c0101c0201c0000c0404010,
  0x803004080140a0040200c0100c0002c030001b00c1000000000000180000c0003002004030080002001024010080900401000130040100404008000300300000034020180000c000001c0000200c05000000340100c070140204800008050080000404008020080001000010020400f01c000140100003004090000000c080200801808008000100200000000010000000000000020040e05c0b0080000002,
  0x800008040040000403020010000001006004000040701c0008001038170140300001000070000000003004000000200402004060000500001010030080000c010000501c000000900000008000340701804004000000400000000060400200c0604c01000000000d00002008000080000c000080b0000100403000060140000c000000001400000000080d004030080000c030040006800018090080c03402,
  0x100900006000010000000000000000000900001000040000100005010010380a000000040000c000101c0000100c0102801024010280200003018000000a00c000080b0080002c070040e024350001801c0403c00000010102900400008000080100c0e0000001403030090041900807010010040202c0b00c03004080240000c0100006028030000600802008010000a008010181a01800004000000701800,
  0x540500c11008030080001c00004010181001403040000000200000044050040a008090101300c030100000003004000080801c000000202c02004020200305007000010a405010030040105c0600001010010001200c040240a01c0300000004000000e014060840100c0001c0e0081000401010000100300002000000240b004010000001c040080000001004000000400c0900c00034000040109c0603c00,
  0x4060000503c00004000200000806018010080600001014020440000800020000340001000004030040001c0100003004020140a058040100001c070000001c010480304003000080000b0100200c0804c020080206c0c014170040500001008040000001400014020000100000034040000c00c00014080080b01c1400003000060040101800000000200b0040108004024020280300411000010080200010,
  0x2c090200502c000280001c070180604c0001000000030000c018010000000000008000000a0100000400004000101f0040e018000000201c0100c03008030300301404000050000a004000080100003000050180601c080080a00000060000000000000008070000100000018000200405001004010080202c06004150280005800000000081c0140004806020130140801c00008000000d028040100000803,
  0x2014000100000002004020080201004000000000600c03024020000300c00008030280001c230000501811014000100102c0d018010000500c0400c020200100812004070000005c2d008000080700006018030180e00005000010240000c020380000c000041e010000040900002000030000100000004180040d000000000b0000000400004000001c0000401000010090240500002004000180600404,
  0x1c120040200c0100c060000a0000500803040010140001c040100500c0000401030010000108c0400001008000080004001000050401b0040800000064030000102c04050050000004c0000813008070000c0082300c05044020180309000004010080200402010020280400404000090300200009008060001700402004000300000809018030000f004070040202406000000180000400014010141201407,
  0x18000000001c0000006024000501101c00004000180b020060000003800010040000100403010320000401807018080000c00000000000040000402008010080d0140400800000020000e00c0d018070000e0000000805008050240102001010000380000001000060440d0000000801010030040c0040200408008160080001003018020080400403000000200400c000bc000200e0081d004030000201413,
  0x1811000000040102000004030040b03805080050000a004040000b06c030700b00401014010080006c0100003078220040001011004020100102401000060341000000000070081200c00004000580000406010000600000403000020740100005000000000006c00008060000b04c0100c020000d0480101c0603c03000000041006404000100000001000008040000200002000060100a024000000000001,
  0x1c00010020040000001034060000000c05000050000201c0000000000010100c00807000080100000c01008040101800005034050000200000014000040102800008000100e00805008030440100404018000080900c000080c0a0030000201403018040200100801000030700000807038080100102407010000180000802000010040001c01040000d0000240200400010010081100001000060380200000,
  0x5008000000c0081b0100400c020040505803000370040e00006000030202000c050040200c07000010001403c020840c00c010100901c0300004000000100800001048100140400003000000a4030000700005048020140402810000010040300803008010bc15000020280400c09008010000502c19000130000003c06030000140000c0603004000000000900810044000080100005034220040309801,
  0x100100000004010000a0000600c04010060000201c020041a010060040d000000000200c0100009010010040d004060040900c000000700c000001800002038000000900001044060101103800004000000104006000030240301c00004060100700400000220400500400018020081800401020070040e0080600007008120280200c0004805008040280004803000030100e0000001002004050000e02c10,
  0x3800018030640a0140500c120080800c00004020000301c01008000080300c1100c00000000000003c050280b008010000a048030000b0800000005000000042b004020040001c000200000c0000c28008000000601c03008060001b020010180205c030180100801008000100100001004000040300403004000000400c0a0000806816004000300500405000030281200807008070100f008020080302000,
  0x54090000a00000000010000200404000030300104802014000001000c031100200001010290300b00801010080040a0000a000070101b0300300c0e000080000900c0002c0002800018050280200c0300008024050000000c09004000481900c01034000180000c0500c0002c100241301c01044030040002402040010340000800020040500000800000000001d004030080000405000060000202004,
  0x16004080000d0000c00c230000201c040340702c00030000100304803010020040101c050180c02c0800419030060080f000040001100c0000c17010070041e004040180d00800018050f80101c0208001004050000a0180000000010150001001002020030140f0000b0640101003008030000c064000040f05c06000050040001c010040f000000081b0000c0240304c050140500803008000140200804,
  0xa00004094020140c0000102c12004010240b01413054030081101c080000100412038130240f0340701417004050040202005000010080200407000020000200c03098000340102c0101800004060100007c00000010001501c1700c3e01c000100000807004020000d010000000001c00004000000002c1a0440900c010380400c010382301c0800000000000540401c0402c0d02403008250300d,
  0x803000040000f050040ac1304c00084080580400002000000480201c03004270640300c030000200006000000080b03c0000c1000c040180205002020090ac0300000008030380700003008200200d018050180000001004070040c004000000e02c04000000440f01807010030000d04c0304403018010180300804028130000005c08004020281e00800050040000a01800020030281604806014090000d,
  0x80180304406030070000101003010130000204402050000040c050050480f0340b02004000000100c00001028010100303805000000280001c0d000000480800401008020040400400034000481900c07000090080100402008020180700001004000000c0040900800000000180401c2801c070000200406034000180800c000080200003024150000200003004050c80a0040c00c0201c1801c0c00814,
  0x3c060440107407000050100404c02018000041c004020000e000100343200400008000000a0040d00800000000081401c190080300402070020480000c060180002833004030700001004004000240007c05000040381500c0200401000040280e00c080140d004000040700c02014010000807c040000200405000040040100404004250200a014040040c008100041501c000340302400034070040100010,
  0x600400000010100306c0b0001301c07008140040401000000020240800c16010040280001c040200f
]

private def tags : Array ℕ := #[
  0x2f8000cc001504f0d0000d0000002d0002d000210ece4000200d8000bc000002b03800200710cc840002a0005e00000060ea0b11d0543f07000094eb0c8000000009000238c7614481d02a084001504300000104000006c0c4f708400000000d8170a82c1b02450c250bc00084450fc000c82e0f0541c8570740000000000000b01000012000122b000090303d0120403d1280e1282522c30084be14c120487a,
  0x4101f038290006c0901d0b80022826670431242e0840003800000240c0000f0360000005c00000170c81d150690003800000000000540024c360018c4ec000001c0000016000164000009b1c07a00000074000384507c290a01d09c6c0b0000f83505c5b41c3d0cc000000e00055000000000010c35038170000000000000000485843c0000000000002ac262f41f2000015400000101c895090411740000000,
  0xc4000702b0740e0a80e00000000210000e0006d0e0170000e0c0180001f0a41d0f42e17000000000c8640c0270a84404000120000000e00018244150b0000740e0480005c6400000075301b83d000000000000000001360000005c2b0e0f70e08b0a0310e027074ed2301826800090000008b0004909c00000830401c0000e1702f09c000941714cc607c480bc76210c00cc28074150007208437000300b030,
  0x5c00074000803d0ac330000007c265f81225800040000482f000cd000bc0840e0d8170742c168500002d10c00000000001529c5407c00048da1ac00040004c00005d390a04400060070000f43f0ac0000044048240a40000000080000009c04800074340a034074650000018c36118450541d0000032c00040310b42d000000a800000000b800104000002d0f820180250f8f21c02409c00000000003417400,
  0xec0005cea0000014c292340016c370c83006020000000003e000002882608400198000c42a054000c8000541c0001d070170d4000004b00000090000f0310383322c3b074860bc6b16041048440f4410001d0a80015c430a02507c49278961802106000470100e0ac474000f8121040020c300002800000418151e4000002e188000ccae0908605424084003b8290c41f03827000102001707c2135c5000027,
  0x701d0004b098270002d38428080640705f0004407015084430d80e05cd60542a0b47d0001d07c210381f20435000770d40000098214dc0ac3b0000000000000330388000000000e11fc4507d3807c790dc2008144090000b08a038000000e05496000000000012c2f000240000e090830601d31426054662a04b12824048150380000000048590b5d60c010000000c800048af0000007044194310006600020,
  0x482d0c130198000483600027128250a42a048200601d18862000261a856148001041d1b03e080000a8b007437224b10942c05c970710e0000012015000000000000000040001540000000000000000013c1f00030000104802007c2a2b4210c8ad0000000000000370a400000000380005400038003741007c10001ec0900004800114000008a0a4000400e0743c000a2070cf0007a060170845e1a52a16c3d,
  0xd80014c1d0002700000000c300048000000cc00000000000e039351940e000000a5bb5c46504800070750b0560007c07c0000000000a6000150001564c4a3c83105ce0404200b86e2ac000947600017198103c41d0001c000000003500000000180fd6f0704c000452484b0741016c100000009400054a8114000602a054000703e0982c00015628001f4440540000025140120f0150541f364490c44603800,
  0x94461b05500012000000002c0a41f0942a00000000180d81206041180150d00e0402f29c5c038300b9c40001204800110000000009415278260005e04825070000805d0003e0840e34c210a82c0606f0000005c12048001dc2d000000ec00250200b8330843804000130a70cc103bc490700e0d4270011a13000000006942c038520ac170000010c63000bc0000004800098006694136000060310407a0002b,
  0x542017c7a14c86048290402d0b0d0104100d4000602f00000000490005304031070d4040360a04c224005bc153d46209c36000002500028000000000400003834000005cc2100000000320002046c69060bd1481f08453040270d4000004b0001d000000482b0541000021001873d0961d43d0001760000000b01800005c21084242f4002d11d0000000021000d020410038001d42c26098180770007907c18,
  0x70260004f0bd4e040100002844cba6c8560c41209c0e0a8303b01212c1f0005e0942a0dc210a82b0004678000000540c0e10d122074801c4000d8152344307cae09832080000dc29070500489618800000000cc59000005d033048c700020098dc0901c398892bc3b190000553d04860110440002f084101dc0000028001090400000000520150c4001201d0d0004c41d0008219037054500b4351502f4346a,
  0xf0300000000000000001281c00000000431e4621307a30c77160200bc17114312e810094730480e04028038480806a000480553f0ec100d0273ec001583e0380e084000001d000000bc1c0c0200b0270cdd95341d1d036038000001f0a86d0f0901bc36084151b9bd4d830148350000011846080000001c10d19000000002036400048000a8000401713c650a80036c000480e1f0000cc0000000038b00001f,
  0x9848038000d05e1703b05c21048630f82e09c0000000000480840017c1f000271044b304000a40000048000431ec330001c0a421040cc0c4201d800000280000020c3c1583110c100d8730004c000260741d04800000750003d09c00000000a4180005f000000000017c380840e0541c0001c20d5600000335772cc000000019800000000d8be0000003800118f40002700000254000001800015000000003d,
  0x70280a8cb3e82b0a5530700e6e415054000708f0946407c15060370001705c3624c00168490002f048a108425040620c825038121483e0cc270000011000000000000000000000210d45c0a04600000000930fc3f0744c298364142606017000151702f0f82d00000040001101500015094e1344492446a000240b0100fc2e0011e16c1c0841805400074000bc3705cd10a482038000b84f0701714c240b15b,
  0x1b8000f017258240ac00154d50845017018060a52b8335e000000100004b0741d00071040120a000038001c4002a01f0acbd0741f000a51ac120ec1f040121ec1526415430da0e0100b0000001c000c405c2d0b89912c4b0d84135400210290000065444000531d4170406e0a400000100f8000982a0c89e12c0023c560800e0ace7000000001212010000000003810c000003e070270b44641028000000986f,
  0x70301c4250cc100a45e00000000100e00012432041242f4200c0120b4270402729c3f3b8c80d4000003f18cbc0c0000483e0003b00010070000001820400000000c8430b05e040180f853000ae22026320320001c074000001f6fc0000000000000c01d0bc2f0003e0004300012074310480004000000de000001c00000000000284b81c00044000271581f1b82e1c8001b0100002d270002c02106000000e5,
  0x3704a0942d0dc24540eb0c82e09cf30700e174380f0153c4211a4f1060430b4320c59d0389f224270f40e1ac200dcaa0700077c2e00010310000381d0b00e0403010cf10c47b640301200005c5b0d4411ac31000000002f0ec29070f020c7820010000960000000000000005440009c5d0f000110004301c0380000000000cd0700e1205d3741d2a4560001f35d010a43c09430038170000e074930c05d2f82a,
  0xc0000540000164001580c0170fc4f12916000203301f0983b0b03b080fc038120980e0600e0f02b05c120b8370d0000701205c26270100b44333041040000a8100a81c0c08b0a8340845609824190102dc3d00017038660000014800000240a8000bc330a0790804400000000000e02c66c410ec3d00000000240a02909830000000000e0c4000003c594000741516cab13c0e3b856070ea0742b09c760a037,
  0x74450003e2b85f09056048120a41000000048000000007010000100004f15c32160103a42721032384a10382f0002c0405e2704b0547817c00000001708e038150a035084240a015120273442d048251245b054d1048490fc2900077440370ac124ec350e05f000250f41f054180dc3c4381011845075070941d4a028000791241c170710382424041090002d02b07000038000a83011000128240002c09400,
  0x21000000841d0001500015080eb15000094000000022952070000800e21c0000000038202343200000038e20804a0f448040fd1285307ce9000ed1d82d4641c14d510e01d268f809c26000270000046000054000000000033000000b02b09800180240c044098180400000000000000d400158000000038000090a90b42b000170a4a1098b107c001306d3a8a4150170fc331f400000383cc251741c,
  0xa80a80005c350d4503b8991bc00400350002e000000000017c000a0200001c2b04c0b0300482d1ec26000251880000017130000001c000000d8000e0ad0601f24800478e5000cd14183000000002f3042e0009b000320b0492fca121c4305418038da0703f0cd5c230564203e23c9c0cc100746f2341f13c120b97a0d82b12c990b4000480037c300d01200018344530d0294ac00000000005e0542d00000,
  0x38af1283f104ac07c312bc182f43d0bc0e0485e0d02a0a4aa084310840e09c2a0c4290601505c21154351042913024000900b9150900e0c44331c2e14c180b82f190000741f0841c0753f0d05714c1c0c892080340000004018200000ccb03340e168271e4000002c0c8940a8e30d44f000730008d00000000000000000000000320718e18800094000007c0002d0001f000000381705c00038000b80000020,
  0x74c000c800054000383b000000b00023c380003c084150900e000660006c0000009812000932741c0984f054001643c0800005c1c0800000000000000000011514061070cc590840e0800000043081330003c00000000000002c0000e048000f4000b80000015000ea00000001130840033c000000000030000000000e0001c0a42a1a8fb0d0102401d0b4920d84f0403c090342b04b000000483b16437,
  0x14c30038000a4000f84f0006f1b4003f83e3c0150dc2c00000230281ac2107031040500d8100000006000000540002d0705800000000150c04b0002952017048181100e1611707c270390d348000a84c00010000a000036158210cc120801f04800054121bc201d4310c831040170d000040332ec000901d440740cc0e178100000e0c8250d80026c000a40e00000000df0b80e000001c888000000000000000,
  0x2b5b10000e0d4180cc3400000178002980000000000000743c0007d0904c4a00005400070100004c084281143f0b4002400e074121602d2f4700f8a62943c09c2a0404b1ec0000089000430e038000284642b00053094001585b001431b8261702b00000094000d4003e4000b47800000038000d8c800000158100000024c211316a0bc790400007c001402c0853a0b4290cc00000170002e0700000077,
  0xe0744a1a838084340003500091038180383212c0013c524b4200c80e4000e001780742c000a9048000dc251103f0002d0400004800000000808500049180ee0d0600400004817040286e8630d41c038001f434000000742a000000000024c8e204530d80049c2407cf52442727c311a40000000000170002d0385806029114270f0120fc151540e040180ac3d0381003831140260f85f0540003843,
  0x4000160000000004063000000c0fa0489005c0e0c86b0004a0bc150f034624bc1d81c49c2f000331781f001690dc20098000546b0000e0982d0c43514c0e080100405d000000f4a821053038000842000017190000009f09836000410b0000001c0009f00000304100014a0ac001f0000c8005d03f1b85d054720ec330000004045090253683015c170a42d0001c154b0000464d82124000505800382c0004a,
  0x4824000000c8210d0000549a00000000340ec35000000000000000280000002000000000000003e00000000000a4180002c13015000000000009c6f0003304015060212903727c17000000c400000000c8000403b52017408000b81d1b8000841513c0005c002dc7600034094000b400054000484300000060000a8440801d154940cc000e000000000008118c000c90500000000001580e0542e0c02f,
  0x7c1c82e0d82d2a03e0c41807c1d0380004815000000a0251b8270a82c0804c1c0b20488d1200e0802d0b418048fd0dc310b5a63342c16c1f060120401200026154100986b0a01c44c5e0cc2e1303507438000100002d258210d41c2405d0404a2541017000174330b81207c1d0742b084bf15c434703f0001c00000000000017918c001806e10c10148000d400038c803862084250f026000b545c0010400,
  0x1809000074200000000000054380dc1c05c4824424038000d475000001701f000302d800000171d410000000c0320a820038120e000000ac054000703f1ac12074db040000000e11400084000742700085000170c81f18c5a0702d0c4a0000243bc1c23810118000cc0000041048250dc12084321fc00194120400e11032038001542b0400004000000000ec0000000124a307c870000005c181c40000000,
  0xa40000064070360f4002187f0dc15230700fc2a000eb0c800000f005c28000170b42b1a81200070090000405600000254000f00000036000360cc54000000d8000903104800000000388c000000d4120001c36c3e038a2000bf148000003206021620ec074e90b00e0703b05c101407907c3306080074870fc97040100b4250981217c452882b1400e0000000000000bd0d012038000a01c0c8000845a00082,
  0x181141d03800130001b02b298000ec00000000002e000b30c8000004a07c150f8000002d000000007b0ec37130320006f0383b0400e0001c0842a0981215c000001f0bc000002f1e41d0541800133000251fc1d0c83f0e012000bf1f000000000c92d2e000000a5000cf0a95b0b4210000e0000007c0009400000101d80017817000772742c070000a8211182d054305f044094300001007c10048000fc96,
  0xbc6000000074000001f14800180312ec1d038350a4000802039c2f2100e00000000000000005c3504800000000001003800060000745e00000048100b4200002508034070541500e000004586404015000370001f43c1d0001f2ac101102f0003314c0e22031054281487f0b0590bc000c810000000000046815000000004f08426000170c41d0007a6206203800000353600e1b83f0d9d10f0120742014049,
  0x1948805c3b0d0000bc203cc1c0bd02234100a8410382c168520608112c100741f000000541515c001b4150387905c000009612c210989112850001180000014800428941d00e0bc00178410b0d000000074504a41d0a4000f000074260004312000000740cc2e3fc8e049010ac000000e000150000000000000a90002406000074000007b0d80005c3f000000001500000000001c10e1c4431407d0486c12821,
  0x14c00000000001708000000101180023025124760a1b00001c09877074000007800000250312342a05c0000000000551580e000252002c0d01509000000000000007c4520c4c2040e040000b0a105c000b43b0902f0000000015000e8158000c00007c0010c0009c37048360000007c000000e0001c2ec3e4c400000000600e05c25098000c0186183b510ea3c0000002415c0009824174334a845074004fc21,
  0x709e8224961e8240a42828cb90bc003d4000802d3e0000b90a1a8361042005c44084122dc44094200941f434152d8003482c04817178261648d0002803810080000003b0840028c1d07c3000049000000fc2016c5d0900007c00048c20b82703836098211802a12c0e04870118350c41000043634781741007c3f00049000000bc641bc0009c00000310000e1741800000000000fc001240e0c0000000000000,
  0xdc2c2202a081450ac1004041130102e43d038de0012100026110001241d08000038000b80009400000330801807c122a82f314a31683d1e000090bd2e80007c570001c0007c0cc000002e05c2e1c92f00000038120483d000000dc000408f1ac4c0604f0f0000601d0000014c380bc00420000001f0482d040000000000000668d02289706030000150003e230850a8730f8ac0a94035c1007c1f07462,
  0x1dc3e1cc262b02507420250520000020000001080d415000150a0260d41023c1548c003ac000b000000100000009c3500000000000c400000460006b0b4000a8b913cef0b400000430000000000000200004a0740000046000000000e5441c18cde0000015400000445f44c188640d80000000000000001503817148ef00012000003fc200002d000330a00005c840b43112810104000a0740a4311640012000,
  0x12400000000ec000002a000000000000000000200dc1d0005509400394150982816c1210c000bc240c4c86602d070921e0be41c1810400038000a0000d81f000001fc000601505c6400017038000481c14dce0b82c048283f86631c480a42f0002115c213983b09c3507c60080100a0490702c18c2c114100dc3307c00690202e14c00010048180000e0401f1743d000980a82a0ec35000001140016457098e3,
  0x451b0302a82a0381d038300fc1d0002d06046074f1248340f43009c303603705d490002a0001f000000000025400000c7000243c4001202b00029110da1800e1942e0001c0001d140321c82100052048000803209428090300746e1d02d0f000000000007b0006405415000560840000000000000001c0015d0701c0482e25c00000000000000000000360acaf17c1c098550019448c2f1d4240001f16800,
  0xe0a1768355488512c322e0120ec2700080000180002a0dc15000f2348380b8002ecb77ac000006a0c4300a0005f848000000000009c0009c630400021c172083c0e0120a4000844100000000b7000000b0100f82b0cd6007c1025000150001b4000002905c1211834168530002d0b8490003700010000950c4000002b0000000000000001e017054335a40023010290360a4152880000000000000a02c00036,
  0xbc7905c0014cb40b018060000011e278360c80e0b83c0f8000c85f0b0af000340000005400280002904b040170d8606a0a000000000640fc12098271f0100486e15c000480e084181ac101e02907c20000970701c0009d0bc4c038000c43716c520ac620f4200603b0603d19800040003e02000135174290c42600010000000001d0701707c120d82000027040000bc3504034000880e00005c462040018815,
  0xa8000000013c200a8300383d0f0001281504000190004d0300cc73090561481800045000005642a000000000005c74270a00002b0709f49882214d720c00040961acd81181752cf42281505c100542f048cf19012060450401f26c17150730ec29174c00003c6b81012017054100542f094000853504800000200d48a060740002a0d8710f0bc1c0240702b09427128d703821000480000e000590016307412,
  0x1f04a074550000000000360000a07d1140000064118283582e0f0520d03413c2000015000120000000000074000483b0a000330600d81229c3207c3c0842009429080740002909c3342cb23242e000d40002d0003500025070000001d0701d0b01c0406d0000009000001810000008400000000541f0e0430001d0dc7a2d80e0841d0cc1220400160440006f1600007c29080150bc000f8120006a098000b000,
  0x1495c18c0e1a47c0a012048170c81f04026000000b1031b853000321c81c124000f40024c120000000000000000b000054150d800001a52f820084d60a40016c260482b0cc8f1800e0485a1b412178000dc1f1546b048320d829160150b043084200001d188692103f0b8ea3905e0540e000001ec0005c00001380bc0015000094100000e0000000000098004b000000000001d0a06959424244000742a0d400,
  0x54048440007d08400000330000018c00000001b09f168320405f2982a04827288260f83d590d9168521283715c54070000003442834000002a0360f4000003f00037080350b40e1402c0c4551e828124121e04b210551911b038531b82b0ec83048101a4281182b26c3209c1238827354750602c038cf0ac280f0292c82e0001c048100382b00041000260400026400040000011d05400038941cc0009000,
  0x38881b96a000e2040381f400074c40a01f0a0b30546428c0000012000370383707d46000af00030049a00a80007000060210b862070290dc66000000a871038504c03c0bc360a471070550004a2ec530601d038320001207434090000485a0d01d00063000000012200000000000003c0a8000007d000823ec1c1141009c150004f001e4070380b4001981c0bd430604f04832000000005e314000e010,
  0xfc0e0a410070000841510c180c026000182603407c1006000000000a0002185a1642d000700e00e054000f90d000001c038090182c4170002c17c3b3301c070150c03018c002080000033308001786923410128000ac101955804153000000804a1400016035000000000042c000381518c000000005c12000000005000017000000000022400040c61a4202e95b0c4570985b07c8a22c3b04810168d807418,
  0xa4000b02e1dc890001d038170005000000374f90705c1142a0d02f180362d02d07420168000bc10040000019207000040100000000000000000003f0001f00055000000002f0000000046054150005608000130000381d16c282000e0001d0944a1d0380000012d220fc0037427000290002f0848b118210400007c000001c0550c060660f0100b00007c30054640482107c290542907c3605c270755208030,
  0x240293080007059094660404405454048101743108017394380d132000340000e0009c08459130000a83716c2c0812c055550b4381b43505c860d4000a0300ac560743f0f015000441600016c1c000820480009c120002416c691a812000100000000020000000d00e0740e000000000000000040000c80000000000930b8ce0485307c000000000035130300003f0802b0bce4048000ac00000100001506000,
  0x1d0b800000290608a040f814c102941208493000d30bc00000000dc1025c1d3cc21000200600017800000003083200000000240b8100f01d0982404812048000000e000270000e0f0001041d05c1d000000008b001ab14000000001b41c0a0b60003c5c0250002709c150000e00059000000b8000d0000f0200748c0000000012060f80801c0f01000000000000b82400000000000003000032000260949b,
  0x74700004800027080000b4a2000bb2e01d0980e0d01251c211d446000540001f000170002f0002a0000032c270541c0542a07053298000ac31000000d4691148b080000001d324270702707c290d815110580d8312087c0540000193098150ec4c074270003b2d4322fc7709c1c0401007c2a338330382d0b02a0b4170386b75c7a0841206000060000f0001981f038121c8000c034000a300021000000f021,
  0x1000000000b30601c2ac0065c5d000ac0b8000000000000000000382f0d855090000000e000ba070000740005c4b14810168150d42a15c4814cb8000002b58e0fcaf07000054240b0000000021400000241700011045000000818504824410330001705c980ec00000000000e0000000000298000001c000000549e084000004b00000040411c0100e1120c0320002e00021000700803c1a400000170b01c,
  0xbc15414550c0640482c07029001400002b1102e000000000e05c2d0000007c29054481d1201a92f1fc321a86234d1146826130c11ec310002f598330d02e7781d048800b048080a10a452000000000e0f81200000000ac080ed040182a81c0a812070000d426000313302500000000380c4e40013b000000f13a0a04f0c88a1fc9b1b48220d034081006050054a30c84a000440e03007c002ac000006c12857,
  0x15198860000e000002a829000000002b0703b12463098270001f1c41d0000e0711120c1707088098304501c21c37160000003813c4608057310360dc270b017001082481f180360602f000650a03d070622cc430002e070830fc0e05417048521281c5fc4a05d5f04010000244ec0008010118b9094580902403800190000800022cf1000170b87208035000001e06d094480d8000a03e0005c0001c10c25,
  0x9d0840021000000000b8000a0180000009c31000251bc0008400000362600e0001710c00000001fc4310c15000342d8001a80014c3c1542428021000000ac302884605c124e4310dc7f18c180b8351404507062098a40cc7714c3e1142c7982a0b81d0ec4a0dce70f42d0a8210705d0f824074370542a048922803f1182c13c005dc000010917400000000b01c2542b0cd0936812084650003b0980016000,
  0xa000084000d433000000742b054290b40000000324750cc0000000000000002007c214d83e00000320350001507c8b000000002f054000c8000006a07d6c148304382d0d00000012048700006d0ec002143e05c280900e084121b4200c40007c000740e0d41715c210f8302c4992c4720d4940a4360380026c8f0002c000120c09c060000000017db400017074f711845000000f4153f0000002d0cc00,
  0x485207c1005c1853c360483c0401c21c283383c1ac2c0bc643f800000003b000040000007d0743604858075330c0950841c098000000e19053094561ac1f21c184c81d13026000150002c0ac600b4650a4002b427000f107400000300d8000d45400000000000c8a40002900000060000c8000d00005c21150370002c04105000ff00000090460002020c73001180010140c1f0fc2c0d41f060460d00000093,
  0x26090d80613a1ac003cc00160ca0c8150000005412000000a04607000048290f88900000340000849c0b0310d1231c8000481037400040201182d1f012000d7000003f42b070000e0100d8102842000000200381a4000702c0a83d0482a0805209c2105400000351c8002284b0a8a10d000000000901d05cbf374780c53a0008b118000484607c2b21829124890ac1209c000f8121140008038090a509877,
  0x70976042c0743f070170800e4982509844174170001f00000000000002f0003c0b80000012110000b02a1c102054584f81c12c00000000480009852300740a4790d4000d80e09028348120601507c0e084100001005c4c1a436370173e8241241c0b81d0706b0f0310000018c281402e0a43b040280000000012000210700009c001700009845060a7000200002f2700031800000100983d1501f000000005b,
  0x717e05427080000006d17c150000000000060181143d26800628000bc0005434000971242a0bd2a0709700063000000400000055000000006b0a00020800000210d8000d01d07c00084171042f0d8100ec001b09d0404918c70000260cc25074440001d3142d0402e16c1d001aa0480e0480e0c04649c2f000000d4210487214832120210b0303182c0b069484170000e0001c0400015c003f46005420048f4,
  0x7c410383808000000000001008132048334405508028070000e0000402d198b5094e4090ce04079124a016c3f1642127cc40702a5b000128a50f01d0482c0dc32000000000e0e0200743600000000000e015000000f81024c0000000000103dc0e000150008700000000372281508000000240400013c2a09c530404c00017218000bddc1b000048150001204828000100004f0001c08078040810d40000000,
  0x7c724b485000180ac1000000000000dc460000007c171141f000560f017040000d40000000080002001d4745305c8c2c46f0003e000171fc7d0401717c2c0002d3984f098000603f07c5406015038250bc660f81c178210a81f2c0002d4340000000000080003682f07c2d05c000bc76000480380007415048000000015c354bcb70004c1b8d34d0002201d000183e4be060360b82459421300000001c120b6,
  0x401826c8a1b42e0b01d0b45d0b846000000b4002140010c690a48e000000d020000000004a0600006078098f515029048b2000210e0210003805cc337c43038910b427000330002a04836264000b81f0b8000d4320005813c20000000000000000040000003200000040000003d0cc00040002d40010c5600000000442c8000000000028164290541710c0032800000001a82f4909e0a0180d820000102e048,
  0x13c8f000710001c214381582c048180ac00084000008300000380f70015a0002605c000ec923e8940400003843054001ec0005c000ec6d038000383b24412000100003e65000060530713330c0009c4f0bc0000017340000b434000201e8202b41503834000001b400568380000e07000070001a400129040002405cb1000000000007020084380d4002e00017c120000003820000fc0c5271d84107c15,
  0x382805c591180e07c0e150ce05c593181d080100b43316c0e0401d0f4500a4d40000000000000361788d2144915c35294450901c0701500038000260000007c000002c060490d8000d854210860a0441c8a30dc2a0480009c31040150004a0a43400050114000f0250f4180381f4453900000000000d0000cc38000000008e0483b094000000012800054000ac00104581901005c1c344000b52d0543d2a864,
  0x1d80e0b0000003e00000070250f40021c7d0840e2442f0c044040100000014c000007d1040007c00000102503b07c3815c006444b0c0d10001526c1f4302a09c000f048000f400034074000000008000158290004c000210e000048460541004074000000bc20000000a04b10418220001b8001640e070a30480070c006400009c4400018048271481d000442dc15084e804000000f3038c9174300003604818,
  0x1402c09400054121c018000000ec340483c040000fc54290123f80e3b02d09d6b0391208400000170005b07d0b0cc0007c640b4330000000065038000005b05c000480000000000150000000000000412e4000014a4587b048001bcd20c81c0ac3b04015084270001c1992e0702e1100007412000212582705478071460a07f3c8272282a038293d81007c0e0014e04815310000b82513c00060300004454046,
  0x1207010128000004f05c4607000070000003b0c400080001183707c000004f114810a8101a8713b8000002f00020000210840009ced0007a000000001f0ec18000180ec00000c30003600038060840d850110480f0761d8af000a00f8333500e0d82c054000002000015140000004b070490bc000ec4300101000000b00003800000200001f000001601506000074c905c00060970545c1e800054150c012,
  0xc80000054000360002811827074250b0200015a07c000ec331044f1b0100002c4589a2a4f60b0b140c53054550f80000000000123c0fc0d83d23c2f158211181c17c12000181ec6e0002f160000603d0001d47c280840e05557000380984c07c2a0002a0480e0802f0c4b1040000544f12566048ab150842a40008421085071801c0c43b2600005476170210849d00057000550744300063054180001f00000,
  0x2113c360d82a0003200012000000c8650e0000005b000000ac1d124340a8000903f0742b000000017f0005700000000006e00009c00040ae000000000023017000124441c264200c456000a12e00000015000000bc2a1206d000000000000057218310005900000000382881c054000bc1d0b41d0bc2a0b4000ec2c0002f114290001c040340c8000002a090550f0121e00006077000000fc3d0dcb600012,
  0x1ea0001204829084bf0b0120385a1f0351100e040410a8240b05b16400038c40000024000000520000e2982b000f8090d90001d0f41f00000000000481d1405f2f07f0f4102d89e000000000023434160000000000000000000000000010000cd074d5000000003212c1200000000000f0001a49b000000005e0b817000000003d278120fc601ec1515c1c1102b0d84b190000001d0bc46074001881521400,
  0x3502d0cc1c0845b450fd11800000000ec000001d040270000e000261503b1c9d515c000c06f000000741f0009a1ec0e2d857000a10ac00094000b81200000040000708e054001403b3045020c000002815896038d30003b0011300000040100387905c4c110301c02f0f51e0fc0e24cb00a01c1102d130170406a10c101ec4c0fc260381f0a8273d8d33502e0b8562a01d0600e05425295081405a0707411400,
  0x48120702412000001b605c10001c6141e20000000000000001e400074000000000000000d91985008030060550382f000200a47d000000a8151b880070105ec331d80e0707f07033084120c41238c0e0800018c620980e2380007c001a410094001c4620a42f1d800000210008d000e000031000120f03508400160000005b0fc3b1101d0f01500106000170000011828000480a450000370bc48000000b000,
  0x704104080000000003800035084001ac10000460741827c3b2b430000201b4000005c00000000000001500046104000d012000881b8003782f0b4480b80000017001a900057040000003e30000578000a800040000ec000000000000000002e4000a8250001508000221540b44907d4e0c8000743f000000001800018060000ecca0c00e000300003b124000551e0808e0002e158120a45f09400000150005c,
  0x1218c0003812128210000e0002e048ca44c000a4690c077644150f82e090000dc31174e6140490383b0391f0002d000310d820054650f0001b86a00000188000f04603800104360c07500012424000743805432074743a0002b400074000a810000004dc000f000000000ec003c4000000e0003f0aca05585b0000000000000540002e0d0204d0000c40014c3c000310b9370001812035000280001d0002c,
  0x70000005518c000a0100d0291f0000982555c280ed400f400270210e08815cc0040004dc000400e0f4000c4000a81f0a81c054310740008012001193c810080001c03d18000118000b8890f8000000e00000104003782822c0033c120000005400000e4118000002e14c000bc000942f12c000002d170770dc1c1bc250ac0012c0000000104100000000000000000b400000991143f17000188000841216c2b,
  0xf80e11400000330005b000001481f08000114590009a09c32040750c4000a42c4c8381201800000000290006a00018000303e03c0c400048120006f0006c0003707de116433000ce094100d415080ca0c4246b01805c12060240381707ddb328442203f194d61f4150382e1741231c632d00e0a01f2a0000bc2b4f8481702d0002a0840007424080000002804015098c0080000402035843000000a8000f84f,
  0xe208c60742109000001160002d04812094006880007044148370a032000001cc0018c00000000000009c290a8490b4100b4af0004821c620981c1fc100002f164a439c571e40e0800e000201b80e0f8270003f2180e160001800005dcd000280d40007c7367415048250981d0383700027060202e0002e4310383d1b5dd0745c070e00981c0b42a0b50c0742710c20084a2000001f4a70ec2e0b85703836,
  0x25c2d09c00304260841d1643800000038000bc180004907c000006e2143b0c41f074451d400098150b40000037060005b4000002e00092000b9084150cc001805436c1800010001290f0251301d0000000000000000ec000b81f0001f0a00007012080520bc2a000000c83b09172074180802f245280904b0f4d70c400001316cc1c294a70842903800000300fc250002e0400000000000310480005c5300000,
  0x60920f06f13c100380038c1500037174000003f0700000000178001cc1d0940e0480e08561040530ec43000722a0b3000000008e098000b4790000033000000000003d090a6000000540008432114340740e148300a4001880005c17000910842100000000000741007c250d8000c03c0981d00000000d324433000180c8cb0dc15158430003b0012c000000d8493650b04035228275703c1bc270002107c0e,
  0x3f13000260290382c000120003c0f81200106248170389f390000d033094311d826000000ec1f2c41800000194000d4003947c0801c348250ac2020c1818c5b1283421057000ce150c0150200842107053060580e0270006f00028060240843f0601c000120000015026094000000005400070250003e0002c29c33000000006a124000701c0942105c4b000bf0001c000000705a1643c254120002c0c429,
  0xa0780801007037001cf000000985509c4f070b13485e0a01210c170603b3285709038000125e8181487b090120c85b040280a4362542e42c7d0540e0003e000330b4240801016826000461a400124180382b230320802417c00000320709d0842c00000038180009b090000dc460c59f14037080381585f05c150f0b2054e01282e0002007025090000ac121b412530483280007c5f000730000000044110ac,
  0x7400000000480000000000320486e0b8645041f04012128000d40042400000000001c1942a0000009800090e005c250c41f194d10405610c00000361dc831dc650941f0ec1039dc71c0590f94d1c81c1650f0b81216c4c14012498290f81812d560ac000483f00045000100cc000a812000120000005c53098100bc29060ba09cdf048360a03d1ec98000200003f048002d4fc11410074000ac75054551f000,
  0x60ed0fc2604170000310d8000003215d1b2ac002840000000000000000004000220000481c2b8001992e1243d1d424038000b83f72c000b41809c0038c200d42d128120902405c002280007c1703800000000806b0d42a060210740e03815218152141f2b800000210805015c6b278000000e16415000171884816800000330002b0001200018074000000000000000000402a0703416030054000ac1f0600e,
  0x18084ed104100e0001180e038242fc290742c09c30164700bc290000000010000000000005c000ac000003218817000900002f0b00000000000000382000000000a30001727cd70002a000730941d0000000000001a406000230321a800054371cc00000210a8006f000080b412c000941c0002b0dc300481d0f0730d03d15108114f30a4201c44f2a82c2edb711817000001200005c201c4000001f0b412,
  0xc8000b0240bccb00015094590003f10c9f2e8000000000025038701b818128650385855424000a71e0120d40e5cc5817c310b08107c8d2203414c3e2f0321102517015130261e8851ac2f0b82e0dc260ac60000102b866000980700e000620001f0004907c00000000842c120290d41227c2f000000002e001a300000000c82040000030000000000000000048000a090000000f4000cc500000010c5007c89,
  0x120001dc000002d000000615813075098980011c0002e0ec4b2040016c5f00000038440dc6a0385c0a8f70005807400280170000007c000003d0d80007484254e100000000000003e510000601c0003529c170914b2340000034000bb0547d0ac000c03c31820038000001f0400e0541212830000380985a2782b04000128000c43308000000150005a0000011826000000d84b0ac250007b0700008400,
  0xbc000002d05c580ec1d06026000540000069d010004a070894dc2c0b0000dc340000023841198b004859000170806c0a46f07c500942a0b41f0601f4085c0a026388980602d0982f05c35038251cc000901f13c1c0002758c0e2740e178000541c040521d8fd000000a8360400e054100400e168690700e0a800000550406a0742f0f812038de0ac12080820004516de90c49e0001c0002b000000751200000,
  0xb0580fc121284445412128242902d46c240d000060000cc00000210e01c0001d0005205421000000402c000000001205c120d8250481d2906c05d2f1dc150a4b10841c0c9681101700000080000001231c120384b080e20002007c2c0f41f07010048441955f074100ec1c1bc50000d1128000dc0000000320000000e0000012400048560000000000084000981f340000001c1145d048540600e0002d0b800,
  0x404b040331780000021074660d02a038000002a3b8000ec18000000000004033000930dc6d0a4700c8000b0a205c0062c3221c4f218450ec1000000000000000000075104285b4000d4cf2a8150544b054313ec41038b506000000002385e090730548700058000fe120840002b000000a4000b4000000000017000100fc00128000482e000181802b060200401f0b00007c00000000002105c1005c1772410,
  0x380800000000000000000000000000000001d0ac000a9110483b000001200017012000281c82e440180402012972494171c4380c82b3943c0b4490380e0ac3f06020124a7098260b4361c077048352b42c148aa1180017c28194200c0f4060170e02112c000f4000a800040b4000000b05a0f40017c001780000043000000004c0ac6504856000150d40000000000000003e000000000005c0021077,
  0x1cc690a01c0d48514d1f178001802d0dc0e000000842c0a40015ccb08010074280cc3605430038003d5a10cc360f4380000e09c3007c65000000f800000d50801700033000270408c1e80010430618630000009c15104180c4210c85a094df09826250ca0ec1705c0012800000a300020000000dc12038781882f0000003838074001303f000200001d0741f00129000000000e0548500000164200000011000,
  0x33000000a800040280483b0380000000000000940000021000000009a00000000000540017c29308120001c1ec000a83f00000060002c84c000001a4410b0000000019800000000dc000000000000000000d0000805a00000060210802c05c300000000000000100a82e00027000000a80009c000004c09c00148870010a0dc6a1a83115c803e40007c000002e00000264710381c1f02d130150000000027,
  0x1281006043000170a83d0553c074000001c0d4000001f05c000b82d0701c09c2c0542717c7f240000001d0001c00021105870b4550380000000000150b800038000000004021040262640000035074150402e0000012000148000a41c0000003846268ab114000004c048b40d8284b02c62433000000c434094380900013c00000260002109ca60941713c4a0002a040000fc3e0c02c000000005c080001802d,
  0x1101063c12420150601c2850607c1f000104c48f0000007018090000741703866000100a4851c400000001201700010124000000000034124250ac12054730003e36c180000e0ac320743d53c8555c00000480b0000a41d0e0290000e0b8000740e000860d438118a21cc2e0a4950982d2504c091250905f0c8e609045000000000e3a052124410b82f17035070186083e0c4120b0000000e1801c09c004554b,
  0x154c2000002b81d0001c000000002907c00000000980000000000251900e1c8cd09446000ef1981c0903e000c1000000480e0844808026074210a86e0b82a0b5d40840e2e825000000bc1800017410000ac001502141826174591d0241a85b06057104490c4000002532c8d10455550321500000000274260001f0002c10c290840014033000451bc90000001300005400114882c81c14018000000c0b41e41d,
  0xcd260a0100d421048311287400000000000bc4c080350402b0dd7b00055074100d01f09c000a43d0bc000801519837000002041d00074000480ac000001206038038f205450104750cc1d000371ac000f8005d8953bc6c038380a42f000211d4751886d0480023c2a05418040730c8200c42d0609e2a4210a07b070350e02a040330e0000a82907027000100fc280a000314000948212c00210000d00000000,
  0x380002a0003d154300d41f15983054302702636415094490000000000094000015d1c4210ec370a0251c000200242040005c000402e0a8000004512000000002194c0001213000000eb2ac0000010400000008e0bc5f3f0000001d04800000004702a244240001d00000128202a400000000000e0000014c450005e000000000005c001206b084180844b0ec380c82b6d420000000002e05ca43d8000a000,
  0x268414d4490001507400000000e01d040c644844038310a43d228cc048f9148a8000bf000180c40000000000000c0df1a46b37c000600e00000084100b04a130000380e0b8840b4321dc0000000038000e000048100006d114310841c0f42e0ad00164250b8300001d000200dc59040430d0821644c05400040830000005c940001f05c18204000e02c000490004f03850040170d83700000038000b800000c1,
  0x4302a10c0e0b8171a83c0a4c50540e0491505c4510c4125c0e09c24060121402c000887000005c00000ca0001213c49000000f42f085241c441048320d4700000e0481f0bc301282f0f400248280403409c31294270004906010310ba05c1c20448164200d83c0001718c3017c29048101045710c2500000054202882d0f917048d61801500026094181145a080290c40009400249590000000083090211a412,
  0x48000800000000240001d01d0b4001040007c1705cb20c054074120f4000d02e038000dc12054002101d0002b148100482909c2f00000048004d0a207433000000c83f0a400000000001d09020040720b01d10c120752d090381ec0000028000003d4000001d0d833000170002e000170f400148632b43509060084200003600041040200380013c30528a9070e90000033c00110000001c09c780980000052,
  0xac3f0000009c6c2c0710742a0d0651701f0b41d15800070000488712449048000840000021000000000028d0a0000000000000001c8001044b2f4c3084570a00e1ec2b198ac148154343e05c182c00000038000c04680003817000000d8000a0001044f000000002b05c123e455000ce1882733835055c51e017468000a40000012000890a0001180005c000dc250d8003b09907d172a837164260002d0000e,
  0x72825524172043d08478094c90c0331bc1c17c200a8003602900082098000b00024c3c0542e0a4000840e0541d610300e02e05c581b400298360cc000ac2c001e3104b745c170b1d00004a080410b021040570cc1d0c47c000240802f074210bc1c0942d04033048440489305400038aa1984c0002e00015038002307a2542c040860000e000ed1280000000040000bc54049601540007c00074000605e05c38,
  0x2500000000270000000e1241d0f41209020060d01bc700000009c490a88b0c5540000038c2109c9f00064114120406d2600013c18190a8000103e82a00073314c33540067c340b8aa0941f09c001a812001c109020110c3494960fc2c3dc810c44810c770808a000150a0290000000090000320a82b4800000028060000601c0ac34250770743e0901c080650b0302a44f7302d114005b845074343248b08400,
  0x1306c1482045428080250b40e0902622c3305c5a0d4101705c0d40e2cc2407c0e240311a810158a9070120fc0e048452b83c0d03c224440016023c0e0d421074dd1a4170cc370001506087038593a000000150d00e0005600035054000ac3e0002f1d000094552402b114002f0000c8000001f054000a800114300003c0009d35c210ec000001f0a82e000000001f2f0b5000801102a12c4a000004845800000,
  0xc000000170001d000002dc3e2901c31c000a0281941f081470a8340a0001805b1bc0003800000214a0410381c1941d110b90d8260c0b50a8b12082a038370b5210401c1502411029168411904b0001f0b09179c410809a0d80e1d0290cc480a02d1982f368170c400000000001d31506038283983d2e1060c8000410900000048001cc2d30471294d3280002981d13000000350d4210b04f048c505c8f2dc43,
  0xac1d0000007c350544f0409d4941204027000120701f094000b8620dc00000270005e00035180000701525c1015c10000b60702d0489240c120c8000fc000380010c000842400000000981e4bb0c8fb1681f000000000008026000000b192114001505700000000002641c080000cc7a194740ec2c00000000000000e00000000330003705529234330c81d53417000001682f118000bc202782c0b8000c079,
  0x120bc45000210002c1281c05c3b1502a070380c82a114a50cc1d0001c001750003503897084f0000ac1519804046114000b0d2040380900e090260ac15054c3040182f8240d0181fc6d194c50005b0fc330013d4f000148b326817124300ac10080500ccbd0b0170a45e118003200009841000990000e1248f0001807021238460d42f000000403d0bc0e0001014800188001e000080560002a000000e00e,
  0x120002600013c0007c2e1ec580740004041000000002d000000c4280b012000150706c08000074310c80e0c8243ac0012c1d0b02114910040150e03e0a8000a40e000dc0dc0000000000330c4000a904001af198170600017c100482a000000000000000000000c80004038318001c800238100704f038120542a0ac660f800000370002e084550000016c1f00015000e90b8100b8261d82d0d4540b82e1293e,
  0x3613c00000001f42d0d81f0a0dd1592027c0036c0e0f40022c431701007c0015c0e00000074000017163000000000009d000100384c048000000e224aa040210b000094000000000000000490002e04800000100001507030048100946d0fc4a08420080151d0324e024060290b45f07c29070c20c444090480488c164100c07400059054152a446720004281c000320008b000000001c0b52b0481c0402a,
  0x9000048000b48f0d81f2f11459c100cc640000e10c1d000000844b000000dc340705807c00000000b0200bc28000000002a0001f2a0000386300036000121540017015084721cc1c20c100382020800080000e02d000860003e0a8003d40009c302305a14c7a00021038000003c05444040001a462588af05400000000c8000a010094000002c0002b0702a0700e048250483104029000c4000000385609020,
  0x486b040180a81d0a037000761f0250c40e254003480e0dc410541d09c210007a0f017038450540e14c27070100b09c0a8a7074662c8272ccb507000000000002c0000e0d0450c87500000128120845d07c3b09c1c0701d0412a05c35158450a8a90989a5bc56054120c45f120e20cc170b48208195394573b0270944c18025074380cc71290290c8371a4b31045b000170000004000150d90b43113000,
  0x3f10c0008400000000403c0482000000000001cc000000010c1c0000013c0e038170400007000090000982a40400000122ec1f00000054150545a0ed030554f1b825038150401f110151bc1d158100a81c3c8c91045b09c7207059124380c8dc28ca7074000b400000b610c000005c0fc1c0001004820170000a8460f031000102cc3215c50084170746007c501e034414460552e0cc302d0001d800,
  0x62c270400000018000002802e3040021c001f037038950001c000000540009c2f0c00000000000332a84b0002b104120380000000040100000000000000001e0002b4b51f0440d832070000001f098300002d000004004b0e0281f01d110550400e040890c41009845080ec0004a0a0001b8100e0000d5842c00008055054002ac0004000038000404f0740e00000091160b0101b80007c105242f048000b800,
  0xa8d20006c074000401c0005c0b82f2f01d150ff000000011f160000002a000a1000150542b0a0000001008415000000fc2b054440001000049048000007f074a900074000000000e1b08e1205d0982e164d50ec000e01700000094100bcbe0c8253ec000d46300000000b939c3824c0008400090252bc000000009800040370841000018190b20000e0b41d0001010c150cce707c20001382dd2b1e8000005d,
  0x1c054180a8320c8100758d09c717607936c2a21cc9220210d11903810128000c0240000005400040311b0550c8000003504000000000711b168120983b2481f09c00074100740041400000000805c194101ac1f1d85d0001d0c4260cc2a0a4170002a0000000048054c70bc71000100000005c000000011026168102248412cdc0bc0e00000000330001d000001040051800081ad0d40e3a0280982109415,
  0x290007605400040001b40e0a4480dcbe0a4000c012290851200e0002909c3c0843d0f0a8074272281d1989c000100c02a0a00e0001f0d80046000178860386a048200fc0008036070350853d0ac0e32c000003f0f4000006b0004b000000000005cfa074182d84554c561883c658c06f81712825000000b02a00107000df0740000000098ab10c00000002040000058000003d80007415000210007d31c1d,
  0xc82c0002b03800000e600010000000d0000001c048250d83e0001c00000000200a43c000c10009b04015000210380036c4f0003f000000c0000002c0000014829190211742e000376183206000000000a4430f80000000000351e99626c150a8570f015000330003213045000001405c12c2000000000000000000000000960f97c09c600747f0c435048300a4101fc2600000000d500000164100c44906043,
  0x3509c000000e040001241c33018000000c000000250488200000000001480026c002740e040ae1a8240c02407c1c168240382a168120b02c0540021d6b0002b0480004000000000000005c15070240d0e80801d0002d0c420000000003c0e0000e1760c8120001c2c058168264003c11812060372201c0b81f0605c0843d0a81551d3c0cc2107c580002104818000000a40012c00074270840034c00,
  0x40000900e0483c07cad0d8003d8000a83c080000000007428380a200000094000a0120601d0001507c000000010400284000a07a0000e0802503820038000003348c00554000000017400070590ec000c800119610401219400140330700e0a02e30c28049995d4dc0f42a0fc2c21c31040340ec1d0ac630cc2d7947d0fc2d0742e0cc15074322281028c0e054280ece605c270540007c001d83e0f40007c00,
  0x48000f02c6082f09902000413780000015000350ac00084c200000000000003663cbb09c00080210a02a1e8b900097000000605f000120990f000910003e3a400070150a80000012048410d0460841d0f01c04000084120385c0dd0b150000002d00035000340d0150019e0900e0544c1a4123082f07020158b8000001f4311b00008010174315a01c0843217c2f0981d148460b49a5781f0741805c4531443,
  0xcc000b41004033084690d4582182713c1f0382f2c17d038000816407c000c4a5000000400033c000ac0000083000000b417000000b01d0406f1101d0942012c171543d05c170540007435000000002123c1f080000a89e0707909412054120c84b070000a8003a42015c1f00000274a9038ef0001c1d8490d46d1c437094350482c09c240b0d816076084001302c040652c86c09c00000350008c0410f,
  0x320f6000280000010c00080000800000000000120803600000000000c455000000000003800000000d4200001d060b4070100011c0903708000048000a00000035040000003e358910003700021000200002600000080000a800038000002c1ec2d0bc0000000001970cc33070430c8550c05a1404c1fc172a0182f820110280ec120b00e3083b074170544f000000d80016cab07c3c070000000e0000000038,
  0x5c43000120d85e0705d1f0801fc380d02e000520002f080e11c02574832110200a4540002b00079000000002a0001200000070000d01d0000000012000360002c3102612c000001c224201d0000b4213187f548300987509c1011026040320d56e5e433084172042b038300001f00000074991bc1d268205141c0ac0004010000263402e0702c04145070100e08d448490b4550d84b35829090180a02a19834,
  0x2c0001718c1c1c4370d80000017000e20000025c300402c0b400080250c0000000000052001180a81d1402b124bf4502f0843517c000c80e0b42109c000541c0002100043248af04025001670f41d0000000033000630bc0007c000c4210006c0000000034000580005015d625400009c9d488290482705c330b8000000007000000240741f0384c0548f1d42c0c800000fe001240403505c2f2b8540b8a6,
  0x270b81d0013c0f80000000000000d80020800040000002512400000001d4000b0240b4150482b0381d438450984100089074311c83c0702e070320008c0d42d0a04a0419913c5e040000c03213c1f180104e424000000541f0dc1c080270482c048ba07c00000170000019800000000000009c000f4000f01f0000000000000183c018000000a000054000841015c200005c2cc5b0001c07000000000dc28,
  0x7d124120980017c2a1a80047c100001c6402a000480002700030074150bc3d0f46c0c80e564001600027812000287b42012c8b00000194cb000170f41f0f8003fcff110151306b11415054150001d070001600e0e01f0382e0ec2a054001b02a074150f4000c0122443b2641f12c8000030000004ac00048cd378ae248740f81509858070200e0240806900000070000c0001e8000002f0840018c52
]

private def field (pages : Array ℕ) (bits i : ℕ) : ℕ :=
  let page := pages[i/128]?.getD 0
  (page >>> (bits*(i%128))) % (1 <<< bits)

private def assigned (n : ℕ) : ℕ :=
  let k := n/278460
  let delta := field displacements 10 (k%4001)
  field tags 10 ((k%16381+delta)%16381)

def verified (r : ℕ) : Bool :=
  decide (bitmap r = bitMask (positions r)) &&
    (positions r).all (fun t =>
      SierpinskiOptimalFiniteRange.ownerHit (r+stride*t) (assigned (r+stride*t)))

def headMasks : List (ℕ × ℕ) := [(23,4178),(43,340798646),(29,6588774),(19,7558),(59,2323434605418366)]

def tailMasks : List (ℕ × ℕ) := [(47,18835637523434),(11,1594),(89,46407209737292398989844478),(37,12048781294),(31,1916651182),(67,3660145826484698782),(41,1867241186814),(83,1257535800131598351022014),(53,1235138021096878),(73,801827491959699061758),(97,13273208295288282532824480766),(107,1534246092520493449164376367102),(127,4624538610445492180189527913733283838),(103,216860567636961622674791858174),(109,131160268505048864256579317530622),(101,2182831581441917915888233737982),(61,2273613226524528638),(113,2086600993532990144149029168045694),(79,90262783041439694060286),(71,1904538357533391683582)]

def scan : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _m, r => verified r
  | (q,mask)::rest, m, r => (List.range q).all (fun t =>
      let r' := r+m*t
      if fastBit mask (r'%q) then scan rest (m*q) r' else true)



end SierpinskiOptimalBitmap

namespace SierpinskiOptimalBitmap

lemma tables_tests : tables.map (fun e => (e.q,e.mask)) = tailMasks := by rfl

lemma row_sound {e : BasisPattern} (he : e ∈ tables) {r t : ℕ} (ht : t < width) :
    (basisRow stride width e r).testBit t = e.mask.testBit ((r+stride*t)%e.q) := by
  exact basisRow_sound (List.all_eq_true.mp tables_valid e he) ht

lemma verified_sound {n r : ℕ} (hn : n ≤ bound) (hm : n % stride = r)
    (hp : SierpinskiOptimalFiniteRange.passes tailMasks n = true) (hc : verified r = true) :
    SierpinskiOptimalFiniteRange.good n = true := by
  by_cases hg : SierpinskiOptimalFiniteRange.good n = true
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
          have bad : SierpinskiOptimalFiniteRange.good (278460*(r/278460+32151401*t)+1) ≠ true := by simpa only [← repr] using hg
          have certified := SierpinskiOptimalFiniteRange.alive_of_failure (r/278460+32151401*t) bad
          have possible : SierpinskiOptimalFiniteRange.passes screenPairs (r/278460+32151401*t) = true := by
            simpa only [SierpinskiOptimalFiniteRange.passes,screenPairs,SierpinskiOptimalResidueFamilies.survives,List.all_cons,List.all_nil,Bool.and_true,Bool.and_assoc] using certified
          have member : (e.q,e.mask) ∈ screenPairs := by
            rw [← screens_pairs]
            exact List.mem_map.mpr ⟨e,he,rfl⟩
          exact List.all_eq_true.mp possible (e.q,e.mask) member
        · simp [screenRows,cls] at hB
  have hv : bitmap r = bitMask (positions r) ∧
      (positions r).all (fun t =>
      SierpinskiOptimalFiniteRange.ownerHit (r+stride*t) (assigned (r+stride*t))) = true := by
    simpa only [verified, Bool.and_eq_true, decide_eq_true_eq] using hc
  rw [hv.1] at hb
  have hg := List.all_eq_true.mp hv.2 t ((bitMask_spec _ _).mp hb)
  simpa only [← heq] using SierpinskiOptimalFiniteRange.ownerHit_sound hg

lemma scan_sound (n : ℕ) (hn : n ≤ bound) (tests : List (ℕ × ℕ)) :
    ∀ m r : ℕ, 0 < m → r < m → (∀ e ∈ tests, 0 < e.1) →
      m*(tests.map (fun e => e.1)).prod = stride → scan tests m r = true →
      n%m = r → SierpinskiOptimalFiniteRange.passes (tests++tailMasks) n = true →
      SierpinskiOptimalFiniteRange.good n = true := by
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
        SierpinskiOptimalFiniteRange.passes (tests++tailMasks) n = true := by
      simpa only [SierpinskiOptimalFiniteRange.passes, List.cons_append, List.all_cons,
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

end SierpinskiOptimalBitmap

namespace SierpinskiOptimalBitmap

def walk (leaf : ℕ → Bool) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _m, r => leaf r
  | (q,mask)::rest,m,r => (List.range q).all (fun t =>
      let r' := r+m*t
      if fastBit mask (r'%q) then walk leaf rest (m*q) r' else true)

lemma walk_sound (n : ℕ) (tail : List (ℕ × ℕ)) (target : ℕ) (leaf : ℕ → Bool)
    (Q : Prop) (hleaf : ∀ r : ℕ, n%target = r →
      SierpinskiOptimalFiniteRange.passes tail n = true → leaf r = true → Q)
    (tests : List (ℕ × ℕ)) :
    ∀ m r : ℕ, 0 < m → r < m → (∀ e ∈ tests, 0 < e.1) →
      m*(tests.map (fun e => e.1)).prod = target → walk leaf tests m r = true →
      n%m = r → SierpinskiOptimalFiniteRange.passes (tests++tail) n = true → Q := by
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
        SierpinskiOptimalFiniteRange.passes (tests++tail) n = true := by
      simpa only [SierpinskiOptimalFiniteRange.passes, List.cons_append, List.all_cons,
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

end SierpinskiOptimalBitmap

namespace SierpinskiOptimalBitmap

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

end SierpinskiOptimalBitmap

namespace SierpinskiOptimalBitmap

lemma checked_good {n : ℕ} (hn : n ≤ bound) (hbase : n%278460 = 1)
    (hp : SierpinskiOptimalFiniteRange.passes (headMasks++tailMasks) n = true) :
    SierpinskiOptimalFiniteRange.good n = true := by
  have heq : prefixMasks++restMasks = headMasks := List.take_append_drop 3 headMasks
  have hp' : SierpinskiOptimalFiniteRange.passes (prefixMasks++(restMasks++tailMasks)) n = true := by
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
  have hrest : SierpinskiOptimalFiniteRange.passes (restMasks++tailMasks) n = true := by
    have hsplit : SierpinskiOptimalFiniteRange.passes prefixMasks n = true ∧
        SierpinskiOptimalFiniteRange.passes (restMasks++tailMasks) n = true := by
      simpa only [SierpinskiOptimalFiniteRange.passes,List.all_append,Bool.and_eq_true] using hp'
    exact hsplit.2
  have hpos' : ∀ e ∈ restMasks, 0 < e.1 := by
    have h : restMasks.all (fun e => decide (0 < e.1)) = true := by decide +kernel
    intro e he
    exact of_decide_eq_true (List.all_eq_true.mp h e he)
  exact scan_sound n hn restMasks prefixMod (n%prefixMod) (by decide)
    (Nat.mod_lt _ (by decide)) hpos' (by decide +kernel)
    (List.all_eq_true.mp all_chunks _ hmem) rfl hrest

end SierpinskiOptimalBitmap

namespace SierpinskiOptimalTypeI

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

end SierpinskiOptimalTypeI

namespace SierpinskiOptimalFiniteRange



set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem bounded_families :
    families.all (fun t => decide
      (0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.2.2 ∣ 5*t.1^2*t.2.1+1 ∧
       10*t.1^2*t.2.1 ≤ 56121610 ∧ t.2.2 ≤ 1202134)) = true := by decide +kernel

/-- The numeric family bounds remain part of the extracted witness, including
when the masked input is composite. -/
theorem bounded_parameters {p : ℕ} (hn : p ≠ 1) (hg : good p = true) :
    ∃ a d f : ℕ, 0<a ∧ 0<d ∧ 0<f ∧ f ∣ 5*a^2*d+1 ∧ 5*a*d ∣ p+f ∧
      10*a^2*d ≤ 56121610 ∧ f ≤ 1202134 := by
  have h : p = 1 ∨ families.any (fits p) = true := by
    simpa only [good, Bool.or_eq_true, decide_eq_true_eq] using hg
  obtain ⟨⟨a,d,f⟩,mem,hit⟩ := List.any_eq_true.mp (h.resolve_left hn)
  have hv := List.all_eq_true.mp bounded_families (a,d,f) mem
  change decide (0<a ∧ 0<d ∧ 0<f ∧ f ∣ 5*a^2*d+1 ∧
    10*a^2*d ≤ 56121610 ∧ f ≤ 1202134) = true at hv
  change decide (5*a*d ∣ p+f) = true at hit
  obtain ⟨ha,hd,hf,hdiv,hsize,hoff⟩ := of_decide_eq_true hv
  exact ⟨a,d,f,ha,hd,hf,hdiv,of_decide_eq_true hit,hsize,hoff⟩

end SierpinskiOptimalFiniteRange

namespace SierpinskiOptimalBitmap

/-- All 25 canonical masks and a single congruence suffice for these bounded,
ordered witnesses throughout the finite interval; no primality test is needed. -/
theorem ordered_window {p : ℕ} (hl : 56121610 < p) (hu : p ≤ bound)
    (base : p%278460 = 1)
    (masks : SierpinskiOptimalFiniteRange.passes (headMasks++tailMasks) p = true) :
    ∃ x y z u w : ℕ, 0<x ∧ x<y ∧ y<z ∧ 5*x*y*z=p*(x*y+x*z+y*z) ∧
      p<5*x ∧ 5*x≤3*p ∧ u ∣ x ∧ w ∣ x ∧ (5*x-p) ∣ u+p*w := by
  have good := checked_good hu base masks
  obtain ⟨a,d,f,ha,hd,hf,hdiv,hnum,hsize,hoff⟩ :=
    SierpinskiOptimalFiniteRange.bounded_parameters (by omega) good
  obtain ⟨e,he⟩ := hdiv
  obtain ⟨v,hv⟩ := hnum
  obtain ⟨xx,xy,yz,below,above,offset,dv,da,weight,fraction⟩ :=
    SierpinskiOptimalTypeI.ordered_certificate ha hd hf hv he.symm (hsize.trans_lt hl) (by omega)
  refine ⟨_,_,_,v,a,xx,xy,yz,fraction,below,above,dv,da,?_⟩
  rw [offset]
  exact ⟨v*e-a,weight⟩

end SierpinskiOptimalBitmap


namespace SierpinskiOptimalFiniteRange

def widthBank : List (Nat × Nat × Nat) := families

theorem bank_size : widthBank.length=494 := by decide +kernel

set_option maxRecDepth 20000 in
private theorem bank_widths : widthBank.all (fun t => decide (5*t.1*t.2.1≤11845))=true := by
  decide +kernel

theorem bounded_cover {p : Nat} (nonunit : 1<p) (cap : p≤10^17)
    (base : p%278460=1)
    (masks : passes (SierpinskiOptimalBitmap.headMasks++SierpinskiOptimalBitmap.tailMasks) p=true) :
    ∃ t ∈ widthBank, 0<t.1 ∧ 0<t.2.1 ∧ 0<t.2.2 ∧ t.2.2 ∣ 5*t.1^2*t.2.1+1 ∧
      5*t.1*t.2.1 ∣ p+t.2.2 ∧ 5*t.1*t.2.1≤11845 := by
  have yes := SierpinskiOptimalBitmap.checked_good (n:=p) cap base masks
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

end SierpinskiOptimalFiniteRange
#print axioms SierpinskiOptimalFiniteRange.bank_size
#print axioms SierpinskiOptimalFiniteRange.bounded_cover
