import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1
import Mathlib.Tactic.Tauto
import SierpinskiCompleteMinimumData

/-! Upper certificate for all masked nonunits through 10^17. The restricted stock bank has
653 families. Values below 10^15 are included. The remaining expected exception is p = 1. -/

/-! Weighted divisors for every surviving integer between 10^15 and 10^17.
The bit-sieve and prefix soundness adapt the accepted finite R2.H1 proof,
Git blob 1c112edc1f5d3a5e5fbb61d2c9ce14f8a6f30292. The kernel checks each
residue bitmap and the divisibility tests for 859 explicit Type I families. -/

namespace SierpinskiEntireResidueFamilies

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

def families3875 : List Family := [(5,1,14),(5,1,9),(15,5,29),(15,5,194),(25,2,19),(25,2,329),(31,15,974),(31,15,74),(325,1,4094),(125,1,449),(325,1,129),(125,1,174),(50,6,419),(50,6,179),(310,1,29),(310,1,16569),(75,15,854)]

def mask3875 : Nat := 0x425024010852109429004a1480250a4212812108429080a1484250a400285210940908421484250a421205200942908480084210a4212852109429004a048425024210812109429084a1480250a4212810108429084a1404250a401285210940908421480250a4212852009429084a0484210a4212852101429004a148405024210852109429084a1480240a4212812108021084a1484250a40128521094090842148425024212852009429084a0484210a0210852109428004a148425024210852109429004a1480250a4012812108429084a1484250a400285210940908021484250a421285200942908480484210a4212042109429004a148425024210812109429084a0480250a4212812108429084a1404210a401285010940908421484250a4212852009429084a0480210a4212852109429004a148405024210852101429084a1480250a4212812108029084a1484240840128521094090842148425024212852009409084a0484210a42128521094280042148425020210852109429084a1480250a4012812108429004a1484250a401285210940908021484250a4202852009429084a0484210a42120521094290048108425024210852109429084a0480250a4212812108429084a1484250a401285010840908421404250a4212852009429

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
theorem checked3875 : valid 3875 mask3875 families3875 = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
theorem count3875 : ((List.range 3875).filter (fun r => !mask3875.testBit r)).length = 2938 := by decide +kernel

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

end SierpinskiEntireResidueFamilies

namespace SierpinskiEntireBitmapRange17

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

end SierpinskiEntireBitmapRange17

namespace SierpinskiEntireBitmapRange17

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

end SierpinskiEntireBitmapRange17



namespace SierpinskiEntireFiniteRange17

private def families : List (ℕ × ℕ × ℕ) := [(1,131,4),
(1,139,4),
(1,151,4),
(1,167,4),
(1,179,4),
(1,223,4),
(1,191,4),
(1,199,4),
(1,211,4),
(1,227,4),
(1,271,4),
(1,239,4),
(1,283,4),
(1,251,4),
(1,311,4),
(1,307,4),
(1,347,4),
(1,359,4),
(1,479,4),
(1,383,4),
(1,419,4),
(1,587,4),
(1,491,4),
(1,431,4),
(1,719,4),
(1,467,4),
(1,647,4),
(1,463,4),
(1,1151,4),
(1,727,4),
(1,887,4),
(5,1,9),
(131,1,9),
(139,1,9),
(149,1,9),
(157,1,9),
(1,151,9),
(167,1,9),
(1,223,9),
(193,1,9),
(239,1,9),
(274,1,9),
(1,241,9),
(1,277,9),
(293,1,9),
(337,1,9),
(1,358,9),
(1,394,9),
(1,367,9),
(382,1,9),
(526,1,9),
(454,1,9),
(409,1,9),
(509,1,9),
(1,466,9),
(463,1,9),
(347,1,9),
(706,1,9),
(499,1,9),
(761,1,9),
(1,727,9),
(1,1231,9),
(1,934,9),
(1427,1,9),
(5,1,14),
(131,1,14),
(149,1,14),
(1,137,14),
(163,1,14),
(1,151,14),
(173,1,14),
(191,1,14),
(1,193,14),
(233,1,14),
(271,1,14),
(257,1,14),
(1,277,14),
(317,1,14),
(313,1,14),
(1,417,14),
(471,1,14),
(359,1,14),
(373,1,14),
(1,501,14),
(593,1,14),
(439,1,14),
(1,543,14),
(1,431,14),
(597,1,14),
(457,1,14),
(467,1,14),
(1,641,14),
(1,487,14),
(1069,1,14),
(1,613,14),
(1283,1,14),
(1,669,14),
(1129,1,14),
(1,1061,14),
(25,2,19),
(44,2,19),
(32,2,19),
(1,110,19),
(1,167,19),
(184,2,19),
(1,262,19),
(139,2,19),
(2,151,19),
(253,2,19),
(2,227,19),
(526,2,19),
(1,566,19),
(5,107,19),
(1,661,19),
(2,379,19),
(4,223,19),
(1,211,24),
(1,139,24),
(1,163,24),
(1,451,24),
(1,331,24),
(1,379,24),
(1,499,24),
(1,955,24),
(1,739,24),
(1,811,24),
(1,571,24),
(15,5,29),
(5,74,29),
(1,110,29),
(1,139,29),
(11,22,29),
(310,1,29),
(1,197,29),
(223,1,29),
(241,1,29),
(386,1,29),
(281,1,29),
(502,1,29),
(73,5,29),
(1,458,29),
(1,487,29),
(1,661,29),
(49,11,34),
(1,163,34),
(1,197,34),
(1,367,34),
(191,7,34),
(149,7,34),
(31,37,34),
(53,11,34),
(83,11,34),
(1,1897,34),
(59,23,34),
(11,73,34),
(1,1523,34),
(8,73,39),
(1,382,39),
(2,271,39),
(1,421,39),
(2,466,39),
(2,778,39),
(1,211,44),
(3,131,44),
(5,107,44),
(1,519,44),
(1,563,44),
(1,137,49),
(173,1,49),
(271,1,49),
(415,1,49),
(179,2,49),
(317,1,49),
(1,382,49),
(1,431,49),
(5,127,49),
(562,1,49),
(565,1,49),
(311,2,49),
(277,2,49),
(859,1,49),
(1202,1,49),
(1006,1,49),
(131,1,54),
(1,151,54),
(139,1,54),
(239,1,54),
(293,1,54),
(517,1,54),
(1,367,54),
(347,1,54),
(409,1,54),
(1,421,54),
(571,1,54),
(671,1,54),
(1,907,54),
(1,283,59),
(1,519,59),
(2,233,59),
(278,2,59),
(337,2,59),
(3,274,59),
(514,2,59),
(489,2,59),
(1,179,64),
(1,307,64),
(49,1,69),
(95,1,69),
(1,262,69),
(181,1,69),
(1,193,69),
(227,1,69),
(1,331,69),
(394,1,69),
(509,1,69),
(2,307,69),
(710,1,69),
(779,1,69),
(1561,1,69),
(31,15,74),
(53,5,74),
(95,5,74),
(1,281,74),
(127,5,74),
(1,577,74),
(201,5,74),
(32,58,79),
(1,458,79),
(4,157,79),
(1,379,79),
(2,233,79),
(1,151,84),
(1,571,84),
(27,67,89),
(298,1,89),
(681,1,89),
(1,694,89),
(1,263,94),
(269,1,94),
(389,1,94),
(457,1,94),
(551,1,94),
(1,545,94),
(739,1,94),
(1,277,99),
(2,193,99),
(4,271,99),
(113,10,99),
(35,19,104),
(1,499,104),
(341,1,109),
(313,1,109),
(422,1,109),
(886,1,109),
(3,394,119),
(1,223,124),
(1,347,124),
(110,1,129),
(325,1,129),
(239,1,129),
(277,1,129),
(454,1,129),
(449,1,129),
(79,10,129),
(11,33,134),
(3,131,134),
(311,1,134),
(23,23,134),
(713,1,134),
(41,29,134),
(199,2,139),
(2,271,139),
(41,19,144),
(19,43,144),
(11,33,149),
(211,1,149),
(1,417,149),
(1,566,149),
(509,1,149),
(137,6,149),
(807,1,149),
(6,173,149),
(1,277,154),
(1,431,154),
(2,151,159),
(4,157,159),
(1,131,164),
(49,1,174),
(125,1,174),
(1,139,174),
(415,1,174),
(223,1,174),
(1,661,174),
(1,313,174),
(995,1,174),
(1,487,174),
(1169,1,174),
(50,6,179),
(124,2,179),
(1,501,179),
(2,349,179),
(482,2,179),
(1,331,184),
(131,1,189),
(1,151,189),
(779,1,189),
(1,907,189),
(814,1,189),
(15,5,194),
(1,543,194),
(1,737,194),
(19,71,199),
(1,358,199),
(1,163,204),
(1,571,204),
(1,167,209),
(241,2,209),
(313,1,214),
(757,1,214),
(971,1,214),
(4,271,219),
(61,22,219),
(1,179,224),
(1,421,234),
(1,191,239),
(1,669,239),
(1,439,244),
(121,1,249),
(370,1,249),
(59,10,249),
(626,1,249),
(107,10,249),
(958,1,249),
(785,1,249),
(167,1,254),
(341,1,254),
(41,11,254),
(1,457,254),
(88,2,259),
(319,2,259),
(199,2,259),
(458,2,259),
(4,191,259),
(1,1502,259),
(1,211,264),
(1,753,269),
(157,5,274),
(1,223,279),
(1,227,284),
(1,809,289),
(121,1,294),
(173,1,294),
(1,1117,294),
(88,2,299),
(1,239,299),
(121,6,299),
(257,2,299),
(556,2,299),
(503,1,309),
(81,59,314),
(1,251,314),
(1,879,314),
(5,127,324),
(25,2,329),
(457,1,329),
(786,1,329),
(859,1,329),
(157,1,334),
(491,1,334),
(1,271,339),
(97,5,349),
(779,1,349),
(11,55,354),
(41,11,364),
(526,1,369),
(950,1,369),
(1,1047,374),
(1,307,384),
(1,691,384),
(11,139,384),
(7,163,384),
(1,311,389),
(422,1,389),
(4,394,399),
(1,727,404),
(319,1,414),
(877,1,414),
(50,6,419),
(193,2,419),
(43,31,419),
(61,19,429),
(1,347,434),
(125,1,449),
(193,5,449),
(131,1,454),
(23,23,454),
(11,22,459),
(1,367,459),
(110,1,469),
(359,1,469),
(761,1,469),
(1,383,479),
(6,157,479),
(526,1,489),
(335,2,499),
(1,898,499),
(173,1,509),
(1,934,519),
(457,1,529),
(32,2,539),
(19,43,539),
(167,1,549),
(601,1,569),
(485,1,574),
(1,463,579),
(8,73,599),
(502,1,609),
(821,1,609),
(1006,1,609),
(95,10,619),
(55,67,624),
(1,1123,624),
(725,2,649),
(95,1,654),
(313,1,654),
(967,1,654),
(1646,1,669),
(97,5,674),
(571,1,694),
(59,10,699),
(401,1,709),
(95,10,729),
(563,1,729),
(67,30,749),
(313,1,749),
(239,1,774),
(1,619,774),
(1,643,804),
(411,1,854),
(443,1,854),
(75,15,854),
(124,2,859),
(1,691,864),
(193,2,889),
(211,1,894),
(797,1,909),
(19,43,924),
(1,751,939),
(4,223,939),
(35,43,944),
(7,131,944),
(53,5,949),
(31,15,974),
(1335,1,974),
(44,2,1019),
(431,1,1094),
(41,19,1109),
(35,19,1119),
(733,1,1134),
(269,2,1169),
(845,1,1169),
(1,947,1184),
(1,971,1214),
(319,1,1229),
(538,2,1259),
(382,1,1329),
(687,1,1334),
(359,1,1374),
(557,1,1374),
(509,1,1449),
(121,6,1469),
(211,2,1489),
(211,1,1494),
(199,2,1529),
(19,43,1584),
(131,1,1589),
(241,1,1669),
(317,1,1709),
(687,1,1769),
(139,1,1789),
(1121,1,1854),
(452,2,1859),
(562,2,1859),
(859,1,1869),
(613,1,1929),
(457,1,1974),
(485,1,2049),
(881,1,2049),
(55,41,2074),
(293,2,2099),
(706,1,2169),
(239,1,2214),
(335,2,2249),
(157,5,2249),
(281,1,2269),
(341,1,2289),
(313,1,2289),
(422,1,2289),
(538,2,2299),
(503,1,2369),
(181,1,2374),
(2237,1,2469),
(537,1,2534),
(773,1,2694),
(370,1,2749),
(526,1,2829),
(199,2,2849),
(1153,1,2949),
(95,5,3049),
(173,1,3054),
(845,1,3054),
(601,1,3174),
(61,19,3399),
(193,1,3449),
(311,1,3609),
(467,1,3709),
(227,1,3734),
(137,6,3779),
(269,1,3849),
(49,11,3884),
(319,2,3929),
(233,1,3934),
(325,1,4094),
(191,2,4099),
(8,541,4439),
(67,90,4499),
(1346,1,4509),
(53,11,4544),
(61,22,4599),
(283,2,4739),
(359,1,4809),
(415,1,4949),
(31,37,5229),
(239,1,5289),
(341,1,5334),
(127,5,5449),
(617,1,5454),
(821,1,5534),
(44,47,5759),
(1367,1,5789),
(131,1,6129),
(761,1,6174),
(778,1,6189),
(113,10,6449),
(1059,2,6449),
(179,2,6539),
(302,1,6609),
(773,1,6654),
(37,37,7449),
(1439,1,7454),
(271,1,7494),
(626,1,7869),
(149,1,7929),
(293,1,7949),
(454,1,7989),
(725,2,8099),
(422,1,8169),
(223,1,8574),
(733,1,8694),
(1185,1,9374),
(786,1,9389),
(131,1,9534),
(139,2,10169),
(1447,1,10174),
(173,1,10689),
(347,1,11149),
(633,2,12179),
(950,1,12229),
(149,1,12334),
(785,1,12374),
(278,2,13099),
(583,1,13174),
(281,1,13614),
(157,1,13694),
(131,5,14794),
(401,1,14889),
(626,1,15189),
(409,1,15489),
(277,2,15659),
(745,1,15949),
(779,1,16054),
(310,1,16569),
(814,1,17529),
(415,1,17574),
(577,1,17709),
(184,2,17819),
(958,1,18429),
(229,1,18729),
(713,1,18969),
(233,1,19389),
(526,1,20049),
(807,1,21854),
(257,1,23589),
(211,1,24734),
(517,1,24749),
(157,6,25499),
(681,1,26054),
(271,1,26229),
(571,1,30189),
(239,1,31734),
(562,1,32229),
(1111,1,32654),
(253,2,33689),
(409,2,34139),
(313,1,34989),
(617,1,35249),
(257,1,36694),
(191,6,37739),
(614,1,38469),
(331,1,39129),
(489,2,40529),
(671,1,41689),
(274,1,41709),
(1130,1,42849),
(502,1,43449),
(779,1,43974),
(1096,2,46379),
(298,2,46739),
(293,1,47694),
(542,1,50649),
(383,1,52389),
(397,1,56289),
(761,1,59094),
(1297,1,62769),
(346,1,66509),
(1294,1,76809),
(373,1,77294),
(386,2,78419),
(471,1,79229),
(499,1,88929),
(431,2,97769),
(1875,1,117974),
(597,1,127289),
(499,1,138334),
(526,1,153709),
(677,1,163689),
(691,1,170529),
(571,1,181134),
(723,1,186689),
(607,1,204694),
(2369,1,209409),
(643,1,229694),
(661,1,242734),
(849,1,257429),
(743,1,306694),
(933,1,310889),
(1059,1,400529),
(922,1,472269),
(941,1,491934),
(673,1,1929),
(277,1,2974),
(709,1,14),
(191,1,1414)]

def selectedIndices : List Nat := [77,98,99,106,125,140,145,150,172,192,194,227,241,250,294,295,328,359,396,420,428,504,559,601,660,682,707,725,730,761,773,1,54,75,95,101,105,116,134,171,189,210,224,242,273,299,300,327,336,375,388,402,419,451,454,484,493,508,583,586,691,742,840,855,0,62,78,81,97,109,144,153,155,197,231,244,259,277,306,318,333,360,376,408,437,453,492,498,506,536,548,649,667,701,749,802,837,849,858,6,9,17,19,110,119,127,148,235,291,380,564,589,650,720,820,828,53,85,92,275,364,449,588,678,716,748,784,4,18,22,44,139,151,157,164,206,276,282,417,521,540,569,734,13,107,166,421,579,592,703,711,737,755,767,785,853,16,270,572,618,684,709,149,245,461,473,638,60,117,225,243,287,293,341,425,499,509,547,635,670,743,811,817,58,88,93,215,272,345,369,414,416,448,577,741,772,228,429,430,478,549,623,704,714,143,251,3,14,43,123,137,207,366,399,486,516,598,632,723,12,69,260,268,537,552,718,48,365,465,672,677,82,735,42,135,604,708,213,261,386,397,411,582,630,234,422,745,764,7,557,133,319,410,789,787,200,344,23,34,247,249,374,560,808,21,315,335,354,553,738,311,565,538,543,24,178,377,562,634,663,671,700,222,848,182,515,64,2,36,67,160,173,180,280,614,628,693,41,80,323,675,728,372,68,113,464,591,798,5,463,673,128,281,108,659,129,490,289,610,771,616,809,179,406,49,648,488,73,86,288,807,822,832,839,114,163,351,522,45,356,384,699,854,856,154,715,845,152,186,587,70,115,799,27,52,431,501,830,621,76,252,760,570,8,442,674,705,94,626,240,257,575,55,296,401,469,615,255,640,778,813,371,398,768,812,185,759,39,265,769,851,370,30,793,63,340,146,418,32,405,676,441,777,459,320,593,130,687,612,11,597,111,788,290,688,28,409,683,841,824,121,825,829,15,379,657,776,329,558,25,373,568,814,38,233,216,792,555,286,476,712,90,637,307,162,585,567,698,836,26,654,74,10,719,20,348,639,556,757,633,645,753,766,204,846,266,756,423,850,603,571,413,159,363,481,72,258,326,636,79,746,833,842,641,774,468,303,752,100,561,595,193,330,581,297,183,324,426,689,619,195,732,452,690,65,617,278,744,256,120,602,706,747,158,383,655,188,584,218,221,391,208,29,304,209,40,831,446,750,629,325,230,843,198,118,608,796,661,50,727,59,566,857,733,810,316,202,819,177,697,248,722,102,279,599,669,350,205,779,511,520,66,156,782,138,400,724,613,83,794,460,541,309,91,821,343,529,358,805,483,692,168,444,292,686,84,844,191,514,184,438,653,203,169,342,791,647,254,646,176,622,780,220,624,331,758,201,729,816,395,775,726,199,801,477,609,806,424,246,551,415,497,763,834,310,797,381,800,382,494,754,681,525,607,544,835,852,795,790,590,847,596,781,526,827,702,838,713,731,574,285,679,161]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem stock_index_identity : selectedIndices.map SierpinskiCompleteMinimum.familyAt = families := by decide +kernel


private def validFamily (t : ℕ × ℕ × ℕ) : Bool :=
  decide (0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.2.2 ∣ 5*t.1^2*t.2.1+1)

private def fits (n : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  decide (5*t.1*t.2.1 ∣ n+t.2.2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem all_valid : families.all validFamily = true := by decide +kernel

def good (n : ℕ) : Bool := decide (n=1) || families.any (fits n)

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


private theorem sub3850 : SierpinskiEntireResidueFamilies.families3850.all (fun t => decide (t ∈ families)) = true := by
  set_option maxRecDepth 20000 in decide +kernel

private theorem sub1936 : SierpinskiEntireResidueFamilies.families1936.all (fun t => decide (t ∈ families)) = true := by
  set_option maxRecDepth 20000 in decide +kernel

private theorem sub3875 : SierpinskiEntireResidueFamilies.families3875.all (fun t => decide (t ∈ families)) = true := by
  set_option maxRecDepth 20000 in decide +kernel

private theorem true_of_mask_zero {k Q M : ℕ} {ts : List SierpinskiEntireResidueFamilies.Family} (hq : 0<Q)
    (valid : SierpinskiEntireResidueFamilies.valid Q M ts = true)
    (subset : ts.all (fun t => decide (t ∈ families)) = true) (zero : M.testBit (k%Q) = false) :
    good (278460*k+1) = true := by
  obtain ⟨t,hm,_,_,_,_,hf⟩ := SierpinskiEntireResidueFamilies.lift hq valid zero
  have full : t ∈ families := of_decide_eq_true (List.all_eq_true.mp subset t hm)
  change (decide (278460*k+1=1) || families.any (fits (278460*k+1))) = true
  apply Bool.or_eq_true_iff.mpr
  apply Or.inr
  exact List.any_eq_true.mpr ⟨t,full,decide_eq_true_eq.mpr hf⟩

theorem alive_of_failure (k : ℕ) (bad : good (278460*k+1) ≠ true) : SierpinskiEntireResidueFamilies.survives k = true := by
  have yes {b : Bool} (h : b ≠ false) : b = true := by cases b <;> simp_all
  have h0 : SierpinskiEntireResidueFamilies.mask3850.testBit (k%3850) = true :=
    yes (fun z => bad (true_of_mask_zero (by decide : 0<3850) SierpinskiEntireResidueFamilies.checked3850 sub3850 z))
  have h1 : SierpinskiEntireResidueFamilies.mask1936.testBit (k%1936) = true :=
    yes (fun z => bad (true_of_mask_zero (by decide : 0<1936) SierpinskiEntireResidueFamilies.checked1936 sub1936 z))
  have h2 : SierpinskiEntireResidueFamilies.mask3875.testBit (k%3875) = true :=
    yes (fun z => bad (true_of_mask_zero (by decide : 0<3875) SierpinskiEntireResidueFamilies.checked3875 sub3875 z))
  simp [SierpinskiEntireResidueFamilies.survives,h0,h1,h2]
end SierpinskiEntireFiniteRange17
namespace SierpinskiEntireBitmapRange17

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

end SierpinskiEntireBitmapRange17

namespace SierpinskiEntireBitmapRange17

private def screen3850 : BasisPattern := ⟨3850,SierpinskiEntireResidueFamilies.mask3850,151,
  (10440103880185943046544594580312890046264657546318385101086208982676948897880389824987983228541769706507601554837257431797743246145931523772611819355566832476538492709258877783545740202864138098697071127740218289878347709737185406405520966644400981314225907870876619292324372859007071099034747220700968819613269589212669801279705050214225364691165787062462596000782682974162767076856446180549150269880263601908138600544910166675054753206939434846810140833976453820069429613868080170182539508640493545259340332323501988057540656894553777467543456613265098628618413782108928929143666774612227824511014772792751603410479482442636880645552724338453816447859377445685959143419910812863928150786657379077529048158142678752269721251302420491139575785082576167544267986010445435669670601988842407257028556388420315769266987592884477776197999302187521220215707425502198610412601791577375031538725329143206124439510176243509402083632169378870847612556743647124947761680303010925668746971177593060756366431127655589791255734781377115552759340452258776715637092601392122311864889634583571426796702422865892183949065963797122389824058257334715608231461980232431294219273 * ((2^15400-1) / (2^3850-1))) % 2^15114⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 50000000 in
private theorem screenValid3850 : basisValid 32151401 width screen3850 = true := by decide +kernel

private def screen1936 : BasisPattern := ⟨1936,SierpinskiEntireResidueFamilies.mask1936,1625,
  (2285325155171654306883557053173448936328267684623598678309461933889859608248810845006755584315198149312239748012505807330425722391637032342872910052297012791598559088888627936196183134605870671791017660763082481166386626273673335261828517919228689379731024768094384040913087174408376339567017756641759232420786922107945755413191079700634569440549644328669401157524933401760983465155977643382299354076095910161190697738299667147833745390594984587270024549015199321183225301652361431594429362341133118342974753192354282905377826502884097261384657110037140336592682692316540296589433215 * ((2^13552-1) / (2^1936-1))) % 2^13200⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 50000000 in
private theorem screenValid1936 : basisValid 32151401 width screen1936 = true := by decide +kernel

private def screen3875 : BasisPattern := ⟨3875,SierpinskiEntireResidueFamilies.mask3875,2851,
  (10034650649676661246153271688360144853549963634738712228894169158319946914509843848960788231995494648482638376119802533866120330938569395054892570691682646941849525651244296206782632611024530168294105756422259782028141581972972821887525093165839809489795268618078115260457566836979938208091190059091957105453620064820134724315312980824001234340804439578969532919978062671167026594772613764047874867035399252149250743768558326128657779238169448991166071144463762460247014307335048954508887408885061047426736557510900916474852113142141190485616081267485895560096840861628933606911809239621267409998210243673909443081737722033014579280738123540352182446478847426630451389321266888271423277952381546063295425523745473788841483663849402672103946066780007154198724024746640839505306726417209818490307957723482231822510596759285941618917592415244022865688700606340423476756150043847405879970228149463004120777983424301023539039749697984954268036277636448758833292745904381332481492704043326858265347407119840423027384382849247784109820309161031103021082499566367443314109791974641794059925009917167632234498291074380227124568388111156333200606290720897361360762859746788393 * ((2^15500-1) / (2^3875-1))) % 2^15139⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 50000000 in
private theorem screenValid3875 : basisValid 32151401 width screen3875 = true := by decide +kernel

private def screens : List BasisPattern := [screen3850,screen1936,screen3875]

private def screenPairs : List (ℕ × ℕ) := [(3850,SierpinskiEntireResidueFamilies.mask3850),(1936,SierpinskiEntireResidueFamilies.mask1936),(3875,SierpinskiEntireResidueFamilies.mask3875)]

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
0x5008010002500002000020180000800000010040001c0100000058020040100001000060000100001008000000104c000280401001010020080301801004060040000400000030240200c0001800000030000100000010000680401c00010020200001c0601c00004030100000c0401401018020140000806000010000201400000010180003404028000080200000030000000000c07000020000000804,
0x40000004000020240a00401004010080a014040080000800004020080000c000280c00c000140400000000040000301c0500400008010000000c0402c000000d018000100001802004010140102404010080040000c01000000040000800000050280500004000050001600400010040040101c000000000001038040000000c0000401018050280001c00000140080000801014020000500c0000001,
0x10000101c000100000402000040080b000020000d00400004020040000c040040d000000000901c02000000040803c050100801403000070040005c010000101c0900c030040000c0001000028000000900803000000240200000014050000000000004020000b0100103c02000000040000004010020000700c0100400000000000a0500000c010580003800000000080500c02000040180000400,
0x409000010000001001000030000801001004230000100401000020000501001038010180b03c0801800000020000c00c000300200805000000080407c020000101400018010080002404008080040103c000000500801024180100000c000040000c000000200002000000080e0040002c090000300c00004000080000c0e00801030050040101c00024050080000006000000001000c03008010040100805,
0x8040180100c010001800c020200702c0f000050040101008000000000102c02000030040f000090100001c04000010100c01801000070100200002000070000002c000040200c0100c0000000000010000400002000010000001000014000380008013004020400103000018020000600400004000000300805014000000c00803000010200000004000080000500800000060400300801000010000a00001,
0x280005403000010400000000014040080002001028000080300001018000000100c05000020040b004000000003008000000100000403020000000100006000050000501401000050000000001000000380000001008010080001000014010040401c0100000000010700400000014000000001c070000100002004000080000009004090200300004008020140a00405000000000300009000000100102c01,
0xc0100400030070080001403000020400000801000070440708c0001000004010240901000000010040f05400010020000002000000040240c0340100003004020100100802010000000004c010080a03c0d0040100c000080300000000000000000800000000000a04400008000000202c000000101c0100402008050040001800004080080102005004010080001808000010180000809000060080100c02,
0x1c0300c00000090400102801004040040b000000000601007000040040000c0000c0600000000000100000c0305400014040040100009000080000101c0300000010000000000403000000000c0040000c050000501403000000040001800004160080b0080601c020000000004004030240200c040340100c0001001000000080000c030080100401024090200200002008020000100c00000060000102003,
0x700c00000020000101c120000000401008000440100401000000000801001004000000400c010000f004000ac000000900c03000010180100401068030080900c0100c01004000040300c0002c000000000002018160041201c000000500806004040040200c0401c0000400000020100201000004020000000403008040440101400020010100300c010240600c000080000c0000c0a000000400500013,
0x302800004000240200c05000010080a008070000200401000020180200006014040000b0040101c0500807008020000101c00000050080102000008020680602000034010240005c04000000000300002004020100001001000010000001016000010000000c0000807018060140701800000060000200021000020000000008004150100001000008000000000c000101201c030040102c000640000c00,
0x4060140303c030100102c05034020080700021000080040001c02054040000800401000000000101c0700400004000201300003008030200101800010020080000006000070400500c0001001004080000300c000100e0080303407014000000e000000b00600808000020080003800030010040101c0200001004010000301c00000000040900801004000040e000010100600c0101c0201c0100c0405414,
0x803004030140a0040000c0500c00030030001500c100000000000014000180002c02004030080000401024010140900401004090040100404010000300300000020020180000c030001d0000200c05000000600200c050140201c03008030080000401000050000003000010020340f024000000100003008140000000c0800c0801808008000100200001000010000000000048020040e0200b0080000000,
0x800008040080200404060010000000c130040000404010010240104c0f03c020000a000050040600001010000000200401004160000400001010030080000c010000501c00000090000000800054060180e00400044020000000006040030140504c04000040001200000010000080000c000140b0000000c050000401c0000c0000000014000000001c0d0000b0080003800004000680000c040040103002,
0x100000006000010000000400000000000900001000040000000000030010040e0000201c0000c000000b0000100c0101401024010280200012018020000700c000000b000000200f000180240e0000801c0501400000030102600400008000080100c0e0040001402024090040300807024020040202c1700c03004040300000c01000070280d0001600405018010180e008010040101800000000000b02800,
0x540a00c180080300800020000040401c1001403024000000200000004050040e008040100500c0301000000030080001002044000000202c030000402001050070000106c0501003004010180400001000010000300c020240001c0400000004000000e0140a08407004010140e00812004000240000803000020000000003004010100001c04008000000100400000000080900c0003400014010340603c00,
0x4050000503400004000200000806018010080400001014020440100800020000280001000004030040001c01000010040201c0a020000000401c090000001c16024030200300010000070100200c0804c020080305c0c0140e0040400003008020000101406014020000000000030040000b00c00014080180b01c1400003000060040002400000000200409c0101005014020340300411000010100200010,
0x540b0200500c000280001c0700c030480001000000030000e00005000010000000c000000f010000040000400010120041100c0001c0201c0100c0301c020300301404000050000a004000080100003000050100600c040100a03006008010000000000000080000100000000000200404803004010080202c190001502c000100001000008010140004406030130140901c0000800000040280f010000040f,
0x2014000780000002004020080201005000020140400c03024020040300c00008030500001c070000501805014000100102c0001801000050300400c02020010080f0040700000000170080000807000010140309c060000d000010240000c0103c0000c0000416010000040900002000030000100000004030040d00002000000000100400004000001f000040180005c050240503802004000180600410,
0x1c010040a00c0000c06000070000500803058030140001c040000500c00018010300200001050050000100800008000400200005030160040400000050020000102c04034040000004c0302404000070000c0080400c0500802060030080000401008020040200006028060040400009030020000800c0000016004020040000c000000f01c0300011004030400102406000000180000400014010141206803,
0x4000001701c000700f024000500b0040100400040000200600000010000140400001074030a8070000501807018080000c00000000000000100400008010080d0140400800000010000e0000d00c140100e00000008050080501c00008010100303c0002401000010280d0000000801024030040c0040200008008120080001003038020080402003000030180400c0000000020070081d004030000201416,
0x40d0000000401010000040300401048050080501406004040000b00c030700b00001014010080008401000030781a01c0001011004020240001003000060400300000018010081500c0000400058000040602c02060000040300002074010000600c0000000028010080f0000704c00008060000d0400101c0601c03000000041201801000100000002001008090000400002000050100a030000000000001,
0x20000040100400000040480a00000000030000301c0301c0000000000010080700807000090140000c0000804004150000b0440400002004000140200404028000080f0100e00803008030140101006008000280400c0000821058030000202c030480105801008060000300c0000804010050000102407018020140001002000010040001c0102000084000240200400010010340102802048060380000001,
0x5040000000c008020100400c020540300801000110040800005000040080000c030040200c07004010000e008290800c00c010100901c03000040000c01012004010181001404000030140808c030000b00005038020140401c1000401004030080e00801044090040201c040180400801000060000c0640e0000004806000000140000c02028110000000009008180440000801000060201e0040308808,
0x100100000010010000b00005004040100600002008000040a0100600c090000000005000010040100c010040a004060040900c000000200c000000b00005038000000000801000040300700000004000000100006000020082201c0000400010190040000008040050040000c0200c2e00001014060040e00801000070080e0280700c0004804018040140006001000050080f00000010020540c0301003405,
0x80006c030780a000040081800c0800c00000010000301c0100800008020000401c000000100000024040280b050030000301803018000040000004000000042b0040200400000000140000c0000c0b008000000601c030080300011020010180202c03020000080101c0002401008010040001c030180600400014020000a000080680e0040004c0401c050000305c1600807008000100f008020000301c00,
0x84010180a00000000010140200404000030080106403010000000300c28110020000107029004090080c0141d014030000b000070101b0300300c060140d0000b0000000c000001f01807018310140800018024010000000c08044000480300801034000180900c0200c0002c1002404014010180300400010020180103400008000380105000008030000000015004050080201c05000010000205006,
0x2000100340000002040230000201c1204807038000c4030100303403010020040101c050080802c080041c0380602c0e000020000700c000001701c0702c1e004040040400800018050fc010480106c070040500006018000000001003000110100102403014090000b06404008030080204c06010000000002406000050040000c030040f000000081e0001002403030050140500800008000480b00804,
0x20000409402004060100106c120041101c0b0141302c030080801c080000c00406038080081303401020020040b0040402000000010080200408000020000200c0304c000400202c010080003812000000c000000010281101c0000c000580000809008070000500001010020000101c000080000000028100080907c000200400c090382003c020000000004070040080603801024030040200401,
0x8140001200012050040300204c000a80a04814000020000001814040030041906c0303000000020000600000008020340000c1c00c0401811050020200809407000000080b0040700403008240082b0141701806000000040600402004000000c02c04000000440e04c070100d0001001403020020180100c0300840004100000205c08004020282300800034040000a0180006c000282703c1f050090000d,
0x100241403c0603001000000000201005000020080401c000040a090030100f01801020040040001010000050901a038030383d00000008000540c0000000808004010080900404004000480003c2200c0700009000020241300800004070000000407000020040601c00000000180402c2801c09000020040500c000300c02c000080200003028000001500002000051540a0200700c030041a0180100000,
0x4c020040102807000000300404c020100000408004110000f000100183b00400008000000c14c0b008000000000014018190080300402054020140000806018000085800403024000100700400020000240c000020101500c0200408000040140a00c0d0140d00400008070180203c01000090a0010000200404000000041c00004004250200600c040140b008000040e00c000300303400030070040100002,
0x600c000000801004018180001c024080080f0040400800000020140800417010080480001c010200f]

private def tags : Array ℕ := #[
0x240000b0000058b0002520000001af00076270094dc000026524c00384003bc0010c002002011d59001390005c17000010312bc6e0c0827c9543e04a6c400000005040025ca3001e890823088000006e000190b400000ee69a5f36400000210bc27000461a8214943c10549001220000062c006d4001a5a24454500000000301a4007d875058dc29c003d86062400078f154c681088b35c2970c002a9949247b,
0x6d2c868010dc28806910006d84519ce94ae50000001a000000082780052c450000091000000dd26548000ff5e84400000000000000015800488fe1e400000273d80008000334000014525001000002d80000148314930c14833c410d857270c809407618300006f000363b4000000000000094000853d00000000000000092442970002a8001a4008c12b19ca8000000ac00001581e0357794c0000000000,
0x288270451c52068038680000000149000680026500086000520006c010cf0ac6b38c0091c0011c28000fa144cf4184d0000027400000680006c0a4420b0004bc4200400340fa000001ad36894740000000000000000000000000390dd374b0374bc0046b1cd5f1045042cc7014004408805c4f29c000015b00000264001140b4c40a7e0cf0746731c2554de60b099138b71d5a32acd000069004c00005d005be,
0x1340013c00384f129000000001bc003bd421a80008000000b7000741ddc0130680d59a1d4dc4a0c7008423bc00000480002138000138bd0d83b0740019c0000000000b90c80d35c6b094001a4a7000000024a0740011400165ad010002200f158000009c0840012c74000002c8df14c0d9a80600000180002400d52c4b0000070c000000016c004e000000c2000aa2f0f8115281145433c00000000f85800164,
0xc0007031000000a8020000041c1b4d4bc08437000000009c000001dc000ec020000028c00274c932c0010989098727e1856500000000000000b80001d68118e1280e752162140738108738ced3c5c5000d970c001ac431ecf8564ad0a027028471b12144d2c290dd4dc00270692f0000d1a8000bb3a42f0020006400000f3118000002647000114e70b8940bc08270731a0600004815023000000d4006b42d,
0xe4891d97325c0008db30848832cc537482000496588500048050684d8000010c22c0037c06110491a03311d94000c5650000008661184415c70000000059000e11a13a0011504c0186922084006c8e911d17249c227c00144001a000000003300000000000931480000022000425e007035482ac2e1718b705ab27637824671a0003a403504700026e0000069c001e0d6000d05fc005b42f0800c0000000010,
0x18ab1d90f62c0047938324cf6e4031240b924fa1b06267458268007990d0009c000e687c12318f0274005219a6881b2dcdc1402400086000000f8bb0000000000000000840016800000000000000000018092641345d1e539710a594230004bd1500000002370019600000000001a000000001a05d75c759a09900000000005200036400001b6108001cc002983e001001b00e4acbd004ca0052d2de4e000d0,
0x8340012548000cf00000000e2000000005a000001a0001a000000945b06800057000c1000453709d08c24370ab000eb5c400000000000000099000000000c4a01910df3435ad2dd153400009cb8000222e4734c49a000010000000181000004bc6c1a4362b020000670f1fa385496e4999181732c0000117488291b0270900019c2f00013008005e00002c50001850000074c3b0e0c6520d809a16088e41a005,
0xa411020b50015600000019a70348d00125001da00000434001b0001b1f26bc687bdb9884a52b4ca0cc3f0a4bc2a8004ac003e0001a082084a400000000cf6d89c5083e0000052468180506c4dc1b0c7000c20000700c000002733c000c4001ac0100008000ad7b04144c853760d5a86d42c6856000001ca6d8000000012ca30244a47149391774a84d0001b000000000029c6c5d800399ee1161b000003b8d0,
0x21c082c0b23753137c8001954218c90012a444001b09700000859910000000d27114352f4004e84f028000d8007c19d33c7e0004b380da2200000000424001a09600000000af0027d000c60002897c4405c747f9931dd70320cf0e400000230005800000000b91193f2a53b56c171206a8cc003c54b96c0000098386375242800000268b1088210000000006000c9000001a00052cdc3609d2f0c50e4071c841,
0x28030001629c570244139c420d400019e92e4932e0683d1d338ca2275a3000001d5c333d495f070000eb96400000213f8aa54c002ed54080a1000e1008e2275b227e084418428c8c050821e85067400000a002110000004ace1524ad121ad0e400439310c00a7c46f3e8005892a01ca139058001592944f28800000000000300c6000043140b614148001850000532cb200000769af520b91d0871f43a4edb2,
0x3dec0000000000000003543900000000003a4006740f40cc57a0001a00c0ba4447a2b04db253d692c4021a09e0000551075614fb3300f288275a015878091a0dd05426000df0008814021110dc3045e3861924ca07b47d0ac00001230642e21c035a96f01806994fc000053a8205ec001606b2b56c00000028000000000057034002980028c002646009c9e32400250003745564c00068007b4001a10400000,
0x80cb530001bc4a3fc431411030806270af33c000013821c683b44724c00000795902c104000014e0290d3209d000000309f4880052d9234c005040000110000002589d0b4b224073834e1740a5000433140016400308c8000f10d8000016e0006c000a100000000001cca52080425164000222bd5600000130960010700000238000000000028000001a0005f895000cf00000220000006c8ac990000000000,
0x44c6d3e0d18617708c4a71401644f419c00524000bc2308d481b031000eb0089c000233f91b488d138944364f82b59d274001a0182f09c3280d000002ec000000039c00001940000014c2f11a13002830000e0004519d194bd1d05c270b4935500091c001d4e2000008c0002c460001540cc86328214d800344250a49067c750002942ce40006c0c0000840945812968ca0000005df85604314433281be09ce2,
0x31400069451a8001080043196058150986c1ad5f734a10b0000005c000000594800020399282e00003c00080003b0cf5dce25202409451940163482b45548a09ad7200f09d0a0a4ea2c40011df829d81001ea0000001d184608201c006c923000008823b001cf501ed1096d005770c4e4270005e400108c2901ad0be3a73c540ac0000000000871d86d000000000148c00000dd6c4cf9484b271a3001a866867,
0x52572080f81212a1dcee310007a00e374de2c40024cd50005631c8c1d80091ccf0c608468080fc00001a2290f52b89f0cc9c0016d0012a8c121000242c400028006c51d00c004a829094f60015c6ac0c3bdb100018270000000771c00000000000034c310112700019000d000077248741d00026800000e4000007880000000000c0320f9001b70000c79d556ac10000001288a148da38c0024c481b00000005,
0x610a5028670244d26c4d3e9771ce361d002090216986c020682a931819c5245b12f0440254467ccf3c4684554d1b86e13d4810c53000006040614c00130080d855010ac2aa41765de614004452a158920008d00000000bc128397e0d52bc0c26433000040000000000000009053b000a34300000000354fa1a04600000002117e0000955b1a0aa13164001172882c008a628dec1a0000000c1a84c0642a9dc8c,
0x1080009c008dcd0000882f19f3b46c1ad4d0006b22400081fc371426b4311a074538681a010699775c8c7058af1a8003de3832469161af5f911884730010c2802170c7611cf7428035264c0c8ad53cf121c6800023000b8000003f40000000690000012a68ce94cc040000000086374dc29d513f8b1000000007368cb70a4b8000000006852c370000044c00265442966833c686a4c71a4e34e431628cf68e0f,
0x520000002100230241305f00025409000004a843488001803200175089113ccdd884990ad7c10c00084771a10e000dc2bdfd014001cc99978000000056ca3104c568c565242a29010294cf32821870d216443180ca1a4a6488fa000ab43524061100b87537473028343c5d00d86c5290e034851209152110128743985c088003b0a428847080a76040e000002a8a3370001a000104dd4cc000a08c000e216c00,
0x8c93000fa001c22b5092a8f8000000000056cd47140000003324004e0001a0dc0080f00068000243c553000ea10cbb42c910005e1c8045319a0513724e5334cfa2bde04a0240001e000006e8000040000043000280000026577020000ac4f2b4081506c1e00000000000000024c4880000000010004e02d00025724221a8005dc4127000438930c4b9231044503a01000270a3330f859024,
0x8c0b47400001385d8936cc053c8b1648000016e0000000005081224400000000090aa154530b0e237c00000f86680300051378000b805000002e800374741b0d01f40037c050004c244900000000019000080002937029934890ed4f018421606c104680bca33867e11c062089c39a2208d4f230b60082317c672e87e8364c3dd06030003e953785ec3243000035232143e80072c0000000000e6000a852400,
0x1a0000c45c31c0031cbd3f46c260680a5380c252014734d473524ed6046833c548a949144ff10d499f475111a75d027010d12e564331456e46a99c6c470001490c0a00010c91525720012b6bc45028d72ca37235af000515646c01000374ea1306867c1b1d8001ec93324009dc2365209000d60000200000001260000000000001a600109260000b400001f1001f100177000001a0938ec001a0000000000071,
0x8b80025c00000001a13a000002f000084dd000a95268817468000f667d790000047000001db14c0c7040b4e400000e93552a460300d8000000000000001860e4c71b0003852a2086714c000010e441ed000510000000000000dc000684100008d1e00400000000003100000000352f00018000000000004a000005c068000b70a130750381709a3948a200ba16415375a6000a137dd90583a0149012000,
0x1ac001a00069c44270000010b934006ec9c04d738acdc000003983a505500040a0bc3231096000001b000000aa000ab0940009c000000021c290eda797c9d1f46c02c685420b1a03a3fcc126051000000000c1a8b45584747949385a3274c71ac00000084c0b16ac246c52a6bd2d004c9000fa0300039cdd7e9c23841e0020f01c6820872000000289d2ac2c000000027a1a811000001a4006ac00000005a000,
0xca145380002629c6c159af00000000006800000000000002c197450ab08460398005a80039806964b92bcb83080a0e00029429120303f0f18e90f242461d40033c13320048c800810b1000c537400000f413d6d368003e00093023000582540708d77000003e0003c4008f400000e6000680000060404064001d5ab000002f4820012e08ce756c002846a3dcd12cd98489a70cc00000004c0bc1dc000006f,
0x5240000057089532080f1a16200043000001b00098c9d23017538e2504896c4681a0004bd061a0dc000004500a774f8270b8001150f0bc09000000002a8fb0e40014e115ccaa00000158fd1251d3555b00df831d76610081a0000009c00000000000000019ddb2a8851265508d58320827b8bc52c000000000121918e10d50b1b0412c89e0a4dd000000c41531c6c4c04903c091a005110b71a407768001a027,
0x1e03173d2f00000369107b000000a90015d374682698f0008d0018d6556a6bd6c108e61b571000e104c6b4f49e3dce20000d1a8ed000003102a164d7288686b51751a671a0000ecaa92c000008d5243c12c6800c00309fe00db614c00000000005100000000001043a0004e22000004000209104208084df000000b8df000001a4824e09924000288af050590d92a395041b95f5ec070000d48c1e1a0c600000,
0xc427000006c43e1bdc80011c0000000027395940000000000000004a000001ad000000000000042000000000069c6c00003121ed00000000000a96f000935201b1b02f2e40f084c5000003c40000000478007b06d125214d8001c889108005244c37c00234006dc7804d9328c000000014800285c500000000005f6526b49a0006c3102e0c94c2c40000000868000007e0000000000000000cce3389c5,
0xf91a4293a802274a5080001b0430949c000fe000ea27878000216142f56ceb149c11042401c6c2505a284ab000ea0b02349c682404c2dc000d0dc0d8c93b9c1430821cc115a8060d44f68d0d0e5942cc17000151a80a499493f8dd690cb501534849c0b073098e1535724104611042001192dd7879533000000000000000001501b8002f0e9134dd78c00440421a07505c421f40131d5f000002b04554c00,
0x218000002d00000001151a0050ace20014d138007f800650d30000016447378ab39c000025a1e82500000000c762c561a0110dc001e9f6000994acb015856508a76e4000006805c002bc001600600038001ad374003a40242c9f000a80002112d5028c96400002dc000cd7c3e8018ac0b0dc680f94c0842a088000040483c004240013c006e40000000398004b8003d89468c00000000802200000001ad,
0x1800308fa1da0d254c777c89119a31801055838001092bc0000273944000014b290d82564900140366291a400000005f85129453000000005b208aa0000083400000c700400000001a0450000048a49000dc0009c36423000474986d055481b28838c461a0092f00272c22321052380c1b0e14e476278853e20595d6a270003a0040c0dfa1c22140680000000000000e8008cf0997510c3d510000359f53c6c,
0x6c520e21a0004a8000849c220003e800000000010c0000000000378c429dc143c000009100052001392e0af398c7000005f0682bcb94e09c2080000632358001a00021800000003a4602f06c308461dcf886831528301d06f0014100000000006c559094008e84c110000c4e2028a800068000002b40f00000000333500000117001fe228bb384d714c6d84c00001ec5b42201099524a82a400159c582050,
0x2a000000bc29001cc0b000000068a4821a0bc288ed0004a1d6134b4380000000000000003886d2140000000000881a0001b000160da0008e0023721400000004888a350aa13c6800195180453647b000ea370d84b1483c4c6020004856f000e1004201200061c0004e1a68cbe5bc006812100000000004e4e1000000009d19d5b03026334b2001331819d00000209a6258000120829dea570f3520bc0f4fe,
0x5c81d001fc0806e604dd258b148c8a008a55c9671a03967cae10885209170008800000088200009c98ce91a0ac2b0000006a38800704423846b4444704c0010c0059c21450420080078012088c9000002de323e44625c003a40000000365c55d40000010384c98eca30c5422a617000680016a000000000000023000001b00003800000d36cc0038a080000000000000b86140d48891014065fc2240c60000df,
0xc00000e10000035c000003f1ec00038f8318a068c2e000be114c537400000990000032cbc00800000004cc001a8767ac68000f82b4dc2789920000000000000f3a8002bc2024068104ab35076370070e84d8c84c0000000000001ef000001d400208000000033c00925280000062c6000121000f175c9c32c68848000006c8ecf8024297b06c0c50c25a7302000000fe44400024240003e3a9224b40051005,
0x9e06a76c860d98457c94144262e400001a46b4ca318c7000127980070004370af57506090c405caf02c504edad001494648537c00294a80400200076230362f000538bc1a400208050809900000000005fcaf1118939c002840037142364cf1a1533945557dbc118682ce2084c8531cb10007b368990889e128f20006e5a4000008729ccf00000000b7000687a06c0000000000820002f0004c4000002e00000,
0xdc6ad7d35d770501e11c333e02913cf11a011000040000008c002a8460bc001a1a3270003e000000e1398a20011e740482ac6c0c8f126400090a804c00064010006a001782b4006dc2c7b4df1a42b00027000d240cf100000001420a42f145e01b000698001b0460018110805020001200000009208d60004d0000000205000076cdb605c9942c5b6e89c912542a800271622880045873704470599d,
0x314493c000208c0024a21424c002784242b000002c9110015319c8265096000003d0000bcdc370000015000000080003b800000001c8000004f0000062c08000a01b56a53c000002c000ff000000010b001534140000213000000006894c8213400000002a400000df392305ccd36b80000247000000002e1a0ea6e96a00187000000e5a6000e2000af264a7268e0330bc8cde014c0021c5e4504e000483a800,
0x53400000002b000000b700000000000000010d2843015000c702c00016372c08a12572714291827708401a0cbe3f986110000006c000000009c3186f000cf71c00154771b088208fa001351a00064800285c86f8dc2588e37812268fa44c200004d394cf4647750d944bcbc219792652d3242325000384948ac4d2b0000010e27038000aa2e422294238bc241a0f1021cc4e400034b63752f220003dcfc17000,
0xd86d105441a0581408c1a1e88206d001411b04f52014328c00c9ec331ec25000298ff341c3000a4000000004f04400460bc0008069c0008000000001a8875c8689a4200005000000000001a53d0a825520ac140133150c401ec3c51c74a5138c00000f400000000fa5e9030005500000000000000000c4100001154d1084200580000000000000000000100312162655c09429001683d0d74c5212840067c00,
0x88002d14d031796804e1e0082a8a15f0420006c001700e4004ec1c150dd000006698426000854821401854c00978370000000000084442218b084008a0aa10da637553200000a10d0000000000000b81a421180f20959f33d2a2e057000578a0000000002c1502c0024400088453a834000004fc2e001f457c00000e9000000000000000001482653d00042018b91d89669cf68c915000002f000074aa00000,
0x50c0681b4003706c3e8b70a8676ee0d4bc6825447270001ac0031c1d0002900000000001380006c61110236f0bc128490000029c00821fc3081b0ec89924c4000000bc6852400251f42644368cad378500adb1368002580009c006acf1038891f8990187b1dc36109bb14cf52b1217cc730011d571a70e9710004400114000001ec48520250c82d00010314001044f0013233cc719c006502b10c9632c00,
0x294003700503824564e91a01b0a40054c191400010400001182e0e135a3f000ab0002700000789c31b0003b2359689a889540014f001495e444268a20be5161c001144184cf19d525395152e57a45419148cb019221b0c7170006125a2a89d5c847000b700085374031a500498573e8b83e00034800000000009c231281b0440000a0942031c0f35800104b92a0cf54c131a0001a911314870000735c0039496,
0x9500110ac0000000000000001c27000122000fa11569118b7104ea6bc002143213cbf000d1000000000094400550003ed8b1f8782d4249248a66820280770040f1d4943e42a33e4f285c166d15002315a031000410001b2a00000148384fd370001b4ff000008dc00000c23c400000000000009cbb2644c001482f13339c681b433384d3168002f9680019a1d00002d35000774ac0027046000452780021400,
0x3f83f3a81d1f0b7294aa24c261f4c412c50000000011830c6a001b11a4a84100008800244ef0000000000000003715300053240000004b8c9ad3a48548c00000a9014001082f2f0688c45e19c0a0611d384f7430ca030a168d43090af371c50005000193049f92204f4d400095d93b8011a0000f800384310001c74400268003e08700068000000005000000000008dcfe001451b8753549d4dc004500032c00,
0x5c8730cd400013652400000190014037400000000000416800000760f86a2e0cf960772706b2082367c5a54c4628c497140a450266bc200000059c000d824000e41804c3d0601e46801c392dc204ccf739cc7264181a02f1327a2c44411453368af4a89722c2b06c0f649b133c22090cf6582d1b0dc248381b868001a7360b2699ae260941a177000020002a00400000005bc000006824c001a095030001ac00,
0x2f0749559d2e00024390b2001444c000258334448b694132f4000010400000001922e03c7e068250b92081550000000760289c490ff369a700043001b14a0121a16c0e5a665c4e2642021425001539903e1b08202c44001260999a29c001450f22d480004d000000004b00000000007a0202f000001580002910cef434a833c000004b0014f17c5454000024494952b1b16a00197001b1002522200000076,
0x1dc685f01b1b407240991a86c604b40006c824251c0d11b000000000009c0007708c6a4ed981cc680b800095ec0000037c86010030f80000006004261b4316686d239ec05c0010c00000854c000288120080009000000c55c8ef5cc06300003155305d944f000000000000000000019f16f06800000468900000000114000f100000000002dc273309e1ad7531c00168b73b97c3c40e048c933ce246e513b86c,
0x3440000a3f00244374dd1a094019ef0000057cd41189f468332f0b7310fa038e252006000000004304400000083b40040164000000000000000000002850c00074000000003000000000330a4350007700000208e41a0682311d08e08520e12b44601c284b0001a4d24c0000001900004000532e06c1f4b30000003035000410004b5409c35820318001d05865cfa1280043873018002c172520cf170566b4b0,
0x37423724232b12a3e0b91a87535442154777a4312a4e2014286bc00764a70006800010000002d4003d046044000ad4548c82388dd7a9945c1df2e80068dec340e321c233741812cbc280050e4ac000430110b33d1100073000601109a0001a0000000012000006bc6852068000000000000000000993f400000000008b000930000319cdf000000b4cf088be001d80a4c9778251b4005dc00001935cc4b00000,
0x588455f1971b1b6524c3000851050a8e8fb1bc211aa5700c000014956c2002c003f800000e11b00031c00000004600700007000fb0804500004698000da49248000000e000261a0100940040022158b80000000000000001f84e0000035000000e7000a8064f833c0033ca4000b7001143d8002e8002b8dd00068451a5000001a8f61b1052c4006983500036000000d80a00000000000009c0002b000003e027,
0x31d030002b00000650d23905500038000ac7246803817318b100110000aa000372951700059000440000021c00698005a9c3010884b4005049900000015ad489cc3100000056000011d079731a76409e1d22f264f110e0933421000001ce14000480cc0002071114a812c4b090210d0b139c0a220e100816370821d9211142388d100512a1b0000bc004e000000691a0000000f3bc280011e000266bc001d10c,
0x3300000000ed01caa3900083dd20009645000000000000015c000022a3490c161b6000000019e38400178002f9091a17c00c200b8b801800158a515800162890e8e01d400000c2370000019f05800002106a0003d92213c0027a2700de22e1be0a800214007f0000000000068000000000010800000dc00000098f8524000006a32cbb13c32001430ac54000005580600139000c6525a64b80033c9c15056,
0x161561e10c7b2701b4af218fa00047000ad0c8000004a6b14a0315b000fa45c05000001194e171d58683127124418c10ad330504124807001e5224de6bc437386f0ba3229de059055200d5000680006b2200044400001564340013c01604231cc2c0c0006510b000550d4f8000bb000b500000988326d81a2195768cfa0cc0028cd46c4432b9186b4fe03e061091e6c482000002b042000cf0a000260001a511,
0x991a40000003001df464210000000138284a71d4c354ccf1d033000201a0fb3722c0411a534b21680031cac3454f21dad668720f9c2604002a8fa33c000018b0309e9a4232f0531b00202000434af01164a18ad2a11d0c8af2f447465c553940470de000201a66c57480000007d6376b6137f85619ca3095f61a04e3e8002280000cbf1b4e11a00000069430002643e3e007834001d09c00044000000e002,
0x531d00000000294003bc00120040000012000000f82e8000140054c8701468000753a4000000008c23714a839daf00000798001dda64300061949000000000019d3725073125096e4d101c6c1386b29c253a4a73c8b9334054785f0d8dc4458559d483f10539dcf1a8b11eca53740017896209dc70da40182741608240dc2140025977021eb098000000037000270443851b0b8f605513109d0134001dc00,
0x20005240014cca00000168572187c04400000000194b3840000000000000000002921000245ec766b4003e8a400cf700000000066a00041400001e6031de135ec244e708d4200017924000011e4d4004449c0ac2445033524005b9ad3740033d2f288682ad260707615949006120a41b5988264a0d1a000000c800013001493d4000f02f000002cc30000cd12c09264081b0002819a1d0000006a000e1,
0x43dad0106b24c6c988b101c200886d4758453c494246994cfa6ec0008c0038c005c530000c9001a36b0a71580e001f400e0d524002ec005e56d1b4cf6c8058a06c322611adb3000bc520bc1a48c2c4200140045c9c4c4000000009c0f374000a04b0006c00000024b90008c00000000006c4000025a055492a9090000003500000d3000002642700005244ec000dc000a95b45c02c2e6500002c961b1af4c031,
0x4b0005c1b06f14000244004d9fd440e4000005f4ae030000000079800000920804a000002f8002dcf9370f66bc001a46f3249975c000f0f42dcbd378dc000a2000002a4a7364dd2292a1c8851d4980000000077158007c4381ac60384501416a090211d4000000d65222000006040f3905200038118445463c24c2b1055634cf700000000003ac35160246dc9f1b52a000df230cf29c008dc4634c4b1302e,
0xb569525fe0a0001a0430f054000dc5e4567012d06c70000b00014b000270000033400000e5158003707300d39264f7220bf12c000004e15a3a0017e2dc3669ce96511733da353c009d1940a4721a00039c45000dc2de004ac3b611480dc304746e1251c088dd32c000000016042008003307125c8a0000029de022c6d368000b8004e400124bd1b10b0006d0021121400308000016a0d8f12a8000000055052,
0x9c822d4cf0e000001e941ca700000001221b06c610f1000001e4002c4000007371c4b7e4454e8da0ad2600137000009dc000010c000000010b2a00010c00001492e00010ca211400000c749c0945c511257c324506744534ca74cc6e000472fc0c0200520a503545a6e409001043e8006986809c686147b000940f402000001a4002f86a0480e1800011033400422555a010ca058000acea220580142a28011,
0x2940f3e8dd07800000dd00000430001254f3b0af0e014024002c045230321d4980c4252fce52506b476026e477130f42b4cb3c15374400478586104a370001bc826b40000000374685200000000000001ac2700000120903ac00000000008a0c068001690000073c00000036d941214000023628c00001c31dca38883d000ec104004b4425e00056c220003268d530020f04424000216b4995602c6500000000,
0x2e0698f825000055dcb7000000022b0007300000724cb3d4f200117535d122400488007ac002a80013c56000004ca7a4ecd16680029c5a8a0251c846454dc0008821e5200004000d51b0aa56dcd088672c00062c431b09c080cf34800114210000000000500000a540486503340039c4e0000057c001110044c00000684452414a30000872410e3f404029488dc008f4300bc330dc0037cd02dc680000c0013b,
0x340151dc940000b0404f4ac4c11a13000006bc0001c0071400008a30000010c77000de000000000008499010001b009748aa1a1493187c15cdd54c514502309c18308ac000e1001c35087b4694b8bcbb2f800324000004642427000000000000000680000018a000004e4a200000384000200011400034a9000000011c70000000000004f28c9c044dc0900047400118b5081111d4030006c2c8000006929403,
0x1e61802f00016179c5080dd07498318040000020800000af000004bcff0008d0000062c48000df78cad064001a1c50b0a808400220001347b1a0680008936846000000889c555fc1b0003700b0f0002208252847001fc00000114c90010a0ac2645c021a02a0840014800304dd00068000694123b000002dcd90017b0010d0000000000001ad524dd6500038ca54ec6d00139000870e4742f0511d40e1a03b,
0x5086842d2b2e8685dc2a2a8484c4d080d281403137c956e4681a80500c0c1dd14000000000000091440001a86e444023a83100d2d1b5140019400096160004a000000dc1b0bc2a847030aa1151819c041a4138ac37520002f024135ab00010475af0000048800a04ea34c0b1a1771b1c80000000000248003845000000000a33c5fc12c001a4000000000000080006762f19cf81d09407000170ec6c4f114856,
0x20000154681b043000dc688f82e8002196f000689949c0904d5bc450000062c00000335a80000000000485680f610dd0b800874a37b0ca001c10f4008e5a619c002303606e8a520202c800000000900008801002750190e374009093a024c8000380000074408000006600019c901b0673a80066c141791e09800750000001e33d1c00036128cf41c0068e39921135240f38000000121a19b09c6b0011b37422,
0x31000000003240008c46000697f088018950a40037c75269a6068cf355db10e611c0771d40e000000011035cb8384005dd330ecbc00000000001a1816e400048005ec00000000003700000000007f0572800061d196547c0000008c420011a1cd9f368443919a001cb1e0c800099314af520af001411a8cf044cf1640a36050030cf0d8c407174558cf001286256d0b9817a0b36b4f83340000000000510b93c,
0xff42d250000054c4262c00004007e00000170024002f47132420768fa00099488006c40032c4300211000a3000290014903c003190b000330000000114000593e800000001b1d1000dd52c851b1092e09400419004f54840000217270988c411834a0200000002b140000a8001dca13b801110001ac20000670006c000001a000000170014c0180038cc91b06e5212f074001a131154dc4cc006b59f09836,
0x93000f1000674309d0b46c0e1ad289102840022000000005f000834dc010be7090c0251646000654003194d52000000017e5e71d0b80bd502707123042000d114c6c6849000092000001b0c92e0e52f47734c6844c763a8c8724c96c8ad001c30001c3423c09cc4374000b4f912089488712a87521874525f0524001595b000742a0007ec008a0df21853000000010c520ab000152e8310009012400,
0x146e5f1da0ac690002c00148000005197237400001380000a0014816000474006f8052f177000000015d0000400000000000b80082c470c566000000000057026000001412b21cd33d9242617c2940003df6000006c43a37c6a000000c8000000071cb900039000000002916c07344001500e000dd52c6039c00600dc0002006076000dd001af1d0001bc892d02e108c926400000c50000013000080e7000ed,
0x1aa000cb2500065000370a72f8bd025492f0271540e016370480011c001a12100000024e7000ae16254001770900048c262004f3c437000000000001da84700f3cdf2024940003200000000000088a10400000000000000000000000021413000521440000000000000540000000111698002ee38000000002c1ccb3000000c9111509a7700631a522313b980e48350e2402400000004cd19c000018100000,
0x8c614090745247b31cea000002b40055400000af180200006806c00208111a5bf444001d59a0000020899000504e4681307900106320000b4004e185000ab1cc004740066800244aa105d42bc00001a30006a1a07503ca3000000014e27c921a0e7085e92a8299b068124260d5258d8300a59513cb84c64c1a4330f8c702dd32146824dee3f0cf0457464cbc488765d5480a868010808ea702ece77e00b1a0d9,
0x46c430047553000002724f40b000702ecb5000000000000000300000008c00000000000980042476484000010c1a11a02c6e69cb1000f81f1af1b1d12a855218d63880b0021a0a49c3c4682984208c5c6b40000002658a3294d933c000017c000a7034c9430690c80016cd00000266ccb0004f000dc1299469c0037c00000000c800000693800e0004928086000003dd0e0008c69c00384aa830130000037000,
0xf000510a700060000000a4ca5240024c000002229c003a8af268cd000b717000000d100000000000006a002130d0824ac002f1ab00086180000000074c0000039002550006025c000009c2dc005880010c4400000020000000000000158001180000000000d000c26000520002a2a8526c5770d0008200000069001661106c6adfd00068000303f08910c000acd46b4a30002557c0f1b0673e000000de00051,
0x21810681a9e142d230000028921000680d421000ac000c50019a00279024008ac5805562238fc01c601a06800082118048354e48c6a130009f98f000006740703cc90a4000020d3949e0012a0ed0500043324ab5200627c0045c001d4672fc00240000f8000a000000007f0002cc0000068820002c1f65050a0000000248000002a84f091530000027c0006c76002432ed8d0006c61594001410010b000bc,
0x1b40000085701c164c0001d3a588310005e16c973e8473c4000fd49010a82dd11370a02b800700680000011c000a09e3542f1d8f12b837091b9000004a0ed5700025cf11b4001a40013d0b1083500068000002f40033000391a324c00000002140000000000d0094ab73c003a800000e3150003140000c157d994250f83300000000000002f40000000000000000024400001140746a5224767496505b947977,
0x68488000040000024000e10086d308000892a001d929cf7000ed5f0031dcb7540dd14c6c00000000b1001a70006c000007b02b09c00504fe00091000e40022b1d200348001c14f240a821cf11d8587f40b700781b06a4002a120732402f0013539cca214755c9dd1a09210d2242403088681f1c13a82313d77048e6000a50002c2307b0002f000e9000c908890318b76b4926b51e3294800000000722712f,
0x140a10d745210b36400000000013b08d1a1adb1024007e0b32214d2609439c005c0003400000000278001080025528260293e8070000045100000737a08d000c34a8b9440063a46811068999ad0ac68270730000077c68634002f0002a81a000e72a5b32b8471a04b0dca80004f014f8000cf1b1ad0d49001ca013cca3cda952247090823d011110886d5b31d4cf0882700119000006f8267f02c35400020b1,
0x7e89d33c00104fe524f74a86f00000001a3000201aa050002700099030684b63e520c90b40001ce1110000006c67c0059c000020d000e5000a03d5420b80070c204686c0946b000f9140f88fd480000000000000007f0003413e00000084003707e2f879344c2000004f0a3040505206c040e799409264d50a800288000009406ccb8e93013c991a0000007712cf845c869d8000000000082000020000000194,
0x319eb28c6a1b0af0000008daf00008060000009e29c0000000114000acdd3e0682282400003264920cdc5320690004900000000a3258003e8bf0000043c000000032c210000000122308ef4d9b10a800000073a4003a400110a70000000265178040014913c002303204cf86b0007b0457248815515000b33ece10002e000bf604d02e4b1000002a0000020d669d0098d7180223c846184680ac430002c001c1,
0xdc0009c000ec38000dc000130115d270e9798d20b0001a19b094e1158003e00009070000047f0002e86c000004c0073e80010c00098006ecf82dc472b06c2140501553545116b48000caa274095c8200385633c26374b7348690012a001be3c453488670002a000002a8913e00000000080004104f00025000dc160e1000002a873000000354b00000098df351182f80029c0008c006683001545130603f8b7,
0x2a4996b45b5d8ad2c87100213248750dd941b00e2d400440f1714cc478007f49c104c4374609006c760000d98b3688d2095f1251d2f9090c80000000000681dce1314b31a46721c5000004760002f02f39c217c9b11d44900000000df4685142c8900800158001490d32c0019cbf468271b5e3054981d400000b8774361a44f3044100017001538dc80250e4000b1000732e00068c4f11cac000005c4092d0f0,
0x10000000000000000002ddb10a49d430fa03000000bc54c006500004a6d000000018656842000001d0ca0ed2f2d8f80e9e4488af4c40a29c0000020314000340d3e1152f00313e7f1d12a63c491a429098444a8d816215114504f5193f89c64c520a8000b86f00122001ad3840070cb8000414280002a726fc35251671b08933d3d9a0732201227400001ad2fc004cc00114744846a2700028d4b6bcd500001,
0x6b50b000bd5a0ac389781b4110007613c00344005f00012c0000000140006ac00000000009e970005e8c84940011000024001b1f625d0d3340933c0008dad2482317c6750410000004f0e70a4001a000000952ec00001c30a8925206804522390b17204400000030130b8f70fdcb958fa1a0391a4ab000000a49c040000009600000000c00002146c0000000000001140021c122209c3a9ec08400434d01b05a,
0x1e0531090b590eb7600008468000901e4065206801dec2bc00024800b8006ac00000a41080096800000000000d0854900028000433700000000000001340000000000d200073440000000070c07094201b000000ac001e90000064cb72a400000002940000008004000d00013c225d9773e0dc001462a189455ad32c05098f100113489da0bc45081e619cdc5409d004c700000200000a40f0800067d5d1c000,
0xdc218806484d8203122d2a3d8fc12cd73b0fd00000000001a0b90402c275721b11c7808206d411f0686505a2b0a83e00c0d4280ac023b50b310328804b4ec4a0047196dc94cc440559a235d802d7803400000004358b000f53300000000430003040825c58000005240e0e02b1cd497f8130000000244000d300000000370e89c0000a0000000000000003700011513034003bc003840000000714a854e18,
0x93800310770000036800000271114b2e5311b130000346f0c72c40062846000001a002151141a0d3085230022f00000308a90000009400000f100000384127d021000000000000024001041b06e2bd0d000ab0966b00800031071bc946a887000222cc003800c1a032050a3208683516d4a000000dd08d9f3091c68c00234000c40015000000000000056c00830d8000002a8c22b805000012180000000,
0x5000000001ec237f10c1b0b7000aa0000081800474240b0034f0dc370001a40c4a8002603e2a98b000d30c80908c01118290d06c0c4e23c88a270d3000c0590730919a1b0f006cb7254001a0f87044f0840036407000940440d14c68138026c046520d214cea1a00002c0b4706854047000d01ac805ec5670c680008524c04130b1208361a003084b800025001224d49b54d9e0004a0008900000000cd00000,
0x1088854058258b600c004c49346a49740d31b0004ac000112a000351d00000148080002cc00000ad3c4dc000007142f08cb92e9140802b61cb7081d4315f809047334ea6c57d2a0430000037400000b793ca41a0020d42442c0c10c34371a510c5a3e816184bd43c551595a4a085000ca0d40027000000000000000068000001a4000810e000000012252400264f43240000051000f70bc020d4680005b29c00,
0x4800474994540000090520bc0c0110d8006d48e0b00044c220000000000350e169c868ac0011d350ae3221a571d8008088211cb74f02500000001fc00000000000002e0b806488454a8154fc6c224ad0181b0025d00201000000006828c528dcb00000d39000001bb87a8b89470000001b4008540035800001f100153000b100000280cb0006c2f0201b18f011c102400001a300000000027e0aa2dc2e3a1b2,
0xa7000000000000000000000000000000000d71480048e2c00000294000006f2f473539101a4c42546c3d11d3349d3364c348490915d014771a0201a2162340002cab2d8f3410a366050108c5184730882b7fc940007b244075c8d02a0e606d3237549118003c4003f00053c000000037167170000000000000000aa00000764945dcec12d2f001af2f00000000002710009c000000000012c000004f,
0x9be68c49488ae378490e8002f24b000682a0001e8a50b400398684a0000ac082689e668290000032d2333c0029c003c46833c0c005720000027000001441125a001660000b0c4e133c00249ec5800010c000206992c6c5f01d234b76c59c109197f4a1740e44840054c000007b0000400149098951a0990100141c0002c2c2f0411749000007000f12e40900000000003e4002e068000000b0aa0000004800,
0xb71a00001c0013c9488844000000000000000208000014900000001b0000000000025000745a750801000fa1acc034400000001b0002a07c000ea3300b1580000000000000000005c0000000001af000000000000133650001b0356b42096800001090009400196172300000033c001400001800000d933c694707c0004608c003002a444080000007007000000001c434200300b8f4461dd2a1b94d00000,
0x14e113cd12202c13911014463e800000002cc00008000006f43505105f8004cf3eccf3740b18000000530004f2080037d67388500904d38891000240000000000000022b0000b9c915400000d210c680317a0000056c0040c0069d49000001a12e5d27b00000000437442211c01080008c945385194b05a3e0bc6f800000000006d000000bd4d1591c3e8cf000f82095a4387429cdc00000000001e4f62f19d,
0x2c47208420378b31b01d2707d016260000032c001a40028c003bc00374550bd8b000dd69c00080530000008130000002f00004c00228c21bcf84a02310c3b5a452470dc3c4680ddb108400540e700000000823b4000b8fa37507000054340045c6817ddf000910040019c434a042140000e07484ccd6282204c6717122000682dc005e2526ac73a1531271940242c625c560831370000002d0005333c004e26b,
0x9942000006f84b000730016c000a350400000002200000000000000c4331a44c160001ac36270cb0004400441000bb54c6813c256b4240986870e302aca90007c5240032cee001d108800000b16f96a16800000371b09d020aa3fd660d5b910c751561624000714803440243424a1848031390000014c00000cf000dc69c002e11127402000004cc2e0000002400048004882a13c7c00003000004386f01434,
0x3d794b49628d4941c735000000000000001d07734800218870300042c26261152a4ea000000e4750a47a2704f09877000002c40014d136b8743b400000681b0dd3400100050330e724029000260dc00149c14d4005a8c11a0dd48510001491509503210374030bc88329761a9054a80722c171ac6c1bcfa1308e7e194375c348415374b0000054c456001390082459400000ab0104300000014004840000000,
0x332533000fa010b009823438002f06f4ec00000df2ac2d00000000000bc0000001145c008145440185b4004c0862c400065720bd420e000001222b8000014313126000b80000000109000aa0014968000224a36280011000000549240000000108a7000950000400000000004f4000000b1a122000003d9b20016c00000000004846c22422384000856a13c474ac087400500000001763745a268003e8d7,
0x1eca86c800200fe5200043664000ea840101de1f080861d4450b8000023d13dd8001350006c00000000006682202a8c2851e000000380400000000d30000b025491a0681b8cd2602a2a400590001a000374003c89900041180972a0423c42c3493011cf88755a001480007552cdf0a90f4a82f000751d00014c15000dc6045a4a8c93a46c2c40012226000ea1a000000682c58108c960000002400568003ec41,
0x3d0de454000ed4b0d803328ab050680b9d8000a5138a95086833c9910c191381100075519593740000000001f820800002163c48e31c86298a00d4206c4c419c431a0884985b00006000022648a514de4dd58218210019a1b0a40991196a16628064a97625c2001d4824dec154a50b8df4602922013000000000b002240f26a2bc562f1bd0000072442489090008002403001ad154090003228a850e43b83c25,
0x5ec0e4a8000022b5040066c3648800000232fd49365c100000298003c400144e70d800020cf3a4560d8001157769c990d08a33ceb00000154a39e82a2cc24000003980428c0000000000af0c00e08c69000584f8492e00e0582b0b40000000378004d8000bd9c13ce113c21000000001e200001ac353c400304765253000044000960c0a81a0a819c74001e827154000001d00010cab0000033c9905800000b8,
0x28760a80033e1f340202bdc3542473dd533884162c001dc00168900c4f5000003d17200001000000000008c4f000001a40000000438003945427068001114f5a30013b1ec126902f000002712593967000dd00016000000ac59000000bca9378004e40500000254310007819d0c2189a014cf0005303e7e1d8e76f4500b80000117000480400000800000342fcf80300038cea4c40f770af4a8850006f00017,
0x305335918b10415028001593848880110a34703770c001080000001184a837000010ba3a14900800001a73e90452126374e04722f1a0f66bc7b0c8000002183003238d29ad2237136000f02a8672e89500889250450602700237285223c1360053816c9c1b8e18052a301db558501a10e3a400000000000214c776d61a04cdc0a5df00028000944a2020003500000000aa000b84300000800128001b25210c4d,
0x40000003c000006872d1c394004a9ad4d4c90f06c2880033d76110f7000005600008c3b33c00120fa488dd2153b2ec00328463e800000fe8d1c3000031dc441e4ef09daf4842e3e1210000037249368a319d1e0d84f3346a7f8a80006e04c94148c50019b00077071a7000140012c1091c000694dc000006c1b087171960013c114c55209c414246b572158436a03b16099000a64882c521a366cf70c406,
0x29321102f1a4675c82a14c68311c92accc158241106a2d1f802c68308357c80766c22604c4349e83e8454cc3601d0b4ac4a2e4ba0a02f000b81a000050dd3a8422649d145810006e134890c460748000004101c68000000019443c0014c9c5dd441a8792010c439773e8d98080000000001330100018800485ec0008200000020af6f046001a30843300000000cc200450011638c9c6e8ff000000022f00286,
0x7b0001c8fe0200c0000000000218da4f000000005c852350d52442a68d332f0ed03c003ac27001ad398a60014810ce76e8a0318e62e8452c4133fcbb139e0098040296c2a8392705914153208d61a1771a532839222aa1c5346853c940bd900d8135cc859359501800000ba000002adac1a148018b801c8245000001690000052496168c9104205c5ea0500b918ad000b50000010c071d89d09d094246822823,
0x38a533c000344f1499837453334350e4000016a1c0e13e0003a84f0c4000009d00049000452f07a1cd1e2d400444df0002b39ca11ad40252490a80006c000ec002dc005248048800000a73415b002011a9a300000000006b4cb0019f12a032a800001110000000000788f7108000d8225c81a7f02800000000000006800000000e15ce2b180f9008e1364af03411000001619d00000388ea06ccc2a800000e9,
0x40456981a0006a410dc25c7336a5a2a84f1a4036c4004891b38446000b9000000000008a053dd900ccba13c035d49914d771f1852acdd3702b1a16f2a0e63223f2e8e07610f1b52b11caa5c86f1b00004038000861180059d2f29ca626439094940ec993144804c2069e52140001423945d132c496000240002f00000628d0112130b4920000013c0087c681bcf129c0000000264003ade9675a4001b100068,
0x8a2fc00018000814a9d80137000028ee00000000a50006800d7c3a8190cc137e0140d800170740003c2282e04d49000bc120473ddfa288bc19c5b374000352d0017d0e000000086f8e1698000b000000008a8000194b2e5926f8df000000000000000000000f87456cdd000000180000099798071a0df150ed62c000009c0009c2a67312422000000588200099000c828c21111c9618a34e0aa0010c2dc29,
0x2555c00000952f8e93bd77350a12d460640000fc3b2940003c7691c9d2280044412230000000000007594000000000001000021a01092400000009c0c800801230000a800000001a0000005600000138fa00000601754b020924000f95f39487524a7118970b8bd46d591b01814d8a038291dc007ddb02e0377cd360482202ce60405d4a07b2c817960003d544001240004f000000008765067001c33b8ec,
0xa70b49d4942f0c06200000258762ecfa000082200002cdd089f7000003e9af10a2f3bc000000028c230804500000478fa33c88900002dc000000000184430006c41d524696f0002b0891a0c710c2b04c0037429000000014b020002e8b21404467c0009c471a0cc00000001a60310326414098205684103d3300000001a30014f0d800000343e00012c562e800390680546e0cce6001251603c0024c0008d,
0xa3449829c6c120d5271df0004710c0012868000001c855089c0484a7001491a0ee778e13703633c6863db13c44929c3a2360f02010680d978045000dc0a800000dc1dc0019c4f6c54b000cf00000730440002573c0b1c0d25041000c294382113c17214e10d8df4100929c3a4442412005340430cc2b79511028cf104462b800520dd2dc201d94e64c6f6ba781cd6e000440000025800000263842600c00,
0x7140000000000002a8533f95100000000002cc00000001d8f400000080421a10e6b57f2280082000725f8118000012747096000e139e3d000310251827610610f80a68131cfa72803510dc1211111c7a3152833db908869000285bc570283647800278000911b0000024400000e93b89a00149108dc1b4aa30872568000014e24c772407c49cab0002e474ca028b30e6134a8c81c4a808c223d400,
0xf4cf4a800000001a0006146c104000a800000d21088700035000008ac0008c3e03c0000000000e100068000a40012a0e4000000008cf40000000000000002640045c45008254610b3d4000000f72432000d1000006800400014628dd6b90c4a868258001acb2108043d0604e15300000468708e0dd4883380800528a528c001e4001d800000005f004120680009200195224241b8000cc994e441240000821f,
0x98e60010f87c002e4000006a10c9b04478018bf000000009502c000017c0004b001cc1dd5f4e000001504cc200000017577370f6024ff0000033c0d00000504bb4a8f521c000006887c030100054c20001554d57a3740022800044e242a056c4f8510006500000000000a048c85130005242942c4a00000000ff254000280c2c800000070002a0b8901f4dc000d012c993849212c060013e680090a4850010e,
0x391b86c2b45639808520da038208a0890317f2f9af684ba66ca11109c32c007b00000000000700dc7914c3e000d9000df35400000005598d09446240010b9110000008469520005680000000244af5c87d000a792007001481814101d0912a5a3a5c3000000006b01cda54c203acd8000001080000000005c90a4380c42209c001dc0600000000e10809c520003ac0000000025d12f825001042a00d3e029,
0x6c0006a5251b10c004ac68000d1099383c4e0648022e44225c680018b33d4b108de01c73034046d9485200015ca3000bd260686d0084d400888c51199208000724ff04000370937090425ccc0006834400001113c4000008c0009e00000000e700000520561d52208097009a60007846c60000099d8001b93c000ed2940007400000000010d1d024000000009c00015504006b0002605770d490003101948,
0x94000991a02200000000050000e174d900032000f827846000004ec000009669da600041001286694d000881a0001d80b000f70000000000000dc000004a874054a3050030de2b708bc1b0bd000280010a0e80000000264a84b82d8e06e250000094900000000d94c073000693f41455000000000000000000000000000000031138671a8783e8133ec2d271eb6ddc93b00000055000003f4195da0b10c6c,
0x24c000011910919000689f40079800a10460004d000000002500043000000012a0000042cdc128021ec790a889151641a04d010111a1c3524b1428432640021450000e2924003e00000000000000d8257e000028585d8001a80000007000000004e000462a1355a000388aa1522f104b7010d02c0e31b0205596a5a40314d8a490f11252231899385491ee2f001498f46c0000039c007e24d134cf2a80084400,
0x3700000068330d72211708db05b4001c4ad06c0042c000b400219150dc0022c0031012044000002966800000b6224001240068d330006825868000311a0000007b00000780f80b00039800494d7240006c5003480300080028008b4e1028210944a5bc08698154f01d12c2a82003098221a06d4a8d52742e0ac939be04820670ac7638490520793aa621b80021c032a4c4588013e8004c56c000002240033c00,
0x800484006246009000001c10a400000a0091940b1e5524a600000000000011946400278820a80a4857b2dca000114000001b00000072970c9001af524256c0000e96897000000426c4ad6be135254854caa59800525941a0030c4382a800001740001700000628002504824c6808c261d453509a61bc9e01c1e00099020fa5f40a6b4aa668fa6bd7b00c003591c00148814d5045dc484cf14c6c2c44220088,
0x1792c428410f8860e10000010c0438c07175841057b73d101a09e6b4606a8000504800000724000000009c000002a000002025a00047065483a99a2f400000a73e010430f10ad8508000178c400000000240bd1159ccc6c6343447c3a8c8088dc2ecb744400924618dd1d444cf0000014cb6130031487c2a09165000080052c8f00843e0418a5c8fc140ab000000003957c001c9c81340000133000a637cee,
0x3008e001a300000170e9040006b40074800000246b48200000000001a90c00000000001280000000000c20009a1b0227e086000ff805661cd2262c003c8000015c08c00000002718a214360002c0010f00000000003246a3a8000a80000005000da01c0000085715b2384083c50c0d82862ccc006810008c00006451ec146262e1a300811000cb7f25a972840000006c000027442c3864c0033c68000a400003,
0x374d02f0e01503a62456985d70ec6b5f55100000001431a42148438601b1240d369c71000005dcba00000000aa0024900000180004a09c000000000b000ff0000011c262398101c000002e19e7b00053000d103c397242112c997e0b2111b13863c088bd0bc462c5770e45000143000bc44c8c090af2d569050e3368002d80200042000032a4a700014374001b64c1de160a10c83486215002846a1dc283251c,
0x98b9081b223078099810000000023398240000043c004449d774006b4113680000000000860000033c081e1c36ddef31caa42c732600039ceb1a149078423859d65029000f48b40369c00000d73c548024000003300217138002e42f228220021f00000001af0000c00133001eb6480031c0095da720053520e11d40000000138b78dc00000c21a0603845a008cb0a0000e85029c0009c007c0f5494aa33077,
0x81484a00046270000000000000000080154900000000ca000000000010c00370130a5e13c12a1a0932452259d111ec9121c74090005f02f015b1000c60ac004440566cc40d1d91243614953609c92f11c4423700000230097b4dc2708c72cdc361ff62c000009400000478000000000000000003c40045c000a400001c7000091a46c000000000013c00048dc444001b48e12c54000e338400000000c801,
0x1052004f074820007327000000c70003201c00415be000aa1a9ec005227c8f12de1f0a4689f00000122434000001333e802882500053254d10000000130002122711d00217138d0160001ec211b46a7144c000563750b3304810828264000bd564d8ac2680036467000a708496040a30004b001ec2d40022048014360384c270dc3562f485ad1dc8b1181e000094e50d27000454000025700000649ab]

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
      SierpinskiEntireFiniteRange17.ownerHit (r+stride*t) (assigned (r+stride*t)))

def headMasks : List (ℕ × ℕ) := [(23,4178),(43,340798646),(29,6588774),(19,7558),(59,2323434605418366)]

def tailMasks : List (ℕ × ℕ) := [(47,18835637523434),(11,1594),(89,46407209737292398989844478),(37,12048781294),(31,1916651182),(67,3660145826484698782),(41,1867241186814),(83,1257535800131598351022014),(53,1235138021096878),(73,801827491959699061758),(97,13273208295288282532824480766),(107,1534246092520493449164376367102),(127,4624538610445492180189527913733283838),(103,216860567636961622674791858174),(109,131160268505048864256579317530622),(101,2182831581441917915888233737982),(61,2273613226524528638),(113,2086600993532990144149029168045694),(79,90262783041439694060286),(71,1904538357533391683582)]

def scan : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _m, r => verified r
  | (q,mask)::rest, m, r => (List.range q).all (fun t =>
      let r' := r+m*t
      if fastBit mask (r'%q) then scan rest (m*q) r' else true)



end SierpinskiEntireBitmapRange17

namespace SierpinskiEntireBitmapRange17

lemma tables_tests : tables.map (fun e => (e.q,e.mask)) = tailMasks := by rfl

lemma row_sound {e : BasisPattern} (he : e ∈ tables) {r t : ℕ} (ht : t < width) :
    (basisRow stride width e r).testBit t = e.mask.testBit ((r+stride*t)%e.q) := by
  exact basisRow_sound (List.all_eq_true.mp tables_valid e he) ht

lemma verified_sound {n r : ℕ} (hn : n ≤ bound) (hm : n % stride = r)
    (hp : SierpinskiEntireFiniteRange17.passes tailMasks n = true) (hc : verified r = true) :
    SierpinskiEntireFiniteRange17.good n = true := by
  by_cases hg : SierpinskiEntireFiniteRange17.good n = true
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
          have bad : SierpinskiEntireFiniteRange17.good (278460*(r/278460+32151401*t)+1) ≠ true := by simpa only [← repr] using hg
          have certified := SierpinskiEntireFiniteRange17.alive_of_failure (r/278460+32151401*t) bad
          have possible : SierpinskiEntireFiniteRange17.passes screenPairs (r/278460+32151401*t) = true := by
            simpa only [SierpinskiEntireFiniteRange17.passes,screenPairs,SierpinskiEntireResidueFamilies.survives,List.all_cons,List.all_nil,Bool.and_true,Bool.and_assoc] using certified
          have member : (e.q,e.mask) ∈ screenPairs := by
            rw [← screens_pairs]
            exact List.mem_map.mpr ⟨e,he,rfl⟩
          exact List.all_eq_true.mp possible (e.q,e.mask) member
        · simp [screenRows,cls] at hB
  have hv : bitmap r = bitMask (positions r) ∧
      (positions r).all (fun t =>
      SierpinskiEntireFiniteRange17.ownerHit (r+stride*t) (assigned (r+stride*t))) = true := by
    simpa only [verified, Bool.and_eq_true, decide_eq_true_eq] using hc
  rw [hv.1] at hb
  have hg := List.all_eq_true.mp hv.2 t ((bitMask_spec _ _).mp hb)
  simpa only [← heq] using SierpinskiEntireFiniteRange17.ownerHit_sound hg

lemma scan_sound (n : ℕ) (hn : n ≤ bound) (tests : List (ℕ × ℕ)) :
    ∀ m r : ℕ, 0 < m → r < m → (∀ e ∈ tests, 0 < e.1) →
      m*(tests.map (fun e => e.1)).prod = stride → scan tests m r = true →
      n%m = r → SierpinskiEntireFiniteRange17.passes (tests++tailMasks) n = true →
      SierpinskiEntireFiniteRange17.good n = true := by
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
        SierpinskiEntireFiniteRange17.passes (tests++tailMasks) n = true := by
      simpa only [SierpinskiEntireFiniteRange17.passes, List.cons_append, List.all_cons,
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

end SierpinskiEntireBitmapRange17

namespace SierpinskiEntireBitmapRange17

def walk (leaf : ℕ → Bool) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _m, r => leaf r
  | (q,mask)::rest,m,r => (List.range q).all (fun t =>
      let r' := r+m*t
      if fastBit mask (r'%q) then walk leaf rest (m*q) r' else true)

lemma walk_sound (n : ℕ) (tail : List (ℕ × ℕ)) (target : ℕ) (leaf : ℕ → Bool)
    (Q : Prop) (hleaf : ∀ r : ℕ, n%target = r →
      SierpinskiEntireFiniteRange17.passes tail n = true → leaf r = true → Q)
    (tests : List (ℕ × ℕ)) :
    ∀ m r : ℕ, 0 < m → r < m → (∀ e ∈ tests, 0 < e.1) →
      m*(tests.map (fun e => e.1)).prod = target → walk leaf tests m r = true →
      n%m = r → SierpinskiEntireFiniteRange17.passes (tests++tail) n = true → Q := by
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
        SierpinskiEntireFiniteRange17.passes (tests++tail) n = true := by
      simpa only [SierpinskiEntireFiniteRange17.passes, List.cons_append, List.all_cons,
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

end SierpinskiEntireBitmapRange17

namespace SierpinskiEntireBitmapRange17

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

end SierpinskiEntireBitmapRange17

namespace SierpinskiEntireBitmapRange17

lemma checked_good {n : ℕ} (hn : n ≤ bound) (hbase : n%278460 = 1)
    (hp : SierpinskiEntireFiniteRange17.passes (headMasks++tailMasks) n = true) :
    SierpinskiEntireFiniteRange17.good n = true := by
  have heq : prefixMasks++restMasks = headMasks := List.take_append_drop 3 headMasks
  have hp' : SierpinskiEntireFiniteRange17.passes (prefixMasks++(restMasks++tailMasks)) n = true := by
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
  have hrest : SierpinskiEntireFiniteRange17.passes (restMasks++tailMasks) n = true := by
    have hsplit : SierpinskiEntireFiniteRange17.passes prefixMasks n = true ∧
        SierpinskiEntireFiniteRange17.passes (restMasks++tailMasks) n = true := by
      simpa only [SierpinskiEntireFiniteRange17.passes,List.all_append,Bool.and_eq_true] using hp'
    exact hsplit.2
  have hpos' : ∀ e ∈ restMasks, 0 < e.1 := by
    have h : restMasks.all (fun e => decide (0 < e.1)) = true := by decide +kernel
    intro e he
    exact of_decide_eq_true (List.all_eq_true.mp h e he)
  exact scan_sound n hn restMasks prefixMod (n%prefixMod) (by decide)
    (Nat.mod_lt _ (by decide)) hpos' (by decide +kernel)
    (List.all_eq_true.mp all_chunks _ hmem) rfl hrest

end SierpinskiEntireBitmapRange17

namespace SierpinskiEntireFiniteRange17

set_option maxRecDepth 20000 in
theorem selected_count : selectedIndices.length=653 := by decide +kernel

set_option maxRecDepth 20000 in
private theorem selected_bounded :
    selectedIndices.all (fun i => decide (i<859)) = true := by decide +kernel

theorem selected_indices_valid : ∀ i ∈ selectedIndices, i<859 := by
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp selected_bounded i hi)

theorem selected_cover (p : Nat) (hp : SierpinskiCompleteMinimum.eligible p=true) :
    ∃ i ∈ selectedIndices, SierpinskiCompleteMinimum.fits p (SierpinskiCompleteMinimum.familyAt i)=true := by
  have cond := Bool.and_eq_true_iff.mp hp
  have arith : 1<p ∧ p≤10^17 ∧ p%278460=1 := of_decide_eq_true cond.1
  have masked : passes (SierpinskiEntireBitmapRange17.headMasks++SierpinskiEntireBitmapRange17.tailMasks) p = true :=
    cond.2
  have hg := SierpinskiEntireBitmapRange17.checked_good arith.2.1 arith.2.2 masked
  rcases Bool.or_eq_true_iff.mp hg with small | hit
  · have small' : p=1 := of_decide_eq_true small
    omega
  · obtain ⟨t,member,ok⟩ := List.any_eq_true.mp hit
    have regular := List.all_eq_true.mp all_valid t member
    change decide (0<t.1 ∧ 0<t.2.1 ∧ 0<t.2.2 ∧ t.2.2 ∣ 5*t.1^2*t.2.1+1)=true at regular
    change decide (5*t.1*t.2.1 ∣ p+t.2.2)=true at ok
    obtain ⟨ap,dp,fp,dvd⟩ := of_decide_eq_true regular
    rw [←stock_index_identity] at member
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp member
    refine ⟨i,hi,?_⟩
    rw [eq]
    exact decide_eq_true_eq.mpr ⟨ap,dp,fp,Nat.mod_eq_zero_of_dvd dvd,
      Nat.mod_eq_zero_of_dvd (of_decide_eq_true ok)⟩

end SierpinskiEntireFiniteRange17

#print axioms SierpinskiEntireFiniteRange17.selected_count
#print axioms SierpinskiEntireFiniteRange17.selected_indices_valid
#print axioms SierpinskiEntireFiniteRange17.selected_cover
