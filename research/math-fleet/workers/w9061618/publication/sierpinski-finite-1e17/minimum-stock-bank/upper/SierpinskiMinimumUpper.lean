import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1
import Mathlib.Tactic.Tauto
import SierpinskiMinimumData

/-! Upper certificate for the minimum 649-family subcover of the accepted finite Sierpiński proof.
The original row-validity, CRT prefix and bitmap soundness arguments are preserved. The selected
bank, perfect-hash position data, and the final stock-index cardinality theorem are new. The
interval starts above 10^15, as in the checked registered H1. -/

/-! Weighted divisors for every surviving integer between 10^15 and 10^17.
The bit-sieve and prefix soundness adapt the accepted finite R2.H1 proof,
Git blob 1c112edc1f5d3a5e5fbb61d2c9ce14f8a6f30292. The kernel checks each
residue bitmap and the divisibility tests for 859 explicit Type I families. -/

namespace SierpinskiOriginalResidueFamilies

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

end SierpinskiOriginalResidueFamilies

namespace SierpinskiBitmapRange17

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

end SierpinskiBitmapRange17

namespace SierpinskiBitmapRange17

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

end SierpinskiBitmapRange17



namespace SierpinskiFiniteRange17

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
(941,1,491934)]

def selectedIndices : List Nat := [77,98,99,106,125,140,145,150,172,192,194,227,241,250,294,295,328,359,396,420,428,504,559,601,660,682,707,725,730,761,773,1,54,75,95,101,105,116,134,171,189,210,224,242,273,299,300,327,336,375,388,402,419,451,454,484,493,508,583,586,691,742,840,855,0,62,78,81,97,109,144,153,155,197,231,244,259,277,306,318,333,360,376,408,437,453,492,498,506,536,548,649,667,701,749,802,837,849,858,6,9,17,19,110,119,127,148,235,291,380,564,589,650,720,820,828,53,85,92,275,364,449,588,678,716,748,784,4,18,22,44,139,151,157,164,206,276,282,417,521,540,569,734,13,107,166,421,579,592,703,711,737,755,767,785,853,16,270,572,618,684,709,149,245,461,473,638,60,117,225,243,287,293,341,425,499,509,547,635,670,743,811,817,58,88,93,215,272,345,369,414,416,448,577,741,772,228,429,430,478,549,623,704,714,143,251,3,14,43,123,137,207,366,399,486,516,598,632,723,12,69,260,268,537,552,718,48,365,465,672,677,82,735,42,135,604,708,213,261,386,397,411,582,630,234,422,745,764,7,557,133,319,410,789,787,200,344,23,34,247,249,374,560,808,21,315,335,354,553,738,311,565,538,543,24,178,377,562,634,663,671,700,222,848,182,515,64,2,36,67,160,173,180,280,614,628,693,41,80,323,675,728,372,68,113,464,591,798,5,463,673,128,281,108,659,129,490,289,610,771,616,809,179,406,49,648,488,73,86,288,807,822,832,839,114,163,351,522,45,356,384,699,854,856,154,715,845,152,186,587,70,115,799,27,52,431,501,830,621,76,252,760,570,8,442,674,705,94,626,240,257,575,55,296,401,469,615,255,640,778,813,371,398,768,812,185,759,39,265,769,851,370,30,793,63,340,146,418,32,405,676,441,777,459,320,593,130,687,612,11,597,111,788,290,688,28,409,683,841,824,121,825,829,15,379,657,776,329,558,25,373,568,814,38,233,216,792,555,286,476,712,90,637,307,162,585,567,698,836,26,654,74,10,719,20,348,639,556,757,633,645,753,766,204,846,266,756,423,850,603,571,413,159,363,481,72,258,326,636,79,746,833,842,641,774,468,303,752,100,561,595,193,330,581,297,183,324,426,689,619,195,732,452,690,65,617,278,744,256,120,602,706,747,158,383,655,188,584,218,221,391,208,29,304,209,40,831,446,750,629,325,230,843,198,118,608,796,661,50,727,59,566,857,733,810,316,202,819,177,697,248,722,102,279,599,669,350,205,779,511,520,66,156,782,138,400,724,613,83,794,460,541,309,91,821,343,529,358,805,483,692,168,444,292,686,84,844,191,514,184,438,653,203,169,342,791,647,254,646,176,622,780,220,624,331,758,201,729,816,395,775,726,199,801,477,609,806,424,246,551,415,497,763,834,310,797,381,800,382,494,754,681,525,607,544,835,852,795,790,590,847,596,781,526,827,702,838,713,731]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem stock_index_identity : selectedIndices.map SierpinskiMinimum.familyAt = families := by decide +kernel


private def validFamily (t : ℕ × ℕ × ℕ) : Bool :=
  decide (0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.2.2 ∣ 5*t.1^2*t.2.1+1)

private def fits (n : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  decide (5*t.1*t.2.1 ∣ n+t.2.2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem all_valid : families.all validFamily = true := by decide +kernel

def good (n : ℕ) : Bool := decide (n ≤ 10^15) || families.any (fits n)

private def familyBank : Array (ℕ × ℕ × ℕ) := families.toArray

def ownerHit (n id : ℕ) : Bool :=
  if n≤10^15 then true else
    if h : id < familyBank.size then fits n familyBank[id] else false

theorem ownerHit_sound {n id : ℕ} (ok : ownerHit n id = true) : good n = true := by
  have pow15 : (10 : ℕ) ^ 15 = 1000000000000000 := by decide
  by_cases unit : n ≤ 10 ^ 15
  · simp [good, pow15] at unit ⊢; exact Or.inl unit
  · by_cases range : id < familyBank.size
    · have fit : fits n familyBank[id] = true := by
        simp only [ownerHit, if_neg unit, dif_pos range] at ok
        exact ok
      have member : familyBank[id] ∈ families := by
        simp [familyBank]
      apply Bool.or_eq_true_iff.mpr
      exact Or.inr (List.any_eq_true.mpr ⟨_,member,fit⟩)
    · simp only [ownerHit, if_neg unit, dif_neg range] at ok
      cases ok

def masks : List (ℕ × ℕ) := [(23,4178),(43,340798646),(29,6588774),(19,7558),(59,2323434605418366),(47,18835637523434),(11,1594),(89,46407209737292398989844478),(37,12048781294),(31,1916651182),(67,3660145826484698782),(41,1867241186814),(83,1257535800131598351022014),(53,1235138021096878),(73,801827491959699061758),(97,13273208295288282532824480766),(107,1534246092520493449164376367102),(127,4624538610445492180189527913733283838),(103,216860567636961622674791858174),(109,131160268505048864256579317530622),(101,2182831581441917915888233737982),(61,2273613226524528638),(113,2086600993532990144149029168045694),(79,90262783041439694060286),(71,1904538357533391683582)]

def passes (tests : List (ℕ × ℕ)) (n : ℕ) : Bool :=
  tests.all (fun v => v.2.testBit (n % v.1))


private theorem sub3850 : SierpinskiOriginalResidueFamilies.families3850.all (fun t => decide (t ∈ families)) = true := by
  set_option maxRecDepth 20000 in decide +kernel

private theorem sub1936 : SierpinskiOriginalResidueFamilies.families1936.all (fun t => decide (t ∈ families)) = true := by
  set_option maxRecDepth 20000 in decide +kernel

private theorem sub3875 : SierpinskiOriginalResidueFamilies.families3875.all (fun t => decide (t ∈ families)) = true := by
  set_option maxRecDepth 20000 in decide +kernel

private theorem true_of_mask_zero {k Q M : ℕ} {ts : List SierpinskiOriginalResidueFamilies.Family} (hq : 0<Q)
    (valid : SierpinskiOriginalResidueFamilies.valid Q M ts = true)
    (subset : ts.all (fun t => decide (t ∈ families)) = true) (zero : M.testBit (k%Q) = false) :
    good (278460*k+1) = true := by
  obtain ⟨t,hm,_,_,_,_,hf⟩ := SierpinskiOriginalResidueFamilies.lift hq valid zero
  have full : t ∈ families := of_decide_eq_true (List.all_eq_true.mp subset t hm)
  change (decide (278460*k+1 ≤ 10^15) || families.any (fits (278460*k+1))) = true
  apply Bool.or_eq_true_iff.mpr
  apply Or.inr
  exact List.any_eq_true.mpr ⟨t,full,decide_eq_true_eq.mpr hf⟩

theorem alive_of_failure (k : ℕ) (bad : good (278460*k+1) ≠ true) : SierpinskiOriginalResidueFamilies.survives k = true := by
  have yes {b : Bool} (h : b ≠ false) : b = true := by cases b <;> simp_all
  have h0 : SierpinskiOriginalResidueFamilies.mask3850.testBit (k%3850) = true :=
    yes (fun z => bad (true_of_mask_zero (by decide : 0<3850) SierpinskiOriginalResidueFamilies.checked3850 sub3850 z))
  have h1 : SierpinskiOriginalResidueFamilies.mask1936.testBit (k%1936) = true :=
    yes (fun z => bad (true_of_mask_zero (by decide : 0<1936) SierpinskiOriginalResidueFamilies.checked1936 sub1936 z))
  have h2 : SierpinskiOriginalResidueFamilies.mask3875.testBit (k%3875) = true :=
    yes (fun z => bad (true_of_mask_zero (by decide : 0<3875) SierpinskiOriginalResidueFamilies.checked3875 sub3875 z))
  simp [SierpinskiOriginalResidueFamilies.survives,h0,h1,h2]
end SierpinskiFiniteRange17
namespace SierpinskiBitmapRange17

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

end SierpinskiBitmapRange17

namespace SierpinskiBitmapRange17

private def screen3850 : BasisPattern := ⟨3850,SierpinskiOriginalResidueFamilies.mask3850,151,
  (10440103880185943046544594580312890046264657546318385101086208982676948897880389824987983228541769706507601554837257431797743246145931523772611819355566832476538492709258877783545740202864138098697071127740218289878347709737185406405520966644400981314225907870876619292324372859007071099034747220700968819613269589212669801279705050214225364691165787062462596000782682974162767076856446180549150269880263601908138600544910166675054753206939434846810140833976453820069429613868080170182539508640493545259340332323501988057540656894553777467543456613265098628618413782108928929143666774612227824511014772792751603410479482442636880645552724338453816447859377445685959143419910812863928150786657379077529048158142678752269721251302420491139575785082576167544267986010445435669670601988842407257028556388420315769266987592884477776197999302187521220215707425502198610412601791577375031538725329143206124439510176243509402083632169378870847612556743647124947761680303010925668746971177593060756366431127655589791255734781377115552759340452258776715637092601392122311864889634583571426796702422865892183949065963797122389824058257334715608231461980232431294219273 * ((2^15400-1) / (2^3850-1))) % 2^15114⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 50000000 in
private theorem screenValid3850 : basisValid 32151401 width screen3850 = true := by decide +kernel

private def screen1936 : BasisPattern := ⟨1936,SierpinskiOriginalResidueFamilies.mask1936,1625,
  (2285325155171654306883557053173448936328267684623598678309461933889859608248810845006755584315198149312239748012505807330425722391637032342872910052297012791598559088888627936196183134605870671791017660763082481166386626273673335261828517919228689379731024768094384040913087174408376339567017756641759232420786922107945755413191079700634569440549644328669401157524933401760983465155977643382299354076095910161190697738299667147833745390594984587270024549015199321183225301652361431594429362341133118342974753192354282905377826502884097261384657110037140336592682692316540296589433215 * ((2^13552-1) / (2^1936-1))) % 2^13200⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 50000000 in
private theorem screenValid1936 : basisValid 32151401 width screen1936 = true := by decide +kernel

private def screen3875 : BasisPattern := ⟨3875,SierpinskiOriginalResidueFamilies.mask3875,2851,
  (10034650649676661246153271688360144853549963634738712228894169158319946914509843848960788231995494648482638376119802533866120330938569395054892570691682646941849525651244296206782632611024530168294105756422259782028141581972972821887525093165839809489795268618078115260457566836979938208091190059091957105453620064820134724315312980824001234340804439578969532919978062671167026594772613764047874867035399252149250743768558326128657779238169448991166071144463762460247014307335048954508887408885061047426736557510900916474852113142141190485616081267485895560096840861628933606911809239621267409998210243673909443081737722033014579280738123540352182446478847426630451389321266888271423277952381546063295425523745473788841483663849402672103946066780007154198724024746640839505306726417209818490307957723482231822510596759285941618917592415244022865688700606340423476756150043847405879970228149463004120777983424301023539039749697984954268036277636448758833292745904381332481492704043326858265347407119840423027384382849247784109820309161031103021082499566367443314109791974641794059925009917167632234498291074380227124568388111156333200606290720897361360762859746788393 * ((2^15500-1) / (2^3875-1))) % 2^15139⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 50000000 in
private theorem screenValid3875 : basisValid 32151401 width screen3875 = true := by decide +kernel

private def screens : List BasisPattern := [screen3850,screen1936,screen3875]

private def screenPairs : List (ℕ × ℕ) := [(3850,SierpinskiOriginalResidueFamilies.mask3850),(1936,SierpinskiOriginalResidueFamilies.mask1936),(3875,SierpinskiOriginalResidueFamilies.mask3875)]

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
0x100000000040000100400000000000000000008000040000000000000000000c0000801000000000000000000000000100000004000000200400000010000000000004000000100400000000000200000000030000100000000000000300c01000000040000000000000000100401000000040300002000000040000800004000040103000008020080300000000000000000000000010000000400,
0x800000000040000000000000040000000008010000200000000000000200401000000000100400000000000000400000010000100002000010000000000000000000101000000000000000800004000000000000000000000200001004000040000000000010000000400000000040100401008010000100000000000000200000000000000001400018000000000404000000000000000008020040000000,
0x100001000010040001c000000000000004010080100000000030000000000000000000100c0700000000000000000400004000000000c010000000c0000001000000000000001000020000200000000000000000001000000000100000008000000000c000000500001010030040100000014010000100801000010000000000008000080000000004020000000400000010040000000004000000000000,
0x1000000000200400000000000000000014010040000000018000000200800000020000000403000000000300002000010040001001008000000000000000010000200400004020000000000000010000000000000000000000c020080000400000000000100000000000080300400000000000100800000020040000800004000040000002004000040100002000000000000000000000080000c0200001,
0x100000008000000000000000020040000000000000000000400000000000000c0000000000000000a00800000020000000c00000000000100002000000000100000004000040100400004000000100401000000000301401008010000000c00004000000000c080040000c000000000000000000000000800000010000000401000010000000402000000000000409000030000000408000030000100800,
0x30000000800014000000100800004010000200401008000000000400000040000400400000000000000000008000000000000004000080200000000010040200001000040040000001000000000500001000000000100000004000000100000000050000100c00004010080000c00000000000000400004000200000406014000000000800000010040000000000000040001001000000080000400,
0x8010000000000000010000000800000000100000c01000010000001002000000000000c000000100000000000080000002000020000100005008020080700c00004000080000403004000280000003004000000000003000010040000000008020100000400000010000000000000000080200000000000040000c00000010000002000000040040000400000010000000001000000000000000,
0x4030000000003000000040000400004020080000000004010000000800004030040000000000000080000400000000000000002000030080000400010000000000000000000040000402004000000100002000000040000001008000080100c03008020080100400000000080000402010000000000000000000000100000004000000200002000000000000801000000040000c0200400004000000000001,
0x802004030080100001010000000000c0000000000000000000000000010000100002000010080000004000010080001400000010000000000000010040000803004000000000400000020080000800008000000300002000010180200000000000000a008000040500c00008010000100802000020000200000008060000100000000000000100001004020000500004014000080000000004000000000000,
0x200000004000000000000000000040300005004000040200000008000000400001000010100000c01010010100000c00008000000000002000000040100006000020040000400000000000000001000000000000000000020040000c0000402000000040000400008000000100000000010000200000000000000200001004000000000000000000040000000000010080200005000000040000c0000000,
0x1000000000000000000000080400401004030000200400018010000000000000000040000000000000000000400000020000100004010000000000402000000000100000008000040100000000030140000001000000180000401010000040000400004010040400401004000000100400000000000200000008000080000800000000080300403000010000300001000000000100000008000000000400,
0x8000000100401000010100100000008010000200000004010000000002004000000100000000000080000400000000000000400000000000101401000000000200000000010000000400000000040000c000040100c00000030000000001004030000100400000000000100400000000000000406000000000200001004010000000000000000000001001000000080000000004000080000003,
0x40400402004000040200400000040140000000000010000001002000000000100000000010040100801004000000100c00004000000100800004000000200400000000000100000010030000000000000000000000000008010040000000000000000000400010000000000000000000000000c0001400000060140000000000000000200000000000000300400000040000000002,
0x802000010280200000000010040000400000000000000001000010000000c010000000000004000000000004000000080200401008030000100c0000004000010140100c00008000080100400010020000200000000010000200400000020000000804000000000000c000000101000008020000200002000010000100800000000000000c0000002004000000000401000020000100001008010000000000,
0x201c00004020000000800000010040200800000000100300000000000000100003000000080000c040000000c000000000400004000000300800008000040000400008000000000000000020080000803000010040100c0001800000000100000803004000080100000008000000000000000000080000c08000000000000c00000030000200401000040240000001000000000000800000020040000401,
0x1000020000001c010000001400000000080400002000000040300c00004000000000401010000000000400000000040000000004010080300800000020040201002020030000200000004000000200402000000000000000000010000300006000010000002000004000000000000000000000100c0000000000000000000000010000000300000000020040200402000000000100000004000000200000,
0x4020000000401010000040100c010040000004000010000100000008000000000000000000040000400000000000300001008010040000c020000000c01000000000000400000010000000400000000000000000004020000100000004020000000400004000140400001000010000501401008000040000006008000000000000000020040100000014040180100400000010000000002004090100000000,
0x14000000000001000000000000401000030000000000000000000000000000000000100002004010000000000008010000200c000000500c0000400000000100500001000000180300001000030000100800004010000000402004000080000005004000080100000010000000000000004000000000000000030000101800004000080000000000000000700000000000000400004000010040000000,
0x40000802000000000200001004000080000c0100800004000000000401004030000100001004000000000000000010000100000010000000201800000000000000000000040000200400000000000100000004000040000000000020040000000004000080000400004000040000000000060000300002004000100102800008000000000000000000000100000000000000000000000000000001c0200c00,
0x402004010000000001000000040100001000000040000800000000000100000008050040000000000000000300001000000000000000004000000100801000000040000000018010000000000000010000200000000010000600c010000100c0000c000040000802000010000000001000020000000000004010080200000000010000100c01008000000000403004000080100c0200000000000100100407,
0xc00000010000200000004000000000803008010080300401000000040000800004020040000800004000000000c00000010080400001000000000300001000000040000001000000000300c00008000040000800000010180200002018000000000401000000000200005000010000400c01000000000100400008030100100000004000000000002000010000100003000000000200806000010000000000,
0x4000040000000004000000200c000000000000008000000300c0000000000010000000002000000000000402004000000100402000000040300001000000040100800008000000100c010000000000000000040200400004010100000400000000000000000000020000201000000000100100000010040040000400000010000000000000000000301000004000000301403004000000100c010040000000,
0x4010040101400000000040000000000020000200c010040100000000000000300401008040000100000000010100000003000000000100400004000040100000018000080600c00008020000000000004000000000400004040000003800004010000000404000010000301808004000000000002000000140000004004050000000000000000000300001008000000d0000000000,
0x4000000100000000000000000001000000000500000008000000000400000000040200000000020040100403000010040400000000050000000400008000080500c0300808000000000000c020000000001000000040100801000020040000c02000000040000000018000080600000000020000000002000000000100002000000000001000000010100001800004000000100000008000000300402,
0x10000000400004000040000000010020040000400004000000000803000030000000000000000080002c00000000080100807004000000200000010020080100002018000000000000008010000001c0200008000020000300402000000080000801010010040000400000040040000c0000000004000000100000000010100101000000020000100c03000010080000c0001001000000000101c00,
0x20000100001000000080000002008020000000802000010000000c00004030040000c00020070080d000010000000003004010040000c000000000800000000040000000000000000100000000010000001400000010100100000004020000000000000000040100c0300804008050040300001000020000000c04000000040001001000000000b004000000200003000000040200001,
0x300004004010040000004000030000000400000020040000c0200400000020000300400000010000200000000000000200002008040000100800004010000300401004010000401400004020000100001000000080000400000000000000001000000040100000004010000000000000010040000000000060000200000000030000100000004040000300001010040000000000000000180100000,
0x800000080000000000004020040500003000040000000802000020000600001000000000a00c000000200001004020000100001000000000100006000000000500c01014000000100000000020040200000000000040200000000000040101c0000000004000000000006004000000000003000000000000002008010040000400004000000100803000020080000003000040080100000004000000800000,
0x1401010010040101000000010000200800014010000100000000000000000c03008000040000001004010000100c00000030000000400004010000000001000000000000000000020000500800000010040200400000010080000400004010080500003000030000000401014020000100003014010000000400004000000100406000020180000000008000040001400010030040000401004010000000002,
0x700c000080100000008040000000000004010100000000004000080301001010000080000000000080100001c0000001000000080000800004030080001000000010080100400000000040100001004000000000400000000000000002000000080000c000040000004000010040000c00000010140000400028000000100001004000000401000010040180001c0300401000000000000000,
0x4010080300001000030000100800000010040100405000020000000c04004000040100002008010040000000000010000000000004030000a0000000000008000000100c0400000004000040100804008010040100003004000000301401008000000000403004030040100000024010000200c0400001000030000000000000000040200000000000000600c0300400000000000000000004010100000000,
0x8020000000c0100001000000080200404000010040100c00000000000400c00]

private def tags : Array ℕ := #[
0x25c002240033c00000000000000000264000001513e2b0000000000000000000000070520008f04b000001b1c80000050400000000e00009412000003e8fd0f0b000000000410000033c001cc4500000000b20000008c00000000000000000000000000009c0028836008022b5230006831400530c2000001a0000000000000000270000019db11400000094000000009e0000000000000002e8000002700095,
0x4a86800000000001b000001300000000400000000000082d48001f81b0000005c000000000000000000000019b0000000000000000000029c741624c0892a000312f8006c6082800037090000260011b00093000003e000430fa000000016a00000000000b403030000000100000000000000000000000001ecb10000000000000000000000000324000000313c00000ab6986c0d8296b40000869534e73d0c4,
0xa400001c1000000019f74c00000000000000000050000000000000000dd20000520000000084c0000000000004c4000000000000000003f40000000141af000000000000000000410000000000000d200000011e35e4000001400000134e20dd64000001800069800000000010f000004a800000000016a00000000df0000000000000b019d9400091000000000080460260000000000000000000000047400,
0x25000000006e31ce70000000000000b90000013c00000000000000148000000000000000000000000001c0000074000470000066800164000000000000000002a80100000000003300000000000440e400002500000000000000000013100000000009d800000a30200046c77000000003500000000000000000000000000004e0000000000000cf0000000000000ea2940028000360000000000000,
0x1280000000000001a00000006000000000413c007b04400000024890000068c0000000000001080000046400000a4001a4101ac6900000810bc1a0004882b1806c728000000000000000000000000000000001a000000004cc00001510000000000000000000000000374684b5666500000001000680000010c680000069c006b5c93dc000000000000000000010c00000000005a80000000000000004600000,
0x115380055357c45000005600000000000690000099c00154000000000000000dd000000000000000000000000012c00000002584b0000000000000bd00000000002081d0007370c001a4ae2184b3c5a70a4c9001bc2b000704000e42a15977000be69c003bc49031932f000000330900052000000000000000138220c200005000676d8b70021f5c5be000002ac0000000000002240008820000000000000000,
0xc80000052001490000000000000000006c00000000000008b378002b0467b00001c006c4250000000000001bc00caa000e100000564000007133c0072541000000000026400000000000000000000000000000000000000000052c0042c00000680012d3e1e6000dc3b80000000000000000033c000000052d4a000001a08a258001b000000000000000000000293dc54000002689c7f0042ac00,
0x240005c400000000000017c3d0006c1d000000000000000000000000010f1dc0000076000009b565270000007b000687989c5700000025241580e0000d8001a014000311a00034c000000008400368c80000000000000003b445000000000000000000f100056314470000014c000000000000000000021800000000681d4de0009c42cf1001ad000b200027000001ac0000000000ab1280f000bc0000000000,
0x12279088264dd000001600000000000000a000000000000000000000000006c3700000000001f6094000000000000000e19dcf85dd481a00000284000000000006de6000222300093000001b200000000001c8362800200000000000020f41000340001a00000000000b242c87370cb000001a0000000000000000000000031c000000019c26418000000000000000000006c000005dc000000032121,
0x350c0009f15800000003700000000000000000025d493bc000000000000000000000000000000000000000000948000000000026354000000031c0000000000003a4000400000000000001ec001a8681a00025800000000017800000394000001302000000004f4000000027000000271c9410000000000000000021608c000000000000000a88ec0069549000604b0003b8000000003cd5,
0x1b1a0000001200000624000000000000000000018954400001216aa524cdb534c00000008dc00000f100000000004ecdd000240000000000001b00000000000001a72e54f0202a54c0038800070c700000000001bc6c1380000000000000006800000000001a400000000000000249000420008c000000000000000001af1c0002b0aa000001d4a200000000730000000000001b2730007810a0000000000,
0x1ac4400000000005a4698dc00000a7010aa46c948783900094000cf00000114000000070c0000000000003d0002f00000000000338bc00000000000000000000000600000000000000000008ce100000000000009c000a752400000000000013c4b118000000000c76002682f000001153f0002a0000000000000130000000000000000000000000000000d1000003740000000000030000070c00,
0x1e8000000000000000000000000000000000c4340180000000000000e1a200000200270000000000000003d875000df38800000000000000000000002d4004d800001c3000000010b00000000000000000000000003e00032c00000000010d00088000480000070c003d0cf000a80000000000000a8000000010e0022800000000002b4000981b0000000000000005f00019c0008c000006800000,
0x8c0000000000000000026000000000000000000002490013059c0000000000d100000000c400098000551b40000000000ac0000008800000d31b0774a94d00099344003e800000001b000000000000001402241170000030c00000a87b4004b572056640000f0000000000000210000000048322840002c00000504240011c1480000000001d969002000000000053c000011d000d300000000009f84a00095,
0x5300000208000002700070000091802a9940000068000001d0860000045c171bc7725000000d0000007f96a2bc0000000000760600031d2b3c400000007202a0008c00000000a800000000005216855e0d090004b0001bc000000000000020000000000131000002580000000264000000100000384680000019cc50002701c0000000000003fc2137c0000048001114a8124240037000000000000009000,
0x201ec000de4840001c7c00000000000000000000000002f46a002138bc003209c28ca800041384dc0000000087000000000000000000c64cc0033c6c440004c54834de90006b0000000000000940000000000000002e800374000000000000000000480019c00278b0000000017a14c6a0d59f0463700000918000000038800001e533d7304c0044405798080e62b17022498008ac2b5dc8c0180f,
0x46000000b8000000000000000000018b9d06800000000003c4000000000000000aa3f8180000000198000003d077218002080000000124000000000000000680000000000524000c8aa000000180000000000000005201c00000940009c8fc00000000000000043000fa10c00000d16a00038c0000000770005240000000000001d000000000000500000000005e868000000002f0000c0006818020,
0x5c0010400000000006c4e0098ac9512c0071c0000000000000cc001e00064c0000030000000000000000000df3f9333540000000000f2000002d9137dc000003500000008000000000000000003744f0006870400208006bc003406a64400000000142537429000000002125800002511d0000000000000000007680000000000000000039800000e60000f00000000000804b7b5943a9af060000003600022,
0x37011749f80000008000011e31e548598000000000000000000010e00000001b9304a500000000950000000025000000000061400000003480077c67000000000000000000a8000c71b00000000001416b47565d0d00000001493d835000001a8f35657100000450001a08000000000000000000000000001500037400000f900000000000280000000000000dc2900096000001b06802400000000000000000,
0x142860003018b000b01a000001500d8000000000000000310000000000000252dc0000000000a40000000000218b90000032c0000000554dc2f80000000000240e42214ca8000000005700007000000880000008410001b00900c030a8000009504c09218ee7c14f5a82367c0000082240000000000800000001b000001547340061c942f400000860000000000000000a40000000000000000000000,
0xa80026400000293440000000001ad000071a0ac000000000045cfc000000880000000514002c499000dd00000440003b400000c914c0000000000000004900000000000000000000000000019a000bb000450000000000000001480000000598000000010400000dd00000001a30000000000000002d49d00000000cf38800000ff00000001b621400000000240035800000001dc0000000001d80000668c00,
0xd00000000000000000000032c00000001440067c0000000000dc31c0000059000000b9851780000000001f40ac9000000000470000014c003e0000000002c000025a00000111ec2a800031fc32d220000000000281bb15800000006982500000370000000000000000000000000000000002242a0000032468608a3000005680027800000000000000000000000840000000000000014903c910009400000,
0x2e40000000000001b000000001a0000006a9380000000000000000000000000000000047000000cb0013b0000000023000271a110001a309c475dcff0009f0000000000000071182933c29000691dc301b000000005b4280112a0c0003c5c0000001b03000000000000015c00000000000000000000000b700000000762c0000000011c000000200000000ff0000031c0b00000000a500000000000003500000,
0x370000033400088000000000000000000000000000000000000032d490025000000000e95a800000a700000000001580068c00000002e0000000000000398000ec000009b0009e000000000000000000000000037029104005b4003f0000000008400000210d80000000000000000000000039ec0000000192000000014f000000000000000000000007500000000000000000000000000000000000,
0x280000012a1a04b000f1000005215f0000000000484000000000036000ad0000000111000000000038400000006bc0000000000009247308c000008c00000000002710d000000000000000000000009500205000001a0a338400000020380025c72001c5000bc2a82b00024000000000000000000001dc000000000000001ef61c0f4a0000000000000000990004857c8e00000000000006c000000015b00000,
0x22000000002572f4f600000000000000000000000000000000000399e6000dd0a42f000000000000000000001ec6b000740009e19e653247c21468764000004f00000000000009c001a353400369221a0000000b1a1ad0000000000434002dc910d4006680000000000001d5e9000001d4ec000010000000000000f6000000000000000001d4000235fdab0000000006001e800000000770000000000,
0x1b00050c000006f2a0c9000000000000000384000000000000001280000000000000b900000118491b80000000000000000084c550019c080dd4a06a6bc685dc9c000000000000000000000000000000000cf1a80013c003e06e000000006f000000000008087124000005e0009532c001214979800000003b400000000d000000001a00000000148cf000000000000000000000000000000000c40000000000,
0x42000000000000000000004745a15c0000000000000000c24c0054c0043cc20000000000001220006e00000000003740011c003d00014cc0a1928118aa6d8002bc6f0009300000000ea000a329c0000000000006c4000000000026001110002e00002214201040000000000003a80000000000dc1540000045000000001a69c00000000006804cde2c4a21a19b09c00000000000060428000000000000000,
0x15c004a8000a8f71b800140df37001000003c000000000000000000001a00000000000000000004d0000000000000000000c16c564bd1c28c680023d000000012b0000000000524000ac001046801c2000000108003ea570200000000000000000000000000361400068caf4a8000000211c00000dd1800000000264000000029cc40006000000000000013b00047088000000000000000590017800000,
0x11e14c00698a60004331c000015300000000ff00000604000240003e88000000005c00000000000000000000000000000015800000000000000001000004880000037000bc0002a278000000000000004dc3f939024211a4454ec069f40013c00859a711c0008400000aa018004640000000424d4000000000000094038000000000000000000000000069000000000000000000ee000000000070c0000000,
0x237000020000022d1517031000675d4000000045c00544d10000000000001a84dc00000150000000000000000000000025410000000000165000003e8000013f0004339df13bce100000000008da570000039c900000000000000000000000000000000024900000000000000032800000000006d0000010c130003a0002e0000000014000000a400000000000000000001ad000000000000000000004886c,
0x6f800000000000000000000001b00000000000000004b5dc00054dd4e8960002400000000120006a6bc001e4a7000de0a22b268df0000000000000000000000000000685ec00000001a000001222dc3e000000000000000000000000e128007f04129c00000003acbc01c00000000000000000001af00002000000000003800000000008b479a70019f37074001fe000de1cc6b000a933c931b8000ac0031400,
0x159da12c003780000000001045b40029c0000000000001d800000a7000000000000000000f800058305af24c3c04087270000000000000000000000000000000003dc3100000000443fc11000bc000000001d1dcdd1d585000000009900000000000000000025294001f40000069000e30012f000f800025000000000000000000004bc10002202880008400001b100800000001dc00000000000703800000c3,
0x200000000000000000000000048800271140003e000000000004948000005a80000023058000000001000000002edcf000000004532c001cc0000000000090000041c0800000000582e05600048108000000000000000000000000000541c3001f800000000003b0060000000024000000000000000000000000000000000001582400000000005f00008400000000004448800000000000042d49,
0x2c0000000000000000000000024e3001ad000002f08e000000000002c0037c0000000144820d8000000000000000b80020d28c1101400000007d8000000000000000000000e1b40015c4f25c8b7c0000000000000000001b4000002e000000000014c00000e92dc0017000484df0019a08c00000000000052000000000000000000001b10005a000000c04700000000000009d000d35008c42c0032ccf3640c,
0x2a03b00800520000000000034001300000000172384000000000000168000407500000000007b11d2a8005200000068000003fc9700000815140021d0000000000118000b800000000002000000318170000000000000000000016104180000008000000000ec234680008500143000004e422000f229da63700011213000073f8000000043000298c90000000000000000006800000000004ec000a80000044,
0x384000d8005e4884649c0000d0019a264000000000000000002ec00000001dd1002842001320000000000000e500000000000000000000000000000000045000000011900000325220000000000340460000000000000001e000001221b000160011bdd221468835d0000003d0001dc0028c00000000000000000000000004f0006a0000023875000000000000000000003e0000000005400000250000000000,
0x688dc0000055090064a8000000d62c000000000000001112ac0000000000000000000000000001a00000148024000001d000000000000000000000000000000000003f4001cc00000001400000000520f600000000001dc00000000019b000000000000000000000000144cda33c7b000590980c2700802857000b801400000000000000000328430000048c0007000000003146c28056000010002f00000,
0x1423f800238000000000000654002d80000000000000000000000000000000000000000002440000000000da00000000000000f00000000002a8080000001400038002a000000000000001c000003c00000000a9000000010300000000000012b1a80000000000001d4000000000005488000000000000000000000000000000c90006c088001b400000ac00000001fc00145000f800000000510000079800,
0x1dc000000000000651e00000000141000000000000000001a70000000000000a800000000000000000000000000000013c006bccb7b0000008c0000000020000000000000000000009265a1a01800051000af35456140002b000000000000000000000000000000000000002bdc369c000012400000000000001b0000000000000000000000070000d81a4002fc0000000124002ac0001400001190000000000,
0x52c000000001c0000c000000000000000000000000000000000000029c6900000000000014b3102926400000000b00100000000008c8004a8b32e00000000000000009c000000003e0000000000000000000000000000000007e4bc2a09a7313c000b80000000000006dc0600000000000002b00000018e25b83f1b000000540000068c0000000000330b00000000000a700000000000000000000000000000d,
0x188e12c4f62e09c5300c000000000000007000000000000176634004a8000000000000000220146c0000027000724da0000085800000000000000091000000012a0806033c821a4c70000000023000000000000000084000000000000000007880000049000f400000098000000000000000b9000000000073c00391b100000000004dc956b400649fc08cbe000006fc000000000000000100bcc70000000000,
0x6e8001cc89000000000011c050000000000000000000000000000000000000000000000000000000000000000000000000003704e0000092400001fc29c6b00000000002a8e76600000000000000014900032000006c417000001bc000000000000000000006c340a727400000003ac006b8005240029d76000002ec000000000211440005b9fc0a800224000011100000698dd6a800000000000010836,
0x27400000000000028dec0a800000000000054c7823000000000013500000000006ad780000069c53000000000000000520dc388ec0010f18068000174c474000000019f1a802000000017200000090423d8003d4910001700000000000006800252000005dc006140b000000008700000000000006a3a5451b06d000cf02800264001100000000000001580000000084000006a0440008400000000012a1dc00,
0x1490000d0000000000298000000060400000eb3c8000000027a430000010427528b1000500980500000000000014905c001b572050000000044020208000000000000000003b800000002ec0009000380900448a24819001c3000001b1d10000000000000001f40073c00000000000048400268000000000000000cd6240000000604000acf100073001100000000000000933e800000390006921400,
0x1900126000530000000124000e692400000960000029a700000000000000000009c5c0000c8000000700000001330000000000000001700000003274000000000148000000000000000000002ac0000000000000000000000000000009c000000009900000000500000000000001940000000000000f8490000000000000024000010e340000f800220ab63d2200000000000000032836,
0xb8a33aa3748800000f74cc0000000001490bc00000bc2bc000000032c00000234760600000000442a800000e400000000000000000020000000000000000000002a80000000254010000055000400a0624002dc680005100000240000000000000000003d400000000a400000000e80000068264000007427107394bc000110009034c80000000000000000000000a0000440000000000b7,
0x474000000000000000000000000000000e100038000001b09439c00000000000012800001814c40000046000c72745b000e1001f461c0085c0000103000250000023831780fa0000000000000000004c0000000000000002a4e948800388000019400000000000019f7b0bc504e300262000000003400000000000b40056d0b534043700000000000000006700000254e1780b80c4cf3640019c0000000,
0x4d8002a80052000000002c4000000000033000473a800000581b4244cc9c000000019f1a106000000008b4440000000000003f824001fa0000000000564000001300000000000010400000000470000000000000007a04a0010c000008e90f00000000003ec00000000020b000000000065415000bd0cc3a000000002100000000001a424001751bca200000001f3000461a00040c00000000000000000,
0x10000000000000003000b200000000001a0000001e00000000d13e800000bb0000000000000001a400000045345b00194001c2000000006700000000000000000000000b142c2100000000004f0000000000000668000ad5b968000000000000000fa0000000000000000000000114000ea27c290024c1a069140000d9ad0000000000000000013e000000000000000000670904532d0000000000004e400,
0x3744100000000001a400000000880000025000b8094931349910800804000000000000000000000000000018004717f1de570dce20000000000000028080000000000000000000035000000000039c00000002e0000c4d243000000000000000000000000000013c450018b1d4003880000000000000000000004000680000000000000006b400000003e1b1000367f8b200c0000e1500157000002a8dd00000,
0xec25400000000000000000000b8220331a05600000000000006a000000000000230014002b00000000000ba00000080b70009c2bc00000f6000000000061c00000000000000000000000006f948fa0e400000000000000000000cf000000024915400000ea000009dc00000000007b000000000000000000000800000000000000000000000000000000000000000e90000000000,
0x88024002084f001bc000a8000d200000000000000000000000002305b53800000217143139c9c524166c400000452a4001d4000009c00034000000000000000000000000000000000a500000001b250853000000013000035000002f0500000000000000002ac000c400000a5375cb0009c514000000000029000000000000000000003a95825c43000003142932db18d8363ec7900000000a527000,
0x110003107845400000000000005a371a51404c00385214cc000000037c2d000dc0012500000000000000052c00000003a4683a4cf0000003c8600000000000000000115064000900000000000002b8000000014000000330000000000000000000000000000495f0000000041000390863300000000000001d84c1d000001483700021400000000011900000000310006837000000ab00000,
0x1000000001000000674000000002c000000000000000d7000001ecc01cc000005d000f509026218004ec00000000000000000000000000000138134004646e370000010e00261002490000000000000005c8001040000000001af640b70000065000000000000000000000000000f000000007a000000000006000000002f800000000000000000000001adcc001300000000000,
0x240070c2922800000000000032000000000006c894000000000000000003e000000000000045400000000000000000000000000050000000000206c35c00001c8000000018900021000460000000067000000000000000000000009300000000f1000000b4000000023000030000000000000000004e4000012200000000000000000000000000011e0000000005000000000000000000a70dc0005c00,
0x520003942400968c500000000000000024c3a0002a00000000007b0cf1b000000000000000000000000000000249000004c1df3c400650002c8df00000000000000000000000304e8f539123128000000000000000000000000000000000000000000000001a00000000000007f80000000000000000001c87001420000000000000000e8000000000172000000080011c0000000000000000700000000fa,
0x80004c0001b000000000000e001eb440057e00037cfe42d9d00148000000ec000014900000000008c000000000000033096520003662827c00000000000000000000005a8dd000440000078c6700000124000000068c000000000000000000000000000000000000016800000000000000044000000000000000000a80cc009c0000000035533000000017d0040041d1e3c400384000000032c003240000000,
0xe171400000000006815488000006506c2cc050000000000001130000000020208000000000000088000000000000294d00004404c2c1a8456500000000000002fd38000261b02800000000000000000172348cd444003e00000068154fb2f00082ca7264156f8000000000000000000011a00000216340000000000220000200000000000e6001ad00000000294ac006d4000000008800014000000000000,
0x240006a40000000002520003714000798000a00000000524001409c178a800000000000a40b00000000001a01c3ac00000006980000000000000000000000000000000000000000001e54900000000d2000000004f00000000000000036000000000562b00000000000006c000a562d090c800000000000000000001061dc0000000441892000000068318000000000000000d8000009e800000000000000000,
0xf1000d10a0000000000000000da00000350003ac000000090400000000006800000000001bc00000bd749851dc000011d08000000002f0290004100000274360000019c45004c500000650bc0000000043000680006c000af00000000000000020953000e1460004720300000000090006f13439460cf00000000cf035a3700000000000000000002640000006000f8000c6081840001d2a80000000,
0x1a0001a800000001c8008cc00000000016974096094602a80045400000002280000036000a10009c000d05cc002f000000000000000000000000011b0000000000008821a0009306900000000000001621cdc000744e40c0014f900af000000000054c000000009800002243a4801b4000004a000000000000000008002ad671a000000000000000000000ae000dc69cc900020000000000028400,
0x1a30000001c00000000000002c00000000f0000000000000000000000054c0000000000000000048800000a900000000000000000000000000000000000000000017300000000b8000000000000000000000004f00000000000017c108000014900149000005259600020390000000000000000003c4000000000000180070c80c1093b0000000000000006280027400525490806c0015f00000,
0x360000000000076158000a400002860306c00000000d7000001b4001a0a200000000002ec0000000000ea0012500000000000000000000000000000039000000000000000000124e700000000001b400000010000000000000001080000239000427b0d870c461a0b0261a70000086802084b700000001bc000066f80f000868e0431040037000374d33913921400000000000000000470000880000000,
0x1055683b0982f08c08000001a800000000000000000000000000000000000000000059000000f61a800000100000000000518003a400000001b0000302f00043000690000000156030a8000da4a000050180002d00000144b130ccf2f00000000000003740005c000016e038673f21d000003040017074a0000001ad2bc002b4000007b00000000000023b9ed9a000004ac00000e2000002a88000000,
0x12602c000000000000000001a216000005552a0000000000000003a000450800c8820000019d48001134a8000000000000001f800000000000000000000001366680000000000cc0019509000000000011d000000000037c003dd1a1dc00000000004811c0000000000001800008806001be1a00000030000002f8210019400121000007e8370000300000000f100000000000014f000004cc000000000000,
0xf80000000000000000000000000e3000000000013400000003703800000000000000002c00000000002b0016600000000000011d001c90000000000000000012200023000009740074400000008f4000000006c000000045c00234000008900000104b7000001b9b1098000000000000000000000000068000005263d9546d000000000039c00000980000000000000000019598c682dc92264ca000bc000a7,
0x4000001313e0000000c001304b4990000000000000ae09541520870000000018000000000083c00000000001917185000c87d000000009680000090001cb0000000000000003701100000000003c572000005592a00000464f8000af00000000ab128000000000000000002c4004744300000001222bd0c00000000003e8000000015115000001b4000000000053000000000000000,
0x5fc9838400000d6000004a80000000000000000000000238000000000000000680000000000000000000036856000b91a000000bb00000000aa000000004200000000007e08a2d40000000000000000000000000000000a59c000cc000000033c00000000000000000000bc0003200000000ff0002e3e800000210000000000144000001b000000000000000124dc67c6c5dc6801c00000410000d0000000077,
0x1330010c1a050242000c40e000320006a340000012369c4d01c081dc004400000000000000002115000000000000000000000000000000000000002340700000001c5000ae0000000000370003200000000000004cce300000000002bc00000ba240da3715b68c7e604000000000000000003e96f0e40043c00000000480002c4e0d5d100400024000a5ef45c8800000000008a8000a870000882dd2100128,
0x1cf01100000002cc430a84700000074581a14b0009500020000000000000000000000002a00068000000000000000000000000a000460017a0000000000000002cc005100000135000f6870000000000000000890019d000440140000000000000a9770d02900000000000180069c00000000000000097000002f1b1000000000010c000000000000000001815f000000000022400024a5220583755f00000,
0x106a000003dd2231954000b13e4225b400000000000000023000000000000000000000b0a26e400000450000048d81000008182c71405000002e000000000018a00000000000002b000000005c3a8000000000000000000000000023261400000000003000000009c000990007e000be0010b0000000000000000007500069000000000038806078a6000227a0000000000000000000000000000509480003a,
0xf81d80000000000000000000000000001e4000000000000000002dc000000000000000290000000000000000000000000000007b400000001580000000000000016a0002f018a7110dc00000000009100000000000af54cfc20000000002a4005be7a0007a0002000000118d304000000002e90e0e91e2dca30000000000374000006c000000000000000000674680008c00000000009800000001c0000d4,
0x1ac000000000000000004d8000a000000000000000000000ad000000005b00000520b73ac00000004a00014400000000003100000000000004400000000000000000000390000014d2dd4a1a0d902c00000000017200000030002c409178009d8000000000177000921e0cf01400461c700000050003a8bc000000000000000000006e42d52400000dc000000000000000000005cc00444000000052c00,
0xd000000128d01a0000000000000000000000069a4d0000000000000000000000001000000d4003746800020098000000000111000001de590005100000098000000014c00000005000008c000000000000000000014f0000000000000000000070c000000000000000000000000000058200080000000000000016a1ec000000000000130006cc0000000000000012e000070000000000244001c17700000,
0x4600000000008c80001800000000000043604000000d80063cba0000000000000002a8c40000000153000005ca83084e10000000000000000000000089000001a800000000000000000000000000000261000002e80000000000000016200000000cd0100528c00000f10005909c00000000000000130000851a420000dd0a4f10006d002290000002400001fa00000000fa0000000000118000014b00000,
0x888030000000000000d45a99a00013000000007d0005a3c5b60009a3280000000439d71b000000000000008c002200000153001ec0013c5a8001a0940006c0000000000000000000000058340fb001f86b4000900064c0b30000000cc000960000000000000003c000000910002e001c100000000853b40000127324863c400314002704f65000098ea0006c0000b00000200000008a0004a00000,
0x3e0000000000000000000000000000002b800000000000000000000e10000032000158f14180000196324004f42600000000ae0000070e5a00000000000000031000268d70dc085c80079c001e400054001b00000000000245bccf000000100043000000ef000b724939430731d4734987500046470000000000000318000b000000000003600000000008a800000007682b00068231c93700000000,
0x300000000000000b7000002a800000cd000000001a1b000000290000000000604a80016400159120380000000000000be000001d8680281e0000000000000050000013c00000000000000000000000000042c4b000000006800085000000000000000000d200000108001b02e0000000000000070026e001d8164681b0000000e001b30002337c00120000d9c3000005d0c4000000006800000000008f000,
0x2a8920000057cc700000000005c8001b00000024000000000000000000002080000000000000000056000000006d800000cf000001200000015000210000000000001db022124ae22000007e000398b10015828800000000000033d2a0002000000030000000000000184003e8c747400000000000000400110e90000000000088005b106000005d4004a800000a50000000000000000005c000000002c,
0xf8000000007701000000000002300000000003b800000a76e4000000000099000000000000007450000000015c480000000000000000000000000000000000000000000000002188c0092000250000000000000000005100001c0000000000001e400000003d00003c5800000000b90000000000000e700094000001809400176000cc3e80037000001df1d8005c8001280034604000210005219c004c400,
0x4bc00000000dc42314c95910b00000000000000000000000560000010d1e000990000056c000006c0002044000430000000000000000001280000050000c8000000000000000041c50016d000000000000000000001a0003a8b2230ed0006c00075000004700000000000006b5437709643cb96f80033c0000003000155091426888000000000000052054000011e000e621c0025400002130006b00020,
0x848500024000000340005c005dc000e00000075014d50000000098000000000042c00000000000000000270000000021400000000000059d213d0000000000000590000000032a381a8113dc0000000000000000038400000006100000000000000000000000000040c5140002200000000003e22f000000000037068000000000c00cfa011ab1a0fb0006800031394e70021485c0000242001480000000000,
0x7a0007c800000fa000005b40000000000000000014df00006802036810003bc000d8000000000000000000000000000000001a895080aa0000000000000052f5b15047912c1537400355490000000000270005200000000000000000000000000000000000000000000000004000424a800000000002b40000076000e3208002703d001212a4000000000000690000011c014000000000000000fa0000000000,
0x1273240010800000000017c000000000014c000140061000001260c00000000000bc00400000bc000000000000275000000011300000000000000000000000000000000000000e0000000025b0000014548000002980000044000e945000000008ac000000000000000445e000590af1625c316531b400000000000000000000002708900000000007e40052000000009d8007cd2a029df,
0x7c00249001050000000000000a425000008000006b0c08b0800000000000ad0002f000000001900060000000000000000000000008c00033000000b800000730000068c8200000000001140000000000004dc00574008b0080007743c002c9d20000000135530000000000000000000004600000014000004e000000018108c000004a29800000000000000167000d00011e00000000000a40000000,
0x114d02f23500050000000000000000464a5001941b025000000015a0000003800130000004823000308238e1f1000002e000000df0000800000284000100000000000000000000c000007c000bd52000000000000000008270ac62c002b80015cfa00800000002580000000000000b928000a71a0bb2746f002003a400000cf1e0001d0000a40000000000004880000000000000003b024004f0960000000008,
0x11d0d00000000b51cc000000000015000000002470c0031400000000005a0006b3917c0000000044000a30a8213a400001250400000000000000bc0000000104000000000000000482946c30882000001200000000000750000033000001090000000000001110000000178001490000000000490cf000000000000000525e90006c0007b5901660468258000e8002a4f1570540009304104,
0x274e34ec0000000000002a80f108000000000000001c0080d01ec002300000000000000000038c000000000000000000000000047000004e400001ef1f5fe2000018000000c80000b000000000000000118000000000025628000003100045000000001239c0000000000000000900000114001580038c00000001104d1b000000860000000000270003a8f800082001682ac36030000000000000,
0x28cf1154001a000000000000000000000002780000069000000003e004000000012c0000000000c80011c00000000005ecaf00000000000000a000000000029cb50000000000000cf00000000f8354000002e00000000008e80000000000000000000000001952e00000000000f1000003400000000000000883100000000681a873000e1000003740002c0000000000000009e0000000000000000000000000,
0x850009400000000ca000000000057c68000000018a000000505810c7300000001a200000000006b4000480a000000000000c000000406400000002a85a00069000005dc6c6040000000000000000031000000080000000073559be66918900cb22171080a30ac9c2f000048003586c3ac000024652000000000a4000640000029000e500000000000023200000000d40009900000001680003b4b02e00043,
0x1c4dc00149000000000000000494c7000750a4fb00000000002c400000b30bc0000000000000000000000000002c40000000374006d8a579800000550100010cef000000014900000374000000f000fa000000000000000000001a800000350b00000000000003800000000000000100c000000003c00068000b1000a700000868000000028c20000006500000000000cb00000000000000008c380004629400,
0x9c000201a00039c00010000020908c0000000000000000000002524dd000000000000000001c36c80041007834002a8f1264a3108bb00000218000011700000144bc26000000bc0040000000000000000027400000000003100000000000000000000000000010d000000006800000000000000000000000000dc3105c0033c000000000000000000011900000000000a800000230000000022001b100122,
0x4412c00000006487400000001ae001350000000000000dc108000010c00000245640300002852000000000000000000ad00000000001ddf2001d8000000000000000354005100036400520000000000000098000000c0011068c00000fa00000000000000000000000000000054cdd000004e0bb384d0000000005152c000000000111000000000000000000000000000000000000000000000000a9,
0x4f628002bc000003b08c0070dfe27019000000000029000001cc00000538022f1f60000000000001ea000007e46e00000001481a0282a006668000000002d5a0004f0000000000001281f0dd610bd000000b8ff1c8002d4000000000077000af371070000800000001810004c4cc000002a0000000013000000000033c0000000000004860da04002b80045c00000000000000000001ab000000080000000,
0x2700000000002ec680000000000000000000000000000000000000c00000000000000000000000000024c00024003e9e2364002600000000000006807d0007213c005f1a30000072c000001400000000550002600006000000000000039018073a44d114004002f000c705000000002f0000000000000000002a468000030006c001a700000130002e00000000000000000000000118a3000000000000000,
0x938000000002c000000000000000001a000000363ac000000000000000001cc001780000000000008c14963c000000042c00000f75d4680015b0b1a700000000009a80000000000000004c000d5001f8000c77fc850013512c00434010000c000000000c1bc3000000000000000000000001ad26400445771a06c37000001a6000a90144d1bc000000000000540000000000232000490200000007000bc00000,
0xdc0cc00310001b8000000008cf10cc095e83a000bd1be2b33400000090000000000000000740900000495940000043c001a0000000000000000002f0000000053c5350424000000000000000000000f000000000000020000000002e40000000000000008c000000000000000000000000000000000bc09559000000000075cb55000000000000000018a0006952000010100a80626425000001802f,
0x5f89f00000001cb11c000000032d107400000000001c54d5ad1800222868000000000000000000fb1dcb46b400000000016714c0000000704255f400270000002a0000000000000000002000099000004346c2550c001c0039282a800000420006700000000000880000000000001a067000bb0000016c0000000000003440000006000000c8002dc80000000000000000018001b00000000000ad0000000000,
0xe700003478485212806ccc0000000111000130054800000000000000000000001ad1a03b000480002d00149001453e8d30006a8dd7b27000002740000000000000005340000250274ea00800000000000000000001c81440b0000800000001a7000821b000001664e0399f00000000000000005802400222142a8002c0003dc00000001a800000000c9af000e1304e1000000000009c0000000000000005b,
0x848e7f400000000000000000000002fc2900000000003e82f0000000000000000006a284940000000000000000000000000000000000000000001ad1b4a8000006c4000007b000001a00000021000930000005c16001220000000000239680000300000000005580000087000001ac0000000000000000000000138cf1386837c0052000704000009200048000103700000000000000002000192,
0x6c04000000000021a0000000000724008a40022000001721145f16c000000000000000000000062c00000000000000000000000012d3c4f90000005cf803c003904d000000000100000768aa000000000000000000000011e22c9c1600133c2d28c006bd48000000000000000000a60000000000000006980021800000001a0461b000000007246a7c55d704000000000000000000000082000760003e000,
0x4d00000000002280000000000000000000000264007051e0000000000000c6000000000000000000000003e2208200000000000009e000000000000000000220021e000047b0033010337c0084c00014000200094800000000000052800400057cc0b33c0322400000000000037c00000e0000a2000761a4d3000000002400000084250000004800000002580000000000002486866000,
0x12c002980d2cc0a00000000000013c3046800000000000000010cc231c000000008c0000000094001a005000010000000000000005752f1a1b0208001d800000040000000000540960b0001b10d0004f00015370000000001c00000000000034c004a8000000000000000002200000000000007ac001b446181091d409000fa0000000000000003c4565c8001700000000000000004500000000008840032400,
0x2e800000554d51c0020d008680144c1ac6a00000000000000000050000b40e400000007d40000000314009240084c000000000000000000000000000000000000000000650000000b0000000000000110007900000000e4088770000000007000b1000001e8e7000003859f000000000000027000000000000000000001040000068000419f8000000034c00000000000210c0000002140002a800000000007e,
0x3a80033e7e001516b4cc0280000000000000000000000044000000000019650002806001400470990852708443000000000000000000000000037c000455b000004c0007f8000002100000344aa00076508da0000000000000ba00000000ae0004400100000000147a0000b000000000020812340000001b2740038000000000000009c000001400000330130004d0b8004140053cd96f400000670009c,
0x15000000000c9000002c400000005200000000000495240000000000000002a0027313800000000000000000000b500000000df0000013c0000000000002702b000c1270b71ac000940000000000b73917f4700000043000690017d000003c4290003000000000000015000046008000003400000000003b46800000011a3139286b4000000013000248dc00068000dc000001b8000000000107000b8,
0xe000b840c0000000000000005600000000000000000000000000017221c53000000000068c2c2a000084000000000000000000000000000000008acb3244bf00000000006ac000004913c000011c0004a0000000000000e113c000000000000000003900000000000000007c388000000069c000000000000140000000000004000cf001d9000003340000c7702800214007e0183840000000,
0x5800004000000bcd0000a30000014400000f0000e60012691800000000009d2a0004740000000000003d40566800000008400000000000cf00000218cf00000000001a00000000000dc521c300000000000000026400000012dc93000006c4000000006c97520cb0000047000000003a800444000000045000000000006c000000000700000000001f40000000001100000000000000000000000000,
0x54c001605919c000000000000000001b000000000002c070431dd1b00000000000000000000000000006e0c800661ab001a4000e9868000004e000000000000000000000008d7b115000001cc7c47000001c5000ac128710018900000000000367713c00000003748000149000930000000000000000002f000bb6249c000002f0000000029400000000000000000051530004f00000080000018b0000000000,
0x1d90200005c0000000000000007500190000fc001d06840c0000000000000003e8dc0000000000364004a8000000000000000003f800000000000000000000000c8001a40022894001e61180000000000001b000000000dc00348000000000000000420000000000000c0370990000000000000e254c050000000000000bf0000000000524004c40041400000001482e00000000000000000047000fa,
0xf1000b9000000001914c5c000330000a42c006f8030000000000002130000000000000a500000000000000000000000000000000000021d90000000000000990008d00000000240b800014006b400000000000008800000000000000000000000b40000000001e57680000000000000014822400000006b40000006000000000000000000000000000000000cc0009d000de335a000000000f500000,
0xcd0b92a0000100094090000000000000000000000000000000003982f1b4000000054c0046400000000004d00060000e6000001f0e4001ec000000000000000000002ec00388000007b11400000002f1462dc2f7d97d344857d80010800000002e000228950000000000000433e043004000000031803000000000053c00264000000000000000002640039c00274005280000000000003115336237,
0x4940000000000000000000074001ac001ac3840000000000000000000000000003889900000002400000000000000008209d140a800028000000000000045000004680000000000002180000000000004b8000000300001000000000000000000000000037000000114d4741081200000000021ac00000001598b6bc000000000000000000000042c5968c0000000000003a80000000000000002d,
0x1800000000000006b45700069001f8000000000000000000001b4cf08000170000ed5c414930000000000000001800500000000000007b00c0001cc900000280000002d000003701d0002f000000e1c93e00000000270000016e4c80000000000000000009c00000000040054d960019b000000000000000414000024c15c000000000000000000a4ab00154778001158b0002b00000001ec00146934000a422,
0x42c482640000037044ba0000000000000000000000000000002452a2ec00328005d0000000000000001a50000037c761a0004c0000000000000000228540000000000000000085806000000000008000000000000083405000002b4090c400000000ac000f8cf1a8ea0353100000001ad000000009400000921440019200000000821b474000000000000000000e7000e1000250019531c0000000000e700000,
0x3ec00000680000043800001af001d100000001480008715998000001b04600c5011860000673bcea00026000000000000000000000000012400000000c40000000000000000029056000000000000000444b9270003a8000000000000180166d8000240014c0000000000671c84e000000000000000000000000000000668000392a05da300000000003747000000000006b4680ad3a1a000,
0x9240000000000aa000000006e0006c69c00180000000034842000026880038800000ca00000000001200014c00001280002f000918c4253281a000006f800000050006900071001544fc001d400000000000000000000000000000175130007140000000000000000015000000000000001c0000027000000003e0010c7a13b35c00000000000000000000000000038400168883e000000003d549000000004b,
0x11400280000019f000000000f00000000000000000000000dc00000814000000000000968000015000000350000000053400000430002d00000310061440000000000262c5a5000001d80300000000000016f0005452400000000000000000000000000003c6e000512fc00000000000000000000007018400000000003dd7b01c7300148000000000000000000000000000000280009c0000000000000,
0x54d9d0000000000000001edbb000002a0001a0c78e400002080000094caa01000000274880000000000f8454002d89000000000000000000000000001b4000bc040018568d8f5340009cc21a93100000000683c548045483e800000000000013c00000000010f000000000000000001840000000000478000c8e3258001080000000040000000000000001f22c80024c000000042c000000000000010c93fe06,
0x28000000000000084000000000028000000000000000000000000000000000002b0000000057c0000000000000000004000000000014e1603300000098cf000fa00149088a2000001ec0057c002180027000000be1412d0000087c1e10cc22dd410cc59099140011b2240000000048000000000000000005300000000000000005700000098000004c0000076000378420000001c000000000000,
0xe4080000003e00000000000000020000001c9001b60000000008000000000054d5c00000000000004b00000000000006800000000000012a760d2000000000000000000483700000000000fd2346d000ad00d0b0280733c72264000c00000000000000000000000000000000000208000000d000270001580000000001050004b250aa1e075109ab00256000003a8b80011710cc9000000000000097,
0xb000000000033c911a06c0000031c001240011d9600000000000b86d0000000000000002080014407000070e4000000000000000000016800072000000000001000000e669c000000000000001b3000df000000040043000500bb0000017c0000043000b20000013c0000000000290000000000000040000000000410393946800000000011d40000000270353fc0000000030000006c000000004300000,
0xb57ecf34a9b1690a70000000000000006b400000000c40092c72010000000000000001a70006e308000ece1018bd00000200000000052000000ea02454010f0000002bdab00000001361dc001a00000000099f8000006b80000000000000000000000000cf0000000000000006dc0001c00000000012a00094000006c468088dc4a97b10c00000000012e034dd1d60d00000268b20009e43000,
0x148000000000000076000000000029c00000006dc0000000000000000005800000000001100000088945c0e900000000cf0000000000000001a0f80000000000994000023b0000031c0000d22000000000062c420007b3f9de000bd87df2000000025a10c000000000000000004bc330000000023000450a000000dd26000000476c400000000b0130000000036000680d40000000000330000000000,
0x13c0000000000000006c0000074000000000000000000000005f400000003300003000000000018421c7b000003402c228dc0006961829000b7004533289e000000004a07800014b733c00000000000000000000f43140000000000000000096838001ba000000009334c000000000000000000023e000000000003800000000002b0000000114130002c468000d8000000000000087000aa000dd000fd65090,
0xf60000008c0000000344bd00244460f8000003580000000000000006c0000c0000020800000130000038400000468ddd10863d000000302f0000000000000005f00000000000b34653a00000000000900000000000bd000cf6bc00001661a0002f4000000014c000019400232001640008a5a8003725c000450006c000f70000000000000ca2c9481c80052400000003e400000000a44800c00000e10010c,
0x28745f20d2240027000000a90f800000000000052c000000000000000030000000000000000000000000304cb288af3b8f837482001b1000000014e0c82d7a41400082385a61b02f00000000009f400001ad0028100800000110008d00000000000015d00045001442080006c00080e100028000009e0cf000e90005600000000000000000000000000012364c006c40004800000d6000000000033df8,
0x410000006c1242438800001220006b0000000000014684e19000050000000000000000001dd110002e00000000000000000008800500000000000000000771f4001cc00000000021f0000000000000000015b0004f0000000086000000000000000000f7000470000000000000000000000000000000809c000007f0970003f000001040000000000000000009c0000000864000000000277001ad5ed3c00000,
0x11c0000000000005501100000000000014a0000e000000000000000000006140027000000990007b00000000001a0fe398680000001c00000000880000000001942d400000c90000000000001bd00000000ca3000008c68590006e40052c000000000000000001389e000000003814c00000003640b064a20004500000000000d80019daa0000200000000000000000068000000006800000001330dd04,
0x2a400001180000001800000dc00000000000000009c5500000000000002d34400001ec00000001b900c00000002e400000471cc00000703652b000464e8004e400000000009a000000024700000000000000000000000aa0000000000000004c80000000000000010d09c7800000088004f4000000000000000002cc05000004c4cf264002f8b1000000000000000704001040800000000000014964800,
0x2b0494849d8f8dc33c001d400001a60000000000000000000000000384181413529069000e531400000f8090000000000000000000000030c000001c86c0000220220000000000000000000002100000000a23840000047000b10000000c000006b08000218cf000000014400000000001ec0100000000480000007868000000008700000000e10100000000000000000000000000003b0e8000000000009000,
0x900000098960bc000000000004c000017c1cc0000000000003c400000001d00000000000000000000000000000000000000000dd000000980000000000b8000a3000000000000000000000000000000000000000079c00804113c8000000000000000000000048800000000000044c000000000005000006c800084530000000000000350000000000001332746d54cf432984786540000015820294390024f,
0x7f000000000840000000000000c000001400000000000000001a4000000000000000000006c00000000003146f34000000af0000000000000001d0041a521000fa9080000000001142fca70000000000000001b00000000002220ac2470c000006c00000000000000000000000003700000000000000000003c00000000006b2bc00000bb41c0000000200030b80001c00000000001300177000480000000000,
0x10c00000001a4001a800000b909c000b19b00057000003f00000000000000010a000000000028cdd00000000734dcc411468370d5000006b400000b800000000001b05c000dc3c800000001b0002080000000000000000000000080aa0000000000001eb00000000000000000000000ea000003751c000006b4001a4b3000000000067c00000001a0af1a40000000000000000000000000000000029cbc00000,
0xc0c424c001acdd090001d86800000001d346800520820a0dc04c5700000000a14254400007000000020800000000000000000000000ad0007500000208211d8001a00000000000001a00008868000002240091dd42a84e001182622f4880000c9d1a000000004b0000000003c936f801020dc2640000000001ab0000700000000000080000c000000066c000000001c00000000a82300045000940000900000,
0x6680100000290000025200000000000000000090000000006b4c000140004e4004886a0000000000000000010d2eca30000091caa0bd33001b900000438000006a2643800000000003ac0000000000000002b00000000001b001001586c8002a4000000000000000000000000000000462083600000000005c893000000000028c0000130654fe3c4110019d398001d00028000220000000000000000001f5e8,
0x8d00000000000000000000000df001de52000000000000000000000003e00010d0500000001f8000002cc72001223486a2dc68000f90000000000000000000000000001171a000149b90006c2c400228a8110005dcaa0000000000002030012a0000000000001b000000000000000000000290000000000000000a50000032000000000000000000000dc00000000a7000ca00000,
0x1a800018e97246800000000000000000153002440000031d9700000214000000000000001234dc00000900000000000001c5001c5000000000000000000460e05d8ac2100400001c20880000000000000005004c00000000000000000000000000000000150d014c00000008fc0000000000000000000121268000280000000000000002b3717243009000000008600000000000006e108005200008c0000000,
0x3bc000000000000000000000000025000b80000000000000f8744000005600000000000a51300000670002e400000000000000000000000000000000000e100000000000000005000001f4000173ec000000000000464000b4000002d001ec00000000001b800000770000006c2d00036000000009c0000000000000003840000000000c60000000000000560000085c004440000000000000019b0000008c4b,
0x6e5430000000000000000000019c000003b698001523000109020c40ac0000000000000000033c0000000000e619c4f5dc9100000000000000084ced000000b899000a0000000002904c0000000000000000000042000cb001840003200077000000002448800000dc2a031000000000016800000000000000000760000000000000130000003b000800000012c26000001a000231bc00042004000000031808,
0x250000000027000000000ac0000060378005b000000a300149328000012700000000006f800000820012a0000012c90000004e000000000021f1a400000fa000000d800000000010d1a000000ea000005b400000001a0007540000000274001157000000000730000000000238000000000000000000003b000000000000000000000005c00000000005c8002656a00000000e5000092f1110005a,
0x9c54ca3001960001b0001035800000005d8000000000000000000000000000000cf000001a2330000000086494000000000000000000000000000000234ac000c400000000000000000000280000000000000d100000698f100000214000842f0000026000224000011e8e800000f826000000008b400000001a042001430004f2c63d0020929c0000031010992224600001001c30000074800,
0x3740040c000014d35c24000a500000000004440000032000000020c03800000e200000000000000000000000000000000000000003b400000004e4000005000208000000c0008bc0016800000000800000000000000006c39a5f1a100000000000014000000000000039400000440002503843000450006c0004c11000600008d80008400000001a00000000000681580000133000000009d504000000000021,
0x524000011d000000007a00053014670fc0083dc52ac69080c427c000019d0006c00000000004413678099001311a06c0000000000000000000000000000002dc073e00018000000001dc38360ac16000000000000000000000b100000691ed308000018a0023700000001097b0000380006c000000000000000e400000000000000000000000dd0000000000001150000000000001d1265ab21c00000df130cf,
0xaf208d410cd2088301a000005393e4a300000000004a96c0001ba1c60000000a467698ac000001061000000000000000000000000000000013c0013c003e833554730000000000000cf00000000004ac68000002852a000000000000109000000000000000000000000000000000001b0005a400000000c4000cc00001fa000bc35800000000007700000000003c4000006c3180000000000003840000000,
0x1a0000009a278e3000000a000000004d800000dc19c001cc4200000000000007321400000a50009e00000000000011700000000000000000000140ea000001ac0000000000dc425d7000000002c0000048400000000014f000000000011025000005400057c13000000000000000000001409c1a001264000000000000520000000000000000000006d0000000034384ab00000000681a0000000000000,
0x1d801000001ccd21d0000000027000524bc000030000000000000004cd162408034000000000004b3c61750400000000000000068000e068c0076c00000004a800000000006c0c92100000108000000000000000dd0000000000000000000059c1933dc5000a33840006c0000000084000004900000000000000913c0000000000000016700000000004f4220000000041434000000000000000000000e00000,
0xa2000000000000c000bdc10e06c00000000000000006c00001450000000258000860000000000000000005e0014c088002e190000892640054c0015812001a6270b7115530000000000000000bc00000cf0000000000590000000000000318000b8420012e3447300000000000e034244001840003400000211a400000dc0c4000000000000000000000000000000001a000000006dc00000000000000019,
0x3840000000000001b09c68043610000000000000000000900029ce21a0031e0000900069db100000000000025233000000000004a6995b0000000000000000000000025001504746c00000002394a8004d4000000000115000000d00300000000203900400194000e700000000000000077c500006156c940000000000038000000039400000000000000153160bc00000000000000073d79000000000001400,
0x3743c11055001af09400001ad0b930114002f0000009c0000028497104000bc002a000000b70008500000000000000000000000745a40021400000001bc0000000000000007b0905a0000000c41000001b0000000000000000000000077d9b54d1700000000704600000043384ed0000000000000000000000000000001dd42058d30000000000000000000000000000002280000000000007e0000002e,
0x2880013c910c4002f02300000000007f000000000000c000004842328255000200000000042000000000000000000001d40f00000000000000000000000000000000016000bc000000005a0008a000001d00000000000000009e000200008b8dc2719d11000004a800174000002c000000382c0008000000000d6000000000000137438000000000000000002686b0806c24800000fa0000000156094000004d,
0x2fc00000003d0000000000000000000000000000000c79ec24304a30000000c00000000000000000000005240000c00090000bc00000005d81b0000000000150003752210d6d000000000000000000aa0013b001d000000001ad56800002652400037800000000000000049000006b4001cd5b45c0067d499fc0011000034006bc000840000000000000000000000000410000000000000c700000,
0x3700d01c00000000000000000000000000000073000ab000b90000000000000000380a2c40027400000000cc6c0000029c0033ce74cc00000006b4000000000000000005dc000006c000060000029c284b0000b0130ec6d5358a0000021c0000000000001a01a9d40000000368e9000000000000000374ab0017f00148001116b47c47842000001c40052400000000010b098002a8260000000069000c129cc2,
0x2a9102ac5500000000000000000091000dc0000009800634000018a000d900000001bc4740002c00000000597600075000730000039cdd000000004c000002b5a800000000001d000000000000043000000000008800045000dd00000000000000027800000000010b094000000019c000014900000000000908c538270c00000000000000000000000270430000093000000cb0016c000c693c00,
0x2e8000002300841000c90a58131d250000004400028000007d4349248c00000000000003400001170000000099000e419c005240034cb71b0007251709800000000000000000000000010b0016f001c9000f1768d34ccf18349a11882000a700000000d9000061ece500000000003b0200000000000000001a40000000000000e40042c0008c003a4440013b181110004300000000f10000075c4e0000000000,
0xa30019200000090682e4ac56400000000000033c000d800001fc00019489233b02208c0000000000000000000000128000000000000000ef3153692400080000000000000000000000000023000000000000000000000000000000001c3000000000000000000002812200141000002bc0000000000002740000000000000000000000001c3000000024a000081b0001b0000000034400444da00000,
0x1b00009c00000000df114000026b01400000c4000fa0000077400000000000033cdc0012c00268000cd000680000025460000bc000000000008c00000680000000000208c8000002180000000000000000a000d168ce7000000000000000001105f8000006d3f400000000001710400324000000000c006cc000e0006b4000000000000000000000000000141fc00000000005d8000000000000,
0x43909000e100000724001140022000000001a12f000000000000000001ba9cc6d00000000000007300000000000000000000000005a800000006f80000000374480000000000000695240024c00040000000000000000cc3500000c0077000000000000000014000000000000000000000000004800234005b553000000000000000000002500000000000000010680400000000000500029964000000019ccf,
0xe6000000000008c0000099000003e8000023a00000000003342f000000000000000000003e82a2f8000000016c000680002000160002c10c2c45a0000000000000000000000162350000000000000000b40009f0000048800000000000044d6813c00018000000000000415a300000000001a0007e0a3000004b40000000000000000000000000990000b0000003c00410600000000000000f1000005d000,
0x2d800000a837c00000000942c000000000000000000000a4911a000000e82b400000001a1b91480000000000000e4dc00000000000000038045039000000000000000003789c458f40000000000000000003c000000000000000000df0002f00000000000800264c003522600000278000000000000000001cc32118003e9480000000000000000007c000b7000002b0000000000000000001a400000000026b,
0x6347610468014680000002966000680d80000000000001a8b6674a80000000000000001c80068c0006c0014d14258962c800614000000000000000bc118003480000012000004145242c003c06c7b023000009e0c73080000000000395209c000bd00000000000000000000264af00000000fe1b000000000016800000000a9214000000000000000680004f0000000043000004bc000000000000540f1,
0xcc0000000000bc000680000700000000000000000000000000000000042000334ac00000000019a000002a800484000446c000d6000aa00000000463b40000128000001b0f20480000000000000040000000000000000a0000000000000004d400000000002852400000f8000000000083cb71803500000000000008700000000a300000320008ace2354680000000000000000000000000000000000040000,
0x9da30000000000000cc53c006b40069c0000000240082f000000c43a4000000000000000a70a84400000324700000038800000420016733ddc00044000002e8e7220009f40039cbc0000000000000000000000000000003402a0004f055af1a07245c5900000000000004200000000003c803154502c50c2580033c006b4000000000047000f72e9790100000000000e00014900000000005c4000000a2719d,
0xfa0000000000000000000000000000e70000000000000007f000000000000000000001c568468000004a000000001a00002c00328210000000000364000000000000001090009900071000016cc69000000000000000000001d0f100000000a71e40047400000001180000000000003a40000086000009440000000354aa00000000000000000000000006b0990010e00000000f82c40000000000000006b,
0xa73bca300000000000000000000000390011441c0000068000001140000000698000001028122090992485e00000000120a4dd0000047400000003d40025869000007b0001a000000e1000001a0000000000000000000000000047000470000000000000090000000000431ad7e00000000274000840000097000000000000000000004280000000000000000000000000002600024c0000000,
0x20000000000000dd0000000000000003c4880000000000154dd00000240001ccd1000000009d0000000088000004cc001b40000000000b10000000000000003e400000001cc000015933c0039000000005e4520000000000025157080c0eca0028260000000000000000000021977000000011039c800000028cd96180000000000004100010cc1104000000000000000052716f1880000000,
0x23754c00084001b4dd034432150c334e9000002183e44c0000000000e1000007143e32c1b0000000000000000000000067388a0000002a9d3368002ec00000009680000000080004d400001eb000da0fd49000000000000000000002bc00000000002c000008ac005dcdd9a8000000083800000001e80062c000000d00000001b613002000e500098144482740021800000005b000000000000062c0000000,
0x68124000bc825b4005540034400000000b4e1240001f000000240000000000000000000000000158af04ca20000000000000b7308004340028400000000e0000000003c000000013451038000004646400348000004f00000001562c40000000000000000000000000008dc0000006478fc00000258000000006c00000000000000000000003c4af0cd36290000006c0000000000000ca000000000000000,
0xa8200000025800000001b000001f139c0004400000903e886704003fc0010c00000000020c08c003a4e12dc00000001a0000000068cfe00000000001b0000000062c82000000000000000000000acb700000000000001020000000bc2f13c508b7310008dc6806c002ac00000003e1a800000001090000000000000001a532000e90000000000000930000001000000000000000000001ec000000000b00000,
0x8c000000031c0000075000c272d1156c0029c420a40000069000000000000000000000000000000000001a04f0000000000001b900212000601080000000000000000005c4f000de80800001ea000000000034c00374005a40011000000a9000990000000000000680000032cef16e1306c0000000000001340000000000d700000000000019442ccf000000000000000000000000000036001af33c69,
0x3c895000004f441000880010c5f11300000000000000035c0026800018000019d000000004338c000000000000000bb000000000000000000000000004c0000000000000000000000098000000000026038b43e082590d55f06800000128530003a0000000000000af00000068000000000149000760000000000000b867c00000000000300000000b8260e9000000d800000000000000000001720000000000,
0x2530000008121508df00122000bc0006900000368dd160e16d8a5400000000016041108854d8000000100000002300000000000000006c40000000264000000000000000001a0006cc6f03000398000000000000370852a60248caf15800000000c800000000000000000000580003b000000000000000000890010b000b900000001a6000a10000000054000001b0f80500037c000000000000000dd,
0x31ce746c00000ab000000000009836000687742b0011a000000cc00000000d444a14000000009c00000000000000015138d24a1c30005300093010000000000000000001b833030000008a00000000004a8001493a59cb200000648357753031400000682480000000000000000028c000000031d944e15c1a0361550c2bc001a000000cf000250004f0014d000004000000000000003268800211,
0x7509503c000020d00000000946bc000000000000274009254b0000000068000cf8dc000000031c0000000000005240000000000000019400000000010010c00000000e200073158b800000000004c2470887900000001961bc0000000000b8000000000000000000000004f0000800000000001a0000004d000000000000000000001a0a40a08200000000000008c8c8222a9c52e40000023,
0x102a074a723014000005dc001061f000c900000024005a000094000009c015280b021668b13f80000154000000c86c0007c00000000000000000000000000000001c071a00009000000003b9360000000000000000000000000090033852b000000000000000000001d800000003f800140005140009800000490009700000618cb00000000000000000021000000000000011000af0bc00,
0x300000000001681b0002a8006050e000000006700000000000019d1a0000000000000000000080037479000000000000000000001a0006b476000003c490508990000009401000005c8001cc0000000008001a4000011e000bc0000013c18218001e4000880000000001157a00000000000001bc005113b00087000a400069000430014908c960002f520006a4a21a00010c00000006dc00000003854f3854e,
0x2bd2a0000051022000002e400000001080000000000000000045c0015400000000000000000000000000006400000960004762ccf0880000028751a61a1497a0d03ac000000000000000084383a000000000000000000ea000000a4e30000236800000000840000000000003e0000014e20826318000015a2780000000000000000800000000f80000064c9a0082000000000000000000000000cc000001a000,
0x58940000000000000001a00000000000820000021c00000b21dc8500000000000000044400001b1080000000000025208003e8210000000000000f128c00000000002a114000000000000000000000019dec1a8000000000104080380000000000000000000072400525ad3840013c000b00000000370200009c000000000037400000002b40000000000006c4000000074000034002a00070c94270002243a,
0x1800000001b000000002c8000000043400000003c4000010c000ca000a3000006bc00000000017c00121000000000000000284000005b0000025069000c9000000000000077a18310000015400000e40d0bb000000006b000360309c2fc922440000053000510009d26400000000000000000090c6370000000009882000000000e1788700001241cf0005e0000069800001a7000000a0000000000000000dd,
0x1c00270000000020800000bd53800000bc2bdcd00000844000000001e2823194001720006c08c000018d8ca1a150002f00000082000003e0000002973800000000003100000000004700000000001c33d400000000000000000000003c4c50000000000264710002e000003e00000074001b10004b00000138000000000000000007a400a15a727074568aa26400000ef3882e10800000000f8000000065000,
0x1d127800120230000050400001b23fc28000002e0822240000000000005040000000001fc2b400000001d0007f40000073000000000000000000000000000000108006740000000000730002f000001b00001000001ad0000000000000003c1100000000000000005f000000001b000000000000000000000000000000000000000015600000000246e4006b4000011400000000005e40010800384602b000,
0x7244400000000003e000000003cc000000000000000314140037008368108fc190000000000000000000000000000006040000000000008dd152cc004a8000000000000000000004a484004a000000000000054000000d900000000001d0000005031000000000294000000324000e80000000001c500000000717b800000000000000000001245240000000002702e0bf6c40011400000c7000000002000000,
0x6e00000001fc2580009400000690019d0000029c000000000000000000000000000000000012a000001b40000000650c576c120000a000890014b22053180dd10c000025c00000000a7000000000000000000000000000000001a30012b32877000002e03b00020000000000700038000000000008c00001fc0000000000000b100193000001240000000000002a6813f0242180012800000000000096800,
0x31800000000000005076444000000000000000000000000000000002e80038ded0000000068000000000011cd7000000ac0048800000000004a0028244400000000000000000002221c0005e42733c00160001a84208c00000003d8dd000000000000000000000000b2ac000220d524b700000400850000000000001462000000000000000000000000000000025735d9a000560b4000014b0000000000,
0x1a000000000a400000000001600000280050400002c68000c2108221b06d2f0000001764826000003e0a00000055804000000010b0000000005001af0004437000000a7000320000000000240000200000000820000e45c000190000000099000ff0012800c00000004740000000001640000000000000000000000000000007f40000000000455e1e0000e7714e51a1ec000003640000000001370000021c46,
0x56000001140000000000000000000032000000000000000000002580054ca9488df0000036400000000000013c00704000000000000000986e40f000e100007000c43640019c000000000000000a75dd9d114cf000004340000000000000000000000000681040000000000000000000000000b70009642c003bc0000020000aa0000027000000000000000000000001b0000f800000000000000000,
0x932d0001b4001040010c0000000000009780013c000000000000000001200000000000000000000000260000006c000000000000000014684cc2f0000000000000000000000000628000000000000000000004700000000000000000111000031d40047800000009240000000000e41cc6e3e8c0000000002400003000210000000000000002c4000000000000000004e400000000002b3fc0000d8600000,
0x1d9181400007400000860000000000000003f800000002240000000134002189600048284000800000000000000007d0000000000000040000000000524000000004daf4540004400000dc6b65f57400000000000000000000000a40000000000003f8000000000069698000000000000000000000000000000000c62f000000002e00000000001a822000000000082000000850015600029000000900000022,
0x6900237000090000000000000001ac090000055867668310000000000000681a02a0000064400000510004e000000000000032000000006e0000012c00000004e0004a80000000000006e8e3348000000000000000000015d510001344321c9100000000004100024c82000dd000070000011000000000000000000000000000000000000000010f001de1c0e27019b484820000007400,
0xe54b11c00001510000034400000008140000000001c54a0683740a7b0009a4003280001c005bd6a00138000870000000000000eb0000000000000083646837032000000002921482000000014937cd5000000007000000000000000000000000004a800000000010e000000007e0000064800000000000000004000002e000000a1714297140000000000000000000000001841b894000004ec0015c42,
0x1b00882148081412c400000000000000076014c73ccd4084bd020000000000000000000000000000000000003e000000000091000010000000014db20000026cfa64c0000000000000000000000098000000009c000000008c00000b7209314ac000b8004bc2310893800000018b000000000000000000310016a1587b38c000000000000000000004213c00000090000033c000021f00000000003b40000000,
0x1b6000001cc0000000000a519c0000000000770000000000000001d4003c5772406d1a000224000024e0cc002e1c171c0000000308a50000012400000000000021cc20000000000001e0698cb000060022f118aa0000000000001b300000000f000000324000000013c00001040000002cd50002000000000770000000000078000002300000001e91417b000000200020874000006bc006fc00001ec000bc,
0x48800000000019f00000002830f0001d0044c000000ee4bc49000000000000000000001f00000000000000000000000000a0364d20000000000000b90000000000000000002f669250000d000d9000000000037c000000000000000000000000000000001a000000006980011c00000490000000000000000009e7c8863742100000000000000000000000000ac311b000000003094800800798000000000000,
0x270f1000044f1c800000000006040000000000000300004c030000007400000000000000000000000340000000000000006700000000211d400000000007000000000b6000000000000000000001d400228000004352000628000011576ca8000000000063c001180000000000460004900000000006b800000091040000000858dd000cd67800000000000000000000000000000000000000017700049,
0x71400000000000000000000a10000d1400000000000002440000237000000000000000264000000000000001810f8f0000001b2520000000000524ad00000000430005e000006c4007f030000000013e000002885d000110000020000000000008800000248dc1a8bf0000010d2217800000000d80000000019ab0006c7640034c3100000,
0x7a82d0c400000000000000099000002a00000000000000cc00000003dc00000000800003c31000007b40000000000000000000000000000000045000000003e8003402402800131222d40000000000c5000000000000068504153e0dc00000000000014279442484002b4030940000022000003746e064000000019c00000000000000000000000000000000000ab000aa000470013846981271a709553,
0x3b8002d40769c000000000000000d4000431d8000000046000250e10003528800000003d49d01c0000000440366ac003280000055000020e80000000000bc00000000000004b2e400000001bc009ac001d0005b00043cc8384001040000000230003f40000000001090000043800324000000000000000000000000000004000000000000000003240000000000020000000069000007b0ac524001a800,
0x365a400000000000000000078000000000000000e208c00000001a800000504f0f700000171b11a800000330000092cd12300000000000000000021c001cc00000000000000000154000000000000000e16ec003b4420466f4ac000000000006000003fc00000000000033c008ac000008800000080411a0001ac00001140000000000000680006c0003625173220c80413b9e800000008b1490000000000,
0x880f000001299a0000000092149a80000000000000000010b3300057c72000cf41400428006b4a2000000f4000000009c000000000000430006c4005dc0d00109000000012300000000006510d0000000000000680012f0ac00000c5000000010c000007ac0033400160001b000000000003b5dd3e6500600000001a6000b70351c324276e5ba001840008e56c000000000279074fc1d94b0c00011c0000142,
0xeb0000000000000000ac00000000000000000000000000000000001cf001500000031400001230001500000000000000000132000000000000000001c50000000000000f40000003800000001b251000000003a0a4b70bc004d800000000000014000000ea1200000023000030000000000000000000000052000000000000000000001d400094750000000000000000000000000425e8514a50000000000,
0x288f10000000000000000006800000569922280948804014f844400000000000000000000b80000028c220006a0ac9100000000884884831400000000019e00052000003e0bd000550000000000000940d8990000400000000000013c00037354263e0001ac000002e000000000000000000000000000000000af2c400000000000000000000000000072400000095880001800024000c40000000000001a000,
0x786b76c000d4000000000000000000000000000000000019402800000680d52700000604003000068c00000000000000000000008340000000428000000000000000000000083c000000009c0000056268081689e0ac0000000001ac000000000000020120a18b8a528e0c8c84c0b0122986e000530000c31800000000022f0b11e54c4e12def2bc0010c00000000000000042014000001300020000000d156,
0x3c000000000000274002a50d10c00000b100000000000000000000000001d08500000000e16500000000000001a8010003000000000003d8000000000000000000000054c00000d365124000003754502800000ab0b000000ac000001b0ad00000000000000000000000000d0000000000000994000000051000000000000000000000260002e2cd4240c00000000000000000000000e40000000,
0xaa0000098c0000020000000000000000000000000000000000000000000000000760000000000000000040000000000000c43100000000000000084c00000000080037c00000000000029c00000b600000000000000000000000000000f15000000001dc000000000000784000000068ce6520000000000000000000004310c00000000000000000000000001d0000037148000ee1a8880000000013,
0x15000000000000012f65c002dc00034000000000000000003700000025000c0000001ac005e400000000d8000000000000000000002e000000ac00374a70ac9a000000012113c000000000000000006c40000000000b1000000087802400000e90bc431a0200000000110311490000006caa0002f520ea0000000000000008c80000076110000004278000374000e800000000000010c0000000,
0x240000000000000000180035c00000007ac000000000000000001d000140001a0200000009c05000000000000000000002e4000000000000270ed000000000000000001ad1f0000000000000080001b0000000000000704000000000000000000000000028001c71e000010004888000000001131b1143fc0000000000ff058000006e0000000000000008c4003f4000000028400000270000000000,
0x91c000001400000000000f4000000007000001f19c800000f100000000000000d000000ec0001800000000015d00000000000880000000000000000000076000d9000761d4006c83c000000000000000001a4001790000004c6c000000004c0000001800000001a858008002a8043dcd500000000006bc4e4400000000484580002c0008514400000690009037cdc000000000004a5c001ab140800006d,
0xa50000000000000000000001000000bc000000004105000000000000000000000000000000000524bc002310000000000000006b000000e51700000000000000017008400000000000000000000e101c006ec00024007b00000000000008a0c93a8121a000148000000000000000002500000068314c40900000000000000016a0009300000000003780000000000000004f3fa3b000000000000000,
0x1700000028000003098a00000000000a43500022000000bc00000000000013d3d0000084869000006b400000aa001262dd220014839c710000091c4700000000b0000000000000000000c9000000000000000001940000c031f9074000000000000000370bc04824000024800000000001a0000000000000000d6000205a4000040f00143608000012b000007b000000000000f08c200000004c00,
0x11c001d4000000000000000000bc00000000015a46cb1000001dc0000000000000a00034800085780000000000000000f4445d000000006c400131861b0f569800001139e816000006b400000000000000000000000000000000000a124026000002e4c811c0048800000000000000000000e61ccab00000000000000000000000b9000001400000000000000009900000270f742dc7,
0x3d0009300000000000001d9315edcc00000000000006f0cc680b60d168005e8000010c000000000000000000b7000590000000000000001a068000005200000000000000b80000000048000000091c005bc001d4a8001b90000000000000440000a0000000000000792b4dd080000000052000000690000032c000000000000000000000000000000003e8008c00000000000a3001f1,
0x1a000114e9298b80000000000000000000000000000000000014800000000010b37400000000000000000000001a9a37780025800000743b40010c0000000000fa000000000000000000000004d308000000000000000000012d00005104006c89d000aa0019a02949000000000000000000c22dc7633c0000000000000000068c0000111000000000c3840062c0000026000e1088003e0dc0000021c48001b1,
0x51000000000000000000000ed6c9be0000002c00374008bd70000000000000173000031a0000012f001114504400000000c604000180990009c000de000430017200000000008c06100000000ad00024000953a80000000000000c852498d70000000000001090c5777080015d4512c000000000000000000003507000000000000000000000770004469c0000000000000017733c0000000000da0900001000,
0xab7b8be2e1a367c4873c001dcaa00110109af12d62280fb521351b0e10000000000384208680000000000000000000000000e63bc00000000000000060000000014c00000000001dcb0000000006c1b000001770002314dc10023a14800230ef25c0000032000000022d000581d40a0000000000000000002a0000000000000000180000169000000000000000000760000200000000e04780c0010e,
0x34400000001a00000000188000000000000000330000024cdd0008c001bb000000000b0011800000000000003143000000000744c000000000010800000001b000000851a0000003000000000002f4000000000000024000000000020000000d400000c81757c674a80011700000000001dcaf1bc000000000210000000000000000000002e0a30bc000000000000000006100000249,
0x53800120000000031d8b0006864c000000000000000001200021d0e001380000003c00000aa0880b000005b000000005580000800000440e577150681d40000000000000000000000000000000000000000000dc000c82300000000000a4000000000000000005e8ed45818000004640039c0000000000000000000000760a0000b93458b104210000064d04000000000008c00000000000000000000bf00000,
0xcf000a900000000000000000000000310000000087000240000000000000040000052000000000000000000000000000000010000170004c4e085000911a0000007600000000000009e0000000073000f81ac9b1585500000374430100005c00000000000036800000020162f0000074423000222200000000000000019a52400000000004b1488868c0033c0000000000000000031400000000000012400,
0xf8000000000000000000000000000000090205d4f4159a3000000000000000000178340000094000aa160000000008c0000000000a88586802cab69c000000f0000027096000a12a800000005b444105740014f000dd000ed00000284918200009c000017238c008c000000682d4381ace266a3a6bc0b4682124072000e600000000150000000068000000000000137000000014c48800000000000010c00,
0x10a0000000000000008f4c700000619390000000000258be468000000000068000a300099000000011c000001190b0000025000000000000000000610040100008c0000047001133c40036400000000002315000001ad00000001a000000000000a4000d0b01a00021c925205d000ad1140062ce40dc202649213800000210b84e00000000af000b9208000000000000000000000000000,
0x13000000000037c0013c0000000000000000000000001c2000000000022000000003899f02d2800000000000a4000011d000000000000000001c20006c0000000000084b6310001a01844da30019a1f80096d3b001539c4ee22000000000000000000000000000000000000aa000000000000000001480011e744948a0ad6b4000003299c000000000000208004e0340002b81521000000011500000,
0x84c4d000003b80010cb9002621d0395f00000000000000000035dbb0000000000780212bc008204b000040b000000c900000000713ac000000000072000002400027800000000000000000000000000042c0000000001a800000000dc000002e4000000000003128cb504000000000000294000000000000000000007c588000000000000001a0110f80004c0000000000004000013100000250140000000000,
0x105000000000000000470370297c0000000000110008fc0000000000004d4206d1ad0000000093000dc00000000c733c69234000000000c004f400000ad7b800000001300000000000004440000000000c500000000fa00000000000000000000538bd9a468000000000045000001621b0000008a000000000000000000bc000ec0800000000000000000000000094569047500000000005240000000,
0x28002a911254008440065000000e7000000dcc7000000000000000000000004309c9a000000015b0000000000000000000000056150000002b330003840029c0044400000000000000068000000000000076001cb000000000050400000002f0000000020800001705d00000000000000000000000000fa09d7237c000000000000344002f075000da00000000000000000000000000005c,
0x1ac0000208000002f8000000000000080000003e000003dc004287810c003759b00000000c612c7b3256c00000000000013b62c0000000360bf000a81a4aa00000000000026c0002f000010000000000000000000000000000003b00000000001180002b00000000dc2bc0000000000a12b00045c00000000b0fa000002e000000fa1a80000000000000000000000001213a0000017115800000000008514800,
0xdd000f7000000000000000000a70001a00000000000000000033000000000000000090670004300044000001d122000680000052400000000000040080000b70e238000005700000000000b212c4352e2628d6f00000010bf000f43a49a000000000000000000020ba1060400000000000000000000000252a0000088400000aa0cc0009d220015b19c00000200000069c00000000000000082000008886c,
0x30004cc000000000000000000000000000259114a8ea08d8b788000000000000000000000000000000b75415b00000001ab01c584880d6c4363d827000000005200148000b80000000000000004440052c7484c531a4600000000000005c900000000005a400000b800184000da0ac00324780000000000000000000003400000000000000111001b1000005ec29000962321c48a5e168000000000000,
0x3500185508000005300000000000000000022000000012b0004b0000000211000000000009c000000047080000000006800000001b10009f00000001490012e000000e00000000000000006198000001af00000000007b4003200002400000000000000000314001580c0000000000000bc00000000000000000000000002708c000000000200000340000000044400000450002700000,
0x27000000000000025c00000264d40000000000003240000000000b900000000001d000000000008200000000d40000000000000000009400000000000000000000000000000085800001397e00000000000000000000000001150000000000002252900d37c39008e2520000000000000000000000000000001483844c278dc3f85f1595300000000377e000000000ac6848d7b0007821c00000000180000067,
0x240000000000000010007329c00001b103c000000033c0000000000002480000000000000000000000000000007139c0000000380cf000000008a000dd00000000000942600000000d21a800104dd534b042c0000000000000000065172000005dc00000007fc4d72400055310000000000000b213c0029c00001fd00000680003710c2099a00000000003a80a0011c0d800000c7000000000000000,
0xc60bc00168c20004d000000000000130130000009533c000000000058000000000043800000000000000000000000192b470001440000000000190006c000000002a0014f141c30000000044000e6398fa000000000000003000e10008235428520a20a4000010e0000000000374150000000000000000000012c780000000400004af019b5000000010c29d15018006100042400000dc068000ac0000000,
0x25000000020900000000000000839122000000009400000080006bc00108d3000000009c00000034cc3e0dd001490008d64800295753d4007300050400000000a8000000000000000000014900000001490000000002000420000014c006140028839000fa00031000680000016800000000000000000000000000000000000000000039c6d3c4000d94429dfe000000a10c1a09d00000000000000000000,
0x1a0000021891c0094000021480001e000001b19f00000108000000000153000002cc5000000000002780000000728001a40000000000370006a15400550aa270a238800000003e0080a80060400000000008b000000000000000000002e5f60024d00c000008c000e11b0000000054d7e3dc00000000009300000001ad0012b0000000000020000000038446000a50000002c0a030881a00000000,
0x4880000000000001b0006bc0000000264002ddb11711b1a068990992346870420000000001d00181000000000c0000059c00000009a026000000000000000000002a92525c00000862cccf000004a019000490000000000000000001c00000000000011400000000000000001400000000dc930e400002151e00044477000c70000000000000b60000052400000072c4008140031400000b6434a470ca948c00,
0x2a800294001100025c000000000000000e1000002c0000000012c000009c000f90000000000000000000000000218a333c000000f4aa4c00000001c0000002695454c19000021a0112e42a32400000000025a4840060000000f515000000000000000000000ba000f00000000000000ea28c00000000000000c001cc00240000000000000000000000000090000450000000c000000000000000dc33c0013c6e,
0x40000000312400000000d800000a700000000002a8d6000000000000023000000000002c000ec0068ca1000000a40014000019b15003e65c6800000000000000049000001f6001770000000000000006140000000000001d03c00000000000000000000000000f0000023a000000013c8340000000000000022b0000000000000000000000125000ab00042109620000000000000000014d0000000000,
0x520000286c04882000312b40000c0000000000c297caa0000038425000b7000270000a0dd211ac0000000001161a0820009700000000000000000000000007e00502800000dd2f400000000000000045520dc32c0056dd02301700015000001424900000124000024b000990006837400000dd484000012211c000000000128001640000067400000ac0e1c5290f100000000006525a000001a0000000039400,
0x470000012b000000d4000000000021000005240000004000000000000000000000004b1480005400224000b17d294921a0000000000000000003b98a00000000cd150000000052c00370e6008001e0ba935337205814c69000fa124000004100000000000000017549000cf13cd70a4000000000000000002a8000000000000000350000b000000000000000238871a26c000a271c0000000,
0x1b0000000000000000000020f11c0000000000ca00000000dc000000c80000000000001d43c43c002c400000000000000000080d56bccf3300037000000510000052400000f82a0c20008b00000000003240000098000000110d24c000000000000724be0008900000000510d8000000035ce100050000000000000000000d2000000000000024001760fc00000cd28d48000000000035cad1bc000000050400,
0x3b80000000000000000000000000004b4000011b000e600013000ea0000008400000000000000000000000cc00000000000089800000000000023057000000000055817464c08344729800000001a04f234da000b00b09d0e86e524443c44210c05000006c50e00000000003b17c33c014f4f67f4ea41c004540026400000000008a59c000000000068700000013800000000000000027c25000940000002800,
0xcc000000021f00000000000000046800520000017c7c8b30002e000000d400240003e8000000043400000000000000000000004748a000000000000042000000c09c00153000000aa72000950007500000000000000000000000008203f180f80000000000000fe88800000000000000000018000000032039000000980600000000000b824000001b40059cdd230000000017c0013c00000000000019c00,
0x4220a3000000018b0000000076001138849d108007a0003e000000f80a80000046330946154833da031549000df0000044400000682c800000000000000000001252dc0000068000000000000000000002c8000002e0e0000023b000d01bd14911ea00197000000000000000140681b0004a8ac0000000000140099102d074b70000000046168002b000000001a02100000000000000000000,
0xf000000002680000000000a7000be238006c86a128000ba3c58800000000004b0a46900176080463740a14c00000000000000000000001840024c004780800000000090980e0019426800000000006b344001a800000000006d00000000000006800000270000002700000000540009900000000000004c0000017572000000020800000000000000000006000cd03c050a8520000031c000009908800,
0xcf0009c2c400001338c5a6291490006000000000cc3c8000000000073000000e0000000000042240a1000000000000000000000080000000000000000000000000003400022800000004408d000000000000000098cf00800000003f40057e1f780600000000000000444c4002e843508006bc000d40000000000000000012800000001112f0000034000,
0x7400000000000008b000001080000000000000d59400000000000000000149010670000008614000000000002c00000000000000000025583cc001180000000001a20000c00000000002ac00000000000000000214270017e000000000000000000000000000000000002dc0000000614e7088004c000001fd650000010933c0000000000000011b368001b0ac000005c4354e02f16510000000ac8500000,
0x12d0011c6c0000000000000001800014000000000410000000000000de00000000000000084c00000000000009cc600889668000000003cf1138000008e000000001b1040000000564007300035c05000002a05a82068000dd83c000b80000000000002743a0000000000002780006c0000000000000000000000046000007e000000000000006c00000000000000000104fa0200000000001874b4000007e,
0x999af00251000330000000000048ba0006c00000001b5000000000052000000000000038400290234a8be994a6000006680000000088003707938c3f1cc000b80e6b80000000328540000008445050000000000020000008080000000000000580022000000001a000000f600000000000000000068384000000002c00158683de0d0000003c00000062c8000012600000000000000000000000000000000000,
0x2ce6100000000f9000583a891000000017c00000000e10949c000001ac00000000004400400000c00000000000000002f05400000284000b80000000000000002100000000412e97627400000006b42719c00000e72c4a1000000000000000160000000000118354001d08d00000000ed0000033578000000000000000001a71280b00000000004e41510c0036450000000000000000000000000000000000fe,
0x1ec00094000011845c2c00000000000000000000000000000000000214000004500000000000000000046000000000076400000290000019c074e52214d490000000000000410000000000520cb0000000128000000000089c00000003e000000000000000000000000006d370ca000002000000001124007940037000000000009c000001cc00000000005300000000ae2dc2a0009902400378000ac0005400,
0xa80000800000201a0ea0000000000000600000000000000000012d788000bc004680007a544f40056800120000b400000000000000000000000006800000000ae0002000000000001b80000073000ac000000024c000000010a1a0000006c020004e00057c0004c003842e5100000000000000000000000000002d0000bc0000000000000004c00153120000000053800498002f00064c002640000000,
0x28800850000000054c000000000000094005400000050000530e80000000000480000000000000002a8000000010400000dd000003786d5206900000000a3000002940000000000000000039e4900000000000ec0000000000000000004c000000022046000683e96a8d15b3980000000000000000000000000000000000000000000000000000000001a000000000000000000000001a013034a500000,
0x2e8000000000000000000000013400000440002d000000000033df80017d000dc6ac0000000000302f00053c0000000000001280000000000002cc00000000000000000000530019a0000000000000009700000000000000000009000000000000000000000b92180000000370000000000000000004b8cd0000000000000083d8000ac005240200000435f7000000000002c00000f434800000000016200000,
0x66e620c4e4000000006c0100004000000000000014d7c2540000000000000a0000002f47800000000010a0000000000000004e00000068000000000f000cb00000000f40000000000000240000a2dc9c28c00000001180000006004000051a1bdb71400000000000004302b00068001c252cd0090ea77c6d0000000073000000000046800000000c000000091ac0000000000001a000000350000068d1d,
0x35000000b0943e8000014b00000000700000000000044000014b0009a00000000000006c43000000820005c00000004000000016c0000000000003406b438820b800000000018b3e8e000000000861dc9f0ac0010d764303d0000025c000000000251000000003e000142a00000128000002bc00000fa0000000000208002ac0000000000681340000000000003e00000074,
0x1180000000000000011100000000000000033c0021c000000000000294000000000028000007e00008000028110b8921a8000006c0c0000000000100000000000000000000910000013c00000002a40000000000002e800000450000000000000e20000009400000f762c00000000000000000704cf000000012700000581580bc2b000ae000fa4e4001bc0000000098002700031c0000068,
0xe400488000000000021000e100000000000000422400000000000007000000000000037400000000000000000000004fc00000000000000000000f1000000ccf312000214270000000000000910c80012400264a18a00701800000000000700000000000000000000000000004e0008a001be1b000000001500000000000004e0420002182000]

private def field (pages : Array ℕ) (bits i : ℕ) : ℕ :=
  let page := pages[i/128]?.getD 0
  (page >>> (bits*(i%128))) % (1 <<< bits)

private def assigned (n : ℕ) : ℕ :=
  let k := n/278460
  let delta := field displacements 10 (k%4001)
  field tags 10 ((k%32749+delta)%32749)

def verified (r : ℕ) : Bool :=
  decide (bitmap r = bitMask (positions r)) &&
    (positions r).all (fun t =>
      SierpinskiFiniteRange17.ownerHit (r+stride*t) (assigned (r+stride*t)))

def headMasks : List (ℕ × ℕ) := [(23,4178),(43,340798646),(29,6588774),(19,7558),(59,2323434605418366)]

def tailMasks : List (ℕ × ℕ) := [(47,18835637523434),(11,1594),(89,46407209737292398989844478),(37,12048781294),(31,1916651182),(67,3660145826484698782),(41,1867241186814),(83,1257535800131598351022014),(53,1235138021096878),(73,801827491959699061758),(97,13273208295288282532824480766),(107,1534246092520493449164376367102),(127,4624538610445492180189527913733283838),(103,216860567636961622674791858174),(109,131160268505048864256579317530622),(101,2182831581441917915888233737982),(61,2273613226524528638),(113,2086600993532990144149029168045694),(79,90262783041439694060286),(71,1904538357533391683582)]

def scan : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _m, r => verified r
  | (q,mask)::rest, m, r => (List.range q).all (fun t =>
      let r' := r+m*t
      if fastBit mask (r'%q) then scan rest (m*q) r' else true)



end SierpinskiBitmapRange17

namespace SierpinskiBitmapRange17

lemma tables_tests : tables.map (fun e => (e.q,e.mask)) = tailMasks := by rfl

lemma row_sound {e : BasisPattern} (he : e ∈ tables) {r t : ℕ} (ht : t < width) :
    (basisRow stride width e r).testBit t = e.mask.testBit ((r+stride*t)%e.q) := by
  exact basisRow_sound (List.all_eq_true.mp tables_valid e he) ht

lemma verified_sound {n r : ℕ} (hn : n ≤ bound) (hm : n % stride = r)
    (hp : SierpinskiFiniteRange17.passes tailMasks n = true) (hc : verified r = true) :
    SierpinskiFiniteRange17.good n = true := by
  by_cases hg : SierpinskiFiniteRange17.good n = true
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
          have bad : SierpinskiFiniteRange17.good (278460*(r/278460+32151401*t)+1) ≠ true := by simpa only [← repr] using hg
          have certified := SierpinskiFiniteRange17.alive_of_failure (r/278460+32151401*t) bad
          have possible : SierpinskiFiniteRange17.passes screenPairs (r/278460+32151401*t) = true := by
            simpa only [SierpinskiFiniteRange17.passes,screenPairs,SierpinskiOriginalResidueFamilies.survives,List.all_cons,List.all_nil,Bool.and_true,Bool.and_assoc] using certified
          have member : (e.q,e.mask) ∈ screenPairs := by
            rw [← screens_pairs]
            exact List.mem_map.mpr ⟨e,he,rfl⟩
          exact List.all_eq_true.mp possible (e.q,e.mask) member
        · simp [screenRows,cls] at hB
  have hv : bitmap r = bitMask (positions r) ∧
      (positions r).all (fun t =>
      SierpinskiFiniteRange17.ownerHit (r+stride*t) (assigned (r+stride*t))) = true := by
    simpa only [verified, Bool.and_eq_true, decide_eq_true_eq] using hc
  rw [hv.1] at hb
  have hg := List.all_eq_true.mp hv.2 t ((bitMask_spec _ _).mp hb)
  simpa only [← heq] using SierpinskiFiniteRange17.ownerHit_sound hg

lemma scan_sound (n : ℕ) (hn : n ≤ bound) (tests : List (ℕ × ℕ)) :
    ∀ m r : ℕ, 0 < m → r < m → (∀ e ∈ tests, 0 < e.1) →
      m*(tests.map (fun e => e.1)).prod = stride → scan tests m r = true →
      n%m = r → SierpinskiFiniteRange17.passes (tests++tailMasks) n = true →
      SierpinskiFiniteRange17.good n = true := by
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
        SierpinskiFiniteRange17.passes (tests++tailMasks) n = true := by
      simpa only [SierpinskiFiniteRange17.passes, List.cons_append, List.all_cons,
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

end SierpinskiBitmapRange17

namespace SierpinskiBitmapRange17

def walk (leaf : ℕ → Bool) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _m, r => leaf r
  | (q,mask)::rest,m,r => (List.range q).all (fun t =>
      let r' := r+m*t
      if fastBit mask (r'%q) then walk leaf rest (m*q) r' else true)

lemma walk_sound (n : ℕ) (tail : List (ℕ × ℕ)) (target : ℕ) (leaf : ℕ → Bool)
    (Q : Prop) (hleaf : ∀ r : ℕ, n%target = r →
      SierpinskiFiniteRange17.passes tail n = true → leaf r = true → Q)
    (tests : List (ℕ × ℕ)) :
    ∀ m r : ℕ, 0 < m → r < m → (∀ e ∈ tests, 0 < e.1) →
      m*(tests.map (fun e => e.1)).prod = target → walk leaf tests m r = true →
      n%m = r → SierpinskiFiniteRange17.passes (tests++tail) n = true → Q := by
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
        SierpinskiFiniteRange17.passes (tests++tail) n = true := by
      simpa only [SierpinskiFiniteRange17.passes, List.cons_append, List.all_cons,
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

end SierpinskiBitmapRange17

namespace SierpinskiBitmapRange17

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

end SierpinskiBitmapRange17

namespace SierpinskiBitmapRange17

lemma checked_good {n : ℕ} (hn : n ≤ bound) (hbase : n%278460 = 1)
    (hp : SierpinskiFiniteRange17.passes (headMasks++tailMasks) n = true) :
    SierpinskiFiniteRange17.good n = true := by
  have heq : prefixMasks++restMasks = headMasks := List.take_append_drop 3 headMasks
  have hp' : SierpinskiFiniteRange17.passes (prefixMasks++(restMasks++tailMasks)) n = true := by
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
  have hrest : SierpinskiFiniteRange17.passes (restMasks++tailMasks) n = true := by
    have hsplit : SierpinskiFiniteRange17.passes prefixMasks n = true ∧
        SierpinskiFiniteRange17.passes (restMasks++tailMasks) n = true := by
      simpa only [SierpinskiFiniteRange17.passes,List.all_append,Bool.and_eq_true] using hp'
    exact hsplit.2
  have hpos' : ∀ e ∈ restMasks, 0 < e.1 := by
    have h : restMasks.all (fun e => decide (0 < e.1)) = true := by decide +kernel
    intro e he
    exact of_decide_eq_true (List.all_eq_true.mp h e he)
  exact scan_sound n hn restMasks prefixMod (n%prefixMod) (by decide)
    (Nat.mod_lt _ (by decide)) hpos' (by decide +kernel)
    (List.all_eq_true.mp all_chunks _ hmem) rfl hrest

end SierpinskiBitmapRange17

namespace SierpinskiFiniteRange17

set_option maxRecDepth 20000 in
theorem selected_count : selectedIndices.length=649 := by decide +kernel

set_option maxRecDepth 20000 in
private theorem selected_bounded :
    selectedIndices.all (fun i => decide (i<859)) = true := by decide +kernel

theorem selected_indices_valid : ∀ i ∈ selectedIndices, i<859 := by
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp selected_bounded i hi)

theorem selected_cover (p : Nat) (hp : SierpinskiMinimum.eligible p=true) :
    ∃ i ∈ selectedIndices, SierpinskiMinimum.fits p (SierpinskiMinimum.familyAt i)=true := by
  have cond := Bool.and_eq_true_iff.mp hp
  have arith : 10^15<p ∧ p≤10^17 ∧ p%278460=1 := of_decide_eq_true cond.1
  have masked : passes (SierpinskiBitmapRange17.headMasks++SierpinskiBitmapRange17.tailMasks) p = true :=
    cond.2
  have hg := SierpinskiBitmapRange17.checked_good arith.2.1 arith.2.2 masked
  rcases Bool.or_eq_true_iff.mp hg with small | hit
  · have small' : p≤10^15 := of_decide_eq_true small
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

end SierpinskiFiniteRange17

#print axioms SierpinskiFiniteRange17.selected_count
#print axioms SierpinskiFiniteRange17.selected_indices_valid
#print axioms SierpinskiFiniteRange17.selected_cover
