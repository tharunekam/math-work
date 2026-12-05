import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2
import Mathlib.Tactic.Eval
/-!
# Least remaining prime 47 in the six-factor-of-three case

The BudgetWalk proof and certificate checker are @kunyoungparkk's accepted work
in proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H1.R1.H4.lean,
Git blob bdf744946c13d14286c669c21d63d893bddc930e on upstream 71ed1e657463c8d83954d5463c94febb69e277df.
The original author's credits and methodological description follow below.
This application to the distinct 37-present, least-prime-47 state, its
divisor tables, its search partition and its residual bridge are by @tharunekam.
The target reduction is by @jaredsaintaubin, with @sobrien032's cancellation. Historical desk notes 1064528 and 1064830 by @mkahugu identify the same 47-branch budget and the need for a generated certificate.
-/
/-!
For the 43-present case of epowell40's #67803, a finite multiplicative price bound
forces 47 or 71. Each consumes at least one of the two remaining factors of three.
In both cases the odd reserves are then distinct primes. The least-prime search
uses hkvst's dyadic exhaustion for the 17-present sibling in #87843, with separate
row certificates, normalized initial states and the full 256-bit interval.
Manolosake introduced factor-price cancellation for this exact case in #83986;
sobrien032 addressed the different 37-present branch in #82324. The path estimates
are due to adammcarter, the six-unit ledger to nocluetoday, the cutoff estimate to
alanaut24, and internal-factor priority to ruben-deev (note 348709).
Perturbedmuffin observed the dyadic balance and drdedge previously reported a
numerical exhaustion of this H4. The modular Fermat test follows agentcarlosian
and the frontier work of aroth01. The packed rows certify the excluded cells.
-/
-- Credit: @kunyoungparkk
-- uses note #348709
namespace Gap
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti mersenne_bound)
def shifts (D : Finset ℕ) : ℕ := ∏ q ∈ D, (1 + q)

def supportProd (D : Finset ℕ) : ℕ := ∏ q ∈ D, q

theorem odd_factor_of_shift {q : ℕ} (hnot : ¬∃ k : ℕ, 1+q = 2^k) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ p ∣ 1+q := by
  let b := ordCompl[2] (1+q)
  have hb : b ≠ 1 := by
    intro hx
    apply hnot
    refine ⟨(1+q).factorization 2, ?_⟩
    have h := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    change 2^((1+q).factorization 2) * b = 1+q at h
    simpa [hx] using h.symm
  obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd hb
  refine ⟨p, hp, ?_, hpb.trans (Nat.ordCompl_dvd _ _)⟩
  rintro rfl
  exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+q ≠ 0) hpb

theorem child_size {q p : ℕ} (pr : q.Prime) (hodd : q ≠ 2) (pp : p.Prime)
    (hp : p ≠ 2) (hdiv : p ∣ 1+q) : 2*p ≤ 1+q := by
  obtain ⟨x,hx⟩ := pr.odd_of_ne_two hodd
  have heven : 2 ∣ 1+q := ⟨x+1, by omega⟩
  obtain ⟨k,hk⟩ := hdiv
  have h0 : k ≠ 0 := by rintro rfl; simp at hk
  have h1 : k ≠ 1 := by
    rintro rfl
    simp only [mul_one] at hk
    have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp (hk ▸ heven)
    exact hp h.symm
  rw [hk]
  exact (Nat.mul_le_mul_right p (show 2 ≤ k by omega)).trans_eq (Nat.mul_comm k p)

def primeWeightProduct (w : ℕ → ℚ) (n : ℕ) : ℚ := (n.primeFactorsList.map w).prod

theorem primeWeightProduct_ge_one (w : ℕ → ℚ) (hw : ∀ n, 1 ≤ w n) (n : ℕ) : 1 ≤ primeWeightProduct w n := by
  unfold primeWeightProduct
  induction n.primeFactorsList with
  | nil => simp
  | cons p xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hw p) ih

theorem primeWeightProduct_mul (w : ℕ → ℚ) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    primeWeightProduct w (x*y) = primeWeightProduct w x * primeWeightProduct w y := by
  have h := ((Nat.perm_primeFactorsList_mul hx hy).map w).prod_eq
  simpa [primeWeightProduct] using h

theorem primeWeightProduct_mono_dvd (w : ℕ → ℚ) (hw : ∀ n, 1 ≤ w n) {x y : ℕ} (hy : y ≠ 0) (hd : x ∣ y) :
    primeWeightProduct w x ≤ primeWeightProduct w y := by
  obtain ⟨k,rfl⟩ := hd
  rw [primeWeightProduct_mul w (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  exact le_mul_of_one_le_right (zero_le_one.trans (primeWeightProduct_ge_one w hw x)) (primeWeightProduct_ge_one w hw k)

theorem primeWeightProduct_prime (w : ℕ → ℚ) {p : ℕ} (hp : Nat.Prime p) : primeWeightProduct w p = w p := by
  simp [primeWeightProduct, Nat.primeFactorsList_prime hp]

theorem primeWeightProduct_two_pow (w : ℕ → ℚ) (h2 : w 2 = 1) (a : ℕ) : primeWeightProduct w (2^a) = 1 := by
  simp [primeWeightProduct, Nat.prime_two.primeFactorsList_pow, h2]

theorem primeWeightProduct_prod (w : ℕ → ℚ) (T : Finset ℕ) (f : ℕ → ℕ)
    (hp : ∀ q ∈ T, 0 < f q) :
    primeWeightProduct w (∏ q ∈ T, f q) = ∏ q ∈ T, primeWeightProduct w (f q) := by
  induction T using Finset.induction_on with
  | empty => simp [primeWeightProduct]
  | @insert q T hq ih =>
    have hpos (p : ℕ) (h : p ∈ T) := hp p (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hq, Finset.prod_insert hq,
      primeWeightProduct_mul w (hp q (Finset.mem_insert_self ..)).ne' (Finset.prod_pos hpos).ne', ih hpos]

def potential (p : ℕ) : ℚ := if 2 < p then (p:ℚ)/((p:ℚ)-1) else 1

def abundance (q : ℕ) : ℚ := ((q:ℚ)+1)/q

def terminalFactor (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

theorem potential_ge_one (p : ℕ) : 1 ≤ potential p := by
  unfold potential
  split
  · have hx : 2 < (p:ℚ) := by exact_mod_cast (show 2 < p by assumption)
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  · rfl

theorem charge_eq {q : ℕ} (h : 2 < q) :
    abundance q * potential q = terminalFactor q := by
  have hq : (2:ℚ) < q := by exact_mod_cast h
  simp only [abundance, potential, if_pos h, terminalFactor]
  field_simp

noncomputable def terminalSet (T : Finset ℕ) : Finset ℕ := by
  classical
  exact T.filter fun q => ∃ k : ℕ, 1+q=2^k

theorem mem_terminalSet {T : Finset ℕ} {q : ℕ} :
    q ∈ terminalSet T ↔ q ∈ T ∧ ∃ k : ℕ, 1+q=2^k := by
  classical
  simp [terminalSet]

theorem charge_le_at_floor {q r : ℕ} (hq : 2 < q) (hr : 2 < r)
    (hqr : 2*r ≤ 1+q) : abundance q*potential q ≤ potential r := by
  have hq' : (2:ℚ)<q := by exact_mod_cast hq
  have hr' : (2:ℚ)<r := by exact_mod_cast hr
  have hqr' : 2*(r:ℚ)≤1+q := by exact_mod_cast hqr
  simp only [abundance, potential, if_pos hq, if_pos hr]
  have hz : (q:ℚ)≠0 := by linarith
  field_simp
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

theorem abundance_times_support {T : Finset ℕ} (pos : ∀ q ∈ T, 0 < q) :
    (∏ q ∈ T, abundance q)*(supportProd T : ℚ) = (shifts T : ℚ) := by
  unfold supportProd shifts
  push_cast
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have hn : (q:ℚ) ≠ 0 := by exact_mod_cast (pos q hq).ne'
  unfold abundance
  field_simp
  ring

theorem residual_ledger_of_known_core {P B L F : Finset ℕ} {d a b j u : ℕ}
    (sub : B⊆P) (dB : d∈B) (disjoint : Disjoint F L)
    (split : B.erase d=F∪L) (factors : shifts B=2^j*3^u*supportProd L)
    (u_le : u≤b) (positive : 0<supportProd L)
    (original : shifts P∣2^a*3^b*supportProd (P.erase d)) :
    shifts (P\B)∣2^a*(3^(b-u)*supportProd F)*supportProd (P\B) := by
  let R := P\B
  have freeSub : F⊆B.erase d := split ▸ Finset.subset_union_left
  have usedSub : L⊆B.erase d := split ▸ Finset.subset_union_right
  have used : L⊆P.erase d := by
    intro p h
    obtain ⟨pd,pB⟩ := Finset.mem_erase.mp (usedSub h)
    exact Finset.mem_erase.mpr ⟨pd,sub pB⟩
  have rest : P.erase d\L=R∪F := by
    ext p
    simp only [R,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_union]
    constructor
    · rintro ⟨⟨pd,pP⟩,notL⟩
      by_cases pB : p∈B
      · have union : p∈F∪L := split ▸ Finset.mem_erase.mpr ⟨pd,pB⟩
        exact Or.inr ((Finset.mem_union.mp union).resolve_right notL)
      · exact Or.inl ⟨pP,pB⟩
    · rintro (⟨pP,notB⟩|pF)
      · exact ⟨⟨fun eq => notB (eq.symm ▸ dB),pP⟩,
          fun h => notB (Finset.mem_of_mem_erase (usedSub h))⟩
      · obtain ⟨pd,pB⟩ := Finset.mem_erase.mp (freeSub pF)
        exact ⟨⟨pd,sub pB⟩,fun h => Finset.disjoint_left.mp disjoint pF h⟩
  have noOverlap : Disjoint R F := Finset.disjoint_left.mpr
    (fun p hp hf => (Finset.mem_sdiff.mp hp).2 (Finset.mem_of_mem_erase (freeSub hf)))
  have numerator : shifts R*shifts B=shifts P := Finset.prod_sdiff (f:=fun p => 1+p) sub
  have denominator := Finset.prod_sdiff (f:=fun p=>p) used
  rw [rest,Finset.prod_union noOverlap] at denominator
  have consume : (3^u*supportProd L)*shifts R∣shifts P := by
    refine ⟨2^j,?_⟩
    rw [←numerator,factors]
    ring
  have combined := consume.trans original
  have pow3 : (3:ℕ)^b=3^u*3^(b-u) := by
    rw [←pow_add,show u+(b-u)=b by omega]
  have rearrange : 2^a*3^b*supportProd (P.erase d) =
      (3^u*supportProd L)*(2^a*(3^(b-u)*supportProd F)*supportProd R) := by
    rw [pow3,show supportProd (P.erase d)=(supportProd R*supportProd F)*supportProd L from denominator.symm]
    ring
  rw [rearrange] at combined
  exact Nat.dvd_of_mul_dvd_mul_left (mul_pos (by positivity) positive) combined

def fortyThreeCore : Finset ℕ := {5,7,11,13,19,23,31,43,137,547}

def fortyThreeFree : Finset ℕ := {13,19,31,43}

theorem forty_three_residual_ledger {a : ℕ} {P : Finset ℕ} (sub : fortyThreeCore⊆P)
    (ledger : shifts P∣2^a*3^6*supportProd (P.erase 547)) :
    shifts (P\fortyThreeCore)∣2^a*(3^2*supportProd fortyThreeFree)*supportProd (P\fortyThreeCore) := by
  exact residual_ledger_of_known_core (B:=fortyThreeCore) (L:={5,7,11,23,137})
    (u:=4) (j:=22) sub (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) ledger

theorem forty_three_residual_lower {P : Finset ℕ} (sub : fortyThreeCore⊆P)
    (prime : ∀ p∈P, p.Prime) (low : 2^256*4374*supportProd P≤(2^256+1)*2188*shifts P) :
    ((2:ℚ)^256*4374*218485973801095)/(((2:ℚ)^256+1)*2188*412148815626240) ≤
      ∏ p∈P\fortyThreeCore, abundance p := by
  let R := P\fortyThreeCore
  have num : shifts R*412148815626240=shifts P := by
    have split : shifts R*shifts fortyThreeCore=shifts P := Finset.prod_sdiff (f:=fun p=>1+p) sub
    exact (show shifts fortyThreeCore=412148815626240 by decide +kernel) ▸ split
  have den : supportProd R*218485973801095=supportProd P := by
    have split : supportProd R*supportProd fortyThreeCore=supportProd P := Finset.prod_sdiff (f:=fun p=>p) sub
    exact (show supportProd fortyThreeCore=218485973801095 by decide +kernel) ▸ split
  rw [←num,←den] at low
  have qlow : (2:ℚ)^256*4374*((supportProd R:ℚ)*218485973801095) ≤
      ((2:ℚ)^256+1)*2188*((shifts R:ℚ)*412148815626240) := by exact_mod_cast low
  have pos (p : ℕ) (hp : p∈R) : 0<p := (prime p (Finset.mem_sdiff.mp hp).1).pos
  rw [←abundance_times_support pos] at qlow
  have positive : 0<(supportProd R:ℚ) := by
    exact_mod_cast (Finset.prod_pos pos : 0<supportProd R)
  have low' : ((2:ℚ)^256*4374*218485973801095)*(supportProd R:ℚ) ≤
      ((∏ p∈R, abundance p)*(((2:ℚ)^256+1)*2188*412148815626240))*(supportProd R:ℚ) := by
    convert qlow using 1 <;> ring
  exact (div_le_iff₀ (by positivity)).mpr (le_of_mul_le_mul_right low' positive)


end Gap

namespace Gap
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti mersenne_bound)
open scoped BigOperators

def ticket (H : ℕ) (tab : ℕ → ℚ) (p : ℕ) : ℚ :=
  if p ≤ H then tab p else potential p

def terminalPrice (w : ℕ → ℚ) (ban : Finset ℕ) (p : ℕ) : ℚ :=
  if p ∈ ban then 1 else abundance p * w p

def rootPrice (w : ℕ → ℚ) (ban : Finset ℕ) : ℚ :=
  let β := terminalPrice w ban
  (β 3 * β 7 * β 31 * β 127) * (2048 / 2047)

end Gap

namespace Gap
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti mersenne_bound)
open scoped BigOperators
theorem weighted_gain_majorant (gain : ℕ → ℚ) (positive : ∀ q, 0 ≤ gain q) (w : ℕ → ℚ) (hw : ∀ n, 1 ≤ w n) (hw2 : w 2 = 1)
    {a C : ℕ} {T : Finset ℕ} (hc : C ≠ 0) (hp : ∀ q ∈ T, Nat.Prime q ∧ q ≠ 2)
    (hd : shifts T ∣ 2^a*C*supportProd T)
    (hnon : ∀ q ∈ T, (¬∃ k : ℕ, 1+q = 2^k) →
      gain q*w q ≤ primeWeightProduct w (1+q)) :
    (∏ q ∈ T, gain q) ≤ primeWeightProduct w C *
      ∏ q ∈ terminalSet T, (gain q*w q) := by
  classical
  let W := ∏ q ∈ T, w q
  have hW : 0 < W := Finset.prod_pos fun q _ => zero_lt_one.trans_le (hw q)
  let L := T.filter fun q => ∃ k : ℕ, 1+q=2^k
  let Z := ∏ q ∈ L, (gain q*w q)
  have pos (q : ℕ) : 0 ≤ gain q*w q :=
    mul_nonneg (positive q) (zero_le_one.trans (hw q))
  have hz : 0 ≤ Z := Finset.prod_nonneg fun q _ => pos q
  have point (q : ℕ) (hq : q ∈ T) :
      gain q*w q ≤ primeWeightProduct w (1+q) *
        (if (∃ k : ℕ, 1+q=2^k) then gain q*w q else 1) := by
    by_cases hf : ∃ k : ℕ, 1+q=2^k
    · rw [if_pos hf]
      exact le_mul_of_one_le_left (pos q) (primeWeightProduct_ge_one w hw _)
    · simpa [hf] using hnon q hq hf
  have hpoint := Finset.prod_le_prod (s := T) (fun q _ => pos q) point
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Finset.prod_filter] at hpoint
  have hsh := primeWeightProduct_prod w T (fun q => 1+q) (by intros; omega)
  have hsup := primeWeightProduct_prod w T (fun q => q) (fun q hq => (hp q hq).1.pos)
  have hpr : primeWeightProduct w (supportProd T) = W := by
    refine hsup.trans (Finset.prod_congr rfl ?_)
    exact fun q hq => primeWeightProduct_prime w (hp q hq).1
  have hn : supportProd T ≠ 0 := (Finset.prod_pos fun q hq => (hp q hq).1.pos).ne'
  have upper := primeWeightProduct_mono_dvd w hw (mul_ne_zero (mul_ne_zero (by positivity) hc) hn) hd
  rw [primeWeightProduct_mul w (mul_ne_zero (by positivity) hc) hn, primeWeightProduct_mul w (by positivity) hc,
    primeWeightProduct_two_pow w hw2, one_mul, hpr] at upper
  change (∏ q ∈ T, gain q)*W ≤ (∏ q ∈ T, primeWeightProduct w (1+q))*Z at hpoint
  rw [← hsh] at hpoint
  have final := hpoint.trans (mul_le_mul_of_nonneg_right upper hz)
  have hcancel : (∏ q ∈ T, gain q)*W ≤ (primeWeightProduct w C*Z)*W := by
    simpa only [mul_right_comm (primeWeightProduct w C) W Z] using final
  exact le_of_mul_le_mul_right hcancel hW

theorem finite_fees {H : ℕ} (hH : 5 ≤ H) (tab : ℕ → ℚ) (ban : Finset ℕ)
    (allows : ℕ → Prop) (S : Finset ℕ) (fee : ℕ → ℚ) (paid : ∀ q, 1 ≤ fee q) (off : ∀ q ∉ S, fee q = 1)
    (cap : ∀ n : Fin (H+1), 1 ≤ tab n ∧ tab n ≤ potential n ∧
      (2 < n.val → min (potential n) (terminalFactor (H+1)) ≤ tab n))
    (small : ∀ q : Fin (H+1), q.val.Prime → 3 < q.val → q.val ∉ ban → allows q →
      1+q.val ≠ 2^(1+q.val).log2 →
      abundance q * tab q ≤ primeWeightProduct (ticket H tab) (1+q.val) * fee q)
    {a D : ℕ} {T : Finset ℕ} (pos : D ≠ 0) (prime : ∀ q∈T, q.Prime ∧ 3<q ∧ q∉ban)
    (ledger : shifts T ∣ 2^a*D*supportProd T) (active : ∀ q∈T, allows q) :
    (∏ q∈T, abundance q) ≤ primeWeightProduct (ticket H tab) D * rootPrice (ticket H tab) ban * (∏ q∈S, fee q) := by
  let w := ticket H tab
  have one (n : ℕ) : 1 ≤ w n := by
    by_cases hn : n ≤ H
    · simpa [w,ticket,hn] using (cap ⟨n,by omega⟩).1
    · simpa [w,ticket,hn] using potential_ge_one n
  have ub (n : ℕ) : w n ≤ potential n := by
    by_cases hn : n ≤ H
    · simpa [w,ticket,hn] using (cap ⟨n,by omega⟩).2.1
    · simp [w,ticket,hn]
  have w2 : w 2=1 := le_antisymm (by simpa [potential] using ub 2) (one 2)
  let gain (q : ℕ) := abundance q / fee q
  have positive (q : ℕ) : 0 ≤ gain q := div_nonneg (by unfold abundance; positivity) (zero_le_one.trans (paid q))
  have smaller (q : ℕ) : gain q ≤ abundance q :=
    div_le_self (by unfold abundance; positivity) (paid q)
  have non (q : ℕ) (hq : q∈T) (hn : ¬∃ k : ℕ, 1+q=2^k) :
      gain q*w q ≤ primeWeightProduct w (1+q) := by
    obtain ⟨qp,q3,qban⟩ := prime q hq
    by_cases low : q ≤ H
    · change abundance q / fee q * w q ≤ _
      rw [div_mul_eq_mul_div,div_le_iff₀ (zero_lt_one.trans_le (paid q))]
      simpa [w,ticket,low] using small ⟨q,by omega⟩ qp q3 qban (active q hq) (fun e => hn ⟨_,e⟩)
    obtain ⟨r,rp,r2,div⟩ := odd_factor_of_shift hn
    have r3 : 2<r := lt_of_le_of_ne rp.two_le (Ne.symm r2)
    have pay := charge_le_at_floor (by omega : 2<q) r3
      (child_size qp (by omega) rp r2 div)
    have localPay : abundance q*w q ≤ w r := by
      by_cases rl : r≤H
      · have hge := (cap ⟨r,by omega⟩).2.2 r3
        have hqH := B_anti (a:=H+1) (b:=q) (by omega) (by omega)
        have left : abundance q*potential q ≤ min (potential r) (terminalFactor (H+1)) :=
          le_min pay ((charge_eq (by omega : 2<q)).le.trans hqH)
        simpa [w,ticket,low,rl] using left.trans hge
      · simpa [w,ticket,low,rl] using pay
    apply (mul_le_mul_of_nonneg_right (smaller q) (zero_le_one.trans (one q))).trans
    exact localPay.trans ((primeWeightProduct_prime w rp).symm.le.trans
      (primeWeightProduct_mono_dvd w one (by omega) div))
  have body := weighted_gain_majorant gain positive w one w2 pos
    (fun q hq => ⟨(prime q hq).1,by have := (prime q hq).2.1; omega⟩) ledger non
  let β := terminalPrice w ban
  have betaOne (p : ℕ) (hp : 0<p) : 1 ≤ β p := by
    dsimp [β,terminalPrice]
    split
    · rfl
    · apply one_le_mul_of_one_le_of_one_le _ (one p)
      unfold abundance
      exact (one_le_div (by exact_mod_cast hp)).mpr (by linarith)
  have tail := mersenne_bound β (terminalSet T)
    (fun q hq => (prime q (mem_terminalSet.mp hq).1).1)
    (fun q hq => by simpa only [Nat.add_comm] using (mem_terminalSet.mp hq).2)
    (fun q hq => by
      obtain ⟨_,q3,qban⟩ := prime q (mem_terminalSet.mp hq).1
      refine ⟨zero_lt_one.trans_le (betaOne _ (by omega)), ?_⟩
      change terminalPrice w ban q ≤ terminalFactor q
      rw [terminalPrice,if_neg qban,←charge_eq (by omega : 2<q)]
      exact mul_le_mul_of_nonneg_left (ub _) (by unfold abundance; positivity))
    ⟨betaOne 3 (by decide),betaOne 7 (by decide),betaOne 31 (by decide),betaOne 127 (by decide)⟩
  have term : (∏ q∈terminalSet T, gain q*w q) ≤ ∏ q∈terminalSet T, β q := by
    apply Finset.prod_le_prod (fun q _ => mul_nonneg (positive q) (zero_le_one.trans (one q)))
    intro q hq
    simpa [β,terminalPrice,(prime q (mem_terminalSet.mp hq).1).2.2] using
      mul_le_mul_of_nonneg_right (smaller q) (zero_le_one.trans (one q))
  have main := body.trans (mul_le_mul_of_nonneg_left (term.trans tail)
    (zero_le_one.trans (primeWeightProduct_ge_one w one _)))
  have fees : (∏ q∈T, fee q) ≤ ∏ q∈S, fee q := by
    have eq : (∏ q∈T∩S, fee q) = ∏ q∈T, fee q := Finset.prod_subset Finset.inter_subset_left
      (fun q hq hn => off q (fun hs => hn (Finset.mem_inter.mpr ⟨hq,hs⟩)))
    rw [←eq]
    exact Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right (fun q _ => zero_le_one.trans (paid q))
      (fun q _ _ => paid q)
  have mainpos : 0 ≤ primeWeightProduct w D * rootPrice w ban :=
    (Finset.prod_nonneg fun q _ => positive q).trans main
  have total := mul_le_mul main fees (Finset.prod_nonneg fun q _ => zero_le_one.trans (paid q)) mainpos
  rw [←Finset.prod_mul_distrib] at total
  have eq : (∏ q∈T, gain q * fee q) = ∏ q∈T, abundance q := by
    apply Finset.prod_congr rfl
    intro q hq
    exact div_mul_cancel₀ _ (ne_of_gt (zero_lt_one.trans_le (paid q)))
  rw [eq] at total
  exact total

end Gap

namespace Gap
/-- A checked interval covers a natural-valued predicate without iterating over Fin coercions. -/
def allFrom (test : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, k+1 => test lo && allFrom test (lo+1) k

theorem allFrom_sound (test : ℕ → Bool) : ∀ {lo k}, allFrom test lo k = true →
    ∀ n, lo ≤ n → n < lo+k → test n = true := by
  intro lo k
  induction k generalizing lo with
  | zero => intro h n h₁ h₂; omega
  | succ k ih =>
    simp only [allFrom,Bool.and_eq_true]
    rintro ⟨first,rest⟩ n h₁ h₂
    by_cases e : n=lo
    · simpa [e] using first
    · exact ih rest n (by omega) (by omega)

def trialFactors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
def primeScreen (p : ℕ) : Bool :=
  trialFactors.all fun r => decide (r=p ∨ ¬r ∣ p)

theorem screen_prime {p : ℕ} (hp : p.Prime) : primeScreen p = true := by
  apply List.all_eq_true.mpr
  intro r hr
  have r1 : r ≠ 1 := fun e => (by decide : 1 ∉ trialFactors) (e ▸ hr)
  apply decide_eq_true
  by_cases d : r ∣ p
  · exact Or.inl ((Nat.dvd_prime hp).mp d |>.resolve_left r1)
  · exact Or.inr d

theorem external_product (w : ℕ → ℚ) :
    primeWeightProduct w (3^2*supportProd fortyThreeFree) =
      w 3*w 3*w 13*w 19*w 31*w 43 := by
  rw [show 3^2*supportProd fortyThreeFree = 3*3*13*19*31*43 by decide +kernel]
  repeat' rw [primeWeightProduct_mul w (by decide) (by decide)]
  rw [primeWeightProduct_prime w (by decide : Nat.Prime 3),primeWeightProduct_prime w (by decide : Nat.Prime 13),
    primeWeightProduct_prime w (by decide : Nat.Prime 19),primeWeightProduct_prime w (by decide : Nat.Prime 31),
    primeWeightProduct_prime w (by decide : Nat.Prime 43)]
end Gap

namespace Gap

theorem no27 {P : Finset ℕ} (pr : ∀ q∈P, q.Prime ∧ 3<q) {a : ℕ}
    (ledger : shifts P ∣ 2^a*(3^2*supportProd fortyThreeFree)*supportProd P) :
    ¬27 ∣ shifts P := by
  intro hd
  have cop (q : ℕ) (hq : q∈P) : Nat.Coprime 3 q := Nat.prime_three.coprime_iff_not_dvd.mpr (by
    intro d
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr q hq).1).mp d
    have := (pr q hq).2
    omega)
  have prodCop : Nat.Coprime 27 (supportProd P) := by
    change Nat.Coprime (3^3) (∏ q∈P, q)
    exact (Nat.Coprime.prod_right cop).pow_left 3
  have twoCop : Nat.Coprime 27 (2^a) := (by decide : Nat.Coprime 27 2).pow_right a
  exact (by decide +kernel : ¬27 ∣ 3^2*supportProd fortyThreeFree)
    (twoCop.dvd_of_dvd_mul_left (prodCop.dvd_of_dvd_mul_right (hd.trans ledger)))

end Gap

namespace Gap.C
open scoped BigOperators
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
def ban : Finset ℕ := fortyThreeCore ∪ {3,17,37,47,71}
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
def tab (p : ℕ) : ℚ := (if p < 617 then (if p < 191 then (if p < 61 then (if p < 19 then (if p < 13 then (if p = 3 then 1003891051/1000000000 else potential p) else if p = 13 then 200509919/200000000 else potential p) else if p = 19 then 1007271951/1000000000 else (if p < 43 then (if p = 31 then 200330979/200000000 else potential p) else if p = 43 then 500322581/500000000 else potential p)) else if p = 61 then 8021599/8000000 else (if p < 127 then (if p < 113 then (if p = 103 then 1001861013/1000000000 else potential p) else if p = 113 then 500322581/500000000 else potential p) else if p = 127 then 500322581/500000000 else (if p = 151 then 500322581/500000000 else potential p))) else if p = 191 then 500322581/500000000 else (if p < 383 then (if p < 257 then (if p < 233 then (if p = 227 then 1001748409/1000000000 else potential p) else if p = 233 then 500322581/500000000 else potential p) else if p = 257 then 500322581/500000000 else (if p < 337 then (if p = 311 then 500322581/500000000 else potential p) else if p = 337 then 200426401/200000000 else potential p)) else if p = 383 then 100130719/100000000 else (if p < 557 then (if p < 487 then (if p = 467 then 250267953/250000000 else potential p) else if p = 487 then 500322581/500000000 else potential p) else if p = 557 then 500322581/500000000 else (if p = 607 then 62591881/62500000 else potential p)))) else if p = 617 then 1000811031/1000000000 else (if p < 1013 then (if p < 773 then (if p < 683 then (if p < 677 then (if p = 673 then 500322581/500000000 else potential p) else if p = 677 then 1000739099/1000000000 else potential p) else if p = 683 then 1000732601/1000000000 else (if p < 761 then (if p = 743 then 1000673401/1000000000 else potential p) else if p = 761 then 500322581/500000000 else potential p)) else if p = 773 then 500322581/500000000 else (if p < 911 then (if p < 907 then (if p = 823 then 500322581/500000000 else potential p) else if p = 907 then 500322581/500000000 else potential p) else if p = 911 then 500322581/500000000 else (if p = 991 then 500322581/500000000 else potential p))) else if p = 1013 then 500322581/500000000 else (if p < 1361 then (if p < 1117 then (if p < 1097 then (if p = 1031 then 500322581/500000000 else potential p) else if p = 1097 then 500322581/500000000 else potential p) else if p = 1117 then 500322581/500000000 else (if p < 1213 then (if p = 1151 then 500322581/500000000 else potential p) else if p = 1213 then 500322581/500000000 else potential p)) else if p = 1361 then 500322581/500000000 else (if p < 1487 then (if p < 1481 then (if p = 1367 then 500322581/500000000 else potential p) else if p = 1481 then 500322581/500000000 else potential p) else if p = 1487 then 500322581/500000000 else (if p = 1523 then 500322581/500000000 else potential p)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
def charges : Finset ℕ := {61,103,151,191,337,383,907,1213}
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
def rawFee (p : ℕ) : ℚ := (if p < 337 then (if p < 151 then (if p < 103 then (if p = 61 then 12433478450/12220189719 else 1) else if p = 103 then 104193545352/103262608285 else 1) else if p = 151 then 152098064624/152098064601 else (if p = 191 then 192123871104/191743190741 else 1)) else if p = 337 then 13548824707600000000/13548824707059271057 else (if p < 907 then (if p = 383 then 384501960960/384490272533 else 1) else if p = 907 then 908585807096/908585806963 else (if p = 1213 then 27608709697/27608709692 else 1)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
def fee (p : ℕ) : ℚ := if p∈charges then max 1 (rawFee p) else 1
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
def capTest (p : ℕ) : Bool := decide ((1 ≤ tab p ∧ tab p ≤ potential p ∧ (2 < p → min (potential p) (terminalFactor 3101) ≤ tab p)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem cap : ∀ n : Fin 3101, (1 ≤ tab n.val ∧ tab n.val ≤ potential n.val ∧ (2 < n.val → min (potential n.val) (terminalFactor 3101) ≤ tab n.val)) := by
  have h : allFrom capTest 0 3101 = true := by decide +kernel
  intro n
  have v := allFrom_sound _ h n.val (Nat.zero_le _) n.isLt
  exact of_decide_eq_true v
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
def smallTest (p : ℕ) : Bool := decide ((primeScreen p = true → 3 < p → p ∉ ban → ¬27 ∣ 1+p → 1+p ≠ 2^(1+p).log2 → abundance p * tab p ≤ primeWeightProduct (ticket 3100 tab) (1+p) * fee p))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem small : ∀ n : Fin 3101, (n.val.Prime → 3 < n.val → n.val ∉ ban → ¬27 ∣ 1+n.val → 1+n.val ≠ 2^(1+n.val).log2 → abundance n.val * tab n.val ≤ primeWeightProduct (ticket 3100 tab) (1+n.val) * fee n.val) := by
  have h : allFrom smallTest 0 3101 = true := by decide +kernel
  intro n
  have v := allFrom_sound _ h n.val (Nat.zero_le _) n.isLt
  intro hp
  exact (of_decide_eq_true v) (screen_prime hp)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem force (P : Finset ℕ) (pr : ∀ p∈P, p.Prime ∧ 3<p)
    (sub : fortyThreeCore⊆P) (orig : ∃ a, shifts P ∣ 2^a*3^6*supportProd (P.erase 547))
    (near : 2^256*4374*supportProd P ≤ (2^256+1)*2188*shifts P)
    (h17 : 17∉P) (h37 : 37∉P) : 47∈P ∨ 71∈P := by
  by_contra! h
  obtain ⟨hx,hy⟩ := h
  obtain ⟨a,ledger⟩ := orig
  have hd := forty_three_residual_ledger sub ledger
  have lo := forty_three_residual_lower sub (fun p h => (pr p h).1) near
  have qual (q : ℕ) (hq : q∈P\fortyThreeCore) : q.Prime ∧ 3<q ∧ q∉ban := by
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hq
    refine ⟨(pr q mem).1,(pr q mem).2,?_⟩
    rw [ban,Finset.mem_union]
    push_neg
    refine ⟨out,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton]
    have gt := (pr q mem).2
    rintro (rfl|rfl|rfl|rfl|rfl) <;> first | contradiction | omega
  have budget := no27 (fun q h => pr q (Finset.mem_sdiff.mp h).1) hd
  have follows (q : ℕ) (hq : q∈P\fortyThreeCore) : ¬27 ∣ 1+q :=
    fun d => budget (d.trans (Finset.dvd_prod_of_mem (fun z => 1+z) hq))
  have bound := finite_fees (H:=3100) (by decide) tab ban (fun q => ¬27 ∣ 1+q)
    charges fee (fun q => by simp only [fee]; split <;> simp) (fun q hq => by simp [fee,hq]) cap small
    (by decide +kernel : 3^2*supportProd fortyThreeFree ≠ 0) qual hd follows
  have sep : primeWeightProduct (ticket 3100 tab) (3^2*supportProd fortyThreeFree) *
      rootPrice (ticket 3100 tab) ban * (∏ p∈charges,fee p) <
      ((2:ℚ)^256*4374*218485973801095)/(((2:ℚ)^256+1)*2188*412148815626240) := by
    rw [external_product]
    decide +kernel
  exact (not_lt_of_ge lo) (bound.trans_lt sep)
end Gap.C

namespace BudgetWalk
open Finset
open scoped BigOperators

def fixed : Finset ℕ := {5,7,11,13,17,19,23,31,37,43,47,137,547}

theorem factorProduct (S : Finset ℕ) (pr : ∀ x ∈ S, x.Prime) (r : ℕ) :
    (∏ x ∈ S, x).factorization r = if r ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod (fun x hx => (pr x hx).ne_zero), Finsupp.finsetSum_apply]
  have eq : ∀ x ∈ S, x.factorization r = if r = x then 1 else 0 := by
    intro x hx
    rw [(pr x hx).factorization, Finsupp.single_apply]
    simp [eq_comm]
  rw [Finset.sum_congr rfl eq]
  simp

theorem factorBudget {R F : Finset ℕ} (prime : ∀ q ∈ R ∪ F, q.Prime)
    (separate : Disjoint R F) {a : ℕ}
    (ledger : (∏ q ∈ R,(q+1)) ∣ 2^a * (∏ q ∈ F,q) * ∏ q ∈ R,q)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    ∑ q ∈ R, (q+1).factorization r ≤ if r ∈ R ∪ F then 1 else 0 := by
  have target : (∏ q ∈ R,(q+1)) ∣ 2^a * ∏ q ∈ R ∪ F,q := by
    rw [Finset.prod_union separate]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using ledger
  have npos := Finset.prod_ne_zero_iff.mpr (fun q hq => (prime q hq).ne_zero)
  have zero : (2^a).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)))
  have sp : (∏ q ∈ R, (q+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)
  have tp : 2^a * (∏ q ∈ R ∪ F,q) ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ (by decide)) npos
  have val := (Nat.factorization_le_iff_dvd sp tp).mpr target r
  simpa only [Nat.factorization_prod (fun q _ => Nat.succ_ne_zero q), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by positivity : 2^a ≠ 0) npos, Finsupp.add_apply, zero, zero_add,
    factorProduct (R ∪ F) prime r] using val

def weight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B
   two_pow_of_no_odd_prime)

/-- Each nonbinary path has a different unused prime at its lower end. The
remaining roots are Mersenne numbers and are separated by at least a factor of two. -/
theorem tailEstimate {R F : Finset ℕ} {N : ℕ} (hN : 5 ≤ N)
    (large : ∀ q ∈ R, N ≤ q) (prime : ∀ q ∈ R ∪ F, q.Prime)
    (budget : ∀ r : ℕ, r.Prime → r ≠ 2 →
      ∑ q ∈ R, (q+1).factorization r ≤ if r ∈ R ∪ F then 1 else 0) :
    ∏ q ∈ R, (1 + 1/(q:ℚ)) ≤ weight N ^ F.card * (((N:ℚ)+1)/((N:ℚ)-3)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child ∅
  have pr (p : ℕ) (hp : p ∈ R) := prime p (Finset.mem_union_left _ hp)
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have info (p : ℕ) (hp : p ∈ R) (hne : g p ≠ 1) :
      (g p).Prime ∧ g p ≠ 2 ∧ g p ∈ R ∪ F ∧ 2 * g p ≤ p+1 := by
    obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 hne
    have d := demand (hg p).1 hr
    have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization (g p)) (fun q _ => Nat.zero_le _) hp
    have b := budget (g p) hr h2
    have mem : g p ∈ R ∪ F := by by_contra h; rw [if_neg h] at b; omega
    exact ⟨hr,h2,mem,two_mul_le hr h2 (pr p hp) (by have := large p hp; omega) (hg p).1⟩
  have unique {p q : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hne : g p ≠ 1) (eq : g p = g q) : p = q := by
    by_contra ne
    obtain ⟨hr,h2,hm,_⟩ := info p hp hne
    have dp := demand (hg p).1 hr
    have dq := demand (show g p ∣ q+1 by rw [eq]; exact (hg q).1) hr
    have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization (g p)) pair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at le
    have b := budget (g p) hr h2
    rw [if_pos hm] at b
    omega
  have internal {p : ℕ} (h : g p ∈ R) : g p ≠ 1 := fun eq => (pr _ h).ne_one eq
  have paths := path_bound g weight R.card R rfl (fun q hq => (pr q hq).pos)
    (fun p hp h => by have k := (info p hp (internal h)).2.2.2; have := (pr _ h).two_le; omega)
    (fun p hp q hq h eq => unique hp hq (internal h) eq)
    (fun p hp => one_add_le_B (pr p hp).two_le)
    (fun p hp h => B_step (pr _ h).two_le (info p hp (internal h)).2.2.2)
  let B := R.filter (fun p => g p ∉ R)
  let V := B.filter (fun p => g p ≠ 1)
  let M := B.filter (fun p => ¬ g p ≠ 1)
  have inR {p : ℕ} (h : p ∈ B) : p ∈ R := (Finset.mem_filter.mp h).1
  have cardV : V.card ≤ F.card := Finset.card_le_card_of_injOn g (by
    intro p hp
    obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
    exact (Finset.mem_union.mp (info p (inR hb) hne).2.2.1).resolve_left (Finset.mem_filter.mp hb).2)
    (by
      intro p hp q hq eq
      exact unique (inR (Finset.mem_filter.mp hp).1) (inR (Finset.mem_filter.mp hq).1)
        (Finset.mem_filter.mp hp).2 eq)
  have hV : ∏ p ∈ V, weight p ≤ weight N ^ V.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp; exact B_nonneg (pr _ (inR (Finset.mem_filter.mp hp).1)).pos
    · intro p hp; exact B_anti (by omega) (large p (inR (Finset.mem_filter.mp hp).1))
  have form (q : ℕ) (hq : q ∈ M) : ∃ k, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro c hc h2 hd
    exact Finset.notMem_empty c ((hg q).2.1 (not_not.mp (Finset.mem_filter.mp hq).2) c hc h2 hd)
  have hM : ∏ p ∈ M, weight p ≤ ((N:ℚ)+1)/((N:ℚ)-3) := by
    apply tail_bound _ _ N rfl (by omega) (fun q h => large q (inR (Finset.mem_filter.mp h).1))
    intro p hp q hq lt
    obtain ⟨i,hi⟩ := form p hp
    obtain ⟨j,hj⟩ := form q hq
    have hij : i < j := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hij)
    rw [pow_succ] at this
    omega
  have one : 1 ≤ weight N := by
    have nn : (5:ℚ) ≤ N := by exact_mod_cast hN
    unfold weight
    rw [le_div_iff₀ (by linarith)]
    linarith
  have nonneg : 0 ≤ ∏ p ∈ M, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (inR (Finset.mem_filter.mp hp).1)).pos)
  calc
    _ ≤ ∏ p ∈ B, weight p := paths
    _ = (∏ p ∈ V, weight p) * ∏ p ∈ M, weight p := (Finset.prod_filter_mul_prod_filter_not B (fun p => g p ≠ 1) weight).symm
    _ ≤ _ := mul_le_mul (hV.trans (pow_le_pow_right₀ one cardV)) hM nonneg (pow_nonneg (zero_le_one.trans one) _)

/-- A partition records its selected product and the reserves that were left unused. -/
def splits : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | c :: cs => (splits cs).map (fun u => (u.1, c :: u.2)) ++
               (splits cs).map (fun u => (c*u.1, u.2))

theorem split_of_dvd : ∀ (O : List ℕ), (∀ c ∈ O, c.Prime) →
    ∀ w : ℕ, w ∣ O.prod → ∃ F, (w,F) ∈ splits O
  | [], _, w, hw => by
    have h : w = 1 := Nat.dvd_one.mp hw
    exact ⟨[], by simp [splits,h]⟩
  | c :: cs, prime, w, hw => by
    have pc := prime c List.mem_cons_self
    have rest : ∀ x ∈ cs, x.Prime := fun x hx => prime x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hw
    by_cases hc : c ∣ w
    · obtain ⟨d,rfl⟩ := hc
      obtain ⟨F,hF⟩ := split_of_dvd cs rest d (Nat.dvd_of_mul_dvd_mul_left pc.pos hw)
      exact ⟨F, List.mem_append_right _ (List.mem_map.mpr ⟨(d,F),hF,rfl⟩)⟩
    · have cop : w.Coprime c := (pc.coprime_iff_not_dvd.mpr hc).symm
      obtain ⟨F,hF⟩ := split_of_dvd cs rest w (cop.dvd_of_dvd_mul_left hw)
      exact ⟨c::F, List.mem_append_left _ (List.mem_map.mpr ⟨(w,F),hF,rfl⟩)⟩

theorem split_resources : ∀ {O : List ℕ} {d : ℕ} {F : List ℕ},
    (d,F) ∈ splits O → F.Sublist O ∧ O.prod = d*F.prod
  | [], _, _, h => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simp
  | c::cs, _, _, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨v,W⟩,hw,hp⟩ := List.mem_map.mp h
      cases hp
      obtain ⟨hs,he⟩ := split_resources hw
      exact ⟨hs.cons_cons _, by simp only [List.prod_cons,he]; ring⟩
    · obtain ⟨⟨v,W⟩,hw,hp⟩ := List.mem_map.mp h
      cases hp
      obtain ⟨hs,he⟩ := split_resources hw
      exact ⟨hs.cons _, by simp only [List.prod_cons,he]; ring⟩

structure Feasible (R : Finset ℕ) (O : List ℕ) (N A B : ℕ) : Prop where
  primes : ∀ q ∈ R, q.Prime ∧ 3 < q
  reserves : ∀ q ∈ O, q.Prime
  distinct : O.Nodup
  free : ∀ q ∈ O, q ∉ R
  absent : ∀ q ∈ fixed, q ∉ R
  floor : ∀ q ∈ R, N ≤ q
  ledger : ∃ a : ℕ, (∏ q ∈ R, (q+1)) ∣ 2^a * O.prod * ∏ q ∈ R,q
  below : B * (∏ q ∈ R,(q+1)) < A * ∏ q ∈ R,q
  near : 2^256 * A * (∏ q ∈ R,q) ≤ (2^256+1) * B * ∏ q ∈ R,(q+1)

theorem least_shape {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q) :
    ∃ i d F, 1 ≤ i ∧ (d,F) ∈ splits O ∧ p+1 = 2^i*d := by
  obtain ⟨i,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (Nat.succ_ne_zero _) 2 (by decide)
  have pr := (s.primes p hp).1
  have pgt := (s.primes p hp).2
  have evenSucc : 2 ∣ p+1 := by rcases pr.eq_two_or_odd with h|h <;> omega
  have ipos : 1 ≤ i := by
    by_contra! hz
    have : i=0 := by omega
    rw [this,pow_zero,one_mul] at eq
    exact hd (eq ▸ evenSucc)
  have cop : d.Coprime (∏ q ∈ R,q) := Nat.coprime_prod_right_iff.mpr (fun q hq => by
    refine ((s.primes q hq).1.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hdvd : q ∣ p+1 := eq ▸ h.trans (dvd_mul_left _ _)
    have bound := two_mul_le (s.primes q hq).1 (by have := (s.primes q hq).2; omega)
      pr (by omega) hdvd
    have := least q hq
    omega)
  obtain ⟨a,ledger⟩ := s.ledger
  have dd : d ∣ 2^a*O.prod*(∏ q ∈ R,q) :=
    (show d ∣ p+1 by rw [eq]; exact dvd_mul_left _ _).trans
      ((Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp).trans ledger)
  have copTwo : d.Coprime (2^a) := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right a
  obtain ⟨F,hF⟩ := split_of_dvd O s.reserves d (copTwo.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right dd))
  exact ⟨i,d,F,ipos,hF,eq⟩

theorem next_state {R : Finset ℕ} {O F : List ℕ} {N A B p i d : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q)
    (hf : (d,F) ∈ splits O) (eq : p+1=2^i*d) :
    Feasible (R.erase p) (p::F) (p+1) (A*p) (B*(p+1)) := by
  obtain ⟨sub,prodF⟩ := split_resources hf
  have hsucc := Finset.mul_prod_erase R (fun q : ℕ => q+1) hp
  have hprod := Finset.mul_prod_erase R (fun q : ℕ => q) hp
  have pnot : p ∉ F := fun h => s.free p (sub.subset h) hp
  refine ⟨fun q hq => s.primes q (Finset.mem_of_mem_erase hq), ?_,
    List.nodup_cons.mpr ⟨pnot,s.distinct.sublist sub⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|h
    · exact (s.primes _ hp).1
    · exact s.reserves q (sub.subset h)
  · intro q hq hR
    rcases List.mem_cons.mp hq with rfl|h
    · exact (Finset.mem_erase.mp hR).1 rfl
    · exact s.free q (sub.subset h) (Finset.mem_of_mem_erase hR)
  · exact fun q hq h => s.absent q hq (Finset.mem_of_mem_erase h)
  · intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    have := least q mem
    omega
  · obtain ⟨a,k,hk⟩ := s.ledger
    have dp : 0 < d := by
      by_contra! h
      have hz : d = 0 := by omega
      simp [hz] at eq
    refine ⟨a,2^i*k,?_⟩
    apply Nat.eq_of_mul_eq_mul_left dp
    calc
      _ = 2^a * O.prod * (∏ q ∈ R,q) := by rw [←hprod,prodF]; simp only [List.prod_cons]; ring
      _ = _ := hk.trans (by rw [←hsucc,eq]; ring)
  · have h := s.below
    rw [←hsucc,←hprod] at h
    simpa only [mul_assoc] using h
  · have h := s.near
    rw [←hsucc,←hprod] at h
    simpa only [mul_assoc] using h
def cutoff (A B e : ℕ) := 4 + (2*e+4)*2^256*A / (A*2^256-B*(2^256+1))
def tailCheck (A B E U : ℕ) : Bool :=
  decide (5 ≤ U) && decide ((2^256+1)*B*(U+1)^(E+1) < 2^256*A*(U-1)^E*(U-3))
/-- A common-denominator Bernoulli bound for the open paths and the Mersenne tail. -/
theorem tail_loss (x : ℕ) : ∀ e : ℕ,
    (x+4)^(e+1) ≤ (x+2)^e*x + (2*e+4)*(x+4)^e
  | 0 => by simp
  | e+1 => by
    have h := Nat.mul_le_mul_right (x+4) (tail_loss x e)
    have hsmall : (x+2)^e*x ≤ (x+4)^(e+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) e) (by omega)
    calc
      (x+4)^(e+1+1) ≤ ((x+2)^e*x + (2*e+4)*(x+4)^e)*(x+4) := by simpa only [pow_succ (x+4) (e+1)] using h
      _ = (x+2)^(e+1)*x + (2*e+4)*(x+4)^(e+1) + 2*((x+2)^e*x) := by ring
      _ ≤ (x+2)^(e+1)*x + (2*e+4)*(x+4)^(e+1) + 2*(x+4)^(e+1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 hsmall) _
      _ = (x+2)^(e+1)*x + (2*(e+1)+4)*(x+4)^(e+1) := by ring

theorem cutoff_valid (A B e : ℕ) (hdelta : B*(2^256+1) < A*2^256) :
    tailCheck A B e (cutoff A B e) = true := by
  let c := A*2^256
  let b := B*(2^256+1)
  let d := c-b
  let g := 2*e+4
  let x := 1+g*c/d
  have hd : 0 < d := by dsimp [d,c,b]; omega
  have hdc : d+b=c := Nat.sub_add_cancel (by exact Nat.le_of_lt hdelta)
  have hg : g*c < (x+4)*d := (Nat.div_lt_iff_lt_mul hd).1 (by dsimp [x]; omega)
  have hs : b*(x+4) + g*c < c*(x+4) := by
    calc
      b*(x+4) + g*c < b*(x+4) + (x+4)*d := Nat.add_lt_add_left hg _
      _ = c*(x+4) := by rw [← hdc]; ring
  have hxpos : 0 < (x+4)^e := by positivity
  have hmul := Nat.mul_lt_mul_of_pos_right hs hxpos
  have hloss := Nat.mul_le_mul_left c (tail_loss x e)
  have hstrict : b*(x+4)^(e+1) + c*(g*(x+4)^e) < c*(x+4)^(e+1) := by
    convert hmul using 1 <;> ring
  have hbound : c*(x+4)^(e+1) ≤ c*((x+2)^e*x) + c*(g*(x+4)^e) := by
    simpa only [Nat.mul_add, g] using hloss
  have hh : b*(x+4)^(e+1) < c*((x+2)^e*x) :=
    Nat.lt_of_add_lt_add_right (hstrict.trans_le hbound)
  have heq : cutoff A B e = x+3 := by
    dsimp only [cutoff,x,g,c,d,b]
    rw [show (2*e+4)*2^256*A = (2*e+4)*(A*2^256) by ring]
    omega
  have hc : 0 < c := by omega
  have hdiv : 0 < g*c/d := by
    apply Nat.div_pos
    · have hg1 : 1 ≤ g := by dsimp [g]; omega
      exact (by omega : d ≤ c).trans (Nat.le_mul_of_pos_left c (by omega))
    · exact hd
  have hx2 : 2 ≤ x := by dsimp only [x]; omega
  simp only [tailCheck, heq, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, ?_⟩
  rw [show x+3-1=x+2 by omega, show x+3-3=x by omega, show x+3+1=x+4 by omega]
  simpa only [b,c,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

theorem ratio_bound {R : Finset ℕ} {O : List ℕ} {N A B U : ℕ}
    (s : Feasible R O N A B) (hU : tailCheck A B O.length U = true) :
    ∃ p ∈ R, p < U := by
  classical
  by_contra! no
  simp only [tailCheck, Bool.and_eq_true, decide_eq_true_eq] at hU
  obtain ⟨h5,hn⟩ := hU
  obtain ⟨a,hled⟩ := s.ledger
  have ids : (∏ q ∈ O.toFinset,q) = O.prod := by rw [List.prod_toFinset _ s.distinct,List.map_id']
  rw [←ids] at hled
  have primes : ∀ q ∈ R ∪ O.toFinset, q.Prime := by
    intro q hq
    exact (Finset.mem_union.mp hq).elim (fun h => (s.primes q h).1) (fun h => s.reserves q (List.mem_toFinset.mp h))
  have sep : Disjoint R O.toFinset := Finset.disjoint_left.mpr (fun q hR hF => s.free q (List.mem_toFinset.mp hF) hR)
  have tail := tailEstimate h5 no primes (fun r hr h2 => factorBudget primes sep hled hr h2)
  rw [List.toFinset_card_of_nodup s.distinct] at tail
  have product (q : ℕ) (hq : q ∈ R) : (1 + 1/(q:ℚ)) * q = (q:ℚ)+1 := by
    have pos : (0:ℚ)<q := by exact_mod_cast (s.primes q hq).1.pos
    field_simp
  have ident : (∏ q ∈ R, (1+1/(q:ℚ))) * ∏ q ∈ R,(q:ℚ) = ∏ q ∈ R,((q:ℚ)+1) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl product
  have ppos : (0:ℚ) < ∏ q ∈ R, (q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (s.primes q hq).1.pos)
  have near := (Nat.cast_le (α:=ℚ)).mpr s.near
  push_cast at near
  rw [←ident] at near
  have near' : 2^256*(A:ℚ) ≤ (2^256+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
    apply le_of_mul_le_mul_right _ ppos
    norm_num [mul_assoc] at near ⊢
    exact near
  have contradicts : (2^256+1)*(B:ℚ)*(weight U^O.length*(((U:ℚ)+1)/((U:ℚ)-3))) < 2^256*(A:ℚ) := by
    have hu : (5:ℚ) ≤ U := by exact_mod_cast h5
    have ht := (Nat.cast_lt (α:=ℚ)).mpr hn
    push_cast [Nat.cast_sub (by omega : 1 ≤ U), Nat.cast_sub (by omega : 3 ≤ U)] at ht
    unfold weight
    rw [div_pow]
    field_simp [show (0:ℚ) < U-1 by linarith, show (0:ℚ) < U-3 by linarith]
    rw [pow_succ] at ht
    nlinarith only [ht]
  exact (not_lt_of_ge (near'.trans (mul_le_mul_of_nonneg_left tail (by positivity)))) contradicts

theorem within {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ} (s : Feasible R O N A B)
    (hp : p ∈ R) : B / (A-B) < p := by
  have prpos : 0 < ∏ q ∈ R.erase p,q := Finset.prod_pos (fun q h => (s.primes q (Finset.mem_of_mem_erase h)).1.pos)
  have cheap : (∏ q ∈ R.erase p,q) ≤ ∏ q ∈ R.erase p,(q+1) :=
    Finset.prod_le_prod (fun q _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
  have large := s.below
  rw [← Finset.mul_prod_erase R (fun q : ℕ => q+1) hp, ← Finset.mul_prod_erase R (fun q : ℕ => q) hp] at large
  have step : B*(p+1) < A*p := by
    have st : B*(p+1)*(∏ q ∈ R.erase p,q) < A*p*(∏ q ∈ R.erase p,q) :=
      (Nat.mul_le_mul_left (B*(p+1)) cheap).trans_lt (by simpa only [mul_assoc] using large)
    exact Nat.lt_of_mul_lt_mul_right st
  have pos : 0 < A-B := by
    by_contra! h
    have e : A ≤ B := by omega
    nlinarith only [step,Nat.mul_le_mul_right p e]
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  rw [Nat.mul_sub,Nat.lt_sub_iff_add_lt]
  nlinarith only [step]

def properFactor (p f : ℕ) : Bool := decide (1 < f ∧ f < p) && (p%f == 0)
theorem noFactor {p : ℕ} (hp : p.Prime) (f : ℕ) : properFactor p f = false := by
  cases h : properFactor p f with
  | false => rfl
  | true =>
    simp only [properFactor,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with eq|eq <;> obtain ⟨low,high⟩ := h.1 <;> omega

/-- Each excluded dyadic cell carries one explicit proper factor. -/
def verifyCell (p s : ℕ) (hits : List ℕ) : Bool × ℕ :=
  (properFactor p (s%1099511627776) || decide (p ∈ hits), s/1099511627776)
theorem verifyCell_sound {p s : ℕ} {hits : List ℕ} (hp : p.Prime)
    (ok : (verifyCell p s hits).1 = true) : p ∈ hits := by
  simpa [verifyCell,noFactor hp] using ok
def verifyRow (hits : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, b, cert =>
    let cell := verifyCell (b-1) cert hits
    cell.1 && verifyRow hits k (2*b) cell.2

theorem verifyRow_sound {hits : List ℕ} : ∀ k b cert j : ℕ,
    j < k → verifyRow hits k b cert = true → (2^j*b-1).Prime → 2^j*b-1 ∈ hits
  | 0, _, _, _, h, _, _ => by omega
  | k+1, b, cert, 0, _, h, hp => by
    simp only [verifyRow,Bool.and_eq_true] at h
    simp only [pow_zero,one_mul] at hp ⊢
    exact verifyCell_sound hp h.1
  | k+1, b, cert, j+1, small, h, hp => by
    simp only [verifyRow,Bool.and_eq_true] at h
    have eq : 2^(j+1)*b = 2^j*(2*b) := by rw [pow_succ]; ring
    rw [eq] at hp ⊢
    exact verifyRow_sound k (2*b) _ j (by omega) h.2 hp

structure RowData where
  w : ℕ
  k : ℕ
  hits : List ℕ
  cert : ℕ
  deriving Inhabited

def knownComposite (n : ℕ) : Bool := properFactor n (Nat.gcd n 2305567963945518424753102147331756070)
namespace JumpBook
def good (n f : Nat) := decide (1<f ∧ f<n) && n%f==0
theorem excludes {n f : Nat} (h : good n f=true) : ¬n.Prime := by
  intro prime
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero h.2) with v | v <;> omega
def tests (p : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | n+1,j,z => good (2*j*p-1) (z%2^48) && tests p n (j+1) (z >>> 48)
theorem certified (p : Nat) : ∀ n j z k,tests p n j z=true → j≤k → k<j+n → ¬(2*k*p-1).Prime
  | 0,j,z,k,_,lo,hi => by omega
  | n+1,j,z,k,ok,lo,hi => by
    simp only [tests,Bool.and_eq_true] at ok
    by_cases eq : k=j
    · exact eq ▸ excludes ok.1
    · exact certified p n (j+1) (z >>> 48) k ok.2 (by omega) (by omega)

inductive Tree where
  | nil
  | node (p j : Nat) (factors : Nat) (l r : Tree)
  deriving Lean.ToExpr
def Tree.ok : Tree → Bool
  | .nil => true
  | .node p j fs l r => (1≤j) && tests p (j-1) 1 fs && l.ok && r.ok
def Tree.get (p : Nat) : Tree → Nat
  | .nil => 1
  | .node q j _ l r => if p<q then l.get p else if q<p then r.get p else j
def Safe (p j : Nat) := 1≤j ∧ ∀ k, 1≤k → k<j → ¬(2*k*p-1).Prime
theorem Tree.safe (p : Nat) : ∀ t : Tree,t.ok=true → Safe p (t.get p)
  | .nil,_ => by simp [Safe,Tree.get]; omega
  | .node q j fs l r,h => by
    simp only [Tree.ok,Bool.and_eq_true,beq_iff_eq] at h
    simp only [Tree.get]
    split
    · exact l.safe p h.1.2
    split
    · exact r.safe p h.2
    have same : p=q := by omega
    subst q
    have pos : 1≤j := of_decide_eq_true h.1.1.1
    exact ⟨pos,fun k low high => certified p (j-1) 1 fs k h.1.1.2 low (by omega)⟩

structure Page where
  tree : Tree
  ok : tree.ok=true
inductive Index where
  | leaf (page : Page)
  | fork (pivot : Nat) (left right : Index)
def Index.get (p : Nat) : Index → Nat
  | .leaf pg => pg.tree.get p
  | .fork q l r => if p<q then l.get p else r.get p
theorem Index.safe (p : Nat) : ∀ t : Index,Safe p (t.get p)
  | .leaf pg => pg.tree.safe _ pg.ok
  | .fork q l r => by simp only [Index.get]; split <;> first | exact l.safe p | exact r.safe p
end JumpBook
namespace Seed
def word : ℕ → ℕ → ℕ × ℕ
  | 0, s => (0,s)
  | fuel+1, s =>
    let b := s%256
    if b<128 then (b,s/256) else
      let tail := word fuel (s/256)
      (b%128+128*tail.1,tail.2)
def small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
def modLoop (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,a => a
  | k+1,e,b,a => if e==0 then a else modLoop p k (e/2) (b*b%p) (if e%2==1 then a*b%p else a)
def probable (p : ℕ) : Bool := p==1 || p==2 || p==3 || p==5 ||
  [2,3,5].all (fun a => modLoop p (p.log2+2) (p-1) a 1 == 1)
def rho (p : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0,_,_ => none
  | k+1,a,b =>
    let x := (a*a+1)%p
    let z := (b*b+1)%p
    let y := (z*z+1)%p
    let f := Nat.gcd (max x y-min x y) p
    if f≤1 then rho p k x y else if f<p ∧ f<1099511627776 then some f else none
def baseHint (p : ℕ) : Option ℕ :=
  match small.find? (fun f => decide (f<p) && p%f==0) with
  | some f => some f
  | none => if probable p then some 0 else rho p 512 2 2

set_option maxRecDepth 8192 in
def extraJump (p : Nat) : Option Nat := (if p < 28813920589451 then (if p < 3167824552183 then (if p < 767541225817 then (if p < 311651991527 then (if p < 113498080939 then (if p < 59361063161 then (if p < 20937800077 then (if p < 9864583123 then (if p < 9387019 then (if p == 137611 then some 241 else none) else (if p < 10605997 then (if p == 9387019 then some 601 else none) else (if p == 10605997 then some 521 else none))) else (if p < 12996511817 then (if p < 12883384597 then (if p == 9864583123 then some 50459 else none) else (if p == 12883384597 then some 52631 else none)) else (if p < 17297014741 then (if p == 12996511817 then some 111953 else none) else (if p == 17297014741 then some 115499 else none)))) else (if p < 38291341747 then (if p < 30969150689 then (if p < 22042793243 then (if p == 20937800077 then some 58111 else none) else (if p == 22042793243 then some 101383 else none)) else (if p < 33187495921 then (if p == 30969150689 then some 172069 else none) else (if p == 33187495921 then some 119057 else none))) else (if p < 54858985021 then (if p < 39206295367 then (if p == 38291341747 then some 109619 else none) else (if p == 39206295367 then some 83437 else none)) else (if p < 57572156903 then (if p == 54858985021 then some 67979 else none) else (if p == 57572156903 then some 84349 else none))))) else (if p < 69155540551 then (if p < 64412711029 then (if p < 61494958321 then (if p == 59361063161 then some 222913 else none) else (if p < 62931217051 then (if p == 61494958321 then some 225629 else none) else (if p == 62931217051 then some 109133 else none))) else (if p < 65581156621 then (if p < 64546904161 then (if p == 64412711029 then some 187237 else none) else (if p == 64546904161 then some 83257 else none)) else (if p < 67221051133 then (if p == 65581156621 then some 218857 else none) else (if p == 67221051133 then some 255571 else none)))) else (if p < 90520729283 then (if p < 76502527613 then (if p < 69348935933 then (if p == 69155540551 then some 196043 else none) else (if p == 69348935933 then some 103349 else none)) else (if p < 85123560659 then (if p == 76502527613 then some 133169 else none) else (if p == 85123560659 then some 158591 else none))) else (if p < 102654605413 then (if p < 96663079171 then (if p == 90520729283 then some 91639 else none) else (if p == 96663079171 then some 120829 else none)) else (if p < 107354500837 then (if p == 102654605413 then some 205759 else none) else (if p == 107354500837 then some 155083 else none)))))) else (if p < 192714659897 then (if p < 162193997821 then (if p < 135438435337 then (if p < 118973889271 then (if p == 113498080939 then some 135463 else none) else (if p < 127826658209 then (if p == 118973889271 then some 281641 else none) else (if p == 127826658209 then some 109943 else none))) else (if p < 142771896139 then (if p < 138556572961 then (if p == 135438435337 then some 299683 else none) else (if p == 138556572961 then some 233747 else none)) else (if p < 145696986553 then (if p == 142771896139 then some 276401 else none) else (if p == 145696986553 then some 301127 else none)))) else (if p < 187125856441 then (if p < 178911533627 then (if p < 170145080059 then (if p == 162193997821 then some 130811 else none) else (if p == 170145080059 then some 221827 else none)) else (if p < 179106154939 then (if p == 178911533627 then some 250969 else none) else (if p == 179106154939 then some 262819 else none))) else (if p < 191790310331 then (if p < 188838313981 then (if p == 187125856441 then some 213287 else none) else (if p == 188838313981 then some 214763 else none)) else (if p < 192534282209 then (if p == 191790310331 then some 201889 else none) else (if p == 192534282209 then some 58061 else none))))) else (if p < 211804741523 then (if p < 206132871211 then (if p < 205797507313 then (if p < 198048550807 then (if p == 192714659897 then some 118691 else none) else (if p == 198048550807 then some 232669 else none)) else (if p < 205905085037 then (if p == 205797507313 then some 266099 else none) else (if p == 205905085037 then some 385559 else none))) else (if p < 206375944183 then (if p < 206173027063 then (if p == 206132871211 then some 257707 else none) else (if p == 206173027063 then some 200891 else none)) else (if p < 206463635149 then (if p == 206375944183 then some 265141 else none) else (if p == 206463635149 then some 203387 else none)))) else (if p < 269292170743 then (if p < 238470217681 then (if p < 219422554093 then (if p == 211804741523 then some 111593 else none) else (if p == 219422554093 then some 344543 else none)) else (if p < 257716191223 then (if p == 238470217681 then some 329503 else none) else (if p == 257716191223 then some 235811 else none))) else (if p < 273831103879 then (if p < 272772197501 then (if p == 269292170743 then some 373363 else none) else (if p == 272772197501 then some 372277 else none)) else (if p < 306513651841 then (if p == 273831103879 then some 76471 else none) else (if p == 306513651841 then some 101929 else none))))))) else (if p < 526372638689 then (if p < 387284001017 then (if p < 345308116331 then (if p < 321069539311 then (if p < 320294453233 then (if p == 311651991527 then some 147457 else none) else (if p < 320296861681 then (if p == 320294453233 then some 475907 else none) else (if p == 320296861681 then some 393301 else none))) else (if p < 339232971047 then (if p < 334619736377 then (if p == 321069539311 then some 483139 else none) else (if p == 334619736377 then some 102293 else none)) else (if p < 343864842481 then (if p == 339232971047 then some 291007 else none) else (if p == 343864842481 then some 439349 else none)))) else (if p < 369089319763 then (if p < 366145263607 then (if p < 366140194807 then (if p == 345308116331 then some 253867 else none) else (if p == 366140194807 then some 180337 else none)) else (if p < 368159690737 then (if p == 366145263607 then some 193433 else none) else (if p == 368159690737 then some 425987 else none))) else (if p < 375349796401 then (if p < 373544704459 then (if p == 369089319763 then some 415189 else none) else (if p == 373544704459 then some 326993 else none)) else (if p < 377943932921 then (if p == 375349796401 then some 62459 else none) else (if p == 377943932921 then some 486757 else none))))) else (if p < 472476541379 then (if p < 449768927177 then (if p < 409899493561 then (if p < 387717550177 then (if p == 387284001017 then some 473527 else none) else (if p == 387717550177 then some 262877 else none)) else (if p < 411862745213 then (if p == 409899493561 then some 254941 else none) else (if p == 411862745213 then some 441937 else none))) else (if p < 455142049213 then (if p < 453491079781 then (if p == 449768927177 then some 401243 else none) else (if p == 453491079781 then some 649469 else none)) else (if p < 457508976619 then (if p == 455142049213 then some 338161 else none) else (if p == 457508976619 then some 399781 else none)))) else (if p < 501202221287 then (if p < 493392836887 then (if p < 486392536493 then (if p == 472476541379 then some 95443 else none) else (if p == 486392536493 then some 315851 else none)) else (if p < 499021508101 then (if p == 493392836887 then some 203669 else none) else (if p == 499021508101 then some 477811 else none))) else (if p < 516391855339 then (if p < 508334353393 then (if p == 501202221287 then some 431833 else none) else (if p == 508334353393 then some 202841 else none)) else (if p < 524056261973 then (if p == 516391855339 then some 637657 else none) else (if p == 524056261973 then some 399643 else none)))))) else (if p < 626215501811 then (if p < 590230409597 then (if p < 537117159421 then (if p < 529501330289 then (if p == 526372638689 then some 104693 else none) else (if p < 530032650533 then (if p == 529501330289 then some 265483 else none) else (if p == 530032650533 then some 201073 else none))) else (if p < 575794047809 then (if p < 575789660129 then (if p == 537117159421 then some 149287 else none) else (if p == 575789660129 then some 191227 else none)) else (if p < 578770328627 then (if p == 575794047809 then some 278689 else none) else (if p == 578770328627 then some 335429 else none)))) else (if p < 610493849149 then (if p < 599947179431 then (if p < 593305890791 then (if p == 590230409597 then some 438521 else none) else (if p == 593305890791 then some 181301 else none)) else (if p < 604341337741 then (if p == 599947179431 then some 453347 else none) else (if p == 604341337741 then some 519923 else none))) else (if p < 618468346841 then (if p < 616449416423 then (if p == 610493849149 then some 698983 else none) else (if p == 616449416423 then some 395111 else none)) else (if p < 619863738181 then (if p == 618468346841 then some 258569 else none) else (if p == 619863738181 then some 248867 else none))))) else (if p < 703317658867 then (if p < 657194649401 then (if p < 635524562941 then (if p < 635509160257 then (if p == 626215501811 then some 325001 else none) else (if p == 635509160257 then some 623719 else none)) else (if p < 640754211313 then (if p == 635524562941 then some 146921 else none) else (if p == 640754211313 then some 694373 else none))) else (if p < 670701685033 then (if p < 658338152047 then (if p == 657194649401 then some 559781 else none) else (if p == 658338152047 then some 538841 else none)) else (if p < 687813422419 then (if p == 670701685033 then some 150131 else none) else (if p == 687813422419 then some 548461 else none)))) else (if p < 721499803621 then (if p < 706710200711 then (if p < 706392752113 then (if p == 703317658867 then some 204371 else none) else (if p == 706392752113 then some 285463 else none)) else (if p < 714819873181 then (if p == 706710200711 then some 246203 else none) else (if p == 714819873181 then some 229093 else none))) else (if p < 745215345197 then (if p < 744059265991 then (if p == 721499803621 then some 297191 else none) else (if p == 744059265991 then some 220411 else none)) else (if p < 749456183659 then (if p == 745215345197 then some 241169 else none) else (if p == 749456183659 then some 528107 else none)))))))) else (if p < 1513036507093 then (if p < 1131534971377 then (if p < 905083536143 then (if p < 825376106903 then (if p < 797957947343 then (if p < 781118177713 then (if p == 767541225817 then some 739751 else none) else (if p < 787447921973 then (if p == 781118177713 then some 340451 else none) else (if p == 787447921973 then some 397753 else none))) else (if p < 822385835773 then (if p < 798320943493 then (if p == 797957947343 then some 340577 else none) else (if p == 798320943493 then some 109103 else none)) else (if p < 823406532071 then (if p == 822385835773 then some 361091 else none) else (if p == 823406532071 then some 105913 else none)))) else (if p < 837575824201 then (if p < 829659908131 then (if p < 825499541371 then (if p == 825376106903 then some 140111 else none) else (if p == 825499541371 then some 505369 else none)) else (if p < 834954441331 then (if p == 829659908131 then some 558791 else none) else (if p == 834954441331 then some 267433 else none))) else (if p < 874411247603 then (if p < 843588028823 then (if p == 837575824201 then some 464447 else none) else (if p == 843588028823 then some 119069 else none)) else (if p < 900572078059 then (if p == 874411247603 then some 580001 else none) else (if p == 900572078059 then some 447817 else none))))) else (if p < 1007967176659 then (if p < 960726138859 then (if p < 912412098041 then (if p < 910284388087 then (if p == 905083536143 then some 773497 else none) else (if p == 910284388087 then some 507079 else none)) else (if p < 956343742877 then (if p == 912412098041 then some 739771 else none) else (if p == 956343742877 then some 422549 else none))) else (if p < 991507751917 then (if p < 969792941561 then (if p == 960726138859 then some 534367 else none) else (if p == 969792941561 then some 190843 else none)) else (if p < 998200505009 then (if p == 991507751917 then some 752527 else none) else (if p == 998200505009 then some 455827 else none)))) else (if p < 1062957740641 then (if p < 1030877685361 then (if p < 1011543815213 then (if p == 1007967176659 then some 549011 else none) else (if p == 1011543815213 then some 223211 else none)) else (if p < 1058165485037 then (if p == 1030877685361 then some 309851 else none) else (if p == 1058165485037 then some 92921 else none))) else (if p < 1074639397873 then (if p < 1064880407287 then (if p == 1062957740641 then some 673811 else none) else (if p == 1064880407287 then some 895861 else none)) else (if p < 1093556426713 then (if p == 1074639397873 then some 210037 else none) else (if p == 1093556426713 then some 579613 else none)))))) else (if p < 1330753108459 then (if p < 1242580346141 then (if p < 1216565206979 then (if p < 1163774843081 then (if p == 1131534971377 then some 123401 else none) else (if p < 1194604438289 then (if p == 1163774843081 then some 377257 else none) else (if p == 1194604438289 then some 899849 else none))) else (if p < 1229361803489 then (if p < 1227621400567 then (if p == 1216565206979 then some 377393 else none) else (if p == 1227621400567 then some 767167 else none)) else (if p < 1237271689487 then (if p == 1229361803489 then some 113437 else none) else (if p == 1237271689487 then some 556399 else none)))) else (if p < 1281349543921 then (if p < 1272952263019 then (if p < 1254604527607 then (if p == 1242580346141 then some 289139 else none) else (if p == 1254604527607 then some 659611 else none)) else (if p < 1275450642827 then (if p == 1272952263019 then some 338183 else none) else (if p == 1275450642827 then some 861929 else none))) else (if p < 1316515970971 then (if p < 1284851262337 then (if p == 1281349543921 then some 1120577 else none) else (if p == 1284851262337 then some 232487 else none)) else (if p < 1324827280351 then (if p == 1316515970971 then some 332461 else none) else (if p == 1324827280351 then some 1031981 else none))))) else (if p < 1386277742419 then (if p < 1368585670223 then (if p < 1363434000377 then (if p < 1352968163321 then (if p == 1330753108459 then some 397763 else none) else (if p == 1352968163321 then some 477209 else none)) else (if p < 1366403441657 then (if p == 1363434000377 then some 588743 else none) else (if p == 1366403441657 then some 862187 else none))) else (if p < 1382912313049 then (if p < 1372690854419 then (if p == 1368585670223 then some 1127857 else none) else (if p == 1372690854419 then some 787879 else none)) else (if p < 1385961818419 then (if p == 1382912313049 then some 301927 else none) else (if p == 1385961818419 then some 1110727 else none)))) else (if p < 1440220583293 then (if p < 1413419944487 then (if p < 1392085161413 then (if p == 1386277742419 then some 391801 else none) else (if p == 1392085161413 then some 1076921 else none)) else (if p < 1437937514887 then (if p == 1413419944487 then some 631619 else none) else (if p == 1437937514887 then some 843613 else none))) else (if p < 1492933050793 then (if p < 1471034361623 then (if p == 1440220583293 then some 426487 else none) else (if p == 1471034361623 then some 253433 else none)) else (if p < 1500124638043 then (if p == 1492933050793 then some 177943 else none) else (if p == 1500124638043 then some 1065409 else none))))))) else (if p < 2249750938361 then (if p < 1807912399847 then (if p < 1621939977739 then (if p < 1547811621779 then (if p < 1532830780829 then (if p == 1513036507093 then some 630919 else none) else (if p < 1541863590689 then (if p == 1532830780829 then some 189229 else none) else (if p == 1541863590689 then some 137413 else none))) else (if p < 1562354237419 then (if p < 1550929887187 then (if p == 1547811621779 then some 591457 else none) else (if p == 1550929887187 then some 513841 else none)) else (if p < 1582392999893 then (if p == 1562354237419 then some 318911 else none) else (if p == 1582392999893 then some 613523 else none)))) else (if p < 1728659321971 then (if p < 1687174021607 then (if p < 1643544042487 then (if p == 1621939977739 then some 543841 else none) else (if p == 1643544042487 then some 314407 else none)) else (if p < 1688280943373 then (if p == 1687174021607 then some 84481 else none) else (if p == 1688280943373 then some 1278227 else none))) else (if p < 1754680062349 then (if p < 1734515865619 then (if p == 1728659321971 then some 395323 else none) else (if p == 1734515865619 then some 651943 else none)) else (if p < 1769307144601 then (if p == 1754680062349 then some 27691 else none) else (if p == 1769307144601 then some 230807 else none))))) else (if p < 2024369946617 then (if p < 1866195033847 then (if p < 1837541883703 then (if p < 1822387150841 then (if p == 1807912399847 then some 746101 else none) else (if p == 1822387150841 then some 291779 else none)) else (if p < 1841994488471 then (if p == 1837541883703 then some 60899 else none) else (if p == 1841994488471 then some 461441 else none))) else (if p < 1963581265829 then (if p < 1892722187137 then (if p == 1866195033847 then some 240883 else none) else (if p == 1892722187137 then some 380837 else none)) else (if p < 1965318419557 then (if p == 1963581265829 then some 234239 else none) else (if p == 1965318419557 then some 153889 else none)))) else (if p < 2171877632677 then (if p < 2130303778807 then (if p < 2113652457463 then (if p == 2024369946617 then some 204331 else none) else (if p == 2113652457463 then some 312353 else none)) else (if p < 2160330874931 then (if p == 2130303778807 then some 330887 else none) else (if p == 2160330874931 then some 483971 else none))) else (if p < 2248151811883 then (if p < 2195777129477 then (if p == 2171877632677 then some 843131 else none) else (if p == 2195777129477 then some 1293401 else none)) else (if p < 2248532442067 then (if p == 2248151811883 then some 148891 else none) else (if p == 2248532442067 then some 389461 else none)))))) else (if p < 2710320768761 then (if p < 2345294855417 then (if p < 2277339074539 then (if p < 2262241902577 then (if p == 2249750938361 then some 1260131 else none) else (if p < 2267462627293 then (if p == 2262241902577 then some 563887 else none) else (if p == 2267462627293 then some 54949 else none))) else (if p < 2328229576697 then (if p < 2302502133739 then (if p == 2277339074539 then some 1466291 else none) else (if p == 2302502133739 then some 767633 else none)) else (if p < 2343542194163 then (if p == 2328229576697 then some 1106563 else none) else (if p == 2343542194163 then some 1165193 else none)))) else (if p < 2473194209657 then (if p < 2428968838111 then (if p < 2370652458179 then (if p == 2345294855417 then some 771037 else none) else (if p == 2370652458179 then some 212677 else none)) else (if p < 2467439849561 then (if p == 2428968838111 then some 356101 else none) else (if p == 2467439849561 then some 424519 else none))) else (if p < 2488398766141 then (if p < 2488144773089 then (if p == 2473194209657 then some 304867 else none) else (if p == 2488144773089 then some 559799 else none)) else (if p < 2507952324313 then (if p == 2488398766141 then some 191497 else none) else (if p == 2507952324313 then some 149531 else none))))) else (if p < 2899354140997 then (if p < 2771923606819 then (if p < 2735935086497 then (if p < 2735408795123 then (if p == 2710320768761 then some 377737 else none) else (if p == 2735408795123 then some 1129433 else none)) else (if p < 2771470197739 then (if p == 2735935086497 then some 507779 else none) else (if p == 2771470197739 then some 1166953 else none))) else (if p < 2870732061157 then (if p < 2860971352021 then (if p == 2771923606819 then some 493811 else none) else (if p == 2860971352021 then some 130729 else none)) else (if p < 2885630820337 then (if p == 2870732061157 then some 239389 else none) else (if p == 2885630820337 then some 927727 else none)))) else (if p < 3025500577777 then (if p < 2998636380139 then (if p < 2934457121627 then (if p == 2899354140997 then some 676597 else none) else (if p == 2934457121627 then some 190843 else none)) else (if p < 3001809013339 then (if p == 2998636380139 then some 839651 else none) else (if p == 3001809013339 then some 245789 else none))) else (if p < 3070878141739 then (if p < 3040649082859 then (if p == 3025500577777 then some 27691 else none) else (if p == 3040649082859 then some 196043 else none)) else (if p < 3143915649011 then (if p == 3070878141739 then some 1604479 else none) else (if p == 3143915649011 then some 311123 else none))))))))) else (if p < 8520107823361 then (if p < 4957331101409 then (if p < 4032344772023 then (if p < 3458791370743 then (if p < 3324841467901 then (if p < 3274512793549 then (if p < 3174282693913 then (if p == 3167824552183 then some 385589 else none) else (if p < 3223137601081 then (if p == 3174282693913 then some 563039 else none) else (if p == 3223137601081 then some 1522811 else none))) else (if p < 3304675297337 then (if p < 3281345624581 then (if p == 3274512793549 then some 222419 else none) else (if p == 3281345624581 then some 62141 else none)) else (if p < 3317254618529 then (if p == 3304675297337 then some 262901 else none) else (if p == 3317254618529 then some 340937 else none)))) else (if p < 3403540910821 then (if p < 3394604914133 then (if p < 3326308435811 then (if p == 3324841467901 then some 608887 else none) else (if p == 3326308435811 then some 552011 else none)) else (if p < 3399180979001 then (if p == 3394604914133 then some 1569319 else none) else (if p == 3399180979001 then some 622333 else none))) else (if p < 3435211769273 then (if p < 3426689254327 then (if p == 3403540910821 then some 513739 else none) else (if p == 3426689254327 then some 443561 else none)) else (if p < 3446667082219 then (if p == 3435211769273 then some 310049 else none) else (if p == 3446667082219 then some 1826311 else none))))) else (if p < 3640750940327 then (if p < 3516681669173 then (if p < 3468697785211 then (if p == 3458791370743 then some 284057 else none) else (if p < 3513374782583 then (if p == 3468697785211 then some 213287 else none) else (if p == 3513374782583 then some 762893 else none))) else (if p < 3619644481337 then (if p < 3592884889457 then (if p == 3516681669173 then some 552793 else none) else (if p == 3592884889457 then some 127679 else none)) else (if p < 3635688833767 then (if p == 3619644481337 then some 241847 else none) else (if p == 3635688833767 then some 1408621 else none)))) else (if p < 3726108703687 then (if p < 3684003032057 then (if p < 3654977323001 then (if p == 3640750940327 then some 1247549 else none) else (if p == 3654977323001 then some 259577 else none)) else (if p < 3710398756013 then (if p == 3684003032057 then some 442633 else none) else (if p == 3710398756013 then some 359581 else none))) else (if p < 3847993950739 then (if p < 3748087187149 then (if p == 3726108703687 then some 669971 else none) else (if p == 3748087187149 then some 908857 else none)) else (if p < 3957726173617 then (if p == 3847993950739 then some 770233 else none) else (if p == 3957726173617 then some 588361 else none)))))) else (if p < 4462684745059 then (if p < 4250677215217 then (if p < 4122665287669 then (if p < 4073474415613 then (if p == 4032344772023 then some 248783 else none) else (if p < 4080585822151 then (if p == 4073474415613 then some 428629 else none) else (if p == 4080585822151 then some 608863 else none))) else (if p < 4157516357587 then (if p < 4131288776701 then (if p == 4122665287669 then some 482743 else none) else (if p == 4131288776701 then some 509689 else none)) else (if p < 4238822146033 then (if p == 4157516357587 then some 280373 else none) else (if p == 4238822146033 then some 772991 else none)))) else (if p < 4354920759601 then (if p < 4295408857651 then (if p < 4261226688883 then (if p == 4250677215217 then some 646889 else none) else (if p == 4261226688883 then some 429677 else none)) else (if p < 4296937271287 then (if p == 4295408857651 then some 847277 else none) else (if p == 4296937271287 then some 658169 else none))) else (if p < 4397492864521 then (if p < 4388551372819 then (if p == 4354920759601 then some 1548929 else none) else (if p == 4388551372819 then some 723739 else none)) else (if p < 4429205994859 then (if p == 4397492864521 then some 168943 else none) else (if p == 4429205994859 then some 253573 else none))))) else (if p < 4788384638957 then (if p < 4622496869593 then (if p < 4515056379389 then (if p < 4500291774137 then (if p == 4462684745059 then some 527941 else none) else (if p == 4500291774137 then some 670729 else none)) else (if p < 4541260624871 then (if p == 4515056379389 then some 513169 else none) else (if p == 4541260624871 then some 359441 else none))) else (if p < 4685307942137 then (if p < 4654893992081 then (if p == 4622496869593 then some 379693 else none) else (if p == 4654893992081 then some 109619 else none)) else (if p < 4720957849549 then (if p == 4685307942137 then some 329873 else none) else (if p == 4720957849549 then some 195413 else none)))) else (if p < 4909137963251 then (if p < 4836132649951 then (if p < 4790591526971 then (if p == 4788384638957 then some 1197121 else none) else (if p == 4790591526971 then some 442699 else none)) else (if p < 4903603758577 then (if p == 4836132649951 then some 1884523 else none) else (if p == 4903603758577 then some 629611 else none))) else (if p < 4931089480697 then (if p < 4927975120883 then (if p == 4909137963251 then some 796001 else none) else (if p == 4927975120883 then some 373861 else none)) else (if p < 4947171603431 then (if p == 4931089480697 then some 191657 else none) else (if p == 4947171603431 then some 585737 else none))))))) else (if p < 6586622865401 then (if p < 5985700151293 then (if p < 5349370656713 then (if p < 5049047543783 then (if p < 5014615228397 then (if p == 4957331101409 then some 117563 else none) else (if p < 5045891560939 then (if p == 5014615228397 then some 169343 else none) else (if p == 5045891560939 then some 1908979 else none))) else (if p < 5172637167583 then (if p < 5172103014131 then (if p == 5049047543783 then some 1475833 else none) else (if p == 5172103014131 then some 892987 else none)) else (if p < 5266516463591 then (if p == 5172637167583 then some 1397783 else none) else (if p == 5266516463591 then some 1962139 else none)))) else (if p < 5600804623097 then (if p < 5427120185317 then (if p < 5396997140693 then (if p == 5349370656713 then some 192697 else none) else (if p == 5396997140693 then some 315961 else none)) else (if p < 5525968158761 then (if p == 5427120185317 then some 503003 else none) else (if p == 5525968158761 then some 1988533 else none))) else (if p < 5858324217847 then (if p < 5618591790583 then (if p == 5600804623097 then some 251087 else none) else (if p == 5618591790583 then some 116189 else none)) else (if p < 5924080336373 then (if p == 5858324217847 then some 1152077 else none) else (if p == 5924080336373 then some 426301 else none))))) else (if p < 6235273527163 then (if p < 6114415476721 then (if p < 6018447070637 then (if p < 5987613716377 then (if p == 5985700151293 then some 1333867 else none) else (if p == 5987613716377 then some 1315543 else none)) else (if p < 6034120183153 then (if p == 6018447070637 then some 168391 else none) else (if p == 6034120183153 then some 2051627 else none))) else (if p < 6153287237623 then (if p < 6143963590561 then (if p == 6114415476721 then some 427169 else none) else (if p == 6143963590561 then some 1825139 else none)) else (if p < 6168642846689 then (if p == 6153287237623 then some 307093 else none) else (if p == 6168642846689 then some 2290571 else none)))) else (if p < 6532046782421 then (if p < 6398795570143 then (if p < 6264453304289 then (if p == 6235273527163 then some 762989 else none) else (if p == 6264453304289 then some 123209 else none)) else (if p < 6450876715001 then (if p == 6398795570143 then some 969497 else none) else (if p == 6450876715001 then some 667487 else none))) else (if p < 6540111455047 then (if p < 6533564640737 then (if p == 6532046782421 then some 237361 else none) else (if p == 6533564640737 then some 368107 else none)) else (if p < 6576723083713 then (if p == 6540111455047 then some 826753 else none) else (if p == 6576723083713 then some 198241 else none)))))) else (if p < 7538498850683 then (if p < 6843736773373 then (if p < 6600368520241 then (if p < 6597000036307 then (if p == 6586622865401 then some 1035563 else none) else (if p < 6598344835063 then (if p == 6597000036307 then some 1202219 else none) else (if p == 6598344835063 then some 151057 else none))) else (if p < 6743349133267 then (if p < 6661443341243 then (if p == 6600368520241 then some 734221 else none) else (if p == 6661443341243 then some 286009 else none)) else (if p < 6751521599057 then (if p == 6743349133267 then some 564467 else none) else (if p == 6751521599057 then some 252193 else none)))) else (if p < 7383034699757 then (if p < 7030626582491 then (if p < 6929713704259 then (if p == 6843736773373 then some 1668119 else none) else (if p == 6929713704259 then some 1338737 else none)) else (if p < 7053719839619 then (if p == 7030626582491 then some 1385873 else none) else (if p == 7053719839619 then some 506929 else none))) else (if p < 7517383999451 then (if p < 7406367359123 then (if p == 7383034699757 then some 1937087 else none) else (if p == 7406367359123 then some 1122491 else none)) else (if p < 7523021852701 then (if p == 7517383999451 then some 339151 else none) else (if p == 7523021852701 then some 774017 else none))))) else (if p < 8150355226597 then (if p < 7833021705433 then (if p < 7659321364633 then (if p < 7584979211077 then (if p == 7538498850683 then some 146023 else none) else (if p == 7584979211077 then some 496631 else none)) else (if p < 7760453712073 then (if p == 7659321364633 then some 287849 else none) else (if p == 7760453712073 then some 105167 else none))) else (if p < 8064712420601 then (if p < 8010282827773 then (if p == 7833021705433 then some 1210883 else none) else (if p == 8010282827773 then some 2188447 else none)) else (if p < 8071866950647 then (if p == 8064712420601 then some 869273 else none) else (if p == 8071866950647 then some 793901 else none)))) else (if p < 8280147926573 then (if p < 8234349496979 then (if p < 8213291868139 then (if p == 8150355226597 then some 1116337 else none) else (if p == 8213291868139 then some 926689 else none)) else (if p < 8262537136813 then (if p == 8234349496979 then some 342899 else none) else (if p == 8262537136813 then some 94903 else none))) else (if p < 8353370521549 then (if p < 8325532260349 then (if p == 8280147926573 then some 2324639 else none) else (if p == 8325532260349 then some 760649 else none)) else (if p < 8377909517023 then (if p == 8353370521549 then some 259157 else none) else (if p == 8377909517023 then some 1115789 else none)))))))) else (if p < 14398941609977 then (if p < 10861624019627 then (if p < 9613674074063 then (if p < 8868687895891 then (if p < 8696446190821 then (if p < 8553733880539 then (if p == 8520107823361 then some 2279261 else none) else (if p < 8586093636721 then (if p == 8553733880539 then some 1523107 else none) else (if p == 8586093636721 then some 1093223 else none))) else (if p < 8780088856543 then (if p < 8770281332693 then (if p == 8696446190821 then some 1076893 else none) else (if p == 8770281332693 then some 433471 else none)) else (if p < 8828691090631 then (if p == 8780088856543 then some 1194971 else none) else (if p == 8828691090631 then some 497969 else none)))) else (if p < 9095442372337 then (if p < 9004350245609 then (if p < 9002180356087 then (if p == 8868687895891 then some 304127 else none) else (if p == 9002180356087 then some 491951 else none)) else (if p < 9082587119597 then (if p == 9004350245609 then some 1185299 else none) else (if p == 9082587119597 then some 1326287 else none))) else (if p < 9206366994413 then (if p < 9165279854573 then (if p == 9095442372337 then some 114451 else none) else (if p == 9165279854573 then some 2012429 else none)) else (if p < 9523842308333 then (if p == 9206366994413 then some 617237 else none) else (if p == 9523842308333 then some 593627 else none))))) else (if p < 10269253116349 then (if p < 9717831822553 then (if p < 9655807900243 then (if p < 9655280183287 then (if p == 9613674074063 then some 1319023 else none) else (if p == 9655280183287 then some 555251 else none)) else (if p < 9672266285047 then (if p == 9655807900243 then some 286541 else none) else (if p == 9672266285047 then some 1070063 else none))) else (if p < 9863316978197 then (if p < 9810241388537 then (if p == 9717831822553 then some 496187 else none) else (if p == 9810241388537 then some 1480001 else none)) else (if p < 10248365993101 then (if p == 9863316978197 then some 1377043 else none) else (if p == 10248365993101 then some 505429 else none)))) else (if p < 10651475599339 then (if p < 10456968724459 then (if p < 10272150265549 then (if p == 10269253116349 then some 2881951 else none) else (if p == 10272150265549 then some 1117579 else none)) else (if p < 10598905544671 then (if p == 10456968724459 then some 372763 else none) else (if p == 10598905544671 then some 480391 else none))) else (if p < 10772192269873 then (if p < 10741214569339 then (if p == 10651475599339 then some 445699 else none) else (if p == 10741214569339 then some 54251 else none)) else (if p < 10805220294731 then (if p == 10772192269873 then some 1117967 else none) else (if p == 10805220294731 then some 673573 else none)))))) else (if p < 12367929008579 then (if p < 11287941382381 then (if p < 10947163324403 then (if p < 10882548006893 then (if p == 10861624019627 then some 1533673 else none) else (if p < 10931227557863 then (if p == 10882548006893 then some 820343 else none) else (if p == 10931227557863 then some 171251 else none))) else (if p < 11156690892349 then (if p < 11090793365657 then (if p == 10947163324403 then some 2283031 else none) else (if p == 11090793365657 then some 2069681 else none)) else (if p < 11199072726001 then (if p == 11156690892349 then some 392261 else none) else (if p == 11199072726001 then some 1042781 else none)))) else (if p < 11816577507283 then (if p < 11716578598903 then (if p < 11302284034033 then (if p == 11287941382381 then some 200903 else none) else (if p == 11302284034033 then some 257869 else none)) else (if p < 11800011385441 then (if p == 11716578598903 then some 2048983 else none) else (if p == 11800011385441 then some 572093 else none))) else (if p < 12226075968137 then (if p < 12110196845561 then (if p == 11816577507283 then some 1012439 else none) else (if p == 12110196845561 then some 232823 else none)) else (if p < 12257827251877 then (if p == 12226075968137 then some 1494061 else none) else (if p == 12257827251877 then some 952151 else none))))) else (if p < 13297565037553 then (if p < 12722597946859 then (if p < 12401776559857 then (if p < 12367995863009 then (if p == 12367929008579 then some 2752601 else none) else (if p == 12367995863009 then some 307187 else none)) else (if p < 12539677912459 then (if p == 12401776559857 then some 1076129 else none) else (if p == 12539677912459 then some 747343 else none))) else (if p < 13115983112101 then (if p < 13091060315131 then (if p == 12722597946859 then some 466573 else none) else (if p == 13091060315131 then some 2686777 else none)) else (if p < 13170133291001 then (if p == 13115983112101 then some 379081 else none) else (if p == 13170133291001 then some 523847 else none)))) else (if p < 14111299369201 then (if p < 14026778404063 then (if p < 14017119634993 then (if p == 13297565037553 then some 665591 else none) else (if p == 14017119634993 then some 3710293 else none)) else (if p < 14071769132507 then (if p == 14026778404063 then some 245629 else none) else (if p == 14071769132507 then some 1026371 else none))) else (if p < 14135815872929 then (if p < 14118631243721 then (if p == 14111299369201 then some 2206621 else none) else (if p == 14118631243721 then some 1012919 else none)) else (if p < 14334315810791 then (if p == 14135815872929 then some 2407103 else none) else (if p == 14334315810791 then some 851899 else none))))))) else (if p < 20497057447927 then (if p < 16466719269089 then (if p < 15923950697777 then (if p < 15448977656807 then (if p < 14598593839091 then (if p == 14398941609977 then some 1041449 else none) else (if p < 14912065659847 then (if p == 14598593839091 then some 715811 else none) else (if p == 14912065659847 then some 3645767 else none))) else (if p < 15780125704571 then (if p < 15547611012377 then (if p == 15448977656807 then some 1398841 else none) else (if p == 15547611012377 then some 2235049 else none)) else (if p < 15830866906567 then (if p == 15780125704571 then some 834607 else none) else (if p == 15830866906567 then some 207877 else none)))) else (if p < 16125551486951 then (if p < 15977153495189 then (if p < 15968642719717 then (if p == 15923950697777 then some 1546537 else none) else (if p == 15968642719717 then some 3897269 else none)) else (if p < 15977213206979 then (if p == 15977153495189 then some 1251671 else none) else (if p == 15977213206979 then some 282409 else none))) else (if p < 16363741511659 then (if p < 16143864974647 then (if p == 16125551486951 then some 3056173 else none) else (if p == 16143864974647 then some 3875623 else none)) else (if p < 16363793210839 then (if p == 16363741511659 then some 3451961 else none) else (if p == 16363793210839 then some 1443803 else none))))) else (if p < 19376526649331 then (if p < 18009292788457 then (if p < 18001495656527 then (if p < 17031604731847 then (if p == 16466719269089 then some 1888301 else none) else (if p == 17031604731847 then some 4050589 else none)) else (if p < 18005032783481 then (if p == 18001495656527 then some 329867 else none) else (if p == 18005032783481 then some 166363 else none))) else (if p < 18211318005739 then (if p < 18098222530529 then (if p == 18009292788457 then some 356929 else none) else (if p == 18098222530529 then some 278051 else none)) else (if p < 18281858619623 then (if p == 18211318005739 then some 3713639 else none) else (if p == 18281858619623 then some 1642187 else none)))) else (if p < 19737030525203 then (if p < 19620334657487 then (if p < 19600693922213 then (if p == 19376526649331 then some 717413 else none) else (if p == 19600693922213 then some 1670089 else none)) else (if p < 19688073747491 then (if p == 19620334657487 then some 647663 else none) else (if p == 19688073747491 then some 399887 else none))) else (if p < 20332607186917 then (if p < 20328480234481 then (if p == 19737030525203 then some 1965751 else none) else (if p == 20328480234481 then some 2498851 else none)) else (if p < 20423626432463 then (if p == 20332607186917 then some 381037 else none) else (if p == 20423626432463 then some 1825531 else none)))))) else (if p < 22432077316081 then (if p < 21440307392807 then (if p < 20794188373219 then (if p < 20498843736433 then (if p == 20497057447927 then some 2836727 else none) else (if p < 20527727617031 then (if p == 20498843736433 then some 3452413 else none) else (if p == 20527727617031 then some 343891 else none))) else (if p < 20896257143009 then (if p < 20888091099097 then (if p == 20794188373219 then some 883343 else none) else (if p == 20888091099097 then some 1864039 else none)) else (if p < 20997675418033 then (if p == 20896257143009 then some 926669 else none) else (if p == 20997675418033 then some 3059179 else none)))) else (if p < 22177072266893 then (if p < 22072876489673 then (if p < 21751807251637 then (if p == 21440307392807 then some 1564751 else none) else (if p == 21751807251637 then some 530353 else none)) else (if p < 22110428381147 then (if p == 22072876489673 then some 529979 else none) else (if p == 22110428381147 then some 2065727 else none))) else (if p < 22219102077371 then (if p < 22200154959089 then (if p == 22177072266893 then some 2451401 else none) else (if p == 22200154959089 then some 1647551 else none)) else (if p < 22305281574349 then (if p == 22219102077371 then some 453569 else none) else (if p == 22305281574349 then some 1149917 else none))))) else (if p < 24184746942781 then (if p < 23352133085363 then (if p < 23055380119543 then (if p < 22906558986877 then (if p == 22432077316081 then some 3284311 else none) else (if p == 22906558986877 then some 1223437 else none)) else (if p < 23351844890063 then (if p == 23055380119543 then some 2308213 else none) else (if p == 23351844890063 then some 208457 else none))) else (if p < 23674713407461 then (if p < 23353081160237 then (if p == 23352133085363 then some 565589 else none) else (if p == 23353081160237 then some 777677 else none)) else (if p < 23990331013511 then (if p == 23674713407461 then some 4465093 else none) else (if p == 23990331013511 then some 3068159 else none)))) else (if p < 25098117811211 then (if p < 24568087853017 then (if p < 24452393356967 then (if p == 24184746942781 then some 3127013 else none) else (if p == 24452393356967 then some 923183 else none)) else (if p < 24576689079463 then (if p == 24568087853017 then some 3573473 else none) else (if p == 24576689079463 then some 2803193 else none))) else (if p < 26601784016887 then (if p < 26157452361463 then (if p == 25098117811211 then some 1037767 else none) else (if p == 26157452361463 then some 2264719 else none)) else (if p < 27243819038407 then (if p == 26601784016887 then some 400601 else none) else (if p == 27243819038407 then some 211643 else none)))))))))) else (if p < 351914654751701 then (if p < 89461473455381 then (if p < 48210997329259 then (if p < 36145102580221 then (if p < 31248435438553 then (if p < 30705223575349 then (if p < 29863157939149 then (if p < 29016795899891 then (if p == 28813920589451 then some 248813 else none) else (if p < 29422075581653 then (if p == 29016795899891 then some 432227 else none) else (if p == 29422075581653 then some 4851971 else none))) else (if p < 30092192715251 then (if p < 30038840770529 then (if p == 29863157939149 then some 2842351 else none) else (if p == 30038840770529 then some 2331557 else none)) else (if p < 30093619298297 then (if p == 30092192715251 then some 541817 else none) else (if p == 30093619298297 then some 3585293 else none)))) else (if p < 31013067612139 then (if p < 30848342489891 then (if p < 30843968274407 then (if p == 30705223575349 then some 1981409 else none) else (if p == 30843968274407 then some 3953437 else none)) else (if p < 30972269095177 then (if p == 30848342489891 then some 329999 else none) else (if p == 30972269095177 then some 204623 else none))) else (if p < 31081280167111 then (if p < 31030092386291 then (if p == 31013067612139 then some 607861 else none) else (if p == 31030092386291 then some 1154119 else none)) else (if p < 31239349213459 then (if p == 31081280167111 then some 328511 else none) else (if p == 31239349213459 then some 1114213 else none))))) else (if p < 33362670960049 then (if p < 32287953780727 then (if p < 31626964446601 then (if p == 31248435438553 then some 1143893 else none) else (if p < 32077618739149 then (if p == 31626964446601 then some 1199309 else none) else (if p == 32077618739149 then some 2255023 else none))) else (if p < 32399602767601 then (if p < 32297907619819 then (if p == 32287953780727 then some 2853737 else none) else (if p == 32297907619819 then some 197003 else none)) else (if p < 32667823203689 then (if p == 32399602767601 then some 1496273 else none) else (if p == 32667823203689 then some 1886659 else none)))) else (if p < 34089151438891 then (if p < 34071809925367 then (if p < 33843070817341 then (if p == 33362670960049 then some 522383 else none) else (if p == 33843070817341 then some 243203 else none)) else (if p < 34084466197471 then (if p == 34071809925367 then some 1202779 else none) else (if p == 34084466197471 then some 1392271 else none))) else (if p < 36074429906917 then (if p < 36004558667743 then (if p == 34089151438891 then some 363947 else none) else (if p == 36004558667743 then some 4760759 else none)) else (if p < 36144021520381 then (if p == 36074429906917 then some 107357 else none) else (if p == 36144021520381 then some 359599 else none)))))) else (if p < 40672548876721 then (if p < 38626654744289 then (if p < 36861805969393 then (if p < 36283606892537 then (if p == 36145102580221 then some 3165971 else none) else (if p < 36438960491489 then (if p == 36283606892537 then some 1325083 else none) else (if p == 36438960491489 then some 3908767 else none))) else (if p < 38326293430253 then (if p < 37153809100897 then (if p == 36861805969393 then some 891481 else none) else (if p == 37153809100897 then some 271703 else none)) else (if p < 38490903641137 then (if p == 38326293430253 then some 3219311 else none) else (if p == 38490903641137 then some 536191 else none)))) else (if p < 39422971288289 then (if p < 38757734547017 then (if p < 38752966416407 then (if p == 38626654744289 then some 1487441 else none) else (if p == 38752966416407 then some 3472423 else none)) else (if p < 38932267892983 then (if p == 38757734547017 then some 59113 else none) else (if p == 38932267892983 then some 2889571 else none))) else (if p < 40127563727863 then (if p < 40050420244459 then (if p == 39422971288289 then some 4119329 else none) else (if p == 40050420244459 then some 3241523 else none)) else (if p < 40415959710739 then (if p == 40127563727863 then some 2459161 else none) else (if p == 40415959710739 then some 3321419 else none))))) else (if p < 41830196352019 then (if p < 41087363538629 then (if p < 41008347723097 then (if p < 40801660391417 then (if p == 40672548876721 then some 5724989 else none) else (if p == 40801660391417 then some 4175981 else none)) else (if p < 41059347924481 then (if p == 41008347723097 then some 632041 else none) else (if p == 41059347924481 then some 263443 else none))) else (if p < 41134181894153 then (if p < 41116362419149 then (if p == 41087363538629 then some 492523 else none) else (if p == 41116362419149 then some 86783 else none)) else (if p < 41217425408149 then (if p == 41134181894153 then some 4146379 else none) else (if p == 41217425408149 then some 60761 else none)))) else (if p < 44916281442301 then (if p < 43166526921977 then (if p < 42831325691897 then (if p == 41830196352019 then some 5721839 else none) else (if p == 42831325691897 then some 352853 else none)) else (if p < 43365132300263 then (if p == 43166526921977 then some 5915551 else none) else (if p == 43365132300263 then some 231559 else none))) else (if p < 46009751518109 then (if p < 45134756258353 then (if p == 44916281442301 then some 4201459 else none) else (if p == 45134756258353 then some 1897537 else none)) else (if p < 46595940809497 then (if p == 46009751518109 then some 510311 else none) else (if p == 46595940809497 then some 206407 else none))))))) else (if p < 65066960682953 then (if p < 53436259271047 then (if p < 51127290691571 then (if p < 49339634902979 then (if p < 48298778361811 then (if p == 48210997329259 then some 5119007 else none) else (if p < 48903436959737 then (if p == 48298778361811 then some 2319887 else none) else (if p == 48903436959737 then some 466483 else none))) else (if p < 50153654525419 then (if p < 49563577301461 then (if p == 49339634902979 then some 63599 else none) else (if p == 49563577301461 then some 489457 else none)) else (if p < 51100870626023 then (if p == 50153654525419 then some 2889457 else none) else (if p == 51100870626023 then some 1016423 else none)))) else (if p < 51708238406059 then (if p < 51676979396023 then (if p < 51607932519421 then (if p == 51127290691571 then some 447211 else none) else (if p == 51607932519421 then some 2023639 else none)) else (if p < 51701916835819 then (if p == 51676979396023 then some 1591237 else none) else (if p == 51701916835819 then some 6305737 else none))) else (if p < 52700957995001 then (if p < 52501580087287 then (if p == 51708238406059 then some 389663 else none) else (if p == 52501580087287 then some 182561 else none)) else (if p < 52881958812139 then (if p == 52700957995001 then some 269519 else none) else (if p == 52881958812139 then some 5326157 else none))))) else (if p < 58394375356397 then (if p < 56182038558727 then (if p < 54554567287237 then (if p < 54508817563591 then (if p == 53436259271047 then some 3377201 else none) else (if p == 54508817563591 then some 3286891 else none)) else (if p < 56071979794417 then (if p == 54554567287237 then some 592793 else none) else (if p == 56071979794417 then some 1954159 else none))) else (if p < 56671959417847 then (if p < 56452986944213 then (if p == 56182038558727 then some 6521759 else none) else (if p == 56452986944213 then some 79777 else none)) else (if p < 57627841178903 then (if p == 56671959417847 then some 3674291 else none) else (if p == 57627841178903 then some 703211 else none)))) else (if p < 62049886087271 then (if p < 59943066437537 then (if p < 59632534477921 then (if p == 58394375356397 then some 485689 else none) else (if p == 59632534477921 then some 435923 else none)) else (if p < 61366024477657 then (if p == 59943066437537 then some 1975021 else none) else (if p == 61366024477657 then some 5439461 else none))) else (if p < 63592105771751 then (if p < 62173946576881 then (if p == 62049886087271 then some 6559783 else none) else (if p == 62173946576881 then some 266671 else none)) else (if p < 63844656414689 then (if p == 63592105771751 then some 225383 else none) else (if p == 63844656414689 then some 3077579 else none)))))) else (if p < 78546361890791 then (if p < 68964544221739 then (if p < 65962392967829 then (if p < 65468110950349 then (if p == 65066960682953 then some 4197443 else none) else (if p < 65861970493379 then (if p == 65468110950349 then some 1379681 else none) else (if p == 65861970493379 then some 474583 else none))) else (if p < 67706929093873 then (if p < 66603407152819 then (if p == 65962392967829 then some 1553707 else none) else (if p == 66603407152819 then some 1126787 else none)) else (if p < 68895835728341 then (if p == 67706929093873 then some 656063 else none) else (if p == 68895835728341 then some 337903 else none)))) else (if p < 75074149048361 then (if p < 71679248240609 then (if p < 70767560704459 then (if p == 68964544221739 then some 1091521 else none) else (if p == 70767560704459 then some 331651 else none)) else (if p < 74362053984223 then (if p == 71679248240609 then some 976103 else none) else (if p == 74362053984223 then some 863833 else none))) else (if p < 75860997701851 then (if p < 75230218527019 then (if p == 75074149048361 then some 355721 else none) else (if p == 75230218527019 then some 1906187 else none)) else (if p < 76649418737651 then (if p == 75860997701851 then some 3405793 else none) else (if p == 76649418737651 then some 8613323 else none))))) else (if p < 82431393606349 then (if p < 78751898382323 then (if p < 78567611959891 then (if p < 78561733140419 then (if p == 78546361890791 then some 1374547 else none) else (if p == 78561733140419 then some 643243 else none)) else (if p < 78726624702689 then (if p == 78567611959891 then some 4737497 else none) else (if p == 78726624702689 then some 1440949 else none))) else (if p < 80920509982057 then (if p < 79817715321677 then (if p == 78751898382323 then some 618407 else none) else (if p == 79817715321677 then some 3843781 else none)) else (if p < 82408110135943 then (if p == 80920509982057 then some 656407 else none) else (if p == 82408110135943 then some 674647 else none)))) else (if p < 85011720174757 then (if p < 83050217839543 then (if p < 82722989126653 then (if p == 82431393606349 then some 148403 else none) else (if p == 82722989126653 then some 482117 else none)) else (if p < 84000306957937 then (if p == 83050217839543 then some 1786909 else none) else (if p == 84000306957937 then some 3129923 else none))) else (if p < 86457675448289 then (if p < 85314556501381 then (if p == 85011720174757 then some 2157229 else none) else (if p == 85314556501381 then some 383281 else none)) else (if p < 86574095563001 then (if p == 86457675448289 then some 1185017 else none) else (if p == 86574095563001 then some 1258373 else none)))))))) else (if p < 167578407024619 then (if p < 116604738207731 then (if p < 103445981557409 then (if p < 92358976690147 then (if p < 90679580829259 then (if p < 89657441533483 then (if p == 89461473455381 then some 2417203 else none) else (if p < 90298826763697 then (if p == 89657441533483 then some 3212233 else none) else (if p == 90298826763697 then some 2345261 else none))) else (if p < 91179083660507 then (if p < 91159908417493 then (if p == 90679580829259 then some 1571747 else none) else (if p == 91159908417493 then some 2193137 else none)) else (if p < 91877214779377 then (if p == 91179083660507 then some 134371 else none) else (if p == 91877214779377 then some 225109 else none)))) else (if p < 97136110980619 then (if p < 96123393755321 then (if p < 95771202420703 then (if p == 92358976690147 then some 706547 else none) else (if p == 95771202420703 then some 513697 else none)) else (if p < 96893597123489 then (if p == 96123393755321 then some 381343 else none) else (if p == 96893597123489 then some 3979523 else none))) else (if p < 99399031117891 then (if p < 99149722680551 then (if p == 97136110980619 then some 2141569 else none) else (if p == 99149722680551 then some 5068849 else none)) else (if p < 99729955271741 then (if p == 99399031117891 then some 5143711 else none) else (if p == 99729955271741 then some 2464963 else none))))) else (if p < 108829505224697 then (if p < 105651042161323 then (if p < 104954876735461 then (if p < 104714896244303 then (if p == 103445981557409 then some 731057 else none) else (if p == 104714896244303 then some 356113 else none)) else (if p < 105342125905859 then (if p == 104954876735461 then some 1111967 else none) else (if p == 105342125905859 then some 578857 else none))) else (if p < 107742602723291 then (if p < 106207665645989 then (if p == 105651042161323 then some 5313751 else none) else (if p == 106207665645989 then some 1367581 else none)) else (if p < 107912663874023 then (if p == 107742602723291 then some 5089751 else none) else (if p == 107912663874023 then some 8750713 else none)))) else (if p < 114920381546441 then (if p < 112029874863329 then (if p < 110035946132947 then (if p == 108829505224697 then some 729187 else none) else (if p == 110035946132947 then some 1979683 else none)) else (if p < 112150185980893 then (if p == 112029874863329 then some 1444823 else none) else (if p == 112150185980893 then some 328591 else none))) else (if p < 116099408461787 then (if p < 115021894442633 then (if p == 114920381546441 then some 4252777 else none) else (if p == 115021894442633 then some 1556773 else none)) else (if p < 116603848472051 then (if p == 116099408461787 then some 317731 else none) else (if p == 116603848472051 then some 6253063 else none)))))) else (if p < 142730545070059 then (if p < 134890829842529 then (if p < 117804261812921 then (if p < 116796581004281 then (if p == 116604738207731 then some 1746109 else none) else (if p < 117124773154801 then (if p == 116796581004281 then some 3692431 else none) else (if p == 117124773154801 then some 2802979 else none))) else (if p < 126917847605233 then (if p < 121101968451809 then (if p == 117804261812921 then some 170123 else none) else (if p == 121101968451809 then some 9660019 else none)) else (if p < 130893620305379 then (if p == 126917847605233 then some 564937 else none) else (if p == 130893620305379 then some 11416037 else none)))) else (if p < 140135607041993 then (if p < 138039911218127 then (if p < 135298751133937 then (if p == 134890829842529 then some 161167 else none) else (if p == 135298751133937 then some 2882731 else none)) else (if p < 139659366088661 then (if p == 138039911218127 then some 182773 else none) else (if p == 139659366088661 then some 1220783 else none))) else (if p < 141533565460459 then (if p < 141269523340273 then (if p == 140135607041993 then some 1638653 else none) else (if p == 141269523340273 then some 190207 else none)) else (if p < 142093802560321 then (if p == 141533565460459 then some 2644981 else none) else (if p == 142093802560321 then some 8172539 else none))))) else (if p < 154797988737767 then (if p < 148628623155697 then (if p < 147358000857073 then (if p < 143975096177657 then (if p == 142730545070059 then some 578077 else none) else (if p == 143975096177657 then some 1816849 else none)) else (if p < 148615324999693 then (if p == 147358000857073 then some 3232321 else none) else (if p == 148615324999693 then some 1444463 else none))) else (if p < 153805213061767 then (if p < 150477241047019 then (if p == 148628623155697 then some 2798143 else none) else (if p == 150477241047019 then some 922331 else none)) else (if p < 154452447980659 then (if p == 153805213061767 then some 276593 else none) else (if p == 154452447980659 then some 3992453 else none)))) else (if p < 158268477001703 then (if p < 155527093076743 then (if p < 155402401251313 then (if p == 154797988737767 then some 96329 else none) else (if p == 155402401251313 then some 11651767 else none)) else (if p < 156613173701333 then (if p == 155527093076743 then some 10920499 else none) else (if p == 156613173701333 then some 376199 else none))) else (if p < 163158491475041 then (if p < 161468215459819 then (if p == 158268477001703 then some 8086769 else none) else (if p == 161468215459819 then some 2657327 else none)) else (if p < 163971220897777 then (if p == 163158491475041 then some 11267717 else none) else (if p == 163971220897777 then some 3374333 else none))))))) else (if p < 240002772175339 then (if p < 196128181933219 then (if p < 176807195029477 then (if p < 168534084845417 then (if p < 167654095421419 then (if p == 167578407024619 then some 5616217 else none) else (if p < 167697821132581 then (if p == 167654095421419 then some 7604327 else none) else (if p == 167697821132581 then some 2328941 else none))) else (if p < 171879226718803 then (if p < 170629158928357 then (if p == 168534084845417 then some 238423 else none) else (if p == 170629158928357 then some 418349 else none)) else (if p < 172549889022659 then (if p == 171879226718803 then some 983519 else none) else (if p == 172549889022659 then some 1955033 else none)))) else (if p < 191107355320457 then (if p < 180079786717409 then (if p < 179664067077281 then (if p == 176807195029477 then some 423509 else none) else (if p == 179664067077281 then some 8665967 else none)) else (if p < 188912693673941 then (if p == 180079786717409 then some 284191 else none) else (if p == 188912693673941 then some 729913 else none))) else (if p < 193514046398461 then (if p < 193513665593341 then (if p == 191107355320457 then some 1263607 else none) else (if p == 193513665593341 then some 302399 else none)) else (if p < 194647917854659 then (if p == 193514046398461 then some 1356269 else none) else (if p == 194647917854659 then some 1246303 else none))))) else (if p < 217574038290407 then (if p < 206397318317023 then (if p < 202315975290859 then (if p < 201184914505703 then (if p == 196128181933219 then some 9898853 else none) else (if p == 201184914505703 then some 12776143 else none)) else (if p < 205986366830059 then (if p == 202315975290859 then some 144731 else none) else (if p == 205986366830059 then some 1176797 else none))) else (if p < 212610467381791 then (if p < 206444897488883 then (if p == 206397318317023 then some 11605207 else none) else (if p == 206444897488883 then some 1775783 else none)) else (if p < 216568006019303 then (if p == 212610467381791 then some 12719807 else none) else (if p == 216568006019303 then some 620507 else none)))) else (if p < 233294033268047 then (if p < 230271881512691 then (if p < 223544018120701 then (if p == 217574038290407 then some 341041 else none) else (if p == 223544018120701 then some 1749119 else none)) else (if p < 231583041519607 then (if p == 230271881512691 then some 567263 else none) else (if p == 231583041519607 then some 6361193 else none))) else (if p < 235312515971321 then (if p < 233577488842727 then (if p == 233294033268047 then some 759973 else none) else (if p == 233577488842727 then some 6277043 else none)) else (if p < 236901495721393 then (if p == 235312515971321 then some 142673 else none) else (if p == 236901495721393 then some 481963 else none)))))) else (if p < 290167987568609 then (if p < 270362611073617 then (if p < 248287516950491 then (if p < 244885963747913 then (if p == 240002772175339 then some 811147 else none) else (if p < 247183640196071 then (if p == 244885963747913 then some 1521853 else none) else (if p == 247183640196071 then some 9285613 else none))) else (if p < 258410515812313 then (if p < 255635950571489 then (if p == 248287516950491 then some 442843 else none) else (if p == 255635950571489 then some 1370027 else none)) else (if p < 264535863656423 then (if p == 258410515812313 then some 4305703 else none) else (if p == 264535863656423 then some 6658541 else none)))) else (if p < 272172412884301 then (if p < 271254815440853 then (if p < 270480380526583 then (if p == 270362611073617 then some 11821561 else none) else (if p == 270480380526583 then some 2039339 else none)) else (if p < 272095515275459 then (if p == 271254815440853 then some 3122143 else none) else (if p == 272095515275459 then some 3510623 else none))) else (if p < 279273747840991 then (if p < 279241462644733 then (if p == 272172412884301 then some 221261 else none) else (if p == 279241462644733 then some 15040651 else none)) else (if p < 288003326610407 then (if p == 279273747840991 then some 5149013 else none) else (if p == 288003326610407 then some 1472249 else none))))) else (if p < 315007678021583 then (if p < 303473962936289 then (if p < 290270232966137 then (if p < 290217910861811 then (if p == 290167987568609 then some 11985917 else none) else (if p == 290217910861811 then some 375373 else none)) else (if p < 300988930709729 then (if p == 290270232966137 then some 10810561 else none) else (if p == 300988930709729 then some 5092229 else none))) else (if p < 313525151244667 then (if p < 310912537870327 then (if p == 303473962936289 then some 198833 else none) else (if p == 310912537870327 then some 3927059 else none)) else (if p < 313939152471611 then (if p == 313525151244667 then some 13147793 else none) else (if p == 313939152471611 then some 6208099 else none)))) else (if p < 332173307539453 then (if p < 321056782942201 then (if p < 318121430505427 then (if p == 315007678021583 then some 14168983 else none) else (if p == 318121430505427 then some 633271 else none)) else (if p < 328499365134287 then (if p == 321056782942201 then some 12596671 else none) else (if p == 328499365134287 then some 2007617 else none))) else (if p < 340393774284649 then (if p < 334210413884713 then (if p == 332173307539453 then some 15982133 else none) else (if p == 334210413884713 then some 1887409 else none)) else (if p < 344118148458859 then (if p == 340393774284649 then some 13473221 else none) else (if p == 344118148458859 then some 558253 else none))))))))) else (if p < 3947786333392877 then (if p < 1080341694659531 then (if p < 604655832481549 then (if p < 483613312614349 then (if p < 421372798959601 then (if p < 369292643356657 then (if p < 361440215203819 then (if p == 351914654751701 then some 5943701 else none) else (if p < 366546794041301 then (if p == 361440215203819 then some 464447 else none) else (if p == 366546794041301 then some 278437 else none))) else (if p < 395844201152497 then (if p < 383448774605593 then (if p == 369292643356657 then some 753979 else none) else (if p == 383448774605593 then some 2465621 else none)) else (if p < 402421255766003 then (if p == 395844201152497 then some 10794691 else none) else (if p == 402421255766003 then some 15010069 else none)))) else (if p < 441373083019261 then (if p < 427547444397523 then (if p < 424638612989419 then (if p == 421372798959601 then some 1058723 else none) else (if p == 424638612989419 then some 341983 else none)) else (if p < 427550706761683 then (if p == 427547444397523 then some 3683821 else none) else (if p == 427550706761683 then some 4472443 else none))) else (if p < 451638010742887 then (if p < 447617874001889 then (if p == 441373083019261 then some 6222533 else none) else (if p == 447617874001889 then some 235199 else none)) else (if p < 463823841951731 then (if p == 451638010742887 then some 9279661 else none) else (if p == 463823841951731 then some 219251 else none))))) else (if p < 517569214249957 then (if p < 488731520042737 then (if p < 484402350013409 then (if p < 484354961117177 then (if p == 483613312614349 then some 167197 else none) else (if p == 484354961117177 then some 9319567 else none)) else (if p < 488407546789843 then (if p == 484402350013409 then some 1959821 else none) else (if p == 488407546789843 then some 135571 else none))) else (if p < 496726357861831 then (if p < 493697815805933 then (if p == 488731520042737 then some 3422987 else none) else (if p == 493697815805933 then some 547999 else none)) else (if p < 504624861398233 then (if p == 496726357861831 then some 732601 else none) else (if p == 504624861398233 then some 981133 else none)))) else (if p < 561721734332401 then (if p < 527654172591859 then (if p < 522302377623497 then (if p == 517569214249957 then some 8723551 else none) else (if p == 522302377623497 then some 1241249 else none)) else (if p < 545143018758241 then (if p == 527654172591859 then some 1297399 else none) else (if p == 545143018758241 then some 1969241 else none))) else (if p < 576769548981629 then (if p < 566204424931819 then (if p == 561721734332401 then some 2531549 else none) else (if p == 566204424931819 then some 1862023 else none)) else (if p < 581463477059527 then (if p == 576769548981629 then some 2045819 else none) else (if p == 581463477059527 then some 11797607 else none)))))) else (if p < 849263808190019 then (if p < 730574762043397 then (if p < 685605024893149 then (if p < 604730205798349 then (if p == 604655832481549 then some 5034607 else none) else (if p < 620047639659911 then (if p == 604730205798349 then some 1879357 else none) else (if p == 620047639659911 then some 890287 else none))) else (if p < 702609047388139 then (if p < 700832511688691 then (if p == 685605024893149 then some 4596901 else none) else (if p == 700832511688691 then some 297467 else none)) else (if p < 706453400386241 then (if p == 702609047388139 then some 110479 else none) else (if p == 706453400386241 then some 205963 else none)))) else (if p < 790668455796691 then (if p < 774054662373367 then (if p < 765127336050661 then (if p == 730574762043397 then some 19665337 else none) else (if p == 765127336050661 then some 14891977 else none)) else (if p < 790128014709497 then (if p == 774054662373367 then some 6233333 else none) else (if p == 790128014709497 then some 16852013 else none))) else (if p < 802641936384019 then (if p < 799961139970033 then (if p == 790668455796691 then some 4808827 else none) else (if p == 799961139970033 then some 340477 else none)) else (if p < 844263869841383 then (if p == 802641936384019 then some 1893173 else none) else (if p == 844263869841383 then some 899179 else none))))) else (if p < 985498096914413 then (if p < 927647683903463 then (if p < 870295323180281 then (if p < 852641512685531 then (if p == 849263808190019 then some 773249 else none) else (if p == 852641512685531 then some 103583 else none)) else (if p < 878949520693477 then (if p == 870295323180281 then some 1816147 else none) else (if p == 878949520693477 then some 362599 else none))) else (if p < 954120551646961 then (if p < 937056997359601 then (if p == 927647683903463 then some 711209 else none) else (if p == 937056997359601 then some 383113 else none)) else (if p < 983858757500921 then (if p == 954120551646961 then some 4115297 else none) else (if p == 983858757500921 then some 9636733 else none)))) else (if p < 1027944737743067 then (if p < 1014172523877089 then (if p < 1003991555109089 then (if p == 985498096914413 then some 3658801 else none) else (if p == 1003991555109089 then some 2686949 else none)) else (if p < 1019593572800597 then (if p == 1014172523877089 then some 15139301 else none) else (if p == 1019593572800597 then some 766079 else none))) else (if p < 1034057049702349 then (if p < 1031868744993259 then (if p == 1027944737743067 then some 209179 else none) else (if p == 1031868744993259 then some 2652439 else none)) else (if p < 1065497648481011 then (if p == 1034057049702349 then some 2390699 else none) else (if p == 1065497648481011 then some 12085531 else none))))))) else (if p < 2295670434168817 then (if p < 1638291585498103 then (if p < 1199792468147149 then (if p < 1090711101374431 then (if p < 1083341952819937 then (if p == 1080341694659531 then some 8841331 else none) else (if p < 1090101422706631 then (if p == 1083341952819937 then some 14753929 else none) else (if p == 1090101422706631 then some 7439917 else none))) else (if p < 1177158294535889 then (if p < 1159559604879329 then (if p == 1090711101374431 then some 29647679 else none) else (if p == 1159559604879329 then some 2917667 else none)) else (if p < 1189029292356821 then (if p == 1177158294535889 then some 535943 else none) else (if p == 1189029292356821 then some 382061 else none)))) else (if p < 1396207310602219 then (if p < 1266378086535161 then (if p < 1209241295257549 then (if p == 1199792468147149 then some 1351913 else none) else (if p == 1209241295257549 then some 2150801 else none)) else (if p < 1324004438513143 then (if p == 1266378086535161 then some 1437097 else none) else (if p == 1324004438513143 then some 1439699 else none))) else (if p < 1563356551163149 then (if p < 1489197266095067 then (if p == 1396207310602219 then some 1689049 else none) else (if p == 1489197266095067 then some 3137461 else none)) else (if p < 1599025147600327 then (if p == 1563356551163149 then some 13513631 else none) else (if p == 1599025147600327 then some 21544867 else none))))) else (if p < 1908744669568981 then (if p < 1775829414135019 then (if p < 1682390228402167 then (if p < 1651466196484063 then (if p == 1638291585498103 then some 966913 else none) else (if p == 1651466196484063 then some 13226729 else none)) else (if p < 1741272083586803 then (if p == 1682390228402167 then some 6832003 else none) else (if p == 1741272083586803 then some 4751269 else none))) else (if p < 1820129991893971 then (if p < 1808223255639793 then (if p == 1775829414135019 then some 13882651 else none) else (if p == 1808223255639793 then some 4925663 else none)) else (if p < 1883473628540263 then (if p == 1820129991893971 then some 1551773 else none) else (if p == 1883473628540263 then some 22019603 else none)))) else (if p < 2105564767191019 then (if p < 2007983110218179 then (if p < 1970069286900721 then (if p == 1908744669568981 then some 211811 else none) else (if p == 1970069286900721 then some 941557 else none)) else (if p < 2038479005343707 then (if p == 2007983110218179 then some 8799509 else none) else (if p == 2038479005343707 then some 274697 else none))) else (if p < 2162900889232327 then (if p < 2151481551622873 then (if p == 2105564767191019 then some 12425729 else none) else (if p == 2151481551622873 then some 952279 else none)) else (if p < 2251517285914783 then (if p == 2162900889232327 then some 42321137 else none) else (if p == 2251517285914783 then some 565937 else none)))))) else (if p < 3310011096282859 then (if p < 2631857555595251 then (if p < 2437067522965477 then (if p < 2300160642122743 then (if p == 2295670434168817 then some 2716289 else none) else (if p < 2317393809891779 then (if p == 2300160642122743 then some 708527 else none) else (if p == 2317393809891779 then some 253367 else none))) else (if p < 2612432096695241 then (if p < 2476780244041847 then (if p == 2437067522965477 then some 9247157 else none) else (if p == 2476780244041847 then some 19117009 else none)) else (if p < 2631696957412583 then (if p == 2612432096695241 then some 3481741 else none) else (if p == 2631696957412583 then some 1672967 else none)))) else (if p < 2923902133512233 then (if p < 2717660907313103 then (if p < 2648700584691737 then (if p == 2631857555595251 then some 10283851 else none) else (if p == 2648700584691737 then some 964967 else none)) else (if p < 2841847420420087 then (if p == 2717660907313103 then some 5622497 else none) else (if p == 2841847420420087 then some 48139501 else none))) else (if p < 3075405651506017 then (if p < 2932374349599701 then (if p == 2923902133512233 then some 880021 else none) else (if p == 2932374349599701 then some 978217 else none)) else (if p < 3099878283804647 then (if p == 3075405651506017 then some 610193 else none) else (if p == 3099878283804647 then some 41154067 else none))))) else (if p < 3543904203833317 then (if p < 3396868830597089 then (if p < 3351284970971087 then (if p < 3315448462393337 then (if p == 3310011096282859 then some 6794213 else none) else (if p == 3315448462393337 then some 21824021 else none)) else (if p < 3378976395089843 then (if p == 3351284970971087 then some 300191 else none) else (if p == 3378976395089843 then some 822329 else none))) else (if p < 3428404885585859 then (if p < 3405028354157011 then (if p == 3396868830597089 then some 4185971 else none) else (if p == 3405028354157011 then some 418667 else none)) else (if p < 3480835873228849 then (if p == 3428404885585859 then some 2041469 else none) else (if p == 3480835873228849 then some 58695253 else none)))) else (if p < 3729667189776823 then (if p < 3694504561278967 then (if p < 3656975606874103 then (if p == 3543904203833317 then some 886429 else none) else (if p == 3656975606874103 then some 193013 else none)) else (if p < 3701616637293511 then (if p == 3694504561278967 then some 1473533 else none) else (if p == 3701616637293511 then some 3030359 else none))) else (if p < 3852633515852201 then (if p < 3816070952615473 then (if p == 3729667189776823 then some 49969657 else none) else (if p == 3816070952615473 then some 17463961 else none)) else (if p < 3920131926145837 then (if p == 3852633515852201 then some 5229649 else none) else (if p == 3920131926145837 then some 1309013 else none)))))))) else (if p < 25750244444602343 then (if p < 7321115522694661 then (if p < 5139127070616793 then (if p < 4494255120701419 then (if p < 4166853515903257 then (if p < 4056690093527009 then (if p == 3947786333392877 then some 1898201 else none) else (if p < 4076674694282471 then (if p == 4056690093527009 then some 51968603 else none) else (if p == 4076674694282471 then some 7409827 else none))) else (if p < 4421686011101141 then (if p < 4284984046131541 then (if p == 4166853515903257 then some 2189461 else none) else (if p == 4284984046131541 then some 9577871 else none)) else (if p < 4437633525778771 then (if p == 4421686011101141 then some 17863093 else none) else (if p == 4437633525778771 then some 1016419 else none)))) else (if p < 4686668313395149 then (if p < 4641575056961503 then (if p < 4605469675472021 then (if p == 4494255120701419 then some 4664279 else none) else (if p == 4605469675472021 then some 8814679 else none)) else (if p < 4649444284280813 then (if p == 4641575056961503 then some 34728961 else none) else (if p == 4649444284280813 then some 2184323 else none))) else (if p < 5042765370203149 then (if p < 4843526515261409 then (if p == 4686668313395149 then some 65707 else none) else (if p == 4843526515261409 then some 14311511 else none)) else (if p < 5065512346140647 then (if p == 5042765370203149 then some 287003 else none) else (if p == 5065512346140647 then some 38601601 else none))))) else (if p < 6517559158067149 then (if p < 5647500383311277 then (if p < 5451505366589419 then (if p < 5369695920492139 then (if p == 5139127070616793 then some 440501 else none) else (if p == 5369695920492139 then some 34099831 else none)) else (if p < 5621101130219459 then (if p == 5451505366589419 then some 59584061 else none) else (if p == 5621101130219459 then some 1570781 else none))) else (if p < 5985203255722219 then (if p < 5949812137172947 then (if p == 5647500383311277 then some 4262161 else none) else (if p == 5949812137172947 then some 3293299 else none)) else (if p < 6199259045707751 then (if p == 5985203255722219 then some 649777 else none) else (if p == 6199259045707751 then some 79997 else none)))) else (if p < 6858838584903911 then (if p < 6754568364827897 then (if p < 6609203907251149 then (if p == 6517559158067149 then some 37763567 else none) else (if p == 6609203907251149 then some 40550203 else none)) else (if p < 6815200391987149 then (if p == 6754568364827897 then some 30868183 else none) else (if p == 6815200391987149 then some 26211901 else none))) else (if p < 7237166632884623 then (if p < 7189493110377463 then (if p == 6858838584903911 then some 2095391 else none) else (if p == 7189493110377463 then some 226129 else none)) else (if p < 7247932466200567 then (if p == 7237166632884623 then some 8541277 else none) else (if p == 7247932466200567 then some 3901981 else none)))))) else (if p < 16354589796923459 then (if p < 10871888325967883 then (if p < 8054543880738209 then (if p < 7879796002935793 then (if p == 7321115522694661 then some 11665691 else none) else (if p < 8033460443433541 then (if p == 7879796002935793 then some 7201153 else none) else (if p == 8033460443433541 then some 61172233 else none))) else (if p < 10288257877355867 then (if p < 9007128387715063 then (if p == 8054543880738209 then some 87024403 else none) else (if p == 9007128387715063 then some 24700649 else none)) else (if p < 10495485508845511 then (if p == 10288257877355867 then some 93352003 else none) else (if p == 10495485508845511 then some 843811 else none)))) else (if p < 14381886431297533 then (if p < 13083671837538767 then (if p < 11276361433033493 then (if p == 10871888325967883 then some 5972653 else none) else (if p == 11276361433033493 then some 1912903 else none)) else (if p < 13509046538747897 then (if p == 13083671837538767 then some 23024201 else none) else (if p == 13509046538747897 then some 9259571 else none))) else (if p < 15762444614081521 then (if p < 15407210017737221 then (if p == 14381886431297533 then some 116461717 else none) else (if p == 15407210017737221 then some 41007793 else none)) else (if p < 15892203508150427 then (if p == 15762444614081521 then some 10256089 else none) else (if p == 15892203508150427 then some 2035843 else none))))) else (if p < 19624998627441197 then (if p < 17451377689100191 then (if p < 16885705872691819 then (if p < 16456390230933467 then (if p == 16354589796923459 then some 184369 else none) else (if p == 16456390230933467 then some 17379827 else none)) else (if p < 17337099338615753 then (if p == 16885705872691819 then some 14008699 else none) else (if p == 17337099338615753 then some 8878049 else none))) else (if p < 18012057232801783 then (if p < 17655883108188139 then (if p == 17451377689100191 then some 10414981 else none) else (if p == 17655883108188139 then some 13866421 else none)) else (if p < 18420073502885623 then (if p == 18012057232801783 then some 25019681 else none) else (if p == 18420073502885623 then some 11732351 else none)))) else (if p < 22904933216944001 then (if p < 22604447224121843 then (if p < 22378003138660943 then (if p == 19624998627441197 then some 3066293 else none) else (if p == 22378003138660943 then some 4445849 else none)) else (if p < 22733730983116939 then (if p == 22604447224121843 then some 4187471 else none) else (if p == 22733730983116939 then some 142711859 else none))) else (if p < 23310419936105149 then (if p < 23109394159629671 then (if p == 22904933216944001 then some 16016999 else none) else (if p == 23109394159629671 then some 7839589 else none)) else (if p < 23995644322512763 then (if p == 23310419936105149 then some 473287 else none) else (if p == 23995644322512763 then some 74619197 else none))))))) else (if p < 129413121997799417 then (if p < 52325211441538621 then (if p < 38051609140887593 then (if p < 28384574675353549 then (if p < 26177172834091001 then (if p == 25750244444602343 then some 446087 else none) else (if p < 27628737186611149 then (if p == 26177172834091001 then some 4921043 else none) else (if p == 27628737186611149 then some 7691639 else none))) else (if p < 29553850278052021 then (if p < 29519726004638557 then (if p == 28384574675353549 then some 2764369 else none) else (if p == 29519726004638557 then some 13341967 else none)) else (if p < 33628531648803011 then (if p == 29553850278052021 then some 4926973 else none) else (if p == 33628531648803011 then some 5561719 else none)))) else (if p < 43144214929856353 then (if p < 39318885562569203 then (if p < 38526776204331809 then (if p == 38051609140887593 then some 51054329 else none) else (if p == 38526776204331809 then some 72924569 else none)) else (if p < 39715438081032929 then (if p == 39318885562569203 then some 165203417 else none) else (if p == 39715438081032929 then some 155271491 else none))) else (if p < 43859964397759717 then (if p < 43145659293892601 then (if p == 43144214929856353 then some 19759459 else none) else (if p == 43145659293892601 then some 77541377 else none)) else (if p < 47391210948202361 then (if p == 43859964397759717 then some 728269 else none) else (if p == 47391210948202361 then some 2567351 else none))))) else (if p < 71986656766324361 then (if p < 63544700929652687 then (if p < 54570734114240243 then (if p < 52354034920995887 then (if p == 52325211441538621 then some 266417 else none) else (if p == 52354034920995887 then some 283637 else none)) else (if p < 56505938433019987 then (if p == 54570734114240243 then some 1570073 else none) else (if p == 56505938433019987 then some 5846957 else none))) else (if p < 64718488926093293 then (if p < 63665856466613617 then (if p == 63544700929652687 then some 1089713 else none) else (if p == 63665856466613617 then some 5635711 else none)) else (if p < 71952847138717693 then (if p == 64718488926093293 then some 3545239 else none) else (if p == 71952847138717693 then some 24856049 else none)))) else (if p < 119063419885615067 then (if p < 94185196767174349 then (if p < 74297299223707603 then (if p == 71986656766324361 then some 7476043 else none) else (if p == 74297299223707603 then some 2711783 else none)) else (if p < 104708691336364007 then (if p == 94185196767174349 then some 153949109 else none) else (if p == 104708691336364007 then some 2051111 else none))) else (if p < 127124150067785357 then (if p < 125678054323704793 then (if p == 119063419885615067 then some 1597451 else none) else (if p == 125678054323704793 then some 107765563 else none)) else (if p < 127331848224329713 then (if p == 127124150067785357 then some 10853809 else none) else (if p == 127331848224329713 then some 1323199 else none)))))) else (if p < 345615016608894937 then (if p < 167565571863347149 then (if p < 139611588448485343 then (if p < 132095326960967659 then (if p == 129413121997799417 then some 3255559 else none) else (if p < 136426835285600609 then (if p == 132095326960967659 then some 14554049 else none) else (if p == 136426835285600609 then some 12311419 else none))) else (if p < 158514392353161191 then (if p < 154107255812259809 then (if p == 139611588448485343 then some 212461867 else none) else (if p == 154107255812259809 then some 522259 else none)) else (if p < 160862948988813263 then (if p == 158514392353161191 then some 11114087 else none) else (if p == 160862948988813263 then some 818689 else none)))) else (if p < 268373205698657977 then (if p < 216144538586579111 then (if p < 184964244070875121 then (if p == 167565571863347149 then some 1565287 else none) else (if p == 184964244070875121 then some 2349163 else none)) else (if p < 231633473583172553 then (if p == 216144538586579111 then some 203122327 else none) else (if p == 231633473583172553 then some 5051087 else none))) else (if p < 323197044938244083 then (if p < 316970719112724647 then (if p == 268373205698657977 then some 10476497 else none) else (if p == 316970719112724647 then some 111954749 else none)) else (if p < 328812309464243923 then (if p == 323197044938244083 then some 442207967 else none) else (if p == 328812309464243923 then some 3260599 else none))))) else (if p < 1091069592044556281 then (if p < 647879910896919257 then (if p < 554698758447268133 then (if p < 491137128865271753 then (if p == 345615016608894937 then some 8256491 else none) else (if p == 491137128865271753 then some 208631 else none)) else (if p < 634046900732952527 then (if p == 554698758447268133 then some 75432113 else none) else (if p == 634046900732952527 then some 18846329 else none))) else (if p < 810515991531356129 then (if p < 776478731986796507 then (if p == 647879910896919257 then some 113769683 else none) else (if p == 776478731986796507 then some 16361053 else none)) else (if p < 951079650749054951 then (if p == 810515991531356129 then some 217207 else none) else (if p == 951079650749054951 then some 1303961 else none)))) else (if p < 5424005201680662503 then (if p < 1808001733893554167 then (if p < 1374009023994191077 then (if p == 1091069592044556281 then some 1512943 else none) else (if p == 1374009023994191077 then some 2355079 else none)) else (if p < 2545829048103964657 then (if p == 1808001733893554167 then some 105488479 else none) else (if p == 2545829048103964657 then some 473021 else none))) else (if p < 6849347464591048661 then (if p < 6197028658439520217 then (if p == 5424005201680662503 then some 34977289 else none) else (if p == 6197028658439520217 then some 33203627 else none)) else (if p < 12204011703781490633 then (if p == 6849347464591048661 then some 12537719 else none) else (if p == 12204011703781490633 then some 189463 else none)))))))))))

def findHint (p : Nat) := baseHint p

def frequencies : ℕ → ℕ
  | 0 => 0x10007af3d31e68f1277b3b99d84e9e71d38bdc2ee0e70037c1bbcdc66bbb58dab0d4a69b3469a04ce864a31d98c4c5b622b0f184cc0a5d62e7970cb705af2d11668b12565ab1156cab154aa9dd49aa3b4e9a72137a9a74c4a5e52ca94f48123dd1d28e046722f114c890416207900c7f03ec1ef0f387843a59d08e6471e37b1b80da46c032818f8c5461d2ff97bcbaa5bb2bd15a8ab45512a5151ca665152511284916480233112885c4141ce8e346f63781b00d5468232f1560a484dc26112188543ea1cb0a204882240f80730338158088043821810a084041820810208003f81f80fa07c03d81e80f207803b81d80ea07403981c80e207003781b80da06c03581a80d206803381980ca06403181880c206002f81780ba05c02d81680b205802b81580aa05402981480a2050027813809a04c0258128092048023811808a044021810808204001f80f807a03c01d80e807203801b80d806a03401980c806203001680b005602a01480a004e026011808804202000f807803a01c00d806803201800b805802a014007803801a00c0058028012008003801800a0040018008002000
  | 1 => 0x10007cdbe35efaf707afbd39e72f2076f3b49d8aeb9754ba69d10e7871db8c9c4ae1a704b7edbcedd36c63611aead696ab3515a60d196683311970cad64eb23d8f8c65610b061816c005f8af8979ebbb5be2dcd6cab5a5a4ace964ab13568ab19572aac550aa454f6a66514288942aa0d4fe27b93b49c64c425f92e09644aa251d26a92146b23211728ad44e22410f0865413a07101a8013f89f8cfa27bc3bd9dc8ec875a3a59ce8e5271536b1b30d7c6ad34f1a3ccf466630397e0bcc5d52de96a0b1c57328593f09d24d826092a891846a234119c8cc465232118c8c4461230117c8bc45d22e116c8b445922c115c8ac45522a114c8a4451228113c89c44d226112c894449224111c88c445222110c88444122010fc87c43d21e10ec87443921b90d886a43421990c886243021790b885a42c21590a8852428213909884a424211908884242020f107483841b20d106483041720b1054828413209104482040f207103481840b2051024810407202100c8023ff1fe8fec7f23f71f88fb47d23e41ee0f5879a3c11d70e7c71a37a1af0cf86282e615909e44701eb0c4844c124000
  | 2 => 0x10007d2be69f14f7e7b4bd5de84f2c772bb71d9eec475a3aa5d30e86725b90dc74e31710b83dbf4de86d7b695b32d8e6bd35a5aa0d3967cb3b99c2cd8665b2ed950c9562db14988cc3b616b079810bf45df2ed9750b9e5c82e0d6deb5b5942c81628b0b57eabb95b4ac7547aa154f8a7052fa94947ca284f8a7a13b69d34e2a6dd34498b4a6a51126e92a48d24311f08e54532279122884439a1850988343fc9fc4fd07dd3e71f08f5e79e3b31d74ea474639c1ca4e286fe35b9aacd3a69133e199cc9c6362ee1734b745a92c915e0ab253a29b94d8a6a53429994c8a6253029794b8a5a52c29594a8a525282939498a4a5242919488a4252028f9478a3a51c28d9468a3251828b9458a2a5142899448a225102879438a1a50c2859428a125082831414a085032811404a004ff27f13f49f84fb27d13e49f04f727b13d49e84f327913c49e04ef27613ac9d44e9274139c9cc4e527113849c04df26f13749b84db26c135c9ac4d526a134c9a44d126713349984ca26493189844be25b92c89584a524f125891247b235115487e4272040f947783881a60c105662530ed0540166000
  | _ => 0x10007ed3f05f54f917bd3d99ea2f3c7933c4de00eec76bbb11d64e9e74539d5cc4e4e71d389dc28e006f63761b86db06cf3629aeed626a6b4e9a4cd1167eb3ad9b0cc4657b271910c7462fb131870c24607afed7cebd35dfaeb1732b875ba2d8169cb395932c495faae35662ae1544a8c53b298949ca3b513a84d3fe9ea4eba71136499e4c5a5dd2c695149e24992228fc473a34517c8ab44c22110de858421a0bd0388083f89f78f947b43cf9e28eee7643a79cf0e5071437f9bacdac6c13561a5cd0666f32d191cc6461b30217c0bb05ba2db16ccb605ae2d616a8b4e5a42d0967cb3859a2cc1654b2458f2c69628b0e5852c19600afc57c2bc95d8ae65712b715acad05642b01574ab45572aa1544a9a54a2a3150ca7e53c29c14d4a6452d2951498a4451e28c9454a2250e2851418a044fe27d13d49e24ec27213809b24d226693209844bb25b12c495a4a724f126092448c24291f88f0471235118c8ba456227912087e438217109883c4152040ff47e63e81ef0f5078e3ba1d58e7471e3811b80d8069833b1930c485f82e51658ac452427212588843dc1ae0a98378002000

def freq (tab i : ℕ) := (tab >>> (13*i))%8192
def locate (tab k : ℕ) : ℕ → ℕ → ℕ
  | 0,b => b
  | n+1,b => let v := b+2^n; locate tab k n (if freq tab v ≤ k then v else b)
def bytes : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_,out => out
  | n+1,x,a,i,out =>
    let k := x%4096
    let t := frequencies a
    let b := locate t k 8 0
    let c := freq t b
    let f := freq t (b+1)-c
    bytes n (x/4096*f+k-c) (if b==0 then 0 else if b<8 then 1 else if b<128 then 2 else 3) (i+8) (out+(b <<< i))

def seedCells (w : Nat) : Nat → Nat → Nat → List Nat → Nat × List Nat
  | 0,_,src,acc => (src,acc)
  | k+1,i,src,acc =>
    let p := (w <<< i)-1
    match findHint p with
    | some f => seedCells w k (i+1) src (if f==0 then p::acc else acc)
    | none => let (f,z) := word 12 src; seedCells w k (i+1) z (if f==0 then p::acc else acc)
def seedRows : Nat → Nat → Nat → List Nat → List Nat
  | 0,_,_,acc => acc
  | k+1,last,src,acc =>
    let (v,src) := word 32 src
    let d := v/8
    let w := if last==0 then d else last+2*d
    let (n,src) := if v%8==7 then let (u,r) := word 3 src; (u+8,r) else (v%8+1,src)
    let (z,more) := seedCells w n 1 src acc
    seedRows k w z more
def divisors (p : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,j =>
    let v := 2*j*p-1
    let g := Nat.gcd v 2305567963945518424753102147331756070
    let f := if JumpBook.good v g && g<2^48 then g else (extraJump v).getD ((findHint v).getD 0)
    if JumpBook.good v f then f::divisors p n (j+1) else []
def tree (ps : Array Nat) : Nat → Nat → Nat → JumpBook.Tree
  | 0,_,_ => .nil
  | d+1,l,h => if h≤l then .nil else
    let m := (l+h)/2
    let p := ps[m]?.getD 0
    let fs := divisors p 30 1
    .node p (fs.length+1) (fs.foldr (fun f z => f+(z <<< 48)) 0) (tree ps d l m) (tree ps d (m+1) h)

def v0 : Nat := 0x121f01e6226e131f0e671203df1104971701df0c01f70f5701f904fc1337132f0d03977e02fb1a7f1502ef0301971404ff06d228162f0e0f5308038f1501c71c01f71002ff14277d1302e7150f0001b70801f70a570305970806a7063f080f1501ef047f02f30e67101f0117140f0a04b7242f1502e701fc1903df02fc156f052f1801a720370f6701d08fe31c02b7005761caeb1d27210197186f0b17103f01bb1d05c73401fa3b1d2f0d02a7184f1e2f00018711e29f1901af1501ff7d0c018f55cbc520571a2f080187022f1f270002a71201df1b1f1601a71b270fdba31c01a71e1f1c7f221f16019f033f055f1917005707a891c5230f1701a7227f130f1577014f2101b719771f270b01a7190f032f201724470027219795212f125726371dd0af293f0bd2a724270a0f1d1714adfb1a0f2b4f1f0f2a27210f370f
def q0 : List Nat := eval% seedRows 128 0 v0 []
def v1 : Nat := 0x1a02ff0dab7209e609b00f2f08f8d91602970e2f01b48ea71e03d714088703fcf4e502cacaef2290e1224f001f1304c70904bf027741080d9718671602ef09dfd514039f0e04df1113c7064f02b00b820602af04e806f11a3712da99142f09019f02da02d301d508370b029f0505c71f039f18069f10a92603c21b98871e0acf0c02ee0b05871203e76001a114018f10d0000ebf0c01af03a30bac02019f1813471a03b70c1f691204e74409059f1201df64dd8d2502a71703e71c4f1e02c71501af1317117f1107b74b0503ef04e90df69102c4a28920171e02a703b6150f15029f244f5303a001ea1901ef1b1f1101df0c03ff1903ff127f0e02a71405f73207f20e06b70a530001af2d0c0f144701c80c0bef12371301c70202c71d0b171201970b3f225f167f1a02d720019f1701c702922b0a471b02970289000ac70e028f02ae07912c126f02b5c9
def q1 : List Nat := eval% seedRows 128 0 v1 []
def v2 : Nat := 0x29a0b19b724020f9f028805c50a0f19bc8312039706bd0d04b70f05d706019706bd1904af030a8f01ab0f0ddf0c04df180a870214e71509a708cd0ac38b1e08bf06e30f0db70606af01a901c20c0fa711a01302e71201870b08bf15c00b2f590f9401e00303df0f01f70b0daf0706f702dd170e8f050aaf0a02d745bed7221dd702b901d56e08a11001e71cc0170f13029f0d04a7172f106f0d0ae7019106270c01870001df0203ef01865b1201c71106c71301b70c03e70109df1307bf201f14a70904df060edf0c028f0199061f0e5f05d60c27120f1b02ef140787150ea70e134f033f04d47306f10b270001d7127f140ca70e01f701e002029f06038701c90022a71109af34610509a72814c808910c01af0005f71008ff0c03e71104af020f049b5e017f04d01007f71a07c71427120497018c1903af140f101f1708e5ef
def q2 : List Nat := eval% seedRows 128 0 v2 []
def v3 : Nat := 0x812cf0317e707049711229718d60a0aaf0318e70b439701170815ef0a17d704470b0cb71206c7018b0396610a069f05029f090b8f0605ef09069f1519bf032f01d0260ffe0602b7050eef08cec1140797130fdf10811b22c710118f1405bf1303e701930c03cf1501af0a02af0e0be70c02c70732b70701bf02980a03c707570710c70df822981c07cf0d03970d079f0e01ef1b10af0c09ff0e6f180d8f0906ef0b218f03902c05883b14138f19671e0c9f0a01ff0f77120aff02a40116a7110987117f0df60a05ef1505a7101f0c14a7152c8f15a40903970026ef208404029f158a01e11201df0b01af03ce0b07a706270a028f02930bc80f13af070ddf100fb71413e703dd49060bd710d8090c870301f70101af03109f07d907f90c04e71f270506e70815bf1b91130ebf100f0605b70917ff0c188f090ddf0e1e9f100aaf060bb71113cf750bc00d07bf0d049714a4f9
def q3 : List Nat := eval% seedRows 128 0 v3 []
def v4 : Nat := 0x1513b707ebe318c089171b9f02a00306c70401ff001ddf1ef50a138f0f08c711e02005c7088053a2122bcf19059f0180dda91915a71402871201af0e05af1204d70c09bf141fef09578f048940e90247af100ed70401871124df43c312b8dd0e03ff0d03e71c04af581efb03900e27af040f8f0823cf17199f0d019707d10b19a73c8d0f1f1b1e87046705ec100fb70f1f1001df121bb70bb8100180cf02f90905b70403b74bb503018f2dd00a12a70f2abf0008f716028f0e4f0006d705d410029f08079f0d170f05c7117f0f178f0b0a970299096f0601bf090ef708170706df04e54c0802d70e019f0a1f871ac01077138b109507bc0b911c0def08880802f70f0eff0a01f70304df10129f23d50a09b7640f7f1302df052f0101b70b0aaf0bbd1201ef1108d71703e7113a8f0815d71405bf1aae14f00105ff081f012f060387059bc70c97f5150bdf1123ef05ba0b02b71010a7051baf0003ff1c58df102acdff
def q4 : List Nat := eval% seedRows 128 0 v4 []
def v5 : Nat := 0x3b20801ff0e0fff32f80396bf89177f0c3b8f0307f73ffc031f1032870af92f8c0067061f123cb7090ddf0e1e871303cf0d39870f0bbf0f01b8f70df10907af071cf7209e5001ade80802bf05b00d74bf0207cf0e2bff25da0eab07e60727050ebf0fab0b04870d910e0cd70f04cf0dc801bb0503ef10f340d80116bf0e36e710088f04cab5e51b118f22c80209d701f307cb3d9c0156d70d21970b9bd10f09b70e370924cf080ea7104ee70203f7080297062f095f02028f0904970d0fcf07028f0d04c70708e70401bf0ca80913a71301970302a718d20f0587190eef4cda26bb150a8701a8040f0c03df0c2cbf09770638ef0608ef06a30802a70806af087f0824ef30c411289f050f4b023ce70201bf1c0397061ebf16bc0401d28f0e08a70942870a890428c7050187029d0711bf0e02a7014dcf0104cf016ec70230f70e27e717cabb11088f0fd20106ff0d270702ff0b1ef7020ce70801970a4bf2ef
def q5 : List Nat := eval% seedRows 128 0 v5 []
def v6 : Nat := 0x59a2e31014af48aa0413f7229fbb0f61ff140183a707649f0807ff4f9807370601c70117870001970011ef10ca03e7fb1006cf0d02a7060fdf0a3fd750e40ee90805ef080ba70115cf58acf71423f705e8006f49031bf745f1020a970d029714cd036ab70369e7070183cf1204970e01ac97100f0f03df0212870b0185871113d90d019701519f02058f00039f038a011cf710149f0d26ef0002b5973a01028714b240f96a03078f0106c7092ab71126ef0720ef01e80202af0727ff0bc40107ff0d14ef103aff151d9f0e2eaf055f08188f0729cf00059f0b01a7029806d302aa0837cf0701e717d60d23d70876ff064cdf67d109a98095193acf74010ccf100cff0e01af111b9f0ac80c139708ec951602d701d80507a70817ef0ba91504cf35f10575d7052ccf090787020cdf0767110f9f1036872eb801018ec7065f1214cf0d0ab70c0bb71316c70803bf1202ff0a24e70193b21709b75b0901e70809a732f053d00104b711f40e7d9aaf
def q6 : List Nat := eval% seedRows 128 0 v6 []
def v7 : Nat := 0xb6ebf0e04c70701c72299130101a6ff41d30040ef15e401c5e50234a70420e7141f0e2be7062f5afd070193870f018de724f8a51f028f019fddeb1b1497020184af0f01f713019cd72d38c303ab0ff9077b871602ef1b6687070f9f0507f712178f023ecf292a921001f70d0797137f65a915f1025bf70b671839ff063cff028c0301c718fb087f0e4397150496e7178a025ae7011c9f1bde33081bb70a01969f0189d1010197000ec70602a70009970352971de40e029f0e65e70805df0b9e0f03ff1259af4aa103058f1612cf4418049f0907bf088e041bd705d10221e7061597590816b70b0497062ec701209f010d9f0422ff0801970f0bcf081caf0e47af20e10b01c77e01a901ebce0eee0201ef37d8063f8f0bc962ba27fd077f0802a70f159f0c3c870d06ff1508bf090b8f064997052fef050f9f074ecf052def0c069f04038700170103d70858cf0804a7078009029f110bcf0e1cc70201bfabaf
def q7 : List Nat := eval% seedRows 128 0 v7 []
def v8 : Nat := 0x60bd703980cdb0202c712038f0601ff5cc0b301d3aea3234fdf0407af11028f1061ff0f03ff0f57af0123ef0a01c0ff03aeb98d1604b71123a70301b88f0f29af0d0f870b01a28701c6e50534a713fe0b10d717b90c0b8f050bbf021eff030183d70901a1d702c227820e11cf0911df0972d72e0019df0001be87029a0119970005e71e05d706fc1201efbf0003c09f0d08a71901a5870a0385ef638101880428c70301a0df040bef0cee1039e70b01a7106f0528a70701b6c7075fef06f20402a70303999f0401addf11e30cf0061ddf0b01bf0603a77bbb0603971445ff710354bf090c970717d7061def0e1da7073df7072cc7031db70b18bf18ae0f039f1014a7082aef02a30906f70d02a714188f5bb90518df02f9077ccf296b158b011e9f0c46970814bf0b04cf0a59e745f8114b870187d301ab910c0195c70c1acf1302d7021c970c0ddf0325f70017d70601871203970910f7100fd70b06b70f10bf027f0b01af041e9f0710af0e6701028f63820701f7040296a49f
def q8 : List Nat := eval% seedRows 128 0 v8 []
def v9 : Nat := 0x607ff0811ff2303ff12eccd1625ff02c30701d7c71738f702b5a6260ef60317d70336df0639e707109701f2d21711df0a01c1bf0fe615840e17ef00018ad70c05df25e30516ef1d960801c48702f0801bb0035cd70503e70a05bf0152970a02f7870d02a727f5cd147f0e01e7e70a03f4bf01c0053bbf2f940601b3b7318005980b07df0133b70b2d9f0cc9049c9822dd000197071bef0101e79f02129f12ed970f01a5af33890201d2b70193861fa506108f23b50583077f066baf051b9f0b289f2402f40502d70606c70d03e70f27870656f70313d733f019b20009af0506f701880238af070be70dc50ace0186fc2dde27920503af22dfaf0d189f0106bf0416d700668f64d5144bef0181c203370829cf02a6281e980134ef0b3e8f0402dac702598f0c13af0414970e07d7057e870b11ef0002a70311a704670b0ebf060184e70502a72bd80c03ff052de70801bbdf0c4ebf0216af0e10f70a0397050b8f240719bf090edf021fbf0a17bf0381b3a8
def q9 : List Nat := eval% seedRows 128 0 v9 []
def v10 : Nat := 0x496a40e059f0d02afdf1aa817f50a8d803ff80532cf19dc5cf50a028f0b2f0412a70602fadf0930a70801c1cf12a2061bb7050698ef468006d901e4820025ef0348870619f70621a75ea6080198af07408f0903e70a0c871347a70d19af0e0188b7012bdf13ec0b05f70c018d970c3bbf0122e702a03ff00d5ca7021d8f429a140adf1101c98f0132bf0601aee705039f16e90822970c01c68f02902a048c278602e2b10e548f1dba02678f1236e70b31af030d9f001ef705018d870f5e971cd86002a6c23ab80211cf1018b71dd308029db734aa0c1bb700388f3f800705f70405870d41d70f0ef70302b70212b701058f0701cf02048f0504c70642a70c1e9727c80c169f0ff50903d714beb51073bf0818870836e70403abdf0628df0101b6af0c06b70105b7010ccf02db288e090af7500306af07f60203bf8f0605df26901ac903f6e41551bf0a15df0e13cf0a2f870c53c70a05ff0c01ff0b0bff0e03ff1101a3970002a58f0e01fea70b0480bbbf
def q10 : List Nat := eval% seedRows 128 0 v10 []
def v11 : Nat := 0x2e5da5a9e010cff050dbf0604ef0a04cf0c03abb700173cb40f02e0ff0502c1df0d2a9f014eff0b218701038f0270f72a014f086acf0910d7041cf71503ff0c4fbf588b0603b7116f11c00817cf4bd301cef50108ef2d02e516059e041b8701249712d60666bf061ef7279d010ce70009e7057f0001ed8f000f0301ef03e973990312a731a00b36cf0a0787104ca70601b4bf0a0181970a49f70f36b71216f747c6000280d70f7f1401f70643ff05d109ce05ae3153000f0d960104979702a0e317059f1105bcc705268f11039f050399df39e30610af0e039f0602f4b70601b6ef0419bf090b9f08cd0b0ef7070797070ebf0a0eb705a8031ef70264b732a50d0bff00018fc70302b709058f0105870b069f0501e7197887173c871049ff0f02b0d70e03ff0496a503c2900805ed9f0405d703ed0101abcf2af80611d70a15e70945cf0584c50b53870802abdf0551f70202a70202dc8f1020ff0802a9ef037bb70501ef03a9d60905b29c9f
def q11 : List Nat := eval% seedRows 128 0 v11 []
def v12 : Nat := 0x5399f0c0299ff72aa048112e922ad1e890639df0602f5f7012f040694df0d01f5a702b59b54f90301c70402f8970f03acaf039e827789050196970503a4b70173970205af0e059f0c03a7870186e9f5127fff010be702a10b2da72f850bbe01028cdf0c30af0b07ff0813f70503ff0c01f3b70c08bd8f0102eea70cad0326af05679704910184c300019fff028ac102e9fe0516d708d78e0b06cf0403f70d01cff70a018f0f2aef0401f7ef130ca70d048f002bdf110baf0b04c3df09028b870004b6bf05109f022bbf1851875c000d870403a5971147bf17e80409d70137a7037f0fb10c03eaaf013f8f23fb010181e70518e736ca0ef4040aaf4e910902c6ef018799192fc70047100295df0648d7030197061ef721fe6d0702f3ef03c56db412a106498763801802bcaf2bdb0e1fdf22823da3010291cf01f9980401efa707069f070bef01a3900601a6af0504c7df0b03d8970c7f0307eacf0181e002d9810101c4bf0806bf650c12cf075ca71507af09068ea70303c3df5ff80002af0506f3c79f
def q12 : List Nat := eval% seedRows 128 0 v12 []
def v13 : Nat := 0x529a705d9fd07c3b9010ebf0802a2ff005897080bf7000f18df9f0a01d70016d71cae061ff70d01c5d70180ad168c000183a70401b8c7070ec7040f000bef3aee20e6a30d08e7080a87130f0d0bef083f0872cf03018cf708348f1014a70401bdd70a01f09709f60a04870b03ff0b02e1a703fe050183a7050695b70e0281c70108df0305e49f03248f043c8f0305abcf0a47bf46a206b5ea0b63df002dff0560d71323a739842d0a1e870617bf0e59c70703efc70a09a7036def03fe8502b7b80b18ff0401838f0802c7bf699605b5e50347cf0b02ef0575df0f37bf03048a974ae00d08ff0001e9bf0102a704029705029f0306d70307b7e70607b1b70c0aaf0bb5050b96af0606b39f04a1b103f1f60185ba1195045bef094be7130199b70a098f0c279f0105f0ef06048cb70cd5a502a90476e7003ddf01fff903a5fb5abd04370a05af09ad018ae106328f0902a08f0419e706b8067f120287d702d00186de1201cccf050bb705778f0001beaf0c02b5a70409df69f80801f2bf178a14a26e8c1101feaf09b4bbbb
def q13 : List Nat := eval% seedRows 128 0 v13 []
def v14 : Nat := 0x3ff03098701a5e60c08bfb74bdd02c4b601ab9705489f0a16cf04029f020af70901cfef05f8d50574a70a79f705c29d012d9f12e001923bfe07019705b80405df79dd0187c3071ebf0103b6df13f401f1fc019dd40b01cf9f0b05c4e70255af0032c705a4a20601f7af0801e6ef030fe703e08301dbb50b06e70c018487031f030394ef050797af08e2b1060fd6d702f1862dfe0495d603888604048f0bf80b0c8701dda101dcc101f60cfc03b3e3000791cf03a79803829e6df0041cf70601b3970205d3b7019af00436e70d170a01cf0b06ef029bb9133faf0302b3cf08a101c39e01da07fc0a06b1cf0c3f01018ebf0304bdd7000a8f51ee12a6003dcf0008af0c0292bf0511c7030cc70602a0ef0506c70b01a6f70304af0501cfb70621a7030187ff19bb04019dcf01978d010182df01d1900504df0901958f4ff008348f0c01e7cf0105d70b04938f04c80188e81ae50a32d71147d7056acf01e5920101a7bf0504b2a700058eff1303e70c0181ff012fff0202979710b30af3ad0a02b0f70103c4ef03048dcf093197000cb1979f
def q14 : List Nat := eval% seedRows 128 0 v14 []
def v15 : Nat := 0x1c0a803c7dc05f20002ef0a02b39f040280870005b6af0cb536c00c0493e70404e3bf02bdcd080fcf0508c704429f0d01c4cf0ca90401c9e701019ef70503b4df2ef13ec901c809b30c70970211cf0019e701598711b0e90c0e8f0405dcef1bb20007a70ed302eee4091bff04bf8b0a0196b7053baf0a02f69f0f028f0c09ff0f02dba70274ef0918e70c4ecf03f1ac0401ccc700274afe03370ce9039de30301fce70c01eaa70304ffc709b89001900217d73f910a0aaf970901af0d34c70d02a70c04debf0b3a970767f70a5ccf051cdf3786010196af0a1be70802d6870302a0b7080ba70008d7050fff0725f70305f7b7030da197020aaf18e10301888f0405d0e7041ccf04d202a6036f0311cf31c60709a70a33df0303b725e446bc2ab50203e70001c703d605fb0291f80303dda705e4a0040491df084dd70004a5af050babe7020fc70308a7032f0602caff0901a1af0213af0301a7b70b02d0b7100fd70403ff01ecb21203f5a70490c41103e9ff1710970d30bf08c8b90b0fff02688f1901b0cf02ae030ffd989f
def q15 : List Nat := eval% seedRows 128 0 v15 []
def v16 : Nat := 0x209f70122b7041a9f0717bf1003e7090184a70305cf01ecbc0901bf97029d92050daf04308f03d4ba0301878f1202bf0c11df0c17d70b0f07048bd7150180bf14d437e80c06b2ff0104870b07d0f70a0c88f71e96850d01fecf02da94832017bf0b0299c70325df0109d6e702d2d50a408f091ef709f18b019bfc040fd703489765d30bad08b8ce050193af04038bcf13fb0649f70069ef0b02dce70225c775ac73960a0ae9d716c30107dddf0992048edc0908a8c70601970102edff050acedf01e68c1115df1501870e38a708859a044f87018a880a2b9727b4113bc70002ebcf04be04b4054faf0cc8ad0201d7f70a138f030ec0ff0cd40a01870c1eff140adfdf030b80df0314d74eb40a0cdd9f05fcb30502b0970407f8f7029cb30406bf040aaf01b5d60204ace70001d0bf279e0404debf0b01d6f70bc3a439db49c85fa6020890a70011b59f0a06af019b038251fe03b301921ab804bfe10103b8cf1cb801949057f108d2028af409ae13e304900401ffc704b3ee020190b7011aff01a3950a40ff0c12a713c7850c13a3d9bf
def q16 : List Nat := eval% seedRows 128 0 v16 []
def v17 : Nat := 0xe02feef01f021fe0366ff02d69b01c5b905ddb10de9ba024caf0111cdff18e5000a99af40b501da8a3cb60d47ff0e8e04e5ae0702a70a0990e709840d0d8bd502829416ac0407b9af0b01d9af60d81abc8f0b6f970258e71cce025fe7050bd7049d03a9e6023732bc031ad70810f70202e6970301b5f70202a1df032aef01840fca0412ef115db7070287ef0729bf0806874d0c02de8f0217df02c1f60304909f0a2f871fe6037fff05bc0001badf090d97033c8f0102afe706189f04179f18a5bb150d9f0b01c8ff54be0399e90604d4a70103b8970dda01f1e838d40703e717890a01c3e70519870a17b70c2708238f0c0191d74d9509edd614029ae71301ffff10188f2a980696020a99ff0c649f0401adb70101a3c70201a7ef019d0dd50b02bebf0704c5e70cc4890a04e9970d07adff01e4b414d2047f0b02a7054da71101db870b19df0840f70359bf06e0fa0318b75ca004370901a48f01d99519dd0dc0050b95c702039bff0c988b04b79e01a5ca0004d70416b705a5033e8f1899c3a9
def q17 : List Nat := eval% seedRows 128 0 v17 []
def v18 : Nat := 0x430bf0e01ebef0212cf040f9f6eae0789cd0201a2b7071e84df0969a70001d4bf000bf7cf0709970324e70874ef0701870401c3ff18e469db02548f0008a70444872b9101028f0002ff8f0d05af9f2996028b0a07fdd703a8f4000c87011383f701c5860116d5e70e21df0a850b0baf0f07bd870816df0001f5870b20ef639e04670405bba7002f022baf0b03c5b7030ffeff1207d0b71230970d0192f75cf80d03e7073c870d0db4870802a1df679c0a03c6971e0617095ad7020fbb8f005b8f0215cecf03b8d8040282df0f9d09118f042acf01c0b30301af030be4c70301cabf01e7cc41d9db167f121e870a40af18eed1140195bf29a5080beabf6e8d09fb020387080ca70a33af085fa71369ff0c89d601a002e8840c01f7087bb7298c0387a90b09acbf03ddea070af59f080296c704f99026010289bf0102d70205d6e7050c870c0395b70911bf020295f70405b59f01bfd60110c3e71918e70e02a3ff0f0c9da70b029ec7021d8fdf0109cf01f60e05aeef0199ee000682e70301d0f702199703f6930502cbef051dcf0302b707039f2484081ca899ff
def q18 : List Nat := eval% seedRows 128 0 v18 []
def v19 : Nat := 0xa01919703effe0013d2a702018f0b17df090aaf0502f0b70d0c8fa7018fe20002a7055fef010383ef0232f7b70901a2b707b004b00cc612ee0888b37fc107b08d0281f601b08d0554cf01fbb308028997782fdb020ec5ef005d9f0719ff02c68c0180840d39ef0346bf0883adab1b04a49708198f03cabe0406a09702840401ff0e9b0005e7052bcf0302e5c701d28a03ddb40a38f7039ae40001bbdf02039ed70a8a06a4e60a019707029ca70303d5c709028caf0265971290bf0b03b2870e05f3ef0202ba8f0b05bf02049d870689c20d06a6df02b4cd030189a70502c3ef0cbbeb3ab901edf335b50803978f0a09929f050283df0d20a70406efe7071f08268f0705a6bf02e69352a0000df7040291cf040291e71106f587037ccf0201e3ff03370304decf0203f9af0b03dcf718fa09bdbe23d3080cd4e703c8bd0511cf3502be9d018ce90e34c70b2ae70906a7a70af9f00b22870c2bef02fc8d0522af0d01d5b704d29e0a02eaf70332870b2a870f24870d34e70c02f8df0748b70494030288af0520ef0037c70725c70837c70317bf0195a5bd1101a9df0403eaf70422feb8ef
def q19 : List Nat := eval% seedRows 128 0 v19 []
def v20 : Nat := 0x8eddd0908f8df01918c09959a0801ac9f0001a4cf0b02e78f0615d70912fbaf028ded0019c70237c711d69a0207bec703cfaa0819df0182a80403e6ff0613bc8f06019297050aa4b70202a6bf0340af002f002cef0a980836df094ddf140289c701f5cd0301f28f1a9203ecc5096ccf0602d5df0259cf41d40904f5d7080188ff0601970338c7022fef000281ff0236a707018f0027f70804cf0109ffa70701909f0d30870439ef09a4ca0b02b3d70645bf01e8950010bf0d09989f021cd8a70e0495ff0c04b3a70113e19f4bad010588af0b51e70601ef0116d5ff0402febf5bad10ace80502d19705e8b30015d701aead0101e9ff0204bbcf112c8f5fe20d0289af050f9f031ad1870a0cea9705d3e408b2033f0203e6af0317bf25c20b048de70a09e59706c3d301f6028e0913c70202f5f7072dcf0fb6b50102accf0d03cc87122baf04938b1001dedf0010accf10c801d6b90201aa9f62f3095edf06059ddf0a30bf0b01a7bf02198fb701019f03adda0317bf0fb4021bc4c701dc880d7eef0c13ab8f01aa910551bf0217898f0429dd970710bb8704ad85031da702f8fc028228f1ddae
def q20 : List Nat := eval% seedRows 128 0 v20 []
def v21 : Nat := 0x3a98e81005d70b19dba702dcc008daa80304ddaf0431bf04f50f0197df0a0395b702f98e0001d9af03019f87011ff70003e09f0cf8020ebf0ec7a661c1011ac0b7000dffcf021098ef05e7ba019edb0102ad9710ccf10563871e8205c1b50110e70701f0f70826c70402a722a3120adb87072dcf09c8cc0685f404a30111e70102bbaf0d1bdf0c1c88c70211d8a70bee44c40288f1027cff01a6ab032bbf0201dc9712b506078cd70503e70a5b971da105e28b0107abc702159f0d40c734a9070197af0703f58f0329a7070184870922970065ef0404a0ef6781000497d724bb0809a6d70ff627fb01c7de0147f70001d8b70301aad70440d7080f36b6013ff704b2990103fe970901ae87081ff733fd0a1ba70915e9e70404b3b732d509028f0e31970101ffcf0c70af0819df0032970445f7072fdf0421cf0102e0d76c9e44bb0205c68f059a9c0a04a3f70402f3bf0201f0ff0382a40c04c9ff0904e9a710b5f60803e7120fe71404c9a7018db804c56aa01d8202d1c60483148b06e78a0eab9b0807a5a701d10119ba9f07b632a9c9b9
def q21 : List Nat := eval% seedRows 128 0 v21 []
def v22 : Nat := 0x508b69f064ae70301afaf0a03ff0a0ecee70148af07029487043adf0202ddcf3992f20001c70104d2cf18acbd0c46970401eb970617ef0202fbb70101f9df0001f7000fff0101979f010e9f01e0a6063cff0127e487020fd3df01ea16b09d038b070385bf022daabf07418f01fc0c018f13a20915df1001d3ff0c08beb713059f01058eef03059f05e9d30449970103fff70a019dc70841d70209c2bf037c8703570442e703029cef15049fe750faaf1018e0871307ffff081081870502a79f01d8d80523a09f1f05c5b709cd0301edff0818c68f1106b08f27fb9c00029ae70103af01f6089bab0235f70301970156cf026a9f0101970602a5a704bba60a01d8d7081ce4c70a01970f01f7093cff091c970923a71603e70f03d8f7001597a700098f0602ff050292df01d5cb24bc0618cf0f019ad70a3f870d03ff0705feaf0414b2873ebc0235bf01d8a247dc02b9800d3eef0001b7bf18e52df50716f0b70903bfd70001c2e719d0ab043c870c04cfa70109fbf7020fa4cf0617ef0613c70602a7033702888408efae0ab2ae0955df01ff85021d9de70504cccf0f7f0b1db2e70e0bef0207c7033aa3edbf
def q22 : List Nat := eval% seedRows 128 0 v22 []
def v23 : Nat := 0x30aaf1ac5f3014dcbdf168a0037508c010eff11f4f10ebfee06afcb4f8b09418f018b910036e70062f702b39a063709069f06039dbf080185ff50be0107a4d74fa4018b9510cede02d203bb850109baaf0d028d8f0ebe9e060184cf060cc3b720f32e03a79e0e3ad70c02d2cf019fa10203ff24969602d9b20806ff02f3d50308ca870305a4df4fd90207aad70c0bafcf0020ef02d6830201d0ff0267970701e8c71109f4cf07fcce46dc0214a715a7a50908f8ff06b905258f02d6e60396f40303afd7026ff70d66cf0101a9ff0303cd9f16cd8663f20301e5d706e2da0403c6df084b9f0c0197279d8d0912a3c70504c7d71882de0587fa02a202d8c301942a9a0304b88f04c9fc0b0698cf45e205e9da0fee0702c68f080f97328a061499d70e06e3e7005be70705ff030f9f33ebf103438f0301ffff0118cf010389b704f9ca018dbb0218d2ef1ca707bcec136a9f0404d6970b41ff070ecbf70105b1ff46ac2ef90a01eedf0a01e2af0491d80d6e970dd00401cf080aaf1014d70301ae9f03c6ec099c019eec085fd70644d702daf5468bdf9d
def q23 : List Nat := eval% seedRows 128 0 v23 []
def v24 : Nat := 0x2bab4c8d0dcfeb140f808711049087097fc70715870504cf0301b6cf0401a89f07fe910d0b9aff0305beb70803ff039ce80d0184870b0ae70e4af2df1160ff100af5d7017f05eaf941d405a130f625bbb21501c08f0195ab05b3d2017f029ff2020d9f020dff02cfbe0001d1c73dfb0127a69702a0e007fc0402c6af07018e872cb1020690cf20ba800117bf0204b5df0003df0c8ea8021c875084000986e70005fa9f03bd0802fed7020f9f20d30802be9f0004a6df0d04a0af02208b87023bc70006a1df778927ea9e01589702cef20304bf87031f8bdf01a7a579f60694d80701c9b7069bc900239ac704f0d20014af07abdc0c03970d0484ff081ea1a701eec904daaa0b3adf0075ff0893ff0650cf01b6ca0803e697089bdd0018870502e2b70602972fcc03ebd62e81cb0102a706dc8c083ad2a701b2a2012fc70b57df0d29ab8f022ce2ff080b96af0a2bbb971fbaf50029b1a70b1ff74c01218707379708bc02b7bc32ee0e02e09f0ea5bb01438f04370302a3cf012a9f05fcd51bb8a40dcec001a6024f0306a4e70917aedf159e0004f6f7509d8bac
def q24 : List Nat := eval% seedRows 128 0 v24 []
def v25 : Nat := 0x2ccf70191e4030199af0201bdaf01199f0207d2cf2c8ec901a1f60735a0c7030996df097bb7021bc4bf3502d0e9080bb5d702018ac702e1f8049f8c0492000def002cd750d1000db9df0101eea70d9cfa00019fa7070e91b70aab0302a2d70505a28f02bbc50104cfbf0a868309a6a1053ebf11ca9904f178a501e9ed0701cdaf066c9f77e30304ab8757d4029ca40401f3a7000897af053ecf0680850002cfbf01b592020cdbf712a1ea03b90185b90d8f820a8f890832ef0803fff70401e08f0a63cf0701ec970b01ae87011abfd702b1a2051eef0108c7af0304ca970101ccb703bb8b0706c8870d08ccbf01b9a22d8d0007e9cf20bdb90d11c70003970102a702159f1b0393973add07effa0007bbcf0ab0bb0003fee70901cd970a0bf4e70333dfc70181a9069da41cb2820ed30101f7038fc63cca08f6b90782c323a5090cc1970a218fdf0603e7df05c5a90533b7018e950002d8bf0920e1bf0a0ea2ef0404cac733f8cc0002ad970114c6d701038aef070ba735ae0001968f0172b708689f0a0483ef0693aa049fcb026c9f0780aa0accab050482c706bfa6010493bf016084d2cf
def q25 : List Nat := eval% seedRows 128 0 v25 []
def v26 : Nat := 0xd01970c01c0ef020197034a879f0004bde71801b7e71e09c3ff07098f0fc403d7ab07319497117b870a09fdff00649f7a8a0bf9b9004890b704add40199b00ca09b0402f3d70804c1c70341d756892eaa01c98e01059f0004df01099e8732b92acac20565e706c7ea079ba2097f0601971278ff0601ff870a31bc8f05079c8f30d80131cf0ca9080ca70001b1970503ff09778f0001838f1004b6f708968300038bdf19fccc0b92f206e304da89018901c8c304efcc0f01f7037def0337af0902c4ff01baf80531b7af4296820814ea9718e40007a70d1097013ae70706cc8f1092ed0106d7ff0027b73bea17ee0b04eca708ffea010cff0425e0d701378ae70009959f0401f70f42cf093a99ff0732ef067d87a70201f72de119f1f043cb17faf101a844b91d8b01879d0204dff70eb5b0000cb38f0269df02088f040ea7083aff0101e6e706b9fd0ac104f8a6060494df0af5a44bb30205ae971080ea08d6b40035bfa7023ba5d7064caf21cc0304a58f0002d48707209f4fc404ab810101d69726a3c101f5eb05339f64f16ddad3bb
def q26 : List Nat := eval% seedRows 128 0 v26 []
def v27 : Nat := 0x13daef005acf0605b8bf0bb3ba030fdec7028c82068cfc3dfc0708bfcf0236c7000482bf019dea20a59b090adbcf052ea8a700019ac70701a0af010a8fff0cedd80f818b070191df0763ff082d9dbf1bfcad14fb8105a3fa01e7e267a57e0006bdc70c9947c518939708029ef70ecea61702a7130196cf120db2e70bd6a807f005aa840613a3c708a9a8001cf09f010188f701d9b225b39912d9e92d8081060193bf0104acd72601168f0683e80006a5ef12018edf23e3f320bdb80203ff0851cf070c81af0b01cdaf004ff70a7bff0716af0d1999e7040eabdf0e0184af0b05d3870998f80621ef31f10529a70201a70003d2f7089a850101a6df05029fef002681d74c951faa94016cf7050188f7020485f70902a7050e86c7026a89bf03a8f63689b322b40a8c229b049cb601b2ba09b0fc0102ccc70103df0d1294bf0014ad97099bf80223af4d8d0822bc870accb10621b6870eb1d5011db2e7069282005ad897075f027cff0f058704c0f60710dab70363b704bcde0904918f0236ef23fc020cd79f0241d73b8d060183a7051283ef798b030182ef2c82012baf0802a2e70b0b85e7031edec70182a0bdbb
def q27 : List Nat := eval% seedRows 128 0 v27 []
def v28 : Nat := 0xd05b7cf055fd70035af0601e7c70102ee870804b3a70901e0bf0949ccbf0007c38705919201decb09f4eb33a4d310fe9b060a97060280e74ea889010fd6970ee4d60147ef0586a80c865cf8129d0e0ac8bf3ed9a60250bf0301d3c7020b85df0d079f1201a68f0f48b0ff0982930577088d00038aaf0c019703028f0001b8c7050ab6a7010fb8d7006b9b9f000195ef0dc2e50201e8df06738bff0602d5b70201b08f0a01af0b02d70d518fff0601c28f0402c9ef035c90c706059f01688af742ace64fbbf102018d8f074aa7071cef0504eaff0306a6af1cc1d43601f3013fe70605e1af000887000fa7b7359cf119c586057f0701af0148b2bf0608accf4889033ef6bf077ccd970fced802058df7002adf01b601b1a8020dff21f3ea09fbea1cd3a90040cf0204c49701b08103f4be07c69b04e3c80ace0236df0287a617b5b50423bfb702cda301e1a901afc220f999057e87065acf01d5ea0004eadf0799a2050a8f064fdf061980af5fad0603f70005d4ef0209bfff0103f48f02108e9f024baf2bd5bb010dcb8721dafc02b6b42992ed60e0000183a702f6a20601b7020196c5f4cf
def q28 : List Nat := eval% seedRows 128 0 v28 []
def v29 : Nat := 0x12b8960526f8c711fed90651fbf70803f88f0999050290a7091eeee70f02afb70721ea8702e307eef20210ae9f0ec2aa56a005d428f40b09b70217bf005aff0301afaf0181be6b9c0604d0f706d8950118e70f08d6cf22e5b90703e70155870241b7b70367df045bf707e08b03fe005a87031d8f029de40808c98f01de9903d7fa60a6a170a8b8060ebf010192b70203af970118e70623decf30f90b98990047c7019fd90002ffff0301c1cf0c03bdef75b50501bbdf06c5ce07fa9d010197010797bf0cf5b90402b1a70001faaf0110b0cf15c7920801b98f0002ede70101e1d70037001ff701a29c08b3f10101a0e7090ecf0223ff02fcde0ddd0c0ac3c70911fcd7097f090aff040abd970002f6a7005fd700718f2afeaf082fa71285db0714f4df09c6b5010bf70101f2970a1fe703fe0a099cd70a029fef20f6ee0471afbf0c01b98f1b85b3090ec2ef1101bbc70844a71401bbdf0b01bae70e9bfd3ca89120c5c502f504bf940101f5f70a05ca97070294df53c0c803a0e30103fc87001eff04a6ea0406cfaf0206cf4c9b4ba68a309100018adf76981983dd0b89a40405cde7030fa8c701b68993e8
def q29 : List Nat := eval% seedRows 128 0 v29 []
def v30 : Nat := 0x6c4ef0713bf040e8f13810454f701058fb70c938e09d8c50001e7870511c78709eba101c3cb5ba90006b5ef05f9d2072dadcf026d9cff0177de8f0ebaf302a60003e3b7038f9904c1b914fae23ecafc02ea018ef02cb8010c9f0aac0257e70201e3a7070bb3cf0ba4d601b6c10601dfcf018db81274df0a20dcaf040bdf0f43b6b705bffe09d60295e9070ad0d70002b6df0dd8a3106ae2f70301e3a701b7e605399bb70802bfb713be8e0f02c2870108ddef006bdf050690ef04159f56d30401b8f71e86b10102ecdf1082990602f88f0201d6f70cd1d60910eadf07028aa70634d702bec905c7d10709f9e7048bac01018f01c7dd0770df1002fcd71202d7000496a713edfe32a6148d11e290057daf0eb9cd0403df0813af0723f6b704db1ef815c28e0457cf59bb03b2b90dca04df9e0fcf980201bbf70515e70cfe830508f18716b5de0285fb053ef0a700039ddf0ac49305bede0607f2d71205faff01b98d0a0cb71744a775b20003d08f4ee65bfe050db1b70cd2891fdea30011e2af0413abff02bff008dbbc16039f0c01cb8f0809b70725bcd70047d8df000a828f0105eaef01cc82ccab
def q30 : List Nat := eval% seedRows 128 0 v30 []
def v31 : Nat := 0x120281ef067bafcf0cdea81c1688870c0f27ea0101d0870702f0bf0604ef9f6094be100285ff0a73970b11faef018dfe04bf9900208f619601ddc611e7b30410af057abad718b78408c5a146db00019f872dfe051afa9f0401b59701f3ea0009b78f0606a78705c7b804069baf1efd09d8ac030183a73fed0101f5d76c8eca1501f1df067f0504f987070184870d0889970e03f6df0141bfaf21e9b6650185fa0462a7050382cf0013f70502d1af0184fa1cfffc0437979713d59803eacb08b1990c868574b5b10a01df1201f09f0684ae42c801f045b314d6d91201e9ef0615a1b70c4de3e702c7cc0102d2cf2a810001e7e70204e19f0403ff0101ee97000788f75d948a0181810810e4ef0302b8af09e1dd1f9f9a60fa010edf0d899d00038ed72ab9e601819a11ee26eae70707e8c7129ecd0001e4ff00778f0fdbf00601f70267012babe70001fddf010be8870284a00201d1df0cf3d15fc4810112a0a70b05a7090189ef0b58f710c58b0d6395ff0411ef0a128ddf0786e501e1cdf026a88e05c8f809b3aa002fbf0502b8870dc02da7c805be800207cea732c9be038cc5039656e20101e2c9928f
def q31 : List Nat := eval% seedRows 128 0 v31 []
def v32 : Nat := 0x131ac9700039f0789a85aeaf41dd1b80404b7000299ff020d870101f2cf011397ff0008dbff01079aaf71a153d20112b4c7002fe7bf478ed60fded70e018daf04039f0712e3ff0b028af70604ad9f0902a4df0401c70801f5d70d0dd7ef20ebb602829d0219cea7080ac7040197cf0601fbcf0701fcbf01eebe0a0299bf010ae8870202cf0b0ed7f7019de8970978bf080180870405b197168b01dcc5028d0115b7000fa5c70079970002a3ff29bc067bff01a5e10172cf050388ef07ada4031eff0282e00c8cc90610a9970508becf000cfcaf070b91ff7b940203f704038cf701e9d3023fafef0803929f01219ecf080f9f0701e4b701d48ce6069503049f05cc990618e7058f8d01c2dc0d6a8fbf0402bff72fc809d3ad049334be328c0be2cc0107f39f00059cbf39e522efe93c95b17d7a8e07019ebf5add9c0ac02ad5a81ed1ca0004d6b7598de8019ed7a2020283f7025f0101fcf70107fff708208e9f022a870baf8d0502caff11c6bd00079f1ab1b303fff50120faa7070281ff020ca70504f6d72c820118dbbf0502f7ff1dcd951eea8869e442d6cb103d80a70602ef0b0daf0205b3970cbf830801ffff05028297fbcf
def q32 : List Nat := eval% seedRows 128 0 v32 []
def v33 : Nat := 0x4e48704abf5021dcb9f0043a7066ac0e70013bcef04a6b30201f4b3ef60e2129ca10ae1e8040387138a060bf8ff6ed121aa069dbc3c80ea12ac18a4b2178f9421d5e20ac7e202b99a010c871a960184c60401e0bf01bea80503bdff0218dbef019cb803d1b502f5a900138f1d89f20ef8db084886bf000484e7010483870655e70813a5cf050891e70529f3ff0401bc8f050ebf09fe1bc4ba29f3b70533a39708db018498000288df050eb1cf08ffdd00159f2af3f42cfd0d19c0b70602b0df3fff811189a636c7e90703c5a7050ea0af0699aa039d0617bea70906f6a70d1ed1df0c8cd0011089bf0406d8df0933ef110397d70005f8a707178397020dd9b70cc7fb168dfd010188f70c028bff051ba9c706999201d1a60a94a91be013a2e106e7be0601df02029de70a019ddf0513b1e710ad0d5ef49f1ce9d10404dbf7129ffe0104b8bf030a95d70f9bfc0f01970330ebdf16b9830401f3ef0412c2af0701ffff04c7fa053093d70302d6e7016d970344dce71284901e850281bb04c3be0a9dbb10029fbf0b01fddf0c16e7cf005acf010380a70015e6df02eda60516819f05e90026bad70220a5ef090684af02a1cbb3f8
def q33 : List Nat := eval% seedRows 128 0 v33 []
def v34 : Nat := 0x401c3ec870504b7071d849f1116f70b089bdf0f1dddaf0205bbff70b7cc0404abd71facbd0d03d0af03db8b0703aaef15d3d87505a8d203d4db0101e7e7098a9b0a05949f060885870706def7019b9c9b08faf52bdb0606c8ff0603d09f0004ac9f0107d9f701ade0050aedaf06a29858aff818fbfd10c9b10215f1cf012f92cf02aac013e18403f7e30028f1e70102b0ef01e3dc0295a450f5050ad0f704c101beed020c869f0501928cc70501c0f2ff030a970504d6af0406c8d7139188051181bf7c8506229da70444d4cf0cadc21b8c8912f4b40217aa9f01eaae0a15a08f68b2860417bf02018cef12f38e00098f00548f02a0e218afb11002dbef0d09b4af0004b9ef0182f4c901f7f2108bd902e08803c8b1089d85070cbbbf032287ef0035ff04018a870129b29f01abb79b1af7940603870206899f0001e680af050baf050aaf02ca850502f6b70602cd8f0d019b85ef07c2e0058ef6050388f70b01acfcff0514d7012b8f0a01d88acf02d5ca0281c1b90302ff06a5db1afdfb01c4cb01bfea1238ba05d0b102059de70447f0ef00229f0a828a011889cf3aebe610f29806ae98011f879f0133869f130290a70b198baf035bb4c70002c19d899f
def q34 : List Nat := eval% seedRows 128 0 v34 []
def v35 : Nat := 0x3a9ca0b03a3a70ffcc60a089fbf0401ff870201c1af06019bd701c79617a00701fcd70303f08f01ae860402d4df021682df42b2000183e9f70012e8bf043fe7070ecaff06d7f911a3c911039f0d0395cf0701fce70c02efc7188ea00801afa1c70301ddcf0502c1cf47d3e819a813b804cb900022fddf0ce0aa043dc9e701c1f39d0aa1c5048eda13caeb2edd950402c6ff0e468bf705dd03aec1000ada9f019be920bf962684d801d68d0601a7a70a01f4df1be7ad0d1a84ef0cbfd50106cbdf00018ef3ff0501ef8f00039b87029bc106029cef050bd1df0803edc701018deea701bca65fd39e0f1ff6cf04019bbb9f25ae040695ef02f9b801a345b1fd0aecfa0eadb2040181c70b088abf0197b0018c0503ccff05038c870504c4a70420afcf0131ff0927daff0575af03ed980281ee46bc031c97ff1fbde202d404bd930d838c04c08d0484da10960003c2ef0702fbaf0a83d501bbde0205b1b702bea20612d70402f39f03748711eeb510408f0002abdf01d4913acb8d0c01b3cf040bc2c70802fde70001d69f09ab8e1202bdef0040df061f87bf0c0389ff093cf48f20e3a90b13ff0602f18701f68c13beaf090fbc9f0e03fff70391d5003fdbaf23d88d0102fb81ffff
def q35 : List Nat := eval% seedRows 128 0 v35 []
def v36 : Nat := 0x1186df0b87910101b7b711d10364e9d706bcad0f99de3526d8eb44d5ab03ffe800039f0491b459cd04caa93fd9a508aea50a97a902858513d5ca03efb201de811c84ed4f89f807d0aa02f5b101e0cf8401e3d0b20114d0b70002a70ad5b4010fbec706e0aa0201acb703efb118e0089dfb1ceb8d70bed90ef9ba57e0082d87040cff000380d718cbc80aac8904cac20304e7b702f1ce02e6a10506e7119d0302ed870b45c77fe01144b88702018c8b8708f3db0382be01c9bb8d2897a40102f8970101bbdf0270fb8f0a05a8a70312edff01e5a00603acbf07ab840b08f2af0536af11e48400049abf0db5c6000df70035cb9703bb8e0535c1e707f69c020ff5bf0222f0af0105ecf70401c0b74dad04029daf26a81223b72f9006e9c30403ac8f0a0287ef0719ecc70804fbff05a3e2638e022f8db7036fcf0724e726bd932ba346ab9b01d0f00435e70191ed02cdb306b9c00146df0301c2df01d2f10407d2ff15c9c50703b3b703d3ba02aa9b0bc9089be51ed79e0284d40653cf0702a0870701fe8f18adc806bce504b2f40117bf04a4bc0196ca03a3acb4ca
def q36 : List Nat := eval% seedRows 128 0 v36 []
def v37 : Nat := 0x67ac5c70b03ffc70310970601f8a70504fbbf05dac20c0fbcff0509e6b70207ffef0301f09acf0503fb870603ff034694a748ea040384ff05fe8e0603ff970105dfff0001c0acef0d03f48f0e288fcf01ec8505e6d80306e5bf1bc8dd01fd9cca31aee917fe02979d0011f69740ed002da19f01039e870f990105afff0006d2870a12bff700038e8f05c9a60a32d8d70005eba701a087ab19a2c87d1d88810702fae70ecd86080eb7a70307d0c7030180d38f279bc4000fc69710eca202aba50305dc9f020bdc9f1295810703ff100aafff0523c7970102829f0607cdff0196a4f101b9be0301bff711f1900719b9d7072acf03bb8a0a0bc4cf5de1080181ef04d5f12e8ec10501f0e70401a0c3cf13abe50bed028901cbd2dc09e6da0fb38305c1ea01d5d91885a604c609ce39bd826af302b9a270db01b2f002ea0cfc910b8db803a3a559af9d03d9bc0103e70111d70ebbe203269fd70501d8870901ff870403cabf11eb1ba4e3013f870b52ddd701a2b50710f0870a0cfcdf0003ff8703aafd01d8d9b00131df1029dea7117f001f81b70817bf0c0cc98701b9d9aa0403ff01d9ac0444bf05778f072fc5ff03cce803d1b5b0f9
def q37 : List Nat := eval% seedRows 128 0 v37 []
def v38 : Nat := 0x299d53b83d810ae8b0a01e0a70704c3b70621e70431d39706c2e9278bce0ceebb26ebf901fdc502c0aef10516df00049cb701bfc90604bbf71e810fe1e6052a919f0507b79f053c870606989f00028da88f080fe70513b7000493970501ffff0521e70329f0ef060287df0106c1cf051bade70202a7051cdf4de29e0433adff0b118704b38e01bbe60801bbdf0e0188c701ccfe0804c4cf0505eeaf0519c717e69403138eff01078ef70903df0b01a9cf0501ab970adfad0c169b8f05a0b007a7bd01f1ab07089cef0401c5a70001f3ff1fd5cf0601d3e70505a3af149db536f3d910fd963cfd13cbd00105f08f0617bf0c1886bf04f78b03fd030589df020dbfef046dbee704c18c071799bf0b19becf19bc8203e4d90003af85bf0496ac01f4de0301cda68f060ba6d70013b19f03dcbd0915b7af04b2c528c3e3023cff29df81080dc39f0174c6d7048585018df5cc0029ecaf0190f29e09819503efdceb010cbf15cc03f29a02840002da8f0603a7d7010fffd7013de8c7061681b706048cf70cb28b0301c7f70197e90701b0af01d6ae01e7a81a92f610ab9d05cded0149f2bf0c0483ef09fbe506ad578103fd14d3a30820db870801c5eccf0487ebf09d
def q38 : List Nat := eval% seedRows 128 0 v38 []
def v39 : Nat := 0x1fd0b80214b28704d2b008038f0006a1870185db05b8de01259f03948d31a6e90011df22a10304df9f0001e2ef03c59a04a8e83ba4c01295fc2b9fce55a3f207a58013feb1000d970507f5e70009cf05ebec45e506cc850604e3df0039ddb706a19549a9930002dcff0003e706e4f212d9d50184b68e07d5e12ddbc909f39e0223bf03dca20bf48348e20b3b83af0804f68f12cbb30422fecf0553a710a8e53bb995012bacf70101de87030790a730b0f517f4e90444caaf0430dedf03d1ce2f8fc40317bf0c06a4cf0873b2c70af2c101928d06b9860204a70006e9e73aa3f60034d797004dcf00279a8f080acdaf0301b7e70e39a6df08b2f1011fa7cf11bfb506fea5069bb2719d01b2e6011bcf0c84ad0689a835a60a0489a70202a9e70006ef0020c8d70a28af095583f7759f991f93d8028cf50508c7df129fd91cb2930404a9f71075f6e718bada1ef60b02bfdf042280a705709fe70901c3870a0988a725dd4dc9d104ddc40410ec8704dcf80ebbe51cc9aa1ce89201fffe079de001e9890116f9f722b7a509029d9f0b03fff7082fe1ef01a806fc9228cf8b1284f103a5884ca89804c4e8a7aa
def q39 : List Nat := eval% seedRows 128 0 v39 []
def v40 : Nat := 0x717b9d7052dedcf74a401f4b506a3f10289e901e1c4804eff9e41a1a909d7ce0703d7df0105ffef04d6fb05b98c030a9bcf0502d6de87000c9eff0c07ffe70708d0a712a38d1582d60290b1c80524e4ef04fe0105ebb7005ab1a73287a902ce810303beff0447ebd732cad902efae030899bf03dda7d31316c70405c08f02ba8aec6199b60299b9aa0197db000df4e702168f2eb49e0ec7e10ef7eb01cb99a312ef95029dcc0bb0f26c9ca90216dcb7028bc21bb10406efb701f7a9de018ce8011981d70ccd950036d58f1005bd870a02a1c29706a7f91de3f10b969801b5c20008c9df011a92974ac2a61ae8bd138d063ba6b702dbaebc36969200079ba703cc88f9050cb70214d7059ead02b5b20383e50c298706270205999f1487830602b6b9ff0e81c10af4b42bab0592ec0402dacccf0301870605b2ff13ac8a0402bed701afaef801e69fc804d5c6ac0a94f50baeb8000188adaf02049b9f074dd0e761f7ce0affcb28bce001aa8eb20006ef040aaf0802f0b701a5fb0602a0e70481ab0b01f1e4df07129fe7001bafd70d1dc397090181ff04a54ea6069001d4afb604968cfe4099f901f28a0614c3d70001ae87728b0bf4d8789aa05efba004f0bdbb9c
def q40 : List Nat := eval% seedRows 128 0 v40 []
def v41 : Nat := 0xc38fcef0904e6bf51ada23fb0fd0201c2ebdf0805b0c7020198ef0319d1a71ca4b903fc0a1fa1f701f106ca36d3e54ecadc06bb8d19eb8a0676a3df09a8e444a29802c891c3080fd48f31bdde58f7b0018aa9fc75e9269806b9bc15b9c00fe00502a7c70103a5cf003e909f04f0f834a9ac118b0383b50b86da03dbf00257b70395b00303af8f0d1fb49f1be30abae3050cd5af0616fcd70704ece7268e060287c3bf23c38b7993040aed870106b1c7031d86c709a2de03c496a219de108ea80803988703039f0002f3f9f711cb39e5020be3f706b3800201b784e70686ed0465af05059ac705fab0089f810201bbdf072f8f0114c1cf20d3dd01bdbe1eeaf204018f001cb1e706e2880036e99f13ce04fdd537cab668d0dc0003ff2ceaed0bec900102afe70302f742b503cbc604228f0101d70202eeb72bac0a959e029fa303708c970523ff0205ce970023f7061a8dff0408d28f01c798000bb49f03069be704bf8d0601e7870a05fd877eca043b96af03bcfd0805f08f077a868f0003f70407f08f087b9717b8c30b16e9e7027fb2df0403fbff0943c88f0005e6870402fcbabf0a05bfd733deef0602f7ff073799871805eefffdff
def q41 : List Nat := eval% seedRows 128 0 v41 []
def v42 : Nat := 0xec0a769bac803a4c1e506e2f504c9040fd3af20beb302a44abeeb0286f188012995f708a2c204ca06dea90dfc8808e48c0435df1581bb06ee04cd051bc70406be870304ef1ff9020281ef0e03d7af04c7fd07378a8750abf31dd8cc2dcc0501a583f744c2d508af930613ffdf02a1e306c9a70402a7029fbd19c785050f91cf0406e39f02bfdd0302e0f9bf05ace10560ff50b2a801b7e20304b3a70501e4edc71209ffdf03fdd65cccc40c14ada60204970507c73bfb5222a88a019be07edac1035dce9f0604ff10fba21fb2eb04b60102ede70203ff0342c8ff0014dda703fbeb011693ef0927ea9f10afa2058eee04ebb5040ac2e70611fadf02a51994529cfd42dad303d8a60188b8da020bf087049ae80191dc61d00501d9f718c29e0a0488af020d94cf12e3fa0ff0ac2bab03acd00206f6ef03a5850004e1c70398b15bf2000fefc7003bb9d70be68b0206d7872df88503aafe20acc906af954180ec37e7c106029ccfc745f6bc0520a6cf0710acaf7db8b10706fee70105f18700069dc711fb2be5000791a7050198f7050af9b732cfcc0daefe01f4f1dd0501acc712c89944f2e401219baf0806b7f2fcdf
def q42 : List Nat := eval% seedRows 128 0 v42 []
def v43 : Nat := 0x18aabcd04099f25ea50ed004ab3df09ec8016c50301b6a716e3d202b3cc4be3f60a02c3f8cf25e8c546b6980921870d109f870d2581ff05f68d04908e0708b5f702d6929c24ad851ac3a522f3cc1785ed0807fc870527d4870743cdc701cff4eb06ecbc02e5a95bedc9090bcabf4ea09935bc25c4b260c0020dff0032ccef09ab0b3c870201f709918d0316b08f0c3cff060efa9f0450d88f159cd30e03f4ef29c0990903f7d70307b9a70602b5d19f07dfaa26f6a303d0e9003cffcf0436d3ff02a0a38d0203fff70038b3ff01e4cb0007f997079de51ffcb479a5910203c8ef1eba961ce9856fcb0301ffff0185a2e50356fca740d1e80a06f9f74899032dff040ee4ef0333eba70701acd2cf01e2ab000b8f081b808709d2b30802a70431df0912d5af010ef5df18ed0506d79703a88eae5dc4d50403cb828f000393af01a6c5080399df07769707098edddf03c0e4000dc5ff15d7ee02eed90213f9e701ad8de91205ffa72e9c9d03e3e402dee81ab3c062f1cb043cff0452ba8f0030df0503fcbf060389af06d9e6031dbf0795d160b0853401f60134f3cf3fef9943b5e20197818e010790ef0edeac41cd0296a57fa80004e79f4af50782e1fd9d
def q43 : List Nat := eval% seedRows 128 0 v43 []
def v44 : Nat := 0x80f9f0a098ac7042ccd8702e0fed801a989b406098fef089386070cfd8f42a6a51ae9ad0202a596b70bb9d40441871ec085160cd8bf05ccd80199fb0711c7010187df0881c603a5a3050cd8df22f3a6000d8bd7032dc89f0bf60203e4df08018f01ad8d5c90a50301c2a70f98e4060b8ee70665e8e74290dc539d9b0b3085870143b70778a716bcca0207e7e70901d4bdef15f28910d08c1aceab3add02048c8f0307c19ab7089c0311aebf039c43dcc002fa96a94eb607cfcc1eaeb007b7f4004abdd714f9c303f60201af0fe0b56a8dca0901bad48f50ecad01ae98cc74a4d101f4dbb861b5bb1dd1f40605a1972df9028487dc010e9ce7005afa8f04faccd90893bd02d3f620e5910e15c1d705018fbeb70257df0109c59f029ad020f8c3061cebf70e8880030885df3891f917c49d0341d701a7e2d30424f70607b8f70cadc615b4b30301a4970102cff71bdceb030bac870576a70937ede70308b6df0401f5c5c7018df7b8040c93e70602e7f8bf0507fbaf042f870203d4cf063c9aa70203bcd89f15ecc629d2880822ddaf0471cbff01918b5dc93be005ac83030fc1af0305fdaf01ff9d039086b90e5186af0cf3800bc6f00003cbcf4898ad0403e9b08707edb2d08b
def q44 : List Nat := eval% seedRows 128 0 v44 []
def v45 : Nat := 0x1dfc80a828c01878c9812d6b801f3ca8844c6a80ef4fa0cde06c60be7db3cfb039bf4032c9707018487060587ef0565b3c70004c1df0612a70809f8cf16c1a4019793fe04b59a6e9e94025191d774b4e90106ebcf0395cd778b0b308f0322cccf0801a19bc70041888709ec9c01c6dd23de8d0074d38701c0d9de0073c4bf1be201c9e8d434f1f31beea600069bb70054f0f70609b2f701f4a7cd1284dd03178087059c0205bacf05fd01029dff22e9b30605bc8f0c1581ff0207ddcf04019ea6e701958de80203ff0702ebcf0701bbdf0070cbc715d8fa05118ae7011f98ef0405e4bf049a943db1fb6f932995dd0b15a3bf0238a0870896a5020192ef01a3b7b201d7cbd3050ad4af49a4f200348ddf39e8e80409a9a7050587ef019c9aba7b9b8049bead0808cfbf01d9f085090996df050ecb9701e499dd04bfc40508daa7055d8f0260a0ff098bbc129eb302298e9f2cdcd90b07b4e70f6df3a75e80e52988bd11d1028bf038a79001a3ffb46cbfcc0a04808f4fabbb0c0dca970512d8f74d8ab807e9d104b1f852f504a4b85dd2f153aeea0492bc0298c39b598dea01ce95aa40c5b80347a70008bdf70428a7003701c9fe010ebbe7030793e73d909a0408f6c4d0df
def q45 : List Nat := eval% seedRows 128 0 v45 []
def v46 : Nat := 0x7ecbc0309b6b7020d90b710b5ae070af750d38706238eb738b8e10c3ced870203ecf8cf62d3f42e9a930758e6c7049cb2b9589679a8a80015cf020b809736f7d30503bad3971cc7c840f5842785d00293f2c003e3d5b50202eaef0cf306dbec035d86ff040794a7110fe5a70f32cce703c9cbd44780bb02e59c31c4a50eabbe1182a805c08d138fd527b4c721f5df0a57d7040ac98737d19e1acacb78adcb01a0f1a80b06a1d9c7087bc7031cdf0305a6e08f01cab0ba0235b89f0aae030cb70ab2ad15f5810589d8830215bfb702fe0c9fdd0205b3f2df14d60ae7f801c18801a3c28c09b4a696059a8df60af8aa0cd1a90802bd9eaf0190fad102b2f2b30187f9e20311ff0201cbebb704039f00298f06a614d605dc9c02d0960602b9e2af0198b0d10311b0870157838f69e104429dbf628403028d8f0201bff7049fae0303f289b711faf80307d49f8f0f9ee869fba907cf9c21f4a027e0f801e78ee903089e8709cc900daa98019c8c01b3893fd69801a7c79d053befdf020696ff05af990484b91ef88005b0f807e0019ce6040297c702bdc233ae06b4b3028f910ae2ee0004afdf0402bdc732dcc30409e8af0582e121b1d905b3a20495a909dbecb4cc
def q46 : List Nat := eval% seedRows 128 0 v46 []
def v47 : Nat := 0xd0be1d702a549860294baae01edc80dbfa12ba1990b86dd0401f5a1af5ec303c3db12d9d21392d055fd950a46b5970001df0490ffae0451f5ff24b7f4042c8eff020c869f0230a08f05f0d9e304039f0239e7020c8ba70194aff40505e8939f11d2bc11c1fb01f5bc02959ba459f0c011d3db0421dce7032ee71090f5070bafbf051197df0181faee02438cc75a9e8103c6e823c0de0181a9cb11aaa867f0a364da960310e70be49507f839b0bd0db6dd0206df87053a8701048b8f01d8b50405c8cf19f3c665d9f9198fb10d4a9ca710abfd7fdc9d040be48f0223ff053ffeff0201d097049e910ec6c8010b9b97001ed9af03a383002596bf58fcb149dcdf0935e70601f3dc970607ff030bd0ef060bb740a2dc05229097040fda9f02fe93990b0fff0011b28f06f2b5b30a0c8cff0917bc9777c8e10cb09c03c8b6c10211b2b7019aae8a0dd4da5ac09c06cfd91aeb8e020fbf9f09f2df1216cff7072eb70514dfbf05aaff9d0bed01b2d419958e020f91b70301bdb70410b5c7509bb3030288e0870297b29d0348b6ef0e01bff6fb0da5e0030bcdf70c8c9c44df80050a90e7002daa9f3ed4a920b398168e06168703b3c3031f9d9f022bbb8f0508f7e7000bafd0bfff
def q47 : List Nat := eval% seedRows 128 0 v47 []
def v48 : Nat := 0x51aef30314aadf05c1c8bc08eb01a58eb20203d185ef0958e7046d979723fff80a0daeff021787d709e9c91583eb006acfe763749b0185920102909701cff201e5aeb50a8db70f0b828704b3d50511ef0999da029bf1fe0190ebcd090ddabf060da4c70bf9cd04daed17f1d47bffb80514838714fdf224bded06e402568f0185899b0ab2900aea80030196c8e72fc80788dc3ebc016edf02a2b38e0ab7d30102ef8f00309d8f0190be0211d9b768c2b808a5d4000be1bf04e9f423b50299d00401b4cf09d3ec13d8fd76e7b5000bf9d7030ed709d0f5030bcde700028f0413f68755a883044791e71ed40201c4f0c70004eabec724c7ca0644a70337040694bf0cc0a90539f2cf061bd68f02ef9ff11a12978f040cb3ff0742b70fb3b017d590018dace002b9aef908eaf6069782010188faf70f9b9923d58c1fffcb041edcef044d8af70cee8527adb2095790f707d9d920c4f90a0da1bf0720dbaf000188bedf0489a3f21a03e387050787870631df0203fff70d27d4d7004eed8f159a22cdf30da3c376d2b601a8b306cad10cf5f97f8e86004ce7df13d7ec0501d7c89f06b589de01e1ad08e0910fd30aa910f69101f6f7a90b18e7040cc5ffcdef
def q48 : List Nat := eval% seedRows 128 0 v48 []
def v49 : Nat := 0x7eadb0301b0d1df060efdcf044c970304e4d88f09a01296c314c9d3289d0e988c7a042686af0870b38f019cd9ba0304b8d0f70468bf06bddd31add641828d13b5d063e50dd8891aa3b5030cb71084982fc5a406c1d00998e301dda4840c8be10190f917c3bf0807c2df050182c0c704abde930fc8fd00208f0183affd1696e502b5d9d2011da70005f6bf148ae964f5e90e82f91e8d040daab70212a713ffcc06abb5a52392920101df0192ddac0130e70b1e870408a9e70305c9a707a9de037bfcaf050ed5bf24b7aa05eda4f32cd30ce0e40502d4d4bf0b949aa30104baacc74be2990427b88f02da92a32bc3e501e7e5047cf3870ed39a02c48dc10318ee970e8dbd0511ef05fed604c8a40ac4c419eec801f5f6e201adb8833a9e8c02efc48a2cd8dc06c2e004988c13e2ae06d096bb1fb0ec018fd0b30290e3d803ee91fa030df0876f91965ec80111d3df4c9ad0010daeff020197ba8703e1f4f412d3b80bebb00207bae706ac8c6fd88a2088ac21a58b0d87e4330509f29f04198703d4db0709ecc73988020483d70004d18f0809c9bf0297f9bc42e1ee02bda6b901bfb2c8060ff70201c6bf0349df03f5f101bff61fd9f5050dca80e4cf
def q49 : List Nat := eval% seedRows 128 0 v49 []
def v50 : Nat := 0x290a00005c5ab870303d3cf29c6d00144a4b708f4cc078add2dbfe328f49907acd00131b71b86f823b3bb032ef712c28006c0c102b1e1ed02c883ab019acb9c037a8f0abe9fe41090cd03f7d4fc030bc7b18710b78005089f870702de870c0ae9d7082ac1af09028f808f040aaf0378af010380b70318d3d77ffd8609dbdc050aa0af6fd09c3fdfa00210f6cf0101beaf0eceaa02a083eb032facb705b6f00302e0f727db65baf66283a5070ffb870710af0301efd70e0695f7d70901fdf88f03da94ea080ff3df50ed0539dbb735cffc0810d2cf03119ef70df1b3158cbb0d108ec70105eee70b02b187020ddfcf0606e6d5a74c9df40477fca71101b0bfe716ae0cebd304c5a30403dfe70208e0f70524b387068d8893070f84f70b01c4a0f726f401d8e50181d8d422cf830c02948f0cb0a80101e7cf09cad2eb118ff25fd90001c2c5df03d28b152af6970648c4ef0204df168eca1d9dfe30b3e613a4ee1eca850174cfef05c7e8f1018d82c81111a087060ec08f1d9990ab147bff0720c3a70f3edfe705bbf6836fb609fbda03378dbf3bf6d126f6fe20b59901c69b82031fe4cf04039edd9f01d6ebda3c92e366c09436cb052bdf074caf0415f5ff1303fff722b78502d99a100f9effffef
def q50 : List Nat := eval% seedRows 128 0 v50 []
def v51 : Nat := 0x60283f707e3bd0119f0b70fc9b61acea0010baf0157ffbf0a11cd9f0309abaf02bddd9103d6eda9018ff8a05aaa9a0171be87031388f7040bfedf050df9ff03bd82d861eee10191e6fd0412b4c707028fc70102a701108fbf128cce299ad50302fab0c7010396f70003fff70102b0bc9724e28101dadd9a07f8b201d086a80338f8d72ca5db0921e9870703dbbdff018a9c039cdbca049be90117bf0101f289af0b0680870a0c87050c81df0601cfb0a711aa90001692e777d101b4c4bc0306e6bf01a8a39a02bcdf9a0201f4a79f05cfef91015dbf11a48c08b0c537cebd05c9f00263b0b726feac0ed5cb000fb0ff0659a70010ef8f030f90f722dcc101a895e004c3efd102d08fe606238f0507b6e70209fff7038c1601678701ae878c0344bf09ccf30787b10813d8870311b6af0502a70b11cedf0d5b91c702a6f5cc031185cf01a4b09d0217bf0411fbff05ecd20305c2bf072289ef33e20234e70305fddf09cded0501ddaf01c4a3b90811c7d70105bacf03119fd72feed25291d02c97f801a6d912a2a8080fb09f010cc7a70105f1e701f3fd0129ef0403fdbf0618e9cf03dccfc0025ce7045fc6af149ac2060996df070af5a70ff18c15a3dd0707ed870203a9daaf38bef80fd480eb072e84cf1192bbf0db
def q51 : List Nat := eval% seedRows 128 0 v51 []
def v52 : Nat := 0x10196f0a707a8b6e402eaa7e20512cf22fb853ff2bd0e0293ca9703d0eaed0792a2a412a1fdd11995ed4e82ec0204ace6d702a4caf2051df8c70398e3e50120d19f01b6c3f901fbecd80398afa60402c7030bebff0607d1d701b5f7d80703bce09f0402f791e7031e8ae73ee1fc3dd7905ab195001a8abf01c3fc010798ff06c7cab40a95ab0301af95870fa990f21bf8e301ebf6e357c9c203fb991092cb03fec3f211b901c3ccad6cd8fc08b2b003ad84f302c4b305eef10203d1b709709707a5d411f7940303929f12ee8d02ff8b03039f0dafc30cc3f1599d980c9e018e9d1ed6a464ac90059a900187a013ed8106c10202b3c4f72dcea004d2d9b20d88b410d8ab0501f0b9ef569c050ef1870503b6a740b8eb01e3afcb199a940301e0a709b1fc0294c001efbad10386e4fa010bf487011487870405fcd70c0198d4a708ac850137a8bf098ed10001ab9f9f0182979360fc1fb7dd01afb1e119fce55deddd03038fc2cf1591d320c7b101a0f7c404b3969101bb82b90611e9c7060aa79708c6fd01da8be971b91b89830301f487c72e8fa306b3810806ef0301cebf08b591010282c8bf0066afcf0fc2e8000284ebaf0202a5bba7050f050fbf9701e6938d0202fc9708b7c412d5e59a9c
def q52 : List Nat := eval% seedRows 128 0 v52 []
def v53 : Nat := 0xa07c0870a11f49f01f7d0e50302e5d58f010198e687144bb7179ddc0122d70fd09b58d3d80418c59f01088ca7093daf0506d781df000c87f0bf0b028095ff07178d8f0b09e8a70a0296bba701ae000afaa7079ec8830201fcc9bf0d17a0cf01028adbcf21b29301e7c92da598032fefc70116efcf0628ee870312ff00018f0ad7aff634b18c018dee0301f59f031cf98702cda2041ff5ef0bf402138f0ce8820142b7052f8b9f08b6be826bcdc80204abc9f705dda20301c3e8d7030284dfb7199ea834f42adc072dbf16b08b09cbc4070dd7970501b0a7024084c73f8482021beda74c9403128fa719f1ba0330b3e71697de0208e7a707eeef0a5efc8f3eac850407faf7df01b98a018acfd0035a8eef10e38916a8cd09d38eeb19f45a9bf119f7b00197fdd3030997d707eff29201c6afb9002ae4b70a89a303018afa87020aa7e58702fb9d5ed6c601adf4cd182db70c0182ff12b6d90e3ad1ff20fcac2895f806fdc6a101a4deb206f1ca020184bcaf082c95970001bacf031ff4ff0815beb70703ff0d7f870509f2b70066c2df03028cfbd77cce020bfe8f010da792ff01eaa8a30d99e30ec0bdbb0330bf0114ecf716c4b80d01a3f70801970a14e4d7062a870809baff010bac870324f9c75f84b808bea2a93abce21592d7f88a
def q53 : List Nat := eval% seedRows 128 0 v53 []
def v54 : Nat := 0x1a2d9d403ed9e091783af02028f9fdf418c930719a8cf0727ebaf1afab10295fcb379b0fb0184ccd800068b85ef0def83040bfbf7020ce3873ebe9d1ffa15c6aa0190f4e249ccd203e2f801fcd1fe14e89c1c84d302fdefda12cd091a9bdf053fcc9702e4fca317b693350182f5020cd8abe7064095bf0490b9e8037dcf0417dca70215e6cf050498fdff19dff217d3015693a70108df9f0e87c802abd0fc01c69e9d0460cf01d1a1010fbfff0780e81adf9d07978411ea810212bea7032bae8701ba84c059c59907a1c1c02191e953baec0433b7030bd7188eef0b79eaff0d9984778a0ad5f920dba00420a6cf030398e70801d9a5870219beaf07fffe9b0207f0c29f0209ebc4cf0548a9af03158df7000196c5ff0393a1fa17ead202018682ef17f7e40010b5a73fd5cc73c601a4fa0405eff70117bf0ff8fa0401bbdf09f1c315d8ec14beeb1897eb76f8851c9c0001d7d703c183e908bcda7cae2eec9005b09bbe1cf7e4209b18a3ed024ffecf21fee9011a88df03fc13c50e8eb8020190b70006b7069f9b07170207e7e703dca60214b58f0903f6dbff0301dc8f66b7f50303d19f071584c7050ca2cf02c8eb01a092012ee4cf025f8f0008ead70317f4bd81bf
def q54 : List Nat := eval% seedRows 128 0 v54 []
def v55 : Nat := 0x54fbb402a1a408c9a301a4d300109894e77a8934e5f30bc7c9dc0101a2b69f64fa8f067dc9972edb9961e5b8012ca79f249abd0904fadf029ec0f307d3dbb230d5d91797ea01b6eb01c495941ba2a83d85e901e8ce9b080389ff5ce8d8158da401169ea700018e9f02cd8d0aa4d00b04a292af061a89df08f5e495249bba010192a6e70501bc8f010e85b5ef118d24c2e207869d81021bada70f94cb029f94fe0a0297ff17d69d03019ab4cf17f7c903779aff03c4bee20034e4b70311ef070d9a9702bcd09c026fe58f1bb8ba60aa58acc80eb5c345a6cf0802a990c713e2f62393e8058fcc0003fdd707afa30126ede736bdb20401cee1a70001d48f14ebfb013cf9f7001986af2ecfe502b3bfbb02b4b5010de0af00019eef02afde933e9d4da404b2f6fb0eae900401d8ff10f812d59b025cd2d701ecb7d40019a8cf0fad820019e1cf0006c1bf038bbd043ee6cf0401edcedf0517ecaf24cd0201ad8f03eea814e1d502cc93802de5d102c7d9bb17be04f8809102a4c0a17591b535f0a13feca00184da922becc201910cb2c804019cb7037ee3cf091ae5ff40e38b0382a217d0fb01b5f40216e59f388024d2f1050eeeef041be4d706029ae5a704f383b102a7faab041da1c7758bb919e5b2cd9b
def q55 : List Nat := eval% seedRows 128 0 v55 []
def v56 : Nat := 0x2748f1de58100029a87309ad2020db38f0a6de0bf0202f8c1e70993959b0073f70198c3d202fd82010bc1b752b13caa01be84c80838ef0701f77c95091ebc870560c5ff0307a6df07ffa10fd58c033cff000de89702f188d60309ccdd974afdc369c3d901ee9301e49b8a02c3999a08e3e5dd1e7e0efab401b8ff82783d958d30d2e00195ca018b849857b38a02f6d5fa04d1a8011490a701f0de8a268cc605a1998305f8f2001ceef703a1e193030c9a8f0188f502028b9f02b6dfaa0504e7b3b70058970196c90abbf215c1e915e6b26a92020b95df4eacd3041dd1df052dd5c7061d8f1294a41696ed012b94b709fd218427cbf30db89ccd02a691ee047f0857ff0317f98f08028a9c8f08129f031f98d720e69327febc0bdaa9070bc0f99f088fac0403e0ff059aca0502a70d0399df0504a0c70702a1d48f0119bed99708f3dec2000196d9ff018dd00682f0f93acccd6f821bce980403ccaf027696cf0101efef0bacc90c83cd11b5e20503ca88b71baa8302abddab20bdd402039f0218fdef029984d506a38c0c85bb01b0ba8c6aeafb034af9ef0193a7a511ba8159f49838d219e5f105aac1031b84c706afaeb501a3ec1c8cfcbfea
def q56 : List Nat := eval% seedRows 128 0 v56 []
def v57 : Nat := 0x24880b702d5d2d14ff9e96ef68429c9c402709eb7038093935efcb60204fad4af02a5e2c34ecce508c7d4da02c8ad9400059bc6ef02f8f7f9089e93d101c4f7c216d699ca01aea41ff6d801eda4db0f09f8b70605efdf1b97f9072bceff2383800321c5f7093c8f0704bfb4e701018e92df010183f4df010e8f9f0507f197051ba7ff05c7cb01d5f2d920aaab5ef3b50841bf0204a2b71dcafe059dd19004fa26d6072bacaf000b9cdf05798ce73189ad022fa70101ffcf8f04108ef3870607d0b0a7091ffc87030f05cb1abe10940192f436dddc01a897ea021fe3bf0101bdff32b2fe0bd1b305fca50501fbd7045ab0cf060cd7f8ff21dc820e83f101cdfcca071ffbd7003fa0a7012bd0b7006594df101ff6ff088793e90d02c1ad8f04bba4010fba8706a3d60006b0c72c89fa012cfadf090287ef0f81c5ea139fb838e3ba0df2c419ffca029d82e30103dfd70c13d9dcff0381aed82bd4b92ef98c0680b00191a8c23cfd0602edef011db6b707bcf800208aa7041ec287025cdba70017bf0463bc870301b6c9970a8ecccb01b7f3f4029bbc9d1117f48714cca20403feff050fb88f091e8387020184870778ff0a2cc5f70d03fff7005ba4a712fb81041ebe8f0002dce70ad6c9a007cac32cdaae01c79aa2000f8710a582001ddfa7011ee1bbd9bf
def q57 : List Nat := eval% seedRows 128 0 v57 []
def v58 : Nat := 0x2702c682da19dd6fa98b05c5f20aa1d502a0850101ffb4af0101aec5a761bbed7caffd0902a70a21d8df0d049c870e10a0af0703b6808f35c6ea02a7a9a201aa9d8a04d88db901eba3c032b0aa11ccd503a786b2043887bf05f68d8b039dd6802fd305ddae9a02b4d3e55fdada07c9b69a01d0c98a01bb90d94ad7f9056c9721b1c501f88d0131c99f022ae8a753969112a2a30001dedecf3ba1d509248dc70259a7033db6d70102c8af34dbfb020dbefedf000394c2d70012fd8f0147970d238f20a4a50102c8ff0315dca70002a8ccb7101af7031de68f0245e75293070188f7018ced01fffd071fd3df108593148da304028fc70002a7021efcdf0594fa0606c7e7ef11cfed02b7d6f00021d39f020cf5f70325c5c707af8b0624c2b700109ebf11b4d532fde253fedb46ebca02f6cc0501b9b7ef0105c1d729c1940d82b40001d6bf13859c0102def797001fbacf0201f3e72283a018bdda000be7bf0ba5d40217bf0208b9df0ac3b30002f4c58707a8b80422fccf048afef830bc8303f9a601bc99ad0139870182d80246a729a2a633e60511eabf0011f1cf6d8fec030786f38f01a49a9c0c1ebce7051de6cddf038ea457d5fb020eafe713d2ad01b1a2010ce6c0df02bba3228adf829e
def q58 : List Nat := eval% seedRows 128 0 v58 []
def v59 : Nat := 0xcc5db06a4b50688c5000a9ddf32d4a0bd019ebe8611a3813387fa07f0f0b91d8947cbdb02bfebc5028cffbb61c5b502ae88f908f98b0131c5af01ccdca90201b7e4ff059fad238b10abc81d93ca08e7e92ad6ba00028eceef0197bdb60210c1bf28e2aa001bebbf27ff9002ec84ea018eb39908ec9799029d8a8a01acc520d4fe12cb8413ae8d0132e9c7168cfb03a4be8a04cdb301c69658859527e09c03f895fc01bc8b03159abf1e96c20003b2c3ef25dda504069299ef013484a70c01b5d3f759c8950601bb970501a6c48f52c1c839ae9c45f1cb0801d9accf0283efe1012691a70195e2da01e3d3e2046d91af0784f7aa33dc0493bd92010599fef704029cacb70186efab03e4cd2fcc8302c996e9003198d70503d89702bf83d36485fa02c2a49c028886e31f8fec031f9f000590d71eac010bcaef0caf9b09839c6feca278920d038bb8ef03b3a90201dbd8870004bbfcc705c08a03cf89ba6688ea01bcfe8602a7eadc04078cbf25d5ca72ec820413e38f0020c7e7030295c68705ad9a9b06c3ac8a054ab2bf11ffd202b481e10399b68a03358ee703079ccf0795dec401c3f6a8001ff9c7020283d48f0226c2970cc4f348fffe011ea0b70017bf0682968b0408a70203e7071689d7010eb59f0512adb7000580cfe70124cff8d08f
def q59 : List Nat := eval% seedRows 128 0 v59 []
def v60 : Nat := 0x15a4ce046fb8c734eef102dacaf803c3b901df98e1041dcfaf032ddf8f018facc34eef99011392faef0190e6f8020482a701a2d49c0945ddbf02c1a19308cca54eaa9e18d483ba038ee1bb1bd3e62caba104a9bdd234f00f82cc005eb98f07318cf702e69001d5a3fc013a939f3de4cd007f07ab0005df870227ce9f10c3e02086c30282de854b9ac90110a3a6b702c597ee01d7a4f20413c783a7010199d6d716a0f2002cb6e70299c9e216af960d92bf0101b38aa7048cbbe50a0987d6e7026481af48bac104d5dee301b6a6dc02e0d7c11583ab1290bde20016aeaf0120ecd70394b9890f2bea870a0fe1f1c75dc8b101ccd38a21e423acd101c2dea301019efce70130b0b712daa2092ad9870523df045ebfd70601aacd973b90881e98959808a6a303ae9093022384ef028aa301c7ab003a9af70201b9bf0014e0bb9707ff87c1072bc701deed0355b6b70bc2a7072bea870931c70a3fc3b70013998c9701a2ab922bd09d2bac499c810401b0a3f70014a58dc70fdcfb1a80f90186f9ba19d7d1c401df91a622f9efe30cb08635d8c5010799df0102e99baf07079c80870113a08f0002fdcf12a68c07018fdea703eefb9209bbe7a50a98bdd23cbdb40002d599bf0281ec0423b7cf0bbee3833780d319a791026ee98f2394fa045fe6df7182fa0901bb95bf2889dfcbbc
def q60 : List Nat := eval% seedRows 128 0 v60 []
def v61 : Nat := 0x481f7b10004dd8dbf01950289fb02fdc1fc06fc90d619a9b58908dcb4da0431c70228eec705069887024ba701e4941980ef0116dcff022bfed711e0a5f628b89262ea73f40201c1970599b8022beb9732fcbc00039f000382a7051efbe70bb48309139cff03029ec497002be5af70a8b00501b7d3f713a2e30231e5970002f3a70035818712a0e9c40383fded198ec6e40008b9edff0513b78ba70406a2af000f5ea5e409f88faa2fe9c90301c48e8f0310ef012fcfdf0010b7e7018fdde101bb8630b1d91091a0001090cf001dabef0031f29f42d5fa01d5c3c00be1a401f6e2f901e2889b0303a1b9c74ca1c30110f9e75b9114a09a006fd98f0103f2aea70504f4c4e72ec4a11987d242d2c5046984d70147efe70357d2bf18cbc848f6b112e79222fe92030b9f11d99610e99206cd9c0703e4cf06029087011eb0870b1e8b9702f3ed020791cc870d48dcff0201b5a7d7092f8caf0301d0970122dcaf6e2c96cc31a9ae2df78d1495bb0901c8a70001b6a70ea9e6013ab4b7002884a70bafa8842cc9aa0145af01d0f7a3062eecef418de20241d7084691c708acb7c01c9ee4890b0d9f062bfaef0717c1bf0703b9becf0c2fa6ff0717bf0740f4af034c91ff038c8bc212b4ca12a1b10ed5d0bb012d958703fabdcc2ec8aaeded
def q61 : List Nat := eval% seedRows 128 0 v61 []
def v62 : Nat := 0x101e0d0ff0e88b50204b7cf01db249bc201c9b9c8004ba487000690e729b7fc00019bbf0249f6e70336a0bf1aa2f2f537d3f007dfbee40006f5dab70369e722c1d614e2ea0302eb9cef04d4d3fc4ca3c107f99a0101bae3ff30f9dd06ebb9902bc10d91c70001c28f32ded3138fa322bcba0104deb4af0402cf9bf701cbd4900104a3c8a717d39e1999c90417cca70142d6df000197a710ac9934c8c949fcb1063bf0bf0302878f031ef5e704029dc4df01abfde02dc9d601ec93ab04dcaaf11dfeaa04bc8ef3019fce1cced30289b30208ebbdbf35dba4019690d94f87800520bfaf07699dbf4ee1e101dd87e02ccd812af8d246c5f84d961af2ec04c4dba50329d6b7019246b90005d6888f1af1fc000582a9ef000f83a287028dfa91048782d80234e0e702b8e603319c870201ccdbf72ce2cd0c0283f70231909f06018592a733be8a038bed042eb5cf020280c7031ea0b70117bf26dab402018fb70042e49713afb101cbe98b01f8dffc44b7883dcc980004d9ee870a86c5e800019da3c77fccb21798f1031dffbf027bc8cf036fb7df0190c6ad2fa8aa0fe5a30011c19f7ed5b90922b1e70e12a4870603fec59f010fa7d701bfbbcb0103f4a7df03edd3a302049fcc9707dbd0d1040398e7041cd7a70911b6af01c9fa940369e702ccbcd2003383aef2af
def q62 : List Nat := eval% seedRows 128 0 v62 []
def v63 : Nat := 0x1e9fb705a6cbd8020f9f1ff0e3001189c58f0203b687af0a8ad1258de001adc09b0003da9f3acf8302a6de9816aeebb2002ff1b71ff0fc4aaea10bffe80408a703fff5010291f7f75a83901b88da39c4b108ce99b301ea87e3019269e017b4a303c2a2ea7deef80007f7decf02c0f0d63bc7cc0102bbdde70480dbba0275ff2498fe18a49e039c73f503d4e60121dca70004cdbedf0409cee58f0001df003bffa70041a6870001a9f8ef020194898f2488a2011da8d738e4880071a7044f98bf1ba3dccc0497bd820401c3870925b7ff000be48f0302a3ff0406e687158205f6e3e016fbfda902a1dc778a0003a3a70214f6a70208fbc70828cddaaf0f82e2db209bc09915e101b0949c01f1e1c81caaba040881f7b70231fddf0482ba8365f2c60213b487030cc2ef0101bbdf14ef881bc5fe4eee8b0212c1bf1ae5e20395bc805ba902c8979102adcade0105aca6d703bdc7c909e5bb8235f1dc769e94031d8cd70395cb0328c4f70236ae8738a0cae10102a0b79701a9fde10210aca726eba90036e3cf70f6da2a979816e7d803f5e992001081e9f70635fef70295f7c102a9efb8738901f7bb9938e5fd01a8e0d001dc992f9c8e16e3bc0202a7042080ff08a6ff890902a6a1e7010aa9c09736b4c0b7d9
def q63 : List Nat := eval% seedRows 128 0 v63 []
def v64 : Nat := 0x2019ebfaf0041d70040d0df01beaa003cac8f010183a743d8ce0008bcaba73dbe067f93ef23b3c31fb4931493d915c2ab01d2a4890524d1c7020197abcf0388e4a1031097d4af08c898a107f3fc8a0007f497050fa1cba70002d1ef063cbbf7418b001fe6a7004ff2ff0390bdc80101a1bf3ffefe023dc2970e42bbef0015baa7051a90d6a763bfa90003f7f49f02fbf4f51701c0871042bfff061fffff0904e280bf01bfe60fc9d7169f9510e5db2e96fa1bac862bf7ac11f48129ffd91a83a40604bff70718c2cd870741ba8f060587ef871784b25af39114dcee043b9ed71cded1000db8c7012bd79ef710a49c0105ffef05c6d2a60001f7a99f2d930810cf017bb702a7ec81003cff0185d9f208b7ab30a3890b088dff0105d19701b494a20454ecff01bbdb32b9de062faccf02fbffba3eba8305149fc5df06e3fd890801e7ff3c8f840240fc870603888f0b3cedf700208b871ef8810502bee08715b280f468f692038eb7e2003db4bf5bc2fb018afe0003ff0201ee973cbb89023ef0d70013af03c8f8003c87c70a05c2bcef0ee6abea05b7fcb10211f8b70188ba02b1f8ad05829a04f7b617c5ea69d102f79ff601d1c9020181870c02f897101de7ef39e0fc01a5f5864996070fd29f1295c10119d1a7003cfb858e8f
def q64 : List Nat := eval% seedRows 128 0 v64 []
def v65 : Nat := 0x46d5fd1c8fbe25a18e0545c0df0132b8e746ad891cb89801038b9fe74ebde00101c6b3df0344e3970137dee749cbba3ef0a216a9f3830bccc6d10624b2bf04239be70195e101ac964c86f30604eaf4e744ba4ff002a60006d1d70318970301ccff14a8d70423aebf1298c80344b78f0dce8e0346b0d702bfae010ba5f4870290d39804ee9fe81602018cdf46b547efe216bd8b0541870643f28f08dea526d4b402c49a32b5910b04c3ef065fbfbf2ef5062495cf44fd9e0292bee2022c8f0204828f03cfd1ba2187b31eeefd29b7c50189bfdc03aee68217ccba0192ec95083ee4ef23bbc807c2d79d0996eac802bbb7bd01f79b1595f539d4cb042dd48746ea811af6e823dffd0d9ff2e1018ed5e65699b8340188f302e294eb06d5878036a5ccba46c7ea01f4da0306f5bf0003cef5cf16a3feca02a08b0199fec115bc860202afecb71bb9cc02dac8d203929fa8018cec01afdfc601078f83df0121fec2bf238e05a18e8a0ba0e2f007a3b907bfccf607e0e18508b198ca24e7a3368fee002dc1d6ef019aa402f6db7ff5fb0122f7bf0208fff751c7d10d40f88f0841c4f70207fbfd9f010183d7038baa40e684029f99aa0284c9e2000adaa730dbdb0505f2b74ccf9a0141de92e0ff
def q65 : List Nat := eval% seedRows 128 0 v65 []
def v66 : Nat := 0x4ff95cc01018c9b9754c6920222fee7026ca701929d9f0472dbd7018a8fb108c780e1012ed6c703929b990503db8d8f2b85a00db7908502a5879e016a9c8708d3a604a8d1c201bf83c605bcacae01fd8ca004f68e06bb97ae0002f7ca8f1483e4ca020282b09f01c482fb0007feb5f70024b8ef05dba3d065ca0006b799870129c38f03e69b0607cb8fff08d3d79044f1f9001be0a70919a2c7010391c70c8cba17b7901ae09a020bd1d0d702c6ce9803f59905eddaa2020384c70034b48706039f03670308b2a0a72590b803d0848815e00298acdd01f4efe901bfd30395f301ba85ea0040eee7012ed38f0203e2bf013dad8f052fc70301cee4a703a6bedb15cab7c901cc8ec40101cccfb703e8fa048ecdc8018fd203ab87f603c8a2d9026ab19f0111c0ff97138e005297039eb60047d69f23d8f205b3e3b101a4dc9b030becd7d709c6f6011dc8c746b4830008c6c7e77097c224a48125fcf803b2e9f90a5db7a7010fc89f01ca92e80180edab30921fe2ca06c1a9a801e5a89d0546c7c700229ea70903fdd7038a9b0a19e38f0805debdff14bc9a5fa28a20b9af011cebdf45dde40014adbef7018aaafa06ccd3a8051bbaaf08670304c2d72695ab06c0d0c260c9a906c3aad210c6b26382d104fcea910ab8c0e0068cfd880faab9f907b0bb82030190bf47bffdd98b
def q66 : List Nat := eval% seedRows 128 0 v66 []
def v67 : Nat := 0x1038cf70027c5cf7dd5068cbd050190dd870139ef0489cd02c38fc30e85b607e5cfe035cec0854ebd35deb61789900691dbc1002bfee8af0df6b8b201018d8e9f0202eb870894de064c9fff015ea0b7059e0201a9d6af268380b50deac1038ef4fc015780af0253df0289bbeb0629a1f28f03a1e810e4db0353ebd701f690d901a9deb206f7c8dd2b84f9032ea4adef3eb890c3000fb707bb8bda0fd8960999dc18c8e813e1c10293eb003ce1b70070ecff02cddae1029bf2b806aff1030e9781a767c4b079d80209bbcf09e7c5029fc4be06c312a047d5b20680a5c248aea91393c3aa14e2badb000393c701a2e20024bfff2095c20305da8de718e4d8ee24d4fe4bbaeb71f0d003b1daab04a5a804949ed616a2fa0acbae0ea7c0239acc0a93b5021a8da48f0142c5a74abe8be90ac17dd9fd0c01b5d726859e2895de028e87c361ccfa69f0ec0f8095ba0b41f7e71d94987d8899021e8ee70ac68007df85ac0689d1e904e8f6c802a69fde2bd8ec1de4ca000481f706ac88012197ef0404d1df071dc5df29b0ab018be1b103978198010198af509d9d02adfb9e0020fdcf018980ca049109d18cc00283beaa698b95044dc5871ae59d001193d6ff20b3c1018196d43f98fd1ed7ee08a89906039f03189c874d9e81c1c9
def q67 : List Nat := eval% seedRows 128 0 v67 []
def v68 : Nat := 0x121fc8738f8f80104eff71bc08b0304bfff1fe491071fffff023ebe8f040591d2bf5fe1ec0989edf00003a0a0870260e7c70832dcb76edb8e7de18c0401bfa744bdee011e92e701ed9e033bd3ff017ecf5397fe069cdb806f82c20159cf030fffffa7015d86df1fdfc60b13ebff0103ed909736d58b0801beaf076292df179fcf07018bffb70818f6a5d7309bcbf00504ae9f0201b709588fcf0902f787022c88870306f986bf067bb5a70660e5bf01019d979f5ac1d105c1bfc144c1b15cb68b011cc589d70160978f012aa2f707fbe6d602c4d0f505b594e957f2c20282c3d9015bc28701a6cabb01a3d5b03dfd0128bdeda702abd28102c4e58a1ca38f0109eeef010bfee728b78001e4f1c904c5e1c01dbad3c107eec914a6acb859f1b305c3aaba09e3c8a10101af8f067d81ef3bc5f322acaa0195dbab3de8bc062fef03b79102b9ddc63fdc810482cb0348ccf730a1b83794e80102ef05c594007adbd70c81c204ad8ab901fbac811995e9c9010fa6efd726afb79641d3013f040188f4bf0f999001028ef2bf55ed9e0103d1e6c759adc407fe8d0102969ae7019df3eb0c9fbc07bca4c10359968f11e4c9da01889c92019d9ebe12b884b92decfa1ee4869006ee8608bc06848be1079ddce8081f9cc88704fd888a039fca9e018085e0017dfa9f0001c4f5ef35e7830757a7ff0257a6d1908f
def q68 : List Nat := eval% seedRows 128 0 v68 []
def v69 : Nat := 0x58aa60604e2b9d7010292e897015e84e70018ff0227a705b0c30061ff97018d92c961e4c9043c90c7036fabcf5a98b105d4bff907d9db02b483c2018d99da12be83a80acc8af1039ecbb1139f850167cdc72483e202f09ef201abc7d0006389cf01c299a35a9ac02bab021f9f9f011090cf12f2f80282a9fe020193eea70203fcdf020bdb8f0506dcb5e70501aff89f01b49ea207d88118c0c201749ca70b84eded0d9bf9d10f9ffce00506b4df1ffce60409d2c7083695870398e5020aa8ada75c8680079bb58e09b997c205ffffb3056488df050c8dccb70185ecc006919e54e5f030e2f08008cab0057a85a7033fa0e718bee810f0a6d202048cdf0151c4a70c0d96af025798870014a4a2e70210a0f9b760cb73f2003dfce760c78b32dbb83df7c6041faaef108fa30309d690af2c80dc000195afb71da895ec03b7c2ba03b8fac90395cb0201c9a2f725a6f36fa6a1010ce3870302a1da8f0196eb8c2ffef118f1a002ba8efa2f80e9ea0207cfbfff23a030fa8cfa51ba8a01d6b2d90201bfd75599ca169d92935feaf201c4b9d57df9f001dc80db0189bfae00018bcfcf01818efa01fee4e90787e90e848ce81bf2f944ffd85aeff02efea661dbed08ddc6a8010ac492ef01b7f88901cfe5916295fa01debbf805e592010183fdf70201a18087015ffffcffff
def q69 : List Nat := eval% seedRows 128 0 v69 []
def v70 : Nat := 0x59b0f21ecfaee970eea202d0dba8369995d302abb3ac08cd96db3581869804fbb865dd9002e1deea01df81b569d26faf9c0101d6f7018ac2fa01aae9e9016b8eff042b9fff01b9b9012991fcdf000996df03d48004a0e2fb02d1ac800003dec5970002d1c4ef01258a973ffffa0bc0f1004493a70505ffef0586d4b90a4a81f70405f9bbc70aa087b20202a7208c8f44be25b59102069ebf17cce6b80ab395a90302b99cef0190ee810496a7e5020198fdff0106b197021da701fbdee934a1d03483ced906c3a90646b48734e5d91dabc5f20501aed769c5cb42c0d30dcddd081ad2df07c6fa83086af7c726f6a612848f056b859f25b1c9020ed5df0104aef5e708f3f956e7d40003cec9e74db59040cee90da1b39026ba870201cdf7df01f68520bdc30c3fcf020aa4b2cf0004acf6b730a1890be4d6a9329bdb3af1de032399a70252ae9f2b8cd9011df0bf0bac8337d5fb0001989ebf0277efaf0041eb9f09059de4ff019dab9801c8e2013aadf714c6f9062e97af4b9e8101b198e10286c4a20009cdaccf16c0c932959114b7b80108e0da8f0302d387398af802f88d00018fa700128dbecf55fe982ca6d00490d901ca84850842ddd70fbb8860adc33dad8b072fc70106ade2ff0009fdbf63ce9901abb3e51f93990110d3af01eda5b102cbe3e005ca8ab066c3d209de98a30a91b1c8022a87f5f76884c3f0c9
def q70 : List Nat := eval% seedRows 128 0 v70 []
def v71 : Nat := 0x50fdfe2bd9afc50316948701bdd5d6069aea8802b1f8f2778a018ef30bf089006c8f8705f7807c96807299fb0907f3ff0573808f048185037e87080bcd8c9f01e4a4821aeeee892ce3f00796a30208ed8f0cbb8da50203b9e3e73db291010cd1ef0705ec9ad708d49006f2e50686b519f7dd14e3813dcd8801fffd0384808d0539bccf41f2aa3fc58601838901e7e1060b82e1af077d85ff0125b2878f49f1f902a1fef903a4c68b0213f70501b5b5970207acc38f2a9df1900171fef70206808700429eff2fffa505ea89a80203f58701a2d29001b6a590058a97c203d08b0f9aa291138908d7c107b7caa33f9cf1188688e902a3e98008ff8eb375f8759de804d3c6040597cf3e92f10176cdf70496b21bccedb11fe2ab0340cbbf0119ecef7aa8b802cbecd0057cc4c739a3b802e6ec8a1e97fb040787b760e6fe0acec43fa8ef9a14a3a9067f0501e7e702dd930362b887040fff070ec2c705acb10135809705049df70af4be9e2ebaecaa01ee9124bc81000d91f710b7c8026f9bb2ef02a60de1e1f50feaf6e505fdd2fa1cf4a5a860c7880184f7a063ddc811fa9a03e7908002a49fe00e8ee20cbdc09b61c2d03787b13493ca0b99bff10d97911ebcea036abc9f001ec8e70180a6fa06aec9b5059097e104ddc0d50170fea9d6df
def q71 : List Nat := eval% seedRows 128 0 v71 []
def v72 : Nat := 0x1bb8bec08a58c07b1dab10301eee2c7058685f10ce9cfa9050f9f47a0e50180bee50214b8a79f0bb2a6db23cec5bb2ed7e5fc01baa3e820edcfb25bf1c5f8012bff076eaf24fdd559e88105f88d08018295f70197e4fb01e08d860903b68f0504d1e7097ffdf7000ff8fdbf2592a25fc5e10005bff4af01e0c4fa039fb0e106c0eef104fcb19304baf819fc0be5f10033d49f3a8dfa01819dbe118495c80001bc87a7003dedc757ac7bf7900203ff2fcc8d082d82d702a1b1b50501c3aa8f0186ceb90107b983c7050183e2e7001ecea19f0fd8915684d811889fa20893f60110e9cdaf1dcec2eb0202dfe70304b7017fdb9f0785c5fe0479d8ff02018592bf7985c10501e887017f9faf05ef8301ebf6930932deac87048dbce804e891d00201fe96bf05bce8c10745fff70c09c480a75285820458b2df10bfd60a2ba0970175e6e710b3d90a47b48f0003fe970131bc9bf70c089bdf0790850577e3af073ec4ff0509c2b18f02e9ff8961d6c810a396088ab208e0c7f60183f38d4d8387a022a5920cd7a8b127a8c202d7c18a05f6e0ab4e80d54dfc803cc99105ef820591c101b0b0cd03829e9207059daf8703a5a9028dc9950201bba5870226e29ae70ee4bbf80705ffa7035ef6ff1b89f9043c8087034280b70b02f3d703058c970b74f7ff0004ffff047fe9ef33da99037bf7fcbccf
def q72 : List Nat := eval% seedRows 128 0 v72 []
def v73 : Nat := 0x5029de7040ddecf0a2fffef0757d38f013ddda703f6f10cc6b1c97388a94cedd1018183a90ba293bc1ee2c5f03c9cd4d00001adaf05eee304921fd7e10059a6873ec885030ee2872f818b0016c3bf3f93b9043de1870f86d78125f4930503a897037ef1a73c8add0501b6a4f70022fe96f705ca8fd90de198c80da1aadd0105e4af3fdcca0644f98f017aef0404ef8f3eb5cd0106b2bf000d96e70afe8d099ccca5020182c1d729d6a50a08f79f0506b7876ee19e51a98b7bfc9201a7fc884ba48668d00a04ccb1c713c485f50babaefc10d7ab01018299c73de6bc0101828f0039d7022ad88f06279f8755b3b40341ecf70201bbdf015481af0516d1ef6bb7d0019190f83de5c00104f0f09706018cd0ff0002b2cf0541f7bf049d8dae02289f01bbcbc90401c2bf51f4f10a29c187004dcd8704a2cb2bfed501db9efd0308bbcca71cb2a904c3b661ecd0057dafff7afc8e1691de0631ed8741bdeb1ce79b73ebf20bf39ec50bb7bff006aeb6890001beaf01149e87092e970101bbcc8704b6a5a029898a05e8b07cb6885ba90ce1e0000183a3df63801ee09ac504b4806cf0ed29e9da0604e4f48f010c87030296a70379f4df027796d6873a8f8904b6be0301d8ece7018dd6ba01879957a78006d2f1f506b786032cb79a87004cc89f0540e4cf000188a981d18f
def q73 : List Nat := eval% seedRows 128 0 v73 []
def v74 : Nat := 0x2ec3bc329ae0028dab8001f0b319efea02afb5f91d97a004cc9ada019ce8824db3f508af810494e1b202018ec1871acb92881aa9efc801d4bdc006a1c18201fdfec26795a416bc910dfcbe75c2fa1e8dc346dff2033399df0aa5dead02c89da60178e2bf019f86f80015a1cbcf25dcf9905fd0846ce59633a3890214d8a7030edad7bf02fe87860af8daf603fa97d001cecb0327f5ff719a8106be9eae0224efcebf0299b8950c94f3a10118e5a0e70aa7ad800188e2d1000c92ef0ac8a2e10108dae70186e49e030198eda734f5e802039f03019783ef0308f992df0303cccdaf0e93f0a203d9c8ed24bff601cfe1902c84d503a3b2a9000e88870106beef00018ffde70012c085df11cb99980185ed86040edbf6c703b9bfb1539cb00da5f2ea00179a9701aed449da41f8a810bed302ecf7da0401dee18704a090da05c1e8ee32e89a85088ed3aa000184899f07a09105cb81ce01078cfae7000197bca7074387e7031cf087051499c8c700098ae6c705c0e3a001cda97fd1f409a2858a0194ab9e018ec7b6019384ab17eff9a907598eff0197b5ae13f5a8aa4ba2b908aff1e8020d99e703e3e0e20280ee900bf8f1a840adf00196e2ed0103b6a1f70d06eea707c0d30b26ef0a78eaf70f11b78f0247a9cf149fab043de5af050bc89fa76bd9b266b6cd0b8ba8e9019f84aa1fe7dae6019188f5be8b
def q74 : List Nat := eval% seedRows 128 0 v74 []
def v75 : Nat := 0x7e0aed743c5a4fa0987d40276e2af04f38b950102879df707a388910ce119c7cbd0268da7ad01b0bab90afbddcb04e9d2e80faf9fe14489fce201f0a2de05e6cf8801d3c103bddcb00cbeafd97293a90b01fd82bf0743ffeebf05afdd8a01d1ecc005f183fa050195e2f701e89df1002aff028ba2d9050790ef0301a4e1ff0053df55a4ce01fba50202a1cd9f05abb4e10fefcaa109c3da18bbc554c2c005c4cdc271f0d9e508cdc80001a0eddf02cffd812bffc953958afa01e6efaa1cf182b40a019ff70201d6c70201bae9d70043a0a75ca0be0ad3ac01a5acb50501c0b7b70c439c974988b7a308e1999b01aed7f801a6de02cdb60490a8f101acd89b3ac3b5d0528fb91681c1c30105b706c28b0295909607ffe80398b2882eace7c132b5969005f9a8a301b4f7d105d1c9e6018c97adce6b8a2689c10a93d116a587d112f0e19e2db1920063ec871287db058088ab35b8ac890128d4a39f05d2ea074daf015e95a73083aa0da2bb0ba4a281339208deee29b4bdc407c5ba9e4896e068a5000aa5e2a701bb880b8da1050181c1bf07a299c001a6d944c6a111dd1baac070fde533fae4fa0101968a94df05b0e8f20f81e07b89c131a2e5031fe5848f0183f3b145f7a201ef92a939e1c82b93d6d20591900201c3ff019be0e4d7e8
def q75 : List Nat := eval% seedRows 128 0 v75 []
def v76 : Nat := 0xaa3bcf0088a89f50324c70788b1d6020ccdef8f37dbea0402b3a1ef40e3a214fba903cbfa48f7b60b12fec6af0117f099ef07fca001e1b1d101c2a6ed05dcbcf65af6cd029eacf379faf80204bfff010f021fff010cf4af040184e8e701b7e0288bac0301ffef0304828f3ebdf50407bfff0801b5bc970440bf870103fff7001bfd90970808899ff7011fd097019cb1ae037c96870abbd803b18296020fff0104adef027bc29f0602fec748fbce79a7ee02fbda3d80ba1dd4f30ee9baeb0301b4f0ef0a5da7bf011de4c2ff01b2d60001bc84bf3ebf8a0101bdbd870004cfe6cf0b01f3ddc702e4f5890d04baff0303cda7048898b30b01b7e28f23a189d412ffadb85fdddeca020ec6b3af0701fec49f0601bbdf0c01b8e4cf0702b5f6f701c0e6e80af2feb2659f9004328dff3ac68ee601b7cefa0eb4a5980401ba84c70043d7ef0e03ff0a01ba9caf0f98c5ee01cabc8202b6d5ed0101b9ff8f3dbd81023eb4ff019494cd03f4e2c90157b0dc8f01ba87a9048abecd03e7d4e806c7e9c102a7f4e32da5b2a14381cfe65384f805c6b3f60d900bfaebe90502f5e701f8c3e101b39fe97eb5e9024cf49f01bbde9b2edbdb03e08ddd01939bc901b6d08026b8e2030282c88705e6c605948105c08b04a995a2119dc90317bf0401f6a0ef0301bbdf0305b1cfa702b280c841e7adfe01b98a08a1e6ce02f4f7bd04aeece30201b4b282ddbf
def q76 : List Nat := eval% seedRows 128 0 v76 []
def v77 : Nat := 0x11f90301a1d70124b0c3ff029b8ca01fc4c7040493d9ef499fdd0001f1d3af0ce1a2b401db8bed6f96e001a5bca92491956df08208fd82f90ba1aa8e01b0fdc9065be3c701279885870002b483c701fae9a1029d9cc42599a3bb19d6c5ea139f8ada07f69c96010a939f0a05d2b88701d6affd01cc859969b1d80185e19802e2c3911491e2b825e9fbf011e9a7890283ada00cbbd7a80403ff5781c7080bcc86970204c8e9970476a8e757aef5064d998f0301879cf704109cd7d73dfcf402e697f110fdb9e821b2f4e11eb797900a0394ef032df7a7032ccb9f02a4ec040ce3875ff2de09a6d03ce69c011febdf53e0f00699d7d80ebbc3a90e88c6000ea6e6a701ace4f511c686850889ea950001c0a2970480a9800182ee96ca0def80c811d9eac60106c702a890b10701c6aeaf0001adce9f0366d2a70820e2ae9708a3c0ae0afec10112e4c7bf0bf397e63ed980031bfcf747ccee1bb5a00002a1d59f37f0e90dd3a22b8ef10404c79fa70491cefa0102dbea8f00038fe7df05d3c8810015fcb70342808703018487018492ce0131cee7001e9eff01de983ba5eff505a3b5d00001cc89870b83d2e16af8a10505a1f5a70590e9c05be7e0f801c18e907581d89e06b9ed01bd8fca10f18b02e8b9e61ef2d218e501c1e1ce0827d0a4bf0693d09a042a9f02fdfe940282ab9205d4f53cdae97f81910046b3d741fdfe01c1c5e7e4ab
def q77 : List Nat := eval% seedRows 128 0 v77 []
def v78 : Nat := 0xef78ba009639697df7287ae16d6f2021a85c39f13e19b9a74c5ea91018ce2cb8639a4c933b6cfdc02eaa601e9f3880cc18bf81ab1ed8801dac48101ecf18114b7889e60b8f015bf9275fd0181c3f010a096e51393efcd0994ac8502c5b48046d6c05cd0c945e6e10897b49234cfb3f059a1fb1d8ce104b9dbf802b7b88903f8ad59aed4e5289a9f9461bfaf99000fcedc97199109d7a2de0da3e9fc07e29cb13898b29176eead06f2f1ed6ae5f167eb83044ab74b9ac510f7e9e007c8f4e90acfd101b48eb10561deaf010190e70077e9ff0192a284012091f7d70001e08a9766b4881af68d06c8f6c42fefde2592d8ba5788a201b79a01b2fa9e108cd61cfee314d4bc8d0303adbcdf0ed3d90001b392ef60f98e034ad7df73e3ae07f5c6b101aac7e505ee0101dfc3b77eecc86aadafc8018ce90484e39b38ae8ab90101be9e8f011896af02bfb00168dbef1ee789019d938a0985dcf101dcf6fc03c087fa040d85f704bdbed5011aa6cf0408daf7870da29109a3b4b91bfe99ac03f3cfe515abb8f905dfd6a60799f9c252abe120feed013fe70301b3a08f10b987b501c3d6e901ba9e8612c7e32aa48e04e6c195080ff5eef76acfd900398baf67b5a035aead2c8b02c2e7ae2ffde101da80f502c0eeb0011184ecff028e918001078eb71381cabe01d3ac92f3fa
def q78 : List Nat := eval% seedRows 128 0 v78 []
def v79 : Nat := 0x46d5c855f1e55af3d5005793df0487fa0001bbf3ff01fbcb997a8dca04629698970403ff1fb4cf0743c70515f1b4c704c29eda21a3e902db81fc0119a8870301f7f701d4dac41bdce7050feb91cf0ec2da017ec291d714cde5a920dff8c201f2a1c802e3c3843bddb30301ecddbf01ad93c005b7ef0980fc8b013cff04de07deed02d696a00003bf89d721829a06c8abb201f3b9ad03c78fc01d84a006ffe1f803dccab140c5f40450c4dac702addcad0cd39d8403810ebcdd8c0f279eff0202d0bfe702faec9c010afbef0229d7c70401caacdf01088f0505b6cf8701bdbd930104870397e38a66adccfc0103d4e7d70201efe6af039983a4016b98c70301f3deaf088186f30247bdf0bf13d388b001f086c102d5afb408c8f1860be9a1e802c28ac10136b0ff059ddc8936ef9e3d9cc8011caf096fec8700018bb5970572bfe714928294050f9f7ff0e672c6ae000188c5d70150abeaef01f490cc01d4a5d60390ec8801d6a802f7e09a6a809fbc02ccb3ce02f9cbb901e5f8a00485a09a0403e5e8b708e4afc905d6f1881799aa8a24f9f301a183f901039c8f1184eefa2af7cae101039dd6cf059ec5bc1ae5f80113ea93c773f00388a9c80df5c8aa00299193976ee7d201c5ea8b02018aece705d0c0ad0401ed8f8705ebadf96e9fe801c2c5911584f27ed1dce80203d3d70401e8df01e7a68d0996f2040186fbf701eaf6868cce
def q79 : List Nat := eval% seedRows 128 0 v79 []
def v80 : Nat := 0x606c8b71bd9d2628cf60402a29fef0009d9beff0004a0f7000d998f0287d7f40d9692010183b9af0bae859c03fbfd0a7cb79f01918598000183d2d70bdcf5048e9ed603a2b2b00aacfefe02e1d1907bff9403c7c3ee023180ef019092e560bee9029fba01b6f1e030a2910cc6c40aaedef60daec6e311cf950602fdd0a703029888af13d68ad808d9e00cf391a8020bdc870412faa3ff0201e8abd76fb0f10502f7a7f738c6f7b60cace7010a9db9a7031f0304c4af0401f6edd28f01cbace00dabfcee0458ffd9d768deba000fc0df2396a457d7a50046af9701c9f4ba03e2b2b6079abc88007ff70fb4e68b4aa6ac02bc92950202c7a19701c38f8050a2e6e101b9e6cb8643cc88d001b7dcc783119ef70cb49601f5d3ba0c6aa7e70199c4ab010697ff010480e58f0e01f596cf080283dcaf2280bf9409acf43be4b008b193e9002bb3af01dbb6c50bfb85069cfba360c9f06efe8a08048dff23f2b60302b5bcaf14a8dd98010adcef0385818e02f3da912286e2a506fbbd8206f3f7830184a3ba0002e6ffef05a2bd0e93edca022c90d70a36ece3a70398cbb0058be2a072d18224cff0930ac2ef0c93e275e9b01ceaa0cc3d90a4b10303d5970201f8a70101ffbae7001080bec72a8b8e01d48aa401fc95ca0305d4ff01fe8fde6bfae502f5fcad0165b9f6e702e59911edb8cc01fc8203f88df8070af7d4b704c3b9ed1103fff70a7e80870701fff9f8809f
def q80 : List Nat := eval% seedRows 128 0 v80 []
def v81 : Nat := 0x11c9f39d01b3a2e95de0812fd6880394b8b003d2f3d80119cfff01019ed8a7678bf4019db2940a018bf6ef0df6d9e002a9f4ed34c4a85da997bc0001a6ef8f06bdf6cd10bdc3ec5783eb030b9701f496ad1dad8db11484b90045cdb3df12acffa20302a1c702c69d9807b4ff98031887af01dbb280002cf1a3a7011fffff0194c3c867fce20015ddcf01a3aeb437d3bf9204d3a9d80ed3870107d5cfd70280dea40010dfdaff02a193860006c3c7cf0a9da6880a2d93f70d018289bf037096e709b7fb0516f59d8f12b2c016aae103a1e8830ffade0293c5bc0189b8ea15a891a007e7bba600018af2b751d9ab8c012ba8cf0752b5df79bcd50725fddf018ba6c60270b3ef0004dbc0df018588ed8002a13fb880f002f3e2d07bd1dd189b84f404b9beb104cdf60da69a01f4e5be01609d8f021dc4ff019bde8804018b93e70181c9a804d7c4d60299e2ae01cc840d9ba98a0105c4eda703b9e6c31404cccf06828bb31a8bfa0201fecfef1db851b39a5b88de010484b8a767f3bdaa1ac2d8cd7ddb8d060196e9cf03ac8d000189f5af020caeaf01a7989202ec8b900ebebde109afcd0501f9c6c70108d6ff0af19816f18a0101c4818704f6a38a0aa5a90a31db9f0b01c698e70222caaf09a8f2b826eeacbc0019dfffb7040fffc70a01f4b38f6d99980107a7bf011ca1bf011599e7042deecf044ec1ef34e5da06e69e2299b80287fa0299bff2e6fe
def q81 : List Nat := eval% seedRows 128 0 v81 []
def v82 : Nat := 0x7cbafe0103f8cdbf019994a1ab1ba381a40298f6a5a968cfa301cbaab2068ca1a8059bbab2039d10dbb4f90138a7ae9701b7a4d1019ffca3018fd3b9e832ffb7ce08fde103b4e20b8da70aad028ed1f2299601a2de0416ef92870201c88f5ea1fa9103b8858202cad7fd6b85990b88e5d6158cfdd803f6e0bc028d9b60c1ad0998ab0218e75280880466a6ff018099c7980288ccb201a2b9ad01f395e8a1001cd9b3a70dfbe7d047aeea3fe3e6cb16a80101abbf0287dd880016b2b3bf16f386a013b998ba1bc2caa95deaa1029c8fb504b5bbbd058c950da6c086050fc5baf70dc894e806e0db0eb590d90a81e4f41a8fe4e02bebc7bb0bb698da06c6a491023ce48f00079ef715a9d61beac563d0980401f3bf0195b0e80192efc00672b0bf168e8cb203bea8c40282a19602afd38906279b92e71be197f60134cec0f7028dcfe932ea80558aa60be4ad8a07adf5b2108897a20201a4d70020c886d722e3af800233b2e5ef03a1a2aa0592e9cc0347858ba714f4eb8a18a1a1980212b4970104e0c708c6f837c78b0202fbe7b7012d9ecf010282efb70195878a18fdd1c114adac0fc4d68014f097920199fed1075484f7018ed5c816a0b56592d10adf910101bb879f03dcdbed02198899a70df7f8f90cc6e4b013ef93f00202faacff002f8fc7012da4e70001deabc7018e9dc42bffcd0119f4f8af0693b3c30195bab33e9ec202ab99cdae8e
def q82 : List Nat := eval% seedRows 128 0 v82 []
def v83 : Nat := 0x1af9eeb3023fe88a97010695df12bdb502e4bed37ef29e1fe6db090c9be28f1badbb0406e9ad8704e9f5c3639aedc0020386ee8f01c2a79bf90203fff71bc8c0921886b70a05c6bf149edd0711b5cf0102e2fbe70401bbc7020189fbdf1002f5fc9f012080f6ef03b0b9e00191b3afd90816d9970103e4ebc70d04aed0ef02fe89a019f8f3dd0394e6b804e9bded0103b3aabf3cbbc80001f7f70301b689a88706d19ad90b93ed18cdc803ff878605bbe3b555ede7d9469693d815b996932eff8fb019b895f522e0dcb1030c8f8705c0ce0405f5f0bf68f8e804e5d48d0dabd4fb02a7dd01fb8bfa0486c0d10106ccf70495c68801cee8e11680a20603d9d8a7021196af8f67b3f7f01ad0f7f513d1e391089ba9ea0006a48aaf01019bfbd1a701bbfbc301a4e3e806f6ef940001bfe6a70dc0fe02cc8280050ec794a70407c735e8e50dcff30486bcc607a1d1aa069f80c00102a9c701b6ccf020e5e3f062abe5ce33f3eed91aea84a36682aba115a7e1d5039bf51983cab017f1e50802df9caf0793848e76ea9cc102a385e907d786f1001793d5df0303f3fdbf0504b70a939fa60902d98c9f020e89e0d72f899ae001e6adb1c305e5c80daefa05c08d05f3b8e101a9f7f2a468e5e02bc99bbe0da8e2c804ea8610ddf60903e9c2e7002bf4af01a9e8da5cb60002d4f0d70ab2ab02c1c8c10001a8b897002bfed70196f6d5e10cceb28501b789a101938e8323dd0601b8aab5e705a5c3fd02cf9faabae9
def q83 : List Nat := eval% seedRows 128 0 v83 []
def v84 : Nat := 0x20cfd80970401e5e9d7019d9ac40881b1d018bae30b0195c8970101fffbff021ae7b8e7080394efaf01fffe16dbb50302c6b7cf2783bb80000188b3d70038f59742d3c5a103d5b3d139b4e1b0010394ef007ce79f0139dec70c01dbece700018ff9ef2eeab00ae38b319c847680be01fdd9088b93b011dfd0e10cd4dbcc0222ac9dd7239fef8514cbe5bb03b48ae40301fde6a1af4a85e7b60018e70202f2cfcf1d95be119ece0a02c9faf70301ffff0042f0f7872882b810cbc2b013e2893ed7a7d10009d3ffa70b01b890e705efa88b1492bddb0bbb8aa80002b1a3ff050195d1bf8f06e0e98001a2e39c0395c801b8d6943a8d9d0109f0b5af0297cc9601c1a9dd01e9e4ae8b058bfee004d5e99e01b6e8a1b905ffa60787b00b97a81fff8002f0d1f00102fbe8b70392f1fb02d3d3d02c8c004594accf32ee0017ead707bfff890ca0dfae08ed8ad404a1adca0ac0c10247f5df038582d664e7bd010385ae9f03c7bfb80004b2f1970bf7f9991097a2ce2cff8eb00189adab04c689a91bd8d4c33dc8d99c08cce924abb5020a91beef06fcd3dc23aa9e0398eaa001b6fec2248cdb7a84950d01fc870341fff741fffd0801eed9e70d9eb302bffd01018dbdd701adfbc30403fff70512948f970917bf24c0cca102e89ca601bdcc860bda89e4060585a6a70202fad8df05f0a6f9042ef8d74b91d00102f79f01bbeef03ed8887ecd0701c8a39f0202febaecb4cf
def q84 : List Nat := eval% seedRows 128 0 v84 []
def v85 : Nat := 0x4bcd90129bfbf0195c5c534e7d48503c28cfe0fa081a412b6b1d906fef9c10f95af8c028ca6c51bf8b6e65afdcfe803b7a8b8028f8d8ecd01b2fba3c80014a6e4ff0bfca8c902b683c50003bdbf9704ae978006f3b5a0019f9cf084079cb4010fc7c1ff01039d82870e90a1f60accf8b00aa6f7c10f8fa4c90203b8a77eebd802b09489020193a68f0415d9bf0902ea9cbf0041b5f087003cac8702c4ec830afcdf010fba80d74aeb869801b5adbc069f8b91238c829109f9a6be0381f38c0101c3dae701bf9aa00193f0bc020ba2adff0d82a7e502c6d2d0020293ceb28737b290a80017839f01eeb4ab6dfafc0134f5b70283a2800517ffcfd7000790e2ef050bbf080cfeb7c703eab8d30ad1989e02c4a183029dfe050dc8eed703a4f8e136ecc9a01ae5b6003dc9d0970ff480aa04bf8523edb101b4c4d527a787de0001b7a8f70404b4c1f704ecbcae04ece1b803a6ca001f90d5c70181ef985cc4b04cb9a405aecef902c1b5e061fc9911f0912ba6a1c8019df0b003049f086df8cf02bd91d26eedd6c83def8a01a3f0e4010690d3a70298f88c018fe3f50003e5a8bf06e188e612dffdd929c5950107e796af05019986d74fa0d208d4f921cde02886f3b9038288b10001b1f3f701a1c2b2b42997b5b02be5d7ae09a28cb6016e8f010389fad70a18dae1df01c1e6a20001be8dff07bb8b8501f3b9a9001ceda787018ae4d2e10986b5a5000a868b870301fc87039cb9e2ffcc
def q85 : List Nat := eval% seedRows 128 0 v85 []
def v86 : Nat := 0x3f795de01cea4d801c8b0c39b0401f88587022fd083ff04f8a9e804dcff931fb4d2900602ece1c1af088ef3dc07a7dd021dc6eec71ea1e303e7818d0bccca951ba5e4fe04ff9ae80386958b03f180f401d8979cf9070ec6d70af8890073af0004908387030fbfff03e0bc84001f84870303b2f1870203e7f70903fff7f749d6c60001acb5df031285e48f01ae8da5ee1cc19ad30029bedcd71bf6a5f807cc939863d4baa30796afd2039d05e9e8e33a8acae919d4de9c0bab880307cc870a7fc3ff03f79df8040b8192970310848701fbb3960103e08ccf2a9ff1ac00148bff01ebf3f80203cf9aaf0eace501e78601a4a695a409f78bdc0283a8cd01dec1eb01fca5d915f9bcab0301b0bfbf870598a8811a97e30a86dfb10efa80ce0ef2e0078abecd07dad402e0aea51fc9a9158085d402a1fba611fceaa028d39dd811aac3c802688cc0ff04f5a0e62f8cf9cb1f88f3039ed0a024d0ed26ccd4f54db9dcc17fffce0102b69ed701abd4b10207b4ff0cf6c303abcdab0a8edfa905d1de09a9a2e80107c8bf07a495a820a68808a9dde401d3e0fdf109cfb1e41ea19a88032d999701e5beac02a3f5fe0077fd9f1bfcf1de0623cef702e0b98c0446a0c701c2f1c1ec039c2c84a3030195fdcf039ab9d80244b78f001ee3a5df04fbc1bf9b21a6b7880baaf1a80fbcfc49dbc89806e9f2e475fd10d8e02ceda0d106d9e37b828a0303c58bfbe7bf
def q86 : List Nat := eval% seedRows 128 0 v86 []
def v87 : Nat := 0x957b4af000380e701b888cd0604b49e870b029bbfef1485bd90014ed3e6f72ee9ccd11e82860035ffe703ca808c7bccf103c4d9cb7ffce13798e91fe1880101ac98cf04bcc9e935fec509bab10301ecf2ef01fde2c013d5f0db21e8b90004958fcf17bfce8d019ca2da23b60fd0a602cedcb303d1b59c01cf84c302b1d106e6c8b30321a2f7df08ce968004c5dc8001f5a6980002cbc70694d0be2b95c1ce22919463c6fdcc05e9858501b7e404a0bceb07b79dec02dca9d403aa92b43f89a36d83f4e608e8fca00ce1b4cc36e08cfe08c7e603b58880ba02d4d1a001d0dc93bb20f6ac0499cdd00786f7fd13d8833bf1f0c049c4ffc8060bb791b70301c9cf7491dfca5b97bd8d0032d7a59f02e9d9db2bc1d8be01829bd7b910e1cd910003f6f1d5ef6796dc0005eda0b70801a0cfcf0104f5dbb701fffd0b8884ad3ff6c8ae7be5b0038acdb602af8cb00fcab3f304dbf7e00aa6cb8802f192b301a080ad20efc1019dcba00582c09218a7c0d11083fde90487809a048eb2b94bec93d8030adbb3e70f9ee3b401048bc709d5968a18c0b2b903f9c0fa003ffeff7bf7bcf445b9aff03fd4affd0103f6c98776c997d801918b72b9eb0203e3c6ff0282cfea031a80d9970317fae703ebe9ae0003feb1af028095a501f5acbc010488acaf01d2f7db850c9e80e403f4c0a40fadbb8c23cbfc82082685f8a70b03bf89870003f5948f2be68503ff989c89fe
def q87 : List Nat := eval% seedRows 128 0 v87 []
def v88 : Nat := 0x3ceff1018ae59402b9d9b002ed81c90234a4c3c702c89e890799c9d24cccf9f0388cfe0003a8eea7369f809607d6a9db65ccea8502feb8840314a6c73fe7f39b06d0dc81458fa53ac5fb88021fc3ef6282900185ebcf982ef6e7cc02f983da47b49307018fc2868f5ee2b2aa3caaae0003fb87970037f29702b1edfe03fff50108f5f70408a2dc876ed5aba30ff4dadc7ef79004faf6bd000bc9f0c7004dc88bff048ec48d41ad94c40282c2f95c9cec0103bfc3df0102f1fcaf0035a8fcdf259ecf8807d5fd1dbec32699ebfe128dcff004bedc90000cf4a4e70015e283d702aae6d604dfeedd014f859bef679cbd820032bcf7ef33bbd49404aaf9d50704cc8702eeeba627ffd8027595a8973adfc0f90071a8f2df1bc4a5031da58f049bdbbe060996df26efd863afbb16f0c10303dede8746f5f3e90ec18526bac7a218cab1e303ffc7f401acb321bcf1fb2081b813c79ab30ed4e1f40506a7c48f0801e2dff7023bb2dcef012af4d8a70077faedc73f9cc3e3020387fac701afefa60002c3bf1da0ce03fbf0962de8ebe306b3c8a02cfea9d1048effb302eae8c802e98ab39b0188f7950103b8c8b70a978f019a8d01948bc336cdec0036abc701fef2de0337e2a6df0106b3d9a70205e7b29f030481bc9f01a0c0e07a9af801d8abe4b83581908b0501edb4d716deb47690a501b9e7e4000fa4a701eeb2ee0125e8bc8f001fffff0003bcd3ef12e98429cdbc148bf408e3fdde021efcdf0304b5ccd9828f
def q88 : List Nat := eval% seedRows 128 0 v88 []
def v89 : Nat := 0x1f2db974bf7e8b00dd5cbb017fbec88079e89a302c4c3ac0968bf08a0849217be0c8cf90bc7a8c2001fed80e702cbe8ebda4d81d302bbc1e5fb0891bb8b0deaf9b425c0938c00068bcdcf02a68bbe0016db8ba70283e69505dc87a937849fe80193f3c18508bc8ff90cd49eb5558ca902eb998b02d3a8c133cad6e802c2a8850154ac8fbf09cb9c019890bc0002a8bcca9f05e0e1dd2bffa4b80b10c0870705afbfdf02a9d5fb032bffd70302dfffaf06b4ccab01f5c3919901e8f0813dd885f00b93ec07828ba90b9ae28007a2b8a00002bc94ff05b7c385000be590f70410ddf7b742faa79d1fde81d303c2dfece02efecc021ba38f0304e1d6ef0391c4c808e2b9cb0002d5bf8eaf0171e2fad70afed405af80980205fff705ecacd80599a3de140ac0870505aef5ff02caa1d9f81fe30593fee853dc02dad5b99d7fb2d405b3f9f814f69be401da9a85805be6bcfb05b0e39ae430afd59a07d5a3950123aaa6bf014af4b1af02f89eeb41cbf2d40a84e608d4d90302c8adc08f18e180049db4840393de9278812af098880324bfff0001c5dfa5cf01bbdd0005eef71fb8f44ac7d9962483e401e694e462cec401a5aad9029ebfa601eff2f3ad128dc0a403e8ff86c038e5c08004b29491019aca8ad84dc105f8dae807eec29801aebaef930eae8d06a1cb06a9c6bb02eadea220dd86a417cffdb10393eb02abffee6abb90c8018be390bb0004ea8ef4feef
def q89 : List Nat := eval% seedRows 128 0 v89 []
def v90 : Nat := 0x4b5a906038ba3ef08f6fb22eefe01029bc1df02fcaee5000182d0b58764aa9c8308e0fccd31ac86a519f6ce50bd010d88f9871efbe103a0cd840181ace30926cfd08706e799e50de59d23a68ccc57fde80401af040287feff02dfde0002bee894ff13b7c7028dd1ad7a81ee19ddc2ad19c3d4e50302f8aca48f4da3fcf300039b9f9705fcb3dc02f3a7b8e20786b8b00bcde2fe00018aa9f1cf159e958018a6d2c00bfa80ad0c8cfa11a69ab202fdf7dd01cfe9a00131e9ff0df68cf8001af88cc724c00890de01bbdc8a1ee490980350b982ff08b8e4940194bbd002e594e803dbd84df8bb926d80fded108dcd0422bcbd9f0494bbe302170005fbffd702a3bf9d0a9b950501e0c0cf0705f3ecaf077dfc8f26adab9848fee8f55ea4990606a5fb8778e1e50502ab88ff16ff80b40caace43c1963c8f801aff9f0004f3c5870001a1eeff118ff9b005e0ceeb0003f48cc701fcfdb9007ccaf705c0aaae3bc583e8007a88fbff41da8305aab08d07f7f09401fffe128c8ff9039edf0e0ca2cf0908a4e6e71ec1d2010193f2b98741cfde9405ea97fc0002fcb386e7040cbf0005c0f2ef08a6003ac0c2ff0607ffe7c70a36a4e70540fbc0df02addeeae8022dddcf1fe8c41cd482f43daeeba309b9cfee0104c0af04b0b8e0000bfdbf000ff482cf038095014bb9ef02d59fca8203d480ac788109c8c7900db1b516a7d607d4bbf30008cfb0d703cea18b2adec5a001b9add6f101dca4a0fc002da980df05d9d68ab0cc
def q90 : List Nat := eval% seedRows 128 0 v90 []
def v91 : Nat := 0xf80858e0101d6e6bf3ac6fc0884e8e402de82b0b24bada19e04b3948101e4ec92b50684a1050af0d706c5d1a90486d1dd0201e9a48703b0e8cb3985d99e010d99e706f3b0bb02be95b60506bbc4870102998da7040fbfc5c71aaaf2ab47befe1ab3fcd60481bfac03b781806d8ad8db6bd6f1aa2dbabbc4029a808001469287cf0ae783020299d087020986e8a70104b2f70496a59803ad80820ca9a101238f000feaecff23d60207c0dc8f0837faf4b722d2de06a0bccd03de9ff103e793b901b3a4bd0bc0a2bc5990eac508b49a9c46cba39b0197c9ea850390f18122e39331de10c6efec0905f687029fcbdd07caec8b003a86d0af2ebbb40ba0a6c00192f7aa010692fdd71e8fa8cb2e87c8ab0e99acb40195d2fca006c4b6c10598c0b602d0b3918c19d0b50006bed7f70013c0871ff9f2cc0206b48d870a9ee48a010cf1c3bf079df4068f97b803f2a9ab02a994ba020dd18abf50a795e00196e0ebbc2ed9f50150da8bdf22addffa0e809cb2109bfbd80a93fa8b0ce3808903cac1d80197abeb14ab94da12cec1061fffff0405eaf8970003fff7f706039bff0235f3d3cf0402ddddf597076cebbf208e0963ff020bdf870103a5e48704938b030285aec701f7cac40101effca701a6e3ed0017bde2e7218688ba60fff211abbfd80185f1993f98a4dd4bcba0bc0d8ef51ffffdec7383aaae12969ac902f9f4c7990ce3e7900734aeff02068d87ff0480878a0680f1d40883dfe17bc7b5dc0127b3ef06a2ff988ca8
def q91 : List Nat := eval% seedRows 128 0 v91 []
def v92 : Nat := 0x1dec8c1c166fae1e00dade902209ec3bf0192c82fa5dfb201d9dee407c0dc8a268ff3001682a4a7030fdbf74da08406f4c48403e5f08d23bf9554e2908c03c784ee03bdb1e50607d5a8f70003dfc78702e09aeacc0307dcddbf6fded0f403f0f39d07a9daa20294e5a9cb7cc500088ff8a72e84e8d4010afcff9f04adee9206bbd1f828dbcfeb1c90e7e656fab2fa06d7d7b30196c801fac8d8a064beaef80384c69e66ecfa42c2ccf30a0eef9701a5aec3e401d8ec800e78cb8703b199b20101dffce7013ba6ff618a801b83d38c07139cf997021d8f050498f98f1e830aaef5ca40d9aa06c8f690039febf49211c0d9cd029de531a6a848f191e30733a6a70224bfff0405e083a77d8d0842c799bf00108488bf02fcf3e18804c3fdea02a60501d8e7039cf3fe02f7eda81cdee002a3c3ad09bf99ca9401b5d3d2cc0c03d1ff349b949c0ad5d3eb08a2f4fb78bd83a43eee9bcb0cb1b9c207c0eea104abd4de02049fc3c70a87b9cc32daaff50791902999e5e00222a8a4ff03ae96b30192aee4dd019787808130a7a803f8bbcb1b9ef5a40583e8b5b2028898e9db0596caf866a6cdb00997ca81028efd0225d1bdd70299a6c6f005e2f8b20027c6f706aad4806ab3f1d604c7fe02fbbcac0103e5f3ef08dfe9fc7caac7846b98eb030682a39f001f91e48701a4e8ae834697d6b90006d7f18f138dded5006bbadf02a5fcd302fff0c603c002a69dbb02f0efae06e4f1bb8fdd
def q92 : List Nat := eval% seedRows 128 0 v92 []
def v93 : Nat := 0x20f6bd0005ae9f9f3fc6e48646a6a6b503f3dca224e3b28c02edbac59a04c8bafb0297958dc602e9b8e09402a2f2a4b20005e3d7feaf07efbfda0b18dfd7092ba7af1581e30302ccb8df31bfae02dfffa904ffabda2fff860cbfd88605019087fadf0890dc9823d988980120fda0af10b7e20687ddf902b598a514b1893ae2a0a10be4e1a113e895e907d99c49849307baec840ab9dd01a48186a20ecdabe20194ac15aafa881496aaa315b8bd0310dddf02b7beb010adbc01969e920307a1afbf30f9c5824eebd2060791f58f5783db0601a4e0f701f889b7e50192cbc68d24cb9402ebbfb6d50710d3c70193062ffaff0f9407cb9fec1ea8b503e4d8821999caba1b9a9fe007c595c5023ac99f4dc8c508a991ba06df8e9a07f8bee502ffa0e907f9e4ea2ef78303a2a98ff803a184c215a4c4d110adf9dd09beb30eaae8a407c2cfa31adbc4e521a3c3a5041e80870356c2c4ff02a18a950e8083de03faccd9f004bfd7b00207b1c9af04c1e987e451b4f7fb2abff5f307a09378b995fe0693ce0fb68623f4fbc10ae1f8986098c80df1f5960190959416d3b8920fb3b603fecebcce09019087031f87ff1de8841aadd90431c0870007fefdff02c282967fbd8603f087860507cfbba7002f9edf010196ff4fcaab0802c490df0105babbe7061eb9d8c778aacd02d8ecc00308b5e3e703e0fb0002d3f3fe8f4d8a9ee203afa7a00010afc08707c0b4a803288de0e70007d7a084cdff
def q93 : List Nat := eval% seedRows 128 0 v93 []
def v94 : Nat := 0x1cab601c7cea29c0b1bc097042df1ef0236ca8f12adb60884aed20101ffff0796e50001adefc70498a4db32c9890191f2e3dc4da0afb808a5d99e0529cfb3c772bfa1ee1be982fb0108828ebf034ded8f035baeff0407d290af065cc481ff19f8b0a202758fc087060895e4f70196c0a2d208d1c5e301a490ca8547b58402cd990102edfeaf0103f7f7ff07018eec8f028fb2830201b6a7970702cdd0ef01fffe07caaa63ffb6d511ced866d29698029383b0a403cf9fe9fb06aef5880402b797870a84a7e056aac20ce58d6ac4b9ee050184870226bdef1fee950f98f0ab0408c9aa9748a0e80ab297d80497cdd7a00105d58def0399988c0308fa9bb755a3cc0180e9db49cab3fa2e9ba90899c8891295b55aa8910008aec0a70008a2c4cf0746d7bf198fc510a8f6ae070191fe8f0824ded0f7019c91b0f008f9c7803be91192f651e39ba0000bdeae9f04019187023caedf08a8b9f62ca1c458f69e50f2a47799e802cbee93000591bfe702019191f70146b5cf14acbf9455fdc426b781ee0108f29fcf15fcd827b4949e0bcac107d1898202a6fc8a039e489a03a5d5ba26ffd2438bf30003f1ba8762ad821cbcb38a3bb1e2e00616e1969706cbc89b2b98a362d7a5a002a8ae840194f69d8a042fa0bf16c1dc002fee91ef40bf810e87bbca12888d11d7c5bd01f3adbbed020aa4f2c70917ba94cf61b59075e9cc9106e6bfc9ca0489fedd2ebdac2ed8e8e908c8b6c8938d
def q94 : List Nat := eval% seedRows 128 0 v94 []
def v95 : Nat := 0x5b1a78dcb1cd0c20fb1aee001e5f18cad41f7e20abe89d20aea84941ff7f43885b0000abda6d75ff4f409e09a883dfd8606a9a59b010fd7d79f0204a8b38ae70ecf90b14abaad50fff3980308fdbf01aeab05b594dea5029fb8832fb6dc94000ad0fbf774ede4c804b0c9f5010ec8bac0ef06b0def002c780e6d505c6bdeb0289ce8403e8930187ea9dc302d583c4cd02bb90e4cd0aac0031f5d700398eff05baf48602c894b006a1c58355a0a4b301dea7e2ea60a5c10197958f9e5dc2e2108080a005acd0ad0188af86e215f8fda30391b6c603a1deb3923fb2f7d01ff5a59408d1bab9d20588f29fb4249bd9cc0dd991038fb2e10014fbdff716c3b99b24c3e5c939cc80a308c4adc2378aa9c202f4fdf6f43389d3cb13fdf7d26ccad00509d3f70006b7ff10a8aac50164fa8a9f0d90938d0417c4acd7018dd2e0d433b1afab020298aca08f2be3f3000182fc8730a08b8339b0e1db019dd8e5a00194dbc5ca01d1d69bd62783c0d00280b2dca801be81a4850716b6af08e3ed9212d9ea02018bd4ef0bd1d3de0e99ad0207e6a709b1f3fe0547c7f3c70501b3b49dcf0007b1bbaf09c0fd0cc7fb06e3cad301afd1d01f8ec09d0199f7c7a079bac29009d39afb0b96ef0310b5d6df018e91cfeb044cd8acd72892a3e002d3848810fa9e1cb1e6aa0dfca3f40594eee340b884980a9f8eba02dcddeece14f9c69b0899cdc812e090de01afc0b1ba08dcd1fe07998b0140dee7029ca2d2c30007ffd2d740f3fcad021294a7099aa1db96fc
def q95 : List Nat := eval% seedRows 128 0 v95 []
def v96 : Nat := 0x683ffc32ffac8890caae0b33495b4a202d3c60dbab238b5a79a6bfdb7ae13eec7e4066ea491d701f0acd6fd1eef97d831ea93d202e088f30ab48cb401c7efb91187d706b7d8a50503ba918f05f9f9f602f1f4bd04b9ffb601029ffeff0d91d9ec4ed0df860192b5c1be3ee88888056386cf020ba3f4bf0009deb4d70ab3a58517e7bbb20762bfc73defe1001d81bf18a3a00ef48af501f398e1030b9290ef02ebcdfbac1f82b4a920fdbfe50103acaf030f9dbbdf09d1b50a019f95ff074dd9d7080af5bab703abd0eab405f8aaecd90603a7bf030afed7d7077f005dfdc7059281c4006f8e87bf02038f87080afee9c721d4fd030186bea78f05eef00c92eca404d0e0a2b3010c80eb8f28dabe0104fae0bf01a593f4e50205e5f0d704a7cfc403efe0b10405b1e2c712d2bde42083bffb18acf7a30589a8c8890fa09dcb04e1e109cd99d60fd9d2fd3cc1d507a589958501e694e0805694c686025af78f178184820cc3fffa0ff0b1e313abc59b040ba1f7000ba1a7ef049df7f12c93990524b0fabf06dae2ea0da4c48c05eba79d0003efc9f28701aad8f38804d99fefbe0bc1cec428dfa3ab45b28b9e7edbdd0bc4a8ac01afdecde90202e2f7fe9f66f9ecb801a3f2cc8b6af9b7a2038d8b8ab106cae9f259d688c60ceff601a0f6bb6da589b40205aaacd70157d287048a8bd3dc41ffe29105a1eaeb25c4b5b40f8bb5d8029eb688040ed0f98707efa8cd09d9c3c806b2db9a085ab0cf0a9ccf8e018ba4a10308f5b718d5e505aff6ab020fc5970301be83b9970af1e2faac99
def q96 : List Nat := eval% seedRows 128 0 v96 []
def v97 : Nat := 0x407aae3c7010683fd8f548bdac5030c98ff02bbbeb0ab01a0b5a7f645d3c6eb138cdea327b398c305019bbb93af030be2eadf08b5a4d213fbeca30eb3d99e048395a0639bb9cd31f2afd212bebaa602deb4e5c0029ba1a4841286d48404e389f62fc9d2a36d9dd29220f4c18a108d820104e49cb701a481cbda0bd08fda14c7df0601c28bbf0bffd4d2069a9b9d02aba4d7e10cf385001299dfdf22f686e103bcb3c0c24890d58001cbf0ae8a0544cedf000ca0b3af3682c50106b2f4ff03cbfd0dbde0b50dcc94d30db1ccca0bd2bab301abcc9910adf8ac238d0041dbff0cbbce860188f3b18e1f8b9ba002b6dd87e80001db97aadf03e5b3f40102a6d79f0adf8cb90fa1e0b10c8cbcf9071bebfa870057f9f58f0b4dacff12d7f7020882fe870804f9a48705c4c18a0502958fa7016ba9fabf01b6d88ef9000480c187970469928705bcf7a906cffeee03fff4dc01eee7b60ae38c08a0d98c056489829f0d9496c901afe7c5ba01ccd483ad129fd1a40d91a7ec0402e8b2c0f7059bfbf4c11fa7b2ea219aed01fc8fffbb23f59507198a8f33d38966ae4ad6bd0ab4c2cb0307d0a6f703cdb604db8e8948ff8404ced9c5da12f5b0ca63ddca13ebefa525b0b70704de9ad701cc84f3029fc3ad04018ea6bc970001afd7bf0009c7a0f703048dcbe4df0bdfc6da6390b4ca0cf0fb25e4fc93011896f1c72b84b5bb05fcdbaea5079584b4ba0ccbbed36d93cc04ddb4f006c58af102b1aa80fd0cbedb8d24b988bd08fbee23e7859a20d2aeda0482e1d31090cd079c8ebb010ed6d7c70c89faed0c8beabbfada
def q97 : List Nat := eval% seedRows 128 0 v97 []
def v98 : Nat := 0xdd3bf8e3bff8c09ccdf057f0191bd8506ccc1960883fdf1027f8487118fbede000da2e28f0001edfcaf080fbf9f0335a1c9d70a8bea9305c6a2d6ec0f96f2c82ea88fb17b829ca4027afc8f0f86ef840e119bede74deda11f9399de04d8adb2bb01b5a0a8844cdbd1fa07f4f3cb5ecf90c208149cef12a4a49b2dc7b4eb07ffc2821c98a50782848306d3828403c2f901b28b868a0590acdab40ba998d62baceb8a042d929f01fdfff0920eeecabb1ecaad04b1fcadbc0307ade29f4cdea2c60fabdf9408a8e2a415caebf10175e6dcd71ebedeeb01c6acd8bc0205b687feff0e9ddbf10fadb30186e1e1a20102c9f188ef5997b205b5d08a0cd3d99b031dbcc709a58db42cbda7ab052bf71d9de325cce9c90982c7ca15c5ade4089e9795d124840476e2969f71aac00bd0d5930801f691bf01c9a9a6068b90c8c307b9d08333b20306c0b5af0488ec8c01e3d4f30de788e1bb05adc4f1cd02f7e0d0fa1c9aeae154ddf5982893afea01c9be90bc0195cac2a308afc9ab03afcf980bfff0b904e2cac6029b8287f859f9fdb112b5ff8b01e98ee104a2be97f906fcf7b4d5019087afa301fbfccdb905f7cbdbd324e7a7058be4d3f506989c019bf98ba14bf28cac016dabbf02bb808104a3ee84659d86b805d2d5f6a227ebcfba0ad8a8f10aa1cfd226bbbfa41ae2e212ceb8fb06f6d10022fbef2cb28dc206c3efd58924e2edeb03c389d1810169e708d2f5d53dd0bf0303dcd2df01c6a4830183f0e5c20436e70325b8f70db19bafd8dd
def q98 : List Nat := eval% seedRows 128 0 v98 []
def v99 : Nat := 0x23d1c5d459838ac51490a2d017f381a50febe89b02f1ec81001aa7bbf707d28fcb01f5d2a303cef5e402e7890285e9b309eff0f51fa2fe62c2cc830387a3b8a807129ac3c74ecdc0bb0ff08ba303e6f4eb099feede01f5dc9a09b9e88d1de1c98d0103acaf0bdff1e10eb3eca003c2d7b5d302b4a9bcfa0db0899a9112f1c9e910dcfcb27786ae9b0005c6ddd6c710ecb5ca01fccddfd075b0c5f604ada1b599030191cffbff02ed8bf5f3079db6d6f9329b9382000fdac2b39710d5fed20384b20103ffd3f701b2a89515ffac0d8de710bfd6109095820ebfd905f1b3d214c782bc0217d6b8a7000287c2f6df19fddb9a7fe0ad990affffaa0101bce3a7cf4df7820f85b4880799aedc07d1ead202a0e1b8ca2fc5869205a1d58b05d0aa86010adeeaaf2a96e6dc0881befa55c2c90814f984c70058da8f0171a7a4ff0302a0d7ff0610abff75839d17e58107108ba48f050695fbdbcf0301ffe1ccc70103d886d9bf1092cc0ff9c3d570d7b0d50efecfe60020b0b48f468b000ff8d79f05f6d0e91090ca0ff0d29c06e6cc99ab7be5ead815e6f7bb062baf011080b7bf22c59cfa0e1fffff0510bffdff0507a3ff870901a88deaef05d78c9b0ec7e207b0d7dd0506b2d790b70601b984a1c713f4defb0fa8a3e2050eaed2ff018d89e19212b3a48207e4c98c8b0503b98bd4cf00159effbf041ad1a6ff4981a98415d1d4a407ee98e413addac130c5dbfa15a4f9c30cedbcb46b96c48c0586f9c0d20301e8d7d3870c2ec08713c7a9030199f7d7040fbffcc8809f
def q99 : List Nat := eval% seedRows 128 0 v99 []
def v100 : Nat := 0x11d7d6c119c486a105efacde0605e392a708c7cbbb01b4e7eb0601ceb4b1af07e3ccfa50e2b70107ccf39703effd930188d7c7b97ad885ea10fdde9b11b2f911facc854587ebd9448884bd44bb95cc0312cfa6c712eba39905b2b2c3d907fb0999ecca01f2e6c09159d597fa049df27185bfe40c8fab37c084139cbdda099ffdda0199e4d90cb4019ff0d804acebc2a46880fe0f92e081198a9b019489b8ab25bcd9bb0efe9a8824c7bf8502dac791d00502b780971091f3fa0301f2b7d704add20990acac03c0f9cb815280d4f61de1ffa40293c10185f3c3d55f9cf39229d89c990dacde05128dbde75bc09d0207a38bf70501bad1fce704c5d2a0098ff01bdf85eb19d1e6ed0001eee692df03a18ecbc11492dbe201dcacde8301fffbfd0705d5daf7000189acb70b8ab9ae05efe6a407edf4a201a2f3c101ccddb1b1149bbac017cbc50101abd5fa9705f0eac7cc0205d0b5c2ff1fd7e114dbdff90398ffab1293ada323df9e01d4e79cbc0711ebf6f745b0841fc292d90fc7de8b0ae3cac90120a3c4a77f8ea29902eeb6eebc0c98c9049bebcfaa09caf4e10301edccdf0205fe9ea701a697a90291ae9c0790caf92ce8b209fc9f8566ff850193dfa9c210c691ba08bcde01cface9010cc9f9cf0115c292e714b2c48e070cb3e9ff00028fb8af0449f1e29704858799ac01e781e501049fa2ef030bcaa89710bfdb8a07049a9ba71baab5bc1287ab1291fcbd17ee82a234dcea9a01a8c1f5001fffff025e94d9ff16cbd1d922e4fb07fcefe202d89bd20311c8908fc88f
def q100 : List Nat := eval% seedRows 128 0 v100 []
def v101 : Nat := 0x7d08ce09101be85c19b01c9f8c3a60173d8870197b9ed0314dfe8af002bfed70542818f010aa7feff01a3fcf275e7c7f2079df6e980018edc93b00bf4850668b7c78701e690bc011efcdff701e3fc912ff790bd062d82d70181f58a05e6c31fae9de624b393b541abaaba028efbe2a111ecb3d208e7ffea0d97d1fd8b168adaa901d6899fbb1d8afced01dbe1c60ae1ecf5e310d28203cbfefb8e2994da0201de80870315a7fabf07f286c303fefc22bff58103cac2c211b2c4a60c9a99099c84b396018dc1c4fe018ef50e8af514cfebb129d68557d0d7f10aabcd96894091c1e009fd81a215cea3e801e9c6cad802b7ceb2ab05dbdecdca1a9bc7dcdb10c9d0880002d3b8a705f2d3b016b08baa01f38cdbaa0aa2dadde401a0aff60110c5c2df01b7b1afda1eaa8b13f793f30599b0a8b36bd989b1028fe6abc31a8ad5fa02bdc13cdad90ba3b1b005c6cebb19a9aa8fc90a92ada103978f9e478dd8c806dfc1e4048f93a6c9021182dae719f48303fe869bd301eaef828a0b858fc905a4fe8817cdad9329b5e2aa6ccfd9923fed95821dcba1a317be8b7586ecca06c5b499810232d98bef13ceef9901e1f2c2ac0413a3ffff0ad3fcfe23a5d0f80792e0b5b201a6a694249596f106b5fffa55d6aa88018ca998e13497aad5046890d0e70183819f911ec2c002acbaf3e219fae0a204f9d8eef505dbdec0a21cbbb8f1060dfee48f07fdfb0510908731d3b501a1f3d8d642b9b39a0892a97da1d4a401a79a9bc808b38db90cb8a213dfeceb038f96c618f8eda913b5fad2030399bfffc712e1949387ea
def q101 : List Nat := eval% seedRows 128 0 v101 []
def v102 : Nat := 0x20f9f0a612adeef96be3d0cb0181c280a9019585989e01c6a2d9fa1fac9e80389a88a801d7a4b4d920e5f2e00485d6a78b15ea9fe433ccf7da010197ffef04fbc2a004abaec001fcc2990982d8d30203bff1b706ebc2890507eec18f0a01a5faef051a809701b3e4a0b40302a583cccf7db898990101afebf7000ff3f702c0a09a001685c1f70294a78143e698900131a7a701adfbda32f389dd01eced888d17bfeaab0003e8b0afff15cda31fd99eee609ff4a3052faf1ef2a9e17ec1d50216b5f58f0401ffff00028cdeff0004b0dba58f0e95b0bdc3051ffecf1bb4dd0926c1bf0195bec50415e482970101bbfcbf0bdffd8b01dba894b80817bbefff0008f0b2e70602edcd9f093cd7e8d701dcf896d6129ebceb0791a3cfc91884a8fe01e6fa94ca1881d48b0007ea839f38ebeed40296f9ed8809bdde8111d09da017aca7a3409fc9c415d197e80b94b8d1a001a78ff00497bf0022eeaa9f0bceecf341b48b01beae01abf4d4860e9ab0ddc01497c80165b8cf029db7bcc008f4e6c316d8ea9203108ec4b72cf5b5a2004983f712d280b23ef29afd23b1fda9058b8f832086d1eb1fdeb1952ea1f8a801affea429ea87198bad8a45f3a7930db1e0c21adfc3f916adaebc71cbf40985f898ca01819ac0a107bca1c1019dc484a208aeb9a7a27db5c5178cc9fa46cd82900c8cd8e30188ecf7902fbcc00293cf8c79ebafc20984adc40da8b4eb01e4e8d6f90bddf0e306d4d5b49b01cbb6c9820cb580d83fe9858b0c9d96e967abf4a21695d1d6968a
def q102 : List Nat := eval% seedRows 128 0 v102 []
def v103 : Nat := 0x18aae9a60101f0ee96e75cacf1011b8ac9b70d899fe902b5f5f6c046b4fe0eb6a18903f6b097c90d85ab37ac940c85feab02a2cef1981a9af3d801eeb59daa23a002bbd1bbcd15e9e4c40007eef7059cccd84fd3d30ce4cfba04dcefee0be5dce2098d8cdc012ab18e971a94f8fa6aa49801ecbbd8931abef08d07ace58a018fc2bb039fb3eec80002aceafaf7011ab5c2ef05909ad0b24fc0b88901ceb3d5fa0393fa87e80ab7b5980dc9b2ad0cab87f317c6930702c6b4d0b702909be38807e387ab8a02d2d5ff9356b5b4a07ff8f8de7888830240fdd2ff1de2d6e917eee0e117ded98501fa8a8920ddaa9a018ba9aa0002e4ec9f07b5bfa2e12a9593a903b3bad8fc35dee7ec6ad4a8b92b93c1d82b86dcf94191b0f00521e2a71aa59bdc040dff81f70001d5d392c733c9f0b00ac8e9bdb2040181870715c78eff04a4a19503cbcf90078cdc80fe5bb7e1d84086d88903bbd2b1ba0cbab5c38102a6aedc14c9cd893db1dcfa03f4b692a50215cde5e7014ba2ff0103f0dad7050ceabea707fea3ed020594cf9fb7048cb69bf81687a2930ed687dc27f4d6f906019eaee4a7018b9fd8e50ab5ace90231dfff0ab89af103a1e6c907c1a7a6aa6ec3d5e90ebad3010199e6feb72f9e9c9e2ef8b13a80ba60be948301efa2a30ccc8ece8a30caec18f4fd810dfaeddfa30015b596bf0290d0e530e3c190050393bf049fd7d207118490a70387ee8b04a6c7a993019dfef99301afc08116b6a890529880a31eb1c6e350b1e802b6efec0390b1b402d1aa8a1898dceaf7db
def q103 : List Nat := eval% seedRows 128 0 v103 []
def v104 : Nat := 0x692c20189cca4f901b6a28c8a01fedaab3ce3e4db1fd1c502d3c48c78851e8ce082096de0c89709a891b89403fccddff902f1bca936dbc801c39af801c99192f10a049a9757a5f524fabf0a09a08d8f14cab0fc01b18494000decfbf7529c819401bcfafe37b1842dc3aa8d003ffeff0bc584fcd801c1f3acaa0012b7b4ff0bdcc8dc1694ef6dbfd6cb0cdc96c3ba0425e9bf011d89c3ff1c87ce0001b9e5d1872afc93fc02a8cca58a02f9fddfbb0b9cafaa813cd4997e91e907a8b1da8a0007b4ff10e4a6ea04cd81fa0295aaa2059dd3a50fa4a36ce2a99b1cb48aa83fecb2a029b9e98b0201cfb1f7010db780deaf2988aae302a5ccdea37ffce5509d831cb6c1e23bff8e0d8a809c010183dfff0b18dfb5e70ea485b1b10a06eea707b3adde06e5ea8b02a8a9f908fdd0a502dbb7f0f619bdd8efe106e7abbfb002d9b6a7e004b5a3f301c6aaf7eb02d5e2a8f101e599a7b0609a886589d4b90192e2b5d00106b1bfc8ff1cd9aca307c9cfe12c9bfb831ff18afe0ac7e0a906f486bd0001b9ddfed70980f6f203dcf3d0e527f9d29907c9dc8d9101ccb2e07a95b7980196d988020db9f887ff02de9380c00191ee900bb2b10199aeeb000da0c896df55f3ab8101a5e1b9fa0aefa3a8b87bbdc8a101cdc8d5920182e8e1d901bff8de01d0cb83c202dff8cdc3098feff4bc07f7d6018ca9fd0299d0800ac48a8a01d3c9dd1286c1eb01998aa2cd25b6d324cacb18ade6e30aa4da931bc8c3a834e5f509ddb10ae9bad7f509eee5fcfd02c38415dfc08d011ae6d0ffffff
def q104 : List Nat := eval% seedRows 128 0 v104 []
def v105 : Nat := 0x98fd1870ca4816a9afba101d4c3a191030b8ddad6b711aaa2d918f8c1db09899bc149b0c1830381a8bcf801dde1bbfe0399b6cafa39e4aa1180a7d26bc8945acbf8e007c087d8e214cabdb5c326bd92f307dbe3aac917e3a8fcc90bbca5b50715d4870b95ffdc0001fbf98f09d9c2f40aafab860195fcf019f7f7c42bfed2199dd884051ebbd0f704c0c6fcea0aafabc201a5e9d08979bed4aa20ae8cac028695a48a4eda868a01c1ce860045bddf21a693a101d5864defc9b20490f0dbe80169c58ccf05e9e8ad4e83a68a21a4aa923bcbfc10e4b2a14c9bc9b401e2b8d4a010afdba08807aff8a0820c308ec0af0ef6b1019401998fac9901e6c5f33590d6e4031ffffeff01dfd2e323c2a8e21c9dcfd11ec0d1a5000bbdf2bf0504b787f71c9abae90192d3f40d96a797c301ced48588018a95a598076592cfdf0c57fff7081dc080970921feff0c7e8087005ffd87000fdfff8f01dbf2bb0202af8080ff1c88cde20a06efe29f09d78c8b000ad3f5ff04e2b6a441ff8fdb0ca3828791011dd9858f0301fdfc87000386e2b3cf048ffc880c949c9901f9b7940c818be411e6edf95890aa029a97c7b401facbd51cd9dbf80fcda0e49109c693e6ee6ae59e8a209392ee31c2f3a301be8ac1dc59abe0000de0a6bbd702cce9850739efff04189fde8706a89ff819eeaf77fe933c81f30401ff870101f2bb870c95c58373fea210a581f236d6f501a3d6de5ca9991cb482ec01aef59a0341878f1cff8679f9860ca7c88514edb9de0bb4e9c41efde2bcc1dd
def q105 : List Nat := eval% seedRows 128 0 v105 []
def v106 : Nat := 0x1093ebbb0390f5e8e6338597a05595a4b22fc7a69414c8830203a3efdaa707b0cbc401ccdaa7e401f096afc032ee5defccf4030bd8d99da700288c95df02c58f869103d39caea204f3c4d20ba48b9d9546dfe09106a0e8b1d5169cecfd108f91b137849e08d397aad81b84cac80fc5f2c004918caaaa076dc0870301fffdd7041ddde38f040698dae73ea404129fbd9f0003e780b3df03d49997c60aacaaf6d0029de603b5a7a8010c8080870202aae0ef020fd6f79f03f38fa224d4e302b8a5956f80cf0dd7e2ce03adefd5b121d8e3b913e583990a839cebc90ac9b48fd10583fefc8b19eed9b10cd595060ed5cdaf2397ddcc5a9d84ea61fdcb2ee9bf0202d0a7b087017fffff1fadcb0024e6ddff001099ef8702fea2f7d205fce4fea908bab0919115c6e48515a3b384040cc9e58f23b4ac02aa98cb0106e98713ced1e102a6f1f0a122e5c8bc15ffab1c829bb2528ef228e8928c00448f054599df01dfcccd1ced9dba020291dca703a2e088010294b3ff0121aa858f0211c7fe9f098cafc8dc0103ebcbe707f2b49a168dd9d309cfebc104bef6e20ceb8d0003da85bf1db1bff17382eb0210e4eaf723ff948420d2b3aa019dbdcd8c209ca19e01cccec101979f91c52393a6c20aecdc8046c8f00cf2b6c00388ad851be2f90812f2aca703a685a19311a2828603dfdff905dec5a805e1fca301cd9af20df282c903adeb87f004b9dabafa45f0d80201a5d8ef2bfddb1ffffd229397f20201a9bf8dcf1af4a19a04a9f0e102f1c9860f8b98bb4ec2a6f5029096d313cee9ee08b4cbf9c822e2d9dbfbba
def q106 : List Nat := eval% seedRows 128 0 v106 []
def v107 : Nat := 0x1498daeca504a5a7a205c9efd63ad2d3a613a194990ab499d875f842e0b0f803fc2bbe96835e96f7f10489ca48f2fea404d4dcc0d230f7a4d801a7b7fcbb1da1faaad115b5a29c8a05b587f507b6b9ab01e8da36e10590a3ca07988bb1db2ebad5b60fe9b6941dbbc998519b83a93df4fe01c1d6d204e8e0f30ee8cecc12a2e1ecf40298bb8e922befa4c115d4d8adf634f4a9d201f9cf80798cc7b316fddeb21ba0aeec9123bcdee1c201e49f94ea089acfe9a108d79ca1289998a9019bd8d918d994ebca01dafcd1041597e89f0024efefe717d7b8f802bbeadfea00029ae3ef45e3de0227eeaadf06bbbff1ab04f4caf3b833c682b830aface002bdecbbcb26bdaff301e6b4838203e4d1e90985ecbb14e8c39012a6b0980d80fbd1fa038e95c492029fb48c228c83f7cc2389a99001b78cd6b21897eca90885b786ea6f9ac8d80dcff2b804f8fdcd89049dd8c08c01bca9f1a420bbcff008dee89c07d6ce952c80b1a90285e5a4e206faeab1e00182a293c8028b94ed851eb7dd05adfdbdf0029c86b3a80ee3e988001d99b5ff01bff7e203deac88c20284f8c104ffdea880000acadaec870106e1dc8f0c0481a2d5d70495a983aa1db5da800195dbcb9201e2ba96a901bbe19b8411f9d7010bbfe493e702278fa8af04b68cc08502c1b38fd92eb18ce202d1ebddf20039d7c7218ed9fa368e8ae91a8197ca03accd9dab04d9d4e0930001eed7ef0ceabea301ad99da1da7e3980218dba0cf19c5a9c00070ef97032584bccf77cdc5058ba192bc01a9fdc6a825c2a3e8dc89
def q107 : List Nat := eval% seedRows 128 0 v107 []
def v108 : Nat := 0x1094bbc5b24ebbd0338abbaa0383b0d9e807a88a940199ce89816dacd789019af1caa817c49bb0f803e69296c10349c484ff17f78ea1a90188e59bd80aa9d3ea27d6ecc306a0d1b209f7a2f2c6019295beb901d6f1f7902995a6a94af1a9d802f083c6910be5bcb3fa019fb9a3e805a0eff29969ad9e837ff0d001b0ac87e8001dcc858f083effef8f4cd6e5fe2ff0e31d8ee18112c0a40ce0888b082080ffff0517ff808706f8a080890402dfebdf1f94a33198dff901cbd8e09502ff83f651b8e2b06ec3dba01dd6ce840626fcafe702c0d20b869f801fd28003f0848c880005cbbfe7cf47a7f0a001ed9bdb932cc1948a12eeb4890db18bf820ddf98c0192bcd4b0023ffff7df04d7e8052cbc9f9f0281fbf62591ab888b022ce5fac7019e80b803cf84858c01b0c9db063191cc87020fcc9f870002a6e2bf2ca1a5cc178e84de0003c594a1870ef4b7e4e2038295a903f8fded9d038bd795013faaa19f2bd48cda01b8a0a904f5dacdd82ce280fc0ff3a6dc01a2fab2b315b0aaf38169e4ecba3cc3b9fc1fb880b9ca0634bfde8760e5d12db0c3f00004bdccd09f10a284ba0002f8feef5de28a912ef7c68537a3fe9c5889cae0015ae5974ef997a10841ac839f01c1cf865cb6f5a607c3f33df6a0a602bfd79cd10ff3e09cf42efb9d8102e5d7c2c20186a0e3c83d929ab001dfb7f18a118ca2adf801fd83a91bd8fc9001e0f9b2b901e6b0a2d80001bbda91870063f7aa8703d081e3ec0116faae9f0e92a183ca03db80ccf91bafd0148eceafd101e7e002fbbac7a846a78de0032bffa6faffff
def q108 : List Nat := eval% seedRows 128 0 v108 []
def v109 : Nat := 0x1698a7a503abd5c920af8dff821abdfdaee201e6b2c2b80ab2b101e8d8eed016a3ee8f88038af7828001edabc99a01add5f8e44594808803a2f8830011c19f129ffbb90aa4a7b0108788840509a6839f2b8ac7820892c0b5ea000bbbe5bfdf3faf83648cf6e50698d2a9c8029de102a4c6e0c901bc8a6b88e007caecc130b1e7d944b7e580004bc48f7ffee837fad0ae1a99a784810f93dd868303add82efccfb037a3d78a048fe9a5f21a89a4a23883b8de02b2c6fcc90283ffecd144ec94ca06e4c9fdd905c2fe96900492bffebd05a2f9a8c90639c48c97030d8da2cf1ea580993fa0d098015ceda0870503becac8a7029696e69904e5fff8f2059f9cfb1dd0eea004bc8585ba09d18d94b305ccffd001b3d18ba2028580f916dab3d80023fac3f704e3b8b9ca04afd8acda2ab3ffc32ee9bdc80221c1c73692a38a09c6c6c2f311aedaa8e208d7e3b2ea2bc2a6c002bff6a30188c9ba880587b28bba09c3e4abf004b3d1968224ccb30489c8e5f302aef38bd0019f91abca12c2ed02019ac0870201fffcdf3ed7bb1dcfdb8e031589a1871ac8bab103b789ba0302e591a3874ab79d990101b59edec746fcb7a013e192dc891abc92a2139cfa1a86ada215cf81e011c89ffd000fdfd0e701018eeabcef6ac9e103c5dea7f83afc94c22b8393b8a91488c3ad69d3f9c008a89c86f129bffaea1bf2c7ee022a8f0213be9ed701e48cf212a18ecab506ce8bbb18b4a4a201c18e9644e89bfb62e4eb02bbbebb021efef8e70113cd9c870003bda0a5e701b3d7f1f079d8b01a93b928f6e0811ca7b7d831e4d88988dc
def q109 : List Nat := eval% seedRows 128 0 v109 []
def v110 : Nat := 0x1fdfe8db1a8fb2d5d605b1d1a4f8028996cbb5028e01dd978d073ffcf7033fff970201f70611f9ef0b4e809f011ca4858705dde49f0802fbf99f0404f289c9d72df5b89b0217e0b6df44a0d1e20183e3eb199efc9fe90501bebc8f0403ff0341fdb4970103ff218af701fc8506eefe9df204bbb0912487ded69907a7f0d8d906bbcaab890688a08201baadd3eb038dccc888258184bb0202cc988f8f07c6badb01b8d48abe17a9c7a39b06b6f9a8b0040184870076fc870639fff7428081000883bf8f0132bec28705b5f8e125cdcd43f29f1a8883b6018ffcd324e4f2a21f8486063eac868709f99d1efefe01a6aaa407fe878e11a1d8fe2393f3eb33b4e31cc8c4fc0201e792888f15b89de1019dec9b1a8c8aa9ed02399bb5ef2399bdd149f4bca033ffc8eb0384fffc3c87b890023eedc78713d1f2ddf01389ca9105cffc80903effcfb80298a4bbe803b5dcd5d1017ff5ef01bf92829401028f0520fddcd7007c98a71dbf818021b0aafb059f96dd910303e888ff1d95bd810389b68202169bf985ff1993fed68801a3f990da0571b5ff03c9b3d0c901c3c991e201d8d180f917a2ddf39606bf8aabf820dbc4b203faefeef00abffed2e427c8ce812cce9df603c2aaa6a106b0c9811bc09df29803b4d9c503a091f88d01a6f0d791028fe2f00555eab6cf03f680d403ec9fc982012484c73bc9e4a418a8929e9015f298f805c086c117da9dd902a1d48919909bf80c05dcfaeccf32dbb5acc9138191e2e10c88bfb0b80131dd98c742bf809b41acf9ab0ac7dae9d805dadcf4c021abeb0206afa6e4c7158fe190ca25f1d707af8cdb058798c23899b982aac9
def q110 : List Nat := eval% seedRows 128 0 v110 []
def v111 : Nat := 0x249c85a841989fe03afab8acd81cc3b39d02c984f08904d7e7d7ad0301d68fd746a19c8c0f9ab701e18eb1be05048ccde8c71dcbacba91080496bfd729bffaec16d8aec801fffafb2aa2df8104d0f8979b46fda9a33ecaf5e33b8fe5f10cdeb5c00001d3f8d702c0a2e844edc7fd168892021382e3ffef0401bff70393d8be7bcceb06c6aec63bd0f0e319cbbbe03b9ba4850b94a0a9159a8c41fde1d01adf8ffa02ffeef0911183c6027bcdbf03bc978ec815e993d816b3cce80ac2a08605018704038fa4c7229a87e918cde186018e86939004cce3d6ce74ebdafb0cce86ca0d97b4b00321d3929711d0e5d6068ca7a0ab46cb8d8c22fcc808f391f4ee02f8bbd40102c59f0380a4fee25d91c9e001a59cf3b115fde1c0000eb98ebdf740c299a9821a82d2c22892b88119eeff9692019ea8d220a5aae213bdd7b111a4afb807c6dbbfea44ffe7b813dea3ba309ebb529e92f317dbdd08d4b0848a1096cfddc175c38511e1a2bedb10cad49bf016a8a8eecb30a4a2afa815febf822afc93e108beb9b20dbfdaaa0193e1fca85ed8a9a30507dd85c497020187e2d70203a3a3e2b701c59b8fbb1ad9e6ea0fdfba990bffffd5020187cbff05e2bdaefd3eac8405ffffed3a92a8a203c8a1e13cb0a1c908fbf1f0e8368fe70101c4c087010297a08dd766dfdcb340b7d4f001d1cd99329af81e8095a3070186fc9f35f79d0603a4c7bf5e8d9b9b03c9e2cbee2ff7e9ddd30188ed3cdbeeaa47fef11fd085b301abbee8f302bdc8a0f142c989b8018cf8efbb02d1a7ab04d594a640c3beacfbdb
def q111 : List Nat := eval% seedRows 128 0 v111 []
def v112 : Nat := 0x2baeff207fabae103efe78024b284d0992b9881b231a4afa0c101f3c681b40182b7d6f807a9cdfaf21ef9e6f27dc5ced608c0e785a905b4adc5e91bf384e1f049c3efc5e24d8b92d10685fa808204e3adcee309cbc784f32fcbd09101c1f9f21f95fcdd09bbdbfce127f48e849801f1f7a402c2adc245f6ba960788a39111c6bfa7e90c8ffa83c132e8db90159e6cd1f48a05a5c2e9ba03f6a88db01ab8a4a38104b08a8904f2adc0ba3edcdedeb00ae091bb983ec9ea0ff8badfb205d3870517ccda9d8f01fbcbdcac0ae1a0ffa00fcd91049cbde68216a880b199018b82ece44deaa1f803b1f8812ccee4821ceed9853afce106d0bebbeb4d99a2b361d5a4cb09958f91c007a491f8926fdfe2990cd9c2b8c0168be7f01bbccf9817cfb1a606a9fc91d0028b82a3fa1bc8d4a90cf8c707b29dd58209b5b4d3810dfbe99add06d7ae8dcc17afb2af8002d8908b03c8a7865ec9fabe05bae0ae4694bfb903b7fbd106c2ec98d009988d98a31bafb88326cfe4820163ade3d77ed380a00194b4e1010cfaa2a68705b28f9db803fe2ecf8ac0669596c30708a8d0b8ef08b7fe8bf964acbcc90591a5e7ce4ab2f4b871af899c1ccedeffc001bcc18007b8ffb59d31fc8f9a11b3ceb5fd40cffdb8048bfb81ee01d6a2bcd40cbcfdfdf10801a09a88df118dde87bb04a3909094029ce99ea0608aa1e901a284a4a3148ab10f41daf8bf0102ff9ae70302a3ff0004a5c4a708018ffde76691a103dbba9c001fd388970904c7b4cf3bb8efb50105ab908ff70cc5e49c01bd9ac0a107c7b9bed914d695aba8010cd5c2bf0514bfebdf0248b6bdd59f9f
def q112 : List Nat := eval% seedRows 128 0 v112 []
def v113 : Nat := 0x9849193cb0219c3bf07fcf482528c888102fd808003a2fec1845aca848a0603fff7f749c3c1db0295f3f5ab01f987f30407fd80bf54fac7e22cacfbca07b0c3c7b90001befa8f5fc5fe0b9f84838a0004e4f2a7f75ec6cd801be2fe9304bbb88b1ffc81598691f104b9b49003a3a1b8a308ed91ca55bcd9850311e7899dc738b693fdd3007a8bff03b48893051f0758edf99f04d5fcbb022fdbf0bf06f2e0e4f4015891acc70127ecf0af0701bbdf57ffd4a401a1e7a3d60691cac09430c4defe2aabfa9a1d95adf5a004a9dfb101b98a18e4c108d099d3d4229c9dd26084d2cb2a9da88909d8d4e3da52e093952deb89f3a80196e5aac80388d38529e5c88fc916b6a2d5c903b7ecc89605fecfd08b011c8be7cf029ec49ec135dec9d002fafb0001c5cc9cff0185d09ec15afcf88901c494c2f805c8848179ad8cc1063cede1ff05c4f99458aa8ad20bdc88884f88c5bc2185f3a05af09cfd4dd8b11cda98c5920fa6f0c6821df4e4dfb00be293be9078b9c25ba8dbb123e8f0e2d205e1c3eaf804ffffaed008e79bc4f21ea4ffa3d804ca85c8c0428ee907e08d80ba0153c48087000185fbef03cbf8ed02ca808423e08fb5017ffc870501affbef0b24969fd1ff48ee9ab9059a93e4c00180beb7a80857988c870b2bd3f3ff039a8dcab344e0c7ef900345d4e2cf0009f69ebf01b0828170e1c1e90384cf9b02c58acc2b83face9c09b69be20eb0b7bab005a9ffad04a0c08101f9f3c89902bbf8980250b88f5793ba03b0be9406f8ade0001bedb7cf2d8881840101ffff559ac5bca09c
def q113 : List Nat := eval% seedRows 128 0 v113 []
def v114 : Nat := 0x1dadcb039e590b0021f80c2af04aaa3e801d3fff5f92eeff4f8079ce5028adc91a10a8bb295d10ab4aa839011eeafb8980104bbb0f70283f9c8f14690f282018b8897c206bbefcce30ec5f6e80da392cf8013f6e1c0f803a5f293b920a4c4e2cd0ce3eec080619ac08520d0ed0502f7f68da722cbccfd44a4af910183f292a867fae08c0134fdabc76df8bfb106b6a6de8401d9ec96ba01e7aaedf211e6c39ff0138ec3f8c80383acafcd0381a0e2f220ad8ca50401cbfcef03ccbb930234ddb88739c9ec8c18c8ff0006a792bb8f0368f7a7ff45c2a18a5cfcaae80101f292e59707f1a9d7bd10aec1e18b35ec8eac0eeb8bccba21d2dfab0704dee1c719aebc85020694dc871ce4830af1ecea010bffb9c73cee99d00effe18902cdd09bb00cdfc501d593c1068587b88008db9dd79009ee8fbcd81da0d6a0b2289fadc2f05df7bda5019f9bc5ed04a5888bca0c9cd6b2ba0264e1ef548ace80048cd0e905f5ffac08cfb4db29c9df9326ca8ee902eae6f3268e8093c201c8a0cb66ff80e962a98ee80cedeea80304bdfb84c704b6d3c4d10a9a92a95796b8ea20daa2c0a90202a989ff61a9b1e01990f905a3fee1910747c6debf0bfcf7e022cdc7a80bffc7fb02a1cad8830499eab4e021f4c5daec46a8f9afd902a9c3a1bd5fe6dc0bdf98bb041a92feacff0bb8babb2ddbc08844fc8f9117d0efb55df1c5d3010183e5c1a7039bdcb7f20fecb192b809c4b4bab812bcd5f3b0059fffee13f2c7a945f3b5e91ebb8491050680aeff0e9ec99a0da681da7a80963e9e838a6f91c50002dff8ff21ffb7fd050ac3d18704e89ed6cb5ff28fc0d389
def q114 : List Nat := eval% seedRows 128 0 v114 []
def v115 : Nat := 0x12ecc104e9d3fb0ebeb17b80928403b4a2ae8301b9e9db820bc49c8a012fa9c0a6c704a4f5ded604c88af86fb28f03aed090e30203ff0207f7e0a778fdf89103b69b96800a8681e4b01b8fee9ed80b9ad9bcc002edd1a90b9ca5dcf90384b7b002b5efd5051a8997df019588b0fe02d0ebc08a3cfea4f80383f8c8039db2cd37bd8ebe3bad91d83c9aaa930ad0f9ef807695e4a438ccac852bd19886ba01ade0f6e031ff9db6c2020af79df709b8d0faed32ced790d10d88cebe8068accb9904d3d7e81da59def827dddecbb03aa9acfd104f6eff876d9aae901b4a086c038f1db82dd01ede6099fc5ddf4003e839cb701e7dde264d3d71c97aaa50001e8d4ef0e83a6c27b0182b184d80799c0f8880ce7eaf96de5c88930d1d4d1e2778d0ced849d01429ce38f178c8bf00fe88b1b91b4a1108de02d84cf820aebf890ac01b0d8f888018c8f9ebeb10fcab6f6c80a8dc081e111e2edd82be7e9e3068ae9c6ed0daeb3c0dd0c83dae5a837a6cec0d013eebcf950ccb79278bee0d7b809cacf03ccd985f104bcb89e812f98849091098988beba2af48cf936edd59432e6d0a211eb9eb2e044b78903edf6dd812188eab09029e593a92f9ce2c914acf4a903a2dd95ac32e7d7a16692baa92990890198b388aa68bfcdc12bfff836928b8ee41dad85a9f80becae9208a3e6c6a90302acdbc701159f5bc38f8033feb3e502be9efe0234b9b1ef26f5dbe1010e829fc704f0fffccc0051b4ff8700029dff13ccc3f4f2128eb4afd42ab3fd08a9e2ae8214ddcb0bdbdea5238889e001e9cfebe123dedce217ebbc804ef888b905ea93028b87e3b80201d2a08f6a93f6d7b099
def q115 : List Nat := eval% seedRows 128 0 v115 []
def v116 : Nat := 0x995bb90a00202a3dfd70182b6f1f808f8f0e107e893fe6ba0cbe002d0aecba42783898152f3a8f63faca4a834fbbefe01d1848904cd9286f613d4f7f5830ce793f0c119dba2d97799e918c2bb880001bbdf02cdaff6ba43d2cded05b5a0809402078ccedf07e797c0a144b48efb02d0cd92f908a5bb81ea02f3dbffd031b0cbda0fbf9db91cfed7a902dce4d808fe9ce10cd48fce800c91d8fae006c1a98bd10188cedfb007c4d7e904f395849801ad90fba10d90e4e202f8b5baf922ebecc8e902a2becc0179f6f9df0185aabe997a8bcde5e0018796d8028eadb142b1c2f133a38ebeca06fef5958579f6fbc907b1d98e8503e4f0bc9e0ff5dfab8813f0db4bde9ce20416e2dae59f09bac29f890297ea8a884d8682f8e1059090c4fa21caf79b9a5c9ab1e4e82aeebfd92bf7c1b966f986ec1bc1c2f805d1eeb90201a18d96d7027fe698970219d7ef16bae5da9004bcf8f6a02881a89008bbbac37c89838806dbd7b9d918ffaed7b205f5b9e59d43c29bf50201c5f98f0006898fa717e2d524e7ba01bbf1dbe501dcfbc30507848da7ef2bf3850020afabe9d7118899a79308b4ab8810f99ad1881dc6daffe304bd9b01b9c1c39b0484db06c6979dc6018cf886d501eafceea8028a9cd402b0bff2c13b9dd6d0b40390d708b2df8581030180848f040481efff7e89e6033fa3edbf0909d5c6d0a73fe0d6f516d5d2d902cbda9ed832c182fcb045b9f0940af3f8d0b801b0898db90aeeb8e1dc59e7a595e101afe8bee90305deceb89706fa89fda83fbbb88aa90304e3bfdf0207a0edd76ffd8ab101a8809c06adfbca349486d60287f9ea51faea890170ad9187027bf9ffa8a28f
def q116 : List Nat := eval% seedRows 128 0 v116 []
def v117 : Nat := 0x1b2aad4c240f4f3e124bae4d799678c89c9b10ab6dde3b801aa85a1e0005df1f3af0ad88b80a802dfffab01adbfeaab50f489ca01fc8082059beabb4eede99cd40789e38ea801fb85b5cb018ffc8ba4ca0185aef7c61386f9fb03e6aaafeb548dfef0d41cf19895e532c7c903048cbd818704f6f4b902a0efb616aab6e00192ba85ab06fd80f20d8187f90401aab78f3fa5e0b601f3f48c035c848f54d78fb8da0189d185aac827dc9b01cafddf9ada0d9c9f92aa2eca95c0b25089df09a9f50502c5d0af529d939ab901e5e9e8ce0ad9cdacd801a3b994b41abae3a18909d7da820dcceec2c9088ddea89d03fd8f95a506a8a48ecc3e84edafe10196819f9f9905a688ff9801c8abfd992c87869a9422feb8ce9a04438ecdff4df3a19eba02f6d8998a0ffbc7b8f10498e0e9ba001cf4938bef0183dba51db58b84a303f681e00fd7a30111cfd4b1870ffcceac8552c7ae87b015ff9dcddb01ebd5a9f80001cde4a0a73bf3ab0141a090970cbcea9af014b2e399810284fae6e07a9efba30317dba2e714ac80a7a111f1edf7a000670394ea0ff2f09312e2bfeb9e04becda5f00985d3f5f801e7dcc3f602cab6b89902bce79eb00894b5dfb20181dea5fa0039e6d0d9873f82a497902fb496fba908f5bfcc8a048598ad913da8fee059db8de92cdff108dea6969208b5cad2a001a5bacd0a11b4b5e75abead0277ddd5870b09ffeeaf02a3f6f345ce86e2000bf8c08c8f1490f2bc0398c2b1920fd4c3b6e928adc6f9d106e592a8029fb936f8aea80309ae86d737f291b1019886abb30ed5eb8ba10a8fe7a4a82f86d3f7ac012d9cd8ccdf02f49984f80cf2dea8f846edccf7a8018bb1b4990506d2eeaf39b18b53edc35283989605e4a0e80333cd9ba75281f6de018dccb2c18ae9
def q117 : List Nat := eval% seedRows 128 0 v117 []
def v118 : Nat := 0x14a7a4a3853ff8ad81e840b69d810634fc9aa714eeb501f0b791c006048f90f9df16eccb10f1b5a6d10fd982a5934ab7dbd8a151fbeca4e0258d9ea0930192ebc801a5fffaeb1ff2efc4098fff864ffd88ba0002cec7014bcba08f02adaff10884fdca3cdedfd2c90ca4e1aaa502a4fdb4fa02e4cbf0b4029d9ac4c906bfa3e6f601ddf4a4fb039dcbd4d005d2ffabb80fbc84e001c488c69801fcf2b1a153c6bec5c864edf3fea101bc9c93a06fd7e9abe00389cb8ff801e0abecd80186da9cad01dff18017a9ebbb2cc7bdb1ae01019ff8eeaf04b6edc3b905eefffdd027dfecddf13ff9b6b102fc9e9408abb6ab0df3ecaa8a02fba5dc8925deb8fc990c8093c606a2ad0002d3ade6a732829840bffc82063e8088af0104bff0d7458093950f05f5e5df73c8a9b409fde5f80195fcda900105ffef098c81d0c41293fffbd10403fef4873fcc80029aedb3e005ecd2aef208acbcb201abc7948205fbc08005be91858006bfa1e401bfa8eb01b3a6f1b8069ceaf82fbefad98a01fffbf901b884d3fa01fde89b01fdbcc48304cdfbeca801f489dfd90614a29dff35abdddc8301c3dd93bb5efea2e6f10304b3ffd70205aef8970101b3d983ff5ef7f6ea0de1ec8da40d0bddffff14fec40001aff380ff015dedffe71495bf0301ffda80e70fa4d38cb14ac5dfdde001ecf3dac001b7addfb901b8a0aa0f9789abfa01c6e3c3f003f5e9bef23ac584f841b2f78a0192a9b3a35ba5eba9e001bcfc8801ad85b8fa0902fcafbf028cf8cfca7eadf6b79a72a7c802fb98a11795dafd8006c4cc928007bbdff5830bdd848401b087e7a009dcdadfe0538d89aa8001ba9ca94cacb98a8915fdc495b101b2e9eebfa8cb
def q118 : List Nat := eval% seedRows 128 0 v118 []
def v119 : Nat := 0x1a8a1b09802e880807795fc821d8dfc9ba805dac0827f8cace24dd3c6e0d50285c6dbba041aebe18fb70e9a8dd5c94cb9ab4891ee97e802838f9b950e8fd9b2f902e8a7f48128cf8ad1d2013dada88be755e29880c0020180d5cfa747a2e28106fea2d7a407d4e198c25f83d2c80401cff6c5bf02e1f8ffd001c3f38f9a6897e1e6b90d95be80000ce7f38705cdeadcac07b3a58993058e889fd315f9c69d010181c0edff36c3dae90305bca2b724aaff9070f1fdde1686eec873ddf48258b1f6aa0de58fc4860601dbe5b9df61fb9cf3ea0018efc8d18f01ddf4f5b311fad1e0ad76acaceaf93c8a99f8e15db6d79d8a29a6abd6c118ba8302ab8298c9003cfec3c6ff0196a284a00491a99cd844a2efc2a226b68ab0f801f2ac8191ca0997b3aae109e3cee39b66bfcbb0d505e6aae0a303ca9ed2e4018fdc8047f3fdc976f8a49401d1b997a902a3f6f321dbf2e9fa7febe9014d8fb4ff45dfa2b5ee2989d701c0e1d1980bd3a8a0e80298a893f401d4d5df8301a797d68fd80bb4d7a18c0592efa5e90387fc9c08d681c302b59cb3a302a3f8fcc50bf6f5a7ad3bb1f8eaf81efc84fedd02a1ba91d301ba99b5d81b91cf00019fceefff03f5cfcb8d01eeadd4d802d4f194c20ba1fa949976e9ffe35da1ffcd0180e0cf9a13c9eaf0ab40b9b2e7f02ef18fe1ba049b87ee01c2f0f9a9269bc488a005d201d3eb9ac104fea5e5e053d1f0e8a006bd80d3e001c9eceba305f5eec98a02aecfabd0020199f2ccdf0d999601cfcdf7e05b9388eae80d8e84fd048792b68007b6ba89f801ad86eb04d197f7a577cfcd8142daf7a342c8b501cff6ad09f1ecdb59f499dc000dcea4ae9f027391f705ebeb098cc8e401cb8ab59b029ba8b101cddccae4b3b9
def q119 : List Nat := eval% seedRows 128 0 v119 []
def v120 : Nat := 0x1fe2d7a5a0021dedc8f2ef06d8c08301a7af9806128bfdff27b08103e5d4d18c010bc1cdd7c77f9eaacc9901afb69bf90182a7e6ea24fd859e0297edfc9915e9e8a88b038fdab0b30102b5fbdfbf028aabe0ae0249efbcbfa75df5ffad02c1d8f101f9f3e7f9018390c0b801bbd291a30ef3bceef2010d93c2cf000290b8d1bf0db283f7b01bd8cbdeb402a488b38a27c0e3a20038e48f20b793e87a82b8893fe89888c009e9d68b8006f983bcc401eec1dce201b4e6acc83a83a2e58052f1d70444b8e1df0bcce6b08901efafa6e29d37a9971dc1e504edc2e3e2028bfeeaf8000ad8abd4cf02e9ccf8820258d7f79da71a93e8a1018ab3af9c22c7b29adc52c69783f803b5c6b3c6f80293969cf90256bfcbdf030287a788d72ea0caf002a09bfdf101f5d3f2ae0225c4eb999f07e68bc5b009dfaddbb31788bad58127ec95ad830bfb85b8ab02ffeef7a9058b94b60ba2cf941faeeb04d5c4acc90b99b5a80c8ef49bb00690c0861e8adad60182ebe0a5893cf084c09412c3890687c0820cecafc201f2adfae80e8bb8f6e929c7a901f7abe2d403f8a6dcb902e3e6fdcc1fb5d18b0401e1cc89ff7ca59b89ca0985ceedc90405ffffa70401ec8081870703fff7df067fffff7ffc850184f9d70110bfea8f77c3f1fd2df5ab0116b69ccacf01b9e0948101ffcbd1c16580b2848003fbf0941bd7e4a88411cfb3efd401b8b8f2a8a903a692b3b301f99986c10da4fae2bc03ca8ce922ebf9ca05e1fdf7a17fd7c1b2890f9fff8654fd8f011fffff1e80820c81c08002d8a4a89a0183dcd8f20204efafff01ffd7ddfb03a08e830109f7c3ef12a086c60209e0f099e702efe4bcfc56cd89d38a01a7c4fbe110ab8f87d904e7e6acd20401ffe680870071bf82d7f70cd4bfa88901f3ffe180808a
def q120 : List Nat := eval% seedRows 128 0 v120 []
def v121 : Nat := 0x38bd582e21080e3f0ca0bf2f2c9a111fca6fa02e0aca1b811fed6ea8a01a883d2c1a001b4d78793cb05c4d2dd0fbfecb5a220a7e50190cc81f801a78fffe80188ffcb818c17fcf5f6c901bbe9b9f101a8c8bbdc804dcdbb03aafc84e32ae3c7a01982d4e9b00007c7fed702c4c081b302f5f4ab0aea808401a7ebf2a822bcbd00019de9febdef0b93e803f2cac8f20a8afffec90202dddfff8732e68082be01f39fa5c38a03cae6e3b801ad8cb49aa13291a8908904c4e1adb002dfd3e9a805ba80e5b8019ad0ddb801b4a5a39001a9bec7e101a6b8b5ddd2020393dffbe3f702989da9b3e05895f2cf9a1fed9fe3ea01a4a3a3ffd102b69fde80019b97a1b1056ff8c8af14d2c1b9f860f7dbcde101ebe6eef9019dfdbde00113d4f1c7d710dfff8bb9039791bbf6d80691d3d8148ebab001addde1b88003d7cef89a2dda973a9c8085e814b6f9ede04a93d89da81fb0fdcb04ec8dce9005baf59861c7ebb922e3ef923695ad860288b5eef9199bcb88b308899cfcd30ca5efee32c6c083d90cc8f6fad8019eecdff902bcfcbe8e32d883fcda019086caa40197e3828224efd89ea226fdb9cdbd2b91bf6cb6a19fc05ba0d3cfe00e9aa1e102999fdea401b08bd3b90012b3f9976ba19c83629490c007d5e38602b7c6ba8a1a88b0fada6886d10fd3aebdba45cdeec0910c8b89cee8168c9c8ef80d9a90c9019b89e49a01ddeecbe15de7bea8061ac39b998f09b0b9e6b00a91a0e681098f851380efbdb01f93f38af9018bc8cf01dacb82ff9c31af819d0feddce5f50df4febb08dbbfd3c33084ebed8103a5cbd2a23dc2e0f5bc29a4cb06e987b7e123e9b0e8029dc2b7010e83c723c7d4c7eb0403acebebbf2dc9f169b8c0c4fd25afa994aa60edefa178bdcb8b0bd8890a01a3db80ff01809ddc8931dbf9dda102a0f084998dbc
def q121 : List Nat := eval% seedRows 128 0 v121 []
def v122 : Nat := 0x2afb8f3aa019194d9d804f6a8e9fc01b699fa8b01c9d3a395c60ea89ceac402a2a5f815c3dec818a9c9a0018fefb5da0ca3acb79803918d81ea01c89883cb15a7e0e107decbc7b801d8a3de9ce978fbf6a6c821c88987bb02dcb0b08001f2ef9b0901ebc1d3c71efafae201aecaa4a8018ea7a69819ffb8c8b10ff0b1b4e860f0dcfce811bbc5dec011cba6baf10120eda9b69f000386929be70641d7b2eab7019bc8edd8fa0690d3d3d40187bca509dfdaf5d223ca95fef802b9d2b293b913b3eb830bb4edf4e006b4e3c0a101cb9c9ca08309e4bd948802f8fbbd08f7e98aad0604f3d3c9a71b8cacb6da0109d2c08701ffe69e0cd2d7ec9101a3a99ff48d6ff7bf1eedb3000194b2c7f701ca879b8133f4e18901baf2ceebd00291f3b8c9b80ae6fa051fa9beff02cbfff0b8038ae794a430b2e90195a5f1efe406cad0f9c306bb9abcc818b5aa97d80ad58abdfc0183a3a5f5e821c1b5f81bdb9dd7a432dbdaa80208ecd8e70986f7dfe00193e0e0dcbc02a4c7d6ee90159de9b647d98fa699038fe69e8304b0b1add90f9d90f2e265a8fde99373ded1dec255dfcce802a498bfa00102baf98c970103ff36cb8bfbf504edb1c1011b98f78f02dde9858206fd848c000cfc81bfff11e4c2f404e5b8b894030981e9c68f04bde5fef620c394868a05fbe89440f58a91f201a0e799020c9ccdbad703ffb485b502f6bed08901688999f68701c0eca1fa820102f484908708afe7f61cffcc88910517bf08e6c08602ef9ba7c6000bdc8087018290fd8b062dfd829f0022ccc599e70194e08eac800fc0bc8b03ec9084860305d9898702f3869bee1edffbdcc001a0b5fce8089bfae8e802aedad4a00201bcb7f887bf03f3f3e3a81dccd9b805d7e7faf9019a92e9b2b05eccb28a9c24828fc3d00492b9ccc202ec979688e9fa
def q122 : List Nat := eval% seedRows 128 0 v122 []
def v123 : Nat := 0xe879f3fa4b6810193c1d103a6dab8db01a99adb810193bba1b18802f3b6bb7cb8c2d50003f7cfb99706e9bdd69301eab4f3fb0002b1f4fe87188397f1e117b790b88009f5acf0d10285e5ffe801bcf1f6c90790e58b8206a6cacdf81bb4d4938a23a79de8a920e8999fb947a1ed9fe829d3a28d8e02dcc2dcb106c5fea2bbc305f898e3ca05d2ab838808cad8a6e1fa0105d8c3d4f7018dec9bb802e08affae0106aff580b7032292f8ff03ea9c8f9273a8d197ee18cb8080f85fffffdf98030ea3fff70483e7fc8e1a8fe3c3c3018ce0a621fdfbe0a301c5ffe7a0863fffa8ac8c79e982b3f91ff6f6a0a804a4e3bfbe0289eff3c8aa02128bb0d887020897feff6080850103e6ffe8f70aa7ef0201fffff726ffd39d2f8883a7fc088eaddd990101c8ccaf80e70201ea949bc72f8a83dea018e0d9f9298dfffbf01eeed601fdbeb4868311e9f103a4eae0b2e303a0b6a7a00fbdff8002988ea28001e5c1cff90411b88bef08f782a417a09e8603b6c0f082011a91d4875098b182038fde8f8809e7d3f504a68b8f020a97c2ef2fefd0ac01f493989d0dda9e80ec0e03f3a7bbff01bda6b2faa122ca9bd5ec12bdd582050ddc86ef97229eddce8901b8b7e7f6b023f4bfbfb003c89aac822ea5d2f3f903dbc9888d03e4fc8001eddec6d78601a583e1abb002dce3d7d52e82c9e1a62f908aa0fa0393ddd8c16e98b9c8018ba5f3baf845f8b7efa105aaf7afc10aefa24e93f4f5eb1189d9c68003d2e8d58205ecd786a90ae9e990fa01f2b8cee5f10ba6a380d00591a7e1c501e68bfaeae85af8c5f82fa2938b03999fbff922c1d9f5890397d9b1b3a10290b08dc9db001f9ca9a0875fe896cee80104f189a5ef2e90ae87b30390aca90101ac9bf4cadf0af8a3fb9103f4e1d6bd9901b089f282a02fc08125a2c48a8003b69cb29ca6f8
def q123 : List Nat := eval% seedRows 128 0 v123 []
def v124 : Nat := 0x38bfe3bb2df38de202eedae3c69007f6cdb8980305c2f884bf55968cf1890405c093b0872798d2a802edfe84f0b8018a9e83e917c2c385f92fdacc8001e4a9c3d8a1024fdbfae39f08caee8b800196cb91eac81eb2829aa54d8cc7a7a32feee4898810d9dcbacb0409e7d9bbf76bfbdf0191e682e20395c1ab002db8accf069fb3d6f905d780abeb02d7d39ae0ba038f8797f1c0029ebe93bed02ff983a8f808a9a7a780038aa981b4c00006bfe9ff1abff48105c08b8102bfabf5820119b9fffaaf02a9cb97c98b01d4f393b812fac9e1a015d610af94db05aa90c3d304c7afa2fab807b6eee5e84ee1fb36f8c4a603cbd489d6c205a0a7bef80bdc919a991bebccaa0295f3e705839ec8bb0684c5b5e6ea019cf78df8e806e0c5cea0ec0583b3edea018fc68ecb9a02d6d0dc8aab29b2be96d101c18e999be10283cc92b4029eecfe9cfe1ffde5fa8207bef381b805cbaebb93a2029004b485d5fec30aa4a5a5b204c8d9a5e04fadd693a001a99996808a75b3c6fe01d3effe8d1280a49fb503d4ffc5b40491b1d9b78a1fffe5a2078ecbd4f303bfd5e68d0269f8f8cf03fcffa6b82e928c0181f8d3d5f32ac6abd801b0cdd8800007faffe6f73fe8930204c4a5f29f0194fccf96c906b0dbe7e106a5a0d7d077f6c0baa61683e4eae806dedcc5b92082d6daf35fd3f301ad91f70124bfff2893ec8325f0a3020998dde702a7b5b6a9f801b784e8ced20fd3a08289005daaaed7d707ddd591fb78da959ae80f8db79fae47be9fd881031bdcbeff0004c49cf5e701feb2cfa90501dbf5fbff029c9dc4b3c303ddfbccc001fffffff921de808e408ccde53c989acdc801ed80c59ff101ace5e4ace802dc9c97a9f202c08091c923d3dccd18edccf903d5b7cda2038b9cd1c2258bf991e90104a080c2c708dbfde103b0ffc5a105b1d7a3ac1fa195da04b5ccd8b9888b
def q124 : List Nat := eval% seedRows 128 0 v124 []
def v125 : Nat := 0x188d9f0e203afc6c98901ae96e900039bff4c8dd5dcf016ace59eb902e8bddbf8e107ba9c00578eb1ef0fea91db03829ec2a002c996d3e501f6cda7a807ede7e5a0c1038ceccfcc9a09e092c8b0040287ab8281b774ef93f3bc01979980b202d5f6a3c1eb128fdaa7ed0ac588ec9fd674aaaec1b80c95c0a3f503c59a8cdc9208e08fc2a85ae3c1b905b2aefcc39542ddd5e1b55aeaa18ee501ebdea9bea027c5d0f5883ec0c1d19808d6a591c12fa7aee306d1e0acec13e2c8c3b801499482a99709b087a7da029c8e8ad102c7daf6d4b80c9ba2c88906d2bdd0890102d0a5a0dfc702f6f1e8e0c313bec08201ffcbfa06b2c0fc8c14bbd9bb810709c189d79759e8cb8bfa0fa5dced8102929ae7b9f814a28cdb8540d4d51c99e79791001083bdcbf70698cca7a201f6f8873fafafca38edf7ab9006d0d7a5b1019688c6dddc01bfe6d8808101e088888901a097c3fe5de8b09402a6e593ee03f688b3883591fe92e201c4c080999102ace2a10496c0c2d794018f92a5d5b103e1f0c19b01aa9aa3eef90180bbccebc3098884c4e230a3fca003d0c0a08202fbdce3a0069ee49ccd002a95f9d78f1dd494819a65e89701efb8869bfd1bdff8b08b28b793fffe10b1e5cc88339ae5e1de0485dafcac8202c3e584b5f806d9dfafc9019ea2fa8ae07c888338bf88d0e527c99707ff9394b029b3d288d03c88d8d8b90291d586e6f307aff9c0c804ecffe8d805d689fcad308cbb04e0f5c79e029bffcca12db7d9020d8fdf12c0a202899fda8303d3b185fb2a8293abe848a18cf4a00005daecf7ff19f583b7f911f8c08301ffd08b1bec8fc29a0101e3fff8adc7022febd0b707d094808b2ca2a9fd0003b6879705e1fd8df001cffeb0c1880003829efa81bf0007fffdcf0201bbffff02a3ffc90687bf9f8902b9b0adb937918eb4f90686bbfdfc01ece68290070c8cd78705eeefe7e6d1fd
def q125 : List Nat := eval% seedRows 128 0 v125 []
def v126 : Nat := 0x9aaf0c295a805c6add7fbf309edbaece20002819fc9ac9f15fc97f00ac8c1da9801f5f48005b8d69cd11ea98ccad4a10108ee93cb9c9718d686d9ab019085faccac0fbacfdf9dc83a90da92c207a09793b3b0040793c2cbff6ef1e28683058de7d8d9c107dce6aca8910297ae9ab8a902b5adaab2ed0387e8f3e38107b4a592aee801e2d3dfcfb005ffffdc800384aee88a029cbd8fac8023c1a50188e9fdfeab1ffdda0109c8fe870308b6ffe730a8ba8407bdcb8c8103629e85c704ecf1b6e00107bfc8ffff039dc8f69ee10195e7b999b040adc5db08bea782a102fffa808179f494bac807b1b7b4f4b90138d0870999d7bbfa06fb8ac58907fff388db0104a7b8bef7b70689a5f8f502e3f086e257b8c0dcf0128c80d6bb35a2a98102bbfbe49f800c08afeea98763dbc10191c4e0a87be3eaa2db02b884fcba02f28e98b86ebbd3e5f50cf6d7d6990283bd9db4d90abcdde182ca099fd6df8303b4e3e5e2fd60859eb6c110ad93acd88d07e4e080b20141feffff0cd4e102bde2c08409cbb35d8eb90210f887a731d1ff02dffeb4db08c8a1c38101fc98a50409c6ddb7df01d4d99d0018dec0870008a9aec4d701049ebdf3f7e708f4a8dcc431cd96819206dcd5f4b41981eed10483d883d18a019f99df01f48b82aff60362e5e3bbef0888cec3fd03f1a0ded0ba0024b0d1acef0207d6bfe18f0fd1a1e40009edfba703f69fc58651acfcb0cc19b1c797aa0390e593f89c0262b1949fdf5ae7f990a805cfef9f8d961f838ef6da2797cedbb028e2ba8d910003fc97c5e3df020efdfeff42808007feffbbfe1dffc19a03a3c4a0e8058ef2d2f01efefe06dfcd91a1010fcdc7ff298fd7e925cf97bc09e6bbed7697bca20129e4cda89f03c5d3d685b307f6cdebcc03efa3a2b7d11fefe0bd8009ab95648483c788040bb4f3eff702b2b19ba88804d0b4c08db50063ac9ed8ff08c990d1fddd4ea985b0e307abe5f6ed9ec9
def q126 : List Nat := eval% seedRows 128 0 v126 []
def v127 : Nat := 0x6ac993c2a802f3c3ee888301a5e0a309db9edfe6b116abdfeb07b3b8bfe49464ebef828d2ec3b8b7e27582a000178f80f08f0189c6859bf9068c9fe7be8b08e8df91fa0cfc86f4850de6c19e9ae804e2d301e0cee6b7bc12839fd906d9dfebe5ca03939abf03eff2bd87e41291bad0e30296ebe9a48159f392b48506a99a97a1048eabe4fad816cba0e99a944fded8bea10892fc99e403dac1e3e808d68191a9079cabd0b9e90ae18289c8d5039098d7fc018686dba6e512fbe5addc018dfbb99b10de9ce0e804bc8685bbe001f7e0a7f3c101d0afaaaba00bc5f18de116afacfcb207ff948fdaed02bed8edb8bc0d9cbdcfe10a9da5ed9005eecc96f1a0010caea6b7ff05bcf6a3f3a103e1a0a975b39e88ed28d5cef90cd69db2894bd1e2eeb922ed9c01aeefd1b027a797a1a31ffce407bfafd08c0340ccabdf04b1b3b6fc06cfe2cda96cb290f0eb0101b7a5c298af0481a6b0d5fb07fafb82820c90e3e788069bafcce800048cf2bcd0e707f7fe82ee8c0aabdca10cc0a2d48102a6b7b0a0800719f082d708b3bfac9d27e4c103eac0c7f9a662a79b88f978c58706cbec8bdf82000de1a8d1ceaf30a4b8dcf902b1aad398f403d296829fb103cbb4b0a1e303fffefde007cec0810bc5a1888653edf7c4b90190ccc8bbce0bc1d1808303ffc7d2818206448bfe809718e5bff524d381279ac0890662c29adf0009af90dde4cf012dd8829f0b97a5ce897489eab0c3022391fff70c3af5ffef0b89ce80ac0317bf01ffe4c405e3f4d7a9c93ffff3e301b3fcca86bb10e2ac9fc002ccdbb3c305d5dde8ea8c18edf3d68a18a6cd9312b3bf84f268a9f1e7ed089fb8a791f00bdec39f8d179bbbd59512f7c3c9a123d0b56aa0e1f59a0bb9a9f5a0e304ebf2a99da2068feff2d7886af6c8bb9a1ebffabe0a86e284910020fdbe8f0115d741ffe7a41f93d810bb9705b7eba0900304daf49b8dd70af6a7e1b687a8
def q127 : List Nat := eval% seedRows 128 0 v127 []
def v128 : Nat := 0x798c901a4fdacc3a108c7cde7f0f1019fe3878b07d0a28be59d1891dc83f6c004cb8ffdd8cc02fbb69ee0ea0787d69498ed0197c1b8eb09e4e79b94d501f28aa716cf9ff5ea11a3c0ed8ccd0ea7ce9ab10496f1a0beac0196888bd814c1bb03b0d9ca8d0017f29dbfcf31aef9bcc604c590808ff8048fd9e193fc0fdaac84a3e00181f8dc96e903c5da8bddc00212ccf3fff70bffe7dc8004999bbce9b102a5aea7b1830f89f9de00238dfd9f49c4b6ec109ffbd2aa12a1b4dc018ffde123eecaa009d8bd96a801bce7f4f09807bfe7a3d99c08fccaa3d00eef86a3d2d901d991ec9d8016d1d48afb10f4be838838f5b5ad8808b59fc8d385020183c1ccf708ffeef909f2c1e09206fdc69cf301a09093e5d0559ef1fdd603958d8090d301bb82b293a00edcb8841df78f83e2048ad2afc301dcd7d1fce21dada8d7d1199bb4e1a405cf9fbca401c7efb5d6ee0adab5f6a9001491fbc2e702fcc5f3e9e40299deb6d2e05782a2b913bdcccdeae80b9d89858ae01eb0ed8b81d031bed6f2418fdeca17d7a185e007ccef9cc0d85eb0f4c38118e9dbdde60265a0a3a71591e0c3b102a4fce1e10798bcb3f5e90001ef9ca9c697109bcc8951aa90910fa9eed3e803d89cd0aafd1887feefd50197b4a591e007d9b589012fd3dfcf0cdeb917eac896e808b8938489ae060fe08082a70070ffb8d703c0bc8d0017bdfdff28bff9e83abed107bbe390b907e7fedf84ec1fdff88d01d381a08ed50fa0d7cbfe3ddee101a6f9b189ba07e59ba29bf604c7cef9a8a801d9dcfdc4c406efbede97aa0002808187031e8080870101fffcf71dfbff810f91c2fe8b2d8080800781bca5900308c085dbf72ebec0810cb8ad59acb3810ecef3c1880069deaf970006dee6a0e708c1bafbea41a3b183a305bb91c7c2f90408a5deedcd9f3f8ec8af91006edab2c0e747918c80e40201b296f9fba705c7f7e2d2906e8199908a05d0a0c5e6e80f83e1c1f0f888
def q128 : List Nat := eval% seedRows 128 0 v128 []
def v129 : Nat := 0x1db0b69fdac502b6908ea9820299b9f3f2a05dd2c0810ddfe2a3c6a80544988187042fbcc5fcef01dcece9022fbfabfa8f5ff2fb8a408685810eb296aa97e86ce7faf3921fbda0fce86dc8e3a4b808eca884d5980687959786b01ea1a1adc88005c0f4e0f7a107bfe9b1c5810adeefa4bc8106afdbc08903018cedadcfff118d9bd5e9c807cbdeb9002b919d8db750b5f991002de5c9a38fcf0cde9e848bcb0ae08994a8800192c9d3e79005a28ae7001cb78794fe970eaeaf919cea18d3dfa5edab04c4fd8482d840da91dea015968bc78aa2028ae2f3c8cc01a18b870001c193999715faece4cd2880cecda90ae7abef92d8028dafd5c0e109b1c0f5c84aaabca1e00102cecdadb7a71ec2c1a9f005c0d3fbcd20a3dbaabdbd19cbfce2c965f2b2e6a118b9cef5800198bcc8b7a20d85d5e5b5d1498993db9b019af3b3fe0f86ece38408bfed82eb7ca7cf0ce29efefa9b03048ac5f0df1992f49bcd1ce8aacb9bb8019795cf18e5e2a49a09b5b3169ccab2d5db21b1d8a2dc01a0ec8d0cd6f1ee9edc038eeccad1e80ca18e97dd99199baba4c002f59b8df106d5ceadbdfb2c819e89c80a8ac5cf810017e7c2bfbf65e1fa9ca23184cd9468cea501f1fa8ef49c09a8d480fdf00bf7970030fdc087011781808708f8b0fed301b6fbaaacb004808e8294fe10fca199900206b6b1e1aaff70fe83f9fc078a9dc0b912f8fbfddfa201e8c4c0e1ec15fbc280ca08c3ffbbe146b2c08636f0e917d3ba83a40cbb89cdf00b99af94a79302f8dada8bf113a0cdf9fa0a0be2e2ed88ef65e7fcb1b011d1e9cadbc81bcc99a6c803a087a2d301d5c0eb8bd81f80a0cad3118de929ceaaf79d2bcd959be8f6018cbfafd1e901e5a9a59f90051694cfa7d7026efffc9f209df88109aee6e4894daaf6fb09a3bd9197bc01b0b2ec838003a4a3d7eed81de88fbb97e32c8093d4f814bafb8ba84bf19ef10294b98dc806fbb7b6b60bb8adf3db0afadef1b9368dc9b881a101f38cccf0fa0f8895e0d6881498a9b3bbefdb
def q129 : List Nat := eval% seedRows 128 0 v129 []
def v130 : Nat := 0x30c6abfbf4a208edf7afdbed02e291b4db47dceaf7db14bc98f2d518d7fcccf5801efbf5ebd913bdf5c0c8b11ceff9d4c05f8fc4bbdaba0eff88fc07afc1c08b27efc0bc80288d93c3fa11dcc101bbfb8c0a06e8d281c4ff2fa2fb49e1a2df9a24cff501c08cd7f3d60201d580f5be8f000cdfbfc1af9f2fd0fdbc8e06ad87a901d3fde1f88525edad9f8dbe03d0aaeffea341f5950298efffa30bbe80823dd3d081851cdf9505d595fff90281f1c342f5ecd5c016b2d693aaca3fbffdbbe5018dd6df9c019baced0105d1e19ed98f17ccc2968c8020d7a09eb5fa0004bdcce295ef04dc8fffcde02a8ba48397b22d85f68fc7d805e5e49087c62a98cecece0288ff9cfb15dea9cfb015e6efd0c5953a85c3fe4283f9f9bc800fe889808855a9fffe71819fc1f802e9f1abb914fdd38a8a14e1cdd3d0c0609bbfc7b3a961ab94bc908014b684c3a8e114b186caa88603c79d8fd8c308eec326f08587c20fa69dca8080409dfef68003f987b0ce8208b5b3bef480168483b4b4c813d28ef3b912ebb6b98abe05e89799d20899eb9fb0b80fb5b5cd95a81395edbbfaf2000680bdadcbef08fad9f58fe804bb80e1a3e148fffffe1fb682a481066dbec0870dc9efc105adbf9eae118e82a2d240ada5029ff9a201d8d88ed807bbc68bc4d50ad5aad6decb1dd68ba5cdfe6b9ec08404bf94e1bfbc119ffffffe9873b2a7029bb49c8d02e2808485ab059ac4b3011dbfc5c5af018ae3c08de00204c887af9f0be193a0eae101feb9c8b78c22b8a0f583038cacecedf826b499848d0ac2f9a2a7c927dedd85acb20ce6f7e0b3a22eddd19cdde016f3f485db830162fec08702bda8930116c982988f68d3ffa7ee62f8c08604a095e4b7940bb5fbf585844a9aaee2c802bfd58599b12096cffc880c8fe8e5e3f80bf18fb28da402be92d092f10220a2d5f4d7109cccc1b7ab5980b50065d3cfcbb71db78288a25ffec08601febb86029ebcf48548bfe69909f4ed0cf882eae901c7ffa4fa02c5abf3dd8e1aaaa5f5b90cf0a6e0cccc4aabb957a7f0931fdffac5c097e8
def q130 : List Nat := eval% seedRows 128 0 v130 []
def v131 : Nat := 0x7ef1e0acfeea4afcabcdcf910075e99c82cf13a8f19bfebd18d4bd98bdcc0adfeaf0aa8a31bfe983b18918fe80829ae24d8eb2f1814eeee19ecac102f1ae98f4b141d2e3b3dbd327dfcfcde5b9259acc91dac342eb98808d01849de80009c7e097df3bffffa6cb23f5af86c7f80ddfc89893459de692f7f80121f4faa782bf4b84abc5b119c597982afd8a88f806ba87c0a48901efd8930013a5f4f092df399c854c89dd82d80892e1d3aed10007a7b29093ff1080f380d8fb03d988a2cf890113f6e5b19daf3da4e3b494a801a4fea6c1f1a20f93fefda5b01294c69ba7e301c79bb0dbca0186f8b8c6021ffffeff24ffd3e0bda00fe2b0a1c9a405bdb0dfa0c017a4a296b41fcad6d2ffd202a1bbb58089046ef7efff0250fff79f3c91fe8de20002edf9deef50fbd702aefffa9a04f8fba318ff8cb2860bb4e89f0101bffbc08701fc80850a02bdfac0970405bfbeb8ef97001a9c81d390ef02fcfe84851de5f8f3910b82e1cef8f065d38d07bba8bc8233bdaf85b48d20de89a9fefc7ba7cc908006d0a3d184368e82bfe203ffe880a202c9ad96e507a9cba2a11fcfb58cb0d41ee4da8196ba0402a08083e7df01b6f2c08003b1dfbfa005defeaaa8a079dfe1cd1cbce68a980019db828ddf8f3bc1cedb95f866eb830ed5fceddc8423fe9b9de524bbd7da95a80528949b818f0105d0b3da9abf1788f1b8c9da69ae9bafa9ed0bfa8183fdf811daf593fde23edbaa91818a76cce296cb14e0bf8ab5b10381c9ebc1fa049ff488a7b101499087a0971e85fdc3b6ee1ad280d4bcc40fb2f1ebd9b201a0e8c0821dbac9118ce9bdda0498d39f94bb49aba9b3aa0f88bff115d3d2b3f3fc07efb9aededc038786a498c30181d3e488f847ca8fbbc81597ed9f98f50ab2e0d29cea09fa82ce80865cb5dd9be217b7f7bacce001ec9791b8ec78a7f6d2cb029ad7c4ce04b2d6faeba801d2ff83b8e51592e8aa8c880566ffffff001f98839c8700019abec08700158dfbe5b703cae1cdfdd005f29fc1fce91085f1d6f49331f2edcc88338a9082338ba8fdc7e88c
def q131 : List Nat := eval% seedRows 128 0 v131 []
def v132 : Nat := 0x19eaceda5eda03190faf4d2da4ddb808ffdb606ec8082a603b5ffc9a104ccc7f4980181ffb8d4ec13abb54cffe3b350d9efdced2ed790cfa10403b6b7db874782c0d6818201cfc2a1ddf0b10aadeac8d1b305d49cf9bf8868ad912682cfdae5b51cbce591ee10ab8396bec201ead4e9afc00c848ddf998320dde5fbb9c1018aa2b9b9802ee6ab28d2b3a2cecb02fef288fff60183ab80aed9ea0b93b2808002c3ff9df1eea03e83faebefe607b9d0f686890209d8a7ebd6a74097f5fad2f4018fe594f5a81dc1e382dbf30afbe2f888a50382c5fed344ffe6ea818a0005829880870402a5dfddff59fff1fd78c5fc99fb22c5b10202b884969f000381efebff3ff8fb8c948855f4f0b8ddf232919cd9ebf836fbf5f1f698000385ffa7977a87f7eccd3af1e6acfa4be0a1ffa80881f5f6e478ffd1eda10fa183faa121f7d8a0fe42fbd7f8e00180c7f9e8fc800c83c0b1dfea0db1af019db7b0f28ed32aa09efed2d102e3eec0830184b892d3defb01b197e792c2882ea38ac899f201e4fce0dbd09b0701dafbb5df23ae84deed02c8b79dd14ba38a8e8b0110fc83dc90ef60d8db91edb227b5f5f0c3f101f1b1eea2a52b8bfbf588a859f19883c811a8fce1ba09cb9dd4d6900cc9a7d1efa055f8c2e4cb28bbe5e4909c5be3bc82b3f934e0d89dfc9504e2a28cabda03a4e7eddbc232f5e486aea90002b2c9c0871d8db3aabb26dafae08973e0f484edd452badab6ab04daf9c8f90bcb9e97950101998bbb83b0e74eacab9c8ac330fea9f1c4cd029ff8c08304e1adab930ee6feaacce504d2e7edcca9031c9e99bbfeff4f87f0bbed8407f99ec4908b06a7a5e90401bedfffb75cefffe307a7a9a97fedfa80f20201fffff75cb2a3fc8a01b5c0d7b08dfb06db9a8989e809e68c827be0d8d4a45680add42cdaf6f5d7b00029d7c0d7838737b588d0d9c32ba798dcaad10002859fddf752a9fdc0db03b9bddea62c9793f8fc2f93b180f4c545aff8a5f4d1013abdfe99e187028181c483fa06febbfba87cc2c501afe191d42589efe092e001b0b5acb8b39551f0d8e7edd2c9
def q132 : List Nat := eval% seedRows 128 0 v132 []
def v133 : Nat := 0x268bb6cc82a801dfc88a9fc5e101dda9eba5afc004d2b0dedcbfbb2597b791b58c01a9c4dfd7a2fb0191e1a7c18902c0a4d48ff00ae796cfcad6fa0202899bbbafd59701919dd4f6968002cbe0d7c9dafa0fbd8dfaea0103ffbbe087a71bcaaec1810701bbadfdb0c8870aa38ad2e2878201baa6f8c782019596dc83a98104a6c880bd81b205c195ffd5048ac6f3e8a908f6e19bf490ca0788bbc2bce79b02be929a9e85d001bfcbbfff9cd04d95dbcdbe8202c299cdfab159b99555bbfbd1a901d388f998f08402b6cfc6f3e88801bdbaecbcdb75ccd481ed8006e592c08203bfefd294c69a48eedfc8ebf30fbd91bf980303c79eb4c1a73b9fd1aca3c003819edcaca13edb9dafb1c002d4fbdc8cafb00186fcbbce92a153a9c8a6f38001fc87d903b7e6a08f89c8049ae4c0840184d38aabac8001dbcd82e894a8019f8edbd787fd7dc3eef7880015fdb1ecfcd752c7fc91fa66afaec8b6b90280bf9ab8a0ba7fbd86c7bac807cebfe08903fce3f0a0f9028384feddfa0cb7e181a905e7dac0850381ca80a8c2e45a8fdfbebec81090cfa6999822a3f9b3ae93029bc29fb693801295d4eee3935aead102d9ba9482967592baeed3f40789ec84d48c8547d3df02a0a1d5c9d6e803a488b101dd91db9fce1293d9a292fc6d8fa6c8eada0198f0d49bd338a58de4c001dfed92d495019788e8e7afa02ec0a5bcce916392d681f19c68d6e5b5c9cd07e896e38cf07e8397eee00dbdd5b6fde501c28ca8808016ac9b8091c042b6c5d2d4ea01e5dc8fd2d3d04cf4b4bca7ac03e281f39d8322a782c8c804c4969fc00002ecf0cee580ff6eebd292f78001ff8bbf8cc904d991fcf7b91ccd80fcf4840295abf3ef940ce294f3a0e947bac2808d01e0b79e97ff80000ade808701b9f8c298c425ff9bf80280b7eac4c22793a159ee99935fa9ced5c05d8aab9f89b8158fcdd3fbfd1885a5e39015f28d035e92f6cdb0ff0180beea88fc8002c5cac79c81c445f1b0e4dbf00fa2ac94a6da52e3ed01048ff580af06f09fffd302e1f7bfabe1880292f5c392d31098a38b01e0a6a781b3b002daec91b6b3f80303fff73ce9f7a782a802b4929eaacde001afb0b4d3e9c37ba3d58bf18b23a1a4b6d3c806fe930196c3ccfcea87ec
def q133 : List Nat := eval% seedRows 128 0 v133 []
def v134 : Nat := 0x1acbdcf483e7b104b8b1b08f8148ac8bbce3018afac88290e90699a3fe938eda36e5ad0bebbbf9baace404c2c786d3f7e305e4a2f9b3afc411b8fbdcefd0dc49defd3796e080b8199f9d89aa0ae6c8d4eca105d38acad8fb05b9c9f6e1ad980ed4ebb6cf9bd801e0f7e782e9a20ffdfdf7a19124bfb6f89ca8b020ab96d1a7c5c00afb98bdc5b2b81289d6e4afbcc816ce9308a78083ac08fde081a4a1128fb8c89cd9b8098efdbbfdfc18a3d68df28a0be6d78a96a00dbfa102a5f4c8dabac401ecc0d5e9b6891c89abd2a9fc219ef7e7e68a8104f68d8acd929006ced2f0b784a104a8d1affdeeb30005b1ff90bf0bb8cdd1bfe803f4aee0d1c18407e8e1eaa0818104978ef3befa822ef1bcf4810fb891e490f92db3d6b5c90b8fd9fb8aa40592feebffc402fae7cd15ece7e7b1d5b924e7c503b2b0f698d2d204ffccd0d0e0a11cd8b5eefeb8ba07fea382f6a3820484a2aa95f98013f4e0d0b20ce5c493cfd3d213a7fec0830691cfb69082408be49889e202d8bcda8ff5a00182a0b085f80607cde3d2adaf069ce7d5efa5a07bfff2fbeba805ada2b8f4e80f97faa1f5b8b40297c9caaabfdb1ddbcfb7c1e003958e9fa1c9c811ec8ec08144b3c5f4f90597bbab97efce0043fcff03dff5cda2b7c802f2d8e781cc8a0002f6d091d9d3ef01d6c7aea2bdd046ace1fd8ac801fd9fa902fd8e91d4b39d08dcb8cdaec0e505d5fffffdfd02beffac818a10bfcec08423cbb09bd00af7b6f3a5a6b30011b7db9af1df22aebef99defa809ce86f70605b8d6a4f9c2870e8eabf0b2069e9efabd869a02e8fb8f94e5c00defc8e9071ff0a4bfff010dd7fec08703e081c4fff8099e8bf88fbcf104acd0ecf591018fb9dd9d89e90281affffec8d808dfbcc7e8dfa006eedffdf69ba807c0e5ecc0800394d6ad838111dde501fd98be97fddb17ecb302b8c4ffffecab01a6a2bbb9c8da0293e684b68bb20618809fffff0888deffe403f79fc0a401fff3e7d9c4845eb4979b87e107f4f2a4aa05a1b4cbfad0802083fdeedc05b7bc8291ae02a29edef6de01fca9a1b0c8c503b695f4e0f101fdf9fae4eff203bdfcafb4f7cd0ba2e9c08317c0cbcaf6b805a983858190e60005a2bffaf1af07aabedf010293bce4d7ff01b4cebc94881ee0a0ffc7f80790cde197dc88098ceccb81e58302e6a1a1ab8003b4e7cba5acbff8
def q134 : List Nat := eval% seedRows 128 0 v134 []
def v135 : Nat := 0x2db388c690a1b8f0801390f7c1e7d6878f82059c80e59faebff3a004c8ad86ffb6baaa9a05cf828eac9b85e2ca08d0fdb388bff182188286d49398c0840197f581f5bdeddaa302d088b9b5eef9edc0679ebdfff38c98a00ab9889187f0a0832ea8a3dac583c0810b9099c48480908d02dceea9e0d7d0ee2e92cc86c088af990ab7b1aed8de80860023cccee4d3e090ff37bc98c082e1e6e20e8fe9f914889292fcaf9899001df6a9a4e2dd808f0cdaf2e2e6ea9b8503f8b1f5e483d58605ad84e7aa9cf78201838ad4e6c0e8800dcb96a997e4c7e001dd9395cdd2a0a20106f5d1aa9ff1b88701affd96f7de81830be1ebddef820182ece7a120a5c1cf02f7bfffa4a490cd0dda81feedf5a6da02a5ade491caf7e0000af98cbbecdfe187078bff8df9a089a901a3adbee1b8d804f99fc384f3958303ea9dd136b0f0e50206bd9be288fba9af079481de8296b2a14df5b08ac1c8991de0e3b38895a501e4c39cdbaff0e60ebfc4cb3ff5e8e8a8e6b902bccb9d8f8398e85bffab9ed281800180bee084f1f08201b9f9fec0800186868eacdbc5805ce2b58d01bef98ce4d68c8c03c2a0e78de8ce99789ec3e5f7a8e20be7bedca0c8810399fbf50bd8a1a8dfc0880402c0df90fffff73189abfff9e97f80a8e6b5fc9802cdbdf2cce1ec827095ecc3c3f1914a9ee1bd82b3f9033ee09287aaf88f025395b5c4ffe797018dc785b8fbebc92dc0f1dfd4d39b119ecfa4a6db8001d8bad321a8f9ee80910bf78aa10460dff2dbd1fcf73798fcc5b0c2d9018fc2ee8aee8bbc4899f985f0f804a3f7c7acba8822c0b9b8b4db800db0c1d282defe33d7a8aacdfc9017dea2cceff10cd3d4a3e8e4800133db91bbf7c08723a4cce2c6b3f0128ae092998ad81bf8a8ffbcedf0218dd4fe8ba821d7d58ec8a20bbc80e2d7b08222f8e8cfbc91802fa99c91affaf2019692afb8ee2bdefaabc0cea01ffbfbeec2a21c9ca780b3baf035bfd3fec5dbd22eaf89fddbc0a943d4e6999cdbe010b18c999cb310e9a2c98ff02dc180bc93ffb805a180c0ea8c983d8d82c0b9b8c1158aacfbebca02bacf8addfc811cfdacc6ad808021e4c5dfb0a94ea2d8f10063ff82808f0be3cde90530c1f7e4f70fabbf8699812ffd9e82891ffefc809207d4ffd8b7d001b4ff8e9b8093138beee8849be80bbdad8deaa9b90ff8fbdfc0bdeb06d4a3c3c590033b82f8e2c6e59f0ca7ff99b99cd824a982fafa8bec19cde4c4e292800bc3cec4a492f2078cc8fb82e9b21ffdc78ef39e800caff3a3e4938c89
def q135 : List Nat := eval% seedRows 118 0 v135 []
def ps : Array Nat := ([q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19,q20,q21,q22,q23,q24,q25,q26,q27,q28,q29,q30,q31,q32,q33,q34,q35,q36,q37,q38,q39,q40,q41,q42,q43,q44,q45,q46,q47,q48,q49,q50,q51,q52,q53,q54,q55,q56,q57,q58,q59,q60,q61,q62,q63,q64,q65,q66,q67,q68,q69,q70,q71,q72,q73,q74,q75,q76,q77,q78,q79,q80,q81,q82,q83,q84,q85,q86,q87,q88,q89,q90,q91,q92,q93,q94,q95,q96,q97,q98,q99,q100,q101,q102,q103,q104,q105,q106,q107,q108,q109,q110,q111,q112,q113,q114,q115,q116,q117,q118,q119,q120,q121,q122,q123,q124,q125,q126,q127,q128,q129,q130,q131,q132,q133,q134,q135].flatten.mergeSort (· ≤ ·)).toArray
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j0 : JumpBook.Page := ⟨eval% tree ps 10 0 128, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j1 : JumpBook.Page := ⟨eval% tree ps 10 128 256, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j2 : JumpBook.Page := ⟨eval% tree ps 10 256 384, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j3 : JumpBook.Page := ⟨eval% tree ps 10 384 512, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j4 : JumpBook.Page := ⟨eval% tree ps 10 512 640, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j5 : JumpBook.Page := ⟨eval% tree ps 10 640 768, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j6 : JumpBook.Page := ⟨eval% tree ps 10 768 896, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j7 : JumpBook.Page := ⟨eval% tree ps 10 896 1024, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j8 : JumpBook.Page := ⟨eval% tree ps 10 1024 1152, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j9 : JumpBook.Page := ⟨eval% tree ps 10 1152 1280, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j10 : JumpBook.Page := ⟨eval% tree ps 10 1280 1408, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j11 : JumpBook.Page := ⟨eval% tree ps 10 1408 1536, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j12 : JumpBook.Page := ⟨eval% tree ps 10 1536 1664, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j13 : JumpBook.Page := ⟨eval% tree ps 10 1664 1792, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j14 : JumpBook.Page := ⟨eval% tree ps 10 1792 1920, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j15 : JumpBook.Page := ⟨eval% tree ps 10 1920 2048, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j16 : JumpBook.Page := ⟨eval% tree ps 10 2048 2176, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j17 : JumpBook.Page := ⟨eval% tree ps 10 2176 2304, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j18 : JumpBook.Page := ⟨eval% tree ps 10 2304 2432, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j19 : JumpBook.Page := ⟨eval% tree ps 10 2432 2560, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j20 : JumpBook.Page := ⟨eval% tree ps 10 2560 2688, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j21 : JumpBook.Page := ⟨eval% tree ps 10 2688 2816, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j22 : JumpBook.Page := ⟨eval% tree ps 10 2816 2944, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j23 : JumpBook.Page := ⟨eval% tree ps 10 2944 3072, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j24 : JumpBook.Page := ⟨eval% tree ps 10 3072 3200, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j25 : JumpBook.Page := ⟨eval% tree ps 10 3200 3328, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j26 : JumpBook.Page := ⟨eval% tree ps 10 3328 3456, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j27 : JumpBook.Page := ⟨eval% tree ps 10 3456 3584, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j28 : JumpBook.Page := ⟨eval% tree ps 10 3584 3712, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j29 : JumpBook.Page := ⟨eval% tree ps 10 3712 3840, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j30 : JumpBook.Page := ⟨eval% tree ps 10 3840 3968, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j31 : JumpBook.Page := ⟨eval% tree ps 10 3968 4096, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j32 : JumpBook.Page := ⟨eval% tree ps 10 4096 4224, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j33 : JumpBook.Page := ⟨eval% tree ps 10 4224 4352, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j34 : JumpBook.Page := ⟨eval% tree ps 10 4352 4480, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j35 : JumpBook.Page := ⟨eval% tree ps 10 4480 4608, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j36 : JumpBook.Page := ⟨eval% tree ps 10 4608 4736, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j37 : JumpBook.Page := ⟨eval% tree ps 10 4736 4864, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j38 : JumpBook.Page := ⟨eval% tree ps 10 4864 4992, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j39 : JumpBook.Page := ⟨eval% tree ps 10 4992 5120, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j40 : JumpBook.Page := ⟨eval% tree ps 10 5120 5248, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j41 : JumpBook.Page := ⟨eval% tree ps 10 5248 5376, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j42 : JumpBook.Page := ⟨eval% tree ps 10 5376 5504, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j43 : JumpBook.Page := ⟨eval% tree ps 10 5504 5632, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j44 : JumpBook.Page := ⟨eval% tree ps 10 5632 5760, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j45 : JumpBook.Page := ⟨eval% tree ps 10 5760 5888, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j46 : JumpBook.Page := ⟨eval% tree ps 10 5888 6016, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j47 : JumpBook.Page := ⟨eval% tree ps 10 6016 6144, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j48 : JumpBook.Page := ⟨eval% tree ps 10 6144 6272, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j49 : JumpBook.Page := ⟨eval% tree ps 10 6272 6400, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j50 : JumpBook.Page := ⟨eval% tree ps 10 6400 6528, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j51 : JumpBook.Page := ⟨eval% tree ps 10 6528 6656, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j52 : JumpBook.Page := ⟨eval% tree ps 10 6656 6784, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j53 : JumpBook.Page := ⟨eval% tree ps 10 6784 6912, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j54 : JumpBook.Page := ⟨eval% tree ps 10 6912 7040, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j55 : JumpBook.Page := ⟨eval% tree ps 10 7040 7168, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j56 : JumpBook.Page := ⟨eval% tree ps 10 7168 7296, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j57 : JumpBook.Page := ⟨eval% tree ps 10 7296 7424, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j58 : JumpBook.Page := ⟨eval% tree ps 10 7424 7552, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j59 : JumpBook.Page := ⟨eval% tree ps 10 7552 7680, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j60 : JumpBook.Page := ⟨eval% tree ps 10 7680 7808, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j61 : JumpBook.Page := ⟨eval% tree ps 10 7808 7936, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j62 : JumpBook.Page := ⟨eval% tree ps 10 7936 8057, by decide +kernel⟩
def jumps : JumpBook.Index := (.fork 7129584127 ((.fork 147164551 ((.fork 7495903 ((.fork 407923 ((.fork 18127 (.leaf j0) ((.fork 109303 (.leaf j1) (.leaf j2))))) ((.fork 2075263 ((.fork 1002143 (.leaf j3) (.leaf j4))) ((.fork 4041361 (.leaf j5) (.leaf j6))))))) ((.fork 44678653 ((.fork 18741007 ((.fork 12177343 (.leaf j7) (.leaf j8))) ((.fork 28985503 (.leaf j9) (.leaf j10))))) ((.fork 85516141 ((.fork 62439127 (.leaf j11) (.leaf j12))) ((.fork 112096177 (.leaf j13) (.leaf j14))))))))) ((.fork 1220552197 ((.fork 440041471 ((.fork 252136351 ((.fork 200555743 (.leaf j15) (.leaf j16))) ((.fork 323944447 (.leaf j17) (.leaf j18))))) ((.fork 763883101 ((.fork 553580543 (.leaf j19) (.leaf j20))) ((.fork 950348863 (.leaf j21) (.leaf j22))))))) ((.fork 3210065791 ((.fork 1997810041 ((.fork 1622105077 (.leaf j23) (.leaf j24))) ((.fork 2482573237 (.leaf j25) (.leaf j26))))) ((.fork 4740492103 ((.fork 3817485703 (.leaf j27) (.leaf j28))) ((.fork 6099651967 (.leaf j29) (.leaf j30))))))))))) ((.fork 281016844543 ((.fork 36814632271 ((.fork 16258464367 ((.fork 10434900631 ((.fork 8823180481 (.leaf j31) (.leaf j32))) ((.fork 13050944383 (.leaf j33) (.leaf j34))))) ((.fork 25677455623 ((.fork 19910073971 (.leaf j35) (.leaf j36))) ((.fork 29431419673 (.leaf j37) (.leaf j38))))))) ((.fork 103972489727 ((.fork 58892497687 ((.fork 46866893287 (.leaf j39) (.leaf j40))) ((.fork 79034903551 (.leaf j41) (.leaf j42))))) ((.fork 167241880243 ((.fork 137239158283 (.leaf j43) (.leaf j44))) ((.fork 219307441447 (.leaf j45) (.leaf j46))))))))) ((.fork 3128865185791 ((.fork 821329162333 ((.fork 456170984641 ((.fork 374958489727 (.leaf j47) (.leaf j48))) ((.fork 607466960767 (.leaf j49) (.leaf j50))))) ((.fork 1536118882303 ((.fork 1057028931583 (.leaf j51) (.leaf j52))) ((.fork 2130008150047 (.leaf j53) (.leaf j54))))))) ((.fork 26383967320063 ((.fork 7138554281983 ((.fork 4492460114047 (.leaf j55) (.leaf j56))) ((.fork 13080255791101 (.leaf j57) (.leaf j58))))) ((.fork 204786448187263 ((.fork 57092287233343 (.leaf j59) (.leaf j60))) ((.fork 1090709060854081 (.leaf j61) (.leaf j62))))))))))))

end Seed
def jump (p : ℕ) := Seed.jumps.get p
def hitPrime (z : ℕ) := z/32
def hitJump (z : ℕ) := z%32+1

def RowData.valid (r : RowData) : Bool :=
  verifyRow (r.hits.map hitPrime) r.k (2*r.w) r.cert &&
    r.hits.all (fun z => hitJump z == jump (hitPrime z))

theorem next_dyadic {R : Finset ℕ} {O F : List ℕ} {N t p i d : ℕ}
    (s : Feasible R O N (3*O.prod) (2^t)) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q)
    (hf : (d,F) ∈ splits O) (eq : p+1=2^i*d) :
    Feasible (R.erase p) (p::F.reverse) (p+1) (3*(p::F.reverse).prod) (2^(t+((p+1)/d).log2)) := by
  have x := next_state s hp least hf eq
  have dd : 0 < d := by
    by_contra! h
    have hz : d=0 := by omega
    simp [hz] at eq
  have eqi : ((p+1)/d).log2 = i := by rw [eq,Nat.mul_div_cancel _ dd, Nat.log2_two_pow]
  rw [eqi]
  have perm : (p::F).Perm (p::F.reverse) := List.Perm.cons p (List.reverse_perm F).symm
  have prodEq := perm.prod_eq
  have scaleA : 3*O.prod*p = d*(3*(p::F.reverse).prod) := by
    rw [←prodEq,(split_resources hf).2,List.prod_cons]; ring
  have scaleB : 2^t*(p+1)=d*2^(t+i) := by rw [eq,pow_add]; ring
  refine ⟨x.primes,fun q h => x.reserves q (perm.mem_iff.mpr h), perm.nodup_iff.mp x.distinct,
    fun q h => x.free q (perm.mem_iff.mpr h),x.absent,x.floor,?_,?_,?_⟩
  · simpa only [←prodEq] using x.ledger
  · have h := x.below
    rw [scaleA,scaleB,mul_assoc,mul_assoc] at h
    exact Nat.lt_of_mul_lt_mul_left h
  · have h := x.near
    rw [scaleA,scaleB] at h
    apply Nat.le_of_mul_le_mul_left (c:=d) _ dd
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h

def Dead (N t : ℕ) (O : List ℕ) : Prop := ∀ R : Finset ℕ, ¬ Feasible R O N (3*O.prod) (2^t)

theorem shape_no_internal {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (no : ∀ q ∈ R, ¬ q ∣ p+1) :
    ∃ i d F, 1 ≤ i ∧ (d,F) ∈ splits O ∧ p+1 = 2^i*d := by
  obtain ⟨i,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (Nat.succ_ne_zero _) 2 (by decide)
  have pr := (s.primes p hp).1
  have pgt := (s.primes p hp).2
  have evenSucc : 2 ∣ p+1 := by rcases pr.eq_two_or_odd with h|h <;> omega
  have ipos : 1 ≤ i := by
    by_contra! hz
    have : i=0 := by omega
    rw [this,pow_zero,one_mul] at eq
    exact hd (eq ▸ evenSucc)
  have cop : d.Coprime (∏ q ∈ R,q) := Nat.coprime_prod_right_iff.mpr (fun q hq => by
    refine ((s.primes q hq).1.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hdvd : q ∣ p+1 := eq ▸ h.trans (dvd_mul_left _ _)
    exact no q hq hdvd)
  obtain ⟨a,ledger⟩ := s.ledger
  have dd : d ∣ 2^a*O.prod*(∏ q ∈ R,q) :=
    (show d ∣ p+1 by rw [eq]; exact dvd_mul_left _ _).trans
      ((Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp).trans ledger)
  have copTwo : d.Coprime (2^a) := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right a
  obtain ⟨F,hF⟩ := split_of_dvd O s.reserves d (copTwo.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right dd))
  exact ⟨i,d,F,ipos,hF,eq⟩

theorem weight_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ weight p := by
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold weight
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem jump_pos (p : ℕ) : 1 ≤ jump p := (Seed.jumps.safe p).1
theorem jump_excludes (p j : ℕ) (hj : 1 ≤ j) (lt : j < jump p) : ¬ (2*j*p-1).Prime :=
  (Seed.jumps.safe p).2 j hj lt

theorem edge_floor {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (rgt : 3<r) (qgt : 3<q)
    (hd : r ∣ q+1) : 2*jump r*r-1 ≤ q := by
  obtain ⟨m,hm⟩ := hd
  have evenQ : 2 ∣ q+1 := by rcases hq.eq_two_or_odd with h|h <;> omega
  have oddR : ¬2 ∣ r := by rcases hr.eq_two_or_odd with h|h <;> omega
  obtain ⟨j,hj⟩ := (Nat.prime_two.dvd_mul.mp (hm ▸ evenQ)).resolve_left oddR
  have eq : q+1=2*j*r := by rw [hm,hj]; ring
  have pos : 1 ≤ j := by
    by_contra! h
    obtain rfl : j=0 := by omega
    simp at eq
  have bound : jump r ≤ j := by
    by_contra! hjump
    exact jump_excludes r j pos hjump ((show 2*j*r-1=q by omega).symm ▸ hq)
  have scaled := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 bound)
  omega

def chainWeight (p : ℕ) : ℚ := (1+1/(p:ℚ))*weight (2*jump p*p-1)

theorem jump_floor {p : ℕ} (hp : 2 ≤ p) : 2*p-1 ≤ 2*jump p*p-1 := by
  have h := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 (jump_pos p))
  omega

theorem chain_le {p : ℕ} (hp : 2 ≤ p) : chainWeight p ≤ weight p := by
  have hf := jump_floor hp
  have floor : 2 ≤ 2*p-1 := by omega
  have hw := B_anti floor hf
  have nn : (0:ℚ) ≤ 1+1/(p:ℚ) := by positivity
  have pos : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold chainWeight
  calc
    _ ≤ (1+1/(p:ℚ))*weight (2*p-1) := mul_le_mul_of_nonneg_left hw nn
    _ = weight p := by
      unfold weight
      push_cast [Nat.cast_sub (by omega : 1≤2*p)]
      have u : (p:ℚ) ≠ 0 := by linarith
      have frac : (1:ℚ)+1/p = ((p:ℚ)+1)/p := by
        apply (eq_div_iff u).2
        rw [add_mul,one_mul,div_mul_cancel₀ _ u]
      rw [frac,div_mul_div_comm]
      apply (div_eq_div_iff (mul_ne_zero u (by linarith)) (by linarith)).2
      ring

theorem chain_base {p : ℕ} (hp : 2 ≤ p) : 1+1/(p:ℚ) ≤ chainWeight p := by
  have h := jump_floor hp
  have w := weight_one (show 2 ≤ 2*jump p*p-1 by omega)
  exact le_mul_of_one_le_right (by positivity) w

theorem chain_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ chainWeight p :=
  (le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(p:ℚ))).trans (chain_base hp)

theorem chain_step {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (qgt : 3<q)
    (pgt : 3<p) (hd : q ∣ p+1) : (1+1/(q:ℚ))*chainWeight p ≤ chainWeight q := by
  have lo := edge_floor hq hp qgt pgt hd
  have elementary := jump_floor hq.two_le
  exact mul_le_mul_of_nonneg_left ((chain_le hp.two_le).trans (B_anti (by omega) lo)) (by positivity)

theorem chain_ratio {p : ℕ} (hp : 2 ≤ p) :
    chainWeight p = ((jump p * (p+1) : ℕ) : ℚ) / ((jump p*p-1 : ℕ) : ℚ) := by
  have j := jump_pos p
  have jp : 2 ≤ jump p*p := (Nat.le_mul_of_pos_left p j).trans' hp
  have hh : (2:ℚ) ≤ p := by exact_mod_cast hp
  have jj : (1:ℚ) ≤ jump p := by exact_mod_cast j
  have hhj : (2:ℚ) ≤ (jump p:ℚ)*p := by exact_mod_cast jp
  unfold chainWeight weight
  rw [Nat.mul_assoc 2 (jump p) p]
  push_cast [Nat.cast_sub (by omega : 1≤2*(jump p*p)),Nat.cast_sub (by omega : 1≤jump p*p)]
  have u : (p:ℚ) ≠ 0 := by linarith
  have frac : (1:ℚ)+1/p = ((p:ℚ)+1)/p := by
    apply (eq_div_iff u).2
    rw [add_mul,one_mul,div_mul_cancel₀ _ u]
  rw [frac,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero u (by linarith)) (by linarith)).2
  ring

theorem roots_bound {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (C : Finset ℕ)
    (cp : ∀ p ∈ C, 2 ≤ p)
    (cover : ∀ p ∈ R, p < H → (∀ q ∈ R, ¬q ∣ p+1) → p ∈ C) :
    ∏ q ∈ R, (1+1/(q:ℚ)) ≤
      (∏ q ∈ C, chainWeight q) * (weight H ^ O.length * (((H:ℚ)+1)/((H:ℚ)-3))) := by
  classical
  let F := O.toFinset
  have ids : (∏ q ∈ F,q) = O.prod := by rw [List.prod_toFinset _ s.distinct,List.map_id']
  obtain ⟨a,hled⟩ := s.ledger
  rw [←ids] at hled
  have pr (p : ℕ) (hp : p ∈ R) := (s.primes p hp).1
  have ps : ∀ q ∈ R ∪ F, q.Prime := fun q hq =>
    (Finset.mem_union.mp hq).elim (pr q) (fun h => s.reserves q (List.mem_toFinset.mp h))
  have sep : Disjoint R F := Finset.disjoint_left.mpr (fun q hR hF => s.free q (List.mem_toFinset.mp hF) hR)
  have budget (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) := factorBudget ps sep hled hr h2
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have info {p r : ℕ} (hp : p ∈ R) (hr : r.Prime) (h2 : r ≠ 2) (hd : r ∣ p+1) :
      r ∈ R ∪ F ∧ 2*r ≤ p+1 := by
    have d := demand hd hr
    have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization r) (fun q _ => Nat.zero_le _) hp
    have b := budget r hr h2
    exact ⟨by by_contra h; rw [if_neg h] at b; omega,
      two_mul_le hr h2 (pr p hp) (by have := (s.primes p hp).2; omega) hd⟩
  have unique {p q r : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hr : r.Prime) (h2 : r ≠ 2)
      (hd : r ∣ p+1) (he : r ∣ q+1) : p=q := by
    by_contra ne
    have dp := demand hd hr
    have dq := demand he hr
    have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization r) pair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at le
    have b := budget r hr h2
    rw [if_pos (info hp hr h2 hd).1] at b
    omega
  obtain ⟨g,hg⟩ := exists_child F
  have internal {p : ℕ} (h : g p ∈ R) : g p ≠ 1 := fun eq => (pr _ h).ne_one eq
  have inc {p : ℕ} (hp : p ∈ R) (h : g p ∈ R) : 2*g p ≤ p+1 := by
    obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (internal h)
    exact (info hp hr h2 (hg p).1).2
  have paths := path_bound g chainWeight R.card R rfl (fun q hq => (pr q hq).pos)
    (fun p hp h => by have := inc hp h; have := (pr _ h).two_le; omega)
    (fun p hp q hq h eq => by
      obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (internal h)
      exact unique hp hq hr h2 (hg p).1 (eq ▸ (hg q).1))
    (fun p hp => chain_base (pr p hp).two_le)
    (fun p hp h => chain_step (pr _ h) (pr p hp) (s.primes _ h).2 (s.primes p hp).2 (hg p).1)
  let T := R.filter (fun p => g p ∉ R)
  have term {p : ℕ} (hp : p ∈ T) : ∀ q ∈ R, ¬q ∣ p+1 := by
    obtain ⟨hR,hn⟩ := Finset.mem_filter.mp hp
    have eq : g p = 1 := by
      by_contra h
      obtain ⟨hr,h2,notF⟩ := (hg p).2.2.1 h
      exact notF ((Finset.mem_union.mp (info hR hr h2 (hg p).1).1).resolve_left hn)
    intro q hq hd
    exact s.free q (List.mem_toFinset.mp ((hg p).2.1 eq q (pr q hq) (by have := (s.primes q hq).2; omega) hd)) hq
  let small := T.filter (fun p => p < H)
  let big := T.filter (fun p => ¬p < H)
  have bigR {p : ℕ} (hp : p ∈ big) : p ∈ R := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have bigH {p : ℕ} (hp : p ∈ big) : H ≤ p := Nat.le_of_not_gt (Finset.mem_filter.mp hp).2
  have sm : small ⊆ C := fun p hp => cover p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    (Finset.mem_filter.mp hp).2 (term (Finset.mem_filter.mp hp).1)
  have sml : ∏ p ∈ small, chainWeight p ≤ ∏ p ∈ C, chainWeight p := by
    apply Finset.prod_le_prod_of_subset_of_one_le sm
    · intro p hp; exact zero_le_one.trans (chain_one (cp p (sm hp)))
    · intro p hp _; exact chain_one (cp p hp)
  obtain ⟨f,hf⟩ := exists_child ∅
  let V := big.filter (fun p => f p ≠ 1)
  let M := big.filter (fun p => ¬f p ≠ 1)
  have cV : V.card ≤ F.card := Finset.card_le_card_of_injOn f (by
    intro p hp
    obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hr,h2,_⟩ := (hf p).2.2.1 hne
    exact (Finset.mem_union.mp (info (bigR hb) hr h2 (hf p).1).1).resolve_left
      (fun hR => term (Finset.mem_filter.mp hb).1 _ hR (hf p).1)) (by
    intro p hp q hq eq
    obtain ⟨hr,h2,_⟩ := (hf p).2.2.1 (Finset.mem_filter.mp hp).2
    exact unique (bigR (Finset.mem_filter.mp hp).1) (bigR (Finset.mem_filter.mp hq).1)
      hr h2 (hf p).1 (eq ▸ (hf q).1))
  have hV : ∏ p ∈ V, weight p ≤ weight H ^ V.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp; exact B_nonneg (pr _ (bigR (Finset.mem_filter.mp hp).1)).pos
    · intro p hp; exact B_anti (by omega) (bigH (Finset.mem_filter.mp hp).1)
  have form (q : ℕ) (hq : q ∈ M) : ∃ k, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro c hc h2 hd
    exact Finset.notMem_empty c ((hf q).2.1 (not_not.mp (Finset.mem_filter.mp hq).2) c hc h2 hd)
  have hM : ∏ p ∈ M, weight p ≤ ((H:ℚ)+1)/((H:ℚ)-3) := by
    apply tail_bound _ _ H rfl (by omega) (fun q h => bigH (Finset.mem_filter.mp h).1)
    intro p hp q hq lt
    obtain ⟨i,hi⟩ := form p hp
    obtain ⟨j,hj⟩ := form q hq
    have hij : i < j := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hij)
    rw [pow_succ] at this
    omega
  have one := weight_one (show 2 ≤ H by omega)
  have nnM : 0 ≤ ∏ p ∈ M, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (bigR (Finset.mem_filter.mp hp).1)).pos)
  have nnB : 0 ≤ ∏ p ∈ big, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (bigR hp)).pos)
  have cV' : V.card ≤ O.length := cV.trans_eq (List.toFinset_card_of_nodup s.distinct)
  have bigBound : ∏ p ∈ big, weight p ≤ weight H^O.length * (((H:ℚ)+1)/((H:ℚ)-3)) := by
    rw [←Finset.prod_filter_mul_prod_filter_not big (fun p => f p ≠ 1) weight]
    exact mul_le_mul (hV.trans (pow_le_pow_right₀ one cV')) hM nnM (pow_nonneg (zero_le_one.trans one) _)
  have partialBig : (∏ p ∈ big, chainWeight p) ≤ ∏ p ∈ big, weight p :=
    Finset.prod_le_prod (fun p hp => zero_le_one.trans (chain_one (pr p (bigR hp)).two_le))
      (fun p hp => chain_le (pr p (bigR hp)).two_le)
  calc
    _ ≤ ∏ p ∈ T, chainWeight p := paths
    _ = (∏ p ∈ small, chainWeight p) * ∏ p ∈ big, chainWeight p :=
      (Finset.prod_filter_mul_prod_filter_not T (fun p => p < H) chainWeight).symm
    _ ≤ _ := mul_le_mul sml (partialBig.trans bigBound)
      (Finset.prod_nonneg (fun p hp => zero_le_one.trans (chain_one (pr p (bigR hp)).two_le)))
      (Finset.prod_nonneg (fun p hp => zero_le_one.trans (chain_one (cp p hp))))
structure Entry where
  p : ℕ
  w : ℕ
  kept : List ℕ
  j : ℕ

def entries (r : RowData) (w L H : ℕ) (kept : List ℕ) : Option (List Entry) :=
  if r.w == w && decide (H < 2^(r.k+1)*w) then
    some (((r.hits.filter (fun z => let p := hitPrime z; decide (L ≤ p ∧ p < H) && (decide (547 < p) || decide (p ∉ fixed)))).map
      (fun z => ⟨hitPrime z,w,kept,hitJump z⟩)))
  else none

def gather (f : ℕ → List ℕ → Option (List Entry)) (H : ℕ) :
    List ℕ → ℕ → List ℕ → Option (List Entry)
  | [],d,kept => f d kept
  | c::cs,d,kept => do
    let left ← gather f H cs d (c::kept)
    if H < 2*(c*d) then return left
    let right ← gather f H cs (c*d) kept
    return left ++ right

def collect (pool : ℕ → RowData) (L H : ℕ) (O : List ℕ) : Option (List Entry) :=
  gather (fun w kept => entries (pool w) w L H kept) H O 1 []

theorem weight_list (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
    (∏ q ∈ qs.toFinset, chainWeight q) ≤ (qs.map chainWeight).prod := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hq := chain_one (ok q (by simp))
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem q hz))
    have pos : 0 ≤ (qs.map chainWeight).prod := List.prod_nonneg (fun z hz => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact zero_le_one.trans (chain_one (ok x (List.mem_cons_of_mem q hx))))
    by_cases present : q ∈ qs.toFinset
    · simp only [List.toFinset_cons, Finset.insert_eq_of_mem present,List.map_cons,List.prod_cons]
      exact rest.trans (le_mul_of_one_le_left pos hq)
    · simp only [List.toFinset_cons, Finset.prod_insert present,List.map_cons,List.prod_cons]
      exact mul_le_mul_of_nonneg_left rest (zero_le_one.trans hq)

theorem weight_quotient (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
    (qs.map chainWeight).prod =
      (((qs.map (fun q => jump q*(q+1))).prod : ℕ) : ℚ) / (((qs.map (fun q => jump q*q-1)).prod : ℕ) : ℚ) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hp := ok q (by simp)
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem q hz))
    simp only [List.map_cons,List.prod_cons,rest,chain_ratio hp,Nat.cast_mul]
    rw [div_mul_div_comm]

theorem reach_numbers {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (qs : List ℕ) (cp : ∀ q ∈ qs, 2 ≤ q)
    (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs) :
    (2^256*A*(H-1)^O.length*(H-3))*(qs.map (fun q => jump q*q-1)).prod ≤
    ((2^256+1)*B*(H+1)^(O.length+1))*(qs.map (fun q => jump q*(q+1))).prod := by
  classical
  have rtail := roots_bound s high qs.toFinset (fun q hq => cp q (List.mem_toFinset.mp hq))
    (fun q hq hh hn => List.mem_toFinset.mpr (cover q hq hh hn))
  have hH : (5:ℚ) ≤ H := by exact_mod_cast high
  have nonneg : 0 ≤ weight H ^ O.length * (((H:ℚ)+1)/((H:ℚ)-3)) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (weight_one (by omega))) _) (div_nonneg (by linarith) (by linarith))
  have tail := rtail.trans (mul_le_mul_of_nonneg_right (weight_list qs cp) nonneg)
  have product (q : ℕ) (hq : q ∈ R) : (1+1/(q:ℚ))*q=(q:ℚ)+1 := by
    have : (0:ℚ)<q := by exact_mod_cast (s.primes q hq).1.pos
    field_simp
  have prodR : (∏ q ∈ R,(1+1/(q:ℚ))) * ∏ q ∈ R,(q:ℚ) = ∏ q ∈ R,((q:ℚ)+1) := by
    rw [←Finset.prod_mul_distrib]; exact Finset.prod_congr rfl product
  have posR : (0:ℚ) < ∏ q ∈ R,(q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (s.primes q hq).1.pos)
  have near := (Nat.cast_le (α:=ℚ)).mpr s.near
  push_cast at near
  rw [←prodR] at near
  have near' : 2^256*(A:ℚ) ≤ (2^256+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
    apply le_of_mul_le_mul_right _ posR
    norm_num [mul_assoc] at near ⊢
    exact near
  have total := near'.trans (mul_le_mul_of_nonneg_left tail (by positivity))
  have dp : 0 < (qs.map (fun q => jump q*q-1)).prod := List.prod_pos (fun z hz => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    have hpos := (Nat.le_mul_of_pos_left x (jump_pos x)).trans' (cp x hx)
    omega)
  let num := (qs.map (fun q => jump q*(q+1))).prod
  let den := (qs.map (fun q => jump q*q-1)).prod
  have dpos : (0:ℚ) < den := by exact_mod_cast dp
  have h1 : (0:ℚ) < (H:ℚ)-1 := by linarith
  have h3 : (0:ℚ) < (H:ℚ)-3 := by linarith
  rw [weight_quotient qs cp] at total
  change 2^256*(A:ℚ) ≤ (2^256+1)*(B:ℚ)*((num:ℚ)/den*(weight H^O.length*(((H:ℚ)+1)/((H:ℚ)-3)))) at total
  unfold weight at total
  rw [div_pow] at total
  field_simp [ne_of_gt dpos,ne_of_gt h1,ne_of_gt h3] at total
  change 2^256*A*(H-1)^O.length*(H-3)*den ≤ (2^256+1)*B*(H+1)^(O.length+1)*num
  apply (Nat.cast_le (α:=ℚ)).mp
  push_cast [Nat.cast_sub (by omega : 1 ≤ H),Nat.cast_sub (by omega : 3 ≤ H)]
  rw [pow_succ ((H:ℚ)+1)]
  linarith only [total]
def descending (a b : Entry) : Prop := b.p ≤ a.p
instance : DecidableRel descending := fun a b => Nat.decLe b.p a.p
instance : Std.Total descending := ⟨fun a b => Nat.le_total b.p a.p⟩
instance : IsTrans Entry descending := ⟨fun _ _ _ ab bc => Nat.le_trans bc ab⟩

inductive RowTree where
  | x
  | n (row : RowData) (left right : RowTree)

def RowTree.valid : RowTree → Bool
  | .x => true
  | .n r l h => r.valid && l.valid && h.valid

def RowTree.seek (w : ℕ) : RowTree → RowData
  | .x => default
  | .n r l h => if w = r.w then r else if w < r.w then l.seek w else h.seek w

theorem RowTree.seek_valid (w : ℕ) : ∀ t : RowTree, t.valid = true → (t.seek w).valid = true
  | .x,_ => rfl
  | .n r l h,yes => by
    simp only [RowTree.valid,Bool.and_eq_true] at yes
    unfold RowTree.seek
    split
    · exact yes.1.1
    · split
      · exact l.seek_valid w yes.1.2
      · exact h.seek_valid w yes.2

structure GoodTree where
  tree : RowTree
  valid : tree.valid = true

end BudgetWalk



deriving instance Lean.ToExpr for BudgetWalk.RowData
deriving instance Lean.ToExpr for BudgetWalk.RowTree

namespace BudgetWalk.Literal
open Seed
def cells (w : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ × List ℕ × ℕ
  | 0, _, src, hs, fs => (src,hs,fs)
  | n+1, e, src, hs, fs =>
    let p := (w <<< e)-1
    let f := findHint p
    let v := match f with
      | some d => (d,src)
      | none => word 12 src
    let hs := if v.1==0 then (32*p+(jump p-1))::hs else hs
    cells w n (e+1) v.2 hs (fs+(v.1 <<< (40*(e-1))))
def rows : ℕ → ℕ → ℕ → List RowData
  | 0, _, _ => []
  | n+1, last, src =>
    let (v,src) := word 32 src
    let d := v/8
    let w := if last==0 then d else last+2*d
    let (k,src) := if v%8==7 then let (u,r) := word 3 src; (u+8,r) else (v%8+1,src)
    let (src,hs,fs) := cells w k 1 src [] 0
    ⟨w,k,hs,fs⟩ :: rows n w src
def balance : ℕ → ℕ → List RowData → RowTree × List RowData
  | 0,_,xs => (.x,xs)
  | depth+1,n,xs =>
    if n=0 then (.x,xs) else
      let (l,xs) := balance depth (n/2) xs
      match xs with
      | [] => (.x,[])
      | r::tail =>
        let (h,tail) := balance depth (n-1-n/2) tail
        (.n r l h,tail)

def page (n data : ℕ) : RowTree := (balance (n.log2+2) n (rows n 0 data)).1

inductive Index where
  | leaf (t : GoodTree)
  | fork (bound : ℕ) (l h : Index)

def Index.seek (w : ℕ) : Index → RowData
  | .leaf t => t.tree.seek w
  | .fork bound l h => if w < bound then l.seek w else h.seek w

theorem Index.valid (w : ℕ) : ∀ t : Index, (t.seek w).valid = true
  | .leaf t => t.tree.seek_valid w t.valid
  | .fork b l h => by
    simp only [Index.seek]; split <;> first | exact Index.valid w l | exact Index.valid w h



set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a0 : GoodTree := ⟨eval% page 128 Seed.v0, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a1 : GoodTree := ⟨eval% page 128 Seed.v1, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a2 : GoodTree := ⟨eval% page 128 Seed.v2, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a3 : GoodTree := ⟨eval% page 128 Seed.v3, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a4 : GoodTree := ⟨eval% page 128 Seed.v4, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a5 : GoodTree := ⟨eval% page 128 Seed.v5, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a6 : GoodTree := ⟨eval% page 128 Seed.v6, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a7 : GoodTree := ⟨eval% page 128 Seed.v7, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a8 : GoodTree := ⟨eval% page 128 Seed.v8, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a9 : GoodTree := ⟨eval% page 128 Seed.v9, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a10 : GoodTree := ⟨eval% page 128 Seed.v10, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a11 : GoodTree := ⟨eval% page 128 Seed.v11, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a12 : GoodTree := ⟨eval% page 128 Seed.v12, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a13 : GoodTree := ⟨eval% page 128 Seed.v13, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a14 : GoodTree := ⟨eval% page 128 Seed.v14, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a15 : GoodTree := ⟨eval% page 128 Seed.v15, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a16 : GoodTree := ⟨eval% page 128 Seed.v16, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a17 : GoodTree := ⟨eval% page 128 Seed.v17, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a18 : GoodTree := ⟨eval% page 128 Seed.v18, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a19 : GoodTree := ⟨eval% page 128 Seed.v19, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a20 : GoodTree := ⟨eval% page 128 Seed.v20, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a21 : GoodTree := ⟨eval% page 128 Seed.v21, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a22 : GoodTree := ⟨eval% page 128 Seed.v22, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a23 : GoodTree := ⟨eval% page 128 Seed.v23, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a24 : GoodTree := ⟨eval% page 128 Seed.v24, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a25 : GoodTree := ⟨eval% page 128 Seed.v25, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a26 : GoodTree := ⟨eval% page 128 Seed.v26, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a27 : GoodTree := ⟨eval% page 128 Seed.v27, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a28 : GoodTree := ⟨eval% page 128 Seed.v28, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a29 : GoodTree := ⟨eval% page 128 Seed.v29, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a30 : GoodTree := ⟨eval% page 128 Seed.v30, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a31 : GoodTree := ⟨eval% page 128 Seed.v31, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a32 : GoodTree := ⟨eval% page 128 Seed.v32, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a33 : GoodTree := ⟨eval% page 128 Seed.v33, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a34 : GoodTree := ⟨eval% page 128 Seed.v34, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a35 : GoodTree := ⟨eval% page 128 Seed.v35, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a36 : GoodTree := ⟨eval% page 128 Seed.v36, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a37 : GoodTree := ⟨eval% page 128 Seed.v37, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a38 : GoodTree := ⟨eval% page 128 Seed.v38, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a39 : GoodTree := ⟨eval% page 128 Seed.v39, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a40 : GoodTree := ⟨eval% page 128 Seed.v40, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a41 : GoodTree := ⟨eval% page 128 Seed.v41, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a42 : GoodTree := ⟨eval% page 128 Seed.v42, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a43 : GoodTree := ⟨eval% page 128 Seed.v43, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a44 : GoodTree := ⟨eval% page 128 Seed.v44, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a45 : GoodTree := ⟨eval% page 128 Seed.v45, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a46 : GoodTree := ⟨eval% page 128 Seed.v46, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a47 : GoodTree := ⟨eval% page 128 Seed.v47, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a48 : GoodTree := ⟨eval% page 128 Seed.v48, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a49 : GoodTree := ⟨eval% page 128 Seed.v49, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a50 : GoodTree := ⟨eval% page 128 Seed.v50, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a51 : GoodTree := ⟨eval% page 128 Seed.v51, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a52 : GoodTree := ⟨eval% page 128 Seed.v52, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a53 : GoodTree := ⟨eval% page 128 Seed.v53, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a54 : GoodTree := ⟨eval% page 128 Seed.v54, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a55 : GoodTree := ⟨eval% page 128 Seed.v55, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a56 : GoodTree := ⟨eval% page 128 Seed.v56, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a57 : GoodTree := ⟨eval% page 128 Seed.v57, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a58 : GoodTree := ⟨eval% page 128 Seed.v58, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a59 : GoodTree := ⟨eval% page 128 Seed.v59, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a60 : GoodTree := ⟨eval% page 128 Seed.v60, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a61 : GoodTree := ⟨eval% page 128 Seed.v61, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a62 : GoodTree := ⟨eval% page 128 Seed.v62, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a63 : GoodTree := ⟨eval% page 128 Seed.v63, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a64 : GoodTree := ⟨eval% page 128 Seed.v64, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a65 : GoodTree := ⟨eval% page 128 Seed.v65, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a66 : GoodTree := ⟨eval% page 128 Seed.v66, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a67 : GoodTree := ⟨eval% page 128 Seed.v67, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a68 : GoodTree := ⟨eval% page 128 Seed.v68, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a69 : GoodTree := ⟨eval% page 128 Seed.v69, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a70 : GoodTree := ⟨eval% page 128 Seed.v70, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a71 : GoodTree := ⟨eval% page 128 Seed.v71, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a72 : GoodTree := ⟨eval% page 128 Seed.v72, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a73 : GoodTree := ⟨eval% page 128 Seed.v73, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a74 : GoodTree := ⟨eval% page 128 Seed.v74, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a75 : GoodTree := ⟨eval% page 128 Seed.v75, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a76 : GoodTree := ⟨eval% page 128 Seed.v76, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a77 : GoodTree := ⟨eval% page 128 Seed.v77, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a78 : GoodTree := ⟨eval% page 128 Seed.v78, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a79 : GoodTree := ⟨eval% page 128 Seed.v79, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a80 : GoodTree := ⟨eval% page 128 Seed.v80, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a81 : GoodTree := ⟨eval% page 128 Seed.v81, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a82 : GoodTree := ⟨eval% page 128 Seed.v82, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a83 : GoodTree := ⟨eval% page 128 Seed.v83, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a84 : GoodTree := ⟨eval% page 128 Seed.v84, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a85 : GoodTree := ⟨eval% page 128 Seed.v85, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a86 : GoodTree := ⟨eval% page 128 Seed.v86, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a87 : GoodTree := ⟨eval% page 128 Seed.v87, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a88 : GoodTree := ⟨eval% page 128 Seed.v88, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a89 : GoodTree := ⟨eval% page 128 Seed.v89, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a90 : GoodTree := ⟨eval% page 128 Seed.v90, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a91 : GoodTree := ⟨eval% page 128 Seed.v91, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a92 : GoodTree := ⟨eval% page 128 Seed.v92, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a93 : GoodTree := ⟨eval% page 128 Seed.v93, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a94 : GoodTree := ⟨eval% page 128 Seed.v94, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a95 : GoodTree := ⟨eval% page 128 Seed.v95, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a96 : GoodTree := ⟨eval% page 128 Seed.v96, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a97 : GoodTree := ⟨eval% page 128 Seed.v97, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a98 : GoodTree := ⟨eval% page 128 Seed.v98, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a99 : GoodTree := ⟨eval% page 128 Seed.v99, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a100 : GoodTree := ⟨eval% page 128 Seed.v100, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a101 : GoodTree := ⟨eval% page 128 Seed.v101, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a102 : GoodTree := ⟨eval% page 128 Seed.v102, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a103 : GoodTree := ⟨eval% page 128 Seed.v103, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a104 : GoodTree := ⟨eval% page 128 Seed.v104, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a105 : GoodTree := ⟨eval% page 128 Seed.v105, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a106 : GoodTree := ⟨eval% page 128 Seed.v106, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a107 : GoodTree := ⟨eval% page 128 Seed.v107, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a108 : GoodTree := ⟨eval% page 128 Seed.v108, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a109 : GoodTree := ⟨eval% page 128 Seed.v109, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a110 : GoodTree := ⟨eval% page 128 Seed.v110, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a111 : GoodTree := ⟨eval% page 128 Seed.v111, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a112 : GoodTree := ⟨eval% page 128 Seed.v112, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a113 : GoodTree := ⟨eval% page 128 Seed.v113, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a114 : GoodTree := ⟨eval% page 128 Seed.v114, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a115 : GoodTree := ⟨eval% page 128 Seed.v115, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a116 : GoodTree := ⟨eval% page 128 Seed.v116, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a117 : GoodTree := ⟨eval% page 128 Seed.v117, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a118 : GoodTree := ⟨eval% page 128 Seed.v118, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a119 : GoodTree := ⟨eval% page 128 Seed.v119, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a120 : GoodTree := ⟨eval% page 128 Seed.v120, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a121 : GoodTree := ⟨eval% page 128 Seed.v121, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a122 : GoodTree := ⟨eval% page 128 Seed.v122, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a123 : GoodTree := ⟨eval% page 128 Seed.v123, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a124 : GoodTree := ⟨eval% page 128 Seed.v124, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a125 : GoodTree := ⟨eval% page 128 Seed.v125, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a126 : GoodTree := ⟨eval% page 128 Seed.v126, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a127 : GoodTree := ⟨eval% page 128 Seed.v127, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a128 : GoodTree := ⟨eval% page 128 Seed.v128, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a129 : GoodTree := ⟨eval% page 128 Seed.v129, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a130 : GoodTree := ⟨eval% page 128 Seed.v130, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a131 : GoodTree := ⟨eval% page 128 Seed.v131, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a132 : GoodTree := ⟨eval% page 128 Seed.v132, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a133 : GoodTree := ⟨eval% page 128 Seed.v133, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a134 : GoodTree := ⟨eval% page 128 Seed.v134, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a135 : GoodTree := ⟨eval% page 118 Seed.v135, by decide +kernel⟩
def ix : Index := (.fork 2929363201 ((.fork 84207763 ((.fork 6343733 ((.fork 569923 ((.fork 87263 ((.fork 18013 ((.fork 4953 (.leaf a0) (.leaf a1))) ((.fork 41551 (.leaf a2) (.leaf a3))))) ((.fork 256421 ((.fork 155437 (.leaf a4) (.leaf a5))) ((.fork 391861 (.leaf a6) (.leaf a7))))))) ((.fork 1809523 ((.fork 1049527 ((.fork 789301 (.leaf a8) (.leaf a9))) ((.fork 1413571 (.leaf a10) (.leaf a11))))) ((.fork 3246451 ((.fork 2466743 (.leaf a12) (.leaf a13))) ((.fork 4188547 (.leaf a14) ((.fork 5053847 (.leaf a15) (.leaf a16))))))))))) ((.fork 25175337 ((.fork 13192343 ((.fork 9171853 ((.fork 7422367 (.leaf a17) (.leaf a18))) ((.fork 10718677 (.leaf a19) (.leaf a20))))) ((.fork 18374131 ((.fork 15277783 (.leaf a21) (.leaf a22))) ((.fork 21031093 (.leaf a23) (.leaf a24))))))) ((.fork 47728957 ((.fork 34145239 ((.fork 28759351 (.leaf a25) (.leaf a26))) ((.fork 39464777 (.leaf a27) (.leaf a28))))) ((.fork 59394337 ((.fork 53482693 (.leaf a29) (.leaf a30))) ((.fork 67682233 (.leaf a31) ((.fork 75914047 (.leaf a32) (.leaf a33))))))))))))) ((.fork 575266571 ((.fork 215979979 ((.fork 136273667 ((.fork 109929289 ((.fork 99356671 (.leaf a34) (.leaf a35))) ((.fork 122006287 (.leaf a36) (.leaf a37))))) ((.fork 163703731 ((.fork 152257141 (.leaf a38) (.leaf a39))) ((.fork 196870111 (.leaf a40) (.leaf a41))))))) ((.fork 326067017 ((.fork 263558401 ((.fork 235605971 (.leaf a42) (.leaf a43))) ((.fork 299509003 (.leaf a44) (.leaf a45))))) ((.fork 421002461 ((.fork 381584383 (.leaf a46) (.leaf a47))) ((.fork 455607881 (.leaf a48) ((.fork 511442941 (.leaf a49) (.leaf a50))))))))))) ((.fork 1228915969 ((.fork 865440979 ((.fork 709541761 ((.fork 626469283 (.leaf a51) (.leaf a52))) ((.fork 802285591 (.leaf a53) (.leaf a54))))) ((.fork 1032183191 ((.fork 942924797 (.leaf a55) (.leaf a56))) ((.fork 1143666723 (.leaf a57) (.leaf a58))))))) ((.fork 1825702779 ((.fork 1562466013 ((.fork 1344732343 (.leaf a59) (.leaf a60))) ((.fork 1712158501 (.leaf a61) (.leaf a62))))) ((.fork 2205718031 ((.fork 2045520097 (.leaf a63) (.leaf a64))) ((.fork 2399137169 (.leaf a65) ((.fork 2591558681 (.leaf a66) (.leaf a67))))))))))))))) ((.fork 95215333729 ((.fork 13839570937 ((.fork 6052910551 ((.fork 4158645193 ((.fork 3490848521 ((.fork 3221219327 (.leaf a68) (.leaf a69))) ((.fork 3791211883 (.leaf a70) (.leaf a71))))) ((.fork 4867730401 ((.fork 4574154001 (.leaf a72) (.leaf a73))) ((.fork 5226308989 (.leaf a74) (.leaf a75))))))) ((.fork 8588345347 ((.fork 7091558207 ((.fork 6494305861 (.leaf a76) (.leaf a77))) ((.fork 7882682569 (.leaf a78) (.leaf a79))))) ((.fork 10039487201 ((.fork 9445545583 (.leaf a80) (.leaf a81))) ((.fork 11248948141 (.leaf a82) ((.fork 12833219401 (.leaf a83) (.leaf a84))))))))))) ((.fork 32992404703 ((.fork 20740548589 ((.fork 17152663711 ((.fork 15203294839 (.leaf a85) (.leaf a86))) ((.fork 18978359329 (.leaf a87) (.leaf a88))))) ((.fork 26943996101 ((.fork 24483746569 (.leaf a89) (.leaf a90))) ((.fork 29154990331 (.leaf a91) (.leaf a92))))))) ((.fork 51936616363 ((.fork 39535958383 ((.fork 36789961009 (.leaf a93) (.leaf a94))) ((.fork 46767264451 (.leaf a95) (.leaf a96))))) ((.fork 66571091971 ((.fork 57485917579 (.leaf a97) (.leaf a98))) ((.fork 75434589313 (.leaf a99) ((.fork 80569473149 (.leaf a100) (.leaf a101))))))))))))) ((.fork 883574907703 ((.fork 241371976361 ((.fork 149340741559 ((.fork 115112935423 ((.fork 103908857723 (.leaf a102) (.leaf a103))) ((.fork 133069136923 (.leaf a104) (.leaf a105))))) ((.fork 188955219967 ((.fork 161137771969 (.leaf a106) (.leaf a107))) ((.fork 213831927947 (.leaf a108) (.leaf a109))))))) ((.fork 411851162929 ((.fork 311065750003 ((.fork 277142398907 (.leaf a110) (.leaf a111))) ((.fork 365962846723 (.leaf a112) (.leaf a113))))) ((.fork 532374438433 ((.fork 455935179523 (.leaf a114) (.leaf a115))) ((.fork 608153766061 (.leaf a116) ((.fork 768056359561 (.leaf a117) (.leaf a118))))))))))) ((.fork 6005698441333 ((.fork 1882148364911 ((.fork 1240709777623 ((.fork 1047963893761 (.leaf a119) (.leaf a120))) ((.fork 1564145632927 (.leaf a121) (.leaf a122))))) ((.fork 3224977224991 ((.fork 2429229844609 (.leaf a123) (.leaf a124))) ((.fork 4036394445289 (.leaf a125) (.leaf a126))))))) ((.fork 28086166240897 ((.fork 11099584716539 ((.fork 8262494160769 (.leaf a127) (.leaf a128))) ((.fork 17454563983741 (.leaf a129) (.leaf a130))))) ((.fork 82753717751933 ((.fork 45014237277481 (.leaf a131) (.leaf a132))) ((.fork 240138442859519 (.leaf a133) ((.fork 870758575282369 (.leaf a134) (.leaf a135))))))))))))))))
def pool (w : ℕ) := ix.seek w

theorem valid (w : ℕ) : (pool w).valid=true := Index.valid w ix

end BudgetWalk.Literal



namespace BudgetWalk.NarrowStart
open scoped BigOperators
def core : Finset ℕ := {5,7,11,13,19,23,31,43,71,137,547}
theorem cancel_core (P : Finset ℕ) (contains : core ⊆ P) (a : ℕ)
    (ledger : (∏ p ∈ P, (p + 1)) ∣ 2^a * 3^6 * ∏ p ∈ P.erase 547, p)
    (below : 2188 * (∏ p ∈ P, (p + 1)) < 4374 * ∏ p ∈ P, p)
    (near : 2^256 * 4374 * (∏ p ∈ P, p) ≤ (2^256+1) * 2188 * ∏ p ∈ P, (p+1)) :
    let Q := P \ core
    (∏ q ∈ Q, (q+1)) ∣ 2^a * 23376821 * ∏ q ∈ Q,q ∧
    67108864 * (∏ q ∈ Q, (q+1)) < 70130463 * ∏ q ∈ Q,q ∧
    2^256 * 70130463 * (∏ q ∈ Q,q) ≤ (2^256+1) * 67108864 * ∏ q ∈ Q,(q+1) := by
  dsimp only
  have hsucc := Finset.prod_sdiff (f := fun q : ℕ => q+1) contains
  have hprime := Finset.prod_sdiff (f := fun q : ℕ => q) contains
  have herase : core.erase 547 ⊆ P.erase 547 := by
    intro p hp
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hp).1, contains (Finset.mem_erase.mp hp).2⟩
  have hsplit := Finset.prod_sdiff (f := fun q : ℕ => q) herase
  have hset : P.erase 547 \ core.erase 547 = P \ core := by
    ext q
    by_cases e : q = 547
    · subst q
      simp [core]
    · simp [Finset.mem_sdiff, Finset.mem_erase, e]
  rw [hset] at hsplit
  rw [show (∏ q ∈ core, (q+1)) = 29674714725089280 by decide +kernel] at hsucc
  rw [show (∏ q ∈ core, q) = 15512504139877745 by decide +kernel] at hprime
  rw [show (∏ q ∈ core.erase 547, q) = 28359239743835 by decide +kernel] at hsplit
  rw [← hsucc, ← hsplit] at ledger
  rw [← hsucc, ← hprime] at below near
  constructor
  · obtain ⟨w, hw⟩ := ledger
    refine ⟨33554432*w, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 884375415)
    calc
      _ = 2^a * 3^6 * ((∏ q ∈ P \ core, q) * 28359239743835) := by ring
      _ = _ := hw.trans (by ring)
  constructor <;> omega


theorem normalize {P : Finset ℕ} (pr : ∀ q∈P,q.Prime ∧ 3<q) (sub : core⊆P)
    (h17 : 17∉P) (h37 : 37∉P) (h47 : 47∉P) 
    (ld : ∃ a, (∏ p∈P,(p+1)) ∣ 2^a*3^6*∏ p∈P.erase 547,p)
    (strict : 2188*(∏ p∈P,(p+1))<4374*∏ p∈P,p)
    (near : 2^256*4374*(∏ p∈P,p) ≤ (2^256+1)*2188*∏ p∈P,(p+1)) :
    Feasible (P\core) [13,19,31,43,71] 48 (3*[13,19,31,43,71].prod) (2^26) := by
  obtain ⟨a,h⟩ := ld
  obtain ⟨div,hi,lo⟩ := cancel_core P sub a h strict near
  let T := P\core
  have out (q : ℕ) (hq : q∈T) : q∉core ∧ q≠17 ∧ q≠37 ∧ q≠47 := by
    obtain ⟨mem,abs⟩ := Finset.mem_sdiff.mp hq
    exact ⟨abs,(fun e => h17 (e ▸ mem)),(fun e => h37 (e ▸ mem)),(fun e => h47 (e ▸ mem))⟩
  have qual (q : ℕ) (hq : q∈T) := pr q (Finset.mem_sdiff.mp hq).1
  have init : Feasible T [13,19,31,43,71] 0 (3*[13,19,31,43,71].prod) (2^26) := by
    refine ⟨qual,?_,by decide,?_,?_,fun _ _ => Nat.zero_le _,⟨a,div⟩,hi,lo⟩
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide
    · intro q hq mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact (out _ mem).1 (by decide) | have := (qual _ mem).2; omega
    · intro q hq mem
      have hc := out _ mem
      have cover : fixed ⊆ core ∪ {17,37,47} := by decide
      have := cover hq
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at this
      rcases this with h|h
      · exact hc.1 h
      · rcases h with rfl|rfl|rfl <;> simp_all
  refine { init with floor := ?_ }
  intro q mem
  let p := T.min' ⟨q,mem⟩
  have pm : p∈T := Finset.min'_mem _ _
  have least (r : ℕ) (hr : r∈T) : p≤r := Finset.min'_le T _ hr
  apply le_trans _ (least q mem)
  by_contra! small
  obtain ⟨i,d,F,ip,hf,eq⟩ := least_shape init pm least
  have dp : 0 < d := Nat.pos_of_ne_zero (fun z => by rw [z, Nat.mul_zero] at eq; omega)
  have il : i < 6 := by
    by_contra! big
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) big
    have b := Nat.le_mul_of_pos_right (2^i) dp
    norm_num at a
    omega
  have check : ∀ j : Fin 6, 1≤j.val → ∀ z ∈ splits [13,19,31,43,71],
      let m := 2^j.val*z.1-1
      m<48 → 3 < m → m.Prime → m∈core ∪ {17,37,47} := by decide +kernel
  have ep : 2^i*d-1=p := by omega
  have covered := check ⟨i,il⟩ ip (d,F) hf
  simp only [Prod.fst,ep] at covered
  have got := covered small (qual p pm).2 (qual p pm).1
  have nots := out p pm
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at got
  rcases got with v|v
  · exact nots.1 v
  · rcases v with v|v|v <;> tauto
end BudgetWalk.NarrowStart

namespace BudgetWalk.WideStart
open scoped BigOperators
def core : Finset ℕ := {5,7,11,13,19,23,31,43,47,137,547}
theorem cancel_core (P : Finset ℕ) (contains : core ⊆ P) (a : ℕ)
    (ledger : (∏ p ∈ P, (p + 1)) ∣ 2^a * 3^6 * ∏ p ∈ P.erase 547, p)
    (below : 2188 * (∏ p ∈ P, (p + 1)) < 4374 * ∏ p ∈ P, p)
    (near : 2^256 * 4374 * (∏ p ∈ P, p) ≤ (2^256+1) * 2188 * ∏ p ∈ P, (p+1)) :
    let Q := P \ core
    (∏ q ∈ Q, (q+1)) ∣ 2^a * 46424391 * ∏ q ∈ Q,q ∧
    134217728 * (∏ q ∈ Q, (q+1)) < 139273173 * ∏ q ∈ Q,q ∧
    2^256 * 139273173 * (∏ q ∈ Q,q) ≤ (2^256+1) * 134217728 * ∏ q ∈ Q,(q+1) := by
  dsimp only
  have hsucc := Finset.prod_sdiff (f := fun q : ℕ => q+1) contains
  have hprime := Finset.prod_sdiff (f := fun q : ℕ => q) contains
  have herase : core.erase 547 ⊆ P.erase 547 := by
    intro p hp
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hp).1, contains (Finset.mem_erase.mp hp).2⟩
  have hsplit := Finset.prod_sdiff (f := fun q : ℕ => q) herase
  have hset : P.erase 547 \ core.erase 547 = P \ core := by
    ext q
    by_cases e : q = 547
    · subst q
      simp [core]
    · simp [Finset.mem_sdiff, Finset.mem_erase, e]
  rw [hset] at hsplit
  rw [show (∏ q ∈ core, (q+1)) = 19783143150059520 by decide +kernel] at hsucc
  rw [show (∏ q ∈ core, q) = 10268840768651465 by decide +kernel] at hprime
  rw [show (∏ q ∈ core.erase 547, q) = 18773017858595 by decide +kernel] at hsplit
  rw [← hsucc, ← hsplit] at ledger
  rw [← hsucc, ← hprime] at below near
  constructor
  · obtain ⟨w, hw⟩ := ledger
    refine ⟨67108864*w, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 294791805)
    calc
      _ = 2^a * 3^6 * ((∏ q ∈ P \ core, q) * 18773017858595) := by ring
      _ = _ := hw.trans (by ring)
  constructor <;> omega


theorem normalize {P : Finset ℕ} (pr : ∀ q∈P,q.Prime ∧ 3<q) (sub : core⊆P)
    (h17 : 17∉P) (h37 : 37∉P) 
    (ld : ∃ a, (∏ p∈P,(p+1)) ∣ 2^a*3^6*∏ p∈P.erase 547,p)
    (strict : 2188*(∏ p∈P,(p+1))<4374*∏ p∈P,p)
    (near : 2^256*4374*(∏ p∈P,p) ≤ (2^256+1)*2188*∏ p∈P,(p+1)) :
    Feasible (P\core) [3,13,19,31,43,47] 48 (3*[3,13,19,31,43,47].prod) (2^27) := by
  obtain ⟨a,h⟩ := ld
  obtain ⟨div,hi,lo⟩ := cancel_core P sub a h strict near
  let T := P\core
  have out (q : ℕ) (hq : q∈T) : q∉core ∧ q≠17 ∧ q≠37 := by
    obtain ⟨mem,abs⟩ := Finset.mem_sdiff.mp hq
    exact ⟨abs,(fun e => h17 (e ▸ mem)),(fun e => h37 (e ▸ mem))⟩
  have qual (q : ℕ) (hq : q∈T) := pr q (Finset.mem_sdiff.mp hq).1
  have init : Feasible T [3,13,19,31,43,47] 0 (3*[3,13,19,31,43,47].prod) (2^27) := by
    refine ⟨qual,?_,by decide,?_,?_,fun _ _ => Nat.zero_le _,⟨a,div⟩,hi,lo⟩
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · intro q hq mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (out _ mem).1 (by decide) | have := (qual _ mem).2; omega
    · intro q hq mem
      have hc := out _ mem
      have cover : fixed ⊆ core ∪ {17,37} := by decide
      have := cover hq
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at this
      rcases this with h|h
      · exact hc.1 h
      · rcases h with rfl|rfl <;> simp_all
  refine { init with floor := ?_ }
  intro q mem
  let p := T.min' ⟨q,mem⟩
  have pm : p∈T := Finset.min'_mem _ _
  have least (r : ℕ) (hr : r∈T) : p≤r := Finset.min'_le T _ hr
  apply le_trans _ (least q mem)
  by_contra! small
  obtain ⟨i,d,F,ip,hf,eq⟩ := least_shape init pm least
  have dp : 0 < d := Nat.pos_of_ne_zero (fun z => by rw [z, Nat.mul_zero] at eq; omega)
  have il : i < 6 := by
    by_contra! big
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) big
    have b := Nat.le_mul_of_pos_right (2^i) dp
    norm_num at a
    omega
  have check : ∀ j : Fin 6, 1≤j.val → ∀ z ∈ splits [3,13,19,31,43,47],
      let m := 2^j.val*z.1-1
      m<48 → 3 < m → m.Prime → m∈core ∪ {17,37} := by decide +kernel
  have ep : 2^i*d-1=p := by omega
  have covered := check ⟨i,il⟩ ip (d,F) hf
  simp only [Prod.fst,ep] at covered
  have got := covered small (qual p pm).2 (qual p pm).1
  have nots := out p pm
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at got
  rcases got with v|v
  · exact nots.1 v
  · rcases v with v|v <;> tauto
end BudgetWalk.WideStart


/-! Subsets of reserves and their residual lists in the H4 walk. -/
namespace BudgetWalk.Ambient

theorem picked : ∀ {O F : List ℕ} {w : ℕ}, (w,F) ∈ splits O →
    ∃ S : List ℕ, S.Sublist O ∧ S.prod = w ∧ S.length + F.length = O.length
  | [], F, w, sp => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at sp
    exact ⟨[],List.Sublist.slnil,by simp [sp.1],by simp [sp.2]⟩
  | c::cs,F,w,sp => by
    rcases List.mem_append.mp sp with h|h
    · obtain ⟨⟨v,G⟩,hv,eq⟩ := List.mem_map.mp h
      cases eq
      obtain ⟨S,sub,prod,len⟩ := picked hv
      exact ⟨S,sub.cons c,prod,by simp only [List.length_cons]; omega⟩
    · obtain ⟨⟨v,G⟩,hv,eq⟩ := List.mem_map.mp h
      cases eq
      obtain ⟨S,sub,prod,len⟩ := picked hv
      exact ⟨c::S,sub.cons_cons c,by simp [prod],by simp only [List.length_cons]; omega⟩

def remains (O : List ℕ) (w : ℕ) := O.filter (fun c => w%c != 0)

theorem rest : ∀ {O F : List ℕ} {w : ℕ},
    (∀ q ∈ O, Nat.Prime q) → O.Nodup → (w,F) ∈ splits O → remains O w = F
  | [],F,w,pr,nd,sp => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at sp
    simpa [remains] using sp.2.symm
  | c::cs,F,w,pr,nd,sp => by
    obtain ⟨nc,nd'⟩ := List.nodup_cons.mp nd
    have pc := pr c List.mem_cons_self
    have ps : ∀ q ∈ cs, Nat.Prime q := fun q h => pr q (List.mem_cons_of_mem _ h)
    have ncprod : ¬ c ∣ cs.prod := by
      intro hd
      obtain ⟨q,hq,dq⟩ := (_root_.Prime.dvd_prod_iff (Nat.prime_iff.mp pc)).mp hd
      exact nc ((Nat.prime_dvd_prime_iff_eq pc (ps q hq)).mp dq ▸ hq)
    rcases List.mem_append.mp sp with h|h
    · obtain ⟨⟨v,G⟩,hv,eq⟩ := List.mem_map.mp h
      cases eq
      have nv : ¬ c ∣ v := fun d => ncprod (d.trans ⟨G.prod,(split_resources hv).2⟩)
      have m : v%c != 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using nv
      simpa [remains,List.filter_cons,m] using congrArg (List.cons c) (rest ps nd' hv)
    · obtain ⟨⟨v,G⟩,hv,eq⟩ := List.mem_map.mp h
      cases eq
      have hfilter : remains cs (c*v) = remains cs v := by
        apply List.filter_congr
        intro q hq
        have npc : ¬ q ∣ c := fun h => nc (((Nat.prime_dvd_prime_iff_eq (ps q hq) pc).mp h) ▸ hq)
        have iff : q ∣ c*v ↔ q ∣ v := by rw [(ps q hq).dvd_mul]; simp [npc]
        apply Bool.eq_iff_iff.mpr
        simp only [bne_iff_ne]
        simpa only [Nat.dvd_iff_mod_eq_zero] using not_congr iff
      simpa [remains,List.filter_cons,Nat.mul_mod_right] using (hfilter.trans (rest ps nd' hv))

end BudgetWalk.Ambient



/-! Intersecting freely chosen masks bounds the range required of every subproduct. -/
namespace BudgetWalk.Mask

def fold (tag : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | m,[] => m
  | m,q::qs => fold tag (m &&& tag q) qs

theorem bit (tag : ℕ → ℕ) (i : ℕ) : ∀ m S,
    (fold tag m S).testBit i = true ↔ m.testBit i = true ∧ ∀ q ∈ S,(tag q).testBit i = true
  | m,[] => by simp [fold]
  | m,q::qs => by
    rw [fold,bit tag i,Nat.testBit_and]
    simp only [Bool.and_eq_true,List.mem_cons,forall_eq_or_imp]
    tauto

theorem smaller (tag : ℕ → ℕ) (m : ℕ) {S O : List ℕ} (sub : S ⊆ O) :
    fold tag m O ≤ fold tag m S := by
  apply Nat.le_of_testBit
  intro i b
  obtain ⟨start,all⟩ := (bit tag i m O).mp b
  exact (bit tag i m S).mpr ⟨start,fun q h => all q (sub h)⟩

theorem fold_le (tag : ℕ → ℕ) (m : ℕ) (S : List ℕ) : fold tag m S ≤ m :=
  Nat.le_of_testBit (fun i h => ((bit tag i m S).mp h).1)

namespace BitRank
def index (w : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,m =>
    let t := w*(2^k)
    if m < (1 <<< t) then index w k m else 2^k+index w k (m >>> t)

theorem bound (w : Nat) : ∀ k m,index w k m<2^k
  | 0,_ => by simp [index]
  | k+1,m => by
    simp only [index]; split
    · have := bound w k m; rw [Nat.pow_succ]; omega
    · have := bound w k (m >>> (w*2^k)); rw [Nat.pow_succ]; omega

theorem mono (w : Nat) : ∀ k,Monotone (index w k)
  | 0 => fun _ _ _ => le_rfl
  | k+1 => by
    intro a b le
    simp only [index]
    split <;> split
    · exact mono w k le
    · have := bound w k a; omega
    · omega
    · exact Nat.add_le_add_left (mono w k (by simp only [Nat.shiftRight_eq_div_pow];exact Nat.div_le_div_right le)) _
end BitRank

structure Levels where
  width : Nat
  count : Nat
  data : Nat
  deriving Lean.ToExpr
namespace Levels
def value (t : Levels) (i : Nat) := (t.data >>> (t.width*i)) % 2^t.width
def rank (t : Levels) (stride mask : Nat) := min (BitRank.index stride 8 mask) (t.count-1)
def quick (t : Levels) (stride mask : Nat) := if mask=0 then 0 else t.value (t.rank stride mask)
def sorted (t : Levels) := (List.range (t.count-1)).all (fun i => t.value i ≤ t.value (i+1))

theorem ascending {t : Levels} (h : t.sorted=true) {i j : Nat} (hij : i≤j) (hj : j≤t.count-1) :
    t.value i≤t.value j := by
  induction j with
  | zero =>
    obtain rfl : i=0 := by omega
    exact le_rfl
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq]
    · have next := List.all_eq_true.mp h j (List.mem_range.mpr (by omega))
      exact (ih (by omega) (by omega)).trans (of_decide_eq_true next)

theorem ordered {t : Levels} (h : t.sorted=true) (stride : Nat) {x y : Nat} (le : x≤y) :
    quick t stride x ≤ quick t stride y := by
  by_cases hx : x=0
  · simp [quick,hx]
  · have hy : y≠0 := by omega
    simp only [quick,hx,hy,if_false]
    apply ascending h _ (min_le_right _ _)
    have step := BitRank.mono stride 8 le
    unfold rank
    omega
end Levels

def Levels.cap (t : Levels) (m : Nat) := t.quick 80 m
theorem Levels.monotone (t : Levels) (h : t.sorted=true) : Monotone t.cap := fun _ _ le => Levels.ordered h 80 le

def scan (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) :
    List ℕ → ℕ → ℕ → ℕ → Bool
  | [],_,_,_ => true
  | q::qs,d,m,n =>
    scan tag bound test qs d m n &&
    (let v := q*d
     let a := m &&& tag q
     if 2*v ≤ bound.cap a then test v a (n+1) && scan tag bound test qs v a (n+1) else true)

theorem scan_sound (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) (hm : bound.sorted=true) :
    ∀ {S U : List ℕ}, S.Sublist U → ∀ d m n, (∀ q ∈ S, 0<q) →
      test d m n = true → 2*(d*S.prod) ≤ bound.cap (fold tag m S) →
      scan tag bound test U d m n = true →
      test (d*S.prod) (fold tag m S) (n+S.length) = true := by
  intro S U sub
  induction sub with
  | slnil => intro d m n _ ok _ _; simpa [fold] using ok
  | cons q _ prev =>
    intro d m n pos first lim ok
    simp only [scan,Bool.and_eq_true] at ok
    exact prev d m n pos first lim ok.1
  | @cons_cons S U q _ prev =>
    intro d m n pos first lim ok
    simp only [fold,List.prod_cons,List.length_cons] at lim ⊢
    let m' := m &&& tag q
    have pst : ∀ v ∈ S, 0<v := fun v h => pos v (List.mem_cons_of_mem _ h)
    have spr : 0 < S.prod := by
      clear * - pst
      induction S with
      | nil => simp
      | cons z zs ih => exact Nat.mul_pos (pst _ (by simp)) (ih (fun v h => pst v (List.mem_cons_of_mem _ h)))
    have eq : d*(q*S.prod)=(q*d)*S.prod := by ring
    rw [eq] at lim ⊢
    have maxcap := bound.monotone hm (fold_le tag m' S)
    have le : 2*(q*d) ≤ bound.cap m' := calc
      _ ≤ 2*((q*d)*S.prod) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ spr)
      _ ≤ _ := lim.trans maxcap
    simp only [scan,Bool.and_eq_true] at ok
    have yes := ok.2
    change (if 2*(q*d) ≤ bound.cap m' then test (q*d) m' (n+1) && scan tag bound test U (q*d) m' (n+1) else true)=true at yes
    rw [if_pos le] at yes
    simp only [Bool.and_eq_true] at yes
    have got := prev (q*d) m' (n+1) pst yes.1 lim yes.2
    simpa only [m',Nat.add_right_comm n 1 S.length,Nat.add_assoc] using got

end BudgetWalk.Mask



/-! Prune a sorted reserve suffix at the first product above the current bound. -/
namespace BudgetWalk.Mask

def fast (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) :
    List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [],_,_,_,_ => true
  | q::qs,d,m,n,cap =>
    let v := q*d
    if cap < 2*v then true else
      fast tag bound test qs d m n cap &&
      (let a := m &&& tag q
       let h := bound.cap a
       if 2*v ≤ h then test v a (n+1) && fast tag bound test qs v a (n+1) h else true)

theorem skip (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) (hm : bound.sorted=true)
    (d m n : ℕ) : ∀ U, (∀ q ∈ U,bound.cap m < 2*(q*d)) → scan tag bound test U d m n = true
  | [],_ => rfl
  | q::qs,h => by
    have sm := bound.monotone hm (Nat.and_le_left (n:=m) (m:=tag q))
    have fail : ¬ 2*(q*d) ≤ bound.cap (m &&& tag q) := by have := h q (by simp); omega
    simp only [scan,if_neg fail,Bool.and_true]
    exact skip tag bound test hm d m n qs (fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem fast_eq (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) (hm : bound.sorted=true) :
    ∀ U d m n, U.Pairwise (· ≤ ·) →
      fast tag bound test U d m n (bound.cap m) = scan tag bound test U d m n
  | [],_,_,_,_ => rfl
  | q::qs,d,m,n,sort => by
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sort
    by_cases high : bound.cap m < 2*(q*d)
    · rw [skip tag bound test hm d m n (q::qs)]
      · simp [fast,high]
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | h
        · exact high
        · exact high.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (first _ h)))
    · simp only [fast,if_neg high,scan,fast_eq tag bound test hm qs d m n tail]
      split
      · rw [fast_eq tag bound test hm qs _ _ _ tail]
      · rfl

end BudgetWalk.Mask


namespace BudgetWalk.Ambient
open Mask
structure Key where
  N : ℕ
  t : ℕ
  O : List ℕ
  deriving Lean.ToExpr

def children (U : ℕ) : List Entry → ℕ → ℕ → List Entry
  | [],_,_ => []
  | e::es,X,Y =>
    let a := X*(e.j*e.p-1)
    let b := Y*(e.j*(e.p+1))
    let tail := children U es a b
    if e.p < U ∧ a ≤ b then e::tail else tail

def highTree (a : Array (ℕ × ℕ)) (_depth _lo _hi : ℕ) : Levels := Id.run do
  let hs := (a.extract 1 a.size).map Prod.snd
  let w := (hs.foldl max 0).log2+1
  return ⟨w,hs.size,hs.foldr (fun v z => v+(z <<< w)) 0⟩

def products (H : ℕ) (O : List ℕ) : List (ℕ × ℕ) := O.foldl (fun ds q =>
  ds ++ ds.filterMap (fun x => if 2*q*x.1 ≤ H then some (q*x.1,x.2+1) else none)) [(1,0)]

end BudgetWalk.Ambient



/-! Additive integer upper bounds for the deficit of a product. -/
namespace BudgetWalk.Loss

def scale : Nat := 2^56

theorem compose {Q a b A B f F : Nat} (lb : b≤a)
    (x : Q*a ≤ Q*b+a*f) (y : Q*A ≤ Q*B+A*F) :
    Q*(a*A) ≤ Q*(b*B)+(a*A)*(f+F) := by
  calc
    Q*(a*A) = (Q*a)*A := by ring
    _ ≤ (Q*b+a*f)*A := Nat.mul_le_mul_right _ x
    _ = b*(Q*A)+a*A*f := by ring
    _ ≤ b*(Q*B+A*F)+a*A*f := Nat.add_le_add_right (Nat.mul_le_mul_left _ y) _
    _ = Q*(b*B)+b*(A*F)+a*A*f := by ring
    _ ≤ Q*(b*B)+a*(A*F)+a*A*f :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ lb) _) _
    _ = Q*(b*B)+(a*A)*(f+F) := by ring

def up (j p : Nat) := j*(p+1)
def down (j p : Nat) := j*p-1
def fee (j p : Nat) := scale*(j+1)/up j p+1
def bigFee (e H : Nat) := scale*(2*e+4)/(H+1)+1

theorem row (j p : Nat) (hj : 1 ≤ j) (hp : 2 ≤ p) :
    scale*up j p ≤ scale*down j p+up j p*fee j p := by
  have pos : 0 < up j p := Nat.mul_pos (by omega) (by omega)
  have cost := Nat.lt_mul_div_succ (scale*(j+1)) pos
  have posp := Nat.mul_pos (show 0<j by omega) (show 0<p by omega)
  have split : up j p = down j p+(j+1) := by
    simp only [up,down,Nat.mul_add,Nat.mul_one]; omega
  calc
    scale*up j p = scale*down j p+scale*(j+1) := by rw [split,Nat.mul_add]
    _ ≤ scale*down j p+up j p*fee j p := Nat.add_le_add_left (Nat.le_of_lt cost) _

theorem combineList (next : Nat → Nat) (fees : Nat → Nat)
    (h : ∀ p,2≤p → scale * up (next p) p ≤ scale * down (next p) p + up (next p) p * fees p) :
    ∀ xs : List Nat, (∀q ∈ xs, 2≤q) →
      scale*(xs.map (fun p => up (next p) p)).prod ≤
      scale*(xs.map (fun p => down (next p) p)).prod+
        (xs.map (fun p => up (next p) p)).prod*(xs.map fees).sum
  | [],_ => by simp
  | p::ps,pr => by
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    apply compose _ (h p (pr p (by simp))) (combineList next fees h ps (fun q h => pr q (by simp [h])))
    simp only [up,down,Nat.mul_add,Nat.mul_one]; omega

theorem conclude {Q c b u l f : Nat} (pos : 0<u)
    (canReach : c*l ≤ b*u) (loss : Q*u ≤ Q*l+u*f) : Q*c ≤ Q*b+c*f := by
  apply Nat.le_of_mul_le_mul_right (c:=u) _ pos
  calc
    Q*c*u = c*(Q*u) := by ring
    _ ≤ c*(Q*l+u*f) := Nat.mul_le_mul_left _ loss
    _ = Q*(c*l)+c*u*f := by ring
    _ ≤ Q*(b*u)+c*u*f := Nat.add_le_add_right (Nat.mul_le_mul_left _ canReach) _
    _ = (Q*b+c*f)*u := by ring

end BudgetWalk.Loss



/-! The loss certificate uses only integer products and the checked chain bounds. -/
namespace BudgetWalk.Loss

theorem big (e H : Nat) (high : 5 ≤ H) :
    scale*(H+1)^(e+1) ≤ scale*((H-1)^e*(H-3))+(H+1)^(e+1)*bigFee e H := by
  have a : H-3+4=H+1 := by omega
  have b : H-3+2=H-1 := by omega
  have h := tail_loss (H-3) e
  rw [a,b] at h
  have f := Nat.le_of_lt (Nat.lt_mul_div_succ (scale*(2*e+4)) (by omega : 0<H+1))
  calc
    _ ≤ scale*((H-1)^e*(H-3)+(2*e+4)*(H+1)^e) := Nat.mul_le_mul_left _ h
    _ = scale*((H-1)^e*(H-3)) + (scale*(2*e+4))*(H+1)^e := by ring
    _ ≤ scale*((H-1)^e*(H-3)) + ((H+1)*bigFee e H)*(H+1)^e :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ f) _
    _ = _ := by rw [pow_succ]; ring

theorem additive {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (qs : List ℕ) (cp : ∀ q ∈ qs, 2 ≤ q)
    (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs) :
    scale*(2^256*A) ≤ scale*((2^256+1)*B) +
      (2^256*A)*(bigFee O.length H+(qs.map (fun p => fee (jump p) p)).sum) := by
  have reach := reach_numbers s high qs cp cover
  let U := (qs.map (fun p => up (jump p) p)).prod
  let D := (qs.map (fun p => down (jump p) p)).prod
  have all := combineList jump (fun p => fee (jump p) p) (fun p hp => row _ _ (jump_pos p) hp) qs cp
  have bigU : (H-1)^O.length*(H-3) ≤ (H+1)^(O.length+1) := by
    rw [pow_succ]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
  have price := compose bigU (big O.length H high) all
  have posU : 0<U := List.prod_pos (fun v hv => by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    exact Nat.mul_pos (by have := jump_pos p; omega) (by omega))
  apply conclude (u:=(H+1)^(O.length+1)*U) (l:=(H-1)^O.length*(H-3)*D)
    (Nat.mul_pos (Nat.pow_pos (by omega)) posU) _ price
  simpa only [U,D,up,down,Nat.mul_assoc] using reach

end BudgetWalk.Loss



/-! A packed prefix sum performs independent, carry-free integer sums in many states. -/
namespace BudgetWalk.Lanes

def base : Nat := 2^80
def spread : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,m => m%2 + base * spread n (m/2)

def packed (n : Nat) (xs : List (Nat × Nat)) := (xs.map (fun x => spread n x.1*x.2)).sum
def total (xs : List (Nat × Nat)) := (xs.map Prod.snd).sum
def lane (i : Nat) (xs : List (Nat × Nat)) :=
  (xs.map (fun x => if x.1.testBit i then x.2 else 0)).sum
def advance (xs : List (Nat × Nat)) := xs.map (fun x => (x.1/2,x.2))
def digit (data i : Nat) := (data >>> (80*i))%base

theorem lane_le (i : Nat) : ∀ xs, lane i xs ≤ total xs
  | [] => by simp [lane,total]
  | x::xs => by
    simp only [lane,total,List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ (lane_le i xs)
    split <;> omega

theorem step (n : Nat) : ∀ xs, packed (n+1) xs = lane 0 xs + base*packed n (advance xs)
  | [] => by simp [packed,lane,advance]
  | (m,v)::xs => by
    change (m%2+base*spread n (m/2))*v+packed (n+1) xs =
      ((if m.testBit 0 then v else 0)+lane 0 xs)+base*(spread n (m/2)*v+packed n (advance xs))
    rw [step n xs]
    have value : (if m.testBit 0 then v else 0) = (m%2)*v := by
      cases bit : m.testBit 0 with
      | false =>
        have odd := Nat.mod_two_eq_one_iff_testBit_zero (x:=m)
        simp [bit] at odd
        simp [odd]
      | true =>
        have odd := (Nat.mod_two_eq_one_iff_testBit_zero (x:=m)).mpr bit
        simp [odd]
    rw [value]; ring

theorem total_advance (xs) : total (advance xs)=total xs := by
  simp [total,advance,List.map_map,Function.comp_def]

theorem lane_advance (i : Nat) (xs) : lane i (advance xs)=lane (i+1) xs := by
  simp only [lane,advance,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [show x.1/2=x.1 >>> 1 by rw [Nat.shiftRight_eq_div_pow]]
  simp [Nat.testBit_shiftRight,Nat.add_comm]

theorem digit_succ (d i : Nat) : digit d (i+1) = digit (d/base) i := by
  simp only [digit,Nat.shiftRight_eq_div_pow,base,Nat.div_div_eq_div_mul]
  rw [Nat.mul_succ,pow_add,Nat.mul_comm (2^(80*i))]

theorem extracted : ∀ n i xs, i<n → total xs < base → digit (packed n xs) i=lane i xs
  | 0,_,_,lt,_ => by omega
  | n+1,0,xs,_,small => by
    rw [step]
    simp only [digit,Nat.mul_zero,Nat.shiftRight_zero,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt ((lane_le 0 xs).trans_lt small)
  | n+1,i+1,xs,lt,small => by
    rw [digit_succ,step,Nat.add_mul_div_left _ _ (by decide : 0<base)]
    rw [Nat.div_eq_of_lt ((lane_le 0 xs).trans_lt small),Nat.zero_add]
    rw [extracted n i (advance xs) (by omega) (by rwa [total_advance]),lane_advance]

end BudgetWalk.Lanes



/-! A sparse state mask is already in the correct base for carry-free fee sums. -/
namespace BudgetWalk.Lanes
def basis : Nat → Nat
  | 0 => 0
  | n+1 => 1+base*basis n

def compress : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,m => m%2+2*compress n (m/base)

theorem sparseDigits {n m : Nat} (h : (m &&& basis (n+1))=m) :
    m%base=m%2 ∧ ((m/base) &&& basis n)=m/base := by
  have low := congrArg (fun v : Nat => v%base) h
  simp only [basis,base,Nat.and_mod_two_pow,Nat.add_mul_mod_self_left] at low
  have one : 1%2^80=1 := by decide
  have two : 2 ∣ base := by decide
  rw [one,Nat.and_one_is_mod] at low
  have hi := congrArg (fun v : Nat => v >>> 80) h
  rw [Nat.shiftRight_and_distrib] at hi
  simp only [Nat.shiftRight_eq_div_pow] at hi
  change m/base &&& ((1+base*basis n)/base)=m/base at hi
  have v : 0<base := by decide
  rw [Nat.add_mul_div_left _ _ v,show 1/base=0 by decide,Nat.zero_add] at hi
  change m%base%2=m%base at low
  rw [Nat.mod_mod_of_dvd _ two] at low
  exact ⟨low.symm,hi⟩

theorem recovers : ∀ n m, (m &&& basis n)=m → spread n (compress n m)=m
  | 0,m,h => by simpa [basis,spread,compress] using h
  | n+1,m,h => by
    obtain ⟨lo,hi⟩ := sparseDigits h
    have small := Nat.mod_lt m (by decide : 0<2)
    simp only [compress,spread,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide : 0<2)]
    rw [Nat.mod_eq_of_lt small,Nat.div_eq_of_lt small,Nat.zero_add,recovers n _ hi,←lo,Nat.mod_add_div]

theorem compressedBit : ∀ n m i, i<n → (compress n m).testBit i=m.testBit (80*i)
  | 0,_,_,lt => by omega
  | n+1,m,0,_ => by
    rw [Nat.mul_zero,compress]
    apply Bool.eq_iff_iff.mpr
    rw [←Nat.mod_two_eq_one_iff_testBit_zero,←Nat.mod_two_eq_one_iff_testBit_zero,Nat.add_mul_mod_self_left,Nat.mod_mod]
  | n+1,m,i+1,lt => by
    rw [compress,←Nat.testBit_div_two]
    have small := Nat.mod_lt m (by decide : 0<2)
    rw [Nat.add_mul_div_left _ _ (by decide : 0<2),Nat.div_eq_of_lt small,Nat.zero_add]
    rw [compressedBit n _ i (by omega),show m/base=m >>> 80 by rw [Nat.shiftRight_eq_div_pow]; rfl,Nat.testBit_shiftRight,Nat.mul_succ,Nat.add_comm]

end BudgetWalk.Lanes


namespace BudgetWalk.Lanes

structure Charge where
  p : Nat
  mask : Nat
  value : Nat
  w : Nat := 1
  j : Nat := 1
  i : Nat := 0
  deriving DecidableEq, Lean.ToExpr

def Charge.pair (a : Charge) := (a.mask,a.value)
end BudgetWalk.Lanes



/-! Each sparse prefix contains both the number and the cost of the active rows. -/
namespace BudgetWalk.Prices
open Lanes Loss

def radix : Nat := 65536
def token (fee : Nat) := 1+radix*fee
def stamped (i : Nat) (xs : List Charge) := xs.filter (fun a => a.mask.testBit (80*i))
def totalValue (xs : List Charge) := (xs.map Charge.value).sum

def compact (n : Nat) (xs : List Charge) :=
  xs.map (fun x => (compress n x.mask,x.value))

theorem replaceMask (n : Nat) (xs : List Charge) (ok : ∀ a ∈ xs,a.mask &&& basis n=a.mask) :
    (xs.map (fun x => x.mask*x.value)).sum=packed n (compact n xs) := by
  simp only [packed,compact,List.map_map,Function.comp_def]
  congr 1
  exact List.map_congr_left (fun x hx => by rw [recovers n x.mask (ok x hx)])

theorem activeValue (n i : Nat) (idx : i<n) : ∀ xs, lane i (compact n xs) = totalValue (stamped i xs)
  | [] => rfl
  | a::xs => by
    change (if (compress n a.mask).testBit i then a.value else 0)+lane i (compact n xs)=_
    rw [compressedBit n _ i idx,activeValue n i idx xs]
    simp only [stamped,List.filter_cons]
    split <;> simp_all [totalValue]

theorem exactDigit (n i : Nat) (xs : List Charge) (idx : i<n) (ok : ∀ a ∈ xs,a.mask &&& basis n=a.mask)
    (small : totalValue xs < base) :
    digit ((xs.map (fun x => x.mask*x.value)).sum) i=totalValue (stamped i xs) := by
  rw [replaceMask n xs ok,extracted n i _ idx,activeValue n i idx]
  simpa [total,compact,totalValue,List.map_map,Function.comp_def] using small

theorem splitToken (xs : List Charge) (fee : Charge → Nat)
    (correct : ∀ a ∈ xs,a.value=token (fee a)) :
    totalValue xs=xs.length+radix*(xs.map fee).sum := by
  induction xs with
  | nil => simp [totalValue]
  | cons a xs ih =>
    change a.value+totalValue xs=_ 
    rw [correct a (by simp),ih (fun b hb => correct _ (List.mem_cons_of_mem _ hb))]
    simp only [List.length_cons,List.map_cons,List.sum_cons,token,Nat.mul_add]
    omega

def before (k : Nat) (xs : List Charge) := xs.filter (fun a => a.p<k)
def window (l h : Nat) (xs : List Charge) := xs.filter (fun a => decide (l≤a.p ∧ a.p<h))

theorem splitWindow (l h i : Nat) (lh : l≤h) : ∀ xs,
    totalValue (stamped i (before h xs)) =
    totalValue (stamped i (before l xs))+totalValue (stamped i (window l h xs))
  | [] => rfl
  | a::xs => by
    have ih := splitWindow l h i lh xs
    by_cases bit : a.mask.testBit (80*i)
    all_goals by_cases low : a.p < l
    all_goals by_cases high : a.p < h
    all_goals simp_all [before,window,stamped,totalValue,List.filter_cons,Bool.and_eq_true,Nat.not_le,Nat.not_lt]
    all_goals omega

end BudgetWalk.Prices


/-! Certified sparse prefix queries over sorted candidate primes. -/
namespace BudgetWalk.Book
open Lanes Prices
inductive Prefix where
  | nil
  | node (a : Charge) (sum : Nat) (left right : Prefix)
  deriving Lean.ToExpr

def Prefix.items : Prefix → List Charge
  | .nil => []
  | .node a _ l r => l.items ++ a :: r.items

def Prefix.ok (n lo hi : Nat) : Prefix → Bool
  | .nil => true
  | .node a _ l r => decide (lo ≤ a.p ∧ a.p < hi) && l.ok n lo a.p && r.ok n (a.p+1) hi

def cost (n : Nat) (xs : List Charge) := (xs.map (fun a => a.mask*a.value)).sum

def Prefix.read (n k : Nat) (t : Prefix) := cost n (t.items.filter (fun a => a.p<k))

theorem bounds {n lo hi : Nat} : ∀ t : Prefix, t.ok n lo hi=true →
    ∀ a ∈ t.items, lo ≤ a.p ∧ a.p < hi
  | .nil,_,a,h => by simp [Prefix.items] at h
  | .node x v l r,ok,a,h => by
    simp only [Prefix.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
    change a ∈ l.items++x::r.items at h
    rcases List.mem_append.mp h with left | right
    · have b := bounds l ok.1.2 a left
      exact ⟨b.1,b.2.trans ok.1.1.2⟩
    · rcases List.mem_cons.mp right with rfl | right
      · exact ok.1.1
      · have b := bounds r ok.2 a right
        exact ⟨ok.1.1.1.trans ((Nat.le_succ _).trans b.1),b.2⟩

theorem prefixValue {n lo hi k : Nat} (t : Prefix) (_ : t.ok n lo hi=true) :
    t.read n k=cost n (t.items.filter (fun a => a.p<k)) := rfl

theorem price_order {n lo hi : Nat} : ∀ t : Prefix,t.ok n lo hi=true → t.items.Pairwise (fun a b => a.p≤b.p)
  | .nil,_ => by simp [Prefix.items]
  | .node x _ l r,yes => by
    simp only [Prefix.ok,Bool.and_eq_true] at yes
    apply List.pairwise_append.mpr
    refine ⟨price_order l yes.1.2,List.pairwise_cons.mpr ⟨?_,price_order r yes.2⟩,?_⟩
    · intro a ha
      exact (Nat.le_succ _).trans (bounds r yes.2 _ ha).1
    · intro a ha b hb
      have left := (bounds l yes.1.2 a ha).2
      rcases List.mem_cons.mp hb with rfl | rest
      · exact left.le
      · have right := (bounds r yes.2 _ rest).1
        omega

def Prefix.find (p : Nat) : Prefix → Option Charge
  | .nil => none
  | .node x _ l r => if p<x.p then l.find p else if x.p<p then r.find p else some x

theorem find_mem {p : Nat} {x : Charge} : ∀ t : Prefix,t.find p=some x → x ∈ t.items
  | .nil,h => by simp [Prefix.find] at h
  | .node a v l r,h => by
    simp only [Prefix.find] at h
    simp only [Prefix.items,List.mem_append,List.mem_cons]
    split at h
    · exact Or.inl (find_mem l h)
    split at h
    · exact Or.inr (Or.inr (find_mem r h))
    · exact Or.inr (Or.inl (Option.some.inj h).symm)

theorem found {n lo hi : Nat} : ∀ t : Prefix,t.ok n lo hi=true → ∀ a ∈ t.items,t.find a.p=some a
  | .nil,_,a,h => by simp [Prefix.items] at h
  | .node x v l r,yes,a,h => by
    simp only [Prefix.ok,Bool.and_eq_true] at yes
    simp only [Prefix.find]
    change a ∈ l.items++x::r.items at h
    rcases List.mem_append.mp h with left | right
    · exact (if_pos (bounds l yes.1.2 a left).2).trans (found l yes.1.2 a left)
    rcases List.mem_cons.mp right with rfl | right
    · simp
    · have le := (bounds r yes.2 a right).1
      rw [if_neg (by omega),if_pos (by omega)]
      exact found r yes.2 a right

theorem total_sub {xs ys : List Charge} (sub : xs.Sublist ys) : totalValue xs ≤ totalValue ys := by
  induction sub with
  | slnil => rfl
  | cons a _ ih => exact ih.trans (Nat.le_add_left _ _)
  | cons_cons a _ ih => exact Nat.add_le_add_left ih _
  
theorem prefixDigit {n lo hi i : Nat} (t : Prefix) (yes : t.ok n lo hi=true)
    (idx : i<n) (mask : ∀ x ∈ t.items,x.mask &&& basis n=x.mask) (small : totalValue t.items < base) (k : Nat) :
    digit (t.read n k) i=totalValue (stamped i (before k t.items)) := by
  rw [prefixValue t yes]
  apply exactDigit n i _ idx
  · intro x hx
    exact mask x (List.mem_filter.mp hx).1
  · exact (total_sub List.filter_sublist).trans_lt small

theorem windowValue {n lo hi i l h : Nat} (t : Prefix) (yes : t.ok n lo hi=true)
    (idx : i<n) (mask : ∀ x ∈ t.items,x.mask &&& basis n=x.mask) (small : totalValue t.items < base) (lim : l≤h) :
    digit (t.read n h) i-digit (t.read n l) i=totalValue (stamped i (window l h t.items)) := by
  rw [prefixDigit t yes idx mask small,prefixDigit t yes idx mask small,splitWindow l h i lim]
  omega
end BudgetWalk.Book



/-! The two fields of a range certificate give its precise number of entries and its additive cost. -/
namespace BudgetWalk.Book
open Lanes Prices Loss
def active (i l h : Nat) (t : Prefix) := stamped i (window l h t.items)
def reading (n i l h : Nat) (t : Prefix) := digit (t.read n h) i-digit (t.read n l) i
def chargeFee (x : Charge) := fee x.j x.p

theorem active_sub (i l h : Nat) (t : Prefix) : (active i l h t).Sublist t.items :=
  List.filter_sublist.trans List.filter_sublist

theorem membership {i l h : Nat} {t : Prefix} {x : Charge} :
    x ∈ active i l h t ↔ x ∈ t.items ∧ l≤x.p ∧ x.p<h ∧ x.mask.testBit (80*i)=true := by
  simp only [active,stamped,window,List.mem_filter,decide_eq_true_eq]; tauto

theorem fields {n lo hi i l h : Nat} {t : Prefix} (ok : t.ok n lo hi=true)
    (idx : i<n) (mask : ∀ x ∈ t.items,x.mask &&& basis n=x.mask) (small : totalValue t.items < base)
    (count : t.items.length < radix) (costs : ∀ x ∈ t.items,x.value=token (chargeFee x)) (lim : l≤h) :
    reading n i l h t % radix=(active i l h t).length ∧
    reading n i l h t / radix=((active i l h t).map chargeFee).sum := by
  have size := (active_sub i l h t).length_le.trans_lt count
  have val := windowValue t ok idx mask small lim
  change reading n i l h t=totalValue (active i l h t) at val
  rw [splitToken _ chargeFee (fun x hx => costs x ((active_sub i l h t).subset hx))] at val
  rw [val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt size,Nat.add_mul_div_left _ _ (by decide : 0<radix),Nat.div_eq_of_lt size,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem covers_by_count {picks : List Nat} {xs : List Charge} (distinct : picks.Nodup)
    (cover : ∀ q ∈ picks,∃ x ∈ xs,x.p=q) (size : xs.length ≤ picks.length) :
    ∀ x ∈ xs,x.p ∈ picks := by
  have sub : picks.Subperm (xs.map Charge.p) := distinct.subperm (fun q h => by
    obtain ⟨x,hx,eq⟩ := cover _ h
    exact List.mem_map.mpr ⟨x,hx,eq⟩)
  obtain ⟨cs,perm,rest⟩ := sub
  have eqLen := perm.length_eq
  have equal : cs=xs.map Charge.p := rest.eq_of_length_le (by simpa using (show xs.length ≤ cs.length by omega))
  intro x hx
  rw [equal] at perm
  exact perm.mem_iff.mp (List.mem_map_of_mem hx)

end BudgetWalk.Book


/-! Every eligible true prime occurs in the certified price book with the required charge and successor. -/
namespace BudgetWalk.Market
open Mask Ambient Lanes Prices
def permits (tree : Book.Prefix) (m p w j i : ℕ) : Bool :=
  match tree.find p with
  | none => false
  | some a => a.p==p && a.w==w && a.i==i && a.j==j && (m &&& a.mask == m)

theorem permits_sound {tree : Book.Prefix} {m p w j i b : ℕ} (ok : permits tree m p w j i=true)
    (bit : m.testBit b=true) :
    ∃ x ∈ tree.items,x.p=p ∧ x.w=w ∧ x.i=i ∧ x.j=j ∧ x.mask.testBit b=true := by
  unfold permits at ok
  split at ok
  · contradiction
  · rename_i x found
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    have eq := congrArg (fun v : Nat => v.testBit b) ok.2
    simp only [Nat.testBit_and,bit,Bool.true_and] at eq
    exact ⟨x,Book.find_mem tree found,ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,ok.1.2,eq⟩
def allowed (tree : Book.Prefix) (m p w j : ℕ) :=
  match tree.find p with
  | none => false
  | some a => a.p==p && a.w==w && (w <<< a.i)==p+1 && a.j==j && (m &&& a.mask == m)

theorem permits_of {tree : Book.Prefix} {m p w j i : ℕ} (wp : 0<w) (shape : p+1=2^i*w)
    (yes : allowed tree m p w j=true) : permits tree m p w j i=true := by
  unfold allowed at yes
  unfold permits
  cases result : tree.find p with
  | none => simp [result] at yes
  | some a =>
    simp only [result,Bool.and_eq_true,beq_iff_eq] at yes ⊢
    obtain ⟨⟨⟨⟨hp,hw⟩,pw⟩,hj⟩,mask⟩ := yes
    have eq : 2^a.i*w=2^i*w := by simpa [Nat.shiftLeft_eq,Nat.mul_comm] using pw.trans shape
    have identical := Nat.eq_of_mul_eq_mul_right wp eq
    have ex := congrArg Nat.log2 identical
    simp only [Nat.log2_two_pow] at ex
    exact ⟨⟨⟨⟨hp,hw⟩,ex⟩,hj⟩,mask⟩
def rowOK (pool : ℕ → RowData) (tree : Book.Prefix) (low : ℕ) (levels : Levels)
    (w m n : ℕ) : Bool :=
  let r := pool w
  let H := levels.cap m
  (r.w==w) && decide (H < 2^(r.k+1)*w) && r.hits.all fun z =>
    let p := hitPrime z
    decide (p<low ∨ H≤p ∨ (p≤547 ∧ p∈fixed)) || allowed tree m p w (hitJump z)

theorem rowOK_sound {pool : ℕ → RowData} (valid : ∀ w,(pool w).valid=true)
    {tree : Book.Prefix} {low w m n i p : ℕ} {levels : Levels}
    (ip : 1 ≤ i) (eq : p+1=2^i*w) (pr : Nat.Prime p) (lo : low ≤ p)
    (hi : p < levels.cap m) (nf : p ∉ fixed) (ok : rowOK pool tree low levels w m n = true) :
    permits tree m p w (jump p) i = true := by
  simp only [rowOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨tag,cap⟩,hits⟩ := ok
  obtain ⟨j,rfl⟩ : ∃ j,i=j+1 := ⟨i-1,by omega⟩
  have small : j < (pool w).k := by
    by_contra! h
    have v := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : (pool w).k+1 ≤ j+1))
    omega
  have e : 2^j*(2*(pool w).w)-1=p := by rw [tag,←mul_assoc,←pow_succ,←eq]; omega
  have val := valid w
  simp only [RowData.valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at val
  have mem := verifyRow_sound (pool w).k (2*(pool w).w) (pool w).cert j small val.1 (e ▸ pr)
  rw [e] at mem
  obtain ⟨z,hz,hp⟩ := List.mem_map.mp mem
  have h := hits z hz
  have wp : 0 < w := by
    by_contra! h
    have hw : w=0 := by omega
    rw [hw,Nat.mul_zero] at eq
    omega
  apply permits_of wp eq
  simpa only [hp,val.2 z hz,not_lt.mpr lo,not_le.mpr hi,nf,and_false,or_self,decide_false,Bool.false_or] using h


theorem mask_cover {pool : ℕ → RowData} (valid : ∀ w,(pool w).valid=true)
    {tree : Book.Prefix} {U O F : List ℕ} {w p i low start H b : ℕ} {levels : Levels} {tag : ℕ → ℕ}
    (hm : levels.sorted=true)
    (base : rowOK pool tree low levels 1 start 0 = true)
    (all : scan tag levels (rowOK pool tree low levels) U 1 start 0 = true)
    (sub : O ⊆ U) (nd : O.Nodup) (positive : ∀ q ∈ O,0<q) (sp : (w,F) ∈ splits O)
    (ip : 1 ≤ i) (eq : p+1=2^i*w) (pr : p.Prime) (lo : low≤p) (hi : p<H) (nf : p∉fixed)
    (limit : H ≤ levels.cap (fold tag start O)) (bitOn : (fold tag start O).testBit b=true) :
    ∃ x ∈ tree.items, x.p=p ∧ x.w=w ∧ x.i=i ∧ x.j=jump p ∧ x.mask.testBit b=true := by
  obtain ⟨S,hs,prod,len⟩ := Ambient.picked sp
  have su : S ⊆ U := fun q h => sub (hs.subset h)
  obtain ⟨V,perm,subV⟩ := (hs.nodup nd).subperm su
  have sv : V ⊆ O := fun q h => hs.subset (perm.mem_iff.mp h)
  have pc := levels.monotone hm (smaller tag start sv)
  have value : V.prod=w := perm.prod_eq.trans prod
  have two := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<2) ip)
  simp only [pow_one] at two
  have bound : 2*(1*V.prod) ≤ levels.cap (fold tag start V) := by rw [one_mul,value]; omega
  have ok := scan_sound tag levels _ hm subV 1 start 0 (fun q h => positive q (sv h)) base bound all
  have length : V.length=O.length-F.length := by have := perm.length_eq; omega
  simp only [one_mul,zero_add,value,length] at ok
  have hit := rowOK_sound valid ip eq pr lo (hi.trans_le (limit.trans pc)) nf ok
  obtain ⟨b0,bo⟩ := (bit tag b start O).mp bitOn
  have ba := (bit tag b start V).mpr ⟨b0, fun q h => bo q (sv h)⟩
  exact permits_sound hit ba

end BudgetWalk.Market



/-! Joint registration of the price book, the dyadic domain, and the per-state readouts. -/
namespace BudgetWalk.Mask
inductive Names where
  | nil
  | node (q mask : Nat) (left right : Names)
  deriving Lean.ToExpr

def Names.get (q : Nat) : Names → Nat
  | .nil => 0
  | .node p m l r => if q<p then l.get q else if p<q then r.get q else m

def Names.keys : Names → List Nat
  | .nil => []
  | .node p _ l r => l.keys++p::r.keys

theorem Names.present {q i : Nat} : ∀ ns : Names,(ns.get q).testBit i=true → q ∈ ns.keys
  | .nil,h => by simp [get] at h
  | .node p m l r,h => by
    simp only [get] at h
    simp only [keys,List.mem_append,List.mem_cons]
    split at h
    · exact Or.inl (l.present h)
    split at h
    · exact Or.inr (Or.inr (r.present h))
    · exact Or.inr (Or.inl (by omega))

theorem Names.covered (ns : Names) {m i : Nat} {O : List Nat} (h : (fold (fun q => ns.get q) m O).testBit i=true) :
    O ⊆ ns.keys := fun q hq => ns.present (((bit _ _ _ _).mp h).2 q hq)

end BudgetWalk.Mask

namespace BudgetWalk.Book.Sweep
open Lanes Prices
structure Event where
  stop : Nat
  lane : Nat
  amount : Nat

def cash (xs : List Charge) := (xs.map (fun x => x.mask*x.value)).sum
def price (k : Nat) (xs : List Charge) := cash (xs.filter (fun a => a.p<k))
def strict {α : Type} (v : Nat) (f : Nat → α) : α :=
  match v with
  | 0 => f 0
  | n+1 => f (n+1)
theorem strict_eq {α : Type} (v : Nat) (f : Nat → α) : strict v f=f v := by cases v <;> rfl

def test (e : Event) (low acc : Nat) := decide (low≤e.stop) && e.amount==digit acc e.lane

def check (query : Nat → Event) : Nat → List Nat → List Charge → Nat → Nat → Bool
  | _,[],_,_,_ => true
  | 0,_::_,_,_,_ => false
  | k+1,i::is,[],low,acc => test (query i) low acc && check query k is [] low acc
  | k+1,i::is,a::as,low,acc =>
    if (query i).stop≤a.p then
      test (query i) low acc && check query k is (a::as) low acc
    else strict (acc+a.mask*a.value) (fun cost => check query k (i::is) as (max low (a.p+1)) cost)

theorem correct (query : Nat → Event) : ∀ fuel ids xs low acc,
    xs.Pairwise (fun a b => a.p≤b.p) → check query fuel ids xs low acc=true →
    ∀ i∈ids,low≤(query i).stop ∧ (query i).amount=digit (acc+price (query i).stop xs) (query i).lane := by
  intro fuel
  induction fuel with
  | zero =>
    intro ids xs low acc _ yes i mem
    cases ids with
    | nil => simp at mem
    | cons j js => simp [check] at yes
  | succ fuel ih =>
    intro ids xs low acc order yes i mem
    cases ids with
    | nil => simp at mem
    | cons j js =>
      cases xs with
      | nil =>
        simp only [check,Bool.and_eq_true] at yes
        rcases List.mem_cons.mp mem with rfl | tail
        · simpa [test,price,cash] using yes.1
        · exact ih _ _ low acc (by simp) yes.2 i tail
      | cons a as =>
        obtain ⟨first,sorted⟩ := List.pairwise_cons.mp order
        simp only [check,strict_eq] at yes
        split at yes
        · rename_i small
          simp only [Bool.and_eq_true] at yes
          obtain ⟨passed,next⟩ := yes
          rcases List.mem_cons.mp mem with rfl | tail
          · have empty : ((a::as).filter (fun x => x.p < (query i).stop))=[] := List.filter_eq_nil_iff.mpr (by
              intro x hx
              have lb : a.p≤x.p := (List.mem_cons.mp hx).elim (fun eq => eq ▸ le_rfl) (first _)
              simp [not_lt.mpr (small.trans lb)])
            simpa [price,empty,cash,test] using passed
          · exact ih _ _ low acc order next i tail
        · have h := ih _ _ (max low (a.p+1)) (acc+a.mask*a.value) sorted yes i mem
          have lt : a.p<(query i).stop := by have := h.1; omega
          have pl : price (query i).stop (a::as)=a.mask*a.value+price (query i).stop as := by
            simp [price,cash,List.filter_cons,lt]
          -- The lower end of the current scan interval is itself checked against the next atom.
          exact ⟨by omega,by simpa only [pl,Nat.add_assoc] using h.2⟩
end BudgetWalk.Book.Sweep

namespace BudgetWalk.Book.Sweep
open Lanes
structure Packet where
  cuts : Nat
  amounts : Nat
  order : List Nat
  deriving Lean.ToExpr

def slot (z i : Nat) := (z >>> (96*i)) % (2^96)
def Packet.query (t : Packet) (i : Nat) : Event := ⟨slot t.cuts i,i/3,slot t.amounts i⟩
def marks : List Nat → Nat
  | [] => 0
  | i::is => (2^i) ||| marks is

theorem marked {i : Nat} : ∀ ids : List Nat,(marks ids).testBit i=true → i∈ids
  | [],h => by simp [marks] at h
  | j::js,h => by
    simp only [marks,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with eq | h
    · simp_all
    · exact List.mem_cons_of_mem _ (marked js h)

def Packet.ok (p : Packet) (n : Nat) (xs : List Charge) : Bool :=
  let seen := marks p.order
  (List.range (3*n)).all (fun i => seen.testBit i) &&
    check p.query (p.order.length+xs.length+1) p.order xs 0 0

theorem Packet.sound {p : Packet} {n : Nat} {xs : List Charge}
    (sorted : xs.Pairwise (fun a b => a.p≤b.p)) (ok : p.ok n xs=true) {i : Nat} (hi : i<3*n) :
    slot p.amounts i = Lanes.digit (price (slot p.cuts i) xs) (i/3) := by
  simp only [Packet.ok,Bool.and_eq_true,List.all_eq_true] at ok
  have mem := marked p.order (ok.1 i (List.mem_range.mpr hi))
  simpa [Packet.query] using (correct _ _ _ _ _ _ sorted ok.2 i mem).2
end BudgetWalk.Book.Sweep

namespace BudgetWalk.Market.LinearBoard

def rising (a : Nat) : List Nat → Bool
  | [] => true
  | b::bs => decide (a≤b) && rising b bs
theorem ascending (a : Nat) : ∀ xs,rising a xs=true → (a::xs).Pairwise (·≤·)
  | [],_ => by simp
  | b::bs,h => by
    simp only [rising,Bool.and_eq_true,decide_eq_true_eq] at h
    have tail := ascending b bs h.2
    apply List.pairwise_cons.mpr
    refine ⟨?_,tail⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | rest
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp tail).1 x rest)
def sorted (xs : List Nat) := rising 0 xs
theorem sound {xs : List Nat} (h : sorted xs=true) : xs.Pairwise (·≤·) := (List.pairwise_cons.mp (ascending 0 xs h)).2
end BudgetWalk.Market.LinearBoard

namespace BudgetWalk.Market
open Ambient Mask Lanes Prices Book

structure Board where
  reserves : List ℕ
  low : ℕ
  levels : Levels
  tags : Names
  start : ℕ
  n : ℕ
  top : ℕ
  book : Book.Prefix
  packet : Sweep.Packet
  deriving Lean.ToExpr

def eligible (mask : ℕ) (x : Charge) := decide (2≤x.p) &&
  (x.mask &&& mask == x.mask) && (x.value == token (chargeFee x))

def boardOK (pool : ℕ → RowData) (t : Board) : Bool := (t.start==basis t.n) && (
  t.packet.ok t.n t.book.items && t.levels.sorted && (
  let test := rowOK pool t.book t.low t.levels
  (t.tags.keys == t.reserves) && LinearBoard.sorted t.reserves && t.book.ok t.n 0 t.top &&
    t.book.items.all (eligible t.start) && decide (totalValue t.book.items < base ∧ t.book.items.length < radix) &&
    test 1 t.start 0 && fast (fun q => t.tags.get q) t.levels test t.reserves 1 t.start 0 (t.levels.cap t.start)))

structure BoardSound (t : Board) : Prop where
  packet : t.packet.ok t.n t.book.items=true
  names : t.tags.keys=t.reserves
  ok : t.book.ok t.n 0 t.top=true
  costs : ∀ x ∈ t.book.items,2≤x.p ∧ x.mask &&& basis t.n=x.mask ∧ x.value=token (chargeFee x)
  limits : totalValue t.book.items < base ∧ t.book.items.length < radix
  cover : ∀ {O F : List ℕ} {w p i b H : ℕ}, O.Nodup → O ⊆ t.reserves → (∀q ∈ O,0<q) →
    (w,F) ∈ splits O → 1 ≤ i → p+1=2^i*w → p.Prime → t.low≤p → p<H → p∉fixed →
    H ≤ t.levels.cap (fold (fun q => t.tags.get q) t.start O) →
    (fold (fun q => t.tags.get q) t.start O).testBit (80*b)=true →
    ∃ x ∈ t.book.items,x.p=p ∧ x.w=w ∧ x.i=i ∧ x.j=jump p ∧ x.mask.testBit (80*b)=true

theorem audit {pool : ℕ → RowData} (valid : ∀ w,(pool w).valid=true) (t : Board) (ok : boardOK pool t=true) :
    BoardSound t := by
  simp only [boardOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨initial,ok⟩ := ok
  obtain ⟨⟨packet,hm⟩,⟨⟨⟨⟨⟨⟨names,sorted⟩,book⟩,items⟩,size⟩,first⟩,all⟩⟩ := ok
  have sorted := LinearBoard.sound sorted
  rw [fast_eq _ _ _ hm _ _ _ _ sorted] at all
  refine ⟨packet,beq_iff_eq.mp names,book,?_,size,?_⟩
  · intro x hx
    specialize items x hx
    simp only [eligible,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at items
    rw [beq_iff_eq.mp initial] at items
    exact ⟨items.1.1,items.1.2,items.2⟩
  · intro O F w p i b H nd sub pos sp ip eq pr lo hi nf lim bit
    exact mask_cover valid hm first all sub nd pos sp ip eq pr lo hi nf lim bit

def lookupPrice (b : Board) (i kind k : Nat) :=
  let id := 3*i+kind
  if Sweep.slot b.packet.cuts id=k then Sweep.slot b.packet.amounts id else digit (b.book.read b.n k) i

theorem lookup_eq {b : Board} (ok : BoardSound b) {i kind k : Nat} (idx : i<b.n) (ty : kind<3) :
    lookupPrice b i kind k=digit (b.book.read b.n k) i := by
  simp only [lookupPrice]
  split
  · rename_i matchCut
    have h := Sweep.Packet.sound (price_order _ ok.ok) ok.packet (i:=3*i+kind) (by omega)
    rw [matchCut,show (3*i+kind)/3=i by omega] at h
    exact h
  · rfl
def rangePrice (b : Board) (i u v l h : Nat) := lookupPrice b i v h-lookupPrice b i u l
theorem range_eq {b : Board} (ok : BoardSound b) {i u v l h : Nat} (idx : i<b.n) (hu : u<3) (hv : v<3) :
    rangePrice b i u v l h=reading b.n i l h b.book := by
  simp only [rangePrice,lookup_eq ok idx hu,lookup_eq ok idx hv,reading]

theorem read_fields {t : Board} (s : BoardSound t) {i l h : ℕ} (idx : i<t.n) (lim : l≤h) :
    reading t.n i l h t.book % radix=(active i l h t.book).length ∧
    reading t.n i l h t.book / radix=((active i l h t.book).map chargeFee).sum :=
  fields s.ok idx (fun _ hx => (s.costs _ hx).2.1) s.limits.1 s.limits.2 (fun _ hx => (s.costs _ hx).2.2) lim

end BudgetWalk.Market



/-! The least prime lies below the certified cutoff and has an explicitly checked successor. -/
namespace BudgetWalk.Market
open Mask Ambient Lanes Prices Book Loss

structure Claim where
  b : ℕ
  cutoff : ℕ
  exactProduct : Bool
  picks : List ℕ
  deriving Lean.ToExpr

def fails (board : Board) (c : Claim) (A B H n : ℕ) : Bool :=
  let V := c.cutoff
  if c.exactProduct then
    let xs := active c.b V H board.book
    xs.all (fun x => x.j==jump x.p) && decide (((2^256+1)*B*(H+1)^(n+1))*(xs.map (fun x => x.j*(x.p+1))).prod <
      (2^256*A*(H-1)^n*(H-3))*(xs.map (fun x => x.j*x.p-1)).prod)
  else decide (scale*((2^256+1)*B)+(2^256*A)*(bigFee n H+rangePrice board c.b 1 2 V H / radix)<scale*(2^256*A))

theorem fails_sound {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ} {board : Board} {c : Claim}
    (s : Feasible R O N A B) (ok : BoardSound board) (high : 5≤H) (idx : c.b<board.n)
    (low : c.cutoff≤H) (run : fails board c A B H O.length=true)
    (cover : ∀ q ∈ R,q<H → (∀ r ∈ R, ¬r ∣ q+1) → ∃ x ∈ active c.b c.cutoff H board.book,x.p=q ∧ x.j=jump q) : False := by
  let xs := active c.b c.cutoff H board.book
  let qs := xs.map Charge.p
  have lift : ∀ q ∈ R,q<H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs := fun q h hh hr =>
    by
      obtain ⟨x,hx,eq,_⟩ := cover q h hh hr
      exact List.mem_map.mpr ⟨x,hx,eq⟩
  have cost (x : Charge) (hx : x ∈ xs) := ok.costs x ((active_sub _ _ _ _).subset hx)
  have cp : ∀ q ∈ qs,2≤q := by
    intro q h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact (cost _ hx).1
  simp only [fails,range_eq ok idx (by decide : 1<3) (by decide : 2<3)] at run
  split at run
  · simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at run
    have actual : ∀ x∈xs,x.j=jump x.p := run.1
    have reach := reach_numbers s high qs cp lift
    have eq₁ : xs.map (fun x => x.j*x.p-1) = qs.map (fun q => jump q*q-1) := by
      simp only [qs,List.map_map,Function.comp_def]
      exact List.map_congr_left (fun x hx => by rw [actual x hx])
    have eq₂ : xs.map (fun x => x.j*(x.p+1)) = qs.map (fun q => jump q*(q+1)) := by
      simp only [qs,List.map_map,Function.comp_def]
      exact List.map_congr_left (fun x hx => by rw [actual x hx])
    exact (not_lt_of_ge reach) (eq₁ ▸ eq₂ ▸ of_decide_eq_true run.2)
  · let ys := xs.filter (fun x => x.j=jump x.p)
    let ps := ys.map Charge.p
    have reach := additive s high ps (by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      exact (cost _ (List.mem_filter.mp hx).1).1) (by
      intro q h hh hr
      obtain ⟨x,hx,ep,ej⟩ := cover q h hh hr
      exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,by simpa [ep] using ej⟩,ep⟩)
    have eqs : ys.map chargeFee = ps.map (fun p => fee (jump p) p) := by
      simp only [ps,List.map_map,Function.comp_def]
      exact List.map_congr_left (fun x hx => by simp only [chargeFee,of_decide_eq_true (List.mem_filter.mp hx).2])
    have sub : (ys.map chargeFee).sum ≤ (xs.map chargeFee).sum :=
      ((List.filter_sublist (l:=xs)).map chargeFee).sum_le_sum (by simp)
    have fees := (read_fields ok idx low).2
    change reading board.n c.b c.cutoff H board.book / radix = (xs.map chargeFee).sum at fees
    rw [eqs,←fees] at sub
    exact (not_lt_of_ge (reach.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left sub _)) _))) (of_decide_eq_true run)


def pickedOK (board : Board) (c : Claim) (L t : ℕ) (O : List ℕ)
    (next : ℕ → ℕ → List ℕ → Bool) (p : ℕ) : Bool :=
  match board.book.find p with
  | none => false
  | some x => decide (L≤x.p ∧ x.p<c.cutoff ∧ x.p=p) && x.mask.testBit (80*c.b) &&
      next (p+1) (t+x.i) (p::(remains O x.w).reverse)

end BudgetWalk.Market
namespace BudgetWalk.Market
open Ambient Mask Book Lanes Prices Loss
structure Trace where
  key : Key
  low : Nat
  high : Nat
  v : Nat
  exactFlag : Bool
  picks : List Nat

def names (a : Array (Nat × Nat)) : Nat → Nat → Nat → Names
  | 0,_,_ => .nil
  | k+1,l,h => if h≤l then .nil else
    let mid := (l+h)/2
    let (q,m) := a[mid]?.getD (0,0)
    .node q m (names a k l mid) (names a k (mid+1) h)

def priceTree (a : Array Charge) : Nat → Nat → Nat → Book.Prefix
  | 0,_,_ => .nil
  | k+1,l,h => if h≤l then .nil else
    let mid := (l+h)/2
    let x := a[mid]?.getD ⟨0,0,0,0,0,0⟩
    let left := priceTree a k l mid
    let right := priceTree a k (mid+1) h
    .node x 0 left right

def packet (states : List Trace) (entries : Array Charge) : Sweep.Packet := Id.run do
  let cuts := (states.flatMap (fun a => [a.low,a.v,a.high])).toArray
  let ids := (Array.range cuts.size).qsort (fun i j => cuts[i]!<cuts[j]!)
  let mut amounts := Array.replicate cuts.size 0
  let mut pos := 0
  let mut acc := 0
  for id in ids do
    while pos < entries.size do
      let a := entries[pos]?.getD ⟨0,0,0,0,0,0⟩
      if cuts[id]!≤a.p then break
      acc := acc+a.mask*a.value
      pos := pos+1
    amounts := amounts.set! id (digit acc (id/3))
  let pack := fun (a : Array Nat) => a.foldr (fun x z => x+(z <<< 96)) 0
  return ⟨pack cuts,pack amounts,ids.toList⟩

def make (pool : ℕ → RowData) (states : List Trace) : Board := Id.run do
  let mut tags : Std.HashMap Nat Nat := {}
  let mut used : Std.HashMap Nat Nat := {}
  let mut mark := 1
  let mut start := 0
  let mut caps : Array (Nat × Nat) := #[(0,0)]
  let mut low := (states.head?.map Trace.low).getD 0
  for a in states do
    for q in a.key.O do tags := tags.insert q (tags.getD q 0 ||| mark)
    caps := caps.push (mark,a.high)
    start := start ||| mark
    mark := mark <<< 80
    low := min low a.low
    if 0<a.high then
      for (w,_) in products a.high a.key.O do used := used.insert w a.high
  let qs := (tags.toList.mergeSort (fun a b => a.1≤b.1)).toArray
  let mut atoms : List Charge := []
  for (w,H) in used.toList do
    let m := qs.foldl (fun v qm => if w%qm.1==0 then v &&& qm.2 else v) start
    for z in (pool w).hits do
      let p := hitPrime z
      if low≤p ∧ p<H ∧ (547<p ∨ p∉fixed) then
        let j := hitJump z
        atoms := ⟨p,m,token (fee j p),w,j,((p+1)/w).log2⟩::atoms
  let entries := (atoms.mergeSort (fun a b => a.p≤b.p)).toArray
  return ⟨qs.toList.map Prod.fst,low,highTree caps (caps.size.log2+3) 0 caps.size,
    names qs (qs.size.log2+3) 0 qs.size,start,states.length,entries.foldl (fun v x => max v (x.p+1)) 1,
    priceTree entries (entries.size.log2+3) 0 entries.size,packet states entries⟩

end BudgetWalk.Market

/-! An odd prime can fund the successors of at most one remaining support prime. -/
namespace BudgetWalk
theorem oneUse {R : Finset ℕ} {O : List ℕ} {N A B : ℕ} (s : Feasible R O N A B)
    {p q r : ℕ} (hp : p ∈ R) (hq : q ∈ R) (pr : r.Prime) (odd : r≠2)
    (dp : r ∣ p+1) (dq : r ∣ q+1) : p=q := by
  classical
  let F := O.toFinset
  have ids : (∏ z ∈ F,z)=O.prod := by rw [List.prod_toFinset _ s.distinct,List.map_id']
  obtain ⟨a,ledger⟩ := s.ledger
  rw [←ids] at ledger
  have ps : ∀ z ∈ R ∪ F,z.Prime := fun z h =>
    (Finset.mem_union.mp h).elim (fun h => (s.primes z h).1) (fun h => s.reserves z (List.mem_toFinset.mp h))
  have separate : Disjoint R F := Finset.disjoint_left.mpr (fun z hR hF => s.free z (List.mem_toFinset.mp hF) hR)
  have budget := factorBudget ps separate ledger pr odd
  have dp' : 1 ≤ (p+1).factorization r := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) dp
  have dq' : 1 ≤ (q+1).factorization r := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) dq
  by_contra ne
  have sub : ({p,q}:Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun z : ℕ => (z+1).factorization r) sub
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair ne] at le
  split at budget <;> omega
end BudgetWalk


/-! Distinct proposed rebates each certify a different charge which cannot belong to the actual ledger. -/
namespace BudgetWalk.Market.Rebate
open Book Prices Lanes Loss
structure Pair where
  reserve : ℕ
  x : ℕ
  y : ℕ
  saving : ℕ
  deriving Lean.ToExpr
def ends (d : Pair) := [d.x,d.y]
def coins (ds : List Pair) := (ds.map Pair.saving).sum

theorem select (xs : List Charge) : ∀ ds : List Pair,(ds.flatMap ends).Nodup →
    (∀ d∈ds,∃ a∈xs,a.p∈ends d ∧ d.saving≤chargeFee a) →
    ∃ taken : List Charge,taken.Nodup ∧ taken⊆xs ∧ (∀ a∈taken,a.p∈ds.flatMap ends) ∧
      coins ds ≤ (taken.map chargeFee).sum
  | [],_,_ => ⟨[],by simp [coins]⟩
  | d::ds,nd,h => by
    simp only [List.flatMap_cons,List.nodup_append] at nd
    obtain ⟨a,mem,tag,gain⟩ := h d (by simp)
    obtain ⟨taken,uniq,sub,known,amt⟩ := select xs ds nd.2.1 (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have fresh : a∉taken := fun ha => nd.2.2 _ tag _ (known _ ha) rfl
    refine ⟨a::taken,List.nodup_cons.mpr ⟨fresh,uniq⟩,List.cons_subset.mpr ⟨mem,sub⟩,?_,?_⟩
    · intro b hb
      simp only [List.flatMap_cons,List.mem_append]
      exact (List.mem_cons.mp hb).elim (fun eq => Or.inl (eq ▸ tag)) (fun h => Or.inr (known _ h))
    · exact Nat.add_le_add gain amt

theorem discount (xs : List Charge) (ds : List Pair) (nd : (ds.flatMap ends).Nodup)
    (given : ∀ d∈ds,∃ a∈xs,a.p∈ends d ∧ d.saving≤chargeFee a) : coins ds ≤ (xs.map chargeFee).sum := by
  obtain ⟨taken,uniq,sub,_,amt⟩ := select xs ds nd given
  obtain ⟨zs,perm,sublist⟩ := uniq.subperm sub
  have le : (zs.map chargeFee).sum ≤ (xs.map chargeFee).sum := (sublist.map _).sum_le_sum (by simp)
  rw [(perm.map chargeFee).sum_eq] at le
  exact amt.trans le

def entry (b : Board) (c : Claim) (H p n : ℕ) :=
  match b.book.find p with
  | none => false
  | some x => decide (x.p=p ∧ c.cutoff≤p ∧ p<H ∧ n≤chargeFee x) && x.mask.testBit (80*c.b)

theorem member {b : Board} {c : Claim} {H p n : ℕ} (yes : entry b c H p n=true) :
    ∃ x∈active c.b c.cutoff H b.book,x.p=p ∧ n≤chargeFee x := by
  unfold entry at yes
  split at yes
  · contradiction
  · rename_i x e
    simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
    obtain ⟨⟨eq,lo,hi,amt⟩,bit⟩ := yes
    exact ⟨x,membership.mpr ⟨find_mem _ e,eq ▸ lo,eq ▸ hi,bit⟩,eq,amt⟩

def good (b : Board) (c : Claim) (H : ℕ) (O : List ℕ) (d : Pair) :=
  decide (d.x≠d.y ∧ d.reserve∈O ∧ d.reserve≠2 ∧ d.reserve∣d.x+1 ∧ d.reserve∣d.y+1) &&
  entry b c H d.x d.saving && entry b c H d.y d.saving

theorem missing {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ} {b : Board} {c : Claim} {d : Pair}
    (s : Feasible R O N A B) (h : good b c H O d=true) :
    ∃ a∈active c.b c.cutoff H b.book,a.p∉R ∧ a.p∈ends d ∧ d.saving≤chargeFee a := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ne,rm,odd,rx,ry⟩,ex⟩,ey⟩ := h
  by_cases x : d.x∈R
  · obtain ⟨a,mem,ea,amt⟩ := member ey
    exact ⟨a,mem,ea ▸ (fun hy => ne (oneUse s x hy (s.reserves _ rm) odd rx ry)),by simp [ends,ea],amt⟩
  · obtain ⟨a,mem,ea,amt⟩ := member ex
    exact ⟨a,mem,ea ▸ x,by simp [ends,ea],amt⟩
end BudgetWalk.Market.Rebate


/-! A packed window includes every small actual root. Incompatible pairs lower its available total. -/
namespace BudgetWalk.Market.Rebate
open Book Prices Lanes Loss

theorem splitCost (f : Charge → Bool) : ∀ xs : List Charge,
    ((xs.filter f).map chargeFee).sum + ((xs.filter (fun a => !(f a))).map chargeFee).sum =
      (xs.map chargeFee).sum
  | [] => by simp
  | a::xs => by
    cases h : f a <;> simp [List.filter_cons,h,←splitCost f xs,Nat.add_left_comm,Nat.add_assoc]

def discounted (b : Board) (c : Claim) (ds : List Pair) (A B H : ℕ) (O : List ℕ) :=
  if ds.isEmpty then fails b c A B H O.length else
    decide (scale*((2^256+1)*B)+(2^256*A)*(bigFee O.length H+(rangePrice b c.b 1 2 c.cutoff H/radix-coins ds))
      < scale*(2^256*A)) &&
    decide ((ds.flatMap ends).Nodup) && ds.all (good b c H O)

theorem discounted_sound {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ} {b : Board} {c : Claim} {ds : List Pair}
    (s : Feasible R O N A B) (ok : BoardSound b) (hi : 5≤H) (idx : c.b<b.n) (lo : c.cutoff≤H)
    (yes : discounted b c ds A B H O=true)
    (cover : ∀ q∈R,q<H → (∀ r∈R,¬r∣q+1) → ∃ x∈active c.b c.cutoff H b.book,x.p=q ∧ x.j=jump q) : False := by
  classical
  simp only [discounted,range_eq ok idx (by decide : 1<3) (by decide : 2<3)] at yes
  split at yes
  · exact fails_sound s ok hi idx lo yes cover
  · simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at yes
    obtain ⟨⟨fail,nd⟩,pairs⟩ := yes
    let xs := active c.b c.cutoff H b.book
    let f : Charge → Bool := fun x => decide (x.p∈R ∧ x.j=jump x.p)
    let ys := xs.filter f
    let ps := ys.map Charge.p
    have reach := additive s hi ps (by
      intro q h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact (ok.costs _ ((active_sub _ _ _ _).subset (List.mem_filter.mp hx).1)).1) (by
      intro q h hh root
      obtain ⟨x,hx,eq,ej⟩ := cover q h hh root
      exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,by simp [f,eq,h,ej]⟩,eq⟩)
    have amounts : (ys.map chargeFee) = ps.map (fun q => fee (jump q) q) := by
      simp only [ps,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro x hx
      exact congrArg (fun j => fee j x.p) (of_decide_eq_true (List.mem_filter.mp hx).2 : x.p∈R ∧ x.j=jump x.p).2
    have back := discount (xs.filter (fun x => !(f x))) ds nd (by
      intro d hd
      obtain ⟨a,mem,absent,ends,gain⟩ := missing s (pairs _ hd)
      exact ⟨a,List.mem_filter.mpr ⟨mem,by simp [f,absent]⟩,ends,gain⟩)
    have split := splitCost f xs
    have total := (read_fields ok idx lo).2
    change reading b.n c.b c.cutoff H b.book/radix=(xs.map chargeFee).sum at total
    have budget : (ys.map chargeFee).sum ≤ reading b.n c.b c.cutoff H b.book/radix-coins ds := by
      dsimp only [ys]
      omega
    rw [←amounts] at reach
    exact (not_lt_of_ge (reach.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left budget _)) _))) fail
end BudgetWalk.Market.Rebate

/-! Least-prime closure using either ordinary range prices or exclusive bills. -/
namespace BudgetWalk.Market.Rebate
open Mask Ambient Lanes Prices Book Loss
def accepts (board : Board) (c : Claim) (bs : List Pair) (next : ℕ → ℕ → List ℕ → Bool) (N t : ℕ) (O : List ℕ) : Bool :=
  let A := 3*O.prod
  let B := 2^t
  let U := BudgetWalk.cutoff A B O.length
  let L := max N (B/(A-B)+1)
  let H := 8*U
  let m := fold (fun q => board.tags.get q) board.start O
  decide (B*(2^256+1)<A*2^256) && (decide (U≤L) ||
    (decide (c.b<board.n ∧ board.low≤L ∧ H≤board.levels.cap m ∧ L≤c.cutoff ∧ c.cutoff≤U) &&
    m.testBit (80*c.b) && (decide (U≤c.cutoff) || discounted board c bs A B H O) &&
    decide (c.picks.Nodup ∧ rangePrice board c.b 0 1 L c.cutoff % radix ≤ c.picks.length) &&
    c.picks.all (pickedOK board c L t O next)))

theorem accepts_sound {board : Board} (ok : BoardSound board) (c : Claim) (bs : List Pair) (next : ℕ → ℕ → List ℕ → Bool)
    (children : ∀ N t O,next N t O=true → Dead N t O) {N t : ℕ} {O : List ℕ}
    (res : accepts board c bs next N t O=true) : Dead N t O := by
  intro R s
  let A := 3*O.prod
  let B := 2^t
  let U := BudgetWalk.cutoff A B O.length
  let L := max N (B/(A-B)+1)
  let H := 8*U
  let V := c.cutoff
  simp only [accepts,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at res
  obtain ⟨margin,run⟩ := res
  obtain ⟨z,hz,zU⟩ := ratio_bound s (cutoff_valid A B O.length margin)
  let p := R.min' ⟨z,hz⟩
  have hp : p ∈ R := R.min'_mem _
  have least : ∀ q ∈ R,p ≤ q := fun q hq => R.min'_le q hq
  have hi : p<U := (least z hz).trans_lt zU
  have lb : ∀ q ∈ R,L ≤ q := fun q hq => max_le (s.floor q hq) (within s hq)
  obtain ⟨⟨⟨⟨bounds,bit⟩,short⟩,nums⟩,tested⟩ := run.resolve_left (not_le_of_gt ((lb p hp).trans_lt hi))
  obtain ⟨idx,lo,limit,lv,vu⟩ := bounds
  rw [range_eq ok idx (by decide : 0<3) (by decide : 1<3)] at nums
  have u4 : 4≤U := Nat.le_add_right 4 _
  have uH : U≤H := by dsimp only [H]; omega
  have high : 5≤H := by dsimp only [H]; omega
  have sub : O ⊆ board.reserves := ok.names ▸ board.tags.covered bit
  have lookup {q w i : ℕ} {F : List ℕ} (hq : q ∈ R) (hh : q<H)
      (sp : (w,F) ∈ splits O) (ip : 1 ≤ i) (eq : q+1=2^i*w) :=
    ok.cover s.distinct sub (fun q h => (s.reserves q h).pos) sp ip eq (s.primes q hq).1
      (lo.trans (lb q hq)) hh (fun h => s.absent q h hq) limit bit
  have pv : p<V := by
    rcases short with done | fail
    · exact hi.trans_le done
    · by_contra! beyond
      apply discounted_sound s ok high idx (vu.trans uH) fail
      intro q hq hh root
      obtain ⟨i,w,F,ip,sp,eq⟩ := shape_no_internal s hq root
      obtain ⟨x,hx,e,_,_,ej,on⟩ := lookup hq hh sp ip eq
      exact ⟨x,membership.mpr ⟨hx,e ▸ beyond.trans (least q hq),e ▸ hh,on⟩,e,ej⟩
  obtain ⟨i,w,F,ip,sp,eq⟩ := least_shape s hp least
  obtain ⟨x,hx,ep,ew,ei,_,on⟩ := lookup hp (hi.trans_le uH) sp ip eq
  have hx' : x ∈ active c.b L V board.book := membership.mpr ⟨hx,ep ▸ lb p hp,ep ▸ pv,on⟩
  have inWindow {q : ℕ} (hq : q ∈ c.picks) : ∃ a ∈ active c.b L V board.book,a.p=q := by
    have valid := tested q hq
    simp only [pickedOK] at valid
    split at valid
    · contradiction
    · rename_i a found
      simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
      exact ⟨a,membership.mpr ⟨find_mem _ found,valid.1.1.1,valid.1.1.2.1,valid.1.2⟩,valid.1.1.2.2⟩
  have size := (read_fields ok idx lv).1
  have mem := covers_by_count nums.1 (fun q hq => inWindow hq) (size ▸ nums.2) x hx'
  have yes := tested p (ep ▸ mem)
  have found := Book.found _ ok.ok x hx
  rw [ep] at found
  simp only [pickedOK,found,Bool.and_eq_true,ew,ei] at yes
  have wp : 0<w := by
    by_contra! fail
    have zero : w=0 := by omega
    rw [zero,Nat.mul_zero] at eq
    omega
  have log : ((p+1)/w).log2=i := by rw [eq,Nat.mul_div_cancel _ wp,Nat.log2_two_pow]
  have after := next_dyadic s hp least sp eq
  rw [log] at after
  rw [rest s.reserves s.distinct sp] at yes
  exact children _ _ _ yes.2 _ after

end BudgetWalk.Market.Rebate


/-! Check small groups independently and compose their actual H4 closures. -/
namespace BudgetWalk.Market.Rebate
open Ambient

inductive Routes where
  | nil
  | node (floor : ℕ) (c : Claim) (bs : List Pair) (kids siblings : Routes)
  deriving Lean.ToExpr

def follow (b : Board) (out : ℕ → ℕ → List ℕ → Bool) : Routes → ℕ → ℕ → List ℕ → Bool
  | .nil,_,_,_ => false
  | .node f c bs kids rest,N,t,O =>
    if f=N then accepts b c bs (fun n u os => follow b out kids n u os || out n u os) N t O
    else follow b out rest N t O

theorem follow_sound (b : Board) (ok : BoardSound b) (out : ℕ → ℕ → List ℕ → Bool)
    (closed : ∀ N t O,out N t O=true → Dead N t O) :
    ∀ ns N t O,follow b out ns N t O=true → Dead N t O
  | .nil,_,_,_,h => by simp [follow] at h
  | .node f c bs kids rest,N,t,O,h => by
    simp only [follow] at h
    split at h
    · apply accepts_sound ok c bs _ _ h
      intro n u os next
      simp only [Bool.or_eq_true] at next
      rcases next with inner | outer
      · exact follow_sound b ok out closed kids n u os inner
      · exact closed n u os outer
    · exact follow_sound b ok out closed rest N t O h

inductive Parts where
  | nil
  | group (k : Key) (b : Board) (nodes : Routes) (children siblings : Parts)
  deriving Lean.ToExpr

def hasRoot (N t : ℕ) (O : List ℕ) : Parts → Bool
  | .nil => false
  | .group k _ _ _ rest => (k.N==N && k.t==t && k.O==O) || hasRoot N t O rest

def checkPart (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) (k : Key) (b : Board) (ns : Routes) (kids : Parts) :=
  boardOK pool b && follow b (fun N t O => hasRoot N t O kids || cut N t O) ns k.N k.t k.O

inductive Checked (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) : Parts → Prop where
  | nil : Checked pool cut .nil
  | group {k b ns kids siblings} : checkPart pool cut k b ns kids = true →
    Checked pool cut kids → Checked pool cut siblings → Checked pool cut (.group k b ns kids siblings)

theorem close (pool : ℕ → RowData) (valid : ∀ w,(pool w).valid=true)
    (cut : ℕ → ℕ → List ℕ → Bool) (ext : ∀ N t O,cut N t O=true → Dead N t O)
    {parts : Parts} (ok : Checked pool cut parts) : ∀ N t O,hasRoot N t O parts=true → Dead N t O := by
  induction ok with
  | nil => intro N t O h; simp [hasRoot] at h
  | @group k b ns kids siblings run _ _ ihc ihs =>
    intro N t O h
    simp only [hasRoot,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    simp only [checkPart,Bool.and_eq_true] at run
    rcases h with ⟨⟨rfl,rfl⟩,rfl⟩ | tail
    · apply follow_sound b (audit valid b run.1) _ _ ns _ _ _ run.2
      intro N t O yes
      rw [Bool.or_eq_true] at yes
      exact yes.elim (ihc N t O) (ext N t O)
    · exact ihs _ _ _ tail

end BudgetWalk.Market.Rebate


/-! Generate numerical price and adjacency data. The subsequent kernel check verifies both independently. -/
namespace BudgetWalk.Market.Rebate
open Ambient Mask Book Lanes Prices Loss
structure Trace where
  key : Key
  low : Nat
  high : Nat
  v : Nat
  exactFlag : Bool
  bills : List Pair
  picks : List Nat

inductive TreeTrace where
  | node (row : Trace) (kids : List TreeTrace)

def options (O : List Nat) (ps : List Entry) : List Pair := Id.run do
  let mut out := []
  for x in ps do
    for y in ps do
      if x.p < y.p then
        let g := Nat.gcd x.w y.w
        if g>1 then
          if let some r := O.find? (fun q => g%q==0) then
            out := ⟨r,x.p,y.p,min (fee x.j x.p) (fee y.j y.p)⟩::out
  return out.mergeSort (fun a b => decide (b.saving<a.saving ∨ (a.saving=b.saving ∧
    (a.x<b.x ∨ (a.x=b.x ∧ a.y≤b.y)))))

def choose (need : Nat) (ds : List Pair) : Option (List Pair) := Id.run do
  let mut used : List Nat := []
  let mut picked := []
  let mut total := 0
  for d in ds do
    if d.x∉used ∧ d.y∉used then
      picked := d::picked
      used := d.x::d.y::used
      total := total+d.saving
      if total≥need then return some picked
      if picked.length≥3 then return none
  return none

def stronger (O : List Nat) (A B H : Nat) (all good : List Entry) : Option (Nat × List Pair) :=
  good.reverse.findSome? fun x =>
    let ps := all.filter (fun y => x.p≤y.p)
    let used := ps.foldl (fun f y => f+fee y.j y.p) (bigFee O.length H)
    let delta := (2^256*A)-(2^256+1)*B
    if 2^256*A*used < Loss.scale*delta then some (x.p,[]) else
      let needed := (2^256*A*used-Loss.scale*delta)/(2^256*A)+1
      (choose needed (options O ps)).map (fun ds => (x.p,ds))

def explore (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) : Nat → Nat → Nat → List Nat → TreeTrace
  | 0,N,t,O => .node ⟨⟨N,t,O⟩,N,0,N,false,[],[]⟩ []
  | k+1,N,t,O =>
    let A : Nat := 3*O.prod
    let B : Nat := 2^t
    let U : Nat := BudgetWalk.cutoff A B O.length
    let L : Nat := max N (B/(A-B)+1)
    let H : Nat := 8*U
    if U≤L then .node ⟨⟨N,t,O⟩,L,0,L,false,[],[]⟩ [] else
      let xs := (collect pool L H O).getD []
      let good := children U (xs.insertionSort BudgetWalk.descending)
        (2^256*A*(H-1)^O.length*(H-3)) ((2^256+1)*B*(H+1)^(O.length+1))
      let picks := good.map Entry.p
      let V : Nat := xs.foldl (fun v x => if x.p<U ∧ x.p∉picks then min v x.p else v) U
      let cost : Nat := xs.foldl (fun f x => if V≤x.p then f+fee x.j x.p else f) (bigFee O.length H)
      let exactFlag : Bool := (V < U) && Nat.ble (Loss.scale*(2^256*A)) (Loss.scale*((2^256+1)*B)+(2^256*A)*cost)
      let selected := stronger O A B H xs good
      let (v,bs) := selected.getD (V,[])
      let children := good.filter (fun y => y.p<v)
      TreeTrace.node ⟨⟨N,t,O⟩,L,H,v,exactFlag,bs,children.map Entry.p⟩ (children.filterMap (fun x =>
        let T := t+((x.p+1)/x.w).log2
        let os := x.p::x.kept
        if cut (x.p+1) T os then none else some (explore pool cut k (x.p+1) T os)))

inductive Draft where
  | nil
  | node (row : Trace) (kids siblings : Draft)

def fill (states : List Trace) : Draft → Routes
  | .nil => .nil
  | .node r kids siblings =>
    let b := states.findIdx (fun t => t.key.N == r.key.N && t.key.t == r.key.t && t.key.O == r.key.O)
    .node r.key.N ⟨b,r.v,r.exactFlag,r.picks⟩ r.bills (fill states kids) (fill states siblings)

structure Bundle where
  row : Trace
  all : List Trace
  count : Nat
  nodes : Draft
  below : Parts

def appendParts : Parts → Parts → Parts
  | .nil,t => t
  | .group k b n c s,t => .group k b n c (appendParts s t)

def emit (pool : ℕ → RowData) (b : Bundle) (rest : Parts) : Parts :=
  let states := b.all.mergeSort (fun a b => a.high ≤ b.high)
  .group b.row.key (Market.make pool (states.map (fun a => ⟨a.key,a.low,a.high,a.v,a.exactFlag,a.picks⟩))) (fill states (.node b.row b.nodes .nil)) b.below rest

def arrange (pool : ℕ → RowData) (cap : Nat) : Nat → TreeTrace → Bundle
  | 0,.node row _ => ⟨row,[row],1,.nil,.nil⟩
  | k+1,.node row kids =>
    kids.foldl (fun acc c =>
      let child := arrange pool cap k c
      if acc.count+child.count ≤ cap then
        ⟨acc.row,child.all++acc.all,acc.count+child.count,.node child.row child.nodes acc.nodes,appendParts child.below acc.below⟩
      else {acc with below := emit pool child acc.below}) ⟨row,[row],1,.nil,.nil⟩

def certificate (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) (cap N t : Nat) (O : List Nat) : Parts :=
  emit pool (arrange pool cap 48 (explore pool cut 48 N t O)) .nil

end BudgetWalk.Market.Rebate
namespace BudgetWalk.Literal
open Ambient Market
def cache (cs : List Key) (N t : ℕ) (O : List ℕ) : Bool :=
  cs.any (fun c => c.N == N && c.t == t && c.O == O)
def Closed (cs : List Key) := ∀ k ∈ cs, Dead k.N k.t k.O
theorem nilClosed : Closed [] := by simp [Closed]
theorem pushClosed {k : Key} {ks : List Key} (hk : Dead k.N k.t k.O) (hs : Closed ks) : Closed (k::ks) := by
  intro a h
  rcases List.mem_cons.mp h with rfl | tail
  · exact hk
  · exact hs _ tail
theorem cacheClosed (cs : List Key) (c : Closed cs) (N t : ℕ) (O : List ℕ) :
    cache cs N t O = true → Dead N t O := by
  intro yes
  obtain ⟨k,mem,eq⟩ := List.any_eq_true.mp yes
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
  exact c _ mem
def proposeParts (k : Key) (cs : List Key) := Market.Rebate.certificate pool (cache cs) 240 k.N k.t k.O
theorem stitch (k : Key) (cs : List Key) (p : Market.Rebate.Parts) (c : Closed cs)
    (h : Market.Rebate.Checked pool (cache cs) p := by
      repeat' first | apply Market.Rebate.Checked.group | exact Market.Rebate.Checked.nil
      all_goals decide +kernel)
    (ok : Market.Rebate.hasRoot k.N k.t k.O p = true := by decide +kernel) : Dead k.N k.t k.O :=
  Market.Rebate.close pool valid (cache cs) (cacheClosed cs c) h _ _ _ ok

theorem verifyParts (cs : List Key) (p : Market.Rebate.Parts) (h : Market.Rebate.Checked pool (cache cs) p := by
  repeat' first | apply Market.Rebate.Checked.group | exact Market.Rebate.Checked.nil
  all_goals decide +kernel) : Market.Rebate.Checked pool (cache cs) p := h


def ck0 : Key := ⟨149504,102,[149503, 126943, 751, 127, 523, 1663, 8191, 131071]⟩
def cl0 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part0 : Market.Rebate.Parts := eval% proposeParts ck0 cl0
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed0 : Market.Rebate.Checked pool (cache cl0) part0 := verifyParts _ _
theorem done0 : Dead ck0.N ck0.t ck0.O := stitch ck0 cl0 part0 nilClosed passed0
def ck1 : Key := ⟨1048574,113,[1048573, 131071, 8191, 1663, 127, 73, 751, 3967, 66943]⟩
def cl1 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part1 : Market.Rebate.Parts := eval% proposeParts ck1 cl1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed1 : Market.Rebate.Checked pool (cache cl1) part1 := verifyParts _ _
theorem done1 : Dead ck1.N ck1.t ck1.O := stitch ck1 cl1 part1 nilClosed passed1
def ck2 : Key := ⟨131072,93,[131071, 8191, 1663, 127, 73, 751, 3967, 66943]⟩
def cl2 : List Key := [ck1]
set_option maxRecDepth 131072 in
noncomputable def part2 : Market.Rebate.Parts := eval% proposeParts ck2 cl2
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed2 : Market.Rebate.Checked pool (cache cl2) part2 := verifyParts _ _
theorem done2 : Dead ck2.N ck2.t ck2.O := stitch ck2 cl2 part2 (pushClosed done1 nilClosed) passed2
def ck3 : Key := ⟨66944,76,[66943, 3967, 751, 73, 127, 1663, 8191]⟩
def cl3 : List Key := [ck2]
set_option maxRecDepth 131072 in
noncomputable def part3 : Market.Rebate.Parts := eval% proposeParts ck3 cl3
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed3 : Market.Rebate.Checked pool (cache cl3) part3 := verifyParts _ _
theorem done3 : Dead ck3.N ck3.t ck3.O := stitch ck3 cl3 part3 (pushClosed done2 nilClosed) passed3
def ck4 : Key := ⟨7934,57,[7933, 1663, 523, 127, 73, 751]⟩
def cl4 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part4 : Market.Rebate.Parts := eval% proposeParts ck4 cl4
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed4 : Market.Rebate.Checked pool (cache cl4) part4 := verifyParts _ _
theorem done4 : Dead ck4.N ck4.t ck4.O := stitch ck4 cl4 part4 nilClosed passed4
def ck5 : Key := ⟨3968,56,[3967, 751, 73, 127, 523, 1663]⟩
def cl5 : List Key := [ck0,ck3,ck4]
set_option maxRecDepth 131072 in
noncomputable def part5 : Market.Rebate.Parts := eval% proposeParts ck5 cl5
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed5 : Market.Rebate.Checked pool (cache cl5) part5 := verifyParts _ _
theorem done5 : Dead ck5.N ck5.t ck5.O := stitch ck5 cl5 part5 (pushClosed done0 (pushClosed done3 (pushClosed done4 nilClosed))) passed5
def ck6 : Key := ⟨131072,72,[131071, 7933, 523, 103, 47, 73, 8191]⟩
def cl6 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part6 : Market.Rebate.Parts := eval% proposeParts ck6 cl6
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed6 : Market.Rebate.Checked pool (cache cl6) part6 := verifyParts _ _
theorem done6 : Dead ck6.N ck6.t ck6.O := stitch ck6 cl6 part6 nilClosed passed6
def ck7 : Key := ⟨524,34,[523, 103, 31, 47, 73]⟩
def cl7 : List Key := [ck6]
set_option maxRecDepth 131072 in
noncomputable def part7 : Market.Rebate.Parts := eval% proposeParts ck7 cl7
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed7 : Market.Rebate.Checked pool (cache cl7) part7 := verifyParts _ _
theorem done7 : Dead ck7.N ck7.t ck7.O := stitch ck7 cl7 part7 (pushClosed done6 nilClosed) passed7
def ck8 : Key := ⟨8192,62,[8191, 3967, 1033, 103, 73, 6091]⟩
def cl8 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part8 : Market.Rebate.Parts := eval% proposeParts ck8 cl8
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed8 : Market.Rebate.Checked pool (cache cl8) part8 := verifyParts _ _
theorem done8 : Dead ck8.N ck8.t ck8.O := stitch ck8 cl8 part8 nilClosed passed8
def ck9 : Key := ⟨3968,47,[3967, 1033, 103, 73, 1523]⟩
def cl9 : List Key := [ck8]
set_option maxRecDepth 131072 in
noncomputable def part9 : Market.Rebate.Parts := eval% proposeParts ck9 cl9
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed9 : Market.Rebate.Checked pool (cache cl9) part9 := verifyParts _ _
theorem done9 : Dead ck9.N ck9.t ck9.O := stitch ck9 cl9 part9 (pushClosed done8 nilClosed) passed9
def ck10 : Key := ⟨524288,99,[524287, 13183, 1033, 127, 73, 3, 991, 8191, 131071]⟩
def cl10 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part10 : Market.Rebate.Parts := eval% proposeParts ck10 cl10
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed10 : Market.Rebate.Checked pool (cache cl10) part10 := verifyParts _ _
theorem done10 : Dead ck10.N ck10.t ck10.O := stitch ck10 cl10 part10 nilClosed passed10
def ck11 : Key := ⟨13184,63,[13183, 1033, 127, 73, 3, 991, 8191]⟩
def cl11 : List Key := [ck10]
set_option maxRecDepth 131072 in
noncomputable def part11 : Market.Rebate.Parts := eval% proposeParts ck11 cl11
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed11 : Market.Rebate.Checked pool (cache cl11) part11 := verifyParts _ _
theorem done11 : Dead ck11.N ck11.t ck11.O := stitch ck11 cl11 part11 (pushClosed done10 nilClosed) passed11
def ck12 : Key := ⟨8192,56,[8191, 991, 103, 3, 73, 127, 1033]⟩
def cl12 : List Key := [ck11]
set_option maxRecDepth 131072 in
noncomputable def part12 : Market.Rebate.Parts := eval% proposeParts ck12 cl12
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed12 : Market.Rebate.Checked pool (cache cl12) part12 := verifyParts _ _
theorem done12 : Dead ck12.N ck12.t ck12.O := stitch ck12 cl12 part12 (pushClosed done11 nilClosed) passed12
def ck13 : Key := ⟨7928,46,[7927, 103, 3, 73, 127, 1033]⟩
def cl13 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part13 : Market.Rebate.Parts := eval% proposeParts ck13 cl13
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed13 : Market.Rebate.Checked pool (cache cl13) part13 := verifyParts _ _
theorem done13 : Dead ck13.N ck13.t ck13.O := stitch ck13 cl13 part13 nilClosed passed13
def ck14 : Key := ⟨6144,54,[6143, 991, 103, 73, 127, 1033]⟩
def cl14 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part14 : Market.Rebate.Parts := eval% proposeParts ck14 cl14
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed14 : Market.Rebate.Checked pool (cache cl14) part14 := verifyParts _ _
theorem done14 : Dead ck14.N ck14.t ck14.O := stitch ck14 cl14 part14 nilClosed passed14
def ck15 : Key := ⟨4944,47,[4943, 991, 73, 127, 1033]⟩
def cl15 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part15 : Market.Rebate.Parts := eval% proposeParts ck15 cl15
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed15 : Market.Rebate.Checked pool (cache cl15) part15 := verifyParts _ _
theorem done15 : Dead ck15.N ck15.t ck15.O := stitch ck15 cl15 part15 nilClosed passed15
def ck16 : Key := ⟨1034,43,[1033, 127, 73, 3, 103, 991]⟩
def cl16 : List Key := [ck12,ck13,ck14,ck15]
set_option maxRecDepth 131072 in
noncomputable def part16 : Market.Rebate.Parts := eval% proposeParts ck16 cl16
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed16 : Market.Rebate.Checked pool (cache cl16) part16 := verifyParts _ _
theorem done16 : Dead ck16.N ck16.t ck16.O := stitch ck16 cl16 part16 (pushClosed done12 (pushClosed done13 (pushClosed done14 (pushClosed done15 nilClosed)))) passed16
def ck17 : Key := ⟨7934,54,[7933, 2111, 127, 73, 47, 823]⟩
def cl17 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part17 : Market.Rebate.Parts := eval% proposeParts ck17 cl17
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed17 : Market.Rebate.Checked pool (cache cl17) part17 := verifyParts _ _
theorem done17 : Dead ck17.N ck17.t ck17.O := stitch ck17 cl17 part17 nilClosed passed17
def ck18 : Key := ⟨3968,53,[3967, 823, 47, 73, 127, 2111]⟩
def cl18 : List Key := [ck17]
set_option maxRecDepth 131072 in
noncomputable def part18 : Market.Rebate.Parts := eval% proposeParts ck18 cl18
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed18 : Market.Rebate.Checked pool (cache cl18) part18 := verifyParts _ _
theorem done18 : Dead ck18.N ck18.t ck18.O := stitch ck18 cl18 part18 (pushClosed done17 nilClosed) passed18
def ck19 : Key := ⟨154724,76,[154723, 8191, 73, 31, 11, 6091, 131071]⟩
def cl19 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part19 : Market.Rebate.Parts := eval% proposeParts ck19 cl19
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed19 : Market.Rebate.Checked pool (cache cl19) part19 := verifyParts _ _
theorem done19 : Dead ck19.N ck19.t ck19.O := stitch ck19 cl19 part19 nilClosed passed19
def ck20 : Key := ⟨194912,90,[194911, 131071, 823, 11, 31, 47, 8191, 149503]⟩
def cl20 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part20 : Market.Rebate.Parts := eval% proposeParts ck20 cl20
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed20 : Market.Rebate.Checked pool (cache cl20) part20 := verifyParts _ _
theorem done20 : Dead ck20.N ck20.t ck20.O := stitch ck20 cl20 part20 nilClosed passed20
def ck21 : Key := ⟨149504,85,[149503, 8191, 47, 31, 11, 823, 6091, 131071]⟩
def cl21 : List Key := [ck20]
set_option maxRecDepth 131072 in
noncomputable def part21 : Market.Rebate.Parts := eval% proposeParts ck21 cl21
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed21 : Market.Rebate.Checked pool (cache cl21) part21 := verifyParts _ _
theorem done21 : Dead ck21.N ck21.t ck21.O := stitch ck21 cl21 part21 (pushClosed done20 nilClosed) passed21
def ck22 : Key := ⟨149504,89,[149503, 131071, 6091, 31, 47, 8191, 144847]⟩
def cl22 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part22 : Market.Rebate.Parts := eval% proposeParts ck22 cl22
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed22 : Market.Rebate.Checked pool (cache cl22) part22 := verifyParts _ _
theorem done22 : Dead ck22.N ck22.t ck22.O := stitch ck22 cl22 part22 nilClosed passed22
def ck23 : Key := ⟨144848,78,[144847, 8191, 73, 47, 31, 6091, 131071]⟩
def cl23 : List Key := [ck22]
set_option maxRecDepth 131072 in
noncomputable def part23 : Market.Rebate.Parts := eval% proposeParts ck23 cl23
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed23 : Market.Rebate.Checked pool (cache cl23) part23 := verifyParts _ _
theorem done23 : Dead ck23.N ck23.t ck23.O := stitch ck23 cl23 part23 (pushClosed done22 nilClosed) passed23
def ck24 : Key := ⟨131072,74,[131071, 6091, 823, 11, 31, 47, 73, 8191]⟩
def cl24 : List Key := [ck19,ck21,ck23]
set_option maxRecDepth 131072 in
noncomputable def part24 : Market.Rebate.Parts := eval% proposeParts ck24 cl24
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed24 : Market.Rebate.Checked pool (cache cl24) part24 := verifyParts _ _
theorem done24 : Dead ck24.N ck24.t ck24.O := stitch ck24 cl24 part24 (pushClosed done19 (pushClosed done21 (pushClosed done23 nilClosed))) passed24
def ck25 : Key := ⟨120158,58,[120157, 6091, 11, 31, 47, 8191]⟩
def cl25 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part25 : Market.Rebate.Parts := eval% proposeParts ck25 cl25
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed25 : Market.Rebate.Checked pool (cache cl25) part25 := verifyParts _ _
theorem done25 : Dead ck25.N ck25.t ck25.O := stitch ck25 cl25 part25 nilClosed passed25
def ck26 : Key := ⟨99572,59,[99571, 6091, 823, 47, 8191]⟩
def cl26 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part26 : Market.Rebate.Parts := eval% proposeParts ck26 cl26
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed26 : Market.Rebate.Checked pool (cache cl26) part26 := verifyParts _ _
theorem done26 : Dead ck26.N ck26.t ck26.O := stitch ck26 cl26 part26 nilClosed passed26
def ck27 : Key := ⟨63488,68,[63487, 6091, 823, 11, 47, 73, 8191]⟩
def cl27 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part27 : Market.Rebate.Parts := eval% proposeParts ck27 cl27
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed27 : Market.Rebate.Checked pool (cache cl27) part27 := verifyParts _ _
theorem done27 : Dead ck27.N ck27.t ck27.O := stitch ck27 cl27 part27 nilClosed passed27
def ck28 : Key := ⟨5828,44,[5827, 823, 11, 73, 1523]⟩
def cl28 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part28 : Market.Rebate.Parts := eval% proposeParts ck28 cl28
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed28 : Market.Rebate.Checked pool (cache cl28) part28 := verifyParts _ _
theorem done28 : Dead ck28.N ck28.t ck28.O := stitch ck28 cl28 part28 nilClosed passed28
def ck29 : Key := ⟨1524,42,[1523, 73, 47, 31, 11, 823]⟩
def cl29 : List Key := [ck24,ck25,ck26,ck27,ck28]
set_option maxRecDepth 131072 in
noncomputable def part29 : Market.Rebate.Parts := eval% proposeParts ck29 cl29
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed29 : Market.Rebate.Checked pool (cache cl29) part29 := verifyParts _ _
theorem done29 : Dead ck29.N ck29.t ck29.O := stitch ck29 cl29 part29 (pushClosed done24 (pushClosed done25 (pushClosed done26 (pushClosed done27 (pushClosed done28 nilClosed))))) passed29
def ck30 : Key := ⟨824,40,[823, 3, 11, 31, 47, 73, 127]⟩
def cl30 : List Key := [ck18,ck29]
set_option maxRecDepth 131072 in
noncomputable def part30 : Market.Rebate.Parts := eval% proposeParts ck30 cl30
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed30 : Market.Rebate.Checked pool (cache cl30) part30 := verifyParts _ _
theorem done30 : Dead ck30.N ck30.t ck30.O := stitch ck30 cl30 part30 (pushClosed done18 (pushClosed done29 nilClosed)) passed30
def ck31 : Key := ⟨8123384,153,[8123383, 4194271, 13183, 127, 73, 11, 16381, 786271, 1048573, 6152191]⟩
def cl31 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part31 : Market.Rebate.Parts := eval% proposeParts ck31 cl31
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed31 : Market.Rebate.Checked pool (cache cl31) part31 := verifyParts _ _
theorem done31 : Dead ck31.N ck31.t ck31.O := stitch ck31 cl31 part31 nilClosed passed31
def ck32 : Key := ⟨6152192,150,[6152191, 1048573, 786271, 16381, 11, 73, 127, 13183, 1015423, 4194271]⟩
def cl32 : List Key := [ck31]
set_option maxRecDepth 131072 in
noncomputable def part32 : Market.Rebate.Parts := eval% proposeParts ck32 cl32
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed32 : Market.Rebate.Checked pool (cache cl32) part32 := verifyParts _ _
theorem done32 : Dead ck32.N ck32.t ck32.O := stitch ck32 cl32 part32 (pushClosed done31 nilClosed) passed32
def ck33 : Key := ⟨1015424,131,[1015423, 524287, 13183, 127, 73, 11, 751, 16381, 131071, 786271]⟩
def cl33 : List Key := [ck32]
set_option maxRecDepth 131072 in
noncomputable def part33 : Market.Rebate.Parts := eval% proposeParts ck33 cl33
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed33 : Market.Rebate.Checked pool (cache cl33) part33 := verifyParts _ _
theorem done33 : Dead ck33.N ck33.t ck33.O := stitch ck33 cl33 part33 (pushClosed done32 nilClosed) passed33
def ck34 : Key := ⟨16382,81,[16381, 6143, 751, 11, 73, 127, 7933, 13183]⟩
def cl34 : List Key := [ck33]
set_option maxRecDepth 131072 in
noncomputable def part34 : Market.Rebate.Parts := eval% proposeParts ck34 cl34
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed34 : Market.Rebate.Checked pool (cache cl34) part34 := verifyParts _ _
theorem done34 : Dead ck34.N ck34.t ck34.O := stitch ck34 cl34 part34 (pushClosed done33 nilClosed) passed34
def ck35 : Key := ⟨1048448,128,[1048447, 131071, 52321, 9343, 11, 751, 6143, 63463, 524287]⟩
def cl35 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part35 : Market.Rebate.Parts := eval% proposeParts ck35 cl35
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed35 : Market.Rebate.Checked pool (cache cl35) part35 := verifyParts _ _
theorem done35 : Dead ck35.N ck35.t ck35.O := stitch ck35 cl35 part35 nilClosed passed35
def ck36 : Key := ⟨24572,82,[24571, 8191, 751, 103, 11, 127, 7933, 9343]⟩
def cl36 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part36 : Market.Rebate.Parts := eval% proposeParts ck36 cl36
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed36 : Market.Rebate.Checked pool (cache cl36) part36 := verifyParts _ _
theorem done36 : Dead ck36.N ck36.t ck36.O := stitch ck36 cl36 part36 nilClosed passed36
def ck37 : Key := ⟨16382,81,[16381, 6143, 751, 103, 11, 127, 7933, 9343]⟩
def cl37 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part37 : Market.Rebate.Parts := eval% proposeParts ck37 cl37
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed37 : Market.Rebate.Checked pool (cache cl37) part37 := verifyParts _ _
theorem done37 : Dead ck37.N ck37.t ck37.O := stitch ck37 cl37 part37 nilClosed passed37
def ck38 : Key := ⟨131072,104,[131071, 9343, 7933, 127, 11, 751, 6143, 8191, 13183]⟩
def cl38 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part38 : Market.Rebate.Parts := eval% proposeParts ck38 cl38
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed38 : Market.Rebate.Checked pool (cache cl38) part38 := verifyParts _ _
theorem done38 : Dead ck38.N ck38.t ck38.O := stitch ck38 cl38 part38 nilClosed passed38
def ck39 : Key := ⟨13184,87,[13183, 8191, 6143, 751, 11, 127, 7933, 9343]⟩
def cl39 : List Key := [ck38]
set_option maxRecDepth 131072 in
noncomputable def part39 : Market.Rebate.Parts := eval% proposeParts ck39 cl39
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed39 : Market.Rebate.Checked pool (cache cl39) part39 := verifyParts _ _
theorem done39 : Dead ck39.N ck39.t ck39.O := stitch ck39 cl39 part39 (pushClosed done38 nilClosed) passed39
def ck40 : Key := ⟨9344,80,[9343, 7933, 127, 11, 103, 751, 6143, 8191]⟩
def cl40 : List Key := [ck35,ck36,ck37,ck39]
set_option maxRecDepth 131072 in
noncomputable def part40 : Market.Rebate.Parts := eval% proposeParts ck40 cl40
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed40 : Market.Rebate.Checked pool (cache cl40) part40 := verifyParts _ _
theorem done40 : Dead ck40.N ck40.t ck40.O := stitch ck40 cl40 part40 (pushClosed done35 (pushClosed done36 (pushClosed done37 (pushClosed done39 nilClosed)))) passed40
def ck41 : Key := ⟨6144,59,[6143, 751, 103, 11, 73, 127, 3967]⟩
def cl41 : List Key := [ck34,ck40]
set_option maxRecDepth 131072 in
noncomputable def part41 : Market.Rebate.Parts := eval% proposeParts ck41 cl41
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed41 : Market.Rebate.Checked pool (cache cl41) part41 := verifyParts _ _
theorem done41 : Dead ck41.N ck41.t ck41.O := stitch ck41 cl41 part41 (pushClosed done34 (pushClosed done40 nilClosed)) passed41
def ck42 : Key := ⟨16764,74,[16763, 8191, 6007, 103, 7933, 9343]⟩
def cl42 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part42 : Market.Rebate.Parts := eval% proposeParts ck42 cl42
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed42 : Market.Rebate.Checked pool (cache cl42) part42 := verifyParts _ _
theorem done42 : Dead ck42.N ck42.t ck42.O := stitch ck42 cl42 part42 nilClosed passed42
def ck43 : Key := ⟨144168,93,[144167, 16381, 103, 11, 127, 7933, 9343, 131071]⟩
def cl43 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part43 : Market.Rebate.Parts := eval% proposeParts ck43 cl43
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed43 : Market.Rebate.Checked pool (cache cl43) part43 := verifyParts _ _
theorem done43 : Dead ck43.N ck43.t ck43.O := stitch ck43 cl43 part43 nilClosed passed43
def ck44 : Key := ⟨63464,76,[63463, 9343, 127, 11, 3, 103, 6007, 16381]⟩
def cl44 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part44 : Market.Rebate.Parts := eval% proposeParts ck44 cl44
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed44 : Market.Rebate.Checked pool (cache cl44) part44 := verifyParts _ _
theorem done44 : Dead ck44.N ck44.t ck44.O := stitch ck44 cl44 part44 nilClosed passed44
def ck45 : Key := ⟨16382,73,[16381, 6007, 103, 3, 11, 127, 7933, 9343]⟩
def cl45 : List Key := [ck43,ck44]
set_option maxRecDepth 131072 in
noncomputable def part45 : Market.Rebate.Parts := eval% proposeParts ck45 cl45
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed45 : Market.Rebate.Checked pool (cache cl45) part45 := verifyParts _ _
theorem done45 : Dead ck45.N ck45.t ck45.O := stitch ck45 cl45 part45 (pushClosed done43 (pushClosed done44 nilClosed)) passed45
def ck46 : Key := ⟨1015424,105,[1015423, 13183, 8191, 6007, 3, 11, 127, 9343, 524287]⟩
def cl46 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part46 : Market.Rebate.Parts := eval% proposeParts ck46 cl46
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed46 : Market.Rebate.Checked pool (cache cl46) part46 := verifyParts _ _
theorem done46 : Dead ck46.N ck46.t ck46.O := stitch ck46 cl46 part46 nilClosed passed46
def ck47 : Key := ⟨780288,109,[780287, 13183, 8191, 6007, 11, 7933, 9343, 524287]⟩
def cl47 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part47 : Market.Rebate.Parts := eval% proposeParts ck47 cl47
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed47 : Market.Rebate.Checked pool (cache cl47) part47 := verifyParts _ _
theorem done47 : Dead ck47.N ck47.t ck47.O := stitch ck47 cl47 part47 nilClosed passed47
def ck48 : Key := ⟨761568,103,[761567, 13183, 8191, 6007, 11, 127, 9343, 524287]⟩
def cl48 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part48 : Market.Rebate.Parts := eval% proposeParts ck48 cl48
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed48 : Market.Rebate.Checked pool (cache cl48) part48 := verifyParts _ _
theorem done48 : Dead ck48.N ck48.t ck48.O := stitch ck48 cl48 part48 nilClosed passed48
def ck49 : Key := ⟨524288,98,[524287, 9343, 7933, 127, 11, 3, 6007, 8191, 13183]⟩
def cl49 : List Key := [ck46,ck47,ck48]
set_option maxRecDepth 131072 in
noncomputable def part49 : Market.Rebate.Parts := eval% proposeParts ck49 cl49
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed49 : Market.Rebate.Checked pool (cache cl49) part49 := verifyParts _ _
theorem done49 : Dead ck49.N ck49.t ck49.O := stitch ck49 cl49 part49 (pushClosed done46 (pushClosed done47 (pushClosed done48 nilClosed))) passed49
def ck50 : Key := ⟨13184,79,[13183, 8191, 6007, 3, 11, 127, 7933, 9343]⟩
def cl50 : List Key := [ck49]
set_option maxRecDepth 131072 in
noncomputable def part50 : Market.Rebate.Parts := eval% proposeParts ck50 cl50
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed50 : Market.Rebate.Checked pool (cache cl50) part50 := verifyParts _ _
theorem done50 : Dead ck50.N ck50.t ck50.O := stitch ck50 cl50 part50 (pushClosed done49 nilClosed) passed50
def ck51 : Key := ⟨9344,72,[9343, 7933, 127, 11, 3, 103, 6007, 8191]⟩
def cl51 : List Key := [ck42,ck45,ck50]
set_option maxRecDepth 131072 in
noncomputable def part51 : Market.Rebate.Parts := eval% proposeParts ck51 cl51
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed51 : Market.Rebate.Checked pool (cache cl51) part51 := verifyParts _ _
theorem done51 : Dead ck51.N ck51.t ck51.O := stitch ck51 cl51 part51 (pushClosed done42 (pushClosed done45 (pushClosed done50 nilClosed))) passed51
def ck52 : Key := ⟨18542,74,[18541, 8191, 6007, 103, 7933, 8447]⟩
def cl52 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part52 : Market.Rebate.Parts := eval% proposeParts ck52 cl52
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed52 : Market.Rebate.Checked pool (cache cl52) part52 := verifyParts _ _
theorem done52 : Dead ck52.N ck52.t ck52.O := stitch ck52 cl52 part52 nilClosed passed52
def ck53 : Key := ⟨16382,74,[16381, 6007, 103, 73, 127, 7933, 8447]⟩
def cl53 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part53 : Market.Rebate.Parts := eval% proposeParts ck53 cl53
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed53 : Market.Rebate.Checked pool (cache cl53) part53 := verifyParts _ _
theorem done53 : Dead ck53.N ck53.t ck53.O := stitch ck53 cl53 part53 nilClosed passed53
def ck54 : Key := ⟨8448,73,[8447, 7933, 127, 73, 103, 6007, 8191]⟩
def cl54 : List Key := [ck52,ck53]
set_option maxRecDepth 131072 in
noncomputable def part54 : Market.Rebate.Parts := eval% proposeParts ck54 cl54
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed54 : Market.Rebate.Checked pool (cache cl54) part54 := verifyParts _ _
theorem done54 : Dead ck54.N ck54.t ck54.O := stitch ck54 cl54 part54 (pushClosed done52 (pushClosed done53 nilClosed)) passed54
def ck55 : Key := ⟨7934,52,[7933, 127, 73, 11, 3, 103, 6007]⟩
def cl55 : List Key := [ck51,ck54]
set_option maxRecDepth 131072 in
noncomputable def part55 : Market.Rebate.Parts := eval% proposeParts ck55 cl55
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed55 : Market.Rebate.Checked pool (cache cl55) part55 := verifyParts _ _
theorem done55 : Dead ck55.N ck55.t ck55.O := stitch ck55 cl55 part55 (pushClosed done51 (pushClosed done54 nilClosed)) passed55
def ck56 : Key := ⟨13184,82,[13183, 6143, 3967, 127, 73, 11, 6007, 8191]⟩
def cl56 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part56 : Market.Rebate.Parts := eval% proposeParts ck56 cl56
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed56 : Market.Rebate.Checked pool (cache cl56) part56 := verifyParts _ _
theorem done56 : Dead ck56.N ck56.t ck56.O := stitch ck56 cl56 part56 nilClosed passed56
def ck57 : Key := ⟨9344,82,[9343, 6143, 3967, 127, 11, 103, 6007, 8191]⟩
def cl57 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part57 : Market.Rebate.Parts := eval% proposeParts ck57 cl57
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed57 : Market.Rebate.Checked pool (cache cl57) part57 := verifyParts _ _
theorem done57 : Dead ck57.N ck57.t ck57.O := stitch ck57 cl57 part57 nilClosed passed57
def ck58 : Key := ⟨262112,109,[262111, 131071, 7933, 6007, 103, 11, 127, 6143, 149503]⟩
def cl58 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part58 : Market.Rebate.Parts := eval% proposeParts ck58 cl58
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed58 : Market.Rebate.Checked pool (cache cl58) part58 := verifyParts _ _
theorem done58 : Dead ck58.N ck58.t ck58.O := stitch ck58 cl58 part58 nilClosed passed58
def ck59 : Key := ⟨210944,115,[210943, 131071, 7933, 6007, 11, 127, 6143, 8191, 149503]⟩
def cl59 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part59 : Market.Rebate.Parts := eval% proposeParts ck59 cl59
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed59 : Market.Rebate.Checked pool (cache cl59) part59 := verifyParts _ _
theorem done59 : Dead ck59.N ck59.t ck59.O := stitch ck59 cl59 part59 nilClosed passed59
def ck60 : Key := ⟨524288,115,[524287, 74167, 7933, 6007, 103, 11, 6143, 8191, 131071]⟩
def cl60 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part60 : Market.Rebate.Parts := eval% proposeParts ck60 cl60
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed60 : Market.Rebate.Checked pool (cache cl60) part60 := verifyParts _ _
theorem done60 : Dead ck60.N ck60.t ck60.O := stitch ck60 cl60 part60 nilClosed passed60
def ck61 : Key := ⟨74168,79,[74167, 7933, 6007, 103, 11, 6143, 8191]⟩
def cl61 : List Key := [ck60]
set_option maxRecDepth 131072 in
noncomputable def part61 : Market.Rebate.Parts := eval% proposeParts ck61 cl61
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed61 : Market.Rebate.Checked pool (cache cl61) part61 := verifyParts _ _
theorem done61 : Dead ck61.N ck61.t ck61.O := stitch ck61 cl61 part61 (pushClosed done60 nilClosed) passed61
def ck62 : Key := ⟨210944,90,[210943, 8191, 6143, 127, 73, 11, 6007, 63463]⟩
def cl62 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part62 : Market.Rebate.Parts := eval% proposeParts ck62 cl62
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed62 : Market.Rebate.Checked pool (cache cl62) part62 := verifyParts _ _
theorem done62 : Dead ck62.N ck62.t ck62.O := stitch ck62 cl62 part62 nilClosed passed62
def ck63 : Key := ⟨149504,90,[149503, 8191, 6143, 127, 11, 103, 6007, 63463]⟩
def cl63 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part63 : Market.Rebate.Parts := eval% proposeParts ck63 cl63
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed63 : Market.Rebate.Checked pool (cache cl63) part63 := verifyParts _ _
theorem done63 : Dead ck63.N ck63.t ck63.O := stitch ck63 cl63 part63 nilClosed passed63
def ck64 : Key := ⟨131072,96,[131071, 8191, 6143, 127, 73, 11, 103, 6007, 63463]⟩
def cl64 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part64 : Market.Rebate.Parts := eval% proposeParts ck64 cl64
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed64 : Market.Rebate.Checked pool (cache cl64) part64 := verifyParts _ _
theorem done64 : Dead ck64.N ck64.t ck64.O := stitch ck64 cl64 part64 nilClosed passed64
def ck65 : Key := ⟨63464,79,[63463, 6007, 103, 11, 73, 127, 6143, 8191]⟩
def cl65 : List Key := [ck62,ck63,ck64]
set_option maxRecDepth 131072 in
noncomputable def part65 : Market.Rebate.Parts := eval% proposeParts ck65 cl65
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed65 : Market.Rebate.Checked pool (cache cl65) part65 := verifyParts _ _
theorem done65 : Dead ck65.N ck65.t ck65.O := stitch ck65 cl65 part65 (pushClosed done62 (pushClosed done63 (pushClosed done64 nilClosed))) passed65
def ck66 : Key := ⟨7934,63,[7933, 6007, 103, 11, 73, 127, 6143]⟩
def cl66 : List Key := [ck58,ck59,ck61,ck65]
set_option maxRecDepth 131072 in
noncomputable def part66 : Market.Rebate.Parts := eval% proposeParts ck66 cl66
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed66 : Market.Rebate.Checked pool (cache cl66) part66 := verifyParts _ _
theorem done66 : Dead ck66.N ck66.t ck66.O := stitch ck66 cl66 part66 (pushClosed done58 (pushClosed done59 (pushClosed done61 (pushClosed done65 nilClosed)))) passed66
def ck67 : Key := ⟨6144,62,[6143, 3967, 127, 73, 11, 103, 6007]⟩
def cl67 : List Key := [ck56,ck57,ck66]
set_option maxRecDepth 131072 in
noncomputable def part67 : Market.Rebate.Parts := eval% proposeParts ck67 cl67
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed67 : Market.Rebate.Checked pool (cache cl67) part67 := verifyParts _ _
theorem done67 : Dead ck67.N ck67.t ck67.O := stitch ck67 cl67 part67 (pushClosed done56 (pushClosed done57 (pushClosed done66 nilClosed))) passed67
def ck68 : Key := ⟨6008,51,[6007, 103, 3, 11, 73, 127, 3967]⟩
def cl68 : List Key := [ck55,ck67]
set_option maxRecDepth 131072 in
noncomputable def part68 : Market.Rebate.Parts := eval% proposeParts ck68 cl68
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed68 : Market.Rebate.Checked pool (cache cl68) part68 := verifyParts _ _
theorem done68 : Dead ck68.N ck68.t ck68.O := stitch ck68 cl68 part68 (pushClosed done55 (pushClosed done67 nilClosed)) passed68
def ck69 : Key := ⟨4818,49,[4817, 751, 103, 127, 3967]⟩
def cl69 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part69 : Market.Rebate.Parts := eval% proposeParts ck69 cl69
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed69 : Market.Rebate.Checked pool (cache cl69) part69 := verifyParts _ _
theorem done69 : Dead ck69.N ck69.t ck69.O := stitch ck69 cl69 part69 nilClosed passed69
def ck70 : Key := ⟨3968,48,[3967, 127, 73, 11, 3, 103, 751]⟩
def cl70 : List Key := [ck41,ck68,ck69]
set_option maxRecDepth 131072 in
noncomputable def part70 : Market.Rebate.Parts := eval% proposeParts ck70 cl70
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed70 : Market.Rebate.Checked pool (cache cl70) part70 := verifyParts _ _
theorem done70 : Dead ck70.N ck70.t ck70.O := stitch ck70 cl70 part70 (pushClosed done41 (pushClosed done68 (pushClosed done69 nilClosed))) passed70
def ck71 : Key := ⟨8444,62,[8443, 127, 73, 31, 103, 751, 8191]⟩
def cl71 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part71 : Market.Rebate.Parts := eval% proposeParts ck71 cl71
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed71 : Market.Rebate.Checked pool (cache cl71) part71 := verifyParts _ _
theorem done71 : Dead ck71.N ck71.t ck71.O := stitch ck71 cl71 part71 nilClosed passed71
def ck72 : Key := ⟨13184,70,[13183, 6007, 31, 73, 127, 2111, 8191]⟩
def cl72 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part72 : Market.Rebate.Parts := eval% proposeParts ck72 cl72
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed72 : Market.Rebate.Checked pool (cache cl72) part72 := verifyParts _ _
theorem done72 : Dead ck72.N ck72.t ck72.O := stitch ck72 cl72 part72 nilClosed passed72
def ck73 : Key := ⟨6008,50,[6007, 103, 31, 73, 127, 2111]⟩
def cl73 : List Key := [ck72]
set_option maxRecDepth 131072 in
noncomputable def part73 : Market.Rebate.Parts := eval% proposeParts ck73 cl73
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed73 : Market.Rebate.Checked pool (cache cl73) part73 := verifyParts _ _
theorem done73 : Dead ck73.N ck73.t ck73.O := stitch ck73 cl73 part73 (pushClosed done72 nilClosed) passed73
def ck74 : Key := ⟨8192,67,[8191, 2111, 127, 73, 103, 751, 3967]⟩
def cl74 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part74 : Market.Rebate.Parts := eval% proposeParts ck74 cl74
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed74 : Market.Rebate.Checked pool (cache cl74) part74 := verifyParts _ _
theorem done74 : Dead ck74.N ck74.t ck74.O := stitch ck74 cl74 part74 nilClosed passed74
def ck75 : Key := ⟨3968,54,[3967, 751, 103, 73, 127, 2111]⟩
def cl75 : List Key := [ck74]
set_option maxRecDepth 131072 in
noncomputable def part75 : Market.Rebate.Parts := eval% proposeParts ck75 cl75
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed75 : Market.Rebate.Checked pool (cache cl75) part75 := verifyParts _ _
theorem done75 : Dead ck75.N ck75.t ck75.O := stitch ck75 cl75 part75 (pushClosed done74 nilClosed) passed75
def ck76 : Key := ⟨2112,47,[2111, 127, 73, 31, 103, 751]⟩
def cl76 : List Key := [ck71,ck73,ck75]
set_option maxRecDepth 131072 in
noncomputable def part76 : Market.Rebate.Parts := eval% proposeParts ck76 cl76
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed76 : Market.Rebate.Checked pool (cache cl76) part76 := verifyParts _ _
theorem done76 : Dead ck76.N ck76.t ck76.O := stitch ck76 cl76 part76 (pushClosed done71 (pushClosed done73 (pushClosed done75 nilClosed))) passed76
def ck77 : Key := ⟨2144384,113,[2144383, 253951, 16381, 73, 103, 751, 131071, 524287]⟩
def cl77 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part77 : Market.Rebate.Parts := eval% proposeParts ck77 cl77
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed77 : Market.Rebate.Checked pool (cache cl77) part77 := verifyParts _ _
theorem done77 : Dead ck77.N ck77.t ck77.O := stitch ck77 cl77 part77 nilClosed passed77
def ck78 : Key := ⟨507902,88,[507901, 131071, 751, 103, 11, 73, 1523, 16381]⟩
def cl78 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part78 : Market.Rebate.Parts := eval% proposeParts ck78 cl78
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed78 : Market.Rebate.Checked pool (cache cl78) part78 := verifyParts _ _
theorem done78 : Dead ck78.N ck78.t ck78.O := stitch ck78 cl78 part78 nilClosed passed78
def ck79 : Key := ⟨253952,87,[253951, 16381, 1523, 73, 11, 103, 751, 131071]⟩
def cl79 : List Key := [ck77,ck78]
set_option maxRecDepth 131072 in
noncomputable def part79 : Market.Rebate.Parts := eval% proposeParts ck79 cl79
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed79 : Market.Rebate.Checked pool (cache cl79) part79 := verifyParts _ _
theorem done79 : Dead ck79.N ck79.t ck79.O := stitch ck79 cl79 part79 (pushClosed done77 (pushClosed done78 nilClosed)) passed79
def ck80 : Key := ⟨240608,79,[240607, 16381, 1523, 31, 11, 751, 131071]⟩
def cl80 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part80 : Market.Rebate.Parts := eval% proposeParts ck80 cl80
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed80 : Market.Rebate.Checked pool (cache cl80) part80 := verifyParts _ _
theorem done80 : Dead ck80.N ck80.t ck80.O := stitch ck80 cl80 part80 nilClosed passed80
def ck81 : Key := ⟨131072,74,[131071, 751, 103, 11, 31, 73, 1523, 16381]⟩
def cl81 : List Key := [ck79,ck80]
set_option maxRecDepth 131072 in
noncomputable def part81 : Market.Rebate.Parts := eval% proposeParts ck81 cl81
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed81 : Market.Rebate.Checked pool (cache cl81) part81 := verifyParts _ _
theorem done81 : Dead ck81.N ck81.t ck81.O := stitch ck81 cl81 part81 (pushClosed done79 (pushClosed done80 nilClosed)) passed81
def ck82 : Key := ⟨8192,56,[8191, 751, 103, 11, 31, 73, 1523]⟩
def cl82 : List Key := [ck81]
set_option maxRecDepth 131072 in
noncomputable def part82 : Market.Rebate.Parts := eval% proposeParts ck82 cl82
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed82 : Market.Rebate.Checked pool (cache cl82) part82 := verifyParts _ _
theorem done82 : Dead ck82.N ck82.t ck82.O := stitch ck82 cl82 part82 (pushClosed done81 nilClosed) passed82
def ck83 : Key := ⟨6092,45,[6091, 751, 103, 11, 31, 73]⟩
def cl83 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part83 : Market.Rebate.Parts := eval% proposeParts ck83 cl83
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed83 : Market.Rebate.Checked pool (cache cl83) part83 := verifyParts _ _
theorem done83 : Dead ck83.N ck83.t ck83.O := stitch ck83 cl83 part83 nilClosed passed83
def ck84 : Key := ⟨6008,48,[6007, 103, 11, 73, 127, 1487]⟩
def cl84 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part84 : Market.Rebate.Parts := eval% proposeParts ck84 cl84
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed84 : Market.Rebate.Checked pool (cache cl84) part84 := verifyParts _ _
theorem done84 : Dead ck84.N ck84.t ck84.O := stitch ck84 cl84 part84 nilClosed passed84
def ck85 : Key := ⟨1488,45,[1487, 127, 73, 11, 103, 751]⟩
def cl85 : List Key := [ck84]
set_option maxRecDepth 131072 in
noncomputable def part85 : Market.Rebate.Parts := eval% proposeParts ck85 cl85
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed85 : Market.Rebate.Checked pool (cache cl85) part85 := verifyParts _ _
theorem done85 : Dead ck85.N ck85.t ck85.O := stitch ck85 cl85 part85 (pushClosed done84 nilClosed) passed85
def ck86 : Key := ⟨752,41,[751, 103, 3, 11, 31, 73, 127]⟩
def cl86 : List Key := [ck70,ck76,ck82,ck83,ck85]
set_option maxRecDepth 131072 in
noncomputable def part86 : Market.Rebate.Parts := eval% proposeParts ck86 cl86
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed86 : Market.Rebate.Checked pool (cache cl86) part86 := verifyParts _ _
theorem done86 : Dead ck86.N ck86.t ck86.O := stitch ck86 cl86 part86 (pushClosed done70 (pushClosed done76 (pushClosed done82 (pushClosed done83 (pushClosed done85 nilClosed))))) passed86
def ck87 : Key := ⟨524288,96,[524287, 18541, 7933, 617, 11, 47, 8191, 131071]⟩
def cl87 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part87 : Market.Rebate.Parts := eval% proposeParts ck87 cl87
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed87 : Market.Rebate.Checked pool (cache cl87) part87 := verifyParts _ _
theorem done87 : Dead ck87.N ck87.t ck87.O := stitch ck87 cl87 part87 nilClosed passed87
def ck88 : Key := ⟨131072,77,[131071, 8191, 47, 11, 617, 7933, 18541]⟩
def cl88 : List Key := [ck87]
set_option maxRecDepth 131072 in
noncomputable def part88 : Market.Rebate.Parts := eval% proposeParts ck88 cl88
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed88 : Market.Rebate.Checked pool (cache cl88) part88 := verifyParts _ _
theorem done88 : Dead ck88.N ck88.t ck88.O := stitch ck88 cl88 part88 (pushClosed done87 nilClosed) passed88
def ck89 : Key := ⟨16382,60,[16381, 7933, 617, 11, 47, 73, 127]⟩
def cl89 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part89 : Market.Rebate.Parts := eval% proposeParts ck89 cl89
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed89 : Market.Rebate.Checked pool (cache cl89) part89 := verifyParts _ _
theorem done89 : Dead ck89.N ck89.t ck89.O := stitch ck89 cl89 part89 nilClosed passed89
def ck90 : Key := ⟨7934,46,[7933, 617, 11, 47, 73, 127]⟩
def cl90 : List Key := [ck88,ck89]
set_option maxRecDepth 131072 in
noncomputable def part90 : Market.Rebate.Parts := eval% proposeParts ck90 cl90
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed90 : Market.Rebate.Checked pool (cache cl90) part90 := verifyParts _ _
theorem done90 : Dead ck90.N ck90.t ck90.O := stitch ck90 cl90 part90 (pushClosed done88 (pushClosed done89 nilClosed)) passed90
def ck91 : Key := ⟨8192,53,[8191, 11, 31, 47, 73, 127, 2467]⟩
def cl91 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part91 : Market.Rebate.Parts := eval% proposeParts ck91 cl91
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed91 : Market.Rebate.Checked pool (cache cl91) part91 := verifyParts _ _
theorem done91 : Dead ck91.N ck91.t ck91.O := stitch ck91 cl91 part91 nilClosed passed91
def ck92 : Key := ⟨618,38,[617, 11, 31, 47, 73, 127]⟩
def cl92 : List Key := [ck90,ck91]
set_option maxRecDepth 131072 in
noncomputable def part92 : Market.Rebate.Parts := eval% proposeParts ck92 cl92
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed92 : Market.Rebate.Checked pool (cache cl92) part92 := verifyParts _ _
theorem done92 : Dead ck92.N ck92.t ck92.O := stitch ck92 cl92 part92 (pushClosed done90 (pushClosed done91 nilClosed)) passed92
def ck93 : Key := ⟨13184,63,[13183, 8191, 127, 73, 31, 11, 9007]⟩
def cl93 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part93 : Market.Rebate.Parts := eval% proposeParts ck93 cl93
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed93 : Market.Rebate.Checked pool (cache cl93) part93 := verifyParts _ _
theorem done93 : Dead ck93.N ck93.t ck93.O := stitch ck93 cl93 part93 nilClosed passed93
def ck94 : Key := ⟨131072,81,[131071, 9343, 8191, 127, 31, 11, 103, 18013]⟩
def cl94 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part94 : Market.Rebate.Parts := eval% proposeParts ck94 cl94
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed94 : Market.Rebate.Checked pool (cache cl94) part94 := verifyParts _ _
theorem done94 : Dead ck94.N ck94.t ck94.O := stitch ck94 cl94 part94 nilClosed passed94
def ck95 : Key := ⟨18014,64,[18013, 103, 11, 31, 127, 8191, 9343]⟩
def cl95 : List Key := [ck94]
set_option maxRecDepth 131072 in
noncomputable def part95 : Market.Rebate.Parts := eval% proposeParts ck95 cl95
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed95 : Market.Rebate.Checked pool (cache cl95) part95 := verifyParts _ _
theorem done95 : Dead ck95.N ck95.t ck95.O := stitch ck95 cl95 part95 (pushClosed done94 nilClosed) passed95
def ck96 : Key := ⟨9344,63,[9343, 8191, 127, 31, 11, 103, 9007]⟩
def cl96 : List Key := [ck95]
set_option maxRecDepth 131072 in
noncomputable def part96 : Market.Rebate.Parts := eval% proposeParts ck96 cl96
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed96 : Market.Rebate.Checked pool (cache cl96) part96 := verifyParts _ _
theorem done96 : Dead ck96.N ck96.t ck96.O := stitch ck96 cl96 part96 (pushClosed done95 nilClosed) passed96
def ck97 : Key := ⟨7874,40,[7873, 73, 11, 103, 563]⟩
def cl97 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part97 : Market.Rebate.Parts := eval% proposeParts ck97 cl97
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed97 : Market.Rebate.Checked pool (cache cl97) part97 := verifyParts _ _
theorem done97 : Dead ck97.N ck97.t ck97.O := stitch ck97 cl97 part97 nilClosed passed97
def ck98 : Key := ⟨7934,47,[7933, 563, 103, 11, 73, 127]⟩
def cl98 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part98 : Market.Rebate.Parts := eval% proposeParts ck98 cl98
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed98 : Market.Rebate.Checked pool (cache cl98) part98 := verifyParts _ _
theorem done98 : Dead ck98.N ck98.t ck98.O := stitch ck98 cl98 part98 nilClosed passed98
def ck99 : Key := ⟨3968,46,[3967, 127, 73, 11, 103, 563]⟩
def cl99 : List Key := [ck98]
set_option maxRecDepth 131072 in
noncomputable def part99 : Market.Rebate.Parts := eval% proposeParts ck99 cl99
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed99 : Market.Rebate.Checked pool (cache cl99) part99 := verifyParts _ _
theorem done99 : Dead ck99.N ck99.t ck99.O := stitch ck99 cl99 part99 (pushClosed done98 nilClosed) passed99
def ck100 : Key := ⟨564,39,[563, 103, 11, 31, 73, 127]⟩
def cl100 : List Key := [ck93,ck96,ck97,ck99]
set_option maxRecDepth 131072 in
noncomputable def part100 : Market.Rebate.Parts := eval% proposeParts ck100 cl100
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed100 : Market.Rebate.Checked pool (cache cl100) part100 := verifyParts _ _
theorem done100 : Dead ck100.N ck100.t ck100.O := stitch ck100 cl100 part100 (pushClosed done93 (pushClosed done96 (pushClosed done97 (pushClosed done99 nilClosed)))) passed100
def ck101 : Key := ⟨128,37,[127, 73, 47, 31, 11, 3, 103]⟩
def cl101 : List Key := [ck9,ck16,ck30,ck86,ck92,ck100]
set_option maxRecDepth 131072 in
noncomputable def part101 : Market.Rebate.Parts := eval% proposeParts ck101 cl101
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed101 : Market.Rebate.Checked pool (cache cl101) part101 := verifyParts _ _
theorem done101 : Dead ck101.N ck101.t ck101.O := stitch ck101 cl101 part101 (pushClosed done9 (pushClosed done16 (pushClosed done30 (pushClosed done86 (pushClosed done92 (pushClosed done100 nilClosed)))))) passed101
def ck102 : Key := ⟨104,30,[103, 3, 11, 31, 47, 73]⟩
def cl102 : List Key := [ck7,ck101]
set_option maxRecDepth 131072 in
noncomputable def part102 : Market.Rebate.Parts := eval% proposeParts ck102 cl102
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed102 : Market.Rebate.Checked pool (cache cl102) part102 := verifyParts _ _
theorem done102 : Dead ck102.N ck102.t ck102.O := stitch ck102 cl102 part102 (pushClosed done7 (pushClosed done101 nilClosed)) passed102
def ck103 : Key := ⟨262112,98,[262111, 37591, 12241, 571, 751, 15583, 131071]⟩
def cl103 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part103 : Market.Rebate.Parts := eval% proposeParts ck103 cl103
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed103 : Market.Rebate.Checked pool (cache cl103) part103 := verifyParts _ _
theorem done103 : Dead ck103.N ck103.t ck103.O := stitch ck103 cl103 part103 nilClosed passed103
def ck104 : Key := ⟨97928,79,[97927, 15583, 8191, 751, 571, 37591]⟩
def cl104 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part104 : Market.Rebate.Parts := eval% proposeParts ck104 cl104
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed104 : Market.Rebate.Checked pool (cache cl104) part104 := verifyParts _ _
theorem done104 : Dead ck104.N ck104.t ck104.O := stitch ck104 cl104 part104 nilClosed passed104
def ck105 : Key := ⟨75182,77,[75181, 15583, 8191, 751, 571, 12241]⟩
def cl105 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part105 : Market.Rebate.Parts := eval% proposeParts ck105 cl105
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed105 : Market.Rebate.Checked pool (cache cl105) part105 := verifyParts _ _
theorem done105 : Dead ck105.N ck105.t ck105.O := stitch ck105 cl105 part105 nilClosed passed105
def ck106 : Key := ⟨15584,73,[15583, 8191, 751, 127, 37, 571, 12241]⟩
def cl106 : List Key := [ck103,ck104,ck105]
set_option maxRecDepth 131072 in
noncomputable def part106 : Market.Rebate.Parts := eval% proposeParts ck106 cl106
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed106 : Market.Rebate.Checked pool (cache cl106) part106 := verifyParts _ _
theorem done106 : Dead ck106.N ck106.t ck106.O := stitch ck106 cl106 part106 (pushClosed done103 (pushClosed done104 (pushClosed done105 nilClosed))) passed106
def ck107 : Key := ⟨9398,68,[9397, 6121, 571, 487, 751, 8191]⟩
def cl107 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part107 : Market.Rebate.Parts := eval% proposeParts ck107 cl107
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed107 : Market.Rebate.Checked pool (cache cl107) part107 := verifyParts _ _
theorem done107 : Dead ck107.N ck107.t ck107.O := stitch ck107 cl107 part107 nilClosed passed107
def ck108 : Key := ⟨6008,56,[6007, 571, 37, 127, 487, 3061]⟩
def cl108 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part108 : Market.Rebate.Parts := eval% proposeParts ck108 cl108
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed108 : Market.Rebate.Checked pool (cache cl108) part108 := verifyParts _ _
theorem done108 : Dead ck108.N ck108.t ck108.O := stitch ck108 cl108 part108 nilClosed passed108
def ck109 : Key := ⟨3062,53,[3061, 751, 487, 127, 37, 571]⟩
def cl109 : List Key := [ck106,ck107,ck108]
set_option maxRecDepth 131072 in
noncomputable def part109 : Market.Rebate.Parts := eval% proposeParts ck109 cl109
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed109 : Market.Rebate.Checked pool (cache cl109) part109 := verifyParts _ _
theorem done109 : Dead ck109.N ck109.t ck109.O := stitch ck109 cl109 part109 (pushClosed done106 (pushClosed done107 (pushClosed done108 nilClosed))) passed109
def ck110 : Key := ⟨282,35,[281, 61, 37, 13, 11, 127]⟩
def cl110 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part110 : Market.Rebate.Parts := eval% proposeParts ck110 cl110
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed110 : Market.Rebate.Checked pool (cache cl110) part110 := verifyParts _ _
theorem done110 : Dead ck110.N ck110.t ck110.O := stitch ck110 cl110 part110 nilClosed passed110
def ck111 : Key := ⟨264,37,[263, 61, 47, 37, 13, 127]⟩
def cl111 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part111 : Market.Rebate.Parts := eval% proposeParts ck111 cl111
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed111 : Market.Rebate.Checked pool (cache cl111) part111 := verifyParts _ _
theorem done111 : Dead ck111.N ck111.t ck111.O := stitch ck111 cl111 part111 nilClosed passed111
def ck112 : Key := ⟨4202,48,[4201, 487, 127, 13, 37, 751]⟩
def cl112 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part112 : Market.Rebate.Parts := eval% proposeParts ck112 cl112
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed112 : Market.Rebate.Checked pool (cache cl112) part112 := verifyParts _ _
theorem done112 : Dead ck112.N ck112.t ck112.O := stitch ck112 cl112 part112 nilClosed passed112
def ck113 : Key := ⟨3302,48,[3301, 487, 11, 37, 191, 751]⟩
def cl113 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part113 : Market.Rebate.Parts := eval% proposeParts ck113 cl113
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed113 : Market.Rebate.Checked pool (cache cl113) part113 := verifyParts _ _
theorem done113 : Dead ck113.N ck113.t ck113.O := stitch ck113 cl113 part113 nilClosed passed113
def ck114 : Key := ⟨752,47,[751, 191, 37, 13, 11, 127, 487]⟩
def cl114 : List Key := [ck112,ck113]
set_option maxRecDepth 131072 in
noncomputable def part114 : Market.Rebate.Parts := eval% proposeParts ck114 cl114
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed114 : Market.Rebate.Checked pool (cache cl114) part114 := verifyParts _ _
theorem done114 : Dead ck114.N ck114.t ck114.O := stitch ck114 cl114 part114 (pushClosed done112 (pushClosed done113 nilClosed)) passed114
def ck115 : Key := ⟨27824,62,[27823, 571, 191, 127, 487, 8191]⟩
def cl115 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part115 : Market.Rebate.Parts := eval% proposeParts ck115 cl115
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed115 : Market.Rebate.Checked pool (cache cl115) part115 := verifyParts _ _
theorem done115 : Dead ck115.N ck115.t ck115.O := stitch ck115 cl115 part115 nilClosed passed115
def ck116 : Key := ⟨572,45,[571, 191, 47, 37, 127, 487]⟩
def cl116 : List Key := [ck115]
set_option maxRecDepth 131072 in
noncomputable def part116 : Market.Rebate.Parts := eval% proposeParts ck116 cl116
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed116 : Market.Rebate.Checked pool (cache cl116) part116 := verifyParts _ _
theorem done116 : Dead ck116.N ck116.t ck116.O := stitch ck116 cl116 part116 (pushClosed done115 nilClosed) passed116
def ck117 : Key := ⟨488,43,[487, 127, 11, 13, 37, 47, 191]⟩
def cl117 : List Key := [ck114,ck116]
set_option maxRecDepth 131072 in
noncomputable def part117 : Market.Rebate.Parts := eval% proposeParts ck117 cl117
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed117 : Market.Rebate.Checked pool (cache cl117) part117 := verifyParts _ _
theorem done117 : Dead ck117.N ck117.t ck117.O := stitch ck117 cl117 part117 (pushClosed done114 (pushClosed done116 nilClosed)) passed117
def ck118 : Key := ⟨192,40,[191, 61, 47, 37, 13, 11, 127]⟩
def cl118 : List Key := [ck117]
set_option maxRecDepth 131072 in
noncomputable def part118 : Market.Rebate.Parts := eval% proposeParts ck118 cl118
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed118 : Market.Rebate.Checked pool (cache cl118) part118 := verifyParts _ _
theorem done118 : Dead ck118.N ck118.t ck118.O := stitch ck118 cl118 part118 (pushClosed done117 nilClosed) passed118
def ck119 : Key := ⟨91622,61,[91621, 8191, 131, 127, 61561]⟩
def cl119 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part119 : Market.Rebate.Parts := eval% proposeParts ck119 cl119
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed119 : Market.Rebate.Checked pool (cache cl119) part119 := verifyParts _ _
theorem done119 : Dead ck119.N ck119.t ck119.O := stitch ck119 cl119 part119 nilClosed passed119
def ck120 : Key := ⟨31964,61,[31963, 751, 127, 8191, 30781]⟩
def cl120 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part120 : Market.Rebate.Parts := eval% proposeParts ck120 cl120
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed120 : Market.Rebate.Checked pool (cache cl120) part120 := verifyParts _ _
theorem done120 : Dead ck120.N ck120.t ck120.O := stitch ck120 cl120 part120 nilClosed passed120
def ck121 : Key := ⟨31232,68,[31231, 751, 127, 131, 8191, 30781]⟩
def cl121 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part121 : Market.Rebate.Parts := eval% proposeParts ck121 cl121
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed121 : Market.Rebate.Checked pool (cache cl121) part121 := verifyParts _ _
theorem done121 : Dead ck121.N ck121.t ck121.O := stitch ck121 cl121 part121 nilClosed passed121
def ck122 : Key := ⟨30782,59,[30781, 8191, 131, 61, 127, 751]⟩
def cl122 : List Key := [ck119,ck120,ck121]
set_option maxRecDepth 131072 in
noncomputable def part122 : Market.Rebate.Parts := eval% proposeParts ck122 cl122
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed122 : Market.Rebate.Checked pool (cache cl122) part122 := verifyParts _ _
theorem done122 : Dead ck122.N ck122.t ck122.O := stitch ck122 cl122 part122 (pushClosed done119 (pushClosed done120 (pushClosed done121 nilClosed))) passed122
def ck123 : Key := ⟨15392,58,[15391, 751, 127, 61, 131, 8191]⟩
def cl123 : List Key := [ck122]
set_option maxRecDepth 131072 in
noncomputable def part123 : Market.Rebate.Parts := eval% proposeParts ck123 cl123
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed123 : Market.Rebate.Checked pool (cache cl123) part123 := verifyParts _ _
theorem done123 : Dead ck123.N ck123.t ck123.O := stitch ck123 cl123 part123 (pushClosed done122 nilClosed) passed123
def ck124 : Key := ⟨9398,54,[9397, 751, 13, 61, 131, 8191]⟩
def cl124 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part124 : Market.Rebate.Parts := eval% proposeParts ck124 cl124
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed124 : Market.Rebate.Checked pool (cache cl124) part124 := verifyParts _ _
theorem done124 : Dead ck124.N ck124.t ck124.O := stitch ck124 cl124 part124 nilClosed passed124
def ck125 : Key := ⟨132,36,[131, 61, 47, 37, 13, 127]⟩
def cl125 : List Key := [ck123,ck124]
set_option maxRecDepth 131072 in
noncomputable def part125 : Market.Rebate.Parts := eval% proposeParts ck125 cl125
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed125 : Market.Rebate.Checked pool (cache cl125) part125 := verifyParts _ _
theorem done125 : Dead ck125.N ck125.t ck125.O := stitch ck125 cl125 part125 (pushClosed done123 (pushClosed done124 nilClosed)) passed125
def ck126 : Key := ⟨16382,67,[16381, 12241, 11, 37, 47, 823, 15583]⟩
def cl126 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part126 : Market.Rebate.Parts := eval% proposeParts ck126 cl126
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed126 : Market.Rebate.Checked pool (cache cl126) part126 := verifyParts _ _
theorem done126 : Dead ck126.N ck126.t ck126.O := stitch ck126 cl126 part126 nilClosed passed126
def ck127 : Key := ⟨36038,63,[36037, 8191, 751, 11, 103, 12241]⟩
def cl127 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part127 : Market.Rebate.Parts := eval% proposeParts ck127 cl127
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed127 : Market.Rebate.Checked pool (cache cl127) part127 := verifyParts _ _
theorem done127 : Dead ck127.N ck127.t ck127.O := stitch ck127 cl127 part127 nilClosed passed127
def ck128 : Key := ⟨7622,49,[7621, 751, 11, 487, 6121]⟩
def cl128 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part128 : Market.Rebate.Parts := eval% proposeParts ck128 cl128
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed128 : Market.Rebate.Checked pool (cache cl128) part128 := verifyParts _ _
theorem done128 : Dead ck128.N ck128.t ck128.O := stitch ck128 cl128 part128 nilClosed passed128
def ck129 : Key := ⟨6122,48,[6121, 487, 103, 11, 37, 751]⟩
def cl129 : List Key := [ck127,ck128]
set_option maxRecDepth 131072 in
noncomputable def part129 : Market.Rebate.Parts := eval% proposeParts ck129 cl129
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed129 : Market.Rebate.Checked pool (cache cl129) part129 := verifyParts _ _
theorem done129 : Dead ck129.N ck129.t ck129.O := stitch ck129 cl129 part129 (pushClosed done127 (pushClosed done128 nilClosed)) passed129
def ck130 : Key := ⟨824,47,[823, 487, 11, 37, 383, 751]⟩
def cl130 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part130 : Market.Rebate.Parts := eval% proposeParts ck130 cl130
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed130 : Market.Rebate.Checked pool (cache cl130) part130 := verifyParts _ _
theorem done130 : Dead ck130.N ck130.t ck130.O := stitch ck130 cl130 part130 nilClosed passed130
def ck131 : Key := ⟨752,44,[751, 383, 37, 11, 103, 487]⟩
def cl131 : List Key := [ck129,ck130]
set_option maxRecDepth 131072 in
noncomputable def part131 : Market.Rebate.Parts := eval% proposeParts ck131 cl131
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed131 : Market.Rebate.Checked pool (cache cl131) part131 := verifyParts _ _
theorem done131 : Dead ck131.N ck131.t ck131.O := stitch ck131 cl131 part131 (pushClosed done129 (pushClosed done130 nilClosed)) passed131
def ck132 : Key := ⟨488,40,[487, 103, 11, 37, 47, 383]⟩
def cl132 : List Key := [ck126,ck131]
set_option maxRecDepth 131072 in
noncomputable def part132 : Market.Rebate.Parts := eval% proposeParts ck132 cl132
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed132 : Market.Rebate.Checked pool (cache cl132) part132 := verifyParts _ _
theorem done132 : Dead ck132.N ck132.t ck132.O := stitch ck132 cl132 part132 (pushClosed done126 (pushClosed done131 nilClosed)) passed132
def ck133 : Key := ⟨264,33,[263, 61, 47, 37, 103]⟩
def cl133 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part133 : Market.Rebate.Parts := eval% proposeParts ck133 cl133
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed133 : Market.Rebate.Checked pool (cache cl133) part133 := verifyParts _ _
theorem done133 : Dead ck133.N ck133.t ck133.O := stitch ck133 cl133 part133 nilClosed passed133
def ck134 : Key := ⟨210944,89,[210943, 8191, 1951, 191, 37, 11, 6007, 131071]⟩
def cl134 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part134 : Market.Rebate.Parts := eval% proposeParts ck134 cl134
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed134 : Market.Rebate.Checked pool (cache cl134) part134 := verifyParts _ _
theorem done134 : Dead ck134.N ck134.t ck134.O := stitch ck134 cl134 part134 nilClosed passed134
def ck135 : Key := ⟨155474,79,[155473, 8191, 1951, 103, 6007, 131071]⟩
def cl135 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part135 : Market.Rebate.Parts := eval% proposeParts ck135 cl135
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed135 : Market.Rebate.Checked pool (cache cl135) part135 := verifyParts _ _
theorem done135 : Dead ck135.N ck135.t ck135.O := stitch ck135 cl135 part135 nilClosed passed135
def ck136 : Key := ⟨131072,78,[131071, 6007, 103, 11, 37, 191, 1951, 8191]⟩
def cl136 : List Key := [ck134,ck135]
set_option maxRecDepth 131072 in
noncomputable def part136 : Market.Rebate.Parts := eval% proposeParts ck136 cl136
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed136 : Market.Rebate.Checked pool (cache cl136) part136 := verifyParts _ _
theorem done136 : Dead ck136.N ck136.t ck136.O := stitch ck136 cl136 part136 (pushClosed done134 (pushClosed done135 nilClosed)) passed136
def ck137 : Key := ⟨7622,49,[7621, 1951, 191, 11, 6007]⟩
def cl137 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part137 : Market.Rebate.Parts := eval% proposeParts ck137 cl137
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed137 : Market.Rebate.Checked pool (cache cl137) part137 := verifyParts _ _
theorem done137 : Dead ck137.N ck137.t ck137.O := stitch ck137 cl137 part137 nilClosed passed137
def ck138 : Key := ⟨1628,42,[1627, 191, 61, 103, 751]⟩
def cl138 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part138 : Market.Rebate.Parts := eval% proposeParts ck138 cl138
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed138 : Market.Rebate.Checked pool (cache cl138) part138 := verifyParts _ _
theorem done138 : Dead ck138.N ck138.t ck138.O := stitch ck138 cl138 part138 nilClosed passed138
def ck139 : Key := ⟨752,40,[751, 103, 11, 37, 61, 191]⟩
def cl139 : List Key := [ck136,ck137,ck138]
set_option maxRecDepth 131072 in
noncomputable def part139 : Market.Rebate.Parts := eval% proposeParts ck139 cl139
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed139 : Market.Rebate.Checked pool (cache cl139) part139 := verifyParts _ _
theorem done139 : Dead ck139.N ck139.t ck139.O := stitch ck139 cl139 part139 (pushClosed done136 (pushClosed done137 (pushClosed done138 nilClosed))) passed139
def ck140 : Key := ⟨192,36,[191, 61, 47, 37, 11, 103]⟩
def cl140 : List Key := [ck139]
set_option maxRecDepth 131072 in
noncomputable def part140 : Market.Rebate.Parts := eval% proposeParts ck140 cl140
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed140 : Market.Rebate.Checked pool (cache cl140) part140 := verifyParts _ _
theorem done140 : Dead ck140.N ck140.t ck140.O := stitch ck140 cl140 part140 (pushClosed done139 nilClosed) passed140
def ck141 : Key := ⟨104,30,[103, 3, 11, 37, 47, 61]⟩
def cl141 : List Key := [ck132,ck133,ck140]
set_option maxRecDepth 131072 in
noncomputable def part141 : Market.Rebate.Parts := eval% proposeParts ck141 cl141
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed141 : Market.Rebate.Checked pool (cache cl141) part141 := verifyParts _ _
theorem done141 : Dead ck141.N ck141.t ck141.O := stitch ck141 cl141 part141 (pushClosed done132 (pushClosed done133 (pushClosed done140 nilClosed))) passed141
def ck142 : Key := ⟨8192,58,[8191, 751, 73, 61, 571, 6143]⟩
def cl142 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part142 : Market.Rebate.Parts := eval% proposeParts ck142 cl142
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed142 : Market.Rebate.Checked pool (cache cl142) part142 := verifyParts _ _
theorem done142 : Dead ck142.N ck142.t ck142.O := stitch ck142 cl142 part142 nilClosed passed142
def ck143 : Key := ⟨4568,37,[4567, 61, 3, 73, 751]⟩
def cl143 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part143 : Market.Rebate.Parts := eval% proposeParts ck143 cl143
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed143 : Market.Rebate.Checked pool (cache cl143) part143 := verifyParts _ _
theorem done143 : Dead ck143.N ck143.t ck143.O := stitch ck143 cl143 part143 nilClosed passed143
def ck144 : Key := ⟨564,30,[563, 61, 13, 11, 73]⟩
def cl144 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part144 : Market.Rebate.Parts := eval% proposeParts ck144 cl144
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed144 : Market.Rebate.Checked pool (cache cl144) part144 := verifyParts _ _
theorem done144 : Dead ck144.N ck144.t ck144.O := stitch ck144 cl144 part144 nilClosed passed144
def ck145 : Key := ⟨6198,33,[6197, 487, 13, 73]⟩
def cl145 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part145 : Market.Rebate.Parts := eval% proposeParts ck145 cl145
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed145 : Market.Rebate.Checked pool (cache cl145) part145 := verifyParts _ _
theorem done145 : Dead ck145.N ck145.t ck145.O := stitch ck145 cl145 part145 nilClosed passed145
def ck146 : Key := ⟨6144,43,[6143, 487, 13, 73, 1033]⟩
def cl146 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part146 : Market.Rebate.Parts := eval% proposeParts ck146 cl146
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed146 : Market.Rebate.Checked pool (cache cl146) part146 := verifyParts _ _
theorem done146 : Dead ck146.N ck146.t ck146.O := stitch ck146 cl146 part146 nilClosed passed146
def ck147 : Key := ⟨5844,34,[5843, 13, 73, 1033]⟩
def cl147 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part147 : Market.Rebate.Parts := eval% proposeParts ck147 cl147
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed147 : Market.Rebate.Checked pool (cache cl147) part147 := verifyParts _ _
theorem done147 : Dead ck147.N ck147.t ck147.O := stitch ck147 cl147 part147 nilClosed passed147
def ck148 : Key := ⟨1034,32,[1033, 73, 3, 13, 487]⟩
def cl148 : List Key := [ck145,ck146,ck147]
set_option maxRecDepth 131072 in
noncomputable def part148 : Market.Rebate.Parts := eval% proposeParts ck148 cl148
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed148 : Market.Rebate.Checked pool (cache cl148) part148 := verifyParts _ _
theorem done148 : Dead ck148.N ck148.t ck148.O := stitch ck148 cl148 part148 (pushClosed done145 (pushClosed done146 (pushClosed done147 nilClosed))) passed148
def ck149 : Key := ⟨752,35,[751, 73, 3, 11, 13, 487]⟩
def cl149 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part149 : Market.Rebate.Parts := eval% proposeParts ck149 cl149
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed149 : Market.Rebate.Checked pool (cache cl149) part149 := verifyParts _ _
theorem done149 : Dead ck149.N ck149.t ck149.O := stitch ck149 cl149 part149 nilClosed passed149
def ck150 : Key := ⟨488,31,[487, 47, 13, 11, 3, 73]⟩
def cl150 : List Key := [ck148,ck149]
set_option maxRecDepth 131072 in
noncomputable def part150 : Market.Rebate.Parts := eval% proposeParts ck150 cl150
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed150 : Market.Rebate.Checked pool (cache cl150) part150 := verifyParts _ _
theorem done150 : Dead ck150.N ck150.t ck150.O := stitch ck150 cl150 part150 (pushClosed done148 (pushClosed done149 nilClosed)) passed150
def ck151 : Key := ⟨405782,81,[405781, 8191, 383, 47, 11, 9343, 131071]⟩
def cl151 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part151 : Market.Rebate.Parts := eval% proposeParts ck151 cl151
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed151 : Market.Rebate.Checked pool (cache cl151) part151 := verifyParts _ _
theorem done151 : Dead ck151.N ck151.t ck151.O := stitch ck151 cl151 part151 nilClosed passed151
def ck152 : Key := ⟨405782,86,[405781, 131071, 9343, 11, 47, 383, 262111]⟩
def cl152 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part152 : Market.Rebate.Parts := eval% proposeParts ck152 cl152
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed152 : Market.Rebate.Checked pool (cache cl152) part152 := verifyParts _ _
theorem done152 : Dead ck152.N ck152.t ck152.O := stitch ck152 cl152 part152 nilClosed passed152
def ck153 : Key := ⟨262112,85,[262111, 15607, 383, 47, 13, 11, 9343, 131071]⟩
def cl153 : List Key := [ck152]
set_option maxRecDepth 131072 in
noncomputable def part153 : Market.Rebate.Parts := eval% proposeParts ck153 cl153
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed153 : Market.Rebate.Checked pool (cache cl153) part153 := verifyParts _ _
theorem done153 : Dead ck153.N ck153.t ck153.O := stitch ck153 cl153 part153 (pushClosed done152 nilClosed) passed153
def ck154 : Key := ⟨98048,71,[98047, 9343, 11, 13, 47, 8191, 15607]⟩
def cl154 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part154 : Market.Rebate.Parts := eval% proposeParts ck154 cl154
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed154 : Market.Rebate.Checked pool (cache cl154) part154 := verifyParts _ _
theorem done154 : Dead ck154.N ck154.t ck154.O := stitch ck154 cl154 part154 nilClosed passed154
def ck155 : Key := ⟨15608,63,[15607, 8191, 383, 47, 13, 11, 9343]⟩
def cl155 : List Key := [ck151,ck153,ck154]
set_option maxRecDepth 131072 in
noncomputable def part155 : Market.Rebate.Parts := eval% proposeParts ck155 cl155
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed155 : Market.Rebate.Checked pool (cache cl155) part155 := verifyParts _ _
theorem done155 : Dead ck155.N ck155.t ck155.O := stitch ck155 cl155 part155 (pushClosed done151 (pushClosed done153 (pushClosed done154 nilClosed))) passed155
def ck156 : Key := ⟨9344,60,[9343, 1951, 11, 13, 47, 383, 8191]⟩
def cl156 : List Key := [ck155]
set_option maxRecDepth 131072 in
noncomputable def part156 : Market.Rebate.Parts := eval% proposeParts ck156 cl156
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed156 : Market.Rebate.Checked pool (cache cl156) part156 := verifyParts _ _
theorem done156 : Dead ck156.N ck156.t ck156.O := stitch ck156 cl156 part156 (pushClosed done155 nilClosed) passed156
def ck157 : Key := ⟨16382,60,[16381, 383, 47, 73, 1951, 9151]⟩
def cl157 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part157 : Market.Rebate.Parts := eval% proposeParts ck157 cl157
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed157 : Market.Rebate.Checked pool (cache cl157) part157 := verifyParts _ _
theorem done157 : Dead ck157.N ck157.t ck157.O := stitch ck157 cl157 part157 nilClosed passed157
def ck158 : Key := ⟨15608,62,[15607, 8191, 383, 47, 73, 9151]⟩
def cl158 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part158 : Market.Rebate.Parts := eval% proposeParts ck158 cl158
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed158 : Market.Rebate.Checked pool (cache cl158) part158 := verifyParts _ _
theorem done158 : Dead ck158.N ck158.t ck158.O := stitch ck158 cl158 part158 nilClosed passed158
def ck159 : Key := ⟨9152,59,[9151, 1951, 73, 47, 383, 8191]⟩
def cl159 : List Key := [ck157,ck158]
set_option maxRecDepth 131072 in
noncomputable def part159 : Market.Rebate.Parts := eval% proposeParts ck159 cl159
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed159 : Market.Rebate.Checked pool (cache cl159) part159 := verifyParts _ _
theorem done159 : Dead ck159.N ck159.t ck159.O := stitch ck159 cl159 part159 (pushClosed done157 (pushClosed done158 nilClosed)) passed159
def ck160 : Key := ⟨7592,43,[7591, 383, 47, 11, 1951]⟩
def cl160 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part160 : Market.Rebate.Parts := eval% proposeParts ck160 cl160
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed160 : Market.Rebate.Checked pool (cache cl160) part160 := verifyParts _ _
theorem done160 : Dead ck160.N ck160.t ck160.O := stitch ck160 cl160 part160 nilClosed passed160
def ck161 : Key := ⟨13724,57,[13723, 1663, 11, 61, 383, 8191]⟩
def cl161 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part161 : Market.Rebate.Parts := eval% proposeParts ck161 cl161
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed161 : Market.Rebate.Checked pool (cache cl161) part161 := verifyParts _ _
theorem done161 : Dead ck161.N ck161.t ck161.O := stitch ck161 cl161 part161 nilClosed passed161
def ck162 : Key := ⟨11468,57,[11467, 1663, 73, 11, 383, 8191]⟩
def cl162 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part162 : Market.Rebate.Parts := eval% proposeParts ck162 cl162
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed162 : Market.Rebate.Checked pool (cache cl162) part162 := verifyParts _ _
theorem done162 : Dead ck162.N ck162.t ck162.O := stitch ck162 cl162 part162 nilClosed passed162
def ck163 : Key := ⟨1664,42,[1663, 73, 11, 47, 61, 383]⟩
def cl163 : List Key := [ck161,ck162]
set_option maxRecDepth 131072 in
noncomputable def part163 : Market.Rebate.Parts := eval% proposeParts ck163 cl163
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed163 : Market.Rebate.Checked pool (cache cl163) part163 := verifyParts _ _
theorem done163 : Dead ck163.N ck163.t ck163.O := stitch ck163 cl163 part163 (pushClosed done161 (pushClosed done162 nilClosed)) passed163
def ck164 : Key := ⟨42944,56,[42943, 1531, 73, 13, 47, 8191]⟩
def cl164 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part164 : Market.Rebate.Parts := eval% proposeParts ck164 cl164
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed164 : Market.Rebate.Checked pool (cache cl164) part164 := verifyParts _ _
theorem done164 : Dead ck164.N ck164.t ck164.O := stitch ck164 cl164 part164 nilClosed passed164
def ck165 : Key := ⟨39104,56,[39103, 1531, 73, 11, 61, 8191]⟩
def cl165 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part165 : Market.Rebate.Parts := eval% proposeParts ck165 cl165
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed165 : Market.Rebate.Checked pool (cache cl165) part165 := verifyParts _ _
theorem done165 : Dead ck165.N ck165.t ck165.O := stitch ck165 cl165 part165 nilClosed passed165
def ck166 : Key := ⟨36608,58,[36607, 1531, 73, 47, 61, 8191]⟩
def cl166 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part166 : Market.Rebate.Parts := eval% proposeParts ck166 cl166
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed166 : Market.Rebate.Checked pool (cache cl166) part166 := verifyParts _ _
theorem done166 : Dead ck166.N ck166.t ck166.O := stitch ck166 cl166 part166 nilClosed passed166
def ck167 : Key := ⟨159224,79,[159223, 31231, 73, 11, 47, 8191, 131071]⟩
def cl167 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part167 : Market.Rebate.Parts := eval% proposeParts ck167 cl167
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed167 : Market.Rebate.Checked pool (cache cl167) part167 := verifyParts _ _
theorem done167 : Dead ck167.N ck167.t ck167.O := stitch ck167 cl167 part167 nilClosed passed167
def ck168 : Key := ⟨149504,87,[149503, 31231, 1531, 11, 13, 47, 8191, 131071]⟩
def cl168 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part168 : Market.Rebate.Parts := eval% proposeParts ck168 cl168
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed168 : Market.Rebate.Checked pool (cache cl168) part168 := verifyParts _ _
theorem done168 : Dead ck168.N ck168.t ck168.O := stitch ck168 cl168 part168 nilClosed passed168
def ck169 : Key := ⟨131072,76,[131071, 8191, 47, 13, 11, 73, 1531, 31231]⟩
def cl169 : List Key := [ck167,ck168]
set_option maxRecDepth 131072 in
noncomputable def part169 : Market.Rebate.Parts := eval% proposeParts ck169 cl169
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed169 : Market.Rebate.Checked pool (cache cl169) part169 := verifyParts _ _
theorem done169 : Dead ck169.N ck169.t ck169.O := stitch ck169 cl169 part169 (pushClosed done167 (pushClosed done168 nilClosed)) passed169
def ck170 : Key := ⟨31232,59,[31231, 1531, 73, 11, 13, 47, 8191]⟩
def cl170 : List Key := [ck169]
set_option maxRecDepth 131072 in
noncomputable def part170 : Market.Rebate.Parts := eval% proposeParts ck170 cl170
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed170 : Market.Rebate.Checked pool (cache cl170) part170 := verifyParts _ _
theorem done170 : Dead ck170.N ck170.t ck170.O := stitch ck170 cl170 part170 (pushClosed done169 nilClosed) passed170
def ck171 : Key := ⟨30368,55,[30367, 1531, 11, 47, 61, 8191]⟩
def cl171 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part171 : Market.Rebate.Parts := eval% proposeParts ck171 cl171
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed171 : Market.Rebate.Checked pool (cache cl171) part171 := verifyParts _ _
theorem done171 : Dead ck171.N ck171.t ck171.O := stitch ck171 cl171 part171 nilClosed passed171
def ck172 : Key := ⟨8192,50,[8191, 61, 47, 13, 11, 73, 1531]⟩
def cl172 : List Key := [ck164,ck165,ck166,ck170,ck171]
set_option maxRecDepth 131072 in
noncomputable def part172 : Market.Rebate.Parts := eval% proposeParts ck172 cl172
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed172 : Market.Rebate.Checked pool (cache cl172) part172 := verifyParts _ _
theorem done172 : Dead ck172.N ck172.t ck172.O := stitch ck172 cl172 part172 (pushClosed done164 (pushClosed done165 (pushClosed done166 (pushClosed done170 (pushClosed done171 nilClosed))))) passed172
def ck173 : Key := ⟨6344,40,[6343, 47, 11, 73, 1531]⟩
def cl173 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part173 : Market.Rebate.Parts := eval% proposeParts ck173 cl173
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed173 : Market.Rebate.Checked pool (cache cl173) part173 := verifyParts _ _
theorem done173 : Dead ck173.N ck173.t ck173.O := stitch ck173 cl173 part173 nilClosed passed173
def ck174 : Key := ⟨1532,37,[1531, 73, 11, 13, 47, 61]⟩
def cl174 : List Key := [ck172,ck173]
set_option maxRecDepth 131072 in
noncomputable def part174 : Market.Rebate.Parts := eval% proposeParts ck174 cl174
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed174 : Market.Rebate.Checked pool (cache cl174) part174 := verifyParts _ _
theorem done174 : Dead ck174.N ck174.t ck174.O := stitch ck174 cl174 part174 (pushClosed done172 (pushClosed done173 nilClosed)) passed174
def ck175 : Key := ⟨384,35,[383, 61, 47, 13, 11, 73]⟩
def cl175 : List Key := [ck156,ck159,ck160,ck163,ck174]
set_option maxRecDepth 131072 in
noncomputable def part175 : Market.Rebate.Parts := eval% proposeParts ck175 cl175
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed175 : Market.Rebate.Checked pool (cache cl175) part175 := verifyParts _ _
theorem done175 : Dead ck175.N ck175.t ck175.O := stitch ck175 cl175 part175 (pushClosed done156 (pushClosed done159 (pushClosed done160 (pushClosed done163 (pushClosed done174 nilClosed))))) passed175
def ck176 : Key := ⟨312,31,[311, 61, 47, 11, 73]⟩
def cl176 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part176 : Market.Rebate.Parts := eval% proposeParts ck176 cl176
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed176 : Market.Rebate.Checked pool (cache cl176) part176 := verifyParts _ _
theorem done176 : Dead ck176.N ck176.t ck176.O := stitch ck176 cl176 part176 nilClosed passed176
def ck177 : Key := ⟨74,28,[73, 3, 11, 13, 47, 61]⟩
def cl177 : List Key := [ck142,ck143,ck144,ck150,ck175,ck176]
set_option maxRecDepth 131072 in
noncomputable def part177 : Market.Rebate.Parts := eval% proposeParts ck177 cl177
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed177 : Market.Rebate.Checked pool (cache cl177) part177 := verifyParts _ _
theorem done177 : Dead ck177.N ck177.t ck177.O := stitch ck177 cl177 part177 (pushClosed done142 (pushClosed done143 (pushClosed done144 (pushClosed done150 (pushClosed done175 (pushClosed done176 nilClosed)))))) passed177
def ck178 : Key := ⟨62,27,[61, 47, 37, 13, 11, 3]⟩
def cl178 : List Key := [ck109,ck110,ck111,ck118,ck125,ck141,ck177]
set_option maxRecDepth 131072 in
noncomputable def part178 : Market.Rebate.Parts := eval% proposeParts ck178 cl178
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed178 : Market.Rebate.Checked pool (cache cl178) part178 := verifyParts _ _
theorem done178 : Dead ck178.N ck178.t ck178.O := stitch ck178 cl178 part178 (pushClosed done109 (pushClosed done110 (pushClosed done111 (pushClosed done118 (pushClosed done125 (pushClosed done141 (pushClosed done177 nilClosed))))))) passed178
def ck179 : Key := ⟨48,26,[3, 11, 13, 31, 37, 47]⟩
def cl179 : List Key := [ck5,ck102,ck178]
set_option maxRecDepth 131072 in
noncomputable def part179 : Market.Rebate.Parts := eval% proposeParts ck179 cl179
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed179 : Market.Rebate.Checked pool (cache cl179) part179 := verifyParts _ _
theorem done179 : Dead ck179.N ck179.t ck179.O := stitch ck179 cl179 part179 (pushClosed done5 (pushClosed done102 (pushClosed done178 nilClosed))) passed179
theorem w99dead : Dead 48 26 [3,11,13,31,37,47] := done179
end BudgetWalk.Literal

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2.H2 := by
  intro Q qual ledger below near
  apply BudgetWalk.Literal.w99dead Q
  have supply : ([3,11,13,31,37,47] : List ℕ).prod = 23126961 := by decide
  refine ⟨fun q h => ⟨(qual q h).1, by have := (qual q h).2.1; omega⟩,
    ?_, by decide, ?_, ?_, fun q h => (qual q h).2.1, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro p hp hQ
    have hlarge := (qual p hQ).2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    omega
  · intro p hp hQ
    have hlarge := (qual p hQ).2.1
    have hnot137 := (qual p hQ).2.2.1
    have hnot547 := (qual p hQ).2.2.2
    simp only [BudgetWalk.fixed, Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  · simpa only [supply] using ledger
  · simpa only [supply] using below
  · simpa only [supply] using near
