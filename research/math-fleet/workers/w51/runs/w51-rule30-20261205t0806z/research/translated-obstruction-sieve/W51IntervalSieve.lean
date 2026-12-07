import W51FiniteObstructions
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Sigma

namespace W51.IntervalSieve
open W51.FiniteObstructions (Obstructs)
open W51.FutureObservations (Row extend)
open W51.ForcedHalf (simulate simulate_evolves)
open W51.ForcedPrefixes (prefix_local)
open scoped BigOperators

noncomputable def countFrom (p A N : Nat) := Nat.card {i : Fin N // Obstructs p (A+i.val)}
private def prefix (h s : Nat) : Row h := fun i => s.testBit i.val
private def empty (p : Nat) : Row (0*p) := fun _ => false
private abbrev Bad (m p : Nat) :=
  {a : Row (m*p) // ¬W51.FutureDrivers.FutureGood p (empty p) a}

private theorem residue {h a b : Nat} (same : prefix h a=prefix h b) :
    Nat.ModEq (2^h) a b := by
  change a%2^h=b%2^h
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases before : j<h
  · have e : a.testBit j=b.testBit j := congrFun same ⟨j,before⟩
    simp only [Nat.testBit_mod_two_pow,decide_eq_true before,Bool.true_and,e]
  · simp only [Nat.testBit_mod_two_pow,decide_eq_false before,Bool.false_and]

private theorem rejects {m p s : Nat} (bad : Obstructs p s) :
    ¬W51.FutureDrivers.FutureGood p (empty p) (prefix (m*p) s) := by
  intro clear
  obtain ⟨w,X,clock,black,initial,ev,forever⟩ := bad
  obtain ⟨i,on,found⟩ := clear w clock black
  let a := prefix (m*p) s
  let v := extend (empty p) a
  have ini (j : Nat) (hj : j<m*p) : X 0 j=v j := by
    change X 0 j=extend (empty p) (prefix (m*p) s) j
    simpa only [extend,Nat.zero_mul,dif_neg (Nat.not_lt_zero j),Nat.sub_zero,dif_pos hj,prefix]
      using initial j
  have agree := prefix_local ev (simulate_evolves w v) (m*p) ini i.val 0
    (by simpa only [Nat.zero_add] using i.isLt)
  change simulate w v (0*p+i.val) 0=w (0*p+i.val+1) at found
  simp only [Nat.zero_mul,Nat.zero_add] at on found
  exact forever i.val on (agree.trans found)

/-- The same low-bit sieve works on every translated interval. Split the
positions within the interval into K blocks of 2^(mp) consecutive integers. -/
theorem blocks {m p A N K : Nat} (limit : N≤K*2^(m*p)) :
    countFrom p A N≤K*Nat.card (Bad m p) := by
  classical
  let B := 2^(m*p)
  have positive : 0<B := Nat.two_pow_pos _
  let source := {i : Fin N // Obstructs p (A+i.val)}
  let put (s : source) : Fin K × Bad m p :=
    (⟨s.val.val/B,(Nat.div_lt_iff_lt_mul positive).mpr (lt_of_lt_of_le s.val.isLt limit)⟩,
      ⟨prefix (m*p) (A+s.val.val),rejects s.property⟩)
  have mark : Function.Injective put := by
    intro a b same
    have high : a.val.val/B=b.val.val/B := congrArg (fun v : Fin K × Bad m p => v.1.val) same
    have low : prefix (m*p) (A+a.val.val)=prefix (m*p) (A+b.val.val) :=
      congrArg (fun v : Fin K × Bad m p => v.2.val) same
    have residues : a.val.val%B=b.val.val%B := Nat.ModEq.add_left_cancel' A (residue low)
    apply Subtype.ext
    apply Fin.ext
    calc
      a.val.val = a.val.val%B+B*(a.val.val/B) := (Nat.mod_add_div _ _).symm
      _ = b.val.val%B+B*(b.val.val/B) := by rw [residues,high]
      _ = b.val.val := Nat.mod_add_div _ _
  have card := Nat.card_le_card_of_injective put mark
  change Nat.card source≤K*Nat.card (Bad m p)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin] using card

private theorem small_power (x k : Nat) (room : 2*k≤x) : (x+1)^k≤2*x^k := by
  cases k with
  | zero => simp
  | succ k =>
    have sum := W51.FutureDrivers.power_increment x k
    have factor := Nat.mul_le_mul_right ((x+1)^k) (show 2*(k+1)≤x+1 by omega)
    have absorb : 2*((k+1)*(x+1)^k)≤(x+1)^(k+1) := by
      calc
        _ = (2*(k+1))*(x+1)^k := by ring
        _ ≤ (x+1)*(x+1)^k := factor
        _ = _ := by rw [pow_succ]; ring
    omega

private theorem base_cap (m p : Nat) (positive : 0<p) (room : 2*p≤2^m) :
    Nat.card (Bad m p)≤2*p*(2^m)^(p-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
  let x := 2^m
  have placed := W51.FutureDrivers.bad_extensions (k:=0) (m:=m) (p:=k+1) (by omega) (empty (k+1))
  change x^(k+1)+Nat.card (Bad m (k+1))≤(x+1)^(k+1) at placed
  have inc := W51.FutureDrivers.power_increment x k
  have sub : Nat.card (Bad m (k+1))≤(k+1)*(x+1)^k := by omega
  have pow := small_power x k (by change 2*k≤2^m; omega)
  calc
    _ ≤ (k+1)*(x+1)^k := sub
    _ ≤ (k+1)*(2*x^k) := Nat.mul_le_mul_left _ pow
    _ = _ := by change (k+1)*(2*x^k)=2*(k+1)*x^k; ring

/-- Whenever a window is long enough for one full block, the proportion
of finite all-time obstructions is at most 1/R on every translate. -/
theorem uniform_interval (p m R A N : Nat) (pos : 0<p) (den : 0<R)
    (precision : 4*p*R≤2^m) (length : (2^m)^p≤N) :
    R*countFrom p A N≤N := by
  let x := 2^m
  let B := 2^(m*p)
  let K := N/B+1
  have identify : B=x^p := by dsimp [B,x]; rw [pow_mul]
  have positive : 0<B := Nat.two_pow_pos _
  have fits : B≤N := by rwa [identify]
  have div := Nat.div_add_mod N B
  have rem := Nat.mod_lt N positive
  have mul : K*B=B*(N/B)+B := by dsimp [K]; ring
  have low : N≤K*B := by omega
  have upper : K*B≤2*N := by omega
  have twoP : 2*p≤2^m := by
    have scale := Nat.mul_le_mul_left (4*p) (show 1≤R by omega)
    change 4*p*1≤4*p*R at scale
    omega
  have countBound := blocks (p:=p) (m:=m) (K:=K) (A:=A) low
  have cap := base_cap m p pos twoP
  have step : 2*R*countFrom p A N≤K*B := by
    calc
      _ ≤ 2*R*(K*(2*p*x^(p-1))) :=
        Nat.mul_le_mul_left _ (le_trans countBound (Nat.mul_le_mul_left _ cap))
      _ = K*((4*p*R)*x^(p-1)) := by ring
      _ ≤ K*(x*x^(p-1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ precision)
      _ = K*B := by
        have clock : x*x^(p-1)=x^p := by
          calc
            _ = x^(p-1+1) := by rw [pow_succ]; ring
            _ = x^p := by rw [show p-1+1=p by omega]
        rw [clock,identify]
  have twice : 2*(R*countFrom p A N)≤2*N := by
    rw [←Nat.mul_assoc]
    exact step.trans upper
  omega

/-- Each counted starting integer has an all-time obstruction at one or
more of the positive clocks through P. It is counted only once. -/
noncomputable def through (P A N : Nat) :=
  Nat.card {s : Fin N // ∃ i : Fin P,Obstructs (i.val+1) (A+s.val)}

private theorem clock_sum (P A N : Nat) :
    through P A N≤∑ i : Fin P,countFrom (i.val+1) A N := by
  classical
  let S := {s : Fin N // ∃ i : Fin P,Obstructs (i.val+1) (A+s.val)}
  let T (i : Fin P) := {s : Fin N // Obstructs (i.val+1) (A+s.val)}
  let put (s : S) : Σ i : Fin P, T i :=
    ⟨Classical.choose s.property,⟨s.val,Classical.choose_spec s.property⟩⟩
  have keep (s : S) : (put s).2.val=s.val := rfl
  have inj : Function.Injective put := by
    intro a b equal
    apply Subtype.ext
    calc
      a.val = (put a).2.val := (keep a).symm
      _ = (put b).2.val := congrArg (fun z : Σ i : Fin P,T i => z.2.val) equal
      _ = b.val := keep b
  have bound := Nat.card_le_card_of_injective put inj
  change Nat.card S≤∑ i : Fin P,Nat.card (T i)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_sigma] using bound

/-- A single bound covers every period up to P, every translate A and
every length N≥(2^m)^P. With 2^m≥4RP², at most one seed in R can have
any one of these clocks as a genuine R2 obstruction. -/
theorem uniform_clocks (P m R A N : Nat) (positive : 0<P) (den : 0<R)
    (precision : 4*P*R*P≤2^m) (length : (2^m)^P≤N) :
    R*through P A N≤N := by
  classical
  have one (i : Fin P) : (R*P)*countFrom (i.val+1) A N≤N := by
    have small : i.val+1≤P := i.isLt
    have room : 4*(i.val+1)*(R*P)≤2^m := by
      calc
        _ ≤ 4*P*(R*P) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small)
        _ = 4*P*R*P := by ring
        _ ≤ 2^m := precision
    exact uniform_interval (i.val+1) m (R*P) A N (by omega) (Nat.mul_pos den positive) room
      (le_trans (Nat.pow_le_pow_of_le (Nat.two_pow_pos _) small) length)
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one i)
  have sum : (R*P)*(∑ i : Fin P,countFrom (i.val+1) A N)≤P*N := by
    rw [Finset.mul_sum]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using total
  have combined : P*(R*through P A N)≤P*N := by
    calc
      _ = (R*P)*through P A N := by ring
      _ ≤ (R*P)*(∑ i : Fin P,countFrom (i.val+1) A N) :=
        Nat.mul_le_mul_left _ (clock_sum P A N)
      _ ≤ P*N := sum
  by_contra nope
  have opposite := Nat.mul_lt_mul_of_pos_left (show N<R*through P A N by omega) positive
  omega

/-- On every interval whose binary length is at least (2k+s+2)2^k,
the fraction of finite seeds that can obstruct any clock through 2^k
is at most 2^(-s). Both precision and number of clocks can grow. -/
theorem dyadic_family (k s A N : Nat) (length : 2^((2*k+s+2)*2^k)≤N) :
    2^s*through (2^k) A N≤N := by
  let m := 2*k+s+2
  have exactScale : 4*2^k*2^s*2^k=2^m := by
    have exp : m=2+k+s+k := by dsimp [m]; omega
    rw [exp,pow_add,pow_add,pow_add]
    ring
  apply uniform_clocks (2^k) m (2^s) A N (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    (le_of_eq exactScale)
  simpa only [m,pow_mul] using length

/-- Choosing as many precision bits as bits in the largest clock gives
an explicit density-one statement for a growing family of clocks. -/
theorem growing_clocks (k A N : Nat) (length : 2^((3*k+2)*2^k)≤N) :
    2^k*through (2^k) A N≤N := by
  apply dyadic_family k k A N
  simpa only [show 2*k+k+2=3*k+2 by omega] using length

/-- The union of the possible obstruction sets for any finite family
of clocks has zero upper Banach density among the integer initial rows. -/
theorem upper_banach_zero (P : Nat) (positive : 0<P) (R : Nat) :
    ∃ threshold,∀ A N,threshold≤N → R*through P A N≤N := by
  by_cases zero : R=0
  · subst R
    exact ⟨0,fun _ _ _ => by simp⟩
  · let m := 4*P*R*P
    exact ⟨(2^m)^P,fun A N length => uniform_clocks P m R A N positive (by omega)
      (Nat.le_of_lt (Nat.lt_two_pow_self : m<2^m)) length⟩

/-- Every sufficiently long consecutive interval contains an initial
integer that works for every nonzero driver of every positive period
through P. -/
theorem an_unobstructed_seed (P m A N : Nat) (positive : 0<P)
    (precision : 4*P*2*P≤2^m) (length : (2^m)^P≤N) :
    ∃ s : Fin N,∀ p,0<p → p≤P → ¬ Obstructs p (A+s.val) := by
  classical
  by_contra none
  have all (s : Fin N) : ∃ i : Fin P,Obstructs (i.val+1) (A+s.val) := by
    by_contra absent
    apply none
    refine ⟨s,?_⟩
    intro p pos le bad
    let i : Fin P := ⟨p-1,by omega⟩
    apply absent
    exact ⟨i,by simpa only [i,show p-1+1=p by omega] using bad⟩
  let put (s : Fin N) : {i : Fin N // ∃ q : Fin P,Obstructs (q.val+1) (A+i.val)} := ⟨s,all s⟩
  have inj : Function.Injective put := fun _ _ eq => congrArg Subtype.val eq
  have cap := Nat.card_le_card_of_injective put inj
  change Nat.card (Fin N)≤through P A N at cap
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at cap
  have half := uniform_clocks P m 2 A N positive (by decide) precision length
  have nonzero : 0<N := lt_of_lt_of_le (by positivity) length
  omega

#print axioms blocks
#print axioms uniform_interval
#print axioms uniform_clocks
#print axioms dyadic_family
#print axioms growing_clocks
#print axioms upper_banach_zero
#print axioms an_unobstructed_seed
end W51.IntervalSieve
