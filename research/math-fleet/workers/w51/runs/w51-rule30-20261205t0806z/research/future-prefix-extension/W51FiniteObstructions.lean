import W51FutureDrivers
import W51OriginalR2
import W51SevenHistory

namespace W51.FiniteObstructions
open W51.FutureObservations (Row extend sample)
open W51.ForcedHalf (Evolves simulate_evolves)
open W51.ForcedPrefixes (prefix_local)
open OMA.R_Rule30_centerColumn_not_eventually_periodic_R2 (H1 H2)

/-- A genuine all-time obstruction at fixed clock p. The western half at
time zero is the binary expansion of the finite natural seed, least
significant site immediately beside the driver. -/
def Obstructs (p seed : Nat) : Prop :=
  ∃ (w : Nat → Bool) (X : Nat → Nat → Bool),
    (∀ t,w (t+p)=w t) ∧ (∃ t,w t=true) ∧
    (∀ j,X 0 j=seed.testBit j) ∧ Evolves w X ∧
    ∀ t,w t=true → X t 0≠w (t+1)

private theorem represent (u : Nat → Bool) (support : ∃ K,∀ j,K≤j → u j=false) :
    ∃ seed : Nat,∀ j, u j=seed.testBit j := by
  obtain ⟨K,empty⟩ := support
  let seed := W51.SevenHistory.pack u K 0
  refine ⟨seed,?_⟩
  intro j
  by_cases before : j<K
  · simpa only [Nat.zero_add] using (W51.SevenHistory.packed_value u K 0 j before).symm
  · have after : K≤j := by omega
    have small : seed<2^j := lt_of_lt_of_le (W51.SevenHistory.packed_bound u K 0)
      (Nat.pow_le_pow_right (by decide : 0<2) after)
    rw [empty j after,Nat.testBit_lt_two_pow small]

/-- The exact accepted R2 hypotheses, including initial support and both
physical update equations, say that no finite integer obstructs any clock. -/
theorem original_iff : (H1 ∧ H2) ↔ ∀ p,0<p → ∀ seed,¬Obstructs p seed := by
  classical
  constructor
  · rintro ⟨h1,h2⟩ p pos s ⟨w,X,period,nonempty,initial,ev,forever⟩
    have finite : ∃ K,∀ j,K≤j → X 0 j=false := by
      refine ⟨s,?_⟩
      intro j bound
      have small : s<2^j := lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by decide : 0<2) bound)
      rw [initial,Nat.testBit_lt_two_pow small]
    by_cases adjacent : ∃ t,w t=true ∧ w (t+1)=true
    · obtain ⟨t,on,hit⟩ := h1 w X p pos period adjacent finite ev.1 ev.2
      exact forever t on hit
    · have isolated (t : Nat) (on : w t=true) : w (t+1)=false := by
        cases e : w (t+1) with
        | false => rfl
        | true => exact False.elim (adjacent ⟨t,on,e⟩)
      obtain ⟨t,on,hit⟩ := h2 w X p pos period nonempty isolated finite ev.1 ev.2
      exact forever t on hit
  · intro exclude
    have common (w : Nat → Bool) (X : Nat → Nat → Bool) (p : Nat) (pos : 0<p)
        (period : ∀ t,w (t+p)=w t) (nonempty : ∃ t,w t=true)
        (finite : ∃ K,∀ j,K≤j → X 0 j=false) (ev : Evolves w X) :
        ∃ t,w t=true ∧ X t 0=w (t+1) := by
      by_contra absent
      obtain ⟨seed,initial⟩ := represent (X 0) finite
      exact exclude p pos seed ⟨w,X,period,nonempty,initial,ev,
        fun t on eq => absent ⟨t,on,eq⟩⟩
    constructor
    · intro w X p pos period adjacent finite wall inner
      obtain ⟨t,on,_⟩ := adjacent
      exact common w X p pos period ⟨t,on⟩ finite ⟨wall,inner⟩
    · intro w X p pos period nonempty _ finite wall inner
      exact common w X p pos period nonempty finite ⟨wall,inner⟩

noncomputable def count (p N : Nat) := Nat.card {s : Fin N // Obstructs p s.val}

private def emptyPrefix (p : Nat) : Row (0*p) := fun _ => false

private def project {N : Nat} (h : Nat) (s : Fin N) : Row h := fun j => s.val.testBit j.val

private theorem seed_injective (N h : Nat) (cutoff : N≤2^h) : Function.Injective (@project N h) := by
  intro a b same
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases inside : j<h
  · exact congrFun same ⟨j,inside⟩
  · have power : 2^h≤2^j := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
    have ha := lt_of_lt_of_le a.isLt (le_trans cutoff power)
    have hb := lt_of_lt_of_le b.isLt (le_trans cutoff power)
    rw [Nat.testBit_lt_two_pow ha,Nat.testBit_lt_two_pow hb]

private theorem project_bad {m p N : Nat} (s : Fin N) (bad : Obstructs p s.val) :
    ¬W51.FutureDrivers.FutureGood p (emptyPrefix p) (project (m*p) s) := by
  rintro clear
  obtain ⟨w,X,period,nonempty,initial,ev,forever⟩ := bad
  obtain ⟨i,on,hit⟩ := clear w period nonempty
  let a := project (m*p) s
  let v := extend (emptyPrefix p) a
  have initial_eq (j : Nat) (hj : j<m*p) : X 0 j=v j := by
    change X 0 j=extend (emptyPrefix p) (project (m*p) s) j
    simpa only [extend,Nat.zero_mul,dif_neg (Nat.not_lt_zero j),Nat.sub_zero,dif_pos hj,project]
      using initial j
  have eq := prefix_local ev (simulate_evolves w v) (m*p) initial_eq i.val 0
    (by simpa only [Nat.zero_add] using i.isLt)
  change W51.ForcedHalf.simulate w v (0*p+i.val) 0=w (0*p+i.val+1) at hit
  simp only [Nat.zero_mul,Nat.zero_add] at on hit
  exact forever i.val on (eq.trans hit)

/-- Count genuine all-time obstructions below every cutoff, including
cutoffs that stop partway through a binary block. -/
theorem finite_bound (p m N : Nat) (pos : 0<p) (limit : N≤2^(m*p)) :
    (2^m)^p+count p N≤(2^m+1)^p := by
  classical
  let encode (s : {s : Fin N // Obstructs p s.val}) :
      {a : Row (m*p) // ¬W51.FutureDrivers.FutureGood p (emptyPrefix p) a} :=
    ⟨project (m*p) s.val,project_bad s.val s.property⟩
  have inj : Function.Injective encode := fun a b same =>
    Subtype.ext (seed_injective N (m*p) limit (congrArg Subtype.val same))
  have included := Nat.card_le_card_of_injective encode inj
  have bound := W51.FutureDrivers.bad_extensions (k:=0) (m:=m) pos (emptyPrefix p)
  exact Nat.le_trans (Nat.add_le_add_left included _) bound

private theorem scales (p N : Nat) (pos : 0<p) (nonempty : 0<N) :
    ∃ k,2^(k*p)≤N ∧ N<2^((k+1)*p) := by
  let k := N.log2/p
  have div := Nat.div_add_mod N.log2 p
  have rem := Nat.mod_lt N.log2 pos
  have low : k*p≤N.log2 := by
    rw [Nat.mul_comm k p]
    dsimp only [k]
    omega
  have high : N.log2+1≤(k+1)*p := by
    rw [Nat.succ_mul,Nat.mul_comm k p]
    dsimp only [k]
    omega
  exact ⟨k,(Nat.pow_le_pow_right (by decide : 0<2) low).trans (Nat.log2_self_le (by omega)),
    lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide : 0<2) high)⟩

private theorem scaled_bound (p k N : Nat) (pos : 0<p) (bound : N<2^((k+1)*p)) :
    count p N≤(p*3^(p-1))*(2^k)^(p-1) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
  let x := 2^k
  let y := 2^(k+1)
  have window := finite_bound (q+1) (k+1) N (by omega) (Nat.le_of_lt bound)
  have terms := W51.FutureDrivers.power_increment y q
  change y^(q+1)+count (q+1) N≤(y+1)^(q+1) at window
  have high : count (q+1) N≤(q+1)*(y+1)^q := by omega
  have even : y=2*x := by dsimp [x,y]; rw [pow_succ]; ring
  have positive : 0<x := Nat.two_pow_pos _
  have fit : y+1≤3*x := by omega
  have cap := Nat.mul_le_mul_left (q+1) (Nat.pow_le_pow_left fit q)
  change count (q+1) N≤((q+1)*3^q)*x^q
  calc
    _ ≤ (q+1)*(y+1)^q := high
    _ ≤ (q+1)*(3*x)^q := cap
    _ = _ := by rw [mul_pow]; ring

/-- For each clock, even the all-time exceptions for the original physical
R2 equations form a power-sparse set of finite integers. This natural
inequality expresses count(p,N) = O_p(N^(1−1/p)) without real powers. -/
theorem power_sparsity (p N : Nat) (pos : 0<p) (nonempty : 0<N) :
    (count p N)^p≤(p*3^(p-1))^p*N^(p-1) := by
  obtain ⟨k,lower,upper⟩ := scales p N pos nonempty
  let x := 2^k
  let C := p*3^(p-1)
  have size : x^p≤N := by simpa only [x,pow_mul] using lower
  have bound : count p N≤C*x^(p-1) := scaled_bound p k N pos upper
  calc
    (count p N)^p ≤ (C*x^(p-1))^p := Nat.pow_le_pow_left bound p
    _ = C^p*(x^p)^(p-1) := by
      rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm (p-1) p]
    _ ≤ C^p*N^(p-1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size (p-1))

/-- The finite seeds that ever obstruct a nonzero word of any one fixed
period have natural density zero. The threshold works for every larger N. -/
theorem density_zero (p : Nat) (pos : 0<p) (R : Nat) :
    ∃ threshold,∀ N,threshold≤N → R*count p N≤N := by
  let C := p*3^(p-1)
  let S := R*C
  refine ⟨2^(S*p),?_⟩
  intro N large
  have positive : 0<N := lt_of_lt_of_le (Nat.two_pow_pos _) large
  obtain ⟨k,lower,upper⟩ := scales p N pos positive
  have big : S≤k := by
    by_contra before
    have early : k+1≤S := by omega
    have e := Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_right p early)
    omega
  let x := 2^k
  have room : R*C≤x := Nat.le_trans big (Nat.le_of_lt (Nat.lt_two_pow_self : k<2^k))
  have size : x^p≤N := by simpa only [x,pow_mul] using lower
  have bound : count p N≤C*x^(p-1) := scaled_bound p k N pos upper
  calc
    R*count p N ≤ R*(C*x^(p-1)) := Nat.mul_le_mul_left _ bound
    _ = (R*C)*x^(p-1) := by ring
    _ ≤ x*x^(p-1) := Nat.mul_le_mul_right _ room
    _ = x^(p-1+1) := by rw [pow_succ]; ring
    _ = x^p := by rw [show p-1+1=p by omega]
    _ ≤ N := size

#print axioms original_iff
#print axioms finite_bound
#print axioms power_sparsity
#print axioms density_zero
end W51.FiniteObstructions
