import Init

/-! The scalar Lucas argument and divisor rules come from the checked A239207
PrimeCertificateCore, Counting, QuadraticSound and ScalarSound sources.
Only the scalar proof is needed for the repeated-41 obstruction primes. -/
namespace Repeated41Tail1913Lucas

def factorProduct : List (Nat × Nat) → Nat
  | [] => 1
  | (q, e) :: tail => q ^ e * factorProduct tail

structure FactorRules (P : Nat → Prop) : Prop where
  noOne : ∀ q, P q → ¬q ∣ 1
  mul : ∀ q a b, P q → q ∣ a*b → q ∣ a ∨ q ∣ b
  dividesPrime : ∀ q r, P q → P r → q ∣ r → q = r

structure LucasRules (P : Nat → Prop) : Prop extends FactorRules P where
  two : P 2
  lucas : ∀ p a, 1 < p → a^(p-1)%p = 1 →
    (∀ q, P q → q ∣ p-1 → a^((p-1)/q)%p ≠ 1) → P p

private theorem divisorOfPower {P : Nat → Prop} (rules : FactorRules P)
    {q r : Nat} (hq : P q) (e : Nat) (h : q ∣ r ^ e) : q ∣ r := by
  induction e with
  | zero => exact False.elim (rules.noOne q hq (by simpa using h))
  | succ k ih =>
    rw [Nat.pow_succ] at h
    exact (rules.mul q _ _ hq h).elim ih id

theorem factorMember {P : Nat → Prop} (rules : FactorRules P)
    {q : Nat} (prime : P q) (fs : List (Nat × Nat))
    (known : ∀ f ∈ fs, P f.1) (div : q ∣ factorProduct fs) :
    ∃ f ∈ fs, f.1 = q := by
  induction fs with
  | nil => exact False.elim (rules.noOne q prime div)
  | cons f tail ih =>
    obtain ⟨r,e⟩ := f
    rcases rules.mul q _ _ prime div with left | right
    · have pr : P r := known (r,e) (by simp)
      exact ⟨(r,e), by simp, (rules.dividesPrime q r prime pr
        (divisorOfPower rules prime e left)).symm⟩
    · obtain ⟨f, member, eq⟩ := ih (fun z hz => known z (by simp [hz])) right
      exact ⟨f, by simp [member], eq⟩

/-- This elementary definition agrees with Nat.prime_def in Mathlib. -/
def ByDivisors (q : Nat) : Prop := 1 < q ∧ ∀ r, r ∣ q → r = 1 ∨ r = q

private theorem existsDivisor (n : Nat) (large : 1 < n) : ∃ p, ByDivisors p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : ByDivisors n
    · exact ⟨n,hp,Nat.dvd_refl _⟩
    · have proper : ∃ r, r ∣ n ∧ r ≠ 1 ∧ r ≠ n := by
        apply Classical.byContradiction
        intro none
        apply hp
        refine ⟨large,fun r hr => ?_⟩
        by_cases h : r = 1
        · exact Or.inl h
        · exact Or.inr (Classical.byContradiction fun different => none ⟨r,hr,h,different⟩)
      obtain ⟨r,hr,notOne,notN⟩ := proper
      have le := Nat.le_of_dvd (by omega : 0 < n) hr
      have pos : 0 < r := by
        by_cases zero : r=0
        · simp [zero] at hr
          omega
        · omega
      obtain ⟨p,pp,pd⟩ := ih r (by omega) (by omega)
      exact ⟨p,pp,Nat.dvd_trans pd hr⟩

private theorem leastPositive {R : Nat → Prop} {n : Nat} (pos : 0 < n) (ret : R n) :
    ∃ r, 0 < r ∧ R r ∧ ∀ t, 0 < t → R t → r ≤ t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ t, 0 < t ∧ t < n ∧ R t
    · obtain ⟨t,ht,lt,ok⟩ := smaller
      exact ih t lt ht ok
    · exact ⟨n,pos,ret,fun t ht ok => by
        by_cases le : n ≤ t
        · exact le
        · exact False.elim (smaller ⟨t,ht,by omega,ok⟩)⟩

/-- If every one-prime-factor quotient of a period fails, all positive returns
up to that period are exactly the period. The function need only admit the
stated subtraction and repeated-return identities. -/
theorem firstReturnExact {α : Type} {val : Nat → α} {L : Nat} (pos : 0 < L)
    (ret : val L = val 0)
    (sub : ∀ i j, i ≤ j → j ≤ L → val i = val j → val (j-i) = val 0)
    (multipleReturn : ∀ e, val e = val 0 → ∀ k, val (e*k) = val 0)
    (proper : ∀ q, ByDivisors q → q ∣ L → val (L/q) ≠ val 0) :
    ∀ t, 0 < t → val t = val 0 → L ≤ t := by
  obtain ⟨r,hr,hit,minimum⟩ := leastPositive (R := fun t => val t = val 0) pos ret
  have rle := minimum L pos ret
  have mult : r ∣ L := by
    have eq : L%r = 0 := by
      by_cases z : L%r = 0
      · exact z
      · have decomposition := Nat.div_add_mod L r
        have repeated := multipleReturn r hit (L/r)
        have rest := sub (r*(L/r)) L (by omega) (Nat.le_refl _) (repeated.trans ret.symm)
        have remainder : L-r*(L/r)=L%r := by omega
        rw [remainder] at rest
        have := minimum (L%r) (by omega) rest
        have := Nat.mod_lt L hr
        omega
    exact Nat.dvd_of_mod_eq_zero eq
  obtain ⟨z,hz⟩ := mult
  have eq : r = L := by
    by_cases same : r = L
    · exact same
    · have zbig : 1 < z := by
        by_cases z0 : z=0
        · simp [z0] at hz
          omega
        · by_cases z1 : z=1
          · simp [z1] at hz
            omega
          · omega
      obtain ⟨q,hq,j,hj⟩ := existsDivisor z zbig
      have form : L = q*(r*j) := by rw [hz,hj]; ac_rfl
      have divisor : q ∣ L := ⟨r*j,form⟩
      have index : L/q = r*j := by
        rw [form,Nat.mul_div_cancel_left _ (by have := hq.1; omega)]
      exact False.elim (proper q hq divisor (index ▸ multipleReturn r hit j))
  exact eq ▸ minimum

theorem naturalFactorRules : FactorRules ByDivisors where
  noOne := fun q h div => by
    have := Nat.le_of_dvd (by decide : 0 < 1) div
    have := h.1
    omega
  mul := fun _ _ _ p div => by
    obtain ⟨r,s,hr,hs,eq⟩ := Nat.dvd_mul.mp div
    rcases p.2 r ⟨s,eq.symm⟩ with one | self
    · subst r
      simp at eq
      exact Or.inr (eq ▸ hs)
    · exact Or.inl (self ▸ hr)
  dividesPrime := fun _ _ hq hr div => by
    rcases hr.2 _ div with one | self
    · have := hq.1
      omega
    · exact self

private theorem scalarMulEq {n a b c d : Nat} (h : a%n=b%n) (k : c%n=d%n) :
    a*c%n=b*d%n := by rw [Nat.mul_mod a,Nat.mul_mod b,h,k]

private theorem scalarDrop {n a e : Nat} (hit : a^e%n=1%n) (k : Nat) :
    a^(k+e)%n=a^k%n := by
  rw [Nat.pow_add,Nat.mul_mod,hit,Nat.mul_mod_mod,Nat.mul_one,Nat.mod_mod]

private theorem scalarSubtract {n a L : Nat} (ret : a^L%n=1%n)
    (i j : Nat) (le : i ≤ j) (bound : j ≤ L) (eq : a^i%n=a^j%n) :
    a^(j-i)%n=a^0%n := by
  have z := scalarMulEq eq (rfl : a^(L-i)%n = a^(L-i)%n)
  rw [← Nat.pow_add,← Nat.pow_add,show i+(L-i)=L by omega,
    show j+(L-i)=(j-i)+L by omega,scalarDrop ret] at z
  simp only [Nat.pow_zero]
  exact z.symm.trans ret

private theorem allNonmultiples {n a L : Nat} (ret : a^L%n=1) {d : Nat}
    (big : 1<d) (div : d ∣ n) {i : Nat} (le : i≤L) :
    ¬ d ∣ a^i%n := by
  intro h
  have z := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mod_mod_of_dvd _ div] at z
  have hi := Nat.dvd_of_mod_eq_zero z
  have hd : d ∣ a^L := by
    rw [show L = i+(L-i) by omega,Nat.pow_add]
    exact Nat.dvd_trans hi (Nat.dvd_mul_right _ _)
  have one : a^L % d = 1 := by
    rw [← Nat.mod_mod_of_dvd _ div,ret,Nat.mod_eq_of_lt big]
  rw [Nat.mod_eq_zero_of_dvd hd] at one
  omega

/-- A full Lucas certificate exhausts the n-1 nonzero residue classes. If a
proper divisor d>1 existed, neither d nor 0 could occur among those powers. -/
theorem scalarLucas (n a : Nat) (big : 1 < n) (ret : a^(n-1)%n = 1)
    (proper : ∀ q, ByDivisors q → q ∣ n-1 → a^((n-1)/q)%n ≠ 1) : ByDivisors n := by
  let L := n-1
  let v := fun i : Nat => a^i%n
  have identity : v 0=1 := by simp [v,Nat.mod_eq_of_lt big]
  have hit : v L=v 0 := ret.trans identity.symm
  have retMod : a^L%n=1%n := ret.trans (Nat.mod_eq_of_lt big).symm
  have sub : ∀ i j, i ≤ j → j ≤ L → v i=v j → v (j-i)=v 0 := scalarSubtract retMod
  have mult (e : Nat) (h : v e=v 0) (j : Nat) : v (e*j)=v 0 := by
    have h' : a^e%n=1%n := by simpa only [v,Nat.pow_zero] using h
    induction j with
    | zero => simp
    | succ j ih =>
      change a^(e*j.succ)%n = _
      rw [Nat.mul_succ,scalarDrop h']
      exact ih
  have proper' (q : Nat) (hq : ByDivisors q) (div : q ∣ L) : v (L/q) ≠ v 0 :=
    fun eq => proper q hq div (eq.trans identity)
  have minimum := firstReturnExact (by dsimp [L]; omega : 0<L) hit sub mult proper'
  refine ⟨big,fun d dvd => ?_⟩
  by_cases unit : d=1
  · exact Or.inl unit
  by_cases self : d=n
  · exact Or.inr self
  have le := Nat.le_of_dvd (by omega : 0<n) dvd
  have large : 1<d := by
    by_cases z : d=0
    · simp [z] at dvd
      omega
    · omega
  let xs := (List.range L).map v
  have inj {i j : Nat} (hi : i<L) (hj : j<L) (eq : v i=v j) : i=j := by
    by_cases lt : i<j
    · have := minimum (j-i) (by omega) (sub i j (by omega) (by omega) eq)
      omega
    · by_cases lt' : j < i
      · have := minimum (i-j) (by omega) (sub j i (by omega) (by omega) eq.symm)
        omega
      · omega
  have nd : xs.Nodup := List.pairwise_map.mpr
    (List.nodup_range.imp_of_mem fun hi hj notEq eq =>
      notEq (inj (List.mem_range.mp hi) (List.mem_range.mp hj) eq))
  have notDiv {u : Nat} (hu : u∈xs) : ¬ d ∣ u := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    exact allNonmultiples ret large dvd (Nat.le_of_lt (List.mem_range.mp hi))
  have noD : d ∉ xs := fun h => notDiv h (Nat.dvd_refl d)
  have no0 : 0 ∉ xs := fun h => notDiv h (Nat.dvd_zero d)
  have two : (0::d::xs).Nodup := List.nodup_cons.mpr ⟨by simp [no0,show 0≠d by omega],
    List.nodup_cons.mpr ⟨noD,nd⟩⟩
  have inside : (0::d::xs) ⊆ List.range n := by
    intro z member
    rcases List.mem_cons.mp member with eq|member
    · exact List.mem_range.mpr (by omega)
    rcases List.mem_cons.mp member with eq|member
    · exact List.mem_range.mpr (by omega)
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (Nat.mod_lt _ (by omega))
  have many := two.length_le_of_subset inside
  simp only [xs,L,List.length_cons,List.length_map,List.length_range] at many
  omega

end Repeated41Tail1913Lucas
