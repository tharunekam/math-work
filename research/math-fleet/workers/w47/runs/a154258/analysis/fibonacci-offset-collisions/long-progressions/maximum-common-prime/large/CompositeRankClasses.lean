import FibonacciZeroRank
import SixStepPolynomial

namespace A154258.MaximumCommonPrime

/-- The six-index step rank is the Fibonacci zero rank divided by its gcd with six. -/
theorem six_step_rank_formula (M r : ℕ) (rank : ∀ t : ℕ, M ∣ Nat.fib t ↔ r ∣ t)
    (t : ℕ) : M ∣ Nat.fib (6*t) ↔ r/r.gcd 6 ∣ t := by
  let g := r.gcd 6
  have hg : 0<g := Nat.gcd_pos_of_pos_right r (by decide : 0<6)
  have factor : g*(r/g)=r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r 6)
  calc
    M ∣ Nat.fib (6*t) ↔ r ∣ 6*t := rank _
    _ ↔ r ∣ g*t := Nat.dvd_gcd_mul_iff_dvd_mul.symm
    _ ↔ g*(r/g) ∣ g*t := by rw [factor]
    _ ↔ r/g ∣ t := Nat.mul_dvd_mul_iff_left hg

/-- First positive half-parameter whose six-family step is zero modulo M. -/
theorem six_step_rank (M : ℕ) (hM : M ≠ 0) :
    ∃ T>0, ∀ t : ℕ, M ∣ Nat.fib (6*t) ↔ T ∣ t := by
  obtain ⟨r,hr,rank⟩ := fibonacci_rank M hM
  exact ⟨r/r.gcd 6,Nat.div_gcd_pos_of_pos_left 6 hr,six_step_rank_formula M r rank⟩

private theorem zero_shift (M u : ℕ) (hz : (Nat.fib u:ZMod M)=0) (i : ℕ) :
    (Nat.fib (u+i):ZMod M)=(Nat.fib (u+1):ZMod M)*Nat.fib i := by
  cases i with
  | zero => simp [hz]
  | succ i =>
    rw [Nat.add_succ,Nat.fib_add]
    push_cast
    rw [hz]
    ring

/-- The first offset retains its residue after shifting its parameter by two
step ranks, including composite moduli with nontrivial square roots of one. -/
theorem offset_period_of_zero (M T : ℕ) (hzero : M ∣ Nat.fib (6*T)) (j : ℕ) :
    (start 1 (j+2*T):ZMod M)=(start 1 j:ZMod M) := by
  let u := 6*T
  let c : ZMod M := Nat.fib (u+1)
  have hz : (Nat.fib u:ZMod M)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hzero
  have eu : (-1:ZMod M)^u=1 := by
    rw [show u=2*(3*T) by dsimp [u]; ring,pow_mul]
    norm_num
  have sq : c^2=1 := by
    have det := congrArg (fun z : ℤ => (z:ZMod M)) (offset_cassini u)
    push_cast at det
    simpa [hz,eu,c] using det
  have shift (i : ℕ) : (Nat.fib (u+i):ZMod M)=c*Nat.fib i := zero_shift M u hz i
  have first : (Nat.fib (6*(j+2*T)+11):ZMod M)=c*(c*Nat.fib (6*j+11)) := by
    rw [show 6*(j+2*T)+11=u+(u+(6*j+11)) by dsimp [u]; ring,shift,shift]
  have second : (Nat.fib (3*(j+2*T)+4):ZMod M)=c*Nat.fib (3*j+4) := by
    rw [show 3*(j+2*T)+4=u+(3*j+4) by dsimp [u]; ring,shift]
  change ((Nat.fib (6*(j+2*T)+11)+Nat.fib (3*(j+2*T)+4)^2:ℕ):ZMod M) =
    ((Nat.fib (6*j+11)+Nat.fib (3*j+4)^2:ℕ):ZMod M)
  push_cast
  rw [first,second]
  calc
    _ = c^2*((Nat.fib (6*j+11):ZMod M)+(Nat.fib (3*j+4):ZMod M)^2) := by ring
    _ = _ := by rw [sq,one_mul]

private theorem repeatedly {α : Type*} (F : ℕ → α) (T : ℕ)
    (period : ∀ j, F (j+2*T)=F j) (a n : ℕ) : F (a+(2*T)*n)=F a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,period,ih]

private theorem phase_value {α : Type*} (F : ℕ → α) {T j h : ℕ} (hT : 0<T)
    (period : ∀ j, F (j+2*T)=F j) (index : j+2=T*h) :
    F j = if h%2=0 then F (2*T-2) else F (3*T-2) := by
  by_cases even : h%2=0
  · rw [if_pos even]
    obtain ⟨n,hn⟩ := Nat.dvd_of_mod_eq_zero even
    cases n with
    | zero => simp [hn] at index
    | succ m =>
      have shape : T*h=(2*T)*m+2*T := by rw [hn]; ring
      have position : j=2*T-2+(2*T)*m := by omega
      rw [position]
      exact repeatedly F T period (2*T-2) m
  · rw [if_neg even]
    have odd : h=2*(h/2)+1 := by omega
    generalize quotient : h/2=n at odd
    cases n with
    | zero =>
      have one : h=1 := by omega
      have at_rank : j+2=T := by simpa [one] using index
      have position : 3*T-2=j+2*T := by omega
      rw [position,period]
    | succ m =>
      have shape : T*h=(2*T)*m+3*T := by rw [odd]; ring
      have position : j=3*T-2+(2*T)*m := by omega
      rw [position]
      exact repeatedly F T period (3*T-2) m

private theorem phase_values {α : Type*} (F : ℕ → α) {T j : ℕ} (hT : 0<T)
    (period : ∀ j, F (j+2*T)=F j) (whole : T∣j+2) :
    F j=F (2*T-2) ∨ F j=F (3*T-2) := by
  obtain ⟨h,index⟩ := whole
  have value := phase_value F hT period index
  by_cases even : h%2=0
  · exact Or.inl (by simpa only [if_pos even] using value)
  · exact Or.inr (by simpa only [if_neg even] using value)

private theorem primary_anchor (M T : ℕ) (hT : 0<T) (zero : M ∣ Nat.fib (6*T)) :
    (start 1 (2*T-2):ZMod M)=2 := by
  let j:=2*T-2
  let k:=3*j+4
  let u : ZMod M := Nat.fib k
  let v : ZMod M := Nat.fib (k+1)
  have ind : k+2=6*T := by dsimp [k,j]; omega
  have sgn : (-1:ZMod M)^k=1 := by
    rw [show k=2*(3*T-1) by dsimp [k,j]; omega,pow_mul]
    norm_num
  have zero_pair : u+v=0 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr zero
    rw [←ind,Nat.fib_add_two,Nat.cast_add] at hz
    exact hz
  have cass : v^2-u*v-u^2=1 := by
    have det := congrArg (fun z : ℤ => (z:ZMod M)) (offset_cassini k)
    push_cast at det
    exact det.trans sgn
  have first : (Nat.fib (2*k+3):ZMod M)=(u+v)^2+v^2 := by
    rw [offset_square_start]
    simp only [Nat.cast_add,Nat.cast_pow]
    rfl
  change ((Nat.fib (6*j+11)+Nat.fib (3*j+4)^2:ℕ):ZMod M)=2
  push_cast
  rw [show 6*j+11=2*k+3 by dsimp [k]; omega,first]
  change (u+v)^2+v^2+u^2=2
  calc
    _ = 4*u*(u+v)+2*(v^2-u*v-u^2) := by ring
    _ = _ := by rw [zero_pair,cass]; ring

/-- For an arbitrary positive modulus, at most two starting residues occur at
steps divisible by the modulus. Each listed residue occurs arbitrarily far out. -/
theorem exact_composite_offset_classes (M T : ℕ) (hT : 0<T)
    (rank : ∀ t : ℕ, M ∣ Nat.fib (6*t) ↔ T ∣ t) (x : ZMod M) :
    (∀ B : ℕ, ∃ j>B, M ∣ step 1 j ∧ (start 1 j:ZMod M)=x) ↔
      x=2 ∨ x=(start 1 (3*T-2):ZMod M) := by
  let F := fun j : ℕ => (start 1 j:ZMod M)
  have zero := (rank T).mpr (dvd_refl T)
  have period : ∀ j, F (j+2*T)=F j := offset_period_of_zero M T zero
  have divides (j : ℕ) : M ∣ step 1 j ↔ T ∣ j+2 := by
    change M ∣ Nat.fib (6*j+12) ↔ _
    rw [show 6*j+12=6*(j+2) by omega]
    exact rank _
  have primary : F (2*T-2)=2 := primary_anchor M T hT zero
  constructor
  · intro h
    obtain ⟨j,_,hd,hx⟩ := h 0
    rcases phase_values F hT period ((divides j).mp hd) with even|odd
    · exact Or.inl (hx.symm.trans (even.trans primary))
    · exact Or.inr (hx.symm.trans odd)
  · intro hx B
    have repeat_anchor (a : ℕ) (ha : T∣a+2) :
        ∃ j>B, M ∣ step 1 j ∧ F j=F a := by
      let j:=a+(2*T)*(B+1)
      have bound := Nat.le_mul_of_pos_left (B+1) (by omega : 0<2*T)
      refine ⟨j,by dsimp [j]; omega,(divides j).mpr ?_,repeatedly F T period a (B+1)⟩
      have multiple : T∣(2*T)*(B+1) := ⟨2*(B+1),by ring⟩
      change T ∣ a+(2*T)*(B+1)+2
      rw [show a+(2*T)*(B+1)+2=(a+2)+(2*T)*(B+1) by ring]
      exact dvd_add ha multiple
    rcases hx with h|h
    · obtain ⟨j,hj,div,hit⟩ := repeat_anchor (2*T-2) (by
        rw [show 2*T-2+2=2*T by omega]; exact dvd_mul_left _ _)
      exact ⟨j,hj,div,hit.trans (primary.trans h.symm)⟩
    · obtain ⟨j,hj,div,hit⟩ := repeat_anchor (3*T-2) (by
        rw [show 3*T-2+2=3*T by omega]; exact dvd_mul_left _ _)
      exact ⟨j,hj,div,hit.trans h.symm⟩

theorem all_moduli_offset_classes (M : ℕ) (positive : 0<M) :
    ∃ T>0, (∀ t : ℕ, M ∣ Nat.fib (6*t) ↔ T ∣ t) ∧ ∀ x : ZMod M,
      (∀ B : ℕ, ∃ j>B, M ∣ step 1 j ∧ (start 1 j:ZMod M)=x) ↔
        x=2 ∨ x=(start 1 (3*T-2):ZMod M) := by
  obtain ⟨T,hT,rank⟩ := six_step_rank M positive.ne'
  exact ⟨T,hT,rank,exact_composite_offset_classes M T hT rank⟩

/-- The parity of the rank quotient selects the exact composite starting residue. -/
theorem composite_offset_phase (M T j h : ℕ) (hT : 0<T)
    (rank : ∀ t : ℕ, M ∣ Nat.fib (6*t) ↔ T ∣ t) (index : j+2=T*h) :
    (start 1 j:ZMod M) =
      if h%2=0 then 2 else (start 1 (3*T-2):ZMod M) := by
  have zero := (rank T).mpr (dvd_refl T)
  have value := phase_value (fun j => (start 1 j:ZMod M)) hT
    (offset_period_of_zero M T zero) index
  rw [primary_anchor M T hT zero] at value
  exact value

/-- Dividing the modulus divides its six-step Fibonacci zero rank. -/
theorem composite_step_rank_divides (M N T U : ℕ) (divisor : M ∣ N)
    (rankM : ∀ t : ℕ, M ∣ Nat.fib (6*t) ↔ T ∣ t)
    (rankN : ∀ t : ℕ, N ∣ Nat.fib (6*t) ↔ U ∣ t) : T ∣ U := by
  apply (rankM U).mp
  exact dvd_trans divisor ((rankN U).mpr (dvd_refl U))

/-- The six-step zero rank preserves least common multiples of moduli. -/
theorem composite_step_rank_lcm (M N T U V : ℕ)
    (rankM : ∀ t : ℕ, M ∣ Nat.fib (6*t) ↔ T ∣ t)
    (rankN : ∀ t : ℕ, N ∣ Nat.fib (6*t) ↔ U ∣ t)
    (rankL : ∀ t : ℕ, M.lcm N ∣ Nat.fib (6*t) ↔ V ∣ t) :
    V=T.lcm U := by
  apply Nat.dvd_antisymm
  · apply (rankL (T.lcm U)).mp
    exact Nat.lcm_dvd ((rankM _).mpr (Nat.dvd_lcm_left T U))
      ((rankN _).mpr (Nat.dvd_lcm_right T U))
  · apply Nat.lcm_dvd
    · exact (rankM V).mp (dvd_trans (Nat.dvd_lcm_left M N)
        ((rankL V).mpr (dvd_refl V)))
    · exact (rankN V).mp (dvd_trans (Nat.dvd_lcm_right M N)
        ((rankL V).mpr (dvd_refl V)))

/-- The secondary residue reduces to the primary or secondary residue of a divisor,
according to the parity of the corresponding step-rank quotient. -/
theorem composite_secondary_reduction (M N T U : ℕ) (hT : 0<T) (hU : 0<U)
    (divisor : M ∣ N)
    (rankM : ∀ t : ℕ, M ∣ Nat.fib (6*t) ↔ T ∣ t)
    (rankN : ∀ t : ℕ, N ∣ Nat.fib (6*t) ↔ U ∣ t) :
    (start 1 (3*U-2):ZMod M) =
      if (U/T)%2=0 then 2 else (start 1 (3*T-2):ZMod M) := by
  have divides := composite_step_rank_divides M N T U divisor rankM rankN
  have factor : T*(U/T)=U := Nat.mul_div_cancel' divides
  have index : (3*U-2)+2=T*(3*(U/T)) := by
    rw [Nat.sub_add_cancel (by omega : 2≤3*U)]
    calc
      3*U = 3*(T*(U/T)) := by rw [factor]
      _ = T*(3*(U/T)) := by ring
  have value := composite_offset_phase M T (3*U-2) (3*(U/T)) hT rankM index
  simpa only [show (3*(U/T))%2=(U/T)%2 by omega] using value

/-- An even rank quotient forces the primary residue modulo a divisor
at every parameter selected by the larger modulus. -/
theorem even_rank_quotient_forces_primary (M N T U : ℕ) (hT : 0<T)
    (divisor : M ∣ N)
    (rankM : ∀ t : ℕ, M ∣ Nat.fib (6*t) ↔ T ∣ t)
    (rankN : ∀ t : ℕ, N ∣ Nat.fib (6*t) ↔ U ∣ t)
    (even : (U/T)%2=0) (j : ℕ) (selected : N ∣ step 1 j) :
    (start 1 j:ZMod M)=2 := by
  have divides := composite_step_rank_divides M N T U divisor rankM rankN
  have factor : T*(U/T)=U := Nat.mul_div_cancel' divides
  have zero : N ∣ Nat.fib (6*(j+2)) := by
    change N ∣ Nat.fib (6*j+12) at selected
    simpa only [show 6*(j+2)=6*j+12 by ring] using selected
  obtain ⟨h,at_rank⟩ := (rankN (j+2)).mp zero
  have index : j+2=T*((U/T)*h) := by
    calc
      j+2 = U*h := at_rank
      _ = (T*(U/T))*h := by rw [factor]
      _ = T*((U/T)*h) := by ring
  have value := composite_offset_phase M T j ((U/T)*h) hT rankM index
  have parity : ((U/T)*h)%2=0 := by
    rw [Nat.mul_mod,even]
    simp
  simpa only [if_pos parity] using value

#print axioms composite_offset_phase
#print axioms composite_step_rank_divides
#print axioms composite_step_rank_lcm
#print axioms composite_secondary_reduction
#print axioms even_rank_quotient_forces_primary

#print axioms exact_composite_offset_classes
#print axioms all_moduli_offset_classes

#print axioms six_step_rank_formula
#print axioms six_step_rank
#print axioms offset_period_of_zero
end A154258.MaximumCommonPrime
