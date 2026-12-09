import Positive
import SixStepPolynomial
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace A154258.MaximumCommonPrime

/-- A Fibonacci rank of apparition exists for every positive modulus. -/
theorem fibonacci_rank (q : ℕ) (hq : q ≠ 0) :
    ∃ r > 0, ∀ n : ℕ, q ∣ Nat.fib n ↔ r ∣ n := by
  classical
  obtain ⟨d,hd,period⟩ := A154258.fib_period_multiple q hq
  have exists_zero : ∃ k : ℕ, 0 < k ∧ q ∣ Nat.fib k := by
    refine ⟨d,hd,Nat.modEq_zero_iff_dvd.mp ?_⟩
    simpa using period 0 1
  let r := Nat.find exists_zero
  have spec : 0 < r ∧ q ∣ Nat.fib r := Nat.find_spec exists_zero
  refine ⟨r,spec.1,?_⟩
  intro n
  constructor
  · intro hn
    have common : q ∣ Nat.fib (n.gcd r) := by
      rw [Nat.fib_gcd]
      exact Nat.dvd_gcd hn spec.2
    have smallest : r ≤ n.gcd r := Nat.find_min' exists_zero
      ⟨Nat.gcd_pos_of_pos_right n spec.1,common⟩
    exact Nat.gcd_eq_right_iff_dvd.mp (Nat.le_antisymm (Nat.gcd_le_right n spec.1) smallest)
  · intro hr
    exact dvd_trans spec.2 (Nat.fib_dvd hr)

/-- At a prime factor of the step, divisibility of the half-index Fibonacci
number selects the exact signed linear equation of the starting offset. -/
theorem exact_local_equations (q k : ℕ) [Fact q.Prime]
    (step_zero : q ∣ Nat.fib (2*k+4)) :
    let x : ZMod q := (Nat.fib (2*k+3):ZMod q)+(Nat.fib k:ZMod q)^2
    let e : ZMod q := (-1:ZMod q)^k
    (q ∣ Nat.fib (k+2) → x=2*e) ∧ (¬q ∣ Nat.fib (k+2) → 5*x= -14*e) := by
  let u : ZMod q := Nat.fib k
  let v : ZMod q := Nat.fib (k+1)
  let e : ZMod q := (-1:ZMod q)^k
  let x : ZMod q := (u+v)^2+v^2+u^2
  have hs : (Nat.fib (2*k+3):ZMod q)=(u+v)^2+v^2 := by
    rw [offset_square_start]
    simp only [Nat.cast_add,Nat.cast_pow] <;> rfl
  have ds : (Nat.fib (2*k+4):ZMod q)=(u+v)*(u+3*v) := by
    rw [offset_product_step]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> rfl
  have det : v^2-u*v-u^2=e := by
    have t := congrArg (fun z : ℤ => (z:ZMod q)) (offset_cassini k)
    push_cast at t
    exact t
  have hf : (u+v)*(u+3*v)=0 := by
    rw [← ds]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr step_zero
  have hu : q ∣ Nat.fib (k+2) ↔ u+v=0 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.fib_add_two, Nat.cast_add]
  dsimp only
  rw [hs]
  change (_ → x=2*e) ∧ (_ → 5*x= -14*e)
  constructor
  · intro h
    have eq := hu.mp h
    calc
      x = 4*u*(u+v)+2*(v^2-u*v-u^2) := by dsimp [x]; ring
      _ = 2*e := by rw [eq,det]; ring
  · intro h
    have eq : u+3*v=0 := (mul_eq_zero.mp hf).resolve_left (fun a => h (hu.mpr a))
    calc
      5*x = -4*(u-2*v)*(u+3*v)-14*(v^2-u*v-u^2) := by dsimp [x]; ring
      _ = -14*e := by rw [eq,det]; ring

/-- Divisibility by the half index is detected by the parity of the full-rank quotient. -/
private theorem half_divides {r h t : ℕ} (hr : 0<r) (eq : 6*t=r*h) :
    r ∣ 3*t ↔ 2 ∣ h := by
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u,Nat.eq_of_mul_eq_mul_left hr ?_⟩
    calc
      r*h = 6*t := eq.symm
      _ = 2*(3*t) := by ring
      _ = r*(2*u) := by rw [hu]; ring
  · rintro ⟨u,rfl⟩
    refine ⟨u,Nat.eq_of_mul_eq_mul_left (by decide : 0<2) ?_⟩
    calc
      2*(3*t)=6*t := by ring
      _ = r*(2*u) := eq
      _ = 2*(r*u) := by ring

private theorem rank_parities (r h t : ℕ) (eq : 6*t=r*h) :
    (h%2=0 → t%2=1 → r%2=1) ∧
    (h%2=1 → t%2=1 → r%4=2) ∧
    (h%2=1 → t%2=0 → r%4=0) := by
  have md : (r%4*(h%4))%4 = (6*t)%4 := by rw [← Nat.mul_mod,eq]
  have rr : r%4=0 ∨ r%4=1 ∨ r%4=2 ∨ r%4=3 := by omega
  have hh : h%4=0 ∨ h%4=1 ∨ h%4=2 ∨ h%4=3 := by omega
  rcases rr with rr|rr|rr|rr <;> rcases hh with hh|hh|hh|hh <;>
    rw [rr,hh] at md <;> norm_num at md <;> omega

private theorem parity_sign (q n : ℕ) :
    ((-1:ZMod q)^n = if n%2=0 then 1 else -1) := by
  by_cases even : n%2=0
  · rw [if_pos even,show n = 2*(n/2) by omega,pow_mul]
    norm_num
  · rw [if_neg even,show n = 2*(n/2)+1 by omega,pow_succ,pow_mul]
    norm_num

private theorem at_parameter (q j : ℕ) [Fact q.Prime] (whole : q ∣ Nat.fib (6*(j+2))) :
    (q ∣ Nat.fib (3*(j+2)) →
      (start 1 j:ZMod q)=2*(if (j+2)%2=0 then 1 else -1)) ∧
    (¬q ∣ Nat.fib (3*(j+2)) →
      5*(start 1 j:ZMod q)= -14*(if (j+2)%2=0 then 1 else -1)) := by
  have raw := exact_local_equations q (3*j+4)
    (by rwa [show 2*(3*j+4)+4=6*(j+2) by omega])
  dsimp only at raw
  rw [show 2*(3*j+4)+3=6*j+11 by omega,show 3*j+4+2=3*(j+2) by omega,
    parity_sign q (3*j+4),show (3*j+4)%2=(j+2)%2 by omega] at raw
  have hx : (start 1 j:ZMod q)=(Nat.fib (6*j+11):ZMod q)+(Nat.fib (3*j+4):ZMod q)^2 := by
    change ((Nat.fib (6*j+11)+Nat.fib (3*j+4)^2:ℕ):ZMod q)=_
    push_cast <;> rfl
  rw [hx]
  exact raw

private theorem realize_parameter (q r t B : ℕ) [Fact q.Prime] (rank : ∀ n, q ∣ Nat.fib n ↔ r ∣ n)
    (large : B+2<t) (whole : r ∣ 6*t) :
    ∃ j>B, q ∣ step 1 j ∧
      (r ∣ 3*t → (start 1 j:ZMod q)=2*(if t%2=0 then 1 else -1)) ∧
      (¬r ∣ 3*t → 5*(start 1 j:ZMod q)= -14*(if t%2=0 then 1 else -1)) := by
  let j:=t-2
  have jt : j+2=t := by dsimp [j]; omega
  have hz := (rank (6*t)).mpr whole
  have hc := at_parameter q j (by rwa [jt])
  rw [jt] at hc
  refine ⟨j,by omega,?_,fun h => hc.1 ((rank _).mpr h),fun h => hc.2 (fun hh => h ((rank _).mp hh))⟩
  change q ∣ Nat.fib (6*j+12)
  rwa [show 6*j+12=6*t by omega]

/-- Necessary prime residue classes, selected by the rank modulo four. -/
theorem prime_rank_upper (q r j : ℕ) [Fact q.Prime] (hr : 0<r)
    (rank : ∀ n, q ∣ Nat.fib n ↔ r ∣ n) (hd : q ∣ step 1 j) :
    let x : ZMod q := start 1 j
    x=2 ∨ (r%2=1 ∧ x= -2) ∨ (r%4=2 ∧ 5*x=14) ∨ (r%4=0 ∧ 5*x= -14) := by
  let t := j+2
  let x : ZMod q := start 1 j
  have whole : q ∣ Nat.fib (6*t) := by
    change q ∣ Nat.fib (6*j+12) at hd
    rwa [show 6*t=6*j+12 by dsimp [t]; omega]
  obtain ⟨h,eq⟩ := (rank _).mp whole
  have eq' : 6*t=r*h := eq
  obtain ⟨a,b,c⟩ := rank_parities r h t eq'
  have half : q ∣ Nat.fib (3*t) ↔ 2 ∣ h := (rank _).trans (half_divides hr eq')
  have raw := at_parameter q j whole
  change (q ∣ Nat.fib (3*t) → x=2*(if t%2=0 then 1 else -1)) ∧
    (¬q ∣ Nat.fib (3*t) → 5*x= -14*(if t%2=0 then 1 else -1)) at raw
  change x=2 ∨ (r%2=1 ∧ x= -2) ∨ (r%4=2 ∧ 5*x=14) ∨ (r%4=0 ∧ 5*x= -14)
  by_cases eh : h%2=0
  · have ax := raw.1 (half.mpr (Nat.dvd_of_mod_eq_zero eh))
    by_cases et : t%2=0
    · exact Or.inl (by simpa [et] using ax)
    · refine Or.inr (Or.inl ⟨a eh (by omega),?_⟩)
      simpa [et] using ax
  · have ax := raw.2 (fun h0 => eh (Nat.mod_eq_zero_of_dvd (half.mp h0)))
    by_cases et : t%2=0
    · refine Or.inr (Or.inr (Or.inr ⟨c (by omega) et,?_⟩))
      simpa [et] using ax
    · refine Or.inr (Or.inr (Or.inl ⟨b (by omega) (by omega),?_⟩))
      simpa [et] using ax


/-- The residue 2 is attained at arbitrarily large parameters for every rank. -/
theorem primary_residue (q r B : ℕ) [Fact q.Prime] (hr : 0<r)
    (rank : ∀ n, q ∣ Nat.fib n ↔ r ∣ n) :
    ∃ j>B, q ∣ step 1 j ∧ (start 1 j:ZMod q)=2 := by
  let u:=B+3
  let t:=r*(2*u)
  have large : B+2<t := by
    have h := Nat.le_mul_of_pos_left (2*u) hr
    dsimp [t,u] at *
    omega
  have full : r ∣ 6*t := ⟨6*(2*u),by dsimp [t]; ring⟩
  have half : r ∣ 3*t := ⟨3*(2*u),by dsimp [t]; ring⟩
  have even : t%2=0 := Nat.mod_eq_zero_of_dvd ⟨r*u,by dsimp [t]; ring⟩
  obtain ⟨j,hj,div,yes,_⟩ := realize_parameter q r t B rank large full
  exact ⟨j,hj,div,by simpa [even] using yes half⟩

/-- Every prime rank also attains its signed second residue at arbitrarily
large parameters. Equivalent linear equations include primes 2 and 5. -/
theorem secondary_residue (q r B : ℕ) [Fact q.Prime] (hr : 0<r)
    (rank : ∀ n, q ∣ Nat.fib n ↔ r ∣ n) :
    ∃ j>B, q ∣ step 1 j ∧
      (r%2=1 → (start 1 j:ZMod q)= -2) ∧
      (r%4=2 → 5*(start 1 j:ZMod q)=14) ∧
      (r%4=0 → 5*(start 1 j:ZMod q)= -14) := by
  let u := 2*(B+3)+1
  have odd_u : u%2=1 := by dsimp [u]; omega
  by_cases er : r%2=0
  · obtain ⟨s,rs⟩ := Nat.dvd_of_mod_eq_zero er
    have hs : 0<s := by omega
    let t:=s*u
    have large : B+2<t := by
      have h := Nat.le_mul_of_pos_left u hs
      dsimp [t,u] at *
      omega
    have full : r ∣ 6*t := ⟨3*u,by rw [rs]; dsimp [t]; ring⟩
    have not_half : ¬r ∣ 3*t := by
      rintro ⟨v,hv⟩
      have impossible : 3*u=2*v := Nat.eq_of_mul_eq_mul_left hs (by
        calc
          s*(3*u)=3*t := by dsimp [t]; ring
          _ = r*v := hv
          _ = s*(2*v) := by rw [rs]; ring)
      dsimp [u] at impossible
      omega
    have tm : t%2=s%2 := by
      change s*u%2=s%2
      rw [Nat.mul_mod,odd_u]
      simp
    obtain ⟨j,hj,div,_,no⟩ := realize_parameter q r t B rank large full
    have ax:=no not_half
    refine ⟨j,hj,div,by omega,?_,?_⟩
    · intro h
      have et : t%2 ≠ 0 := by omega
      simpa [et] using ax
    · intro h
      have et : t%2=0 := by omega
      simpa [et] using ax
  · let t:=r*u
    have large : B+2<t := by
      have h := Nat.le_mul_of_pos_left u hr
      dsimp [t,u] at *
      omega
    have full : r ∣ 6*t := ⟨6*u,by dsimp [t]; ring⟩
    have half : r ∣ 3*t := ⟨3*u,by dsimp [t]; ring⟩
    have et : t%2≠0 := by
      change r*u%2≠0
      rw [Nat.mul_mod,odd_u]
      simp [er]
    obtain ⟨j,hj,div,yes,_⟩ := realize_parameter q r t B rank large full
    exact ⟨j,hj,div,fun _ => by simpa [et] using yes half,by omega,by omega⟩


private theorem five_ne_zero_of_even_rank (q r : ℕ) (rank : ∀ n, q ∣ Nat.fib n ↔ r ∣ n)
    (even : r%2=0) : (5:ZMod q)≠0 := by
  intro h
  have q5 : q ∣ 5 := (ZMod.natCast_eq_zero_iff 5 q).mp (by simpa using h)
  have d5 : r ∣ 5 := (rank 5).mp (by simpa [show Nat.fib 5=5 by decide] using q5)
  have contra : 2 ∣ 5 := dvd_trans (Nat.dvd_of_mod_eq_zero even) d5
  omega

/-- Complete prime-residue classification, with arbitrarily large genuine
six-family parameters realizing every permitted residue. -/
theorem exact_prime_residue_table (q r : ℕ) [Fact q.Prime] (hr : 0<r)
    (rank : ∀ n, q ∣ Nat.fib n ↔ r ∣ n) (x : ZMod q) :
    (∀ B : ℕ, ∃ j>B, q ∣ step 1 j ∧ (start 1 j:ZMod q)=x) ↔
    x=2 ∨ (r%2=1 ∧ x= -2) ∨ (r%4=2 ∧ 5*x=14) ∨ (r%4=0 ∧ 5*x= -14) := by
  constructor
  · intro h
    obtain ⟨j,_,div,hx⟩ := h 0
    have upper := prime_rank_upper q r j hr rank div
    dsimp only at upper
    rwa [hx] at upper
  · intro h B
    rcases h with hx | rest
    · obtain ⟨j,hj,hd,hit⟩ := primary_residue q r B hr rank
      exact ⟨j,hj,hd,hit.trans hx.symm⟩
    · obtain ⟨j,hj,hd,odd,two,four⟩ := secondary_residue q r B hr rank
      refine ⟨j,hj,hd,?_⟩
      rcases rest with ⟨hrx,hx⟩ | ⟨hrx,hx⟩ | ⟨hrx,hx⟩
      · exact (odd hrx).trans hx.symm
      · exact mul_left_cancel₀ (five_ne_zero_of_even_rank q r rank (by omega))
          ((two hrx).trans hx.symm)
      · exact mul_left_cancel₀ (five_ne_zero_of_even_rank q r rank (by omega))
          ((four hrx).trans hx.symm)

/-- Every prime admits a rank with this exact modular description. -/
theorem all_prime_offset_classes (q : ℕ) [prime : Fact q.Prime] :
    ∃ r>0, (∀ n : ℕ, q ∣ Nat.fib n ↔ r ∣ n) ∧ ∀ x : ZMod q,
      (∀ B : ℕ, ∃ j>B, q ∣ step 1 j ∧ (start 1 j:ZMod q)=x) ↔
        x=2 ∨ (r%2=1 ∧ x= -2) ∨ (r%4=2 ∧ 5*x=14) ∨ (r%4=0 ∧ 5*x= -14) := by
  obtain ⟨r,hr,rank⟩ := fibonacci_rank q prime.out.ne_zero
  exact ⟨r,hr,rank,exact_prime_residue_table q r hr rank⟩

/-- For each prime at least five there are exactly two distinct starting
residues. Both occur beyond every prescribed parameter bound. -/
theorem exactly_two_prime_offset_classes (q : ℕ) [prime : Fact q.Prime] (large : 5≤q) :
    ∃ b : ZMod q, b≠2 ∧ ∀ x : ZMod q,
      (∀ B : ℕ, ∃ j>B, q ∣ step 1 j ∧ (start 1 j:ZMod q)=x) ↔ x=2 ∨ x=b := by
  obtain ⟨r,hr,rank⟩ := fibonacci_rank q prime.out.ne_zero
  obtain ⟨j,_,_,odd,two,four⟩ := secondary_residue q r 0 hr rank
  let b : ZMod q := start 1 j
  let alt := fun x : ZMod q =>
    (r%2=1 ∧ x= -2) ∨ (r%4=2 ∧ 5*x=14) ∨ (r%4=0 ∧ 5*x= -14)
  have hb : alt b := by
    rcases (show r%2=1 ∨ r%4=2 ∨ r%4=0 by omega) with h|h|h
    · exact Or.inl ⟨h,odd h⟩
    · exact Or.inr (Or.inl ⟨h,two h⟩)
    · exact Or.inr (Or.inr ⟨h,four h⟩)
  have four_ne : (4:ZMod q)≠0 := by
    intro h
    have dv : q ∣ 4 := (ZMod.natCast_eq_zero_iff 4 q).mp (by simpa using h)
    have le := Nat.le_of_dvd (by decide : 0<4) dv
    omega
  have twentyfour_ne : (24:ZMod q)≠0 := by
    intro h
    have dv : q ∣ 24 := (ZMod.natCast_eq_zero_iff 24 q).mp (by simpa using h)
    have le := Nat.le_of_dvd (by decide : 0<24) dv
    have hp : q.Prime := prime.out
    interval_cases q <;> norm_num at *
  have distinct : b≠2 := by
    intro eq
    have h : alt 2 := eq ▸ hb
    rcases h with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩
    · apply four_ne
      linear_combination h
    · apply four_ne
      linear_combination -h
    · apply twentyfour_ne
      linear_combination h
  refine ⟨b,distinct,?_⟩
  intro x
  rw [exact_prime_residue_table q r hr rank x]
  change (x=2 ∨ alt x) ↔ x=2 ∨ x=b
  constructor
  · rintro (h|h)
    · exact Or.inl h
    · right
      rcases h with ⟨s,h⟩|⟨s,h⟩|⟨s,h⟩
      · exact h.trans (odd s).symm
      · exact mul_left_cancel₀ (five_ne_zero_of_even_rank q r rank (by omega))
          (h.trans (two s).symm)
      · exact mul_left_cancel₀ (five_ne_zero_of_even_rank q r rank (by omega))
          (h.trans (four s).symm)
  · rintro (h|rfl)
    · exact Or.inl h
    · exact Or.inr hb

#print axioms exactly_two_prime_offset_classes

#print axioms exact_prime_residue_table
#print axioms all_prime_offset_classes

#print axioms primary_residue
#print axioms secondary_residue

#print axioms prime_rank_upper
#print axioms fibonacci_rank
#print axioms exact_local_equations
end A154258.MaximumCommonPrime
