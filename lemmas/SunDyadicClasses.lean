import Init

namespace SunDyadicClasses

private theorem cast_pow (a k : Nat) : ((a^k : Nat) : Int) = (a:Int)^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Nat.pow_succ,Int.pow_succ,ih]

/-- At the s-th squaring, precisely the bit s+d+2 changes. -/
theorem bit_step_general (d s : Nat) :
    ∃ z : Int, (1+(2:Int)^(d+2))^(2^s) = 1 + (2 : Int)^(s+(d+2))*(2*z+1) := by
  induction s with
  | zero => exact ⟨0, by simp [Int.pow_one]⟩
  | succ s ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z+(2:Int)^s*(2:Int)^d*(2*z+1)^2, ?_⟩
    rw [Nat.pow_succ 2 s, Int.pow_mul, hz]
    have scale : (2:Int)^(s+(d+2))=4*(2:Int)^s*(2:Int)^d := by
      rw [Int.pow_add 2 s (d+2),Int.pow_add 2 d 2]; grind
    have nextScale : (2:Int)^(s+1+(d+2))=(2:Int)^(s+(d+2))*2 := by
      rw [show s+1+(d+2)=s+(d+2)+1 by omega,Int.pow_succ]
    rw [nextScale,scale]
    grind

private theorem power_of_odd {a : Int} (h : ∃ w : Int, a=2*w+1) (b : Nat) :
    ∃ v : Int, a^b = 2*v+1 := by
  obtain ⟨w,rfl⟩ := h
  induction b with
  | zero => exact ⟨0,by simp [Int.pow_zero]⟩
  | succ b ih =>
    obtain ⟨v,h⟩ := ih
    exact ⟨v+w+2*v*w, by rw [Int.pow_succ,h];grind⟩

private theorem lift_bits {c a D : Nat} (hc : c%2^D=1)
    (odd : ∀ b : Nat, ∃ v : Int, (a:Int)^b=2*v+1)
    (bit : ∀ s : Nat, ∃ z : Int, (a:Int)^(2^s)=1+(2:Int)^(s+D)*(2*z+1))
    (s : Nat) :
    ∃ b < 2^s, ∃ t : Int, (a:Int)^b = c + (2:Int)^(s+D)*t := by
  induction s with
  | zero =>
    let q := c/2^D
    have h : 1+2^D*q=c := by simpa [q,hc] using Nat.mod_add_div c (2^D)
    have casted := congrArg Int.ofNat h
    change (1:Int)+((2^D:Nat):Int)*(q:Int) = (c:Int) at casted
    rw [cast_pow] at casted
    change (1:Int)+(2:Int)^D*(q:Int) = (c:Int) at casted
    refine ⟨0, by decide, -(q:Int), ?_⟩
    simp only [Int.pow_zero, Nat.zero_add]
    grind
  | succ s ih =>
    obtain ⟨b, hb, t, eqn⟩ := ih
    have scale : (2:Int)^(s+1+D) = (2:Int)^(s+D)*2 := by
      rw [show s+1+D=s+D+1 by omega,Int.pow_succ]
    by_cases even : t%2=0
    · refine ⟨b, by rw [Nat.pow_succ]; omega, t/2, ?_⟩
      calc
        (a:Int)^b = c+(2:Int)^(s+D)*t := eqn
        _ = c+(2:Int)^(s+1+D)*(t/2) := by
          rw [scale,Int.mul_assoc,show 2*(t/2)=t by omega]
    · obtain ⟨z,hz⟩ := bit s
      obtain ⟨v,hv⟩ := odd b
      refine ⟨b+2^s, by rw [Nat.pow_succ]; omega, t/2+2*v*z+v+z+1, ?_⟩
      calc
        (a:Int)^(b+2^s) = (a:Int)^b*(1+(2:Int)^(s+D)*(2*z+1)) := by rw [Int.pow_add,hz]
        _ = (a:Int)^b + (2:Int)^(s+D)*((a:Int)^b*(2*z+1)) := by grind
        _ = (c+(2:Int)^(s+D)*t)+(2:Int)^(s+D)*((a:Int)^b*(2*z+1)) := by rw [← eqn]
        _ = (c+(2:Int)^(s+D)*t)+(2:Int)^(s+D)*((2*v+1)*(2*z+1)) := by rw [hv]
        _ = c+(2:Int)^(s+1+D)*(t/2+2*v*z+v+z+1) := by
          rw [scale]
          have tt : t=2*(t/2)+1 := by omega
          conv => lhs; lhs; rhs; rhs; rw [tt]
          grind

/-- Precision and exponent range for the generator of the subgroup of units
congruent to one modulo 2^(d+2). -/
theorem generator_at_precision (d : Nat) {c : Nat} (hc : c%2^(d+2)=1) (s : Nat) :
    ∃ b < 2^s, (1+2^(d+2))^b%2^(s+(d+2))=c%2^(s+(d+2)) := by
  let a := 1+2^(d+2)
  have natBase : (a : Int) = 1+(2:Int)^(d+2) := by
    change (1:Int)+((2^(d+2):Nat):Int)= _
    rw [cast_pow]
    rfl
  have odd (b : Nat) : ∃ v : Int, (a:Int)^b = 2*v+1 := by
    apply power_of_odd
    exact ⟨(2:Int)^(d+1), by rw [natBase,Int.pow_succ 2 (d+1)];grind⟩
  have liftStep (t : Nat) : ∃ z : Int, (a:Int)^(2^t)=1+(2:Int)^(t+(d+2))*(2*z+1) := by
    rw [natBase]
    exact bit_step_general d t
  obtain ⟨b,hb,t,eqn⟩ := lift_bits hc odd liftStep s
  refine ⟨b,hb,Int.ofNat_inj.mp ?_⟩
  change ((a^b : Nat) : Int) % ((2^(s+(d+2)) : Nat) : Int) =
    (c:Int) % ((2^(s+(d+2)) : Nat) : Int)
  rw [cast_pow,cast_pow]
  change (a : Int)^b%(2 : Int)^(s+(d+2))=(c : Int)%(2 : Int)^(s+(d+2))
  rw [eqn]
  simp

theorem generator (d : Nat) {c : Nat} (hc : c%2^(d+2)=1) (r : Nat) :
    ∃ b < 2^r, (1+2^(d+2))^b%2^r=c%2^r := by
  obtain ⟨b,hb,hr⟩ := generator_at_precision d hc r
  refine ⟨b,hb,?_⟩
  have hd : 2^r ∣ 2^(r+(d+2)) := Nat.pow_dvd_pow 2 (by omega)
  calc
    _ = (1+2^(d+2))^b%2^(r+(d+2))%2^r := (Nat.mod_mod_of_dvd _ hd).symm
    _ = c%2^(r+(d+2))%2^r := congrArg (·%2^r) hr
    _ = _ := Nat.mod_mod_of_dvd _ hd

theorem bit_step (s : Nat) :
    ∃ z : Int, (9 : Int)^(2^s) = 1 + (2 : Int)^(s+3)*(2*z+1) := bit_step_general 1 s

theorem covers_at_precision {c : Nat} (hc : c%8=1) (s : Nat) :
    ∃ b < 2^s, 9^b%2^(s+3)=c%2^(s+3) := generator_at_precision 1 hc s

theorem covers {c : Nat} (hc : c%8=1) (r : Nat) :
    ∃ b < 2^r, 9^b%2^r=c%2^r := generator 1 hc r

theorem five {c : Nat} (hc : c%4=1) (r : Nat) :
    ∃ b < 2^r, 5^b%2^r=c%2^r := generator 0 hc r

/-- A convenient common period for powers of five modulo any dyadic modulus. -/
theorem five_period (r : Nat) : 5^(2^r)%2^r=1%2^r := by
  obtain ⟨z,h⟩ := bit_step_general 0 r
  change (5:Int)^(2^r)=1+(2:Int)^(r+2)*(2*z+1) at h
  rw [Int.pow_add 2 r 2,Int.mul_assoc] at h
  apply Int.ofNat_inj.mp
  change ((5^(2^r) : Nat) : Int) % ((2^r : Nat) : Int) =
    (1:Int) % ((2^r : Nat) : Int)
  rw [cast_pow,cast_pow]
  change (5:Int)^(2^r)%(2:Int)^r=1%(2:Int)^r
  rw [h]
  simp

private theorem mul_congr {a b m : Nat} (h : a%m=b%m) (x : Nat) :
    x*a%m=x*b%m := by rw [Nat.mul_mod x a,h,← Nat.mul_mod]

/-- Multiplication by powers of five moves between any two residues equal
to one modulo four. The exponent is bounded solely by the precision. -/
theorem five_action {u v : Nat} (hu : u%4=1) (hv : v%4=1) (r : Nat) :
    ∃ b < 2^r, (5^b*u)%2^r=v%2^r := by
  obtain ⟨i,hi,ei⟩ := five hu r
  obtain ⟨j,hj,ej⟩ := five hv r
  have choose : ∃ t < 2^r, t+i=j ∨ t+i=2^r+j := by
    by_cases h : i ≤ j
    · exact ⟨j-i,by omega,Or.inl (by omega)⟩
    · exact ⟨2^r+j-i,by omega,Or.inr (by omega)⟩
  obtain ⟨t,ht,offset⟩ := choose
  refine ⟨t,ht,?_⟩
  calc
    _ = (5^t*5^i)%2^r := mul_congr ei.symm _
    _ = 5^(t+i)%2^r := by rw [Nat.pow_add]
    _ = 5^j%2^r := by
      rcases offset with eq | eq
      · rw [eq]
      · rw [eq,Nat.pow_add,Nat.mul_comm]
        simpa using mul_congr (five_period r) (5^j)
    _ = _ := ej

/-- An odd square can be replaced by the square of a power of three in every
specified residue class modulo a power of two. -/
theorem odd_squares {a : Nat} (odd : a%2=1) (r : Nat) :
    ∃ b < 2^r, 9^b%2^r=a^2%2^r := by
  apply covers
  rw [Nat.pow_mod]
  have options : a%8=1 ∨ a%8=3 ∨ a%8=5 ∨ a%8=7 := by omega
  rcases options with h|h|h|h <;> rw [h] <;> decide

end SunDyadicClasses
