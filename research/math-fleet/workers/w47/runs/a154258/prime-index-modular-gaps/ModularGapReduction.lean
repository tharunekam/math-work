import ModularGapArithmetic

set_option autoImplicit false

namespace A154258.ModularGap.Reduction

open Nat
open A154258.ModularGap.Arithmetic

theorem translate_zero (R : Type*) [CommRing R] (l : ℕ) (hz : (fib l : R) = 0) :
    ∀ n, (fib (l+n):R) = (fib (l+1):R)*(fib n:R)
  | 0 => by simp [hz]
  | 1 => by simp
  | n+2 => by
    have h := cast_fib_succ_succ R (l+n)
    change (fib (l+n+2):R) = (fib (l+1):R)*(fib (n+2):R)
    have next := translate_zero R l hz (n+1)
    change (fib (l+n+1):R) = (fib (l+1):R)*(fib (n+1):R) at next
    rw [h, translate_zero R l hz n, next, cast_fib_succ_succ R n]
    ring

/-- Backward Fibonacci recurrence at a zero of the sequence. -/
theorem reflected_value (R : Type*) [CommRing R] (l : ℕ) (hz : (fib l : R) = 0) :
    ∀ i, i ≤ l → (fib (l-i):R) = (-1:R)^(i+1)*(fib (l+1):R)*(fib i:R)
  | 0, _ => by simp [hz]
  | 1, h => by
    have hf := cast_fib_succ_succ R (l-1)
    rw [show l-1+2=l+1 by omega, show l-1+1=l by omega, hz, add_zero] at hf
    rw [hf, Nat.fib_one, Nat.cast_one]
    ring
  | i+2, h => by
    have hf := cast_fib_succ_succ R (l-(i+2))
    rw [show l-(i+2)+2=l-i by omega, show l-(i+2)+1=l-(i+1) by omega] at hf
    have hb : (fib (l-(i+2)):R) = (fib (l-i):R) - (fib (l-(i+1)):R) :=
      eq_sub_iff_add_eq.mpr hf.symm
    rw [hb, reflected_value R l hz i (by omega), reflected_value R l hz (i+1) (by omega),
        cast_fib_succ_succ R i]
    simp only [pow_succ]
    ring

theorem neg_one_power_sign (R : Type*) [CommRing R] (i : ℕ) :
    (-1:R)^i = 1 ∨ (-1:R)^i = -1 := by
  induction i with
  | zero => exact Or.inl (pow_zero _)
  | succ i ih =>
    rcases ih with h | h
    · right
      rw [pow_succ,h,one_mul]
    · left
      rw [pow_succ,h]
      ring

theorem signed_reflection (R : Type*) [CommRing R] (l i : ℕ)
    (hz : (fib l:R) = 0) (hi : i ≤ l) :
    (fib (l+1):R)*(fib i:R) = (fib (l-i):R) ∨
    (fib (l+1):R)*(fib i:R) = -(fib (l-i):R) := by
  have hf := reflected_value R l hz i hi
  rcases neg_one_power_sign R (i+1) with h | h
  · left
    simpa only [h, one_mul] using hf.symm
  · right
    rw [hf, h]
    ring

theorem all_ordinary_signed (R : Type*) [CommRing R] (l : ℕ) (hl : 0<l)
    (hz : (fib l:R)=0) (n : ℕ) :
    ∃ i ≤ l, (fib n:R)=(fib i:R) ∨ (fib n:R)=-(fib i:R) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ l
    · exact ⟨n,hn,Or.inl rfl⟩
    · obtain ⟨i,hi,hval⟩ := ih (n-l) (by omega)
      have ht := translate_zero R l hz (n-l)
      rw [show l+(n-l)=n by omega] at ht
      have href := signed_reflection R l i hz hi
      refine ⟨l-i, by omega, ?_⟩
      rcases hval with hv | hv
      · rw [ht,hv]
        exact href
      · rw [ht,hv,mul_neg]
        rcases href with h | h
        · exact Or.inr (congrArg Neg.neg h)
        · exact Or.inl (by rw [h,neg_neg])

theorem coefficient_square (R : Type*) [CommRing R] (l : ℕ) (hz : (fib l:R)=0) :
    (fib (l+1):R)^2 = (-1:R)^l := by
  simpa only [hz, zero_mul, zero_pow (by decide : 2≠0), sub_zero] using cassini R l

theorem reflected_square (R : Type*) [CommRing R] (l i : ℕ)
    (hz : (fib l:R)=0) (hi : i≤l) :
    (fib (l-i):R)^2 = (-1:R)^l*(fib i:R)^2 := by
  have hc := coefficient_square R l hz
  rcases signed_reflection R l i hz hi with h | h
  · calc
      _ = ((fib (l+1):R)*(fib i:R))^2 := congrArg (fun z:R=>z^2) h.symm
      _ = _ := by rw [mul_pow, hc]
  · have h' : (fib (l-i):R) = -((fib (l+1):R)*(fib i:R)) := by rw [h,neg_neg]
    rw [h', neg_sq, mul_pow, hc]

theorem actual_ordinary_signed {l : ℕ} (hl : 0<l) (n : ℕ) :
    ∃ i ≤ l, (fib n:ZMod (fib l))=(fib i:ZMod (fib l)) ∨
               (fib n:ZMod (fib l))=-(fib i:ZMod (fib l)) :=
  all_ordinary_signed (ZMod (fib l)) l hl ((ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)) n

theorem half_squared_odd (k n : ℕ) :
    ∃ j ≤ k, (fib n:ZMod (fib (2*k+1)))^2=(fib j:ZMod (fib (2*k+1)))^2 ∨
             (fib n:ZMod (fib (2*k+1)))^2=-(fib j:ZMod (fib (2*k+1)))^2 := by
  let l := 2*k+1
  let R := ZMod (fib l)
  have hz : (fib l:R)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
  obtain ⟨i,hi,hh⟩ := all_ordinary_signed R l (by dsimp [l]; omega) hz n
  have hval : (fib n:R)^2=(fib i:R)^2 := by
    rcases hh with h | h
    · rw [h]
    · rw [h,neg_sq]
  by_cases hk : i ≤ k
  · exact ⟨i,hk,Or.inl hval⟩
  · have hlower : l-i ≤ k := by dsimp [l] at *; omega
    have hs := reflected_square R l i hz hi
    have hsign : (-1:R)^l = -1 := by
      dsimp [l]
      rw [pow_succ,pow_mul,show (-1:R)^2=1 by ring,one_pow,one_mul]
    refine ⟨l-i,hlower,Or.inr ?_⟩
    rw [hs,hsign,hval]
    ring

theorem half_squared_even (k n : ℕ) (hk : 0<k) :
    ∃ j ≤ k, (fib n:ZMod (fib (2*k)))^2=(fib j:ZMod (fib (2*k)))^2 := by
  let l := 2*k
  let R := ZMod (fib l)
  have hz : (fib l:R)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
  obtain ⟨i,hi,hh⟩ := all_ordinary_signed R l (by dsimp [l]; omega) hz n
  have hval : (fib n:R)^2=(fib i:R)^2 := by
    rcases hh with h | h
    · rw [h]
    · rw [h,neg_sq]
  by_cases hb : i≤k
  · exact ⟨i,hb,hval⟩
  · have hlower : l-i ≤ k := by dsimp [l] at *; omega
    have hs := reflected_square R l i hz hi
    have hsign : (-1:R)^l = 1 := by
      dsimp [l]
      rw [pow_mul,show (-1:R)^2=1 by ring,one_pow]
    refine ⟨l-i,hlower,?_⟩
    rw [hs,hsign,one_mul,hval]

theorem signed_factor_at_succ (R : Type*) [CommRing R] (i : ℕ) :
    (-1:R)^(i+1) = if i%2=0 then -1 else 1 := by
  have h2 : (-1:R)^2=1 := by ring
  by_cases hp : i%2=0
  · rw [if_pos hp,show i+1=2*(i/2)+1 by omega,pow_succ,pow_mul,h2,one_pow,one_mul]
  · rw [if_neg hp,show i+1=2*(i/2+1) by omega,pow_mul,h2,one_pow]

theorem ordinary_even_with_parity (k n : ℕ) (hk : 0<k) :
    ∃ i ≤ 2*k, (fib n:ZMod (fib (2*k)))=(fib i:ZMod (fib (2*k))) ∨
      (i%2=0 ∧ (fib n:ZMod (fib (2*k)))=-(fib i:ZMod (fib (2*k)))) := by
  let l := 2*k
  let R := ZMod (fib l)
  have hz : (fib l:R)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n≤l
    · exact ⟨n,hn,Or.inl rfl⟩
    · have hl : 0<l := by dsimp [l]; omega
      obtain ⟨i,hi,hh⟩ := ih (n-l) (by omega)
      have ht := translate_zero R l hz (n-l)
      rw [show l+(n-l)=n by omega] at ht
      have href := reflected_value R l hz i hi
      rw [signed_factor_at_succ] at href
      refine ⟨l-i, by dsimp [l]; omega, ?_⟩
      rcases hh with hpos | ⟨heven,hneg⟩
      · by_cases heven : i%2=0
        · right
          refine ⟨by dsimp [l]; omega, ?_⟩
          rw [if_pos heven] at href
          rw [ht,hpos,href]
          ring
        · left
          rw [if_neg heven,one_mul] at href
          exact ht.trans ((congrArg (fun z:R=>(fib (l+1):R)*z) hpos).trans href.symm)
      · left
        rw [if_pos heven] at href
        rw [ht,hneg,href]
        ring

abbrev Residue (index : ℕ) := ZMod (fib index)

def signed {R : Type*} [Neg R] (positive : Bool) (x : R) : R :=
  if positive then x else -x

def shift (index s t : ℕ) : Residue index := (fib s:Residue index)+(fib t:Residue index)^2

theorem all_odd_shifts (k s t : ℕ) :
    ∃ i ≤ 2*k+1, ∃ j ≤ k, ∃ u v : Bool, shift (2*k+1) s t =
      signed u (fib i:Residue (2*k+1)) + signed v ((fib j:Residue (2*k+1))^2) := by
  obtain ⟨i,hi,hh⟩ := actual_ordinary_signed (l:=2*k+1) (by omega) s
  obtain ⟨j,hj,hs⟩ := half_squared_odd k t
  rcases hh with hh | hh <;> rcases hs with hs | hs
  · exact ⟨i,hi,j,hj,true,true, by simp [shift,signed,hh,hs]⟩
  · exact ⟨i,hi,j,hj,true,false, by simp [shift,signed,hh,hs]⟩
  · exact ⟨i,hi,j,hj,false,true, by simp [shift,signed,hh,hs]⟩
  · exact ⟨i,hi,j,hj,false,false, by simp [shift,signed,hh,hs]⟩

theorem all_even_shifts (k s t : ℕ) (hk : 0<k) :
    ∃ i ≤ 2*k, ∃ j ≤ k, ∃ u : Bool, (u=false → i%2=0) ∧
      shift (2*k) s t = signed u (fib i:Residue (2*k)) + (fib j:Residue (2*k))^2 := by
  obtain ⟨i,hi,hh⟩ := ordinary_even_with_parity k s hk
  obtain ⟨j,hj,hs⟩ := half_squared_even k t hk
  rcases hh with hh | ⟨hpar,hh⟩
  · exact ⟨i,hi,j,hj,true,by simp,by simp [shift,signed,hh,hs]⟩
  · exact ⟨i,hi,j,hj,false,fun _=>hpar,by simp [shift,signed,hh,hs]⟩

theorem available_negative_odd (k i : ℕ) :
    (fib ((2*k+1)+((2*k+1)+i)):Residue (2*k+1)) = -(fib i:Residue (2*k+1)) ∧
    (fib ((2*k+1)+i):Residue (2*k+1))^2 = -(fib i:Residue (2*k+1))^2 := by
  let l := 2*k+1
  let R := Residue l
  have hz : (fib l:R)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
  have hc := coefficient_square R l hz
  have hsign : (-1:R)^l=-1 := by
    dsimp [l]
    rw [pow_succ,pow_mul,show (-1:R)^2=1 by ring,one_pow,one_mul]
  rw [hsign] at hc
  change (fib (l+(l+i)):R)=-(fib i:R) ∧ (fib (l+i):R)^2=-(fib i:R)^2
  rw [translate_zero R l hz (l+i),translate_zero R l hz i]
  constructor
  · calc
      _=(fib (l+1):R)^2*(fib i:R) := by ring
      _=_ := by rw [hc]; ring
  · rw [mul_pow,hc]
    ring

theorem available_negative_even (k i : ℕ) (hi : i≤2*k) (hp : i%2=0) :
    (fib ((2*k)+(2*k-i)):Residue (2*k)) = -(fib i:Residue (2*k)) := by
  let l := 2*k
  let R := Residue l
  have hz : (fib l:R)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
  have hc := coefficient_square R l hz
  have hsign : (-1:R)^l=1 := by
    dsimp [l]
    rw [pow_mul,show (-1:R)^2=1 by ring,one_pow]
  rw [hsign] at hc
  have href := reflected_value R l hz i hi
  rw [signed_factor_at_succ,if_pos hp] at href
  change (fib (l+(l-i)):R)=-(fib i:R)
  rw [translate_zero R l hz (l-i),href]
  calc
    _=-((fib (l+1):R)^2)*(fib i:R) := by ring
    _=_ := by rw [hc]; ring

#print axioms all_odd_shifts
#print axioms all_even_shifts
#print axioms available_negative_odd
#print axioms available_negative_even

#print axioms reflected_value
#print axioms actual_ordinary_signed
#print axioms half_squared_odd
#print axioms half_squared_even

end A154258.ModularGap.Reduction
