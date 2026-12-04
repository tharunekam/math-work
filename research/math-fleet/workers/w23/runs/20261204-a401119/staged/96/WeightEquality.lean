import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.WeightProjection
import FleetResearch.W23.A401119.WeightOrbit
import FleetResearch.W23.A401119.WeightCarry
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K] [CharP K 2]

theorem as_square_add (a b : K) : (a+b)^2=a^2+b^2 := by
  change (a+b)^(2^1)=a^(2^1)+b^(2^1)
  rw [add_pow_char_pow]

theorem asTraceSum_shift (n : ℕ) (x : K) :
    (asTraceSum n x)^2+x=asTraceSum (n+1) x := by
  induction n with
  | zero => simp [asTraceSum]
  | succ n ih =>
    calc
      (asTraceSum (n+1) x)^2+x=
          ((asTraceSum n x)^2+x)+x^(2^(n+1)) := by
        rw [asTraceSum_succ,as_square_add,as_frob_succ]
        ring
      _ = _ := by rw [ih,asTraceSum_succ (n+1)]

theorem asTraceSum_artinSchreier (n : ℕ) (x : K) :
    asTraceSum n (x^2+x)=x^(2^n)+x := by
  induction n with
  | zero => simp [asTraceSum,CharTwo.add_self_eq_zero]
  | succ n ih =>
    calc
      asTraceSum (n+1) (x^2+x)=((x^(2^n)+x)^2)+(x^2+x) := by
        rw [←asTraceSum_shift,ih]
      _ = (x^(2^(n+1))+(x^2+x^2))+x := by
        rw [as_square_add,as_frob_succ]
        ring
      _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]

def asWeighted (a β : K) : ℕ → K
  | 0 => 0
  | n+1 => asWeighted a β n + asTraceSum n β * a^(2^n)

theorem as_weight_step {W B T b X : K} (ih : W^2+W=B*X+b*T^2) :
    (W+B*X)^2+(W+B*X)=(B^2+b)*X^2+b*(T+X)^2 := by
  have hcancel (u v : K) : (u+v)+u=v := by
    rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  calc
    (W+B*X)^2+(W+B*X)=((W^2+W)+B*X)+(B*X)^2 := by rw [as_square_add]; ring
    _ = b*T^2+B^2*X^2 := by rw [ih,hcancel,mul_pow]
    _ = (B^2*X^2+b*T^2)+(b*X^2+b*X^2) := by
      rw [CharTwo.add_self_eq_zero,add_zero,add_comm]
    _ = (B^2+b)*X^2+b*(T+X)^2 := by rw [as_square_add]; ring

theorem asWeighted_artinSchreier (a β : K) (n : ℕ) :
    (asWeighted a β n)^2+asWeighted a β n=
      asTraceSum n β*a^(2^n)+β*(asTraceSum n a)^2 := by
  induction n with
  | zero => simp [asWeighted,asTraceSum]
  | succ n ih =>
    have hs:=as_weight_step ih
    rw [asTraceSum_shift,as_frob_succ,←asTraceSum_succ] at hs
    exact hs

theorem exists_artinSchreier_iff_trace_zero {n : ℕ} {β : K}
    (hfix : ∀ x : K, x^(2^n)=x) (hβ : asTraceSum n β=1) (a : K) :
    (∃ y : K, y^2+y=a) ↔ asTraceSum n a=0 := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [asTraceSum_artinSchreier,hfix,CharTwo.add_self_eq_zero]
  · intro ha
    refine ⟨asWeighted a β n,?_⟩
    rw [asWeighted_artinSchreier,hβ,hfix,ha]
    simp

theorem galoisField_artinSchreier_iff {n : ℕ} (hn : n≠0) (a : GaloisField 2 n) :
    (∃ y : GaloisField 2 n, y^2+y=a) ↔ asTraceSum n a=0 := by
  obtain ⟨β,hβ⟩ := Algebra.trace_surjective (ZMod 2) (GaloisField 2 n) 1
  have hβ' : asTraceSum n β=1 := by rw [←algebraMap_trace_eq_asTraceSum hn,hβ,map_one]
  apply exists_artinSchreier_iff_trace_zero (β:=β) _ hβ'
  intro x
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  rw [←GaloisField.card 2 n hn,Nat.card_eq_fintype_card,FiniteField.pow_card]

end

section

open OMA.S_oeis_a401119

theorem gf256_symbolic_basis : ∃ b t : GaloisField 2 8,
    b ^ 4 + b ^ 3 + b ^ 2 + b + 1 = 0 ∧ t ^ 2 + t = b := by
  obtain ⟨b, hb1, hb5⟩ := exists_nontrivial_fifth_root_256
  have hb : b ^ 4 + b ^ 3 + b ^ 2 + b + 1 = 0 := by
    have h : (b - 1) * (b ^ 4 + b ^ 3 + b ^ 2 + b + 1) = 0 := by
      calc
        _ = b ^ 5 - 1 := by ring
        _ = 0 := by rw [hb5, sub_self]
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hb1)
  have hfixed : b ^ (2 ^ 4) = b := by
    calc
      _ = (b ^ 5) ^ 3 * b := by ring
      _ = b := by rw [hb5, one_pow, one_mul]
  obtain ⟨t, ht⟩ := (galoisField_artinSchreier_iff (n := 8) (by decide) b).mpr
    (asTraceSum_double_of_fixed (m := 4) hfixed)
  exact ⟨b, t, hb, ht⟩

theorem six_fiber_of_three_pairs {K : Type*} [Field K] [CharP K 2] [Finite K]
    (d : ℕ) (y r s t : K)
    (hr : (r + 1) ^ d + r ^ d = y) (hs : (s + 1) ^ d + s ^ d = y)
    (ht : (t + 1) ^ d + t ^ d = y)
    (hrs : r ^ 2 + r ≠ s ^ 2 + s) (hrt : r ^ 2 + r ≠ t ^ 2 + t)
    (hst : s ^ 2 + s ≠ t ^ 2 + t) : 6 ≤ (differenceFiber d (1 : K) y).ncard := by
  classical
  let p := fun x : K => x ^ 2 + x
  have hchar : (2 : K) = 0 := by
    rw [← one_add_one_eq_two]
    exact CharTwo.add_self_eq_zero 1
  have hflip (x : K) : p (x + 1) = p x := by
    dsimp only [p]
    linear_combination (x + 1) * hchar
  have hself (x : K) : x ≠ x + 1 := by
    intro he
    exact zero_ne_one (add_left_cancel ((add_zero x).trans he))
  have hpairs (x y : K) (h : p x ≠ p y) :
      x ≠ y ∧ x ≠ y + 1 ∧ x + 1 ≠ y ∧ x + 1 ≠ y + 1 := by
    refine ⟨fun he => h (congrArg p he), fun he => h ((congrArg p he).trans (hflip y)),
      fun he => h ((hflip x).symm.trans (congrArg p he)), ?_⟩
    exact fun he => h ((hflip x).symm.trans ((congrArg p he).trans (hflip y)))
  obtain ⟨h02, h03, h12, h13⟩ := hpairs r s hrs
  obtain ⟨h04, h05, h14, h15⟩ := hpairs r t hrt
  obtain ⟨h24, h25, h34, h35⟩ := hpairs s t hst
  have h0 : r ∉ ({r + 1, s, s + 1, t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hself r, h02, h03, h04, h05⟩
  have h1 : r + 1 ∉ ({s, s + 1, t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h12, h13, h14, h15⟩
  have h2 : s ∉ ({s + 1, t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hself s, h24, h25⟩
  have h3 : s + 1 ∉ ({t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h34, h35⟩
  have hsize : ({r, r + 1, s, s + 1, t, t + 1} : Set K).ncard = 6 := by
    rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1,
      Set.ncard_insert_of_notMem h2, Set.ncard_insert_of_notMem h3, Set.ncard_pair (hself t)]
  have hswap (x : K) (h : (x + 1) ^ d + x ^ d = y) :
      ((x + 1) + 1) ^ d + (x + 1) ^ d = y := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact h
  have hsub : ({r, r + 1, s, s + 1, t, t + 1} : Set K) ⊆ differenceFiber d 1 y := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr
    · exact hswap r hr
    · exact hs
    · exact hswap s hs
    · exact ht
    · exact hswap t ht
  rw [← hsize]
  exact Set.ncard_le_ncard hsub

theorem six_le_diffUnif_eight_eleven : 6 ≤ diffUnif 8 11 := by
  obtain ⟨b, t, hb, ht⟩ := gf256_symbolic_basis
  have hchar : (2 : GaloisField 2 8) = 0 := by
    simpa only [one_add_one_eq_two] using (CharTwo.add_self_eq_zero (1 : GaloisField 2 8))
  have hneq {u v c : GaloisField 2 8} (h : (u - v) * c = 1) : u ≠ v := by
    intro he
    rw [he, sub_self, zero_mul] at h
    exact zero_ne_one h
  have hfac (u : GaloisField 2 8) : u ^ 11 = u ^ (2 ^ 3) * u ^ (2 ^ 1) * u := by ring
  have hsplit (u : GaloisField 2 8) : (u + 1) ^ 11 + u ^ 11 = (u ^ (2 ^ 3) + 1) * (u ^ (2 ^ 1) + 1) * (u + 1) + u ^ (2 ^ 3) * u ^ (2 ^ 1) * u := by
    rw [hfac (u + 1), hfac u]
    simp only [add_pow_char_pow, one_pow]
  refine le_trans ?_ (ncard_differenceFiber_le_diffUnif 8 11 1 (b + 1) one_ne_zero)
  apply six_fiber_of_three_pairs 11 (b + 1) (b ^ 2) (t + b ^ 3) (t + b ^ 3 + b)
  · have s1 : (b ^ 2) ^ 2 = (b ^ 3 + b ^ 2 + b + 1) := by
      linear_combination (1) * hb + (-b ^ 3 - b ^ 2 - b - 1) * hchar
    have s2 : (b ^ 2) ^ 4 = (b ^ 3) := by
      calc
        _ = ((b ^ 2) ^ 2) ^ 2 := pow_mul (b ^ 2) 2 2
        _ = (b ^ 3 + b ^ 2 + b + 1) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (b ^ 2 + b + 1) * hb
    have s3 : (b ^ 2) ^ 8 = (b) := by
      calc
        _ = ((b ^ 2) ^ 4) ^ 2 := pow_mul (b ^ 2) 4 2
        _ = (b ^ 3) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s2
        _ = _ := by linear_combination (b ^ 2 - b) * hb
    calc
      _ = ((b ^ 2) ^ (2 ^ 3) + 1) * ((b ^ 2) ^ (2 ^ 1) + 1) * ((b ^ 2) + 1) + ((b ^ 2) ^ (2 ^ 3)) * ((b ^ 2) ^ (2 ^ 1)) * (b ^ 2) := hsplit (b ^ 2)
      _ = ((b) + 1) * ((b ^ 3 + b ^ 2 + b + 1) + 1) * ((b ^ 2) + 1) + (b) * (b ^ 3 + b ^ 2 + b + 1) * (b ^ 2) := by rw [show (2 : ℕ) ^ 3 = 8 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s3, s1]
      _ = _ := by linear_combination (2 * b ^ 2 + b + 1) * hb + (b ^ 3) * hchar
  · have s1 : (t + b ^ 3) ^ 2 = (t) := by
      linear_combination (1) * ht + (b ^ 2 - b) * hb + (b ^ 3 * t - t + b) * hchar
    have s2 : (t + b ^ 3) ^ 4 = (t + b) := by
      calc
        _ = ((t + b ^ 3) ^ 2) ^ 2 := pow_mul (t + b ^ 3) 2 2
        _ = (t) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (1) * ht + (-t) * hchar
    have s3 : (t + b ^ 3) ^ 8 = (t + b ^ 2 + b) := by
      calc
        _ = ((t + b ^ 3) ^ 4) ^ 2 := pow_mul (t + b ^ 3) 4 2
        _ = (t + b) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s2
        _ = _ := by linear_combination (1) * ht + (b * t - t) * hchar
    calc
      _ = ((t + b ^ 3) ^ (2 ^ 3) + 1) * ((t + b ^ 3) ^ (2 ^ 1) + 1) * ((t + b ^ 3) + 1) + ((t + b ^ 3) ^ (2 ^ 3)) * ((t + b ^ 3) ^ (2 ^ 1)) * (t + b ^ 3) := hsplit (t + b ^ 3)
      _ = ((t + b ^ 2 + b) + 1) * ((t) + 1) * ((t + b ^ 3) + 1) + (t + b ^ 2 + b) * (t) * (t + b ^ 3) := by rw [show (2 : ℕ) ^ 3 = 8 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s3, s1]
      _ = _ := by linear_combination (2 * t + 2 * b ^ 3 + 2 * b ^ 2 + 2 * b + 1) * ht + (2 * b * t + b + 2) * hb + (-b ^ 3 * t - b ^ 2 * t + t - b - 1) * hchar
  · have s1 : (t + b ^ 3 + b) ^ 2 = (t + b ^ 2) := by
      linear_combination (1) * ht + (b ^ 2 - b + 2) * hb + (b ^ 3 * t + b * t - t - b ^ 3 - b ^ 2 - 1) * hchar
    have s2 : (t + b ^ 3 + b) ^ 4 = (t + b ^ 3 + b ^ 2 + 1) := by
      calc
        _ = ((t + b ^ 3 + b) ^ 2) ^ 2 := pow_mul (t + b ^ 3 + b) 2 2
        _ = (t + b ^ 2) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (1) * ht + (1) * hb + (b ^ 2 * t - t - b ^ 3 - b ^ 2 - 1) * hchar
    have s3 : (t + b ^ 3 + b) ^ 8 = (t + b ^ 3 + b ^ 2 + b) := by
      calc
        _ = ((t + b ^ 3 + b) ^ 4) ^ 2 := pow_mul (t + b ^ 3 + b) 4 2
        _ = (t + b ^ 3 + b ^ 2 + 1) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s2
        _ = _ := by linear_combination (1) * ht + (b ^ 2 + b - 1) * hb + (b ^ 3 * t + b ^ 2 * t + 1) * hchar
    calc
      _ = ((t + b ^ 3 + b) ^ (2 ^ 3) + 1) * ((t + b ^ 3 + b) ^ (2 ^ 1) + 1) * ((t + b ^ 3 + b) + 1) + ((t + b ^ 3 + b) ^ (2 ^ 3)) * ((t + b ^ 3 + b) ^ (2 ^ 1)) * (t + b ^ 3 + b) := hsplit (t + b ^ 3 + b)
      _ = ((t + b ^ 3 + b ^ 2 + b) + 1) * ((t + b ^ 2) + 1) * ((t + b ^ 3 + b) + 1) + (t + b ^ 3 + b ^ 2 + b) * (t + b ^ 2) * (t + b ^ 3 + b) := by rw [show (2 : ℕ) ^ 3 = 8 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s3, s1]
      _ = _ := by linear_combination (2 * t + 4 * b ^ 3 + 4 * b ^ 2 + 4 * b + 1) * ht + (2 * b ^ 2 * t + 4 * b * t + 2 * b ^ 4 + 3 * b ^ 2 + 4) * hb + (-2 * b ^ 2 * t - b * t + t + b ^ 3 - b - 2) * hchar
  · apply hneq (c := b ^ 3 + b)
    linear_combination (-b ^ 3 - b) * ht + (-2 * b ^ 2 * t + 2 * b * t - 2 * t - b ^ 5 + b ^ 4 - b ^ 2 + 3 * b - 5) * hb + (b ^ 3 * t + b ^ 2 * t + t + 2 * b ^ 3 + b ^ 2 + b + 2) * hchar
  · apply hneq (c := b ^ 2 + b)
    linear_combination (-b ^ 2 - b) * ht + (-2 * b * t - b ^ 4 - b + 1) * hb + (b * t - b ^ 3 - b ^ 2 - 1) * hchar
  · apply hneq (c := b ^ 2 + 1)
    linear_combination (-2 * b ^ 2 + 2 * b - 3) * hb + (-b ^ 3 * t - b * t + b ^ 3 + b ^ 2 + 1) * hchar

theorem six_le_diffUnif_eight_fortythree : 6 ≤ diffUnif 8 43 := by
  obtain ⟨b, t, hb, ht⟩ := gf256_symbolic_basis
  have hchar : (2 : GaloisField 2 8) = 0 := by
    simpa only [one_add_one_eq_two] using (CharTwo.add_self_eq_zero (1 : GaloisField 2 8))
  have hneq {u v c : GaloisField 2 8} (h : (u - v) * c = 1) : u ≠ v := by
    intro he
    rw [he, sub_self, zero_mul] at h
    exact zero_ne_one h
  have hfac (u : GaloisField 2 8) : u ^ 43 = u ^ (2 ^ 5) * u ^ (2 ^ 3) * u ^ (2 ^ 1) * u := by ring
  have hsplit (u : GaloisField 2 8) : (u + 1) ^ 43 + u ^ 43 = (u ^ (2 ^ 5) + 1) * (u ^ (2 ^ 3) + 1) * (u ^ (2 ^ 1) + 1) * (u + 1) + u ^ (2 ^ 5) * u ^ (2 ^ 3) * u ^ (2 ^ 1) * u := by
    rw [hfac (u + 1), hfac u]
    simp only [add_pow_char_pow, one_pow]
  refine le_trans ?_ (ncard_differenceFiber_le_diffUnif 8 43 1 (1) one_ne_zero)
  apply six_fiber_of_three_pairs 43 (1) (0) (t) (t + b ^ 3)
  · norm_num
  · have s1 : (t) ^ 2 = (t + b) := by
      linear_combination (1) * ht + (-t) * hchar
    have s2 : (t) ^ 4 = (t + b ^ 2 + b) := by
      calc
        _ = ((t) ^ 2) ^ 2 := pow_mul (t) 2 2
        _ = (t + b) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (1) * ht + (b * t - t) * hchar
    have s3 : (t) ^ 8 = (t + b ^ 3 + 1) := by
      calc
        _ = ((t) ^ 4) ^ 2 := pow_mul (t) 4 2
        _ = (t + b ^ 2 + b) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s2
        _ = _ := by linear_combination (1) * ht + (1) * hb + (b ^ 2 * t + b * t - t - 1) * hchar
    have s4 : (t) ^ 16 = (t + 1) := by
      calc
        _ = ((t) ^ 8) ^ 2 := pow_mul (t) 8 2
        _ = (t + b ^ 3 + 1) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s3
        _ = _ := by linear_combination (1) * ht + (b ^ 2 - b) * hb + (b ^ 3 * t + b ^ 3 + b) * hchar
    have s5 : (t) ^ 32 = (t + b + 1) := by
      calc
        _ = ((t) ^ 16) ^ 2 := pow_mul (t) 16 2
        _ = (t + 1) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s4
        _ = _ := by linear_combination (1) * ht
    calc
      _ = ((t) ^ (2 ^ 5) + 1) * ((t) ^ (2 ^ 3) + 1) * ((t) ^ (2 ^ 1) + 1) * ((t) + 1) + ((t) ^ (2 ^ 5)) * ((t) ^ (2 ^ 3)) * ((t) ^ (2 ^ 1)) * (t) := hsplit (t)
      _ = ((t + b + 1) + 1) * ((t + b ^ 3 + 1) + 1) * ((t + b) + 1) * ((t) + 1) + (t + b + 1) * (t + b ^ 3 + 1) * (t + b) * (t) := by rw [show (2 : ℕ) ^ 5 = 32 by decide, show (2 : ℕ) ^ 3 = 8 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s5, s3, s1]
      _ = _ := by linear_combination (2 * t ^ 2 + 2 * b ^ 3 * t + 4 * b * t + 6 * t + 4 * b ^ 4 + 3 * b ^ 3 + 2 * b ^ 2 + 10 * b + 8) * ht + (2 * b * t + 2 * t + 5 * b + 1) * hb + (-b ^ 3 * t + b ^ 2 * t + 3 * b * t + t - b ^ 3 + 3 * b ^ 2 + 4 * b + 1) * hchar
  · have s1 : (t + b ^ 3) ^ 2 = (t) := by
      linear_combination (1) * ht + (b ^ 2 - b) * hb + (b ^ 3 * t - t + b) * hchar
    have s2 : (t + b ^ 3) ^ 4 = (t + b) := by
      calc
        _ = ((t + b ^ 3) ^ 2) ^ 2 := pow_mul (t + b ^ 3) 2 2
        _ = (t) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (1) * ht + (-t) * hchar
    have s3 : (t + b ^ 3) ^ 8 = (t + b ^ 2 + b) := by
      calc
        _ = ((t + b ^ 3) ^ 4) ^ 2 := pow_mul (t + b ^ 3) 4 2
        _ = (t + b) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s2
        _ = _ := by linear_combination (1) * ht + (b * t - t) * hchar
    have s4 : (t + b ^ 3) ^ 16 = (t + b ^ 3 + 1) := by
      calc
        _ = ((t + b ^ 3) ^ 8) ^ 2 := pow_mul (t + b ^ 3) 8 2
        _ = (t + b ^ 2 + b) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s3
        _ = _ := by linear_combination (1) * ht + (1) * hb + (b ^ 2 * t + b * t - t - 1) * hchar
    have s5 : (t + b ^ 3) ^ 32 = (t + 1) := by
      calc
        _ = ((t + b ^ 3) ^ 16) ^ 2 := pow_mul (t + b ^ 3) 16 2
        _ = (t + b ^ 3 + 1) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s4
        _ = _ := by linear_combination (1) * ht + (b ^ 2 - b) * hb + (b ^ 3 * t + b ^ 3 + b) * hchar
    calc
      _ = ((t + b ^ 3) ^ (2 ^ 5) + 1) * ((t + b ^ 3) ^ (2 ^ 3) + 1) * ((t + b ^ 3) ^ (2 ^ 1) + 1) * ((t + b ^ 3) + 1) + ((t + b ^ 3) ^ (2 ^ 5)) * ((t + b ^ 3) ^ (2 ^ 3)) * ((t + b ^ 3) ^ (2 ^ 1)) * (t + b ^ 3) := hsplit (t + b ^ 3)
      _ = ((t + 1) + 1) * ((t + b ^ 2 + b) + 1) * ((t) + 1) * ((t + b ^ 3) + 1) + (t + 1) * (t + b ^ 2 + b) * (t) * (t + b ^ 3) := by rw [show (2 : ℕ) ^ 5 = 32 by decide, show (2 : ℕ) ^ 3 = 8 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s5, s3, s1]
      _ = _ := by linear_combination (2 * t ^ 2 + 2 * b ^ 3 * t + 2 * b ^ 2 * t + 2 * b * t + 4 * t + 2 * b ^ 5 + 2 * b ^ 4 + 3 * b ^ 3 + 3 * b ^ 2 + 5 * b + 5) * ht + (2 * b * t + 2 * t + 2 * b ^ 2 + 2 * b + 1) * hb + (b ^ 2 + 2 * b) * hchar
  · apply hneq (c := b ^ 3 + b ^ 2 + b + 1)
    linear_combination (-b ^ 3 - b ^ 2 - b - 1) * ht + (-1) * hb
  · apply hneq (c := b ^ 2)
    linear_combination (-b ^ 2) * ht + (-2 * b * t + 2 * t - b ^ 4 + b ^ 3 - b + 1) * hb + (-t - b ^ 3 - 1) * hchar
  · apply hneq (c := b + 1)
    linear_combination (-2 * t - b ^ 3 + b - 1) * hb + (b ^ 2 * t + b * t + t) * hchar

theorem six_le_diffUnif_eight_seven : 6 ≤ diffUnif 8 7 := by
  obtain ⟨b, t, hb, ht⟩ := gf256_symbolic_basis
  have hchar : (2 : GaloisField 2 8) = 0 := by
    simpa only [one_add_one_eq_two] using (CharTwo.add_self_eq_zero (1 : GaloisField 2 8))
  have hneq {u v c : GaloisField 2 8} (h : (u - v) * c = 1) : u ≠ v := by
    intro he
    rw [he, sub_self, zero_mul] at h
    exact zero_ne_one h
  have hfac (u : GaloisField 2 8) : u ^ 7 = u ^ (2 ^ 2) * u ^ (2 ^ 1) * u := by ring
  have hsplit (u : GaloisField 2 8) : (u + 1) ^ 7 + u ^ 7 = (u ^ (2 ^ 2) + 1) * (u ^ (2 ^ 1) + 1) * (u + 1) + u ^ (2 ^ 2) * u ^ (2 ^ 1) * u := by
    rw [hfac (u + 1), hfac u]
    simp only [add_pow_char_pow, one_pow]
  refine le_trans ?_ (ncard_differenceFiber_le_diffUnif 8 7 1 (b * t + t + b ^ 2) one_ne_zero)
  apply six_fiber_of_three_pairs 7 (b * t + t + b ^ 2) (b * t) (b ^ 2 * t + b) (b ^ 2 * t + b * t + b)
  · have s1 : (b * t) ^ 2 = (b ^ 2 * t + b ^ 3) := by
      linear_combination (b ^ 2) * ht + (-b ^ 2 * t) * hchar
    have s2 : (b * t) ^ 4 = (b ^ 3 * t + b ^ 2 * t + b * t + t + b + 1) := by
      calc
        _ = ((b * t) ^ 2) ^ 2 := pow_mul (b * t) 2 2
        _ = (b ^ 2 * t + b ^ 3) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (b ^ 4) * ht + (2 * b * t - 3 * t + b ^ 2 - 1) * hb + (t) * hchar
    calc
      _ = ((b * t) ^ (2 ^ 2) + 1) * ((b * t) ^ (2 ^ 1) + 1) * ((b * t) + 1) + ((b * t) ^ (2 ^ 2)) * ((b * t) ^ (2 ^ 1)) * (b * t) := hsplit (b * t)
      _ = ((b ^ 3 * t + b ^ 2 * t + b * t + t + b + 1) + 1) * ((b ^ 2 * t + b ^ 3) + 1) * ((b * t) + 1) + (b ^ 3 * t + b ^ 2 * t + b * t + t + b + 1) * (b ^ 2 * t + b ^ 3) * (b * t) := by rw [show (2 : ℕ) ^ 2 = 4 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s2, s1]
      _ = _ := by linear_combination (2 * b ^ 6 * t + 2 * b ^ 5 * t + 2 * b ^ 4 * t + 2 * b ^ 3 * t + 2 * b ^ 7 + b ^ 5 + 4 * b ^ 4 + 3 * b ^ 3 + 2 * b ^ 2 + b) * ht + (3 * b ^ 2 * t + b * t - 2 * t + 2 * b ^ 4 - 2 * b ^ 3 + b ^ 2 + 3 * b) * hb + (-b ^ 3 * t + b * t + t + b ^ 3 - 2 * b ^ 2 - b + 1) * hchar
  · have s1 : (b ^ 2 * t + b) ^ 2 = (b ^ 3 * t + b ^ 2 * t + b * t + t + b ^ 2 + 1) := by
      linear_combination (b ^ 4) * ht + (-t + b - 1) * hb + (b ^ 3 * t) * hchar
    have s2 : (b ^ 2 * t + b) ^ 4 = (b ^ 3 * t + 1) := by
      calc
        _ = ((b ^ 2 * t + b) ^ 2) ^ 2 := pow_mul (b ^ 2 * t + b) 2 2
        _ = (b ^ 3 * t + b ^ 2 * t + b * t + t + b ^ 2 + 1) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (b ^ 6 + 2 * b ^ 5 + 3 * b ^ 4 + 4 * b ^ 3 + 3 * b ^ 2 + 2 * b + 1) * ht + (-b ^ 2 * t + b * t - t + b ^ 3 + b ^ 2 + b + 2) * hb + (b ^ 2 * t + t - b ^ 3 - b - 1) * hchar
    calc
      _ = ((b ^ 2 * t + b) ^ (2 ^ 2) + 1) * ((b ^ 2 * t + b) ^ (2 ^ 1) + 1) * ((b ^ 2 * t + b) + 1) + ((b ^ 2 * t + b) ^ (2 ^ 2)) * ((b ^ 2 * t + b) ^ (2 ^ 1)) * (b ^ 2 * t + b) := hsplit (b ^ 2 * t + b)
      _ = ((b ^ 3 * t + 1) + 1) * ((b ^ 3 * t + b ^ 2 * t + b * t + t + b ^ 2 + 1) + 1) * ((b ^ 2 * t + b) + 1) + (b ^ 3 * t + 1) * (b ^ 3 * t + b ^ 2 * t + b * t + t + b ^ 2 + 1) * (b ^ 2 * t + b) := by rw [show (2 : ℕ) ^ 2 = 4 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s2, s1]
      _ = _ := by linear_combination (2 * b ^ 8 * t + 2 * b ^ 7 * t + 2 * b ^ 6 * t + 2 * b ^ 5 * t - 2 * b ^ 8 + 2 * b ^ 7 + b ^ 6 + 7 * b ^ 5 + 6 * b ^ 4 + 4 * b ^ 3 + 3 * b ^ 2) * ht + (2 * b ^ 5 * t + 2 * b ^ 4 * t - 4 * b ^ 3 * t + 3 * b ^ 2 * t - 9 * b * t + 11 * t - 2 * b ^ 5 + 4 * b ^ 4 - b ^ 3 + 6 * b ^ 2 - b - 4) * hb + (b ^ 3 * t + b ^ 2 * t + b * t - 5 * t + 3 * b ^ 3 + 5 * b + 4) * hchar
  · have s1 : (b ^ 2 * t + b * t + b) ^ 2 = (b ^ 3 * t + b * t + t + b ^ 3 + b ^ 2 + 1) := by
      linear_combination (b ^ 4 + 2 * b ^ 3 + b ^ 2) * ht + (-t + b + 1) * hb + (b ^ 2 * t - b ^ 3 - b ^ 2 - b - 1) * hchar
    have s2 : (b ^ 2 * t + b * t + b) ^ 4 = (b ^ 2 * t + b * t + t + b) := by
      calc
        _ = ((b ^ 2 * t + b * t + b) ^ 2) ^ 2 := pow_mul (b ^ 2 * t + b * t + b) 2 2
        _ = (b ^ 3 * t + b * t + t + b ^ 3 + b ^ 2 + 1) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (b ^ 6 + 2 * b ^ 4 + 2 * b ^ 3 + b ^ 2 + 2 * b + 1) * ht + (b ^ 2 * t + b * t - 2 * t + b ^ 3 + 3 * b - 1) * hb + (2 * b ^ 3 * t + t + b ^ 2 - b + 1) * hchar
    calc
      _ = ((b ^ 2 * t + b * t + b) ^ (2 ^ 2) + 1) * ((b ^ 2 * t + b * t + b) ^ (2 ^ 1) + 1) * ((b ^ 2 * t + b * t + b) + 1) + ((b ^ 2 * t + b * t + b) ^ (2 ^ 2)) * ((b ^ 2 * t + b * t + b) ^ (2 ^ 1)) * (b ^ 2 * t + b * t + b) := hsplit (b ^ 2 * t + b * t + b)
      _ = ((b ^ 2 * t + b * t + t + b) + 1) * ((b ^ 3 * t + b * t + t + b ^ 3 + b ^ 2 + 1) + 1) * ((b ^ 2 * t + b * t + b) + 1) + (b ^ 2 * t + b * t + t + b) * (b ^ 3 * t + b * t + t + b ^ 3 + b ^ 2 + 1) * (b ^ 2 * t + b * t + b) := by rw [show (2 : ℕ) ^ 2 = 4 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s2, s1]
      _ = _ := by linear_combination (2 * b ^ 7 * t + 4 * b ^ 6 * t + 6 * b ^ 5 * t + 8 * b ^ 4 * t + 8 * b ^ 3 * t + 6 * b ^ 2 * t + 2 * b * t + 6 * b ^ 6 + 8 * b ^ 5 + 9 * b ^ 4 + 11 * b ^ 3 + 10 * b ^ 2 + 6 * b + 1) * ht + (2 * b ^ 4 * t + 2 * b ^ 3 * t + 8 * b * t - t + 6 * b ^ 3 + 2 * b ^ 2 + 3 * b + 4) * hb + (-2 * b * t + t - b ^ 3 - b - 1) * hchar
  · apply hneq (c := b ^ 2 * t + b * t + t + b ^ 3 + b)
    linear_combination (-b ^ 6 * t - b ^ 5 * t + b ^ 3 * t + b ^ 2 * t - b ^ 7 + b ^ 6 - b ^ 5 - 3 * b ^ 4 - 2 * b ^ 3 - b ^ 2 + b) * ht + (-4 * b ^ 2 * t + 4 * b * t + 2 * t - b ^ 4 + 2 * b ^ 3 - 2 * b ^ 2 - 3 * b + 1) * hb + (-b ^ 3 * t - b ^ 2 * t - 4 * b * t - t + 2 * b ^ 2 + b - 1) * hchar
  · apply hneq (c := t + b ^ 3 + b)
    linear_combination (-b ^ 4 * t - 2 * b ^ 3 * t - b ^ 7 - 2 * b ^ 6 - b ^ 5 - b ^ 4 - 3 * b ^ 2) * ht + (b ^ 3 * t - b ^ 2 * t - 3 * b * t - b ^ 4 - b ^ 3 + b ^ 2 - b + 1) * hb + (3 * b ^ 2 * t + b * t - 2 * b ^ 3 - b ^ 2 - 1) * hchar
  · apply hneq (c := b ^ 3 * t + b * t + t + b ^ 2 + 1)
    linear_combination (-2 * b ^ 6 * t - b ^ 5 * t - 2 * b ^ 4 * t - 3 * b ^ 3 * t - b ^ 2 * t + 2 * b ^ 6 - 3 * b ^ 5 - b ^ 3 - 3 * b ^ 2 - b) * ht + (-2 * b ^ 3 * t - b ^ 2 * t + 4 * b * t - 6 * t + 2 * b ^ 3 - 5 * b ^ 2 + 3 * b - 1) * hb + (2 * b ^ 3 * t + 2 * b ^ 2 * t + b * t + 3 * t - b ^ 3 + b ^ 2 - b) * hchar

end

section

open OMA.S_oeis_a401119
variable {K : Type*} [Field K] [CharP K 2]

theorem kasami_thirteen_derivative_polynomial (x : K) :
    (x + 1) ^ 13 + x ^ 13 =
      (x ^ 2 + x) ^ 4 * (x ^ 2 + x) ^ 2 + (x ^ 2 + x) ^ 4 * (x ^ 2 + x) +
        (x ^ 2 + x) ^ 2 + (x ^ 2 + x) + 1 := by
  have hchar : (2 : K) = 0 := by
    rw [← one_add_one_eq_two]
    exact CharTwo.add_self_eq_zero 1
  linear_combination (x ^ 13 + 6 * x ^ 12 + 36 * x ^ 11 + 135 * x ^ 10 + 345 * x ^ 9 + 631 * x ^ 8 + 850 * x ^ 7 + 855 * x ^ 6 + 643 * x ^ 5 + 357 * x ^ 4 + 142 * x ^ 3 + 38 * x ^ 2 + 6 * x) * hchar

theorem kasami_six_fiber_certificate [Finite K] (b t : K)
    (hb : b ^ 4 + b ^ 3 + b ^ 2 + b + 1 = 0) (ht : t ^ 2 + t = b) :
    6 ≤ (differenceFiber 13 (1 : K) (b ^ 2)).ncard := by
  classical
  have hchar : (2 : K) = 0 := by
    rw [← one_add_one_eq_two]
    exact CharTwo.add_self_eq_zero 1
  have hneq {x y c : K} (h : (x - y) * c = 1) : x ≠ y := by
    intro he
    rw [he, sub_self, zero_mul] at h
    exact zero_ne_one h
  have hD0 : ((t) + 1) ^ 13 + (t) ^ 13 = b ^ 2 := by
    have hz : (t) ^ 2 + (t) = (b) := by
      linear_combination (1) * ht
    have hz4 : (b) ^ 4 = (b ^ 3 + b ^ 2 + b + 1) := by
      calc
        (b) ^ 4 = ((b) ^ 2) ^ 2 := by ring
        _ = (b ^ 2) ^ 2 := by rfl
        _ = (b ^ 3 + b ^ 2 + b + 1) := by
          linear_combination (1) * hb + (-b ^ 3 - b ^ 2 - b - 1) * hchar
    rw [kasami_thirteen_derivative_polynomial, hz, hz4]
    linear_combination (b + 1) * hb
  have hD1 : ((t + 1) + 1) ^ 13 + (t + 1) ^ 13 = b ^ 2 := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact hD0
  have hD2 : ((t + b ^ 4) + 1) ^ 13 + (t + b ^ 4) ^ 13 = b ^ 2 := by
    have hz : (t + b ^ 4) ^ 2 + (t + b ^ 4) = (b ^ 2 + 1) := by
      linear_combination (1) * ht + (2 * t + b ^ 4 - b ^ 3 + 1) * hb + (-b ^ 3 * t - b ^ 2 * t - b * t - t - b ^ 2 - 1) * hchar
    have hz2 : (b ^ 2 + 1) ^ 2 = (b ^ 3 + b ^ 2 + b) := by
      linear_combination (1) * hb + (-b ^ 3 - b) * hchar
    have hz4 : (b ^ 2 + 1) ^ 4 = (b ^ 3 + 1) := by
      calc
        (b ^ 2 + 1) ^ 4 = ((b ^ 2 + 1) ^ 2) ^ 2 := by ring
        _ = (b ^ 3 + b ^ 2 + b) ^ 2 := by rw [hz2]
        _ = (b ^ 3 + 1) := by
          linear_combination (b ^ 2 + b + 1) * hb + (-b ^ 3 - b ^ 2 - b - 1) * hchar
    rw [kasami_thirteen_derivative_polynomial, hz, hz4, hz2]
    linear_combination (b ^ 2 + b - 1) * hb + (b ^ 3 + b ^ 2 + b + 2) * hchar
  have hD3 : ((t + b ^ 4 + 1) + 1) ^ 13 + (t + b ^ 4 + 1) ^ 13 = b ^ 2 := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact hD2
  have hD4 : ((b ^ 2 * t + b ^ 3) + 1) ^ 13 + (b ^ 2 * t + b ^ 3) ^ 13 = b ^ 2 := by
    have hz : (b ^ 2 * t + b ^ 3) ^ 2 + (b ^ 2 * t + b ^ 3) = (b ^ 3 * t + b * t + t + b ^ 3 + b + 1) := by
      linear_combination (b ^ 4) * ht + (2 * b * t - 3 * t + b ^ 2 - 1) * hb + (b ^ 2 * t + t) * hchar
    have hz2 : (b ^ 3 * t + b * t + t + b ^ 3 + b + 1) ^ 2 = (b ^ 2 * t + b * t + t + b ^ 3 + 1) := by
      linear_combination (b ^ 6 + 2 * b ^ 4 + 2 * b ^ 3 + b ^ 2 + 2 * b + 1) * ht + (b ^ 2 * t - b * t + 2 * t + b ^ 3 + b + 2) * hb + (-b ^ 2 * t - t - b ^ 3 - 1) * hchar
    have hz4 : (b ^ 3 * t + b * t + t + b ^ 3 + b + 1) ^ 4 = (b ^ 3 * t + b * t + b ^ 3) := by
      calc
        (b ^ 3 * t + b * t + t + b ^ 3 + b + 1) ^ 4 = ((b ^ 3 * t + b * t + t + b ^ 3 + b + 1) ^ 2) ^ 2 := by ring
        _ = (b ^ 2 * t + b * t + t + b ^ 3 + 1) ^ 2 := by rw [hz2]
        _ = (b ^ 3 * t + b * t + b ^ 3) := by
          linear_combination (b ^ 4 + 2 * b ^ 3 + 3 * b ^ 2 + 2 * b + 1) * ht + (2 * b * t - t + b ^ 2 + 1) * hb + (-b ^ 3 * t - b ^ 2 * t - b * t + t + b ^ 3) * hchar
    rw [kasami_thirteen_derivative_polynomial, hz, hz4, hz2]
    linear_combination (b ^ 6 + b ^ 5 + 3 * b ^ 4 + 3 * b ^ 3 + 2 * b ^ 2 + 2 * b) * ht + (2 * b ^ 2 * t - 2 * b * t + 2 * t + b ^ 3 + 2 * b ^ 2 + 1) * hb + (-b ^ 2 * t + b * t + b ^ 3 - b ^ 2 + 1) * hchar
  have hD5 : ((b ^ 2 * t + b ^ 3 + 1) + 1) ^ 13 + (b ^ 2 * t + b ^ 3 + 1) ^ 13 = b ^ 2 := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact hD4
  have h01 : (t) ≠ (t + 1) := by
    apply hneq (c := 1)
    linear_combination (-1) * hchar
  have h02 : (t) ≠ (t + b ^ 4) := by
    apply hneq (c := b)
    linear_combination (-b + 1) * hb + (-1) * hchar
  have h03 : (t) ≠ (t + b ^ 4 + 1) := by
    apply hneq (c := b ^ 3 + b + 1)
    linear_combination (-b ^ 3 + b ^ 2 - b) * hb + (-1) * hchar
  have h04 : (t) ≠ (b ^ 2 * t + b ^ 3) := by
    apply hneq (c := b ^ 3 * t + b * t + t + b ^ 3 + b)
    linear_combination (-b ^ 5 - b ^ 2 + b + 1) * ht + (-b ^ 2 * t + b * t - t - 2 * b ^ 2 + 2 * b - 1) * hb + (b ^ 2 * t + b ^ 2) * hchar
  have h05 : (t) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := b ^ 2 * t + b * t + t + 1)
    linear_combination (-b ^ 4 - b ^ 3 + b + 1) * ht + (-b * t + t - b) * hb + (-b ^ 2 * t - b * t - t + b ^ 2 + b - 1) * hchar
  have h12 : (t + 1) ≠ (t + b ^ 4) := by
    apply hneq (c := b ^ 3 + b + 1)
    linear_combination (-b ^ 3 + b ^ 2 - b) * hb + (b ^ 3 + b) * hchar
  have h13 : (t + 1) ≠ (t + b ^ 4 + 1) := by
    apply hneq (c := b)
    linear_combination (-b + 1) * hb + (-1) * hchar
  have h14 : (t + 1) ≠ (b ^ 2 * t + b ^ 3) := by
    apply hneq (c := b ^ 2 * t + b * t + t + 1)
    linear_combination (-b ^ 4 - b ^ 3 + b + 1) * ht + (-b * t + t - b) * hb + (b ^ 2 + b) * hchar
  have h15 : (t + 1) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := b ^ 3 * t + b * t + t + b ^ 3 + b)
    linear_combination (-b ^ 5 - b ^ 2 + b + 1) * ht + (-b ^ 2 * t + b * t - t - 2 * b ^ 2 + 2 * b - 1) * hb + (b ^ 2 * t + b ^ 2) * hchar
  have h23 : (t + b ^ 4) ≠ (t + b ^ 4 + 1) := by
    apply hneq (c := 1)
    linear_combination (-1) * hchar
  have h24 : (t + b ^ 4) ≠ (b ^ 2 * t + b ^ 3) := by
    apply hneq (c := b * t + b ^ 2 + b + 1)
    linear_combination (-b ^ 3 + b) * ht + (b * t - 3 * t + b ^ 2 - b - 1) * hb + (b ^ 3 * t + b ^ 2 * t + b * t + 2 * t + b ^ 2 + b) * hchar
  have h25 : (t + b ^ 4) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := b ^ 2 * t + b ^ 3 + 1)
    linear_combination (-b ^ 4 + b ^ 2) * ht + (b ^ 2 * t - 3 * b * t + 3 * t + b ^ 3 - 2 * b ^ 2 + 2) * hb + (-2 * b ^ 2 * t - t - b ^ 3 - b - 2) * hchar
  have h34 : (t + b ^ 4 + 1) ≠ (b ^ 2 * t + b ^ 3) := by
    apply hneq (c := b ^ 2 * t + b ^ 3 + 1)
    linear_combination (-b ^ 4 + b ^ 2) * ht + (b ^ 2 * t - 3 * b * t + 3 * t + b ^ 3 - 2 * b ^ 2 + 2) * hb + (-b ^ 2 * t - t - b - 1) * hchar
  have h35 : (t + b ^ 4 + 1) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := b * t + b ^ 2 + b + 1)
    linear_combination (-b ^ 3 + b) * ht + (b * t - 3 * t + b ^ 2 - b - 1) * hb + (b ^ 3 * t + b ^ 2 * t + b * t + 2 * t + b ^ 2 + b) * hchar
  have h45 : (b ^ 2 * t + b ^ 3) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := 1)
    linear_combination (-1) * hchar
  have hnot0 : (t) ∉ ({(t + 1), (t + b ^ 4), (t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h01, h02, h03, h04, h05⟩
  have hnot1 : (t + 1) ∉ ({(t + b ^ 4), (t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h12, h13, h14, h15⟩
  have hnot2 : (t + b ^ 4) ∉ ({(t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h23, h24, h25⟩
  have hnot3 : (t + b ^ 4 + 1) ∉ ({(b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h34, h35⟩
  have hsize : ({(t), (t + 1), (t + b ^ 4), (t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K).ncard = 6 := by
    rw [Set.ncard_insert_of_notMem hnot0, Set.ncard_insert_of_notMem hnot1, Set.ncard_insert_of_notMem hnot2, Set.ncard_insert_of_notMem hnot3, Set.ncard_pair h45]
  have hsub : ({(t), (t + 1), (t + b ^ 4), (t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) ⊆ differenceFiber 13 1 (b ^ 2) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hD0
    · exact hD1
    · exact hD2
    · exact hD3
    · exact hD4
    · exact hD5
  rw [← hsize]
  exact Set.ncard_le_ncard hsub

theorem six_le_diffUnif_eight_thirteen : 6 ≤ diffUnif 8 13 := by
  obtain ⟨b, hb1, hb5⟩ := exists_nontrivial_fifth_root_256
  have hb : b ^ 4 + b ^ 3 + b ^ 2 + b + 1 = 0 := by
    have h : (b - 1) * (b ^ 4 + b ^ 3 + b ^ 2 + b + 1) = 0 := by
      calc
        _ = b ^ 5 - 1 := by ring
        _ = 0 := by rw [hb5, sub_self]
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hb1)
  have hfixed : b ^ (2 ^ 4) = b := by
    calc
      _ = (b ^ 5) ^ 3 * b := by ring
      _ = b := by rw [hb5, one_pow, one_mul]
  obtain ⟨t, ht⟩ := (galoisField_artinSchreier_iff (n := 8) (by decide) b).mpr
    (asTraceSum_double_of_fixed (m := 4) hfixed)
  exact (kasami_six_fiber_certificate b t hb ht).trans
    (ncard_differenceFiber_le_diffUnif 8 13 1 (b ^ 2) one_ne_zero)

end

section

open OMA.S_oeis_a401119

theorem dimension_eight_exact : a 8 = 1 := by
  apply le_antisymm _ (one_le_a (by decide) (by decide))
  exact eight_upper_of_four_witnesses
    (lt_of_lt_of_le (by decide : 4 < 6) six_le_diffUnif_eight_seven)
    (lt_of_lt_of_le (by decide : 4 < 6) six_le_diffUnif_eight_eleven)
    (lt_of_lt_of_le (by decide : 4 < 6) six_le_diffUnif_eight_thirteen)
    (lt_of_lt_of_le (by decide : 4 < 6) six_le_diffUnif_eight_fortythree)

theorem four_le_diffUnif_of_coprime_even {n d : ℕ} (hn : 0 < n)
    (heven : Even n) (hd : d ≠ 0) (hcop : Nat.gcd d (2 ^ n - 1) = 1) :
    4 ≤ diffUnif n d := by
  have htwo : 2 ∣ n := even_iff_two_dvd.mp heven
  have hthree : 3 ∣ 2 ^ n - 1 := by
    have h := Nat.pow_sub_one_mod_pow_sub_one 2 2 n
    have hmod := Nat.even_iff.mp heven
    norm_num [hmod] at h
    exact Nat.dvd_of_mod_eq_zero h
  have hnot : ¬ 3 ∣ d := by
    intro h
    have hh := Nat.dvd_gcd h hthree
    rw [hcop] at hh
    norm_num at hh
  have hrem : d % 3 = 1 ∨ d % 3 = 2 := by
    have hlt := Nat.mod_lt d (by decide : 0 < 3)
    have hne : d % 3 ≠ 0 := fun hz => hnot (Nat.dvd_of_mod_eq_zero hz)
    omega
  rcases hrem with h | h
  · exact frobenius_subfield_obstruction (t := 2) (j := 0)
      (by decide) (by omega) htwo hd h
  · exact frobenius_subfield_obstruction (t := 2) (j := 1)
      (by decide) (by omega) htwo hd h

theorem diffUnif_four_iff_le_four_of_coprime_even {n d : ℕ} (hn : 0 < n)
    (heven : Even n) (hd : d ≠ 0) (hcop : Nat.gcd d (2 ^ n - 1) = 1) :
    diffUnif n d = 4 ↔ diffUnif n d ≤ 4 := by
  constructor
  · intro h
    exact h.le
  · intro h
    exact le_antisymm h (four_le_diffUnif_of_coprime_even hn heven hd hcop)

end

section

open OMA.S_oeis_a401119
open Classical

theorem subfield_mersenne_dvd {t n : ℕ} (h : t ∣ n) : 2^t-1 ∣ 2^n-1 := by
  apply Nat.gcd_eq_left_iff_dvd.mp
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_eq_left_iff_dvd.mpr h]

theorem subfield_unit_residue {t n d : ℕ} (ht : 2 ≤ t) (hdiv : t ∣ n)
    (hc : Nat.gcd d (2^n-1)=1) :
    d%(2^t-1) ∈ Finset.Icc 1 (2^t-2) ∧ Nat.gcd (d%(2^t-1)) (2^t-1)=1 := by
  have hu : Nat.gcd d (2^t-1) = 1 := by
    apply Nat.gcd_eq_one_iff.mpr
    intro a ha hb
    exact Nat.gcd_eq_one_iff.mp hc a ha (hb.trans (subfield_mersenne_dvd hdiv))
  have hr : Nat.gcd (d%(2^t-1)) (2^t-1)=1 := (Nat.mod_modEq d (2^t-1)).gcd_eq.trans hu
  have hq : 4 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hp : d%(2^t-1) ≠ 0 := by
    intro h
    rw [h, Nat.gcd_zero_left] at hr
    omega
  have hlt := Nat.mod_lt d (by omega : 0 < 2^t-1)
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,hr⟩

theorem even_subfield_preserves_four {t n d : ℕ} (ht : 2 ≤ t) (hn : 0< n) (he : Even t)
    (hdiv : t ∣ n) (hd : d ≠ 0) (hc : Nat.gcd d (2^n-1)=1) (hdu : diffUnif n d=4) :
    diffUnif t (d%(2^t-1))=4 := by
  obtain ⟨hr,hu⟩ := subfield_unit_residue ht hdiv hc
  have hp := Nat.ne_of_gt (Finset.mem_Icc.mp hr).1
  apply (diffUnif_four_iff_le_four_of_coprime_even (by omega : 0< t) he hp hu).mpr
  exact (diffUnif_subfield_mod_le (by omega : t ≠ 0) (by omega : n ≠ 0) hdiv d hd hp).trans hdu.le

theorem even_subfield_admissible_residue {t n d : ℕ} (ht : 2 ≤ t) (hn : 0< n)
    (he : Even t) (hdiv : t ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    d%(2^t-1) ∈ (Finset.Icc 1 (2^t-2)).filter
      (fun j => Nat.gcd j (2^t-1)=1 ∧ diffUnif t j=4) := by
  obtain ⟨hI,hc,hu⟩ := Finset.mem_filter.mp hd
  obtain ⟨hr,hcop⟩ := subfield_unit_residue ht hdiv hc
  exact Finset.mem_filter.mpr ⟨hr,hcop,even_subfield_preserves_four ht hn he hdiv
    (Nat.ne_of_gt (Finset.mem_Icc.mp hI).1) hc hu⟩

theorem unique_subfield_forces_inverse_orbit {t n d : ℕ} (ht : 2≤ t) (hn : 0< n)
    (he : Even t) (hdiv : t ∣ n) (hone : a t=1)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    orbit t (d%(2^t-1)) = orbit t (2^t-2) := by
  let S := ((Finset.Icc 1 (2^t-2)).filter
    (fun j => Nat.gcd j (2^t-1)=1 ∧ diffUnif t j=4)).image (orbit t)
  have hc : S.card=1 := hone
  have hi : orbit t (2^t-2) ∈ S := inverse_orbit_mem ht he
  have hj : orbit t (d%(2^t-1)) ∈ S := Finset.mem_image.mpr
    ⟨d%(2^t-1),even_subfield_admissible_residue ht hn he hdiv hd,rfl⟩
  by_contra hne
  have hsub : ({orbit t (d%(2^t-1)), orbit t (2^t-2)} : Finset (Finset ℕ)) ⊆ S := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hj
    · exact hi
  have hh := Finset.card_le_card hsub
  rw [Finset.card_pair hne,hc] at hh
  omega

end

section

open OMA.S_oeis_a401119

theorem unique_inverse_projection_mod_255 {n d : ℕ} (hn : 0 < n) (hn8 : 8 ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    orbit 8 (d%255) = orbit 8 254 :=
  unique_subfield_forces_inverse_orbit (by decide) hn (by decide) hn8 dimension_eight_exact hd

theorem seven_terms_distinct_residues_eight {n a b : ℕ} (hn : 0 < n) (h8 : 8 ∣ n)
    (L : List ℕ) (hL : L.length=5)
    (hd : 2^a+2^b+binaryTermSum L ∈ densityCandidates n) : a%8≠b%8 := by
  let d:=2^a+2^b+binaryTermSum L
  have horb := unique_inverse_projection_mod_255 (d:=d) hn h8 hd
  have hm : d%255∈orbit 8 (d%255) := by
    exact Finset.mem_image.mpr ⟨0,by decide,by simp⟩
  rw [horb] at hm
  have hw:=binary_weight_of_orbit_mem (n:=8) (d:=254) (e:=d%255) (by decide) (by decide) hm
  rw [show binaryWeight 254=7 by decide] at hw
  intro e
  have h:=binary_weight_strict_of_congruent_pair (t:=8) (by decide) e L
  change binaryWeight (d%255) ≤ L.length+1 at h
  omega

end

end MathFleet.W23.A401119
