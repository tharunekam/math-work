import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K]

def differenceFiber (d : ℕ) (a b : K) : Set K :=
  {x : K | (x + a) ^ d + x ^ d = b}

theorem ncard_differenceFiber_le_diffUnif (n d : ℕ) (a b : GaloisField 2 n)
    (ha : a ≠ 0) :
    (differenceFiber d a b).ncard ≤ OMA.S_oeis_a401119.diffUnif n d := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply le_csSup
  · refine ⟨Nat.card (GaloisField 2 n), ?_⟩
    rintro m ⟨u, hu, v, rfl⟩
    exact Set.ncard_le_card _
  · exact ⟨a, ha, b, rfl⟩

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

end

section

variable {K : Type*} [Field K] [CharP K 2]

/-- Absolute trace polynomial evaluated at x; defined without a finiteness assumption. -/
def asTraceSum (n : ℕ) (x : K) : K := ∑ i ∈ Finset.range n, x^(2^i)

theorem as_square_add (a b : K) : (a+b)^2=a^2+b^2 := by
  change (a+b)^(2^1)=a^(2^1)+b^(2^1)
  rw [add_pow_char_pow]

omit [CharP K 2] in
theorem as_frob_succ (x : K) (n : ℕ) : (x^(2^n))^2=x^(2^(n+1)) := by
  rw [←pow_mul,pow_succ 2 n]

omit [CharP K 2] in
theorem asTraceSum_succ (n : ℕ) (x : K) :
    asTraceSum (n+1) x=asTraceSum n x+x^(2^n) := Finset.sum_range_succ _ _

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

theorem asTraceSum_square (n : ℕ) (x : K) :
    asTraceSum n (x^2)=(asTraceSum n x)^2 := by
  induction n with
  | zero => simp [asTraceSum]
  | succ n ih =>
    rw [asTraceSum_succ,asTraceSum_succ,as_square_add,ih]
    have h : (x^2)^(2^n)=(x^(2^n))^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    rw [h]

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

omit [CharP K 2] in
theorem asTraceSum_add_length (m n : ℕ) (x : K) :
    asTraceSum (m+n) x=asTraceSum m x+asTraceSum n (x^(2^m)) := by
  induction n with
  | zero => simp [asTraceSum]
  | succ n ih =>
    have h : (x^(2^m))^(2^n)=x^(2^(m+n)) := by rw [←pow_mul,pow_add]
    rw [Nat.add_succ,asTraceSum_succ,ih,asTraceSum_succ,h,add_assoc]

theorem asTraceSum_double_of_fixed {m : ℕ} {x : K} (hx : x^(2^m)=x) :
    asTraceSum (m+m) x=0 := by rw [asTraceSum_add_length,hx,CharTwo.add_self_eq_zero]

/-- Explicit right inverse on the trace-zero subspace once beta has trace one.
The ith weight is a partial trace of beta. -/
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

/-- The Artin–Schreier map has image the trace-zero elements. A trace-one
coefficient supplies an explicit preimage via asWeighted. -/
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

theorem algebraMap_trace_eq_asTraceSum {n : ℕ} (hn : n≠0) (x : GaloisField 2 n) :
    algebraMap (ZMod 2) (GaloisField 2 n) (Algebra.trace (ZMod 2) (GaloisField 2 n) x)=
      asTraceSum n x := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow,GaloisField.finrank 2 hn,Nat.card_zmod,asTraceSum]

theorem galoisField_artinSchreier_iff {n : ℕ} (hn : n≠0) (a : GaloisField 2 n) :
    (∃ y : GaloisField 2 n, y^2+y=a) ↔ asTraceSum n a=0 := by
  obtain ⟨β,hβ⟩ := Algebra.trace_surjective (ZMod 2) (GaloisField 2 n) 1
  have hβ' : asTraceSum n β=1 := by rw [←algebraMap_trace_eq_asTraceSum hn,hβ,map_one]
  apply exists_artinSchreier_iff_trace_zero (β:=β) _ hβ'
  intro x
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  rw [←GaloisField.card 2 n hn,Nat.card_eq_fintype_card,FiniteField.pow_card]

theorem galoisField_artinSchreier_iff_algebraTrace {n : ℕ} (hn : n≠0) (a : GaloisField 2 n) :
    (∃ y : GaloisField 2 n, y^2+y=a) ↔ Algebra.trace (ZMod 2) (GaloisField 2 n) a=0 := by
  rw [galoisField_artinSchreier_iff hn,←algebraMap_trace_eq_asTraceSum hn]
  constructor
  · intro h
    apply (algebraMap (ZMod 2) (GaloisField 2 n)).injective
    simpa only [map_zero] using h
  · intro h
    rw [h,map_zero]


end

section

theorem asTraceSum_add {K : Type*} [Field K] [CharP K 2] (m : ℕ) (a b : K) :
    asTraceSum m (a+b)=asTraceSum m a+asTraceSum m b := by
  simp only [asTraceSum,add_pow_char_pow,Finset.sum_add_distrib]

theorem direction_trace_bit_of_fixed {K : Type*} [Field K] [CharP K 2]
    {m : ℕ} {z : K} (hz : z^(2^m)=z) : asTraceSum m z=0 ∨ asTraceSum m z=1 := by
  let T:=asTraceSum m z
  have he:=asTraceSum_shift m z
  rw [asTraceSum_succ,hz] at he
  have hT : T^2=T := add_right_cancel he
  have h0 : T*(T-1)=0 := calc
    _=T^2-T := by ring
    _=0 := sub_eq_zero.mpr hT
  rcases mul_eq_zero.mp h0 with h|h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

theorem as_exists_fixed_root_iff {m : ℕ} (hm : 0 < m) {c : GaloisField 2 (m+m)}
    (hc : c^(2^m)=c) :
    (∃ y : GaloisField 2 (m+m), y^(2^m)=y ∧ y^2+y=c) ↔ asTraceSum m c=0 := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [asTraceSum_artinSchreier,hy]
    exact CharTwo.add_self_eq_zero y
  · intro htr
    obtain ⟨y,hy⟩ := (galoisField_artinSchreier_iff (n:=m+m) (by omega) c).mpr
      (asTraceSum_double_of_fixed hc)
    have hyadd : y^(2^m)+y=0 := by rw [←asTraceSum_artinSchreier,hy,htr]
    exact ⟨y,CharTwo.add_eq_zero.mp hyadd,hy⟩

section

variable {K : Type*} [Field K]

theorem inverse_twist_tag (d : ℕ) (x : K) :
    (x ^ 2 + x) ^ (d + 1) = x ^ (d + 1) * (x + 1) ^ (d + 1) := by
  rw [← mul_pow, show x ^ 2 + x = x * (x + 1) by ring]

theorem inverse_twist_cleared_derivative (d : ℕ) (x : K) :
    ((x + 1) ^ d + x ^ d) * (x * (x + 1)) =
      (x + 1) ^ (d + 1) * x + x ^ (d + 1) * (x + 1) := by
  simp only [pow_succ]
  ring

theorem inverse_twist_derivative {d : ℕ} {x t a b : K} (ht : t ≠ 0)
    (hx : x ≠ 0) (hx1 : x + 1 ≠ 0) (ha : x ^ (d+1) = a)
    (hb : (x+1) ^ (d+1) = b) (he : x*(x+1) = t*(b*x + a*(x+1))) :
    (x+1)^d+x^d = t⁻¹ := by
  apply mul_right_cancel₀ (mul_ne_zero hx hx1)
  calc
    _ = b*x + a*(x+1) := by rw [inverse_twist_cleared_derivative,ha,hb]
    _ = t⁻¹ * (x*(x+1)) := by rw [he,← mul_assoc,inv_mul_cancel₀ ht,one_mul]

end

end

end MathFleet.W23.A401119
