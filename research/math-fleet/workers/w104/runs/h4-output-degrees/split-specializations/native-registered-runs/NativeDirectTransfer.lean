module
public import SixFromSlopes
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Ring

@[expose] public section
namespace OMA.S_oeis_a401119

open Classical

/-- Differential uniformity of x ↦ x^d on GF(2^n). -/
noncomputable def diffUnif (n d : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ a : GaloisField 2 n, a ≠ 0 ∧ ∃ b : GaloisField 2 n,
    m = Set.ncard {x : GaloisField 2 n | (x + a) ^ d + x ^ d = b}}

end OMA.S_oeis_a401119

namespace MathFleet.W23.A401119
open OMA.S_oeis_a401119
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


end MathFleet.W23.A401119

namespace MathFleet.W23.A401119
open OMA.S_oeis_a401119
theorem galoisField_subfield_embeds {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) :
    Nonempty (GaloisField 2 t →ₐ[ZMod 2] GaloisField 2 n) := by
  apply FiniteField.nonempty_algHom_of_finrank_dvd
  rw [GaloisField.finrank 2 ht, GaloisField.finrank 2 hn]
  exact hdiv


end MathFleet.W23.A401119

namespace MathFleet.W23.A401119
open OMA.S_oeis_a401119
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


end MathFleet.W23.A401119

namespace MathFleet.W104.Mersenne
open MathFleet.W23.A401119 OMA.S_oeis_a401119 A401119.FoldedMersenne

private theorem folded_trace_eq {K : Type} [Field K] [CharP K 2] (u : K) (t : ℕ) :
    partialTrace u t = asTraceSum t u := by
  induction t with
  | zero => simp [partialTrace,asTraceSum]
  | succ t ih => rw [partialTrace,ih,asTraceSum_shift]

private theorem map_trace {K L : Type} [Field K] [Field L] [CharP K 2] [CharP L 2]
    (f : K →+* L) (u : K) (t : ℕ) :
    partialTrace (f u) t = f (asTraceSum t u) := by
  rw [folded_trace_eq]
  simp only [asTraceSum,map_sum,map_pow]

/-- A collision of two nonzero half-field partial-trace slopes gives a lower
bound of six for the canonical full-field differential uniformity. -/
theorem canonical_six_of_collision {m : ℕ} (hm : m ≠ 0) (t : ℕ)
    (u v b : GaloisField 2 m) (hu : u ≠ 0) (hv : v ≠ 0) (hd : u ≠ v)
    (eu : asTraceSum t u=b*u) (ev : asTraceSum t v=b*v) :
    6 ≤ diffUnif (m+m) (2^t-1) := by
  classical
  have hN : m+m≠0 := by omega
  obtain ⟨f⟩ := galoisField_subfield_embeds hm hN (dvd_add (dvd_refl m) (dvd_refl m))
  have lift (z : GaloisField 2 m) : ∃ x : GaloisField 2 (m+m), tag x = f z := by
    apply (galoisField_artinSchreier_iff hN (f z)).2
    apply asTraceSum_double_of_fixed
    let : Fintype (GaloisField 2 m) := Fintype.ofFinite _
    have hz : z^(2^m)=z := by
      rw [←GaloisField.card 2 m hm,Nat.card_eq_fintype_card,FiniteField.pow_card]
    rw [←map_pow,hz]
  have transfer (w : GaloisField 2 m) (ew : asTraceSum t w = b*w) :
      partialTrace (f w) t = f b*f w := by
    calc
      partialTrace (f w) t = f (asTraceSum t w) := map_trace f.toRingHom w t
      _ = f b * f w := by rw [ew,map_mul]
  obtain ⟨points,hi,hpoints⟩ := indexed_six_from_slopes t (f u) (f v) (f b)
    ((map_ne_zero f).mpr hu) ((map_ne_zero f).mpr hv)
    (fun e => hd (f.injective e)) (transfer u eu) (transfer v ev) (lift u) (lift v)
  have hsub : Set.range points ⊆ differenceFiber (2^t-1) 1 (f b) := by
    rintro _ ⟨i, rfl⟩
    exact hpoints i
  have hcard : 6 ≤ (differenceFiber (2^t-1) 1 (f b)).ncard := by
    simpa only [Set.ncard_range_of_injective hi, Nat.card_fin] using
      (Set.ncard_le_ncard hsub)
  exact hcard.trans (ncard_differenceFiber_le_diffUnif (m+m) (2^t-1)
    1 (f b) one_ne_zero)

#print axioms canonical_six_of_collision
end MathFleet.W104.Mersenne
