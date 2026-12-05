module

prelude
public import FibonacciBounds
public import FiniteFibers
public import FiberBudget
public import ProductFamilies
public import Init.Data.List.Nat.Range
public import Init.Data.List.Range
import Init.RCases

@[expose] public section
namespace A154258.Multiplicity.Core

structure FibonacciLaws (f : Nat → Nat) : Prop where
  zero : f 0 = 0
  one : f 1 = 1
  recurrence : ∀ n, f (n+2) = f n + f (n+1)
  mono : ∀ {a b}, a ≤ b → f a ≤ f b
  strict : ∀ {a b}, 2 ≤ a → a < b → f a < f b
  pos : ∀ n, 0 < f (n+1)
  lower : ∀ {n}, 5 ≤ n → n ≤ f n
  double : ∀ n, f (2*n+1) = f (n+1)^2 + f n^2

abbrev Triple := Nat × Nat × Nat

def sumAt (f : Nat → Nat) (w : Triple) : Nat := w.1+f w.2.1+f w.2.2^2

/-- Enough available primes in one dyadic box give a single input admitting
many different prime summands and two large Fibonacci indices in each witness. -/
theorem dyadic_witnesses_bounded (f : Nat → Nat) (hf : FibonacciLaws f)
    (B K N : Nat) (hB : B < N) (hN : 200*(K+1) < N)
    (ps : List Nat) (huniq : ps.Nodup) (hpos : 0 < ps.length)
    (hmax : ∀ p ∈ ps, p ≤ 2^(9*N+2))
    (hsize : 2^(9*N+2) ≤ 5*(9*N+2)*ps.length) :
    ∃ n > B, n ≤ 3*2^(9*N+2) ∧ ∃ ws : List Triple, K < ws.length ∧ (ws.map Prod.fst).Nodup ∧
      ∀ w ∈ ws, w.1 ∈ ps ∧ B < w.2.1 ∧ B < w.2.2 ∧
        1 < w.2.1 ∧ 1 < w.2.2 ∧ f w.2.1 % 2 = 1 ∧ sumAt f w = n := by
  let m := 9*N+2
  let X := 2^m
  let L := List.range' (6*N+1) N 3
  let Q := List.range' (N+2) N 1
  let S := productFamily ps (productFamily L Q)
  have lin {s : Nat} (hs : s ∈ L) : ∃ i < N, s = 3*(2*N+i)+1 := by
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp hs
    exact ⟨i,hi,by omega⟩
  have sqr {t : Nat} (ht : t ∈ Q) : N+2 ≤ t ∧ t ≤ 2*N+1 := by
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp ht
    omega
  have decode {w : Triple} (hw : w ∈ S) : w.1 ∈ ps ∧ w.2.1 ∈ L ∧ w.2.2 ∈ Q := by
    obtain ⟨hp,hi⟩ := mem_productFamily.mp hw
    exact ⟨hp,mem_productFamily.mp hi⟩
  have point {w : Triple} (hw : w ∈ S) :
      w.1 ∈ ps ∧ B < w.2.1 ∧ B < w.2.2 ∧ 1 < w.2.1 ∧ 1 < w.2.2 ∧
      f w.2.1 % 2 = 1 ∧ B < sumAt f w ∧ sumAt f w ≤ 3*X := by
    obtain ⟨hp,hs,ht⟩ := decode hw
    obtain ⟨i,hi,he⟩ := lin hs
    obtain ⟨hlo,hhi⟩ := sqr ht
    have hpx : w.1 ≤ X := hmax _ hp
    have hfx : f w.2.1 ≤ X := Nat.le_trans (le_two_pow f hf.zero hf.one hf.recurrence _)
      (Nat.pow_le_pow_right (by decide) (show w.2.1 ≤ m by dsimp [m]; omega))
    have htx : f w.2.2 ^ 2 ≤ X := by
      calc
        f w.2.2 ^ 2 ≤ (2^w.2.2)^2 := Nat.pow_le_pow_left (le_two_pow f hf.zero hf.one hf.recurrence _) 2
        _ = 2^(w.2.2*2) := (Nat.pow_mul ..).symm
        _ ≤ X := Nat.pow_le_pow_right (by decide) (show w.2.2*2 ≤ m by dsimp [m]; omega)
    have hpar : f w.2.1 % 2 = 1 := by rw [he]; exact odd_at_three_mul_add_one f hf.one hf.recurrence _
    have hlarge := hf.lower (show 5 ≤ w.2.1 by omega)
    dsimp only [sumAt]
    exact ⟨hp,by omega,by omega,by omega,by omega,hpar,by omega,by omega⟩
  have scard : S.length = ps.length*(N*N) := by
    simp only [S,length_productFamily,L,Q,List.length_range']
  have big : (3*X+1)*K < S.length := by
    rw [scard]
    exact fiber_box_dominates hsize hpos hN (Nat.le_refl _)
  obtain ⟨n,_,heavy⟩ := exists_large_fiber (sumAt f) S (3*X+1) K
    (fun w hw => Nat.lt_succ_of_le (point hw).2.2.2.2.2.2.2) big
  let W := fiber (sumAt f) S n
  have inside {w : Triple} (h : w ∈ W) : w ∈ S ∧ sumAt f w = n := by
    obtain ⟨hin,he⟩ := List.mem_filter.mp h
    exact ⟨hin,of_decide_eq_true he⟩
  obtain ⟨w,hw⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt heavy)
  obtain ⟨hws,hwe⟩ := inside hw
  have hwlo := (point hws).2.2.2.2.2.2.1
  have sundup : S.Nodup := nodup_productFamily huniq
    (nodup_productFamily (List.nodup_range' 3 (by decide)) (List.nodup_range' 1 (by decide)))
  have wundup : W.Nodup := List.Pairwise.filter _ sundup
  have hwupper := (point hws).2.2.2.2.2.2.2
  refine ⟨n,by omega,hwe ▸ hwupper,W,heavy,?_,?_⟩
  · apply nodup_map_of_injective_on _ wundup
    intro w hw z hz hprime
    obtain ⟨hws,he⟩ := inside hw
    obtain ⟨hzs,he'⟩ := inside hz
    obtain ⟨_,hsl,htq⟩ := decode hws
    obtain ⟨_,hul,hvq⟩ := decode hzs
    obtain ⟨i,hi,hs⟩ := lin hsl
    obtain ⟨j,hj,hu⟩ := lin hul
    obtain ⟨ht,ht'⟩ := sqr htq
    obtain ⟨hv,hv'⟩ := sqr hvq
    change w.1 = z.1 at hprime
    dsimp only [sumAt] at he he'
    have eq : f w.2.1 + f w.2.2^2 = f z.2.1 + f z.2.2^2 := by omega
    obtain ⟨h1,h2⟩ := equal_pair_of_separated_shifts
      (fun a b => shift_lt_next hf.mono hf.recurrence hf.double hf.pos a b) hf.strict
      (by omega : 2*w.2.2+1 ≤ w.2.1) (by omega : 2*z.2.2+1 ≤ z.2.1)
      (by omega : w.2.1 = z.2.1 ∨ w.2.1+2 ≤ z.2.1 ∨ z.2.1+2 ≤ w.2.1)
      (by omega) (by omega) eq
    exact Prod.ext hprime (Prod.ext h1 h2)
  · intro w hw
    obtain ⟨hs,he⟩ := inside hw
    obtain ⟨hp,hs,ht,hs',ht',ho,_⟩ := point hs
    exact ⟨hp,hs,ht,hs',ht',ho,he⟩

theorem dyadic_witnesses (f : Nat → Nat) (hf : FibonacciLaws f)
    (B K N : Nat) (hB : B < N) (hN : 200*(K+1) < N)
    (ps : List Nat) (huniq : ps.Nodup) (hpos : 0 < ps.length)
    (hmax : ∀ p ∈ ps, p ≤ 2^(9*N+2))
    (hsize : 2^(9*N+2) ≤ 5*(9*N+2)*ps.length) :
    ∃ n > B, ∃ ws : List Triple, K < ws.length ∧ (ws.map Prod.fst).Nodup ∧
      ∀ w ∈ ws, w.1 ∈ ps ∧ B < w.2.1 ∧ B < w.2.2 ∧
        1 < w.2.1 ∧ 1 < w.2.2 ∧ f w.2.1 % 2 = 1 ∧ sumAt f w = n := by
  obtain ⟨n,hn,_,ws,hs⟩ := dyadic_witnesses_bounded f hf B K N hB hN ps huniq hpos hmax hsize
  exact ⟨n,hn,ws,hs⟩

end A154258.Multiplicity.Core

#print axioms A154258.Multiplicity.Core.dyadic_witnesses_bounded
#print axioms A154258.Multiplicity.Core.dyadic_witnesses
