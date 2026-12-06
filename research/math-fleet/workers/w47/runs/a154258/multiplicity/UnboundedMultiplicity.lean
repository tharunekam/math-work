module

public import PrimeScale
public import FiberBudget
public import SunGrid
public import SeparatedShifts
public import Mathlib.Data.Finset.Prod
public import FiniteFibers
public import Mathlib.Data.Nat.Prime.Basic

public section
namespace A154258.Multiplicity

abbrev Triple := ℕ × ℕ × ℕ

def total (w : Triple) : ℕ := w.1 + Nat.fib w.2.1 + Nat.fib w.2.2 ^ 2

def Witness (n : ℕ) (w : Triple) : Prop :=
  w.1.Prime ∧ Odd w.1 ∧ 1 < w.2.1 ∧ 1 < w.2.2 ∧
  (Odd (Nat.fib w.2.1) ∨ Odd (Nat.fib w.2.2)) ∧ total w = n

private theorem triple_membership (A B C : Finset ℕ) (w : Triple)
    (h : w ∈ A ×ˢ (B ×ˢ C)) : w.1 ∈ A ∧ w.2.1 ∈ B ∧ w.2.2 ∈ C := by
  obtain ⟨a, b, c⟩ := w
  exact ⟨(Finset.mem_product.mp h).1, Finset.mem_product.mp (Finset.mem_product.mp h).2⟩

private theorem prime_membership (X p : ℕ) (h : p ∈ (Nat.primesLE X).erase 2) :
    p ≠ 2 ∧ p ≤ X ∧ p.Prime := by
  obtain ⟨h₂,hp⟩ := Finset.mem_erase.mp h
  exact ⟨h₂,Nat.mem_primesLE.mp hp⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem multiplicity_in_abstract_prime_box (K B N : ℕ) (P : Finset ℕ)
    (hN : 200*(K+1)<N ∧ B<N) (hP : 0<P.card)
    (primeBound : 2^(9*N+2) ≤ 5*(9*N+2)*P.card)
    (members : ∀ p ∈ P, p≠2 ∧ p≤2^(9*N+2) ∧ p.Prime) :
    ∃ n > B, ∃ W : Finset Triple, K < W.card ∧
      (∀ w ∈ W, Witness n w ∧ B < w.2.1 ∧ B < w.2.2) ∧
      Set.InjOn (fun w : Triple => w.1) (W : Set Triple) := by
  let m := 9*N+2
  let X := 2^m
  let S := P ×ˢ (linearIndices N ×ˢ squareIndices N)
  have point {w : Triple} (hw : w ∈ S) :
      Witness (total w) w ∧ B < w.2.1 ∧ B < w.2.2 ∧
      B < total w ∧ total w ≤ 3*X := by
    change w ∈ P ×ˢ (linearIndices N ×ˢ squareIndices N) at hw
    obtain ⟨hp,hs,ht⟩ := triple_membership P (linearIndices N) (squareIndices N) w hw
    obtain ⟨hn2,hpX,hpp⟩ := members w.1 hp
    change w.1≤X at hpX
    obtain ⟨hslo,hshi,hodd⟩ := linear_bounds hs
    obtain ⟨htlo,hthi⟩ := square_bounds ht
    have hs1 : Nat.fib w.2.1 ≤ X := (fib_le_two_pow _).trans
      (Nat.pow_le_pow_right (by decide) hshi)
    have ht1 : Nat.fib w.2.2 ^ 2 ≤ X := by
      calc
        Nat.fib w.2.2 ^ 2 ≤ (2^w.2.2)^2 := Nat.pow_le_pow_left (fib_le_two_pow _) _
        _ = 2^(w.2.2*2) := (pow_mul ..).symm
        _ ≤ X := Nat.pow_le_pow_right (by decide) (by dsimp [m]; omega)
    have hs2 := Nat.le_fib_self (show 5 ≤ w.2.1 by omega)
    simp only [Witness,total]
    exact ⟨⟨hpp,hpp.odd_of_ne_two hn2,by omega,by omega,Or.inl hodd,True.intro⟩,
      by omega,by omega,by omega,by omega⟩
  have cardS : S.card = P.card*(N*N) := by
    simp only [S,Finset.card_product,linear_card,square_card]
  have hscale : (3*X+1)*K < P.card*(N*N) :=
    fiber_box_dominates primeBound hP hN.1 (by omega)
  have maps (w : Triple) (hw : w ∈ S.toList) : total w < 3*X+1 := by
    have hx := (point (w := w) (Finset.mem_toList.mp hw)).2.2.2.2
    omega
  obtain ⟨n,_,hL⟩ := Core.exists_large_fiber total S.toList (3*X+1) K maps
    (by simpa only [Finset.length_toList,cardS] using hscale)
  have hcard : (S.filter (fun w => total w = n)).card = (Core.fiber total S.toList n).length := by
    simpa only [Finset.toList_toFinset,List.countP_eq_length_filter,Core.fiber] using
      (S.nodup_toList.card_eq_countP (P := fun w => total w = n))
  have h : K < (S.filter (fun w => total w = n)).card := hL.trans_le hcard.symm.le
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt h)
  obtain ⟨hvs,hvn⟩ := Finset.mem_filter.mp hv
  have hn := (point hvs).2.2.2.1
  refine ⟨n,by omega,S.filter fun w => total w = n,h,?_⟩
  constructor
  · intro w hw
    obtain ⟨hws,hwn⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwit,hs,ht,_⟩ := point hws
    exact ⟨hwn ▸ hwit,hs,ht⟩
  · rintro ⟨p,s,t⟩ hw ⟨q,u,v⟩ hz hp
    change p=q at hp
    subst q
    obtain ⟨hw,hnw⟩ := Finset.mem_filter.mp hw
    obtain ⟨hz,hnz⟩ := Finset.mem_filter.mp hz
    change (p,s,t) ∈ P ×ˢ (linearIndices N ×ˢ squareIndices N) at hw
    change (p,u,v) ∈ P ×ˢ (linearIndices N ×ˢ squareIndices N) at hz
    obtain ⟨_,hs,ht⟩ := triple_membership P (linearIndices N) (squareIndices N) (p,s,t) hw
    obtain ⟨_,hu,hv⟩ := triple_membership P (linearIndices N) (squareIndices N) (p,u,v) hz
    have ht1 := (square_bounds ht).1
    have hv1 := (square_bounds hv).1
    have hsum : Nat.fib s+Nat.fib t^2 = Nat.fib u+Nat.fib v^2 := by
      change p+Nat.fib s+Nat.fib t^2=n at hnw
      change p+Nat.fib u+Nat.fib v^2=n at hnz
      omega
    obtain ⟨rfl,rfl⟩ := separated_shift_injective
      (square_double_below_linear (by omega) hs ht)
      (square_double_below_linear (by omega) hu hv) (linear_separated hs hu)
      (by omega) (by omega) hsum
    rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem unbounded_multiplicity_distinct_primes (K B : ℕ) :
    ∃ n > B, ∃ W : Finset Triple, K < W.card ∧
      (∀ w ∈ W, Witness n w ∧ B < w.2.1 ∧ B < w.2.2) ∧
      Set.InjOn (fun w : Triple => w.1) (W : Set Triple) := by
  let N := B + 200*(K+1) + 1
  let m := 9*N+2
  let X := 2^m
  let P := (Nat.primesLE X).erase 2
  have hN : 200*(K+1) < N ∧ B < N := by dsimp [N]; omega
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hX : 3 ≤ X := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ m by dsimp [m]; omega)
    exact le_trans (by decide : 3 ≤ 2^2) h
  have h2 : 2 ∈ Nat.primesLE X := Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
  have h3 : 3 ∈ P := Finset.mem_erase.mpr ⟨by decide,Nat.mem_primesLE.mpr ⟨hX,Nat.prime_three⟩⟩
  have hP : 0 < P.card := Finset.card_pos.mpr ⟨3,h3⟩
  have hcount : Nat.primeCounting X = P.card + 1 := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact (Finset.card_erase_add_one h2).symm
  have primeBound : X ≤ 5*m*P.card := by
    have h := prime_scale m hm
    change X ≤ (Nat.primeCounting X+2)*m+1 at h
    rw [hcount] at h
    exact prime_box_size hm hP (by simpa only [Nat.add_assoc] using h)
  exact multiplicity_in_abstract_prime_box K B N P hN hP primeBound
    (fun p h => prime_membership X p h)

theorem unbounded_multiplicity (K B : ℕ) :
    ∃ n > B, ∃ W : Finset Triple, K < W.card ∧
      ∀ w ∈ W, Witness n w ∧ B < w.2.1 ∧ B < w.2.2 := by
  obtain ⟨n,hn,W,hW,h,_⟩ := unbounded_multiplicity_distinct_primes K B
  exact ⟨n,hn,W,hW,h⟩

end A154258.Multiplicity

#print axioms A154258.Multiplicity.unbounded_multiplicity_distinct_primes

#print axioms A154258.Multiplicity.unbounded_multiplicity
