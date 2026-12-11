import PrimeBlockUpper

/-! A finite form of Moser's length-by-length sandwich for the registered
consecutive odd-prime block count, with the exact endpoint loss for each length.
The classical asymptotic is due to L. Moser, Canadian Mathematical Bulletin 6
(1963), 159–161, DOI 10.4153/CMB-1963-013-1. -/

namespace Erdos358PrimeBlocks

open Finset

noncomputable def lengthClass (x n : ℕ) : Finset (ℕ × ℕ) :=
  (blocks x).filter (fun q => q.2-q.1-1=n)

noncomputable def lengthPrimes (x n : ℕ) : Finset ℕ :=
  (Nat.primesLE ((x-1)/(n+1))).erase 2

/-- The block beginning at the first odd prime minimizes weight at each length. -/
theorem prefix_min (a j : ℕ) : total j ≤ total (a+j)-total a := by
  have eq : total (a+j)-total a = ∑ i ∈ range j, Nat.nth Nat.Prime (a+i+1) := by
    simp [total,sum_range_add]
  rw [eq]
  exact sum_le_sum fun i _ => Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega : i+1≤a+i+1)

private theorem total_mono' : Monotone total := by
  apply monotone_nat_of_le_succ
  intro n
  simp [total,sum_range_succ]

/-- Counting by starting prime gives the upper estimate at each individual length. -/
theorem length_upper (x n : ℕ) : (lengthClass x n).card ≤ (lengthPrimes x n).card := by
  classical
  apply card_le_card_of_injOn (fun q : ℕ × ℕ => Nat.nth Nat.Prime (q.1+1))
  · rintro ⟨a,b⟩ hh
    obtain ⟨blk,len⟩ := mem_filter.mp hh
    obtain ⟨_,hab,hw⟩ := mem_filter.mp blk
    change a<b at hab
    change total b-total a<x at hw
    change b-a-1=n at len
    have ends : a+(n+1)=b := by omega
    have minw := block_weight_lower a (n+1)
    rw [ends] at minw
    have short : (n+1)*(Nat.nth Nat.Prime (a+1)+((n+1)-1))≤x-1 := by omega
    have smaller : (n+1)*Nat.nth Nat.Prime (a+1) ≤ x-1 :=
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans short
    have hp := Nat.prime_nth_prime (a+1)
    have pos := Nat.add_two_le_nth_prime (a+1)
    change Nat.nth Nat.Prime (a+1) ∈
      (Nat.primesLE ((x-1)/(n+1))).erase 2
    apply mem_erase.mpr
    refine ⟨by omega,Nat.mem_primesLE.mpr ⟨?_,hp⟩⟩
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mpr (by simpa only [Nat.mul_comm] using smaller)
  · rintro ⟨a,b⟩ h₁ ⟨c,d⟩ h₂ eq
    obtain ⟨first,l₁⟩ := mem_filter.mp h₁
    obtain ⟨second,l₂⟩ := mem_filter.mp h₂
    have ab : a<b := (mem_filter.mp first).2.1
    have cd : c<d := (mem_filter.mp second).2.1
    change b-a-1=n at l₁
    change d-c-1=n at l₂
    change Nat.nth Nat.Prime (a+1)=Nat.nth Nat.Prime (c+1) at eq
    have same := Nat.nth_injective Nat.infinite_setOfPred_prime eq
    exact Prod.ext (by omega) (by omega)

/-- Counting by final prime loses at most n of the candidate odd primes
when the block length is n+1. Each lost prime has a different rank in [1,n]. -/
theorem length_lower (x n : ℕ) : (lengthPrimes x n).card ≤ (lengthClass x n).card+n := by
  classical
  let P := lengthPrimes x n
  let good := P.filter (fun p => n+1≤Nat.primeCounting' p)
  let bad := P.filter (fun p => ¬n+1≤Nat.primeCounting' p)
  have prime {p : ℕ} (h : p∈P) := (Nat.mem_primesLE.mp (mem_erase.mp h).2).2
  have distinct {p q : ℕ} (hp : p∈P) (hq : q∈P)
      (eq : Nat.primeCounting' p=Nat.primeCounting' q) : p=q := by
    calc
      p=Nat.nth Nat.Prime (Nat.primeCounting' p) := (Nat.nth_count (prime hp)).symm
      _=Nat.nth Nat.Prime (Nat.primeCounting' q) := congrArg (Nat.nth Nat.Prime) eq
      _=q := Nat.nth_count (prime hq)
  have pos {p : ℕ} (hp : p∈P) : 0<Nat.primeCounting' p := by
    by_contra! zero
    have id := Nat.nth_count (prime hp)
    change Nat.nth Nat.Prime (Nat.primeCounting' p) = p at id
    rw [show Nat.primeCounting' p=0 by omega,Nat.nth_prime_zero_eq_two] at id
    exact (mem_erase.mp hp).1 id.symm
  have a : good.card ≤ (lengthClass x n).card := by
    let cuts (p : ℕ) := (Nat.primeCounting' p-(n+1),Nat.primeCounting' p)
    apply card_le_card_of_injOn cuts
    · intro p h
      obtain ⟨hp,rank⟩ := mem_filter.mp h
      have top := (Nat.mem_primesLE.mp (mem_erase.mp hp).2).1
      have size : p≤x := top.trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
      have room : n+1≤(x-1)/p := (Nat.le_div_iff_mul_le (prime hp).pos).mpr
        (by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mp top)
      exact mem_filter.mpr ⟨endpoint_mem (prime hp) size (Nat.succ_pos _) room rank,
        by change Nat.primeCounting' p-(Nat.primeCounting' p-(n+1))-1=n; omega⟩
    · intro p hp q hq eq
      exact distinct (mem_filter.mp hp).1 (mem_filter.mp hq).1 (congrArg Prod.snd eq)
  have b : bad.card≤n := by
    calc
      bad.card ≤ (range n).card := by
        apply card_le_card_of_injOn (fun p => Nat.primeCounting' p-1)
        · intro p h
          obtain ⟨hp,rank⟩ := mem_filter.mp h
          have nz := pos hp
          apply mem_range.mpr
          change Nat.primeCounting' p-1<n
          omega
        · intro p hp q hq eq
          have pp := pos (mem_filter.mp hp).1
          have pq := pos (mem_filter.mp hq).1
          change Nat.primeCounting' p-1 = Nat.primeCounting' q-1 at eq
          exact distinct (mem_filter.mp hp).1 (mem_filter.mp hq).1 (by omega)
      _ = n := card_range _
  have part : good.card+bad.card=P.card := card_filter_add_card_filter_not ..
  change P.card ≤ _
  omega

/-- Once the next prefix exceeds the strict sum cutoff, the per-length bounds
add to a triangular error. Multiplication by two keeps the result integral. -/
theorem moser_finite_sandwich {x J : ℕ} (cap : x≤total (J+1)) :
    (blocks x).card ≤ ∑ n ∈ range J, (lengthPrimes x n).card ∧
    2*(∑ n ∈ range J, (lengthPrimes x n).card) ≤ 2*(blocks x).card+J*(J-1) := by
  classical
  have splits : (blocks x).card = ∑ n ∈ range J, (lengthClass x n).card := by
    apply card_eq_sum_card_fiberwise (f:=fun q : ℕ × ℕ => q.2-q.1-1)
    rintro ⟨a,b⟩ h
    obtain ⟨_,hab,hw⟩ := mem_filter.mp h
    change a<b at hab
    change total b-total a<x at hw
    have w := prefix_min a (b-a)
    rw [show a+(b-a)=b by omega] at w
    have len : b-a≤J := by
      by_contra! no
      exact (Nat.not_lt_of_ge ((total_mono' no).trans w)) (hw.trans_le cap)
    apply mem_range.mpr
    change b-a-1<J
    omega
  rw [splits]
  refine ⟨sum_le_sum (fun n _ => length_upper x n),?_⟩
  have lower := Finset.sum_le_sum (s:=range J) (fun n _ => length_lower x n)
  rw [sum_add_distrib] at lower
  have twice := Nat.mul_le_mul_left 2 lower
  have tri := sum_range_id_mul_two J
  rw [Nat.mul_comm _ 2] at tri
  rw [Nat.mul_add,tri] at twice
  exact twice

end Erdos358PrimeBlocks

#print axioms Erdos358PrimeBlocks.prefix_min
#print axioms Erdos358PrimeBlocks.length_upper
#print axioms Erdos358PrimeBlocks.length_lower
#print axioms Erdos358PrimeBlocks.moser_finite_sandwich
