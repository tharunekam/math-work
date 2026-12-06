import W51WallFullFibre
import W51SevenHistory

/-! A length-5k spatial synchronization word gives an explicit list of
the exceptional output rows. On m disjoint blocks its length is
(2^(5*k)-1)^m, while the whole output interval has length 2^(5*k*m).
An output outside the list has no finite k-step predecessor or has
distinct finite predecessors for every possible boundary history. -/
namespace W51.WallFibreExceptions

open W51.ForcedHalf W51.WallFullFibre W51.WallCascade W51.WallCascadePhysical

def bank (q missing high : Nat) : Nat → List Nat
  | 0 => List.range high
  | m+1 => (bank q missing high m).flatMap (fun h =>
      ((List.range q).erase missing).map (fun d => q*h+d))

def exceptions (q missing m : Nat) := bank q missing 1 m

private theorem flat_length (q : Nat) (xs : List Nat) (f : Nat → List Nat)
    (len : ∀ x, (f x).length=q) : (xs.flatMap f).length=xs.length*q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,len,ih,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem bank_length (q missing high m : Nat) (hm : missing<q) :
    (bank q missing high m).length=high*(q-1)^m := by
  induction m with
  | zero => simp [bank]
  | succ m ih =>
    rw [bank,flat_length (q-1) _ _ (fun _ => by
      rw [List.length_map,List.length_erase_of_mem (List.mem_range.mpr hm),List.length_range]),
      ih,Nat.pow_succ,Nat.mul_assoc]

theorem exception_length (q missing m : Nat) (hm : missing<q) :
    (exceptions q missing m).length=(q-1)^m := by
  simpa only [exceptions,Nat.one_mul] using bank_length q missing 1 m hm

theorem alternative (q missed high m n : Nat) (hq : 0<q) (bound : n<high*q^m) :
    n∈bank q missed high m ∨ ∃ i, i<m ∧ (n/q^i)%q=missed := by
  induction m generalizing n with
  | zero =>
    apply Or.inl
    apply List.mem_range.mpr
    simpa only [Nat.pow_zero,Nat.mul_one] using bound
  | succ m ih =>
    have smaller : n/q<high*q^m := (Nat.div_lt_iff_lt_mul hq).mpr (by
      simpa only [Nat.pow_succ,Nat.mul_assoc] using bound)
    by_cases first : n%q=missed
    · exact Or.inr ⟨0,by omega,by simpa only [Nat.pow_zero,Nat.div_one] using first⟩
    · rcases ih (n/q) smaller with past|⟨i,hi,found⟩
      · apply Or.inl
        apply List.mem_flatMap.mpr
        refine ⟨n/q,past,List.mem_map.mpr ⟨n%q,?_,Nat.div_add_mod n q⟩⟩
        exact (List.mem_erase_of_ne first).mpr (List.mem_range.mpr (Nat.mod_lt _ hq))
      · right
        refine ⟨i+1,by omega,?_⟩
        rw [Nat.div_div_eq_div_mul,Nat.mul_comm q (q^i),← Nat.pow_succ] at found
        exact found

def missing (k : Nat) := W51.SevenHistory.pack (fun i => (reset k).getD i false) (5*k) 0

theorem missing_bound (k : Nat) : missing k<2^(5*k) := W51.SevenHistory.packed_bound _ _ _

theorem read_list (y : Nat → Bool) (d : Nat) (xs : List Bool)
    (agree : ∀ i, i<xs.length → y (d+i)=xs.getD i false) : read y d xs.length=xs := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    have head : y d=x := agree 0 (by simp)
    change y d :: read y (d+1) xs.length=x::xs
    rw [head]
    apply congrArg (List.cons _)
    apply ih
    intro i hi
    rw [show d+1+i=d+(i+1) by omega]
    exact agree (i+1) (by change i+1<xs.length+1; omega)

theorem occurrence (k i n : Nat) (found : (n/(2^(5*k))^i)%(2^(5*k))=missing k) :
    read (fun j => n.testBit j) ((5*k)*i) (5*k)=reset k := by
  rw [← reset_length k]
  apply read_list
  intro j hj
  have inside : j<5*k := by simpa only [reset_length] using hj
  have bits := congrArg (fun x : Nat => x.testBit j) found
  change ((n/(2^(5*k))^i)%(2^(5*k))).testBit j=(missing k).testBit j at bits
  rw [← Nat.pow_mul,Nat.testBit_mod_two_pow,decide_eq_true inside,Bool.true_and,
    Nat.testBit_div_two_pow,missing,W51.SevenHistory.packed_value _ _ _ _ inside,Nat.zero_add] at bits
  simpa only [Nat.add_comm j ((5*k)*i),reset_length] using bits

/-- Outside an exponentially shrinking exceptional fraction, a finite
physical predecessor implies every one of the 2^k different histories.
The word of k forcing bits may be changed independently. -/
theorem complete_or_bank {w X} (ex : Evolves w X) (k high m n : Nat) (positive : 0<k)
    (bound : n<high*(2^(5*k))^m) (last : ∀ j, X k j=n.testBit j)
    (finite : ∃ K, ∀ j, K≤j → X 0 j=false) :
    n∈bank (2^(5*k)) (missing k) high m ∨ ∀ v b : Nat → Bool,
      let u := lift v b k (X k)
      (∃ K, ∀ j, K≤j → u j=false) ∧ simulate v u k=X k ∧
        ∀ i, i<k → simulate v u i 0=b i := by
  rcases alternative (2^(5*k)) (missing k) high m n (Nat.two_pow_pos _) bound with listed|⟨i,_,hit⟩
  · exact Or.inl listed
  · right
    intro v b
    have word := occurrence k i n hit
    rw [← show X k=(fun j => n.testBit j) from funext last] at word
    have full := all_histories ex k ((5*k)*i) positive finite word v b
    exact ⟨full.1,full.2.1,full.2.2.1⟩

theorem complete_or_listed {w X} (ex : Evolves w X) (k m n : Nat) (positive : 0<k)
    (bound : n<(2^(5*k))^m) (last : ∀ j, X k j=n.testBit j)
    (finite : ∃ K, ∀ j, K≤j → X 0 j=false) :
    n∈exceptions (2^(5*k)) (missing k) m ∨ ∀ v b : Nat → Bool,
      let u := lift v b k (X k)
      (∃ K, ∀ j, K≤j → u j=false) ∧ simulate v u k=X k ∧
        ∀ i, i<k → simulate v u i 0=b i := by
  exact complete_or_bank ex k 1 m n positive (by simpa only [Nat.one_mul] using bound) last finite

#print axioms bank_length
#print axioms exception_length
#print axioms complete_or_bank
#print axioms missing_bound
#print axioms occurrence
#print axioms complete_or_listed
end W51.WallFibreExceptions
