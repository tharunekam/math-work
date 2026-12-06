import W51ResetPathWitness
import W51ObservationGrowth

/-! The maximum elapsed time over all finite packed inputs is an attained
physical maximum. The sequence of these maxima is subadditive in the
number of pair resets. -/
namespace W51.ResetExtremalCost
open W51.SevenHistory W51.BlackPairDelay W51.MovingPair W51.MovingPairGrowth
open W51.ResetPathExact W51.ResetPathWitness

private def best (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if f (best f n) ≤ f (n+1) then n+1 else best f n

private theorem best_spec (f : Nat → Nat) (n : Nat) :
    best f n≤n ∧ ∀ i, i≤n → f i≤f (best f n) := by
  induction n with
  | zero =>
    refine ⟨Nat.le_refl _,?_⟩
    intro i hi
    have : i=0 := by omega
    subst i
    exact Nat.le_refl _
  | succ n ih =>
    rw [best]
    by_cases h : f (best f n)≤f (n+1)
    · rw [if_pos h]
      refine ⟨Nat.le_refl _,?_⟩
      intro i hi
      by_cases atEnd : i=n+1
      · subst i
        exact Nat.le_refl _
      · exact Nat.le_trans (ih.2 i (by omega)) h
    · rw [if_neg h]
      refine ⟨by omega,?_⟩
      intro i hi
      by_cases atEnd : i=n+1
      · rw [atEnd]
        omega
      · exact ih.2 i (by omega)

def witness (n : Nat) : Nat := best (fun a => elapsed a n) (2^(7+11*n)-1)

def maximum (n : Nat) : Nat := elapsed (witness n) n

theorem witness_small (n : Nat) : witness n<2^(7+11*n) := by
  have h := (best_spec (fun a => elapsed a n) (2^(7+11*n)-1)).1
  have p := Nat.two_pow_pos (7+11*n)
  dsimp only [witness]
  omega

theorem upper (word n : Nat) : elapsed word n≤maximum n := by
  let w := 7+11*n
  let short := word%2^w
  have small : short<2^w := Nat.mod_lt _ (Nat.two_pow_pos _)
  have start : Agree (7+11*n) short (orbit word 0) := mod_agree w word
  have labels := realizes n w short (orbit word) (Nat.le_refl _) start
    (fun i _ => orbit_edge w word i)
  have same (j : Nat) (hj : j≤n) : elapsed short j=elapsed word j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change elapsed short j+delay (orbit short j)=elapsed word j+delay (orbit word j)
      rw [ih (by omega),labels j (by omega)]
  rw [←same n (Nat.le_refl _)]
  exact (best_spec (fun a => elapsed a n) (2^w-1)).2 short (by omega)

theorem elapsed_append (word m n : Nat) :
    elapsed word (m+n)=elapsed word m+elapsed (orbit word m) n := by
  induction m generalizing word with
  | zero => simp [elapsed,orbit]
  | succ m ih =>
    rw [Nat.succ_add,W51.ObservationGrowth.elapsed_uncons,
      W51.ObservationGrowth.elapsed_uncons word m,ih,orbit_shift,Nat.add_assoc]

theorem subadditive (m n : Nat) : maximum (m+n)≤maximum m+maximum n := by
  let word := witness (m+n)
  change elapsed word (m+n)≤maximum m+maximum n
  rw [elapsed_append]
  exact Nat.add_le_add (upper word m) (upper _ n)

theorem envelope (n : Nat) : maximum n≤9*n := by
  have all (word j : Nat) : elapsed word j≤9*j := by
    induction j with
    | zero => simp [elapsed]
    | succ j ih =>
      have top := delay_le (orbit word j)
      rw [elapsed]
      omega
  exact all (witness n) n

theorem block_with_tail (m k r : Nat) :
    maximum (m*k+r)≤k*maximum m+9*r := by
  have blocks (j : Nat) : maximum (m*j)≤j*maximum m := by
    induction j with
    | zero => simp [maximum,elapsed]
    | succ j ih =>
      rw [Nat.mul_succ,Nat.succ_mul]
      exact Nat.le_trans (subadditive _ _) (Nat.add_le_add_right ih _)
  exact Nat.le_trans (subadditive _ _) (Nat.add_le_add (blocks k) (envelope r))

theorem first_three : maximum 1=9 ∧ maximum 2=18 ∧ maximum 3=27 := by
  have eval : elapsed 263589 1=9 ∧ elapsed 263589 2=18 ∧ elapsed 263589 3=27 := by decide +kernel
  have l1 := upper 263589 1
  have l2 := upper 263589 2
  have l3 := upper 263589 3
  have h1 := envelope 1
  have h2 := envelope 2
  have h3 := envelope 3
  omega

theorem physical_upper (n : Nat) (s : Nat → Int → Bool) (evol : Evolves s)
    (A : Nat) (c : Int) (wall : ∀ t, A≤t → s t c=true) :
    arrival s A c n≤A+maximum n := by
  cases n with
  | zero => simp [arrival,maximum,elapsed]
  | succ n =>
    rw [physical_arrival n s evol A c wall]
    exact Nat.add_le_add_left (upper _ _) _

theorem physical_maximum (n : Nat) :
    ∃ s : Nat → Int → Bool, Evolves s ∧ (∀ t, s t 0=true) ∧
      arrival s 0 0 n=maximum n := by
  let w := witness n
  refine ⟨fromWord w,evolves w,black_wall w,?_⟩
  cases n with
  | zero => rfl
  | succ k =>
    have first := physical_delays k (fromWord w) (evolves w) 0 0
      (fun t _ => black_wall w t)
    have trim : ∀ j, j≤k → delay (orbit (initialProfile (fromWord w) 0 0 k) j)=delay (orbit w j) := by
      rw [initial_profile]
      exact realizes k (7+11*k) _ (orbit w) (Nat.le_refl _) (mod_agree _ _)
        (fun i _ => orbit_edge _ _ i)
    have times (j : Nat) (hj : j≤k+1) :
        arrival (fromWord w) 0 0 j=elapsed w j := by
      induction j with
      | zero => rfl
      | succ j ih =>
        change arrival (fromWord w) 0 0 j+
          delay (sample (fromWord w) (arrival (fromWord w) 0 0 j) (0+2*(j : Int)))=
          elapsed w j+delay (orbit w j)
        rw [←first j (by omega),trim j (by omega),ih (by omega)]
    exact times (k+1) (Nat.le_refl _)

#print axioms witness_small
#print axioms upper
#print axioms elapsed_append
#print axioms subadditive
#print axioms envelope
#print axioms block_with_tail
#print axioms first_three
#print axioms physical_upper
#print axioms physical_maximum
end W51.ResetExtremalCost
