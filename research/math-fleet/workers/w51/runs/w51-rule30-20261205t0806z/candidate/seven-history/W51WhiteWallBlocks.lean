import W51WhiteWallInteger
import W51ForcedPrefixes

/-! Contiguous white blocks in the autonomous boundary trace are
exactly the visits of the integer orbit to dyadic multiples. Arbitrarily
deep such visits from every seed would suffice for all of canonical
R2.H2. The visit hypothesis is left explicit. -/
namespace W51.WhiteWallBlocks
open W51.ForcedHalf W51.WhiteWallInteger

private theorem no_low_bits (n d : Nat) :
    (∀ j, j<d → n.testBit j=false) ↔ 2^d ∣ n := by
  rw [Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro no
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow,Nat.zero_testBit]
    by_cases small : j<d
    · rw [decide_eq_true small,Bool.true_and,no j small]
    · rw [decide_eq_false small,Bool.false_and]
  · intro eq j small
    have e := congrArg (fun x : Nat => x.testBit j) eq
    change (n%2^d).testBit j=(0:Nat).testBit j at e
    rwa [Nat.testBit_mod_two_pow,decide_eq_true small,Bool.true_and,Nat.zero_testBit] at e

private theorem zero_row : Evolves (fun _ => false) (fun _ _ => false) :=
  ⟨fun _ => rfl,fun _ _ => rfl⟩

theorem orbit_from (n a t : Nat) : orbit (orbit n a) t=orbit n (a+t) := by
  induction t with
  | zero => rfl
  | succ t ih => change step (orbit (orbit n a) t)=step (orbit n (a+t)); rw [ih]

theorem white_block_iff (n a d : Nat) :
    (∀ i, i<d → orbit n (a+i)%2=0) ↔ 2^d ∣ orbit n a := by
  rw [←no_low_bits]
  let x := orbit n a
  let X := western x
  have ex := (integer_half x).1
  constructor
  · intro before j hj
    classical
    apply Classical.byContradiction
    intro ne
    obtain ⟨i,le,first⟩ := first_of_mismatch (X 0) (fun _ => false) j ne
    have diff := (first_observation ex zero_row i 0 first).2
    have hit := Nat.mod_two_eq_zero_iff_testBit_zero.mp (before i (by omega))
    apply diff
    change (orbit (orbit n a) (0+i)).testBit 0=false
    rwa [Nat.zero_add,orbit_from]
  · intro init i hi
    have e := W51.ForcedPrefixes.prefix_local ex zero_row d init i 0 (by omega)
    apply Nat.mod_two_eq_zero_iff_testBit_zero.mpr
    change (orbit (orbit n a) i).testBit 0=false at e
    rwa [orbit_from] at e

/-- A divisibility statement for one explicit integer map suffices
for every isolated periodic driver and every finite western row. -/
theorem h2_of_dyadic_visits
    (visits : ∀ n p : Nat, ∃ t, 2^p ∣ orbit n t) : W51.IsolatedDriver.H2 := by
  apply h2_iff_even_iterate.mpr
  intro n a p two
  obtain ⟨t,hit⟩ := visits (orbit n a) p
  rw [orbit_from] at hit
  have block := (white_block_iff n (a+t) p).mpr hit
  let k := (t+p-1)/p
  have div := Nat.div_add_mod (t+p-1) p
  have rem := Nat.mod_lt (t+p-1) (by omega : 0<p)
  have lo : t≤k*p := by dsimp only [k]; rw [Nat.mul_comm]; omega
  have hi : k*p<t+p := by dsimp only [k]; rw [Nat.mul_comm]; omega
  have e := block (k*p-t) (by omega)
  exact ⟨k,by rwa [show a+t+(k*p-t)=a+k*p by omega] at e⟩

#print axioms orbit_from
#print axioms white_block_iff
#print axioms h2_of_dyadic_visits
end W51.WhiteWallBlocks
