module
prelude
public import UnfoldedCubicDeadline
public import SecondEllipticCubicPrice
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Nth

@[expose] public section
namespace Erdos41.UnfoldedCubicDeadline
open Set

theorem count_le_index (A : Set ℕ) (inf : A.Infinite) (i N : ℕ)
    (outside : N < Nat.nth (· ∈ A) i) : (A ∩ Set.Icc 1 N).ncard ≤ i := by
  classical
  let f := Nat.nth (· ∈ A)
  have up : StrictMono f := Nat.nth_strictMono inf
  have cover : A ∩ Set.Icc 1 N ⊆ Set.range (fun k : Fin i => f k.val) := by
    rintro x ⟨hx,band⟩
    have hr : Set.range f = A := Nat.range_nth_of_infinite inf
    have hxrange : x ∈ Set.range f := hr.symm ▸ hx
    obtain ⟨j,rfl⟩ := hxrange
    exact ⟨⟨j,up.lt_iff_lt.mp (lt_of_le_of_lt band.2 outside)⟩,rfl⟩
  have small := Set.ncard_le_ncard cover (Set.finite_range _)
  have fi : Function.Injective (fun k : Fin i => f k.val) := fun x y e => Fin.ext (up.injective e)
  rw [Set.ncard_range_of_injective fi] at small
  simpa using small

/-- A local violating rank produces a shortfall for the original
positive counting function at the specified integer threshold. -/
theorem counting_of_window (lo top : ℕ) (bound : ℕ → ℕ)
    (violation : ∀a : ℕ → ℕ,
      (∀i j,lo < i → i ≤ top → lo < j → j ≤ top → a i=a j → i=j) →
      ListTripleBridge.Unique (fun x => ∃i,lo < i ∧ i ≤ top ∧ a i=x) →
      ∃i,lo < i ∧ i ≤ top ∧ bound i < a i)
    (A : Set ℕ) (B : TripleCondition A) (inf : A.Infinite) :
    ∃m : ℕ, lo < m ∧ m ≤ top ∧ (A ∩ Set.Icc 1 (bound m)).ncard < m := by
  classical
  let f := Nat.nth (· ∈ A)
  have up : StrictMono f := Nat.nth_strictMono inf
  let v (i : Fin top) := f i.val
  have inj : Function.Injective v := fun i j h => Fin.ext (up.injective h)
  have sites (i : Fin top) : v i ∈ A := Nat.nth_mem_of_infinite inf i.val
  obtain ⟨i,low,high⟩ := FiniteIndexedDeadline.locate lo top bound violation v
    (fun _ _ e => inj e) (indexed_unique A B v sites)
  have card := count_le_index A inf i.val (bound (i.val+1)) high
  exact ⟨i.val+1,low,i.isLt,Nat.lt_succ_of_le card⟩

/-- In the original positive counting convention, some cube in this
finite universal window contains fewer sites than its cube root. -/
theorem counting_cube_window_88 (A : Set ℕ) (B : TripleCondition A) (inf : A.Infinite) :
    ∃m : ℕ, 2^69 < m ∧ m ≤ 2^88 ∧ (A ∩ Set.Icc 1 (m^3)).ncard < m :=
  counting_of_window (2^69) (2^88) (fun m => m^3) RoundedUnitGrid.explicit A B inf

/-- A shifted cube in the 2^45 window has too few positive sites. -/
theorem shifted_45 (A : Set ℕ) (B : TripleCondition A) (inf : A.Infinite) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 2^45 ∧ (A ∩ Icc 1 ((m+17769884893)^3)).ncard < m :=
  counting_of_window 0 (2^45) (fun i => (i+17769884893)^3)
    AdditiveUnit45Window.shifted A B inf

theorem counts (A : Set ℕ) (infinite : A.Infinite) (p q : ℕ) (pp : 0 < p)
    (high : ∀n : ℕ,∃j,n < j ∧ p*(j+1)^3 < q*Nat.nth (· ∈ A) j) (n : ℕ) :
    ∃N,n ≤ N ∧ p*(A ∩ Icc 1 N).ncard^3 < q*N := by
  classical
  let f := Nat.nth (· ∈ A)
  have inc : StrictMono f := Nat.nth_strictMono infinite
  have whole : range f=A := Nat.range_nth_of_infinite infinite
  obtain ⟨j,late,bad⟩ := high (n+q+1)
  change p*(j+1)^3 < q*f j at bad
  have grows (i : ℕ) : i ≤ f i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.lt_of_le_of_lt ih (inc (Nat.lt_succ_self i))
  let N := f j-1
  have fj := grows j
  have cover : A ∩ Icc 1 N ⊆ range (fun k : Fin j => f k.val) := by
    intro x hx
    have member : x ∈ range f := whole.symm ▸ hx.1
    obtain ⟨i,rfl⟩ := member
    have below : f i < f j := by have h := hx.2.2; unfold N at h; omega
    exact ⟨⟨i,inc.lt_iff_lt.mp below⟩,rfl⟩
  have cap := Set.ncard_le_ncard cover (Set.finite_range _)
  have fi : Function.Injective (fun k : Fin j => f k.val) := fun x y eq => Fin.ext (inc.injective eq)
  rw [Set.ncard_range_of_injective fi] at cap
  have smaller : (A ∩ Icc 1 N).ncard ≤ j := by simpa using cap
  have card := Nat.mul_le_mul_left p (Nat.pow_le_pow_left smaller 3)
  have gap : j^3+q ≤ (j+1)^3 := by
    have jq : q ≤ j := by omega
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one,
      Nat.add_mul, Nat.mul_add]
    omega
  have gain := Nat.mul_le_mul_left p gap
  rw [Nat.mul_add] at gain
  have pq : q ≤ p*q := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right q (by omega : 1 ≤ p))
  have last : f j=N+1 := by unfold N; omega
  rw [last,Nat.mul_add,Nat.mul_one] at bad
  exact ⟨N,by unfold N; omega,by omega⟩

theorem elliptic_cofinal (A : Set ℕ) (B : TripleCondition A) (inf : A.Infinite) (n : ℕ) :
    ∃N : ℕ, n ≤ N ∧ 1544247915653983*(A ∩ Icc 1 N).ncard^3 < 1000000000000000*N := by
  classical
  let f := Nat.nth (· ∈ A)
  have inc : StrictMono f := Nat.nth_strictMono inf
  have sites (i : ℕ) : f i ∈ A := Nat.nth_mem_of_infinite inf i
  have legal := indexed_unique A B f sites
  have high := SecondEllipticCubicPrice.cofinal f (fun _ _ e => inc.injective e) legal
  exact counts A inf SecondAngularData.p SecondAngularData.q (by decide) high n

end Erdos41.UnfoldedCubicDeadline
#print axioms Erdos41.UnfoldedCubicDeadline.count_le_index
#print axioms Erdos41.UnfoldedCubicDeadline.counting_of_window
#print axioms Erdos41.UnfoldedCubicDeadline.counting_cube_window_88
#print axioms Erdos41.UnfoldedCubicDeadline.shifted_45
#print axioms Erdos41.UnfoldedCubicDeadline.elliptic_cofinal
