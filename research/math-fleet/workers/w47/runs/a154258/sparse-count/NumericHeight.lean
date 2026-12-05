module

public import PeriodicDistinct
import all PeriodicDistinct
import all CollisionCount
public import ExactGap

public section

namespace A154258.PeriodCount

/-- All distinct sums up to X, using the residue table and true indices at
least two. There is no index cutoff in the defining representation. -/
noncomputable def through (d X : ℕ) (R : Finset (ℕ × ℕ × ℕ)) : Finset ℕ := by
  classical
  exact (Finset.range (X+1)).filter fun n => ∃ p s t : ℕ, 1<s ∧ 1<t ∧
    (p,s%d,t%d) ∈ R ∧ Gap.total (p,s,t) = n

theorem mem_through {d X n : ℕ} {R : Finset (ℕ × ℕ × ℕ)} :
    n ∈ through d X R ↔ n ≤ X ∧ ∃ p s t : ℕ, 1<s ∧ 1<t ∧
      (p,s%d,t%d) ∈ R ∧ Gap.total (p,s,t) = n := by
  classical
  simp only [through,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]

/-- Numerical Fibonacci height at the k-th full index block. -/
def height (d k : ℕ) : ℕ := Nat.fib (2*(d*k)+4)

private theorem three_steps (j : ℕ) : 3*Nat.fib j ≤ Nat.fib (j+3) := by
  have h := @Nat.fib_add_two j
  have h' := @Nat.fib_add_two (j+1)
  rw [show j+1+2=j+3 by omega, show j+1+1=j+2 by omega] at h'
  have := @Nat.fib_le_fib_succ j
  omega

private theorem lower_embed (d k P : ℕ) (R : Finset (ℕ × ℕ × ℕ))
    (hP : ∀ r ∈ R, r.1 ≤ P) (hlarge : P ≤ Nat.fib (2*(d*k)+1)) :
    (trimmed d (d*(2*k)) (d*k) R).image Gap.total ⊆ through d (height d k) R := by
  intro n hn
  obtain ⟨⟨p,s,t⟩,ha,rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hz,hs,ht⟩ := Finset.mem_filter.mp ha
  obtain ⟨hsx,hty,hr⟩ := mem_rectangle.mp hz
  have hp : p ≤ P := hP _ hr
  have hidx : d*(2*k) = 2*(d*k) := by ring
  have hfs := Nat.fib_mono (show s ≤ 2*(d*k)+1 by omega)
  have hft := Nat.fib_mono (show 2*t+1 ≤ 2*(d*k)+1 by omega)
  rw [Nat.fib_two_mul_add_one] at hft
  have hbig := three_steps (2*(d*k)+1)
  rw [show 2*(d*k)+1+3=2*(d*k)+4 by omega] at hbig
  apply mem_through.mpr
  refine ⟨?_,p,s,t,hs,ht,hr,rfl⟩
  change p + Nat.fib s + Nat.fib t ^ 2 ≤ Nat.fib (2*(d*k)+4)
  omega

private theorem upper_embed (d k : ℕ) (hd : 0 < d) (R : Finset (ℕ × ℕ × ℕ)) :
    through d (height d k) R ⊆ (trimmed d (d*(2*(k+4))) (d*(k+4)) R).image Gap.total := by
  intro n hn
  obtain ⟨hn,p,s,t,hs,ht,hr,rfl⟩ := mem_through.mp hn
  change p + Nat.fib s + Nat.fib t ^ 2 ≤ Nat.fib (2*(d*k)+4) at hn
  have hsi : s ≤ 2*(d*k)+4 := by
    by_contra! hh
    have hf := (Nat.fib_lt_fib (by omega : 2 ≤ 2*(d*k)+4)).mpr hh
    omega
  have hti : t < d*k+4 := by
    by_contra! hh
    have hsq := Nat.pow_le_pow_left (Nat.fib_mono hh) 2
    have hbr := (Gap.square_brackets (d*k+2)).1
    rw [show d*k+2+2=d*k+4 by omega,show 2*(d*k+2)+2=2*(d*k)+6 by omega] at hbr
    have hf := (Nat.fib_lt_fib (by omega : 2 ≤ 2*(d*k)+4)).mpr
      (show 2*(d*k)+4 < 2*(d*k)+6 by omega)
    omega
  have hX : d*(2*(k+4)) = 2*(d*k)+8*d := by ring
  have hY : d*(k+4) = d*k+4*d := by ring
  apply Finset.mem_image.mpr
  refine ⟨(p,s,t),Finset.mem_filter.mpr ⟨mem_rectangle.mpr ⟨?_,?_,hr⟩,hs,ht⟩,rfl⟩ <;> omega

private theorem through_mono {d X Y : ℕ} (R : Finset (ℕ × ℕ × ℕ)) (h : X ≤ Y) :
    (through d X R).card ≤ (through d Y R).card := by
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hx,hr⟩ := mem_through.mp hn
  exact mem_through.mpr ⟨hx.trans h,hr⟩

/-- At every numerical cutoff X in the indicated interval the main term is
2|R|k². Both error bounds are linear in k for the fixed table and period. -/
theorem numerical_bounds (d k P X : ℕ) (R : Finset (ℕ × ℕ × ℕ)) (hd : 0 < d)
    (hR : ∀ r ∈ R, r.2.1 < d ∧ r.2.2 < d) (hP : ∀ r ∈ R, r.1 ≤ P)
    (hlarge : P ≤ Nat.fib (2*(d*k)+1)) (hlo : height d k ≤ X) (hhi : X ≤ height d (k+1)) :
    2*R.card*k^2 ≤ (through d X R).card + (P+1)*(d*k)*(32*P+64) ∧
    (through d X R).card ≤ 2*R.card*k^2 + R.card*(20*k+50) := by
  have hgrid := (aligned_distinct d k P R hd hR hP).2
  have hl := (Finset.card_le_card (lower_embed d k P R hP hlarge)).trans (through_mono R hlo)
  have hu := (through_mono R hhi).trans (Finset.card_le_card (upper_embed d (k+1) hd R))
  have hgrid' := (aligned_distinct d ((k+1)+4) P R hd hR hP).1
  constructor
  · exact hgrid.trans (Nat.add_le_add_right hl _)
  · apply (hu.trans hgrid').trans_eq
    ring

private theorem exists_height_interval (d X : ℕ) (hd : 0 < d) (hX : height d 0 ≤ X) :
    ∃ k, height d k ≤ X ∧ X < height d (k+1) := by
  classical
  have hmul := Nat.le_mul_of_pos_left (X+5) hd
  have hindex : 5 ≤ 2*(d*(X+5))+4 := by omega
  have hf := Nat.le_fib_self hindex
  have he : ∃ j, X < height d j := ⟨X+5,by dsimp [height]; omega⟩
  have hi := Nat.find_spec he
  have hpos : 0 < Nat.find he := by
    by_contra! hh
    rw [show Nat.find he = 0 by omega] at hi
    omega
  let k := Nat.find he - 1
  have hki : k < Nat.find he := by dsimp [k]; omega
  have hk := Nat.find_min he hki
  refine ⟨k,Nat.le_of_not_gt hk,?_⟩
  simpa only [show k+1 = Nat.find he by dsimp [k]; omega] using hi

/-- All sufficiently large integer cutoffs belong to one of the bounded
intervals above, with no conditions referring to the unknown represented set. -/
theorem all_numerical_cutoffs (d P X : ℕ) (R : Finset (ℕ × ℕ × ℕ)) (hd : 0 < d)
    (hR : ∀ r ∈ R, r.2.1 < d ∧ r.2.2 < d) (hP : ∀ r ∈ R, r.1 ≤ P)
    (hX : height d (P+5) ≤ X) :
    ∃ k, height d k ≤ X ∧ X < height d (k+1) ∧
      2*R.card*k^2 ≤ (through d X R).card + (P+1)*(d*k)*(32*P+64) ∧
      (through d X R).card ≤ 2*R.card*k^2 + R.card*(20*k+50) := by
  have hm : Monotone (height d) := by
    intro i j hij
    have hdij := Nat.mul_le_mul_left d hij
    exact Nat.fib_mono (show 2*(d*i)+4 ≤ 2*(d*j)+4 by omega)
  obtain ⟨k,hl,hu⟩ := exists_height_interval d X hd ((hm (Nat.zero_le _)).trans hX)
  have hk : P+5 ≤ k := by
    by_contra! hh
    have hsmall := hm (show k+1 ≤ P+5 by omega)
    omega
  have hdk := Nat.le_mul_of_pos_left k hd
  have hlarge := Nat.le_fib_self (show 5 ≤ 2*(d*k)+1 by omega)
  have hp : P ≤ Nat.fib (2*(d*k)+1) := by omega
  exact ⟨k,hl,hu,numerical_bounds d k P X R hd hR hP hp hl hu.le⟩

end A154258.PeriodCount

#print axioms A154258.PeriodCount.numerical_bounds
#print axioms A154258.PeriodCount.all_numerical_cutoffs
