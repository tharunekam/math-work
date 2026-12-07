import SignedStock157

/-! Weighted large-prime reserve after the full logarithmically displaced
small-prime sieve. OpenAI's Jacobsthal paper, Section 11.2, uses this cutoff
principle at exponent zero. The input progression bound here is Brunel's
uniform single-row estimate, and the stock has the expanded cutoff. -/
namespace W388WeightedReserve
open Filter GainVariable687 Transfert687 SurvieTotale687 JacobsthalExtension687
open scoped Topology BigOperators

noncomputable def capacity (C : ℝ) (x : ℕ) : ℝ :=
  (C/70)*(x:ℝ)*Real.log (Real.log x)/Real.log x

theorem weighted_reserve {C d : ℝ} (hd : 0<d) (hh : d≤1/2)
    (stock : ∀ᶠ x : ℕ in atTop, ∀ a, C*stockUnit d x ≤ ((survivors x (length d x) a).card:ℝ)) :
    ∀ᶠ x : ℕ in atTop, ∀ (a : ℕ → ℕ) (E : Finset ℕ),
      (∀ p ∈ E, x<p ∧ p.Prime) → (E.card:ℝ) ≤ capacity C x →
      (C/2)*stockUnit d x ≤ ((remaining (survivors x (length d x) a) E a).card:ℝ) := by
  classical
  have logInf : Tendsto (fun x:ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [stock,CribleTransfert687.progression_at_reference hd hh,
    logInf.eventually_ge_atTop 2,eventually_ge_atTop (1:ℕ)] with x initial row logx hx
  intro a E large size
  let N := length d x
  let T := survivors x N a
  let z := ⌊top d x⌋₊
  let S := survivors z N a
  let V := classUnit d x
  have xpos : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have Lpos : 0<Real.log (x:ℝ) := by linarith
  have Vnon : 0≤V := div_nonneg (Nat.cast_nonneg _) Lpos.le
  have top_le : top d x ≤ (x:ℝ) := div_le_self xpos.le
    (Real.one_le_rpow (show 1≤Real.log (x:ℝ) by linarith) hd.le)
  have zle : z≤x := Nat.floor_le_of_le top_le
  have incl : T ⊆ S := by
    intro i hi
    obtain ⟨inside,avoid⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨inside,fun p hp => avoid p ?_⟩
    obtain ⟨hp,prime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hp.trans zle,prime⟩
  have loss : (∑ p ∈ E,(charge T a p:ℝ)) ≤ (C/2)*stockUnit d x := calc
    _ ≤ ∑ _p ∈ E, 35*(V/x) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨gt,prime⟩ := large p hp
      have mono : charge T a p ≤ charge S a p :=
        Finset.card_le_card (Finset.filter_subset_filter _ incl)
      exact (show (charge T a p:ℝ)≤charge S a p by exact_mod_cast mono).trans
        (row a x p le_rfl top_le gt.le prime (zle.trans_lt gt))
    _ = (E.card:ℝ)*(35*(V/x)) := by simp
    _ ≤ capacity C x*(35*(V/x)) := mul_le_mul_of_nonneg_right size (by positivity)
    _ = (C/2)*stockUnit d x := by
      change ((C/70)*(x:ℝ)*Real.log (Real.log x)/Real.log x)*(35*(V/x)) =
        (C/2)*(V*(Real.log (Real.log x)/Real.log x))
      field_simp [xpos.ne',Lpos.ne'] <;> ring
  have finite : (T.card:ℝ) ≤ (remaining T E a).card+∑ p ∈ E,(charge T a p:ℝ) := by
    exact_mod_cast finite_loss T E a
  have start : C*stockUnit d x ≤ (T.card:ℝ) := initial a
  change (C/2)*stockUnit d x ≤ ((remaining T E a).card:ℝ)
  linarith

theorem prime_tail_157 :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in atTop, ∀ (a : ℕ → ℕ) (E : Finset ℕ),
      (∀ p ∈ E, x<p ∧ p.Prime) → (E.card:ℝ)≤capacity C x →
      (C/2)*stockUnit ((157/1000:ℝ)/2) x ≤
        ((remaining (survivors x (length ((157/1000:ℝ)/2) x) a) E a).card:ℝ) := by
  obtain ⟨C,pos,stock⟩ := W388SignedStock.primorial_157
  exact ⟨C,pos,weighted_reserve (by norm_num) (by norm_num) stock⟩

theorem avoids_tail_157 :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in atTop, ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
      ((P \ x.primesLE).card:ℝ) ≤ capacity C x → ∀ a : ℕ → ℕ,
      ∃ i ∈ Finset.Icc 1 (length ((157/1000:ℝ)/2) x), ∀ p ∈ P, i%p ≠ a p%p := by
  classical
  obtain ⟨C,pos,stock⟩ := prime_tail_157
  refine ⟨C,pos,?_⟩
  filter_upwards [stock,stockUnit_pos (d:=((157/1000:ℝ)/2)) (by norm_num) (by norm_num)]
    with x bound Wpos
  intro P primes size a
  let E := P \ x.primesLE
  have beyond : ∀ p ∈ E, x<p ∧ p.Prime := by
    intro p hp
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hp
    exact ⟨lt_of_not_ge (fun h => out (Nat.mem_primesLE.mpr ⟨h,primes p mem⟩)),primes p mem⟩
  have retained := (mul_pos (div_pos pos (by norm_num : (0:ℝ)<2)) Wpos).trans_le (bound a E beyond size)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by exact_mod_cast retained)
  obtain ⟨old,extra⟩ := Finset.mem_filter.mp hi
  obtain ⟨inside,clear⟩ := Finset.mem_filter.mp old
  refine ⟨i,inside,?_⟩
  intro p hp
  by_cases small : p∈x.primesLE
  · exact clear p small
  · exact extra p (Finset.mem_sdiff.mpr ⟨hp,small⟩)

theorem cutoff_height_157 :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in atTop, ∀ y : ℕ,
      ((y.primesLE \ x.primesLE).card:ℝ) ≤ capacity C x →
      Erdos687.Y y ≤ length ((157/1000:ℝ)/2) x := by
  classical
  obtain ⟨C,pos,tail⟩ := avoids_tail_157
  refine ⟨C,pos,?_⟩
  filter_upwards [tail] with x avoid
  intro y budget
  apply csSup_le
  · exact ⟨0,fun _ => 0,by simp⟩
  · rintro H ⟨a,cover⟩
    by_contra! large
    obtain ⟨i,hi,safe⟩ := avoid y.primesLE (fun _ hp => (Nat.mem_primesLE.mp hp).2) budget a
    obtain ⟨lo,high⟩ := Finset.mem_Icc.mp hi
    obtain ⟨p,py,prime,blocked⟩ := cover i (Finset.mem_Icc.mpr ⟨lo,by omega⟩)
    exact safe p (Nat.mem_primesLE.mpr ⟨py,prime⟩) blocked

theorem divisor_height_157 :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in atTop, ∀ k : ℕ,
      (k:ℝ) ≤ capacity C x →
      Erdos970.jacobsthalFunction k ≤ length ((157/1000:ℝ)/2) x := by
  obtain ⟨C,pos,tail⟩ := avoids_tail_157
  refine ⟨C,pos,?_⟩
  filter_upwards [tail] with x avoid
  intro k budget
  apply Nat.sInf_le
  apply interval_bound
  intro P primes size
  have natural : (P \ x.primesLE).card ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans size
  exact avoid P primes ((show ((P \ x.primesLE).card:ℝ)≤k by exact_mod_cast natural).trans budget)

#print axioms weighted_reserve
#print axioms prime_tail_157
#print axioms avoids_tail_157
#print axioms cutoff_height_157
#print axioms divisor_height_157
end W388WeightedReserve
