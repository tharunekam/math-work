import InvariantSubdivisionKernel
import InvariantLeafInterpolation
import H1Bridge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

open scoped BigOperators
namespace VegaInvariantSubdivision.Leaf
open VegaInvariantSubdivision VegaC00Primitive
open W113Vega13

noncomputable section
set_option maxRecDepth 32000

abbrev V := Fin 13

def normalized (x : Nat → Nat) (d : Nat) (i : V) : ℝ := (x i.val : ℝ)/(d : ℝ)

theorem tabulated_sum (n : Nat) (f : Nat → Nat) :
    (∑ i : Fin n, f i.val) = tabulateSum n f := by
  induction n with
  | zero => simp [tabulateSum]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin n, f i.val) + f n = tabulateSum n f + f n
    rw [ih]

theorem split_both {a b : Bool} (h : both a b=true) : a=true ∧ b=true := by
  cases a <;> cases b <;> simp [both] at h ⊢

theorem every_value {n : Nat} {f : Nat → Bool} (h : every n f=true) :
    ∀ i, i<n → f i=true := by
  induction n with
  | zero => intro i hi; exact (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    obtain ⟨before,last⟩ := split_both h
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | eq
    · exact ih before i lt
    · simpa only [eq] using last

theorem coord_bounds {m p : Nat} (h : checkCoords m p=true) :
    p<13 ∧ bit m p=false := by
  have inner := (split_both (split_both h).2)
  have jp := Nat.le_of_ble_eq_true inner.1
  refine ⟨by omega,?_⟩
  have hm := inner.2
  cases e : bit m p <;> simp [e,no] at hm ⊢

theorem fit_bounds {w : Mass} {d m p : Nat} (h : fits w d m p=true) :
    2*VegaInvariantSubdivision.mass w m ≤ d ∧
    d ≤ 2*VegaInvariantSubdivision.mass w m + 2*weight w p := by
  obtain ⟨left,right⟩ := split_both h
  exact ⟨Nat.le_of_ble_eq_true left,Nat.le_of_ble_eq_true right⟩

theorem selector_units {w : Mass} {d m p : Nat}
    (coord : checkCoords m p=true) (fit : fits w d m p=true) :
    (∑ i : V, selector w d m p i.val)=d ∧
    ∀ i : V, selector w d m p i.val ≤ 2*weight w i.val := by
  obtain ⟨hp,absent⟩ := coord_bounds coord
  obtain ⟨lo,hi⟩ := fit_bounds fit
  let pivot : V := ⟨p,hp⟩
  let residual := d-2*VegaInvariantSubdivision.mass w m
  have residual_le : residual ≤ 2*weight w p := by dsimp [residual]; omega
  have one (i : V) : selector w d m p i.val =
      2*choose (bit m i.val) (weight w i.val) + (if i=pivot then residual else 0) := by
    by_cases eq : i=pivot
    · subst i
      simp [selector,pivot,residual,absent,choose]
    · have ne : i.val≠p := by
        intro a
        apply eq
        exact Fin.ext a
      cases e : bit m i.val <;> simp [selector,eq,ne,e,choose]
  constructor
  · calc
      _ = ∑ i : V, (2*choose (bit m i.val) (weight w i.val) +
            (if i=pivot then residual else 0)) := Finset.sum_congr rfl (fun i _ => one i)
      _ = 2*VegaInvariantSubdivision.mass w m + residual := by
        have hm : (∑ i : V, choose (bit m i.val) (weight w i.val)) =
            VegaInvariantSubdivision.mass w m :=
          tabulated_sum 13 (fun k => choose (bit m k) (weight w k))
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hm]
        simp
      _ = d := by dsimp [residual]; omega
  · intro i
    by_cases eq : i.val=p
    · simpa only [selector,eq,if_pos rfl,residual] using residual_le
    · cases e : bit m i.val <;> simp [selector,eq,e,choose]

theorem normalized_fit {w : Mass} {d m p : Nat} (positive : 0<d)
    (coord : checkCoords m p=true) (fit : fits w d m p=true) :
    (∑ i : V, normalized (selector w d m p) (2*d) i) = 1/2 ∧
    ∀ i : V, 0≤normalized (selector w d m p) (2*d) i ∧
      normalized (selector w d m p) (2*d) i ≤ normalized (weight w) d i := by
  obtain ⟨total,box⟩ := selector_units coord fit
  have dp : 0<(d:ℝ) := by exact_mod_cast positive
  have dz : 0<2*(d:ℝ) := mul_pos (by norm_num) dp
  constructor
  · have realtotal : (∑ i : V, (selector w d m p i.val : ℝ)) = (d:ℝ) := by exact_mod_cast total
    simp only [normalized,Nat.cast_mul,Nat.cast_ofNat,← Finset.sum_div,realtotal]
    field_simp [dp.ne'] <;> ring
  · intro i
    have le : (selector w d m p i.val :ℝ) ≤ 2*(weight w i.val:ℝ) := by exact_mod_cast box i
    unfold normalized
    rw [Nat.cast_mul,Nat.cast_ofNat]
    refine ⟨div_nonneg (Nat.cast_nonneg _) dz.le,?_⟩
    calc
      _ ≤ 2*(weight w i.val:ℝ)/(2*(d:ℝ)) := div_le_div_of_nonneg_right le dz.le
      _ = _ := by field_simp [dp.ne'] <;> ring

/-- The registered row-mask primitive agrees with every physical edge. -/
theorem registered_row : ∀ i j : V, bit (rowMask i.val) j.val=true ↔ FlatVega.graph i j := by
  decide +kernel

theorem integer_form (x y : Nat → Nat) :
    (∑ i : V, ∑ j : V, if FlatVega.graph i j then x i.val*y j.val else 0) = bilinear x y := by
  unfold bilinear
  rw [← tabulated_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← tabulated_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  cases e : bit (rowMask i.val) j.val with
  | false =>
    have ne : ¬ FlatVega.graph i j := by
      intro edge
      have he := (registered_row i j).mpr edge
      simp [e] at he
    simp [ne,e,choose]
  | true =>
    have edge := (registered_row i j).mp e
    simp [edge,e,choose]

theorem normalized_form (x y : Nat → Nat) (d q : Nat) :
    VegaTransport.form FlatVega.graph (normalized x d) (normalized y q) =
      (bilinear x y:ℝ)/((d:ℝ)*(q:ℝ)) := by
  rw [← integer_form]
  unfold VegaTransport.form
  simp only [Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : FlatVega.graph i j
  · simp only [if_pos e, normalized, Nat.cast_mul, div_mul_div_comm]
  · simp only [if_neg e, Nat.cast_zero, zero_div]

end
end VegaInvariantSubdivision.Leaf
#print axioms VegaInvariantSubdivision.Leaf.selector_units
#print axioms VegaInvariantSubdivision.Leaf.normalized_fit
#print axioms VegaInvariantSubdivision.Leaf.registered_row
#print axioms VegaInvariantSubdivision.Leaf.normalized_form
