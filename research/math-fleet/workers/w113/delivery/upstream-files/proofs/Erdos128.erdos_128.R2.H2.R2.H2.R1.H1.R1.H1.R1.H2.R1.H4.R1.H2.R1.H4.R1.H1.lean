import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-! An exact certificate for the Vega13 mass stratum. The proof checks every selector row, half-mass identity and graph-energy inequality. -/

namespace W113Vega13.AffineSelectors
open scoped BigOperators
variable {V : Type*} [Fintype V]
noncomputable def line (A : V → V → ℤ) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j, (A i j : ℝ) * w j
noncomputable def energy (R : V → V → Prop) [DecidableRel R] (s : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if R i j then s i * s j else 0
theorem doubled_mass (A : V → V → ℤ) (D : ℤ) (w : V → ℝ)
    (hcol : ∀ j, 2 * (∑ i, A i j) = D) :
    2 * (∑ i, line A w i) = (D : ℝ) * ∑ j, w j := by
  unfold line
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  have hc : (2 : ℝ) * (∑ i, (A i j : ℝ)) = (D : ℝ) := by exact_mod_cast hcol j
  rw [hc]
theorem energy_div (R : V → V → Prop) [DecidableRel R] (L : V → ℝ) (D : ℝ) :
    energy R (fun i => L i / D) = energy R L / D ^ 2 := by
  unfold energy
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, div_mul_div_comm, pow_two]
  · simp only [if_neg h, zero_div]
theorem half_of_margin
    (R : V → V → Prop) [DecidableRel R] (w : V → ℝ) (hw : (∑ j, w j) = 1)
    (A : V → V → ℤ) (D : ℤ) (hD : 0 < D)
    (hcol : ∀ j, 2 * (∑ i, A i j) = D)
    (hrow : ∀ i, 0 ≤ line A w i ∧ line A w i ≤ (D : ℝ) * w i)
    (hm : 0 ≤ (∑ j, w j)^2 - 25 * energy R (line A w) / (D : ℝ)^2) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  refine ⟨fun i => line A w i / (D : ℝ), ?_, ?_, ?_⟩
  · intro i
    exact ⟨div_nonneg (hrow i).1 hd.le, (div_le_iff₀ hd).2 (by
      simpa only [mul_comm (D : ℝ)] using (hrow i).2)⟩
  · rw [← Finset.sum_div]
    apply (div_eq_iff (ne_of_gt hd)).2
    have h := doubled_mass A D w hcol
    rw [hw, mul_one] at h
    linarith
  · rw [energy_div, ← mul_div_assoc]
    rw [hw, one_pow] at hm
    linarith
theorem half_of_mixture {K : Type*} [Fintype K] [Nonempty K]
    (R : V → V → Prop) [DecidableRel R] (w : V → ℝ) (hw : (∑ j, w j) = 1)
    (A : K → V → V → ℤ) (D : K → ℤ) (a : K → ℝ)
    (hD : ∀ k, 0 < D k) (ha : ∀ k, 0 < a k)
    (hcol : ∀ k j, 2 * (∑ i, A k i j) = D k)
    (hrow : ∀ k i, 0 ≤ line (A k) w i ∧ line (A k) w i ≤ (D k : ℝ) * w i)
    (hm : 0 ≤ ∑ k, a k * ((∑ j, w j)^2 - 25 * energy R (line (A k) w) / (D k : ℝ)^2)) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  classical
  let m (k : K) := (∑ j, w j)^2 - 25 * energy R (line (A k) w) / (D k : ℝ)^2
  have hx : ∃ k, 0 ≤ m k := by
    by_contra h
    have hneg (k : K) : a k * m k < 0 :=
      mul_neg_of_pos_of_neg (ha k) (lt_of_not_ge (fun hk => h ⟨k, hk⟩))
    have hn : (∑ k, a k * m k) < ∑ _k : K, (0 : ℝ) := by
      apply Finset.sum_lt_sum
      · exact fun k _ => (hneg k).le
      · obtain ⟨k⟩ := ‹Nonempty K›
        exact ⟨k, Finset.mem_univ k, hneg k⟩
    rw [Finset.sum_const_zero] at hn
    exact (not_lt_of_ge hm) hn
  obtain ⟨k, hk⟩ := hx
  exact half_of_margin R w hw (A k) (D k) (hD k) (hcol k) (hrow k) hk
end W113Vega13.AffineSelectors

namespace W113Vega13.PackedRadix
abbrev Coeff (n : ℕ) := Fin n → ℤ
def pack (base : ℤ) : {n : ℕ} → Coeff n → ℤ
  | 0, _ => 0
  | _ + 1, f => f 0 + base * pack base (fun i => f i.succ)
theorem pack_add (base : ℤ) {n : ℕ} (f g : Coeff n) :
    pack base (fun i => f i + g i) = pack base f + pack base g := by
  induction n with
  | zero => simp only [pack, add_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring
theorem pack_sub (base : ℤ) {n : ℕ} (f g : Coeff n) :
    pack base (fun i => f i - g i) = pack base f - pack base g := by
  induction n with
  | zero => simp only [pack, sub_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring
theorem pack_scale (base k : ℤ) {n : ℕ} (f : Coeff n) :
    pack base (fun i => k * f i) = k * pack base f := by
  induction n with
  | zero => simp only [pack, mul_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ)]
    ring
theorem pack_zero (base : ℤ) (n : ℕ) : pack base (fun _ : Fin n => (0 : ℤ)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack, ih, mul_zero, add_zero]
def linearCombination {n : ℕ} (terms : List (ℕ × Coeff n)) : Coeff n :=
  fun i => (terms.map fun t => (t.1 : ℤ) * t.2 i).sum
theorem pack_combination (base : ℤ) {n : ℕ} (terms : List (ℕ × Coeff n)) :
    pack base (linearCombination terms) =
      (terms.map fun t => (t.1 : ℤ) * pack base t.2).sum := by
  induction terms with
  | nil =>
    exact pack_zero base n
  | cons a t ih =>
    have heq : linearCombination (a :: t) =
        fun i => (a.1 : ℤ) * a.2 i + linearCombination t i := by
      funext i
      simp only [linearCombination, List.map_cons, List.sum_cons]
    rw [heq, pack_add, pack_scale, ih]
    simp only [List.map_cons, List.sum_cons]
def checkGuards (base guard : ℤ) : ℕ → ℤ → Bool
  | 0, _ => true
  | n + 1, value => decide (guard ≤ value % base) && checkGuards base guard n (value / base)
theorem checkGuards_sound (base guard : ℤ) {n : ℕ} (f : Coeff n)
    (hb : 0 < base) (hbound : ∀ i, 0 ≤ guard + f i ∧ guard + f i < base)
    (hc : checkGuards base guard n (pack base (fun i => guard + f i)) = true) :
    ∀ i, 0 ≤ f i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    let tail : Coeff n := fun i => f i.succ
    let tv : ℤ := pack base (fun i => guard + tail i)
    change (decide (guard ≤ (guard + f 0 + base * tv) % base) &&
      checkGuards base guard n ((guard + f 0 + base * tv) / base)) = true at hc
    obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp hc
    have hh : 0 ≤ f 0 := by
      have hh' := of_decide_eq_true hhead
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (hbound 0).1 (hbound 0).2] at hh'
      linarith
    have hq : (guard + f 0 + base * tv) / base = tv := by
      rw [Int.add_mul_ediv_left _ _ (ne_of_gt hb),
        Int.ediv_eq_zero_of_lt (hbound 0).1 (hbound 0).2, zero_add]
    rw [hq] at htail
    have htail' : ∀ i, 0 ≤ tail i := ih tail (fun i => hbound i.succ) htail
    exact Fin.cases hh (fun i => htail' i)
def sumPacked (terms : List (ℕ × ℤ)) : ℤ :=
  (terms.map fun t => (t.1 : ℤ) * t.2).sum
def totalWeight {α : Type*} (terms : List (ℕ × α)) : ℕ := (terms.map Prod.fst).sum
theorem combination_abs_bound {n : ℕ} (terms : List (ℕ × Coeff n)) (bound : ℤ)
    (_hb : 0 ≤ bound) (ht : ∀ t ∈ terms, ∀ i, -bound ≤ t.2 i ∧ t.2 i ≤ bound) :
    ∀ i, -(totalWeight terms : ℤ) * bound ≤ linearCombination terms i ∧
       linearCombination terms i ≤ (totalWeight terms : ℤ) * bound := by
  induction terms with
  | nil =>
    intro i
    simp only [totalWeight, linearCombination, List.map_nil, List.sum_nil, Int.natCast_zero,
      neg_zero, zero_mul, le_refl, and_self]
  | cons a t ih =>
    intro i
    have ha := ht a (List.mem_cons_self) i
    have hrest := ih (fun u hu => ht u (List.mem_cons_of_mem a hu)) i
    have hw : (0 : ℤ) ≤ a.1 := Int.natCast_nonneg _
    have hlo := mul_le_mul_of_nonneg_left ha.1 hw
    have hhi := mul_le_mul_of_nonneg_left ha.2 hw
    simp only [totalWeight, linearCombination, List.map_cons, List.sum_cons, Int.natCast_add]
    dsimp only [totalWeight, linearCombination] at hrest
    constructor <;> nlinarith only [hrest.1, hrest.2, hlo, hhi]
structure Entry (n : ℕ) where
  coeff : Coeff n
  value : ℤ
def entriesCoeff {n : ℕ} (ts : List (ℕ × Entry n)) : List (ℕ × Coeff n) :=
  ts.map fun t => (t.1, t.2.coeff)
def entriesValue {n : ℕ} (ts : List (ℕ × Entry n)) : List (ℕ × ℤ) :=
  ts.map fun t => (t.1, t.2.value)
def Correct {n : ℕ} (base bound : ℤ) (e : Entry n) : Prop :=
  e.value = pack base e.coeff ∧ ∀ i, -bound ≤ e.coeff i ∧ e.coeff i ≤ bound
theorem entries_pack {n : ℕ} (base bound : ℤ) (ts : List (ℕ × Entry n))
    (ht : ∀ t ∈ ts, Correct base bound t.2) :
    pack base (linearCombination (entriesCoeff ts)) = sumPacked (entriesValue ts) := by
  rw [pack_combination]
  unfold sumPacked entriesValue entriesCoeff
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t hmem
  dsimp only [Function.comp_apply]
  rw [(ht t hmem).1]
theorem entries_bound {n : ℕ} (base bound : ℤ) (ts : List (ℕ × Entry n))
    (hb : 0 ≤ bound) (ht : ∀ t ∈ ts, Correct base bound t.2) (i : Fin n) :
    -(totalWeight ts : ℤ) * bound ≤ linearCombination (entriesCoeff ts) i ∧
      linearCombination (entriesCoeff ts) i ≤ (totalWeight ts : ℤ) * bound := by
  have h := combination_abs_bound (entriesCoeff ts) bound hb
    (by
      intro t hmem j
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmem
      exact (ht u hu).2 j) i
  have hweight : totalWeight (entriesCoeff ts) = totalWeight ts := by
    clear h ht
    induction ts with
    | nil => rfl
    | cons u us ih =>
      change u.1 + totalWeight (entriesCoeff us) = u.1 + totalWeight us
      rw [ih]
  rw [hweight] at h
  exact h
def checkPacked {n : ℕ} (base guard bound : ℤ) (lhs rhs : List (ℕ × Entry n)) : Bool :=
  decide (0 ≤ bound ∧ bound * ((totalWeight lhs : ℤ) + (totalWeight rhs : ℤ)) < guard ∧
    2 * guard ≤ base) &&
    checkGuards base guard n (pack base (fun _ : Fin n => guard) +
      sumPacked (entriesValue lhs) - sumPacked (entriesValue rhs))
theorem checkPacked_sound {n : ℕ} (base guard bound : ℤ) (lhs rhs : List (ℕ × Entry n))
    (hl : ∀ t ∈ lhs, Correct base bound t.2) (hr : ∀ t ∈ rhs, Correct base bound t.2)
    (hc : checkPacked base guard bound lhs rhs = true) :
    ∀ i, 0 ≤ linearCombination (entriesCoeff lhs) i - linearCombination (entriesCoeff rhs) i := by
  obtain ⟨hbound', hcheck⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb, hsize, hbase⟩ := of_decide_eq_true hbound'
  let l := linearCombination (entriesCoeff lhs)
  let r := linearCombination (entriesCoeff rhs)
  have hmass : 0 ≤ (totalWeight lhs : ℤ) + (totalWeight rhs : ℤ) :=
    add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hg : 0 < guard := lt_of_le_of_lt (mul_nonneg hb hmass) hsize
  have hpos : 0 < base := by linarith
  have hlim (i : Fin n) : 0 ≤ guard + (l i - r i) ∧ guard + (l i - r i) < base := by
    have hli := entries_bound base bound lhs hb hl i
    have hri := entries_bound base bound rhs hb hr i
    change -(totalWeight lhs : ℤ) * bound ≤ l i ∧ l i ≤ (totalWeight lhs : ℤ) * bound at hli
    change -(totalWeight rhs : ℤ) * bound ≤ r i ∧ r i ≤ (totalWeight rhs : ℤ) * bound at hri
    constructor <;> nlinarith only [hsize, hbase, hli.1, hli.2, hri.1, hri.2]
  have heq : pack base (fun i => guard + (l i - r i)) =
      pack base (fun _ : Fin n => guard) + sumPacked (entriesValue lhs) -
        sumPacked (entriesValue rhs) := by
    rw [pack_add, pack_sub, entries_pack base bound lhs hl, entries_pack base bound rhs hr]
    ring
  apply checkGuards_sound base guard (fun i => l i - r i) hpos hlim
  rw [heq]
  exact hcheck
end W113Vega13.PackedRadix

namespace W113Vega13.QuadraticCertificate
open scoped BigOperators
abbrev Linear (n : ℕ) := Fin n → ℤ
abbrev Quadratic (n : ℕ) := Fin n → Fin n → ℤ
noncomputable def evalLinear {n : ℕ} (l : Linear n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (l i : ℝ) * x i
noncomputable def eval {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (q i j : ℝ) * x i * x j
def add {n : ℕ} (q r : Quadratic n) : Quadratic n := fun i j => q i j + r i j
def sub {n : ℕ} (q r : Quadratic n) : Quadratic n := fun i j => q i j - r i j
def scale {n : ℕ} (a : ℕ) (q : Quadratic n) : Quadratic n := fun i j => (a : ℤ) * q i j
def transpose {n : ℕ} (q : Quadratic n) : Quadratic n := fun i j => q j i
def outer {n : ℕ} (l m : Linear n) : Quadratic n := fun i j => l i * m j
theorem eval_add {n : ℕ} (q r : Quadratic n) (x : Fin n → ℝ) :
    eval (add q r) x = eval q x + eval r x := by
  simp only [eval, add, Int.cast_add, add_mul, Finset.sum_add_distrib]
theorem eval_sub {n : ℕ} (q r : Quadratic n) (x : Fin n → ℝ) :
    eval (sub q r) x = eval q x - eval r x := by
  simp only [eval, sub, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
theorem eval_scale {n : ℕ} (a : ℕ) (q : Quadratic n) (x : Fin n → ℝ) :
    eval (scale a q) x = (a : ℝ) * eval q x := by
  simp only [eval, scale, Int.cast_mul, Int.cast_natCast, mul_assoc, Finset.mul_sum]
theorem eval_transpose {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ) :
    eval (transpose q) x = eval q x := by
  unfold eval transpose
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem eval_outer {n : ℕ} (l m : Linear n) (x : Fin n → ℝ) :
    eval (outer l m) x = evalLinear l x * evalLinear m x := by
  calc
    _ = ∑ i, ∑ j, ((l i : ℝ) * x i) * ((m j : ℝ) * x j) := by
      unfold eval outer
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Int.cast_mul]
      ring
    _ = _ := by
      unfold evalLinear
      symm
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
theorem eval_nonneg_of_coefficients {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hq : ∀ i j, 0 ≤ q i j) : 0 ≤ eval q x := by
  unfold eval
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (mul_nonneg (Int.cast_nonneg (hq i j)) (hx i)) (hx j)
theorem eval_nonneg_of_symmetric_coefficients {n : ℕ}
    (q : Quadratic n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hq : ∀ i j, i ≤ j → 0 ≤ q i j + q j i) : 0 ≤ eval q x := by
  have hall (i j : Fin n) : 0 ≤ q i j + q j i := by
    by_cases hij : i ≤ j
    · exact hq i j hij
    · simpa only [add_comm] using hq j i (le_of_not_ge hij)
  have hs := eval_nonneg_of_coefficients (add q (transpose q)) x hx hall
  rw [eval_add, eval_transpose] at hs
  linarith
def combination {n : ℕ} (terms : List (ℕ × Quadratic n)) : Quadratic n :=
  fun i j => (terms.map fun t => (t.1 : ℤ) * t.2 i j).sum
theorem combination_cons {n : ℕ} (t : ℕ × Quadratic n)
    (terms : List (ℕ × Quadratic n)) :
    combination (t :: terms) = add (scale t.1 t.2) (combination terms) := by
  funext i j
  simp only [combination, List.map_cons, List.sum_cons, add, scale]
theorem eval_combination {n : ℕ} (terms : List (ℕ × Quadratic n)) (x : Fin n → ℝ) :
    eval (combination terms) x = (terms.map fun t => (t.1 : ℝ) * eval t.2 x).sum := by
  induction terms with
  | nil =>
    simp only [combination, List.map_nil, List.sum_nil, eval, Int.cast_zero,
      zero_mul, Finset.sum_const_zero]
  | cons t terms ih =>
    rw [combination_cons, eval_add, eval_scale, ih]
    simp only [List.map_cons, List.sum_cons]
theorem eval_combination_nonneg {n : ℕ} (terms : List (ℕ × Quadratic n))
    (x : Fin n → ℝ) (ht : ∀ t ∈ terms, 0 ≤ eval t.2 x) :
    0 ≤ eval (combination terms) x := by
  rw [eval_combination]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨t, ht', rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg t.1) (ht t ht')
abbrev ProductTerm (m : ℕ) := ℕ × Fin m × Fin m
abbrev SquareTerm (n : ℕ) := ℕ × Linear n
def products {n m : ℕ} (forms : Fin m → Linear n)
    (terms : List (ProductTerm m)) : Quadratic n :=
  combination (terms.map fun t => (t.1, outer (forms t.2.1) (forms t.2.2)))
def squares {n : ℕ} (terms : List (SquareTerm n)) : Quadratic n :=
  combination (terms.map fun t => (t.1, outer t.2 t.2))
def generators {n m : ℕ} (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) : Quadratic n :=
  add (add (products forms pt) (squares st)) (scale d density)
theorem eval_products_nonneg {n m : ℕ} (forms : Fin m → Linear n)
    (terms : List (ProductTerm m)) (x : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) : 0 ≤ eval (products forms terms) x := by
  apply eval_combination_nonneg
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rw [eval_outer]
  exact mul_nonneg (hf u.2.1) (hf u.2.2)
theorem eval_squares_nonneg {n : ℕ} (terms : List (SquareTerm n))
    (x : Fin n → ℝ) : 0 ≤ eval (squares terms) x := by
  apply eval_combination_nonneg
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rw [eval_outer]
  exact mul_self_nonneg _
theorem eval_generators_nonneg {n m : ℕ} (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) (x : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) (hd : 0 ≤ eval density x) :
    0 ≤ eval (generators forms pt st d density) x := by
  rw [generators, eval_add, eval_add, eval_scale]
  exact add_nonneg (add_nonneg (eval_products_nonneg forms pt x hf)
    (eval_squares_nonneg st x)) (mul_nonneg (Nat.cast_nonneg d) hd)
def check {n m : ℕ} (lhs : Quadratic n) (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) : Bool :=
  decide (∀ i j : Fin n, i ≤ j →
    0 ≤ sub lhs (generators forms pt st d density) i j +
      sub lhs (generators forms pt st d density) j i)
theorem check_sound {n m : ℕ} (lhs : Quadratic n) (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ i, 0 ≤ evalLinear (forms i) x)
    (hd : 0 ≤ eval density x) (hc : check lhs forms pt st d density = true) :
    0 ≤ eval lhs x := by
  have hr : ∀ i j : Fin n, i ≤ j →
      0 ≤ sub lhs (generators forms pt st d density) i j +
        sub lhs (generators forms pt st d density) j i := of_decide_eq_true hc
  have hs := eval_nonneg_of_symmetric_coefficients
    (sub lhs (generators forms pt st d density)) x hx hr
  rw [eval_sub] at hs
  have hg := eval_generators_nonneg forms pt st d density x hf hd
  linarith
end W113Vega13.QuadraticCertificate

namespace W113Vega13.PackedMatrix
open scoped BigOperators
def pairs : List (Fin 13 × Fin 13) :=
  ((List.finRange 13).flatMap fun i => (List.finRange 13).map fun j => (i, j)).filter
    fun u => decide (u.1 ≤ u.2)
theorem pairs_length : pairs.length = 91 := by decide
def position (k : Fin 91) : Fin 13 × Fin 13 := pairs.get (k.cast pairs_length.symm)
theorem position_complete : ∀ i j : Fin 13, i ≤ j → ∃ k : Fin 91, position k = (i, j) := by
  intro i j hij
  have hmem : (i, j) ∈ pairs := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩, decide_eq_true hij⟩
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  obtain ⟨k, hk⟩ := List.get_of_mem hmem
  exact ⟨k.cast pairs_length, hk⟩
def coeffAt (q : (W113Vega13.QuadraticCertificate.Quadratic 13)) (i j : Fin 13) : ℤ :=
  if i = j then q i i else q i j + q j i
def coeff (q : (W113Vega13.QuadraticCertificate.Quadratic 13)) (k : Fin 91) : ℤ := coeffAt q (position k).1 (position k).2
theorem coeffAt_add (q r : (W113Vega13.QuadraticCertificate.Quadratic 13)) (i j : Fin 13) :
    coeffAt (QuadraticCertificate.add q r) i j = coeffAt q i j + coeffAt r i j := by
  by_cases hij : i = j
  · simp only [coeffAt, if_pos hij, QuadraticCertificate.add]
  · simp only [coeffAt, if_neg hij, QuadraticCertificate.add]
    ring
theorem coeffAt_scale (a : ℕ) (q : (W113Vega13.QuadraticCertificate.Quadratic 13)) (i j : Fin 13) :
    coeffAt (QuadraticCertificate.scale a q) i j = (a : ℤ) * coeffAt q i j := by
  by_cases hij : i = j
  · simp only [coeffAt, if_pos hij, QuadraticCertificate.scale]
  · simp only [coeffAt, if_neg hij, QuadraticCertificate.scale, mul_add]
theorem coeffAt_combination (terms : List (ℕ × (W113Vega13.QuadraticCertificate.Quadratic 13))) (i j : Fin 13) :
    coeffAt (QuadraticCertificate.combination terms) i j =
      (terms.map fun t => (t.1 : ℤ) * coeffAt t.2 i j).sum := by
  induction terms with
  | nil =>
    by_cases hij : i = j <;>
      simp only [coeffAt, QuadraticCertificate.combination, List.map_nil, List.sum_nil,
        add_zero, ite_self]
  | cons t ts ih =>
    rw [QuadraticCertificate.combination_cons, coeffAt_add, coeffAt_scale, ih]
    simp only [List.map_cons, List.sum_cons]
structure MatrixEntry where
  matrix : (W113Vega13.QuadraticCertificate.Quadratic 13)
  value : ℤ
def entry (e : MatrixEntry) : PackedRadix.Entry 91 := ⟨coeff e.matrix, e.value⟩
def asEntries (ts : List (ℕ × MatrixEntry)) : List (ℕ × PackedRadix.Entry 91) :=
  ts.map fun t => (t.1, entry t.2)
def asMatrices (ts : List (ℕ × MatrixEntry)) : List (ℕ × (W113Vega13.QuadraticCertificate.Quadratic 13)) :=
  ts.map fun t => (t.1, t.2.matrix)
theorem entry_coefficients (ts : List (ℕ × MatrixEntry)) (k : Fin 91) :
    PackedRadix.linearCombination (PackedRadix.entriesCoeff (asEntries ts)) k =
      coeff (QuadraticCertificate.combination (asMatrices ts)) k := by
  induction ts with
  | nil =>
    change 0 = coeffAt (QuadraticCertificate.combination []) (position k).1 (position k).2
    rw [coeffAt_combination]
    rfl
  | cons t ts ih =>
    change (t.1 : ℤ) * coeff t.2.matrix k +
        PackedRadix.linearCombination (PackedRadix.entriesCoeff (asEntries ts)) k =
      coeff (QuadraticCertificate.combination ((t.1, t.2.matrix) :: asMatrices ts)) k
    unfold coeff
    rw [QuadraticCertificate.combination_cons, coeffAt_add, coeffAt_scale, ih]
    rfl
def check (base guard bound : ℤ) (lhs rhs : List (ℕ × MatrixEntry)) : Bool :=
  PackedRadix.checkPacked base guard bound (asEntries lhs) (asEntries rhs)
theorem check_sound (base guard bound : ℤ) (lhs rhs : List (ℕ × MatrixEntry))
    (hl : ∀ t ∈ lhs, PackedRadix.Correct base bound (entry t.2))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct base bound (entry t.2))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : check base guard bound lhs rhs = true) :
    QuadraticCertificate.eval (QuadraticCertificate.combination (asMatrices rhs)) x ≤
      QuadraticCertificate.eval (QuadraticCertificate.combination (asMatrices lhs)) x := by
  have hl' (t) (ht : t ∈ asEntries lhs) : PackedRadix.Correct base bound t.2 := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hl u hu
  have hr' (t) (ht : t ∈ asEntries rhs) : PackedRadix.Correct base bound t.2 := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hr u hu
  have hp := PackedRadix.checkPacked_sound base guard bound (asEntries lhs) (asEntries rhs)
    hl' hr' hc
  let a := QuadraticCertificate.combination (asMatrices lhs)
  let b := QuadraticCertificate.combination (asMatrices rhs)
  have hcoeff (i j : Fin 13) (hij : i ≤ j) : 0 ≤
      QuadraticCertificate.sub a b i j + QuadraticCertificate.sub a b j i := by
    obtain ⟨k, hk⟩ := position_complete i j hij
    have h := hp k
    rw [entry_coefficients lhs k, entry_coefficients rhs k] at h
    change 0 ≤ coeffAt a (position k).1 (position k).2 -
      coeffAt b (position k).1 (position k).2 at h
    rw [hk] at h
    change 0 ≤ coeffAt a i j - coeffAt b i j at h
    change 0 ≤ (a i j - b i j) + (a j i - b j i)
    by_cases hdiag : i = j
    · subst j
      simp only [coeffAt, if_true] at h
      linarith
    · simp only [coeffAt, if_neg hdiag] at h
      linarith
  have he := QuadraticCertificate.eval_nonneg_of_symmetric_coefficients
    (QuadraticCertificate.sub a b) x hx hcoeff
  rw [QuadraticCertificate.eval_sub] at he
  exact sub_nonneg.mp he
end W113Vega13.PackedMatrix

namespace W113Vega13.QuadraticCertificate
open scoped BigOperators
structure Constraint (n : ℕ) where
  form : Linear n
  strict : Bool
abbrev Context (n : ℕ) := List (Constraint n)
def Holds {n : ℕ} (c : Constraint n) (x : Fin n → ℝ) : Prop :=
  if c.strict then 0 < evalLinear c.form x else 0 ≤ evalLinear c.form x
def Valid {n : ℕ} (ctx : Context n) (x : Fin n → ℝ) : Prop :=
  ∀ c ∈ ctx, Holds c x
theorem Holds.nonneg {n : ℕ} {c : Constraint n} {x : Fin n → ℝ}
    (h : Holds c x) : 0 ≤ evalLinear c.form x := by
  cases hc : c.strict
  · simpa only [Holds, hc, Bool.false_eq_true, if_false] using h
  · exact le_of_lt (by simpa only [Holds, hc, if_true] using h)
theorem Holds.pos {n : ℕ} {c : Constraint n} {x : Fin n → ℝ}
    (h : Holds c x) (hc : c.strict = true) : 0 < evalLinear c.form x := by
  simpa only [Holds, hc, if_true] using h
def negLinear {n : ℕ} (l : Linear n) : Linear n := fun i => -l i
theorem evalLinear_neg {n : ℕ} (l : Linear n) (x : Fin n → ℝ) :
    evalLinear (negLinear l) x = -evalLinear l x := by
  simp only [evalLinear, negLinear, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
def linearCombination {n : ℕ} (ts : List (ℕ × Constraint n)) : Linear n :=
  fun i => (ts.map fun t => (t.1 : ℤ) * t.2.form i).sum
theorem evalLinear_combination {n : ℕ} (ts : List (ℕ × Constraint n)) (x : Fin n → ℝ) :
    evalLinear (linearCombination ts) x =
      (ts.map fun t => (t.1 : ℝ) * evalLinear t.2.form x).sum := by
  induction ts with
  | nil => simp only [evalLinear, linearCombination, List.map_nil, List.sum_nil,
      Int.cast_zero, zero_mul, Finset.sum_const_zero]
  | cons t ts ih =>
    have hstep : evalLinear (linearCombination (t :: ts)) x =
        (t.1 : ℝ) * evalLinear t.2.form x + evalLinear (linearCombination ts) x := by
      simp only [evalLinear, linearCombination, List.map_cons, List.sum_cons,
        Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, mul_assoc,
        Finset.sum_add_distrib, Finset.mul_sum]
    rw [hstep, ih]
    simp only [List.map_cons, List.sum_cons]
theorem term_values_nonneg {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (x : Fin n → ℝ) (hc : Valid ctx x) :
    ∀ a ∈ (weights.zip ctx).map (fun t => (t.1 : ℝ) * evalLinear t.2.form x), 0 ≤ a := by
  intro a ha
  obtain ⟨⟨k, c⟩, hkc, rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg k) (hc c (List.of_mem_zip hkc).2).nonneg
def checkImplication {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (target : Linear n) : Bool :=
  decide (∀ i, 0 ≤ target i - linearCombination (weights.zip ctx) i)
theorem checkImplication_sound {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (target : Linear n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : Valid ctx x) (hcheck : checkImplication ctx weights target = true) :
    0 ≤ evalLinear target x := by
  have hcoef : ∀ i, 0 ≤ target i - linearCombination (weights.zip ctx) i :=
    of_decide_eq_true hcheck
  have hl : evalLinear (linearCombination (weights.zip ctx)) x ≤ evalLinear target x := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (sub_nonneg.mp (hcoef i))) (hx i)
  have hn : 0 ≤ evalLinear (linearCombination (weights.zip ctx)) x := by
    rw [evalLinear_combination]
    exact List.sum_nonneg (term_values_nonneg ctx weights x hc)
  exact le_trans hn hl
def checkClosure {n : ℕ} (ctx : Context n) (weights : List ℕ) : Bool :=
  decide (∀ i, linearCombination (weights.zip ctx) i ≤ 0) &&
    (weights.zip ctx).any (fun t => decide (0 < t.1) && t.2.strict)
theorem checkClosure_sound {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : Valid ctx x)
    (hcheck : checkClosure ctx weights = true) : False := by
  obtain ⟨hcoef', hpos'⟩ := Bool.and_eq_true_iff.mp hcheck
  have hcoef : ∀ i, linearCombination (weights.zip ctx) i ≤ 0 :=
    of_decide_eq_true hcoef'
  obtain ⟨⟨k, c⟩, hkc, hstrict⟩ := List.any_eq_true.mp hpos'
  obtain ⟨hk', hs⟩ := Bool.and_eq_true_iff.mp hstrict
  have hk : 0 < k := of_decide_eq_true hk'
  have hcv := hc c (List.of_mem_zip hkc).2
  have hn : evalLinear (linearCombination (weights.zip ctx)) x ≤ 0 := by
    unfold evalLinear
    exact Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (hcoef i)) (hx i)
  have hterm : 0 < (k : ℝ) * evalLinear c.form x :=
    mul_pos (Nat.cast_pos.mpr hk) (hcv.pos hs)
  have hm : (k : ℝ) * evalLinear c.form x ∈
      (weights.zip ctx).map (fun t => (t.1 : ℝ) * evalLinear t.2.form x) :=
    List.mem_map.mpr ⟨(k, c), hkc, rfl⟩
  have hle := List.single_le_sum (term_values_nonneg ctx weights x hc) _ hm
  rw [evalLinear_combination] at hn
  exact (not_lt_of_ge hn) (lt_of_lt_of_le hterm hle)
inductive CaseTree (n : ℕ) (Payload : Type*) where
  | leaf (payload : Payload)
  | closed (weights : List ℕ)
  | split (form : Linear n) (nonnegative negative : CaseTree n Payload)
def checkTree {n : ℕ} {Payload : Type*}
    (leafCheck : Context n → Payload → Bool) (ctx : Context n) : CaseTree n Payload → Bool
  | .leaf payload => leafCheck ctx payload
  | .closed weights => checkClosure ctx weights
  | .split l yes no =>
      checkTree leafCheck (ctx ++ [⟨l, false⟩]) yes &&
      checkTree leafCheck (ctx ++ [⟨negLinear l, true⟩]) no
theorem checkTree_sound {n : ℕ} {Payload : Type*}
    (leafCheck : Context n → Payload → Bool) (goal : (Fin n → ℝ) → Prop)
    (leafSound : ∀ ctx payload x, (∀ i, 0 ≤ x i) → Valid ctx x →
      leafCheck ctx payload = true → goal x)
    (tree : CaseTree n Payload) (ctx : Context n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : Valid ctx x) (hcheck : checkTree leafCheck ctx tree = true) :
    goal x := by
  induction tree generalizing ctx with
  | leaf p => exact leafSound ctx p x hx hc hcheck
  | closed weights => exact False.elim (checkClosure_sound ctx weights x hx hc hcheck)
  | split l yes no ihY ihN =>
    obtain ⟨hY, hN⟩ := Bool.and_eq_true_iff.mp hcheck
    by_cases hl : 0 ≤ evalLinear l x
    · apply ihY (ctx ++ [⟨l, false⟩]) _ hY
      intro c hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hc c h
      · have heq := List.mem_singleton.mp h
        subst c
        simpa only [Holds, Bool.false_eq_true, if_false] using hl
    · apply ihN (ctx ++ [⟨negLinear l, true⟩]) _ hN
      intro c hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hc c h
      · have heq := List.mem_singleton.mp h
        subst c
        have hneg : 0 < -evalLinear l x := neg_pos.mpr (lt_of_not_ge hl)
        simpa only [Holds, if_true, evalLinear_neg] using hneg
end W113Vega13.QuadraticCertificate

namespace W113Vega13.PackedLeaf
open scoped BigOperators
theorem exists_nonnegative_of_nat_mixture {α : Type*} (ts : List (ℕ × α)) (r : α → ℝ)
    (hp : ∃ t ∈ ts, 0 < t.1)
    (hm : 0 ≤ (ts.map fun t => (t.1 : ℝ) * r t.2).sum) :
    ∃ t ∈ ts, 0 < t.1 ∧ 0 ≤ r t.2 := by
  by_contra h
  have hn (t : ℕ × α) (ht : t ∈ ts) (hp' : 0 < t.1) : r t.2 < 0 :=
    lt_of_not_ge fun hr => h ⟨t, ht, hp', hr⟩
  have hall (t : ℕ × α) (ht : t ∈ ts) : (t.1 : ℝ) * r t.2 ≤ 0 := by
    by_cases hz : t.1 = 0
    · simp only [hz, Nat.cast_zero, zero_mul, le_refl]
    · exact le_of_lt (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))
        (hn t ht (Nat.pos_of_ne_zero hz)))
  obtain ⟨t, ht, hp'⟩ := hp
  have hs := List.sum_lt_sum (fun u : ℕ × α => (u.1 : ℝ) * r u.2)
    (fun _ : ℕ × α => (0 : ℝ)) hall
    ⟨t, ht, mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hp') (hn t ht hp')⟩
  have hz : (ts.map (fun _ : ℕ × α => (0 : ℝ))).sum = 0 := by simp
  rw [hz] at hs
  exact (not_lt_of_ge hm) hs
theorem packed_endpoint_leaf_sound (goal : Prop) (base guard bound : ℤ)
    (lhs rhs : List (ℕ × PackedMatrix.MatrixEntry))
    (hl : ∀ t ∈ lhs, PackedRadix.Correct base bound (PackedMatrix.entry t.2))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct base bound (PackedMatrix.entry t.2))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : PackedMatrix.check base guard bound lhs rhs = true)
    (hp : ∃ t ∈ lhs, 0 < t.1)
    (hgenerators : ∀ t ∈ rhs, 0 ≤ QuadraticCertificate.eval t.2.matrix x)
    (hendpoint : ∀ t ∈ lhs, 0 < t.1 → 0 ≤ QuadraticCertificate.eval t.2.matrix x → goal) :
    goal := by
  have hcmp := PackedMatrix.check_sound base guard bound lhs rhs hl hr x hx hc
  have hnon : 0 ≤ QuadraticCertificate.eval
      (QuadraticCertificate.combination (PackedMatrix.asMatrices rhs)) x := by
    apply QuadraticCertificate.eval_combination_nonneg
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hgenerators u hu
  have hmix := le_trans hnon hcmp
  rw [QuadraticCertificate.eval_combination] at hmix
  have hm : 0 ≤ (lhs.map fun t => (t.1 : ℝ) * QuadraticCertificate.eval t.2.matrix x).sum := by
    simpa only [PackedMatrix.asMatrices, List.map_map, Function.comp_def] using hmix
  obtain ⟨t, ht, hp', hval⟩ :=
    exists_nonnegative_of_nat_mixture lhs (fun e => QuadraticCertificate.eval e.matrix x) hp hm
  exact hendpoint t ht hp' hval
def scaledLinear {n : ℕ} (d : ℕ) (l : QuadraticCertificate.Linear n) :
    QuadraticCertificate.Linear n := fun i => (d : ℤ) * l i
theorem eval_scaledLinear {n : ℕ} (d : ℕ) (l : QuadraticCertificate.Linear n)
    (x : Fin n → ℝ) :
    QuadraticCertificate.evalLinear (scaledLinear d l) x =
      (d : ℝ) * QuadraticCertificate.evalLinear l x := by
  simp only [QuadraticCertificate.evalLinear, scaledLinear, Int.cast_mul,
    Int.cast_natCast, mul_assoc, Finset.mul_sum]
theorem check_scaled_implication_sound {n : ℕ} (ctx : QuadraticCertificate.Context n)
    (weights : List ℕ) (d : ℕ) (target : QuadraticCertificate.Linear n)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : QuadraticCertificate.Valid ctx x)
    (hd : 0 < d)
    (hcheck : QuadraticCertificate.checkImplication ctx weights (scaledLinear d target) = true) :
    0 ≤ QuadraticCertificate.evalLinear target x := by
  have hs := QuadraticCertificate.checkImplication_sound ctx weights (scaledLinear d target)
    x hx hc hcheck
  rw [eval_scaledLinear] at hs
  exact nonneg_of_mul_nonneg_right hs (Nat.cast_pos.mpr hd)
end W113Vega13.PackedLeaf

namespace W113Vega13.AffineCapacity
open scoped BigOperators
open QuadraticCertificate
structure Implication (m : ℕ) where
  denominator : ℕ
  terms : List (ℕ × Fin m)
def premises {m n : ℕ} (forms : Fin m → Linear n) (c : Implication m) : Context n :=
  c.terms.map fun u => ⟨forms u.2, false⟩
def checkRow {n m : ℕ} (forms : Fin m → Linear n) (target : Linear n)
    (c : Implication m) : Bool :=
  decide (0 < c.denominator) &&
    checkImplication (premises forms c) (c.terms.map Prod.fst)
      (PackedLeaf.scaledLinear c.denominator target)
theorem checkRow_sound {n m : ℕ} (forms : Fin m → Linear n) (target : Linear n)
    (c : Implication m) (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) (hcheck : checkRow forms target c = true) :
    0 ≤ evalLinear target x := by
  obtain ⟨hd, hrow⟩ := Bool.and_eq_true_iff.mp hcheck
  apply PackedLeaf.check_scaled_implication_sound (premises forms c) (c.terms.map Prod.fst)
    c.denominator target x hx _ (of_decide_eq_true hd) hrow
  intro z hz
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
  exact hf u.2
def basis {n : ℕ} (D : ℕ) (i : Fin n) : Linear n := fun j =>
  if j = i then (D : ℤ) else 0
def upperRow {n : ℕ} (A : Quadratic n) (D : ℕ) (i : Fin n) : Linear n := fun j =>
  basis D i j - A i j
theorem eval_basis {n : ℕ} (D : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    evalLinear (basis D i) x = (D : ℝ) * x i := by
  unfold evalLinear basis
  simp only [apply_ite, Int.cast_natCast, Int.cast_zero, ite_mul, zero_mul]
  simp
theorem eval_upperRow {n : ℕ} (A : Quadratic n) (D : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    evalLinear (upperRow A D i) x = (D : ℝ) * x i - AffineSelectors.line A x i := by
  rw [← eval_basis]
  simp only [evalLinear, upperRow, Int.cast_sub, sub_mul, Finset.sum_sub_distrib,
    AffineSelectors.line]
def checkPolicy {n m : ℕ} (forms : Fin m → Linear n) (D : ℕ) (A : Quadratic n)
    (lower upper : Fin n → Implication m) : Bool :=
  decide (0 < D) && (decide (∀ j, 2 * (∑ i, A i j) = (D : ℤ)) &&
    decide (∀ i, checkRow forms (A i) (lower i) = true ∧
      checkRow forms (upperRow A D i) (upper i) = true))
theorem checkPolicy_sound {n m : ℕ} (forms : Fin m → Linear n) (D : ℕ) (A : Quadratic n)
    (lower upper : Fin n → Implication m) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (forms j) x)
    (hcheck : checkPolicy forms D A lower upper = true) :
    0 < D ∧ (∀ j, 2 * (∑ i, A i j) = (D : ℤ)) ∧
      ∀ i, 0 ≤ AffineSelectors.line A x i ∧ AffineSelectors.line A x i ≤ (D : ℝ) * x i := by
  obtain ⟨hd, rest⟩ := Bool.and_eq_true_iff.mp hcheck
  obtain ⟨hc, hr⟩ := Bool.and_eq_true_iff.mp rest
  refine ⟨of_decide_eq_true hd, of_decide_eq_true hc, ?_⟩
  intro i
  obtain ⟨hl, hu⟩ := (of_decide_eq_true hr) i
  have hlo := checkRow_sound forms (A i) (lower i) x hx hf hl
  have hup := checkRow_sound forms (upperRow A D i) (upper i) x hx hf hu
  rw [eval_upperRow] at hup
  exact ⟨hlo, sub_nonneg.mp hup⟩
end W113Vega13.AffineCapacity

namespace W113Vega13.AffineCodec
open QuadraticCertificate AffineCapacity
abbrev Reader := StateT (List ℕ) Option
def reject {α : Type} : Reader α := fun _ => none
def readU : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | b :: bs =>
    if b < 128 then some (b, bs)
    else if b < 256 then do
      let (tailValue, rest) ← readU bs
      return (b - 128 + 128 * tailValue, rest)
    else none
def unzigzag (n : ℕ) : ℤ :=
  if n % 2 = 0 then (n / 2 : ℕ) else -((n / 2 + 1 : ℕ) : ℤ)
def readZ : Reader ℤ := do return unzigzag (← readU)
def repeatRead {α : Type} (r : Reader α) : ℕ → Reader (List α)
  | 0 => pure []
  | n + 1 => do
      let a ← r
      return a :: (← repeatRead r n)
def readVector : Reader (Linear 13) := do
  let mask ← readU
  if mask ≥ 8192 then return ← reject
  let coeffs ← (List.finRange 13).mapM fun i =>
    if mask.testBit i.val then readZ else pure 0
  return fun i => coeffs.getD i.val 0
def readTerm (m : ℕ) : Reader (ℕ × Fin m) := do
  let i ← readU
  let q ← readU
  if hi : i < m then
    if 0 < q then return (q, ⟨i, hi⟩) else reject
  else reject
def readImplication (m : ℕ) : Reader (Implication m) := do
  let code ← readU
  let d ← if code % 2 = 1 then readU else pure 1
  if d = 0 then return ← reject
  let ts ← repeatRead (readTerm m) (code / 2)
  return ⟨d, ts⟩
def numerator {m : ℕ} (forms : Fin m → Linear 13) (c : Implication m) : Linear 13 :=
  fun i => (c.terms.map fun t => (t.1 : ℤ) * forms t.2 i).sum
structure Row (m : ℕ) where
  coefficients : Linear 13
  lower : Implication m
  upper : Implication m
def emptyRow (m : ℕ) : Row m := ⟨fun _ => 0, ⟨1, []⟩, ⟨1, []⟩⟩
def diagonalProof {m : ℕ} (i : Fin m) (k : ℕ) : Implication m :=
  ⟨1, if k = 0 then [] else [(k, i)]⟩
def diagonalRow (m D : ℕ) (i : Fin 13) (z : ℕ) : Reader (Row m) := do
  if hi : i.val < m then
    if z ≤ D then
      return ⟨basis z i, diagonalProof ⟨i.val, hi⟩ z, diagonalProof ⟨i.val, hi⟩ (D-z)⟩
    else reject
  else reject
def readRow {m : ℕ} (forms : Fin m → Linear 13) (D : ℕ) (i : Fin 13) : Reader (Row m) := do
  match ← readU with
  | 0 => diagonalRow m D i 0
  | 1 => diagonalRow m D i D
  | 2 => diagonalRow m D i (← readU)
  | 3 =>
      let low ← readImplication m
      let up ← readImplication m
      let lo := numerator forms low
      let hi := numerator forms up
      let row : Linear 13 := fun j => lo j / (low.denominator : ℤ)
      if (∀ j, lo j % (low.denominator : ℤ) = 0) ∧
          (∀ j, hi j = (up.denominator : ℤ) * (basis D i j - row j)) then
        return ⟨row, low, up⟩
      else reject
  | _ => reject
structure Policy (m : ℕ) where
  denominator : ℕ
  weight : ℕ
  matrix : Quadratic 13
  lower : Fin 13 → Implication m
  upper : Fin 13 → Implication m
def readPolicy {m : ℕ} (forms : Fin m → Linear 13) : Reader (Policy m) := do
  let D ← readU
  let a ← readU
  if D = 0 ∨ a = 0 then return ← reject
  let rows ← (List.finRange 13).mapM (readRow forms D)
  let row := fun (i : Fin 13) => rows.getD i.val (emptyRow m)
  return ⟨D, a, fun i => (row i).coefficients, fun i => (row i).lower, fun i => (row i).upper⟩
def checkDecoded {m : ℕ} (forms : Fin m → Linear 13) (p : Policy m) : Bool :=
  decide (0 < p.weight) && checkPolicy forms p.denominator p.matrix p.lower p.upper
theorem checkDecoded_sound {m : ℕ} (forms : Fin m → Linear 13) (p : Policy m)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (forms j) x)
    (h : checkDecoded forms p = true) :
    0 < p.weight ∧ 0 < p.denominator ∧ (∀ j, 2 * (∑ i, p.matrix i j) = (p.denominator : ℤ)) ∧
      ∀ i, 0 ≤ AffineSelectors.line p.matrix x i ∧
        AffineSelectors.line p.matrix x i ≤ (p.denominator : ℝ) * x i := by
  obtain ⟨ha, hc⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true ha, checkPolicy_sound forms p.denominator p.matrix p.lower p.upper x hx hf hc⟩
example : readU [194, 243, 93, 11] = some (1538498, [11]) := by decide
example : readU [255] = none := by decide
example : readU [283] = none := by decide
example : readZ [3, 17] = some (-2, [17]) := by decide
example : ((readVector [5, 4, 5, 99]).map fun p => (p.1 0, p.1 1, p.1 2, p.2)) =
    some (2, 0, -3, [99]) := by decide
example : (readImplication 3 [3, 0, 0, 2]).isNone := by decide
example : (readImplication 3 [2, 3, 1]).isNone := by decide
example : (readImplication 3 [2, 0, 0]).isNone := by decide
end W113Vega13.AffineCodec

namespace W113Vega13.AffineClosure
open scoped BigOperators
open QuadraticCertificate AffineCapacity
inductive Kind where
  | negativeTotal
  | strictPositiveZero
  deriving DecidableEq
def total {n : ℕ} : Constraint n := ⟨fun _ => 1, true⟩
theorem total_holds {n : ℕ} (x : Fin n → ℝ) (hs : (∑ i, x i) = 1) :
    Holds total x := by
  simp only [Holds, total, if_true, evalLinear, Int.cast_one, one_mul, hs, zero_lt_one]
def withTotal {n : ℕ} (ctx : Context n) : Context n := total :: ctx
def cited {n : ℕ} (ctx : Context n) (c : Implication (withTotal ctx).length) :
    List (ℕ × Constraint n) :=
  c.terms.map fun t => (t.1, (withTotal ctx).get t.2)
def uses {n : ℕ} (ctx : Context n) (kind : Kind) (c : Implication (withTotal ctx).length) :
    List (ℕ × Constraint n) :=
  match kind with
  | .negativeTotal => (c.denominator, total) :: cited ctx c
  | .strictPositiveZero => cited ctx c
def check {n : ℕ} (ctx : Context n) (kind : Kind) (c : Implication (withTotal ctx).length) : Bool :=
  let u := uses ctx kind c
  decide (0 < c.denominator) && QuadraticCertificate.checkClosure (u.map Prod.snd) (u.map Prod.fst)
theorem checkClosure_sound {n : ℕ} (ctx : Context n) (kind : Kind)
    (c : Implication (withTotal ctx).length) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : (∑ i, x i) = 1) (hctx : Valid ctx x)
    (hcheck : check ctx kind c = true) : False := by
  obtain ⟨_, hclose⟩ := Bool.and_eq_true_iff.mp hcheck
  have hT := total_holds x hs
  have hwith : Valid (withTotal ctx) x := by
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · subst a; exact hT
    · exact hctx a h
  have hcit (t) (ht : t ∈ cited ctx c) : Holds t.2 x := by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    exact hwith _ (List.get_mem ..)
  have hu (t) (ht : t ∈ uses ctx kind c) : Holds t.2 x := by
    cases kind with
    | negativeTotal =>
      rcases List.mem_cons.mp ht with h | h
      · subst t; exact hT
      · exact hcit t h
    | strictPositiveZero => exact hcit t ht
  apply QuadraticCertificate.checkClosure_sound _ _ x hx _ hclose
  intro a ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  exact hu t ht
def readClosure {n : ℕ} (ctx : Context n) :
    AffineCodec.Reader (Kind × Implication (withTotal ctx).length) := do
  match ← AffineCodec.readU with
  | 0 => return (.negativeTotal, ← AffineCodec.readImplication _)
  | 1 => return (.strictPositiveZero, ← AffineCodec.readImplication _)
  | _ => AffineCodec.reject
def same {n : ℕ} (a b : Linear n) : Bool := decide (∀ i, a i = b i)
def strengthen {n : ℕ} (a b : Constraint n) : Constraint n :=
  ⟨a.form, a.strict || b.strict⟩
theorem strengthen_holds {n : ℕ} (a b : Constraint n) (x : Fin n → ℝ)
    (eqf : ∀ i, a.form i = b.form i) (ha : Holds a x) (hb : Holds b x) :
    Holds (strengthen a b) x := by
  have he := funext eqf
  unfold Holds at *
  rw [← he] at hb
  cases e1 : a.strict <;> cases e2 : b.strict <;> simp_all only [strengthen,
    Bool.false_or, Bool.true_or, Bool.false_eq_true, if_false, if_true]
def mergeForm {n : ℕ} (d : Constraint n) : Context n → Context n
  | [] => [d]
  | c :: cs => if same c.form d.form then strengthen c d :: cs else c :: mergeForm d cs
theorem merge_valid {n : ℕ} (d : Constraint n) (x : Fin n → ℝ) (hd : Holds d x) :
    ∀ ctx, Valid ctx x → Valid (mergeForm d ctx) x := by
  intro ctx
  induction ctx with
  | nil =>
    intro hc a ha
    have he := List.mem_singleton.mp ha
    subst a; exact hd
  | cons c cs ih =>
    intro hc a ha
    have hhead := hc c (List.mem_cons_self ..)
    have htail : Valid cs x := fun z hz => hc z (List.mem_cons_of_mem _ hz)
    rw [mergeForm] at ha
    split_ifs at ha with h
    · rcases List.mem_cons.mp ha with he | ht
      · subst a; exact strengthen_holds c d x (of_decide_eq_true h) hhead hd
      · exact htail _ ht
    · rcases List.mem_cons.mp ha with he | ht
      · subst a; exact hhead
      · exact ih htail a ht
def pushAfter {n : ℕ} (baseCount : ℕ) (ctx : Context n) (d : Constraint n) : Context n :=
  ctx.take baseCount ++ mergeForm d (ctx.drop baseCount)
theorem push_valid {n : ℕ} (baseCount : ℕ) (ctx : Context n) (d : Constraint n)
    (x : Fin n → ℝ) (hc : Valid ctx x) (hd : Holds d x) :
    Valid (pushAfter baseCount ctx d) x := by
  intro z hz
  rcases List.mem_append.mp hz with hp | hm
  · exact hc z (List.mem_of_mem_take hp)
  · exact merge_valid d x hd _ (fun a ha => hc a (List.mem_of_mem_drop ha)) z hm
def positive {n : ℕ} (ctx : Context n) (l : Linear n) := pushAfter 38 ctx ⟨l, false⟩
def negative {n : ℕ} (ctx : Context n) (l : Linear n) := pushAfter 38 ctx ⟨negLinear l, true⟩
theorem wireSplit {n : ℕ} (ctx : Context n) (l : Linear n) (x : Fin n → ℝ)
    (hc : Valid ctx x) : Valid (positive ctx l) x ∨ Valid (negative ctx l) x := by
  by_cases h : 0 ≤ evalLinear l x
  · left
    apply push_valid 38 ctx _ x hc
    exact h
  · right
    apply push_valid 38 ctx _ x hc
    simpa only [Holds, if_true, evalLinear_neg] using neg_pos.mpr (lt_of_not_ge h)
example : (readClosure ([] : Context 1) [2]).isNone := by decide
end W113Vega13.AffineClosure

namespace W113Vega13.FlatCases
open QuadraticCertificate
open scoped BigOperators
def masks : Fin 13 → ℕ := ![300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392]
def base : Fin 38 → Linear 13 := ![![1,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0,0,0,0,0,1],![2,2,-3,-3,2,-3,2,2,-3,2,2,2,2],![2,2,2,-3,-3,-3,2,2,-3,2,2,2,2],![-3,-3,2,2,2,2,-3,2,2,-3,2,2,2],![-3,2,2,2,-3,2,-3,2,2,-3,2,2,2],![-3,-3,2,2,2,2,2,-3,2,2,-3,2,2],![2,-3,-3,2,2,2,2,-3,2,2,-3,2,2],![2,2,-3,-3,2,2,2,-3,2,2,-3,2,2],![-3,2,2,2,-3,2,-3,2,2,2,2,-3,2],![2,2,2,-3,-3,2,2,2,-3,2,2,-3,2],![2,2,2,2,-3,2,-3,2,-3,2,2,-3,2],![2,-3,-3,2,2,2,2,2,2,2,-3,-3,2],![-3,-3,2,2,2,2,-3,2,2,2,-3,-3,2],![2,2,-3,-3,2,2,2,2,-3,2,-3,-3,2],![2,2,2,2,2,2,-3,2,-3,2,-3,-3,2],![2,2,2,-3,-3,-3,2,2,2,2,2,2,-3],![2,-3,-3,2,2,2,2,-3,2,2,2,2,-3],![2,2,-3,-3,2,-3,2,-3,2,2,2,2,-3],![-3,2,2,2,-3,2,2,2,2,-3,2,2,-3],![2,2,2,2,-3,-3,2,2,2,-3,2,2,-3],![-3,-3,2,2,2,2,2,-3,2,-3,2,2,-3],![2,2,2,2,2,-3,2,-3,2,-3,2,2,-3],![0,0,0,0,0,1,-1,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,-1,0,0,0,0],![0,0,0,0,0,0,0,0,1,-1,0,0,0],![-1,-1,-1,-1,-1,1,1,1,1,1,1,1,1]]
def strict : Fin 38 → Bool := ![false,false,false,false,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false]
def low : Fin 5 → Linear 13 := ![![-39,-39,11,11,11,11,11,11,11,11,11,11,11],![-39,11,11,11,-39,11,11,11,11,11,11,11,11],![11,-39,-39,11,11,11,11,11,11,11,11,11,11],![11,11,-39,-39,11,11,11,11,11,11,11,11,11],![11,11,11,-39,-39,11,11,11,11,11,11,11,11]]
def high : Fin 5 → Linear 13 := ![![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1],![-1,1,1,1,-1,1,-1,1,1,-1,1,-1,-1],![1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1],![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,-1],![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,-1]]
def graph (i j : Fin 13) : Prop := (masks i).testBit j.val = true
instance : DecidableRel graph := fun _ _ => inferInstanceAs (Decidable (_ = true))
def goal (x : Fin 13 → ℝ) : Prop :=
  ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
    25 * AffineSelectors.energy graph s ≤ 1
def bit (cell : ℕ) (i : Fin 5) := cell.testBit (4-i.val)
def region (b : Bool) (i : Fin 5) := if b then high i else low i
def roots (cell : ℕ) (strong : Bool) : Context 13 :=
  ((List.finRange 38).map (fun i => ⟨base i,strict i⟩) ++
    (List.finRange 5).map (fun i => ⟨region (bit cell i) i,false⟩)) ++
    (if strong then ((List.finRange 5).filter (bit cell)).map
      (fun i => ⟨negLinear (low i),false⟩) else [])
def form (ctx : Context 13) (i : Fin ctx.length) : Linear 13 := (ctx.get i).form
theorem form_nonneg {ctx : Context 13} (x : Fin 13 → ℝ) (hc : Valid ctx x)
    (i : Fin ctx.length) : 0 ≤ evalLinear (form ctx i) x := (hc _ (List.get_mem ..)).nonneg
end W113Vega13.FlatCases

namespace W113Vega13
open scoped BigOperators
theorem fill_one_vertex
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (F : Finset V) (v : V) (hvF : v ∉ F) (m : ℝ)
    (hF_le : (∑ x ∈ F, w x) ≤ m)
    (hFv_ge : m ≤ (∑ x ∈ F, w x) + w v) :
    ∃ s : V → ℝ,
      (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = m ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) =
        (∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0) +
        2 * (m - ∑ x ∈ F, w x) * (∑ x ∈ F, if R x v then w x else 0) := by
  let r : ℝ := m - ∑ x ∈ F, w x
  have hr0 : 0 ≤ r := sub_nonneg.mpr hF_le
  have hr_le : r ≤ w v := by dsimp only [r]; linarith
  let s : V → ℝ := fun z => if z ∈ F then w z else if z = v then r else 0
  refine ⟨s, ?_, ?_, ?_⟩
  · intro z
    dsimp only [s]
    split_ifs
    · exact ⟨hw0 z, le_refl _⟩
    · subst z; exact ⟨hr0, hr_le⟩
    · exact ⟨le_refl 0, hw0 z⟩
  · have hsupp : ∑ z, s z = ∑ z ∈ insert v F, s z := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      simp only [Finset.mem_insert, not_or] at hz
      simp only [s, if_neg hz.2, if_neg hz.1]
    rw [hsupp, Finset.sum_insert hvF]
    have hsv : s v = r := by simp only [s, if_neg hvF, ite_true]
    have hsF : ∑ z ∈ F, s z = ∑ z ∈ F, w z :=
      Finset.sum_congr rfl fun z hz => by simp only [s, if_pos hz]
    rw [hsv, hsF]
    dsimp only [r]
    ring
  · have hsupp_xy : (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ∑ x ∈ insert v F, ∑ y ∈ insert v F, if R x y then s x * s y else 0 := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
      · intro x hx
        have hx' : x ≠ v ∧ x ∉ F := by
          simpa [Finset.mem_sdiff, Finset.mem_insert, not_or] using hx
        refine Finset.sum_eq_zero fun y _ => by
          simp only [s, if_neg hx'.2, if_neg hx'.1, zero_mul, ite_self]
      · intro x _
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        simp only [Finset.mem_insert, not_or] at hy
        simp only [s, if_neg hy.2, if_neg hy.1, mul_zero, ite_self]
    rw [hsupp_xy, Finset.sum_insert hvF]
    simp_rw [Finset.sum_insert hvF]
    rw [Finset.sum_add_distrib, if_neg (hirrefl v), zero_add]
    have hFF : (∑ x ∈ F, ∑ y ∈ F, if R x y then s x * s y else 0) =
        ∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0 :=
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
        simp only [s, if_pos hx, if_pos hy]
    have hFv : (∑ x ∈ F, if R x v then s x * s v else 0) =
        r * (∑ x ∈ F, if R x v then w x else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [s, if_pos hx, if_neg hvF, ite_true]
      split_ifs <;> ring
    have hvF' : (∑ x ∈ F, if R v x then s v * s x else 0) =
        r * (∑ x ∈ F, if R x v then w x else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [hsymm v x, s, if_pos hx, if_neg hvF, ite_true]
      split_ifs <;> ring
    rw [hFF, hFv, hvF']
    dsimp only [r]
    ring
theorem sparse_half_of_full_set_and_one_vertex
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (F : Finset V) (v : V) (hvF : v ∉ F)
    (hF_le : (∑ x ∈ F, w x) ≤ 1 / 2)
    (hFv_ge : 1 / 2 ≤ (∑ x ∈ F, w x) + w v)
    (hcost : 25 * ((∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0) +
      2 * (1 / 2 - ∑ x ∈ F, w x) * (∑ x ∈ F, if R x v then w x else 0)) ≤ 1) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  obtain ⟨s, hs0, hsm, hsQ⟩ :=
    fill_one_vertex R hsymm hirrefl w hw0 F v hvF (1 / 2) hF_le hFv_ge
  refine ⟨s, hs0, hsm, ?_⟩
  rw [hsQ]
  exact hcost
theorem sparse_half_of_homogeneous_certificate
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z) (hwsum : (∑ z, w z) = 1)
    (F : Finset V) (v : V) (hvF : v ∉ F)
    (hA : 0 ≤ (∑ z, w z) - 2 * (∑ x ∈ F, w x))
    (hB : 0 ≤ 2 * ((∑ x ∈ F, w x) + w v) - (∑ z, w z))
    (hP : 0 ≤ (∑ z, w z) ^ 2 -
      25 * ((∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0) +
        2 * ((∑ z, w z) / 2 - ∑ x ∈ F, w x) *
          (∑ x ∈ F, if R x v then w x else 0))) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  refine sparse_half_of_full_set_and_one_vertex R hsymm hirrefl w hw0 F v hvF ?_ ?_ ?_
  · rw [hwsum] at hA
    linarith
  · rw [hwsum] at hB
    linarith
  · simpa only [hwsum, one_pow] using (sub_nonneg.mp hP)
end W113Vega13
namespace W113Vega13
open scoped BigOperators
abbrev Vertex := Fin 5 ⊕ Fin 8
abbrev p (i : Fin 5) : Vertex := Sum.inl i
abbrev t (i : Fin 8) : Vertex := Sum.inr i
def Adj (x y : Vertex) : Prop :=
  match x, y with
  | Sum.inl p, Sum.inl q =>
      2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
instance instDecidableAdj : DecidableRel Adj := fun x y => by
  cases x <;> cases y <;> unfold Adj <;> infer_instance
theorem adj_symm (x y : Vertex) : Adj x y ↔ Adj y x := by
  revert x y
  decide
theorem adj_irrefl (x : Vertex) : ¬ Adj x x := by
  revert x
  decide
def independentSet (k : Fin 21) : Finset Vertex :=
  match k.val with
  | 0 => {p 2, p 3, t 0, t 3}
  | 1 => {p 3, p 4, t 0, t 3}
  | 2 => {p 0, p 1, t 1, t 4}
  | 3 => {p 0, p 4, t 1, t 4}
  | 4 => {p 0, p 1, t 2, t 5}
  | 5 => {p 1, p 2, t 2, t 5}
  | 6 => {p 2, p 3, t 2, t 5}
  | 7 => {p 0, p 4, t 1, t 6}
  | 8 => {p 3, p 4, t 3, t 6}
  | 9 => {p 4, t 1, t 3, t 6}
  | 10 => {p 1, p 2, t 5, t 6}
  | 11 => {p 0, p 1, t 1, t 5, t 6}
  | 12 => {p 2, p 3, t 3, t 5, t 6}
  | 13 => {t 1, t 3, t 5, t 6}
  | 14 => {p 3, p 4, t 0, t 7}
  | 15 => {p 1, p 2, t 2, t 7}
  | 16 => {p 2, p 3, t 0, t 2, t 7}
  | 17 => {p 0, p 4, t 4, t 7}
  | 18 => {p 4, t 0, t 4, t 7}
  | 19 => {p 0, p 1, t 2, t 4, t 7}
  | _ => {t 0, t 2, t 4, t 7}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem independentSet_independent (k : Fin 21) :
    ∀ x ∈ independentSet k, ∀ y ∈ independentSet k, ¬ Adj x y := by
  revert k
  decide
theorem independent_form_pos (w : Vertex → ℝ) (hwsum : (∑ z, w z) = 1)
    (hI : ∀ I : Finset Vertex,
      (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) → (∑ z ∈ I, w z) < 2 / 5)
    (k : Fin 21) :
    0 < 2 * (∑ z, w z) - 5 * (∑ z ∈ independentSet k, w z) := by
  have hk := hI (independentSet k) (independentSet_independent k)
  rw [hwsum]
  linarith
theorem independent_form_nonneg (w : Vertex → ℝ) (hwsum : (∑ z, w z) = 1)
    (hI : ∀ I : Finset Vertex,
      (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) → (∑ z ∈ I, w z) < 2 / 5)
    (k : Fin 21) :
    0 ≤ 2 * (∑ z, w z) - 5 * (∑ z ∈ independentSet k, w z) :=
  le_of_lt (independent_form_pos w hwsum hI k)
theorem pentagon_light_nonneg (w : Vertex → ℝ) (hwsum : (∑ z, w z) = 1)
    (hP : (∑ i : Fin 5, w (p i)) ≤ 1 / 2) :
    0 ≤ (∑ z, w z) - 2 * (∑ i : Fin 5, w (p i)) := by
  rw [hwsum]
  linarith
theorem sum_weights (w : Vertex → ℝ) :
    (∑ z, w z) =
      w (p 0) + w (p 1) + w (p 2) + w (p 3) + w (p 4) +
      w (t 0) + w (t 1) + w (t 2) + w (t 3) + w (t 4) +
      w (t 5) + w (t 6) + w (t 7) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_succ]
  ring
end W113Vega13
namespace W113Vega13
open scoped BigOperators
theorem crown_quadratic_identity
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (f g h : V → ℝ)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (a : ℝ) :
    (∑ x, ∑ y, if R x y then
      (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) =
      a ^ 2 * (∑ x, ∑ y, if R x y then (g x + h x) * (g y + h y) else 0) := by
  have hp (x y : V) :
      (if R x y then
        (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) =
        a ^ 2 * (if R x y then (g x + h x) * (g y + h y) else 0) := by
    by_cases hxy : R x y
    · rw [if_pos hxy, if_pos hxy]
      obtain ⟨hff, hfg, hfh, hgf, hhf, _, _⟩ := hz x y hxy
      calc
        _ = f x * f y + a * (f x * g y) + a * (f x * h y) +
            a * (g x * f y) + a * (h x * f y) +
            a ^ 2 * ((g x + h x) * (g y + h y)) := by ring
        _ = _ := by rw [hff, hfg, hfh, hgf, hhf]; ring
    · simp only [if_neg hxy, mul_zero]
  calc
    _ = ∑ x, ∑ y, a ^ 2 * (if R x y then (g x + h x) * (g y + h y) else 0) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hp x y
    _ = _ := by simp only [Finset.mul_sum]
theorem crown_quadratic_bound
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (f g h : V → ℝ) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (a : ℝ) :
    (∑ x, ∑ y, if R x y then
      (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) ≤
      2 * a ^ 2 * (∑ x, g x) * (∑ x, h x) := by
  have hp (x y : V) :
      (if R x y then
        (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) ≤
        a ^ 2 * (g x * h y + h x * g y) := by
    by_cases hxy : R x y
    · rw [if_pos hxy]
      obtain ⟨hff, hfg, hfh, hgf, hhf, hgg, hhh⟩ := hz x y hxy
      have heq : (f x + a * g x + a * h x) * (f y + a * g y + a * h y) =
          f x * f y + a * (f x * g y) + a * (f x * h y) +
          a * (g x * f y) + a * (h x * f y) + a ^ 2 * (g x * g y) +
          a ^ 2 * (h x * h y) + a ^ 2 * (g x * h y + h x * g y) := by ring
      rw [heq, hff, hfg, hfh, hgf, hhf, hgg, hhh]
      simp
    · rw [if_neg hxy]
      exact mul_nonneg (sq_nonneg a)
        (add_nonneg (mul_nonneg (hg x) (hh y)) (mul_nonneg (hh x) (hg y)))
  calc
    _ ≤ ∑ x, ∑ y, a ^ 2 * (g x * h y + h x * g y) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hp x y
    _ = a ^ 2 * ((∑ x, g x) * (∑ y, h y) + (∑ x, h x) * (∑ y, g y)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1 <;> rw [Finset.sum_comm]
    _ = _ := by ring
theorem scaled_crown_functions
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (w f g h : V → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hdom : ∀ x, f x + g x + h x ≤ w x)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (hcore : (∑ x, f x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x, f x) + (∑ x, g x) + (∑ x, h x)) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) ≤
        (1 / 2 - ∑ x, f x) ^ 2 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ((1 / 2 - ∑ x, f x) / ((∑ x, g x) + (∑ x, h x))) ^ 2 *
          (∑ x, ∑ y, if R x y then (g x + h x) * (g y + h y) else 0) := by
  let u : ℝ := ∑ x, f x
  let b : ℝ := ∑ x, g x
  let c : ℝ := ∑ x, h x
  let z : ℝ := b + c
  let r : ℝ := 1 / 2 - u
  let a : ℝ := r / z
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun x _ => hg x
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun x _ => hh x
  have hz0 : 0 ≤ z := add_nonneg hb0 hc0
  have hr0 : 0 ≤ r := sub_nonneg.mpr hcore
  have hrz : r ≤ z := by dsimp only [r, z, u, b, c]; linarith
  have ha0 : 0 ≤ a := div_nonneg hr0 hz0
  have ha1 : a ≤ 1 := by
    by_cases hz' : z = 0
    · simp [a, hz']
    · exact (div_le_one (lt_of_le_of_ne hz0 (Ne.symm hz'))).mpr hrz
  have haz : a * z = r := by
    by_cases hz' : z = 0
    · have hr' : r = 0 := le_antisymm (by simpa [hz'] using hrz) hr0
      simp [a, hz', hr']
    · exact div_mul_cancel₀ r hz'
  let s : V → ℝ := fun x => f x + a * g x + a * h x
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro x
    have hag : a * g x ≤ g x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (hg x)
    have hah : a * h x ≤ h x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (hh x)
    refine ⟨add_nonneg (add_nonneg (hf x) (mul_nonneg ha0 (hg x)))
      (mul_nonneg ha0 (hh x)), ?_⟩
    exact le_trans (add_le_add (add_le_add (le_refl (f x)) hag) hah) (hdom x)
  · have hsum : (∑ x, s x) = u + a * b + a * c := by
      simp only [s, u, b, c, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum]
    dsimp only [z, r] at haz
    nlinarith only [haz]
  · have hquad := crown_quadratic_bound R f g h hg hh hz a
    change (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 2 * a ^ 2 * b * c at hquad
    have hbc : 2 * b * c ≤ (b + c) ^ 2 / 2 := by nlinarith [sq_nonneg (b - c)]
    calc
      _ ≤ 2 * a ^ 2 * b * c := hquad
      _ ≤ a ^ 2 * z ^ 2 / 2 := by
        have hm := mul_le_mul_of_nonneg_left hbc (sq_nonneg a)
        dsimp only [z]
        nlinarith only [hm]
      _ = (a * z) ^ 2 / 2 := by ring
      _ = r ^ 2 / 2 := by rw [haz]
      _ = _ := rfl
  · exact crown_quadratic_identity R f g h hz a
def restrictWeights {V : Type*} [DecidableEq V] (F : Finset V) (w : V → ℝ) : V → ℝ :=
  fun x => if x ∈ F then w x else 0
theorem restrictWeights_nonneg {V : Type*} [DecidableEq V]
    (F : Finset V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (x : V) :
    0 ≤ restrictWeights F w x := by
  unfold restrictWeights
  split_ifs <;> first | exact hw x | exact le_refl 0
theorem restrictWeights_sum {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset V) (w : V → ℝ) :
    (∑ x, restrictWeights F w x) = ∑ x ∈ F, w x := by
  calc
    _ = ∑ x ∈ F, restrictWeights F w x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [restrictWeights, if_neg hx]
    _ = _ := Finset.sum_congr rfl fun x hx => by simp only [restrictWeights, if_pos hx]
theorem restrictWeights_mul_zero {V : Type*} [DecidableEq V]
    (R : V → V → Prop) (F G : Finset V)
    (hFG : ∀ x ∈ F, ∀ y ∈ G, ¬ R x y) (w : V → ℝ)
    (x y : V) (hxy : R x y) :
    restrictWeights F w x * restrictWeights G w y = 0 := by
  by_cases hx : x ∈ F
  · by_cases hy : y ∈ G
    · exact False.elim (hFG x hx y hy hxy)
    · simp only [restrictWeights, if_neg hy, mul_zero]
  · simp only [restrictWeights, if_neg hx, zero_mul]
theorem scaled_crown
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (I A B : Finset V)
    (hIA : Disjoint I A) (hIB : Disjoint I B) (hAB : Disjoint A B)
    (hI : ∀ x ∈ I, ∀ y ∈ I ∪ A ∪ B, ¬ R x y)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ R x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ R x y)
    (hcore : (∑ x ∈ I, w x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x ∈ I, w x) + (∑ x ∈ A, w x) + (∑ x ∈ B, w x)) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) ≤
        (1 / 2 - ∑ x ∈ I, w x) ^ 2 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ((1 / 2 - ∑ x ∈ I, w x) / ((∑ x ∈ A, w x) + (∑ x ∈ B, w x))) ^ 2 *
          (∑ x, ∑ y, if R x y then
            (restrictWeights A w x + restrictWeights B w x) *
            (restrictWeights A w y + restrictWeights B w y) else 0) := by
  have hII' : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inl (Or.inl hy))
  have hIA' : ∀ x ∈ I, ∀ y ∈ A, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inl (Or.inr hy))
  have hIB' : ∀ x ∈ I, ∀ y ∈ B, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inr hy)
  have hAI' : ∀ x ∈ A, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy hxy
    exact hIA' y hy x hx ((hsymm x y).mp hxy)
  have hBI' : ∀ x ∈ B, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy hxy
    exact hIB' y hy x hx ((hsymm x y).mp hxy)
  have hdom (x : V) :
      restrictWeights I w x + restrictWeights A w x + restrictWeights B w x ≤ w x := by
    by_cases hi : x ∈ I
    · have ha : x ∉ A := fun ha => Finset.disjoint_left.mp hIA hi ha
      have hb : x ∉ B := fun hb => Finset.disjoint_left.mp hIB hi hb
      simp only [restrictWeights, if_pos hi, if_neg ha, if_neg hb, add_zero, le_refl]
    · by_cases ha : x ∈ A
      · have hb : x ∉ B := fun hb => Finset.disjoint_left.mp hAB ha hb
        simp only [restrictWeights, if_neg hi, if_pos ha, if_neg hb, zero_add, add_zero, le_refl]
      · by_cases hb : x ∈ B
        · simp only [restrictWeights, if_neg hi, if_neg ha, if_pos hb, zero_add, le_refl]
        · simpa only [restrictWeights, if_neg hi, if_neg ha, if_neg hb, zero_add] using hw x
  have hzero (x y : V) (hxy : R x y) :=
    And.intro (restrictWeights_mul_zero R I I hII' w x y hxy)
      (And.intro (restrictWeights_mul_zero R I A hIA' w x y hxy)
      (And.intro (restrictWeights_mul_zero R I B hIB' w x y hxy)
      (And.intro (restrictWeights_mul_zero R A I hAI' w x y hxy)
      (And.intro (restrictWeights_mul_zero R B I hBI' w x y hxy)
      (And.intro (restrictWeights_mul_zero R A A hA w x y hxy)
        (restrictWeights_mul_zero R B B hB w x y hxy))))))
  have hs := scaled_crown_functions R w (restrictWeights I w) (restrictWeights A w)
    (restrictWeights B w) (restrictWeights_nonneg I w hw) (restrictWeights_nonneg A w hw)
    (restrictWeights_nonneg B w hw) hdom hzero
    (by simpa only [restrictWeights_sum] using hcore)
    (by simpa only [restrictWeights_sum] using hcover)
  simpa only [restrictWeights_sum] using hs
theorem scaled_crown_sparse_half
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (I A B : Finset V)
    (hIA : Disjoint I A) (hIB : Disjoint I B) (hAB : Disjoint A B)
    (hI : ∀ x ∈ I, ∀ y ∈ I ∪ A ∪ B, ¬ R x y)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ R x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ R x y)
    (hcore : (∑ x ∈ I, w x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x ∈ I, w x) + (∑ x ∈ A, w x) + (∑ x ∈ B, w x))
    (hcost : (1 / 2 - ∑ x ∈ I, w x) ^ 2 / 2 ≤ 1 / 25) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  obtain ⟨s, hs0, hsm, hsQ, _⟩ :=
    scaled_crown R hsymm w hw I A B hIA hIB hAB hI hA hB hcore hcover
  refine ⟨s, hs0, hsm, ?_⟩
  linarith
end W113Vega13
namespace W113Vega13
open scoped BigOperators
structure Admissible (w : Vertex → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ w z
  mass : (∑ z, w z) = 1
  p4_pos : 0 < w (p 4)
  sym10 : w (t 1) ≤ w (t 0)
  sym30 : w (t 3) ≤ w (t 0)
  sym43 : w (t 4) ≤ w (t 3)
  pentagon : (∑ i : Fin 5, w (p i)) ≤ 1 / 2
  dense : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0)
  independent : ∀ I : Finset Vertex,
    (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) → (∑ z ∈ I, w z) < 2 / 5
def SparseHalf (w : Vertex → ℝ) : Prop :=
  ∃ s : Vertex → ℝ,
    (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
    25 * (∑ x, ∑ y, if Adj x y then s x * s y else 0) ≤ 1
theorem quadratic_eq_classical (w : Vertex → ℝ) :
    (∑ x, ∑ y, if Adj x y then w x * w y else 0) =
      ∑ x, ∑ y, @ite ℝ (Adj x y) (Classical.propDecidable (Adj x y))
        (w x * w y) 0 := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : Adj x y
  · simp only [if_pos hxy]
  · simp only [if_neg hxy]
def FullSetCertificate (w : Vertex → ℝ) : Prop :=
  ∃ (F : Finset Vertex) (v : Vertex), v ∉ F ∧
    0 ≤ (∑ z, w z) - 2 * (∑ x ∈ F, w x) ∧
    0 ≤ 2 * ((∑ x ∈ F, w x) + w v) - (∑ z, w z) ∧
    0 ≤ (∑ z, w z) ^ 2 -
      25 * ((∑ x ∈ F, ∑ y ∈ F, if Adj x y then w x * w y else 0) +
        2 * ((∑ z, w z) / 2 - ∑ x ∈ F, w x) *
          (∑ x ∈ F, if Adj x v then w x else 0))
theorem sparse_half_of_certificate (w : Vertex → ℝ) (ha : Admissible w)
    (hc : FullSetCertificate w) : SparseHalf w := by
  obtain ⟨F, v, hvF, hA, hB, hP⟩ := hc
  exact sparse_half_of_homogeneous_certificate Adj adj_symm adj_irrefl
    w ha.nonneg ha.mass F v hvF hA hB hP
theorem h1_of_sparse_half
    (solve : ∀ w : Vertex → ℝ, Admissible w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  intro w hw0 hsum hp4 h10 h30 h43 hP hQ hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hQ
  obtain ⟨s, hs0, hsum', hcost⟩ :=
    solve w ⟨hw0, hsum, hp4, h10, h30, h43, hP, hQ', hI⟩
  refine ⟨s, hs0, hsum', ?_⟩
  rw [quadratic_eq_classical] at hcost
  exact hcost
end W113Vega13

namespace W113Vega13.FlatTransport
open scoped BigOperators
open W113Vega13.AffineSelectors
theorem energy_transport {V U : Type*} [Fintype V] [Fintype U]
    (e : V ≃ U) (R : V → V → Prop) [DecidableRel R]
    (S : U → U → Prop) [DecidableRel S] (h : ∀ v u, R v u ↔ S (e v) (e u))
    (t : U → ℝ) : energy R (fun v => t (e v)) = energy S t := by
  let f (i j : U) : ℝ := if S i j then t i * t j else 0
  calc
    _ = ∑ v : V, ∑ u : V, f (e v) (e u) := by
      unfold energy
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      simp only [f, h v u]
    _ = ∑ v : V, ∑ j : U, f (e v) j :=
      Finset.sum_congr rfl fun v _ => e.sum_comp (f (e v))
    _ = _ := e.sum_comp (fun i : U => ∑ j : U, f i j)
theorem sparse_half_transport {V U : Type*} [Fintype V] [Fintype U]
    (e : V ≃ U) (R : V → V → Prop) [DecidableRel R]
    (S : U → U → Prop) [DecidableRel S] (h : ∀ v u, R v u ↔ S (e v) (e u))
    (w : V → ℝ)
    (hs : ∃ t : U → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w (e.symm i)) ∧
      (∑ i, t i) = 1/2 ∧ 25 * energy S t ≤ 1) :
    ∃ s : V → ℝ, (∀ v, 0 ≤ s v ∧ s v ≤ w v) ∧
      (∑ v, s v) = 1/2 ∧ 25 * energy R s ≤ 1 := by
  obtain ⟨t, ht, htMass, htCost⟩ := hs
  exact ⟨fun v => t (e v), fun v => by simpa only [e.symm_apply_apply] using ht (e v),
    (e.sum_comp t).trans htMass, by rwa [energy_transport e R S h t]⟩
end W113Vega13.FlatTransport

namespace W113Vega13.FlatVega
open scoped BigOperators
open AffineSelectors
def masks : Fin 13 → ℕ := ![300, 312, 593, 579, 1158, 3139, 4268, 2384, 4739, 3340, 4656, 4768, 3392]
def graph (i j : Fin 13) : Prop := (masks i).testBit j.val = true
instance : DecidableRel graph := fun _ _ => inferInstanceAs (Decidable (_ = true))
abbrev flatten : Vertex ≃ Fin 13 := finSumFinEquiv
def weights (w : Vertex → ℝ) (i : Fin 13) : ℝ := w (flatten.symm i)
set_option maxRecDepth 100000 in
theorem graph_agrees (v u : Vertex) : Adj v u ↔ graph (flatten v) (flatten u) := by
  revert v u
  decide +kernel
theorem weights_mass (w : Vertex → ℝ) (h : Admissible w) : (∑ i, weights w i) = 1 :=
  (flatten.symm.sum_comp w).trans h.mass
theorem sparse_half_of_flat (w : Vertex → ℝ)
    (hs : ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ weights w i) ∧
      (∑ i, s i) = 1/2 ∧ 25 * energy graph s ≤ 1) : SparseHalf w :=
  FlatTransport.sparse_half_transport flatten Adj graph graph_agrees w hs
end W113Vega13.FlatVega

namespace W113Vega13
open scoped BigOperators
theorem exists_positive_weight_nonneg
    {ι : Type*} [Fintype ι] (a r : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hsum : (∑ i, a i) = 1)
    (hmix : 0 ≤ ∑ i, a i * r i) :
    ∃ i, 0 < a i ∧ 0 ≤ r i := by
  classical
  by_contra h
  have hr (i : ι) (hi : 0 < a i) : r i < 0 :=
    lt_of_not_ge fun hi' => h ⟨i, hi, hi'⟩
  have hterm (i : ι) : a i * r i ≤ 0 := by
    by_cases hi : a i = 0
    · simp only [hi, zero_mul, le_refl]
    · have hi' : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hi)
      exact le_of_lt (mul_neg_of_pos_of_neg hi' (hr i hi'))
  have hex : ∃ i, 0 < a i := by
    by_contra hpos
    have hi (i : ι) : a i ≤ 0 := le_of_not_gt fun hi' => hpos ⟨i, hi'⟩
    have hz : (∑ i, a i) ≤ 0 := Finset.sum_nonpos fun i _ => hi i
    rw [hsum] at hz
    linarith
  obtain ⟨i, hi⟩ := hex
  have hneg : (∑ j, a j * r j) < ∑ _j : ι, (0 : ℝ) := by
    apply Finset.sum_lt_sum
    · intro j _
      exact hterm j
    · exact ⟨i, Finset.mem_univ i, mul_neg_of_pos_of_neg hi (hr i hi)⟩
  have hneg' : (∑ j, a j * r j) < 0 := by simpa only [Finset.sum_const_zero] using hneg
  exact (not_lt_of_ge hmix) hneg'
noncomputable def endpointMargin (w : Vertex → ℝ) (F : Finset Vertex) (v : Vertex) : ℝ :=
  (∑ z, w z) ^ 2 -
    25 * ((∑ x ∈ F, ∑ y ∈ F, if Adj x y then w x * w y else 0) +
      2 * ((∑ z, w z) / 2 - ∑ x ∈ F, w x) *
        (∑ x ∈ F, if Adj x v then w x else 0))
theorem sparse_half_of_endpoint_mixture
    {ι : Type*} [Fintype ι]
    (w : Vertex → ℝ) (hw : Admissible w)
    (F : ι → Finset Vertex) (v : ι → Vertex) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hasum : (∑ i, a i) = 1)
    (hvF : ∀ i, v i ∉ F i)
    (hA : ∀ i, 0 ≤ (∑ z, w z) - 2 * (∑ x ∈ F i, w x))
    (hB : ∀ i, 0 ≤ 2 * ((∑ x ∈ F i, w x) + w (v i)) - (∑ z, w z))
    (hmix : 0 ≤ ∑ i, a i * endpointMargin w (F i) (v i)) : SparseHalf w := by
  obtain ⟨i, _, hi⟩ :=
    exists_positive_weight_nonneg a (fun i => endpointMargin w (F i) (v i)) ha hasum hmix
  exact sparse_half_of_certificate w hw ⟨F i, v i, hvF i, hA i, hB i, hi⟩
end W113Vega13

namespace W113Vega13.GraphMatrixBridge
open W113Vega13
open W113Vega13.QuadraticCertificate
open scoped BigOperators
abbrev indexEquiv : Vertex ≃ Fin 13 := finSumFinEquiv
def coordinates (w : Vertex → ℝ) : Fin 13 → ℝ := fun i => w (indexEquiv.symm i)
def ones : Linear 13 := fun _ => 1
def indicator (F : Finset Vertex) : Linear 13 :=
  fun i => if indexEquiv.symm i ∈ F then 1 else 0
def gap (F : Finset Vertex) : Linear 13 := fun i => 1 - 2 * indicator F i
def neighbors (F : Finset Vertex) (v : Vertex) : Linear 13 :=
  fun i => if indexEquiv.symm i ∈ F ∧ Adj (indexEquiv.symm i) v then 1 else 0
def edges (F : Finset Vertex) : Quadratic 13 :=
  fun i j => if indexEquiv.symm i ∈ F ∧ indexEquiv.symm j ∈ F ∧
    Adj (indexEquiv.symm i) (indexEquiv.symm j) then 1 else 0
def endpoint (F : Finset Vertex) (v : Vertex) : Quadratic 13 :=
  sub (outer ones ones) (scale 25 (add (edges F) (outer (gap F) (neighbors F v))))
theorem eval_reindex (f : Vertex → ℝ) :
    (∑ i : Fin 13, f (indexEquiv.symm i)) = ∑ x, f x :=
  indexEquiv.symm.sum_comp f
theorem eval_ones (w : Vertex → ℝ) :
    evalLinear ones (coordinates w) = ∑ x, w x := by
  simpa only [evalLinear, ones, Int.cast_one, one_mul, coordinates] using eval_reindex w
theorem eval_indicator (w : Vertex → ℝ) (F : Finset Vertex) :
    evalLinear (indicator F) (coordinates w) = ∑ x ∈ F, w x := by
  calc
    _ = ∑ i : Fin 13, if indexEquiv.symm i ∈ F then w (indexEquiv.symm i) else 0 := by
      unfold evalLinear indicator coordinates
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    _ = ∑ x : Vertex, if x ∈ F then w x else 0 := eval_reindex (fun x : Vertex => if x ∈ F then w x else 0)
    _ = _ := by simp
theorem eval_gap (w : Vertex → ℝ) (F : Finset Vertex) :
    evalLinear (gap F) (coordinates w) = (∑ x, w x) - 2 * (∑ x ∈ F, w x) := by
  rw [← eval_ones, ← eval_indicator]
  simp only [evalLinear, gap, ones, Int.cast_sub, Int.cast_mul, Int.cast_one,
    Int.cast_ofNat, sub_mul, one_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem eval_neighbors (w : Vertex → ℝ) (F : Finset Vertex) (v : Vertex) :
    evalLinear (neighbors F v) (coordinates w) =
    ∑ x ∈ F, if Adj x v then w x else 0 := by
  calc
    _ = ∑ i : Fin 13, if indexEquiv.symm i ∈ F then
          (if Adj (indexEquiv.symm i) v then w (indexEquiv.symm i) else 0) else 0 := by
      unfold evalLinear neighbors coordinates
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hF : indexEquiv.symm i ∈ F <;> by_cases hA : Adj (indexEquiv.symm i) v <;>
        simp [hF, hA]
    _ = ∑ x : Vertex, if x ∈ F then (if Adj x v then w x else 0) else 0 :=
      eval_reindex (fun x : Vertex => if x ∈ F then (if Adj x v then w x else 0) else 0)
    _ = _ := by simp
theorem eval_edges (w : Vertex → ℝ) (F : Finset Vertex) :
    eval (edges F) (coordinates w) =
      ∑ x ∈ F, ∑ y ∈ F, if Adj x y then w x * w y else 0 := by
  let f : Vertex → Vertex → ℝ := fun x y =>
    if x ∈ F then (if y ∈ F then (if Adj x y then w x * w y else 0) else 0) else 0
  calc
    _ = ∑ i : Fin 13, ∑ j : Fin 13, f (indexEquiv.symm i) (indexEquiv.symm j) := by
      unfold eval edges coordinates
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : indexEquiv.symm i ∈ F <;> by_cases hj : indexEquiv.symm j ∈ F <;>
        by_cases ha : Adj (indexEquiv.symm i) (indexEquiv.symm j) <;> simp [f, hi, hj, ha]
    _ = ∑ i : Fin 13, ∑ y : Vertex, f (indexEquiv.symm i) y :=
      Finset.sum_congr rfl fun i _ => eval_reindex (f (indexEquiv.symm i))
    _ = ∑ x : Vertex, ∑ y : Vertex, f x y := eval_reindex (fun x : Vertex => ∑ y : Vertex, f x y)
    _ = _ := by
      calc
        _ = ∑ x : Vertex, if x ∈ F then
              (∑ y ∈ F, if Adj x y then w x * w y else 0) else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ F <;> simp [f, hx]
        _ = _ := by simp
theorem eval_endpoint (w : Vertex → ℝ) (F : Finset Vertex) (v : Vertex) :
    eval (endpoint F v) (coordinates w) = endpointMargin w F v := by
  rw [endpoint, eval_sub, eval_outer, eval_scale, eval_add, eval_edges, eval_outer,
    eval_ones, eval_gap, eval_neighbors]
  unfold endpointMargin
  push_cast
  ring
end W113Vega13.GraphMatrixBridge

namespace W113Vega13.CanonicalForms
open scoped BigOperators
open QuadraticCertificate
def subtract (a b : Linear 13) : Linear 13 := fun i => a i - b i
def times (d : ℤ) (a : Linear 13) : Linear 13 := fun i => d * a i
theorem eval_subtract (a b : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (subtract a b) x = evalLinear a x - evalLinear b x := by
  simp only [evalLinear, subtract, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
theorem eval_times (d : ℤ) (a : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (times d a) x = (d : ℝ) * evalLinear a x := by
  simp only [evalLinear, times, Int.cast_mul, mul_assoc, Finset.mul_sum]
def massAt (u : Vertex) : Linear 13 := GraphMatrixBridge.indicator {u}
theorem eval_massAt (w : Vertex → ℝ) (u : Vertex) :
    evalLinear (massAt u) (GraphMatrixBridge.coordinates w) = w u := by
  simpa only [massAt, Finset.sum_singleton] using GraphMatrixBridge.eval_indicator w {u}
def pentagon : Finset Vertex := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
theorem pentagon_sum (w : Vertex → ℝ) :
    (∑ z ∈ pentagon, w z) = ∑ i : Fin 5, w (p i) := by
  simp only [pentagon, Finset.sum_map, Function.Embedding.coeFn_mk, p]
def coordinate (i : Fin 13) : Constraint 13 :=
  ⟨massAt (GraphMatrixBridge.indexEquiv.symm i), decide (i = 4)⟩
def independence (k : Fin 21) : Constraint 13 :=
  ⟨subtract (times 2 GraphMatrixBridge.ones) (times 5 (GraphMatrixBridge.indicator (independentSet k))), true⟩
def symmetry (a b : Fin 8) : Constraint 13 := ⟨subtract (massAt (t a)) (massAt (t b)), false⟩
def pentagonLight : Constraint 13 :=
  ⟨subtract GraphMatrixBridge.ones (times 2 (GraphMatrixBridge.indicator pentagon)), false⟩
def semantic (k : Fin 38) : Constraint 13 :=
  if h : k.val < 13 then coordinate ⟨k.val, h⟩
  else if h' : k.val < 34 then independence ⟨k.val - 13, by omega⟩
  else match k.val with
    | 34 => symmetry 0 1
    | 35 => symmetry 0 3
    | 36 => symmetry 3 4
    | _ => pentagonLight
theorem coordinate_holds (w : Vertex → ℝ) (hw : Admissible w) (i : Fin 13) :
    Holds (coordinate i) (GraphMatrixBridge.coordinates w) := by
  by_cases hi : i = 4
  · subst i
    have hv : GraphMatrixBridge.indexEquiv.symm (4 : Fin 13) = p 4 := by decide
    simpa only [Holds, coordinate, decide_true, if_true, eval_massAt, hv] using hw.p4_pos
  · simpa only [Holds, coordinate, decide_eq_false hi, Bool.false_eq_true, if_false,
      eval_massAt] using hw.nonneg (GraphMatrixBridge.indexEquiv.symm i)
theorem independence_holds (w : Vertex → ℝ) (hw : Admissible w) (k : Fin 21) :
    Holds (independence k) (GraphMatrixBridge.coordinates w) := by
  simpa only [Holds, independence, if_true, eval_subtract, eval_times, Int.cast_ofNat,
    GraphMatrixBridge.eval_ones, GraphMatrixBridge.eval_indicator] using
    independent_form_pos w hw.mass hw.independent k
theorem symmetry_holds (w : Vertex → ℝ) (a b : Fin 8) (hab : w (t b) ≤ w (t a)) :
    Holds (symmetry a b) (GraphMatrixBridge.coordinates w) := by
  simpa only [Holds, symmetry, Bool.false_eq_true, if_false, eval_subtract, eval_massAt] using
    (sub_nonneg.mpr hab)
theorem pentagonLight_holds (w : Vertex → ℝ) (hw : Admissible w) :
    Holds pentagonLight (GraphMatrixBridge.coordinates w) := by
  simpa only [Holds, pentagonLight, Bool.false_eq_true, if_false, eval_subtract, eval_times, Int.cast_ofNat,
    GraphMatrixBridge.eval_indicator, GraphMatrixBridge.eval_ones, pentagon_sum] using
    pentagon_light_nonneg w hw.mass hw.pentagon
theorem semantic_holds (w : Vertex → ℝ) (hw : Admissible w) (k : Fin 38) :
    Holds (semantic k) (GraphMatrixBridge.coordinates w) := by
  unfold semantic
  split_ifs with h h'
  · exact coordinate_holds w hw _
  · exact independence_holds w hw _
  · have ht : k.val = 34 ∨ k.val = 35 ∨ k.val = 36 ∨ k.val = 37 := by omega
    rcases ht with ha | hb | hc | hd
    · simpa only [ha] using symmetry_holds w 0 1 hw.sym10
    · simpa only [hb] using symmetry_holds w 0 3 hw.sym30
    · simpa only [hc] using symmetry_holds w 3 4 hw.sym43
    · simpa only [hd] using pentagonLight_holds w hw
def literalForms : Fin 38 → Linear 13 :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![2, 2, -3, -3, 2, -3, 2, 2, -3, 2, 2, 2, 2],
    ![2, 2, 2, -3, -3, -3, 2, 2, -3, 2, 2, 2, 2],
    ![-3, -3, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2, 2],
    ![-3, 2, 2, 2, -3, 2, -3, 2, 2, -3, 2, 2, 2],
    ![-3, -3, 2, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2],
    ![2, -3, -3, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2],
    ![2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3, 2, 2],
    ![-3, 2, 2, 2, -3, 2, -3, 2, 2, 2, 2, -3, 2],
    ![2, 2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3, 2],
    ![2, 2, 2, 2, -3, 2, -3, 2, -3, 2, 2, -3, 2],
    ![2, -3, -3, 2, 2, 2, 2, 2, 2, 2, -3, -3, 2],
    ![-3, -3, 2, 2, 2, 2, -3, 2, 2, 2, -3, -3, 2],
    ![2, 2, -3, -3, 2, 2, 2, 2, -3, 2, -3, -3, 2],
    ![2, 2, 2, 2, 2, 2, -3, 2, -3, 2, -3, -3, 2],
    ![2, 2, 2, -3, -3, -3, 2, 2, 2, 2, 2, 2, -3],
    ![2, -3, -3, 2, 2, 2, 2, -3, 2, 2, 2, 2, -3],
    ![2, 2, -3, -3, 2, -3, 2, -3, 2, 2, 2, 2, -3],
    ![-3, 2, 2, 2, -3, 2, 2, 2, 2, -3, 2, 2, -3],
    ![2, 2, 2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3],
    ![-3, -3, 2, 2, 2, 2, 2, -3, 2, -3, 2, 2, -3],
    ![2, 2, 2, 2, 2, -3, 2, -3, 2, -3, 2, 2, -3],
    ![0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
    ![-1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1]]
def strictFlag (k : Fin 38) : Bool := decide (k = 4 ∨ (13 ≤ k.val ∧ k.val < 34))
def raw (k : Fin 38) : Constraint 13 := ⟨literalForms k, strictFlag k⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem literal_coefficients (k : Fin 38) (i : Fin 13) :
    (raw k).form i = (semantic k).form i := by
  revert k i
  decide +kernel
theorem literal_strictness (k : Fin 38) : (raw k).strict = (semantic k).strict := by
  revert k
  decide +kernel
theorem raw_holds (w : Vertex → ℝ) (hw : Admissible w) (k : Fin 38) :
    Holds (raw k) (GraphMatrixBridge.coordinates w) := by
  unfold Holds
  rw [literal_strictness, show (raw k).form = (semantic k).form from funext (literal_coefficients k)]
  exact semantic_holds w hw k
def baseContext : Context 13 := (List.finRange 38).map raw
theorem base_valid (w : Vertex → ℝ) (hw : Admissible w) :
    Valid baseContext (GraphMatrixBridge.coordinates w) := by
  intro c hc
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
  exact raw_holds w hw k
end W113Vega13.CanonicalForms

namespace W113Vega13
open scoped BigOperators
def crownI (k : Fin 5) : Finset Vertex :=
  match k.val with
  | 0 => {p 0, p 1}
  | 1 => {p 1, p 2}
  | 2 => {p 2, p 3}
  | 3 => {p 3, p 4}
  | _ => {p 4, p 0}
def crownA (k : Fin 5) : Finset Vertex :=
  match k.val with
  | 0 => {t 2, t 4, t 7}
  | 1 => {t 2, t 7}
  | 2 => {t 0, t 2, t 7}
  | 3 => {t 0, t 7}
  | _ => {t 4, t 7}
def crownB (k : Fin 5) : Finset Vertex :=
  match k.val with
  | 0 => {t 1, t 5, t 6}
  | 1 => {t 5, t 6}
  | 2 => {t 3, t 5, t 6}
  | 3 => {t 3, t 6}
  | _ => {t 1, t 6}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem crown_properties (k : Fin 5) :
    Disjoint (crownI k) (crownA k) ∧
    Disjoint (crownI k) (crownB k) ∧
    Disjoint (crownA k) (crownB k) ∧
    (∀ x ∈ crownI k, ∀ y ∈ crownI k ∪ crownA k ∪ crownB k, ¬ Adj x y) ∧
    (∀ x ∈ crownA k, ∀ y ∈ crownA k, ¬ Adj x y) ∧
    (∀ x ∈ crownB k, ∀ y ∈ crownB k, ¬ Adj x y) := by
  have sep : ∀ (j : Fin 5) (x : Vertex),
      ¬ (x ∈ crownI j ∧ x ∈ crownA j) ∧
      ¬ (x ∈ crownI j ∧ x ∈ crownB j) ∧
      ¬ (x ∈ crownA j ∧ x ∈ crownB j) := by decide +kernel
  have edge : ∀ (j : Fin 5) (x y : Vertex),
      ¬ (x ∈ crownI j ∧ y ∈ crownI j ∪ crownA j ∪ crownB j ∧ Adj x y) ∧
      ¬ (x ∈ crownA j ∧ y ∈ crownA j ∧ Adj x y) ∧
      ¬ (x ∈ crownB j ∧ y ∈ crownB j ∧ Adj x y) := by decide +kernel
  refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_,
    Finset.disjoint_left.mpr ?_, ?_, ?_, ?_⟩
  · intro x hx hy
    exact (sep k x).1 ⟨hx, hy⟩
  · intro x hx hy
    exact (sep k x).2.1 ⟨hx, hy⟩
  · intro x hx hy
    exact (sep k x).2.2 ⟨hx, hy⟩
  · intro x hx y hy ha
    exact (edge k x y).1 ⟨hx, hy, ha⟩
  · intro x hx y hy ha
    exact (edge k x y).2.1 ⟨hx, hy, ha⟩
  · intro x hx y hy ha
    exact (edge k x y).2.2 ⟨hx, hy, ha⟩
theorem crown_core_mass_lt (k : Fin 5) (w : Vertex → ℝ) (ha : Admissible w) :
    (∑ x ∈ crownI k, w x) < 2 / 5 := by
  apply ha.independent
  intro x hx y hy
  exact (crown_properties k).2.2.2.1 x hx y
    (by simp only [Finset.mem_union]; exact Or.inl (Or.inl hy))
theorem sparse_half_from_crown_mass (k : Fin 5) (w : Vertex → ℝ) (ha : Admissible w)
    (hcover : 1 / 2 ≤ (∑ x ∈ crownI k, w x) +
      (∑ x ∈ crownA k, w x) + (∑ x ∈ crownB k, w x))
    (hlarge : 109 / 500 ≤ ∑ x ∈ crownI k, w x) : SparseHalf w := by
  obtain ⟨hIA, hIB, hAB, hI, hA, hB⟩ := crown_properties k
  have hcore : (∑ x ∈ crownI k, w x) ≤ 1 / 2 := by
    have hi := crown_core_mass_lt k w ha
    linarith
  apply scaled_crown_sparse_half Adj adj_symm w ha.nonneg (crownI k) (crownA k)
    (crownB k) hIA hIB hAB hI hA hB hcore hcover
  nlinarith [mul_nonneg (show 0 ≤ (∑ x ∈ crownI k, w x) - 109 / 500 by linarith)
    (show 0 ≤ 1 / 2 - ∑ x ∈ crownI k, w x by linarith)]
end W113Vega13

namespace W113Vega13.ThresholdPartition
def Cell {I : Type*} (L T : ℝ) (u v : I → ℝ) (b : I → Bool) : Prop :=
  ∀ i, if b i then L ≤ u i ∧ v i ≤ T else u i ≤ L
theorem cover {I : Type*} (L T : ℝ) (u v : I → ℝ) (P : Prop)
    (positive : ∀ i, L ≤ u i → T ≤ v i → P)
    (residual : ∀ b : I → Bool, Cell L T u v b → P) : P := by
  classical
  by_cases h : ∃ i, L ≤ u i ∧ T ≤ v i
  · obtain ⟨i, hi, hj⟩ := h
    exact positive i hi hj
  · let b : I → Bool := fun i => decide (L ≤ u i)
    apply residual b
    intro i
    by_cases hi : L ≤ u i
    · simp only [b, decide_eq_true hi, if_true]
      exact ⟨hi, le_of_lt (lt_of_not_ge (fun hj => h ⟨i, hi, hj⟩))⟩
    · simp only [b, decide_eq_false hi, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hi)
theorem forget {I : Type*} {L T : ℝ} {u v : I → ℝ} {b : I → Bool}
    (h : Cell L T u v b) (i : I) : if b i then v i ≤ T else u i ≤ L := by
  have hi := h i
  cases hb : b i <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at hi ⊢
  · exact hi
  · exact hi.2
end W113Vega13.ThresholdPartition

namespace W113Vega13
open scoped BigOperators
def cellTemplate (i : Fin 5) : Fin 5 :=
  match i.val with
  | 0 => 0
  | 1 => 4
  | 2 => 1
  | 3 => 2
  | _ => 3
noncomputable def pairMass (w : Vertex → ℝ) (i : Fin 5) : ℝ :=
  ∑ x ∈ crownI (cellTemplate i), w x
noncomputable def availableMass (w : Vertex → ℝ) (i : Fin 5) : ℝ :=
  pairMass w i + (∑ x ∈ crownA (cellTemplate i), w x) +
    (∑ x ∈ crownB (cellTemplate i), w x)
def InComplementCell (bits : Fin 5 → Bool) (w : Vertex → ℝ) : Prop :=
  ∀ i, if bits i then availableMass w i ≤ 1 / 2 else pairMass w i ≤ 11 / 50
theorem h1_of_all_complement_cells
    (solve : ∀ (bits : Fin 5 → Bool) (w : Vertex → ℝ),
      Admissible w → InComplementCell bits w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  apply h1_of_sparse_half
  intro w hw
  classical
  by_cases hg : ∃ i : Fin 5, 11 / 50 ≤ pairMass w i ∧ 1 / 2 ≤ availableMass w i
  · obtain ⟨i, hl, hc⟩ := hg
    apply sparse_half_from_crown_mass (cellTemplate i) w hw hc
    change 109 / 500 ≤ pairMass w i
    linarith only [hl]
  · let bits : Fin 5 → Bool := fun i => decide (11 / 50 ≤ pairMass w i)
    apply solve bits w hw
    intro i
    by_cases hl : 11 / 50 ≤ pairMass w i
    · simp only [bits, decide_eq_true hl, if_true]
      exact le_of_lt (lt_of_not_ge fun hc => hg ⟨i, hl, hc⟩)
    · simp only [bits, decide_eq_false hl, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hl)
end W113Vega13
namespace W113Vega13
abbrev InStrongCell (bs : Fin 5 → Bool) (w : Vertex → ℝ) :=
  ThresholdPartition.Cell (11/50) (1/2) (pairMass w) (availableMass w) bs
theorem strongCell_broad {bs : Fin 5 → Bool} {w : Vertex → ℝ}
    (h : InStrongCell bs w) : InComplementCell bs w := ThresholdPartition.forget h
theorem h1_of_all_strong_cells
    (solve : ∀ (bs : Fin 5 → Bool) (w : Vertex → ℝ),
      Admissible w → InStrongCell bs w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  apply h1_of_sparse_half
  intro w hw
  apply ThresholdPartition.cover (11/50) (1/2) (pairMass w) (availableMass w) (SparseHalf w)
  · intro i hl hc
    apply sparse_half_from_crown_mass (cellTemplate i) w hw hc
    change 109/500 ≤ pairMass w i
    linarith only [hl]
  · exact fun bs h => solve bs w hw h
end W113Vega13
namespace W113Vega13.OuterForms
open scoped BigOperators
open QuadraticCertificate GraphMatrixBridge
def plus (L M : Linear 13) : Linear 13 := fun z => L z + M z
def scaledDiff (a b : ℤ) (L M : Linear 13) : Linear 13 := fun z => a * L z - b * M z
theorem eval_plus (L M : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (plus L M) x = evalLinear L x + evalLinear M x := by
  simp only [evalLinear, plus, Int.cast_add, add_mul, Finset.sum_add_distrib]
theorem eval_scaledDiff (a b : ℤ) (L M : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (scaledDiff a b L M) x = (a : ℝ) * evalLinear L x - (b : ℝ) * evalLinear M x := by
  simp only [evalLinear, scaledDiff, Int.cast_sub, Int.cast_mul, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
def pair (i : Fin 5) := indicator (crownI (cellTemplate i))
def available (i : Fin 5) :=
  plus (plus (pair i) (indicator (crownA (cellTemplate i)))) (indicator (crownB (cellTemplate i)))
theorem pair_value (i : Fin 5) (w : Vertex → ℝ) :
    evalLinear (pair i) (coordinates w) = pairMass w i := eval_indicator w _
theorem available_value (i : Fin 5) (w : Vertex → ℝ) :
    evalLinear (available i) (coordinates w) = availableMass w i := by
  simp only [available, eval_plus, pair_value, eval_indicator, availableMass]
def bits (cell : ℕ) (i : Fin 5) : Bool := cell.testBit (4 - i.val)
def region (b : Bool) (i : Fin 5) : Linear 13 :=
  if b then scaledDiff 1 2 ones (available i) else scaledDiff 11 50 ones (pair i)
theorem region_value_nonneg (w : Vertex → ℝ) (hw : Admissible w) (sel : Fin 5 → Bool)
    (hh : InComplementCell sel w) (i : Fin 5) :
    0 ≤ evalLinear (region (sel i) i) (coordinates w) := by
  have hi := hh i
  cases hb : sel i with
  | false =>
    simp only [hb, Bool.false_eq_true, if_false] at hi
    simp only [region, Bool.false_eq_true, if_false, eval_scaledDiff, eval_ones, hw.mass,
      pair_value, Int.cast_ofNat, mul_one]
    linarith only [hi]
  | true =>
    simp only [hb, if_true] at hi
    simp only [region, if_true, eval_scaledDiff, eval_ones, hw.mass, available_value,
      Int.cast_one, Int.cast_ofNat, mul_one]
    linarith only [hi]
end W113Vega13.OuterForms
namespace W113Vega13.OuterForms
open GraphMatrixBridge QuadraticCertificate
def lowerThreshold (i : Fin 5) := scaledDiff 50 11 (pair i) ones
theorem threshold_value (w : Vertex → ℝ) (hw : Admissible w) (sel : Fin 5 → Bool)
    (hh : InStrongCell sel w) (i : Fin 5) (hi : sel i = true) :
    0 ≤ evalLinear (lowerThreshold i) (coordinates w) := by
  have hu := hh i
  simp only [hi, if_true] at hu
  simp only [lowerThreshold, eval_scaledDiff, pair_value, eval_ones, hw.mass,
    Int.cast_ofNat, mul_one]
  linarith only [hu.1]
end W113Vega13.OuterForms

namespace W113Vega13.AffineWireTree
open scoped BigOperators
open QuadraticCertificate AffineClosure
abbrev Bytes := List ℕ
abbrev Handler := Context 13 → Bytes → Option Bytes
def Solves {n : ℕ} (ctx : Context n) (goal : (Fin n → ℝ) → Prop) : Prop :=
  ∀ x, (∀ i, 0 ≤ x i) → (∑ i, x i) = 1 → Valid ctx x → goal x
theorem combine {n : ℕ} (ctx : Context n) (l : Linear n) (goal : (Fin n → ℝ) → Prop)
    (yes : Solves (positive ctx l) goal) (no : Solves (negative ctx l) goal) : Solves ctx goal := by
  intro x hx hs hc
  rcases wireSplit ctx l x hc with hy | hn
  · exact yes x hx hs hy
  · exact no x hx hs hn
inductive Head (ctx : Context 13) where
  | split (l : Linear 13)
  | leaf
  | closed (kind : Kind) (c : AffineCapacity.Implication (withTotal ctx).length)
def readHead (ctx : Context 13) : AffineCodec.Reader (Head ctx) := do
  match ← AffineCodec.readU with
  | 0 => return .split (← AffineCodec.readVector)
  | 1 => return .leaf
  | 2 =>
      let (kind, c) ← readClosure ctx
      return .closed kind c
  | _ => AffineCodec.reject
def walk (leaf : Handler) : ℕ → Context 13 → Bytes → Option Bytes
  | 0, _, _ => none
  | depth + 1, ctx, bytes =>
      match readHead ctx bytes with
      | none => none
      | some (.leaf, rest) => leaf ctx rest
      | some (.closed kind c, rest) => if AffineClosure.check ctx kind c then some rest else none
      | some (.split l, rest) =>
          (walk leaf depth (positive ctx l) rest).bind (walk leaf depth (negative ctx l))
theorem walk_sound (leaf : Handler) (goal : (Fin 13 → ℝ) → Prop)
    (leafSound : ∀ ctx bytes rest, leaf ctx bytes = some rest → Solves ctx goal) :
    ∀ depth ctx bytes rest, walk leaf depth ctx bytes = some rest → Solves ctx goal := by
  intro depth
  induction depth with
  | zero =>
    intro ctx bytes rest hrun
    change none = some rest at hrun
    cases hrun
  | succ depth ih =>
    intro ctx bytes rest hrun
    cases hh : readHead ctx bytes with
    | none => simp [walk, hh] at hrun
    | some result =>
      obtain ⟨head, input⟩ := result
      cases head with
      | leaf => exact leafSound ctx input rest (by simpa only [walk, hh] using hrun)
      | closed kind c =>
        by_cases hc : AffineClosure.check ctx kind c = true
        · intro x hx hs hctx
          exact False.elim (AffineClosure.checkClosure_sound ctx kind c x hx hs hctx hc)
        · simp only [walk, hh, if_neg hc] at hrun
          cases hrun
      | split l =>
        cases hy : walk leaf depth (positive ctx l) input with
        | none => simp [walk, hh, hy] at hrun
        | some middle =>
          have hn : walk leaf depth (negative ctx l) middle = some rest := by
            simpa only [walk, hh, hy, Option.bind_some] using hrun
          exact combine ctx l goal (ih _ _ _ hy) (ih _ _ _ hn)
def checkBody (leaf : Handler) (depth : ℕ) (ctx : Context 13) (bytes : Bytes) : Bool :=
  decide (walk leaf depth ctx bytes = some [])
theorem checkBody_sound (leaf : Handler) (goal : (Fin 13 → ℝ) → Prop)
    (leafSound : ∀ ctx bytes rest, leaf ctx bytes = some rest → Solves ctx goal)
    (depth : ℕ) (ctx : Context 13) (bytes : Bytes) (h : checkBody leaf depth ctx bytes = true) :
    Solves ctx goal := walk_sound leaf goal leafSound depth ctx bytes [] (of_decide_eq_true h)
inductive Version where
  | v1
  | v2
def versionByte : Version → ℕ
  | .v1 => 49
  | .v2 => 50
def bodyFor (v : Version) (cell : Fin 32) : Bytes → Option Bytes
  | 79 :: 77 :: 65 :: 97 :: 102 :: ver :: xs =>
      if ver = versionByte v then do
        let (c, bytes) ← AffineCodec.readU xs
        if c = cell.val then some bytes else none
      else none
  | _ => none
def checkPacket (leaf : Handler) (v : Version) (cell : Fin 32)
    (depth : ℕ) (ctx : Context 13) (bytes : Bytes) : Bool :=
  match bodyFor v cell bytes with
  | none => false
  | some body => checkBody leaf depth ctx body
theorem checkPacket_sound (leaf : Handler) (goal : (Fin 13 → ℝ) → Prop)
    (leafSound : ∀ ctx bytes rest, leaf ctx bytes = some rest → Solves ctx goal)
    (v : Version) (cell : Fin 32) (depth : ℕ) (ctx : Context 13) (bytes : Bytes)
    (h : checkPacket leaf v cell depth ctx bytes = true) : Solves ctx goal := by
  cases hh : bodyFor v cell bytes with
  | none => simp [checkPacket, hh] at h
  | some body =>
    exact checkBody_sound leaf goal leafSound depth ctx body (by simpa only [checkPacket, hh] using h)
def fixtureLeaf : Handler := fun _ bytes =>
  match bytes with
  | 7 :: rest => some rest
  | _ => none
def fixturePacket : Bytes := [79,77,65,97,102,49,17,0,1,2,1,7,1,7]
example : checkPacket fixtureLeaf .v1 17 2 [] fixturePacket = true := by decide
example : checkPacket fixtureLeaf .v1 17 1 [] fixturePacket = false := by decide
example : checkPacket fixtureLeaf .v2 17 2 [] fixturePacket = false := by decide
example : checkPacket fixtureLeaf .v1 18 2 [] fixturePacket = false := by decide
example : checkPacket fixtureLeaf .v1 17 2 [] (fixturePacket ++ [0]) = false := by decide
example : checkBody fixtureLeaf 2 [] [0,1,2,1,7] = false := by decide
example : checkBody fixtureLeaf 2 [] [3] = false := by decide
end W113Vega13.AffineWireTree

namespace W113Vega13.CanonicalCaseTable
open scoped BigOperators
open QuadraticCertificate
set_option maxRecDepth 100000 in
theorem base_agrees : ∀ i j, FlatCases.base i j = CanonicalForms.literalForms i j := by decide +kernel
theorem strict_agrees : ∀ i, FlatCases.strict i = CanonicalForms.strictFlag i := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2400000 in
theorem region_agrees : ∀ b i j, FlatCases.region b i j = OuterForms.region b i j := by decide +kernel
set_option maxRecDepth 100000 in
theorem lower_agrees : ∀ i j, negLinear (FlatCases.low i) j = OuterForms.lowerThreshold i j := by decide +kernel
theorem valid (cell : ℕ) (strong : Bool) (w : Vertex → ℝ) (hw : Admissible w)
    (hc : InStrongCell (OuterForms.bits cell) w) :
    Valid (FlatCases.roots cell strong) (FlatVega.weights w) := by
  intro c hc0
  rw [FlatCases.roots, List.mem_append] at hc0
  rcases hc0 with hbase | hextra
  · rcases List.mem_append.mp hbase with hb | hr
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      have hrow : (⟨FlatCases.base i, FlatCases.strict i⟩ : Constraint 13) = CanonicalForms.raw i := by
        change Constraint.mk (FlatCases.base i) (FlatCases.strict i) =
          Constraint.mk (CanonicalForms.literalForms i) (CanonicalForms.strictFlag i)
        rw [strict_agrees i, show FlatCases.base i = CanonicalForms.literalForms i
          from funext (base_agrees i)]
      change Holds (⟨FlatCases.base i, FlatCases.strict i⟩ : Constraint 13) (FlatVega.weights w)
      rw [hrow]
      exact CanonicalForms.raw_holds w hw i
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
      change 0 ≤ evalLinear (FlatCases.region (FlatCases.bit cell i) i) _
      rw [show FlatCases.region (FlatCases.bit cell i) i = OuterForms.region (OuterForms.bits cell i) i
        from funext (region_agrees _ i)]
      exact OuterForms.region_value_nonneg w hw _ (strongCell_broad hc) i
  · cases strong with
    | false => simp at hextra
    | true =>
      simp only [if_true] at hextra
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hextra
      change 0 ≤ evalLinear (negLinear (FlatCases.low i)) _
      rw [show negLinear (FlatCases.low i) = OuterForms.lowerThreshold i from funext (lower_agrees i)]
      exact OuterForms.threshold_value w hw _ hc i (List.mem_filter.mp hi).2
theorem transfer (cell : ℕ) (strong : Bool)
    (cert : AffineWireTree.Solves (FlatCases.roots cell strong) FlatCases.goal)
    (w : Vertex → ℝ) (hw : Admissible w) (hc : InStrongCell (OuterForms.bits cell) w) : SparseHalf w := by
  apply FlatVega.sparse_half_of_flat
  exact cert (FlatVega.weights w) (fun i => hw.nonneg _) (FlatVega.weights_mass w hw)
    (valid cell strong w hw hc)
noncomputable def chosen (w : Vertex → ℝ) (i : Fin 5) : Bool :=
  decide (11 / 50 ≤ pairMass w i)
theorem chosen_case (w : Vertex → ℝ) (hw : Admissible w)
    (use : InStrongCell (chosen w) w → SparseHalf w) : SparseHalf w := by
  by_cases h : ∃ i, 11 / 50 ≤ pairMass w i ∧ 1 / 2 ≤ availableMass w i
  · obtain ⟨i, hp, ha⟩ := h
    apply sparse_half_from_crown_mass (cellTemplate i) w hw ha
    change 109 / 500 ≤ pairMass w i
    linarith only [hp]
  · apply use
    intro i
    by_cases hi : 11 / 50 ≤ pairMass w i
    · simp only [chosen, decide_eq_true hi, if_true]
      exact ⟨hi, le_of_lt (lt_of_not_ge (fun ha => h ⟨i, hi, ha⟩))⟩
    · simp only [chosen, decide_eq_false hi, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hi)
end W113Vega13.CanonicalCaseTable

namespace W113Vega13.StrongContext
open QuadraticCertificate GraphMatrixBridge OuterForms
def flags (cell : ℕ) : List (Fin 5) :=
  (List.finRange 5).filter (OuterForms.bits cell)
def rows (cell : ℕ) : List (Linear 13) :=
  ((List.finRange 38).map CanonicalForms.literalForms ++
    (List.finRange 5).map (fun i => region (OuterForms.bits cell i) i)) ++
    (flags cell).map lowerThreshold
def form (cell : ℕ) (k : Fin (rows cell).length) := (rows cell).get k
theorem valid (cell : ℕ) (w : Vertex → ℝ) (hw : Admissible w)
    (h : InStrongCell (OuterForms.bits cell) w) (k : Fin (rows cell).length) :
    0 ≤ evalLinear (form cell k) (coordinates w) := by
  have hm : form cell k ∈ rows cell := List.get_mem _ _
  rw [rows, List.mem_append, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨j, _, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact (CanonicalForms.raw_holds w hw j).nonneg
  · obtain ⟨i, _, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact region_value_nonneg w hw (OuterForms.bits cell) (strongCell_broad h) i
  · obtain ⟨i, hi, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact threshold_value w hw (OuterForms.bits cell) h i (List.mem_filter.mp hi).2
end W113Vega13.StrongContext

namespace W113Vega13.PolicyRadix
open AffineCodec QuadraticCertificate
def bytes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, v => (v % 256) :: bytes k (v / 256)
def invalid (m : ℕ) : Policy m :=
  ⟨0, 0, fun _ _ => 0, fun _ => ⟨0, []⟩, fun _ => ⟨0, []⟩⟩
def policy {m : ℕ} (forms : Fin m → Linear 13) (len val : ℕ) : Policy m :=
  match readPolicy forms (bytes len val) with
  | some (p, []) => p
  | _ => invalid m
end W113Vega13.PolicyRadix

namespace W113Vega13.AffineEnergy
open scoped BigOperators
open W113Vega13.QuadraticCertificate
open W113Vega13.AffineSelectors
def sumMatrices {K : Type*} {n : ℕ} (s : Finset K) (f : K → Quadratic n) : Quadratic n :=
  fun i j => ∑ k ∈ s, f k i j
theorem eval_sumMatrices {K : Type*} {n : ℕ} (s : Finset K) (f : K → Quadratic n)
    (x : Fin n → ℝ) : eval (sumMatrices s f) x = ∑ k ∈ s, eval (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sumMatrices, Finset.sum_empty, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero]
  | @insert k s hk ih =>
    have hi : sumMatrices (insert k s) f = add (f k) (sumMatrices s f) := by
      funext i j
      simp only [sumMatrices, add, Finset.sum_insert hk]
    rw [hi, eval_add, ih, Finset.sum_insert hk]
def pullback {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (A : Quadratic n) :
    Quadratic n :=
  sumMatrices Finset.univ (fun i => sumMatrices Finset.univ (fun j =>
    if R i j then outer (A i) (A j) else (fun _ _ => 0)))
theorem eval_pullback {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (A : Quadratic n) (x : Fin n → ℝ) : eval (pullback R A) x = energy R (line A x) := by
  unfold pullback energy
  rw [eval_sumMatrices]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_sumMatrices]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, eval_outer, line, evalLinear]
  · simp only [if_neg h, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero]
def margin {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (D : ℕ)
    (A : Quadratic n) : Quadratic n :=
  sub (scale (D^2) (outer (fun _ => 1) (fun _ => 1))) (scale 25 (pullback R A))
theorem eval_margin {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (D : ℕ) (A : Quadratic n) (x : Fin n → ℝ) :
    eval (margin R D A) x = (D : ℝ)^2 * (∑ j, x j)^2 - 25 * energy R (line A x) := by
  simp only [margin, eval_sub, eval_scale, eval_outer, evalLinear, Int.cast_one, one_mul,
    Nat.cast_ofNat, eval_pullback, sq, Nat.cast_mul]
theorem half_of_integer_margins {K : Type*} [Fintype K] [Nonempty K] {n : ℕ}
    (R : Fin n → Fin n → Prop) [DecidableRel R] (x : Fin n → ℝ) (hs : (∑ j, x j) = 1)
    (A : K → Quadratic n) (D b : K → ℕ) (hD : ∀ k, 0 < D k) (hb : ∀ k, 0 < b k)
    (hcol : ∀ k j, 2 * (∑ i, A k i j) = (D k : ℤ))
    (hrow : ∀ k i, 0 ≤ line (A k) x i ∧ line (A k) x i ≤ (D k : ℝ) * x i)
    (hcert : 0 ≤ ∑ k, (b k : ℝ) * eval (margin R (D k) (A k)) x) :
    ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  apply half_of_mixture R x hs A (fun k => (D k : ℤ)) (fun k => (b k : ℝ) * (D k : ℝ)^2)
  · intro k
    exact_mod_cast hD k
  · intro k
    exact mul_pos (Nat.cast_pos.mpr (hb k)) (sq_pos_of_pos (Nat.cast_pos.mpr (hD k)))
  · exact hcol
  · simpa only [Int.cast_natCast] using hrow
  · convert hcert using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_margin, Int.cast_natCast]
    have hd : (D k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hD k))
    field_simp [hd]
end W113Vega13.AffineEnergy

namespace W113Vega13.AffineCoeffBound
open scoped BigOperators
open QuadraticCertificate AffineEnergy
abbrev Cap (q : Quadratic 13) (b : ℤ) := ∀ i j, |q i j| ≤ b
def linNorm (l : Linear 13) : ℤ := ∑ i, |l i|
def matNorm (A : Quadratic 13) : ℤ := ∑ i, linNorm (A i)
theorem norm_nonneg (l : Linear 13) : 0 ≤ linNorm l :=
  Finset.sum_nonneg fun i _ => abs_nonneg (l i)
theorem entry_le (l : Linear 13) (i : Fin 13) : |l i| ≤ linNorm l :=
  Finset.single_le_sum (fun k _ => abs_nonneg (l k)) (Finset.mem_univ i)
theorem cap_outer (l m : Linear 13) : Cap (outer l m) (linNorm l * linNorm m) := by
  intro i j
  rw [outer, abs_mul]
  exact mul_le_mul (entry_le l i) (entry_le m j) (abs_nonneg _) (norm_nonneg l)
theorem cap_add {a b : ℤ} {q r : Quadratic 13} (hq : Cap q a) (hr : Cap r b) :
    Cap (add q r) (a+b) := fun i j => (abs_add_le _ _).trans (add_le_add (hq i j) (hr i j))
theorem cap_sub {a b : ℤ} {q r : Quadratic 13} (hq : Cap q a) (hr : Cap r b) :
    Cap (sub q r) (a+b) := by
  intro i j
  change |q i j - r i j| ≤ a + b
  have h := abs_sub_le (q i j) 0 (r i j)
  simp only [sub_zero, zero_sub, abs_neg] at h
  exact h.trans (add_le_add (hq i j) (hr i j))
theorem cap_scale {b : ℤ} {q : Quadratic 13} (a : ℕ) (hq : Cap q b) :
    Cap (scale a q) ((a : ℤ)*b) := by
  intro i j
  unfold scale
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg a)]
  exact mul_le_mul_of_nonneg_left (hq i j) (Int.natCast_nonneg a)
theorem cap_sum {K : Type*} (s : Finset K) (f : K → Quadratic 13) (b : K → ℤ)
    (h : ∀ k ∈ s, Cap (f k) (b k)) : Cap (sumMatrices s f) (∑ k ∈ s, b k) := by
  intro i j
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => h k hk i j)
theorem cap_pull (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Quadratic 13) :
    Cap (pullback R A) ((matNorm A)^2) := by
  have he : (matNorm A)^2 = ∑ i, ∑ j, linNorm (A i) * linNorm (A j) := by
    simp only [matNorm, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [he]
  apply cap_sum
  intro i _
  apply cap_sum
  intro j _
  by_cases h : R i j
  · simp only [if_pos h]
    exact cap_outer _ _
  · simp only [if_neg h]
    intro _ _
    simpa only [abs_zero] using mul_nonneg (norm_nonneg (A i)) (norm_nonneg (A j))
def marginBound (D : ℕ) (A : Quadratic 13) : ℤ := ((D^2 : ℕ) : ℤ) + 25*(matNorm A)^2
theorem cap_margin (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (D : ℕ) (A : Quadratic 13) :
    Cap (margin R D A) (marginBound D A) := by
  have ho : Cap (outer (fun _ => 1) (fun _ => 1)) 1 := by
    intro i j
    change |(1:ℤ)*1| ≤ 1
    decide
  simpa only [margin, marginBound, Nat.cast_ofNat, mul_one] using
    cap_sub (cap_scale (D^2) ho) (cap_scale 25 (cap_pull R A))
theorem cap_combination {K : Type*} (ts : List K) (a : K → ℕ) (q : K → Quadratic 13) (b : K → ℤ)
    (h : ∀ t ∈ ts, Cap (q t) (b t)) :
    Cap (combination (ts.map fun v => (a v,q v))) ((ts.map fun v => (a v : ℤ)*b v).sum) := by
  induction ts with
  | nil => intro i j; simp only [List.map_nil, List.sum_nil, combination, abs_zero, le_refl]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, combination_cons]
    exact cap_add (cap_scale _ (h t List.mem_cons_self)) (ih fun u hu => h u (List.mem_cons_of_mem t hu))
def genBound {m : ℕ} (forms : Fin m → Linear 13) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (B : ℤ) : ℤ :=
  (pt.map (fun t => (t.1:ℤ)*(linNorm (forms t.2.1)*linNorm (forms t.2.2)))).sum +
  (st.map (fun t => (t.1:ℤ)*(linNorm t.2*linNorm t.2))).sum + (d:ℤ)*B
theorem cap_generators {m : ℕ} (forms : Fin m → Linear 13) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (density : Quadratic 13) (B : ℤ) (hd : Cap density B) :
    Cap (generators forms pt st d density) (genBound forms pt st d B) := by
  apply cap_add _ (cap_scale d hd)
  apply cap_add
  · exact cap_combination pt Prod.fst (fun t => outer (forms t.2.1) (forms t.2.2))
      (fun t => linNorm (forms t.2.1) * linNorm (forms t.2.2)) (fun _ _ => cap_outer _ _)
  · exact cap_combination st Prod.fst (fun t => outer t.2 t.2)
      (fun t => linNorm t.2 * linNorm t.2) (fun _ _ => cap_outer _ _)
end W113Vega13.AffineCoeffBound

namespace W113Vega13.SidonPacking
open scoped BigOperators
abbrev Q := QuadraticCertificate.Quadratic 13
abbrev L := QuadraticCertificate.Linear 13
def mark : Fin 13 → ℕ := ![0, 7, 8, 17, 21, 36, 47, 63, 69, 81, 101, 104, 106]
theorem mark_le (i : Fin 13) : mark i ≤ 106 := by revert i; decide
def slot (i j : Fin 13) : Fin 213 :=
  ⟨mark i + mark j, by have hi := mark_le i; have hj := mark_le j; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem marks_sidon : ∀ i j a b : Fin 13,
    mark i + mark j = mark a + mark b → (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  decide +kernel
theorem slot_eq_iff (i j a b : Fin 13) :
    slot i j = slot a b ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  constructor
  · intro h
    exact marks_sidon i j a b (congrArg Fin.val h)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply Fin.ext
      exact Nat.add_comm _ _
def coefficients (q : Q) (k : Fin 213) : ℤ :=
  ∑ i, ∑ j, if k = slot i j then q i j else 0
def linearValue (base : ℤ) (l : L) : ℤ := ∑ i, l i * base ^ mark i
def matrixValue (base : ℤ) (q : Q) : ℤ := ∑ i, ∑ j, q i j * base ^ (mark i + mark j)
theorem pack_single (base : ℤ) {n : ℕ} (k : Fin n) (v : ℤ) :
    PackedRadix.pack base (fun i => if i = k then v else 0) = v * base ^ k.val := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [PackedRadix.pack, Fin.succ_ne_zero, ↓reduceIte,
        PackedRadix.pack_zero, mul_zero, add_zero, Fin.val_zero, pow_zero, mul_one]
    · have hz : (0 : Fin (n + 1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      simp only [PackedRadix.pack, if_neg hz, zero_add, Fin.succ_inj,
        ih, Fin.val_succ, pow_succ]
      ring
theorem pack_sum (base : ℤ) {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → PackedRadix.Coeff n) :
    PackedRadix.pack base (fun i => ∑ a ∈ s, f a i) =
      ∑ a ∈ s, PackedRadix.pack base (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, PackedRadix.pack_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [PackedRadix.pack_add, ih]
theorem pack_coefficients (base : ℤ) (q : Q) :
    PackedRadix.pack base (coefficients q) = matrixValue base q := by
  unfold coefficients matrixValue
  rw [pack_sum]
  simp_rw [pack_sum, pack_single]
  rfl
theorem matrixValue_outer (base : ℤ) (l m : L) :
    matrixValue base (QuadraticCertificate.outer l m) = linearValue base l * linearValue base m := by
  unfold matrixValue linearValue QuadraticCertificate.outer
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring
theorem pack_outer (base : ℤ) (l m : L) :
    PackedRadix.pack base (coefficients (QuadraticCertificate.outer l m)) =
      linearValue base l * linearValue base m := by
  rw [pack_coefficients, matrixValue_outer]
theorem coefficients_slot (q : Q) (i j : Fin 13) :
    coefficients q (slot i j) = if i = j then q i i else q i j + q j i := by
  by_cases hdiag : i = j
  · subst j
    have he (a b : Fin 13) :
        (if slot i i = slot a b then q a b else 0) =
          if a = i then (if b = i then q i i else 0) else 0 := by
      by_cases ha : a = i
      · subst a
        by_cases hb : b = i
        · subst b; simp [slot_eq_iff]
        · simp [slot_eq_iff, hb, Ne.symm hb]
      · by_cases hb : b = i
        · subst b; simp [slot_eq_iff, ha, Ne.symm ha]
        · simp [slot_eq_iff, ha, Ne.symm ha, hb, Ne.symm hb]
    unfold coefficients
    simp_rw [he]
    simp
  · have he (a b : Fin 13) :
        (if slot i j = slot a b then q a b else 0) =
          (if a = i then (if b = j then q i j else 0) else 0) +
          (if a = j then (if b = i then q j i else 0) else 0) := by
      by_cases hai : a = i <;> by_cases haj : a = j <;>
        by_cases hbi : b = i <;> by_cases hbj : b = j <;>
        simp_all [slot_eq_iff, eq_comm]
    unfold coefficients
    simp_rw [he, Finset.sum_add_distrib]
    simp [hdiag]
end W113Vega13.SidonPacking

namespace W113Vega13.AffinePackedValue
open scoped BigOperators
open QuadraticCertificate AffineEnergy SidonPacking
theorem mv_add (base : ℤ) (q r : Q) :
    matrixValue base (add q r) = matrixValue base q + matrixValue base r := by
  simp only [matrixValue, add, add_mul, Finset.sum_add_distrib]
theorem mv_sub (base : ℤ) (q r : Q) :
    matrixValue base (sub q r) = matrixValue base q - matrixValue base r := by
  simp only [matrixValue, sub, sub_mul, Finset.sum_sub_distrib]
theorem mv_scale (base : ℤ) (a : ℕ) (q : Q) :
    matrixValue base (scale a q) = (a : ℤ) * matrixValue base q := by
  simp only [matrixValue, scale, mul_assoc, Finset.mul_sum]
theorem mv_sum {K : Type*} (base : ℤ) (s : Finset K) (f : K → Q) :
    matrixValue base (sumMatrices s f) = ∑ k ∈ s, matrixValue base (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [matrixValue, sumMatrices, Finset.sum_empty, zero_mul, Finset.sum_const_zero]
  | @insert k s hk ih =>
    have he : sumMatrices (insert k s) f = add (f k) (sumMatrices s f) := by
      funext i j
      simp only [sumMatrices, add, Finset.sum_insert hk]
    rw [he, mv_add, ih, Finset.sum_insert hk]
def policyVal (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Q) : ℤ :=
  ∑ i, ∑ j, if R i j then linearValue base (A i) * linearValue base (A j) else 0
theorem mv_pull (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Q) :
    matrixValue base (pullback R A) = policyVal base R A := by
  unfold pullback policyVal
  rw [mv_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mv_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, matrixValue_outer]
  · simp only [if_neg h, matrixValue, zero_mul, Finset.sum_const_zero]
def marginVal (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (D : ℕ) (A : Q) : ℤ :=
  (D : ℤ)^2 * (linearValue base (fun _ => 1))^2 - 25 * policyVal base R A
theorem mv_margin (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (D : ℕ) (A : Q) :
    matrixValue base (margin R D A) = marginVal base R D A := by
  simp only [margin, marginVal, mv_sub, mv_scale, mv_pull, matrixValue_outer, sq,
    Nat.cast_mul, Nat.cast_ofNat]
theorem mv_combination (base : ℤ) (ts : List (ℕ × Q)) :
    matrixValue base (combination ts) = (ts.map (fun t => (t.1 : ℤ) * matrixValue base t.2)).sum := by
  induction ts with
  | nil => simp only [combination, matrixValue, List.map_nil, List.sum_nil, zero_mul, Finset.sum_const_zero]
  | cons t ts ih =>
    rw [combination_cons, mv_add, mv_scale, ih]
    simp only [List.map_cons, List.sum_cons]
def genVal {m : ℕ} (base : ℤ) (forms : Fin m → L) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (densityValue : ℤ) : ℤ :=
  (pt.map (fun t => (t.1 : ℤ) * (linearValue base (forms t.2.1) * linearValue base (forms t.2.2)))).sum +
  (st.map (fun t => (t.1 : ℤ) * (linearValue base t.2 * linearValue base t.2))).sum +
  (d : ℤ) * densityValue
theorem mv_generators {m : ℕ} (base : ℤ) (forms : Fin m → L) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (density : Q) :
    matrixValue base (generators forms pt st d density) =
      genVal base forms pt st d (matrixValue base density) := by
  simp only [generators, products, squares, genVal, mv_add, mv_scale, mv_combination,
    List.map_map, Function.comp_def, matrixValue_outer]
end W113Vega13.AffinePackedValue

namespace W113Vega13.PackedGuardMask
def mask (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ bits + 2 ^ (bits + 1) * mask bits n
theorem guard_lt_base (bits : ℕ) : (2 : ℕ) ^ bits < 2 ^ (bits + 1) := by
  have h : 0 < (2 : ℕ) ^ bits := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega
theorem mask_mod (bits n : ℕ) : mask bits (n + 1) % 2 ^ (bits + 1) = 2 ^ bits := by
  rw [mask, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (guard_lt_base bits)]
theorem mask_div (bits n : ℕ) : mask bits (n + 1) / 2 ^ (bits + 1) = mask bits n := by
  rw [mask, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt (guard_lt_base bits), Nat.zero_add]
theorem mask_implies_guards (bits n value : ℕ)
    (hm : value &&& mask bits n = mask bits n) :
    PackedRadix.checkGuards ((2 : ℕ) ^ (bits + 1) : ℕ) ((2 : ℕ) ^ bits : ℕ)
      n (value : ℤ) = true := by
  induction n generalizing value with
  | zero => rfl
  | succ n ih =>
    have head := congrArg (fun z : ℕ => z % 2 ^ (bits + 1)) hm
    change (value &&& mask bits (n + 1)) % 2 ^ (bits + 1) =
      mask bits (n + 1) % 2 ^ (bits + 1) at head
    rw [Nat.and_mod_two_pow, mask_mod] at head
    have hhead : 2 ^ bits ≤ value % 2 ^ (bits + 1) := by
      rw [← head]
      exact Nat.and_le_left
    have tail := congrArg (fun z : ℕ => z >>> (bits + 1)) hm
    change (value &&& mask bits (n + 1)) >>> (bits + 1) =
      mask bits (n + 1) >>> (bits + 1) at tail
    rw [Nat.shiftRight_and_distrib] at tail
    simp only [Nat.shiftRight_eq_div_pow, mask_div] at tail
    have ht := ih (value / 2 ^ (bits + 1)) tail
    rw [PackedRadix.checkGuards]
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      exact_mod_cast hhead
    · simpa only [Int.natCast_ediv] using ht
def check (bits n : ℕ) (value : ℤ) : Bool :=
  decide (0 ≤ value) && decide (value.toNat &&& mask bits n = mask bits n)
theorem check_sound (bits n : ℕ) (value : ℤ) (hc : check bits n value = true) :
    PackedRadix.checkGuards ((2 : ℕ) ^ (bits + 1) : ℕ) ((2 : ℕ) ^ bits : ℕ) n value = true := by
  obtain ⟨hv', hm'⟩ := Bool.and_eq_true_iff.mp hc
  have hv : 0 ≤ value := of_decide_eq_true hv'
  have hm : value.toNat &&& mask bits n = mask bits n := of_decide_eq_true hm'
  have h := mask_implies_guards bits n value.toNat hm
  rwa [Int.toNat_of_nonneg hv] at h
end W113Vega13.PackedGuardMask

namespace W113Vega13.FastPacked
def guard (bits : ℕ) : ℤ := ((2 : ℕ) ^ bits : ℕ)
def base (bits : ℕ) : ℤ := ((2 : ℕ) ^ (bits + 1) : ℕ)
def check {n : ℕ} (bits : ℕ) (bound : ℤ) (lhs rhs : List (ℕ × PackedRadix.Entry n)) : Bool :=
  decide (0 ≤ bound ∧
    bound * ((PackedRadix.totalWeight lhs : ℤ) + (PackedRadix.totalWeight rhs : ℤ)) < guard bits) &&
    PackedGuardMask.check bits n (PackedRadix.pack (base bits) (fun _ : Fin n => guard bits) +
      PackedRadix.sumPacked (PackedRadix.entriesValue lhs) - PackedRadix.sumPacked (PackedRadix.entriesValue rhs))
theorem implies_digit_check {n : ℕ} (bits : ℕ) (bound : ℤ)
    (lhs rhs : List (ℕ × PackedRadix.Entry n)) (hc : check bits bound lhs rhs = true) :
    PackedRadix.checkPacked (base bits) (guard bits) bound lhs rhs = true := by
  obtain ⟨hb', hm⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb, hmass⟩ := of_decide_eq_true hb'
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true
    refine ⟨hb, hmass, ?_⟩
    simp only [guard, base, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    omega
  · exact PackedGuardMask.check_sound bits n _ hm
def checkMatrix (bits : ℕ) (bound : ℤ)
    (lhs rhs : List (ℕ × PackedMatrix.MatrixEntry)) : Bool :=
  check bits bound (PackedMatrix.asEntries lhs) (PackedMatrix.asEntries rhs)
theorem checkMatrix_sound (bits : ℕ) (bound : ℤ)
    (lhs rhs : List (ℕ × PackedMatrix.MatrixEntry))
    (hl : ∀ t ∈ lhs, PackedRadix.Correct (base bits) bound (PackedMatrix.entry t.2))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct (base bits) bound (PackedMatrix.entry t.2))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : checkMatrix bits bound lhs rhs = true) :
    QuadraticCertificate.eval (QuadraticCertificate.combination (PackedMatrix.asMatrices rhs)) x ≤
      QuadraticCertificate.eval (QuadraticCertificate.combination (PackedMatrix.asMatrices lhs)) x :=
  PackedMatrix.check_sound (base bits) (guard bits) bound lhs rhs hl hr x hx
    (implies_digit_check bits bound (PackedMatrix.asEntries lhs) (PackedMatrix.asEntries rhs) hc)
end W113Vega13.FastPacked

namespace W113Vega13.SidonResidual
open SidonPacking
theorem coefficient_bounds (M : ℤ) (q : Q) (hM : 0 ≤ M)
    (hEntries : ∀ i j, -M ≤ q i j ∧ q i j ≤ M) (k : Fin 213) :
    -(2*M) ≤ coefficients q k ∧ coefficients q k ≤ 2*M := by
  by_cases h : ∃ (i j : Fin 13), k = slot i j
  · obtain ⟨i, j, rfl⟩ := h
    rw [coefficients_slot]
    by_cases hdiag : i = j
    · subst j
      simp only [if_true]
      have hb := hEntries i i
      omega
    · simp only [if_neg hdiag]
      have hb := hEntries i j
      have hb' := hEntries j i
      omega
  · have empty (i j : Fin 13) : k ≠ slot i j := fun he => h ⟨i, j, he⟩
    simp only [coefficients, if_neg (empty _ _), Finset.sum_const_zero]
    omega
theorem pack_constant_guard (bits n : ℕ) :
    PackedRadix.pack (FastPacked.base bits) (fun _ : Fin n => FastPacked.guard bits) =
      (PackedGuardMask.mask bits n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change FastPacked.guard bits + FastPacked.base bits *
      PackedRadix.pack (FastPacked.base bits) (fun _ : Fin n => FastPacked.guard bits) = _
    rw [ih, PackedGuardMask.mask]
    simp only [Nat.cast_add, Nat.cast_mul, FastPacked.guard, FastPacked.base]
def maskedValue (bits : ℕ) (q : Q) : ℤ :=
  (PackedGuardMask.mask bits 213 : ℤ) + matrixValue (FastPacked.base bits) q
theorem eval_nonneg_of_mask (bits : ℕ) (M : ℤ) (q : Q) (hM : 0 ≤ M)
    (hEntries : ∀ i j, -M ≤ q i j ∧ q i j ≤ M)
    (hGuard : 2*M < FastPacked.guard bits)
    (hMask : PackedGuardMask.check bits 213 (maskedValue bits q) = true)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ QuadraticCertificate.eval q x := by
  have hb : FastPacked.base bits = 2 * FastPacked.guard bits := by
    simp only [FastPacked.base, FastPacked.guard, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hbase : 0 < FastPacked.base bits := by rw [hb]; omega
  have he : PackedRadix.pack (FastPacked.base bits)
      (fun k => FastPacked.guard bits + coefficients q k) = maskedValue bits q := by
    calc
      _ = PackedRadix.pack (FastPacked.base bits) (fun _ : Fin 213 => FastPacked.guard bits) +
          PackedRadix.pack (FastPacked.base bits) (coefficients q) :=
        PackedRadix.pack_add _ _ _
      _ = _ := by rw [pack_constant_guard, pack_coefficients]; rfl
  have hc := PackedGuardMask.check_sound bits 213 (maskedValue bits q) hMask
  have hn := PackedRadix.checkGuards_sound (FastPacked.base bits) (FastPacked.guard bits)
    (coefficients q) hbase (fun k => by
      have hu := coefficient_bounds M q hM hEntries k
      omega) (by rw [he]; exact hc)
  apply QuadraticCertificate.eval_nonneg_of_symmetric_coefficients q x hx
  intro i j _
  have hpos := hn (slot i j)
  rw [coefficients_slot] at hpos
  by_cases h : i = j
  · subst j
    simp only [if_true] at hpos
    omega
  · simpa only [if_neg h] using hpos
end W113Vega13.SidonResidual

namespace W113Vega13.PackedAffineProgram
open scoped BigOperators
open QuadraticCertificate AffineEnergy AffinePackedValue AffineCoeffBound AffineCapacity
def lhs {K : Type*} [Fintype K] (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) : Quadratic 13 :=
  sumMatrices Finset.univ fun k => scale (b k) (margin R (D k) (A k))
def bound {K : Type*} [Fintype K] {m : ℕ}
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (densityBound : ℤ) : ℤ :=
  (∑ k, (b k : ℤ) * marginBound (D k) (A k)) + genBound forms pt st d densityBound
def masked {K : Type*} [Fintype K] {m : ℕ} (bits : ℕ)
    (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (densityValue : ℤ) : ℤ :=
  (PackedGuardMask.mask bits 213 : ℤ) +
    ((∑ k, (b k : ℤ) * marginVal (FastPacked.base bits) R (D k) (A k)) -
      genVal (FastPacked.base bits) forms pt st d densityValue)
theorem sound {K : Type*} [Fintype K] [Nonempty K] {m : ℕ} (bits : ℕ)
    (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (lo hi : K → Fin 13 → Implication m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (den : Quadratic 13)
    (Mden Vden : ℤ) (hdB : Cap den Mden)
    (hdV : SidonPacking.matrixValue (FastPacked.base bits) den = Vden)
    (hb : ∀ k, 0 < b k) (hc : ∀ k, checkPolicy forms (D k) (A k) (lo k) (hi k) = true)
    (hguard : 2 * bound D b A forms pt st d Mden < FastPacked.guard bits)
    (hpacked : PackedGuardMask.check bits 213 (masked bits R D b A forms pt st d Vden) = true)
    (x : Fin 13 → ℝ) (hS : (∑ j, x j) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) (hd : 0 ≤ eval den x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy R s ≤ 1 := by
  let q := sub (lhs R D b A) (generators forms pt st d den)
  let M := bound D b A forms pt st d Mden
  have hcap : Cap q M := by
    apply cap_sub _ (cap_generators forms pt st d den Mden hdB)
    exact cap_sum Finset.univ _ _ (fun k _ => cap_scale (b k) (cap_margin R (D k) (A k)))
  have hcMask : PackedGuardMask.check bits 213 (SidonResidual.maskedValue bits q) = true := by
    simpa only [q, lhs, SidonResidual.maskedValue, mv_sub, mv_sum, mv_scale, mv_margin,
      mv_generators, hdV, masked] using hpacked
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hcap 0 0)
  have hpos := SidonResidual.eval_nonneg_of_mask bits M q hM0
    (fun i j => abs_le.mp (hcap i j)) hguard hcMask x hx
  change 0 ≤ eval (sub (lhs R D b A) (generators forms pt st d den)) x at hpos
  rw [eval_sub] at hpos
  have hTot := (eval_generators_nonneg forms pt st d den x hf hd).trans (sub_nonneg.mp hpos)
  have capacity (k : K) := checkPolicy_sound forms (D k) (A k) (lo k) (hi k) x hx hf (hc k)
  apply half_of_integer_margins R x hS A D b (fun k => (capacity k).1) hb
    (fun k => (capacity k).2.1) (fun k => (capacity k).2.2)
  simpa only [lhs, eval_sumMatrices, eval_scale] using hTot
end W113Vega13.PackedAffineProgram

namespace W113Vega13.CompactAffineLeaf
open scoped BigOperators
open AffineCodec QuadraticCertificate
def mulProd {m : ℕ} (sc : ℕ) (ts : List (ProductTerm m)) : List (ProductTerm m) :=
  ts.map fun t => (sc * t.1, t.2)
def mulSq (sc : ℕ) (ts : List (SquareTerm 13)) : List (SquareTerm 13) :=
  ts.map fun t => (sc * t.1, t.2)
def mix {m : ℕ} (sc : ℕ) (p : Policy m) : ℕ :=
  p.weight * (sc / p.denominator ^ 2)
def capOK {m k : ℕ} (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m) :=
  decide (∀ i, checkDecoded f (p i) = true)
def boundOK {m k : ℕ} (bits sc : ℕ) (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  decide (2 * PackedAffineProgram.bound (fun i => (p i).denominator) (fun i => mix sc (p i))
    (fun i => (p i).matrix) f (mulProd sc pt) (mulSq sc st) 0 0 < FastPacked.guard bits)
def maskOK {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  PackedGuardMask.check bits 213 (PackedAffineProgram.masked bits R
    (fun i => (p i).denominator) (fun i => mix sc (p i)) (fun i => (p i).matrix)
    f (mulProd sc pt) (mulSq sc st) 0 0)
theorem sound {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13))
    (hp : ∀ i, 0 < mix sc (p i)) (hc : capOK f p = true)
    (hg : boundOK bits sc f p pt st = true) (hm : maskOK R bits sc f p pt st = true)
    (x : Fin 13 → ℝ) (hs : (∑ i, x i) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ i, 0 ≤ evalLinear (f i) x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy R s ≤ 1 := by
  apply PackedAffineProgram.sound bits R (fun i => (p i).denominator)
    (fun i => mix sc (p i)) (fun i => (p i).matrix) f
    (fun i => (p i).lower) (fun i => (p i).upper)
    (mulProd sc pt) (mulSq sc st) 0 (fun _ _ => 0) 0 0
  · intro i j; simp
  · simp [SidonPacking.matrixValue]
  · exact hp
  · intro i
    exact (Bool.and_eq_true_iff.mp (of_decide_eq_true hc i)).2
  · exact of_decide_eq_true hg
  · exact hm
  · exact hs
  · exact hx
  · exact hf
  · simp [eval]
end W113Vega13.CompactAffineLeaf

namespace W113Vega13.CachedRows
open scoped BigOperators
open QuadraticCertificate AffineCapacity AffineCodec
inductive Row where
  | diag (z : ℕ)
  | raw (bits value len cert : ℕ)
structure Data where
  D : ℕ
  a : ℕ
  tags : ℕ
  extras : List Row
def atRow (p : Data) (i : Fin 13) : Row :=
  let tag := (p.tags >>> (4*i.val)) % 16
  if tag = 0 then .diag 0 else if tag = 1 then .diag p.D
  else p.extras.getD (tag-2) (.diag 0)
def digit (bits value : ℕ) (j : Fin 13) : ℤ :=
  (((value >>> (bits*j.val)) % (2^bits) : ℕ) : ℤ) - ((2^(bits-1):ℕ):ℤ)
def row (i : Fin 13) : Row → Linear 13
  | .diag z => basis z i
  | .raw bits value _ _ => digit bits value
def matrix (p : Data) : Quadratic 13 := fun i => row i (atRow p i)
def pairReader (m : ℕ) : Reader (Implication m × Implication m) := do
  let l ← readImplication m
  let u ← readImplication m
  return (l,u)
def bounds (m len v : ℕ) : Option (Implication m × Implication m) :=
  match pairReader m (PolicyRadix.bytes len v) with
  | some (p,[]) => some p
  | _ => none
def checkOne {m : ℕ} (f : Fin m → Linear 13) (D : ℕ) (i : Fin 13) : Row → Bool
  | .diag z => decide (z ≤ D)
  | .raw bits value len cert =>
    match bounds m len cert with
    | none => false
    | some (lo,hi) => checkRow f (digit bits value) lo &&
      checkRow f (fun j => basis D i j - digit bits value j) hi
theorem checkOne_sound {m : ℕ} (f : Fin m → Linear 13) (D : ℕ) (i : Fin 13) (r : Row)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (hc : checkOne f D i r = true) :
    0 ≤ evalLinear (row i r) x ∧ evalLinear (row i r) x ≤ (D : ℝ)*x i := by
  cases r with
  | diag z =>
    simp only [row, eval_basis]
    have hz : z ≤ D := of_decide_eq_true hc
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (hx _),
      mul_le_mul_of_nonneg_right (by exact_mod_cast hz) (hx _)⟩
  | raw bits v len cert =>
    cases hb : bounds m len cert with
    | none => simp [checkOne,hb] at hc
    | some p =>
      rcases p with ⟨lo,hi⟩
      simp only [checkOne,hb,Bool.and_eq_true] at hc
      have hl := checkRow_sound f (digit bits v) lo x hx hf hc.1
      have hu := checkRow_sound f (upperRow (fun _ => digit bits v) D i) hi x hx hf hc.2
      rw [eval_upperRow] at hu
      exact ⟨hl, sub_nonneg.mp hu⟩
def check {m : ℕ} (f : Fin m → Linear 13) (p : Data) : Bool :=
  decide (0 < p.D) && (decide (∀ i, checkOne f p.D i (atRow p i) = true) &&
    decide (∀ j, 2 * (∑ i, matrix p i j) = (p.D : ℤ)))
theorem sound {m : ℕ} (f : Fin m → Linear 13) (p : Data) (x : Fin 13 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x) (hc : check f p = true) :
    0 < p.D ∧ (∀ j, 2 * (∑ i, matrix p i j) = (p.D : ℤ)) ∧
    ∀ i, 0 ≤ AffineSelectors.line (matrix p) x i ∧
      AffineSelectors.line (matrix p) x i ≤ (p.D : ℝ) * x i := by
  obtain ⟨hd,h⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hr,hm⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true hd, of_decide_eq_true hm,
    fun i => checkOne_sound f p.D i (atRow p i) x hx hf (of_decide_eq_true hr i)⟩
end W113Vega13.CachedRows

namespace W113Vega13.PackedAffineProgram
open scoped BigOperators
open QuadraticCertificate AffineEnergy AffinePackedValue AffineCoeffBound AffineCapacity
theorem energy_only {K : Type*} [Fintype K] [Nonempty K] {m : ℕ} (bits : ℕ)
    (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (den : Quadratic 13)
    (Mden Vden : ℤ) (hdB : Cap den Mden)
    (hdV : SidonPacking.matrixValue (FastPacked.base bits) den = Vden)
    (hguard : 2 * bound D b A forms pt st d Mden < FastPacked.guard bits)
    (hpacked : PackedGuardMask.check bits 213 (masked bits R D b A forms pt st d Vden) = true)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) (hd : 0 ≤ eval den x) :
    0 ≤ ∑ k, (b k : ℝ) * eval (margin R (D k) (A k)) x := by
  let q := sub (lhs R D b A) (generators forms pt st d den)
  let M := bound D b A forms pt st d Mden
  have hcap : Cap q M := by
    apply cap_sub _ (cap_generators forms pt st d den Mden hdB)
    exact cap_sum Finset.univ _ _ (fun k _ => cap_scale (b k) (cap_margin R (D k) (A k)))
  have hcMask : PackedGuardMask.check bits 213 (SidonResidual.maskedValue bits q) = true := by
    simpa only [q, lhs, SidonResidual.maskedValue, mv_sub, mv_sum, mv_scale, mv_margin,
      mv_generators, hdV, masked] using hpacked
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hcap 0 0)
  have hpos := SidonResidual.eval_nonneg_of_mask bits M q hM0
    (fun i j => abs_le.mp (hcap i j)) hguard hcMask x hx
  change 0 ≤ eval (sub (lhs R D b A) (generators forms pt st d den)) x at hpos
  rw [eval_sub] at hpos
  have hTot := (eval_generators_nonneg forms pt st d den x hf hd).trans (sub_nonneg.mp hpos)
  simpa only [lhs, eval_sumMatrices, eval_scale] using hTot
end W113Vega13.PackedAffineProgram

namespace W113Vega13.CachedLeaf
open scoped BigOperators
open QuadraticCertificate CachedRows
open CompactAffineLeaf (mulProd mulSq)
def mix (sc : ℕ) (p : CachedRows.Data) : ℕ :=
  (p.a * sc) / p.D ^ 2
def capOK {m k : ℕ} (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data) :=
  decide (∀ i, CachedRows.check f (p i) = true)
def boundOK {m k : ℕ} (bits sc : ℕ) (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  decide (2 * PackedAffineProgram.bound (fun i => (p i).D) (fun i => mix sc (p i))
    (fun i => matrix (p i)) f (mulProd sc pt) (mulSq sc st) 0 0 < FastPacked.guard bits)
def maskOK {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  PackedGuardMask.check bits 213 (PackedAffineProgram.masked bits R
    (fun i => (p i).D) (fun i => mix sc (p i)) (fun i => matrix (p i))
    f (mulProd sc pt) (mulSq sc st) 0 0)
theorem sound {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13))
    (hp : ∀ i, 0 < mix sc (p i)) (hc : capOK f p = true)
    (hg : boundOK bits sc f p pt st = true) (hm : maskOK R bits sc f p pt st = true)
    (x : Fin 13 → ℝ) (hs : (∑ i, x i) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ i, 0 ≤ evalLinear (f i) x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy R s ≤ 1 := by
  have hr (i) := CachedRows.sound f (p i) x hx hf (of_decide_eq_true hc i)
  apply AffineEnergy.half_of_integer_margins R x hs (fun i => matrix (p i))
    (fun i => (p i).D) (fun i => mix sc (p i)) (fun i => (hr i).1) hp
    (fun i => (hr i).2.1) (fun i => (hr i).2.2)
  apply PackedAffineProgram.energy_only bits R (fun i => (p i).D) (fun i => mix sc (p i))
    (fun i => matrix (p i)) f (mulProd sc pt) (mulSq sc st) 0 (fun _ _ => 0) 0 0
  · intro i j; simp
  · simp [SidonPacking.matrixValue]
  · exact of_decide_eq_true hg
  · exact hm
  · exact hx
  · exact hf
  · simp [eval]
end W113Vega13.CachedLeaf

namespace W113Vega13.FiveBitIndex
def flag (c : Fin 32) (i : Fin 5) := c.val.testBit (4-i.val)
def code (b : Fin 5 → Bool) : Fin 32 :=
  ⟨(if b 0 then 16 else 0) + (if b 1 then 8 else 0) +
    (if b 2 then 4 else 0) + (if b 3 then 2 else 0) + (if b 4 then 1 else 0), by
    split <;> split <;> split <;> split <;> split <;> decide⟩
set_option maxRecDepth 100000 in
theorem reconstruct : ∀ (b : Fin 5 → Bool) (i : Fin 5), flag (code b) i = b i := by
  have ht : ∀ a b c d e : Bool, ∀ i : Fin 5,
      flag (code ![a,b,c,d,e]) i = ![a,b,c,d,e] i := by decide +kernel
  intro f i
  have he : f = ![f 0,f 1,f 2,f 3,f 4] := by funext j; fin_cases j <;> rfl
  simpa only [← he] using ht (f 0) (f 1) (f 2) (f 3) (f 4) i
end W113Vega13.FiveBitIndex

namespace W113Vega13.ChildRouter
open scoped BigOperators
open CanonicalCaseTable FiveBitIndex
abbrev SolvesCell (c : Fin 32) : Prop :=
  ∀ w : Vertex → ℝ, Admissible w → InStrongCell (OuterForms.bits c.val) w → SparseHalf w
theorem route {P : Fin 32 → Prop} (solve : ∀ c, P c → SolvesCell c)
    (w : Vertex → ℝ) (hw : Admissible w) (hp : P (code (chosen w))) : SparseHalf w := by
  apply chosen_case w hw
  intro hc
  apply solve (code (chosen w)) hp w hw
  have he : OuterForms.bits (code (chosen w)).val = chosen w :=
    funext (reconstruct (chosen w))
  rw [he]
  exact hc

/-- The easy crown branch is discharged before this finite enumeration. -/
theorem h1_of_region_proofs (solve : ∀ c : Fin 32, SolvesCell c) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  apply h1_of_sparse_half
  intro w hw
  exact route (P := fun _ => True) (fun c _ => solve c) w hw True.intro

/-- An endpoint or affine certificate may also use the ordered-energy lower bound. -/
theorem transferDense (c : Fin 32)
    (cert : ∀ x : Fin 13 → ℝ, (∀ i, 0 ≤ x i) → (∑ i, x i) = 1 →
      QuadraticCertificate.Valid (FlatCases.roots c.val true) x →
      4 < 25 * AffineSelectors.energy FlatCases.graph x → FlatCases.goal x) :
    SolvesCell c := by
  intro w hw hc
  apply FlatVega.sparse_half_of_flat
  apply cert (FlatVega.weights w) (fun i => hw.nonneg _) (FlatVega.weights_mass w hw)
    (CanonicalCaseTable.valid c.val true w hw hc)
  have eq := FlatTransport.energy_transport FlatVega.flatten Adj FlatVega.graph
    FlatVega.graph_agrees (FlatVega.weights w)
  have pull : (fun v => FlatVega.weights w (FlatVega.flatten v)) = w := by
    funext v
    simp only [FlatVega.weights, Equiv.symm_apply_apply]
  rw [pull] at eq
  change 4 < 25 * AffineSelectors.energy FlatVega.graph (FlatVega.weights w)
  rw [← eq]
  exact hw.dense

end W113Vega13.ChildRouter

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
def t0 := roots 4 true
def l0 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1039 := AffineClosure.negative t1 l1
def l1039 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t1453 := AffineClosure.negative t1039 l1039
def l1453 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1517 := AffineClosure.negative t1453 l1453
def l1517 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1518 := AffineClosure.positive t1517 l1517
def l1518 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1519 := AffineClosure.positive t1518 l1518
def l1519 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t1520 := AffineClosure.positive t1519 l1519
def l1520 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1521 := AffineClosure.positive t1520 l1520
def l1521 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t1522 := AffineClosure.positive t1521 l1521
def t1523 := AffineClosure.negative t1521 l1521
def l1523 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1524 := AffineClosure.positive t1523 l1523
def t1525 := AffineClosure.negative t1523 l1523
def l1525 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t1526 := AffineClosure.positive t1525 l1525
def t1527 := AffineClosure.negative t1525 l1525
def t1528 := AffineClosure.negative t1520 l1520
def l1528 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1529 := AffineClosure.positive t1528 l1528
def t1530 := AffineClosure.negative t1528 l1528
def l1530 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t1531 := AffineClosure.positive t1530 l1530
def t1532 := AffineClosure.negative t1530 l1530
def t1533 := AffineClosure.negative t1519 l1519
def l1533 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1534 := AffineClosure.positive t1533 l1533
def l1534 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1535 := AffineClosure.positive t1534 l1534
def l1535 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t1536 := AffineClosure.positive t1535 l1535
def t1537 := AffineClosure.negative t1535 l1535
def l1537 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t1538 := AffineClosure.positive t1537 l1537
def t1539 := AffineClosure.negative t1537 l1537
def t1540 := AffineClosure.negative t1534 l1534
def l1540 : Linear 13 := ![1,1,-1,1,1,-1,-1,1,-1,1,1,-1,1]
def t1541 := AffineClosure.positive t1540 l1540
def l1541 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1542 := AffineClosure.positive t1541 l1541
def l1542 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t1543 := AffineClosure.positive t1542 l1542
def t1544 := AffineClosure.negative t1542 l1542
def l1544 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,1,-1,1]
def t1545 := AffineClosure.positive t1544 l1544
def l1545 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t1546 := AffineClosure.positive t1545 l1545
def t1547 := AffineClosure.negative t1545 l1545
def t1548 := AffineClosure.negative t1544 l1544
def t1549 := AffineClosure.negative t1541 l1541
def l1549 : Linear 13 := ![-1,1,-1,1,-1,1,-1,1,-1,1,1,-1,1]
def t1550 := AffineClosure.positive t1549 l1549
def t1551 := AffineClosure.negative t1549 l1549
def l1551 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t1552 := AffineClosure.positive t1551 l1551
def t1553 := AffineClosure.negative t1551 l1551
def l1553 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,-1,1]
def t1554 := AffineClosure.positive t1553 l1553
def t1555 := AffineClosure.negative t1553 l1553
def t1556 := AffineClosure.negative t1540 l1540
def l1556 : Linear 13 := ![-1,1,-1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def t1557 := AffineClosure.positive t1556 l1556
def t1558 := AffineClosure.negative t1556 l1556
def l1558 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t1559 := AffineClosure.positive t1558 l1558
def t1560 := AffineClosure.negative t1558 l1558
def t1561 := AffineClosure.negative t1533 l1533
def l1561 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t1562 := AffineClosure.positive t1561 l1561
def l1562 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t1563 := AffineClosure.positive t1562 l1562
def l1563 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1564 := AffineClosure.positive t1563 l1563
def t1565 := AffineClosure.negative t1563 l1563
def t1566 := AffineClosure.negative t1562 l1562
def t1567 := AffineClosure.negative t1561 l1561
def l1567 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1568 := AffineClosure.positive t1567 l1567
def t1569 := AffineClosure.negative t1567 l1567
end W113Vega13.C04

namespace W113Vega13.C04.N1522
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1522
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1522.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1237873f490f9d91b38c,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0xadccbb8b8fecd97dc40,0x110010002111,[.raw 2 0x35f7fd5 6 0x13102012f02]⟩,⟨2,0xc769eeb1139aee2f9cc,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020b04]⟩,⟨2,0x11ebe017e9dbe190ca1c,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x12c0219347d2e01e12d032b052a032901fa230a1d281c3c1902de15]⟩,⟨2,0x4903598222b70107a5a,0x110200001110,[.raw 2 0x35fff57 17 0x13402052e052c021d02190417020e0a0d]⟩,⟨2,0xc0b5750ce515327b960,0x110100001120,[.raw 2 0x35dff5f 24 0x1340203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x1e7be2404383aec6886,0x1100100111200,[.raw 2 0x17df57f 8 0x12c020b04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1522.length) := [(0x3c70da03e845c101c00,0,38),(0x228d60344716a77173e0,10,13),(0x1675a8323a039deb320,10,23),(0x1e01aa9dc67dfc63b318,10,24),(0x66ff693980d7c19b75a8,10,25),(0xd709ff6cc6c9afddfe4,10,32),(0x3fab5a54e066e211b52,10,38),(0x1e04c1370588e687c064,10,45),(0x38b374fa71204aaa8674,10,48),(0x2ac8fdbca0f8cda7a804,13,25),(0x2bf74d24cfc73790cd98,13,35),(0x8feecaa4ba08e504808,13,40),(0x367b2b117e69bdfb0fc0,13,52),(0x6a91f0bcf254434b6c,14,14),(0xeceff53d3ac4252707c,14,18),(0x857292372a212d6146,14,43),(0x1f17301c9d2e11d3063a,14,45),(0x1975fcdb15fb6faced3c,15,35),(0x11e8e112e5aa3b5bf7de,15,52),(0x19afbe3fea3f108eda18,17,52),(0xdc23c5c22c6b2f78f38,18,28),(0x25ebe0d679fcabd5f328,19,35),(0x2bdf025d4e7023aa090,20,29),(0x187a249121127266c702,20,46),(0x1aab877e2dd74ebcf952,20,49),(0x3593e288ea64e7583e,21,38),(0x1f00f916ef57f6231a0,22,24),(0xf74e9f0c679af11d5c,22,32),(0xf4448cd5a62496a302,22,38),(0x2ca7b52a3b706ee402dc,22,49),(0x641408b2e0c7c414014,23,29),(0x3801fefb520ac48dbe4,23,32),(0x3343441270a5b0df25d0,23,46),(0x1d41588097b263ddef98,23,50),(0x1f1d1d3a11a2548630a8,24,36),(0x1376b788b83d1a83c1fe,24,47),(0x958b8b6e007b84b20,25,25),(0x522e58e7f1dfa3736636,25,44),(0x142b10cb43fb3f69101a,26,52),(0xd483dcca14eb664e96,27,50),(0x4d11b75f1748c6d61c8,28,28),(0x6d055444d8a8c906c88,28,32),(0x5d92cabb4ca8e53552e,28,44),(0x153c7f98fbc0448fab14,28,49),(0x2c287a52ddf8133b5a0,29,29),(0x8d9ec013bbd94efbd7c,29,36),(0xb06f6fdcb0c1294e58,29,41),(0x364a2da6a54e115a6000,29,46),(0x2e602b4ab77643e60b98,29,52),(0xab667b1736b6bcd9c44,31,50),(0x1a41587e24dcde50cb54,32,36),(0x187a249121127266c702,32,46),(0x5798f5bddcd0977f254,32,49),(0x1bbf3cdc3545cb36ab98,32,51),(0x2e28205fc895aa77996,33,49),(0x1698f3293a5dfa83c2c4,33,52),(0xe0cba4d4327e706ea4,34,43),(0x3bd80d535969e15172,35,38),(0x11608aa347a41437772,35,41),(0x70a172cf73aa6c68f68,35,42),(0x66e44cbde258856c82a,35,43),(0xa3f23c3df06c1ff0fa0a,36,49),(0x1cac1c727af8c1f0f96,37,43),(0x84038437510368ca4ae,37,50),(0x4a3d99890961164850,38,40),(0x61c8f3e2fc88bc8db6,38,44),(0x60767ec7ed0e67e0c88,38,47),(0x1a3b5ee4c66f6dff08c,38,52),(0xecc060af342dffc601,39,46),(0xfd9bc571e627fb1d08,39,50),(0xa541c26cca5dc6e8fb2,40,46),(0x3ba5eca68edef6ba30,41,46),(0x479d11197157ca6e409,41,49),(0xf676bd1a25383163d2,41,50),(0x3f86e7e6c874e53b09,42,43),(0xbb06203026b18b1368,42,46),(0x2722dabd6029e8589d1,42,50),(0x11591cd03e1896e373f,43,46),(0x3e0f183a36910cdacc3,43,51),(0x2de16f38d25a62a2df0,43,52),(0x33b317b06458b400a959,44,45),(0x1bf4694db5fe704e1466,45,50),(0x51c9e80eb66964f362e,46,47),(0x1974ea62a14aee9b0c39,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1522 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1522

namespace W113Vega13.C04.N1524
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1524
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1524.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x40d6819422b84bcdfd68,0x1110010000112,[.raw 2 0x15f7fd7 8 0x135020b04012802]⟩,⟨2,0x537d067f2666abe477998,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x13bb0441aa567c79b2678,0x2010010000111,[.raw 2 0x3df7fd5 8 0x13502012f020b04]⟩,⟨2,0x3287224c348f5186a3f48,0x1020010000111,[.raw 2 0x1ff7fd5 23 0x1350205330a2f052e052d0a230220041d021c02180f13]⟩,⟨2,0x1bc2a78603c3789ca0388,0x1010010000211,[.raw 2 0x1df7ff5 13 0x13502012b19280126320b1909]⟩,⟨2,0x4f03bd6b574d853716670,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x12c02642e01c82d032b042a0429192801fa230a1d141c1e1902ac15]⟩,⟨2,0x391c209ee4e488110d30,0x110110201100,[.raw 2 0x35d7f5f 31 0x12e0203045f355f2f042b01b4230420261d2a19041602132812020d01c817]⟩,⟨2,0x3324fc2cb2c2a9a622c18,0x110120001110,[.raw 2 0x35dff57 6 0x13002013402]⟩,⟨2,0x8eaf0164366a78cd3b30,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0x9e95dcc2b866342c0d90,0x1100100111200,[.raw 2 0x17df57f 8 0x12c020b04013202]⟩,⟨2,0x6986bc10a3fa9e898128,0x101101111200,[.raw 2 0x375d57f 13 0x12b19280126320b1909013502]⟩,⟨2,0x26c7cdad1d61d202cc800,0x1001001210011,[.raw 2 0x1f7ddf5 31 0x5f355f2f042b01b4230420261d2a19041602132812020d01c817012e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1524.length) := [(0x7a3d62096a28eca18b8,9,39),(0x2353127d05b7ff2cbb050,13,25),(0x43d80b98cbf58523975c,13,43),(0x557d4e1a4054fcadeab80,13,51),(0x2d8727749fa3920e83188,14,45),(0x2d09dbcb8b7f45f4d1948,14,47),(0x1da5605c71132f698f740,17,34),(0x8ec7b41e4edaf906f6c,17,43),(0x476ad923563a40503e6f0,17,47),(0xe974bb9cf00a27a1b020,18,18),(0x31e2c8a664697eb07d70,18,39),(0x3bd9b70ede2b9099b5f4,18,43),(0x318e42f6ab13288c5d1a8,18,51),(0x33f9f38b828d5d01cc18,19,51),(0x146da88db7bf826062950,20,24),(0xa319e436b2d55c9aebff8,20,46),(0x9978f0908b2fbcb2747d0,20,49),(0x44fdedf3e39e762b05df0,20,52),(0x1d5becd138d7b61b2f620,21,25),(0x1d4db5d4977816a884aa8,21,53),(0x1e118eb2fbb5202e8f5a0,22,25),(0x68b261e1f9195e5489728,22,49),(0xe1b624042be89709cc0e0,23,53),(0x1de4016cb8bf7f96f66a0,24,29),(0x2509f623901991f708090,24,32),(0x1e7f9117c5c5a76e5ec8,24,39),(0x252bdaee6042ec2fb670,24,41),(0x3d02e1da3c58f3ba044b8,24,47),(0x2b91e5acbb59c45ac6e70,25,25),(0x2f270d0f6f88e354783f0,25,32),(0xa416de34e986d364be2,25,38),(0xfc470b149f0b612464da0,25,47),(0x6d7c8eaba45561f181198,25,53),(0x5d6c7f4754057a3f17e0,26,29),(0x69c9aa3e58ce4aeac39d8,26,47),(0x38ac4e37817347aec4400,26,51),(0x8ca4ff259e3f2ba94c00,26,53),(0xc6860108938fc35ce760,27,29),(0x8cc438971272980835ca0,27,47),(0x1361a7d00e1f71883a160,28,28),(0x285bf1818bcf070cc1bf0,28,29),(0x485fb4a9ab7183aa7e918,28,45),(0x2da52ab698208716643c0,29,30),(0x178b548d8c9626ac0b52,29,38),(0x971a65d659f8143125f0,29,41),(0x9fb38d07bd8a607a7e08,29,43),(0x4569d864033f31c255d80,29,46),(0xc0faa61397acf6bcb1e0,31,53),(0x109c4d95d85a0f96a5740,32,32),(0x23a89f30b21c84533bf0,32,43),(0x4d2b77e40647d8261a358,32,46),(0x2113928926feaaee43008,32,48),(0x123182610be0cdc948bc0,33,35),(0x73b61d4367baf76bb9cc0,33,45),(0xdb0d2b1d46c26c8434a0,33,49),(0x4d42abc4af3a2d7e6780,34,42),(0x1926bf4c9f2b8b005280e,35,38),(0xe93dc6d2ee6f9326d5b0,35,41),(0x1135bb1c595131c1b4a8,35,42),(0xaaf11fd0c2bc28d6c6ec,35,43),(0x171b561f398aceb1a3ceb,38,40),(0x45c2586a86f049ce141,38,43),(0x17917304043c3ead7ec10,38,45),(0x1357950b0cbb35a770dfa,38,46),(0x16a2151740c75649a3e94,38,47),(0x14f7f7ae26ab4dfbded1e,38,48),(0x97e6895fe8fb430d0d4c,38,53),(0x96eb9412bff01faacf2,39,43),(0x3064455159e0ff258784,39,52),(0x68b21844d495968a86d0,39,53),(0xc826c80f8e06e2ed20,41,43),(0x38e1dd00a633318384a4,41,44),(0x1af73257494415228da6c,41,49),(0x51afc664735f8476ae20,41,53),(0x1d88026ed525f2bedfae,42,43),(0x8c1239f180163d476d30,42,45),(0x241027d66ef30c6be0e0,42,47),(0x7e4f80ae7a9728b88120,43,44),(0x3289cee1bd772e7572b24,43,51),(0x522dd55808c8e3d0c1970,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1524 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1524

namespace W113Vega13.C04.N1526
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1526.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 3 → CachedRows.Data := ![⟨2,0xb5e3d,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x3a0bd,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c024b354b344b326431322e192d062b01261e1c1e1b3c0e140d02c519]⟩,⟨2,17222,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x12f02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1526.length) := [(1275,0,0),(3828,0,1),(3015,0,2),(3548,0,3),(3915,0,4),(3721,0,5),(3500,0,6),(3610,0,7),(4052,0,8),(3240,0,9),(4035,0,10),(4685,0,11),(4704,0,12),(2474,1,1),(4773,1,2),(3488,1,3),(3627,1,4),(3225,1,5),(3204,1,6),(3812,1,7),(3232,1,8),(3664,1,9),(3455,1,10),(2847,1,11),(3224,1,12),(2439,2,2),(3330,2,3),(3022,2,4),(3295,2,5),(3804,2,6),(3183,2,7),(3347,2,8),(3056,2,9),(3744,2,10),(4187,2,11),(3708,2,12),(1858,3,3),(3773,3,4),(3806,3,5),(3783,3,6),(3709,3,7),(3869,3,8),(3661,3,9),(3867,3,10),(4066,3,11),(3984,3,12),(2139,4,4),(3723,4,5),(3255,4,6),(4234,4,7),(3829,4,8),(4004,4,9),(3791,4,10),(3346,4,11),(3869,4,12),(1951,5,5),(3994,5,6),(3646,5,7),(3871,5,8),(3734,5,9),(3850,5,10),(4127,5,11),(3913,5,12),(2205,6,6),(3204,6,7),(3852,6,8),(3448,6,9),(3777,6,10),(4533,6,11),(3849,6,12),(2059,7,7),(3851,7,8),(3881,7,9),(0x268973,7,10),(3459,7,11),(3991,7,12),(98117,7,22),(0x18b18b,7,54),(1922,8,8),(3948,8,9),(3752,8,10),(3675,8,11),(3702,8,12),(1788,9,9),(3930,9,10),(4119,9,11),(4277,9,12),(1817,10,10),(3464,10,11),(3475,10,12),(0x167beb,10,24),(0x103632,10,36),(0x98312,10,46),(0x3b8ddc,10,48),(0x136f4e,10,53),(1702,11,11),(2922,11,12),(6354,11,29),(1562,12,12),(0x3be5e,12,43),(0x2cfe2,13,29),(23129,13,43),(55982,13,47),(0x5f23d,13,54),(0xa1db5,14,35),(0x17d463,14,40),(52666,14,43),(0x627b8,14,45),(12661,15,43),(11335,16,43),(0x43c16,18,35),(9928,19,43),(32180,21,29),(19974,22,24),(0x1dc8c,22,25),(69604,22,32),(0x2e25d,22,49),(0x31bb7,22,50),(0x2f5f5,22,51),(0x1c648,22,52),(0x44073,24,36),(16113,24,43),(0x240c1,24,44),(0x3e43f,24,47),(0x337de,25,25),(0x1cc26,25,29),(0xae5d1,25,44),(0x43ea3,25,50),(0xc7e81,25,51),(94599,28,29),(0x93252,28,49),(0x19fef,29,30),(67750,29,32),(0xd1d52,29,35),(19571,29,43),(0xc5c51,29,46),(0x817a6,29,49),(0x21e7f,29,53),(24631,31,54),(0x79df4,32,35),(0x53527,32,40),(46934,34,43),(0x23100e,35,46),(0x2452e,35,49),(0x1392e9,35,51),(50832,36,43),(0x239369,36,44),(0xa6f3c,36,46),(0x26b8a8,36,50),(0x276124,36,51),(50138,38,40),(12656,38,47),(0x2a6896,40,44),(0x178127,40,46),(1176,43,43),(0x29ca0,43,46),(0x407a7,43,51),(0x3ba10,44,44),(0xc6803,44,49),(0xdf1fe,44,53),(0x1263ee,45,46),(0x44294,45,50),(0x102590,45,51),(0x1bb492,46,54),(0xd6150,47,49),(0xb0e9a,47,50),(0x2977a,47,51),(0x12a58e,49,54),(0x27012,51,51),(0x14f52c,51,54),(0x25b422,52,54),(0x90971,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(64908,![2,0,0,-2,-3,-3,1,4,3,2,-2,-4,1]),(69175,![1,3,-2,0,4,-2,1,3,0,-3,0,-4,1]),(14022,![2,0,1,3,3,-2,-1,-2,-3,4,-2,-2,1]),(221,![1,21,-22,-3,31,-11,-40,28,0,11,1,-30,7]),(44949,![1,0,0,4,1,1,-4,-2,0,-1,-1,3,-3]),(1318,![40,-13,14,9,-2,5,9,5,-6,19,-11,-32,-30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1526 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1526

namespace W113Vega13.C04.N1527
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1527
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1527.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x9d35102309e453963808,0x1210010001110,[.raw 2 0x1df7f57 31 0x133026936693401cd2e042b64280221261d041c021b02180413501202bb19]⟩,⟨2,0x481233be9780bdb331170,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x41c3b4972e4f376f8609a,0x110010002111,[.raw 2 0x35f7fd5 6 0x13102012f02]⟩,⟨2,0x3cd1b4fb3caa5c4499cfa,0x100100111200,[.raw 2 0x37df57f 17 0x13601350131012e022c020b0132020c04]⟩,⟨2,0x2dadfb297d49a54180dce,0x1000110121100,[.raw 2 0x1fd775f 23 0x53405330531052c142402200219061814110136020a04]⟩,⟨2,0xb5f617484928b4ecd718,0x1210010001111,[.raw 2 0x1df7f55 12 0x131020c040136012f012e06]⟩,⟨2,0x10cb224d16ca5b81c90a,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x12c02642e01c82d032b042a0429192801fa230a1d141c1e1902ac15]⟩,⟨2,0xae3184bc4b60891fac4c,0x1210110101100,[.raw 2 0x1dd775f 27 0x1e33192e142c0a250a24021f041c041704160412020e2d17013602]⟩,⟨2,0x34c897a99bd35d4c1caaa,0x101001010021,[.raw 2 0x377ddfd 17 0x136020533142402200219021604140f0d]⟩,⟨2,0x70395b206711e1091ff8,0x1010100121100,[.raw 2 0x1ddf75f 12 0x12c020a0401360134013006]⟩,⟨2,0xd072a50ce372f6a8d26a,0x1011010101120,[.raw 2 0x1d7775f 23 0xa330532052f1423021d02180216041414110136022404]⟩,⟨2,0x62e737fc621dca326680,0x1001101110020,[.raw 2 0x1f5d5ff 11 0x192f012b01291907013102]⟩,⟨2,0x63a027632a1c859eb6,0x1001101211000,[.raw 2 0x1f5dd7f 17 0x12f021931192e012b012932233200320d]⟩,⟨2,0xb9f5ae44941588a501d4,0x1100100111200,[.raw 2 0x17df57f 19 0x14361433142e282c012b12120a0f410f013202]⟩,⟨2,0xbc550d83f0f13642b0d8,0x100101010021,[.raw 2 0x37dddfd 23 0x1360224040a330532052f1423021d0218021604141411]⟩,⟨2,0x1c58518d58caa224ced50,0x1001021110001,[.raw 2 0x1f7d5fd 6 0x13402013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1527.length) := [(0xc08f77e52fab31ce42bc,10,23),(0x1c1d8080e3e6b06929044,10,24),(0x3f8478708559fe478328,10,30),(0x3ac0530e0befe4f48ef2f2,10,46),(0x1cea26dd14f084856e3dd0,10,53),(0x88970522c211c807411a,12,43),(0xaf1c0665971de91e019c0,13,35),(0x22329c58043e5b27b5ae6,13,49),(0x24b832a80bc86dbcb7664,14,35),(0x5b394c63a986d784e8fa,14,43),(0x93cb8cbf0be8b6d2ff25c,14,45),(0x35f999ff9d720cd145b4e,14,47),(0x69318b77c040461858d5c,15,36),(0x606dcabe9bfaf4a98e30a,15,49),(0x2abd0ddb0980ecddb78d4,18,51),(0x1cc36b6e2b1bbe80a11be,18,54),(0x52335d5792e20c6d38eea,19,44),(0x5549ee717a0bd5d601118,20,46),(0x27888e52f7b9146f85244,22,22),(0x35cc56029182f7eec940,22,25),(0xc1ea0573c05d0f0432108,22,36),(0x144c171543ec4ebbfa7a,22,39),(0x3964818547db201ee46a,22,43),(0x6b2075704c48ffc940cb6,22,45),(0x67c8b033b1c3d4e5b5362,23,44),(0x124a38a38d85121dd64b4,23,49),(0x110683dabd3e4b61d2e0ba,23,50),(0x3e31047357d35bd567b36,23,51),(0xb283e5695fcb6ec30e334,24,35),(0x4cd60af843cf5dc97ae08,24,36),(0x1bb0387509e564f15fb5e,24,44),(0xe4c2e4a2af7573c1da64,25,25),(0x4a73b0dfcb7f950a8d7a0,25,44),(0x10f7f7ef96d339a77df38,25,51),(0x3c6f43b4bfdfcd0ddbdf8,25,52),(0x5e5c707e6685fdcbdcd5c,26,44),(0x27fa12b943c12e365ac9c,27,36),(0xc90cecf59abdd59c4154,28,28),(0x82243ba1a389f00d25b8,28,32),(0x27a135a51db70d35e5460,29,29),(0x1f9c5fbc58031c9bf18e8,29,34),(0x7356439e87dccceae1da8,29,35),(0x3b398bb8d9d94f54bf9e0,29,36),(0x21dfcec2aefb9848079d6,29,40),(0x3a0708cc86560a89bd8e,29,43),(0x12076f00976c7cfb9363a4,29,54),(0x583fdb39d73134db9fb94,31,44),(0xb96ab421b42d2757772e,31,50),(0xe9ddb5c3c4fce2003d8c,32,32),(0xffd1b73b3c10c00a5498,32,46),(0x1c84c93050d3a39d49b38,32,49),(0x61956c9c3b1850ef6bf10,32,54),(0x71703e644a0bddbed13dc,33,49),(0xc0f36cebaf3b2825c702,35,43),(0x152002d4caf50411c1d18,36,42),(0x687c240dee9575dc456e,37,43),(0xddf3287f25ae52fca9cd,38,40),(0x168c52311e461b0afd8f9,38,44),(0x182eef7a007c4983c718d,38,47),(0x1326520c5dae71e2d244,39,47),(0x10e7075d161ee1b00c9ef,39,50),(0x450d24925d624e410809,39,51),(0x10d106aa015d8abb7e990b,40,46),(0xcf69a6d55ef09241063,41,44),(0xe717daa97da21ac01620,41,49),(0x933fb5134a9e4b80b60,42,43),(0xa14d6ca1fae11c6b3aa,42,51),(0x4d125344fc74361211e,43,43),(0x7df605873f810d68c864,43,44),(0x1488968a050a27ec2c598,43,46),(0x1f8b7ec869605702d666d,43,51),(0xe68d9570ad9042eb2a8b9,44,53),(0x1fbf0e52db28c1c033e26f,44,54),(0xb60eca60f4a57b91850b0,46,47),(0x1b8481b559d2708ab3d7d,46,48),(0x8cb0d73c0171e1f5278e9,46,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1527 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1527

namespace W113Vega13.C04.N1529
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1529
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1529.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x959e2c75fae1a8a7b49350,0x1000210101100,[.raw 2 0x1ff775f 24 0x134020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0xf6b4bdf30241abc848ee4,0x1000200111100,[.raw 2 0x1fff55f 21 0x12c022834052e232d0129121d0a1b0219020e4111]⟩,⟨2,0x216bd4c0042e31b7fba206,0x1000100211100,[.raw 2 0x1fdfd5f 26 0x12c021933642e01e12d042b042a052901fa231e1c1e1902c513]⟩,⟨2,0x2bcc104841efbf38cd9aa,0x110210000111,[.raw 2 0x35f7fd5 32 0x2933401af3101962e062b01293224781d0a180a0e320d02ac0002c517012f02]⟩,⟨2,0x13a933407d15dee50acc06,0x1110010001211,[.raw 2 0x15f7f75 13 0x131020c041933012b01261907]⟩,⟨2,0x165d9c26d00e63df5a3018,0x110010001211,[.raw 2 0x35f7f75 24 0x131027d33322f7d2c052b012904261925280e0a0d01af13]⟩,⟨2,0xdbc101b5be9a14c2d4196,0x1110210001110,[.raw 2 0x15f7f57 8 0x130020c04013302]⟩,⟨2,0x1890dab8cb542fe9cd70c4,0x110010001121,[.raw 2 0x35f7f5d 11 0x13102192f012b01291907]⟩,⟨2,0x2dbc21dbf5077d81236e22,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13402482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x122b01963ca2af7029e70c,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0x253adae76d7ff39697eb24,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013402]⟩,⟨2,0xf2b3ba1bacce10d33cba,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013402]⟩,⟨2,0xaa98d812376f15103c060,0x11011000211,[.raw 2 0x3d75ff5 8 0x13202012c020b04]⟩,⟨2,0x6e5577f1ffb8ac29f56c,0x1001101110020,[.raw 2 0x1f5d5ff 11 0x192f012b01291907013102]⟩,⟨2,0xf7c691141deaedd9cfde4,0x1101210001,[.raw 2 0x3f5ddfd 10 0x1330201300223020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1529.length) := [(0x350fa598bc31d2ff79f822,3,38),(0x6592f939e6eef1c5c7494,10,38),(0x776bd826c1554042e91bc,10,39),(0x19ef9db493b7cf0fcc0f8,13,13),(0x1656702d443b30c78a2204,13,14),(0x3f323f96961c12fd158b0,13,43),(0x167f622708aaa848913d50,13,47),(0x3b13eedf64263e563fa20,14,14),(0x1b50e70dc71a5e8274070c,14,22),(0xe8abbefb7d0b1bd1c1b0,14,35),(0x143b2f549b56120056924,14,39),(0x2134ddf0d81248ca4e72e,14,43),(0x9d006e695809d37224d3e,14,45),(0x1cc6412d9138ef5a436646,14,47),(0x33d02acb079de28b72bd2c,15,44),(0x2f3fa186b5c7dabbf2cb14,15,52),(0x75925613888dd590f8334,16,32),(0x3c10082033bdca8fa69cd4,17,35),(0x30a2e6323e5ad0a575d85c,17,47),(0x234135929cfa2b6f5b8a34,18,18),(0x234135929cfa2b6f5b8a34,18,22),(0x18e340863e135af5496100,18,32),(0x6268f77fc7e09b1ba21150,18,35),(0x4a9eed4973ccf8900881a,18,43),(0xc2916ea2d025ef6f46b44,19,44),(0xb10ec308b709b697965060,20,35),(0x653da258169938593dca,20,43),(0xd84cd88d9df355519a998,20,46),(0xb6e740e05ae8504807c38,20,49),(0x390e72716318d4d2b1e150,20,51),(0x520b1f389d14a83b7c7ec4,20,52),(0x16fe7432a4022b1aa03cee,21,52),(0x2661e4a65c2f0ed27d8438,22,25),(0x3f8d959da2981149b8c0,22,38),(0x96a90f5978c162853dbd8,22,45),(0x9af9d84ae3e8bc7f57ce82,22,49),(0x80dc9588699584328ee2b2,23,50),(0x3db83f703144900d9730c,24,24),(0x1c9da360a1896a63c668c4,24,32),(0x14d4500e8a350474bf6f6a,24,40),(0x6b587548bb81b3ba03dd6,24,43),(0x173f625cae32efa981cd3a,24,50),(0x1e13b5391169cb694d4a2,25,47),(0x100226478355cf2506dab58,26,35),(0x1a67791a196f8964229346,27,50),(0x122ede69ba53672b57cf424,28,29),(0x4587c6a7df131389320eea,28,48),(0x22f5f92e265b9c1e7fa1a8,29,29),(0x5ea5f8294d6777f302508,29,39),(0x223ecc998054e408579b8e,29,43),(0x61461ed0ac953a9da03d8,29,45),(0x460ef4e733d95c240b5982,29,46),(0xbb0c5d6c18f3b090b0b6aa,29,51),(0x87327cf5fa33513401cdba,30,44),(0x32a4414372449d0d672818,30,50),(0x18c21f699e752162ecf5b8,31,32),(0x1d9ba48a95755e7717412a,31,51),(0x708ddb5ab3084782d8cd4,32,42),(0x79e4ebea366879f1dde98,32,48),(0x1b77e0f0b7bb79daae68a08,33,35),(0x968eaed2fd03b15185a05c,33,49),(0x2a9e2448e7d0bd0a543a98,35,38),(0x2d234f95ab9883284ee894,35,41),(0x1bd4a2d2af7070c17ebe74,35,42),(0xb9f48e3fba751d52b6f5,37,43),(0x1910c4f14270bcd5949d,38,43),(0x25cdb31afa50353a34ece,38,45),(0x11f9d394734e8b8c6b01d7,38,47),(0x14ced79cbcc2e3f8864373,38,52),(0x12a4061395147049235d9,39,43),(0xf55a2db6a69fe22818cf6,39,49),(0x6525bf637e56d0f2e575e,39,50),(0x52e96a56e2413d270571e,41,44),(0xdbaf54b435f5ae4641389,41,52),(0xa26a3c906bb044c4dbf2,42,43),(0x505ad6427e7d4bf227c51,42,45),(0xf60a6ac63040cab0f3b8d,43,44)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1529 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1529

namespace W113Vega13.C04.N1531
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1531
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1531.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3800367,0x1110210001110,[.raw 2 0x15f7f57 8 0x130020c04013302]⟩,⟨2,0xc97d118,0x1110010001112,[.raw 2 0x15f7f57 8 0x131020c04013302]⟩,⟨2,0xc519f10,0x100100111200,[.raw 2 0x37df57f 14 0x135012e012c0203080132020c04]⟩,⟨2,0x2ead26d,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013402]⟩,⟨2,0x2f33401,0x110010002111,[.raw 2 0x35f7fd5 6 0x13102012f02]⟩,⟨2,0x1234e0b,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x184c202,0x1110010201110,[.raw 2 0x15f7f57 10 0x1300223020c06013302]⟩,⟨2,0x7d12c34,0x111001020011,[.raw 2 0x357dff5 8 0x13402012c020704]⟩,⟨2,0x5afd62a,0x1010110121100,[.raw 2 0x1dd775f 10 0x12c020a020706013502]⟩,⟨2,0x6c6533,0x1210010001111,[.raw 2 0x1df7f55 12 0x131020c040135012f012e06]⟩,⟨2,0x1fa164b,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x133020c04013002]⟩,⟨2,0x3665861,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x12f02013102]⟩,⟨2,0x35d69ba,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x135020c04012e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1531.length) := [(0x719ad,0,0),(0xe3255,0,1),(0xe3245,0,2),(0xe3581,0,3),(0xe353b,0,4),(0xe3428,0,5),(0xe35c7,0,6),(0xe34d9,0,7),(0xe3503,0,8),(0xe34ca,0,9),(0xe35f7,0,10),(0xe34b4,0,11),(0xe3535,0,12),(0x71a79,1,1),(0xe35fc,1,2),(0xe3486,1,3),(0xe30b0,1,4),(0xe3539,1,5),(0xe34d0,1,6),(0xe3740,1,7),(0xe34a2,1,8),(0xe3485,1,9),(0xe3487,1,10),(0xe33ab,1,11),(0xe34ea,1,12),(0x71ae0,2,2),(0xe347c,2,3),(0xe30e6,2,4),(0xe3518,2,5),(0xe341c,2,6),(0xe34e6,2,7),(0xe3466,2,8),(0xe34b4,2,9),(0xe33f1,2,10),(0xe34a1,2,11),(0xe3582,2,12),(0x719c3,3,3),(0xe3536,3,4),(0xe33ee,3,5),(0xe33a2,3,6),(0xe33c8,3,7),(0xe33da,3,8),(0xe33c0,3,9),(0xe337e,3,10),(0xe33af,3,11),(0xe33a6,3,12),(0xde5a1c8,3,38),(0x5a107aa,3,44),(0x71bc0,4,4),(0xe351e,4,5),(0xe34a8,4,6),(0xe338c,4,7),(0xe3548,4,8),(0xe34c2,4,9),(0xe3599,4,10),(0xe35a9,4,11),(0xe32d4,4,12),(0x719ba,5,5),(0xe33f9,5,6),(0xe32f9,5,7),(0xe33ca,5,8),(0xe33d8,5,9),(0xe3411,5,10),(0xe3427,5,11),(0xe339f,5,12),(0x719bf,6,6),(0xe3342,6,7),(0xe33e3,6,8),(0xe344c,6,9),(0xe336e,6,10),(0xe3425,6,11),(0xe3434,6,12),(0x54c3da64,6,49),(0x718d2,7,7),(0xe3345,7,8),(0xe3424,7,9),(0xe3311,7,10),(0xe34e3,7,11),(0xe364a,7,12),(0xfe664ae2,7,44),(0x719f1,8,8),(0xe33db,8,9),(0xe33db,8,10),(0xe3456,8,11),(0xe3397,8,12),(0x71a0d,9,9),(0xe33f0,9,10),(0xe33aa,9,11),(0xe3400,9,12),(0x719ad,10,10),(0xe3453,10,11),(0xe334b,10,12),(0x12b1937,10,18),(0x3d88dc6,10,23),(0xf29f1ab,10,31),(0x7fbffc4c,10,45),(0xb582068a,10,46),(0x2f23e0a3,10,49),(0x6c71f94c,10,51),(0x719b2,11,11),(0xe31fd,11,12),(0x71b58,12,12),(0x111ef005,12,43),(0x14d6087a9,12,44),(0x10f65320c,12,45),(0x2911744b,12,49),(0x211f858,13,35),(0xb9d6e62,13,49),(0x521f58d,14,45),(0xc3fc100,14,47),(0x383bcd7,16,50),(0x601959,18,43),(0x7dfb0e4,18,47),(0x3b14cf0,20,35),(0xdd37717,20,50),(0x7e98190,22,25),(0x55e5ec4,23,44),(0xe93b191,24,35),(0x9a65807,24,36),(0xef08fcd,25,35),(0x16a5fc,25,39),(0x133b389,25,44),(0x12b7cfaf,29,35),(0x107f061,29,43),(0x1388b7ec,29,45),(0x72364cc,29,47),(0x196ec,32,43),(0x27fab2b,34,36),(0x213bae28,34,50),(0x38095887,35,36),(0x6095416c,35,48),(0x191eee91,35,50),(0xafcf578,36,40),(0x40d454,36,43),(0x1b97d273,36,45),(0x65af4d3b,36,46),(0x976eb56c,36,48),(0xceffecf,36,49),(0x738908ac,36,51),(0xb8c0990b,36,52),(0x320757c,36,53),(0x27d213f,38,44),(0x11be896,38,49),(0x1693b5,39,43),(0x37bd6bc,39,44),(0x3f4f095,39,49),(0x32e2a6e,39,50),(0xf6f360,39,52),(0x5f0d72,39,53),(0x4124ed9,43,46),(0x70092,43,49),(0xcfb74f,43,53),(0x48373d53,44,44),(0xb9f928af,44,49),(0x3d91831,45,48),(0x3dc3af59,46,47),(0xf99f937,47,53),(0x189986b8,48,49),(0x8deefa9,48,50),(0x7a2d1a9,48,51),(0x98705a0f,49,49),(0x2eb27201,49,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(75349,![2,21,-23,-3,1,21,-40,-23,14,14,4,7,-26]),(0x94860,![7,2,6,0,-16,-8,6,2,-8,0,0,-3,40]),(0x1d2bcf,![4,18,-6,1,6,-5,-9,-40,-5,3,-4,22,5]),(0xe445c,![40,-11,-14,-9,5,8,-12,3,-3,0,-15,-4,0]),(0x2c3da9,![2,3,-10,0,32,-1,-9,-40,0,-2,7,23,-36]),(0x11fe61,![40,21,-5,-3,1,-4,-7,-21,-8,0,-19,-11,21]),(0x130b88a,![3,-4,-2,-1,1,4,-2,2,-1,-2,4,0,1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1531 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1531

namespace W113Vega13.C04.N1532
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1532
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1532.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3093fa6ad86897d0,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013402]⟩,⟨2,0x9c566114bf9c9668,0x1110010001112,[.raw 2 0x15f7f57 8 0x131020c04013302]⟩,⟨2,0x1ef676d12aa7bd70c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13102012f02]⟩,⟨2,0x3d211618d8476c5f0,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502013402]⟩,⟨2,0x299e3035588241764,0x110010001211,[.raw 2 0x35f7f75 24 0x131027d33322f7d2c052b012904261925280e0a0d01af13]⟩,⟨2,0x1761b1249fe678904,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c0219344b336431192e322d042b04260a1c141b1419320e01e117]⟩,⟨2,0x11320573e6f7a883c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x6ed16b8508028f80,0x121001010011,[.raw 2 0x377ddf5 6 0x13402013502]⟩,⟨2,0x5c3449ae3f626f48,0x1110010201110,[.raw 2 0x15f7f57 10 0x1300223020c06013302]⟩,⟨2,0x189769207e50c86b0,0x111001020011,[.raw 2 0x357dff5 8 0x13402012c020704]⟩,⟨2,0xa178bc96447ac040,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x133020c04013002]⟩,⟨2,0x111f1d6af1d2641f0,0x1100100111200,[.raw 2 0x17df57f 8 0x12c020b04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1532.length) := [(0x97991880edc1e12c,3,38),(0xb82237b323009c3e,6,53),(0x172c2da3aacd608b0,11,32),(0xe4377c00bbc9cfa8,13,32),(0x44ae98de42dfdd98c,13,35),(0xda3f5fd4b9baa024,13,49),(0x985998bb1b1a1ef84,14,35),(0x2891098b5a34bc89a,14,45),(0xa32ddb115e970c7c,14,49),(0x34bb0c8923a639752,14,53),(0x29d402b0773767660,15,44),(0x5be239b2a9daf144c,15,49),(0x99ef3279394d33214,16,35),(0x94b5f1a8cb9836332,16,49),(0x3c07bb65ded5c49a,17,43),(0x94265e7cac1b85e0,17,53),(0x727b41e06c938ba0,18,18),(0xcc448627ca83e6c0,18,28),(0x69692bd5dfaf53d00,18,35),(0x18c4218f26d04d10,18,39),(0xc22042561b26106,18,43),(0x8a0dc63463555730,18,53),(0x14f2b085579e2804a,22,49),(0x397f9e1ab907939cc,23,35),(0x1350ac2df233ba6ea,23,49),(0x49cf23a06386e5896,23,53),(0x50bb4ebea56091978,24,35),(0x27d65cf16ffbdf86,24,43),(0x1370e1dc50362cfec,24,45),(0x38b0d07fc76c42cbc,24,47),(0x218485a1a1b0cc848,25,25),(0x6113eb262504664b8,25,44),(0x2f7c7c429b781bc00,25,50),(0x98d11f2ffbe374962,25,53),(0x20294e3f24053fad4,27,45),(0xdc797c55eb75b21e0,28,36),(0x15bccbecb5fdd74b8,29,29),(0x6d6370e841e890fe8,29,35),(0x19709eef03b222100,29,36),(0x32ffc534d7dc7c66,29,43),(0x47bb9a67889d31f58,29,45),(0x2a6228198e27d56a0,29,46),(0x377152d7e127c8484,29,51),(0x274050f7aad3d1dac,31,35),(0x948dc85fe9047eb2,31,53),(0x15d20b2e115a8c50,32,38),(0xd7cbc4a0dd76d2c,32,39),(0x30f0021adeb82f1a0,32,48),(0x237d97b705147b6c,33,35),(0x11caf359db858d74a,33,49),(0x10542b69f62847dc0,34,36),(0x17456e465b0435003c,34,51),(0x5457fab0c8f4d0e2,35,42),(0x9b7a7e6ce6f5162b4,35,44),(0x10542b69f62847dc0,36,36),(0xfb1588c359efb576,36,43),(0x59704b7754d345150,36,46),(0x9838dfea8723ec9,37,43),(0x354494eb864f2e5,38,43),(0x725dbb9f1191ca85,38,44),(0x1cadbf7e5a5892de1,38,47),(0x85879cffbfdc293,39,43),(0x109ea56b41c3923ff,39,53),(0x25a60575a40da16,41,43),(0x90fb8b1c26f53d3,42,43),(0x50f74fb2c68b3312,43,44),(0x59ac2d780f472b78,43,46),(0x88903ba802188392,43,48),(0x5313b9eb1277d25ce,44,44),(0x3f86d8e2c6152fc0d,44,49),(0x38fa5d81b11d2257f,44,53),(0xb96cae8aedfaeba67,45,50),(0x6c290c39215e8dc0c,45,51),(0xcbf2a597595469cc2,46,47),(0x61ad18f8cc7029cd6,46,51),(0x1745913965156f7399,46,53),(0x193298cbbba3230ab4,48,51),(0x17b328b1dc9d24e018,48,52),(0x10a5122895febd04b9,49,53),(0x51975f445a417f03a,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1532 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1532

namespace W113Vega13.C04.N1536
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1536.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x26346af7aab52b126ebe410,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302012f02]⟩,⟨2,0x1d4f40a5670b7f53da3ac4c,0x110011000211,[.raw 2 0x35f5ff5 8 0x13302012c020904]⟩,⟨2,0x67ce983bf6aa13929713860,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1340133013206012802]⟩,⟨2,0x906543731f03dcedd4b7944,0x1000100211100,[.raw 2 0x1fdfd5f 31 0x12c021935193201fa2e03f42d082b0b2a072904a6231e1d501c6e1905ee17]⟩,⟨2,0xf5719e219baa1e825d46bc,0x110010001121,[.raw 2 0x35f7f5d 11 0x13102192f012b01291907]⟩,⟨2,0x1316bc7f508b210bf53a850,0x1101111200,[.raw 2 0x3f5d57f 15 0x12b19280126190701340133013206]⟩,⟨2,0x7ac4e4df4db852430264054,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13502072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x13df5db3535fa3f68d611f0,0x1110010200110,[.raw 2 0x15f7fd7 32 0x64354b344b33029332642e082b032701c82328150a100a0e500d02ac19012802]⟩,⟨2,0x31eb55b80622736f0337724,0x10210101100,[.raw 2 0x3df775f 31 0x1350201af32072b0421021f461d04184617021406130212480e040d01be19]⟩,⟨2,0x4cf5ba3bf758f9737d616c,0x11011200111,[.raw 2 0x3d75fd5 33 0x1af3519344b33192e322d0b2b01266e1c0a1b5a1914183c15280e02de1b013202]⟩,⟨2,0x179095395cd91ca47766f00,0x100101111200,[.raw 2 0x37dd57f 15 0x19331932012b19280126190b013402]⟩,⟨2,0x2dc548153ac970cd25c4984,0x2100100111000,[.raw 2 0x37df57f 10 0x1320201340133012f06]⟩,⟨2,0xbe69bd379d4751e14620c8,0x1100200111000,[.raw 2 0x17ff57f 26 0x132027d351934062b01260a1f3c1d0a1b3c170a15280e01af15]⟩,⟨2,0x9ac8617d372b49caca84c,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15013502]⟩,⟨2,0x37de6fbefa7ff22a2549038,0x1101201010011,[.raw 2 0x177ddf5 31 0x1af32072b0421021f461d04184617021406130212480e040d01be19013502]⟩,⟨2,0x112f4878d9176d69eea2604,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0x66a1ff2f90a5a0576ba5ac,0x100101111002,[.raw 2 0x37dd57f 10 0x1330132012806013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1536.length) := [(0x21ea95743f731e8543c3e970,10,24),(0x15cd80ce4d7737a0bbfa00c,13,13),(0x5b0f260b055a0800a5c0488,13,22),(0x359c6f7fd200d609e9695e8,13,33),(0x56c7bb8bbd2283f2db3ec0,13,39),(0x301988d346dd751214614f8,14,14),(0x7ca076e63d067fb98819e4,14,43),(0x13ac5406b07c65f515160c8,14,45),(0x15635fd670b39211267c46,15,43),(0x58f7bb92e6219604ca47ef8,15,53),(0x5283be82fc3da1ebc78880,16,29),(0xa2bc90f56c23e01b24fdee,16,43),(0x500a5ae019d091d3a72a260,16,49),(0x47f1e72f8eab9c0e92db70,17,29),(0x663f02a40b5b0f4a97c4a6,17,43),(0x5613c592a769abb11a33a64,17,45),(0xa6b9fc47b8eecc2dc48a8f8,17,50),(0x885767c102e3243426ce35c,18,18),(0x110de752efd6c531055cd26,18,43),(0x5bd78e74c27d7b19795378,18,45),(0x4490743a04216a0ad227fc,18,50),(0x20ea532818de62332d70e50,19,29),(0x9fa4822973ef067223bd08,19,43),(0xdd3ed78d2a9feb360010f8c,19,50),(0x3a89b348e37615257e294,20,43),(0xd3b7bf615f917d7fd64a8,21,24),(0x84c13bdeae3c6403fd28040,22,23),(0x24e505784cd1c17ece12de0,22,24),(0x97db8051889c57708d8ec0,22,31),(0x6590b7fe88486f5e70eedc,22,43),(0xf731ba175b0dbd544d51fc8,22,49),(0x57c410bc5dbc8b130dcced0,23,25),(0xba04f6c4e181ccf55716d8,23,28),(0xa110c1b3b47873c9de9a180,23,35),(0x50fdb5b29aeda05cd5eb6b0,24,29),(0x610b0087497f4a77435d90,24,32),(0x9bb1f2f8c31c012319e10b8,24,35),(0xf99609a1a0186e6bd1cc20,24,47),(0x3b4d46c13aa9f8993c8edd0,25,25),(0x587770cafc191d49bc71338,25,33),(0x2697656c96d70e879796e8,25,38),(0x7c2b84dccfa5e64a18234c,26,43),(0x72edfc9fb15e2b5bf8bec94,26,45),(0xcbc07c626b9860e0167da70,26,50),(0x72503b5dc3929923e825268,28,29),(0x4bb08d7730f25ef53b30be8,28,31),(0x75f14507fda6eebabd20b4c,28,50),(0x3ee06305a4c7ca48c684f8,29,30),(0x224cd7be2f2e13f79bf5df8,29,33),(0x2bfa0f4661b07d66cc25d8,29,39),(0x407a057fb01cb722e1acf4,29,42),(0x54690e52c8193090523f508,31,32),(0x183a6e3d3852a9d35fe910,31,53),(0x6aa1f4231a20101794608,32,41),(0xf4652ab9599e863bf5f4a90,32,48),(0x8571cd64615f87c32d32c,33,43),(0x87461cd28ae6e5b047b8770,33,45),(0xae399c9aafb1777cfed778,33,48),(0x3d386b62bd149684807aad4,33,49),(0x3cdeebd1f8d0a649ebbcaec,33,53),(0x282e42fb74551a58cb5bee0,35,38),(0x29118bd46ca39a09effca60,35,42),(0x10846a2c46491a0b94c519c,38,47),(0x114252569a2b7a4a704ac1c,38,53),(0x1d86b96bf1ae577e96ea418,39,40),(0xc3a83c484dd732fa41ea5,39,43),(0x13e8ed8578b1f4889962f88,39,52),(0x269851364912f100e0c2618,40,41),(0xcd076552ae09503ca25fa,41,44),(0xbef2c2b208689b0a1be99a,41,49),(0x3c1343cf7b4556a667b662,41,53),(0x161be58aa22c458124a3dc,42,43),(0x5c8e17577858143a1a89a2,42,49),(0x2fc0287e2274f52d621920,42,51),(0x155a707fe852f80f587ef649,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1536 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1536

namespace W113Vega13.C04.N1538
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1538
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1538.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x71e77,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1340133013206012802]⟩,⟨2,48761,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302012f02]⟩,⟨2,6941,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1340133013206012f02]⟩,⟨2,0x2d085,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020136020704]⟩,⟨2,23149,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013602]⟩,⟨2,37972,0x1011010000211,[.raw 2 0x1d77ff5 15 0x1340219331932012b19280126190b]⟩,⟨2,70572,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x135020131012f012e06]⟩,⟨2,0x1da92,0x100101111200,[.raw 2 0x37dd57f 15 0x19331932012b19280126190b013402]⟩,⟨2,40112,0x111001020011,[.raw 2 0x357dff5 8 0x13602012c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1538.length) := [(2905,0,0),(5957,0,1),(5996,0,2),(5677,0,3),(5786,0,4),(5570,0,5),(5813,0,6),(6552,0,7),(4935,0,8),(5520,0,9),(5421,0,10),(5360,0,11),(6705,0,12),(0xe415f,0,50),(3077,1,1),(6609,1,2),(6326,1,3),(5361,1,4),(5301,1,5),(5246,1,6),(5293,1,7),(5210,1,8),(5213,1,9),(5156,1,10),(5427,1,11),(5610,1,12),(3413,2,2),(5847,2,3),(5183,2,4),(5328,2,5),(5136,2,6),(5110,2,7),(5530,2,8),(5414,2,9),(5144,2,10),(5047,2,11),(5133,2,12),(2327,3,3),(5306,3,4),(5729,3,5),(5545,3,6),(4935,3,7),(6747,3,8),(6563,3,9),(5911,3,10),(5480,3,11),(4734,3,12),(0x2a7cc,3,25),(0x41ae18,3,52),(2904,4,4),(5760,4,5),(6013,4,6),(5360,4,7),(6212,4,8),(6014,4,9),(6042,4,10),(6195,4,11),(5579,4,12),(0x5081f,4,36),(2842,5,5),(5871,5,6),(5214,5,7),(6024,5,8),(5869,5,9),(6010,5,10),(6524,5,11),(5875,5,12),(3024,6,6),(5757,6,7),(5956,6,8),(5746,6,9),(6011,6,10),(6106,6,11),(5740,6,12),(0xb4de3,6,45),(2455,7,7),(6145,7,8),(6680,7,9),(5662,7,10),(6224,7,11),(6719,7,12),(0x25d002,7,36),(2602,8,8),(4955,8,9),(6031,8,10),(6535,8,11),(6088,8,12),(2792,9,9),(5673,9,10),(5854,9,11),(6955,9,12),(3082,10,10),(6360,10,11),(5523,10,12),(0x139e1a,10,24),(0x1085ea,10,25),(0xbeab1,10,29),(0x70931d,10,40),(0x1b8657,10,45),(0x4f3d99,10,46),(0x159658,10,49),(0x2e9322,10,51),(0x8cf15,10,52),(0xe34a4,10,53),(0x1637bc,10,54),(2740,11,11),(4415,11,12),(11497,11,43),(3121,12,12),(49202,13,40),(82429,13,44),(0x2845e,13,47),(45008,14,43),(30224,15,43),(3265,16,43),(20089,19,43),(0x1c4b9,22,25),(7075,22,43),(0x40d48,22,48),(0x18a5c,22,52),(0x87ef2,24,36),(0x984c9,25,36),(0x948ab,25,40),(0x44bda,25,45),(0x7dfb4,25,47),(8726,27,43),(7467,28,43),(0x20a9a,29,35),(0x55d8e,29,36),(8042,29,43),(0xe4a78,29,45),(5130,30,43),(0xd8c17,32,36),(0x3625d,35,48),(0xea691,35,49),(0xcf407,35,50),(0x169504,35,52),(0xb7816,36,40),(0x10c8c0,36,45),(0x7b9dd,36,48),(0x162304,36,49),(0x8a72b,36,50),(127,38,43),(15259,39,40),(76227,39,44),(28598,39,49),(0x1cbc4a,40,45),(0x85a92,40,48),(0x41c9f1,40,50),(470,41,43),(12656,43,45),(0xd5162,44,48),(0x93701,44,49),(0x7e6a9,44,50),(0x13654b,45,45),(0x134876,45,46),(0x8acaf,45,47),(0x43322,45,52),(0x33aa9,47,48),(0x48b86,49,49),(0x3b71e,49,50),(0xa5e22,49,52),(0x5ed1b,50,51),(0xeeaf2,50,52),(7083,50,53),(0x1b3b7b,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(21185,![2,1,-2,-2,-2,2,-4,-3,2,3,0,1,-2]),(509,![21,2,-6,-40,15,-2,27,-3,12,-21,6,-2,-28]),(2748,![36,5,-2,-25,-9,-8,-3,28,-8,23,-18,-40,33]),(61679,![0,0,0,0,1,2,0,4,-1,-1,0,-3,-1]),(688,![4,-4,-1,-5,-10,-16,-3,-40,7,7,0,30,10]),(3381,![3,4,-4,-1,3,1,-1,-2,-2,-2,0,0,2]),(1636,![25,6,-10,-40,-7,0,2,-5,28,28,0,-25,-20])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1538 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1538

namespace W113Vega13.C04.N1539
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1539
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1539.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x8a41f07196c2418bd5b34,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1340133013206012802]⟩,⟨2,0x1176907d6bb3abd2a127e,0x110011000211,[.raw 2 0x35f5ff5 8 0x13302012c020904]⟩,⟨2,0xbcdd4715be874556404b0,0x1000200111100,[.raw 2 0x1fff55f 26 0x12c0201c836192e01af2d012a04295a1d321b0a190a0d02c513]⟩,⟨2,0x17d73917c85bbdaec9908,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x12c02642e01c82d032b042a0429192801fa230a1d141c1e1902ac15]⟩,⟨2,0x30b68caae3c827d0acd38,0x2010110101100,[.raw 2 0x3dd775f 8 0x136020a04013502]⟩,⟨2,0x2d2014ad888148382d481e,0x1000210101100,[.raw 2 0x1ff775f 24 0x136020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x28618d9f2fc15d1bf17a0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302012f02]⟩,⟨2,0xf0879d561dcb9c893043c,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13602482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117]⟩,⟨2,0x491ac645cda2f9e80d1ca,0x110011000112,[.raw 2 0x35f5fd7 10 0x1330201340132012806]⟩,⟨2,0xa47db3b9ba0b04dfd394e,0x1011010000211,[.raw 2 0x1d77ff5 15 0x1340219331932012b19280126190b]⟩,⟨2,0x668c7e4a0efab9a55a1ee,0x1110010200110,[.raw 2 0x15f7fd7 39 0x1af3601af3401af3302f73201c82e0f2b0329072704a6230a150a10780d02de0a04bf1b012802]⟩,⟨2,0x121f3e502c63dbd18d2a0,0x210010001111,[.raw 2 0x3df7f55 10 0x131020135012f012e06]⟩,⟨2,0x278e075365dff19fc0346,0x210110100100,[.raw 2 0x3dd77df 10 0x12e0201350131012f06]⟩,⟨2,0x11bd182109cb6cbffd710,0x1201001010011,[.raw 2 0x1f7ddf5 23 0x135020a3605320a31142e0a2d0420021c021802142313]⟩,⟨2,0x3cb7ad618f49c74f636b2,0x100101111200,[.raw 2 0x37dd57f 15 0x19331932012b19280126190b013402]⟩,⟨2,0x59ea4ec147a1284564df2,0x111001010211,[.raw 2 0x357ddf5 27 0x3235323419331931012b1928012632231420141d0a184b17013602]⟩,⟨2,0x2319784714193b17c09c4,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013602]⟩,⟨2,0x10a57abb55a13cac243f8,0x210011000111,[.raw 2 0x3df5fd5 8 0x133020132020904]⟩,⟨2,0x60d911db697937f0eb2f8,0x2011011000111,[.raw 2 0x3d75fd5 8 0x134020604013202]⟩,⟨2,0x2ba17a101c91c7a7c1e70,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0x5b31367c0925d0b48a780,0x2100101111000,[.raw 2 0x37dd57f 8 0x132020604013402]⟩,⟨2,0x52ac5a0e2cfe13033176,0x1101211001,[.raw 2 0x3f5dd7d 39 0x1280201af3601af3401af3302f73201c82e0f2b0329072704a6230a150a10780d02de0a04bf1b]⟩,⟨2,0x74f4b6348e747fa000ace,0x1201001011011,[.raw 2 0x1f7dd75 10 0x1350131012f06012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1539.length) := [(0x8c287b1a1c9f38da0,3,38),(0x58d326f0601d97c2580a0,10,42),(0x81fd042c011797bbed7cc,13,13),(0x2a94ceb5b003fddc5a4c,13,14),(0x1df01608d5f6a0416aefc,13,25),(0xd7b6fb9b01c54e595868,13,38),(0x9eb0e994e9660944b9bc,14,14),(0xae30bd20d188ee367e72,14,43),(0xe07706c8774ff4aabe54,15,32),(0x16684fd29a82af330e7946,15,44),(0x33340f8254b35d0edecb8e,15,49),(0xcdc852e5fe1296efd3eee,15,54),(0x28ee035c901dad6bafa86,16,43),(0xa26e0ced99d90eff5c53a,16,44),(0x8876e2bb1937e6d4a146,17,43),(0x674be7c9d5ef4fb5b8e64,17,45),(0x21c21a9e954723e3a0c366,17,47),(0x1f86cda1698c3e44bfc2cc,17,50),(0x8d47c3ee5df2aa0f690f0,18,22),(0x1a5539053df6283c8dea1e,18,50),(0x60636b61d6d069d49d7bc,18,53),(0x1c8c1ad7b1c389dfe2ef4,19,43),(0x645947ee2715555c38a04,20,49),(0xa86723f740f47489abdfc,22,23),(0xf017b133fb389bbcad074,22,26),(0x20abc36b805a14e3cf47c0,22,49),(0xcb90b4ba7d1d4cf26d43e,23,40),(0x4bfd2a15e4bc3c17cad50,24,25),(0x80ae383577824f4ce0b64,24,32),(0x62c8d9a2888a21c07a98,25,33),(0x7b3627f5adb1412e475c,25,38),(0x1e15933e538eaa1426f980,25,52),(0xb96a144ae3f73951f9838,26,49),(0xd9839c100ebe72b4a1272,27,45),(0x34546a8a9a75ec0d8ec3d0,28,29),(0x10b3123a3d0a8717bc6b0,28,43),(0x28654e00ed533917e6973c,29,29),(0x5844640eb43e8a5dbc4c8,29,30),(0x20e27edf6a56c036014316,29,40),(0x3dca40c9c2a4fd92a657c,29,43),(0x2c4cc0001f82a2c6970c90,29,46),(0x2190c2e78a9c0dafd88110,31,32),(0x1344a8b24ee569ff70ddc,32,33),(0x15a3e52b17babbaa4504a,32,38),(0x240c5dd2a03356892c8d0,32,41),(0x8a725f5bd65017bf25ac,32,43),(0x898a00925a3b8dbcda50bc,33,35),(0x33052005183c263f6c40,33,43),(0x5e19e4ea6bbd6a82776b6,33,49),(0xf7586a2c88f95732f05da,35,38),(0x1a330eef1c1308c1850a54,35,41),(0x2c4cd77ee8e68dd159774,35,42),(0x3308427afd90e1d7ca8f,38,43),(0xacbc7adef7c1be7fbc10,38,44),(0x642cfa0b74dc594ec9b5,38,49),(0x4b383920e20182a18ea32,38,54),(0x299e9d68b8d8c182464d0,39,40),(0x54c12cd72d3b2310876,39,43),(0x2665559deef4a00b63ea8,39,49),(0x24183712d73bf5678c5dc,39,52),(0x71bdb4a8116d4f4758033,40,41),(0x287997b8213f3ed630a5e,41,49),(0xe06fc5034c135d89d20ff,41,54),(0x3f375d49d756ecc472ab,42,43),(0x12e354d52c88ccf9a0258,42,45),(0x1ca00f684b4bc870382e9,42,49),(0xb07a206ad41647bc1c5d,42,52),(0x4030b719d025abe6962,43,43),(0x5071158b03dcd77dd52e55,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1539 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1539

namespace W113Vega13.C04.N1543
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1543
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1543.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2cef29b488348b1a9c6176c,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c021e361e31142e0a2d012b23280a230a1d081c06190c18200e5a19]⟩,⟨2,0xc92fcc7f672628c82ad5ca8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302012f02]⟩,⟨2,0xc5f8714f0023af0c7dd056c,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c0205360531021d021c02190218020d0a0f]⟩,⟨2,0x76af9ab2bbeb100e759cdc,0x110010002111,[.raw 2 0x35f7fd5 6 0x13102012f02]⟩,⟨2,0x3d0fdca64719d5671c16d8,0x1110012000110,[.raw 2 0x15f7fd7 8 0x136020c04012802]⟩,⟨2,0x4733649da7c50f206397550,0x100101211000,[.raw 2 0x37ddd7f 17 0x13402052e052c021d02190416020e0a0d]⟩,⟨2,0x3f7f35bff70437b19f38ee0,0x1110010200110,[.raw 2 0x15f7fd7 29 0x553601b4325f2e042b1423221626150610020f020e280d01c817012802]⟩,⟨2,0x43b84a961adcd001a8ba5c4,0x1102111001,[.raw 2 0x3f5f57d 8 0x128020136020c04]⟩,⟨2,0x581be085bfbc64854b7cb9c,0x110100201100,[.raw 2 0x35dff5f 24 0x1370203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0xc7c4316e20abe0411802d0,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52e052c021d02190416020e0a0d013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1543.length) := [(0x5d6d6e0f92cd44622890d4,10,42),(0x9710ccc1d5106b4f7ba648,12,38),(0x32e3c99a73e072e4b976ba8,13,47),(0x25b387ab871f0254c43d464,13,50),(0x619d926e40c3ea470b67688,14,14),(0x4b4b7dbd0fc7c3d4dd74a8,14,43),(0x1c0224c3df4eda30e1d1a8,14,47),(0x112a14c9c91a53f4160112c8,14,50),(0x1251dfba1535c4dbe9f99c0,15,43),(0x16b58e10cc5379c517d44474,15,53),(0x7b0a8c55c3093b27b1284e,16,43),(0x66704865020953df18195c,17,43),(0x11f30a93c184247dcff607e8,17,55),(0x31c302335c0837bf72cfb0,18,43),(0x116cbc1c69e91e13d8bc8c94,18,47),(0x16effe6bede280631e481e24,18,50),(0x7a5e9670e8911845bfe624,19,43),(0xf67d86ee3430c1bb06d2a10,20,40),(0x4b74067cc01ebb9689f5698,20,46),(0xb7156d9906b2d6a457b287c,20,49),(0x4c5fc716fbf27d4e7e366d8,21,24),(0x14928cb6545c649b5b94a98,22,22),(0x18b088279df9f2e07abba68,22,24),(0x26488932b2e13972f603cf8,23,23),(0xc9903fce281bc443e795ad8,23,25),(0xaf23239b176b7ac8a465e2c,23,40),(0x3c3e34197435dee4ed8ee4,23,43),(0xe246dec15322711b9346f8c,23,46),(0x5e96e2d33f3968e79efae48,23,54),(0xbc6e6957bdef49d4228efd8,24,36),(0xcec40056f8879e84006a26,24,43),(0x7430ea3451179966d1bcb94,24,54),(0x11c7a0478ed5891f7983bd4,25,36),(0xf0d1eb2d84b5c281e1d61a,25,43),(0x17702b944e9f85646326253c,26,36),(0xfd243784a10b5499280d598,26,53),(0x1b2e929e7b879591363b6354,26,55),(0x7dc39e4e1c961c9b09e68d8,27,36),(0x230668977af030e54156f54,27,40),(0x2c63c2042d46fea2e6eb940,27,55),(0x4ddd3e94082cfef93d24988,28,29),(0xf3bd877f2ec743de321e87c,28,50),(0x512d79903f3e57f59a4aa04,28,55),(0x4d31be787c69e88a987ac90,29,30),(0xbd60e220a5f4d7d9928a5c,29,39),(0x475872e7a476230a1a404a0,29,40),(0x4d44710a29c52541abdb34,29,41),(0x1f1358ca1dcd7b3ab757e9c,29,45),(0x6be3e6a6824ff01ddc0b984,30,36),(0x42d7c586480c4186675fd40,30,44),(0xb11631c20ea1880b0ccfd90,30,53),(0x20d53256247b8f26c4d1a40,31,31),(0x8d29fb30f0dc666e9f3ba4,31,40),(0xb6fa983e9c81663e83222f8,31,46),(0x3224f0565d536a44d60a5f4,31,49),(0x3a57325e2239087d7ef24,31,54),(0x154e553c0d773ca33268bd08,32,36),(0x1186e62b9d4abbb379067500,32,50),(0x7306547f97657cb830592cc,33,49),(0x10200c66c156a11c0504d01c,33,54),(0x1c0623645779a2d722343ac,35,39),(0x1ed7a80bd7277b919c44be0,35,42),(0x20375fe37733d583a5c37e06,36,46),(0xf2675f86f786cb691783e4,38,44),(0x30e936ecf56dd838fff4f4,38,53),(0xd097fa86a324c9f81523e4,38,54),(0x20472f2159b2a3a86f3f348,38,55),(0x11c6bdb43afd58deff06fe0,39,44),(0x6b6b997f1a569f87f878a2,39,47),(0x56134010576f4699d69ed4,39,53),(0x157d3b1e499baccc678ffe6,39,54),(0x33fd769307976eece39970,39,55),(0x1a18066d203aaba84958cda,41,53),(0xe28633b8a32ece48b90bb,42,43),(0x10b5b0a3ee4a76e67f5c474,42,53),(0x26edceb5b5a0b230296ee4c,42,54),(0x165c6336938f8e9ec17a288,42,55),(0x9c1dc90097fe84c621681,43,43),(0x109c9e8c8ff7260ac162eac,43,50),(0xe500da8117660afe31db930,44,54),(0x10018cd2cbe0c35915dc42a,45,50),(0x20be10201a903d6c6e2121aa,46,46)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1543 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1543

namespace W113Vega13.C04.N1546
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1546
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1546.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xe0e274374245d69f830,0x1110010002110,[.raw 2 0x15f7fd7 10 0x1390136013206012802]⟩,⟨2,0xab33d67e855b9b49bc8,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c0205360531021d021c02190218020d0a0f]⟩,⟨2,0x74bd42033edb15045c8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302012f02]⟩,⟨2,0x1a4b528cc3346e58a20,0x1110012000110,[.raw 2 0x15f7fd7 8 0x136020c04012802]⟩,⟨2,0xab6469fe04dc88fdbb0,0x100101211000,[.raw 2 0x37ddd7f 11 0x134021938012b01291907]⟩,⟨2,0x733991811da4607c0d8,0x1011010200111,[.raw 2 0x1d77fd5 11 0x1938012b01291907013402]⟩,⟨2,0xd51871d40576cc0178,0x1001100111201,[.raw 2 0x1f5f57d 23 0x1e38232c012b0c1d021b021a0a180c1232003c13013602]⟩,⟨2,0x13afb07573babafbd98,0x1001120111001,[.raw 2 0x1f5f57d 14 0x13901370132012e01280a013602]⟩,⟨2,0xa65c7a0e134d2c358,0x1001021010011,[.raw 2 0x1f7ddf5 13 0x13702013801340130012e0209]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1546.length) := [(0xf143b2a9fe1cd645460,10,24),(0x21fb483c817f0bfdf9f0,10,26),(0x433f966a9d9538412a0,10,27),(0x1f5e765f28f81aea04f0,10,31),(0xc19f69839b2d5c42c20,10,33),(0xb208e8a00ffe67d84b18,10,46),(0x1753b895dee8b9ef1ac,13,43),(0x398d0fa2ed4a738dee0,13,54),(0xbc9579fe3cafcbe6000,14,40),(0x21541cd7fecb48ee2ce,14,43),(0x4fdf359ba68994b8190,14,47),(0xcbdbb71cc1805760724,15,36),(0x151158ef82408a62b5e,15,43),(0x945de5b2d269f3f4c08,15,53),(0xe528c2b317b9342c18,16,43),(0x1c58ab5acceece6dc950,17,50),(0x5ac4a97bf8590a5fa78,18,47),(0x110bb80cd6a40003cd0,20,24),(0x3e0c553b77ae8b249a0,20,29),(0x179cbfb1409b241f5fc,20,43),(0x123fec5eede8966e0c58,20,46),(0x9681d6de7cee9f7890,20,49),(0x14960d76cda1b6094f08,20,55),(0xcc555dc01569c514698,20,56),(0xee820ad6c540116cfe8,21,53),(0x1416d16975572591030,22,29),(0x9d757a56012f8af0b6,22,43),(0x132deae118cfa6908e90,22,46),(0xb9775ef37d9444ea68,23,53),(0x306290e9dace39ea992c,24,36),(0x4ff012fb73cda597470,24,47),(0x234b25f5e9d086653734,25,36),(0x22220b0c4da11b83418,26,53),(0x2441a0697e501e7d2c4,27,36),(0x81d263b3a1b8064080,27,53),(0x155229ed863d5998620,28,29),(0x145b6f0c8303ebf53540,28,50),(0x60f2cbdbc5891861a50,29,29),(0x185b18646949602af0,29,31),(0x66da80bfd4a6f524688,29,40),(0x5086ab6230151ad73e,29,43),(0x18017d1076ecc401c6c8,29,45),(0xba11bf39c8c29c58ec0,29,46),(0x41d7e73ce66d724a4d0,29,49),(0x1adb439332c247c938e0,29,52),(0x3ee121cb1eed4b938,31,53),(0xe325234ec2896696d20,31,54),(0x4a1209ebf62542b3ba,32,43),(0x8888631a2cd79bb5b20,33,36),(0x18e861d2e8b558780ce,36,41),(0x5adfdcb3e17cf0ec2b0,36,46),(0x4b45f33716d983836466,36,51),(0x1d4144f0c7d96f216d4,38,40),(0x59fd5b9b4689ec0ca,38,43),(0x3a60d72b45416f07aec,38,52),(0x225a45860a2aff4b8f8,38,54),(0x4961c403cb2a6970e0,39,45),(0x36e9a1c6823a1af898,39,50),(0x7fe30e61d196c3cce8,39,54),(0x132641920957ae50f840,40,44),(0x4373a15710f7c68dedd8,40,46),(0x3308ec69ff4d03753ba4,40,57),(0x40b35a29d41ab6c368c,41,53),(0x133d3a5bf384c4f6658,41,54),(0x31e34e7751c1804ec,42,54),(0x1629c7cbb1e65df396,43,43),(0x14c56ce8a99c4437217,43,44),(0x39fd95d5ef36e569245,43,50),(0x66416320ec9c09e084,43,53),(0x24ac91cb207f49f98690,44,48),(0x914a38642192ee673ac,44,49),(0x36c8c2903ebb21ddead8,45,50),(0xf831c04eefa6655acdc,45,57),(0xd7608d15e63d0a0c630,46,46),(0x5803e786723aed91668,47,49),(0x3202338db1fc6e112e90,48,49),(0xb00348be204414ef668,48,57),(0x9fd9bafc2ba4aff994c,50,50),(0x1c35b8a67f322a883e34,52,57),(0x1b4e219bcff4859a3498,53,53),(0x35bd0641bbcd037925a4,53,56),(0x15090cd9f12b7f45bfc8,53,57),(0x33e057b10ef8297db70,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1546 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1546

namespace W113Vega13.C04.N1547
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1547
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1547.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x18b4ea333334a5c821a974,0x110010002111,[.raw 2 0x35f7fd5 6 0x13102012f02]⟩,⟨2,0xaca490d80152cff2277ce,0x110020001111,[.raw 2 0x35fff55 10 0x131020137012f012e06]⟩,⟨2,0x8b928f05bb5d140fab94d0,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c0205360531021d021c02190218020d0a0f]⟩,⟨2,0x1091903ec94868e4655d18,0x1210010001111,[.raw 2 0x1df7f55 10 0x131020c040139020904]⟩,⟨2,0x41cee185a3bfb125453380,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302012f02]⟩,⟨2,0xd2c1e00082db6803d8326,0x1110012000110,[.raw 2 0x15f7fd7 8 0x136020c04012802]⟩,⟨2,0x2bce6b7702519887c2dcba,0x1011010201110,[.raw 2 0x1d77f57 31 0x4b38323664351932192f042b0327012601c823321432090293170139020004]⟩,⟨2,0x4e7b19c1eef6bfa1a9ae66,0x100101211000,[.raw 2 0x37ddd7f 11 0x134021938012b01291907]⟩,⟨2,0x16cbb89d25b520b406b606,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02013302]⟩,⟨2,0x8c58afe47425aa18846fe,0x1011010200111,[.raw 2 0x1d77fd5 11 0x1938012b01291907013402]⟩,⟨2,0xff824c115fa8214adc84a,0x100101210001,[.raw 2 0x37dddfd 31 0x1390200044b38323664351932192f042b0327012601c82332143209029317]⟩,⟨2,0x63a9f778b7bd943fb3da,0x110100121100,[.raw 2 0x35df75f 31 0x19380a3523321931142e0a2c012b0a2314221c20121d0a18020d5a1b013702]⟩,⟨2,0x1424343da15be335a07c78,0x100101020110,[.raw 2 0x37ddfd7 33 0xf390a370a360f3405320531142c012b041f0a1d0618080e231901390138013506]⟩,⟨2,0x100cd5ca5a0650c18fa14a,0x1001021110001,[.raw 2 0x1f7d5fd 10 0x1390138013706013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1547.length) := [(0x5da7fde2f39f001c606c48,10,24),(0x42734ece4b009d5675672,13,43),(0xe7bc45d3789921638b8a4,14,14),(0x826ce89240cb903775d4e,14,43),(0x1fa718368814c5496a8054,14,45),(0xb417df151cefd3add406d6,14,50),(0x42c703d453b995c2786a8,15,36),(0x471fb30eb84398739640f8,15,49),(0x12ceb0bad0e7efe7bad196,15,53),(0x21df9eede2a5d6e8ae468a,16,49),(0x520121c92e64b7667bcc1e,16,53),(0x1487ce7f5411fd6523f256e,17,50),(0x5308247d0cce85eb52e38,20,22),(0x5da96fa629c1d871a6456c,20,40),(0xe982f07f0b2b179ca9b34,20,43),(0x98c0031b687b18592bdc80,20,46),(0x926d26ffbfb2236a7a0406,20,53),(0x6cae5d1df2dc66445ef7ee,20,54),(0xffcde859174f152392dde0,20,56),(0xcb296b417efa047cf79b26,20,57),(0x3436c84f4b99e6136fc3c,22,22),(0x428613d28bd51d1d7c3504,22,24),(0xa5f39a74ee6ff4d0a20090,22,53),(0x7084f4884c455b98da226,23,46),(0x2f4b43f84bb06a85cae854,23,54),(0x7495668dde46c206151ce2,23,57),(0x30feb7aae3d515f86f8c,24,29),(0xc190633aa1ac66dc85079c,24,36),(0x3f7b2402f78d0e719b2ba8,24,40),(0x3860149c0bc39296bd790,24,43),(0x1891de6d86a8c1f6bc2b8f0,26,36),(0xd0fb038a26372d6965768,27,29),(0x1b4fd8ab97937f8c63eae,27,57),(0x4106b3385bdd263fc6bc0,28,29),(0x104cca44cf94856fb418834,28,50),(0xfa31a3a141bb1135b8128,29,29),(0x3ae749e1822dbd8d824248,29,30),(0x16ef44cf053e6a01c977a,29,39),(0xf2ac01d9fa5a36004a3d72,29,40),(0x17519d7b04177123bbfcc,29,41),(0x4be8c87fbd07685fde5ae,29,43),(0x875ecbe7472c6d61d8b9e6,29,45),(0x4e1d7ef7ac60ada287325c,29,46),(0x64ce2c74ead94a10c8a3a,29,57),(0x289e71fae3483167040d4c,31,31),(0x1e369a1ba2075cf0e24e78,31,36),(0x7142750c13609d0cf4d13c,31,46),(0x10e9f4d5ccf44106c11060,32,36),(0x912d5c8e6fc477e9e81a68,32,44),(0xd8aead104c0354531598c,32,50),(0xd327122b930152ed5c960,33,50),(0xb03303d7fcedaca537f5d6,33,54),(0x9506c84362521db60bc40,36,38),(0xbdcc901323e8b2bdaff208,36,46),(0xb238bccd12cfc9765306a,37,43),(0x9f520abd6164a4e15993,38,43),(0x13345bc24e2b17ed1821e2,38,47),(0xf1d5168d3f498ca369cc5,38,54),(0x3cda9232bdba77aa0ae3f,39,47),(0x19a945723698aadadfab5,39,56),(0x4062f5d5b684eb1729647,40,42),(0x45b2ed53401783699201ee,40,46),(0x23a6da79d720dd9c5700c2,41,53),(0x4c927aa6e1769f6c4421e,41,54),(0x92a4dba8e0c21c926a41f,41,57),(0xe5a2eab790da86858e0d,42,43),(0x2640cf0c8c8fcef60e87f,42,54),(0x89da270f64088bc8df547,42,56),(0x133233e5f4cba89efd9cfe,42,57),(0x16ff81023b918bb6d8bb8,43,43),(0xd6b5b494983a2dd9bbe36,43,44),(0x35536730e3e15ecdbb49c,43,46),(0x217ffc12a5b54e9703404e,43,50),(0x20ce57f93fdb76b994ec2,43,56),(0x117a6911eaf43c39f9f1cd4,44,49),(0x8354012d095eb9b1823619,45,50),(0xa04a681b2f12673b7afe34,46,46),(0x3340215c2ffeccba0470e4,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1547 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1547

namespace W113Vega13.C04.N1548
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1548
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1548.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x135c4450acef6aaae87b022,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302012f02]⟩,⟨2,0x141e9883e80cc3b7a95c04a,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c0205360531021d021c02190218020d0a0f]⟩,⟨2,0x154c866b728fb7a2365a2c2,0x100101211000,[.raw 2 0x37ddd7f 17 0x13402052e052c021d02190416020e0a0d]⟩,⟨2,0x5c65eb8c6448e67881270c,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x12c0219387d2e01e12d032b052a032901fa230a1d281c32190a1602de17]⟩,⟨2,0x24e6374dec53e605978cac,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52e052c021d02190416020e0a0d013402]⟩,⟨2,0x504a0a3f5dc662c2923c36,0x1110012000110,[.raw 2 0x15f7fd7 8 0x136020c04012802]⟩,⟨2,0x30320e2af8e791bdb2456a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02013302]⟩,⟨2,0x570ed0eee5c8b2ff028524,0x110020001111,[.raw 2 0x35fff55 10 0x131020137012f012e06]⟩,⟨2,0xd77f0043dc1b592eeb561c,0x1011010101120,[.raw 2 0x1d7775f 27 0x323619351932192f012b012632231e16141432097d150138020004]⟩,⟨2,0x29fcd1b965cf4490d7224a,0x110100121100,[.raw 2 0x35df75f 27 0x193519323231322e4b2c022b022632230a20141d141c7d17013702]⟩,⟨2,0x4f9ee746cb43339f756b3a,0x100101010021,[.raw 2 0x37dddfd 27 0x138020004323619351932192f012b012632231e16141432097d15]⟩,⟨2,0x7a727afb0a06c8cb5a2c8,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x137020131012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1548.length) := [(0xb2b473b525b1b23168f42,9,39),(0x1ad07aba4f7abef7b566c,10,38),(0xd51e93c364eead2204ef2a,12,43),(0x21c0c698fd0490cd49ba64,13,50),(0x94dcc19b192fb490f23a30,13,56),(0x3ecf322a58317ab210a5b0,14,14),(0x70a32ab0c6e42c3ce3bf4,14,43),(0x327e30d758f6c23f30fc514,14,50),(0x23789eac0f77bc8b75a9a8,14,54),(0x2b04069d0ed6e7dc5052ea,14,56),(0x277db839dbce801853413fc,15,36),(0x373cb86f71f39be2ae1554e,15,49),(0x3ffeb1c46c7ffc461f9a80a,17,50),(0x90350332f084e13355340a,17,56),(0xd2e8eb3d7eff6c50894a34,18,45),(0x120a05906a0a9fbb7a34340,18,47),(0x18eb3103ebc58fb5645e68,18,50),(0x6872e5a439271387d769e,18,56),(0x12a885c0b92929c817810,20,24),(0x1397451292ab7a0f1aa7088,20,35),(0x1dcd9a4b73be3320f881e9e,20,40),(0x6d1bc399341b9e33186f8,20,43),(0x128bb062d9e0ec61efbaffa,20,46),(0x1e96764586375efc0ec8716,20,49),(0xe1933269cd9aac6881bc7e,21,46),(0xe3670b569125b97645f1e4,22,22),(0x1717884c1be649e47177c3c,22,24),(0x228a642a83ef875366c8c0e,23,46),(0x5584e5b3e7c02cba7a9a8d0,24,36),(0x1375f2567d983afb17cd0c,24,40),(0x13e36236af48c94d6cb26a,24,43),(0x259eb2f06b6e81a148612e,24,46),(0x1267414118aa17179895b0c,24,54),(0x2725b5cca38a83381fd8edc,25,36),(0x773c8f4397bcf70012b2e0,25,55),(0x2d81c712d65c8499bfcb7c,26,36),(0x5b2455700ca6df96cb4288,27,29),(0x56c0b235b3cb633098ecd6,27,46),(0xde3f88cc24e975157f9728,27,56),(0x2b4c1ac2e986fb1ea07ec,28,39),(0x311f9916bdd3e95fb798fc0,28,50),(0x2447d08af552f321a6c9d4,29,29),(0x4996e4e57ea7f9338cfa98,29,30),(0x974462b209a40741328f20,29,31),(0x244ec4eb05176a5f2146dbe,29,40),(0x2107d34372be781797b814a,29,46),(0x1169141c26bc45d0becda20,29,56),(0x114719c3f2a606c40003536,30,44),(0x7ca7ff066517b9c0f3d876,30,53),(0x3a5cc29e58bbe5d30b1308,31,32),(0x2a68117ebe98928c91dfd2,31,49),(0x17691ebb84238d271262476,31,51),(0xd73642a544bd963b3ce230,31,54),(0x16477b144c8df508832aec0,32,44),(0x7389bf19ba7de3261c9fe,32,48),(0x5af0b6186788b2b9174244,33,36),(0xecccff2023f553f675924c,33,49),(0x1b1577dd2d1a780f0e4254c,33,54),(0x2b3e65b4dd32366b6b5bd6,35,39),(0xdbec91b6a4abe72a6c6c4,36,38),(0x1aa1ad82a6f46d0cbda4d3,37,43),(0x1866f3ac0fed001489465,38,40),(0x8c38647ee5608a2c93e0f,38,44),(0x306d718176c466eddbc151,38,47),(0x45931ac2df46bf609f60d6,38,54),(0xc23208000af8947aa5ab9,39,40),(0x2fd135f845e52e40991d62,40,41),(0x10ba69c7ac9f9bd20c2b8a,40,42),(0x14d079f154e9ae69d5fce0,41,44),(0x5762d8c9ce2a0d92d17564,41,53),(0x21d4a1b1d9612a26e7e0f3,41,55),(0x1113455e4a41dba49499c,42,43),(0x3ee1c36c368d7774cb2294,42,54),(0x201f76ccf8f2396cd82c9,43,43),(0x29d1cda010563510409d08,43,46),(0x307f591df04fe52314436b,43,50),(0x19dd59dbc980e2ef035e0,43,55),(0x45f7aaf906d7bc4fa92092,45,50),(0x26dde10d8ae2919746f93f1,46,46),(0x12cd47346bb8cca952dee4d,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1548 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1548

namespace W113Vega13.C04.N1550
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1550
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1550.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x20ddc859e0d388a79df8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020133020904]⟩,⟨2,0x30e7d3480fb468844800,0x1000100211100,[.raw 2 0x1fdfd5f 33 0x12c0219371934193101fa2e03c22d072b0b2a062903f4231e1d501c6e1905d519]⟩,⟨2,0x207b3fb16e33d93a73e0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302012f02]⟩,⟨2,0xdaeab4cf90ea4900a78,0x1011010200111,[.raw 2 0x1d77fd5 28 0x2933602932e0b2b012a0a1d0a1a781678150a0f6e0d04d815013402]⟩,⟨2,0x72843d95557bc00e8d4,0x1001100111200,[.raw 2 0x1f5f57f 11 0x1936012b01261907013302]⟩,⟨2,0x25a7a9950fc553290d4,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02013302]⟩,⟨2,0x17b360541a5364424360,0x100101211000,[.raw 2 0x37ddd7f 28 0x1340202933602932e0b2b012a0a1d0a1a781678150a0f6e0d04d815]⟩,⟨2,0xda1ea3cfc4e495fa324,0x1110010200110,[.raw 2 0x15f7fd7 27 0xf370f331e32142e052c012b0a230615020f040e060d2817012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1550.length) := [(0x5780e092ff3a2cb5b60,12,32),(0x12b000c7c1c4bb238198,13,32),(0x4bd3b80d99b4743c49a0,13,50),(0x2e94854f5e74f3226dd0,14,14),(0x3ed973efe61635261b20,14,35),(0x3b9f6a608ce15430486,14,43),(0x19f2cfbe4880349101a8,14,45),(0x4309b1f5b37d69fc0ccc,14,52),(0x1943a80cce7f7f10ed50,14,55),(0x1bd88d98208787345a0,15,43),(0x67702466f32f8e24c84,15,49),(0x9567b022cddc6be980,16,43),(0x792933f13d801fe02dc,16,49),(0x22c4cf241896e4d07320,17,50),(0xf90e29db9b2b9aa109a,17,52),(0x19d63339ee15ae20290c,18,45),(0x1e35abcc729357d48978,18,50),(0x1498f78b2bef5ad5d356,18,52),(0x3ab54e71485fe1bc1b8,20,29),(0x296dbe52ed4888450644,20,40),(0x7d77bf12199b74a33a,20,43),(0x3bf35ba1a2304cd62c98,20,46),(0x32b53f54a49d683a630,20,49),(0x21b7ab3f81cf626db380,20,51),(0x1db9ae790b8de221348,21,21),(0x19338cc082c3fca1c2c8,21,46),(0x3059b4b86d8755c6b9c,21,55),(0x40d4f95a0f1120a83f0,22,46),(0x4617179073e07a426ad4,22,53),(0x2e9abc343e68e7eec08,23,29),(0x1e84f756a671568730d4,23,40),(0x378d929f1ed9fac3d40,24,29),(0x9288af26b21495a990c8,24,36),(0xd4a163c52c56585074c,24,40),(0x176bbcf1c7eb1351e94,24,43),(0x1c9550c8add7ecc0fd68,24,49),(0x7086e3f2a798b5d45a8,25,25),(0x1021870c9f82c0de169c8,25,36),(0x1ee9989866bd002ae86c,25,44),(0xa5e951f4a55d321c60,26,29),(0x671ee8c96cef272ac888,26,55),(0x3f21c49b53b9fe9b218,27,29),(0x4e7698c6651d50bfaecc,27,40),(0x1af4fcc67e6a9db12a98,27,46),(0x5cdfddcd854a1a747698,28,50),(0x121eb899e628c90ef6b8,29,30),(0x15520f08259bdf3ff3f8,29,31),(0x1f0b9b3e4ced30356588,29,40),(0x1b7f8e3aa0cf84f6a74,29,41),(0x2770b5f8d07785b3830,29,43),(0x10eaadcbe9493a6fdb78,29,46),(0xd24b2b4992269aa560,31,43),(0x2fd8c8f64ab5b0cdca30,31,46),(0x87e539921a57ed076578,31,49),(0x3e756acb7bb7d0bf9c24,31,51),(0xa1ddec439361d70cc868,32,36),(0x15bb8ef9c0198ceaefc4,32,47),(0x24340e628384221819b8,32,50),(0x104694e1311489f37b4,33,43),(0x3cde07908b2cf23fb5d0,33,55),(0xaf36da4833da55a9da0,35,42),(0xa9f3bf96ff0b76bb48e0,35,44),(0x70fbb52e0cb7fe129e0,36,38),(0x419edeb88fb0a919d91,38,52),(0x7df8dcf213a925e4872,38,55),(0x5345ed59cd56fd6cfd,39,43),(0xa38d2572267d86dd20,39,51),(0xe8c69a95276096e508,40,41),(0x1d81da1fca628a7d514,40,42),(0x9f0ec541e1eb9c4184c,41,49),(0xbb5b8bd1fbb74e5b8e4,41,53),(0x2259e8d699512b7c0c,42,43),(0x84caf0a6afa5120304,42,45),(0x1ecfad522f35bfe0472,42,55),(0xbc0b4c70cfc7da90424,43,50),(0x2e8c68c10e04d949d9c,43,54),(0x43e106ca46069479c90e,44,45),(0x14f230ecb67768e32bf22,44,49),(0x40d1380f7599c11d8c36,46,46),(0x49b08ea919d80247d2a6,47,52),(0x8bf44d1925ec9dce7b6,49,54),(0x1a1fe73a970ecc3a5a2,50,50),(0x48fcbde60293b75c1f2,50,52),(0xdd8aafe935eb7cd238a,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1550 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1550

namespace W113Vega13.C04.N1552
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1552
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1552.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1439523d2eaee5c3fa736,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020133020904]⟩,⟨2,0xcb9ed40797ed277a402,0x1001100111200,[.raw 2 0x1f5f57f 11 0x1936012b01261907013302]⟩,⟨2,0x112381252d6c89b3a402c,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x12c0219347d2e01e12d032b052a032901fa23141d1e1c32190a1602de17]⟩,⟨2,0x15ce850654a50376e6e96,0x100101211000,[.raw 2 0x37ddd7f 26 0x13402193701af3601af2e082b0229012664164615460d039013]⟩,⟨2,0x1216f6f63951b3568c582,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302012f02]⟩,⟨2,0xd878b572acc0416613ea,0x110100001120,[.raw 2 0x35dff5f 24 0x1380203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0xa7a2a524480a4bdad0f2,0x110200001110,[.raw 2 0x35fff57 27 0x138020f370a360a2e0a251424041d081906180c170615040d3717]⟩,⟨2,0x9d06635c47983515f928,0x1011010200111,[.raw 2 0x1d77fd5 26 0x193701af3601af2e082b0229012664164615460d039013013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1552.length) := [(0xd00a2fee5cb2e73229b4,6,38),(0x7e272d71947716e09b22,10,41),(0x43c7d2f218f1df1bb4a2,10,43),(0x3f6a4d65a5545d7e14f0,13,32),(0x13ca58567e6242939000,13,43),(0x1d2cbf4e49ee0d73e61c6,13,50),(0xb6fccb0b6989107e5f1c,13,52),(0x6a2d880f19d39e84c668,14,14),(0x17cfcf9f0b08f76fa30,14,39),(0x142bc7f0e49b9c2a72936,14,45),(0x2260248f5af5ee77bb3ea,15,53),(0x65f387d7dd2cf810d2f2,16,53),(0x2c54aa1f952c40fcf3950,17,50),(0xfbf8995fec6169f654aa,17,56),(0x19f60f02b6bba41d5f8c0,18,45),(0xec0728f13d01e8fe0134,18,52),(0x5dab87500e50e066b654,20,29),(0x15c3d99bc78793f19f222,20,40),(0x31ce38b94b62b9d13293a,20,46),(0x5562279f6a262a28b2e6,20,53),(0x56dc8943165e3c191a80,21,21),(0x1b4a2e87f69c1b00fbce,21,43),(0x2afc0abc5b78d38304f6,21,46),(0x6c38a62495d72a4b28bc,22,22),(0x624cd9ce0b85675450e8,22,24),(0xa93c79d30ae9cd602a4e,22,46),(0x3f34099bab1187ba57136,22,53),(0x179a1998f338095227a0c,23,29),(0x23eb88d755aec0798248,23,40),(0x1c22c65ea165ff9731aea,23,46),(0x2bf862dfa2b558cdf0de,24,40),(0xb4437e5b37a8dbac304a,24,46),(0x4ac4c06f646a6a9ff9e,25,38),(0x1f1413ba52c594f1c722,25,43),(0x52bda2737e5bc7da2542,25,55),(0x1c6e23961b46f64e30260,26,56),(0x83d1e7ce4aa11165344e,27,46),(0x891b23fa1ffa65a211c8,28,36),(0x90bb25515c3a274bfa2,28,44),(0xe05e4d04f6c15e8773a8,28,50),(0x9336265952524ee2a39c,28,54),(0x2ae6ba6e40df1498f0832,28,56),(0x913747048f8182e3617c,29,29),(0xa90cf27244df3bf101d8,29,31),(0xb0a8eab277012a0b50ec,29,46),(0x15a9be0e6511516adeacc,29,56),(0xa6e558358d5a3a9404b2,30,53),(0x1681ee0bdb60502651efc,30,55),(0x33eec052a3b6db7332008,31,46),(0x25563bc4b236c568cdb4e,31,49),(0xb12f196ae4cdd78e000a,31,53),(0x128332d92f5e0e7eb84,32,32),(0x1609787e9e242fa354370,32,36),(0x100e0a9f825c4afa85840,32,50),(0x10292c85c1847fd18fbba,33,49),(0x40f81326d4af85b37c44,35,38),(0x21e56d8d4d61eac42b06,35,39),(0xcf2677680ad990fc487a,35,41),(0x56448888928cf0e172d6,35,42),(0x736cc81622fa00b144880,35,44),(0x3b6344ab03847995d352,36,38),(0x39074c3bb9482d87db32,36,43),(0x2b75f8ae308675484a3f,37,43),(0x6e4948295409f3c77e8,38,47),(0xec911b2fb3d204e23cb,38,50),(0x1e45f0852ac70d515733,38,52),(0x2ea0be051f76ef5f04d9,38,56),(0x1198b55872fee59ac97,39,43),(0x31a9bb1ed4d80dcc8fcf,39,45),(0x386ea26a5cb767f984f2,39,55),(0x42f9dde4c14954a7f7b1,39,56),(0x76b23878d7c1193adcc,40,41),(0xf48ad6a781c0da55fd,40,42),(0x58f75b29c344b00ca70a,41,53),(0x350277908c2767e053d0,41,55),(0x13c071a0be53f8959c05,42,45),(0x10a74873adb786a8023,43,43),(0x26fb272a0ba39bb72f42,43,46),(0x3aa1926492224a0b7e59,43,50),(0x1b84e6077bb26611bdb4,43,53),(0x8cec5926f4c7a2db964e,43,56),(0x98ae9082b9a3f08c0ad4,44,45),(0x5b8b2cc6ee2706c3d0d31,44,49),(0x25835e9a27a9c279aa45c,46,46)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1552 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1552

namespace W113Vega13.C04.N1554
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1554
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1554.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xcbbeb80a582aaa0d94f2,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c027d3864314b2e642d092b322804261e1d141c141b460e02c517]⟩,⟨2,0x7f3d42a7e180194d325e,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c023238193519343231192e192d022b02261e1d0a190a0d6417]⟩,⟨2,0x920629ce9079fa7f41fe,0x100101211000,[.raw 2 0x37ddd7f 26 0x13402193701af3601af2e082b0229012664164615460d039013]⟩,⟨2,0x3f4d45141e49f9027d16,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02013302]⟩,⟨2,0x60634f9fe3915770089e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302012f02]⟩,⟨2,0x5ed5897d7f8496efd3f2,0x1011010200111,[.raw 2 0x1d77fd5 26 0x193701af3601af2e082b0229012664164615460d039013013402]⟩,⟨2,0x111d381ba227f8328856,0x110120001110,[.raw 2 0x35dff57 6 0x13002013802]⟩,⟨2,0x4c68cf4584e544b860dc,0x100101010201,[.raw 2 0x37dddfd 17 0x1370219391935012b01273223320a320d]⟩,⟨2,0x14e50bf01acb8231af7a,0x1001021110001,[.raw 2 0x1f7d5fd 6 0x13802013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1554.length) := [(0x1dfad4522b3f4a82384c,10,13),(0x2a427f772194262d654c,10,14),(0x160479e3ae73b1be0eba,10,38),(0x8a383faca75d55cd3102,10,55),(0x2d1a02945236b69a4544,13,36),(0x43700a40f64773c4b9e,13,43),(0x13c326f9f732b413b57a,13,50),(0x10f9bc77f3f1461d19884,13,52),(0x562613b3ee996adc2ea,14,43),(0x4707be4da4c33979b99e,14,45),(0x165f872afc8b68a54110,14,52),(0xc56796497f517d8a2b94,16,53),(0x1b1e470499e43c609625e,17,50),(0x48802e6298c90ad4b190,20,34),(0x6d92941fb10266eed7fc,20,35),(0x187e74c6fb2ffdfce8d4e,20,40),(0x18cb811b905c2b724b86,20,43),(0x257f8b1fa1b7a7ee5a1a6,20,46),(0x222118942d963747ee16,20,53),(0x72794f2acfeed1e31b42,22,50),(0x1160b5c221ef5eb2b0a98,22,53),(0x35bd794873b158da390,23,43),(0x105d56de99074f48df7ac,23,52),(0x602b09dc753a0ac4d9e,23,53),(0x2a21203abf9ec118823d8,24,36),(0x1026ea112e01318a79a,24,43),(0x101d359bd5a7ca33744e,24,45),(0x13df79e5d72ab723747d2,24,52),(0x6261395dc92829209d4,25,25),(0x1cbec744bd4cc3eb4272,25,29),(0x18ff147dfc71122c3e98,25,53),(0x632b8e4b0c0cf9e67e3e,25,54),(0x1698b3aee0ba4159389e,29,29),(0x10c03743ccf55a11d312,29,35),(0x47065d9078cba00a84704,29,36),(0xb8dd7928dfafb7fc6e47,29,40),(0x8e6dd6ce98adcf8af45,29,43),(0x1a9766189f5c427bfdf4a,29,45),(0x2c5ef332e409804771fa,29,46),(0x15b4d69123b9186f7b84a,29,52),(0x7aeb334a37bea03e13de,31,49),(0x44aa69d6f9dec1acee2c,31,52),(0x28959bc0c849ecfe56190,32,36),(0x8fdfb8b44bc1273c45e,32,44),(0xcd0783ba7cd93a7a,32,47),(0x10b2ffbc6348bea7cd56e,32,50),(0x315c172b7d41eb3c93c40,34,54),(0x145250494f5fb494efea0,35,47),(0x44baf6ed0553d4581bfb2,35,50),(0x10cc0ddb5ce58698e98,35,54),(0x3083c1109c013a9a41bc,36,43),(0x3cf97eeee67aacd373a84,36,46),(0x75fa4304cbea1a047d758,36,49),(0x4f69c969361b1df46523a,36,52),(0x10545386fec27f9a97d3c,36,53),(0x4c6b8c9e021c31b64b4e,36,55),(0x965ce9c2b0b3b34128d18,36,56),(0x10a2badcdf44c90b913,37,43),(0xc1b474ed141bc6467e,38,43),(0x1455ca6e99fe9e5f62be,38,47),(0xfbd577507f4416be6e0,38,50),(0xf3c258af84592b1692,39,43),(0x1206e0f3cb88a88ebee6,39,45),(0xacdab4eb564f53d5ae0,39,52),(0xf2c5f84a3d65c1c6c7b1,40,46),(0x2ed27cd6aa4625c8d574,41,53),(0xdedaf1186218b11768,42,43),(0x240f9c7ea62c07ca21a,42,45),(0x2fab29dcdf7fc6e24242,43,44),(0x26b42faa00681189f06b,43,50),(0xc7e2662e24afe5fe503a,44,44),(0x941254fa9685ea951102,44,49),(0x395ab9fba7f395755dbfc,44,53),(0x3531ed02c61341eeda8ee,45,50),(0x2c730735d9298511be3b9,45,57),(0xb941e76943b96b5bb6f7,46,46),(0x169f94c2e7f4202e742bf,47,50),(0x131c2f9a1c91c4699928f,47,52),(0x1c37c01b5f5ff31290201,48,49),(0x194afb3839a3ef1fd4db3,50,50),(0x3153f51feaa3acd501c43,52,55),(0x132ec64f613f04d06a14a,53,53),(0x2119542de295fbe0e8f24,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1554 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1554

namespace W113Vega13.C04.N1555
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1555
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1555.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xb2873b39e384134277b7ac8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302012f02]⟩,⟨2,0x448cecf2f0563774fa91480,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c0232391938019631192e322d012b0626461d3c1914180a0d01e117]⟩,⟨2,0x3449b7674f1da4cfebeb578,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c027d3864314b2e642d092b322804261e1d141c141b460e02c517]⟩,⟨2,0x7b32b46dda869aeec747180,0x1001100111200,[.raw 2 0x1f5f57f 11 0x1936012b01261907013302]⟩,⟨2,0x27176cb2979d6bea65749c0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02013302]⟩,⟨2,0xa5f501224eda44562bdff90,0x100101211000,[.raw 2 0x37ddd7f 26 0x13402193701af3601af2e082b0229012664164615460d039013]⟩,⟨2,0x96765ca6c06e3b7ce174a8,0x110010200111,[.raw 2 0x35f7fd5 35 0x2de39193202f73105a32e0d2b032a0a200a1c141a018c19018216781205d519012f02]⟩,⟨2,0xbe2f22949f1b0342a3ecc0,0x110010001121,[.raw 2 0x35f7f5d 11 0x13102192f012b01291907]⟩,⟨2,0x3219381445455137c7c86a0,0x1011010200111,[.raw 2 0x1d77fd5 26 0x193701af3601af2e082b0229012664164615460d039013013402]⟩,⟨2,0x70d87e313a24fe6fde7b30,0x1110121100,[.raw 2 0x3f5775f 27 0x14390531192e192d012b19280220021d0219201837150139020c04]⟩,⟨2,0x1debfb0079621d9f1edc378,0x110011200110,[.raw 2 0x35f5fd7 25 0x19393238193532343233322e032b03273223320a6415013602]⟩,⟨2,0x380ee0b6ee571c8793ea9b0,0x111001020011,[.raw 2 0x357dff5 12 0x13902090401380130012c06]⟩,⟨2,0x2c3060f9e6cb9b28a4e26e0,0x110120001110,[.raw 2 0x35dff57 6 0x13002013802]⟩,⟨2,0xb05142d52c533457d5d96e8,0x110001010021,[.raw 2 0x35fddfd 28 0x1390202ac36323101fa300c2b052a11271e1a46194618321704a615]⟩,⟨2,0x8def901c9813031928af90,0x1110001020011,[.raw 2 0x15fdff5 27 0x139020c0414390531192e192d012b19280220021d021920183715]⟩,⟨2,0x1a6d36a26c3f0865f9e6708,0x110100021110,[.raw 2 0x35dff57 36 0x1e13501e13201c83101e13001c82c132b09260a21502001aa1d0a1c0a0f05a319013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1555.length) := [(0x161b386d43c4aa55fe56738,10,42),(0x15cc7fc39ead63a333e429f0,13,57),(0xffa6fa7c93aeae0c566538,14,39),(0x756d7e8af7e4e7bd965168,14,43),(0x6f942f91533b556f9e3ded0,14,50),(0x427548b0a4b7e87fc40a728,15,49),(0xc90df62ff80cd4d57adc0d8,15,57),(0xe8b813b07d35cfc69828608,16,49),(0x737e4cfaa0ee855b03cfce,17,43),(0x286c2f4cf48e96d7104114e8,17,50),(0x3fc9eb20840a4188a395888,18,45),(0x9ce0c29811f65db8d515fa0,18,53),(0x632d06f3b525486f3056070,19,57),(0x7b7c3767d220297be987100,20,22),(0x637de2a6eecf6d9de39e8,20,42),(0x18b7aa9f9d7abf2420f4de,20,43),(0x1dfffb85d029beda54671750,20,46),(0x7cb8b5497d36839ab978978,20,49),(0x1695bd0d02def02d0fea130,22,22),(0x9040ef11a7068a59f120f8,22,42),(0x31833e6c828486759287128,22,50),(0x112bb47221bb1a25cb63ad58,22,53),(0x2e9ace305685128e9a916c0,22,54),(0x935fd164dd3fd4bedf1f90,23,23),(0x363d734346633721f02f270,23,46),(0x166c30cc623679135bb158,24,43),(0x1a326c35f74c03599ef7c60,24,46),(0xf2a9a6ec06d977c501e6700,25,36),(0x60488af91e2c6811e54bc40,25,53),(0x4dee8afa12f60049e7b8190,26,44),(0x297781a4c77132737e17470,27,40),(0x50e327a715e83bcd09bc968,27,46),(0x228206b5553a4b9915647f0,28,29),(0x70f5cf6a1318a196c47670,28,39),(0x64e74b8ec62574d3e3596a8,28,44),(0xe3fd2cdd0ebae3451df5398,28,47),(0x1298644b88a2d07c4c716898,28,50),(0x1043602e46b2e55251935d0,29,29),(0xd3669885531bc01b3d1c0b8,29,40),(0xb3ce11ffcc6a4bb4c1f190,29,43),(0x45175095e51938e124b6678,29,45),(0xbe04e24c63ece24b06ebf70,30,36),(0x262a80ba5679530beac3240,30,44),(0xdc8dfbb4b174e7a4192ada0,30,55),(0x620ff94e1efdabf94f0f1c0,31,31),(0x12ef8aae0ad2f71ee392e570,31,46),(0x6109ef827f7af157458b50,31,52),(0x13859b8526d54aeeb5f0b6e0,33,49),(0xa9646af57405e7d69d8f8d8,33,50),(0x156167f464e3d4594430a010,33,57),(0x3448010900e6175010f3c,38,38),(0x11b45216f6f589d2fdee61,38,43),(0x5373a93bd78e18a91952c0,38,50),(0x1822212cda30bb076beff4,38,52),(0x1cff09a96e2584afa9fa560,38,55),(0xdd1e188cc5d7dd1dfe4334,38,57),(0x12b6f61f90793e98e344c0,39,39),(0xf0545c99f1bce29da1dbd,39,43),(0x488aa46c38fd51fbf25460,39,45),(0x360e1daa7029babcabeffb0,39,47),(0x38c5cc95ecc93fac5d928a0,39,57),(0x15d19432a6a71f0929c07b8,40,41),(0x53582d5e4cf776a27f6dd8,40,42),(0x6b123bb54774c254088f7c,41,49),(0xeb53b96ac901220389b2fc,41,54),(0x71dec7f98073a459525fcc,41,57),(0x18f06f900c90a815cee6e0,42,43),(0x10b1b99c11c6b9b227ee13c,42,45),(0xd8117d94011c40ed690ef0,42,46),(0x1d77a48b4444984bf52a108,42,57),(0xe6fd20666e7285dfcdf25,43,43),(0x793fd401f5a8900ea073c,43,48),(0xceadf47047d8190a90dfb0,43,50),(0xe07138996696557b4b1a35,43,54),(0x7e25653c44dba6d9493d8e0,44,45)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1555 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1555

namespace W113Vega13.C04.N1557
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1557
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1557.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x4a869,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020133020904]⟩,⟨2,7952,0x110010002111,[.raw 2 0x35f7fd5 6 0x13102012f02]⟩,⟨2,0x551f7,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302012f02]⟩,⟨2,0x42555,0x100101211000,[.raw 2 0x37ddd7f 17 0x13402052e052c021d02190416020e0a0d]⟩,⟨2,66428,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52e052c021d02190416020e0a0d013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1557.length) := [(8185,0,0),(16812,0,1),(16480,0,2),(15899,0,3),(16231,0,4),(16296,0,5),(15947,0,6),(16122,0,7),(15827,0,8),(15711,0,9),(16109,0,10),(16073,0,11),(16315,0,12),(8760,1,1),(16439,1,2),(16026,1,3),(16076,1,4),(15849,1,5),(15832,1,6),(15881,1,7),(15800,1,8),(15873,1,9),(15914,1,10),(15788,1,11),(15970,1,12),(8050,2,2),(16203,2,3),(15916,2,4),(15914,2,5),(16291,2,6),(16098,2,7),(16343,2,8),(16497,2,9),(16139,2,10),(16211,2,11),(15923,2,12),(8578,3,3),(16718,3,4),(16151,3,5),(16135,3,6),(15955,3,7),(16277,3,8),(16540,3,9),(16307,3,10),(16087,3,11),(16428,3,12),(0x639cb,3,45),(0x211209,3,50),(8406,4,4),(16330,4,5),(16121,4,6),(16405,4,7),(16297,4,8),(16170,4,9),(16282,4,10),(15907,4,11),(16356,4,12),(8215,5,5),(16291,5,6),(16362,5,7),(16216,5,8),(16146,5,9),(16328,5,10),(16373,5,11),(16405,5,12),(8192,6,6),(16354,6,7),(16405,6,8),(16341,6,9),(16282,6,10),(16394,6,11),(16201,6,12),(0x61718,6,54),(8514,7,7),(16655,7,8),(16164,7,9),(16312,7,10),(15900,7,11),(15879,7,12),(8316,8,8),(16464,8,9),(16314,8,10),(16114,8,11),(15974,8,12),(8294,9,9),(16292,9,10),(16328,9,11),(16169,9,12),(0x2099b5,9,44),(0x7e564f,10,10),(16289,10,11),(16301,10,12),(0x122ec8,10,14),(0x7ed02,10,21),(0x1eef71,10,23),(0xb9502,10,24),(0x13851a,10,29),(0x11e1fb,10,36),(0x2cef9,10,43),(0x274586,10,44),(0x27d37d,10,51),(0x10610c,10,53),(0x1bf481,10,54),(8400,11,11),(16547,11,12),(8336,12,12),(0x1886be,12,49),(0x2646d,13,22),(0x993e3,13,44),(0x61bee,13,49),(0x4c41f,13,50),(0x2e498,13,54),(0x455e6,14,45),(0x4e1fa,14,49),(3449,14,50),(85494,14,52),(99596,14,53),(0x100ff1,14,54),(42128,20,24),(0x28139,20,29),(0x22498,20,49),(0x3656a,22,22),(0x47799,22,23),(0x32379,22,24),(0x2111b,22,25),(0x60eb8,22,29),(96590,22,40),(0xbb351,22,49),(51722,23,29),(0x118f1a,23,54),(84545,24,29),(0x15fb9d,24,36),(0x8d9ae,24,49),(0x19fdf,25,36),(0x5795b,29,40),(0xec8b9,29,45),(0x53b9a,29,46),(0x2f8fa,29,49),(0xea664,29,50),(3875,29,52),(0x109d1e,29,54),(28780,32,45),(0x843c0,32,50),(0x1e699a,35,44),(0x314c44,35,48),(0x51c81,35,50),(0x1adc73,36,40),(0x185daf,36,46),(0x38c147,36,49),(0x24c1b,37,49),(350,38,43),(4946,38,50),(0x56b5c,40,50),(0x58a52,40,54),(238,43,43),(63482,43,44),(23142,43,46),(41460,43,48),(46662,43,50),(28894,43,53),(59468,43,54),(0x974a7,44,45),(0x1144dc,44,46),(0xf2147,44,50),(0x2426eb,44,54),(0x3c701,45,47),(0x18de22,45,53),(0x22e707,47,50),(0x19f458,48,49),(0x11426a,51,54),(0x21678,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1181,![15,5,-17,-10,22,6,-4,40,11,-17,0,-30,-15]),(18450,![4,1,-4,1,2,2,-1,-3,-3,-3,0,1,4]),(768,![39,11,-40,12,22,15,-14,-27,-33,-25,0,8,37]),(1125,![11,-6,-4,-40,-22,9,7,7,-5,-12,0,18,1]),(0x40ba5,![0,2,2,-2,-1,1,-1,0,-1,2,0,-4,2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1557 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1557

namespace W113Vega13.C04.N1559
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1559
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1559.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,62654,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040137020a04]⟩,⟨2,0x340f4,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020137020a020706]⟩,⟨2,0x1fa23,0x110010002111,[.raw 2 0x35f7fd5 6 0x13102012f02]⟩,⟨2,0x2a29b,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302012f02]⟩,⟨2,0x20a6e,0x201001010011,[.raw 2 0x3f7ddf5 27 0x13702643664321931322e012704260196240a1f1e10140e01fa15]⟩,⟨2,2647,0x101001020011,[.raw 2 0x377dff5 10 0x13702012c020a020706]⟩,⟨2,44636,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02013302]⟩,⟨2,638,0x111001020011,[.raw 2 0x357dff5 10 0x137020a04012c020704]⟩,⟨2,0x2a4b2,0x100101211000,[.raw 2 0x37ddd7f 11 0x134021936012b01291907]⟩,⟨2,36017,0x100101010012,[.raw 2 0x37dddf7 8 0x137022404013602]⟩,⟨2,30927,0x1011010200111,[.raw 2 0x1d77fd5 11 0x1936012b01291907013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1559.length) := [(3153,0,0),(5279,0,1),(4465,0,2),(5462,0,3),(5632,0,4),(6101,0,5),(5464,0,6),(4174,0,7),(5486,0,8),(6235,0,9),(5614,0,10),(5740,0,11),(6470,0,12),(3439,1,1),(6168,1,2),(4853,1,3),(5451,1,4),(5490,1,5),(5095,1,6),(4697,1,7),(5427,1,8),(5816,1,9),(5163,1,10),(4927,1,11),(4947,1,12),(3289,2,2),(5229,2,3),(5547,2,4),(5236,2,5),(6645,2,6),(4771,2,7),(5121,2,8),(5924,2,9),(5147,2,10),(4867,2,11),(5757,2,12),(2840,3,3),(5740,3,4),(5447,3,5),(6222,3,6),(5758,3,7),(5710,3,8),(5495,3,9),(5634,3,10),(5712,3,11),(5582,3,12),(2709,4,4),(5520,4,5),(4871,4,6),(6327,4,7),(5613,4,8),(5132,4,9),(5633,4,10),(5658,4,11),(5233,4,12),(2756,5,5),(4860,5,6),(5923,5,7),(5875,5,8),(5125,5,9),(5623,5,10),(5816,5,11),(4889,5,12),(3028,6,6),(6047,6,7),(4824,6,8),(4398,6,9),(5625,6,10),(6207,6,11),(6561,6,12),(0x23db5f,6,50),(3487,7,7),(6033,7,8),(6485,7,9),(5611,7,10),(4647,7,11),(4884,7,12),(0x7b3e2,7,36),(0x104168,7,49),(2817,8,8),(5722,8,9),(5624,8,10),(5398,8,11),(5393,8,12),(2153,9,9),(5636,9,10),(6047,9,11),(4561,9,12),(2802,10,10),(5620,10,11),(0x1ca00e,10,12),(0xa684a,10,15),(0x7c7a9,10,18),(0xc1fa6,10,19),(0x58d22,10,20),(71891,10,23),(0x4975c,10,29),(0x1e024b,10,44),(44517,10,46),(0xb5ab6,10,48),(0x53650,10,50),(0xc56d2,10,54),(2880,11,11),(6561,11,12),(3026,12,12),(0x10272c,12,45),(0x246393,12,49),(0x747be,12,50),(0x4ce13,13,36),(30442,14,43),(0x81802,14,52),(61942,20,40),(0x6e722,20,49),(72203,22,24),(0x3385b,22,25),(0x3a082,22,49),(0x50b9c,24,36),(41183,24,40),(10540,24,43),(0xd8429,25,36),(0x35149,25,40),(6352,27,43),(0x5c200,29,36),(81577,29,40),(17543,29,43),(0xc4308,29,45),(0x31bb3,29,52),(0x19e75,29,53),(0x4ef2c,31,52),(0xf96a6,35,48),(26417,36,43),(0x23694f,36,46),(0xafcd9,36,48),(0x26b043,36,49),(9293,38,52),(20035,39,44),(7695,39,49),(0x57316,40,40),(41760,40,46),(0x11ec06,40,48),(923,43,43),(32430,43,47),(43160,43,48),(44072,43,53),(39887,43,54),(0x91402,44,44),(0xc0d2a,44,46),(0x94a82,44,48),(67290,44,49),(0x14fa98,44,50),(0x2a719,44,52),(0x1a2ce,44,53),(0x44dd3,45,46),(32123,45,54),(0x1c7ee,46,49),(0x270fc4,47,50),(0x9de8b,47,53),(0x623fc,48,53),(0xf0b96,49,49),(0x1e42f2,49,50),(11664,49,54),(0xc9c6a,50,53),(0x29619,50,54),(0x28ec35,50,55),(0x6ffdf,52,53),(0x6c650,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(355,![21,-6,12,3,-13,-11,28,-40,-16,-14,0,23,39]),(992,![37,19,-26,-15,-1,16,-40,-34,8,9,0,6,-7]),(858,![17,-11,-11,-20,13,-17,35,-6,25,-14,0,13,-40]),(757,![16,16,30,1,-19,-18,-26,19,-5,-40,0,16,-15])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1559 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1559

namespace W113Vega13.C04.N1560
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1560.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3e7f9ce80be585ff8a1010,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c02233623357833052e502d022b46232c1d061c02193018240e01cd19]⟩,⟨2,0x23496db2ed08cf854596d8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302012f02]⟩,⟨2,0x3fc2a6c110b9d02fdc364,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x12c0219357d2e01fa2d042b042a052901fa230a1d281c32190a1602f717]⟩,⟨2,0x75816003fe22fb0390ba8,0x110010001121,[.raw 2 0x35f7f5d 11 0x13102192f012b01291907]⟩,⟨2,0x72b532c21a19f62436590,0x1011010200111,[.raw 2 0x1d77fd5 11 0x1936012b01291907013402]⟩,⟨2,0x138f864c25ab484ac6eee4,0x1010110201100,[.raw 2 0x1dd7f5f 29 0x1370214350a3214310a2d012b05284623121d0a1908180812040d3219]⟩,⟨2,0xec8d8d3e89177477761c4,0x100101211000,[.raw 2 0x37ddd7f 11 0x134021936012b01291907]⟩,⟨2,0xc43a335acd6deaa7f3ac,0x101001210011,[.raw 2 0x377ddf5 29 0x14350a3214310a2d012b05284623121d0a1908180812040d3219013702]⟩,⟨2,0x33e5edc2f7d7abe71c7c8,0x1211010011011,[.raw 2 0x1d77d75 19 0x5320a31052f021d02180216040d0a0f013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1560.length) := [(0x9cf72398fa2a1fc130a678,10,13),(0xe544525cd5c5c865fb4e7c,10,55),(0x76b9e615718805397d500,13,13),(0x9ac5d408c37d9a56394a8,13,32),(0x13ca001f4c60a4dd7b5008,13,35),(0x2150436931f25f4cab96c,13,43),(0x652b24f35b0bd713ddc44,13,44),(0xa6765419fcd61cf7598bd0,13,50),(0x5166173381b1cb26568e8,13,55),(0x72cd92fe12e71fe876f60,14,35),(0x1bcf39582a4cb10c1c074,14,43),(0x25becfb3f622d7b4de99fc,14,45),(0x1f700088b16f5e5de66118,14,53),(0x2053ffeaaab17473bd4a0,15,43),(0x261466ed04abf3015723ac,17,45),(0x2fe9a1508f62cf8ffaee3c,17,50),(0x7a75d869b7a47b0c135ae0,18,35),(0x2ef6de30680d00738e06d0,19,35),(0x7808ce928bb44855f5d10,20,29),(0x64435268d1e9704b8cecc,20,40),(0x162e209251832ba0933ff4,20,49),(0x285a1484873a8a86339184,20,54),(0xa6c511c877c30662088b0,22,24),(0xd852c1c9fa6fa1fc0928,22,25),(0xe51b1485ee906935b1ea,22,43),(0x19e01ab533a01f488b4020,22,54),(0x1b73b0930ea9e6ee705cc8,23,25),(0x2747c3d99cf277f420ba40,23,29),(0xb406b0526d897e1733e8a8,23,35),(0x937301425120664847ee0,23,40),(0x6a886ea1514ff3fa669d0,24,34),(0x5afafd545d824adb843de0,24,36),(0x121a7cb37536cae9ac68d8,24,40),(0x14489647692e54388ea194,24,50),(0x6f15764d1bd60c95349f0,24,53),(0x51f092a96fa283724ac348,24,55),(0x864062dfa40b0c8e4a1c0,25,25),(0x3700d189407e03ccbbbb8,25,26),(0x10cfb592262d1d09bce5c0,25,46),(0x322c90f3b64987da2f7b9c,25,49),(0x89713551e07fbd73c81c80,25,55),(0x11d67fb71fc893cd3ec7a,26,43),(0x9f33a7040b1b261720c4c,26,49),(0x201e6975c2930b7ebfbfd8,26,50),(0x40a4ada65c7063ccd2e66,28,43),(0x7ee12fc89a91294951cde4,28,50),(0x19699206fd2de51058a9d0,29,30),(0x992af1b5642083b59b7f48,29,40),(0xe640fd72bd9d09c804c8,29,41),(0xf28f428676c4371ee96c,29,42),(0x3ed1a61dacf6c8dcb82d84,29,46),(0x233d3127b1550064c67c98,29,55),(0x398f19ca1047a0ebba40b0,31,35),(0x1dc80f49e29e66af8bca38,31,45),(0x3462f77723f449fe24bba0,31,49),(0xd3fa46134a7c3451a570c,32,45),(0xfee584e7ee46a04a95e18,32,50),(0x87725cdad91a416b67d154,32,55),(0x12dc6e7611320906ba614,33,45),(0x69c4576082422056ae08,35,39),(0x22418612c329e030e2f64,35,43),(0x763bd8f1348c2e058d64,38,43),(0x3d1b24c6bf1c9eed68b4a,38,45),(0x18743fa22d4cd819e76ba,38,47),(0x1bc305b4d92afe96f668,39,43),(0x40faeb63c13b388134698,40,41),(0x1176d4482c0bbac7e05b6fa,40,48),(0xc2327bfdc84e31f24d57,41,43),(0x44171d06c36cf8543cb1c,41,49),(0x72849591ad1a81d06e32e,42,45),(0xe46bcab32a1db19ffa21,43,43),(0x26a40780a52452f97fced,43,46),(0xbb60d4afe3641536e0315,43,50),(0xb3f71f894393c685cde2a,44,50),(0x13c3a9bacb16bedf8779dcc,44,52),(0x5d2337a46c3db22e2c4a34,45,53),(0x3186a614a07baa48ab6a40,46,46),(0xa37fc32e5c647e2645eb90,46,55),(0x1d3ff81e0437f2b74c3d86,47,52),(0x8b2dfc3943cc77b52fae46,48,49),(0x10264de2cd8e57ae450cbc6,49,55),(0xb21241aaf34e284db1dd8,50,50),(0x7566359771b20ac0dfa6dc,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1560 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1560

namespace W113Vega13.C04.N1564
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1564
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1564.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x78a81734c0c96b93b3c48c,0x1110010002110,[.raw 2 0x15f7fd7 8 0x136020c04012802]⟩,⟨2,0xe803924617ee08ba357018,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c0219361931192e012b322801260a1d0a191e0d4b13]⟩,⟨2,0x8614134b09f817d24474e4,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x12c0219347d2e01e12d032b052a032901fa23141d1e1c32190a1602de17]⟩,⟨2,0x1915e234758be1817dee26,0x1011010200110,[.raw 2 0x1d77fd7 29 0x1963602ac3301962e072b012901260a1678153c0d02c5130134020004]⟩,⟨2,0x3ada933be905694482f26e,0x1002100111000,[.raw 2 0x1fdf57f 23 0x1330219361931192e012b322801260a1d0a191e0e4b13]⟩,⟨2,0x23078aedadd23ddf8c4f5c,0x110011002110,[.raw 2 0x35f5fd7 10 0x1360206040133020004]⟩,⟨2,0xfdd27361c72f9daad42e4,0x110211000111,[.raw 2 0x35f5fd5 19 0x52e0a240221021f021b0219020e0f0f013302]⟩,⟨2,0x6abe3ecb477e5ae72733ce,0x112011000111,[.raw 2 0x35f5fd5 23 0x19361931192e012b322801260a1d0a191e0e4b13013302]⟩,⟨2,0xec766a881896095fe1628,0x1211010000111,[.raw 2 0x1d77fd5 27 0x2d3305321931192e012b021d02180216160e0a0d32003717013402]⟩,⟨2,0xf851ff2fd3fbd926ff1f38,0x200101111000,[.raw 2 0x3fdd57f 27 0x134022d3305321931192e012b021d02180216160e0a0d32003717]⟩,⟨2,0x5943ed993d513ef74e8d18,0x100101211001,[.raw 2 0x37ddd7d 29 0x13402000401963602ac3301962e072b012901260a1678153c0d02c513]⟩,⟨2,0x3540307b65879d59889a,0x200101111001,[.raw 2 0x3fdd57d 36 0x13402000402ac3604a633193202932e0c2b012901260a1d0a180a1601f00e6e0d04d819]⟩,⟨2,0x2a4b330686e18acc32b3ba,0x1101112001,[.raw 2 0x3f5d5fd 8 0x128020136020c04]⟩,⟨2,0x10bf35fa23654f83bbc1f4,0x1110010020110,[.raw 2 0x15f7fd7 17 0x1436142e282c012b020f1a0d2d0d012802]⟩,⟨2,0x1b5def9a06e9ede7df0b10,0x1101211001,[.raw 2 0x3f5dd7d 27 0x12802553601b4325f2e042b142348150610020f020e280d01c815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1564.length) := [(0x4f7320ece9fb6a3082d7d2,10,41),(0xedd3e4388cb1ded10f9394,13,13),(0x3196f3b1215cec9cf49ce,13,39),(0x96592fae2afe8212c9e06,13,43),(0x2fd28bb809665f2e77275a,13,50),(0x93f4e5069fabd41df9e258,14,14),(0x13ca2c67189af9b476421a,14,43),(0xc7f97bf21d99fcb8e99bec,14,47),(0x6b2cd4c338d253cca1dfdc,14,52),(0x1d8625f2aec0bcca3be090,15,22),(0x9384071c40cc53848d0606,15,54),(0x38a1f6f40ae2ed91c7b924,16,25),(0x34322f3a66f3e4d4ee4128,16,32),(0xbfb8128313fa85e5a43274,16,49),(0xa0e605f2f91ebeebfc9260,16,54),(0x1761f29a2cc1e4be4776c8,18,18),(0x67727524bbc0b41095176c,18,35),(0xcb2127be417ced2a2dc438,18,50),(0x9753f162236379b595d93c,20,25),(0x5fac43d99fcbbc45f840bc,20,29),(0x3ad361e18ef8aecbab0f88,20,46),(0x3cb0de99c55fb98858fdc26,20,54),(0xa3f890d6db4eae561c20e,21,46),(0x1362b08c4cceff9561dfb0a,21,53),(0x87c677f2b861371d2a9974,22,24),(0x235355c4f11b1493facf2c,22,49),(0x4be56c16fa9e363b253d0c,22,54),(0x567fb9959019b8b1345a4c,23,29),(0x1c8fc1bcd8d7b72874418,24,25),(0x3a4d1a7d58f50663547ff0,24,29),(0xf7dd5991098c2d493e860,24,31),(0x1be0316b1ede9aa4f12bdf6,24,40),(0x24c8a71e28954807421d27a,24,53),(0x565f58186e9c199a9e0db0,25,31),(0x2b156ac2ea6b91f4e1dee0,25,41),(0x3769c44eaa72cf65d35f8,25,42),(0x73babec3614cea69d4622,25,43),(0xf9cedb6adb6430a6654340,25,53),(0x8d28b9910ebcf0248ea0cc,26,36),(0x415448b206b30992a451ce,26,44),(0x8bd260df740020c9c2bda0,26,49),(0x9556fce202f894ae6f62a6,26,50),(0x198691ccbe1fba21d801618,26,51),(0x4e2f1c64789c8f4572e1fa,26,54),(0x5bdf7acb310913e21c7bfc,27,29),(0x318ab4b40ffb34f4b65338,28,28),(0x46bdeda597cd3f53e05ddc,28,32),(0x8e11779d8023001c118360,28,50),(0x10fc292fa114f87487e4f74,29,30),(0x210cb918879c80827fc08,29,38),(0x200af1f9f1b483155e0c4,29,39),(0x16026a3fadab527fc2b842,29,41),(0xd89d75bf5c99acc466cb6,29,42),(0x229bec0de4a4c66351c3c5a,30,44),(0x9e8a85f13b08b88543343e,30,46),(0xd4eff8bbec20e5ef5ae964,31,46),(0x3eedf18deed0cd17042b8,32,42),(0x7203a71d11dd801a74937a,32,50),(0x16bb359d73b8cf596ae510,33,33),(0x25d2a6121a1f86666cf058,33,44),(0x23f2513a464c8f0a20a3168,33,49),(0x61072d05f95a0196562760,36,38),(0x158f6202f48a9ab5bf025,38,43),(0x29c113bf86b30202bf045e,38,51),(0x446f2e426e8854da4329d,38,54),(0x17384a7eb1c2928f49de8,39,43),(0x1688f4f18364bb3385b1d5,39,44),(0xc502f12245ea7d4facce1,39,46),(0x6f9e3bd2b1ed97c81fabe6,40,41),(0x664cb16fcc21a36457f92b,41,44),(0x11921f7ba04731babe3b26,41,53),(0x90ee4d3fa29555b38c047c,41,54),(0x73a67189bfc659bb96653,42,46),(0x6babde1c4683a6ece69b,43,43),(0x48bc39f86cc3a2bb844fe3,43,44),(0x1c2e8d6a3a0a23585e9c0d,43,50),(0x7e9d2d438624d00cbad0b,43,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1564 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1564

namespace W113Vega13.C04.N1565
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1565
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1565.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,11645,0x110211000111,[.raw 2 0x35f5fd5 29 0x2933602932e0b2b012a0a2101e61f0a1b0a190a0f6e0d04d815013302]⟩,⟨2,8643,0x1001200111000,[.raw 2 0x1f7f57f 29 0x1330202933602932e0b2b012a0a2101e61f0a1b0a190a0f6e0d04d815]⟩,⟨2,0x56903,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x12c0219347d2e01e12d032b052a032901fa23141d1e1c32190a1602de17]⟩,⟨2,0x36c80,0x110210001110,[.raw 2 0x35f7f57 6 0x13002013602]⟩,⟨2,96846,0x1211010000111,[.raw 2 0x1d77fd5 27 0x19362d3305323231192e012b021d02180216160e0a0d3717013402]⟩,⟨2,26045,0x1011010200111,[.raw 2 0x1d77fd5 29 0x2933602932e0b2b012a0a1d0a1a01e6160a150a0f6e0d04d815013402]⟩,⟨2,65040,0x200101111000,[.raw 2 0x3fdd57f 27 0x1340219362d3305323231192e012b021d02180216160e0a0d3717]⟩,⟨2,0x33f63,0x100101211000,[.raw 2 0x37ddd7f 29 0x1340202933602932e0b2b012a0a1d0a1a01e6160a150a0f6e0d04d815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1565.length) := [(7007,0,0),(14592,0,1),(14617,0,2),(13963,0,3),(13746,0,4),(14009,0,5),(13921,0,6),(13775,0,7),(13867,0,8),(14036,0,9),(14201,0,10),(13652,0,11),(13923,0,12),(0x7fb81,0,45),(0x111c7f,0,51),(6402,1,1),(13023,1,2),(14273,1,3),(14644,1,4),(14179,1,5),(14225,1,6),(14123,1,7),(14075,1,8),(14178,1,9),(14065,1,10),(14674,1,11),(14363,1,12),(6547,2,2),(14244,2,3),(14555,2,4),(14370,2,5),(14084,2,6),(14314,2,7),(14425,2,8),(14131,2,9),(14539,2,10),(13966,2,11),(14126,2,12),(6994,3,3),(13873,3,4),(14104,3,5),(13996,3,6),(13990,3,7),(14099,3,8),(14079,3,9),(14175,3,10),(13778,3,11),(14012,3,12),(6925,4,4),(13887,4,5),(13957,4,6),(13951,4,7),(13924,4,8),(13939,4,9),(13797,4,10),(13924,4,11),(13933,4,12),(52716,4,43),(7014,5,5),(14022,5,6),(13674,5,7),(13785,5,8),(14089,5,9),(13961,5,10),(14076,5,11),(14118,5,12),(7027,6,6),(14184,6,7),(14127,6,8),(14036,6,9),(14084,6,10),(13915,6,11),(13968,6,12),(6859,7,7),(13541,7,8),(13972,7,9),(13192,7,10),(15013,7,11),(14232,7,12),(6775,8,8),(14024,8,9),(13450,8,10),(14783,8,11),(14213,8,12),(7053,9,9),(14188,9,10),(13837,9,11),(14030,9,12),(6970,10,10),(14365,10,11),(14276,10,12),(0x133952,10,13),(0x105472,10,25),(0x3b7446,10,46),(6636,11,11),(13565,11,12),(6940,12,12),(0xd9c29,12,49),(0x2188b,13,13),(0x1af13,13,25),(0x211a3,13,35),(31834,13,43),(0xb835d,13,45),(0x2b553,13,46),(0x312cd,13,49),(0x3c322,13,51),(0x1a94f,13,52),(0x687ba,14,45),(0xc0244,14,51),(1640,15,43),(2508,16,43),(95890,20,29),(2533,20,43),(0x3002e,22,49),(0x1e5f8,23,29),(0x25144,23,35),(0x30eee,24,35),(0x2d708,24,36),(0x106a57,24,45),(36990,24,46),(54614,24,50),(0x43b9c,24,51),(0x10561d,24,53),(61745,25,25),(60102,25,46),(0xb5758,25,49),(0x10745a,25,51),(0x1af9b,25,53),(11803,26,43),(32454,29,31),(36518,29,33),(6471,29,36),(0x8dca1,29,40),(0x61896,29,48),(0x86f84,29,50),(0x38094,29,51),(0x1e938,29,52),(0x30bdd,29,53),(1067,30,43),(0x3f8bd,32,36),(0xdaca0,32,45),(8774,32,46),(0x97498,32,50),(86176,32,53),(0x43534e,35,36),(42307,35,43),(0x251094,35,51),(0x8648d,35,52),(0xd68df,35,53),(84092,36,38),(0x265d83,36,49),(34056,38,50),(280,39,43),(0x8dd22,40,45),(0x1113dd,40,46),(0x34281,40,50),(70421,41,49),(12418,42,49),(921,43,43),(59580,43,45),(0x19106,43,46),(50293,43,48),(0xcb5ea,45,46),(0x225e49,45,49),(0x8ced0,46,51),(0x1cc3c7,49,49),(0x763c5,49,50),(0x44e9d2,49,51),(0x1cf193,49,53),(0x29c0eb,51,51),(0x5cd68,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(10523,![0,1,-1,-1,0,1,-1,3,3,0,2,-4,-2]),(1315,![4,-14,9,6,0,-9,6,-32,-29,4,-25,40,16]),(1000,![27,-8,14,13,-8,17,-3,-40,-14,14,37,-30,7])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1565 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1565

namespace W113Vega13.C04.N1566
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1566
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1566.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6121a834d650a831f072,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020135020a020706]⟩,⟨2,0xf064e3dbc6ab5aac9fe,0x110010002111,[.raw 2 0x35f7fd5 6 0x13102012f02]⟩,⟨2,0x92e60f95b168044e34,0x1210110101100,[.raw 2 0x1dd775f 10 0x131012c012506013502]⟩,⟨2,0x91e54c31d5574070730,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13302052e0a240221021f021b0219020e0f0f]⟩,⟨2,0xb915f049fe472cdb062,0x210010001111,[.raw 2 0x3df7f55 10 0x131020135012c012506]⟩,⟨2,0x1330079b1f55a70e958c,0x1010100121100,[.raw 2 0x1ddf75f 10 0x12c020a040135020704]⟩,⟨2,0x235217653b3d0761d1f6,0x110211000111,[.raw 2 0x35f5fd5 19 0x52e0a240221021f021b0219020e0f0f013302]⟩,⟨2,0x1da0ab9131bd5799a548,0x201001010011,[.raw 2 0x3f7ddf5 10 0x135020131012c012506]⟩,⟨2,0x1ffd99338749b59905a,0x1001101110020,[.raw 2 0x1f5d5ff 11 0x192f012b01291907013102]⟩,⟨2,0x3b63378603c4e252f7e,0x200100110100,[.raw 2 0x3fdf5df 12 0x135012e012c06012d020c04]⟩,⟨2,0x3c01b0feb2e6f408e6ea,0x200101111000,[.raw 2 0x3fdd57f 27 0x134022d3305321931192e012b021d02180216160e0a0d32003717]⟩,⟨2,0x19ddbabd6f9e737499c4,0x100101211000,[.raw 2 0x37ddd7f 17 0x13402052e052c021d02190416020e0a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1566.length) := [(0x3893178dbe3c2e7cde10,10,24),(0x1b1ccf413896df48070a,10,38),(0x3323a80ee0dac0198a6e,10,41),(0xd5e82c74453eff87a9a,10,42),(0x14ab70e7141b0de01510,13,14),(0x21e5b95fcd711b1f7b18,13,45),(0x20189cc9c70917139c92,13,49),(0x276be45bde6667340614,14,14),(0xef3f0a0a7780baaeace,14,44),(0x9b30a4a50ae052fac564,14,47),(0x86ebe64906b9610e0e66,16,49),(0x5343706ccd5f225ecf6e,17,44),(0x2896966749d39ac98f50,18,44),(0x402b2be596a2eff59344,18,52),(0x1adcfa74af2283bdc58e,18,53),(0x46935ed53cec82d32ca,19,52),(0x8390845dd61af23afc8,20,25),(0x54bf47fd0561bf8f53d4,20,40),(0x2b8f4b021f93f3f27ac,20,43),(0x2ab617e81d61541e1b54,20,46),(0x1995ed6ef182efcb354e,21,49),(0x62860c000a8e33658af4,21,51),(0xad4abd19d53b5511a7e4,22,44),(0xa6d546c7d121fa2e9b9a,22,49),(0x3503ea3f9aeac3c40a9e,23,40),(0x57c8155bb2b199772160,23,46),(0x883e9630ab0cbce7edaa,23,49),(0x852b530556d6e05aaee4,24,36),(0xc681be58d31efeb072,24,43),(0x682f1bb9c6c9a618a1ca,24,45),(0x27ad26cd5ca5f9b2fb3c,25,25),(0x24fe73515bc56e4dd768,25,31),(0x43d879a149e21516bdb8,25,36),(0x3ace511f4733393defc8,25,40),(0x353a14882269e9e8928,25,41),(0x27e67de891c8b846bb8,25,46),(0x192390dffc5602c83be0,25,48),(0x5f01000563f93f0212a8,26,36),(0xa2ae6ca800773d821d0e,26,51),(0x95a5786079cdcc1fc7a0,27,36),(0x335f1140b163bbe624e,27,43),(0xabb6e4958cb7f709ed4,28,36),(0x369847b5c5576957885a,28,51),(0x87197429836a3e84520,28,52),(0xa0386b86e77c41cc2ac,29,29),(0xb4d136599dbdb5f064ba,29,40),(0x1d495e272852433d6cc,29,43),(0x9b2bb3c54dbd8c550a32,29,45),(0x24548775e6e0315f9696,30,40),(0x130aed819e07ef425514,31,32),(0xeeeb4bf53989efea6e,31,43),(0x332d6f2d3194d49187d6,31,46),(0x4404e0c76fd38d29b87a,31,49),(0x83c59b3e555172976c4c,32,36),(0x3885dccea337f55b98e,32,39),(0xbea2b2c71d2c4d22e828,32,44),(0x326f66cfa01ab7a263fa,32,50),(0x92f5fda7dd8d91cec6c6,33,49),(0xcd5eafce7f7c824dda4,33,52),(0x109ccde2e17a5afcd38e,36,38),(0x14c24e51d61a461fe958,36,41),(0x4be1eb016c985fe2648,36,43),(0x47adc741f206be6bbf,38,43),(0x1c44abf04d092a8bfe89,38,51),(0x511d37d1532c2cb472b,39,49),(0x8476f7b8431c0858431,39,53),(0x39eef39af998eec654c,40,41),(0x10830ad1309b1050e13de,40,46),(0x1192af369c5b6d257972,41,49),(0xa25742d96282006e24e,41,52),(0xad86fec86ce16e3f4a,42,43),(0x45b81851ec3ef6f8212,42,51),(0x6b2329de386fb67a293,42,52),(0x924e4f098afdb970ea1,43,44),(0x86c75ebe2ba92479239,43,46),(0x74b79006e38fef77a30,43,51),(0x2cc8d90dbc258540b54e,46,46),(0x2faeb9ae98254f2ff433,46,48),(0x14490969ffaf8b5b67262,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1566 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1566

namespace W113Vega13.C04.N1568
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1568
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1568.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5734013d0e442c4aea3c6e,0x1000210101100,[.raw 2 0x1ff775f 24 0x135020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x64c4c3f52ec9c4b6010d0,0x1000200111100,[.raw 2 0x1fff55f 21 0x12c022835052e232d0129121d0a1b0219020e4111]⟩,⟨2,0x8588bc147b509ec1aa98c,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x12c02642e01c82d032b042a0429192801fa230a1d141c1e1902ac15]⟩,⟨2,0xa87efe5deca1845d046b6,0x110211000111,[.raw 2 0x35f5fd5 19 0x52e0a240221021f021b0219020e0f0f013302]⟩,⟨2,0x29fc9c5b25d7159dc2b640,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13502482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117]⟩,⟨2,0x14c92009f6729bfade1d48,0x1110010200110,[.raw 2 0x15f7fd7 34 0x4b354b340196327d2e192d082b032701962402de23140e460d01960a029319012802]⟩,⟨2,0x194175cbc91ec25d1a6d2,0x110010001121,[.raw 2 0x35f7f5d 11 0x13102192f012b01291907]⟩,⟨2,0xd87713e9f402b200db6a4,0x110011001121,[.raw 2 0x35f5f5d 13 0x1310206041933012b01291907]⟩,⟨2,0xe8ef7e15551fb36905eee,0x2011010000111,[.raw 2 0x3d77fd5 8 0x134020132020604]⟩,⟨2,0x24d4c30db0a1b8d1141d0,0x1011010000121,[.raw 2 0x1d77fdd 23 0x134020f351932142d012b0820021e081d081902171913]⟩,⟨2,0x5d8002502de20ba918de,0x111001210011,[.raw 2 0x357ddf5 31 0x482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117013502]⟩,⟨2,0xbe8e1647ce9a591c2434a,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013502]⟩,⟨2,0x72d1c20ecd9e926ac7064,0x2011011000111,[.raw 2 0x3d75fd5 8 0x134020604013202]⟩,⟨2,0x279c576d50365da662f08,0x2100100111000,[.raw 2 0x37df57f 8 0x132020134020604]⟩,⟨2,0x7f282ec75e2763b4cca2a,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0x7b104b30afed84ba9f7c0,0x1101211001,[.raw 2 0x3f5dd7d 34 0x128024b354b340196327d2e192d082b032701962402de23140e460d01960a029319]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1568.length) := [(0x56b4cce304323e9591562,10,38),(0x119b3613ba71c3064e0110,13,13),(0x19ba355453a7b603212fac,13,14),(0x11ae0eb452de75f15d58ac,13,32),(0x182a365cec7acebe8986e,13,38),(0x8a756e27c271ceb3217e,13,39),(0x16c8e33db58d021de9ac4,13,43),(0x10d7fb20a37683a6ecf6e2,13,50),(0x7e61ad617a7301e4d9518,14,21),(0x35ff7b795c0c06c0e2ae6,14,39),(0x198e28e91dcacbbed0ec,14,43),(0x555e570cbba55fee96b448,15,35),(0x340c6383a2c15b52cbf938,15,44),(0x523617de32bccb9fc64ee,16,43),(0x858ea95ddd315230d6d7e0,16,49),(0x7ab22502132514c1f70708,17,35),(0x2df96354931dd7f56de08,17,43),(0x153ea1bff461068a0caf94,17,50),(0x16590d2abe345652d653ca,17,51),(0xbfc77e972133ec90dd47c,18,18),(0x94a657bff27cb977b390,18,28),(0x37d5c02509715beee0aae,18,43),(0x2e3fb27d1cf24045fc00b2,18,45),(0x34fb660ecf0bdf12427572,18,50),(0xa095cf8a7fc6bb865206,19,43),(0x7ae2aa2db8fc20785aa18,20,32),(0xa5ee66e8cf22de126b190,20,35),(0xb4ece4877254328bc12d6,21,52),(0x11f93a3906d2656fcff9a0,21,53),(0x2387eff71aa788a9a11e0,22,22),(0x2dde44c7438ae7d1397fd4,22,25),(0x67afb21bd0c8564560bd36,22,49),(0x88d7b3d3fca0816d7e9cc,22,53),(0x560deab8aebadbf087130,23,25),(0x54d301021d671921abc90,23,32),(0x2ba4499d180b4bd799936c,23,40),(0x14cb40e46431e357832ea,23,45),(0x30c5cf6045d9f1fbf1670,24,25),(0x23e7dee7d6860c7753ab94,24,32),(0x2a4866699db2197942eb0,24,43),(0x48ead89de239ffcebdaa8,25,26),(0x60a933e0ce54eb351dc88,25,33),(0x22ab68690c3f7837c85c4,25,38),(0x7e27b45f47650deaf77c0,26,35),(0x81041fbb7c6ed865a4acc,26,44),(0x19e9b73ce66c0eb11e2d1e,26,49),(0xddffeccdf998fc95bc8d2,27,40),(0x80eaedb445e05b2a58cf28,28,29),(0x3231924b1422d658c38088,29,29),(0x4579ecb622551f941a70,29,39),(0xd5a481573213fe4504966,29,40),(0xd9622fdcbe893292f9064,29,43),(0x68168c105178147fc7da8a,29,46),(0x402267c1541387bc2c9c28,30,52),(0x18aa5c8c9142c15a8aa84,31,31),(0x233005ec37dc61eb91340c,31,32),(0x1e4a3b89fab5cb0b173d4c,32,33),(0x3e78cc06f6c9bdfd53d8e,32,39),(0xa160f7b8cecf82a24774,32,41),(0x3b0266801ea1fe359da92,32,42),(0xfdbc32a5eda113104fcaf0,33,35),(0x181c80c7e762fe29b1feb0,35,38),(0x29c74bb116fddb82230bda,35,41),(0x8e6553b8dfc2b9c4c15e0,35,42),(0x85569c7811116dcdab97,38,44),(0x107b35b8427a9ec4a55fb1,38,49),(0x138219c626fe98d3ac6352,38,51),(0x12abf6598c9ce676b9a719,38,53),(0x34125d55ee024bfa41ddb,39,40),(0x3c10f98eae6fd4b70dae,39,43),(0x61b077d402ce60381348,39,49),(0x546188e73bd8cb588a63,41,43),(0x11d3a0ae300bd718c4f2ac,41,53),(0x93f29458640294ca83179,42,51),(0x5fbfa73839f7ea40ac75,43,50),(0x12e79b1db0ab131cde669,43,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1568 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1568

namespace W113Vega13.C04.N1569
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1569
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1569.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x40fe1ee73d71b17f3db24,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020135020704]⟩,⟨2,0x2015a49345ec806ac2670,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13302052e0a240221021f021b0219020e0f0f]⟩,⟨2,0xf8d3950bbc9df4d1d258,0x110010002111,[.raw 2 0x35f7fd5 6 0x13102012f02]⟩,⟨2,0x9b5edc76c1fee0424c14,0x110011002111,[.raw 2 0x35f5fd5 8 0x131020604013302]⟩,⟨2,0xca0e8957c80c91c0efd4,0x110211000111,[.raw 2 0x35f5fd5 19 0x52e0a240221021f021b0219020e0f0f013302]⟩,⟨2,0x593606bd2cfcc2e0ef04,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013502]⟩,⟨2,0x14470a32bdab50fef4d8,0x2011010000111,[.raw 2 0x3d77fd5 8 0x134020132020604]⟩,⟨2,0x2b72e77a1334794828c4,0x2100100111000,[.raw 2 0x37df57f 8 0x132020134020604]⟩,⟨2,0x56058aa994802d21a918,0x2100101111000,[.raw 2 0x37dd57f 8 0x132020604013402]⟩,⟨2,0x7571184a0b4a7958abe8,0x111001020011,[.raw 2 0x357dff5 8 0x13502012c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1569.length) := [(0x2dbe294dd2855d8686d00,10,13),(0xab952731a3862281ed730,10,25),(0x107667ec23d8ee6e78508,10,38),(0xc1935c02731f2be4d63e8,13,35),(0x7c19abe9058b2608e3488,14,35),(0x183e2acc7669927a08e,14,43),(0x854baaa6fd9b706ef8184,14,47),(0x443af39aba13de79ece18,14,50),(0x44ac4e71f070fc49b3d0,16,32),(0x519de4fead6149dae7e68,16,49),(0x4d96ecb1335f5d533c760,17,35),(0x17f359bca6632e01e36c,17,43),(0x1f8f2384731a66e0ef508,17,51),(0xefd1817412b5c533cbac,18,35),(0x1eda8f912bc15af5e4154,18,44),(0x55f108fd21235fb9b4c8,18,50),(0x5d516db0576594219bb74,19,35),(0x74ce7f254e7a8f3f7e48,20,25),(0x1e3b1420618cfc9a1b590,20,46),(0xd111220fa556a0e8b3a8,20,49),(0x3b263c1b21569012270c4,21,49),(0xd897e848ef6333331a58,22,32),(0x45f877dae576985c7af58,22,35),(0x1f54a0ca050b1ce06e1f4,22,52),(0x7baba915d20e4493271c,23,45),(0x5ce7a0ff91cba22bd0ad8,24,36),(0x864c422920b19b73414,24,43),(0x130c720b2dd1c878bc778,25,25),(0x119c12cc3d3d57ffa7e550,25,36),(0x327cd86c9445ea80bf034,25,40),(0x58e390428e1f9bff660c8,25,45),(0x13168d18f900c8305bd44,25,46),(0x366941c4e03a19d1ad54c,25,48),(0x645b6dc0a914380491838,26,36),(0x685f1b517a8e0a2769474,26,51),(0x576fb1ea985468d7a6050,27,36),(0x53c7a1ff156873ff2c594,28,51),(0x291979ac738525f53ffd0,29,29),(0x1049ef5129d6f71749cbc8,29,36),(0x6aec7538c6e1416395e50,29,45),(0xe5f2a3dbe17f2bf3aa40,30,36),(0x2d3a3c27343d7f0a99b7c,30,40),(0x4b9a040518b589cc08e4,30,46),(0xe659117c99ff2db58e90,31,31),(0x1cf8a527379011260ccc0,31,32),(0x7af7ec84aa00eb8fdfdb8,31,49),(0xf1b1a7bb531d186f75f90,32,36),(0x19c3675021e670c8bf9c,32,39),(0x194fd0bbf9b8a994b118,32,42),(0x24d70ae2b5beeef1ca920,32,44),(0x46c39d6601bf0cc0db290,32,47),(0x2d3ed75af7f8e90a5f58c,32,50),(0x5d2d1ef8fae134578228,32,51),(0xb8e4f458ed12c2e8bc7f0,33,35),(0x4b2277181a1476f92f74c,33,49),(0xb423d8ad342e04ab9860,33,50),(0x58b1ef529033b19660e2,35,41),(0x7d885e65ba68058f3f850,35,52),(0x787712792dd1efac944,36,38),(0x54126d33efb12b10d24,38,43),(0xe9c0756e6f5363faf00a,38,51),(0x574c9642fb660e7f3e,38,52),(0x17cd3575b69bbaad5c,39,43),(0x5d8a8ded1d37f22ea54,39,52),(0x219b8f53a23d2d0c35da,39,53),(0x131f75f7f25d8bd8638cc,40,40),(0x22bf6b4ff5832c0dafa1,40,43),(0xddfb78f2be08820b86404,40,46),(0x280ccf60338135c347ec,41,45),(0x8f348893e345f22707a8,41,49),(0x59df0e39a192ea503fa,42,43),(0x3b3b2cb2103fe72faf7,43,43),(0x5b9deba4f9c8ce6d3385,43,44),(0x3d5a807abc4bc49852fb,43,46),(0x527dc40e143dac9fa33a,43,51),(0x2d6f9cf917a0ea4f3c26,43,52),(0x542f6fa3ab33a5fc9aee4,44,45),(0x3eef2f1abf90fa0aeef4e,44,49),(0x83fae6e932b08f5f1f38,45,46),(0x5ddfe32bb52cc02a7c2f4,46,46),(0x193c5dc2e569aa23c3af4,50,50),(0x314870de6c920fd5ff85a,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1569 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1569

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve1569 : AffineWireTree.Solves t1569 goal := N1569.conclusion
theorem solve1568 : AffineWireTree.Solves t1568 goal := N1568.conclusion
theorem solve1567 : AffineWireTree.Solves t1567 goal := AffineWireTree.combine t1567 l1567 goal solve1568 solve1569
theorem solve1566 : AffineWireTree.Solves t1566 goal := N1566.conclusion
theorem solve1565 : AffineWireTree.Solves t1565 goal := N1565.conclusion
theorem solve1564 : AffineWireTree.Solves t1564 goal := N1564.conclusion
theorem solve1563 : AffineWireTree.Solves t1563 goal := AffineWireTree.combine t1563 l1563 goal solve1564 solve1565
theorem solve1562 : AffineWireTree.Solves t1562 goal := AffineWireTree.combine t1562 l1562 goal solve1563 solve1566
theorem solve1561 : AffineWireTree.Solves t1561 goal := AffineWireTree.combine t1561 l1561 goal solve1562 solve1567
theorem solve1560 : AffineWireTree.Solves t1560 goal := N1560.conclusion
theorem solve1559 : AffineWireTree.Solves t1559 goal := N1559.conclusion
theorem solve1558 : AffineWireTree.Solves t1558 goal := AffineWireTree.combine t1558 l1558 goal solve1559 solve1560
theorem solve1557 : AffineWireTree.Solves t1557 goal := N1557.conclusion
theorem solve1556 : AffineWireTree.Solves t1556 goal := AffineWireTree.combine t1556 l1556 goal solve1557 solve1558
theorem solve1555 : AffineWireTree.Solves t1555 goal := N1555.conclusion
theorem solve1554 : AffineWireTree.Solves t1554 goal := N1554.conclusion
theorem solve1553 : AffineWireTree.Solves t1553 goal := AffineWireTree.combine t1553 l1553 goal solve1554 solve1555
theorem solve1552 : AffineWireTree.Solves t1552 goal := N1552.conclusion
theorem solve1551 : AffineWireTree.Solves t1551 goal := AffineWireTree.combine t1551 l1551 goal solve1552 solve1553
theorem solve1550 : AffineWireTree.Solves t1550 goal := N1550.conclusion
theorem solve1549 : AffineWireTree.Solves t1549 goal := AffineWireTree.combine t1549 l1549 goal solve1550 solve1551
theorem solve1548 : AffineWireTree.Solves t1548 goal := N1548.conclusion
theorem solve1547 : AffineWireTree.Solves t1547 goal := N1547.conclusion
theorem solve1546 : AffineWireTree.Solves t1546 goal := N1546.conclusion
theorem solve1545 : AffineWireTree.Solves t1545 goal := AffineWireTree.combine t1545 l1545 goal solve1546 solve1547
theorem solve1544 : AffineWireTree.Solves t1544 goal := AffineWireTree.combine t1544 l1544 goal solve1545 solve1548
theorem solve1543 : AffineWireTree.Solves t1543 goal := N1543.conclusion
theorem solve1542 : AffineWireTree.Solves t1542 goal := AffineWireTree.combine t1542 l1542 goal solve1543 solve1544
theorem solve1541 : AffineWireTree.Solves t1541 goal := AffineWireTree.combine t1541 l1541 goal solve1542 solve1549
theorem solve1540 : AffineWireTree.Solves t1540 goal := AffineWireTree.combine t1540 l1540 goal solve1541 solve1556
theorem solve1539 : AffineWireTree.Solves t1539 goal := N1539.conclusion
theorem solve1538 : AffineWireTree.Solves t1538 goal := N1538.conclusion
theorem solve1537 : AffineWireTree.Solves t1537 goal := AffineWireTree.combine t1537 l1537 goal solve1538 solve1539
theorem solve1536 : AffineWireTree.Solves t1536 goal := N1536.conclusion
theorem solve1535 : AffineWireTree.Solves t1535 goal := AffineWireTree.combine t1535 l1535 goal solve1536 solve1537
theorem solve1534 : AffineWireTree.Solves t1534 goal := AffineWireTree.combine t1534 l1534 goal solve1535 solve1540
theorem solve1533 : AffineWireTree.Solves t1533 goal := AffineWireTree.combine t1533 l1533 goal solve1534 solve1561
theorem solve1532 : AffineWireTree.Solves t1532 goal := N1532.conclusion
theorem solve1531 : AffineWireTree.Solves t1531 goal := N1531.conclusion
theorem solve1530 : AffineWireTree.Solves t1530 goal := AffineWireTree.combine t1530 l1530 goal solve1531 solve1532
theorem solve1529 : AffineWireTree.Solves t1529 goal := N1529.conclusion
theorem solve1528 : AffineWireTree.Solves t1528 goal := AffineWireTree.combine t1528 l1528 goal solve1529 solve1530
theorem solve1527 : AffineWireTree.Solves t1527 goal := N1527.conclusion
theorem solve1526 : AffineWireTree.Solves t1526 goal := N1526.conclusion
theorem solve1525 : AffineWireTree.Solves t1525 goal := AffineWireTree.combine t1525 l1525 goal solve1526 solve1527
theorem solve1524 : AffineWireTree.Solves t1524 goal := N1524.conclusion
theorem solve1523 : AffineWireTree.Solves t1523 goal := AffineWireTree.combine t1523 l1523 goal solve1524 solve1525
theorem solve1522 : AffineWireTree.Solves t1522 goal := N1522.conclusion
theorem solve1521 : AffineWireTree.Solves t1521 goal := AffineWireTree.combine t1521 l1521 goal solve1522 solve1523
theorem solve1520 : AffineWireTree.Solves t1520 goal := AffineWireTree.combine t1520 l1520 goal solve1521 solve1528
theorem solve1519 : AffineWireTree.Solves t1519 goal := AffineWireTree.combine t1519 l1519 goal solve1520 solve1533
end W113Vega13.C04

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C04 FlatVega
theorem pair0 (w : Vertex → ℝ) : pairMass w 0 = w (p 0) + w (p 1) := by
  change (∑ z ∈ ({p 0, p 1} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 0 ∉ ({p 1} : Finset Vertex)), Finset.sum_singleton]
theorem pair1 (w : Vertex → ℝ) : pairMass w 1 = w (p 0) + w (p 4) := by
  change (∑ z ∈ ({p 4, p 0} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 4 ∉ ({p 0} : Finset Vertex)), Finset.sum_singleton]
  exact add_comm _ _
theorem pair2 (w : Vertex → ℝ) : pairMass w 2 = w (p 1) + w (p 2) := by
  change (∑ z ∈ ({p 1, p 2} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 1 ∉ ({p 2} : Finset Vertex)), Finset.sum_singleton]
theorem pair3 (w : Vertex → ℝ) : pairMass w 3 = w (p 2) + w (p 3) := by
  change (∑ z ∈ ({p 2, p 3} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 2 ∉ ({p 3} : Finset Vertex)), Finset.sum_singleton]
theorem pair4 (w : Vertex → ℝ) : pairMass w 4 = w (p 3) + w (p 4) := by
  change (∑ z ∈ ({p 3, p 4} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 3 ∉ ({p 4} : Finset Vertex)), Finset.sum_singleton]

private def number (z : Vertex) : ℕ := match z with | .inl i => i.val | .inr j => 5 + j.val
private theorem number_agrees : ∀ z : Vertex, number z = (flatten z).val := by decide +kernel
private noncomputable def signedMass (w : Vertex → ℝ) (m : ℕ) : ℝ :=
  ∑ z, if m.testBit (number z) then w z else -w z
private theorem eval_mask (w : Vertex → ℝ) (m : ℕ) (l : Linear 13)
    (hl : ∀ i, l i = if m.testBit i.val then 1 else -1) :
    evalLinear l (weights w) = signedMass w m := by
  let f : Vertex → ℝ := fun z => if m.testBit (number z) then w z else -w z
  calc
    evalLinear l (weights w) = ∑ i, f (flatten.symm i) := by
      apply Finset.sum_congr rfl
      intro i _
      change (l i : ℝ) * w (flatten.symm i) = _
      rw [hl i]
      by_cases h : m.testBit i.val = true <;> simp [f, number_agrees, h]
    _ = signedMass w m := flatten.symm.sum_comp f

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 4 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = false
      rw [pair1]
      exact decide_eq_false (not_le.mpr h1)
    · change decide (11 / 50 ≤ pairMass w 2) = true
      rw [pair2]
      exact decide_eq_true h2
    · change decide (11 / 50 ≤ pairMass w 3) = false
      rw [pair3]
      exact decide_eq_false (not_le.mpr low3)
    · change decide (11 / 50 ≤ pairMass w 4) = false
      rw [pair4]
      exact decide_eq_false (not_le.mpr low4)
  have hs : SparseHalf w := by
    apply chosen_case w hw
    intro hc
    rw [fixed] at hc
    apply sparse_half_of_flat
    let x := weights w
    have v0 : Valid t0 x := CanonicalCaseTable.valid 4 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 4412 := eval_mask w 4412 l0 (by decide +kernel)
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 4412 (by decide)
    have e1 : evalLinear l1 x = signedMass w 4404 := eval_mask w 4404 l1 (by decide +kernel)
    have v1039 : Valid t1039 x := by
      refine push_valid 38 t1 ⟨negLinear l1, true⟩ x v1 ?_
      change 0 < evalLinear (negLinear l1) x
      rw [evalLinear_neg, e1]
      exact neg_pos.mpr (hneg 4404 (by decide))
    have e1039 : evalLinear l1039 x = signedMass w 4699 := eval_mask w 4699 l1039 (by decide +kernel)
    have v1453 : Valid t1453 x := by
      refine push_valid 38 t1039 ⟨negLinear l1039, true⟩ x v1039 ?_
      change 0 < evalLinear (negLinear l1039) x
      rw [evalLinear_neg, e1039]
      exact neg_pos.mpr (hneg 4699 (by decide))
    have e1453 : evalLinear l1453 x = signedMass w 3207 := eval_mask w 3207 l1453 (by decide +kernel)
    have v1517 : Valid t1517 x := by
      refine push_valid 38 t1453 ⟨negLinear l1453, true⟩ x v1453 ?_
      change 0 < evalLinear (negLinear l1453) x
      rw [evalLinear_neg, e1453]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e1517 : evalLinear l1517 x = signedMass w 3470 := eval_mask w 3470 l1517 (by decide +kernel)
    have v1518 : Valid t1518 x := by
      refine push_valid 38 t1517 ⟨l1517, false⟩ x v1517 ?_
      change 0 ≤ evalLinear l1517 x
      rw [e1517]
      exact hpos 3470 (by decide)
    have e1518 : evalLinear l1518 x = signedMass w 3215 := eval_mask w 3215 l1518 (by decide +kernel)
    have v1519 : Valid t1519 x := by
      refine push_valid 38 t1518 ⟨l1518, false⟩ x v1518 ?_
      change 0 ≤ evalLinear l1518 x
      rw [e1518]
      exact hpos 3215 (by decide)
    exact solve1519 x (fun j => hw.nonneg _) (weights_mass w hw) v1519
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
