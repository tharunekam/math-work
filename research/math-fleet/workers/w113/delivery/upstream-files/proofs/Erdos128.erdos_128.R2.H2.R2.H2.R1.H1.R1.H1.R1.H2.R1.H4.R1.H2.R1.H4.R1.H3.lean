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
def t1719 := AffineClosure.negative t1517 l1517
def l1719 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t1720 := AffineClosure.positive t1719 l1719
def l1720 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t1721 := AffineClosure.positive t1720 l1720
def l1721 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t1722 := AffineClosure.positive t1721 l1721
def l1722 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t1723 := AffineClosure.positive t1722 l1722
def t1724 := AffineClosure.negative t1722 l1722
def t1725 := AffineClosure.negative t1721 l1721
def l1725 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t1726 := AffineClosure.positive t1725 l1725
def t1727 := AffineClosure.negative t1725 l1725
def t1728 := AffineClosure.negative t1720 l1720
def l1728 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t1729 := AffineClosure.positive t1728 l1728
def l1729 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t1730 := AffineClosure.positive t1729 l1729
def t1731 := AffineClosure.negative t1729 l1729
def t1732 := AffineClosure.negative t1728 l1728
def l1732 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t1733 := AffineClosure.positive t1732 l1732
def t1734 := AffineClosure.negative t1732 l1732
def t1735 := AffineClosure.negative t1719 l1719
def l1735 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1736 := AffineClosure.positive t1735 l1735
def l1736 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t1737 := AffineClosure.positive t1736 l1736
def l1737 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1738 := AffineClosure.positive t1737 l1737
def l1738 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1739 := AffineClosure.positive t1738 l1738
def t1740 := AffineClosure.negative t1738 l1738
def t1741 := AffineClosure.negative t1737 l1737
def l1741 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t1742 := AffineClosure.positive t1741 l1741
def l1742 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t1743 := AffineClosure.positive t1742 l1742
def t1744 := AffineClosure.negative t1742 l1742
def l1744 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t1745 := AffineClosure.positive t1744 l1744
def t1746 := AffineClosure.negative t1744 l1744
def t1747 := AffineClosure.negative t1741 l1741
def l1747 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t1748 := AffineClosure.positive t1747 l1747
def t1749 := AffineClosure.negative t1747 l1747
def l1749 : Linear 13 := ![1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1750 := AffineClosure.positive t1749 l1749
def l1750 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t1751 := AffineClosure.positive t1750 l1750
def t1752 := AffineClosure.negative t1750 l1750
def t1753 := AffineClosure.negative t1749 l1749
def l1753 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t1754 := AffineClosure.positive t1753 l1753
def t1755 := AffineClosure.negative t1753 l1753
def l1755 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1756 := AffineClosure.positive t1755 l1755
def t1757 := AffineClosure.negative t1755 l1755
def t1758 := AffineClosure.negative t1736 l1736
def t1759 := AffineClosure.negative t1735 l1735
def l1759 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t1760 := AffineClosure.positive t1759 l1759
def l1760 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1761 := AffineClosure.positive t1760 l1760
def t1762 := AffineClosure.negative t1760 l1760
def l1762 : Linear 13 := ![1,-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1]
def t1763 := AffineClosure.positive t1762 l1762
def l1763 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,-1,1]
def t1764 := AffineClosure.positive t1763 l1763
def l1764 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t1765 := AffineClosure.positive t1764 l1764
def l1765 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1766 := AffineClosure.positive t1765 l1765
def t1767 := AffineClosure.negative t1765 l1765
def t1768 := AffineClosure.negative t1764 l1764
def t1769 := AffineClosure.negative t1763 l1763
def t1770 := AffineClosure.negative t1762 l1762
def l1770 : Linear 13 := ![-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,-1]
def t1771 := AffineClosure.positive t1770 l1770
def l1771 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,-1,1]
def t1772 := AffineClosure.positive t1771 l1771
def t1773 := AffineClosure.negative t1771 l1771
def t1774 := AffineClosure.negative t1770 l1770
def l1774 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,1,1,-1]
def t1775 := AffineClosure.positive t1774 l1774
def l1775 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,-1]
def t1776 := AffineClosure.positive t1775 l1775
def l1776 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t1777 := AffineClosure.positive t1776 l1776
def l1777 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,-1,1,1]
def t1778 := AffineClosure.positive t1777 l1777
def l1778 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t1779 := AffineClosure.positive t1778 l1778
def t1780 := AffineClosure.negative t1778 l1778
def l1780 : Linear 13 := ![1,-1,1,1,-1,-1,1,1,1,-1,1,1,-1]
def t1781 := AffineClosure.positive t1780 l1780
def t1782 := AffineClosure.negative t1780 l1780
def t1783 := AffineClosure.negative t1777 l1777
def t1784 := AffineClosure.negative t1776 l1776
def t1785 := AffineClosure.negative t1775 l1775
def t1786 := AffineClosure.negative t1774 l1774
def t1787 := AffineClosure.negative t1759 l1759
def l1787 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t1788 := AffineClosure.positive t1787 l1787
def l1788 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1789 := AffineClosure.positive t1788 l1788
def t1790 := AffineClosure.negative t1788 l1788
def t1791 := AffineClosure.negative t1787 l1787
end W113Vega13.C04

namespace W113Vega13.C04.N1723
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1723
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1723.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x34b1fde,0x111011000211,[.raw 2 0x3575ff5 31 0x19330a311930192e282d012b0620041f0c1b021a0e180416100e501b012c02]⟩,⟨2,0x160bef9a,0x1000100111200,[.raw 2 0x1fdf57f 31 0x12c0219330a311930192e282d012b0620041f0c1b021a0e180416100e501b]⟩,⟨2,0x195f772,0x111011020011,[.raw 2 0x3575ff5 31 0x1aa330531372e6e2d0226141d161b121a161930180216160d01dc19012c02]⟩,⟨2,0x115d329,0x1001002110001,[.raw 2 0x1f7f5fd 13 0x13002192d012b012632241909]⟩,⟨2,0x24348c4,0x1001001210001,[.raw 2 0x1f7ddfd 30 0x130021933142e1e2d012b6e2202200c1f141e0a1d161816101e03018219]⟩,⟨2,0x735a616,0x101001010021,[.raw 2 0x377ddfd 17 0x131021e32192c01290a240a1f0c143c0d]⟩,⟨2,0xa81198f,0x101101210001,[.raw 2 0x375ddfd 29 0x32311930412e1e280421021d021c041b0418041708130c126419013202]⟩,⟨2,0x1a6223,0x101101210000,[.raw 2 0x375ddff 12 0x131012f012e060132020004]⟩,⟨2,0x1c99ef1,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1320131012e020c08012802]⟩,⟨2,0x81c1495,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013002]⟩,⟨2,0x19dd1db,0x1010010201111,[.raw 2 0x1df7f55 12 0x1320200040131012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1723.length) := [(0x2e6d2,0,0),(0x5ce38,0,1),(0x5cdcd,0,2),(0x5cd7f,0,3),(0x5cdb4,0,4),(0x5cde6,0,5),(0x5cdac,0,6),(0x5ce23,0,7),(0x5cda6,0,8),(0x5ce25,0,9),(0x5cd81,0,10),(0x5ccca,0,11),(0x5cdc9,0,12),(0x2e77f,1,1),(0x5ce25,1,2),(0x5cc29,1,3),(0x5cba5,1,4),(0x5ceb1,1,5),(0x5cd82,1,6),(0x5cf4d,1,7),(0x5cc8c,1,8),(0x5cec8,1,9),(0x5cdc5,1,10),(0x5cbec,1,11),(0x5cf74,1,12),(0x2e744,2,2),(0x5cd62,2,3),(0x5cd0a,2,4),(0x5cdc4,2,5),(0x5ce07,2,6),(0x5cdda,2,7),(0x5cdd0,2,8),(0x5ce5a,2,9),(0x5cdae,2,10),(0x5ccfb,2,11),(0x5cda9,2,12),(0x2cc8f8e4,2,45),(0x2e800,3,3),(0x5d0c2,3,4),(0x5cc76,3,5),(0x5ce1b,3,6),(0x5cc2a,3,7),(0x5cf0f,3,8),(0x5cc93,3,9),(0x5cdda,3,10),(0x5d06d,3,11),(0x5cbc9,3,12),(0x13af2863,3,31),(0x137ca0f,3,39),(0xcb265cf5,3,52),(0x2e901,4,4),(0x5cc52,4,5),(0x5cd88,4,6),(0x5cbdc,4,7),(0x5ceb6,4,8),(0x5cbe1,4,9),(0x5cd76,4,10),(0x5d156,4,11),(0x5cc67,4,12),(0x2e741,5,5),(0x5cd92,5,6),(0x5cef8,5,7),(0x5cd42,5,8),(0x5ce4d,5,9),(0x5cdfc,5,10),(0x5cc38,5,11),(0x5ce77,5,12),(0x2e743,6,6),(0x5ccf5,6,7),(0x5ce6a,6,8),(0x5ce03,6,9),(0x5cde1,6,10),(0x5ce08,6,11),(0x5cd2f,6,12),(0x2e79f,7,7),(0x5cc5e,7,8),(0x5cdc0,7,9),(0x5cdfc,7,10),(0x5ccb3,7,11),(0x5cfcd,7,12),(0x33eab48,7,43),(0xb997e905,7,52),(0x2e746,8,8),(0x5cd2e,8,9),(0x5ce09,8,10),(0x5d012,8,11),(0x5cd5e,8,12),(0x3868aef2,8,46),(0x2e717,9,9),(0x5cdb1,9,10),(0x5cd21,9,11),(0x5ced9,9,12),(0x2e710,10,10),(0x5ce23,10,11),(0x5cdd5,10,12),(0x2e7c9,11,11),(0x5ca31,11,12),(0x177402708,11,44),(0x2e6b8,12,12),(0x5641403,12,43),(0x295383e1,12,44),(0x11dd07a73,12,45),(0x2769ed15,12,46),(0x97c47d19,12,48),(0x5f86e7ba,12,51),(0x53910c,13,43),(0x14086d25,14,36),(0x1088d7,14,43),(0xdb9417a,14,44),(0x270f47,14,48),(0xac43ed0,15,45),(0x483f7e,16,46),(0x10dc1c3e,16,51),(0x606f926,18,24),(0xa705ec9,18,31),(0xdecb54f,18,45),(0x152016cd,18,46),(0x273bac6a,18,48),(0x2f2e680d,18,51),(0xb9a9f7,20,43),(0xbcb831e,20,45),(0x10a2c3a2,20,46),(0x4ea78d,22,43),(0x1789779,22,45),(0x2e6aa6a,22,48),(0x9b8481b,23,45),(0xf12eb5,23,52),(0x534d2849,24,36),(0x981eb2,24,39),(0x35f392,24,43),(0x5fcf8dbb,24,44),(0x2f279acf,24,45),(0x285339a4,24,48),(0x3438ff65,27,45),(0x2e7e20a,27,48),(0x281275d5,29,44),(0x13a534e1,29,46),(0x2b02d035,29,48),(0xb9defdc,31,31),(0xdbc2e1,31,44),(0x1731165e,31,46),(0x2e3e21f1,31,49),(0x2437b4e2,32,36),(0xb4c113d,32,49),(0x11cd50f,34,38),(0x1849283f,34,48),(0xf3eab75,34,51),(0x22970b0,36,38),(0x18dba0e,36,43),(0x817cab61,36,44),(0x2467395d,36,46),(0x85d092c8,36,49),(0x69522c33,36,51),(0xccc8016,36,52),(0x443790,39,44),(0x13a4934,39,46),(0x2193a74,39,49),(0x6cb9e7,42,46),(0x11211ca,42,48),(0xc7a8be,43,46),(0x1598b06,43,50),(0x1fb7fd9,43,52),(0x1fb72f02,47,52),(0x1f847258,48,49),(0x5b442f3d,49,49),(0xb6eb0c7,49,51),(0x15b0887a,50,52),(0x4052b3f1,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xef4e8,![8,7,-27,2,35,4,-40,39,-26,-26,1,4,10]),(0x109361,![9,0,10,2,-16,6,2,-17,-19,-16,0,40,40]),(0x9cb44,![5,24,4,-33,-40,19,-5,23,-18,15,0,-38,26])]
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
theorem conclusion : AffineWireTree.Solves t1723 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1723

namespace W113Vega13.C04.N1724
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1724
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1724.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1677a2f1ed09ecf0f81a,0x1010110121100,[.raw 2 0x1dd775f 21 0x533053205300a24021f0618020f140a0f11013102]⟩,⟨2,0x1e5cadf1d9d1837ce8038,0x111001020011,[.raw 2 0x357dff5 23 0x133020904053405330532052c0a2406180217020f1411]⟩,⟨2,0x462d79132aee5f77493a,0x101001010021,[.raw 2 0x377ddfd 17 0x131021e32192c01290a240a1f0c143c0d]⟩,⟨2,0x335acd3dbffb2507ed28,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020134020a04]⟩,⟨2,0x24ef8de38b2ba8a4c6a,0x1110001020011,[.raw 2 0x15fdff5 25 0x133020c042d332d2e2d2d022b2828021f041c02193a185f13]⟩,⟨2,0x143d29f85b80860e5d082,0x101101210001,[.raw 2 0x375ddfd 25 0x534053105300a2e0528021d021c0218021302121415013202]⟩,⟨2,0xab193e5c0e5552464d84,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12c0201aa330531372e6e2d0226141d161b121a161930180216160d01dc19]⟩,⟨2,0x8519dcd1edbc9321f94,0x200100110100,[.raw 2 0x3fdf5df 12 0x131012e012c06012d020c04]⟩,⟨2,0x142793e71e86d8143776a,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020a04012f02]⟩,⟨2,0x145c38bd7ced2f872c4ac,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c0209040134020a04]⟩,⟨2,0x88e3536434ea92bf4a98,0x1210110101100,[.raw 2 0x1dd775f 10 0x12e020c020306013102]⟩,⟨2,0xc7587defc6f71d03cdc,0x101101210000,[.raw 2 0x375ddff 25 0x131012f012e06053405330532053014240816020f0a031411]⟩,⟨2,0xd31420ae93ffacb2916,0x110110200110,[.raw 2 0x35d7fd7 34 0x7d3305a32e7d2d1a2b152903f422321f6e1e3c1d0a1a64186e1009b0190130020304]⟩,⟨2,0x467c725996fbbe17d574,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013002]⟩,⟨2,0x243a39a5f9329307eac,0x210110101100,[.raw 2 0x3dd775f 10 0x12e0203040131020c04]⟩,⟨2,0xa4e463bbc6d042242746,0x1010010101120,[.raw 2 0x1df775f 19 0x1320205340a310a24041d0218021402120f0f]⟩,⟨2,0x1ed53e21825d04e68a02,0x1010010201111,[.raw 2 0x1df7f55 25 0x53405330532053014240816020f0a0314110131012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1724.length) := [(0x3715a5177b34a8cf9dea0,0,15),(0xce6be0696641b4989a00,0,24),(0x1e15578a01ddb8f967aec,0,25),(0x139a29817339c07761958,0,52),(0x281a10890ff2383597cfc,3,16),(0xedc122780cd543c9c95c,12,15),(0x7ff3a00fc4772ede2f956,12,51),(0x70cacbf92f24014718dc,13,34),(0x2523833282cea280cf888,13,45),(0x6ff5c5a84dd9461ee6a,14,43),(0x609df7adc9a9d3f68c14,14,49),(0x405e6e81c96cfae62b8e4,14,51),(0x364dfd9236ae05feefe0a,14,52),(0x1874f495c29efe5d1638,15,36),(0x40a0660371bc8ced9aec8,15,44),(0x8ed3aa671e2ac7557240,15,45),(0x583e874ee965a63e9a42,15,46),(0x147c0023ad1a48ed2d3f0,15,52),(0x47947c359bd484b754c60,16,44),(0x1b36feff7551275e7b79a,16,51),(0xa4bb1704d3501746b41c,18,18),(0xe4a3d8b4cff162e0148,18,39),(0x57703dced2a0b6df2ee18,18,44),(0x492fe2ec5d666e0127a9e,18,48),(0x5dd6f93d6b2a3145b29ea,18,51),(0x3e6f693f09307746bd20c,18,52),(0xa8b2e85f558f071fbe6,20,43),(0x1f3fd66df5c60445de96,20,45),(0x257f8b2a3dbd1013a54b0,20,48),(0x1bece4cf0cd34847ace0,22,24),(0x24477fc3e4644da6d278,22,25),(0xebe1081abcb073488b6,22,39),(0xf7f05598752c6ded7c5a,22,45),(0x1faf5747f403994ab69e2,22,50),(0x311c63422b8c7c74ef402,23,45),(0xe80c857174174b71ddfc,24,24),(0x60518f6e5572a5007fae,24,40),(0x124998dd4a54ee668346c,24,44),(0x4cfff1d0f85ba45f1a54c,24,48),(0x1d6cf0805a20a75996cfa,24,52),(0x16483d185b25c046ccd4,25,46),(0x1210bb6aefd94ef634d30,27,44),(0x2e8893c45de478f209c60,28,36),(0x21092029652c3c3503c5c,29,40),(0x2896c156c50aacf22cec,29,43),(0x37b163b32d6e66d006ebe,29,47),(0x54f6979ed18e1760a180c,29,51),(0x5ab8b2b3f5f1fb29b820,31,31),(0x328b309c7064479b1f972,31,44),(0x4c7da08d3d5d6d96c01ca,31,46),(0xa2ea853fb37b5772aa3c,31,52),(0x2811e6c6ad8448c2ef0b4,32,36),(0x6d4fad020fbcbc90a3ae,32,46),(0x4f290c393d0b5fc2b483e,33,45),(0xb51f828fa0eebbd3aa4a,33,46),(0x52d4e2cf23353505dae,34,41),(0x3308dc471d237dbe53ce2,36,49),(0xdda41b325e1e29ffdd78c,36,52),(0x6838db6d72990fc971e2,38,44),(0x2570fd9c6ea4fe511a6,39,39),(0x403b83800a91d2d56c,39,43),(0x27dd8862be2bc47367ae,41,45),(0x49d3d8f188cba5d28bd3,41,46),(0x2198b7aeeb8fe6f8ad54,42,45),(0x69737fba5678ccf85cc,42,46),(0x12ca3e204dc243442355,42,48),(0x222dec34c434530e39dd,42,49),(0x233d5b6a42a222d5475,43,43),(0x1056ea732fd095afadd4,43,46),(0x283f9060e4f3a481f6c0,43,48),(0x20605a2565e6efb7b236f,44,45),(0x991b3e730b8adad4319e7,44,49),(0x25b53ea80c20274f4a1fa,44,52),(0x17d6ed23992e862baa98d,46,52),(0x4b6784e8078970b585f3,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t1724 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1724

namespace W113Vega13.C04.N1726
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1726
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1726.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x18d83,0x101001010021,[.raw 2 0x377ddfd 17 0x131021e32192c01290a240a1f0c143c0d]⟩,⟨2,24626,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040131020a04]⟩,⟨2,0x1d826,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x131020c04012e020304]⟩,⟨2,20244,0x1010110101120,[.raw 2 0x1dd775f 17 0x1e32192c01290a240a1f0c143c0d013102]⟩,⟨2,0x27beb,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020131020a020706]⟩,⟨2,94821,0x1000100111200,[.raw 2 0x1fdf57f 37 0x12c0201af3401af3102ac3002ac2e01fa2d0c2b07261e20461f501b1e1a1e0e320d04f11b]⟩,⟨2,75167,0x1001010101120,[.raw 2 0x1f7775f 14 0x133013201310601310224020a06]⟩,⟨2,64127,0x110210000111,[.raw 2 0x35f7fd5 12 0x1340131012e022408012f02]⟩,⟨2,82581,0x110110001112,[.raw 2 0x35d7f57 14 0x1340131012e022402030a013002]⟩,⟨2,39295,0x1012010001111,[.raw 2 0x1df7f55 10 0x134020131012f012e06]⟩,⟨2,37480,0x1011010001211,[.raw 2 0x1d77f75 12 0x134020131012e012c020608]⟩,⟨2,18343,0x1011010001112,[.raw 2 0x1d77f57 14 0x1340201310130012e022402030a]⟩,⟨2,24333,0x1001001210001,[.raw 2 0x1f7ddfd 31 0x13002142e5f2d032b502401b4220820061f1c1e0e1d161816100e0f01c819]⟩,⟨2,18673,0x1001002110001,[.raw 2 0x1f7f5fd 13 0x13002192d012b012632241909]⟩,⟨2,15393,0x1001001110002,[.raw 2 0x1f7d5ff 14 0x1300201340131012e022402030a]⟩,⟨2,28942,0x1001201111000,[.raw 2 0x1f7d57f 12 0x12f0201340131012e022408]⟩,⟨2,70547,0x101101210001,[.raw 2 0x375ddfd 29 0x32311930412e1e280421021d021c041b0418041708130c126419013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1726.length) := [(13158,0,0),(28507,0,1),(28364,0,2),(27722,0,3),(26924,0,4),(27806,0,5),(27819,0,6),(27683,0,7),(27571,0,8),(27724,0,9),(26966,0,10),(26550,0,11),(26722,0,12),(12986,1,1),(26243,1,2),(28117,1,3),(28353,1,4),(27933,1,5),(27544,1,6),(28060,1,7),(27610,1,8),(27955,1,9),(28193,1,10),(27441,1,11),(28153,1,12),(12912,2,2),(27308,2,3),(28888,2,4),(27409,2,5),(28138,2,6),(27637,2,7),(28181,2,8),(27606,2,9),(27600,2,10),(28120,2,11),(27204,2,12),(13052,3,3),(28330,3,4),(26363,3,5),(28148,3,6),(26645,3,7),(28517,3,8),(27158,3,9),(27608,3,10),(28420,3,11),(26574,3,12),(0xd74c4,3,13),(46738,3,38),(13106,4,4),(28256,4,5),(27185,4,6),(27659,4,7),(26896,4,8),(27805,4,9),(27216,4,10),(26686,4,11),(27904,4,12),(13222,5,5),(27902,5,6),(26907,5,7),(28345,5,8),(27341,5,9),(28040,5,10),(28068,5,11),(26946,5,12),(13341,6,6),(28018,6,7),(26862,6,8),(27572,6,9),(28109,6,10),(27485,6,11),(28757,6,12),(13336,7,7),(28174,7,8),(27213,7,9),(27381,7,10),(28369,7,11),(26983,7,12),(0x203d9f,7,36),(58893,7,51),(13306,8,8),(27515,8,9),(27418,8,10),(27650,8,11),(28577,8,12),(13465,9,9),(27003,9,10),(28799,9,11),(27548,9,12),(12920,10,10),(28682,10,11),(26922,10,12),(0xdcdf6,10,49),(0xd5e8e,10,51),(12513,11,11),(27642,11,12),(12937,12,12),(0x47f5fa,12,49),(0x2206f3,12,50),(0x45f9c,12,52),(76563,13,34),(0x84518,13,48),(0x347ed,13,52),(0x1d4ac,14,44),(40881,14,52),(0x27463,15,44),(17855,16,46),(0x24e36,16,48),(0x23899,19,46),(51466,20,46),(0x415f3,20,48),(0x24997,23,46),(0x3c158,23,48),(0x24f8f,24,36),(0x8ab0d,24,45),(85621,24,48),(89165,24,51),(0x34ecc,25,46),(35739,26,46),(12918,28,46),(0x38104,29,45),(0x1b7c6,29,46),(11165,29,48),(3729,29,49),(34551,31,31),(42245,31,36),(0xb2271,31,44),(0xa92b7,31,45),(0x4b2fa,31,46),(0x85775,32,36),(1956,32,44),(0x2337e,32,45),(0x314b7,33,46),(0x5a4e0,34,49),(99431,34,50),(50874,36,43),(0xadabe,36,44),(0x231030,36,45),(0x249689,36,46),(0x183ae8,36,48),(0x1f929b,36,49),(0x4d3d38,36,52),(28059,38,44),(1329,39,43),(67356,40,46),(5494,40,51),(809,43,43),(23242,43,45),(51083,43,51),(0x1d6a96,44,44),(0x6cd0b,45,49),(0x1460d9,46,50),(0x242c86,48,49),(0x72d21,48,51),(0x1a64f,48,52),(0xffae3,49,50),(0x187fce,49,52),(0xdc0b4,50,52),(0x78a2b,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(4852,![2,0,0,1,0,1,-2,0,-2,-2,-1,4,2]),(952,![20,1,4,5,1,6,-16,-2,-20,-20,-14,40,24]),(413,![13,6,21,-3,-40,3,9,-40,10,9,3,2,5]),(24446,![0,4,-3,-2,-1,2,-4,0,1,1,0,-1,0]),(290,![21,-7,2,-13,14,-21,-15,-4,5,2,40,-5,17]),(3530,![5,11,-17,-40,26,-29,22,-27,26,-17,-15,35,-34])]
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
theorem conclusion : AffineWireTree.Solves t1726 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1726

namespace W113Vega13.C04.N1727
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1727
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1727.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,32956,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040131020a04]⟩,⟨2,0x1c21c,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020131020a020706]⟩,⟨2,0x2ea6d,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c020a311930192e1e2d012b0421041f021b0818080e020d140a2d19]⟩,⟨2,0x29c25,0x101001010021,[.raw 2 0x377ddfd 17 0x131021e32192c01290a240a1f0c143c0d]⟩,⟨2,23118,0x101001020011,[.raw 2 0x377dff5 10 0x13102012c020a020706]⟩,⟨2,22694,0x111011000211,[.raw 2 0x3575ff5 29 0xa311930192e1e2d012b0421041f021b0818080e020d140a2d19012c02]⟩,⟨2,35112,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x131020c04012e020304]⟩,⟨2,0x1f700,0x1001010101120,[.raw 2 0x1f7775f 14 0x133013201310601310224020a06]⟩,⟨2,32898,0x210110101100,[.raw 2 0x3dd775f 10 0x12e0203040131020c04]⟩,⟨2,44941,0x1011010200111,[.raw 2 0x1d77fd5 23 0x1930192e192c012b01290a1b1e160a0d4b110134020304]⟩,⟨2,61245,0x1101211001,[.raw 2 0x3f5dd7d 12 0x1280201320131012e020c08]⟩,⟨2,23811,0x100101210000,[.raw 2 0x37dddff 25 0x13402012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,14481,0x110110201110,[.raw 2 0x35d7f57 33 0x28342832142e4b2d032b01b4221e1f141e161d081c1e181e100e0f01dc1b013002]⟩,⟨2,50758,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013002]⟩,⟨2,51860,0x101101210001,[.raw 2 0x375ddfd 23 0x534053105300a2e0528021d021b021a04121413013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1727.length) := [(11087,0,0),(22548,0,1),(21294,0,2),(22929,0,3),(24306,0,4),(22845,0,5),(21812,0,6),(23699,0,7),(22626,0,8),(23566,0,9),(23912,0,10),(23632,0,11),(24036,0,12),(44890,0,45),(0x70cf3,0,48),(0x12d76f,0,50),(11906,1,1),(23054,1,2),(22351,1,3),(22594,1,4),(22913,1,5),(22666,1,6),(22910,1,7),(22620,1,8),(23100,1,9),(23286,1,10),(23028,1,11),(23190,1,12),(11018,2,2),(23497,2,3),(23435,2,4),(23408,2,5),(21942,2,6),(23588,2,7),(22371,2,8),(23664,2,9),(23736,2,10),(23510,2,11),(23871,2,12),(12169,3,3),(22630,3,4),(23537,3,5),(23625,3,6),(0x8ce2f0,3,7),(23104,3,8),(22835,3,9),(22269,3,10),(22641,3,11),(0xde8cc,3,12),(0x181eda,3,44),(11268,4,4),(22620,4,5),(23918,4,6),(22622,4,7),(23717,4,8),(22529,4,9),(22494,4,10),(22670,4,11),(22461,4,12),(11738,5,5),(23253,5,6),(22678,5,7),(22780,5,8),(22843,5,9),(22555,5,10),(22697,5,11),(22479,5,12),(11019,6,6),(23444,6,7),(22449,6,8),(23439,6,9),(23464,6,10),(23390,6,11),(23598,6,12),(11387,7,7),(23367,7,8),(22578,7,9),(22576,7,10),(22699,7,11),(22526,7,12),(17425,7,18),(0xbf537,7,34),(0x35115,7,44),(0xcb2db,7,51),(11491,8,8),(23151,8,9),(23271,8,10),(23273,8,11),(23414,8,12),(0x1022c4,8,45),(11305,9,9),(22513,9,10),(22645,9,11),(22437,9,12),(11276,10,10),(22604,10,11),(22464,10,12),(0x92101,10,51),(11353,11,11),(22570,11,12),(0x28d66f,11,44),(11183,12,12),(0x1db4f,12,43),(0xb6e94,12,45),(0xc2433,12,48),(0x5d672,13,48),(0xb7f74,14,36),(0x63af7,14,45),(24159,14,48),(0x36a06,14,50),(0x1dedf,14,52),(0x7622d,15,44),(0x2b25d,15,45),(0x3a370,16,45),(0x202ad,16,46),(0x1b2d6,18,31),(5829,18,43),(73624,18,45),(0x8febb,18,48),(34204,19,48),(65570,20,46),(0x26f82,20,48),(3498,22,43),(0x1b8d0,22,48),(93930,22,50),(0x2f837,23,45),(0x2cbc7,23,46),(0x103eb2,24,36),(0x3ba5d,24,45),(0xd5e81,24,48),(88383,24,51),(0x2b77f,24,52),(73998,25,46),(8150,26,45),(0x1c3d5,29,31),(0x4eb34,29,48),(0x1fdcb,29,49),(38001,30,46),(0x22b4a,31,34),(92209,31,46),(2615,31,52),(0xf4551,32,36),(79061,32,51),(29482,34,46),(37605,36,43),(0x1147df,36,46),(0x1d945b,36,49),(16748,38,52),(599,39,43),(0x6d3dd,40,51),(22657,42,45),(18113,42,46),(15796,42,48),(66078,43,51),(99454,44,44),(82062,46,46),(0x72cbe,46,51),(0x882b6,49,52),(0x121c64,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(34967,![2,0,0,1,1,0,-2,2,-2,-2,-2,4,2]),(86854,![0,1,-2,0,0,0,-1,1,3,3,0,-4,-3]),(641,![21,-39,-11,12,21,-27,11,20,40,-2,0,12,11]),(58377,![4,0,4,-1,-3,-1,4,-2,2,-2,-2,-2,-3]),(55,![40,4,39,-11,-32,-7,36,-19,19,-19,-24,-17,-28]),(1825,![13,18,-3,-40,6,-22,-11,1,2,-3,11,3,9])]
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
theorem conclusion : AffineWireTree.Solves t1727 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1727

namespace W113Vega13.C04.N1730
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1730
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1730.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x58d12,0x101001020011,[.raw 2 0x377dff5 10 0x13102012c020a020706]⟩,⟨2,0x22d15,0x111011000211,[.raw 2 0x3575ff5 36 0x2ac3303c23202ac2e03c22d122b0d263c1f0a1b461a32183c167815780e079d1b012c02]⟩,⟨2,0x2deb2,0x1000100111200,[.raw 2 0x1fdf57f 36 0x12c0202ac3303c23202ac2e03c22d122b0d263c1f0a1b461a32183c167815780e079d1b]⟩,⟨2,196,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12c0201aa330531372e6e2d0226141d161b121a161930180216160d01dc19]⟩,⟨2,96407,0x1001002110001,[.raw 2 0x1f7f5fd 13 0x13002192d012b012632241909]⟩,⟨2,0x2ba62,0x1001001210001,[.raw 2 0x1f7ddfd 30 0x130021933142e1e2d012b6e2202200c1f141e0a1d161816101e03018219]⟩,⟨2,29099,0x110110201110,[.raw 2 0x35d7f57 30 0x1933142e1e2d012b6e2202200c1f141e0a1d161816101e03018219013002]⟩,⟨2,1023,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1730.length) := [(21638,0,0),(44106,0,1),(43547,0,2),(43280,0,3),(43299,0,4),(43622,0,5),(43544,0,6),(43458,0,7),(43341,0,8),(43850,0,9),(43480,0,10),(43273,0,11),(43427,0,12),(21005,1,1),(43578,1,2),(43999,1,3),(43945,1,4),(43179,1,5),(43327,1,6),(44163,1,7),(43893,1,8),(42585,1,9),(43122,1,10),(43984,1,11),(43188,1,12),(0x40bd09,1,45),(0x22492f,1,48),(0x61faf,1,50),(22350,2,2),(43754,2,3),(43636,2,4),(43002,2,5),(42956,2,6),(43496,2,7),(43301,2,8),(42699,2,9),(42824,2,10),(43224,2,11),(42811,2,12),(21627,3,3),(43330,3,4),(43492,3,5),(43503,3,6),(43462,3,7),(43475,3,8),(43495,3,9),(43485,3,10),(43489,3,11),(43503,3,12),(0x53c591,3,44),(0x27c5ea,3,50),(0x5d09bc,3,51),(21671,4,4),(43570,4,5),(43518,4,6),(43360,4,7),(43437,4,8),(43638,4,9),(43621,4,10),(43447,4,11),(43610,4,12),(21827,5,5),(43713,5,6),(43584,5,7),(43663,5,8),(43663,5,9),(43793,5,10),(43751,5,11),(43831,5,12),(21882,6,6),(43585,6,7),(43618,6,8),(43862,6,9),(43693,6,10),(43576,6,11),(43693,6,12),(21369,7,7),(43153,7,8),(44001,7,9),(43997,7,10),(43251,7,11),(43951,7,12),(0xbaaa1,7,22),(0x3c2da0,7,44),(21679,8,8),(43945,8,9),(43813,8,10),(43351,8,11),(43753,8,12),(21741,9,9),(43755,9,10),(44096,9,11),(43844,9,12),(21737,10,10),(43628,10,11),(43468,10,12),(0x64476,10,46),(21600,11,11),(43569,11,12),(21738,12,12),(0x141aba,12,22),(0x59a1f3,12,44),(0x5649b9,12,51),(0x5389e,13,50),(0x28513,14,22),(0xdbbf4,14,36),(40071,14,45),(0x2117b,14,46),(0x3bf86,14,48),(30376,15,44),(0x1a678,15,46),(4901,16,46),(55957,17,48),(27893,19,45),(0x192bb,21,45),(0x562da,21,48),(0x72d14,21,50),(25684,22,22),(0x2ea0d,22,23),(57452,22,24),(22165,23,24),(0x6e086,23,50),(0x27cea,23,52),(0x57efd,24,36),(0x2067e,24,52),(617,25,43),(0x1f003,25,50),(96004,25,52),(0x9decb,27,45),(0x20545,27,48),(0x1d89d,30,48),(0x1d4f1,31,45),(47903,31,50),(93404,32,48),(61438,33,45),(0x38b95,33,50),(24006,34,39),(0x1f72b,34,43),(0x131a72,34,51),(0x6a125,34,52),(9299,36,39),(0x1a641,36,43),(0x338ba1,36,46),(0x51b3c6,36,49),(0x1ec6bb,36,50),(0x108e1d,36,52),(890,38,44),(832,38,48),(5169,39,40),(3391,39,43),(39638,39,45),(6101,39,46),(0xbf0b1,40,52),(723,41,43),(5216,43,43),(55317,43,45),(14297,43,48),(22628,43,49),(99522,43,50),(50870,43,52),(0x4832c,44,44),(0x19a74e,44,46),(0x86ecf,44,51),(77119,46,46),(0xde957,46,51),(0xb0e4b,46,52),(0x47480,47,50),(0x32699,47,52),(0x1b1ef8,48,49),(87754,50,51),(0x5848b,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1a136,![1,-3,3,0,0,-2,3,1,1,1,2,-4,-2]),(311,![25,-10,15,0,-4,-18,5,-34,-5,-21,36,25,40]),(264,![11,-40,-19,0,8,1,6,29,20,-15,-4,22,-1])]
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
theorem conclusion : AffineWireTree.Solves t1730 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1730

namespace W113Vega13.C04.N1731
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1731
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1731.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x11b7e5cec24e6332a568,0x101001020011,[.raw 2 0x377dff5 10 0x13102012c020a020706]⟩,⟨2,0x1b41871772eef8c70dc6,0x201001010011,[.raw 2 0x3f7ddf5 10 0x13102012e020c020306]⟩,⟨2,0x34556ec863e73ed0dbc2,0x111001020011,[.raw 2 0x357dff5 10 0x133020904012c020704]⟩,⟨2,0x35be02cef5b4a9606d64,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020134020a04]⟩,⟨2,0x1b0777a3d1f34197c18a,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c0209040134020a04]⟩,⟨2,0x102f8dbcd4dc9adb3dd4,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12c0201aa330531372e6e2d0226141d161b121a161930180216160d01dc19]⟩,⟨2,0x600dff7ffc5ee0fb10c,0x200100110100,[.raw 2 0x3fdf5df 12 0x131012e012c06012d020c04]⟩,⟨2,0x7a718c2ebfea213c2f4,0x1110001020011,[.raw 2 0x15fdff5 25 0x133020c042d332d2e2d2d022b2828021f041c02193a185f13]⟩,⟨2,0x11a0e324ccbc3911f90,0x1211011001011,[.raw 2 0x1d75f75 12 0x12d020c040131012e012c06]⟩,⟨2,0xbf1ba1d78285f296fc4,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020a04012f02]⟩,⟨2,0x128aa13fd40d1ed6a696,0x110110201110,[.raw 2 0x35d7f57 30 0x1933142e1e2d012b6e2202200c1f141e0a1d161816101e03018219013002]⟩,⟨2,0x8e74aa9a441d10f7f3a,0x1001001210001,[.raw 2 0x1f7ddfd 30 0x130021933142e1e2d012b6e2202200c1f141e0a1d161816101e03018219]⟩,⟨2,0x2029ed48d2b72dad228,0x110010200111,[.raw 2 0x35f7fd5 23 0x143419331e2e1422021c041a0a16021302102d13012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1731.length) := [(0x10fccd60c33cb27b1d6,12,39),(0x78136689edd46ccda32,12,43),(0x204600b5528b0da2a4de,13,44),(0x94618729230ca77fd564,13,45),(0x37dc8e15b84cc68d94,13,46),(0x309825bbf97f59d811ee,14,51),(0x6778f4d1759e6feb72e,14,52),(0x88a7019009ddb66770e6,15,44),(0xdae1cb1ba6f7174d7070,16,34),(0x3ad22b5338f23e999e8c,16,51),(0x326dc3379f17c2fe9b24,18,34),(0x135d666e6701f034372b2,18,44),(0x495305355d87c8a739b8,18,45),(0x4f22bd55a3c338c0b182,18,51),(0x40636b5047eb0194c6ca,19,45),(0x2b4cccadc2ed81a1ea40,20,34),(0xbd0a8236d0fe7aa17a,20,39),(0x39c358c32d5d73ac4420,20,40),(0x4f0157c50fdf16daac6,20,43),(0x9a3b11a51f8defde5a7a,20,45),(0x24432c8ad806d17b29fa,20,48),(0x203dcc4159c0eecc74e,20,50),(0x12931713ea4e0c624cb4,21,50),(0x3b07b80f03ccb873900,22,23),(0x12dbd9aa8f1c272b63a4,22,25),(0xcc1f5e2bd7a1fcaa50,22,26),(0x2458fec25836611f68e,22,43),(0x773045a4ef78c5132116,22,48),(0x2b31f53f63f44354a6c8,22,51),(0x195a2effecc3f2db9e4,23,24),(0x2174cc6b3579d337f00,23,40),(0x3218691b67ed4850b06a,23,44),(0x52f6de52c0d6a469e784,23,45),(0x12eb39b5c89c24bd3f8c,24,24),(0x8d1e8fc37aafd38ed4b8,24,46),(0xd998880d98e2516c0212,24,48),(0x1f806858905ed8ae64a6,24,52),(0xb15cf0283e92d06c854,25,44),(0xa3f0dee1dac7a5c7c50c,25,50),(0x435bb59e49eacfcde190,26,44),(0x1e25d0b64f356ef1d336,27,46),(0x25bb28eaaba3e9e8d4d8,28,36),(0x23a4b575e14a17d76a64,28,48),(0x4ff2a4b04b9e316f7dba,28,51),(0x42a690bf4454afc5953c,29,34),(0x3c89e6ef0c77f2a504c,29,43),(0x531513e02259fdf4a1c0,29,46),(0x1098adba1e7f84ade62e,29,48),(0x214044d1833e0b51042,29,50),(0x74a27d394111453eb394,29,51),(0x18cfe169777a2d9f5f54,31,31),(0x9980b8aa5f3458075a08,31,46),(0x70908ec53dbf49f5260c,32,36),(0x84bc36b16608ce21424,32,50),(0x2f7839c88b949683178c,33,45),(0x12b83e74e94001dc1394,34,39),(0x70c4640fc759a61d66c,34,41),(0x5162265ff1e7c1b73d54,36,46),(0x15ccd78374cb9192162,38,44),(0x73d64d0d05bcfc7bac1,38,48),(0x1e879ce2fd6bbc9f70,39,39),(0x60754c49715c3f52c8,39,43),(0x72f287b05804c70b65a,39,47),(0x38ecfa9f4f8806182e3,39,48),(0x12c719d60736f47d658,39,49),(0x755642b181b42499830,39,51),(0x595c4873f369ec4a9190,40,40),(0xe2955cf526931ab969b6,40,50),(0x31f0f6f8d4f9ce28cd5,41,44),(0x6eb433f3a39220dbed9,41,45),(0xe8b94c9788ec597c326,41,48),(0x9520c298617a368c0,42,43),(0x2b0cd9581cea8012bb5,42,48),(0x6bcc875255f893c5d7a,42,51),(0x45a2573d3affd3a3ff,43,43),(0xacddd5c9a166bc3abcb,43,48),(0xc1d5b2ad7bb29e20705,43,50),(0x112e828477bf0f6b007f1,44,45),(0x3379619bffc94445b205,52,52)]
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
theorem conclusion : AffineWireTree.Solves t1731 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1731

namespace W113Vega13.C04.N1733
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1733
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1733.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x7e40c,0x101001020011,[.raw 2 0x377dff5 10 0x13102012c020a020706]⟩,⟨2,32267,0x1200100110100,[.raw 2 0x1fdf5df 12 0x131012e012c020c08012d02]⟩,⟨2,0x259b6,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020131020a020706]⟩,⟨2,49072,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x12c0219307d2e01fa2d052b042a0629192801fa231e1c1e1902de15]⟩,⟨2,8190,0x1001210101100,[.raw 2 0x1f7775f 10 0x1330201310224020a06]⟩,⟨2,0x1ec47,0x1001001210001,[.raw 2 0x1f7ddfd 31 0x13002142e5f2d032b502401b4220820061f1c1e0e1d161816100e0f01c819]⟩,⟨2,51403,0x1001001210011,[.raw 2 0x1f7ddf5 31 0x19340f314b30192f0a2d032b14220a1d061c1a19061610107319012e020304]⟩,⟨2,50888,0x110110201110,[.raw 2 0x35d7f57 31 0x142e5f2d032b502401b4220820061f1c1e0e1d161816100e0f01c819013002]⟩,⟨2,10987,0x1001002110001,[.raw 2 0x1f7f5fd 13 0x13002192d012b012632241909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1733.length) := [(3282,0,0),(5735,0,1),(6090,0,2),(6305,0,3),(6447,0,4),(5723,0,5),(6210,0,6),(5988,0,7),(5908,0,8),(5671,0,9),(6228,0,10),(6580,0,11),(6849,0,12),(29209,0,39),(0x29d724,0,51),(0x273b84,0,52),(3507,1,1),(5467,1,2),(6136,1,3),(6090,1,4),(6206,1,5),(5549,1,6),(5805,1,7),(6205,1,8),(6046,1,9),(6335,1,10),(6353,1,11),(6306,1,12),(0x148884,1,48),(3690,2,2),(6213,2,3),(5579,2,4),(5705,2,5),(6704,2,6),(6446,2,7),(5824,2,8),(5939,2,9),(6440,2,10),(5934,2,11),(6101,2,12),(3058,3,3),(6292,3,4),(5760,3,5),(6149,3,6),(5901,3,7),(6129,3,8),(6030,3,9),(6029,3,10),(6189,3,11),(6186,3,12),(3373,4,4),(5488,4,5),(6139,4,6),(5558,4,7),(6506,4,8),(6125,4,9),(6195,4,10),(6325,4,11),(6450,4,12),(0x72504,4,50),(0x7aac6,4,51),(0xede63,4,52),(3721,5,5),(5731,5,6),(6917,5,7),(5795,5,8),(6318,5,9),(5929,5,10),(5793,5,11),(5782,5,12),(3343,6,6),(6031,6,7),(6331,6,8),(6320,6,9),(6378,6,10),(5616,6,11),(5819,6,12),(3469,7,7),(5509,7,8),(6015,7,9),(5430,7,10),(6265,7,11),(5783,7,12),(0x73985,7,22),(0x4a454,7,46),(0x9974e,7,52),(3506,8,8),(6872,8,9),(5891,8,10),(5619,8,11),(5075,8,12),(3492,9,9),(5632,9,10),(5486,9,11),(4746,9,12),(4121,10,10),(5300,10,11),(6943,10,12),(0xa9a62,10,22),(0x10104f,10,36),(0x59184,10,44),(0x19111a,10,46),(0x6e1145,10,50),(0x20a31b,10,51),(0x62088,10,52),(3585,11,11),(6951,11,12),(4020,12,12),(3286,12,43),(0x5d69b,13,44),(0x63bef,13,45),(0x37f79,13,48),(0x55bc2,14,36),(0x3fa18,17,45),(1065,18,43),(8782,19,43),(40157,19,48),(0x4d5c6,20,45),(0x3d3ae,21,45),(46328,22,31),(0xbd393,22,36),(39784,22,43),(44417,23,44),(0x30914,24,44),(133,25,43),(0xd29e1,25,45),(0xc5d11,25,46),(0x5e4f7,25,48),(0x4c907,25,50),(97990,26,45),(0xf3b39,26,48),(0x3f209,27,44),(0xcbd7b,29,45),(0x7f407,29,48),(0x42c99,30,45),(0xa389f,31,44),(0x36fd2,32,44),(82559,32,45),(0x396d2,32,46),(0x19200,32,48),(0x2b997,33,45),(709,33,52),(0x1e2fc,34,43),(0x1cdf19,35,46),(0xd8036,35,51),(0x4c8d40,35,52),(92526,36,39),(0x29588,36,43),(0x176c59,36,46),(0x88e691,36,49),(0x4a814c,36,50),(0x21103b,36,52),(28090,38,44),(4841,39,43),(0xfb50e,40,51),(1137,43,47),(0x186fa,43,48),(0x377ef,43,49),(0x6836b,44,46),(0x93c31,44,50),(0x3bc9a,45,45),(0x2ca555,45,49),(0x181a5b,47,48),(0xbe522,48,48),(0x1252d4,48,49),(0x8d4b8,49,50),(0x240bf,49,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1046,![4,23,-26,0,5,12,-29,4,-19,-19,-29,40,21]),(481,![21,-35,40,5,-9,-20,15,25,-21,-17,-19,17,21]),(464,![11,6,3,-1,-5,7,-10,-3,-14,-12,40,-11,30]),(117,![13,6,-2,9,25,-40,4,-30,15,-4,3,9,12]),(364,![18,-34,40,0,-15,-38,22,30,16,16,5,-36,17]),(837,![9,4,3,0,1,-1,-1,-7,-20,-25,40,2,39])]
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
theorem conclusion : AffineWireTree.Solves t1733 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1733

namespace W113Vega13.C04.N1734
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1734
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1734.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x424cb,0x101001010021,[.raw 2 0x377ddfd 14 0x1310201340224020c020a02030a]⟩,⟨2,42265,0x1010110121100,[.raw 2 0x1dd775f 10 0x12c020a020706013102]⟩,⟨2,0x21c90,0x1000100111200,[.raw 2 0x1fdf57f 19 0x12c02053405320220021f0216020e020d0a0f]⟩,⟨2,37762,0x200100110100,[.raw 2 0x3fdf5df 12 0x131012e012c06012d020c04]⟩,⟨2,53930,0x1000200111100,[.raw 2 0x1fff55f 25 0x12c0205340a320530052e0f2d1e24021d0414020e020d1415]⟩,⟨2,69640,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x131020c04012e020304]⟩,⟨2,1406,0x1201001011011,[.raw 2 0x1f7dd75 10 0x131020c020306012e02]⟩,⟨2,40005,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040131020a04]⟩,⟨2,196,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,32163,0x1001010100120,[.raw 2 0x1f777df 14 0x134020c0401310224020a020308]⟩,⟨2,52234,0x1001010101120,[.raw 2 0x1f7775f 14 0x134020c02030601310224020a06]⟩,⟨2,36348,0x1211011001011,[.raw 2 0x1d75f75 12 0x12d020c040131012e012c06]⟩,⟨2,0x24e95,0x1001002110001,[.raw 2 0x1f7f5fd 13 0x13002192d012b012632241909]⟩,⟨2,44352,0x110101010021,[.raw 2 0x35dddfd 14 0x1310224020a060134020c020306]⟩,⟨2,7849,0x110101011021,[.raw 2 0x35ddd7d 14 0x1310224020a0203080134020c04]⟩,⟨2,10109,0x112101011001,[.raw 2 0x35ddd7d 12 0x132020a0203060134020c04]⟩,⟨2,10603,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x1300205340a22021f021e021d0210020f0a030f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1734.length) := [(27660,0,0),(54929,0,1),(54359,0,2),(55471,0,3),(56159,0,4),(54952,0,5),(55173,0,6),(55780,0,7),(55839,0,8),(55809,0,9),(55225,0,10),(55146,0,11),(0x579f8d,0,12),(17570,0,39),(28392,1,1),(56824,1,2),(54936,1,3),(54766,1,4),(54467,1,5),(54602,1,6),(55853,1,7),(55016,1,8),(55446,1,9),(54744,1,10),(54213,1,11),(55690,1,12),(0x23b85,1,45),(27975,2,2),(54940,2,3),(55446,2,4),(55081,2,5),(54236,2,6),(56507,2,7),(55034,2,8),(55488,2,9),(54940,2,10),(53905,2,11),(54936,2,12),(0x1a475,2,48),(27683,3,3),(55468,3,4),(55409,3,5),(55408,3,6),(55383,3,7),(55388,3,8),(55400,3,9),(55382,3,10),(55385,3,11),(55404,3,12),(0x7dc58,3,24),(0xf9626,3,46),(0x1a2b60,3,50),(27783,4,4),(54237,4,5),(56484,4,6),(52861,4,7),(56175,4,8),(54907,4,9),(54912,4,10),(57201,4,11),(54874,4,12),(29225,5,5),(55093,5,6),(56614,5,7),(53571,5,8),(54607,5,9),(57052,5,10),(54896,5,11),(55521,5,12),(27792,6,6),(55139,6,7),(55991,6,8),(55329,6,9),(55375,6,10),(55893,6,11),(54464,6,12),(27828,7,7),(53935,7,8),(55335,7,9),(55501,7,10),(54558,7,11),(57291,7,12),(0x55fbd0,7,44),(0x234805,7,46),(0x3931a5,7,50),(28301,8,8),(55543,8,9),(54470,8,10),(56372,8,11),(55066,8,12),(27925,9,9),(54790,9,10),(55058,9,11),(56360,9,12),(28086,10,10),(55471,10,11),(55164,10,12),(0x18c861,10,34),(0x2d7174,10,36),(0x5a2668,10,50),(0x2796e9,10,51),(0x40cc4,10,52),(28261,11,11),(53657,11,12),(44948,11,44),(0x213e4d,11,48),(28311,12,12),(30797,12,43),(0x76e65,13,45),(0x328c9,13,48),(0x2e638,17,44),(0x53b2b,17,48),(0x5df1d,18,44),(64469,19,45),(0xa2cab,22,36),(1372,22,39),(7455,22,43),(88136,22,51),(15306,23,50),(0xe54ff,24,45),(0x6e120,24,48),(78158,25,45),(0x6eae4,26,48),(0x678ed,27,45),(0x3f6cb,27,48),(0x19efb,29,45),(0x54e13,29,48),(0x355fa,30,45),(83081,31,31),(0x4f48d,31,44),(0xb82a1,31,45),(0x38e34,31,46),(83731,32,46),(0x1d9db2,34,36),(8101,34,38),(37653,34,47),(52318,35,46),(0x1b8d1,36,38),(17141,36,39),(0x213cc,36,43),(0xb42a3,36,46),(77229,36,49),(0x68f867,36,50),(0x10bb8d,36,52),(20666,39,52),(1528,43,43),(23512,43,45),(51104,43,46),(8113,43,48),(13968,43,50),(45061,43,51),(0x480c6,44,46),(0x4ce84,46,52),(0x68578,47,52),(0x420e5,48,49),(0xf4ceb,48,50),(0x22732f,50,52),(0x7a919,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b13c,![1,0,-1,0,2,0,-2,2,-2,-2,-3,4,2]),(111,![19,7,33,0,-37,0,16,-40,-11,-13,-5,20,19]),(478,![12,-40,19,0,8,-18,11,19,1,-3,24,4,18]),(71031,![1,2,1,0,0,-4,-1,1,1,2,-3,-2,3]),(29,![7,19,9,0,-4,-40,-8,9,15,24,-26,-19,27]),(3399,![7,-11,-13,0,38,-40,18,-40,34,-4,-15,34,-30])]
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
theorem conclusion : AffineWireTree.Solves t1734 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1734

namespace W113Vega13.C04.N1739
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1739
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1739.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xcebe3e3e66d50ee8b8,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013302]⟩,⟨2,0x28e5e01cc234f78b3e0,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013302]⟩,⟨2,0x4f8ee68df1f5345e04c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13502012802]⟩,⟨2,0x54ef76c46fed6632cb0,0x1000100111200,[.raw 2 0x1fdf57f 32 0x12c0201963301963001962e01962d062b01263c1f0a1b0a1a32183c0e02c517]⟩,⟨2,0x24fef837c7d6687a97c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020704]⟩,⟨2,0x25351c876fdacdc31c0,0x111001020011,[.raw 2 0x357dff5 8 0x13302012c020704]⟩,⟨2,0x1e8d3e1e04e97ae872c,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x12c0219307d2e01fa2d052b042a0629192801fa231e1c1e1902de15]⟩,⟨2,0x26e3028ecff213a8e60,0x1001001210011,[.raw 2 0x1f7ddf5 29 0x5335f30052f022b0221121d161902160212141050036917012e020304]⟩,⟨2,0xe9cd0912a070ce91e8,0x1001001211011,[.raw 2 0x1f7dd75 28 0x5335f30052f022b0221121d161902160212141002a2036917012e02]⟩,⟨2,0x440d95bcaea02fc1490,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013102]⟩,⟨2,0x16cff8965add9772a84,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502012f02]⟩,⟨2,0x2bdc420700cb4ec1640,0x110110001112,[.raw 2 0x35d7f57 6 0x13202013002]⟩,⟨2,0xbc33983ffaf6b50a90,0x110110201110,[.raw 2 0x35d7f57 31 0xf32142e5f2d032b502401b4220820221e0e1d161816100e0f01d719013002]⟩,⟨2,0x8820396bdbdb768770,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013002]⟩,⟨2,0x3811f09bb623297f98,0x1001001210001,[.raw 2 0x1f7ddfd 31 0x130020f32142e5f2d032b502401b4220820221e0e1d161816100e0f01d719]⟩,⟨2,0x100b57438d5324adad8,0x1001001110002,[.raw 2 0x1f7d5ff 6 0x13002013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1739.length) := [(0x1924e570a54978d444,0,39),(0x35ab8209cd2dd874618,3,38),(0x91a78e7956d36f9a760,11,28),(0x35a5c64cdf6defb0560,11,32),(0x1cf6d3084060c6ef438,13,45),(0xc9fd2ac7c1ac43b692,14,43),(0x10a9cb9faec5096f70,16,34),(0x84dd43b1f294529b2e,16,43),(0x3f799681e155ff6e070,16,46),(0x2b2de4bcf3f34837044,17,44),(0x31d6d71c9b706534e0,18,18),(0x31d6d71c9b706534e0,18,22),(0x39e5de5aaa2f728d640,18,28),(0x28b529c5fac7fd188c0,18,29),(0x23b3f40365f5185c160,18,34),(0x88ef771af94606350c,18,43),(0x6c7b220a57b4e73a4dc,18,52),(0xb66152d7c0389f562e0,19,44),(0x7d83d1251955b15f9c,20,43),(0xe0ef9cfa10d1261a098,20,45),(0x33176851964a9c428e8,21,36),(0x81d41aed355a46f9964,21,45),(0x10aaa2796e87b0542e0,22,34),(0x75d5f3c9679ccd8fbf8,22,36),(0x4a007a1197107410ae4,22,53),(0x1321b6e1bafcbe56548,23,23),(0xdd8c299cb76ffbcba4,23,43),(0x1242ebba73ae4e55664c,23,45),(0x1b4ab904e8932abd26c,23,48),(0xe15c04bbcd29e5fef80,23,49),(0xc3af5081801f3e7008,24,24),(0x2ddd2e5184721661480,24,40),(0x94af82bec7ac058c4fc,24,48),(0x4af20548833d00e5330,24,49),(0x136c601ca997d9034528,25,48),(0x1c8260e67f6702085d8,26,44),(0xd54e2d30f232fba0580,28,36),(0x3f9110a6e976ec0c3d0,29,29),(0x5544445f01a9f19bd0,29,32),(0x76f4986f7944a300d00,29,35),(0x9d2086acbc06b780a0,29,36),(0xc35a561497bf6af3e40,29,40),(0xe7b9f18b939f554e8c,29,43),(0x885f839fe50d61bcb24,29,45),(0x105f0eb1065007b9fa78,29,46),(0xbeceb73f77c0e253224,30,44),(0x29f8a6521d57418360,31,43),(0x28f1fcaa4b2dd960b58,32,46),(0x7f62859e9e9682fda1c,32,53),(0xfc2f9c9d8dacc2ddde8,33,45),(0xc816a8c58538c09acb0,34,34),(0xe6899cdf41e53951958,35,52),(0x4ee847a608a2e65b41c,35,53),(0xb1f9229c259e254d14,36,38),(0xe6fa5bf6c024262a0,36,41),(0x950902ca02b71beae8,38,44),(0x97f259d12e6573bd62,39,40),(0x2266b3b0419931c453,39,43),(0x28a7fd42989c00f822e,39,45),(0x23e969cee1566fb04b8,39,46),(0x2af5c69e7a20c49551c,39,48),(0xac8172860a2cfd7b4c,39,52),(0x2bcf6651dfe4f67710,40,41),(0x1eeea9954d37c54aaec,41,45),(0x202d24e748981df5e18,41,48),(0x5da895d44a4da709e,42,43),(0x123fda2d08efdfbd70,42,49),(0x40fbe96b3d6daf19a0,42,52),(0x62f82a05adc868b5ea,43,44),(0x1c8d1ee6afd8d41598,43,49),(0x12d03b2161ff135d305,43,53),(0x262fd57ae6b7a4311300,46,49),(0x1efc9f54c3e3837ee8e,46,52),(0x19cc98832f98c690d32e,48,52),(0x3e66fe016c525dde2cc,49,53),(0x15fc93dc8d85f0b36f06,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 97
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
theorem conclusion : AffineWireTree.Solves t1739 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1739

namespace W113Vega13.C04.N1740
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1740
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1740.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x50283d8df47ba3c2e,0x1000100111200,[.raw 2 0x1fdf57f 32 0x12c0201963301963001962e01962d062b01263c1f0a1b0a1a32183c0e02c517]⟩,⟨2,0x3a4f62b532c4a4c3e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020704]⟩,⟨2,0x2d9e17c93d836d9a8,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013302]⟩,⟨2,0x28bc7b6f9d893877e,0x1110010001211,[.raw 2 0x15f7f75 29 0x13402643501c830642e092b04260a201e1f281d0a1b28180a1701e117]⟩,⟨2,0x84de220db42fa73c,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13402013502]⟩,⟨2,0x23d1ead29c01dbe98,0x111001020011,[.raw 2 0x357dff5 8 0x13302012c020704]⟩,⟨2,0x317d9d7afbce108b0,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013102]⟩,⟨2,0x14cdd15e85c4864be,0x1110010001121,[.raw 2 0x15f7f5d 11 0x134021935012b01291907]⟩,⟨2,0x7ea629e1432ad6b8,0x1101211000,[.raw 2 0x3f5dd7f 34 0x1350203a93401af3001af2e062b052a0629322301fa220a21282032190a1003c219]⟩,⟨2,0x80513abede199c14,0x1101110020,[.raw 2 0x3f5d5ff 11 0x1935012b01291907013402]⟩,⟨2,0x2e506151cbe97be8a,0x110110001112,[.raw 2 0x35d7f57 6 0x13202013002]⟩,⟨2,0x770a6a65157b13e2,0x110110201110,[.raw 2 0x35d7f57 31 0x7d357d324b2e7d2d072b022901fa223c1e0a1d0a1a3c10320f03db19013002]⟩,⟨2,0x74f23bc4c53045e4,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013002]⟩,⟨2,0x2a013f4a202f32948,0x1001001210011,[.raw 2 0x1f7ddf5 29 0x5335f30052f022b0221121d161902160212141050036917012e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1740.length) := [(0x70a00717b7b2e44,0,42),(0x30095d4bce69c3f7c,3,38),(0x7b2ff0af5133cc450,11,28),(0x1d33f396c60c08f68,11,32),(0x13c86c4589b94e400,13,36),(0x12a905e695a809d4,13,43),(0x37b7498fc070580ae,13,53),(0x5fa7d4e35c31238,14,31),(0xe3f468d3fed68b98,15,52),(0x2cd5de5496a25e3e4,16,46),(0x1ea1a3772b6c8ee,17,43),(0x9854a17d8128ee02e,17,44),(0xa16b18f08710f5750,17,52),(0x457a0ce471073b014,18,28),(0xcde67189839d7564,18,34),(0x5b51c69f778f9c44,18,43),(0x506c15c4bbe67362,18,46),(0x1bb92b2cacc2d250,19,34),(0x14f092a68d73de3c,19,43),(0x73bb2b25ef844abc,20,43),(0xaa4bb2fcb8d2c6da0,20,45),(0x85e0c0304c13b6b00,20,46),(0x1d95f37ea46ff4720,20,48),(0x39141fe99661b8c38,21,45),(0x6481e213d81f2520,21,52),(0x2175054959ded3668,22,23),(0x2c91ed31e5d9e468c,22,36),(0x9644fce0d337ac4f4,22,52),(0x4d1c33017924c9fa,23,43),(0x4daec9dab7c552a8,23,45),(0x7eec95cb34664b872,23,49),(0xb29503de48f462e,24,43),(0x971277c3766bb8526,24,48),(0xefbf9b34169eff6c,24,49),(0xbf0c252094a1536d2,24,53),(0x1972f445d65b6cc8,25,25),(0x916620b8e75f9dcca,25,48),(0x4af1c9c22d53a5a70,26,36),(0x643c462324b2df86e,27,53),(0x1ca667f2c71d09eb4,28,29),(0x134777449902de5cf4,28,36),(0xb305ec733243e0c2,28,46),(0x29663e6e1380f71b4,29,29),(0x2a9b98bc0c21ca09c,29,34),(0x3fd9c5d86b6d9c76c,29,40),(0xd370b02400fa3836,29,43),(0xc7b520ae357dcd5f6,29,45),(0xf397b6a7bd04713d0,29,46),(0x80b564473a0527f1c,29,53),(0x1621f8ebbce3046e8,31,31),(0x3454d658f3146418,31,39),(0x58d2e6a8818b85f8,33,45),(0x2c4143beedb843844,34,34),(0x9e61b1bf6afe6308,36,38),(0x80b922bc36f2de2a,36,41),(0x2a8697aa9ab9273,38,43),(0x55186c0459237cb0,38,45),(0x1c0c3271bec1af239,38,53),(0x15c790c601864432,39,43),(0x8634e34270494e8a,39,45),(0x17f1a33e9b3fa991e,39,46),(0x247cacb1da2370be1,39,48),(0x3e4cb252b791243,39,49),(0xb68c651560d657e5,39,52),(0xc831240c470f4d82,39,53),(0xa825e7e0217cfa80,41,45),(0x27971445f65eaa74f,41,48),(0x17a8eac752d35ac8,42,43),(0xbbca595be015ade4,42,45),(0xd3685ecb14c16f4,42,46),(0x2f77ec93f302da8,42,50),(0x11bfed78a179ac0ba,43,44),(0x84319af5a390f3b4,43,47),(0x267ba354d6b5ba823d,44,46),(0x823eff6834919f657,45,49),(0xc8806feac354320b7,46,46),(0x134ac2e437294e12a3,46,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 90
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
theorem conclusion : AffineWireTree.Solves t1740 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1740

namespace W113Vega13.C04.N1743
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1743
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1743.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1780b22811826d1e0,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013302]⟩,⟨2,0x627e9e4dac32e691b8,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x12c02323619337d2e01fa2d042b052a042901c823281c461902f715]⟩,⟨2,0x259eaec98773d9b408,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0x42e496f3de2e7d5f00,0x1000100111200,[.raw 2 0x1fdf57f 32 0x12c0201963301963001962e01962d062b01263c1f0a1b0a1a32183c0e02c517]⟩,⟨2,0x57373505c36d6ad7a0,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013302]⟩,⟨2,0x5454f28086038a08e0,0x111001020011,[.raw 2 0x357dff5 8 0x13302012c020704]⟩,⟨2,0x3ea720ad8b812d4ea0,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013102]⟩,⟨2,0x10b37061379a0a3680,0x110110201100,[.raw 2 0x35d7f5f 33 0x12e012d012c0605335f30052f282d282c022b0221121d16190216021214106919]⟩,⟨2,0x1c0a4c26a5825d0500,0x110110200100,[.raw 2 0x35d7fdf 31 0x12e0205335f30052f01912d01912c022b0221121d16190216021214106919]⟩,⟨2,0x343e32527e68ab620,0x1101210000,[.raw 2 0x3f5ddff 10 0x1340201320223020c06]⟩,⟨2,0x6347b2e09d9edba40,0x110210001111,[.raw 2 0x35f7f55 8 0x132020134020c04]⟩,⟨2,0x3689bb9696eb6eef80,0x110110001112,[.raw 2 0x35d7f57 6 0x13202013002]⟩,⟨2,0x133c99eff5e5687f40,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013002]⟩,⟨2,0x1272e1982a901a7200,0x1001001210011,[.raw 2 0x1f7ddf5 33 0x5335f30052f282d282c022b0221121d16190216021214106919012e012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1743.length) := [(0x5c65801b169a787450,3,14),(0xb99f606e338e8ff40,3,38),(0x44ecc62cfc7ebe63c0,12,15),(0x647b703c432a9fb0380,12,35),(0x1d4fdfcac48ba33d80,13,13),(0x25407af51dab452d80,14,31),(0x3aadf151895b4b7138,14,44),(0x1ebc3ee7f5212f68a0,14,49),(0x34b5eb7c4dfe1a8de6,15,45),(0xc56eb030be1e9e7f40,15,53),(0x716ba8c072b50bb4e0,17,44),(0xc854e4b27a4af05cc0,17,54),(0x46b9bfc909b6179500,18,31),(0x32f8f6575a3cc3cc0,18,43),(0x589099d57039805320,18,50),(0x48351c00f5f78bd80,19,54),(0x1f0c92d9b5755f2e0,20,43),(0x8e6c80118587244cfa,20,45),(0x2a935aee8ee89159a0,20,46),(0xc6e8605ed44f0efb86,21,45),(0x3aa8bbba76807d9240,22,31),(0x1b499826f0f998f40,22,43),(0x73433e6f764c15a820,22,49),(0x73433e6f764c15a820,22,53),(0x30261fa8a7a5b6c180,23,24),(0x30d549b180af851c0,23,43),(0x15afc0a1059881de580,23,48),(0x420813fa71166ec820,23,54),(0x612acd5eb8efe1f180,24,40),(0xbbd9eb98a91eb31a0,24,43),(0xb76597827083e9d3c6,24,45),(0xe10614d8524538c2c0,24,52),(0x336f32d952b1596e80,24,53),(0x44c0738673bbd812a0,24,54),(0x4c7d42c9640fe02b00,25,53),(0x11cc006f85398fd55c0,26,36),(0x4035c32785e1ec8c0,26,43),(0xcaebe29d6ff17ef660,26,48),(0x2a3de1307c2fa12f00,26,53),(0x1bf0070fa8a24dd100,27,31),(0x1e12ac5f1b8cefc566,27,45),(0x174878e08ba47baa0,28,43),(0x36dae0edbbf3f2b0e0,28,50),(0x13904e6551698daec0,29,31),(0x2c5ff5418c7eb3b00,29,43),(0xf009ca7d6397bf9040,29,50),(0x80ae6893ddecce1440,29,51),(0x143e99edd22b509f560,29,52),(0xa784d5c0179942a680,29,54),(0xb81a248870e71c660,30,53),(0x9a76bb3ec8d098860,31,39),(0xb33ffc1b5365ac625a,31,45),(0x2420bb19ca41b713100,32,36),(0x3400e79cd7cc87d040,32,53),(0x1f452aa8eb2b3c8946,33,45),(0x1d0d7f0014940e89c0,33,54),(0x412dcbd4c36f391b000,36,46),(0x1a01bfcea918a09040,38,45),(0x1189180fa8cc4327e0,38,48),(0x6bacb500e27d0cac0,38,53),(0x9af6863c12a05570,39,43),(0xeaf04c7f5e6e58b0,39,46),(0x21a57c527dbc2374c0,39,48),(0x6459ef2dd25be103d0,40,40),(0x5d16792b6193ecba0,40,43),(0x188c7b31613d4b93f40,40,50),(0x5e5d1dc57ad63f50,41,43),(0x1572fdd7444cb6e35e,41,45),(0x3b248e5c6be863d140,41,48),(0xfc4f600ac81c42770,41,54),(0x2ca35377ae5447c90,42,43),(0x7acca798b98c39b7,42,45),(0xc964816be2632a6a0,42,48),(0x135d8a615d0e4a1c40,42,54),(0x14b675bed45bbf4ab7,43,45),(0x281491acb44db01dfb0,46,49),(0x76609b0fede5e17cb0,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 94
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
theorem conclusion : AffineWireTree.Solves t1743 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1743

namespace W113Vega13.C04.N1745
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1745
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1745.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x7899b3bacedd2d695dc,0x1000110120100,[.raw 2 0x1fd77df 14 0x136012e012c060133012d012c06]⟩,⟨2,0x761073b5c5a0135a838,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013302]⟩,⟨2,0x3ddfdbd92b38f4fe0e4,0x1000100111200,[.raw 2 0x1fdf57f 32 0x12c0201963301963001962e01962d062b01263c1f0a1b0a1a32183c0e02c517]⟩,⟨2,0x1652bcbd72f35be80e28,0x1000100211100,[.raw 2 0x1fdfd5f 33 0x12c021934323001fa2e048d2d0a2b092a0b2903f42332220a1f501c501905ee19]⟩,⟨2,0x15404c0dff00ea1d58,0x1000102110100,[.raw 2 0x1fdf5df 13 0x1930012b012632241909012d02]⟩,⟨2,0x104a589070a2cd4aece0,0x1000120110100,[.raw 2 0x1fdf5df 10 0x136012e012c06012d02]⟩,⟨2,0x11ca6db73345ca0e1b74,0x20110101100,[.raw 2 0x3fd775f 8 0x137020133020c04]⟩,⟨2,0xed587df8ca1205fed64,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13702072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x1bae91d82e379ec8e3c,0x1100210101100,[.raw 2 0x17f775f 27 0x135021e371e3619311930052f142d142c012b0221221d02163c17]⟩,⟨2,0x13085bc7051b0a5a268,0x111001021011,[.raw 2 0x357df75 14 0x133012d012c060136012e012c06]⟩,⟨2,0x6b92719c441fc56a024,0x1121001010011,[.raw 2 0x177ddf5 8 0x133020c04013702]⟩,⟨2,0x1092174061cbe6750e50,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013102]⟩,⟨2,0x354dbdbc767b8de0c00,0x110110200100,[.raw 2 0x35d7fdf 31 0x12e0205335f30052f01912d01912c022b0221121d16190216021214106919]⟩,⟨2,0x32d617bd31ff8a5a2dc,0x1101210000,[.raw 2 0x3f5ddff 10 0x1340201320223020c06]⟩,⟨2,0xdb0cd01a359ad104474,0x1110010201111,[.raw 2 0x15f7f55 10 0x1320223020c06013402]⟩,⟨2,0x5e4661318ad97f329f4,0x111011001021,[.raw 2 0x3575f7d 11 0x12d02192c012b01291907]⟩,⟨2,0x9b3a10f541a0035850,0x111010201110,[.raw 2 0x3577f57 15 0x192d012b0126322219090130022404]⟩,⟨2,0x29a001d32ad7c8a0f14,0x1101021010011,[.raw 2 0x177ddf5 8 0x136020b04013702]⟩,⟨2,0x3ec991d91e259a9783c,0x1101201010011,[.raw 2 0x177ddf5 23 0x1e361935052c012b161d0c120210020e280c3713013702]⟩,⟨2,0x2edfea238f0972bb248,0x111012001110,[.raw 2 0x3577f57 13 0x192d012b012619070130022404]⟩,⟨2,0x50c23cacb8e9b8fa260,0x1001001211011,[.raw 2 0x1f7dd75 31 0x5335f30052f01912d01912c022b0221121d16190216021214106919012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1745.length) := [(0xf16634f4a9c1741acb4,0,41),(0x1fddffd72a9441caee8,0,42),(0x1cee849c2ce6b744ad8,3,38),(0x828597f2f7cc3021840,3,42),(0xe5978313227f51261e0,12,14),(0xaf747b3f4498850b608,13,13),(0x2b97f214da78c87edac,13,54),(0x65ac2f7a63ff14b45b8,14,14),(0xb300efaf932ff54c890,14,18),(0x2076c5bbc61a773f2d8c,14,45),(0x5603a1ebc9a9d3a868c,14,48),(0x141fa6d661faff9fa44,16,43),(0x36c6a9e5bc101dc2f6c0,16,50),(0x182aee1e2ba212cd6390,18,18),(0x4c80f91eaad8d2c82cc,18,43),(0x1a25ac5ebe8595671a,19,43),(0x49595c4b051f338bec4,20,48),(0x263c81dcf0a645a14044,22,50),(0x18e47448020e005d55ec,22,54),(0x28be41e0afe8a25dbf8,23,35),(0xac28730e05b1aa09ee,23,43),(0x13751827e8e96c69b1ec,23,45),(0x1c62f88cddadee136af4,23,48),(0x133b6ae0dc3e4d7e9490,23,51),(0x13e3e83a7cac104d3de,24,43),(0x6172658360b53fc294f0,24,48),(0x2c877b1e0434273125fc,24,52),(0x25a794ae4983ab974018,25,45),(0x3ab4977efda16e7298,26,45),(0x15d716099d8bccb33c68,26,48),(0x1fde2db1f05fedd85a48,26,53),(0xb84cf07b52d00e18414,27,48),(0x1a9580fcde8362fbab48,28,31),(0x28ad5c9c611aa9064818,28,36),(0x156a4ed0d64c89696e28,28,50),(0x6cda06948d457570164,28,53),(0x241b7487683f238e7a78,29,29),(0x3657656cbdd57ccaf98,29,32),(0x347b3f81d619ba8401a,29,43),(0x1395ac492033c8909984,29,52),(0x593f3aebe4140e22414,30,53),(0x25924c7a3bec6fa58,31,39),(0x21fb8cb54a52169ead6,31,43),(0x193ece96cafe2fcc4754,31,46),(0x24987109fd1d11972b70,31,48),(0x344e3b272ce58a5accfc,32,53),(0x19c1f76d7f394d7d7ecc,33,48),(0x311e5361ec87c07e138,35,54),(0x463d59dbda338ac537c,36,38),(0x4656702b16b3a350dd2c,36,46),(0x22f19de6c131638a2fc,38,45),(0x455ac92f325cc6a188,39,43),(0x4da79946a7058e0a34c,39,45),(0x59ef057ae4be1d52510,39,48),(0x5cfb9e45480ddce5f24,39,55),(0xd20cd4e5f794d4d93dc,41,48),(0xc1ef6c9c7123e41ac5a,41,53),(0x11229e1b0bacfc70fc,41,55),(0xcde79d904495f0bd76,42,43),(0x63ed0eb37500606d9a,42,45),(0x3b55c513a0bb35993fe,42,48),(0x6992618965f00da0f9c,42,55),(0xc7d199ce568959a33,43,43),(0xcbef7dd948d387c1fa,43,44),(0x559ae237bca3bd64b3b,43,53),(0x904c4d7d85059a786f0,43,54),(0x9fa6d3216602d54049c,46,55),(0x73420077ef50e94eaabe,52,52),(0x1fe098bab20ffa6ff18e,52,55),(0x42e5d39ac6a1b3e92598,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1745 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1745

namespace W113Vega13.C04.N1746
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1746
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1746.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x48a2854,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013302]⟩,⟨2,0x380abb0,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013302]⟩,⟨2,0xddf5c0,0x1000110120100,[.raw 2 0x1fd77df 14 0x136012e012c060133012d012c06]⟩,⟨2,0x8e6a295,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x13702012e012d012c06]⟩,⟨2,0x6e0b52d,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013102]⟩,⟨2,0x98e023,0x2101001010011,[.raw 2 0x377ddf5 6 0x13702013102]⟩,⟨2,0x12de432,0x1201001011011,[.raw 2 0x1f7dd75 10 0x137012d012c06012e02]⟩,⟨2,0x1612c36,0x1000100211100,[.raw 2 0x1fdfd5f 33 0x12c021934323001fa2e048d2d0a2b092a0b2903f42332220a1f501c501905ee19]⟩,⟨2,0x571954a,0x1000120110100,[.raw 2 0x1fdf5df 10 0x136012e012c06012d02]⟩,⟨2,0x10d7ed3,0x1200100110100,[.raw 2 0x1fdf5df 10 0x137012e012c06012d02]⟩,⟨2,0x41747b4,0x1000100121100,[.raw 2 0x1fdf75f 15 0x12c0201360133012e012d0204020b]⟩,⟨2,0x7bcbf38,0x1000100111200,[.raw 2 0x1fdf57f 32 0x12c0201963301963001962e01962d062b01263c1f0a1b0a1a32183c0e02c517]⟩,⟨2,0x1438ce0,0x1101210000,[.raw 2 0x3f5ddff 10 0x1340201320223020c06]⟩,⟨2,0x13ca3f6,0x1110210001111,[.raw 2 0x15f7f55 8 0x132020c04013402]⟩,⟨2,0x5e1c9,0x110210001111,[.raw 2 0x35f7f55 8 0x132020134020c04]⟩,⟨2,0xae98a47,0x1110010201111,[.raw 2 0x15f7f55 10 0x1320223020c06013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1746.length) := [(0x3837a,0,0),(0x704f4,0,1),(0x706f5,0,2),(0x7053d,0,3),(0x7044f,0,4),(0x705fc,0,5),(0x7068e,0,6),(0x70388,0,7),(0x70408,0,8),(0x70130,0,9),(0x70652,0,10),(0x70737,0,11),(0x70564,0,12),(0x3cba7b0d,0,35),(0x1d09d1f18,0,36),(0x97d383,0,51),(0xaf7c3952,0,55),(0x3835a,1,1),(0x7047d,1,2),(0x70413,1,3),(0x705cb,1,4),(0x7044f,1,5),(0x70436,1,6),(0x704ae,1,7),(0x70589,1,8),(0x70756,1,9),(0x703b4,1,10),(0x70683,1,11),(0x70450,1,12),(0x38306,2,2),(0x70460,2,3),(0x703dc,2,4),(0x70556,2,5),(0x706cd,2,6),(0x70579,2,7),(0x70486,2,8),(0x70373,2,9),(0x706b3,2,10),(0x704c2,2,11),(0x70637,2,12),(0x382e1,3,3),(0x7058a,3,4),(0x70588,3,5),(0x70559,3,6),(0x7059f,3,7),(0x70569,3,8),(0x70582,3,9),(0x70573,3,10),(0x70548,3,11),(0x70581,3,12),(0x602c17e7,3,37),(0x100b372,3,41),(0x380f7826,3,49),(0x382ea,4,4),(0x70598,4,5),(0x70443,4,6),(0x704f5,4,7),(0x70445,4,8),(0x704be,4,9),(0x7058d,4,10),(0x70572,4,11),(0x705d5,4,12),(0x38308,5,5),(0x70667,5,6),(0x702d9,5,7),(0x704e7,5,8),(0x70316,5,9),(0x70523,5,10),(0x7084c,5,11),(0x7045d,5,12),(0x38428,6,6),(0x7035a,6,7),(0x70437,6,8),(0x6ffec,6,9),(0x7069c,6,10),(0x70617,6,11),(0x704a0,6,12),(0x125d416e,6,44),(0x38442,7,7),(0x708a5,7,8),(0x70c16,7,9),(0x70242,7,10),(0x70119,7,11),(0x70386,7,12),(0x80f2db5,7,45),(0xe79cc172,7,49),(0x381f2,8,8),(0x704cc,8,9),(0x707c7,8,10),(0x70020,8,11),(0x707a5,8,12),(0x3852e,9,9),(0x70672,9,10),(0x6fbd5,9,11),(0x708a8,9,12),(0x380fa,10,10),(0x709b3,10,11),(0x70196,10,12),(0x3854e,11,11),(0x7087f,11,12),(0x3812e,12,12),(0x1fa770a,12,43),(0x748d306,13,34),(0x277cdbb4,13,48),(0x166bf2f0,13,53),(0x197872d0,14,34),(0x5d3371b,14,36),(0x19e4e35,14,43),(0x1d61dbb5,14,45),(0x483387a,14,53),(0xc00bd73,15,45),(0x603e0d5,15,48),(0x39a86a,16,43),(0x7627534,16,50),(0x195b7016,17,44),(0xbd46947,19,48),(0x157f25d,20,43),(0xe5628a0,20,45),(0x2dd59a2c,20,48),(0x837a04b,21,48),(0x1014f8b4,22,35),(0x3ad8172,22,36),(0x182caa1,22,53),(0x2aa5aa2,23,44),(0x1cf05f74,24,36),(0x18de69b8,24,48),(0x1854c9c,24,52),(0x3d95342,24,53),(0x6e5bafe,28,45),(0x1c80a616,28,46),(0x16c5ba9,29,43),(0x478aef9,29,46),(0x1604e1f2,31,34),(0x1327f68a,31,45),(0x9dfa437,31,46),(0x1ad92b0,32,44),(0x15c868f4,33,44),(0x1f0ce557,33,45),(0x16dee134,34,48),(0xbce4d3d3,34,50),(0x9e5d675b,35,53),(0x3b3d562,36,43),(0xfaa3ee36,36,46),(0x930d58,37,43),(0x117df287,37,48),(0x2d272444,40,49),(0x2416bf,42,43),(0x36d9a08,42,45),(0x17eddf0,42,48),(0x12ae0c0,43,46),(0x469009d,43,49),(0x54e1eb5,43,53),(0x7edf45c,44,52),(0x23155100,45,50),(0x382c2ae3,46,49),(0x19b3f4c5,46,52),(0xad7eccbf,49,50),(0x392596a9,49,53),(0x369e5ec6,50,51),(0x86dab294,50,55),(0xa21a078,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x94435,![0,10,-9,0,-5,6,-13,19,-29,-25,36,-24,40]),(0x96700,![0,11,-11,0,12,12,-2,-28,-15,-25,3,40,1]),(0x33f5ab,![12,6,2,0,-4,3,-23,7,-23,-9,22,5,40]),(0x17e726e,![1,2,-2,0,4,0,-4,-3,0,1,0,4,-2]),(0x93774,![22,-15,15,0,-7,12,29,-22,-4,-40,9,26,-6])]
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
theorem conclusion : AffineWireTree.Solves t1746 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1746

namespace W113Vega13.C04.N1748
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1748
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1748.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x447cc1b0d019d184b4,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c0219360a330a2e142d0220061b021a0419100e2d13]⟩,⟨2,0x51bc240e5365152946,0x1101210000,[.raw 2 0x3f5ddff 10 0x1340201320223020c06]⟩,⟨2,0x644bbea5da5ddfaeb6,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013302]⟩,⟨2,0x36b07d582dd5b611b4,0x1100100121100,[.raw 2 0x17df75f 10 0x12c020b040135020704]⟩,⟨2,0x2c412ef360d7c34f70,0x1010110201100,[.raw 2 0x1dd7f5f 32 0x1310232360a342d300f2e3c2d032b1424502314221a1d1a190c1201be0b7d1b]⟩,⟨2,0x4b9e5d10b564b8d37a,0x100121100,[.raw 2 0x3fdf75f 27 0x13602012a0329012703261e210a1f1e1a0a160a1201880d02d415]⟩,⟨2,0x1954c509caa3d50732,0x100211100,[.raw 2 0x3fdfd5f 26 0x13602643002932d0b2a092903c223461546126e105a0d05d513]⟩,⟨2,0x3939f950f6007f3024,0x100111200,[.raw 2 0x3fdf57f 27 0x13602012a0329012703261e210a1f1e1a0a160a1201880e02d415]⟩,⟨2,0x3a8d0c2385aed540a,0x1111011020011,[.raw 2 0x1575ff5 27 0x12a0329012703261e210a1f1e1a0a160a1201880d02d415013602]⟩,⟨2,0x339eb31622766a4c4c,0x111011020011,[.raw 2 0x3575ff5 25 0x193605330a2e142d0220021d041b021a0419100d2815012c02]⟩,⟨2,0x11ada54eab445adb7c,0x111001020011,[.raw 2 0x357dff5 8 0x13302012c020704]⟩,⟨2,0x1310b4b6de8a8cae9a,0x1111001020011,[.raw 2 0x157dff5 10 0x133020c040136020704]⟩,⟨2,0x318b481d0856c0cf8,0x120110101100,[.raw 2 0x37d775f 17 0x1360131012e012d020b020b0135020c04]⟩,⟨2,0x63633ff7926457d902,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013102]⟩,⟨2,0x2be7345f4b29d9b85c,0x110210001111,[.raw 2 0x35f7f55 8 0x132020134020c04]⟩,⟨2,0x89fc1e431580c314a,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x130020536052e052d021e021d021a04100f0f]⟩,⟨2,0x1cabea08b9de864716,0x1101001210001,[.raw 2 0x177ddfd 17 0x130020b0419361931192d012b0129190b]⟩,⟨2,0x40c8c768e812d57ada,0x110110001112,[.raw 2 0x35d7f57 6 0x13202013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1748.length) := [(0x495c644f0b0d7eff88,3,24),(0x1637b2a2cbfc212da,9,43),(0x80b6918d303aa321d4,13,45),(0x5dc32d3d6aed54273c,14,18),(0xcf985cf926080feb4,14,20),(0x5d54cfc76d556384c,14,29),(0xf221b485a32037d04,14,39),(0x4d2a65736746ccdee2,14,45),(0x65824c52205592c07e,14,52),(0x5cfbf155cf6591c84e,15,54),(0x6845f266508ddadb0,16,22),(0x20146aea0a386dafa8,16,34),(0x811534678a42c6d06e,16,44),(0x6b7819f69207267af4,18,18),(0x19e747e053d0b5e850,18,28),(0xb672a960b82dfc864,18,31),(0x6d4449d587a6b77ac4,18,32),(0x24f5c49d0c6222aae8,18,33),(0x16a61fd106b132b3f0,18,43),(0xd3c926a244016ac0ba,18,46),(0x9963d4de2674fab662,18,50),(0x1c55ecb166ac06dec28,20,45),(0x2094f61235a467c5a4,20,48),(0xd6b7d47c9858241898,22,36),(0x8195a63453c439288,22,46),(0x9358aeb9cab418c4a4,22,50),(0x1ad9a0a746cae49c2ac,23,45),(0xe2cddd086f6ca886b8,23,48),(0x6d2516610606edccc,24,25),(0x3ee06ffdb93b6e768,24,43),(0x10a9aef01f29e5c41e4,24,44),(0x1e57bebdef6aaa1e7d4,24,48),(0x1dad78dadb180214e56,24,54),(0x1b62da7e00fec3ebf98,25,34),(0x8d09ddc51040b20388,26,34),(0x61422995024562cad8,26,45),(0xdfe68faeb26278ba8,27,43),(0x11a933236fa4d2c5fce,27,45),(0x113d4850474b07171da,27,54),(0x159e5e9afc5491a6574,28,36),(0x42aa62a5033d603760,29,29),(0x58062a6a5899a5ac64,29,31),(0x9b871021b25bdda9f2,29,45),(0x69f9704549d8decc0a,29,46),(0xe09171aef7fc22b622,29,52),(0x97e2a502d69a59bdd2,29,54),(0x9008bcf4bd1a4ab74,31,50),(0x49adf6b78817721510,32,36),(0x12439b6b4a2aa45c38,32,50),(0x12b6b974259681c6000,33,54),(0x3c767fc5f1a0c4e67ae,35,50),(0x2b9d72c79406a69cba,36,38),(0x273308da41088662d1a,36,46),(0x45d9476ad8f00efc87,38,45),(0x1370dc81a2bd152bfa,38,54),(0x17fdc30fdfde05c47,39,43),(0xfede1219f16996127,39,48),(0x1ab65b71bf2330e01e,39,49),(0x3225e8a7739239e52,39,52),(0x4022edb348a9bb4dbf,39,54),(0x1c55576f7a09c31a34,41,45),(0x569fc7f00c8e80739,41,48),(0x172ec2fed903f4e56,42,43),(0xf348bed5f34b2b191,42,48),(0x205e2b735a93b93c45,42,49),(0x9b4177ff3a5adf5,43,43),(0x1642c3babf3d8ec19f,43,45),(0xb049de12c6114fa11,43,46),(0x97afd7d2e173b25d8,43,50),(0x2350c7275f0f2b0c066,46,49),(0x4cfc0d9be80f92ea39,46,50),(0xefe5160a3d39e75916,49,49),(0x2bca301360463f88198,50,50),(0x1247a8f23ff59b58357,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 95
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
theorem conclusion : AffineWireTree.Solves t1748 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1748

namespace W113Vega13.C04.N1751
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1751
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1751.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,27898,0x2111011000011,[.raw 2 0x3575ff5 6 0x13602012c02]⟩,⟨2,10082,0x111001020011,[.raw 2 0x357dff5 8 0x13302012c020704]⟩,⟨2,0x2ba51,0x1000100111200,[.raw 2 0x1fdf57f 32 0x12c0201963301963001962e01962d062b01263c1f0a1b0a1a32183c0e02c517]⟩,⟨2,84920,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013602]⟩,⟨2,39080,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013302]⟩,⟨2,48191,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013302]⟩,⟨2,0x1fdff,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013102]⟩,⟨2,20024,0x1021001010011,[.raw 2 0x1f7ddf5 14 0x1360135012c06012e012d012c06]⟩,⟨2,73877,0x1112010001111,[.raw 2 0x15f7f55 8 0x138020b04013402]⟩,⟨2,57794,0x1101210000,[.raw 2 0x3f5ddff 12 0x1340201360132012c022308]⟩,⟨2,18981,0x101101210000,[.raw 2 0x375ddff 12 0x134020b0401380224022306]⟩,⟨2,91097,0x1001001210011,[.raw 2 0x1f7ddf5 34 0x5f356430052f042b022102202a190416041326122610020d01d219012e012d012c06]⟩,⟨2,50554,0x110210001111,[.raw 2 0x35f7f55 10 0x1320201360134012c06]⟩,⟨2,83221,0x110110201110,[.raw 2 0x35d7f57 25 0x14341932192d012b3c220e1e021d02180a100a0f5515013002]⟩,⟨2,69268,0x1012010001111,[.raw 2 0x1df7f55 8 0x138020134020b04]⟩,⟨2,6543,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x1300214341932192d012b3c220e1e021d02180a100a0f5515]⟩,⟨2,9142,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x1360134012c06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1751.length) := [(2060,0,0),(3161,0,1),(1991,0,2),(2615,0,3),(3561,0,4),(2457,0,5),(2456,0,6),(2290,0,7),(2586,0,8),(2740,0,9),(2421,0,10),(2863,0,11),(3665,0,12),(1767,1,1),(1528,1,2),(3466,1,3),(4100,1,4),(3010,1,5),(1625,1,6),(2641,1,7),(1513,1,8),(1951,1,9),(2664,1,10),(3304,1,11),(3984,1,12),(1412,2,2),(3474,2,3),(2553,2,4),(2195,2,5),(3449,2,6),(2429,2,7),(3699,2,8),(2844,2,9),(2948,2,10),(2656,2,11),(1643,2,12),(1157,3,3),(2418,3,4),(2550,3,5),(2539,3,6),(2515,3,7),(2542,3,8),(2572,3,9),(2484,3,10),(2504,3,11),(2547,3,12),(0x18f215,3,14),(0xa94de,3,31),(0x3aff8c,3,44),(0x10ba14,3,50),(0xa496c,3,56),(1666,4,4),(2656,4,5),(1798,4,6),(2620,4,7),(1876,4,8),(2214,4,9),(2472,4,10),(2858,4,11),(3873,4,12),(2253,5,5),(2368,5,6),(2872,5,7),(756,5,8),(3192,5,9),(2204,5,10),(2983,5,11),(3417,5,12),(1697,6,6),(3324,6,7),(3056,6,8),(3653,6,9),(2953,6,10),(1390,6,11),(2416,6,12),(1152,7,7),(4220,7,8),(2637,7,9),(2373,7,10),(3025,7,11),(766,7,12),(0x296cc7,7,44),(0x5506d,7,56),(2356,8,8),(2699,8,9),(4047,8,10),(1125,8,11),(2458,8,12),(2064,9,9),(1957,9,10),(1329,9,11),(1889,9,12),(1574,10,10),(3860,10,11),(1876,10,12),(2518,11,11),(5390,11,12),(0x187bd,11,34),(0x1ecede,11,44),(1502,12,12),(0x8ee6a,13,45),(7322,14,43),(68107,14,44),(0x1cd2f,15,45),(0x26599,16,50),(22186,18,35),(6256,18,43),(0x2891c,18,46),(0x2432a,18,48),(0x31885,18,53),(0x35349,23,45),(0x5b57e,24,36),(3801,24,43),(0x1e9c6,24,44),(0xa2107,24,48),(0x4d67b,25,48),(3844,27,43),(0x512f2,27,45),(11165,29,31),(0x2300f,29,45),(0x3051f,29,48),(0x3ae11,31,34),(0x327d5,31,36),(84685,31,56),(0x505e4,32,36),(0xfa726,34,46),(0xb1c80,34,50),(0x6762b,34,55),(0x29cea2,35,56),(0x25e37,36,40),(96922,36,43),(0x2ea8f0,36,46),(0x37a27d,36,48),(0x6f247,36,51),(0x55b64,36,53),(0x4c211,36,55),(0xd48c0,37,45),(416,39,43),(1663,42,43),(918,43,43),(26282,43,46),(56417,43,52),(0x1d4ee,43,54),(43657,43,56),(0x3daed,44,44),(0x71915,44,56),(0x82b1a,45,49),(0x1cb038,45,54),(56692,45,55),(0x4da8a,46,49),(0xb9684,46,54),(0x434cd,46,56),(0x104f7c,48,52),(0x11ec1c,48,54),(45235,48,56),(0x7898f,49,50),(0x996c8,50,53),(0x1e2d47,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(399,![11,37,-27,0,27,19,-33,-3,-30,-30,0,40,33]),(64224,![1,1,-1,0,4,-2,-1,-4,2,1,0,0,-3]),(96782,![0,0,1,0,0,0,0,-2,-2,-1,1,4,2]),(787,![0,2,-9,0,4,-3,2,18,17,9,-7,-40,-24]),(1793,![0,8,-12,0,9,9,15,-34,24,-3,-21,26,-40]),(1354,![40,15,-7,0,23,-27,-4,-16,8,0,-8,-8,20]),(506,![7,7,-11,0,5,33,4,-12,-40,26,-28,-13,5])]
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
theorem conclusion : AffineWireTree.Solves t1751 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1751

namespace W113Vega13.C04.N1752
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1752.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,18952,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013302]⟩,⟨2,7153,0x2111011000011,[.raw 2 0x3575ff5 6 0x13602012c02]⟩,⟨2,0x2ab96,0x1000100111200,[.raw 2 0x1fdf57f 32 0x12c0201963301963001962e01962d062b01263c1f0a1b0a1a32183c0e02c517]⟩,⟨2,87181,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02053805350533052e052d021f021a0218040d0f13]⟩,⟨2,39922,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x12c02323819337d2e01fa2d042b052a042901c823281c3219141602f717]⟩,⟨2,61804,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013302]⟩,⟨2,0x1d47d,0x1101210000,[.raw 2 0x3f5ddff 12 0x1340201360132012c022308]⟩,⟨2,19315,0x111001020011,[.raw 2 0x357dff5 8 0x13302012c020704]⟩,⟨2,44945,0x111011200011,[.raw 2 0x3575ff5 30 0x323819337d2e01fa2d042b052a042901c823281c3219141602f717012c02]⟩,⟨2,0x307c7,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013102]⟩,⟨2,17518,0x100102111000,[.raw 2 0x37df57f 30 0x138012d012c067d357d31052b04210218341704150214680e020d028915]⟩,⟨2,5864,0x1110010201111,[.raw 2 0x15f7f55 12 0x1360132012c022308013402]⟩,⟨2,11285,0x111012001110,[.raw 2 0x3577f57 13 0x192d012b012619070130022404]⟩,⟨2,54359,0x1011010200111,[.raw 2 0x1d77fd5 35 0x6437643519307d2e052b082a042903261e1a0a1801b416320d04a6190138012d012c06]⟩,⟨2,14577,0x1011012000111,[.raw 2 0x1d77fd5 30 0x7d357d31052b04210218341704150214680e020d0289150138012d012c06]⟩,⟨2,0x1e2cb,0x110110001112,[.raw 2 0x35d7f57 6 0x13202013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1752.length) := [(2897,0,0),(5648,0,1),(5547,0,2),(5585,0,3),(5669,0,4),(5816,0,5),(5347,0,6),(5717,0,7),(5613,0,8),(5812,0,9),(5669,0,10),(5638,0,11),(5659,0,12),(90853,0,20),(0xae455,0,29),(0x348a93,0,54),(2882,1,1),(5224,1,2),(5968,1,3),(6181,1,4),(5732,1,5),(5208,1,6),(5694,1,7),(5165,1,8),(5375,1,9),(5585,1,10),(5933,1,11),(6047,1,12),(2830,2,2),(5970,2,3),(5609,2,4),(5551,2,5),(5977,2,6),(5466,2,7),(5691,2,8),(5653,2,9),(5613,2,10),(5451,2,11),(5453,2,12),(2717,3,3),(5500,3,4),(5564,3,5),(5571,3,6),(5600,3,7),(5585,3,8),(5580,3,9),(5567,3,10),(5547,3,11),(5598,3,12),(0x52e0d,3,37),(0x34607a,3,50),(0x55edf,3,54),(0xc314b,3,55),(2927,4,4),(5691,4,5),(5140,4,6),(5731,4,7),(5375,4,8),(5484,4,9),(5532,4,10),(5791,4,11),(5818,4,12),(2897,5,5),(5311,5,6),(5778,5,7),(5586,5,8),(5813,5,9),(5651,5,10),(5658,5,11),(5645,5,12),(3333,6,6),(5414,6,7),(6147,6,8),(5558,6,9),(5711,6,10),(5449,6,11),(5430,6,12),(2920,7,7),(5669,7,8),(5745,7,9),(5609,7,10),(5663,7,11),(5575,7,12),(0x36106d,7,44),(3148,8,8),(6093,8,9),(5546,8,10),(5104,8,11),(4855,8,12),(3136,9,9),(5528,9,10),(5099,9,11),(4886,9,12),(78753,9,43),(0x1ebaf2,9,56),(2908,10,10),(5868,10,11),(5970,10,12),(3182,11,11),(6633,11,12),(3493,12,12),(0x37051,13,34),(35375,13,45),(0x5161e,14,34),(0x6e008,14,36),(5293,14,43),(56502,14,45),(22272,14,56),(0x46f56,15,45),(0x1f3a3,18,31),(14807,18,43),(0x165e0a,18,44),(0xbb89f,18,45),(0x98e25,18,46),(0x4611b,18,53),(0x3fe81,18,56),(2796,20,43),(0x593f4,20,45),(86530,20,46),(0x2d305,20,48),(0x3a1f8,22,50),(0x249d5,23,44),(0x3ec3f,23,45),(74574,24,36),(3044,24,43),(0x9bf14,24,48),(0x98bd9,27,45),(34818,28,45),(42024,29,31),(7512,29,43),(82659,29,46),(0x1b662,29,50),(0x4b27d,29,56),(82096,31,44),(0xf208d,34,35),(0x409b6,34,46),(0x135583,34,48),(0x13e001,34,55),(0x17fcfa,36,44),(0x579240,36,46),(0x1f5a4e,36,48),(0x17a92f,36,53),(1439,36,55),(0x69bf6,37,45),(1560,39,43),(64491,41,45),(2188,42,43),(11157,43,46),(64555,43,49),(36655,43,50),(0x20e72,44,56),(0x920a4,45,49),(0x106bcc,46,49),(85586,46,54),(7072,47,48),(0x7a862,48,52),(0x38765,48,53),(0x24d680,48,54),(0x92098,49,49),(0x63bbe,49,50),(0x4efee,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(118,![3,-35,29,0,-36,-2,28,-15,29,32,4,-35,-40]),(0x1c835,![1,1,-1,0,4,-3,0,-3,2,1,0,0,-2]),(73550,![1,-3,-4,0,2,2,2,-1,-2,3,-1,0,2]),(1630,![0,5,2,0,-2,-2,0,-8,-22,-21,13,27,40]),(1242,![15,11,-8,0,11,16,-40,8,-14,13,-1,1,1])]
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
theorem conclusion : AffineWireTree.Solves t1752 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1752

namespace W113Vega13.C04.N1754
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1754
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1754.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x122b964d39647af0717a5bc0,0x110002000111,[.raw 2 0x35fffd5 30 0x1380201e13701e12f082b0429092601fa243219321801aa17280f05a315]⟩,⟨2,0x4a3d2ef4fa561ee320d1d3a,0x110001000211,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x89d9e824c36d66f143967c,0x110012000111,[.raw 2 0x35f7fd5 8 0x138020704012f02]⟩,⟨2,0x1c376386472cf7b5c83f9e,0x1110012001111,[.raw 2 0x15f7f55 14 0x1380136012d022c02070a013402]⟩,⟨2,0x10ed140353193352b1049508,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013302]⟩,⟨2,0xfff90a038c13c588ce119ae,0x111001020011,[.raw 2 0x357dff5 8 0x13302012c020704]⟩,⟨2,0x21fa6e32d74f974d536cf4,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c0232381930192e322d012b0126141b0a1a0a180a0d6415]⟩,⟨2,0xbe53955a98a2ab6554745e8,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013602]⟩,⟨2,0x1092d8ae05d8c0be9df56b6,0x1110012001110,[.raw 2 0x15f7f57 18 0x13801370136022c02070a01340132013006]⟩,⟨2,0x223d93b9b6366b2cfdae59a,0x1100100121100,[.raw 2 0x17df75f 10 0x12c020b040135020704]⟩,⟨2,0x270098de815985f95e4aaf4,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013102]⟩,⟨2,0x325c8479254580d18dfd5f8,0x110210001111,[.raw 2 0x35f7f55 10 0x1320201360134012c06]⟩,⟨2,0x109d04d08b13bf938446d18,0x110110001121,[.raw 2 0x35d7f5d 15 0x1320219371930192c012b0129190b]⟩,⟨2,0x248b433f7c0d6efb1b44390,0x10110201110,[.raw 2 0x3dd7f57 31 0x19370f35053405321e310a2e012b0a2832241e22021e061a2d190130020b04]⟩,⟨2,0x10d0d1e4ed45aab05d168e,0x110112000111,[.raw 2 0x35d7fd5 32 0x293387d2e0b2b062901fa246e1f6e1b6e173c0f320d05a31501370130012c06]⟩,⟨2,0x508a98bc77fc938c56612ae,0x110110001112,[.raw 2 0x35d7f57 6 0x13202013002]⟩,⟨2,0x56cd93d803a811f126e5a96,0x110112001110,[.raw 2 0x35d7f57 21 0x3237192f032b012902263224281f0a0f7d11013002]⟩,⟨2,0x105d5a28a01ee8bd9204dc0,0x102111100,[.raw 2 0x3fdf55f 17 0x23801370134032c01280407020d013602]⟩,⟨2,0x1786224bba0c5e8871e586,0x110110200100,[.raw 2 0x35d7fdf 27 0x12e0219381e3732352d2d642c012b022120190c1620120a106917]⟩,⟨2,0x1238d157ef43f1e1c71f7c4,0x1102110000,[.raw 2 0x3f5f5ff 14 0x1340201380136012d022c02070a]⟩,⟨2,0x14e355e1f68c51ec2d7f134,0x1101210001,[.raw 2 0x3f5ddfd 20 0x1340132013006013801370136022c022202070c]⟩,⟨2,0x84ce7ac04abe9965f4b04b0,0x1102111000,[.raw 2 0x3f5f57f 19 0x1370134012c0128020901380136012c020708]⟩,⟨2,0x15df1288c6927d1c7896bc2,0x120110001111,[.raw 2 0x37d7f55 16 0x132020137013601350130012e022c0c]⟩,⟨2,0x72b83625314c6273cecb004,0x1110010201110,[.raw 2 0x15f7f57 20 0x13801370136022c022202070c01340132013006]⟩,⟨2,0xad93130fc70af895aba82e,0x11010201110,[.raw 2 0x3d77f57 33 0x1e370f350a310f2e012b0a280a2314220220021a061808162d1901300224020b06]⟩,⟨2,0x3dbc1c29077f73f3a800f20,0x1021001010011,[.raw 2 0x1f7ddf5 14 0x1360135012c06012e012d012c06]⟩,⟨2,0x19fe5c1612dd4a91bdf30c,0x1101001210001,[.raw 2 0x177ddfd 31 0x130020b0419370f35053405321e310a2e012b0a2832241e22021e061a2d19]⟩,⟨2,0x5ae8ca0ed4136d7773e45e6,0x1001001210011,[.raw 2 0x1f7ddf5 34 0x5f356430052f042b022102202a190416041326122610020d01d219012e012d012c06]⟩,⟨2,0x2105ce8c1402fd5a2074e4a,0x1001001211011,[.raw 2 0x1f7dd75 27 0x19381e3732352d2d642c012b022120190c1620120a106917012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1754.length) := [(0xcdff465682da9a2a89d65cc,13,13),(0x410d4e49960915d10c64294,13,14),(0x1d6110d30bca0a94eeda1e1e,13,45),(0x2609fda612acfb894f840f0,14,14),(0x3ddcad9edd848b2a985200c,14,43),(0x4011bbcb3531ba12b8fd114,15,15),(0x53e165db5b95dcbeb2eef1a,15,44),(0x102011559c7b62e2e4ef259e,16,50),(0x42e9914b9a039629874054,17,18),(0x23923e0a5bc8665230d9b736,17,44),(0x5a9a4fcc375c03a65389728,18,18),(0x59428f9ff87182ed2906e4,18,32),(0x127558e1d165888e5f5114c,18,43),(0x258b47c2b7db85828553a6c,19,44),(0x1f1d961a3fe552cc76debbea,21,55),(0x33fcb82c25ba95237be618,22,22),(0x97440b5928d7bb4a3d322c,22,23),(0xb3014fd82e703d60e69a614,22,25),(0x3dbf0278d4a1b4251d3aee,22,41),(0x1d725e962627a4eb5da11ca0,22,50),(0xfa1d92b23564b90f40776be,23,48),(0xac26bb77e90394e3a5b7898,23,52),(0x15a30a8f449b22aa6094b826,23,55),(0xc1b0b3e70c5af170967d1fa,24,46),(0x21348fdf4dc1db933140406,26,55),(0x420c564ba9bac5e11156d8,27,53),(0xc72ef1eb2a8093d671c1340,27,55),(0x4b8b2ee3dfa38b138969890,27,56),(0xc553ae22c2d09003d097928,28,29),(0x10b3085981db221f02d33aa4,28,50),(0x5e32e39a8911fc30d1be250,29,29),(0x6a50ccb24d407c714fa6950,29,31),(0x2a53378e07ec88f66f68f4a,29,43),(0xbbfa57b680e30a0657c48d4,29,56),(0xdf26670fed1bc750e6913a,30,49),(0x3422c07a3e8bacb585ee0bf4,32,50),(0x37e551083548c08e7b77af6,33,46),(0x16bba25a408bc48b8dc7fba0,33,55),(0x16b126e01fdc9732218bd2e6,33,56),(0x4017a58e75dc5436b05ee34,34,38),(0x9f6490ada127b2e08be997e,34,39),(0x18b6d9f2f9daf371c0b46e0,34,41),(0x63a80a53801a06d3351c094,34,43),(0x156959986367c126d8c980,36,38),(0x3ff435d3356ba439c90bcc2,38,44),(0x65962ecb55a890a259488ed,38,55),(0x46feda4fd66d670b9bd69cc,38,56),(0x146a1b40df08ad09bb5b6d3,39,44),(0x1bafcf681206a6fdd167a6b,39,55),(0x29b41de6251f5826f89ce3a,39,56),(0x23688639db14f582b0d5c64,41,45),(0x5c19cb936373d36002cef40,41,48),(0x1829e6c36cc4a2fd96a24f,41,49),(0x356df92a49c9a9df3b6e377,41,56),(0x4a44b7201196d09f341d1cf,42,44),(0xdc006e8e0dc1b3e0b6b98e,42,48),(0x226a192ceb4f4832eb68d08,42,49),(0x23516dee3026af09b3391d7,42,56),(0x2d583b1a851e7c06040fe2,43,43),(0x182acdec6b7077f106dc47c,43,46),(0x2d42e0eb0c7918029a990a9,43,54),(0x1ae093d64b376ad5c99de1c,43,55),(0x48983463524c3ae7e1ff4180,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 115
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
theorem conclusion : AffineWireTree.Solves t1754 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1754

namespace W113Vega13.C04.N1756
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1756
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1756.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x78dceee1539fcaf904,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013602]⟩,⟨2,0x1a1a2cabe81e0f772,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020704]⟩,⟨2,0x5c44fbc41f51bf1a7c,0x1000100111200,[.raw 2 0x1fdf57f 32 0x12c0201963301963001962e01962d062b01263c1f0a1b0a1a32183c0e02c517]⟩,⟨2,0x3f254d398b2d0bb0,0x111211000011,[.raw 2 0x3575ff5 10 0x1360134013206012c02]⟩,⟨2,0xc818f388902b0be8c,0x2111011000011,[.raw 2 0x3575ff5 6 0x13602012c02]⟩,⟨2,0x3fe756c219a4fa3f4,0x1100100121100,[.raw 2 0x17df75f 10 0x12c020b040135020704]⟩,⟨2,0x5c11ae476b77595e2,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013302]⟩,⟨2,0x4873614beeeb13496,0x120110101100,[.raw 2 0x37d775f 12 0x12e012d012c060135020c04]⟩,⟨2,0x1f50beaee47946a10,0x121011001010,[.raw 2 0x3775f77 16 0x13702013501320130012e012c020c0c]⟩,⟨2,0xd88377fcb880402c2,0x110110201101,[.raw 2 0x35d7f5d 23 0x1320130012e012d012c0a19371930192c012b0129190b]⟩,⟨2,0x10320d6419bf8d4834,0x1101210000,[.raw 2 0x3f5ddff 10 0x1340201320223020c06]⟩,⟨2,0x313c0284d928a2c70e,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013102]⟩,⟨2,0xac4f342cdf754abb2,0x1201110000,[.raw 2 0x3f7d5ff 8 0x134020132020c04]⟩,⟨2,0x1936ac0320025ece7a,0x1001200111001,[.raw 2 0x1f7f57d 29 0x139027d3701963401962e0c2b0127062604a624461f320e460d03c215]⟩,⟨2,0xbfb42934ad9a68190,0x110211000110,[.raw 2 0x35f5fd7 29 0x7d3701963401962e0c2b0127062604a624461f320e460d03c215013902]⟩,⟨2,0x8d3f42c3cc324f3ea,0x110011200110,[.raw 2 0x35f5fd7 25 0x2d37322e022b5a2464231420041e1419140e020d6915013902]⟩,⟨2,0xe4b04eee39186d7ee,0x1021001010011,[.raw 2 0x1f7ddf5 12 0x135020c04012e012d012c06]⟩,⟨2,0x335117e1630cf32f9a,0x1001001210011,[.raw 2 0x1f7ddf5 34 0x5f356430052f042b022102202a190416041326122610020d01d219012e012d012c06]⟩,⟨2,0x13554ab43720edc376,0x1021001011011,[.raw 2 0x1f7dd75 12 0x135012d012c020c08012e02]⟩,⟨2,0x18d4a5574ecaf580e,0x1110010201111,[.raw 2 0x15f7f55 10 0x1320223020c06013402]⟩,⟨2,0x3d9e3bb39a4c5c7b8,0x110112000111,[.raw 2 0x35d7fd5 33 0x7d3002932e0b2b062a01fa243c2101a01f321b3c176e0d05a31501370130012c06]⟩,⟨2,0x811c7c6855225533a,0x1001001210010,[.raw 2 0x1f7ddf7 23 0x19371930192c012b0129190b01320130012e012d012c0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1756.length) := [(0x19d6442c5b9f13240e,0,39),(0x338387554e4ebc98e8,0,42),(0x210d54c513bdf14078,3,39),(0x107bbabdf03331bbf4,3,42),(0x63790b68c447cdae4,13,13),(0xf0c5d409dfc4d7641c,13,35),(0x8cd3b59a991bdb9a6,13,53),(0xe634681c31ad91c7a0,14,35),(0x89bdc4ddae138a9c0,14,43),(0xdec3db1abd23772c56,14,45),(0xc27542836df075db98,14,48),(0x660dc6b177b56cb3e4,15,36),(0x29f03bd3b068664fd0,18,32),(0x484817d6fac0e5bd4,18,43),(0x9374ef159bb204023a,18,51),(0x54e04a7491017193c4,20,48),(0x4011aa64e2a659814,21,45),(0x68d895913904ffc788,21,55),(0x3d35d565537ab8b2a,22,43),(0x12a2f3c16c7f106eda,22,45),(0x3102abfdb18e99738,23,43),(0x13940849ab781b70c,23,45),(0x2abc34b12a5e7d32a,23,53),(0x13475c50e6f1bc1f44,24,48),(0x1e505f6113077756c,25,43),(0x27f0963950071c6788,25,53),(0x4c1888a5f02992cf46,25,55),(0x92c50e27efa8d08b78,25,57),(0x22ce48a5c87293e1214,26,36),(0x9a33c46b5846bb73ca,26,48),(0x3a37ba88df5df25b88,26,55),(0x11596afc19e1efd7174,26,57),(0x49c08c16deb9e43e9c,27,57),(0x72f7f99a005e57ee7a,28,57),(0x110b5701c11201b114,29,29),(0xa75d0ab623a6ca82,29,43),(0x753891107f1fda7e54,30,55),(0x1c97185de01541728c,31,31),(0x5f1ade1bdeb47a3cd8,31,46),(0x11a9f292eeebed02c84,31,52),(0x68d895913904ffc788,31,53),(0x16da6b8ef12cc57d158,32,36),(0x5af27255b72004fe38,32,57),(0x1450d4a7b0d7777860,33,36),(0x17fb81a7908eeea934,33,55),(0x2725b06e595d1e178,33,57),(0xe5cf88cd424370594,35,39),(0x17053d9c6b5e282d90,36,41),(0x1aa59cd8fcb7ae23f8,38,48),(0x21b4026c3d27dff87e,38,55),(0x184587449ff2062a7d,38,57),(0x199d7852dcb0caabf,39,43),(0x9ca93dd15d2828cb9,39,44),(0xf87a2668e5ea864f2,39,46),(0x8ffe0bafe81900564,39,50),(0xaff080f778f6d6c26,41,44),(0x217c00a937b93146a5,41,48),(0x1c713695dfb331c576,41,55),(0x132f709880f02ef41,42,43),(0x8d964f73c42720b02,42,48),(0x19cc3ffc1e674e8e,43,43),(0x23371815a921d3764,43,48),(0x13e5d4cd3ba71721bc,43,52),(0xb85d9f7e7aa0fc545,43,55),(0xe9dea2be2b538a4a,43,57),(0x19b5d6ab82f055d0e20,46,46),(0x13eb799ee6134268427,46,49),(0x2676e1f7c9a7bf2b82f,52,52),(0x22990fa32abb4cc134,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 94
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
theorem conclusion : AffineWireTree.Solves t1756 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1756

namespace W113Vega13.C04.N1757
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1757
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1757.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x37484,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c02053919331930192e192d012b0a1f021c021b021a0a180c0e3c19]⟩,⟨2,0x2ba0e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020704]⟩,⟨2,13977,0x1000100211100,[.raw 2 0x1fdfd5f 33 0x12c021934323001fa2e048d2d0a2b092a0b2903f42332220a1f501c501905ee19]⟩,⟨2,88601,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013302]⟩,⟨2,73427,0x1110010201110,[.raw 2 0x15f7f57 23 0x13901370132012c02230222040c020f01340132013006]⟩,⟨2,29542,0x1110010201111,[.raw 2 0x15f7f55 10 0x1320223020c06013402]⟩,⟨2,25498,0x110012000111,[.raw 2 0x35f7fd5 10 0x1390132013006012f02]⟩,⟨2,0x1fbba,0x110012001111,[.raw 2 0x35f7f55 16 0x13901320130012d012c0a0134020c04]⟩,⟨2,58556,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013102]⟩,⟨2,25703,0x1102110000,[.raw 2 0x3f5f5ff 16 0x13402013901320130012d012c020c0c]⟩,⟨2,0x1d62d,0x1102111000,[.raw 2 0x3f5f57f 19 0x1370134012c01280209013901320130020c08]⟩,⟨2,29215,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f0201390132013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1757.length) := [(12520,0,0),(25377,0,1),(25378,0,2),(24991,0,3),(25028,0,4),(25040,0,5),(24989,0,6),(25042,0,7),(25041,0,8),(24977,0,9),(25033,0,10),(25021,0,11),(25044,0,12),(0x2c9415,0,49),(12252,1,1),(24089,1,2),(25336,1,3),(25497,1,4),(25395,1,5),(25351,1,6),(25373,1,7),(25581,1,8),(25272,1,9),(25238,1,10),(24856,1,11),(25105,1,12),(12773,2,2),(25367,2,3),(24648,2,4),(25215,2,5),(25209,2,6),(25112,2,7),(24248,2,8),(25629,2,9),(25153,2,10),(25995,2,11),(26308,2,12),(12517,3,3),(25045,3,4),(25017,3,5),(25034,3,6),(25063,3,7),(25044,3,8),(25030,3,9),(25054,3,10),(25040,3,11),(24987,3,12),(0x450c6a,3,56),(12633,4,4),(25106,4,5),(25095,4,6),(25444,4,7),(25632,4,8),(24878,4,9),(25179,4,10),(24281,4,11),(24518,4,12),(0x19fee3,4,36),(12516,5,5),(25055,5,6),(24958,5,7),(25143,5,8),(25024,5,9),(25071,5,10),(25083,5,11),(24859,5,12),(12527,6,6),(24964,6,7),(25172,6,8),(24999,6,9),(25075,6,10),(25102,6,11),(24902,6,12),(12357,7,7),(24940,7,8),(24913,7,9),(25021,7,10),(25841,7,11),(25230,7,12),(12994,8,8),(24830,8,9),(25125,8,10),(24682,8,11),(24093,8,12),(12535,9,9),(25044,9,10),(25350,9,11),(25207,9,12),(0x10080a,9,34),(50248,9,43),(12525,10,10),(25144,10,11),(25035,10,12),(12097,11,11),(25433,11,12),(0x3cecaa,11,36),(0x1d0ded,11,53),(12964,12,12),(0x94017,13,34),(80282,13,55),(0x95cf8,14,34),(0x3a144,14,55),(0xf0210,15,44),(0x23147,15,50),(0x56992,16,50),(0x3ffae,17,44),(0x30de3,18,35),(55690,18,43),(0x94871,18,44),(0x18ab40,18,45),(0x10184f,18,46),(0x183d56,18,48),(0x1fcdb,18,53),(0xba26d,20,34),(0x1f82c,20,44),(20876,22,26),(35446,22,34),(0x452c8,22,35),(19487,22,43),(0x3281f,22,48),(0x4e4ad,22,50),(0x131d2b,22,57),(0x6a5dc,24,36),(4373,24,43),(0x1a7cf,24,55),(0x4a806,26,36),(7375,27,50),(0x34506,27,55),(0x88804,28,34),(0x52ed0,28,44),(0x6d747,28,50),(0xa06d1,29,45),(0xc520e,29,48),(0x5cafb,30,44),(0x59061,31,50),(0x8b2a2,32,55),(0x8aca6,34,49),(0x337c08,34,56),(0x4d2dd,35,54),(0x11a2c3,36,50),(0xfe77a,36,51),(0x3688e1,36,52),(0x6f63c,36,56),(0x22cf67,36,57),(0x5b51e,37,44),(41126,38,55),(0x31fcf,40,46),(0x4c789,40,53),(497,43,43),(28848,43,46),(57965,43,52),(0x2d4f3,44,47),(0xf1e3e,45,49),(0x1dd6ae,45,56),(0x434da,46,46),(0x931a2,46,50),(0x19fbe0,46,52),(0x64c90,46,55),(0x1d06b0,48,49),(11124,48,53),(0x26ad33,48,56),(43101,50,50),(0x1e9e3,51,53),(0x5f5b3,52,53),(0x979cd,53,56),(0x13ffa5,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(306,![0,21,-21,0,37,-16,-16,40,-19,-24,3,-4,40]),(57861,![0,1,-1,0,2,0,0,-3,0,-1,0,4,0]),(1940,![0,8,-7,0,17,-3,-3,-27,-2,-6,-4,40,2]),(1037,![0,12,-40,0,23,4,4,-2,35,-9,2,-18,-34])]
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
theorem conclusion : AffineWireTree.Solves t1757 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1757

namespace W113Vega13.C04.N1758
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1758
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1758.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2b3da71d795b97693f36,0x1000210101100,[.raw 2 0x1ff775f 24 0x133020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0xbc402d36a7ae10fc023,0x1000102110100,[.raw 2 0x1fdf5df 13 0x1930012b012632241909012d02]⟩,⟨2,0x8a32649f1c20e31ba63,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0x35bc1107da991510e76,0x111011200011,[.raw 2 0x3575ff5 28 0x19307d2e01fa2d052b042a0629192801fa231e1c1e1902de15012c02]⟩,⟨2,0x3e96b05c20b8ce07d62,0x111011001021,[.raw 2 0x3575f7d 11 0x12d02192c012b01291907]⟩,⟨2,0x1e2a67e1a5e1fa427de,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013302]⟩,⟨2,0x7764d403298e4e880e,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13302482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x1c906691a057724f286,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013302]⟩,⟨2,0x34b6dcb1fc3effc34ec,0x1001201010011,[.raw 2 0x1f7ddf5 27 0x28331430142d142c012b121d0217080d0a0c1913012e012d012c06]⟩,⟨2,0x40137500487b90ff182,0x1001001210011,[.raw 2 0x1f7ddf5 37 0x1b9300a2f502d502c042b0a230421261d2a19041604122610020d01cd1b012e012d012c06]⟩,⟨2,0x5c39e1082ee9a8cb33c,0x1001001211011,[.raw 2 0x1f7dd75 35 0x1b9300a2f029d2d029d2c042b0a230421261d2a19041604122610020d01cd1b012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1758.length) := [(0x14a6e437e735eb89898,0,39),(0x3c0040572a4a3917bc0,3,38),(0xb58b90a3819d55a8608,3,42),(0x293afc96e4933f511f4,11,18),(0x889960c245143024594,13,18),(0x8e86abc81864727a3f0,13,22),(0x14a69872069355abb28d,13,45),(0x16d261f04097375e638,14,14),(0x2517670417d4006ad18,14,33),(0x1dd511b88367046a5698,14,35),(0x3857f58b9962bb6b9e,14,43),(0x132975051ead6de1e1f6,14,48),(0xf2c3fdf0d699c114a1e,14,50),(0x102139adc3164d6882d0,15,34),(0x3fd2dfab45868ccb893c,15,35),(0x2ecc74453ac91482f600,15,44),(0xb7434c509dfed37bcc0,15,51),(0x175cb6742e99c81895b4,16,34),(0x573f174163601715e68,17,34),(0x25262f40b23d1ae30d4,17,35),(0xbe88a8f3e4b44a07fe,17,43),(0x83eff5160ea3fdd064,18,22),(0x7c6ab9c93540d1b8ae0,18,33),(0x609f445df78fb8c33fc,18,34),(0x696bcd28deee01ee90,18,43),(0x44aaa93a2bf83b4b000,19,34),(0x14c8af82edaed2a6d82,19,43),(0x1c7773a193e63e2a7e8c,19,48),(0x30beb4ba763f0e86afc,20,35),(0x1154e62e85644819666,20,43),(0x338b614cc46b2331be,20,45),(0x87497b3e71bbb197004,20,46),(0x10aab6e7bd42909ac74,21,43),(0x146644b560805d33718,21,48),(0x338b614cc46b2331be,21,51),(0x303019798d6137e680c,22,25),(0x3ac0cd167be5754aa78,22,26),(0x7c6ab9c93540d1b8ae0,22,31),(0x12f00303a386e861092e,22,48),(0x1582f4971a8b9898280,23,43),(0x90747f8ca4dbafd368,24,24),(0x2c1285b42bdfe2d730,24,32),(0x2433377c741a5a36dd2,24,40),(0x135355d7269feb7e924a,24,46),(0x2f1c20e5fe6c368f8c,26,43),(0x2105c4835dbe4a57b3d4,26,44),(0x2e7e76429c3bd2a23464,26,48),(0x3c11403be29538702456,26,51),(0xf8dff00b27877d4f5c3,27,45),(0x58fe588d8f558aea9c8,27,46),(0x3cf267746b6e7876e03c,28,29),(0x1a76ec810518e241ee8,29,29),(0x156678e950c2be89ff8,29,32),(0x1a5384027415dd03295a,29,40),(0x7df1e5becac435c78b6,29,43),(0x222fc472b01d6dc1f610,29,46),(0x20468077041e1c15dc8,31,31),(0x14acd6dafb41522a40c0,31,46),(0x1b1d4c9e2dad8388668,32,33),(0x201b4c17e30c0c71d6e0,32,44),(0x2f1d82a7ac92a76daddc,33,35),(0xac6f2bf308043bcb70,33,43),(0x1a09eaefbbc99b7151a0,33,48),(0x469a4483a1303b4988,38,40),(0x7a2f3129e8f960bf7,38,43),(0x120f5f070009d66ea39,38,44),(0x391e993f0f9c8011f51,38,46),(0x5ee6ac6e159db2bb533,38,48),(0x5b344e27510ea2276df,38,51),(0xacf51fe9c8ef5b0ac,39,43),(0x3bc29bbe0650498d3ea,39,45),(0x3348f1e519e8cdb3b0,39,46),(0x1828ff91c6cc3fc10ad,39,48),(0x458f044fd816ebb4a2e6,40,40),(0x2fed6f3c0ec44dc434a,41,46),(0x69cb98ad1a1d584c9ea,41,48),(0x15a4086a5f14f1c156b,41,51),(0x4bd968b80e78508029,42,43),(0x9154bfb6092c0ce6571,42,44),(0x533916cf4c0d885f1dc,42,46),(0x65b0cda100590265807,42,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 101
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
theorem conclusion : AffineWireTree.Solves t1758 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1758

namespace W113Vega13.C04.N1761
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1761
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1761.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x7fdda2b4d3c9d0,0x2110010001111,[.raw 2 0x35f7f55 19 0x134020a320a24011d011b0118011401120a0f]⟩,⟨2,0x90b1260f3a23f8,0x1110010001211,[.raw 2 0x15f7f75 27 0x1340214320a300a2e012b0a280620021f041d061b081802172317]⟩,⟨2,0x13f3f82078ded08,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c02053405321930192e1e2d012b0421041f041d0818060e020d2319]⟩,⟨2,0x8b473c0393780,0x111011000211,[.raw 2 0x3575ff5 29 0x53405321930192e1e2d012b0421041f041d0818060e020d2319012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1761.length) := [(0x2035d755ac6e1c0,0,20),(0x7871d97b6eac0,0,42),(0x71b334edfb64c6,3,38),(0x2a82826d3729058,4,24),(0x473d8f4af39e50,4,29),(0xea36c65de125c70,4,34),(0x28b2c2533e4a1210,4,36),(0x3595026c88409e0,7,22),(0x62c34a4b3e61e0,7,29),(0x12c1c020413af9d0,7,36),(0x13184887f5a88b58,7,49),(0x67df4f269f7f38,9,46),(0x92bfdbd9ec12d0,14,45),(0x1f2ee773d037b8,14,50),(0x4b77a77dfced50,15,29),(0x17a102139a62d0,15,43),(0x2d3608a49f9b91a,15,45),(0xa1dd2435bec700,15,50),(0x12952334d98f38,18,40),(0x34691ebf7897e98,18,46),(0x15f3090c6027168,18,48),(0x12952334d98f38,20,40),(0x51640f3bcfeec8,20,48),(0x319be9fa52970,21,50),(0xc1dc6dccf11c0,22,48),(0xfe94fc0dbe4770,22,50),(0x663bed02f735a0,24,24),(0x1ff2ba10ed40c20,24,36),(0x3075889e84a464,24,40),(0x123b76ed0e778c,24,43),(0x15f57e75710a9e0,24,44),(0x26829ebafc014c4,24,45),(0x99664485373bf0,26,29),(0x22f39dfac657060,26,34),(0x3c5f7b855cee2c0,26,50),(0x21a6bb42ad312ea,27,45),(0x619a3a89610458,28,34),(0x1f01d79bd8f5548,28,45),(0x1b0f34cfe13290,28,52),(0x46eafff7b2e6b0,29,32),(0x51536ab7f815f8,29,34),(0x1654cdf3f1ad020,29,36),(0x8b2638f053ec8,29,43),(0x18e71e0b5ebc2c8,29,44),(0x2f4ce3fa90dae2c,29,46),(0x89b7ea8a327b0,31,43),(0xf8a262c6c0a7a0,31,50),(0x2763ff4231729e0,32,44),(0xa08c4851a236ba,32,45),(0x22a8baea0f0a80,32,52),(0x22f39dfac657060,33,34),(0x20e610db93a502e,33,45),(0x12ae4a7e6efa198,33,50),(0xbded5b9061e6c0,33,51),(0x261a8778795c0e4,34,48),(0x353eda28daccc08,34,52),(0x3ba170a7570f658,36,40),(0x516d4f17d44908,36,43),(0xebcee7825b93398,36,48),(0xfc5a65094d5c,38,43),(0x29144f4e9059d1,38,44),(0x582922a497b1dc,38,50),(0x21963f2bf3a08,39,43),(0x10d8fe71285e8e,39,46),(0x5c26005bb191c78,40,51),(0x3e754b27eb9e8,42,43),(0x4546fe27c41ac4,42,45),(0x1991829de75a20,42,48),(0x5aaf030c6efb4,43,44),(0x290e793d487022,43,46),(0x548a9a320e910,43,51),(0x2248ca7f724467a,44,46),(0x66ebbd56e2e1804,44,52),(0xea8a5acec30a43,45,46),(0xd6e655dc1d6344,45,48),(0x3fee4bb8622343a,46,46),(0x8306ccdead7bc7c,46,49),(0x2c3eb3d6e4b12e0,46,52),(0x651a8670f37b45c,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 80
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
theorem conclusion : AffineWireTree.Solves t1761 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1761

namespace W113Vega13.C04.N1766
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1766
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1766.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x6389975f17b2fed239e98,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c0214381930192e1e2d012b0421041f041d061b080e020d3717]⟩,⟨2,0x3462c381cb45c2c342950,0x1000100211100,[.raw 2 0x1fdfd5f 37 0x12c0219351934058a2e09fb2d152b192a15290ac6233222281d01c81c01fa190a130eec1b]⟩,⟨2,0x179a8b43fca381b0ed064,0x110110201100,[.raw 2 0x35d7f5f 27 0x12e012d012c0619351e32012b02210a1a021902160c130a0d3c13]⟩,⟨2,0x9c39f83dee2c3da7394c,0x111011200011,[.raw 2 0x3575ff5 37 0x19351934058a2e09fb2d152b192a15290ac6233222281d01c81c01fa190a130eec1b012c02]⟩,⟨2,0x1bc7b0ebf1044cb5da58,0x1101210000,[.raw 2 0x3f5ddff 10 0x1340201330223020006]⟩,⟨2,0x21fc41addca4daf9334b0,0x1001001210011,[.raw 2 0x1f7ddf5 27 0x19351e32012b02210a1a021902160c130a0d3c13012e012d012c06]⟩,⟨2,0xf76ca91ccd8c39048680,0x1110210001110,[.raw 2 0x15f7f57 8 0x133020134020004]⟩,⟨2,0x3bce1c7884a258c0e9a0,0x1101210001,[.raw 2 0x3f5ddfd 10 0x1340200040133022304]⟩,⟨2,0x2f6b6df7bc2b52f2cd0,0x110110201101,[.raw 2 0x35d7f5d 31 0x12e012d012c0200086932052f2d2d282c022b0221141d021a141916106915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1766.length) := [(0x732d77ac17abfbea682e0,0,18),(0x21e5c76602bd9c209180,0,39),(0x9e0fc3d509f65f4882fc,0,42),(0x9c3b5f7f4e55671f273e0,11,14),(0x48cbf26f4cb3e61bfff50,11,32),(0xf35b6519b9f4654fbff0,13,13),(0xf5ad5dc196704f7b2398,13,25),(0x112ed6409c11041d35ce90,13,34),(0xde7658147e03b4e0f3f60,13,36),(0xada98d35a9129e984c3bc,13,44),(0x64cd316876b08899afe6e,13,45),(0xd31739b3183b820257bc,13,50),(0x11efdb052b4dcb1f36e80,13,53),(0x10491c26f0793b34f1f20,14,14),(0xe9ba5a3024b7e3ee70c6e,14,45),(0x74a25d26a9e17dc699128,14,48),(0x1a82172d681ddd636e1c,14,50),(0xc5f38f3d4c4ae344797d0,15,34),(0x45f605c35135541d99604,15,50),(0x47b2f06fc6bfe75f1fdb0,18,28),(0x619107a5b3f02daf14c0,18,29),(0xbd2e8047750dc1365e00,18,33),(0xf6f18cea4364d13cfd3c,18,43),(0xf595620773531bfe0c14,18,46),(0x15f210f91bd08b35a31ec,18,48),(0x21e1bada474c8b1d71154,18,56),(0x3cf3e781000a803e43302,19,45),(0x7921bc3b7be768ae9fe72,20,45),(0x38893ea7f83734286b38,21,43),(0x3a0027ede5071760cd74,22,43),(0x33e56a02b8ea1aafc3b84,22,48),(0x52d91f4827a46bc97f32,23,43),(0xa1885433cfbacd4a68afc,23,45),(0x801cdef0e91312d63d688,23,48),(0x1c0afbb867e9e69fb34e,25,43),(0x42c7a08c552b7b7f24b3c,25,44),(0x1d06d9e7f4c9682a1d2c8,25,48),(0x2d3b9f16b2da0784c7f74,25,50),(0x271095bd318ee8c920510,25,53),(0x3c8e0078b041fde138558,25,55),(0x3e22449e645aed8062690,26,36),(0xae31b9ebbb8ded90288,26,43),(0xe0d2846fb3f72073189c,26,50),(0x6ba4516c32305faf66190,26,53),(0x4c9866d7067507ce5ed34,26,55),(0x2f6c52bb4ed0fe8ce49e,27,43),(0x60eaf87fc31b9237c2e90,27,53),(0x35f29b11af3c9b6ca78,28,43),(0x23ebb219f9988e6aa7d80,29,31),(0xfadfbcb89bc84fbc0670,29,36),(0x3ed1abe6601480531e24,29,43),(0x213891b5c778861f72dc2,29,45),(0x8bb320b7e4eae6d764ba4,29,46),(0x356119eb491c3371466e0,29,52),(0x2565350f1604cee90b418,29,53),(0x2aa23383cf1f74307d188,29,55),(0x1aad69b9cbff9fac807c,31,43),(0x30ec80eeb000a2b7cb1f0,31,53),(0x35b3c73a1e1efb128cac,32,44),(0x56738ecdccb454c831fc8,32,53),(0x335e4b17075784de77a0,33,34),(0xdaec7a1e79b7231a9352,33,45),(0x3306627a1028590d2a814,33,51),(0x3a7ccbef9bbd8b8ed8af0,33,53),(0x934878d03aac8db0ef4e4,33,55),(0xe99d954fec3b2dd84046c,35,51),(0x13b0abc9042af707fec8fe,40,55),(0xce644639e81a65891c4,42,43),(0xcfa4ae499890bd028106,42,45),(0xc1e66788941e8c7a761,43,43),(0x2b57b83b1858e16266843,44,45),(0x2de33f8ab797f4478a3c0,45,51),(0x319e1e3b7c1fbfa7f43a4,46,46),(0x3c85ed22151a2d3ac8fe2,46,51),(0xd2e92c422eaa2907d42d6,46,53),(0x271e194c3ab6d677ae5094,46,54),(0x819d89a480cf02afb4588,48,48),(0x97b49cd059819d75b95da,48,54),(0x21880e6f79c99cb8a6d7e4,51,56),(0x55a12990133e38865b1ba,52,52),(0x875c939a684a751bf546a,53,56),(0xb2359a8d75346aa5a39a2,54,56)]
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
theorem conclusion : AffineWireTree.Solves t1766 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1766

namespace W113Vega13.C04.N1767
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1767
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1767.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x157fd3b9225748d69af6cf2,0x1000100211100,[.raw 2 0x1fdfd5f 35 0x12c021938193203a92e06b92d0f2b102a0e2906a02332220a1d01961c01aa1909c919]⟩,⟨2,0x10a483a4240e3f4eb9491c8,0x1000200111100,[.raw 2 0x1fff55f 30 0x12c0201c83801c837192e01af2d012a04290a1d01821b0a190a0d048d15]⟩,⟨2,0x4cffb7885d336b18e92bea,0x1000210111100,[.raw 2 0x1ff755f 10 0x12c0207040138020904]⟩,⟨2,0x4b7b4b5a4b0837df034518,0x111011200011,[.raw 2 0x3575ff5 35 0x1938193203a92e06b92d0f2b102a0e2906a02332220a1d01961c01aa1909c919012c02]⟩,⟨2,0x7a00c9d39ece8f8bcf81b8,0x111201000011,[.raw 2 0x357dff5 10 0x138020904012c020704]⟩,⟨2,0x66b0f2e9fd2d224f1d11b4,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0x1169437f518012bbec30326,0x110201000110,[.raw 2 0x35fdfd7 13 0x1938012b012619070137020004]⟩,⟨2,0x151ad5abdad5f79342dd35e,0x110110200100,[.raw 2 0x35d7fdf 29 0x12e022d3819354632192f2d2d142c012b0a21261a0a120a100a0d5f19]⟩,⟨2,0x6be0d7f4ccde9669fd581c,0x110201000011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x1913d2c59a22845b9a35d58,0x110101001021,[.raw 2 0x35ddf7d 30 0x138012d012c0601963701963201962e132b0729072601821a3c0d03db11]⟩,⟨2,0x6dba4cc9129b8ecda76910,0x1001210111001,[.raw 2 0x1f7757d 13 0x1370200041938012b01261907]⟩,⟨2,0x1199aebd6f958c2313db388,0x1001010111120,[.raw 2 0x1f7755f 28 0x2ac377d327d2d112b02270526462001be1a3210460d04d815013802]⟩,⟨2,0x2930bf7dfa3761df86b3a2,0x1001210111000,[.raw 2 0x1f7757f 29 0x1370201c83832353230642e642c062b012a4621281b14123c0e03a917]⟩,⟨2,0xa4bdb6042357794d285b50,0x1001201010011,[.raw 2 0x1f7ddf5 29 0x283805331930142d142c012b021d10180217080d1915012e012d012c06]⟩,⟨2,0x6c94f6d6d8c64b674bf99e,0x1001210101100,[.raw 2 0x1f7775f 8 0x136020138020404]⟩,⟨2,0x35d0de4bf6a83e76f4072a,0x1001010110120,[.raw 2 0x1f775df 30 0x1963701963201962e132b0729072601821a3c0d03db110138012d012c06]⟩,⟨2,0x44237a2c3d82ceabf8abe0,0x1101210000,[.raw 2 0x3f5ddff 10 0x1340201330223020006]⟩,⟨2,0x17505dc17477acf663e88e,0x110201010011,[.raw 2 0x35fddf5 8 0x138020404013602]⟩,⟨2,0x437a6e03342bed0e01a402,0x1001201010010,[.raw 2 0x1f7ddf7 27 0x2d381432052f142d142c012b12180a0d1911012e012d012c020008]⟩,⟨2,0x960e3813a6052b46ce67da,0x1001001210011,[.raw 2 0x1f7ddf5 27 0x19351e32012b02210a1a021902160c130a0d3c13012e012d012c06]⟩,⟨2,0x68575dcd1969fe3f39048,0x1001001211011,[.raw 2 0x1f7dd75 29 0x2d3819354632192f2d2d142c012b0a21261a0a120a100a0d5f19012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1767.length) := [(0x5850ecb41b66d59596edd0,0,42),(0x3b3f960c99d286c08ca494,3,38),(0x920855f71415da25353a8e,3,39),(0xa407704d2b614bf2aa7f10,13,13),(0x1465af502a490ab2f8e1a1c,13,18),(0x1db10f911039fe622228320,13,22),(0x234e2f47c7feea1b9cfb80,13,43),(0x78d311619cdc95e3c17fd0,14,14),(0xb5b637d690af6592d20fc,14,16),(0x6c8ac52f047024a427369c,14,18),(0xc6c60374872bcbb72625ec,14,26),(0x26dc2f61d12d5cf1e1c72,14,43),(0xb2a6642a8110c38517c9ca,14,51),(0x1e3dde4eac7fc463c5107dc,15,15),(0xb6c0fdaa49d6478f31b1ec,15,22),(0x57b070e69f45e34efd62ec,16,32),(0x470950c749a3f22e94f248,16,33),(0x64459856121f4d99bb52dc,18,18),(0x64459856121f4d99bb52dc,18,22),(0x1db071d1aaa06d8a4dc69c,18,29),(0x9562c4542d17c97489e584,18,33),(0x1eedf5aea43401719c6de,18,43),(0x227177e241e0e95d6fc56f4,18,44),(0x4c5de2e227c6952bd2ae74,19,29),(0x144ef648080f25d60a406a,19,43),(0x56a0f879af9f6a86e50ca,20,50),(0x93edbe5871ba094a3abc8c,22,25),(0x66c208d144286f87c21468,22,26),(0xd89f1a78d4e1f8166029a,22,43),(0x360c9aa1b5dc6275fb75ac8,23,45),(0x5f0a5c333f7330a9bc4ac94,23,50),(0x211cb94a4fe3617ac5da28,23,53),(0x2398770c86d58765f61926,24,50),(0x1880101e95199e8133dba9c,24,52),(0x26a66e20830b8ec20477ad0,24,53),(0x2240d11de5da116f6c56e6,25,43),(0x94f572a913f6fb4d463882,25,53),(0x421a66feb892b2ee2713238,26,48),(0x1edecfab2aadbc159f01a06,26,50),(0x2ae223fbf4a329199ba501c,27,45),(0x26593b9eb9036b0f505d332,27,46),(0xaaeecfc7288aa3d6510a82,27,53),(0x1ae9eae0cf2546ca0fd5950,29,52),(0x71e0abdb6fecbc3aeb03db8,29,56),(0x1870662c9d43eadfba80c1a,31,45),(0x3e614e60e9e8b3896b11c78,31,53),(0xa9e3ee96dd57cfe69b379c,32,46),(0x3d1f5bf5282814b2b73b70a,33,50),(0x294ecf583e3c6c91c939ae4,33,56),(0x9327ceed2147b4e4789b22,34,38),(0x4ffded7ad0e750d75ff280,35,43),(0x6df259711dd8effb6d6318,38,45),(0x5da680c05e78155f828125,38,46),(0xba36c8352bf21a3c80a256,38,50),(0x1480f7a369496aa9db82,38,53),(0x620497ecb65fad4e443f3e,38,55),(0x9f7f12686e1be0ecd167b7,38,56),(0x82c80dcb26bd1cfa8796c,39,43),(0x94f19ae50355b95560892,39,44),(0xbb104fc176e645c6f5af28,41,45),(0x20cb1be235dcd17b4ae581,41,46),(0x91c8ffa3c7c91790c7e971,41,48),(0xb03ff14ccccc4170bb9c06,41,50),(0x3e57b471df430ee87dd0b,42,43),(0x1d96ef01603d9b60dde71,42,45),(0x5579e6aaf1d0dd83e7f0fc,42,46),(0x562cd33c79dfc740eefdd8,42,48),(0x4131b5b5c54a7c4e377ba8,43,45),(0x6f1b05633998e72f0de69e,43,50),(0x9d3c89cfddf4999be935dc,43,56),(0xfb0e48f3f6624b6a2a7b0a,46,53)]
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
theorem conclusion : AffineWireTree.Solves t1767 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1767

namespace W113Vega13.C04.N1768
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1768.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2384a12d1ace7bc2b0280fc,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c0232371930192e322d012b0126141b0a1a0a180a0d6415]⟩,⟨2,0xcecbd7bce72af3ff15fbc8,0x110110201100,[.raw 2 0x35d7f5f 27 0x12e012d012c0619351e32012b02210a1a021902160c130a0d3c13]⟩,⟨2,0x5daa87c5b2da3ca31b955a,0x1000102110100,[.raw 2 0x1fdf5df 13 0x1930012b012632241909012d02]⟩,⟨2,0x64dc87b811abea6c9881d2,0x1110210001110,[.raw 2 0x15f7f57 8 0x133020134020004]⟩,⟨2,0x6933b34227e6692f07a33a,0x110102000110,[.raw 2 0x35dffd7 16 0x13701340133060130012d012c020708]⟩,⟨2,0x5e1f3fee22028850c63e3e,0x110102001110,[.raw 2 0x35dff57 16 0x13701340133012d012c0a0130020704]⟩,⟨2,0xd2b6b9a73e4c20efe475c,0x2110110001110,[.raw 2 0x35d7f57 6 0x13302013002]⟩,⟨2,0x5b1a94eed3e3941327b4ee,0x110012001111,[.raw 2 0x35f7f55 29 0x137012d012c0207080536193419333c32192c012a0a240c1d0a175513]⟩,⟨2,0x66a9a8ee6943ac4f25fcb0,0x110001000211,[.raw 2 0x35fdff5 24 0x13702012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x485135b1fad995f05467fe,0x110001010211,[.raw 2 0x35fddf5 8 0x137020404013602]⟩,⟨2,0x737bb97682eb600e0a630a,0x111011200011,[.raw 2 0x3575ff5 31 0x1937193401e12e03db2d082b092a092903c2233222501c5a1905bc17012c02]⟩,⟨2,0x365c5228f6ff428f5491bc,0x1001001210011,[.raw 2 0x1f7ddf5 27 0x19351e32012b02210a1a021902160c130a0d3c13012e012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1768.length) := [(0x3b3a538177e8b6631ea7c,11,22),(0x116642b968ada3dd0d625e4,11,28),(0x1d6528e9c9d132ef969766,11,38),(0x1c94589a45c8bba9529916,11,39),(0x12f715d4f4c21f930519434,13,25),(0x1b4406370f716ff766408e,13,43),(0x3ee9911f06e4b991c75412e,13,51),(0x2cad66cc78754ebce91fb4a,13,53),(0x19adebe36a10c26046159b2,14,45),(0x303607b779687af1ff8976,14,54),(0xe74fcce9498b55eaae392e,15,51),(0x18d6f8a5ae5d752ff4f8e0c,16,50),(0xc434df304a7e93656a0de0,17,34),(0x39e9b0060e44d48aca6968,17,50),(0xbd87719e4c8247a3954c,18,18),(0x26a1ef61cfd588e7f4fd38,18,24),(0x1820179efffa0a0ef70f084,18,29),(0x1cb5ed4d9c71451832e8242,18,44),(0x2dc3f1e5600cde2a92ed2c6,18,45),(0x3671477604a81738dce36f0,18,55),(0x1f98a923bd356015de5db44,19,34),(0x47ce02b934cbc20f5597d8,19,50),(0x3dc9499ce39954ffe56ab9a,20,45),(0x2f3a24275eca2154fe501c,22,25),(0x3180e0a77f024fae45a6758,23,34),(0x431382c4486c4b0081ef33e,23,50),(0x57f546b6298827ec341240,24,29),(0xcb290ec65c362aee6057a,24,39),(0x688aa09cd28a6e81a389a,24,43),(0x1dfe8fa50f97da62f83e48,24,50),(0x32ae61bcb20a77ff9c08820,24,51),(0xee9016017d604d365b01a6,24,52),(0x1b580eb561ab5348bcb9d42,24,53),(0xf007c9df831d1e909cca5c,25,50),(0x1aac0a6a443fa56a7225b84,25,53),(0x59348b415fca0695701a550,26,34),(0x836e44f4c45724ef12fe28c,26,36),(0x1ba9b4336d81bc6ddfe6226,26,51),(0x998654723ee66f025ee69c,26,53),(0xa6a1f6e827a6cb1b568b28,27,34),(0xdee2f70123c632d39c25de,27,45),(0x1004b8c677cdbf9824c5a94,29,31),(0x997ab48fd6812d4b827eee,29,40),(0x9e950cdf761d117604dcc,29,43),(0x1613d28dc7c4d48e075f872,29,44),(0x3e5f4062d9fc2ad6795230a,29,46),(0x22cac0158f9c42e6756e3ba,29,52),(0xa81d72dd8f53d3e26320ae,29,53),(0x274ad30389a18dd6d8c2e9c,31,45),(0x3236e9f2950eccf9e58f77e,31,53),(0x3b9ec97850ae00322ef5cf0,32,44),(0x310b245e8e095e5a7104d0a,32,51),(0x8a85b9f4a8d8f04e3e93e0,33,34),(0x16008ebae0fc2727f495698,33,45),(0xd15eb638b0f0e124fa6074,33,53),(0xa7e6f997371744b6953cd8,34,38),(0x309ee42a280ed7def0ae90,34,42),(0x2ec22b65e446421571c722,36,43),(0xbbd5c158f48f36433e0fe,38,45),(0x74074c82475807f2ee73,39,50),(0x7304462e929618459e8e01,39,55),(0xeb188ef29e8a061ec58e,41,43),(0x483e68b70f5fa04337fcf,41,50),(0x274b46bbc14bb4363db9f,42,43),(0x13fd50e9b52aa61a5f2774,42,45),(0x3c55022466bb49e9b7892,42,50),(0x5accde095d0f49ffb9babc,42,55),(0x38b75fd5939a6c903cd1e,43,43),(0x13d2fb4f395eff4257487d,43,46),(0x265fa3be155e74fcfbac58,43,48),(0x4692bd94c9cb5170021c91,43,54),(0x215fc6f1284df4c6156ae62,46,46),(0x5b0f6c8271270054d28f746,46,51),(0x99d4a8b94dfe90872deadd7,46,53),(0x3690591e0db1fdc4c3fc6b0,46,54),(0x1ebc70abea62c59f5b1e51e,51,55),(0x193d1773b3554e35a98aa81,52,52),(0x226fa08a14545cc4abdd92c,52,53),(0x722c01d27e07406b4833275,54,54),(0x143ba36228c6a1fc298ab3b,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t1768 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1768

namespace W113Vega13.C04.N1769
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1769
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1769.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5c9d96a04b7b687ac8818,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c0237363730372e5a2d032b0620081f081c141b061a1e18240e01a019]⟩,⟨2,0x2113a6163b8d7287b0c08,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c025a3605341e2e3c2d01260a1d0c1b0c1a0a1918180e0d7817]⟩,⟨2,0x2983c8774699e6a24870,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040136020904]⟩,⟨2,0xca6eb674ebe021f7f10,0x1000100121101,[.raw 2 0x1fdf75d 35 0x12c02000403903601af3401963301963201af2e02de2d072b022701a018500d02f715]⟩,⟨2,0x14899c316aca836165f60,0x111011020011,[.raw 2 0x3575ff5 27 0x5a3605341e2e3c2d01260a1d0c1b0c1a0a1918180e0d7817012c02]⟩,⟨2,0x4cb36fe6bb9e918e028e8,0x111001020011,[.raw 2 0x357dff5 10 0x136020904012c020704]⟩,⟨2,0x3445310fb7bb2cfcce968,0x1101210001,[.raw 2 0x3f5ddfd 10 0x1340200040133022304]⟩,⟨2,0x1f0595c62336e492118e0,0x1020110101100,[.raw 2 0x1fd775f 8 0x131020136020904]⟩,⟨2,0x1bd4bddc8fce6841f3f10,0x110110200100,[.raw 2 0x35d7fdf 42 0x12e0204d83602933502933302933204d82f02932d162b0227142101f01a01821901821601f01209b01b]⟩,⟨2,0xb5a82c749827a5d086f8,0x110102001111,[.raw 2 0x35dff55 31 0x143505330f2d1e2c012b0221081f061d021c0212080e1e0b2d190132020704]⟩,⟨2,0xa67ab771a9d46f871be8,0x111012001011,[.raw 2 0x3577f75 13 0x12d021930012b012632241909]⟩,⟨2,0x6d2fa5c38f4548c45a90,0x1110210001111,[.raw 2 0x15f7f55 8 0x133020004013402]⟩,⟨2,0x8d6bf836c25bc8c1368,0x111011001021,[.raw 2 0x3575f7d 11 0x12d02192c012b01291907]⟩,⟨2,0xdb0a9e1642baea06e870,0x1110210001110,[.raw 2 0x15f7f57 8 0x133020134020004]⟩,⟨2,0x620fcf20fc6696350330,0x2110110001111,[.raw 2 0x35d7f55 8 0x133020004013202]⟩,⟨2,0xe8f6b16bc48bc8179240,0x10110201111,[.raw 2 0x3dd7f55 23 0x19361935012b01293222141f14180a1632110132020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1769.length) := [(0x28d13d036d33769f0d20,13,53),(0xee14e726f7a3c827c570,14,14),(0x15a1e26fb478eb48663e0,14,18),(0x14806143db6629790ff00,14,31),(0x10e4547a05f3e9313130,14,39),(0x30e5178a7958f03d1034,14,43),(0x58801896545110099b078,14,45),(0x1d8859979eaaecf1a9628,14,51),(0x2c5c41ef970f9caebfaa8,15,44),(0x717311f9392f0813cdb68,15,51),(0x62fd70a9dfbb92aaf6358,16,46),(0x7d0d30588289f04fbe8e8,16,54),(0x7410d483b79dc7bf94c0,17,18),(0xe911a56554d899097500,18,18),(0x364e30bd6608a3fef7de0,18,24),(0x2e09448c14b63bebfba0,18,26),(0x125856b0b9eaff794fb70,18,28),(0x4182912281202097dd600,18,32),(0x689f09c69f25d54b558e,18,43),(0xb41f0ac726302f6b80a,20,43),(0xdd1302ccc453ede0af8b0,20,45),(0x30255219b6c9dc4d45d60,20,46),(0x18d8d7e056477cf288750,20,54),(0x74cae8ee7ca12f661ac0,22,22),(0x1da795789e2e7311dd2b0,22,25),(0x9e9199aa630291a62a00,22,26),(0x33fb4727a95486bec62b0,22,34),(0x10abf6dab309bf3fc9ce0,23,24),(0x6abf6c6d5667403a11d0,23,29),(0x159222dec3ec7cf60b10,23,43),(0x4f9e45658836ee023ee20,23,45),(0xd0e921aa4f12bd6f59a00,23,48),(0xe2267c4f279329c003b0,24,24),(0xb7556ed578f547692d80,24,30),(0x35a3586590c3873b5f890,24,31),(0xafaae1fe2fd9260c788,24,39),(0x810004e4d30f8a483eac,24,43),(0x23f6b57a7ac57b9ceb350,24,46),(0xd09c5d66d627566a34bd0,24,52),(0x1806b83e7e50ef586910,27,31),(0x180beafde4ab3c26f65c8,27,45),(0xe30266ca50b85dc869500,27,53),(0x1a4efb980d2ec4f75cf900,28,36),(0x1936d6a337550586b2a70,28,46),(0x53f8ab9b7bcc9bb339050,28,53),(0x11f8fa7e73b8f90bfc210,29,31),(0xcc9433a621d4c60cebd6,29,43),(0x9f05e7e064a6f8f4da640,29,45),(0x4d4071bd4014a0b4e6b20,29,46),(0x7f44d80c1197d496665c8,29,52),(0xa8ef3c25e6c94f690c180,29,54),(0x2712a6b5940e9bb22e4b0,31,45),(0x177c6db6a80b566697d60,31,46),(0x4b32e585173fa73dceca,33,43),(0x25f234d31dcef535208a0,33,45),(0x192fc05e41f137bb6ef388,35,51),(0x3447037c1fd245e9ba,38,43),(0xad94344b6849e78ba0b4,38,44),(0x1a8a413b473cf50b2094,38,51),(0xba35248420d045253324,38,53),(0xe8b303e0a856bd4a880,39,43),(0x69acc19d55d9379dab44,39,45),(0x27a8dde58d032c80d43c,39,46),(0x3ca6386b50ef2c5f137c,39,50),(0x9438d001464e698950d4,41,45),(0x266e18e62ff95c455858,41,50),(0x91f0139f9f10dfe010a4,41,54),(0x14f72206ce0d9744e135,42,43),(0x7509bae6ab1ac0a376a8,42,46),(0x5e36c806217e0a223e38,42,48),(0x68a61479aac1647c5098,42,50),(0x104575bf23a3e734c28c7,43,44),(0x9de2dff4fbb78771332,43,47),(0x94d50856e92eb0fed346,43,53),(0x18806999bf6e9276a03d4,46,46),(0xd0171ef2cd3d79503c014,53,54)]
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
theorem conclusion : AffineWireTree.Solves t1769 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1769

namespace W113Vega13.C04.N1772
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1772
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1772.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x18ec41f5,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x12c0205367d2e01f52d042b052a04290284230a22081d2a1c321902f217]⟩,⟨2,0x3bf577d,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0x736df46,0x1000102110100,[.raw 2 0x1fdf5df 13 0x1930012b012632241909012d02]⟩,⟨2,0x6c7efec,0x111211000011,[.raw 2 0x3575ff5 21 0xa370536052e052d021f041d040d0a000f11012c02]⟩,⟨2,0x2f0ac16,0x1000100211101,[.raw 2 0x1fdfd5d 34 0x12c02000402c53605d532048d2e0bdc2d272b1f29172601fa23058a22500f0a9415]⟩,⟨2,0x66d09dc,0x110110201100,[.raw 2 0x35d7f5f 25 0x12e012d012c060536053205300221021a02160213020d0f11]⟩,⟨2,0x5d1503,0x110110201101,[.raw 2 0x35d7f5d 34 0x12e012d012c02000828367d32192f0f2d022b06210c1d041c161a1610140d018717]⟩,⟨2,0x54f223e,0x1110010201110,[.raw 2 0x15f7f57 10 0x1330223040134020004]⟩,⟨2,0x1e6742a,0x1110010201111,[.raw 2 0x15f7f55 10 0x1330223020006013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1772.length) := [(0x92a1c,0,0),(0x125433,0,1),(0x1253d7,0,2),(0x125419,0,3),(0x125422,0,4),(0x1253f6,0,5),(0x125426,0,6),(0x125440,0,7),(0x125420,0,8),(0x12542c,0,9),(0x125469,0,10),(0x125467,0,11),(0x12540d,0,12),(0x4ed5ea5,0,42),(0x2980113,0,43),(0xec85ad0,0,46),(0x92749,1,1),(0x1254dc,1,2),(0x125930,1,3),(0x1251fd,1,4),(0x1255d9,1,5),(0x1256b3,1,6),(0x125305,1,7),(0x1256cd,1,8),(0x12559d,1,9),(0x12530b,1,10),(0x1253ca,1,11),(0x125204,1,12),(0x92a7d,2,2),(0x1253da,2,3),(0x12543c,2,4),(0x125440,2,5),(0x1252c5,2,6),(0x1256af,2,7),(0x1251aa,2,8),(0x125377,2,9),(0x125357,2,10),(0x125438,2,11),(0x12574a,2,12),(0x927a6,3,3),(0x12556c,3,4),(0x1252cc,3,5),(0x1251a9,3,6),(0x125595,3,7),(0x12513a,3,8),(0x12532f,3,9),(0x1254be,3,10),(0x1253a4,3,11),(0x50e851034,3,12),(0x3f085c0,3,46),(0x18b4146e,3,49),(0x37d2bbe9,3,51),(0x929b9,4,4),(0x125489,4,5),(0x1256a6,4,6),(0x12504a,4,7),(0x125628,4,8),(0x1253a8,4,9),(0x1254e3,4,10),(0x1254ef,4,11),(0x12516c,4,12),(0x117652d3,4,29),(0x14465d647,4,34),(0xba77edb1,4,49),(0xe108558b,4,54),(0x929d6,5,5),(0x1252ff,5,6),(0x1254dd,5,7),(0x1253dd,5,8),(0x12546f,5,9),(0x1253a7,5,10),(0x125357,5,11),(0x12544f,5,12),(0x92918,6,6),(0x1256cb,6,7),(0x1250ae,6,8),(0x125153,6,9),(0x12569d,6,10),(0x125593,6,11),(0x125934,6,12),(0x926e5,7,7),(0x125884,7,8),(0x125884,7,9),(0x124f68,7,10),(0x1252e4,7,11),(0x124ad9,7,12),(0x1392b8ed,7,22),(0x69745af0,7,29),(0x1c33aa0c,7,45),(0x1e38af77,7,49),(0x2940c97b,7,50),(0x929fa,8,8),(0x125508,8,9),(0x1255d6,8,10),(0x12512b,8,11),(0x1255bc,8,12),(0x92bac,9,9),(0x1252d6,9,10),(0x124fed,9,11),(0x12536f,9,12),(0x929e2,10,10),(0x6dc2606e,10,11),(0x12517e,10,12),(0x119719f3,10,18),(0x2554683f,10,36),(0x92b94,11,11),(0x125824,11,12),(0x92734,12,12),(0x20a3870a,12,43),(0x14e162ea4,12,48),(0x88e70d86,12,50),(0x8290b81,13,50),(0x329928ae,14,46),(0x5ca760,18,43),(0xda112f8,18,44),(0x1280bc54,18,46),(0x1c187712,20,45),(0x69d7254,22,31),(0x1bdc1f3b,22,46),(0x99bef20,22,48),(0x8c8106b,22,53),(0x439dfd5,24,50),(0x1174fd5b,24,54),(0xd9041e9,25,48),(0x538737,25,50),(0xf23c6cf,27,45),(0xf061d0,29,33),(0x780f1fd,29,35),(0xd65ab9,29,43),(0x838e210,29,44),(0x1297434d,29,46),(0xb257e81,31,34),(0x6ab0c57,32,51),(0xe0d604e,32,54),(0x1236232e,32,55),(37668,33,34),(0xf29c81f,33,45),(0x37bc678,33,54),(0x5f6bc1a,34,53),(0x6ad76b0e,36,45),(0x7937af30,36,48),(0x12e8de9,39,45),(0xcf0115,41,45),(0x1d021da,43,45),(0x29cf700,43,49),(0x2232357,43,51),(0x4cddd05,43,54),(0x3acad75,43,55),(0xb783b32f,44,46),(0x8af30b8,44,55),(0x1af0f88b,45,53),(0xbc8cdd5,46,46),(0x38df8e53,46,49),(0x68b6d14c,46,51),(0x64012536,46,54),(0x15e3f094,46,55),(0x3356bb8d,48,54),(0x5989083a,48,55),(0x11b5361f,49,50),(0xbcb4f5b,50,51),(0x4391bcf,50,53),(0xe854514,50,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa5ffc,![0,4,-24,4,40,-6,-19,12,-14,-21,14,40,39]),(0x9c7ee,![0,10,-32,-5,28,-10,-19,40,22,9,-6,-15,6]),(0x7259b,![0,1,-5,1,-3,4,3,-13,24,15,-28,0,-40]),(0x11a1ff,![0,12,35,-6,-40,11,-17,36,-24,28,-29,-38,4]),(0x7042a,![0,40,2,-36,8,-13,-9,-16,-14,-3,-4,5,-5]),(0x4b7e94b,![0,1,-2,0,-1,0,1,2,2,0,-1,-4,-1]),(0x150176,![0,22,0,-22,3,0,-23,40,-33,-10,12,-11,38]),(0xc8535,![0,0,18,-2,-3,-3,11,-16,-40,-33,20,31,38]),(0xed4f338,![0,2,1,-3,0,-1,1,-4,0,0,-1,2,-3])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 55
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
theorem conclusion : AffineWireTree.Solves t1772 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1772

namespace W113Vega13.C04.N1773
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1773
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1773.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x15cab48451d99ad52c29b36,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c025a3705341e2e3c2d01260a1d0c1b0c1a0a1918180e0d7817]⟩,⟨2,0x10889f01c011b086a7b0362,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c0237373730372e5a2d032b0620081f081c141b061a1e18240e01a019]⟩,⟨2,0x4c55738b073b04ef4802ac,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040137020904]⟩,⟨2,0x2ad6b03a3838498228e812,0x1101210000,[.raw 2 0x3f5ddff 10 0x1340201330223020006]⟩,⟨2,0x115b3cb8bb8543dd307ab2c,0x1101210001,[.raw 2 0x3f5ddfd 10 0x1340200040133022304]⟩,⟨2,0xf5e372ff2e0244f6e3887c,0x1000100121101,[.raw 2 0x1fdf75d 42 0x12c02000405ee3701c836193501963302c53202de2e05d52d0e2b0926461d02e8180a1401960d05ee1b]⟩,⟨2,0x89103e635659948d586ec2,0x111011200011,[.raw 2 0x3575ff5 30 0x5367d2e01f52d042b052a04290284230a22081d2a1c321902f217012c02]⟩,⟨2,0x17ddfc155d15a5d7d05cee6,0x111001020011,[.raw 2 0x357dff5 10 0x137020904012c020704]⟩,⟨2,0x8cf23e85b7468ddb5e9c8c,0x1110210001111,[.raw 2 0x15f7f55 8 0x133020004013402]⟩,⟨2,0x9737256f7febfd830a2ee,0x121001010011,[.raw 2 0x377ddf5 8 0x137020904013102]⟩,⟨2,0x2c5c5e93c56a0ec92fc6dc,0x1110121100,[.raw 2 0x3f5775f 29 0x19370534192e192d012b1428021f021c021a2018371501370133013006]⟩,⟨2,0x7cf37ac6c251b890243024,0x1001110101120,[.raw 2 0x1f5775f 23 0x19361933192d012b012a0a1a14180a140a124b13013702]⟩,⟨2,0xb04af6fd04a7bf14305286,0x1021110101100,[.raw 2 0x1f5775f 8 0x131020904013702]⟩,⟨2,0x678a6babde21559d507d40,0x111012000111,[.raw 2 0x3577fd5 36 0x37373730372e5a2d032b0620081f081c141b061a1e18240e01a0190132012d012c022408]⟩,⟨2,0x4a2e942f7fea43a0adb562,0x111012001110,[.raw 2 0x3577f57 13 0x192d012b012619070130022404]⟩,⟨2,0x31d0e79ed4cbf64bbb67a8,0x110110200100,[.raw 2 0x35d7fdf 32 0x12e0202c53702c52f01fa2d01fa2c0b2b01270a1f141a6e197816781204d817]⟩,⟨2,0x37c5bfead5f36216e54126,0x110110200101,[.raw 2 0x35d7fdd 29 0x12e02000419370a360a333732282f372d1e2c012b041d0e1a0a104617]⟩,⟨2,0x24cf5a0c68f7338551bb34,0x110110200111,[.raw 2 0x35d7fd5 31 0x2ac2e072b052a0c2904d8223221781f321a02de0004d8130132012d012c06]⟩,⟨2,0x7b5bd486d5c8973168526,0x101001210011,[.raw 2 0x377ddf5 38 0x29d376e3501af343c3001e12e029d2d142b6e2301e622281c181a561901b41204b01b013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1773.length) := [(0x1398c9360202de8b64313fc,3,38),(0x9cbceed7e2e17d3517b438,3,42),(0x104caec5e2daa6b67fb179a,13,50),(0x56b9c1965cd48b5102a1e0,13,55),(0xbc6c6dcafdfe57f7b39b08,14,14),(0x64fe95f0fabc96371df064,14,22),(0x2211ec94bd246f08df365e,14,43),(0xfd3c0420197033785669c0,14,45),(0x255886fd081ad7c149db2c,14,54),(0x50e5f038ea5a518f0c5b2c,15,18),(0xbceef694004a03fe2921c8,15,34),(0x647f1c94aa5aa17249d876,15,46),(0x1f1db58c53ca2cae0c38652,15,51),(0xf93d6f64bf8bbcf8874c98,16,34),(0x523e66cd5391793aea62e6,16,53),(0x12d45032ae823883e88eb86,17,44),(0x7173a10f7a8f3d48e59cd0,18,18),(0x25988a405773fba491ea6c,18,32),(0x6fbd27a41990b329a140e4,18,35),(0x585daf72f998fbbaa097ec,18,43),(0x3290d7a3cca4d5a2a63308,18,44),(0xa7fafb6849fa0b77ec3ace,18,50),(0x4780924e36d9c84985e2e14,20,45),(0x27688cfbd54d499944a1b32,20,46),(0x235cc4ed7a59bf890568c0,22,23),(0x10586045cea6bee92f3c068,22,25),(0x2aa8406dcd1988550cc6c,22,42),(0x327c1c89d0fa311bdc6b60,22,43),(0xf514603c8f9769f6cd6e4a,22,53),(0x10e3f4cc9504969c8b9692,22,54),(0x39b8f696f13f67ce34d5578,23,45),(0x257e33a032f10af66a27810,23,48),(0x1f2af5c96f86b2aaad21304,24,24),(0x248ea7148a07c9346d5f08,24,43),(0x2cfe53cf2e6fba72785032,24,46),(0xa1bd4814d1d308a1498652,24,52),(0x379819a71a0597a0e5e1212,24,54),(0x16b201bfa41ddde7fe248d2,25,50),(0xc38ce5cf30dba21da1cb48,27,31),(0x8102879f56ebabd7067708,27,49),(0x1a17d95cc80749b69f0fb28,27,54),(0x4bb8736ef83af9c913e1b0,28,31),(0x7fdf471658b211b019b674,28,46),(0x2c90ddd8b02b8222b91b2bc,28,54),(0x60c66a977a39e5bbf8f880,29,31),(0x268d5fcf2f47637788f246,29,45),(0x486dcd29385ff0dd84e9650,29,54),(0x4f22179cda8f14b6066ca9c,29,55),(0x2aa5d89301081664457274a,30,44),(0x766d70fd5333c95f33762c,31,31),(0x60fad52e13f394df7aa30c,31,46),(0x101f0307e7a59004a1909be,33,45),(0x2018b17149915728655d4f6,33,46),(0x76d28ce524cfab9ecacd2c,34,41),(0x13f58a99e753177af93212cc,35,51),(0x946fa48f883b01b1156bc1,38,44),(0x6969fc809d5f2bbfac965c,38,54),(0xc4a587be6a3c2868cdae0,39,44),(0x65b054f48bf07d168cc0ca,39,45),(0x18be7f29fa49a397866b7d,39,48),(0xc896f138ff3aabdc0cf2b9,41,45),(0x1786a5342a511bcfb630fe,41,50),(0x1f2c4ca5d37314a545428f,41,55),(0x3def79933051a20a51c4ae,42,44),(0x7d6c7975eaab106f6c5644,42,46),(0x152a8eb0c5b0d27500379,42,48),(0x84b21796f927670ef44fe5,42,50),(0x1cd851c1585abe41e11e27,43,49),(0x9e7d871a22e59a4d6feca0,43,51),(0xe4a2abd2efe4b1cd325267,43,54),(0x10c8879c9be5b99a351acb3,46,46),(0x77ea939c6736a2ee24d7ed4,51,55),(0x35d77a861da6605014f958d,52,52)]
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
theorem conclusion : AffineWireTree.Solves t1773 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1773

namespace W113Vega13.C04.N1779
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1779
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1779.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,72394,0x110112000110,[.raw 2 0x35d7fd7 30 0x196347d337d3201962e072b012701263224781f460d02c5150130020304]⟩,⟨2,15663,0x110102001110,[.raw 2 0x35dff57 12 0x13b01340133060130020704]⟩,⟨2,0x64328,0x1000100111200,[.raw 2 0x1fdf57f 31 0x12c0250361e325f305f2e01a02d072b14200c1f3a1b1419140e060d02b119]⟩,⟨2,0x1fdd1,0x2110110001110,[.raw 2 0x35d7f57 6 0x13302013002]⟩,⟨2,34385,0x110012001111,[.raw 2 0x35f7f55 29 0x13b0207041934193364321931012b012a3224141d0a180a170a127d17]⟩,⟨2,6128,0x1110012001111,[.raw 2 0x15f7f55 39 0x8fe3b03a93a7d36029333643203a93101962c062b0126641f02a2173c0e02a20d09fb1b013402]⟩,⟨2,9622,0x110110201110,[.raw 2 0x35d7f57 23 0x53a0538052d0a22021f021e021d021802100f13013002]⟩,⟨2,82689,0x1110010201111,[.raw 2 0x15f7f55 23 0x3c3b1e3a1e39053101290a220a160a0f020d3c13013402]⟩,⟨2,0x1dcff,0x1110010201110,[.raw 2 0x15f7f57 27 0x53b0a3a05380532052d02160410020f020d0a0314150134020004]⟩,⟨2,8981,0x1001102110000,[.raw 2 0x1f5f5ff 29 0x1934193364321931012b012a3224141d0a180a170a127d17013b020704]⟩,⟨2,32648,0x101001010211,[.raw 2 0x377ddf5 12 0x13b01350134020008013102]⟩,⟨2,74458,0x101001210011,[.raw 2 0x377ddf5 18 0x13b013501340130012d022402220e013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1779.length) := [(23108,0,0),(46358,0,1),(46907,0,2),(46043,0,3),(45697,0,4),(46151,0,5),(46138,0,6),(46254,0,7),(45896,0,8),(46043,0,9),(46167,0,10),(45525,0,11),(46132,0,12),(0x3f0345,0,34),(22538,1,1),(44991,1,2),(46331,1,3),(46447,1,4),(46518,1,5),(46597,1,6),(46218,1,7),(46856,1,8),(47007,1,9),(46305,1,10),(47241,1,11),(46314,1,12),(22559,2,2),(46234,2,3),(46166,2,4),(46612,2,5),(46683,2,6),(47039,2,7),(46223,2,8),(46288,2,9),(46940,2,10),(45954,2,11),(46895,2,12),(23117,3,3),(46288,3,4),(46118,3,5),(46099,3,6),(46051,3,7),(46203,3,8),(46140,3,9),(46062,3,10),(46276,3,11),(46085,3,12),(0xe906c,3,46),(0xe851f,3,55),(0x5cd326,3,56),(23233,4,4),(46019,4,5),(46022,4,6),(45525,4,7),(46609,4,8),(46608,4,9),(45682,4,10),(47160,4,11),(45685,4,12),(23044,5,5),(46077,5,6),(46174,5,7),(45949,5,8),(45963,5,9),(46152,5,10),(45820,5,11),(46128,5,12),(23025,6,6),(46143,6,7),(45948,6,8),(45950,6,9),(46125,6,10),(45815,6,11),(46111,6,12),(23168,7,7),(45870,7,8),(46073,7,9),(46219,7,10),(45413,7,11),(46126,7,12),(23082,8,8),(45919,8,9),(45985,8,10),(46477,8,11),(46032,8,12),(22817,9,9),(46102,9,10),(46052,9,11),(46187,9,12),(23065,10,10),(45600,10,11),(46093,10,12),(23647,11,11),(45769,11,12),(0x590139,11,59),(23008,12,12),(0xbe876,12,45),(57922,13,22),(0xa66f0,13,34),(0x4e60c,13,50),(10199,13,59),(25896,14,43),(0xf1d1a,14,45),(5000,14,59),(0x24171,16,59),(0x217e3,17,45),(56394,18,45),(67417,18,56),(0x22033,18,59),(3557,21,43),(0x322bf,21,45),(0x5566e,22,45),(2286,22,50),(0x2bbfd,22,54),(11388,22,56),(0x90570,22,58),(83729,22,59),(51489,25,34),(0x35ac0,26,50),(7555,27,43),(0x5a820,29,34),(5658,29,43),(0x7a946,29,46),(0x9b82b,29,59),(0xa124c,34,34),(0x2006da,34,46),(0x22f31,34,48),(0x2915a6,34,53),(0x1e31b,34,58),(0x13586f,34,59),(68731,36,43),(0x22911b,36,54),(0x233009,36,58),(156,42,43),(794,43,43),(38566,43,46),(54758,43,48),(59588,43,49),(23549,43,52),(0x108290,44,45),(0x6d974,44,46),(0x304b33,44,48),(0x8a36a,44,50),(39287,44,52),(0xece17,44,53),(28893,44,54),(68320,44,55),(0xb4440,44,56),(0x28600,45,48),(0x11fdc2,45,49),(0x1b6ca,45,50),(0x15c86f,46,49),(0x8a545,46,51),(0x13117d,46,52),(0x18d3a,48,50),(0xd97df,49,56),(0x3b49a,50,50),(0x5e0b1,50,53),(0x5f12a,50,54),(0x1411b7,50,58),(43525,50,59),(0x15e234,51,53),(0xa3508,51,54),(0x1cd4ec,51,56),(0x104c76,51,58),(0xeeeee,51,59),(0x57846,53,59),(0x13186d,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1000,![8,28,-25,1,35,-5,-5,15,-19,-40,14,-15,20]),(1914,![17,-18,16,-4,-27,7,7,21,-14,-5,15,-40,11])]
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
theorem conclusion : AffineWireTree.Solves t1779 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1779

namespace W113Vega13.C04.N1781
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1781.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x314f4,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c02053c0537143605321430192e2d2d022b06200e1b0819080e5519]⟩,⟨2,0x37088,0x1000200111100,[.raw 2 0x1fff55f 17 0x12c02193b1937322d012b012a3224320d]⟩,⟨2,58475,0x1000102110100,[.raw 2 0x1fdf5df 15 0x193c1932192c012b0129190b012d02]⟩,⟨2,50986,0x1110010201110,[.raw 2 0x15f7f57 10 0x1330223040134020004]⟩,⟨2,0x2d801,0x1110010201111,[.raw 2 0x15f7f55 10 0x1330223020006013402]⟩,⟨2,92280,0x1101210000,[.raw 2 0x3f5ddff 10 0x1340201330223020006]⟩,⟨2,61394,0x1101210001,[.raw 2 0x3f5ddfd 10 0x1340200040133022304]⟩,⟨2,35303,0x110112000111,[.raw 2 0x35d7fd5 13 0x193c012b012919070132020304]⟩,⟨2,87805,0x2110110001110,[.raw 2 0x35d7f57 6 0x13302013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1781.length) := [(1711,0,0),(3953,0,1),(4095,0,2),(3856,0,3),(3914,0,4),(3871,0,5),(4079,0,6),(3654,0,7),(3593,0,8),(4189,0,9),(3849,0,10),(3800,0,11),(3647,0,12),(0x29022,0,34),(2355,1,1),(3920,1,2),(3723,1,3),(4235,1,4),(3450,1,5),(3688,1,6),(4335,1,7),(3252,1,8),(3578,1,9),(4024,1,10),(3411,1,11),(4234,1,12),(2055,2,2),(3781,2,3),(3425,2,4),(4022,2,5),(3956,2,6),(3525,2,7),(3969,2,8),(4279,2,9),(3668,2,10),(3879,2,11),(3512,2,12),(1978,3,3),(3966,3,4),(3955,3,5),(3949,3,6),(3914,3,7),(3990,3,8),(3924,3,9),(3925,3,10),(3940,3,11),(3907,3,12),(23415,3,38),(0xe2db7,3,51),(0x3988a,3,54),(0x1a1680,3,60),(2228,4,4),(3723,4,5),(3621,4,6),(4902,4,7),(4010,4,8),(3208,4,9),(4283,4,10),(3278,4,11),(4301,4,12),(2031,5,5),(4042,5,6),(3423,5,7),(4119,5,8),(4073,5,9),(3774,5,10),(4549,5,11),(3806,5,12),(1957,6,6),(3707,6,7),(4267,6,8),(3885,6,9),(3830,6,10),(4225,6,11),(3708,6,12),(0x43bd7,6,44),(1905,7,7),(3336,7,8),(3828,7,9),(3941,7,10),(4200,7,11),(4657,7,12),(0x4c76b5,7,50),(1622,8,8),(4729,8,9),(3809,8,10),(4042,8,11),(4167,8,12),(1639,9,9),(3953,9,10),(4668,9,11),(3485,9,12),(1926,10,10),(3841,10,11),(4140,10,12),(1209,11,11),(3191,11,12),(1922,12,12),(77217,13,44),(41079,14,43),(0x7aa48,14,45),(0x2e017,15,44),(0xc5f03,15,45),(0x5aa54,16,45),(21069,18,43),(0x3bad5,18,56),(38349,20,45),(31085,22,54),(0x9674a,22,56),(0xeca5c,22,58),(0x1ecad,22,60),(0x3381b,24,36),(3629,24,43),(1805,24,49),(0x24bf9,26,36),(43273,26,50),(0x5b5dc,29,45),(0xbad5d,29,56),(0xdfd8b,29,58),(0x55eb0,29,60),(8076,30,44),(57520,32,44),(0x2d5edf,34,54),(0x2a0b63,34,56),(0x2f2267,34,58),(0xf6dcb,34,60),(0x5c3ae,36,46),(0xfd94e,36,53),(0x12a03a,36,54),(0x409cac,36,56),(0x42f6f0,36,58),(0x28d478,36,60),(462,38,43),(25365,38,44),(36368,42,45),(8626,43,45),(35355,43,46),(46357,43,49),(8159,43,50),(31461,43,51),(7560,43,54),(33505,43,58),(18479,43,59),(23410,43,60),(0x3795a2,44,50),(0x3651f,44,53),(0x4e264,44,58),(0x16d9dd,45,54),(59516,45,56),(0x17ef57,48,49),(0x65b85,49,50),(0x12496a,49,53),(0x70787,49,54),(0x6d255,49,57),(0x1e2279,49,60),(0x962d1,50,54),(0x73cb9,50,56),(0x144b51,50,58),(0x38411,50,59),(0x8b969,51,54),(0x37023f,51,56),(0x1f6c0a,51,58),(0x51428,51,60),(0x1ff70,56,59),(37593,58,59),(0xde0bd,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16,![2,33,-27,0,40,-19,-18,27,-8,-17,7,-21,27]),(525,![28,37,-27,0,20,3,-26,10,-15,-16,28,-39,40]),(1482,![4,-14,9,0,-25,17,8,22,2,3,5,-40,-14]),(0x21a05,![1,3,-3,0,2,0,-1,2,1,0,0,-4,0]),(835,![6,25,-26,0,17,-4,-14,21,13,4,-4,-40,-2]),(3973,![30,12,0,0,13,-11,-12,-3,-16,-5,-8,14,40]),(1125,![18,5,2,0,-14,-2,-11,17,38,-40,7,20,-9])]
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
theorem conclusion : AffineWireTree.Solves t1781 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1781

namespace W113Vega13.C04.N1782
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1782
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1782.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x612a8,0x1000100111200,[.raw 2 0x1fdf57f 31 0x12c020f3750361e3250305f2e01a02d072b14200c1f341b1a191a0e02b119]⟩,⟨2,0x27a29,0x1000200111100,[.raw 2 0x1fff55f 17 0x12c02193b1937322d012b012a3224320d]⟩,⟨2,47492,0x1000102110100,[.raw 2 0x1fdf5df 13 0x1930012b012632241909012d02]⟩,⟨2,16981,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x12c02053c05301e2e372d012b012a01293223021f0a1c0a195017]⟩,⟨2,70319,0x1110010201111,[.raw 2 0x15f7f55 10 0x1330223020006013402]⟩,⟨2,0x22470,0x1110010200110,[.raw 2 0x15f7fd7 8 0x13a020a04012802]⟩,⟨2,3193,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13a020a0200060134020304]⟩,⟨2,52135,0x1101210001,[.raw 2 0x3f5ddfd 10 0x1340200040133022304]⟩,⟨2,72888,0x1110210001110,[.raw 2 0x15f7f57 8 0x133020134020004]⟩,⟨2,36256,0x110112000110,[.raw 2 0x35d7fd7 30 0x196347d337d3201962e072b012701263224781f460d02c5150130020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1782.length) := [(17152,0,0),(34230,0,1),(34217,0,2),(34055,0,3),(34033,0,4),(34248,0,5),(34291,0,6),(34338,0,7),(34290,0,8),(34273,0,9),(34266,0,10),(34244,0,11),(34298,0,12),(0x4f02d,0,14),(0x1c363,0,51),(0xb2fc1,0,54),(0x3482a,0,57),(0xe603c,0,58),(17340,1,1),(32011,1,2),(34946,1,3),(35847,1,4),(34140,1,5),(33797,1,6),(33760,1,7),(34823,1,8),(34012,1,9),(33878,1,10),(34074,1,11),(34111,1,12),(17567,2,2),(34957,2,3),(34316,2,4),(34419,2,5),(34834,2,6),(34205,2,7),(33440,2,8),(34595,2,9),(34547,2,10),(34607,2,11),(34250,2,12),(16940,3,3),(33834,3,4),(34059,3,5),(34053,3,6),(34138,3,7),(34107,3,8),(34059,3,9),(34086,3,10),(34062,3,11),(34080,3,12),(0x249b8,3,38),(0x374c1,3,46),(0x21784c,3,53),(0x119fdc,3,54),(0x2ec092,3,55),(0x2112c3,3,58),(17176,4,4),(33930,4,5),(33740,4,6),(33753,4,7),(34280,4,8),(33730,4,9),(33949,4,10),(34182,4,11),(34088,4,12),(17155,5,5),(34277,5,6),(34364,5,7),(34308,5,8),(34353,5,9),(34178,5,10),(34305,5,11),(34204,5,12),(17231,6,6),(34415,6,7),(34036,6,8),(34355,6,9),(34395,6,10),(34327,6,11),(34324,6,12),(17430,7,7),(34302,7,8),(34413,7,9),(34544,7,10),(33650,7,11),(34463,7,12),(0xac49eb,7,36),(0x4c4952,7,49),(0x25cdcf,7,60),(17464,8,8),(34380,8,9),(33723,8,10),(34169,8,11),(33944,8,12),(17288,9,9),(33928,9,10),(34369,9,11),(34010,9,12),(17559,10,10),(33986,10,11),(34855,10,12),(0x4012c,10,58),(17752,11,11),(34048,11,12),(17329,12,12),(0x5838fd,12,58),(33794,14,43),(84870,14,44),(0x29f69,14,46),(0x1e531,15,45),(7888,16,43),(8840,17,44),(34091,18,31),(25335,18,43),(0x7a8ca,18,44),(0xba722,18,46),(0xd8448,18,48),(0x23969,18,50),(0xac192,18,56),(31388,24,46),(33981,27,44),(76634,27,46),(6025,28,43),(0x70ea0,30,45),(0xf2df3,31,34),(0x10f53d,31,36),(16480,31,43),(0x169f9f,31,44),(0xac901,31,45),(0x8a6ca,31,46),(0x8630d,31,49),(0x7a805,31,60),(4031,32,43),(65227,32,45),(0xad577,34,54),(0x170b2d,35,36),(0x1d4c5e,35,49),(48382,36,43),(0x1f9e69,36,50),(0x24a7db,36,54),(0x37bc06,36,56),(1830,42,43),(0x19508,42,45),(778,43,43),(0x1d217,43,46),(2705,43,48),(95578,43,49),(62415,43,50),(0x2fca9,44,53),(0x33088,45,46),(0x15b8e8,45,54),(0x1d7b65,46,46),(0x437d7,46,49),(0x160f99,46,55),(0x124502,48,49),(0x4a2f0,48,59),(0x165dd0,49,50),(0x1991d2,49,54),(0x19000f,49,56),(0x17454b,50,59),(92023,51,54),(0xaea9f,51,56),(0x65134,51,58),(0x196a31,54,60),(0x55311,55,58),(0xbe007,56,59),(0x3bd32b,56,60),(0x3235ca,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(988,![0,8,-1,0,31,-10,-1,-34,-33,-33,37,40,28]),(198,![0,6,-8,0,-2,-5,-2,20,-8,-14,26,-40,19]),(1823,![0,36,-40,0,20,-3,-14,-8,20,-6,-13,-4,-5])]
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
theorem conclusion : AffineWireTree.Solves t1782 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1782

namespace W113Vega13.C04.N1783
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1783
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1783.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x69396,0x1000100111200,[.raw 2 0x1fdf57f 31 0x12c020f3750361e3250305f2e01a02d072b14200c1f341b1a191a0e02b119]⟩,⟨2,41068,0x1000100211100,[.raw 2 0x1fdfd5f 33 0x12c021934323001fa2e048d2d0a2b092a0b2903f42332220a1f501c501905ee19]⟩,⟨2,0x1e79b,0x1101210000,[.raw 2 0x3f5ddff 10 0x1340201330223020006]⟩,⟨2,72142,0x1001001210011,[.raw 2 0x1f7ddf5 31 0x5322d30142d142c012b02210a1d0c19021602120a103717012e012d012c06]⟩,⟨2,0x29cb2,0x1110010201111,[.raw 2 0x15f7f55 10 0x1330223020006013402]⟩,⟨2,21793,0x110112001110,[.raw 2 0x35d7f57 27 0x19341e331932192d012b0220161f021e0218080f020d3c17013002]⟩,⟨2,8257,0x110112001111,[.raw 2 0x35d7f55 25 0x12a0329012703261e2101921f1e1a0a160a1202d413013202]⟩,⟨2,86235,0x2110110001110,[.raw 2 0x35d7f57 6 0x13302013002]⟩,⟨2,43493,0x110112000110,[.raw 2 0x35d7fd7 33 0x1963401963301963201962e072b0129012601821f3c0d02c5130130012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1783.length) := [(510,0,0),(582,0,1),(2059,0,2),(1281,0,3),(451,0,4),(1206,0,5),(1701,0,6),(1819,0,7),(1119,0,8),(1196,0,9),(974,0,10),(353,0,11),(732,0,12),(0x4a379,0,22),(0x2e5324,0,34),(0x4b63f7,0,36),(0x23bdb1,0,45),(0x1913eb,0,49),(0x4337ec,0,50),(129,1,1),(2107,1,2),(723,1,3),(164,1,4),(1160,1,5),(1942,1,6),(1553,1,7),(1527,1,8),(1869,1,9),(1182,1,10),(1354,1,11),(792,1,12),(225,2,2),(690,2,3),(1183,2,4),(1705,2,5),(953,2,6),(1204,2,7),(1172,2,8),(964,2,9),(1229,2,10),(865,2,11),(1803,2,12),(720,3,3),(1455,3,4),(1275,3,5),(1275,3,6),(1288,3,7),(1254,3,8),(1272,3,9),(1295,3,10),(1277,3,11),(1271,3,12),(0x294e3c,3,44),(0x759dbe,3,50),(0x3e7b57,3,53),(0x64c58b,3,58),(500,4,4),(1271,4,5),(1575,4,6),(1935,4,7),(1421,4,8),(1479,4,9),(1406,4,10),(750,4,11),(636,4,12),(421,5,5),(1202,5,6),(449,5,7),(1066,5,8),(1156,5,9),(1044,5,10),(1978,5,11),(1297,5,12),(377,6,6),(767,6,7),(1000,6,8),(808,6,9),(1054,6,10),(1254,6,11),(1473,6,12),(692,7,7),(1014,7,8),(1250,7,9),(835,7,10),(1021,7,11),(1929,7,12),(0x148866,7,36),(20184,7,43),(0xd4fcd,7,49),(0x4c47ed,7,50),(0x6cb06,7,58),(532,8,8),(1034,8,9),(1149,8,10),(1207,8,11),(1197,8,12),(404,9,9),(1257,9,10),(775,9,11),(1243,9,12),(576,10,10),(1590,10,11),(1060,10,12),(485,11,11),(250,11,12),(255,12,12),(0x2cde56,12,45),(25133,14,43),(0xe8acc,14,45),(10946,16,43),(7194,18,43),(0xc0e11,18,45),(0x7922c,18,46),(0x5b137,18,56),(0x79da0,22,54),(697,23,43),(0x192f9,23,45),(0x2754b,29,44),(0x20fcd7,31,34),(0x2499ac,31,36),(28806,31,43),(0x11d56d,31,45),(0x641f5,31,49),(0x883b0,31,50),(46282,31,51),(0x4d3e6,31,58),(0x29ae7,32,44),(0x19601,33,44),(0x4113e,33,45),(0x89d019,34,35),(0x451fc,34,46),(0x153e9e,34,54),(5664,35,43),(0x5e3bee,35,51),(0xc6f3a,35,58),(0x5d815e,36,44),(0x1067b1,36,45),(0x227761,36,48),(0x183c6c,36,53),(0x30bb16,36,54),(0x207564,36,58),(29166,37,43),(1717,42,43),(19648,43,48),(6546,43,49),(16641,43,50),(0x128aa9,44,45),(0x1138d4,44,50),(12555,44,52),(0x19a4b8,44,53),(0x88c8a,44,56),(0xc5bbb,45,54),(0x1487ec,46,51),(0x17ff22,46,58),(45455,48,49),(0x371170,48,50),(0x8d3d0,49,53),(0x264b0,50,54),(0x925cc,50,56),(61260,50,58),(0x91ad0,51,54),(0x77ce8,51,56),(0x6bdde,53,58),(30454,54,58),(0x2c115,56,57),(0x27798,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(64,![4,-29,26,0,-40,12,25,-25,10,11,-15,23,-14]),(207,![1,13,-9,0,18,-3,-8,-40,-4,-5,8,40,8]),(2258,![40,2,7,0,2,-3,1,-1,-7,-2,-16,-5,21]),(1195,![14,40,-39,0,22,9,-22,11,-5,-21,10,-28,15]),(1334,![19,7,5,0,24,-32,-4,-29,-9,-3,0,38,40]),(380,![6,14,-12,0,18,-15,-13,37,-1,1,-1,-40,14]),(1925,![40,19,-7,0,21,-6,-16,-21,-5,0,-15,20,25])]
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
theorem conclusion : AffineWireTree.Solves t1783 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1783

namespace W113Vega13.C04.N1784
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1784
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1784.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x332253cf0a389dcee5a2,0x110112001110,[.raw 2 0x35d7f57 23 0x53905340533052d052c041f021e0218020d0f13013002]⟩,⟨2,0x98b59f3efe273d59d492,0x2110110001110,[.raw 2 0x35d7f57 6 0x13302013002]⟩,⟨2,0x6733c52dce0e8911321e,0x1110210001110,[.raw 2 0x15f7f57 8 0x133020134020004]⟩,⟨2,0x2df6da85f36cb537cf0e,0x110110201110,[.raw 2 0x35d7f57 25 0x1434192d012b3c220a1f041e021d02180a100a0f3c15013002]⟩,⟨2,0x6f25daba67be50478fe2,0x110102000110,[.raw 2 0x35dffd7 21 0x19391937012b01273224320b0130012d012c020708]⟩,⟨2,0x67a5d2cd7c1feaf691d4,0x110102001110,[.raw 2 0x35dff57 12 0x13901330128060130020704]⟩,⟨2,0xc6bb5fc3346635ea1e86,0x110012000111,[.raw 2 0x35f7fd5 10 0x1390207020006012f02]⟩,⟨2,0x5d4d2445ec395c9f761c,0x110012001111,[.raw 2 0x35f7f55 35 0x139012d012c020702000a1934193364321931012b012a3224141d0a180a170a127d17]⟩,⟨2,0x117f77ea42ccc02ad6d84,0x1000100111200,[.raw 2 0x1fdf57f 34 0x12c02323901963601af3001962e02932d0b2b01261e200a1f6e1b32191e0e04a619]⟩,⟨2,0x77d7d243411b9b2bf112,0x110110200110,[.raw 2 0x35d7fd7 36 0x2de2e7d2d112b0c29642402ac220a1f3c1e1e1d1e181e101e0f058a190130012d012c06]⟩,⟨2,0x246534b8789dbb46d910,0x110001000210,[.raw 2 0x35fdff7 33 0x139023236322e322c032a14210a1f141d281a421828170a160a1201b40002891b]⟩,⟨2,0x67ab85141279dc48e562,0x110001000211,[.raw 2 0x35fdff5 26 0x139020004012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x1529e9d45f161ca5a7b1e,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x12c0219397d2e01fa2d042b052a042901c8233222321c3c1902f715]⟩,⟨2,0x9f6216f1b34dc54e3de4,0x1000102110100,[.raw 2 0x1fdf5df 13 0x1930012b012632241909012d02]⟩,⟨2,0x2aa2625af09fc1b64,0x1001110110200,[.raw 2 0x1f575ff 33 0x193719302d2e142c032b012a012930180a17020f120d78170139012d012c020008]⟩,⟨2,0x96e5a5392e68e80fabec,0x1102110000,[.raw 2 0x3f5f5ff 16 0x134020139012d012c020c020702000c]⟩,⟨2,0xfd577f61804d0e7bb4e,0x1101210001,[.raw 2 0x3f5ddfd 10 0x1340200040133022304]⟩,⟨2,0x3e3a6ff9f06f4920f266,0x1010110201100,[.raw 2 0x1dd7f5f 18 0x13102013901350130012d0128022402220e]⟩,⟨2,0x854c4fc9655f27f6fa28,0x101001010211,[.raw 2 0x377ddf5 12 0x13901350128020008013102]⟩,⟨2,0x2f72187c7dc337256aa8,0x101001210011,[.raw 2 0x377ddf5 18 0x13901350130012d0128022402220e013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1784.length) := [(0x6a7f3ae3aba138e1dcb8,0,42),(0x1cf852b0210ad380f860,3,15),(0x1f8765c9060b4dfb82a2,3,38),(0x17939599bd0f22de61e70,13,13),(0x6f6fd357931cee5b96768,13,36),(0x10c830f5e8b3833c8d0a,13,43),(0x297011996406a639bf66a,13,45),(0x5125c423e19b594bb0c4a,13,50),(0x47f9e9359ae409b86a8a,14,43),(0x601f2e5d37183e7fa90c,14,45),(0x2bcd445b6bfc807648dd0,15,34),(0x544dd9eacdf665631db5c,15,36),(0x380c3ca7b0fff640b2f6a,15,45),(0x779ce4d436d8c5b3ab1fc,17,34),(0x24206ba6ce31ff7a47a9c,17,57),(0x12d0df696c5f3bc990874,18,18),(0x2acc16981f4608136820,18,43),(0x103d9733ce21dcbf74ba4,18,44),(0x74155b4ba14a2f9c2868,18,53),(0x5204085aeff7587cb7fc8,18,55),(0x7be261d89234c8c12744,18,57),(0x23f57a3d0aaa072f2a362,19,57),(0x203686e0a7a1143c37fda,20,45),(0x876dbbcd2bd3037a30c0,22,24),(0xfe7f745dda4ed2c162f8,22,46),(0x140599974692f05baec44,22,53),(0x941f7fa7ae9d174982fa,23,57),(0x2561bf0222f079078cf9c,24,49),(0x20666ec2318cc7f5903de,24,52),(0x3119684ec4ae8412134ba,24,57),(0x425f54e55b8b02a92bcdc,26,34),(0xf6d0d7b57045bead9c8c,26,36),(0x2d6b2db9ce511025be1c,26,51),(0x4b0bd5b058d759ed76a12,27,45),(0x143449a7e569a4bf2631c,29,31),(0x359834e61943bb7d7d18,29,32),(0x2888077130f0e4bd483c2,29,40),(0x1242ab26cdd890500e98,29,43),(0x3442a218c2dc9a599321e,29,46),(0x24d257879d2a5b2b8ab14,29,53),(0x1dc9d9629b856d803b6,29,54),(0x3264ee4a5aec96705f410,29,56),(0x12b86f335f84909f44df0,31,46),(0x1e75f5ba53a7e0c06d930,32,36),(0x793f5dee35380f588622,32,44),(0x275d2f26dcbc522970c62,32,51),(0x32d8ce72e6f4361d345f0,33,34),(0x22b098ed490cdf0212062,33,45),(0x246901428de384f63b5fc,33,57),(0x7f34fa4bae16bf9e575e,34,38),(0x13e96686c05d7fbf102c4,34,41),(0xb3098dcb5f3fec7f840,34,42),(0xca071bae8c53584042b8,34,43),(0xb00413e2cc89f57fd324,36,43),(0x379c89ef2569d0852bf2,38,44),(0x429744cfdf4873ea8b69,39,57),(0x2f08fc95749f73e38e,41,43),(0x4b5978de12a6d547f8e9,42,57),(0x8b15a3fd73be43d4f352,43,46),(0x189ae391cfcc33b9256a,43,50),(0x3228767fd0427297da17,43,51),(0x19516559fb87408631ab,43,53),(0xf29e15769890a26a714,43,57),(0x4620763da37ad8be33e17,44,53),(0x207e3ecb642ae872261dc,45,54),(0xa1d20305460bd1ced8289,46,49),(0x125dfe1babc72dad1e659,46,51),(0x659f6976abe197932f1f5,46,55),(0xbc178d90b79a1bb02d063,51,54),(0x142725744c5d6a27ab1d4,51,56),(0x462159bc1c719b090fbb8,51,57),(0x371450b7d4d9c0ae800d1,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t1784 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1784

namespace W113Vega13.C04.N1785
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1785
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1785.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x654f575d7e047c834c4,0x1002100110100,[.raw 2 0x1fdf5df 36 0x2933802de37193502c53202932e058a2c0d2b032a3222781d018c18781605bc19012d02]⟩,⟨2,0xb0a323a0c87fd145f6a,0x1000100111200,[.raw 2 0x1fdf57f 31 0x12c0250361e345f305f2e01a02d072b14200c1f2e1b1419200e060d02b119]⟩,⟨2,0x5e304410cf97f6d30cde,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020138020a04]⟩,⟨2,0x17feb0fce1117d9f842,0x1000200111100,[.raw 2 0x1fff55f 29 0x12c02143805340a310f2e0a2d061f0e1d021902180217021602142819]⟩,⟨2,0x7ea96237bd2e0f29e48,0x1000100211100,[.raw 2 0x1fdfd5f 33 0x12c021934323001fa2e048d2d0a2b092a0b2903f42332220a1f501c501905ee19]⟩,⟨2,0x25c3faffc410960df76,0x1001010200110,[.raw 2 0x1f77fd7 35 0xf3805340a320a31052e052d012b142204180216020d19170137012d012c022402230a]⟩,⟨2,0x257fa53a9634409ca948,0x1002010100110,[.raw 2 0x1ff77d7 31 0xf3805340a320a31052e052d012b142204180216020d19170137012d012c06]⟩,⟨2,0x315ca6686a86178769c4,0x1001010201110,[.raw 2 0x1f77f57 43 0x2f73802f73202933105ee2d02f72c202b02276423058a2201be1814172816281007841b01370224022306]⟩,⟨2,0xfe23a8ae01de35dd192,0x1101210000,[.raw 2 0x3f5ddff 10 0x1340201330223020006]⟩,⟨2,0x8973a2ae030d2209f94,0x110110201110,[.raw 2 0x35d7f57 25 0x1434192d012b3c220a1f041e021d02180a100a0f3c15013002]⟩,⟨2,0x109c7d543064b6b642c4,0x112101010001,[.raw 2 0x35dddfd 39 0x1370202f73802f73202933105ee2d02f72c202b02276423058a2201be1814172816281007841b]⟩,⟨2,0x13d27bf94dde35c6ccfa,0x110112000111,[.raw 2 0x35d7fd5 38 0x2933702933002f72e212b0b2a072901c82403b81f6e17460f01960d09b0170132012d012c06]⟩,⟨2,0x17f9bb81d38ab99107a6,0x1001001210011,[.raw 2 0x1f7ddf5 31 0x5322d30142d142c012b02210a1d0c19021602120a103717012e012d012c06]⟩,⟨2,0x7d4e708d280ff4c851e,0x111201010001,[.raw 2 0x357ddfd 29 0x137020f38053405320f31192d142c012b282414220219041802101e19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1785.length) := [(0x38c976c84087db652e,3,42),(0x1066355cda59ce6f0418,13,13),(0x3a5f48e352b17d86eee8,13,45),(0x102b9e09e694fa467c2,13,50),(0x255eb3c47be02dc9284c,13,56),(0xc0dc8bc312d0f55d058c,14,35),(0x20d913ca2b1a2c6b1158,14,50),(0xfa06d8c4d05f0ad7e50,14,56),(0x2267acca46bf971e28c,15,49),(0x1ce14ed44059131fdfd8,15,50),(0xcf7d66033984b0744bc,16,44),(0x524be2fc708b5e3dce58,16,54),(0x3b54f6fdbd81baf3787e,18,46),(0x889201115d5c1912b4c,19,44),(0x89dd6d7a4aafff2d9e,20,43),(0xcc76ba02098cdb33628,22,25),(0x3976dc5809e59aa81114,22,31),(0x95bf807d5b3b7b065ecc,22,35),(0x24c744c1183bc8512008,22,50),(0x566f44af071e3d666c3e,22,54),(0x33152a238b4e40fa460,22,56),(0x83ff6eb711a432f0e24,24,24),(0x232f65e0d11c95443984,24,25),(0x4ddd1a6745bf5e7bbbb8,24,34),(0xb3a58231149e93c36a9c,24,36),(0x25090c426038f72ecf2,24,43),(0xe54d6a0fe9a46f34f12,24,52),(0x31f01d954f59826fae00,25,45),(0x140de6f1df8b917e14544,26,36),(0x7222c5f0e8a75562d050,26,50),(0x18880f168e007566a9f8,26,56),(0x11a213fa59ee80be99e,27,45),(0x5c29b3c72d8e883d15e,28,44),(0x110860754658f4b99f6,28,46),(0x1fb32d08b4a01684f80,29,29),(0x365c03fc98f4dc45300,29,43),(0x247026191a6b9309aff0,31,31),(0x62a02c99c21feaed9f82,31,46),(0x7753b329ab933ab3dec4,31,48),(0x6fb0d6bbd074a618940,31,49),(0x19bce7c84e47f6785510,31,56),(0xa8be1bc382cbaa79f614,32,44),(0x4c70ba9f4c4db21fc6f2,32,55),(0x4b0b347ad8d2700bd2c4,32,56),(0xc3aa0c468fa66535cfbc,33,36),(0x3869899e114646904a36,33,56),(0x6f3d6c8f46989f5edb8,34,43),(0x1765db7ac65f52bcde082,34,54),(0x38c73c5c699e7d695b68,35,55),(0xf1f5ce6cbdbc4dcc1fce,35,56),(0x289df3f5fe7f4acceb56,36,38),(0x3da9aebeb5ea194fee4,36,43),(0x4f5dbcf0d202837e952a,36,54),(0x15d8a0a9ee5db4a40e6e,38,45),(0x32bd969a2ff872acbaa,38,49),(0x418f165893e23dc585d,38,50),(0x405469f1f39d3fff972,39,44),(0x47f56505934604198c2,39,46),(0x2a0baa2a17b33eabb27,41,45),(0x5f6a730421890fc6b60,42,44),(0x61ab4a303a7af503df9,42,48),(0xa67c04654e7cb6ed07c,42,50),(0x15f421d8e1f79b23901,43,43),(0xfebe2be99b9483b24e5,43,45),(0xb628db3a396a355c4bd,43,46),(0x26768158fe68d07ee37b,43,49),(0x66212525c96d3c3651b,43,51),(0x7228d16b626e3171a50,43,52),(0x283d51c72c248791c43a,43,56),(0xd006612c4dda675cf92e,46,46),(0xc62746e1366c161db897,46,49),(0x855dbe92663dabdf00e7,46,55),(0x6bfcf40f6f57ec7b3bb,48,48),(0x3fafa3d69659d88e3834,48,56),(0x7fb4e958dc43a271af0,49,49),(0x39e47470bc42c53e4749,49,54),(0x46205c0ec7d5b46af48c,52,52),(0xdd0cc7d7d3cd6f3b6d44,54,56)]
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
theorem conclusion : AffineWireTree.Solves t1785 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1785

namespace W113Vega13.C04.N1786
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1786
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1786.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x10ee73c8d44416b64,0x1000100111200,[.raw 2 0x1fdf57f 31 0x12c0250361e325f305f2e01a02d072b14200c1f3a1b1419140e060d02b119]⟩,⟨2,0xc966a8102b307ec,0x1110010201110,[.raw 2 0x15f7f57 10 0x1330223040134020004]⟩,⟨2,0xac4582cc266afe44,0x1000010101120,[.raw 2 0x1ff775f 24 0x137020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x122efdc3315c8f50,0x1000010201110,[.raw 2 0x1ff7f57 33 0x13702323601eb3001b92e062a082914213c205e1d019a1c141b281a1418059e19]⟩,⟨2,0x11266691f3c90720,0x1010010201110,[.raw 2 0x1df7f57 12 0x137020a040134020b020006]⟩,⟨2,0x4a266bbe34c86e2c,0x1000100211100,[.raw 2 0x1fdfd5f 29 0x12c021937323001af2e02c52d072b052a072901fa233c1c321903c215]⟩,⟨2,0x1107ec87f5cda5cc,0x2110110001110,[.raw 2 0x35d7f57 6 0x13302013002]⟩,⟨2,0x31d20839e3aec394,0x1110210001110,[.raw 2 0x15f7f57 8 0x133020134020004]⟩,⟨2,0x47df582ca43e8af4,0x1110210001111,[.raw 2 0x15f7f55 8 0x133020004013402]⟩,⟨2,0x17a194420f5489a4,0x111101210001,[.raw 2 0x355ddfd 33 0x323601eb3001b92e062a082914213c205e1d019a1c141b281a1418059e19013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1786.length) := [(0x10f735419445622c0,0,14),(0x4c367b3d5d335390,3,23),(0x605ff86aa7a9458e8,7,49),(0x6925f760369aeaa8,11,18),(0x3614b8e36fe0a7f0,13,13),(0x41838e598de11b50,13,34),(0x5421af2681bb937c8,13,36),(0x68dc3a82e9517bd8,13,51),(0xb70a4c85f21d7974,13,54),(0x218de4ffb6cb09c98,13,55),(0x1cab7f349e0a6dd4,14,43),(0x3a7d2aa259bb39a78,14,45),(0x1e6b186af89946408,14,48),(0x12c729e68220a8d18,15,36),(0x1e06d65eac41a9a78,15,44),(0x2344b55db779dba3c,15,45),(0x3e324a3b996d8b7c,15,50),(0x9ba981ccbc171f10,15,55),(0xfe766131e5649cc0,16,50),(0xff57e164ed2042d0,16,55),(0x12593e617e8558058,18,31),(0x1753c329ce3f827c,18,43),(0xddc4c15a5b1e8894,18,44),(0x277e0f407edd19860,18,45),(0x348c723dcbc8a6202,18,46),(0x17e4e3056a0b58ae8,18,48),(0x134193e44dfbe53ec,18,50),(0x14e257ed3fda99b78,18,54),(0x134679edd62f937d0,18,55),(0x538f64b97cdeee14,22,46),(0x7c47e6ee265ecd28,22,48),(0x212d0529a79fae4c,22,49),(0x5a02ce2a5d2e1618,22,50),(0x1f1c47bc7345e33d0,22,55),(0x1e789f391f3c2fb8c,23,44),(0x31152352c795d610,23,54),(0x41f2be260518a80,24,24),(0x914da8a7fe6e120,24,29),(0x743637b0595457c,24,43),(0x1e7b7a51daada1a5c,24,45),(0x5536c9c6ce6a1504,24,52),(0xad0b6947d54fbbd8,25,49),(0x7ad96d02f4d5b3e0,26,36),(0x5fbf5a2c6c4bbfc,27,43),(0x9536aafdc6813158,29,36),(0xd0b5c3668f3dc47c,29,46),(0x8eaa5d863a91a4cc,29,54),(0x84748bda97a2bec,31,43),(0xb2633d01615cb9ac,31,45),(0x38972e7115e593944,31,49),(0xaad19850e919fca4,33,51),(0xdb5a10207501abcc,33,55),(0xc2aaa884b7e435a48,34,36),(0x843bbb1e46463877c,34,54),(0xc9f5455b4b420184,34,55),(0x13e9be09a385df28,36,43),(0x12ecc81c4f526dbe8,36,54),(0xe6a5de39f5a7cfc,39,46),(0xcd49750a2e4fe42,39,50),(0x39d5bd93c0da0fd,42,46),(0x4a7c91530a826df9,43,46),(0x274e01be9ee4100a,43,49),(0x44077bea6ea19724,43,51),(0x370d75d5f662b5b42,44,44),(0x4afde31de1e99259e,44,50),(0x41419f0fd6173cb8,44,54),(0x1544911f7d7fdb040,44,55),(0x843c20710566703b,45,46),(0x4d5b9af038b512c42,45,49),(0xee4f1d2234d17200,46,46),(0x766f82fa6e9ebf61f,46,49),(0x14a444df04a1ed8d2,48,51),(0x312b0b27c57a5f734,48,54),(0x1d9242b4dc0e2503a,48,55),(0x2761576f93437229c,49,50),(0x157e584df11fa24fa,49,52),(0x49d3013bfd6e17df2,49,54),(0x152d93c963eaa1e4e,50,50),(0x44af03ab862e120,50,51),(0x2520b0ad06b37b658,50,54),(0x554da8d9df1fe8aac,51,54),(0x36ac46925a98a4368,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 88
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
theorem conclusion : AffineWireTree.Solves t1786 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1786

namespace W113Vega13.C04.N1789
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1789
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1789.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xb9f428394e8af30639296,0x1000200111100,[.raw 2 0x1fff55f 29 0x12c0202f7351933192e02c52d012b0b2901961d641b0a0e0a0d04d815]⟩,⟨2,0x835ede40a476ba83e46272,0x1000100211100,[.raw 2 0x1fdfd5f 32 0x12c02019b3301962e03c72d062b092a0f2903c2230a221e1e1c1c1c1a05a817]⟩,⟨2,0x4be7163d76cee0db67f8d0,0x1000120110100,[.raw 2 0x1fdf5df 25 0x143514330530142e0f2c012b32240a18020f100d2d15012d02]⟩,⟨2,0x1e66e96518f16bf27fa72a4,0x1000210101100,[.raw 2 0x1ff775f 24 0x135020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x124fec2ebdd5664e8b814f2,0x1000120101100,[.raw 2 0x1fdf75f 28 0x135021e346433192e5f2d042b141f1c1d08190818260f320d01aa17]⟩,⟨2,0x628c80434be48fe9ce06d8,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13502482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117]⟩,⟨2,0x46912a236fefb182801b38,0x110210100100,[.raw 2 0x35f77df 21 0x12e0228351430012b121d0217080d0a0c5a031911]⟩,⟨2,0x255c0246701aaa6aa3bd3f,0x1001010200110,[.raw 2 0x1f77fd7 44 0x5a33503c2347d3303f4327d2e02f72d2b2b032907e822461d01e60e460d07b61901330224020b020a02030a]⟩,⟨2,0xd3f2ee4a9e5756b05deca4,0x102110100,[.raw 2 0x3fdf5df 15 0x1933012b012632241909012d020c04]⟩,⟨2,0x75cd0dcfe7e8097e471df,0x1011010200110,[.raw 2 0x1d77fd7 30 0x1963201962e072b0129012646163c143c0d02c51101330224020b020308]⟩,⟨2,0x22d76cc4a7310b364e2f6a,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013502]⟩,⟨2,0xe464c45e2dd2a8f148100,0x111021001011,[.raw 2 0x357df75 25 0x12d02143514330530142e0f2c012b32240a18020f100d2d15]⟩,⟨2,0x2742128047b33b629b2b04,0x1001201011011,[.raw 2 0x1f7dd75 21 0x28351430012b121d0217080d0a0c5a031911012e02]⟩,⟨2,0x1e19aec3c4b1e8b35bc112,0x11011200011,[.raw 2 0x3d75ff5 17 0x19331931192d012b0129190b012c020b04]⟩,⟨2,0x5c5db66e377d528634933a,0x1201011011,[.raw 2 0x3f7dd75 21 0x28351433012b121d0217080d5a03190f012e020c04]⟩,⟨2,0x5572c27703476b3825419a,0x101201010011,[.raw 2 0x377ddf5 25 0x233505341433012b021f101d0212080d280b1e031915013102]⟩,⟨2,0x178dff1c126637e9d05e9e,0x111011001021,[.raw 2 0x3575f7d 11 0x12d02192c012b01291907]⟩,⟨2,0x1b46d9561ad0cf3136e6f1,0x1010200111,[.raw 2 0x3f77fd5 35 0x2d3523330a2e1e2d022b3222081d0618040e080d1e00281701320224020b020a02030a]⟩,⟨2,0x1c609729868e1aa9dc7b55,0x11010200111,[.raw 2 0x3d77fd5 35 0xf343233372e052d022b0a1f0e1d041904182216020f080d551901320224020b020308]⟩,⟨2,0x17b63ee0044d6e46bceeac,0x11010201111,[.raw 2 0x3d77f55 31 0x19341933192e192d012b08210220021f021d021a1616371701320224020b06]⟩,⟨2,0xe62c54ef1ce760c960acfe,0x1001021010011,[.raw 2 0x1f7ddf5 21 0x28351433012b081d0217120d2803190f012e020304]⟩,⟨2,0xc6d25d885ddcba20dd7ae,0x1001021011011,[.raw 2 0x1f7dd75 19 0x28351433012b081d0217120d5a03190f012e02]⟩,⟨2,0x2f73e53feb6dac973a8468,0x101210100,[.raw 2 0x3fddddf 17 0x1933012b012632241909012d0222020c06]⟩,⟨2,0x259254d681bd9cbb31d646,0x1002111001,[.raw 2 0x3f7f57d 27 0x13302030419351932012b012632240a1f0a1d0a100a0e0a0d3215]⟩,⟨2,0x38dddf5b382a24607ad338,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013002]⟩,⟨2,0x231f4e6590b8a82cec1bc0,0x100101211001,[.raw 2 0x37ddd7d 30 0x1330224020b02030801963201962e072b0129012646163c143c0d02c511]⟩,⟨2,0x9f92489ab5ca7876203f4e,0x102111001,[.raw 2 0x3fdf57d 27 0x133022402030619351932192d022b02260a1d0a10140e0a0d4b13]⟩,⟨2,0x293f5e7197fb41d0f0da74,0x1110110020110,[.raw 2 0x15d7fd7 32 0x48d35162b0229142101d21d14180a1001dc0f0a0e01dc0d04bf150133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1789.length) := [(0xb8eddb86265b4d62f54468,3,41),(0xa7485887d24d3feaf2543a,3,42),(0x9603849399be25b069668c,13,13),(0x25d99a1f4b0729a9862ad14,13,14),(0x1c8c988bc5ba551e290200,13,18),(0x834e8eece093be76a45fa,13,39),(0x2202b6ead79dfe03497d2ea,13,50),(0x3e3469952cd13cf8e473e4,14,33),(0x2fe26167e39fee7ae8cfe8,15,15),(0x13c1d2bb8e180c245c58818,15,16),(0x408e76179f71c4c08e7fe,17,43),(0x5d0574040eb20641845732,17,50),(0xf959481fbd8934d18b7164,18,18),(0x150784a1f26aec8c857a0a,18,43),(0x3a462485d7771e30ef6a6,19,43),(0x1159c5595663a1de01ac944,19,51),(0x1bab87928ce8178f79500c,21,31),(0x463e9ccb21715059d83780,22,23),(0x73ea186af024aa125b24dc,22,25),(0x2fc20619bd031575babac4,22,26),(0x2b2c46926b1a60eac6416be,23,51),(0xc25ff7adfde7b83853cc3c,24,28),(0x3fa2291b773f9c7503c55c,24,30),(0x1ad3dad7599250ea0898ba,24,40),(0x5b922dfe2ef582bde247c,24,43),(0x3fd6a4ef07cbdf924fb97a,24,51),(0x40b9d1a4baa4420ad017b0,26,26),(0xbc670b1912728f7e86e04,26,50),(0x24f33005a776d1d06c4450,27,31),(0x41a7b7a885d77b98ac44e0,27,32),(0x5f381e731cbfa0263b9414,27,51),(0x8d1615eff0f48e3fca46d8,28,28),(0x2ad56053a71d33dff93dc68,28,29),(0xc0e9621e721bb18ab48fa8,29,29),(0x2b5ed007c7653957656f0c,29,39),(0x17e45bf11e40195424f6c0,29,42),(0x37edaec44772e0701f2dd8,29,43),(0x211ee3446b5777c9604c4c,31,31),(0x4fe2a68de27a28c20d396,31,38),(0x532dd5638c8d76b365e6ec,32,33),(0x377f9550c5b36360d861d66,33,51),(0x38c9a7ddb720bf980ede24,36,38),(0x4c02ba99894f21a047ead1,38,44),(0xbe0651f344df2a90ebb02,38,49),(0x1b29eda4b7aee328398525,38,50),(0x72311719d6fa4df73408a6,38,51),(0x8d506c7120bc7427cde8dd,38,53),(0x4073f350beaf587b7146ea,39,45),(0xdb0e64b2e86088617202c,39,52),(0x2bd57e0d4cd8f3d2cf0ae4,39,53),(0x6e03b67cff02c5dbfedc27,40,43),(0x12dbe839f03bfccb2e03ce,41,44),(0x1db098b892dc4873738ee5,41,50),(0xbe88023dd1c404fbb71bfb,41,51),(0x3d102b5a23a2db35f9cded,41,53),(0xbbaccf65d6e79b651f124,42,43),(0x1b4d6d9572a91334ecca06,42,44),(0x6c8a9accfbbc9fd1fca1c4,42,46),(0x1bd837722a86446a12e515,42,49),(0x3533c077314ef6d9320b77,42,51),(0x2c0567ae1c84acc774e07b,42,53),(0x24207efe9281e7deed5df,43,43),(0x48aa19d345bbc5b1a72a1c,43,47),(0xde113a017f86d71008caf,43,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t1789 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1789

namespace W113Vega13.C04.N1790
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1790
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1790.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x26b5f,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c0219351933192e192d012b01260a1f0a1b0a1a140e6415]⟩,⟨2,0x194af,0x1000100121100,[.raw 2 0x1fdf75f 28 0x12c021e346433192e5f2d042b141f1c1d08190818260f320d01aa17]⟩,⟨2,0x26f8d,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013502]⟩,⟨2,39826,0x111011000211,[.raw 2 0x3575ff5 25 0x19351933192e192d012b01260a1f0a1b0a1a140e6415012c02]⟩,⟨2,0x1898f,0x121001010011,[.raw 2 0x377ddf5 6 0x13502013102]⟩,⟨2,29412,0x111001020011,[.raw 2 0x357dff5 8 0x13502012c020704]⟩,⟨2,63794,0x111011020011,[.raw 2 0x3575ff5 28 0x1e346433192e5f2d042b141f1c1d08190818260f320d01aa17012c02]⟩,⟨2,4189,0x1010110201100,[.raw 2 0x1dd7f5f 32 0x131020a3505342d330a32282d032b1e2446220a200a1d16190c1201960b691b]⟩,⟨2,8056,0x1111010200110,[.raw 2 0x1577fd7 33 0x19351932192e012b012732220a180a160a100a0e0a0d320b4b1901330224020306]⟩,⟨2,12777,0x1111010201110,[.raw 2 0x1577f57 25 0x19351932192d012b01260a1814161410640b4b130133022404]⟩,⟨2,42634,0x1011010201110,[.raw 2 0x1d77f57 34 0x2933202932d0b2b01260a200a1a781678140a10640f0a0d04d81701330224020b06]⟩,⟨2,0x2023a,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013002]⟩,⟨2,41138,0x1001002110001,[.raw 2 0x1f7f5fd 13 0x13002192d012b012632241909]⟩,⟨2,7046,0x1001001210001,[.raw 2 0x1f7ddfd 30 0x130022834142e282d032b78220220101f161e081d061c10100e0f019b19]⟩,⟨2,96949,0x100101210001,[.raw 2 0x37dddfd 34 0x1330224020b0602933202932d0b2b01260a200a1a781678140a10640f0a0d04d817]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1790.length) := [(7090,0,0),(12583,0,1),(13258,0,2),(13555,0,3),(13661,0,4),(12461,0,5),(12495,0,6),(12661,0,7),(12669,0,8),(12011,0,9),(13121,0,10),(13046,0,11),(13008,0,12),(62157,0,36),(0xee4da,0,44),(0x160f7e,0,45),(0xf28e4,0,46),(0xb05ba,0,50),(6278,1,1),(12484,1,2),(13029,1,3),(13008,1,4),(12881,1,5),(12636,1,6),(13163,1,7),(12553,1,8),(12567,1,9),(12994,1,10),(12771,1,11),(12808,1,12),(6260,2,2),(14114,2,3),(14129,2,4),(12330,2,5),(12561,2,6),(12501,2,7),(12582,2,8),(12438,2,9),(12686,2,10),(12699,2,11),(12631,2,12),(5849,3,3),(11982,3,4),(12763,3,5),(12359,3,6),(13325,3,7),(12919,3,8),(12015,3,9),(13813,3,10),(12442,3,11),(12255,3,12),(6132,4,4),(12641,4,5),(12351,4,6),(13174,4,7),(13023,4,8),(12067,4,9),(13706,4,10),(12373,4,11),(12211,4,12),(6651,5,5),(13159,5,6),(12922,5,7),(12504,5,8),(13121,5,9),(12395,5,10),(13408,5,11),(13666,5,12),(6560,6,6),(13067,6,7),(13184,6,8),(13305,6,9),(12954,6,10),(12831,6,11),(12860,6,12),(6252,7,7),(12437,7,8),(13025,7,9),(12169,7,10),(13378,7,11),(13540,7,12),(0x11f0fb,7,34),(0x26e96,7,49),(6998,8,8),(13902,8,9),(12933,8,10),(12184,8,11),(11870,8,12),(6995,9,9),(13089,9,10),(12282,9,11),(12182,9,12),(30400,9,43),(6214,10,10),(12983,10,11),(12822,10,12),(6821,11,11),(13855,11,12),(0x81b9a,11,18),(0x1114a9,11,29),(0x516c4,11,36),(0x632a1d,11,44),(0x24c3b,11,51),(7139,12,12),(0xa2fa1,12,34),(0x10466f,12,44),(0x10290f,12,50),(0x8778b,12,51),(0x69a91,13,45),(0x77131,14,34),(0x1da2bc,14,36),(0x2168d,15,45),(0x79f07,16,44),(0x961cf,16,45),(2369,17,43),(4959,18,18),(54241,18,29),(0x41845,18,46),(64376,18,50),(0xa6a0f,18,51),(10075,20,43),(56743,22,52),(4983,24,43),(13198,27,43),(0xefd26,27,45),(0x15bfe6,29,36),(6978,29,43),(0x59c53,29,44),(0x28439,29,45),(0x1c358,29,46),(0x8301d,29,51),(0x20c211,31,44),(0xf4c44,31,45),(6569,31,46),(67354,34,43),(0x125319,34,49),(0x94459,34,50),(0x11ca91,34,52),(0x108648,35,49),(0x43bb32,36,44),(0x22c1ba,36,45),(0x4cb192,36,46),(0x2c812b,36,51),(0x675c8,36,53),(28263,41,45),(1238,42,43),(56871,43,46),(41550,43,48),(20387,43,50),(2914,43,51),(0xb2769,44,44),(0x193793,44,52),(0xee872,45,46),(0x4b097,45,52),(0x6b2b9,46,46),(0x946c6,46,49),(0x4ad40,46,51),(0x3eb56,49,49),(0xda4bf,49,50),(0x6cd73,49,52),(0x248df,50,52),(0x11faad,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(84292,![3,-1,2,0,-4,2,1,1,-1,0,-1,-1,3]),(1560,![13,5,2,1,-2,13,-7,12,-37,-32,-5,29,40]),(53391,![1,-3,3,-1,-2,0,4,-4,1,0,-1,4,0]),(416,![40,-10,17,19,25,-18,-14,-6,4,-23,16,-7,-14]),(12,![10,-16,11,-40,-32,12,-7,29,8,-14,35,-8,-10])]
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
theorem conclusion : AffineWireTree.Solves t1790 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1790

namespace W113Vega13.C04.N1791
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1791
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1791.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,16702,0x111011000211,[.raw 2 0x3575ff5 33 0x2ac3401963301962e02ac2d062b0b2601aa1b6e1a0a183c0e3c0d06eb17012c02]⟩,⟨2,0x2b681,0x111011020011,[.raw 2 0x3575ff5 27 0x3233052e372d022b041f141d04190418160f160d3c076417012c02]⟩,⟨2,0x36bc9,0x1000100111200,[.raw 2 0x1fdf57f 33 0x12c0202ac3401963301962e02ac2d062b0b2601aa1b6e1a0a183c0e3c0d06eb17]⟩,⟨2,12497,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c0209040134020704]⟩,⟨2,0x3eae8,0x1010110201100,[.raw 2 0x1dd7f5f 31 0x1310241330f32322d042b1e2464220e20141d22190e1201e60b1e03019619]⟩,⟨2,37515,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020704012f02]⟩,⟨2,96392,0x110110201110,[.raw 2 0x35d7f57 31 0x142e5f2d032b502401b4220820061f1c1e0e1d161816100e0f01c819013002]⟩,⟨2,90895,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020134020704]⟩,⟨2,18110,0x110001000211,[.raw 2 0x35fdff5 24 0x13402012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,34011,0x101001210011,[.raw 2 0x377ddf5 31 0x41330f32322d042b1e2464220e20141d22190e1201e60b1e03019619013102]⟩,⟨2,35140,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1791.length) := [(7198,0,0),(13957,0,1),(14005,0,2),(14377,0,3),(14542,0,4),(14237,0,5),(14085,0,6),(14395,0,7),(14232,0,8),(14202,0,9),(14369,0,10),(13895,0,11),(14207,0,12),(0xbb844,0,45),(0x11fda9,0,50),(7545,1,1),(14184,1,2),(14036,1,3),(13937,1,4),(14502,1,5),(14252,1,6),(14676,1,7),(13981,1,8),(13981,1,9),(14086,1,10),(14435,1,11),(14862,1,12),(7580,2,2),(13983,2,3),(12992,2,4),(14468,2,5),(14452,2,6),(14036,2,7),(14635,2,8),(14745,2,9),(14540,2,10),(14255,2,11),(14144,2,12),(7162,3,3),(14498,3,4),(14156,3,5),(14249,3,6),(14241,3,7),(14193,3,8),(14227,3,9),(14250,3,10),(14242,3,11),(14163,3,12),(0x10bea0,3,24),(0x362347,3,29),(0xa62c84,3,36),(0x5db757,3,49),(7681,4,4),(14029,4,5),(14388,4,6),(14644,4,7),(14141,4,8),(13917,4,9),(14375,4,10),(14167,4,11),(14828,4,12),(7351,5,5),(13795,5,6),(14346,5,7),(13890,5,8),(14171,5,9),(13752,5,10),(14287,5,11),(13854,5,12),(7195,6,6),(13800,6,7),(14360,6,8),(14181,6,9),(14168,6,10),(14359,6,11),(14136,6,12),(7328,7,7),(13780,7,8),(13884,7,9),(14100,7,10),(13703,7,11),(14256,7,12),(7235,8,8),(14393,8,9),(14385,8,10),(14177,8,11),(13874,8,12),(7244,9,9),(14263,9,10),(14103,9,11),(13740,9,12),(7359,10,10),(13529,10,11),(13996,10,12),(7633,11,11),(0x2b2d24,11,12),(0x8ed19,11,18),(0x6a378,11,22),(95762,11,29),(0x39ad21,11,34),(0x9f220,11,36),(0x38cc5,11,43),(0x85cbcb,11,44),(0x3334db,11,45),(7208,12,12),(0x192e8,12,13),(0x201712,12,44),(0xd2bf7,12,50),(0x176955,12,51),(0xd69ae,13,34),(0x30245,13,36),(0x59f5f,14,34),(5911,14,43),(0x19bde,15,36),(0xad9d0,15,45),(0x77e1b,16,44),(6981,17,43),(0x1b36b,18,18),(0x2381c,18,29),(19816,18,34),(89165,18,45),(81562,18,50),(0x112fbf,18,51),(0x5c7da,18,52),(5006,19,43),(0x89827,19,45),(13200,20,52),(0x2042a,22,24),(24601,22,43),(0xe3092,22,45),(0x1a21d,24,29),(0x13d2ee,24,34),(0x1e7a1d,24,36),(0x6a835,24,44),(0xb7b45,24,51),(0x3dd9c,24,52),(11930,27,43),(8398,28,43),(85155,29,29),(0x2440bf,29,36),(28531,29,43),(12588,29,44),(0x14786b,29,46),(0x22c19,29,50),(0x6cc65,29,51),(3019,31,43),(0x40f34,32,45),(0x5e4d6,33,45),(0xb4193a,34,36),(0x3f300,34,50),(0x1c9294,34,51),(29459,35,43),(0x5536c,36,50),(0x1f9ffe,36,51),(0x6ebac0,36,52),(72,39,43),(11852,39,44),(1787,42,43),(28585,42,45),(94281,43,51),(0x2ab15c,44,44),(40747,45,46),(0x2578d9,46,49),(0x6849a,46,52),(0x162ac2,49,51),(79821,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(363,![3,38,-35,0,40,0,-11,29,-28,-32,-14,-6,29]),(2445,![11,-5,5,0,7,-13,-5,11,3,1,27,-40,-2]),(56514,![2,-2,3,0,-2,0,-2,1,-1,-4,4,4,4]),(1170,![8,-3,0,0,-19,40,-25,24,-13,7,-9,-10,-15])]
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
theorem conclusion : AffineWireTree.Solves t1791 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1791

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve1791 : AffineWireTree.Solves t1791 goal := N1791.conclusion
theorem solve1790 : AffineWireTree.Solves t1790 goal := N1790.conclusion
theorem solve1789 : AffineWireTree.Solves t1789 goal := N1789.conclusion
theorem solve1788 : AffineWireTree.Solves t1788 goal := AffineWireTree.combine t1788 l1788 goal solve1789 solve1790
theorem solve1787 : AffineWireTree.Solves t1787 goal := AffineWireTree.combine t1787 l1787 goal solve1788 solve1791
theorem solve1786 : AffineWireTree.Solves t1786 goal := N1786.conclusion
theorem solve1785 : AffineWireTree.Solves t1785 goal := N1785.conclusion
theorem solve1784 : AffineWireTree.Solves t1784 goal := N1784.conclusion
theorem solve1783 : AffineWireTree.Solves t1783 goal := N1783.conclusion
theorem solve1782 : AffineWireTree.Solves t1782 goal := N1782.conclusion
theorem solve1781 : AffineWireTree.Solves t1781 goal := N1781.conclusion
theorem solve1780 : AffineWireTree.Solves t1780 goal := AffineWireTree.combine t1780 l1780 goal solve1781 solve1782
theorem solve1779 : AffineWireTree.Solves t1779 goal := N1779.conclusion
theorem solve1778 : AffineWireTree.Solves t1778 goal := AffineWireTree.combine t1778 l1778 goal solve1779 solve1780
theorem solve1777 : AffineWireTree.Solves t1777 goal := AffineWireTree.combine t1777 l1777 goal solve1778 solve1783
theorem solve1776 : AffineWireTree.Solves t1776 goal := AffineWireTree.combine t1776 l1776 goal solve1777 solve1784
theorem solve1775 : AffineWireTree.Solves t1775 goal := AffineWireTree.combine t1775 l1775 goal solve1776 solve1785
theorem solve1774 : AffineWireTree.Solves t1774 goal := AffineWireTree.combine t1774 l1774 goal solve1775 solve1786
theorem solve1773 : AffineWireTree.Solves t1773 goal := N1773.conclusion
theorem solve1772 : AffineWireTree.Solves t1772 goal := N1772.conclusion
theorem solve1771 : AffineWireTree.Solves t1771 goal := AffineWireTree.combine t1771 l1771 goal solve1772 solve1773
theorem solve1770 : AffineWireTree.Solves t1770 goal := AffineWireTree.combine t1770 l1770 goal solve1771 solve1774
theorem solve1769 : AffineWireTree.Solves t1769 goal := N1769.conclusion
theorem solve1768 : AffineWireTree.Solves t1768 goal := N1768.conclusion
theorem solve1767 : AffineWireTree.Solves t1767 goal := N1767.conclusion
theorem solve1766 : AffineWireTree.Solves t1766 goal := N1766.conclusion
theorem solve1765 : AffineWireTree.Solves t1765 goal := AffineWireTree.combine t1765 l1765 goal solve1766 solve1767
theorem solve1764 : AffineWireTree.Solves t1764 goal := AffineWireTree.combine t1764 l1764 goal solve1765 solve1768
theorem solve1763 : AffineWireTree.Solves t1763 goal := AffineWireTree.combine t1763 l1763 goal solve1764 solve1769
theorem solve1762 : AffineWireTree.Solves t1762 goal := AffineWireTree.combine t1762 l1762 goal solve1763 solve1770
theorem solve1761 : AffineWireTree.Solves t1761 goal := N1761.conclusion
theorem solve1760 : AffineWireTree.Solves t1760 goal := AffineWireTree.combine t1760 l1760 goal solve1761 solve1762
theorem solve1759 : AffineWireTree.Solves t1759 goal := AffineWireTree.combine t1759 l1759 goal solve1760 solve1787
theorem solve1758 : AffineWireTree.Solves t1758 goal := N1758.conclusion
theorem solve1757 : AffineWireTree.Solves t1757 goal := N1757.conclusion
theorem solve1756 : AffineWireTree.Solves t1756 goal := N1756.conclusion
theorem solve1755 : AffineWireTree.Solves t1755 goal := AffineWireTree.combine t1755 l1755 goal solve1756 solve1757
theorem solve1754 : AffineWireTree.Solves t1754 goal := N1754.conclusion
theorem solve1753 : AffineWireTree.Solves t1753 goal := AffineWireTree.combine t1753 l1753 goal solve1754 solve1755
theorem solve1752 : AffineWireTree.Solves t1752 goal := N1752.conclusion
theorem solve1751 : AffineWireTree.Solves t1751 goal := N1751.conclusion
theorem solve1750 : AffineWireTree.Solves t1750 goal := AffineWireTree.combine t1750 l1750 goal solve1751 solve1752
theorem solve1749 : AffineWireTree.Solves t1749 goal := AffineWireTree.combine t1749 l1749 goal solve1750 solve1753
theorem solve1748 : AffineWireTree.Solves t1748 goal := N1748.conclusion
theorem solve1747 : AffineWireTree.Solves t1747 goal := AffineWireTree.combine t1747 l1747 goal solve1748 solve1749
theorem solve1746 : AffineWireTree.Solves t1746 goal := N1746.conclusion
theorem solve1745 : AffineWireTree.Solves t1745 goal := N1745.conclusion
theorem solve1744 : AffineWireTree.Solves t1744 goal := AffineWireTree.combine t1744 l1744 goal solve1745 solve1746
theorem solve1743 : AffineWireTree.Solves t1743 goal := N1743.conclusion
theorem solve1742 : AffineWireTree.Solves t1742 goal := AffineWireTree.combine t1742 l1742 goal solve1743 solve1744
theorem solve1741 : AffineWireTree.Solves t1741 goal := AffineWireTree.combine t1741 l1741 goal solve1742 solve1747
theorem solve1740 : AffineWireTree.Solves t1740 goal := N1740.conclusion
theorem solve1739 : AffineWireTree.Solves t1739 goal := N1739.conclusion
theorem solve1738 : AffineWireTree.Solves t1738 goal := AffineWireTree.combine t1738 l1738 goal solve1739 solve1740
theorem solve1737 : AffineWireTree.Solves t1737 goal := AffineWireTree.combine t1737 l1737 goal solve1738 solve1741
theorem solve1736 : AffineWireTree.Solves t1736 goal := AffineWireTree.combine t1736 l1736 goal solve1737 solve1758
theorem solve1735 : AffineWireTree.Solves t1735 goal := AffineWireTree.combine t1735 l1735 goal solve1736 solve1759
theorem solve1734 : AffineWireTree.Solves t1734 goal := N1734.conclusion
theorem solve1733 : AffineWireTree.Solves t1733 goal := N1733.conclusion
theorem solve1732 : AffineWireTree.Solves t1732 goal := AffineWireTree.combine t1732 l1732 goal solve1733 solve1734
theorem solve1731 : AffineWireTree.Solves t1731 goal := N1731.conclusion
theorem solve1730 : AffineWireTree.Solves t1730 goal := N1730.conclusion
theorem solve1729 : AffineWireTree.Solves t1729 goal := AffineWireTree.combine t1729 l1729 goal solve1730 solve1731
theorem solve1728 : AffineWireTree.Solves t1728 goal := AffineWireTree.combine t1728 l1728 goal solve1729 solve1732
theorem solve1727 : AffineWireTree.Solves t1727 goal := N1727.conclusion
theorem solve1726 : AffineWireTree.Solves t1726 goal := N1726.conclusion
theorem solve1725 : AffineWireTree.Solves t1725 goal := AffineWireTree.combine t1725 l1725 goal solve1726 solve1727
theorem solve1724 : AffineWireTree.Solves t1724 goal := N1724.conclusion
theorem solve1723 : AffineWireTree.Solves t1723 goal := N1723.conclusion
theorem solve1722 : AffineWireTree.Solves t1722 goal := AffineWireTree.combine t1722 l1722 goal solve1723 solve1724
theorem solve1721 : AffineWireTree.Solves t1721 goal := AffineWireTree.combine t1721 l1721 goal solve1722 solve1725
theorem solve1720 : AffineWireTree.Solves t1720 goal := AffineWireTree.combine t1720 l1720 goal solve1721 solve1728
theorem solve1719 : AffineWireTree.Solves t1719 goal := AffineWireTree.combine t1719 l1719 goal solve1720 solve1735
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
    have v1719 : Valid t1719 x := by
      refine push_valid 38 t1517 ⟨negLinear l1517, true⟩ x v1517 ?_
      change 0 < evalLinear (negLinear l1517) x
      rw [evalLinear_neg, e1517]
      exact neg_pos.mpr (hneg 3470 (by decide))
    exact solve1719 x (fun j => hw.nonneg _) (weights_mass w hw) v1719
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1.H3 := W113Vega13.PhysicalCase.solution
