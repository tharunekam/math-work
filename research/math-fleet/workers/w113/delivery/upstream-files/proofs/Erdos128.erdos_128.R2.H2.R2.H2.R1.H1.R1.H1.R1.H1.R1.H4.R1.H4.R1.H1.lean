import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
def t0 := roots 0 true
def l0 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t8832 := AffineClosure.negative t0 l0
def l8832 : Linear 13 := ![1,1,-1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t11714 := AffineClosure.negative t8832 l8832
def l11714 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t11715 := AffineClosure.positive t11714 l11714
def l11715 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t11716 := AffineClosure.positive t11715 l11715
def l11716 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11717 := AffineClosure.positive t11716 l11716
def l11717 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t11718 := AffineClosure.positive t11717 l11717
def l11718 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t11719 := AffineClosure.positive t11718 l11718
def l11719 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t11720 := AffineClosure.positive t11719 l11719
def l11720 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11721 := AffineClosure.positive t11720 l11720
def l11721 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t11722 := AffineClosure.positive t11721 l11721
def t11723 := AffineClosure.negative t11721 l11721
def t11724 := AffineClosure.negative t11720 l11720
def t11725 := AffineClosure.negative t11719 l11719
def t11726 := AffineClosure.negative t11718 l11718
def l11726 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11727 := AffineClosure.positive t11726 l11726
def l11727 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11728 := AffineClosure.positive t11727 l11727
def l11728 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t11729 := AffineClosure.positive t11728 l11728
def t11730 := AffineClosure.negative t11728 l11728
def t11731 := AffineClosure.negative t11727 l11727
def t11732 := AffineClosure.negative t11726 l11726
def t11733 := AffineClosure.negative t11717 l11717
def l11733 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t11734 := AffineClosure.positive t11733 l11733
def t11735 := AffineClosure.negative t11733 l11733
def l11735 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t11736 := AffineClosure.positive t11735 l11735
def l11736 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11737 := AffineClosure.positive t11736 l11736
def l11737 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t11738 := AffineClosure.positive t11737 l11737
def t11739 := AffineClosure.negative t11737 l11737
def t11740 := AffineClosure.negative t11736 l11736
def t11741 := AffineClosure.negative t11735 l11735
def l11741 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,1,1]
def t11742 := AffineClosure.positive t11741 l11741
def t11743 := AffineClosure.negative t11741 l11741
def t11744 := AffineClosure.negative t11716 l11716
def l11744 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t11745 := AffineClosure.positive t11744 l11744
def l11745 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11746 := AffineClosure.positive t11745 l11745
def l11746 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t11747 := AffineClosure.positive t11746 l11746
def t11748 := AffineClosure.negative t11746 l11746
def l11748 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11749 := AffineClosure.positive t11748 l11748
def l11749 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t11750 := AffineClosure.positive t11749 l11749
def t11751 := AffineClosure.negative t11749 l11749
def l11751 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t11752 := AffineClosure.positive t11751 l11751
def t11753 := AffineClosure.negative t11751 l11751
def t11754 := AffineClosure.negative t11748 l11748
def l11754 : Linear 13 := ![1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t11755 := AffineClosure.positive t11754 l11754
def l11755 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11756 := AffineClosure.positive t11755 l11755
def t11757 := AffineClosure.negative t11755 l11755
def t11758 := AffineClosure.negative t11754 l11754
def t11759 := AffineClosure.negative t11745 l11745
def l11759 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t11760 := AffineClosure.positive t11759 l11759
def l11760 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t11761 := AffineClosure.positive t11760 l11760
def l11761 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t11762 := AffineClosure.positive t11761 l11761
def l11762 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11763 := AffineClosure.positive t11762 l11762
def t11764 := AffineClosure.negative t11762 l11762
def t11765 := AffineClosure.negative t11761 l11761
def l11765 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,-1,1,-1,1]
def t11766 := AffineClosure.positive t11765 l11765
def t11767 := AffineClosure.negative t11765 l11765
def l11767 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t11768 := AffineClosure.positive t11767 l11767
def t11769 := AffineClosure.negative t11767 l11767
def t11770 := AffineClosure.negative t11760 l11760
def l11770 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t11771 := AffineClosure.positive t11770 l11770
def t11772 := AffineClosure.negative t11770 l11770
def t11773 := AffineClosure.negative t11759 l11759
def l11773 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t11774 := AffineClosure.positive t11773 l11773
def l11774 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t11775 := AffineClosure.positive t11774 l11774
def t11776 := AffineClosure.negative t11774 l11774
def t11777 := AffineClosure.negative t11773 l11773
def l11777 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11778 := AffineClosure.positive t11777 l11777
def t11779 := AffineClosure.negative t11777 l11777
def t11780 := AffineClosure.negative t11744 l11744
def l11780 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t11781 := AffineClosure.positive t11780 l11780
def l11781 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11782 := AffineClosure.positive t11781 l11781
def l11782 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t11783 := AffineClosure.positive t11782 l11782
def t11784 := AffineClosure.negative t11782 l11782
def l11784 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11785 := AffineClosure.positive t11784 l11784
def t11786 := AffineClosure.negative t11784 l11784
def t11787 := AffineClosure.negative t11781 l11781
def l11787 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t11788 := AffineClosure.positive t11787 l11787
def l11788 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t11789 := AffineClosure.positive t11788 l11788
def t11790 := AffineClosure.negative t11788 l11788
def t11791 := AffineClosure.negative t11787 l11787
def l11791 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t11792 := AffineClosure.positive t11791 l11791
def t11793 := AffineClosure.negative t11791 l11791
def t11794 := AffineClosure.negative t11780 l11780
end W113Vega13.C00

namespace W113Vega13.C00.N11722
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11722
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11722.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x37aead7c0facde1a8272,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012b020b04]⟩,⟨2,0x2034c1f13017278eb572,0x110101020001,[.raw 2 0x35ddffd 8 0x130020133020204]⟩,⟨2,0x9b98b67c7b91447b576,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x12f02013401330231012e042b08230622021b020b0513]⟩,⟨2,0x1e94dfe9be350ced42c6,0x120101011000,[.raw 2 0x37ddd7f 10 0x12e02012b0222020206]⟩,⟨2,0x1cd76ae0fe4f30f130fc,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩,⟨2,0x16f21007c3d418b5eb56,0x120100111100,[.raw 2 0x37df55f 10 0x12e0222020206012b02]⟩,⟨2,0xd3e660c182930c63962,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04012f02]⟩,⟨2,0x960a784474c7e4ce6a2,0x1001010121110,[.raw 2 0x1f77757 8 0x133020204013002]⟩,⟨2,0xad788959bb2a4b1d7ce,0x100101011002,[.raw 2 0x37ddd7f 10 0x13402012b0222020206]⟩,⟨2,0x9e7caa608557937798e,0x1001010121010,[.raw 2 0x1f77777 8 0x133020130020204]⟩,⟨2,0x6811b5751e88796e5b8,0x1021010100111,[.raw 2 0x1f777d5 10 0x12b0222020206012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11722.length) := [(0x1ae89e0270ccb5717faa,2,39),(0xc9b106426541b0a6476,2,42),(0x114c1d6902bec31edd5a,4,39),(0x175cf6bb274d27fd4fa0,13,14),(0x1e397d4c10053e1b0a84,13,46),(0x17e5d0f2d7e983413c86,13,50),(0x3bcd1fc454562a9a6f2a,13,51),(0x143c3a5816cf3d04ea88,13,52),(0x3456d848750c2ffc2bf8,14,14),(0x3426bec436b7eb87070,14,31),(0x307f4b0609d1cde8ab12,14,43),(0x60619a5b3b886fec9e2,14,50),(0xc4502ca34149b5f0da,14,52),(0x725446e507c8f0b49066,15,52),(0x1bb17fcefa9c729057c,16,16),(0x81c2b35026e3349a674,16,22),(0x915883758d9a5e45a9c,16,26),(0xe8d9352d36583dc5594,16,31),(0x1c19d48af8fed178d1c,16,33),(0x5852446286b83b2eaf6a,16,51),(0xd2eff9ebd9ed5390010,19,24),(0x2794b64b36fa64f8b18e,19,44),(0x1b1832e165fcc299820e,19,51),(0x2beabb828e6e4df3fa04,20,24),(0x94e37c8be4a2666ce6c,20,27),(0x2794b64b36fa64f8b18e,20,44),(0x18449cd1cb6ab8d9324e,20,48),(0x2937e22928722f17312c,21,34),(0x15948229b7924e538ee4,21,48),(0x4743840743a542ef5510,22,34),(0x18055bcf2562fef6ec,22,40),(0x3b0715ac3cb370fe9c2,22,42),(0x32abc08e3450f52e3a5e,22,48),(0x1683904bc7dc8a9e25c4,23,34),(0x711bfbf0f76a0d4cb6a,23,44),(0x108a3c579c7f6cb110c8,24,24),(0x17e6d477f8b33ae318c8,24,25),(0x6bb31faa461eecd4c80,24,29),(0x16bc9b69156265bff40,24,30),(0xd32896b0901c53e0b30,24,31),(0x876e0fca9f937aeb654,24,36),(0xcdbfd8ebdcd443d2bc,24,42),(0x35860d9e9837696bf1f2,24,49),(0xb03fee74065f794d8b4,25,25),(0x17069c1e50fed33a67cc,25,27),(0x1ebe68093c3316a461bc,25,44),(0x86db535dbd35b6b2bb5c,26,34),(0x11c2a483d6daf15c00a4,26,49),(0x6c196fa79dea1940ef00,26,51),(0xcd44a87a8db17f164fc4,26,52),(0x171a028bbf47d448546,27,39),(0x35ff541c58157553bc8,29,29),(0xe8d9352d36583dc5594,29,31),(0x1987423989d798774654,29,36),(0x29b5a8377a6aee90b9a,29,41),(0x386311fff3ab1558a,29,46),(0x289aac5454156312a6de,29,49),(0x4cb6ba0209596d6acd74,29,52),(0x2a5d2bf973fe8cd65b18,30,34),(0x14fd32e6577a48c5452,31,38),(0x11c5509d3b8ed8db368,31,39),(0x513558a8a82ac6254dbc,32,36),(0x1d147f35d7e83432cbc2,32,48),(0x1cbef296e64a71d5736e,32,52),(0xb825ec0af09c1e156e4c,33,34),(0x1f8e79c38736ac09492,33,39),(0x78451ab020528e3b282c,33,52),(0x1a2980f6e6073ccb1300,34,38),(0x2d48de2f22d7f8afa66,34,40),(0x102a8d9fff04977edf26,35,40),(0xccfb2bf9924203e2ef8,35,42),(0x29348e5fadaa04ad906,36,38),(0x462c47ba8bfe1e43c3e,38,46),(0xb854cd9ee839e28a4bb,38,52),(0x24890adff1b68cd1ddb,39,44),(0x2cdaf210c5ec9bc2f03,39,51),(0x22d6c11fdd4e1585f1e,40,46),(0xc663f8b843579b5a4fd,41,46),(0x6d4d1d240183da82847,42,47),(0x86f57347f41753d8743,44,45)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t11722 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11722

namespace W113Vega13.C00.N11723
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11723
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11723.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x19e096c2088f5ba0abe,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012b020b04]⟩,⟨2,0x5038eca972ede05c16,0x110101020001,[.raw 2 0x35ddffd 8 0x130020133020204]⟩,⟨2,0xc8c72d3d55846f0b92,0x120101010001,[.raw 2 0x37dddfd 8 0x130020134020304]⟩,⟨2,0xf3768d607e0f0ab82,0x120101011000,[.raw 2 0x37ddd7f 21 0x12e0205340530052f0a22021b02190416020e0f11]⟩,⟨2,0x145ae5bc626d4e2bee2,0x1001000211001,[.raw 2 0x1f7fd7d 19 0x1320205340530052c041e021b021902100f0f]⟩,⟨2,0x95eb0430692727a10,0x110101020101,[.raw 2 0x35ddfdd 8 0x130020204013302]⟩,⟨2,0x3b20cefcb28272bfee,0x1001100211000,[.raw 2 0x1f5fd7f 21 0x12d0205340530052c14230a22061f0219020e0f11]⟩,⟨2,0x9b34e76169071a7104,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩,⟨2,0x5499bc268b0d3b678a,0x120100111100,[.raw 2 0x37df55f 10 0x12e0222020206012b02]⟩,⟨2,0x119b4fdef02629ddfc,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b02012f020b04]⟩,⟨2,0x162245691cece717e8,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04012f02]⟩,⟨2,0x45a7f0bc6f8bf5be9c,0x1001010121010,[.raw 2 0x1f77777 8 0x133020130020204]⟩,⟨2,0x1516a00a9a91cdcfce,0x110111200110,[.raw 2 0x35d5fd7 19 0x5340530052c041e021b021902100f0f013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11723.length) := [(0x4b3406f883a97c898,1,39),(0xdf56f8a7d4d7dfec78,11,13),(0x7437938cb72b5a9d04,11,15),(0x482a30c5ec37083372c,11,26),(0x15fe1f9abfdf22a21e0,11,33),(0x1d0c3c46acc4eb8b2,11,38),(0xa740be9f42343a55e0,13,13),(0x1b6b885f389d0c4ec0,13,49),(0x22468a94845cebd0d0,13,50),(0x366a9b7fb3f08705e0,13,51),(0x1316c19e499e0cdaac0,14,14),(0x1717e58e57005fae5d4,14,31),(0x2f3b37fc33b7893731c,14,50),(0x6fab7c53ea6beff63c,15,49),(0x1daf983c9b2f2041f32,15,50),(0x792fd37fb0a8b74abc,16,31),(0x71e5ee8fb076fd92e,16,39),(0x1395b78575197103404,16,46),(0x1030a611ed03f9ebb94,16,51),(0xc93b13636f80ace34,17,34),(0xce349c1373be0e8672,18,44),(0x11e6d2615707cd5840,19,26),(0x13ee3ec477a91e6ca68,21,50),(0x6bfb7673f11d88e266,22,50),(0x409f14eaad3cae0c7c,24,24),(0x16823fb3c638be0f70,24,25),(0x629eec68d29b595960,24,27),(0x7491277473bd510180,24,29),(0x31313b6c3fd50cad18,24,31),(0x1c419cab76b1ef0d6ac,24,34),(0x4fc71804328fbf36308,24,36),(0xf169f23d3c7c7147bc,24,49),(0xbf84f08221074cfc4,25,25),(0x383cd9da5bea42ff94,25,27),(0x118ec0e5d1b996d9c48,25,51),(0x33f1e73b36f5d6558ac,26,36),(0x1a03af1b8a50cb7ae,26,40),(0x12d9886b23fbf56f0c,26,41),(0x3a4f9f96d252995ea,26,42),(0x22123fa077dfe2daa54,26,45),(0x2343d4ae0a0f4ae73c2,26,49),(0xaac9b1ece288c45c42,26,50),(0x15a404894677387e832,27,44),(0x81dd2e58704197648a,27,47),(0x24fa98952a1e4ea83f2,27,52),(0x2416ab5755af08225c,28,48),(0x33f21289c680a2f504,29,29),(0x19f3086d88072ffe07e,29,44),(0x18908a5c2573df5fb24,29,48),(0x10b81e93be287a6d26e,30,46),(0x10235bd4d782384787e,30,51),(0x407f9c48733dd0d04,31,39),(0x1695754b93301d62910,31,46),(0xa5f0d18650eba873fe,31,51),(0x17db97e111d2bcd69d6,31,52),(0x5138aa631faf52fa4e8,32,36),(0x2cff5d6528a46fd2ed0,33,36),(0x204b628db9e89e6c42a,33,49),(0x566eeb1fe6d6a0b3a,34,38),(0x2883d993819f627dd6,35,40),(0x67f97e4c5269c32bf1,39,44),(0x41d855669e247c8137,39,46),(0x140d0236bb980a2875,39,47),(0x1c2f951c2e049ba45e,39,51),(0x32649da34c3c97700b,39,52),(0x2f256a35cb33491a4f,40,44),(0x2c8518ddf222415ee9,40,46),(0x793f5d71e5db91c87,41,44),(0x4e2b1314bd354a12f6,41,46),(0xfe5c28cb6ce0bacbf,41,51),(0x1a78f770651644d2bd,42,46),(0x13c47d36e1f3b2a979,42,47),(0x601bd1db2c6deae882,42,52),(0x6feb87d959035dd3e7,44,49),(0xdb4d08200209643bcc,45,47),(0xffcf51d93fa0a486e0,45,52),(0x4e078e2b86185e75f2e,48,50),(0x19759a7a7408176cd36,49,52),(0x695bebbd169a963f8d,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 96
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
theorem conclusion : AffineWireTree.Solves t11723 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11723

namespace W113Vega13.C00.N11724
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11724
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11724.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x160fe6ae5e32795478a,0x1001210111000,[.raw 2 0x1f7757f 10 0x12d0207040133020104]⟩,⟨2,0x75210523f27d21c0c56,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012b020b04]⟩,⟨2,0x24936fdbedd9abd590a,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12d0201330207020106]⟩,⟨2,0xb492ca7a057a62aa8c,0x2100100111100,[.raw 2 0x37df55f 8 0x12f020b04012b02]⟩,⟨2,0x3b3bc55bd2449538286,0x120101011000,[.raw 2 0x37ddd7f 10 0x12e02012b0222020206]⟩,⟨2,0x2fe0ee54a1f1f605ec8,0x1001000111002,[.raw 2 0x1f7f57f 10 0x1320201330207020106]⟩,⟨2,0x34ab3f31be6c18844fc,0x1001010111002,[.raw 2 0x1f7757f 10 0x1320207040133020104]⟩,⟨2,0xee505c268ba39f821a,0x110201000101,[.raw 2 0x35fdfdd 10 0x13302012d0207020106]⟩,⟨2,0x87dd18b4a9f85ec084,0x110201000111,[.raw 2 0x35fdfd5 10 0x133020104012d020704]⟩,⟨2,0x10285a4f45eaa8a8830,0x110101000102,[.raw 2 0x35ddfdf 10 0x1330201320207020106]⟩,⟨2,0x32f15efc60ae60be138,0x120100111100,[.raw 2 0x37df55f 10 0x12e0222020206012b02]⟩,⟨2,0xc71be0b54de12f7dc8,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04012f02]⟩,⟨2,0xf0a375f81ad3c38e44,0x100101211000,[.raw 2 0x37ddd7f 10 0x13102012b0222020206]⟩,⟨2,0xca436626ced2417b16,0x1001010111012,[.raw 2 0x1f77577 10 0x1320207020106013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11724.length) := [(0x177bf5d10d466ab21c,1,41),(0xf0752266e321044cc,1,42),(0x245b33758169c4b8f4c,7,30),(0xcbff7732301d721344,7,31),(0x5f34ef8ca20e02683e0,11,13),(0x1e525ff7c22bb3a6fa4,13,13),(0x20d012439b5f645d4e4,13,26),(0x274a62b37f93e641ad8,13,29),(0xca5626150bd8d28ca6,13,39),(0x10b33e4479762a7c429a,13,46),(0xdce32d627e53977f058,13,49),(0x1386a3cc2f01b14bbe00,13,50),(0x57880b4097317d31a30,14,14),(0x2dc2ebf29cc14ce8f70,15,31),(0x41b9f67aba533e7f75c,15,49),(0x3bf8a857e05466e8984,15,50),(0x10b79f720ca63504d8c,16,20),(0xa32b6a1b480e5921134,16,26),(0xd286e342e51562c0134,16,46),(0x8b878da791be3a287f8,17,34),(0x26dac1151b93bfdd194,18,34),(0x18cb4f82fff33943264,18,35),(0x70322d2f40620a1cf1a,18,46),(0x7e9e29d3b04d489b658,18,47),(0x3d5201eb16d684c8ecc,20,34),(0x2537354a5c0413935cc,21,34),(0x41e6e37b36decb50f6,21,45),(0x2c4732341f8f2ac931c,22,34),(0x83a0f423aa186bf1c10,22,43),(0xf2799dd26d105c7e84,23,34),(0xb52c9014a65be5e240,24,25),(0x220577995705ff42ee8,24,31),(0x3a06d93b5c5083277e,24,39),(0x1f4773b814e02e52f0,24,40),(0x11e329a9ba25d1135a,24,41),(0x7d44a11d35be441842,24,42),(0x12b1e14b9054e8d807ca,24,45),(0x7c663c1411db84858,24,49),(0x210bb5f0c1405167928,25,25),(0x344f12e29fb693f4ddc,25,27),(0x24b91de349e63be19c,25,28),(0x1b5c2d01e2a8c6ab52,25,39),(0x8372d1c95a16209a246,25,46),(0x3c7d101e8ed3c3aa902,25,49),(0xa169c2d68af4a8d4162,25,50),(0x1d58b5d98d203313e4,26,40),(0x34c18d945a189c0e88,26,41),(0x1280e9502096a63d7064,26,49),(0x1313ea37dd693adbdd36,26,50),(0x110e1cf88da60609c2c,27,27),(0x16e81bfeb73fb5d6234,27,36),(0x68d214f68a465a80da6,27,44),(0x9493cb52d4fc18d0388,28,34),(0x298ec8204497e18d2bc,29,29),(0x806f12ef76bb78db49c,29,44),(0x87142ebeb1fae80e42a,29,47),(0x262906a18043735b940,31,44),(0x81e50be02219785d7da,31,46),(0x11710fc9ee6b493e126,31,47),(0x79c6143e787421a6644,32,36),(0x12a7e1cf60ae9eaf1d38,32,45),(0x6aae169a17d474afc1a,32,49),(0x2f4d6826a845e282fa6,32,50),(0x94ab8f08aab63325460,33,34),(0x916b73c549f8ff67304,33,36),(0x1303636b659696eb9b6,34,38),(0xb43b63518486ebcf26,34,39),(0x290bd4fff4b465fa6a,34,42),(0x21f0c5c716ddfa42f02,35,39),(0x1abffebe301709dcfd6,35,40),(0x930f46e7badb3d3602,39,43),(0xd5edc4afed74114965,39,44),(0xe7ac6c171b36ab2633,39,47),(0x6c64d5b32b3334bb34,40,46),(0x10480a707597bcf68b9,45,47),(0xb3db8b274e430985917,46,49),(0xcec23783c7020a0180e,47,49),(0x51b323754e09093f59a,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 98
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
theorem conclusion : AffineWireTree.Solves t11724 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11724

namespace W113Vega13.C00.N11725
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11725
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11725.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x11be4845bf8ac,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012b020b04]⟩,⟨2,0x16396777a551e,0x1001200111000,[.raw 2 0x1f7f57f 27 0x12d020f320f30052c1e2414220a1f061b041a02190215060e3717]⟩,⟨2,0x11e144f41cec,0x2100100111100,[.raw 2 0x37df55f 8 0x12f020b04012b02]⟩,⟨2,0x2dcf9b4f879e,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩,⟨2,0x2691d5193cefc,0x120101011000,[.raw 2 0x37ddd7f 10 0x12e02012b0222020206]⟩,⟨2,0x7e5d7a82c206,0x120100111100,[.raw 2 0x37df55f 10 0x12e0222020206012b02]⟩,⟨2,0xb6479e12c6d8,0x1001100211000,[.raw 2 0x1f5fd7f 25 0x12d020f320f300a2c462328220e1f021a04190415060e3215]⟩,⟨2,0x7da2d90d59e,0x110011200111,[.raw 2 0x35f5fd5 25 0xf320f300a2c462328220e1f021a04190415060e3215012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11725.length) := [(0x1cbb487db5cf0,11,13),(0xbdcf90d34de08,11,26),(0x63b6e5ab158,11,29),(0x1671fc24d1ec16,11,46),(0x1813f497d5cf4,13,26),(0x4f778a8912b12,13,46),(0x201f01b5017ca,13,49),(0x20eb1d8c96da8,14,14),(0x101cbfce130,14,29),(0xbc2b4f205260,14,35),(0x2c4d62703914c,14,45),(0x262593ddba704,15,45),(0x24f41a71aa0ce,15,49),(0x106fc86ea7ec,16,26),(0xfff6243012e8,16,35),(0x2742e3d42c16,16,46),(0x576fdd5a80530,17,34),(0xb4a54838bbdc,17,47),(0xbb6d4cfcb0,18,26),(0xd237b80d7f8,18,29),(0x35427dd5c3ddc,18,35),(0xd6bb1fbf1f42,18,47),(0x7ac9989e6948,19,35),(0x4023a62fe838,19,46),(0x1f5e2766f0a4,21,47),(0xc56cbe7b29ac,22,31),(0x4dbf3f0396240,22,34),(0x2387735b38df0,22,36),(0x7c598c777254,23,34),(0x3c9cd262b01e,23,47),(0x34f17b1e577c,24,25),(0x5a5a007c2cca,24,43),(0x9429e6f1014a,24,45),(0x2742e3d42c16,24,48),(0xa46d2d8d8c2e,24,49),(0x3ca13f99b71c,25,25),(0x4175dbb0a934,25,29),(0x576f78d0618e,25,46),(0x1f8040e862608,26,31),(0x57abf8cdc6290,26,36),(0x5ca3aba790b2,26,43),(0x2b24fe948f43e,26,45),(0x6bb6054757f76,26,49),(0x2fe214388294,27,27),(0x2a4883e27c280,27,34),(0xef6a651a8ce4,27,36),(0x14c7a6410c21a,27,43),(0x3dd919039b784,27,44),(0x5d8df447cc8e,27,48),(0xac13bbf024ba,27,50),(0x7d88727f1cdc,28,34),(0x1486fd069a2,29,42),(0x18dc3544fa0,29,44),(0x2eb045e99106a,29,45),(0x66a2f12102a,29,48),(0x29b1388bc6810,29,49),(0x5a83ddfd3508,31,31),(0x97826e7c5d368,31,34),(0x13ff84eff25d0,31,36),(0x2a3c5b750ab9a,31,47),(0x4ed69913fb8de,31,48),(0x4c626ad6b8cc8,31,50),(0x274b20415c458,32,36),(0x7094f7b60312,32,45),(0x7939a4c5603c,33,36),(0x18fcffe574b8,34,39),(0x3b9e92846ab2,35,39),(0x8d34883b3dca,35,42),(0x659e022d3eeb2,36,46),(0x1f75e23232bf,39,47),(0x245c61cfc9f2,42,43),(0x4c8f0c4b60aa3,43,44),(0x221ebd09e34d9,44,44),(0x3c6e6b8440fde,44,45),(0x38684d2033f50,44,49),(0x31b46eaa239d9,45,47),(0x10d93bb7114ef,46,49),(0x6bea07a5a6975,47,49),(0xc18935291b437,48,49),(0xc18935291b437,49,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 73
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
theorem conclusion : AffineWireTree.Solves t11725 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11725

namespace W113Vega13.C00.N11729
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11729
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11729.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x21270b9770d85fd744,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12d0205310530052c041f021b021902100f0f]⟩,⟨2,0x6494b78e79e18acd8,0x110101020001,[.raw 2 0x35ddffd 8 0x130020133020204]⟩,⟨2,0x3e3c8c3317a280f76,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x358c52ee4cff4c16,0x2100100111100,[.raw 2 0x37df55f 8 0x12f020b04012b02]⟩,⟨2,0x144f324d794570e6b6,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012b020b04]⟩,⟨2,0x31c58b9a0c84206e0,0x2100100111000,[.raw 2 0x37df57f 8 0x13402012b020204]⟩,⟨2,0x46e26b71fc7d71b8,0x1001010121001,[.raw 2 0x1f7777d 12 0x132020131012e012c020108]⟩,⟨2,0x7bd75cd0b92c30ae8,0x110211000111,[.raw 2 0x35f5fd5 19 0x5310530052c041f021b021902100f0f012d02]⟩,⟨2,0x2eafa33c1f496ada4,0x110101020110,[.raw 2 0x35ddfd7 12 0x131012e012c020108013202]⟩,⟨2,0x580a3052f389040c8,0x110101020101,[.raw 2 0x35ddfdd 8 0x130020204013302]⟩,⟨2,0x3ec72ee48dcc250da,0x1001010121110,[.raw 2 0x1f77757 8 0x133020204013002]⟩,⟨2,0xfb86f9036b8a9f5c0,0x120101011000,[.raw 2 0x37ddd7f 21 0x12e023c31012a012946220a200a1a0a160e157811]⟩,⟨2,0x4b0c840544f4f20b0,0x110101021000,[.raw 2 0x35ddf7f 24 0x12e0205344631412c02290a22021d301a04190a07018213]⟩,⟨2,0x28d8f01bb166e4f62,0x1001010121010,[.raw 2 0x1f77777 8 0x133020130020204]⟩,⟨2,0xd5bb3cbcf5f1e2f6c,0x1021010100111,[.raw 2 0x1f777d5 21 0x3c31012a012946220a200a1a0a160e157811012e02]⟩,⟨2,0x14f58f16e1df1be0,0x110011200111,[.raw 2 0x35f5fd5 23 0x5310530052c14230a22041f021e0219020e0f13012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11729.length) := [(0x70c6747dc5cdbd1f34,3,52),(0xaf9bd3ae95001ae14,14,14),(0x62f7b3e87f1a4ddf8,14,29),(0x72055704bf58989848,14,35),(0x18200ee75cdef3c9ba,14,51),(0x12c1657a78d506fcd2,14,52),(0x17bf67f6ac66667a40,15,31),(0x15b696f15c18b59528,16,35),(0x887b6c4c76e5f1f34,17,25),(0x3e332901ad7b44b938,17,52),(0x260c6aca3c6e84154,18,25),(0x2caaf5d628990aafd6,18,49),(0x1860f871604af3a182,18,51),(0x113ca36506f14e3cae,19,46),(0xa848fc97b39b388e,20,44),(0x4670f021c4583206,21,44),(0x73e769bb8eba7f692,21,45),(0xb698027eb6986e8ec,23,35),(0x1748bf868dd2cd842,23,44),(0x14ffac677ea87506a8,23,48),(0x506a8b333a401647c,24,25),(0x576e1a75d664938970,24,34),(0x17e30721312fe6e294,24,44),(0x6a3ca191e2a82a5ec,25,25),(0x64de557ef7b1b0ee4,25,26),(0x1154591e43a3930fe8,25,27),(0xb522001fdc39b24,25,29),(0x11755ff1c65ec3d6c,25,31),(0x147c626303768c071a,25,51),(0x6f62d1ecc56ad362,26,39),(0x544222ad8c43305472,26,52),(0x9ae95efcb4876c3e4,27,27),(0xb6e793954baf776c4,27,34),(0xc905d372b439bc0c2,27,44),(0x6af37cd0ef8d1c2f4,27,49),(0x248cb4d3bad6fa30a,28,48),(0xf55d6fe4b1ef4b0fc,28,52),(0x47a04e68b5161a640,29,29),(0x129a14188d7a9dcb2e,29,44),(0x16621880b896e83f40,29,52),(0x1bf8b27ac2d8c58568,30,31),(0x308edb7a4fcfa8f460,30,44),(0x9f775a54be81ffcf0,31,31),(0x114ddc1cfe89594b44,31,34),(0x3757403f8c69fe0e94,31,36),(0x15ec661b84e392f04,31,44),(0x18e63f6a9307e90b54,31,48),(0x166dfa81573e001712,31,49),(0x2c9759a14a55c55c02,31,51),(0xe980a0cffe0fdb568,32,36),(0x7662c4bff76771e0,32,44),(0x4f56904d14ccad6d8,32,46),(0x3dd57c47c212852054,33,35),(0x47563faaec9940b18,35,39),(0xd77faef648efdab5c,35,40),(0x1438ebec54c85a8798,35,42),(0x813e602c334fb46c4,38,45),(0x6d4ebdfae4910497b,39,44),(0x3a71af7dccc7a38b7,39,45),(0x14e1ac4e7f1c08165,39,47),(0xd6e5fbc4f5584c367,39,49),(0x18300f0515b5a097,39,51),(0x641adb62e640519f,40,46),(0x7a6d15f72431a61e,40,50),(0x3cf602ea403b2582b,41,46),(0xc776ad8ea7cc7758,41,50),(0x991c73dc9e35878b3,42,45),(0x163186b9883571a346,43,50),(0x1c775de9ab44793f27,45,45),(0x17c2da153782ee84c7,45,47),(0x393b4ea255b8506abd,46,46),(0x6f574b09a6dd2fc70,46,48),(0x3330bea1c502916073,46,52),(0x5ce0f01ec051fc135,47,47),(0xcf40feec81e9d5ec8,48,48),(0x5ce6290b5eefad7283,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 92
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
theorem conclusion : AffineWireTree.Solves t11729 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11729

namespace W113Vega13.C00.N11730
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11730
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11730.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2166f96afef718,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020134020b04]⟩,⟨2,0x4368299436a632,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12d0205310530052c041f021b021902100f0f]⟩,⟨2,0x4a49f4cc8d0c7a,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d020134020b04]⟩,⟨2,0x1c89cf61f90a7a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012b020b04]⟩,⟨2,0x3cdc4dee82170,0x120101011000,[.raw 2 0x37ddd7f 21 0x12e023c31012a012946220a200a1a0a160e157811]⟩,⟨2,0xdc8c46fba9476,0x110101021000,[.raw 2 0x35ddf7f 28 0x12e024b31462c02290a241422021d341a06190218020d0a0b019117]⟩,⟨2,0x10d6e12763bea2,0x1001010121001,[.raw 2 0x1f7777d 12 0x132020131012e012c020108]⟩,⟨2,0x172e720327a7da,0x120101010001,[.raw 2 0x37dddfd 27 0x1300205340f331431052f0a2e01270a230a220420021a06162817]⟩,⟨2,0x9118fb1cc9ab0,0x110101020001,[.raw 2 0x35ddffd 8 0x130020133020204]⟩,⟨2,0x4834692baf65c,0x110101020110,[.raw 2 0x35ddfd7 12 0x131012e012c020108013202]⟩,⟨2,0xaea9b88e77f16,0x1021010101110,[.raw 2 0x1f77757 27 0x5340f331431052f0a2e01270a230a220420021a06162817013002]⟩,⟨2,0x217d4f3dc0884,0x112011000111,[.raw 2 0x35f5fd5 8 0x134020b04012d02]⟩,⟨2,0xc2530264d1a16,0x110101020101,[.raw 2 0x35ddfdd 8 0x130020204013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11730.length) := [(0xbc1a7ca8b06638,3,14),(0x58b464551e1998,3,16),(0x5412f5254adfa4,7,31),(0xf37ecbe8ed8b0,9,25),(0xae7ba7baa42c84,11,13),(0x3ec1583692b60,11,14),(0x41f065848912ac,11,18),(0x7eb72d0dd995fc,11,25),(0x908280648ba6a8,11,26),(0xeafc524f818b82,11,47),(0x1f07492c08354,13,18),(0x2a8bf114003154,14,14),(0x1fc4bb623e8b8a4,14,35),(0x5b0ad8886ca374,15,35),(0x7151e4a2aaf5c4,16,35),(0x124e8f6a1f5e0a,16,45),(0x5baf4d9aef8c04,16,46),(0xed6fb25a434f8,16,47),(0xc7420a2cd53334,18,35),(0x3a217306116f78,18,46),(0xbd93da07192426,18,47),(0x1f9f0e315f046c,18,49),(0x4859d875be4ebc,18,51),(0x1204c3df45bc58,19,35),(0x23dd9af675c4ba,19,47),(0x6a95ef1d24c374,19,51),(0x6272b0e6fa230c,20,45),(0x426a8191aa95b4,21,35),(0x55fbfc70d5b998,23,35),(0xb16574846567a,23,44),(0xa3e24fd1d42540,24,34),(0x47763cf9020e9c,24,36),(0x423beac75aba42,24,45),(0x10fcefac06e768,25,27),(0x30018a3f48be94,25,31),(0x3dcda6c8a91378,25,44),(0x98296f3cbcd280,25,46),(0x52f408bafe615e,25,50),(0x452d3975e836f6,25,51),(0x3f5b9686eccafe,25,52),(0x16a7922fc5b8a20,26,36),(0x3f8e285e2ae2da,26,43),(0x6f1e98f8d36688,27,34),(0xcdffc9df6ffbe0,27,44),(0xe8857e5d498dc,29,29),(0x102e0d2144ebe,29,43),(0x761e9d64f08052,29,48),(0xc061e399ff20a4,30,34),(0xa521eb363eb28,30,44),(0x18b5765913e78c8,31,34),(0x229f211fbef5e18,31,36),(0x1eae9d77cc485e,31,44),(0x12f1c9d77b10b1e,31,46),(0x26cafb0d93de5c,31,51),(0xedecbdc77b1988,33,35),(0x21527f7644233e,33,46),(0x48873b03323ee0,33,47),(0xce58af5dd1fb9e,34,44),(0x1ff3e01a099f30,35,41),(0xaea56b9631f28,35,42),(0x20d77aca83a9a2c,35,47),(0x1111b3cf160e158,36,44),(0x25ba0941d66fefe,36,52),(0x43f8b2193873d,39,46),(0x18368294c470b,39,51),(0x7b327d4c81e8a,39,52),(0xcc7ebd8e7d359,40,46),(0x12c6450672852f,41,45),(0x9147c1f015983,41,46),(0x1f12b5d9a8d16,42,52),(0xd0b021a29a2c9e,44,45),(0x28cbba66188d3b,44,48),(0x35edb6a3dcc49,44,52),(0x239205ed76cabb,46,46),(0x2934a83e8c39b3b,46,47),(0xade2b0d4283fb4,47,47),(0x14e0a877ed610a0,47,51),(0xb012cb3a0f1b08,50,50),(0x1761980dfac139,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 79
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
theorem conclusion : AffineWireTree.Solves t11730 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11730

namespace W113Vega13.C00.N11731
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11731
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11731.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xb4bfc7cd12ffc0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012b020b04]⟩,⟨2,0x5f86103ce3bfb6,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020104013202]⟩,⟨2,0xd19677ca10bcba,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12d0205310530052c041f021b021902100f0f]⟩,⟨2,0x109c3a3b0dcfe2,0x1001210111000,[.raw 2 0x1f7757f 10 0x12d0207040133020104]⟩,⟨2,0x7be834374a7750,0x1001010111002,[.raw 2 0x1f7757f 8 0x132020133020104]⟩,⟨2,0xc443013a17a46,0x110101000102,[.raw 2 0x35ddfdf 8 0x133020132020104]⟩,⟨2,0x4c1662e390e2c,0x2100100111100,[.raw 2 0x37df55f 8 0x12f020b04012b02]⟩,⟨2,0x61524d9637976c,0x120101011000,[.raw 2 0x37ddd7f 21 0x12e023c31012a012946220a200a1a0a160e157811]⟩,⟨2,0x329b35f8ca86bc,0x1001100211000,[.raw 2 0x1f5fd7f 21 0x12d0205310530052c1e23041f021b021902100f11]⟩,⟨2,0x4f436fc2924ae,0x1001210111010,[.raw 2 0x1f77577 10 0x12d0207020106013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11731.length) := [(0x4e6581f30b0760,1,14),(0x77c3157362b3d0,1,26),(0x6a62f03cf35c74,1,33),(0x354fee9c464a848,1,47),(0x4a56a4c8bec464a,1,49),(0x3fd3c0b9c5a9c24,3,13),(0x22958aaa95c0ee0,3,16),(0x16c02553eaeeeaa,3,47),(0x1e26e8a3a70d700,7,31),(0x24b55c7ac839728,11,13),(0x14a76a38577d798,11,14),(0x4f3a94429fb914,11,25),(0x31ccff160de92fc,11,26),(0x17affe610351746,11,47),(0x3f48fdcad57fa28,13,35),(0x197d448819fb316,13,45),(0x607e8df34f62e8,13,46),(0x38640911bfc258,14,14),(0x5cd4b4180a822,14,49),(0x244a781096835ee,15,45),(0x5b162d6cff6d1f4,16,35),(0x10d973685e10918,16,46),(0x1c3f67f11557ac,17,34),(0x1c494572db0ac0,18,25),(0x1b3d11fc245e60c,18,35),(0x1141fd0f3199a76,18,46),(0xaa9961f41421a8,18,47),(0x3c0347d4f7d748,19,45),(0x1dc64e998e16c6,19,46),(0x1114f65e206e632,19,49),(0xc7997a64e40710,22,35),(0x6c589b2cffab18,23,34),(0x34b97a2dc91eec4,23,35),(0x7761cb7bb992c,23,46),(0x1f965c70f02cec,24,31),(0xae4124d0fbeb88,24,34),(0x6aaff74f5a918,24,35),(0x1197b6dd69180f0,24,36),(0xd7ac3e77f401c,24,39),(0x11bcba97cf39482,24,51),(0x2f06a2a5f86394,25,25),(0xa6cc9e3533128c,25,29),(0x132d828e318dcc,25,31),(0x13699127cec82e,25,39),(0x9953a33300d3c2,25,44),(0x4792a333dd1fde,25,45),(0x7ae6bfd24284ae,25,46),(0x1b6ee1b49180744,25,50),(0x30e4df7d0029adc,26,35),(0x4154ffc5544f538,26,36),(0xd3ab776422d34a,26,45),(0x3d998a643ae32d8,27,34),(0xbf1779d1e26e0,29,29),(0x28bef2c1c7ee7ec,29,44),(0x1ddbab08cb6130,29,47),(0x8cbdb6eb48c078,29,49),(0xa6df3e1adcb64c,31,34),(0x699b5deb0cae4c0,31,36),(0x211a0b83dc7dcc,31,44),(0x16498130d32277e,31,46),(0x7cd44f3f4f8410,32,34),(0xeebca075cae4d4,33,34),(0x1609feaaf33c624,33,46),(0x258410f7793dec,34,39),(0x314b6b0538a4c8e,34,51),(0xeffaa30b8aa68,35,40),(0x34855675e431c8,35,47),(0x52bf87a217505b6,36,44),(0x195d427bb3ef,39,39),(0x3b6a4cd07fa0d1,39,44),(0x1fdd8cf31a89e8,39,49),(0x288faae4f25919,41,46),(0xdcc12b356589b,42,46),(0x1873c663ce2d51c,43,46),(0x2e6b7fbf6da70a3,43,49),(0x26102065c25d6b4,44,51),(0x46ba0b9a4e3060c,45,45),(0x134a64a794335f1,45,47),(0x10aa8b3196bc03,46,47),(0x5a5ff2dcf7ee8f,46,49),(0x202f870033cbd18,49,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 81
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
theorem conclusion : AffineWireTree.Solves t11731 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11731

namespace W113Vega13.C00.N11732
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11732
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11732.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7b52b991315bbee,0x110201000110,[.raw 2 0x35fdfd7 10 0x13202012d0207020006]⟩,⟨2,0x104e77f701822e3a,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12d0205310530052c041f021b021902100f0f]⟩,⟨2,0x4921a10e661f2,0x1001210111000,[.raw 2 0x1f7757f 10 0x12d0207040132020004]⟩,⟨2,0x8da76326f274556,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012b020b04]⟩,⟨2,0xc968b838f8b834,0x1001210111001,[.raw 2 0x1f7757d 10 0x12d0207020006013202]⟩,⟨2,0x1cf6e221c681292,0x120101010001,[.raw 2 0x37dddfd 16 0x1300201320131012d0223020702030c]⟩,⟨2,0x950fe3ca3dc43da,0x120101000110,[.raw 2 0x37ddfd7 16 0x132020131012e012d0223020702000c]⟩,⟨2,0x1b1787d15de7e2a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x15a48d3abca05e4,0x1001100211000,[.raw 2 0x1f5fd7f 34 0x12d023232029331323002932c022a082909e223642201f01f14190a0d6407058a19]⟩,⟨2,0x455da5a28bbd376,0x120101011000,[.raw 2 0x37ddd7f 17 0x12e021e31192c01290a22141602153c0d]⟩,⟨2,0x317cebe35a5e7da,0x110101021000,[.raw 2 0x35ddf7f 28 0x12e024b31462c02290a241422021d341a06190218020d0a0b019117]⟩,⟨2,0x3971314e5175ae,0x110211000111,[.raw 2 0x35f5fd5 19 0x5310530052c041f021b021902100f0f012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11732.length) := [(0x4b493764b2d24ec4,3,13),(0x1e987c0eb914f474,3,22),(0x5355547a5759ef1a,3,47),(0xa008f682103e800,7,23),(0x1114399193b633b0,7,27),(0x2fe60f6fceb24018,7,31),(0x128c55bcca92e494,7,44),(0x1ba521b09506c0c,11,13),(0x48ba27de78929ccc,11,14),(0x42d84418e077b520,11,26),(0x15acce54993763a0,11,33),(0x25f8d8258f3010a,11,38),(0x492b17c847d46cfa,11,47),(0x121ab825b422c3ec,12,26),(0x1e7f8baf3a1a2f4,13,14),(0x276ded724cd5510,13,25),(0x11b0bd818d7a42c8,13,35),(0xf557569a24441d0,13,46),(0x1196ee1c3b4fa112,14,43),(0x291befeaa29189dc,14,45),(0x2f87a1a1a9a9f8,16,26),(0x45136aabcb264eb0,16,35),(0xea237f4db2a7c32,16,46),(0x666448db41cbbd8,17,25),(0x25e87f2ed5085660,17,34),(0x268fe245a1cd9b8,18,26),(0xd552ae1dda21042,18,45),(0x4b07077efd09b5c,18,48),(0x4b07077efd09b5c,18,49),(0x2dbb6c73e7c6fc04,19,35),(0x176d0b0edafea8a8,19,46),(0xf4a095a3019e1e0,21,34),(0x129b6ce07b79c928,22,35),(0x4b07077efd09b5c,22,43),(0x10bed849772f0ef0,23,34),(0x26589eff7d82cc,23,40),(0x4d18db3e30391a2,23,48),(0x1b4a6ff68c46d24,24,31),(0x278c8e5eeaeb8418,24,34),(0xb537a6b4b5a5e44,24,36),(0x12fc6b5dffb693e,24,40),(0x4dfdcb0d41a2d7c,24,48),(0x6682d20bb0e9690,25,25),(0x1430282c6a04e80,25,26),(0x34241ffbaf80a44,25,29),(0x136e0225efc7ab80,25,46),(0x19c49cb262f480,26,26),(0x1a875b9a80ba15f4,26,36),(0x2d2e27bc27d18b8c,27,34),(0x8c5fadd87b8e1e6,27,44),(0x61922c355ba02c,28,34),(0xd2d5bfe2113366,28,48),(0x5dc3d1753719a4c,29,44),(0x2e05f93242deab6,29,50),(0x41b13a684396ea0,30,36),(0x8c8f04a947b78c,30,48),(0xa9718b9679b11e4,31,31),(0x419e39f6fc860148,31,35),(0x21b0271a0a0d3e60,31,36),(0x9ac16cb5df4c848,31,44),(0x10142dc29c8c8308,31,46),(0x2126af7d9dc837c0,31,47),(0x150b13ac4763a3ea,31,48),(0x1a5ab7fc42266cc,32,36),(0x39278af3e1b1f948,33,34),(0x10a874e0d5283654,33,46),(0x5d95c60c65368,34,42),(0x448e41f3ecfa93c,35,40),(0x180529b2f532d56,35,41),(0x1a2b9b218eebb1a4,35,43),(0x35179773530a917,38,45),(0x110eb7bacc1f91a,39,46),(0xdb6e4deb92a9fc,40,45),(0x2c464c345365b85,40,48),(0xfc21a57ac2d13c,41,46),(0x6cc57834c3a92304,45,47),(0x1a01554adca02449,46,46),(0xbfc2f3c4bc53cd,46,50),(0x32f17d3773726c2,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 84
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
theorem conclusion : AffineWireTree.Solves t11732 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11732

namespace W113Vega13.C00.N11734
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11734
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11734.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x7367526ec40,0x110201000110,[.raw 2 0x35fdfd7 10 0x13102012d0207020006]⟩,⟨2,0x61033314410,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12d0201310207020006]⟩,⟨2,0x1c00a2bcf16,0x1001210111000,[.raw 2 0x1f7757f 10 0x12d0207040131020004]⟩,⟨2,0x58b1512db3a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012b020b04]⟩,⟨2,0x2ad8e45f74,0x2100100111100,[.raw 2 0x37df55f 8 0x12f020b04012b02]⟩,⟨2,0x5cb1d78234,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xcbf5bd660,0x1001010102110,[.raw 2 0x1f777d7 8 0x13002012e020004]⟩,⟨2,0x2d8266dc58e,0x120101011000,[.raw 2 0x37ddd7f 10 0x12e02012b0222020206]⟩,⟨2,0x31aa8b66c2,0x1001010102111,[.raw 2 0x1f777d5 8 0x130020004012e02]⟩,⟨2,0x7f05c3bb92,0x1021010100111,[.raw 2 0x1f777d5 10 0x12b0222020206012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11734.length) := [(0x3531afd6511c,0,0),(0xb610dd84158,1,26),(0x44b826e33a5a,3,47),(0x6b93de450,7,27),(0x1cddef178650,7,31),(0xb9ad2a7d1fe,7,44),(0x1b68ec66e3b8,11,14),(0x30d4fcaecdcc,11,26),(0x5c7fbfaaf50,11,29),(0x2039859b9946,11,47),(0x16bee105358,13,14),(0x18505ec1260,13,18),(0x178e466e3e30,13,35),(0x420c4e7d52c,13,43),(0x4697b9e4970,13,45),(0x1393bb2edfa8,13,46),(0xe1b17ed3d08,13,48),(0x135704f3e670,14,45),(0x1b2530e85bb4,16,35),(0x3e638165a4a,16,46),(0x1070879baf70,17,34),(0xa6144951d4,18,24),(0x2057383e284,18,29),(0x17f18649e370,18,35),(0x5d0f522c1fa,18,43),(0x4725634078e,18,47),(0x4bf456843b4,19,35),(0xe2afb42039a,19,46),(0xa29ad38b90,19,47),(0x8969b724ba8,21,34),(0x6090f6099ec,22,36),(0x3c4e8d3f9cc,23,34),(0xecddae9410,24,25),(0xa67e61add8c,24,34),(0xaa49377858,24,40),(0x1289ac609ada,24,45),(0xf444b6794,25,25),(0x1ae96644174,25,29),(0x36a243ddce,25,43),(0xa96fd3df010,25,44),(0x116d4adc9c4,25,45),(0x65181d15712,25,46),(0x40df5f5d55a,25,49),(0x1176316aa7bc,26,43),(0x699218675e8,26,49),(0xf84c305a210,27,34),(0x90b215bd44,27,44),(0xbe310424088,29,35),(0x286001aaa1c,29,45),(0x7cd0e5fa004,29,49),(0x29f765b8ca4,31,31),(0x13b122807ca8,31,35),(0x2a1a003df38,31,36),(0x7652fecb936,31,44),(0x7faa19496b8,31,46),(0x9e8d6b61a5c,31,47),(0x27fb0cab9da,31,49),(0x1746b94bb95c,32,34),(0x164068b016c,32,36),(0x14495a6c35b0,33,34),(0xe4e2dda4498,33,36),(0xa84d6fe1a86,33,46),(0x32c2ecd17f4,34,44),(0x9b0ca38265e,34,48),(0x4118e0396cac,35,43),(0x1301f5605cb6,35,45),(0x2a044ef0f98e,35,48),(0x4c7963dd2b,39,46),(0x8d165a9b6,40,40),(0x666cfe3819,40,44),(0x10a1fbfd8e1b,43,43),(0x6a2353ae264,43,46),(0x489c0036a80,43,48),(0xb6d65d039b3,44,45),(0x115570e73de,45,45),(0x224470e6bcbc,45,47),(0x12236f21f076,46,46),(0x1d09ff17d6f,46,49),(0x115d117ce384,47,48),(0x1a85f0dcb85c,48,49),(0x1d6e7a5cded7,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 68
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
theorem conclusion : AffineWireTree.Solves t11734 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11734

namespace W113Vega13.C00.N11738
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11738
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11738.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xbee4a1bd208854fc8a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012b020b04]⟩,⟨2,0x4a42a5cd4f726ea638,0x120100111100,[.raw 2 0x37df55f 10 0x12e0222020206012b02]⟩,⟨2,0x7eaab365a0e3d2f34,0x110101012001,[.raw 2 0x35dddfd 8 0x12e020004013002]⟩,⟨2,0x38bc5807446bd4c836,0x1000200111100,[.raw 2 0x1fff55f 25 0x12f020a3405330530052e052c0f2b1422021d061b02100f15]⟩,⟨2,0x6ac7ce97fe3f33e902,0x110102011000,[.raw 2 0x35dfd7f 23 0x12e02053405320a30052c0a24021b02190415020e0f13]⟩,⟨2,0x32d9f4dce4e6af9728,0x1000100211100,[.raw 2 0x1fdfd5f 29 0x12f020a3405330530052e052c142b1e231e22021e021d061b0a0b1419]⟩,⟨2,0x4298c4b8ab3b256e1e,0x120101011000,[.raw 2 0x37ddd7f 10 0x12e02012b0222020206]⟩,⟨2,0x1d01a645eb6b2fc91e,0x1001010102110,[.raw 2 0x1f777d7 8 0x13002012e020004]⟩,⟨2,0x4b80e057663400b89e,0x100102111000,[.raw 2 0x37df57f 18 0x1340130012e012c012b02220c012b020204]⟩,⟨2,0x78a92aef52b14067e,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04012f02]⟩,⟨2,0x48031f63d9135676a0,0x1021010100111,[.raw 2 0x1f777d5 10 0x12b0222020206012e02]⟩,⟨2,0x477f8726b0cfacf4a,0x1001010201110,[.raw 2 0x1f77f57 14 0x13002012e012c012b022202000a]⟩,⟨2,0x1b32638462b6a8fb94,0x1001011200011,[.raw 2 0x1f75ff5 18 0x1340130012c022b02220a012e0222020206]⟩,⟨2,0x320f02975f66ea3706,0x100101011002,[.raw 2 0x37ddd7f 10 0x13402012b0222020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11738.length) := [(0xae4b0501d3bc7504fa,2,39),(0x2c39dd237418bd5018,2,42),(0x30bd4fbe23061b970,4,39),(0x55a51676c39e9d88b8,13,13),(0x975e2a71cd19d1083a,13,48),(0xb71f0279c3a3924f28,13,51),(0xe02d31ee3e5113b5f6,13,52),(0xc8a73e16fd88247d54,14,14),(0x1e82ea35bc85d9a4498,14,35),(0xe02d31ee3e5113b5f6,14,43),(0x146434af765f4cd2b44,15,48),(0x1152a1d030d8e14ed5c,15,52),(0xc573e80e0759c9460,16,16),(0x367407698146753798,16,26),(0x2dd6a05013b78dcd8,16,29),(0xbbc103a80d1205cd44,16,33),(0xac89340a354f40f18e,16,48),(0x4657412fe9b6061b8,18,51),(0x4305e788756a988f08,19,29),(0x30ec633d45d6521258,20,27),(0x9b14835684c5d4526,21,42),(0x1de53231cdda138,22,42),(0x32872e44f1d21ec238,23,27),(0xe57a84708b7f931ec,23,36),(0x7377068b2bd13f7554,23,44),(0x56cd58b77d953c7200,24,25),(0x51ead1293e35363bc,24,29),(0xc512a2e38fa474210,24,30),(0x192a0ce8a1155e44c8,24,45),(0x4dfb41acf82b8d4fe0,24,48),(0x86d40669b131539dca,24,52),(0x2a0d8887e4f7b562c8,25,25),(0xa1b31677e1bcd57808,25,44),(0x404f0341a86551e21c,26,29),(0x268efc25274c0baf0c8,26,34),(0xb8f50c1851ddf2b6e,26,41),(0x16b652342d3cc1b5260,26,45),(0x8b7e9e2f9c84d0820e,26,48),(0x2a192b2679a25e150e,26,51),(0x1dc0a335f7419169326,26,52),(0x2eac0b05b3b163b898,27,27),(0xdbfbc7147c4ca0c7c,27,28),(0x3131c5584f40c0c1b8,27,30),(0x119adfb085e585161c,27,31),(0x549a1aae64c0690d66,27,52),(0x2b93141bae275813d0,29,29),(0x70c64aae82411a149c,29,30),(0x74c8571808afa45c4,29,31),(0xb2d32f17a27bdb562,29,39),(0x93503798b1dafba83e,29,52),(0x69f9d6299e7a026ecc,30,34),(0x92aa112f1aa0975c4c,31,34),(0x6446991748f82cfe2,31,41),(0x1373b8e0fd22ae89bf4,32,36),(0xd6a6b5f12bfd6a4a70,33,36),(0x512e9569625751828,33,45),(0x20513b794215fd77ddc,33,51),(0x26743addc23e5ca92a8,33,52),(0x7b97b026ca2c8c7ca2,34,38),(0xa29bdc5db66f7f53c,34,39),(0x4582fa144132230894,34,40),(0xafc3dad74655dde2a,34,41),(0x35706d5637dc14d70,35,38),(0x195640ab8e027a47f2,35,42),(0x4214046697def8f58e,36,38),(0x81278cc0a6c5f028c,36,41),(0x14901c87511b89a4ae,38,46),(0x23b34df252cfb5a93a,38,52),(0xbe750ca6bff99657d,39,44),(0x8dcfdd5be2b15f511,39,46),(0x46534dae5d3da11db1,39,51),(0x11efc6ef732f8c10bd,40,46),(0x19569850d29dee3ccf,40,51),(0x5b69bc813779735b,40,52),(0x6d33134cd241cb129,41,44),(0xaac9fc0db1b3c55e2,41,51),(0x33f3bfed16428048b9,42,47)]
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
theorem conclusion : AffineWireTree.Solves t11738 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11738

namespace W113Vega13.C00.N11739
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11739
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11739.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x116a0f2c5a3350ea5158,0x1001000112001,[.raw 2 0x1f7f5fd 21 0x1320205340f300f2e052c0a24061f021b020d1411]⟩,⟨2,0x63aace8a9e09ce173050,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012b020b04]⟩,⟨2,0x21c60411345f485e0906,0x1001010102110,[.raw 2 0x1f777d7 8 0x13002012e020004]⟩,⟨2,0x1f78bbf369c8b1c49ee6,0x120100111100,[.raw 2 0x37df55f 10 0x12e0222020206012b02]⟩,⟨2,0xcc97f165e49fdd901e0,0x120101011000,[.raw 2 0x37ddd7f 8 0x12e020134020004]⟩,⟨2,0xf98778bb0c35b4b6a92,0x1001012100111,[.raw 2 0x1f777d5 25 0xa320a300a2c052b0a24021f021b02190215020e0f15012e02]⟩,⟨2,0x56f5b13ebab029b7a196,0x1002000111001,[.raw 2 0x1fff57d 23 0x13202053405330a300a2e052c0a24021d061b020e0f13]⟩,⟨2,0x8d12f93503b8c3db3c,0x100102111100,[.raw 2 0x37df55f 21 0xa3205300a2e142c041f021e021a02111911012b02]⟩,⟨2,0x2856999f3b1bc3f0776,0x1001002110001,[.raw 2 0x1f7f5fd 25 0x132012c012b0605340f300f2e052c0a24061f021b020d1411]⟩,⟨2,0x7fe6bfda0022350988,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b02012e0222020206]⟩,⟨2,0x91a8800b0be9f0e01d4,0x110112001110,[.raw 2 0x35d7f57 25 0x5340f300f2e052c0a24061f021b020d14110132012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11739.length) := [(0x8247d365002d57fa5348,11,13),(0x1c6ac9853016c77e9340,13,13),(0x2574b7cd47cb6ec1c60,13,25),(0x157c3ae5e12ee6344374,13,31),(0x113457291cc2806121cd8,13,35),(0x3563349cc5d45dbf6088,13,48),(0x1dc76b9ecd514cd28a14,14,14),(0x2a84f563aba830d496dc,14,18),(0x295643bc0632c0aa5e0,14,25),(0x38aabd95e8d77f8ec850,14,31),(0x1138d8625a406a2892e,14,39),(0x34d432650be6f4944404,14,43),(0x37dde70b1c1b53a85ff6,14,50),(0x2dbb9aeab6e4bd62288,15,31),(0x24920030b0bf006f0e58,16,26),(0x2eeb7a9d7b4f6c34b014,16,33),(0x1b5072bca8bc4a26f18,17,29),(0x172db765f577835c47aa,17,50),(0x7d2ab52fe9e8b759e7de,18,47),(0x866db128d7988fa9d3a,18,52),(0x5bb7e5e70926071d5b8,19,26),(0x86da3622c616f2da554,19,29),(0x146b48de9b76fe75309c,19,33),(0x10ae8e5e64ac961ecb5e,19,44),(0x847b34bd7330d242e24,19,52),(0x12490018585f8037872c,21,36),(0x2961bc41fd1de1d40df4,24,25),(0x10dcdcfd538c797688f0,24,27),(0xc64fc344a82363eb79c,24,29),(0xe131ad6249f4e95bccf0,24,34),(0x12c23c1bf6d044945e05c,24,36),(0x295e7a2e39b3a3e3a7e,24,44),(0x1dbec2ef76e076c0f78,25,27),(0x2cc1488ce3ef03c51d4,25,29),(0x4e5002b9ea50cb514bc,25,33),(0xfebca74934a3090a5b8,26,29),(0x1d7e3eaa843f5dca6c64,26,36),(0x4f72c2fd4d9cf96fc98,26,39),(0x448a500ee33c7c2bd9fe,26,45),(0x1cd08979cd9f50d8736,26,46),(0x96db78935af558836a54,26,51),(0x3401f1ae3f568c50a97c,27,36),(0x5ff75fb5396cf82fc72,27,42),(0x6b846899e950b698926a,27,44),(0x2e148dc17b089d64e8a,27,52),(0x16bb96fea6e77a173386,28,44),(0x25f2087ffed5598e4590,28,46),(0x32ec490c8bb227357a12,28,47),(0x3cfc693d3441cdc7b58c,28,51),(0x1ec54d8e448bc558b920,29,29),(0x1a07971a357aef15ed0,29,32),(0x3ee384a938f6db48,29,39),(0x249f968dc095d939a12,29,41),(0x24af2bfba41fb123862c,29,52),(0x4f31f76995c021465fe2,30,44),(0x3038ee4b86bc0993d9e4,30,46),(0x5364e6281ce13ed5b8e6,30,47),(0x6d3ce688c4d335f4830,31,47),(0x51015294fbb92e987d5e,31,52),(0x17a67f6dea95a80973000,33,36),(0x15fc4fe0777467ac10ee,33,46),(0xa4742d200e1cec58e436,33,51),(0x12490018585f8037872c,34,38),(0xe83bc7afdd3a2cbb974,35,39),(0x1720a5045c08594f18cc,36,38),(0x8045e85cbf86e5d7b36,38,50),(0x4a3b51c8423fed9adc2,38,51),(0xf7870e9f1113420c8d0,39,44),(0xc90f989d419b188a50d,39,46),(0x3c9c8ddcd2c64081e02,39,47),(0x52079914cd052b805f7,39,48),(0x1202706af965112d526c,39,51),(0x154ea5f5bbd1ee0536f1,39,52),(0xbd6d5a68dd84ed27c0c,40,46),(0x7f2c0ea48a2d70d84fb,41,44),(0x123409b47e45950aef7f,41,51),(0x84b06aeab0f9ce08e9b,42,47),(0xf6566061154f1009e94,42,52)]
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
theorem conclusion : AffineWireTree.Solves t11739 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11739

namespace W113Vega13.C00.N11740
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11740
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11740.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x165be64a66892f3e0,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12d020133020704]⟩,⟨2,0x152c3fec34cf822a0,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013302]⟩,⟨2,0x19e7a8ec1c898dbee,0x1001010111002,[.raw 2 0x1f7757f 6 0x13102013302]⟩,⟨2,0x3d03ccb7407e64b76,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012b020b04]⟩,⟨2,0x49eda8ce2a0f00ea,0x120100111100,[.raw 2 0x37df55f 10 0x12e0222020206012b02]⟩,⟨2,0x846152411f0e2336,0x110102001110,[.raw 2 0x35dff57 14 0x1330130012e060131012c012b06]⟩,⟨2,0x7988f5e17476a040,0x110101002110,[.raw 2 0x35ddfd7 10 0x1330130012e06013102]⟩,⟨2,0x1457e2e4fb1872172,0x1001000111002,[.raw 2 0x1f7f57f 8 0x132020133020704]⟩,⟨2,0x892343ade32c6d6c,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302013102]⟩,⟨2,0x6dc33f18610f7276,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04012f02]⟩,⟨2,0x70677e92eff1ac15,0x110102011000,[.raw 2 0x35dfd7f 25 0x12e020a320a300a2c052b0a24021f021b02190215020e0f15]⟩,⟨2,0x54b59e63b051ac5e,0x110101012000,[.raw 2 0x35dddff 10 0x12e0201330131013006]⟩,⟨2,0x8ad17ac6afc2fbd5,0x120101011000,[.raw 2 0x37ddd7f 10 0x12e02012b0222020206]⟩,⟨2,0x59f9784198201e94,0x110110201110,[.raw 2 0x35d7f57 18 0x1330130012e022202070a0132012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11740.length) := [(0x41175ae54a3e00a98,4,19),(0x50fe35f6e12652c0,4,39),(0x86ab9dc3eee527f34,11,13),(0x8b973d76aab66850,13,13),(0x4ba8024b3969c04c,13,25),(0xb3e524205fbd9560,13,29),(0x7b1684725ae78ac08,13,35),(0x6fed281323e36b5e,13,39),(0x46a2a592c36d4ab53,13,46),(0x7cd983a0dfc435588,13,50),(0xe41f78ab85684b44,14,14),(0x150c2bc7f1bde88,14,25),(0xb97b4ad2347cf480,14,29),(0x1537e496384a2ea8c,14,43),(0x21362758e83b48a1c,15,31),(0x628dcfbc9b71d00,15,34),(0x645ffcf86a062a4c5,15,46),(0x39d777936182afbcc,15,48),(0x4abc4cb37af8bffd4,15,50),(0x3314863c6ab4f967c,16,26),(0x73c9ab4c305b6cb4,16,33),(0xde3d04554ac1b8a7,16,46),(0x63f93ee67e9c86270,18,35),(0x3f7bfa65843939174,18,47),(0x4b08feac4a8ec01fc,19,35),(0x28c9512c228215d06,19,47),(0xd72fae5387d23210,20,34),(0x2da1dadb78cd1ccc,20,35),(0xc0976fa286a8445e,20,44),(0xc0976fa286a8445e,21,43),(0x427950685ad086b74,22,34),(0x667741b12c6d2bfdd,23,46),(0x652a5edd0cec8768,24,25),(0x1e1c6e9bf11fbd128,24,34),(0x691ed5a60e418374,24,36),(0x1c63e1b67616a9d8,24,39),(0xc52fcc510ec404a,24,40),(0x715df0f0b30a349c,24,42),(0x972e7de50fb602bb8,24,45),(0x14be96ca44d918a7c,25,26),(0x3513bddea3e2f094,25,27),(0xcb7186e007ba67c8,25,29),(0xfe337b278d1cc606,25,43),(0x20862cf11e5bc4872,25,46),(0x5761f2d45715a08c4,25,49),(0x10c683adcb93066,26,34),(0x3331aa5737d94174,26,36),(0x1e0fe9772500b7323,26,46),(0x45a53ba2ad2e0bed8,26,50),(0x286cb245ecd890c2,27,42),(0x39bd89f801ae3df4e,27,44),(0xbf22bdc1592f5e30,28,34),(0x206601c5f76dc3e30,29,29),(0x293df8d7a5ee7021c,29,35),(0x2e87c199a50d10f2c,29,44),(0x50ff046eea9269b78,29,47),(0xefb3177f28d6f990,31,47),(0x932a0b5b7e0a46ee0,32,36),(0x1fcee7f67145bc79a,32,48),(0x451ea621ead752074,32,50),(0x63d884006876536e8,33,34),(0x32ce4e5821e82e0d4,33,36),(0x36dfd09fcb17436fc,33,46),(0x102ba7513164fee56,34,38),(0x83096626bff06b8e,34,40),(0x33e1a96f0500c241,34,42),(0x233893a27cc952a08,35,39),(0xa1145756444cc906,35,41),(0xa11847404e256f9,38,43),(0xb37d18870d32cb6,38,50),(0x229c5fd3637e2a11,39,43),(0x83f9f98a0573d1db,39,46),(0x809ae5a295e54226,39,47),(0xf5a07dcbc6d566e,40,43),(0x9d93aa188cf4d6e,42,43),(0x27b80b3e2e0c7ef0f,44,45),(0x6cfa68a9a295a4d33,49,49),(0x38437d61bf4020427,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t11740 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11740

namespace W113Vega13.C00.N11742
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11742
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11742.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xb16d745c47d36ee,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12d020132020004]⟩,⟨2,0x3349a16452bad54,0x120100111100,[.raw 2 0x37df55f 10 0x12e0222020206012b02]⟩,⟨2,0xafa995d47757f4,0x2100100111100,[.raw 2 0x37df55f 10 0x1330132012f06012b02]⟩,⟨2,0xb40dd3fc3aee85a,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f0201330132012b06]⟩,⟨2,0x4a6053f427d7626,0x110101012000,[.raw 2 0x35dddff 8 0x12e020130020004]⟩,⟨2,0x4a7032f4c2a2766,0x1001020111001,[.raw 2 0x1f7f57d 6 0x13102013202]⟩,⟨2,0x82fd3668baef18,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x30944f28a16a7e2,0x1001010102111,[.raw 2 0x1f777d5 8 0x130020004012e02]⟩,⟨2,0x11a8a0a4aac67ce,0x1001012100111,[.raw 2 0x1f777d5 12 0x130012c012b020008012e02]⟩,⟨2,0x101db708dea69de,0x110121000110,[.raw 2 0x35ddfd7 6 0x13202013102]⟩,⟨2,0x1cc848ed9e856f6,0x110211000110,[.raw 2 0x35f5fd7 8 0x13202012d020004]⟩,⟨2,0x91919ae4cf7446,0x2111011000011,[.raw 2 0x3575ff5 10 0x1330132012b06012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11742.length) := [(0x421a38b80c2689d8,2,51),(0x23ff7f74667e9604,4,25),(0xb55c3228014cbe0,10,51),(0xb6be30769cdc9ac,13,35),(0x1383e247c465dcf6,13,46),(0x1a2d304d315fe966,13,48),(0x1682392eeea88006,13,51),(0x179b69b726fa2cc,14,29),(0x11fa05fe87eb5176,14,43),(0x1062fdd0cbcf1cac,14,45),(0x188e03954d005956,14,48),(0x7e2da63c3766628,14,51),(0xf0779b715895c54,16,35),(0x152cc7638e935ac6,16,46),(0x117d3b40d8c45f8,17,34),(0xda91d558cd8a724,18,35),(0xabe1ab1483ec92a,18,46),(0x882487d829718c8,18,47),(0x35539fb4f50456,18,50),(0x36e4fed2654b7c4,21,43),(0x1db8cad9fc2b24c,22,25),(0x5d8dea3f91e3cb4,22,34),(0xc324e2d28510a36,23,46),(0x45a92c27bacef34,23,50),(0x492289c56b60934,24,25),(0x2dc66cde72a89984,24,34),(0x1caf2d1a153bc5b8,24,35),(0x3bcb0cd06a0144,24,39),(0x67af9814312af2,24,42),(0x27818d0eb242e63a,24,45),(0x3979cb8bd128128,25,26),(0x751683ea312a17c,25,29),(0x1083532ccb51354,25,32),(0xd5b9bfc2850a5cc,25,46),(0x1a363efa4694e60,25,49),(0x4a94f87f8218d88,26,31),(0x1bdc0b59090fc890,26,34),(0x3a536eddedb4560,26,35),(0x5887dca4e9266664,26,36),(0x1148c1cc659c0c0,26,46),(0x8e4fd3fd839ab54,26,48),(0xf17b9447a41fea8,26,51),(0x131c0bd2803b418c,27,34),(0x2ab255a4ed86708,27,44),(0x128e09799c0cce56,27,50),(0x81b0b94f1bdbe38,28,34),(0xa86e70226018b8,29,39),(0x4df86016bb2abe,29,42),(0x3ff0240cd19e34a,29,44),(0x14b7d290d5fe61d6,29,45),(0x40fb87935b48078,29,48),(0xa511a69bb0fdb98,29,51),(0x4bf262ab40f00dc,30,46),(0x7a2e0752d80fd18,31,34),(0x1b3384893e07e15e,31,47),(0x571efc54f24b92e,31,49),(0x29dc9c092abbb978,31,50),(0x12235bdd58260a18,32,36),(0x1e7a77a54382a9bc,33,34),(0x2a7c4e75339ff2c,33,36),(0xbd31b433b70789e,33,46),(0xd76b7411d37110,34,39),(0xebc5459334d41c,34,42),(0x85aed374505568c,35,39),(0x50c2f8bbed4eec,35,40),(0x1f80fe881d85978,35,41),(0x4b4a87ee511e6ab,39,47),(0x7a74750831f5b7,39,50),(0x418f88e5802110,40,43),(0x21fd0b90f6198f,40,47),(0x6254446d9ccca6,42,44),(0x5aae191400a65f0,44,44),(0x38bfdf0d6611ea5e,45,47),(0x149e8998551ef0c6,45,50),(0xde0a8700760f72b,46,46),(0x152e6fd2530ba0d5,47,51),(0x15eed981508c20fd,48,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 84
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
theorem conclusion : AffineWireTree.Solves t11742 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11742

namespace W113Vega13.C00.N11743
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11743
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11743.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x78a58b0dd84a2c6,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12d020533052c0a240a22041f021b020e020d0a001413]⟩,⟨2,0x850c569ddcda676,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012b020b04]⟩,⟨2,0x338aa8f9131510,0x110102011000,[.raw 2 0x35dfd7f 12 0x12e020130012c012b020008]⟩,⟨2,0x149a3798f44619a,0x120101011000,[.raw 2 0x37ddd7f 21 0x12e0205330531052f1422021d02160215040e0f11]⟩,⟨2,0x2aaa779e85aff9c,0x1001020111001,[.raw 2 0x1f7f57d 6 0x13102013202]⟩,⟨2,0x5cc20a1ce1b984,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3f69c96305b3710,0x110121000110,[.raw 2 0x35ddfd7 6 0x13202013102]⟩,⟨2,0xe1f8136f9d830c,0x120100111100,[.raw 2 0x37df55f 10 0x12e0222020206012b02]⟩,⟨2,0x14400f9444f79a8,0x1001010102110,[.raw 2 0x1f777d7 8 0x13002012e020004]⟩,⟨2,0x179887affb5338e,0x1001012100111,[.raw 2 0x1f777d5 12 0x130012c012b020008012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11743.length) := [(0xfb030e8f39ee540,3,13),(0x1e827c24485f1368,11,14),(0x214e18ff8e02c658,11,33),(0x969bf6cc1a3bc0,13,18),(0x9a657a57e45330,13,29),(0x21dbe0287c8917b4,13,35),(0xf5a78d08d47ea9c,13,48),(0x73212f209b2232e,13,49),(0x3585d6dd96242e4,14,18),(0x8a8c082dfd308,14,19),(0x4afec69ce969528,14,29),(0x172792a7fcc0baaa,14,43),(0xb1a4368b730a2cc,14,45),(0x86dcd4348cb727a,14,48),(0x17256301ebd642,15,46),(0xad010de177372c,16,35),(0x508cf7f9de7b8b0,16,46),(0x62fb20c6ce71804,17,34),(0x6fa192ce2ddc150,17,48),(0x10fe65eea6168604,18,34),(0x12171e232063cd8,18,35),(0x95eaecde289c2d8,18,46),(0x148e8ff93797562c,18,47),(0x29ded148a616102,18,51),(0x9d13e43382c350,19,35),(0x5b32fda5e3d6186,19,48),(0x73dfe8d6d23c164,20,35),(0x1aacfc7a51430,21,46),(0x12e0f7cf077a6860,22,34),(0x3e4bc76f892b440,22,43),(0x2f6e42c793f8ab2,22,47),(0x99eeb48aab3bcf4,23,35),(0x94e881b111b690,24,25),(0x1698bee257be335c,24,34),(0x9f1239bfd77c970,24,45),(0x779576aaa2a0638,25,29),(0x226901605c19ad4,25,44),(0x8677a77605d0e32,25,46),(0x860fd9715fec3ca,25,49),(0xe728baea4c8b888,26,34),(0x1681d756b340832c,26,35),(0x392154dca019c464,26,36),(0x576d51f2bf80f02,26,43),(0x23c573a9b5e372c,26,48),(0x36a534b7dcaf06,26,49),(0xe2548943fc4c5f8,27,34),(0x2d0f31d0a0a6ec6,27,44),(0x32a026f2ac6b024,29,44),(0x1544e03682d0d3fe,29,45),(0xa0d503f74ffec2,29,48),(0x2d38a49f3d111fc,31,31),(0x48b65ef9ea2d8c4,31,36),(0x65d9485521e3c6c,31,44),(0x56590cdf8ce4084,31,47),(0x1450e9414f273a1a,31,51),(0x163405ab1a969c08,32,36),(0x42989f27c92006,32,46),(0x1116177ad86d351c,33,34),(0x31b1cef915cf768,33,35),(0x101a4244a1572c5c,33,46),(0x102536c22ebc68a,34,38),(0x1cf873c0da3eac6,34,42),(0x3da73b11d8ca94a,35,39),(0x121f942a6ef4ddb,38,45),(0x501534d91af94d,39,44),(0x6437d59772b7d9,39,46),(0x1aa7e5185a1823,39,47),(0x3ff8c53aeee361,39,51),(0x205a6f396725d31,41,46),(0x1e1231a5a149c0a,42,44),(0xe1b363076303c3,42,51),(0x1d07c7a157d0af68,43,47),(0x3310676137b501b,44,51),(0x14f3f207b05eeacc,45,47),(0x1a82b20f1c24fd68,45,51),(0xe7d34fadda15dcc,46,47),(0x228a0aedbe948834,47,48),(0x101d919c6e80aec0,48,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 83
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
theorem conclusion : AffineWireTree.Solves t11743 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11743

namespace W113Vega13.C00.N11747
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11747
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11747.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xabd323817108c4,0x110201000110,[.raw 2 0x35fdfd7 10 0x13202012d0207020006]⟩,⟨2,0x81d9a91c45c3a,0x1001210111000,[.raw 2 0x1f7757f 10 0x12d0207040132020004]⟩,⟨2,0x13472c36230d32,0x110201000111,[.raw 2 0x35fdfd5 10 0x132020004012d020704]⟩,⟨2,0x3b7a292e0df0a6,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x5f4e9fafd84688,0x120101011000,[.raw 2 0x37ddd7f 10 0x12e02012b0222020206]⟩,⟨2,0x7db20e31f59a5e,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d02012f020204]⟩,⟨2,0x2df422a52d678c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13002012f02]⟩,⟨2,0x12a39ce957b9ce,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1e110074536bb6,0x1001210111001,[.raw 2 0x1f7757d 10 0x12d0207020006013202]⟩,⟨2,0x217cba6390bcf4,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,0x13ddae63a3edf2,0x110211000011,[.raw 2 0x35f5ff5 10 0x12f022404012d020204]⟩,⟨2,0xf2b84689ff3b6,0x1021010100111,[.raw 2 0x1f777d5 10 0x12b0222020206012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11747.length) := [(0x4e672002c0ba34,0,29),(0x4ed40691ed9bc0,0,40),(0x306faa271bcce8e,2,47),(0x1fe444a5963e664,3,13),(0x5ac19e5e43b89a,3,49),(0xb9f571fc666444,4,18),(0xb06eeb74041ac10,4,47),(0x58c5b735ac3090,11,33),(0x736a2724f5e26c,11,44),(0x1351baaa03b57c,13,14),(0x1ba0fc8854e34dc,13,35),(0x783839bb1baa4e,13,46),(0x22f101700f3c98,13,48),(0x71fc6c640fe80,14,34),(0x3836676203d4b8,14,35),(0xbcb21fde0885a,14,47),(0x11ace5af596f2a0,14,48),(0x5159a9b4cfa432,16,46),(0x1378e34aba9d70,16,50),(0x1da0f73ff385e24,17,34),(0x461a930a79e750,17,45),(0x498ddc1a68544,18,25),(0xbbe4e4c20e414,18,44),(0x550b5fdb9cba94,18,46),(0xbbe4e4c20e414,19,50),(0x365846bc54d134,20,35),(0x21906641efe03dc,21,35),(0x340eb99311a816,21,45),(0x1a70898eb62950,21,47),(0x328ce857b18e20,22,22),(0x447afc62920734,22,36),(0x840f6fb7f3812,22,43),(0xaa6198c4bcd158,23,36),(0x2ef8a58a18f6e4,23,45),(0x271b53f5a84734,24,24),(0x181e1bbf3c0d90,24,31),(0x153617ae46e4550,24,34),(0x142c178447e9c,24,36),(0x11a492276cb9a6,24,40),(0x5b6a37f3e419a2,24,45),(0x120d9c49565446,24,47),(0x14ca4becd98d3c,25,25),(0x47b980c3a5fc8,25,29),(0x21ad3f6388ddcc,25,33),(0x98ec45fe1fb84a,25,43),(0x10720e673a41564,25,46),(0x1ef70daedaea9a,25,50),(0x6aa62a78b7d668,26,36),(0x22c3bee22ba674,26,46),(0x1fabbc975155d0a,26,48),(0x1d6367c02a1ba76,26,50),(0x31609f06b6260,27,34),(0x116bfc4f69495c,28,36),(0xbd635ac86b797c,29,35),(0x1e21e7bec505ea,29,44),(0x2dfdb4967e2d9d4,31,34),(0x22d7f89ed292b8,31,36),(0x12ec1ed2c2238e0,32,34),(0x3dbf0f99627bfa4,32,36),(0x14468040791f1f0,32,45),(0x676259293c3a88,33,34),(0x102ba8ec7321a68,33,46),(0xd11564c77a374,33,48),(0x23668d5573db58,35,39),(0xcc6ebb17710918,35,43),(0x21d292005cb0756,35,49),(0x147fc599b79885,39,46),(0x17b27a791b8dc42,43,43),(0x589b1c99fe0f93,44,44),(0x1af823b7918682e,44,45),(0x1be79b01a738c24,44,47),(0x334998e00cc056,45,45),(0x23a5435655f566a,46,46),(0x11a0ea9221dd06d,46,48),(0x1191433843b3f3b,46,49),(0x25d2315bd6df9fc,47,50),(0x10ea76b86e79e53,48,48),(0x1458b40ed138bb6,49,49),(0x2a1e6dfe331198,49,50),(0x461f18839e46e2f,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t11747 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11747

namespace W113Vega13.C00.N11750
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11750
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11750.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,2638,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12d02012f0224020206]⟩,⟨2,38054,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2dea7,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d02012f020204]⟩,⟨2,0x23798,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x1f6d7,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13002012f02]⟩,⟨2,35788,0x120101011000,[.raw 2 0x37ddd7f 10 0x12e02012b0222020206]⟩,⟨2,0x29c57,0x110101012000,[.raw 2 0x35dddff 10 0x12e0201340133012f06]⟩,⟨2,20296,0x120100111100,[.raw 2 0x37df55f 10 0x12e0222020206012b02]⟩,⟨2,27045,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013002]⟩,⟨2,26481,0x1001010102110,[.raw 2 0x1f777d7 10 0x134020133012f012e06]⟩,⟨2,0x19cdf,0x1001010102111,[.raw 2 0x1f777d5 10 0x1340133012f06012e02]⟩,⟨2,29013,0x1001012100111,[.raw 2 0x1f777d5 14 0x1340133012f012c012b0a012e02]⟩,⟨2,4430,0x1021010100111,[.raw 2 0x1f777d5 10 0x12b0222020206012e02]⟩,⟨2,77362,0x112011000111,[.raw 2 0x35f5fd5 8 0x12f020204012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11750.length) := [(804,0,0),(2549,0,1),(3793,0,2),(1742,0,3),(2120,0,4),(4330,0,5),(4140,0,6),(1733,0,7),(3369,0,8),(3083,0,9),(2918,0,10),(2370,0,11),(2395,0,12),(1471,1,1),(3324,1,2),(2535,1,3),(2081,1,4),(3323,1,5),(2633,1,6),(2682,1,7),(3718,1,8),(3088,1,9),(3307,1,10),(3095,1,11),(2270,1,12),(1477,2,2),(3809,2,3),(2569,2,4),(2063,2,5),(1095,2,6),(3558,2,7),(3049,2,8),(3139,2,9),(3655,2,10),(0x97a2f,2,11),(2580,2,12),(0x54265,2,35),(0xbec24f,2,36),(0x9c047,2,45),(0x4d772,2,47),(0x217bcf,2,52),(869,3,3),(2706,3,4),(4298,3,5),(4793,3,6),(1773,3,7),(2598,3,8),(2777,3,9),(2605,3,10),(2231,3,11),(2905,3,12),(1403,4,4),(4346,4,5),(3674,4,6),(2223,4,7),(2701,4,8),(3203,4,9),(3137,4,10),(1645,4,11),(3185,4,12),(0x5407d1,4,47),(79314,4,50),(0x241db6,4,52),(903,5,5),(2558,5,6),(4082,5,7),(1708,5,8),(1981,5,9),(2746,5,10),(3093,5,11),(4197,5,12),(812,6,6),(4113,6,7),(2312,6,8),(2582,6,9),(3590,6,10),(2198,6,11),(3998,6,12),(912,7,7),(3473,7,8),(3254,7,9),(2783,7,10),(2295,7,11),(2434,7,12),(2006,8,8),(3427,8,9),(2644,8,10),(3723,8,11),(2297,8,12),(1893,9,9),(2402,9,10),(3726,9,11),(2508,9,12),(1281,10,10),(3410,10,11),(2977,10,12),(0x7563b,10,35),(2142,11,11),(1599,11,12),(0x8ab4a,11,49),(0x19e541,11,51),(1810,12,12),(0x33b47,12,51),(0x3fb06,13,35),(48163,14,26),(0x27857,14,35),(0x20b44,14,44),(0x1f2c1,16,46),(90282,16,51),(76002,18,24),(0x8fafa,18,34),(0x8150a,18,46),(98475,18,49),(0x1fcc7e,24,35),(0x181f9a,24,36),(0x2eccf,24,45),(0x44ec2,24,46),(66427,24,50),(0xa683a,24,52),(0x1f4bb,25,46),(0x3d44a,25,51),(0x1d24c9,26,36),(0xb280e,26,45),(0x640be,26,48),(37895,29,35),(0x45684,29,36),(0x45132,29,44),(14947,29,47),(0x746b7,29,50),(0x7764a,29,52),(0x12d3e7,31,34),(0x13a573,34,36),(0x2aace2,34,44),(0x23784,34,50),(0xbc8fc,34,51),(0x226a6a,34,52),(0x18154d,35,43),(0x6dc67,35,49),(0x122b2a,35,51),(0x6346b7,36,46),(0x18ebd3,36,49),(0x12c891,36,51),(13188,42,44),(0x6f35b,43,44),(0x5ec57,43,51),(0x8fdea,44,44),(0x5ae36,44,45),(0x1e3444,44,46),(0x6224c,44,51),(0xed623,45,46),(0xa76bf,45,49),(0xd5f84,45,51),(0xdbb6f,46,46),(4408,46,48),(42272,46,49),(0x116603,47,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(52,![6,9,4,9,-9,11,0,4,-9,-40,17,-4,11]),(30260,![2,-4,-3,-2,-1,2,-1,4,4,0,1,-3,-3]),(834,![27,-3,-10,-9,36,-40,1,21,7,32,-37,17,-13]),(316,![11,32,-40,-24,23,16,21,-22,3,-20,-14,-21,9]),(130,![37,14,-10,33,21,-40,-33,37,-13,-17,1,27,14]),(2017,![14,1,-40,-12,5,-3,-13,8,31,22,-4,-19,-14]),(630,![3,-18,-33,21,25,19,18,-2,-33,-9,1,-40,33]),(372,![20,21,-15,6,40,-33,28,-1,-30,-2,-28,-1,24]),(57133,![1,0,3,2,0,0,-2,0,-3,-1,1,4,0]),(367,![6,-2,26,16,1,-2,-18,-4,-33,-6,13,40,0]),(636,![16,-11,-40,35,3,4,-32,9,-10,7,23,-19,14])]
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
theorem conclusion : AffineWireTree.Solves t11750 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11750

namespace W113Vega13.C00.N11752
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11752.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1fb9777,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x9defb41,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13002012f02]⟩,⟨2,0x11a36718,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d02012f020204]⟩,⟨2,0x84c8084,0x1001200111000,[.raw 2 0x1f7f57f 26 0x12d021e351e34052f1e2c01294624221f0c1b0c1a180e019615]⟩,⟨2,0xe94ba04,0x120101011000,[.raw 2 0x37ddd7f 21 0x12e0205350534052d0a22021a02160215040e0f11]⟩,⟨2,0x21c3fa5,0x110211000011,[.raw 2 0x35f5ff5 10 0x12f022404012d020204]⟩,⟨2,0x4c06855,0x112011000111,[.raw 2 0x35f5fd5 8 0x12f020204012d02]⟩,⟨2,0x5eedae,0x1021010100111,[.raw 2 0x1f777d5 21 0x5350534052d0a22021a02160215040e0f11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11752.length) := [(0xc3540,0,0),(0x186ad6,0,1),(0x186ad0,0,2),(0x186ad3,0,3),(0x186a9a,0,4),(0x186b10,0,5),(0x186a8c,0,6),(0x186ad1,0,7),(0x186ad4,0,8),(0x186acb,0,9),(0x186aa7,0,10),(0x186a60,0,11),(0x186a9a,0,12),(0xc356a,1,1),(0x186a38,1,2),(0x186a97,1,3),(0x186aba,1,4),(0x186b36,1,5),(0x186a9e,1,6),(0x186af9,1,7),(0x186b3a,1,8),(0x186a99,1,9),(0x186ad9,1,10),(0x1869dc,1,11),(0x1869a8,1,12),(0xc35c2,2,2),(0x186af1,2,3),(0x186b40,2,4),(0x186995,2,5),(0x186afd,2,6),(0x1869e5,2,7),(0x1869bb,2,8),(0x186afe,2,9),(0x186a44,2,10),(0x186c5d,2,11),(0x186cd6,2,12),(0x14e08bc4,2,48),(0xc3563,3,3),(0x186ae1,3,4),(0x186a7a,3,5),(0x186ada,3,6),(0x186a8c,3,7),(0x186a7c,3,8),(0x186aa9,3,9),(0x186aad,3,10),(0x186b2e,3,11),(0x186b47,3,12),(0x160d0cb56,3,34),(0xd7c2720,3,48),(0xd2f66b4e,3,49),(0x43649479,3,50),(0xc355f,4,4),(0x186a87,4,5),(0x186a9c,4,6),(0x186a8f,4,7),(0x186a17,4,8),(0x186b0d,4,9),(0x186a85,4,10),(0x186b64,4,11),(0x186bfa,4,12),(0xc35f6,5,5),(0x186a83,5,6),(0x186b95,5,7),(0x186c07,5,8),(0x186a51,5,9),(0x186b36,5,10),(0x1868c4,5,11),(0x186828,5,12),(0xc3569,6,6),(0x186abd,6,7),(0x186a92,6,8),(0x186ac9,6,9),(0x186ab4,6,10),(0x186b05,6,11),(0x186b18,6,12),(0xc359f,7,7),(0x186ba7,7,8),(0x186a74,7,9),(0x186b08,7,10),(0x186977,7,11),(0x1868dd,7,12),(0x8d2bbe07,7,46),(0xc3618,8,8),(0x186a3c,8,9),(0x186b55,8,10),(0x1868f3,8,11),(0x186806,8,12),(0xc3579,9,9),(0x186a8d,9,10),(0x186b42,9,11),(0x186b93,9,12),(0xc3575,10,10),(0x1869f7,10,11),(0x1869a9,10,12),(0xc36d4,11,11),(0x186e82,11,12),(0xc3801,12,12),(0x1c159fac,12,35),(0x64ab464,12,46),(0x3b32a6da,13,35),(0x5bdb8a,13,44),(0x57fe2d0b,14,35),(0x37e7d79,14,44),(0xe6011c0,14,49),(0xef1ef92,15,35),(0x78e4079,18,49),(0xf1aa9ff,19,44),(0x2107821a,19,46),(0x1b1fbcd5,21,35),(0x13c97b7,23,46),(0x92c7c18,24,45),(0xfd4621,25,25),(0xb897897,25,26),(0x1898fc0,25,29),(0x689053c,25,31),(0x5dbdf65,25,36),(0x38b66bd,25,44),(0x35458713,25,45),(0xbede986,25,46),(0x70df5c1,25,49),(0xa4573bb,25,52),(0x72f155a0,26,36),(0x148a57,26,45),(0x58d1640d,26,47),(0x2c2a77e4,26,48),(0x87a51a4,28,45),(0x63849cb,29,44),(0x4dd01110,31,34),(0xd285d89,31,46),(0x284da328,31,52),(0x1cddbbdd,31,53),(0x5996803,32,35),(0x76b8944,32,45),(0x1a661264,33,36),(0xa87b8c,33,46),(0x74dd505,33,48),(0x1c67ce1,34,39),(0x395a57cd,34,44),(0xd01bcd84,34,45),(0x419e853,34,47),(0x45cc4e0,35,42),(0x185def64,35,48),(0x256f1eb2,35,49),(0xb0dd8d6a,35,51),(0x42e2f1cb,35,53),(0x6246e29d,36,51),(0x22302de,36,52),(0x58290c08,36,53),(0xe19843,39,49),(0x5088b0,39,52),(0xd4c4658,43,49),(0x14e63d52,44,44),(0x16d7404d,44,47),(0x10c796ca,44,52),(0x343b1445,44,53),(0x10015ec8,45,45),(0x855e6f0,45,50),(0x543b6878,45,51),(0x199f28d0,45,52),(0x330e0037,45,53),(0x5ee58316,46,46),(0x46467b32,46,48),(0x4d46c6b4,46,49),(0x445cb5fa,46,50),(0x10dc22ae,46,52),(0x9f9c656,47,49),(0x8f03e1da,47,52),(0x104eb570,47,53),(0x2b223ab7,48,51),(0x1480bbef,49,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x275a918,![0,1,-1,0,2,1,-2,3,1,0,-1,0,-4]),(0xbaa55,![2,8,-17,-4,-8,20,-3,14,20,-6,8,-30,-40]),(0x1f590a6,![3,-4,1,2,-1,0,2,2,0,-4,-1,-2,2]),(0x334499,![3,1,-1,2,4,-1,1,1,-1,1,-3,1,-2])]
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
theorem conclusion : AffineWireTree.Solves t11752 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11752

namespace W113Vega13.C00.N11753
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11753
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11753.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,53535,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x2558d,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13002012f02]⟩,⟨2,56044,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12d02012f0224020206]⟩,⟨2,0x5b4b1,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d02012f020204]⟩,⟨2,0x49231,0x120101011000,[.raw 2 0x37ddd7f 10 0x12e02012b0222020206]⟩,⟨2,63942,0x110211000011,[.raw 2 0x35f5ff5 10 0x12f022404012d020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11753.length) := [(11855,0,0),(22797,0,1),(23283,0,2),(22800,0,3),(23160,0,4),(23632,0,5),(24253,0,6),(24018,0,7),(23234,0,8),(21832,0,9),(22840,0,10),(22740,0,11),(23490,0,12),(11287,1,1),(23226,1,2),(23721,1,3),(22803,1,4),(23497,1,5),(22974,1,6),(23775,1,7),(23231,1,8),(23421,1,9),(23473,1,10),(22999,1,11),(23453,1,12),(0x439bf0,1,46),(10888,2,2),(24667,2,3),(23703,2,4),(22435,2,5),(21547,2,6),(22479,2,7),(23033,2,8),(25486,2,9),(23656,2,10),(23086,2,11),(23789,2,12),(0x8dacb,2,36),(0x1515f4,2,45),(11188,3,3),(23004,3,4),(23460,3,5),(23870,3,6),(23156,3,7),(23253,3,8),(22562,3,9),(23171,3,10),(24053,3,11),(22546,3,12),(0x43ce2e,3,34),(11413,4,4),(23609,4,5),(23998,4,6),(23874,4,7),(23190,4,8),(22316,4,9),(23090,4,10),(23064,4,11),(23422,4,12),(0x527cb7,4,35),(11470,5,5),(22855,5,6),(22746,5,7),(23324,5,8),(23784,5,9),(23279,5,10),(23054,5,11),(23394,5,12),(11424,6,6),(23123,6,7),(23217,6,8),(23612,6,9),(22984,6,10),(22336,6,11),(24014,6,12),(11212,7,7),(23270,7,8),(23546,7,9),(23092,7,10),(23156,7,11),(23380,7,12),(0x8148b,7,46),(11665,8,8),(23283,8,9),(23293,8,10),(23070,8,11),(23293,8,12),(11379,9,9),(23534,9,10),(24364,9,11),(22262,9,12),(11720,10,10),(23590,10,11),(22876,10,12),(0xc7601,10,35),(11646,11,11),(23446,11,12),(0x9bcdb,11,46),(11496,12,12),(0x56238f,12,35),(0x35f2c,13,46),(0x18785a,14,35),(98978,16,26),(69985,16,51),(0x50852,17,35),(0x2cf30,19,46),(0x200d4,20,44),(7345,22,44),(3806,22,45),(1238,22,48),(46841,22,49),(62214,22,53),(0x31352,24,31),(0x281e7,24,35),(0x4f86a,24,36),(8173,24,39),(0x4b3eb,24,44),(0xb1321,24,45),(0x61c08,24,46),(0x7a02f,24,53),(0x2b2e1,25,26),(6938,25,29),(45698,25,31),(2166,25,34),(0x46967,25,44),(66514,25,46),(0x3ace4,25,47),(0x2b6c6a,26,36),(0xc958f,26,45),(0xab9fc,26,47),(77860,26,53),(0x21659,29,35),(0x7d7eb,29,44),(59590,29,45),(0x1efa9,29,53),(0x23ff35,31,34),(0xa569b,31,49),(0xce77f,31,52),(0x26aa7,32,44),(0x1cd6cf,34,35),(32311,34,39),(0x125963,34,44),(0x3fc99d,34,45),(0xcb80f,34,49),(0xbf017,34,53),(0x1e8ce1,35,45),(0x106589,35,48),(0x4fe1d,35,49),(0x21a852,35,51),(0x157c69,36,44),(0x4ff9da,36,46),(0x119375,36,49),(0xf835e,36,51),(0xdf5bc,36,52),(42401,39,49),(19460,39,52),(3617,40,49),(0x9d935,43,49),(0x516f0,43,53),(0x6b163,44,52),(0x6b7cd,45,45),(0x5cb28,45,46),(0x1ecbe8,45,49),(0x284a4a,45,52),(0x11daf9,46,46),(0x10b47f,46,50),(0xb37c9,46,53),(0x111776,47,52),(97128,49,50),(0x13019d,49,53),(0x99a21,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(54,![37,27,-38,-1,33,-27,-9,-40,-1,21,-7,-1,6]),(815,![7,30,-13,-6,40,-2,-24,21,1,8,-11,13,-37]),(1298,![15,-4,30,20,29,-40,6,-14,-38,10,-26,35,28]),(162,![40,-2,-30,-12,21,-2,25,2,2,-32,-19,-24,16]),(1075,![4,-16,-40,34,5,-8,-29,1,-2,33,6,-20,21])]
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
theorem conclusion : AffineWireTree.Solves t11753 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11753

namespace W113Vega13.C00.N11756
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11756
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11756.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x21b9820840898388,0x1001020111000,[.raw 2 0x1f7f57f 10 0x13502012f0224020206]⟩,⟨2,0x21908dc7a820de94,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d02012f020204]⟩,⟨2,0xc023fa90b548caa,0x1001010102111,[.raw 2 0x1f777d5 6 0x13402012e02]⟩,⟨2,0x928498a6608e35c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350224020206012f02]⟩,⟨2,0x15122e2d70b1cd8,0x110101012000,[.raw 2 0x35dddff 6 0x12e02013402]⟩,⟨2,0x5735027142a68aa,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x703a3a044f151a0,0x120101011000,[.raw 2 0x37ddd7f 10 0x12e02012b0222020206]⟩,⟨2,0x12401ae57beb5c28,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xb0c1c73eb74e97c,0x110121000111,[.raw 2 0x35ddfd5 10 0x12f0224020206013502]⟩,⟨2,0x567866a1f760074,0x110121000110,[.raw 2 0x35ddfd7 10 0x1330224020206013202]⟩,⟨2,0x609e132d3790cce,0x1001012100111,[.raw 2 0x1f777d5 10 0x134012c012b06012e02]⟩,⟨2,0x71000c0e9b17da8,0x1021010100111,[.raw 2 0x1f777d5 10 0x12b0222020206012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11756.length) := [(0xdf2f931bfc7901e,2,39),(0x99b69e76f15a4d4,2,42),(0xc9edc2a77bd906c8,2,51),(0x31dfeac2888f4994,12,26),(0x2e53444d8ddcfbf4,12,33),(0x2af9d188789a254,13,18),(0x2be3b637ecc9f8f8,13,35),(0x228e62b392811a38,13,43),(0x3459fa77d7a1d24,13,48),(0x105d402af4cc544e,13,50),(0xeee4d10159bf90a,13,52),(0x1753780bd69b38a8,14,14),(0x54185afac766ee8,14,19),(0x3aaf374bcbe66f94,14,48),(0x40950e16cc9a0aee,14,51),(0x245e181bb7a3f378,15,35),(0x23f1d1dd0eb32a0e,15,45),(0x97459d93f80ca74,15,51),(0x1f9d54f65a979070,15,53),(0x6a422eb1542206b0,17,34),(0x6becbf2a5a41c3b8,17,36),(0x217124a5d4add62c,21,35),(0x7bf63c7234224ca,21,45),(0xf8f2b1fe81c6246,21,51),(0xfb3a5aed481a60,22,22),(0x41ecea7264067bfc,22,34),(0x62f300cf6a8a8bf4,22,36),(0x16cc4bf093f4024,22,42),(0x5c558654d569e80,22,43),(0x36c94ecce2c1eff0,24,34),(0x89c91f086d43674,24,44),(0x4aea080e93b820f2,24,45),(0x62568c4a86a6c50,24,51),(0xb56b9fe8e82b460,25,29),(0x3d91b481582d50c,25,33),(0x19effa84c56463da,25,43),(0x20d4f8c85d1313e8,25,45),(0x3f8ebe42318723a,25,46),(0x61ad146a89b97d2,25,50),(0x623185ab1f7418bc,26,35),(0x1c8cbd0ed58381d8,26,48),(0x1ddcc45e914a8e82,26,53),(0x4a299d8097835364,27,34),(0x13a672e603827498,27,36),(0x141074408eb82f1a,27,44),(0x150963e9f6fa778,27,45),(0x20218b3616e7de70,28,36),(0x29cc28a101f1dfe,28,44),(0x4a4f646b9206150,29,29),(0x5b54acb602c2046,29,47),(0x10b6102c7e4938f2,29,51),(0x284b7753a8506388,31,34),(0xbcb91eb8f0ee0fb4,31,36),(0x2dc3f97d00331f40,32,36),(0x1fc506b87859116a,32,45),(0x2ef6bd5055548994,33,35),(0x17458d08c84bfaa4,33,45),(0xd1b6bdeaa0715a8,33,46),(0x7a8bbd04d9f1701a,33,48),(0x1f4d9b124df22530,33,49),(0x51aede54b2d0cce,33,51),(0x2502813347dd74bc,33,53),(0xec3e89f3fdfe91e,35,38),(0x373467334a8d8c,35,40),(0x83618e07b5f8360,36,38),(0x4aa18c9420c12be,36,39),(0xd4a1fbf3e5925a,38,45),(0x484f492dbc0f374,39,44),(0x6ac76c72cd87d30,41,45),(0x2ac43de2f77a307,42,44),(0x2c486896611fc889,44,44),(0x180ec10a5b7c96b3,44,45),(0x79247daba117062f,46,46),(0x245f77286c5a0f2a,46,49),(0x349779c8e9722ac,48,48),(0x4f3077db4750a3e7,48,53),(0x4b4562f830a104d9,49,52),(0x5dcc184f76b9026e,49,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 85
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
theorem conclusion : AffineWireTree.Solves t11756 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11756

namespace W113Vega13.C00.N11757
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11757
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11757.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xae09f333965ef80,0x110101000112,[.raw 2 0x35ddfd7 6 0x13502013202]⟩,⟨2,0xa4c8bc09915f30c,0x110201000111,[.raw 2 0x35fdfd5 26 0x135023c335532192e6e2d02294624141f0a1936180a1001dc15]⟩,⟨2,0xb4ee35a4ec108b6,0x110101000121,[.raw 2 0x35ddfdd 10 0x1350201330132013106]⟩,⟨2,0xc87bdcc8b6b8712,0x1001210111000,[.raw 2 0x1f7757f 26 0x3c335532192e6e2d02294624141f0a1936180a1001dc15013502]⟩,⟨2,0x36eb850dfc1de44,0x1001010111002,[.raw 2 0x1f7757f 6 0x13202013502]⟩,⟨2,0x3f4c6eab21f0ee8,0x110101012000,[.raw 2 0x35dddff 6 0x12e02013402]⟩,⟨2,0xfb94e2f1ee6bbf2,0x120101011000,[.raw 2 0x37ddd7f 10 0x12e02012b0222020206]⟩,⟨2,0x9b42ac815e5f5a0,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x1096d7509c38fb9c,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d02012f020204]⟩,⟨2,0x3625a8a18aa2f8a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13002012f02]⟩,⟨2,0x27eee595231c950,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12d020135020704]⟩,⟨2,0x2b7ba945a3158e8,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013002]⟩,⟨2,0xdcecf4f239b81b8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,0x6cf11932911e6fa,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x5f2a0fc6bb62808,0x110121000110,[.raw 2 0x35ddfd7 10 0x1330224020206013202]⟩,⟨2,0x7026896598e95b6,0x1001012100111,[.raw 2 0x1f777d5 10 0x134012c012b06012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11757.length) := [(0x6c4317151bd038f0,2,51),(0x266af7634a601734,3,13),(0x45c1d0662d1c5b8,13,18),(0x93fb5bf3a7e677c,13,35),(0x213e9e074ea9a008,13,47),(0x8c4c9ac4cdd03f8,13,48),(0x10c6ece4e4eee03e,13,51),(0x23b80f80acf379f2,13,52),(0x21acca485c41c78,14,16),(0x2839892f2b101568,14,34),(0x2d9e3eecc5094360,14,48),(0x8768607d1f8727a,14,49),(0x2fc4ab6496ab91b4,14,51),(0x19bb7eddb02a1b6,15,46),(0x9571c91758e5cb4,15,51),(0x5372937473501f4,16,46),(0x50f1565369d9b6b0,17,34),(0x2e44ff6279e5698,17,36),(0x7832ca8b3871088,18,25),(0x15bff79cd8b2f560,18,34),(0xcb9594d3daae016,18,46),(0xc449ecc40e38432,18,49),(0x2802b75516688858,19,46),(0xe6a430fa602e2b8,20,35),(0x2ed77d2646f58c24,21,35),(0xc0037b2a23b67d8,21,51),(0xb38fd07693632b8,22,22),(0x91fcc8c44431d73c,22,35),(0x7d4fb4f930e59e48,22,36),(0xa7db16c4f964700,23,34),(0x73af4ad3b999ea8,23,36),(0xb3530a3f679c0,24,24),(0x685da53100d9cc8,24,31),(0x5009223145dcb5a8,24,34),(0x34579df325a5c00,24,42),(0x353336bb4ef2427c,24,45),(0x3cb8eb193c13ba06,24,51),(0x3e6d62f33b02090,25,25),(0x982a77ec2ecd0e8,25,29),(0x415d88d6d97aa184,25,35),(0x178c39d2ad9a50e4,25,43),(0x14a6c0cbf3f937c0,25,45),(0x186d70764ce5561a,25,46),(0x7245c88eb2021464,26,48),(0x1a9ded0ae3e7ff16,26,51),(0x344ee5663dc5448,27,34),(0x3747a340c0c28828,29,35),(0x921139f1b78f256,29,47),(0x68afc916921f6d2,29,50),(0x2a66eb16f38fb3b8,29,53),(0x94c2ff232ff0fe48,31,34),(0x1bd99f735d9033b8,31,36),(0x1aff2d130bf1a80,31,44),(0x8dd0e89ce77619e0,32,36),(0x260b1d8da7588940,32,45),(0x2ecfca84ea2d3e52,32,51),(0xaf00752746c1768,33,35),(0x3ca7bdace6acf5dc,33,46),(0x26a771c2f154b994,33,49),(0x19aef3ace88bcfc6,33,51),(0x51f1d74e65daec0,35,41),(0x42b141323f35ab0,36,38),(0x391af1c7234a922,38,45),(0x7f454697aaec3e,39,44),(0x54ebc0a5a4eb122,40,46),(0x100a56506622629,41,50),(0x2e3dfbc849b7740,42,44),(0x4bc869fec58f0b5,42,53),(0x92f3ea598051e352,43,43),(0x39c35c62d2c55574,44,45),(0x3d4016ae660f9b75,44,51),(0x4da5eb930795013b,44,53),(0x4ccd1e5a7cedb37c,48,48),(0x1eab8cfea238ca7d,50,50),(0x44238d406fef0ad9,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 85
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
theorem conclusion : AffineWireTree.Solves t11757 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11757

namespace W113Vega13.C00.N11758
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11758
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11758.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x358510724684a80b5764c,0x1001200111000,[.raw 2 0x1f7f57f 25 0x12d020f34052c1e2414220a1f061b041a02190215060e2815]⟩,⟨2,0x71418607c65163dc04cd4,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d02012f020204]⟩,⟨2,0x21a04950666bbe92b6d62,0x1001020111001,[.raw 2 0x1f7f57d 10 0x1320201330224020206]⟩,⟨2,0x7ae1dd331804a9989c96,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x3568b2c349596418b09e,0x1001100211000,[.raw 2 0x1f5fd7f 23 0x12d020f340a2c282328220e1f021a04190415060e2313]⟩,⟨2,0x5ad3b159f4c1c160208e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xd7f35cf5f76091841d24,0x1000120111101,[.raw 2 0x1fdf55d 10 0x1320224020206013302]⟩,⟨2,0xfa4c8f069a42258718aa,0x120101010000,[.raw 2 0x37dddff 22 0x13402012a01290128012701261421141a461601af11]⟩,⟨2,0x177ab4255f8972662b6d2,0x120101011000,[.raw 2 0x37ddd7f 10 0x12e02012b0222020206]⟩,⟨2,0x4c0fc36de2ca4b3919bdc,0x110101020000,[.raw 2 0x35ddfff 20 0x13402012a012901280127012614215a1a01af0f]⟩,⟨2,0x47d999aad3aa46a7b77e,0x110101020110,[.raw 2 0x35ddfd7 23 0xf3405330a31052c0221021b021a0216020e0f13013202]⟩,⟨2,0x43225abc56eb5e64b8462,0x110121000110,[.raw 2 0x35ddfd7 10 0x1330224020206013202]⟩,⟨2,0x76b141dcf1c12b9e8b6,0x112011000011,[.raw 2 0x35f5ff5 8 0x12f02012d020204]⟩,⟨2,0x2272951c44570f7e68c4,0x1001010121010,[.raw 2 0x1f77777 14 0x133013201310601340202020006]⟩,⟨2,0x1fdb356e8c0287ae764c4,0x1021010100111,[.raw 2 0x1f777d5 10 0x12b0222020206012e02]⟩,⟨2,0xb64e2c22372e51d22420,0x1021010101110,[.raw 2 0x1f77757 31 0x1934019633019631192e01270426322314180182160a0e02c5150134020004]⟩,⟨2,0x42500873203d23522aea,0x110211000011,[.raw 2 0x35f5ff5 10 0x12f022404012d020204]⟩,⟨2,0x8dc2657ab83efdb75c06,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1b11276473e3dc19aa8,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b02012e0222020206]⟩,⟨2,0x2a49ae83e7ba1816500a,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11758.length) := [(0xebe5618392d4b84042524,3,16),(0xb2839661b32ca7510d00,13,18),(0xcbc63dcd33e1d5265d490,13,35),(0x545bbf613dd515d2cd604,14,14),(0x9e490a29d722ff1bd218,14,16),(0x14f8dc0c80d7d24f65ab8,14,19),(0x72e14f0b07f45ab8fca68,14,35),(0x5e02b35848f510d69ab6e,14,51),(0x5f7b85c924fc0a8ccf0a8,17,34),(0x4454507cd61921d8ab0dc,17,35),(0x2ccc3d4568e3fecc44ece,17,45),(0x83f4db0005462259b3608,17,48),(0x351fed20502be7119bba,17,49),(0x4ea66393196b7bb511d68,17,51),(0xcf3fe248ea792eaa3970,18,21),(0x905ae8587c2afebdfd70,18,25),(0x2f538f8e3d2b465d318,18,29),(0x2ff543fb70b7968870750,18,43),(0x817f41335474846a05a1e,18,49),(0x4e23cc3ec0a9d7aab7aca,18,52),(0xccd6114b572a7b43b810,19,26),(0x679a4d4894726e89de8c,20,31),(0x1f0b884a906ea5ca568f8,21,35),(0x8f52087f6ea798d23406,22,42),(0x76f1e6ed8eba0e218f664,23,45),(0x2e58c9307c33c504f12d0,24,34),(0xbc3e10f9ccedf7d0670,24,42),(0x5997f53e4f52a72be8e10,24,45),(0x167400056225361469576,24,50),(0x24b092e651e3ae0347902,24,51),(0xf5c3ba6630095331392c,25,25),(0x4db504d8853f1cbefab74,25,26),(0xf81d78a8dc96312d4dc4,25,31),(0x473197435ba2257920310,25,33),(0x66a9b17d414d8abc2ba2e,25,51),(0x12d5b1240199f297f5a964,26,48),(0x29b5ed19f4fa620fda24a,26,50),(0xd0915f15efb2ac930ee0,27,27),(0xcc44b77096142edf569cc,27,34),(0xc486c866e8df9dffabdb6,27,44),(0x4d0c664dfa73d4ed8aa50,27,52),(0x412d6db6dae7d5edf4a60,28,36),(0x4edddbef1517a5c8199c8,28,52),(0x216f5ddad26d0e9978d24,29,44),(0xe4913d8bb83b6d03f6bc,30,31),(0x15a4a4e06faa106482c9e,30,44),(0xb21304af07600a004084,31,31),(0x1a839a66a9b6231490c528,31,36),(0x26ba010ceeefba9946688,31,49),(0x1235927d55c458c1985d10,32,36),(0x28412dbbd1d4cac1841b8,32,48),(0x53fb19076dcb26dc3232e,33,46),(0xbea93722b89579c5ca8f6,33,48),(0x85f741069bb3dd1c25c8e,33,51),(0x83d49698ebe79f12883f8,33,52),(0x20bf0a457b35594c88006,35,38),(0x25df54647c175d4a50958,35,39),(0x24f5b42a9f52cbdf32912,36,38),(0x303c17793374562828c6,36,39),(0x714d2740e11c5d9a0a65,38,45),(0x92432c84495ab44b4d98,38,51),(0x108d8105afd8dc3ac62,39,39),(0x10528666f9433cd278ea,39,43),(0x2b9ceaa3dafe22271fcf,39,45),(0xea7affb66391da074392,39,49),(0xeb457c5f9fca97c4eea6,39,52),(0xff2e95b208a1e97fd15,40,43),(0x90614ef5e5d5901fbb02,40,52),(0x1507d21d2617dabee929a,42,44),(0xed0899fe2382cd81f3b7,42,45),(0x12594d1cfbf4ea0667df6,42,51),(0x6ac393b4dd2ecf909dd22,46,49)]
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
theorem conclusion : AffineWireTree.Solves t11758 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11758

namespace W113Vega13.C00.N11763
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11763
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11763.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2786df5d45e317db04f24,0x1001020111000,[.raw 2 0x1f7f57f 10 0x13502012f0224020206]⟩,⟨2,0x9815e7ea99d50e830d44,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x10ff79f0fdb6c82f9a4dc,0x120100111100,[.raw 2 0x37df55f 10 0x12e0222020206012b02]⟩,⟨2,0x2e174be2e38efc4547c0c,0x120101011000,[.raw 2 0x37ddd7f 10 0x12e02012b0222020206]⟩,⟨2,0x17825a682d6befb164608,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d02012f020204]⟩,⟨2,0x47f5e9a6f9991a3af1a8,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204012f02]⟩,⟨2,0x138fbf78dbcbf296f6900,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350224020206012f02]⟩,⟨2,0x10965beb0a398d411be4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13002012f02]⟩,⟨2,0x14a4665acb034d4716e3a,0x100102111000,[.raw 2 0x37df57f 8 0x13302012b020204]⟩,⟨2,0xa57efc949f12bdabd7be,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1dad628b937bf25801d0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xd1e65e0e93ba8f765578,0x1021010100111,[.raw 2 0x1f777d5 10 0x12b0222020206012e02]⟩,⟨2,0x15e83c00aea8b8ee65efe,0x110121000111,[.raw 2 0x35ddfd5 10 0x12f0224020206013502]⟩,⟨2,0x7f0d14079bc27853da68,0x100101011002,[.raw 2 0x37ddd7f 10 0x13402012b0222020206]⟩,⟨2,0x4f6a3825c174d27b4fc,0x1002100111010,[.raw 2 0x1fdf577 10 0x12d0201040131020204]⟩,⟨2,0x62fb103322bb20e05c8e,0x110121000011,[.raw 2 0x35ddff5 10 0x12f0224040135020204]⟩,⟨2,0x4e816831a7439b8d2004,0x1021010100011,[.raw 2 0x1f777f5 10 0x12b022204012e020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11763.length) := [(0xbc49d1e3a3cdb1365d038,1,13),(0x8f37c757fc044c855b78,1,38),(0x11c09e19e98f5bdac9006,2,39),(0x50e46fd315ff4e753f06,2,42),(0x68836a75a580eaab69388,13,35),(0x1c486525343cf83cc6630,13,45),(0x3f902a7d6e9b4dc057168,13,46),(0x4b1b05ae36d070bf29b48,13,52),(0x33159027339eded9c143c,13,53),(0x4ef1c8d7ed0dcef5a5130,14,14),(0x13825a29dc2a6229b9b0,14,16),(0x30a16ec5e1cb8a12661c,14,39),(0x15fd9d9b951d590bb800,15,16),(0x1403ff761b9d4a40a57c8,15,45),(0x4c05c055e04cbba7542ac,15,46),(0x9da0670b440164080714,15,48),(0x30bcf43f72348c1a19c44,15,52),(0x13e4055816ffa54380878,15,53),(0x140ceba01285d4d55df80,16,22),(0x3079539cc29afd4ce4678,16,33),(0x16d2a68eb1853e79e4948,17,29),(0x38bb9faa12e3517e49710,17,34),(0x698870bb815819b099108,17,36),(0xa1f01a6aafb8a8895918,20,44),(0x9d88575f36cb4c4f0b38,21,25),(0x3476dd6687dc22ed30ff8,21,43),(0x9c3d4ed4b848da8379a70,22,34),(0x89073f917565e591b88b8,23,34),(0x241d4ea1537112731fba0,23,36),(0x2795c5793ace632eb34c,23,44),(0x1473faf2bd534e7d9828,24,39),(0x317285949828b8c590a68,24,51),(0x86a3918b980a293467a0,25,25),(0x1830fae222dea9f66900,25,29),(0x632001fec025c268eb10,25,33),(0x436c99d7a23114796ce1c,25,45),(0x6398a8ce35e4b4879de80,26,34),(0x21ba2d185d3ba466c5e8,26,35),(0x16be8481df5156174e510,26,45),(0x344de0c8314cfa2dd7c64,26,46),(0x9b506ed69bee413b5a07c,26,48),(0xa67db0417b8c1e8c0500,26,51),(0x19ab909a1d42620660a9c,26,53),(0x574c1fb84a6730183c8,27,42),(0x2b24f9a0a1d4aaca36fd0,28,34),(0x460c916075de684760ac0,28,36),(0x13ad9c94fdb4fb2390650,28,44),(0x8e9cf9457d075b32e3b0,29,29),(0x1085a669e7d04f5b0310,29,33),(0xf447699b2989558f074,29,39),(0x30b069b3b7d7b40311b8,29,52),(0x2ad55faa696104bcab0,31,34),(0x320f7118612b65c43d280,31,36),(0x8be553a4269e46986ec,31,49),(0x3ed664eeaeeda1b995fc8,32,44),(0x2dd618d996fea8b877f50,33,34),(0x54a045e7685e5169fa5d4,33,45),(0x4660a2448bf1504ca224,33,48),(0x55b6efb58a3b2ad036ae8,33,51),(0x6e0a0ba18a423cb6c3de0,33,52),(0x582172d9a01fc4beecc8,34,38),(0x1b13e33e6fb43fac728e8,34,39),(0xa4ca68f1cff99ed5e30,35,41),(0x5709e4f3b23c557e662c,36,38),(0x17f2d254eb0e3ffc940cc,36,39),(0x6bd80e440d4ac61b789c,36,42),(0xbad14c95351f9a3b1d86,38,45),(0x65334b2efb36a580cfb6,39,44),(0xdfd552a03dca0a8d7e,39,49),(0x4415b659ddc216983713,41,50),(0x1a7e0a5dbe60e7d853b,41,52),(0x53ec5a93635500061008,42,44),(0x47f7110683edbce00952,42,49),(0xb97ba7e859c6aaa60b54,48,48),(0x15dbd511a608bb07d14e,52,52)]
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
theorem conclusion : AffineWireTree.Solves t11763 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11763

namespace W113Vega13.C00.N11764
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11764
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11764.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xbbcb0e9902202defae,0x120101011000,[.raw 2 0x37ddd7f 10 0x12e02012b0222020206]⟩,⟨2,0x3a107ef6fea7bac08c,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013502]⟩,⟨2,0x6739ef43afb07b6cc6,0x110201000111,[.raw 2 0x35fdfd5 8 0x13502012d020704]⟩,⟨2,0x444adf0ca811e6ba26,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x1fa2f87db11098e0e4,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013002]⟩,⟨2,0x2ae74d68f38d195b4e,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204012f02]⟩,⟨2,0x1be67e2c7893cb8d4c,0x112011000011,[.raw 2 0x35f5ff5 8 0x12f02012d020204]⟩,⟨2,0x76fe434ac5f5817be,0x100102111000,[.raw 2 0x37df57f 8 0x13302012b020204]⟩,⟨2,0x153a65d229eb17ea96,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2dcbc014c3c32caf9a,0x120100111100,[.raw 2 0x37df55f 10 0x12e0222020206012b02]⟩,⟨2,0x40821ed59e57cc,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b02012e0222020206]⟩,⟨2,0x1facd50eda1213f18,0x1021010100111,[.raw 2 0x1f777d5 10 0x12b0222020206012e02]⟩,⟨2,0x2342f0358b1d9939f2,0x100101211000,[.raw 2 0x37ddd7f 10 0x13302012b0222020206]⟩,⟨2,0x2cd4a5c724142d4e0,0x112011000001,[.raw 2 0x35f5ffd 10 0x13102012d0202020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11764.length) := [(0xf301b431888f714178,1,15),(0x17f6b95f4f881373070,1,33),(0x3746b0ed92927eb81e,2,39),(0x389e66b09c6b0c4612,4,39),(0x9f04406d3b0ac78da,4,51),(0xe5fe70cc2604db834,13,13),(0x4ac4dde0894335638,13,26),(0x14254e3df0aaf0f714c,13,46),(0xea01c3abeae3e488f4,13,47),(0xf993bbb86aa33c23e,13,49),(0xb66832757e9dd4ddd8,13,52),(0x1148eaf9e85884be20,14,14),(0x68333090ca23de89c8,14,16),(0x98dff06734de74ea4,15,16),(0x8af624617b9d76691e,15,45),(0x9f8d0d4ae17341d686,15,46),(0x11a42d60474825ae22,15,47),(0xcc62238a19762b7de0,15,51),(0xebe74a7e4f28baee74,15,52),(0x608fb1f1c4c5617e84,16,24),(0x547ecf5df711c524f0,16,26),(0x95ab5ad036651af9ca,16,46),(0x20318a79974ed8d114,17,29),(0x63ed02fd8fa9c9678,17,45),(0x9f720c1737aac6ea14,21,34),(0x8c3443b2a924b926b4,21,35),(0xc4db2e0e77b679808c,21,36),(0x8b4e4be3a11f23e852,21,43),(0x748f92e41a7ad5a88,21,45),(0x20840bb9d6e0b0e3cd4,22,34),(0x721e82069162048744,22,36),(0x2debfeba7e4a68d170,22,53),(0x3187e05fe55bfd921c,23,36),(0x60ce4e7c6aec252240,24,24),(0x23b69d079ec79a636,24,39),(0x9516d6e548b773d4c2,24,45),(0x88754378496272a906,24,47),(0xf022e692c1c2bc8a0c,24,49),(0x53aa87032438347954,24,51),(0x2a6c056dcf61d93ec0,25,25),(0xd15e3a625cba21e18c,25,45),(0xe0273ce3b464e2860,25,49),(0x4e4dd083526ff1e3b8,26,29),(0xbed23966375680fe8,26,34),(0x741559282d138c01ea,26,46),(0x13c393734c145f0d168,26,48),(0x7c1036d3a758f59aec,26,52),(0x854563c25e5839f54c,28,34),(0x1b0011c7a767f1bb04,29,33),(0x74140885157ca1532c,29,44),(0x226dd479318368488,29,50),(0x14108a85e3f78c110a2,29,51),(0x44ed422c3a70b0115c,29,52),(0x38b0f8e31035f306b4,30,36),(0x2f022f1fe747fddca30,31,34),(0x233d37996d4b7dcd4f8,32,36),(0x75995d76f30d296b82,32,45),(0x175b72936b5016b6c98,33,34),(0x50c31da4d3d1b83d34,33,45),(0x124e50e5ff9da610204,33,52),(0x88f2ca827a1630766,34,38),(0x1f7c58d999ae592f2e,34,39),(0x5a8e63ac5d532a4fa,34,40),(0x5ca8e7375c1f5461a,35,42),(0x32bc16cce54dfbe96,36,39),(0xaecbf5a171606da47,38,45),(0xde1c2c42513e6d6cf,39,53),(0x412261521c9c59a9d,41,45),(0x2fe36f6e814bf6e79,41,46),(0x70ca63b9f909c3e4b,42,43),(0x3e8f6854de8512947e,44,44),(0x16259ff794ad75aa84,44,45),(0x1f7c15f0207a1e38eeb,44,51),(0x17bd819ab86dcef82f6,48,48),(0x1d27ced90e06c078bc4,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11764 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11764

namespace W113Vega13.C00.N11766
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11766
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11766.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x2cfa55dfe2,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d02012f020204]⟩,⟨2,0xfdcd9bf72,0x1001200111000,[.raw 2 0x1f7f57f 25 0x12d0205340531052f052c1e240221021f021b021a020e1415]⟩,⟨2,0x3943b3d290,0x120101011000,[.raw 2 0x37ddd7f 8 0x12e020134020004]⟩,⟨2,0x73b772e08,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13002012f02]⟩,⟨2,0x4ad938adc,0x100102111000,[.raw 2 0x37df57f 8 0x13302012b020204]⟩,⟨2,0x114606ce78,0x120100111100,[.raw 2 0x37df55f 10 0x12e0222020206012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11766.length) := [(0xa6b6b7fc34,0,45),(0x22b9bd908,1,13),(0x5f16ccb0f8,1,24),(0x185f13b9e8,1,25),(0xab91d4b1c8,1,29),(0x4808b868d4,1,48),(0x87e527d464,1,53),(0x102dc469080,2,35),(0x4106b03ca8,2,43),(0x6430c106a8,11,26),(0x1286f26be0,11,53),(0x644f597a8,13,26),(0x1360cfaae4,13,46),(0x7fa5d73b4,13,48),(0x166a6a1110,14,14),(0xc57ed6ef40,14,35),(0x1f790eb788,14,48),(0x234ec173cc,15,45),(0x4d43a3ad0,19,50),(0x66f886d30,21,35),(0x2a81461ca6,21,45),(0x58f1648a0,22,22),(0xd06dc5ba78,22,34),(0x228a328140,22,35),(0x95fec2a580,22,36),(0x2ee90b8f5c,22,44),(0x42a318e2ce,22,45),(0x4e4840a9c,22,50),(0x4dfbaa1e8,24,24),(0x253823090,24,25),(0x17a25d7d98,24,26),(0x94c672070,24,29),(0x4abc7635ac,24,36),(0x15b29c67c,24,45),(0x5208660b0c,24,46),(0x3ef784adb0,24,47),(0x3396439490,25,36),(0x402728bec,25,48),(0xde5b7b590,25,52),(0x65f6769b28,26,36),(0x8f35372ac,26,46),(0x8535043c78,26,48),(0xa2ee46e4c,26,49),(0x2077fddf94,26,50),(0xa59acfab58,26,51),(0x2fc0dd3fac,27,44),(0x377859024,28,45),(0x4b6f19190,29,31),(0x2524b986a8,29,46),(0x6bc10403a8,29,47),(0x36cf24bbc4,29,50),(0xa94f395b18,29,51),(0x157844c568,30,36),(0xbc85c77828,31,34),(0x6ca56fdb70,31,36),(0x1460d021d0,31,44),(0xa87999fbd4,32,36),(0x8303a49d0,34,39),(0x146d343fec,34,44),(0x150e4f92316,34,45),(0x15a7f00b38,34,49),(0xec5e5c0b70,34,50),(0xee1510c698,35,52),(0x32f66eef14,36,36),(0x18f0e1f76c6,36,51),(0x2d43a77a0e,36,53),(0x34656209a,42,44),(0x938ec9a5,42,45),(0x380634eb92,43,48),(0x37d9152a8c,43,50),(0xa2f1bfc2ca,44,44),(0xbd197361ea,44,45),(0x9184cd4de2,44,49),(0xd002253a46,44,51),(0xc0a8f32811,45,45),(0x1dfaad2704,45,48),(0x53536709f2,45,53),(0x1c5bdac8dc8,46,48),(0x555146f43c,46,53),(0x44145f4512,47,50),(0x11866fb0bec,47,53),(0x420c534960,48,48),(0x987b93c02e,48,51),(0x79713751a0,50,53),(0x10836c740f4,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 63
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
theorem conclusion : AffineWireTree.Solves t11766 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11766

namespace W113Vega13.C00.N11768
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11768.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xa6ada19084d2d6eb71b2e,0x120101011000,[.raw 2 0x37ddd7f 27 0x12e020f3605350f340a241422021a0219021808160215040e2317]⟩,⟨2,0xa22feed43a3b2175f1402,0x120101010001,[.raw 2 0x37dddfd 8 0x136020134020304]⟩,⟨2,0x1ba3cb01a8764898aa76c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204012f02]⟩,⟨2,0x286ced5a05efe09a64604,0x100102111100,[.raw 2 0x37df55f 8 0x133020204012b02]⟩,⟨2,0x8e757d58e81ff57799e06,0x1002100111000,[.raw 2 0x1fdf57f 25 0x12d0205350a340a31052f052e052c0221021f041a020e1415]⟩,⟨2,0x20ce3df9c0aeffd837fa0,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x1f9082d273ff266f97a04,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12d0205360534052f052c1424041f021b021a020e1413]⟩,⟨2,0x922deaa7e797333759a0,0x110201011000,[.raw 2 0x35fdd7f 21 0x12e020a35052b14241422021904180216020e0f11]⟩,⟨2,0x53c0d69badc927d9484,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13002012f02]⟩,⟨2,0x895a9e4b24161f3ac2aa,0x110211000111,[.raw 2 0x35f5fd5 23 0x5360534052f052c1424041f021b021a020e1413012d02]⟩,⟨2,0x202e53dee4c6e7606dfa,0x110211000001,[.raw 2 0x35f5ffd 12 0x131022404012d0202020106]⟩,⟨2,0x23614643f075a42a4530,0x110211000101,[.raw 2 0x35f5fdd 12 0x1310224020206012d020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11768.length) := [(0x4a4706b1a71db567ff290,13,13),(0x1a0cd655a04d3ff39dab0,13,26),(0x4cd329bf5f6eff7b2038a,13,49),(0x57e7a5528e114276e9efa,13,50),(0x4b4134418f7eb0cb779d4,13,53),(0xb8fbb9960b8fa762ab5c,14,14),(0x60a8c2ca4e96ad305ef84,14,35),(0x1cac60b5363ed8c8f6a0,14,49),(0x67ce5416c13cd4e7f1da0,15,46),(0xfc5e3a6103c065136f6c,15,49),(0x1dd4f1568b9878990d5a0,15,50),(0xcd77b18d4d028c81fe600,15,51),(0x3494eb3ebadca4af08096,15,53),(0x93552da4945236cccb550,16,26),(0x4c47e897342de98aaa2b4,17,48),(0x156dba8d970b2898bd927c,18,35),(0x92f5b9ad108bf92ab7c00,18,48),(0x6006d37d4e4fee907664,18,52),(0x82a348f102b293a9d0a14,20,36),(0x181ee08b3c246e21f1e39c,20,45),(0x282c14f6a1dae207403c4,21,35),(0x20cf610eaa991daf483a8,22,22),(0x13ba1bd16b0a24dc2fe21c,22,35),(0x77ccefbc1fb18491b00e,22,45),(0x2a8771ac662fc1cfec8b4,23,34),(0x16faa800b0cfc5c8332b4,24,24),(0xa3b264494b6eb0a8c920,24,25),(0x35a7da5fae4783584d4f0,24,29),(0x1cf40e6eef987df3972156,24,51),(0x4a1df915fc3459a6d2764,25,25),(0x22ebdbb8ee2f98fc71f90,25,29),(0xb710c4a5515b8e0d45eaa,25,44),(0x6eaa68d36faa2f0217570,25,54),(0x181f455439ac274df9ba0,26,26),(0xd97678a098d6d3c6c130,26,29),(0x166a0b2fa5d8e2a88e1934,26,36),(0x8bfd99587c81082b19a4,26,41),(0x9a84ad33845af008a8c14,26,45),(0xf0791edfef41a79194228,26,48),(0xc7c9898632912d89c0730,26,49),(0xa898ecfeb0af7f8dc17f6,26,50),(0x9426b4f048d16597c36be,26,51),(0x45ba5eee51b44108d7496,27,44),(0x360732013fbec9bcb492a,27,53),(0x12f2d669885e5376ddee6,28,48),(0xefc3ae15747d0fda8c38,29,29),(0xf74131086912daf505730,29,36),(0x36595594b4cd54806b654,29,47),(0x68160a10dff431bdf5bb6,29,50),(0x2045a2b8c26f4fe113537a,29,51),(0x42b9e73a43a5b1019830a,29,53),(0x24b3fced117c39737e0570,30,36),(0xe7afcfee279ca3fb0c3a,30,54),(0x19eef7d3c68fbb8c855e90,31,34),(0x51f3cf59dd3cc63f36658,31,44),(0x46833817638ed52215768,31,52),(0x1229cd1a56d3a887af960,32,53),(0xbf350494871fe1dab2fc,33,36),(0x6ef54e96c48cbd7e37808,33,48),(0xdbc6d8f9ac9ccb94818ac,33,51),(0xe6714570d541c40442fc,33,53),(0x60201e3ba3f8e906c6e6,34,39),(0x1bd10aabe8798660ecf4e,35,39),(0x331c3a930633f461aadba,35,42),(0x310a6d68c3f9d51b3ce38,36,38),(0x15a1118490d9a2c7a80a8,36,39),(0x67a48c56fa3fa68bbae0,38,48),(0x8dd648a2024e5c5f8a0b,38,49),(0x743423f4a2b248f07d0b,38,53),(0x9351129eee4aba98f7a3,39,48),(0x1a24b00ac3e24f91b704f,39,52),(0x37acc0e98ecb293ace652,41,46),(0x1dc33c632473dec0ce15f,42,52),(0x59a64c0d3b7504d9d7b94,44,44),(0xa92c1599123a746f8b16e,44,49),(0x9800a28eff3e3043e1269,44,50),(0xa2342c82e99189d29bc,45,45),(0x1ef681467474b410f0bf88,46,48),(0x22598771920158150b719f,49,52),(0x243be0b2513f8ea1562e4f,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 107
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
theorem conclusion : AffineWireTree.Solves t11768 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11768

namespace W113Vega13.C00.N11769
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11769
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11769.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1e8fbd271cb8791bab3b4,0x110102011000,[.raw 2 0x35dfd7f 21 0x12e020a3605350532053105300a24041906151411]⟩,⟨2,0x82c298b7fd5ed2b880c6a,0x110101012001,[.raw 2 0x35dddfd 8 0x12e020004013602]⟩,⟨2,0x23e26a4b609a019b2d638,0x110101012000,[.raw 2 0x35dddff 8 0x12e020136020004]⟩,⟨2,0x677a103174765684335d2,0x120100111100,[.raw 2 0x37df55f 10 0x12e0222020206012b02]⟩,⟨2,0x7f5e1436e39f58285fbe6,0x120101011000,[.raw 2 0x37ddd7f 8 0x12e020134020004]⟩,⟨2,0x4e9a8ab0e03972d28e56a,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x334cd63007cf671a64770,0x100102111000,[.raw 2 0x37df57f 8 0x13302012b020204]⟩,⟨2,0x147b613bcfa3f12d79c76,0x1021010100111,[.raw 2 0x1f777d5 8 0x134020004012e02]⟩,⟨2,0x527c59fbeeeea4892110c,0x1001010102111,[.raw 2 0x1f777d5 8 0x136020004012e02]⟩,⟨2,0x5bfb522715b033a4e30fe,0x1001010102110,[.raw 2 0x1f777d7 8 0x13602012e020004]⟩,⟨2,0x22456d6f4aec448bd7be6,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,0x8071cfc47abb9bc47c78,0x1002100111000,[.raw 2 0x1fdf57f 23 0x12d02053605340a31052f052c0421021b021a020e1413]⟩,⟨2,0x47ebc22774859879f8706,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11769.length) := [(0xb89f66bda034d35a5ea54,2,31),(0x1f59881657dcf8a102f86,2,39),(0x10329768ecd110acbc30dc,4,16),(0x85a80183c55a1440e84,4,39),(0x8696db225253162f4f706c,4,51),(0xc0137efeab3e19f9447fc,4,53),(0x468055a3c48f04e34f29d6,4,54),(0x2d590dcbe7407608d58a4,13,13),(0x9c4b9769ea4c15139f22,13,49),(0xd4c3e54e474848fc21f2e,13,50),(0x821509669f09f317428c,14,14),(0x27579d49421ded16a05c4,14,25),(0x1209b361ad767098ed9cb8,14,43),(0xa0a8db7d5045d86b7a7d4,15,36),(0x180686d55e4f7e357c534,15,45),(0x3a079abad91ce2847902c,16,24),(0x16e78dc3448381950b6d8,16,26),(0x2c2b18451b4b4c4e288ec,16,48),(0x8f9aa68bc8a186f154dd2,17,48),(0x4f0a1391f37c3b0f5d508,19,48),(0x1366227bf65d6012127d4c,19,50),(0x50ad79e4b76488f94f6aa,20,45),(0x3520ad9f34e6b86dc1c238,21,36),(0x4a672f0af7539cf1ce7ce,21,45),(0x106e7371f43eae9201f310,21,49),(0xf1bab36e2bf53db7ed00,22,22),(0x154e188abde7a3d54e1400,22,34),(0xfb7ff37c84561a28090c0,22,36),(0x5e8e6e3bc6ce6de259912,22,43),(0x3e0761537527f2c4d0f40,22,45),(0x1419653fcb36b9bc2c57dc,23,34),(0xc75ffa9def82f0ac6aeb8,24,25),(0x15caa055772b4d7a09ff0,24,26),(0xac757968ce3430bad9e94,24,34),(0x3a66617f2ebb839674e3e,24,45),(0xfd7c221b0ac4ebabd287a,24,47),(0x1b529cac6cf1825e855534,24,51),(0x4d48b37e642a6b2444ed6,24,53),(0x42f96d97f6d8349942822,24,54),(0x108fb59c2882d660c73070,25,29),(0x12f4b485dce65477e5b84,25,48),(0x1ce85c2f5514f6688fbf8,26,26),(0x650ceced16cc40423044c,26,48),(0x270a47285e116fa55289e,26,49),(0x29d8acf53c47ebd896e00,27,49),(0x1806fba3e493a9c77718a,27,50),(0xc95552ce89a05161a4ef8,28,49),(0x1ca67e1a4da48cc1e52ef0,29,36),(0x692e7ff657f411d1da20,29,39),(0xafd39d8f1555fea7c3eb2,29,43),(0x1042f8fa702de4dbd2592,29,49),(0xe225130b87af60048018a,29,51),(0xa24942fee95faa65f6672,29,53),(0x182913bba10a6911b482f6,29,54),(0x22f71c5920d659e8d9530,31,34),(0x65ea031530be9ee14e16,31,52),(0xeae1b72201a6d8b2cc5e0,32,36),(0xbbfd694f5964ff49ac4f8,32,46),(0x2bf9802b6abe0dfe8808a,32,49),(0x39c10ccf39bde2782d10a8,33,36),(0x14464d250a11a4fed1b88a,33,48),(0x1584d7b2cde19b258e9cd6,33,49),(0x48445f0a3c83b48c6e07c,33,50),(0x2690b18778e377911f536,33,53),(0xb0ac24895018d74a7776,34,39),(0x151a6ab7c8296f44a330c,34,40),(0x7a90016e565ec35d4697e,36,38),(0xd4b0dea9bd13b5cf2f71,38,45),(0x17b19d5ef5201a7dd2867,38,49),(0xb7e33606269e0c8b8695,39,48),(0x1f6cb0c25e1a1e7d03b61,39,52),(0x1c87bc312ac2f11f9b1137,43,43),(0x184c0d34f79c4b8f8d7a1,46,51),(0x4377c53db415d405a50a8,51,52),(0x42886c43fdc61cedeaa2dd,52,53),(0x4e989eca722164a907c005,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x69893f04e2229dec80780,![0,3,0,3,0,-4,-4,3,2,2,-1,3,0]),(0x25a18858529aab3d3e8,![1,-2,2,2,-1,0,0,0,-2,-2,-1,4,3])]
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
theorem conclusion : AffineWireTree.Solves t11769 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11769

namespace W113Vega13.C00.N11771
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11771
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11771.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x98487f5fa1b0b5ac5c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204012f02]⟩,⟨2,0x4c874e4792a25905ebe,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12d021e33052f1e2c01290a24161f3c0d]⟩,⟨2,0x3dc9240a440224d74d6,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d02012f020204]⟩,⟨2,0x483223b938a98ad440c,0x120101011000,[.raw 2 0x37ddd7f 21 0x12e023c33012a012946220a200a1a0a160e157811]⟩,⟨2,0x2412299610c5478b2bc,0x120101011010,[.raw 2 0x37ddd77 31 0x12e0201042333053219310530142d0a2c2824282302200218041602151e19]⟩,⟨2,0x50ad1adb9745288857c,0x1001010120001,[.raw 2 0x1f777fd 10 0x13402012e0202020106]⟩,⟨2,0x1cc4554ef5cb0d3576c,0x1001010120011,[.raw 2 0x1f777f5 10 0x134020104012e020204]⟩,⟨2,0x11194b105654d949eb4,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x19f790adb5dfc4a7bbc,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x113649dc8afa769adc,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13002012f02]⟩,⟨2,0x5ae832b72f20a3314,0x1200100111110,[.raw 2 0x1fdf557 8 0x130020104013102]⟩,⟨2,0x444cb69e23c178b678,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x12d021e33052f1e2c01290a247823161f3c0f]⟩,⟨2,0x38b5f5154645a6f620,0x110101021110,[.raw 2 0x35ddf57 10 0x12e0202020106013402]⟩,⟨2,0x1e4d3fa6edfd718cbdc,0x110211000111,[.raw 2 0x35f5fd5 17 0x1e33052f1e2c01290a24161f3c0d012d02]⟩,⟨2,0x511c6a9c7e4918666c,0x112011000101,[.raw 2 0x35f5fdd 10 0x131020204012d020104]⟩,⟨2,0x664f5b2c4c084c7794,0x1010210001111,[.raw 2 0x1df7f55 14 0x1330224020306012f012d012c06]⟩,⟨2,0x1770ff385b13501b14,0x1010010201111,[.raw 2 0x1df7f55 16 0x13302240223020308012f012d012c06]⟩,⟨2,0xaf67677f7cd21569c4,0x1021010100101,[.raw 2 0x1f777dd 31 0x2333053219310530142d0a2c2824282302200218041602151e19012e020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11771.length) := [(0x7edf1c49522aa5af600,1,19),(0x63bbfd5df79d470c38,1,39),(0x166e34e9dbd24271b658,3,16),(0x297953002ca370bca08,11,13),(0x90db5228200b68096d0,13,35),(0x41cf543de43b19037d8,13,46),(0x46654b4732a9a5de2dc,13,48),(0x216c8525c76328928c,13,50),(0x274f62275ac20831da8,14,14),(0x1191246a80711d95f60,14,25),(0x37e2a8c84a3fa20c0f0,14,35),(0x1e19f2b92f945688678,14,46),(0x24283909c46fb8e371c,15,50),(0x1e1bd739e9518c4fc28,16,26),(0x967fc9657eabc6199c,16,45),(0x801714bb414a080e1b4,16,49),(0x7b6a3aa858e25d99d52,17,45),(0xa133a7fc7e02d2b99d4,18,46),(0x8df87bfa3eab11f5e04,18,48),(0xb151fbe8893a8d38214,18,51),(0xe17a72fc73d44ecc18,19,26),(0x7f7743f84eb46c76fc8,19,46),(0x8bb93e72f04b982ec0,20,35),(0x2c813f407e26fd1f7f0,22,36),(0x1119800e52047fe21da8,24,34),(0x155ab921b5d23a8bb980,24,36),(0x5b669c09a55ff8fb166,24,45),(0xf109baa5d0a3011f240,24,49),(0x25baf60a026b7e42020,25,25),(0xcb0aa918f4e510d0b8,25,26),(0x5a01ec94b7e2af5e854,25,45),(0x5dc33cb33187b89faec,25,47),(0xa86192e08feac70b80,25,51),(0xef8a33dce9f72f7f06c,25,52),(0x42f14133f6807f24be,26,45),(0x123b96c1c77cf1f8079c,26,48),(0x23e72b074f3de868710,27,44),(0x711b629adf2a3e9a570,27,47),(0x2db182d7211b728e88,29,29),(0xad208be66d245f73588,29,35),(0x70f99dea5168994c7ca,29,44),(0x1d047c9827436efd2c8,29,50),(0x1fc66d224cc79a50fe00,30,36),(0xad6eda998c53ed31ed0,31,34),(0x95dc88a3cd9f3fb7ae8,31,36),(0x13afab0dd75eeab7a0b0,31,52),(0x1ed4a882d1d05b13a3a,32,44),(0xbd75fccaf9403e6234,32,46),(0xb45dabcb443ecd50e18,33,46),(0x844241d16fe28c1adc,34,39),(0x28ac8c90951002a3d10,35,38),(0x44886d02c548f3d1c4c,35,39),(0x1078a030ac7f94fb608,35,42),(0x3d276cca191e217d5c,36,38),(0xa7f589b5edc57c4b24,36,39),(0x1d2849329ec7bd6868,36,40),(0x1cb84c6eb60b04d3de7,38,45),(0x26e20e496e5d6b08254,39,44),(0xc4f2bd738afebbff98,39,45),(0x2a203dbf31d3b5a6002,39,51),(0x60244a3d467f2e17f2,40,46),(0x8493301dc6b2e6d836,41,45),(0x2e4955afdc7ed37566,41,49),(0x11f64d0bb0663e522a,41,50),(0x2ddd40b2be9a61ca16c,43,43),(0xaff697c39508ebc17dd,44,44),(0x1ec4a3b51daf2b8ebc3,44,49),(0xa689f132bba4b415d8d,44,50),(0x1219bc99c173af621004,45,45),(0x6db0e15c5f4a5dd5cf6,46,48),(0x4a83d793b2751bf6050,47,47),(0x2ae8ce0a13b2e34a07a,48,48),(0x111b96a1b488b5a6fd2c,49,52),(0xce39340102144a22ea,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t11771 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11771

namespace W113Vega13.C00.N11772
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11772
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11772.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x57f79e5ee821e60262090,0x110102001110,[.raw 2 0x35dff57 27 0x13402053305320a310530052e052d0a240a230619021802150f17]⟩,⟨2,0xa2e2e7adf2fe72786a98,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12d021e33052f1e2c01290a24161f3c0d]⟩,⟨2,0x423af41c038883c343ebc,0x1002100111000,[.raw 2 0x1fdf57f 23 0x12d020534053305310a2f052c0220021b041a020e1413]⟩,⟨2,0x33aa66d8ca9e2ae75ac24,0x110101021000,[.raw 2 0x35ddf7f 30 0x12e02503305304b2c02290a241e22021d021b381a08190218040d01a019]⟩,⟨2,0x107b2dc16a29fc8a4a64c,0x110201001110,[.raw 2 0x35fdf57 27 0x1340223331e3228310530232d012950244622021d10190e184617]⟩,⟨2,0x388f37f82709c8e478624,0x1002100111100,[.raw 2 0x1fdf55f 25 0x5340f330532192d0a2c0220021a0218021602111e15012f02]⟩,⟨2,0x8983fc08f0f407466b112,0x120101011000,[.raw 2 0x37ddd7f 21 0x12e023c33012a012946220a200a1a0a160e157811]⟩,⟨2,0x8f0c434218a094b4e74a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13002012f02]⟩,⟨2,0x16a4a09f7543b6fdb19be,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x31a4e144b088ddc7799fc,0x1001012110001,[.raw 2 0x1f775fd 27 0x53305320a310530052e052d0a240a230619021802150f17013402]⟩,⟨2,0x4057d04e055f890b61da,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x12d021e33052f1e2c01290a247823161f3c0f]⟩,⟨2,0x329fbb54f8c6824fa8fc,0x110211000111,[.raw 2 0x35f5fd5 17 0x1e33052f1e2c01290a24161f3c0d012d02]⟩,⟨2,0x38c4e395148d52970d186,0x1021010110001,[.raw 2 0x1f775fd 27 0x143305320a310a2e0a2d0a240a23142202200619020f0f17013402]⟩,⟨2,0xcd6f8c28722eeaee5e08,0x110011200111,[.raw 2 0x35f5fd5 19 0x1e33052f1e2c01290a247823161f3c0f012d02]⟩,⟨2,0xda7e8fea7be0ac0bba08,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,0x1836221186fbecaea2702,0x120100101110,[.raw 2 0x37df757 29 0x134022204143305320a310530142e052d0a240a230619021802150f17]⟩,⟨2,0x2613992066293258637f6,0x120111000001,[.raw 2 0x37d5ffd 27 0x1310224040a3419330a2e142d052c1e230420041a020d14011415]⟩,⟨2,0x1d9ceee19fdafc0904e6,0x1012010001111,[.raw 2 0x1df7f55 12 0x133020304012f012d012c06]⟩,⟨2,0xf582e5f3bfeb7555dfc0,0x1021010100111,[.raw 2 0x1f777d5 21 0x3c33012a012946220a200a1a0a160e157811012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11772.length) := [(0x54bee6f91022bc6144c5c,13,13),(0x64cb7003a3f0ae15bddc,13,19),(0xfce5a3de9309de14fa04c,13,35),(0x5f0b94103a6dbed6bdec4,13,48),(0x6d1a5305697a7fd2efe0a,13,49),(0x33d5ed0cecfb88abfe07c,14,14),(0xe6668045f7979c5d91f04,14,35),(0x7e2a57464b754b418eb50,15,50),(0x1e6c8aa4882fabc904f24,16,22),(0x178edba9b9b9c71fa3658,16,26),(0x953254915224b9ef0898,16,51),(0x7b3a0573785deb78191fa,18,48),(0xee725b51183904817b46e,18,51),(0x20707cba49b17c33dafbc,19,24),(0x63a16c69b83508f3f0c02,19,44),(0x618b54b49ce9ff91aa038,19,46),(0xbcd5d7de6fe30810aba4,19,49),(0x2362f394ae194ac0d5e18,21,36),(0x36cd4c1e9bb5beeb33e2c,21,49),(0xb915f9d60b32978f19f38,22,51),(0xe9438fd574864eb8d19f4,23,34),(0x14c1e4ea7e6d98960c68c,23,36),(0x463b0e8b624ba7ec1e98,23,44),(0x186fb16a6e438d473828c,23,49),(0x194f6c95c0d5fd557e2d0,24,31),(0x774030008484c66e9dff0,25,25),(0x844be4fa5c27e603586a,25,41),(0x5b1eee628fd3b5eda9cc,25,42),(0x5eb082a46df5af15c1f3a,25,44),(0x6fe2bec00886fc4f52dd0,25,45),(0x2721f99c14fbb942ad134,25,49),(0x12a0fb6e4ebf23d609d4b6,25,51),(0xf3ca3a2b98f86ea84548,26,29),(0xda34a60ad2f4ffa5dfc14,26,34),(0x172b88e51cfe4edd41ac24,26,45),(0x27aa26b1601aab6aea607a,26,48),(0x12d04dce74d061d0f93d2a,26,49),(0x1604fdec41fb5e05fdd72,28,48),(0x1ab054605d789e9902728,29,29),(0x1ac097985be5d3633f420,29,44),(0x8c8abc271a037544ac0c2,29,50),(0x1036c7bb11d97e93bbec2c,31,34),(0xc54c50f8b375e896fe778,31,51),(0xb3cab6b802b080215fa18,33,46),(0xa46ea34d0fb925f6af1e8,33,48),(0x9bfdf85bbaf82a4744b2,34,38),(0x46321706e0d6bc3e2f0e2,34,39),(0x163b5949afa694992cf2e,34,40),(0x138df791d4f63b772465a,35,38),(0x1e43b990b4452bcf4cee6,35,39),(0x3f7f9dd4afe098e2b5cb0,35,41),(0x4f7a472a2c8a29dcbe724,36,38),(0x2bd8a360cdee74d9bfd16,36,40),(0x383c225224e2ac0d05173,38,45),(0x1990545f586b1b63864a3,38,49),(0x7bbabe2f9e495fff13ea,38,52),(0x2676637c4b8d36ecf750d,39,44),(0x2ec6de1bc8787346d3a1,39,45),(0x108c2a0ccff47a4eb65b6,39,46),(0xa70929e215cabce149e4,39,48),(0x99bf52f724bf28d5ef94,39,49),(0x36508a119df2eeedd5bdf,39,51),(0x1ad4458963453a9cf9e29,40,45),(0x774538b903ead5cb055d,40,48),(0xf67fa524f8d62b1cb5ac,40,49),(0x839655575cb9dc68be0b,40,51),(0x155de700f53b4219ba59a,41,45),(0x9f02d1ee868e228c24a6,41,46),(0xda4cd5f82d5e5765879e,41,49),(0xc9a93e02730631689576,41,50),(0xf0c525be20083905d9a7,42,44),(0x8a9560473bc8d9c88a52,42,51),(0x3521a9e35699b8033be77,44,44)]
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
theorem conclusion : AffineWireTree.Solves t11772 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11772

namespace W113Vega13.C00.N11775
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11775
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11775.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1aec8af5ee1e66b568,0x1002100111000,[.raw 2 0x1fdf57f 21 0x12d02053405320a31052c0221021b041a020e0f11]⟩,⟨2,0x2b8f1e98321e27c0c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204012f02]⟩,⟨2,0x29636509da07beacfe,0x120101010001,[.raw 2 0x37dddfd 23 0x1330223342332052e01260a230c1a04180e16020e4613]⟩,⟨2,0x5b7a8b21c07f96d8a,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0xf80b590eee8a7279a,0x120101011000,[.raw 2 0x37ddd7f 10 0x12e02012b0222020206]⟩,⟨2,0x1a66b8c45010487094,0x120101001110,[.raw 2 0x37ddf57 21 0x1340214330a3205310a23041a041802160a0c0f11]⟩,⟨2,0x2b4534d57b5e54fda,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1e4c9aa8851813000,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13002012f02]⟩,⟨2,0x3b72a435d203e63dc,0x110211000011,[.raw 2 0x35f5ff5 10 0x12f022404012d020204]⟩,⟨2,0x60551306e0aa2b14e,0x112011000111,[.raw 2 0x35f5fd5 21 0x53405320a31052c0221021b041a020e0f11012d02]⟩,⟨2,0xc2a8a27adb1415bec,0x1021010110001,[.raw 2 0x1f775fd 21 0x14330a3205310a23041a041802160a0c0f11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11775.length) := [(0x10cdfa803c71768954,13,25),(0x6b8f94386ec7b50bc,13,26),(0x3a6e973ed0d0f6c38,13,29),(0x113a22adc1bf3f2e5a,13,44),(0x1286a8bb94c5d248ba,13,48),(0x26065efe1140f118fc,13,49),(0x16eb7af65a7d6ca890,13,51),(0x1a4fab495b50c85094,14,14),(0x9ee185f5f69bb1104,14,19),(0x58ec88e7bafaf0a544,14,35),(0x2e9ded0228a166c30,14,49),(0x18e9aac973f929940,15,31),(0xb45720a057a4ba72,15,49),(0x96bfb472ad29a9738,16,26),(0x1028c6a01131d52f50,17,49),(0x1a88ad91863ea97f54,18,26),(0x1ed21b0b88bc6c44c0,18,35),(0x2c348a458c6a93129c,18,48),(0x3296a704365900d616,18,50),(0x25d0391ed375e5b0f0,18,51),(0x89a951ed57a1e8fc4,19,24),(0x115fc293fd8e3d4700,19,44),(0x4540777d05755b8f70,19,46),(0x2902cd09193d61bafe,20,49),(0x299641bdc2e3ad3c6,21,45),(0x343ea7ce9365423c0,22,22),(0x2422d2198bce6b2d44,22,35),(0x1167967555b67a7a66,22,49),(0x2d7f6e72e40bf26bba,23,45),(0x13dd79e027303d1074,23,50),(0x109e7921536f8a2418,24,44),(0x16abb66c1c15961bce,24,45),(0x22a8f6506861e9d3e8,24,52),(0xddd470d47872d4ef4,25,25),(0x2b61882e933e2be74,25,29),(0xa36cb69d7f76b475c,25,32),(0x18f2376d4c72f69d7a,25,44),(0x4c9b5c7c7f9318b2c,25,45),(0x612e626a6aa1221b0,25,48),(0x181fb06357d1f6e37e,25,50),(0x59f0323db93b29b48c,25,51),(0x7b854a4d9cd927c24,26,26),(0x75163111b7447a84,26,31),(0x26adfa4acaa053bb8,26,35),(0x1e9a26542187aa3a,26,40),(0x3d1f4c147bc4c673c,26,41),(0x30f8c738ffffb5f58,26,47),(0x313ce18e2d83efbc42,26,48),(0x2ab50a867598638fde,26,49),(0x126160905ff369a1a6,26,51),(0x2e9d3ac46f2545595c,27,44),(0x27d8ec5f7b0754bf54,29,44),(0xa2c477549ef2aaa72,29,49),(0x8205e282363f8f5d6,29,51),(0x1d5ea142af0492e858,30,36),(0x1581afd4d29778c668,31,34),(0x713b2a055d7bfabe,31,50),(0x1f6de1d41b4af70492,31,51),(0x1a7a1eba79f990307c,32,36),(0x1afeea70e607acc148,32,48),(0x3632371b39be2d0e8,33,34),(0x671b488835ea706692,33,48),(0x3766c973ade3b5b190,33,49),(0x1522f42cd40961b74c,33,51),(0x9db19c1ca5134848e,34,38),(0xad9aa1cd302d48868,35,42),(0x18242c953b5c08fcd8,36,38),(0x22197075a4f0f6782,36,39),(0x7032d2cb8ad51d145,38,45),(0x4b32972d0bb6cf7d0,38,48),(0xc1a9d4a2ef4a4fc7d,38,49),(0x13d00c0c2a79a79a0,39,44),(0x808e6fc01d81498b,39,50),(0x1a9d75348bdfcb8e,40,48),(0x69fa16108dc82e61f,42,50),(0xb8f1397c5fa315a,42,52),(0x179524905bc09930fe,44,44),(0xb6bd8a938b7fe48340,46,51),(0x6c4ccd0f7bb6097401,47,51),(0xdb00dced8a3d1b4f13,50,52),(0x2f6e01d2b4d4eaa42a,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 93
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
theorem conclusion : AffineWireTree.Solves t11775 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11775

namespace W113Vega13.C00.N11776
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11776
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11776.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xc28ba06f6be8d8feca46,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d02012f020204]⟩,⟨2,0x1d50d4d40d705e5644ca,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12d0205340532052c0a240221041f021b020e0f11]⟩,⟨2,0x4462a2f7a79564159378,0x1001010120001,[.raw 2 0x1f777fd 10 0x13402012e0202020106]⟩,⟨2,0x387ae8dd2a6d7b1ed782,0x1001010120011,[.raw 2 0x1f777f5 10 0x134020104012e020204]⟩,⟨2,0x2f82a38497d63651c8b0,0x120101010001,[.raw 2 0x37dddfd 10 0x1330201320203020206]⟩,⟨2,0x4cfd40d4601056f25960,0x120101011000,[.raw 2 0x37ddd7f 23 0x12e02053405320a240a22021d04160215020e14021413]⟩,⟨2,0x1558b6d66632a5dc57e,0x110101021000,[.raw 2 0x35ddf7f 21 0x12e0205340532052c0a24021d061a020e0a020f11]⟩,⟨2,0x1fec287f25d96c34b80a,0x110211000111,[.raw 2 0x35f5fd5 21 0x5340532052c0a240221041f021b020e0f11012d02]⟩,⟨2,0x11967d22cbcc0f097eda,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x1a4913900b2bb409e40,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xfb3b99e8d6f05541ade,0x110101021100,[.raw 2 0x35ddf5f 10 0x12e0202040134020104]⟩,⟨2,0x232ea74b348dd785155a,0x110101021110,[.raw 2 0x35ddf57 10 0x12e0202020106013402]⟩,⟨2,0x2bf551dfcb509b9a773a,0x1021010100111,[.raw 2 0x1f777d5 23 0x53405320a240a22021d04160215020e14021413012e02]⟩,⟨2,0xd4859bc1a49d45aaefe,0x1001100211000,[.raw 2 0x1f5fd7f 27 0x12d020a3405330f32142c322314220421101f02190215060e2817]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11776.length) := [(0x68fa065401da6d99341c,1,29),(0x83d2ba7dc16e877b520,1,42),(0xd137353dc0a8c2bd392,2,39),(0x3fc41258c874647af5c,13,25),(0x1e0f822f4a7db1daf580,13,26),(0x123857f7f74ad4f8dd00,13,48),(0x8430baea535420234908,14,14),(0x1c0499c65be2ed77fb54,14,19),(0x4582a138595f9e842bd0,14,33),(0x38127ed294056093278d4,14,35),(0x3c0187a069e7b18075c4,15,35),(0x3e9bb88d326b8248563a,15,45),(0x53b7f7e0dc7bfe197a38,16,26),(0x99849dd6494311014a5c,16,49),(0x7064a30a85c1fbcfd666,17,50),(0x1ad9ab8b4b9507e0c5dc,18,26),(0x1734c64fa7cc7186ca08,18,36),(0xe8ef525861ace3dcf594,18,46),(0xe4d7888c39e52f64d8e8,18,48),(0x994ac313eadc9506af8c,18,50),(0x5f05c340bd7295f6d164,19,26),(0x9bfa31e6f4aba9a55b2e,19,46),(0x115c93a2f1b30ed2da6cc,20,35),(0x3f09d7b8b3331e8f54b6,20,45),(0x2b7e1d6c39f666f52890,21,35),(0x2eefbe384ed2734781d8,21,45),(0x7125599970a596ae038,22,39),(0xc45b819b16f833fe45d2,22,46),(0xd8f38e9b3fd23d6e1130,23,45),(0x1c8e436aec0e4df3753c,23,46),(0x34f6a53043ec9905e464,23,48),(0x1071dd0f00a00caf39a24,24,34),(0x907483836d648a314558,24,36),(0x77ecd1078fbb7037109c,24,45),(0x8b9383b700cbb2adc568,24,49),(0x385c6f8c1929f4e225dc,25,25),(0x3d4e562bc10c6927400,25,29),(0xa1cf6e72a852e1ee9d8,25,45),(0x78d14a51beab8fc5b5f4,25,47),(0x4c15bb3df85a29d356cc,25,49),(0x12c040e14d077d16dd270,25,52),(0x17a03a47a433c942e17e0,26,36),(0x48ba8d7230028355e5c,26,43),(0x157ba10dcc05acb240ca2,26,48),(0x5f31fa2d64c6ba5cf8c,26,49),(0x2fd91601a2c73f070f34,27,47),(0x231c4727d76386f0b62,28,50),(0xd7ac6a59a7e2dd384018,29,44),(0x69ab87d4a67bd1fa3b28,29,47),(0x1fcab1cabe6d95021b128,30,36),(0xbccee6da7e835b79cd0,31,31),(0xfbd7fcfb9f9c4d52084,31,34),(0xc12257d9df2302cd958c,31,36),(0x688dfb3f9f77a44a4c18,31,50),(0x1d7c0d5a7e949a45b9502,31,52),(0x115d998aaad00b14ef2,33,39),(0xff80417554bccec39ada,33,46),(0x32e84682f63cf1460ec,33,48),(0xca5d72cf40b24bace42,34,39),(0x1bb2217de6ee0dfd7664,35,38),(0x1480b76a1cce1c82890e,36,39),(0x210fd55a660185051d00e,36,46),(0xc5b28e5f0f6f6351c2a,38,44),(0xdb8b56c36d9ae41379,38,45),(0x2c3c51d4763e4e4538c,38,48),(0x12a6a64f3c9f113fb2c9,39,44),(0x1d8e090518d6fb28140b,39,50),(0xb4af51396eafe7aa263,39,51),(0x66d1c346fee28c50e3,40,48),(0x87515762666c0b9f906,42,44),(0x3b0ba6d7c4b82e878,42,46),(0x13bca6f839057e74a48b7,44,44),(0x7e1be79356ff048fe7eb,44,49),(0x3d5a9631411b7b76679,44,50),(0x1d1541514cd151d56cba6,46,48),(0x237d620552517113134d6,46,51),(0x3ab1b9131e921c2250e4,49,50),(0x32e6ecf113b6a215b4f9a,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 103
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
theorem conclusion : AffineWireTree.Solves t11776 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11776

namespace W113Vega13.C00.N11778
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11778
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11778.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4546a91f2d493338b6,0x1001020111000,[.raw 2 0x1f7f57f 23 0x1340205320531052c14240221021f021b021a020e0f13]⟩,⟨2,0x95af668c009d2aba4,0x1001010102110,[.raw 2 0x1f777d7 8 0x13302012e020004]⟩,⟨2,0x12c179e324df9bd0b4,0x1001010102111,[.raw 2 0x1f777d5 8 0x133020004012e02]⟩,⟨2,0x8a2a888f100989124,0x1021010100111,[.raw 2 0x1f777d5 10 0x12b0222020206012e02]⟩,⟨2,0xc79ba511dbdca9c04,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x8d1546a30b3ae7048,0x1001012100111,[.raw 2 0x1f777d5 12 0x133012c012b020008012e02]⟩,⟨2,0x2748d7739ad9fc06e,0x110102011000,[.raw 2 0x35dfd7f 12 0x12e020133012c012b020008]⟩,⟨2,0x180a1b92ec8c05e9ba,0x110101012000,[.raw 2 0x35dddff 8 0x12e020133020004]⟩,⟨2,0x2e81051e49564928ac,0x1002100111000,[.raw 2 0x1fdf57f 21 0x12d02053305320a31052c0421021b021a020e0f11]⟩,⟨2,0x208f4384bc96e20d2,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12d0205320531052c14240221021f021b021a020e0f13]⟩,⟨2,0x9c1630cc51e72b92c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1090faec96719d51ea,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020206012f02]⟩,⟨2,0xebfb1443cbfe40d34,0x120100111100,[.raw 2 0x37df55f 10 0x12e0222020206012b02]⟩,⟨2,0x25badb371575cc5d58,0x110121000111,[.raw 2 0x35ddfd5 23 0x5320531052c14240221021f021b021a020e0f13013402]⟩,⟨2,0x6055e49938dd5b8da,0x120101011001,[.raw 2 0x37ddd7d 10 0x12e0200040132020204]⟩,⟨2,0xe97f8a7d1f57b8724,0x1021010100110,[.raw 2 0x1f777d7 10 0x132020204012e020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11778.length) := [(0x692563656afd11dc20,2,19),(0x2d9b8f3754828d8036,2,39),(0xa0caaef90a31c66d0,13,18),(0x5835d821df2a0ddc4,13,25),(0x417c0511865708e92,13,46),(0x2242b40329d7718480,14,14),(0x21dddc47227a7749b4,14,16),(0x1804210ea13efe1dc0,14,19),(0x15559db6bc8135c030,14,35),(0x86f39f726012e4e748,14,47),(0x53bbc36a2aa62a00e,14,51),(0x2c40b32643d5bac818,15,35),(0x233b8161fd465336f0,15,45),(0xd9ec03c2b4c3a6248,15,48),(0x28ca6e9a42365115fc,15,51),(0x7c282dc977d526ce8,16,33),(0x4f3638738f77eb1080,17,36),(0xa2cc5197aef26a41a,17,48),(0x67624f8903c1f3d1a0,17,50),(0x17a0dcc15c787a2fec,18,33),(0x2ad5e033e1fc4fdce0,21,49),(0x3433de7c19c5ce67fa,21,50),(0x6b47c0529cb9f00a2,21,51),(0x13d1cdab028c3f3c10,22,35),(0x8240bf85977c1af1dc,22,36),(0x37d8dd2084c442dce8,22,50),(0x224b0fc36227027bc2,22,51),(0x182ae13ca03e059bac,23,36),(0x3bd27d187a2dc82260,24,34),(0x1770154dfae2eab84e,24,44),(0x6c993fc4396ed5a294,24,45),(0x2499e081d194739e1c,24,49),(0x1005711c0b34af0b0e,24,51),(0x18cbf5ab8bec4cf848,25,26),(0x1064f256ff38148d54,25,29),(0x238e4c69f06e88f41c,25,33),(0x30c1e3596968baa9cc,25,43),(0x2e299041efc0ee546,25,45),(0x1ec19307678197352,25,46),(0x8253d4a92a00795238,26,35),(0xda6f05f1967b92e99e,26,48),(0x3a680871a184539e12,26,50),(0x688ee7605720685da6,26,52),(0xc5f49bcecd03ea69d8,27,34),(0x5b27ff5095556a3ac,27,50),(0xcb43555b16fa202954,28,36),(0xa19f9c649ca9bb958,29,29),(0x2ecea1f58d8aef9640,29,44),(0x3ec1fa01a7b6506306,29,49),(0x8656002f0a842dea98,29,51),(0x142c839e625e7f45130,31,36),(0x20c58f4e28deef48a2,32,45),(0x1c420d24433bc35c90,32,49),(0x28f951a8a2c713802c,33,35),(0xc76559f5080acc96e,33,43),(0xa481056e0752475f2,33,46),(0xb0582838a96992591a,33,48),(0x222d80bea80658478c,33,50),(0x38db270176096aff2,34,42),(0x1229a091bc009e9cbc,35,38),(0x1434f3b92f68f2c042,35,40),(0x14dd81c93cfa4e7b4a,36,38),(0x19a0de376dfe9c07f6,36,39),(0x2cc97661bbf5d92c0,38,48),(0x171db4cfc3ef255b,38,49),(0x76eaf99b08e7998b9,39,44),(0x278cba149a9b85aa0,40,48),(0x1819db96d5f9313ce7,41,45),(0x468374725ebae19f1,41,49),(0x9cee8af078064d4c3,42,44),(0x71dab07d6bafaca7f,42,49),(0x4596c647633c39ba0,42,51),(0x76d79e053d7a3a63cc,44,44),(0x5640fcf0d66d001630,44,45),(0xe64a083c5e5d4b4c82,46,46),(0x74f1081d607ac96182,50,51)]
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
theorem conclusion : AffineWireTree.Solves t11778 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11778

namespace W113Vega13.C00.N11779
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11779
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11779.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x6bc3df58d5fdbe1a2776,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013402]⟩,⟨2,0x5aebd68ee2cf8541cb4a,0x110201000111,[.raw 2 0x35fdfd5 8 0x13402012d020704]⟩,⟨2,0xbff90081ec803945eee,0x110102011000,[.raw 2 0x35dfd7f 12 0x12e020133012c012b020008]⟩,⟨2,0x39ec905715144a24ffb8,0x110101012000,[.raw 2 0x35dddff 8 0x12e020133020004]⟩,⟨2,0x23707c81fab710105dc0,0x120101011000,[.raw 2 0x37ddd7f 10 0x12e02012b0222020206]⟩,⟨2,0x119140a8d486ed87859e,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x25bfb75a9fde610bb714,0x1001010102111,[.raw 2 0x1f777d5 8 0x133020004012e02]⟩,⟨2,0x1fa5ed2d010ece1ccab0,0x1001012100111,[.raw 2 0x1f777d5 12 0x133012c012b020008012e02]⟩,⟨2,0x8f884e39dd6adf00902,0x112101010001,[.raw 2 0x35dddfd 12 0x1340131012d020408013302]⟩,⟨2,0x1b96a47bf3f3e5748526,0x120100111100,[.raw 2 0x37df55f 10 0x12e0222020206012b02]⟩,⟨2,0x53e35299b51fed790c2,0x1002100111000,[.raw 2 0x1fdf57f 21 0x12d02053305320a31052c0421021b021a020e0f11]⟩,⟨2,0xd566185efcd2650be76,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204012f02]⟩,⟨2,0x7e8666a6e4ef154dcc4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13002012f02]⟩,⟨2,0x351b056b644f2f468ea,0x112011000011,[.raw 2 0x35f5ff5 8 0x12f02012d020204]⟩,⟨2,0xcee3060ece1a7474df8,0x120101011001,[.raw 2 0x37ddd7d 10 0x12e0200040132020204]⟩,⟨2,0xf8eb760123f89aec750,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11779.length) := [(0xa5ffa95ff88dc0aad4bc,2,16),(0x13c85598f9e3a130af54,2,19),(0x1f1c8a7b4f119c492708,13,13),(0x437c863bad2baf901e14,13,18),(0x57272e0b0ff14894c0c,13,26),(0xf6e4f8fbee50309fd2c,13,49),(0xca3b57c65ab39cecf954,13,51),(0x26624978da82f814e6dc,14,25),(0x51d4899e81e487b255fc,14,47),(0x48e4d86d66e20dd123fa,14,50),(0xbeeff38b01a7d4838c8,14,51),(0x784def2c34f4af246034,15,48),(0x1d29dfb2850432b8b81c6,15,51),(0x47c196ff615d10120208,16,26),(0x29953313a1ec466be8b4,16,33),(0x50c3ef180d69f87c1060,16,49),(0x2644fa5725c5ab3c44e4,17,25),(0x33fa4f7663b21fc94c66,17,44),(0x92842c7c85bce2a2a29e,17,50),(0x492b16c312d473406064,18,26),(0x278a0014278ab6a84fd4,18,48),(0x4784599efd89d51e8940,19,26),(0x21890c2e016b56842aa8,19,33),(0x137a26f08c718c62aba4,19,44),(0xbfeb6f5c448ed868824c,21,35),(0xb6c1d14c5b97caea5ee4,21,36),(0x58bba683c59cc68182a8,21,50),(0x3c1782dd659199e00616,21,51),(0x34400b72ac3a98cca094,22,50),(0x1220c399b85e41f7a694,23,25),(0xb2588c6ec012a7e77ad6,23,50),(0x1fff7dff5993886724c0,24,24),(0x5337a72ff157df5b0c3c,24,25),(0x4042ba65de622eaaf0e8,24,44),(0x57f3607d23833e6c3ad2,24,45),(0xd8fe01a88f959a116ffc,24,48),(0xe97cebbec2f52c51b2c4,24,49),(0xbaa877fd8557e7cd08a,24,50),(0x1aec01907de7a9b9a2088,24,51),(0x3ba9f4f4504133a8e64,25,29),(0x2641af7629661532c6c,25,33),(0x1a6e731e65a5e38c6a8,25,38),(0xbde0838d4c136b205f92,25,46),(0xe44ed7bcfdd2901e540a,26,49),(0x45eff5d1311ed2eddd1a,27,50),(0x8a66fc6b5fd253455db0,29,44),(0x52ca6d903c8c16b126e2,30,52),(0x146dc6adfffb65681ef4,31,50),(0x5248467a3e1191121510,32,36),(0x3a267f47886541768044,32,46),(0x905e04fe08233625ec90,33,36),(0x7cd68e07486dabe45eae,33,46),(0xcd1a720448144c486370,33,48),(0xfe0761150f9ba93910e,34,42),(0x9e1320154b5f9dd74ea,35,42),(0x376a0e0c658b3a04bb74,36,38),(0x35831c762d1b4e8502a8,36,40),(0x2374aa948815740bb207,38,45),(0x14841dec5c780ece6658,38,46),(0xde21c6b559c3b2e0ed0,38,48),(0x263d6c712177472974d3,38,49),(0x2f260e5d46c890e2aa6,38,50),(0xa4a8e6d8cfc97cece2c,39,44),(0x33e9481a7ff6285cb28,39,49),(0x7c8d2de0574ba9b070e,39,50),(0xc7973483a4e1e0698e,40,45),(0xc2606dd05b3ed2cc67e,40,46),(0xaee7bf641d10cac2459,40,48),(0x155f01311d7d84c18539,40,49),(0xcbf192da661117f225f,41,45),(0x54012d07861eb07751b,41,48),(0x10c44b4e2920463cc394,41,49),(0xa3d7064992e48b39e,42,44),(0x575ce0e496cdf4680b5,42,52),(0x9668a68abb3aa3674c69,44,44)]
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
theorem conclusion : AffineWireTree.Solves t11779 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11779

namespace W113Vega13.C00.N11783
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11783
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11783.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x19f8b265d67c3cbe,0x1120100111100,[.raw 2 0x17df55f 23 0x5330532052e0a2d0a230a220221040f040e0f13013002]⟩,⟨2,0xb49548bbf59a4bf6,0x110201000110,[.raw 2 0x35fdfd7 12 0x133020132012f012d020708]⟩,⟨2,0x7b7ef2d102abb330,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204012f02]⟩,⟨2,0x30433837d0dac22c,0x110201000111,[.raw 2 0x35fdfd5 8 0x13102012d020704]⟩,⟨2,0x56ac3f5140b3972,0x1102100111000,[.raw 2 0x17df57f 10 0x12d020b040130020204]⟩,⟨2,0x3aebf98f3dc80404,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d02012f020204]⟩,⟨2,0x87be03ffc747e680,0x120101011000,[.raw 2 0x37ddd7f 23 0x12e020533053205301422021802160215020e020d0f13]⟩,⟨2,0x1dbe25d33f09b22,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x6dd074c672991ff4,0x1001200111000,[.raw 2 0x1f7f57f 27 0x12d0205310a300a2c1e240a22061f041b021a020f040e020d2317]⟩,⟨2,0x3f24e618d673039c,0x112011000011,[.raw 2 0x35f5ff5 8 0x12f02012d020204]⟩,⟨2,0x3b402cf22da548,0x110211000011,[.raw 2 0x35f5ff5 10 0x12f022404012d020204]⟩,⟨2,0x334be46e81a5bace,0x12011000111,[.raw 2 0x3df5fd5 10 0x130020204012d020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11783.length) := [(0x61fe5585b4a6d12e0,1,51),(0x34db7afd5305c61d4,3,13),(0x4f65ae4c60260d8,3,16),(0x2e837ff38b536c60c,11,13),(0x4f2e0fb2997d0874,11,24),(0x3c3f2422e2b9a448,11,26),(0x7386b073478f44a8,11,29),(0x231815ff1c7a4cf4,11,33),(0x769da9a24377439c,12,22),(0x3bc1227835627414,13,18),(0x198e3f50f9437f10,13,25),(0x1553f5074087f2990,13,35),(0x9638e60138e5724a,13,46),(0xa96cf3930a064936,13,47),(0x35cf3c4972860970,14,16),(0x17023c62c0b6365b8,14,35),(0xb448432f4e76521a,14,43),(0x798142fb4bd04820,16,26),(0x2b9bab19930988a54,16,35),(0x77f0f1ae482741e6,16,46),(0x489486bd5c3e3c58,16,50),(0xba375e42df50921e,16,51),(0x1763be9470325a44,17,36),(0x1eba01bff09b0099e,17,45),(0x23aaa096fe0173aa,18,44),(0x241dd787bd894dc0,18,46),(0x13019950e7b293542,18,50),(0x29ef2065f35689a8,19,25),(0x333277c87a821a14c,19,35),(0x7b84795d11cc3e62,19,51),(0xc44708e44ef4fb04,20,35),(0x24b2ccfcdc2166eb0,22,35),(0x3a9bd1a8734da10c,22,50),(0x21e8d844aee463e88,23,34),(0xafae8322f98e83b8,23,36),(0x585f6d7d03473d20,24,24),(0x14112adbee65cb280,24,36),(0x5bb35b5cde34dc2,24,40),(0x289bd39d692ea06c,25,25),(0x27a0cf131b777bcc,25,29),(0x19c42d431e855b6f2,25,46),(0x4fdb60bc89c3fdd4,26,26),(0x1503f6e33475aa40,26,36),(0x69ec28ea1fc5bec,26,45),(0xd5628520307e4ad8,26,46),(0xea9b4478a7e588ec,26,50),(0x1fe42e232312ada5e,26,51),(0x27689be017e4b216c,27,34),(0xaeab01df166d9c54,28,36),(0x2d270af18fa0cfdc,29,35),(0x1146ce88bd126e090,30,46),(0xd32386f292d746de,30,50),(0x403cd6f82680f1d40,31,34),(0x13b4399f7630397b4,31,36),(0x311c9b8c2918afa8,31,50),(0x8d34f1c8d77eb9e6,31,51),(0x753737af4fd116d0,32,34),(0xa9e311e73c42da34,32,36),(0x2103adb205f2cda6,32,45),(0x1b77f4096b447d164,33,36),(0x171f6b68d8ae33310,33,46),(0x23e62d27ad8a7d14,33,51),(0x202ce6b7d4260510,34,38),(0x6d0a78ada91768b6,34,44),(0xb3e4298ad02cf4e,35,39),(0x461863795bd484a,35,41),(0x2fe6c4e4abb2dc00,36,38),(0x66c4c316dee1814,38,45),(0x4df1b79ff96b46c,39,46),(0x15f6f3bea282e967,40,46),(0xfc397766534e0f3,40,48),(0x792726d6381bc85,40,50),(0xf7371f02c15dbde,41,46),(0x4f828d04a89dea2,41,48),(0x183d3435661e6b52,42,48),(0x829264c6e4824dc4,43,43),(0x7fa71b26011f9a5f,44,44),(0x43157f50a8f1880af,44,47),(0x1698727766e7e63d4,48,48),(0x2ff8bf63d94ac18ad,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t11783 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11783

namespace W113Vega13.C00.N11785
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11785
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11785.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x7045ccb6eeb7314,0x1102100111100,[.raw 2 0x17df55f 10 0x12d020b020206013002]⟩,⟨2,0x2e2f44a704c04528,0x1120100111100,[.raw 2 0x17df55f 21 0x53405320a2e052d14220220020f060e0f11013002]⟩,⟨2,0xec7570a045e33c0,0x110201000111,[.raw 2 0x35fdfd5 21 0x1310205330a2f052e0a2d0a240219061802101411]⟩,⟨2,0x297dab6ba9b7d124,0x110101000112,[.raw 2 0x35ddfd7 6 0x13102013302]⟩,⟨2,0x1907727c2a4c0734,0x1001210111000,[.raw 2 0x1f7757f 21 0x5330a2f052e0a2d0a240219061802101411013102]⟩,⟨2,0x2a81ed574ce321fc,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d02012f020204]⟩,⟨2,0x730c9eda7f5f358,0x1102100111000,[.raw 2 0x17df57f 10 0x12d020b040130020204]⟩,⟨2,0xb51f86b65aa164c,0x1001010111002,[.raw 2 0x1f7757f 6 0x13302013102]⟩,⟨2,0x919b2d6066d4ef8,0x1001200111000,[.raw 2 0x1f7f57f 27 0x12d0205310a300a2c1e240a22061f041b021a020f040e020d2317]⟩,⟨2,0x8c5facffcf528a0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xd9dd7280f144fdc,0x120101011000,[.raw 2 0x37ddd7f 21 0x12e02053405320a301e2202180215060e0a0a1411]⟩,⟨2,0x11c706ef3908eb04,0x12011000011,[.raw 2 0x3df5ff5 10 0x13002012d020b020206]⟩,⟨2,0x1356303ab7a97774,0x112011000011,[.raw 2 0x35f5ff5 8 0x12f02012d020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11785.length) := [(0xd69eaf9936d44e60,11,13),(0x24057a194e05bf300,11,26),(0x672390f76a6f400,12,25),(0xe5ca51b2f5918e08,12,51),(0x183fd70be2375e5c0,13,35),(0x1f18337b050c6210,13,46),(0x292d906f1ef96550,14,14),(0x793d8f2d3c1f0fd6,14,52),(0x20d074f5b69af008,15,36),(0x33ca207d9300a2c4,15,45),(0xc06d41c6741ce1c,15,46),(0x3448e65781cfc948,16,24),(0xb91f447fc1cde728,16,35),(0xe3b18f1dd3f9b42c,16,46),(0x2f05280a676c1c4,16,48),(0x29a5c07b783ee198,16,50),(0x36946c01a70e4338,17,34),(0x2d9dc06a40dba980,18,35),(0x47b8abac3d9afb10,18,46),(0x1c8700ffccb64bd8,18,50),(0x1c99a414d14ccae4,18,52),(0x66f34624289cb818,19,46),(0x10bf268e1de46ba4,19,50),(0x2856a2edbee4a688,19,52),(0x17733df992286eba,21,52),(0x1474e87dc08abca68,22,35),(0xdd92a2aafbcdd908,22,36),(0x3db68b786475d7ce,22,52),(0x63323b968caaa48,23,36),(0x560a570e5888860,24,34),(0x197239878e509710,24,36),(0x8eb3573bff85477c,24,45),(0x156eaf2703bde3c4,24,47),(0x744f3cdf1a5aba0,24,49),(0x4ae298517e5f6398,25,35),(0x8561ee9d22443140,25,45),(0x5b24dae7ed6685d4,25,46),(0x5f3895b31f4b8a48,25,51),(0x12deadf3eca71d16,25,52),(0x3d69b1aac2bf1cb8,26,35),(0x9b064889ae46c220,26,36),(0x6e0af02ca29d93fa,26,45),(0x15382e1461a5fff0,26,49),(0x11e33540186ea4970,27,34),(0x4d6a2d77d0d0cf8,29,29),(0x4b973ed1d5e0524,29,44),(0x3bdfa564eb74e4e0,29,49),(0xf1cc4b2aee9c3cb8,31,34),(0x89939a2c3e6a2a58,31,36),(0x1df1a4d6ced9525c,31,44),(0x44e31fdcf00018f0,32,36),(0x507553642cff5f24,32,45),(0x671752755d2bcca0,33,36),(0x9656fa4bca11ef4c,33,46),(0x1d05a8d5e776f952,33,52),(0x3ba3767514c9c,34,39),(0x1254b02d52fe98284,34,44),(0x57b307d67b3e1a4,35,39),(0x96702c6c326ce5c,35,40),(0x307388f0780c697c,35,43),(0x257f8eba8514fade8,35,50),(0x1931906ecc7ccefda,35,52),(0x3ddd81a9a065554,36,40),(0x77e7419c8c0fcfc,36,50),(0x748523c72fc50da,39,44),(0x539fe379ee3b08f,40,45),(0x4888a38ac2a8c3e,40,46),(0x8dd1dd805fe7e1a,42,48),(0x14f810ac4fe82164,43,52),(0xd6df086ca8c69548,44,44),(0xf2a9923d217fdc34,44,45),(0x7d6a354e528a1d5e,44,47),(0x1236d8fcffe537e7a,44,49),(0x5c72106af306c4cf,45,51),(0x1f5e92b24e8b4b54,46,46),(0xd54002e4fdb6f300,46,51),(0xb8f1324b3e2a64b0,48,48),(0x3a24eafeb13dbf81,50,52),(0xa271e3e7e953311b,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 86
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
theorem conclusion : AffineWireTree.Solves t11785 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11785

namespace W113Vega13.C00.N11786
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11786
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11786.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2d7aaab0,0x1102100111100,[.raw 2 0x17df55f 10 0x12d020b020206013002]⟩,⟨2,0x6ccd3278,0x110101000112,[.raw 2 0x35ddfd7 6 0x13102013302]⟩,⟨2,0x316eefa0,0x110201000111,[.raw 2 0x35fdfd5 21 0x1310205330a2f052e0a2d0a240219061802101411]⟩,⟨2,0x70c17768,0x1120100111100,[.raw 2 0x17df55f 12 0x12e0222020c020208013002]⟩,⟨2,0x3b5d1da4,0x1001210111000,[.raw 2 0x1f7757f 21 0x5330a2f052e0a2d0a240219061802101411013102]⟩,⟨2,0x26008a70,0x120101011000,[.raw 2 0x37ddd7f 10 0x12e02012b0222020206]⟩,⟨2,0x3422392e,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d02012f020204]⟩,⟨2,0xdeda32e,0x1001200111000,[.raw 2 0x1f7f57f 29 0x12d0205340a310a300a2c1e24041f041b041a0210020f020e020d2319]⟩,⟨2,0x1f62f81c,0x1001010111002,[.raw 2 0x1f7757f 6 0x13302013102]⟩,⟨2,0x2e451868,0x12011000011,[.raw 2 0x3df5ff5 10 0x13002012d020b020206]⟩,⟨2,0x2637cd74,0x112011000011,[.raw 2 0x35f5ff5 8 0x12f02012d020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11786.length) := [(0x2def76378,1,1),(0x34d8cd250,1,12),(0xbd9ccfa8,1,13),(0x14e08be8,1,33),(0x549fee554,1,49),(0x4ed30c860,1,50),(0x1c18587a8,2,16),(0x4e2181a50,2,49),(0x5c3a7b1b0,3,12),(0x17c9ba3e8,11,13),(0xfd101a50,11,24),(0x28534968,11,25),(0x66ea72168,11,26),(0x37c26a7d0,11,34),(0x15257e8a8,11,44),(0x6ff31f668,12,12),(0x12c2ed4de,12,35),(0x2dc1dfa90,12,50),(0x1e9fa565a,13,35),(0x56a0b634,15,45),(0x2df2a0a8,16,16),(0x797eab20,16,24),(0x29d089e14,16,35),(0x22418aa08,16,46),(0xf0699a38,16,48),(0xd99b0648,18,46),(0x1878b3688,19,46),(0xe17eef14,21,45),(0x15350bb90,22,35),(0xe045181c,22,36),(0x80eca768,22,45),(0x972c7da0,23,36),(0x630dbcf0,24,36),(0x162cf2d5e,24,45),(0x243969da4,25,35),(0x177078f78,25,45),(0x8f824698,25,46),(0x370671678,26,35),(0x2961cebc8,26,36),(0x1f8ddff0a,26,45),(0x2740062cc,31,34),(0x52cca8ec,31,36),(0x192531cc,31,44),(0x9ec898,31,46),(0xbe6f8dbc,32,36),(0x53ad0324,32,45),(0x1b554d60,33,35),(0x6931c6f8,33,46),(0x9b3f6628,34,34),(0x104f1c66,34,39),(0x4f18ba95c,34,44),(0x4bd42d1a2,34,45),(0x2ab67446a,34,46),(0x21e02074,34,47),(0x544f3adf6,34,49),(0x371c1cd1a,34,52),(0x8b77129,35,39),(0x5c54e3368,35,43),(0x285a8edd2,35,46),(0x78670c497,35,50),(0x29604e9a6,36,48),(0x3d4d56628,36,50),(0x1157ddaa,36,51),(0x2b07d3d1a,36,52),(0x153e7096,39,44),(0x132c98f0a,44,44),(0x3a4474657,44,45),(0x4d68bf4e,44,46),(0xc75d3500,44,47),(0x2d41ea628,44,49),(0xc1c42a04,44,52),(0x8ba4ece7,45,48),(0x8880ba19,45,50),(0x141734b31,45,52),(0x3e235c0ba,46,46),(0x12c27720c,46,50),(0x1d5d31b58,46,51),(0x29ee7834e,48,48),(0x107b32cea,48,52),(0x139728c30,49,49),(0x9fae1f38,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 57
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
theorem conclusion : AffineWireTree.Solves t11786 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11786

namespace W113Vega13.C00.N11789
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11789
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11789.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x41f4f,0x110201000111,[.raw 2 0x35fdfd5 32 0x131025a345a30192e018c2d02290128018224141f0a1a0a1942180a10029819]⟩,⟨2,0x19313,0x1001210111000,[.raw 2 0x1f7757f 32 0x5a345a30192e018c2d02290128018224141f0a1a0a1942180a10029819013102]⟩,⟨2,0x29c4b,0x120101011000,[.raw 2 0x37ddd7f 10 0x12e02012b0222020206]⟩,⟨2,16142,0x21011000011,[.raw 2 0x3f75ff5 12 0x13002012e0222020c020208]⟩,⟨2,0x2445e,0x12011000011,[.raw 2 0x3df5ff5 12 0x1300201340131012d020208]⟩,⟨2,51412,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013002]⟩,⟨2,92286,0x1120100111100,[.raw 2 0x17df55f 12 0x12e0222020c020208013002]⟩,⟨2,17889,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12d0205330530052c0a24021f021b021a0210020e0f13]⟩,⟨2,0x1f8f4,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d02012f020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11789.length) := [(23572,0,0),(48400,0,1),(49526,0,2),(48701,0,3),(48097,0,4),(48136,0,5),(48445,0,6),(48057,0,7),(48124,0,8),(48095,0,9),(48309,0,10),(48315,0,11),(0x112faa,0,12),(24299,1,1),(47647,1,2),(0xd8557,1,3),(48241,1,4),(48223,1,5),(48493,1,6),(48224,1,7),(48217,1,8),(48227,1,9),(48220,1,10),(48241,1,11),(48496,1,12),(0x31c03,1,18),(0x5519c,1,44),(0xfc0c7,1,46),(0x4af4c8,1,49),(24364,2,2),(48309,2,3),(49155,2,4),(48405,2,5),(47343,2,6),(48161,2,7),(48373,2,8),(48403,2,9),(47561,2,10),(48518,2,11),(46444,2,12),(0x36398e,2,36),(0x93571,2,52),(24149,3,3),(48570,3,4),(48302,3,5),(48010,3,6),(48186,3,7),(48273,3,8),(48253,3,9),(47968,3,10),(48315,3,11),(0x5c2edd,3,12),(0x99371c,3,34),(0x345b0d,3,36),(0x28282,3,44),(0x24cc74,3,46),(24249,4,4),(48221,4,5),(48074,4,6),(48042,4,7),(48233,4,8),(48208,4,9),(47988,4,10),(48376,4,11),(48065,4,12),(0x5e2dc,4,35),(24096,5,5),(48237,5,6),(48260,5,7),(48220,5,8),(48265,5,9),(48272,5,10),(48262,5,11),(48241,5,12),(24257,6,6),(48316,6,7),(48236,6,8),(48249,6,9),(48394,6,10),(48156,6,11),(48533,6,12),(0x169ebd,6,45),(24173,7,7),(48238,7,8),(48266,7,9),(48408,7,10),(48172,7,11),(48485,7,12),(24122,8,8),(48214,8,9),(48271,8,10),(48252,8,11),(48256,8,12),(24148,9,9),(48261,9,10),(48223,9,11),(48362,9,12),(24255,10,10),(48103,10,11),(48463,10,12),(24168,11,11),(48047,11,12),(0x246e1,11,25),(0x169057,11,44),(0x130368,12,12),(0xa564e,12,26),(0x35abd1,12,35),(0x31311,12,36),(0x12ff69,12,46),(0x1c3ce6,12,52),(0x56d47,14,45),(0x2e813,14,50),(0x208e9,14,52),(21976,16,24),(0x331fa,16,44),(0x6096f,18,51),(0x3c9c3,19,35),(0x3ab90,19,46),(0x754a5,20,35),(0xd661e,22,36),(61826,23,35),(49944,23,45),(0x196a0e,24,36),(0x107284,24,45),(0xbbe30,24,50),(0x7e52c,24,52),(0x326bd,25,35),(0x4211e,25,45),(82721,25,46),(0x2ab46,25,49),(0x47086,26,35),(0x2590d,26,36),(0x25de5,26,45),(0x8b8bc,26,46),(0xbee32,26,49),(0xe1821,26,52),(0x6a144,31,34),(0x51a9c,31,50),(0x6037f,33,35),(57723,34,39),(0xa04e8,34,44),(0x102b20,35,36),(58770,35,41),(0x167d6c,35,43),(56628,35,45),(0xdb8d2,35,51),(0xa8d91,36,36),(0xb22b4,36,43),(0x21e687,36,46),(0x36bff7,36,51),(2532,42,50),(0x6a312,44,44),(0x128d32,44,45),(19589,44,50),(0x2ab68,44,52),(0x94cbb,45,46),(0x96ac0,45,48),(0x32462,45,51),(0xee20c,46,46),(0x99ebf,46,51),(0xc76ab,46,52),(0xb0b2b,48,50),(0xd0dc2,49,51),(0x2f74a,50,50),(0x1c46d8,50,51),(0x7fe8e,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1084,![10,40,-4,14,21,-5,14,-17,-5,-5,-25,12,9]),(1128,![40,-6,-36,-12,11,4,-10,4,4,5,-7,0,-27]),(930,![7,-12,40,11,17,2,-18,-6,2,1,-15,8,-29])]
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
theorem conclusion : AffineWireTree.Solves t11789 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11789

namespace W113Vega13.C00.N11790
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11790
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11790.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4282e,0x110201000111,[.raw 2 0x35fdfd5 8 0x13102012d020704]⟩,⟨2,11135,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013102]⟩,⟨2,0x1ea69,0x120101011000,[.raw 2 0x37ddd7f 19 0x12e0205341422021802160215020e020d0f0f]⟩,⟨2,50193,0x1102100111000,[.raw 2 0x17df57f 10 0x12d020b040130020204]⟩,⟨2,0x1dc83,0x120101010001,[.raw 2 0x37dddfd 25 0x1330205340532052e052d0a23021a021802160210020e0a15]⟩,⟨2,53813,0x1001200111000,[.raw 2 0x1f7f57f 29 0x12d02053405330532052c14240a22061f041b021a0219020f040e1e19]⟩,⟨2,0x1ff5a,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d02012f020204]⟩,⟨2,0x186d2,0x1120100111100,[.raw 2 0x17df55f 12 0x12e0222020c020208013002]⟩,⟨2,0x20b35,0x12011000011,[.raw 2 0x3df5ff5 10 0x13002012d020b020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11790.length) := [(12017,0,0),(24215,0,1),(24393,0,2),(24099,0,3),(23639,0,4),(23272,0,5),(23874,0,6),(24578,0,7),(23279,0,8),(23275,0,9),(24245,0,10),(24455,0,11),(23591,0,12),(12185,1,1),(24299,1,2),(24026,1,3),(23042,1,4),(23086,1,5),(23835,1,6),(24852,1,7),(23104,1,8),(23075,1,9),(24943,1,10),(24530,1,11),(0x1f5aca,1,12),(0x7fac5,1,18),(0x2832d,1,49),(0x221650,1,52),(11226,2,2),(23242,2,3),(22036,2,4),(23971,2,5),(23753,2,6),(23355,2,7),(23982,2,8),(23946,2,9),(25504,2,10),(23147,2,11),(22906,2,12),(0xebfd6,2,36),(11750,3,3),(22900,3,4),(23838,3,5),(23758,3,6),(23719,3,7),(23822,3,8),(23840,3,9),(24724,3,10),(23527,3,11),(0x6c478c,3,12),(0x617bad,3,34),(0x2f9041,3,36),(11599,4,4),(24904,4,5),(23621,4,6),(22307,4,7),(24900,4,8),(24907,4,9),(23964,4,10),(22248,4,11),(23776,4,12),(0x2ab35b,4,36),(12143,5,5),(23773,5,6),(23345,5,7),(24274,5,8),(24274,5,9),(22546,5,10),(23541,5,11),(24528,5,12),(11905,6,6),(23894,6,7),(23788,6,8),(23775,6,9),(24031,6,10),(23806,6,11),(23713,6,12),(12076,7,7),(23359,7,8),(23336,7,9),(25477,7,10),(24000,7,11),(22831,7,12),(0x118f05,7,46),(12126,8,8),(24274,8,9),(22552,8,10),(23545,8,11),(24514,8,12),(12149,9,9),(22539,9,10),(23526,9,11),(24523,9,12),(12100,10,10),(25499,10,11),(23538,10,12),(0x18dc0d,10,35),(11863,11,11),(22911,11,12),(0xc6edb,11,13),(0x127777,11,26),(0x64716,11,29),(0x6fa6f,11,33),(0x24fbb9,11,44),(0xf6ed6,11,45),(0x36a18,11,46),(0xb064e,12,12),(0x166643,12,35),(0x402a9,13,35),(55270,14,26),(0x6e4e4,14,45),(0x39edc,14,50),(4126,15,50),(31452,16,16),(0x1fc39,16,44),(44207,17,35),(23820,17,36),(40760,18,25),(1275,18,35),(0x353ad,18,46),(46658,18,51),(0x9e33b,19,35),(0x310b2,19,46),(0x9b34b,20,35),(0x2c943,23,35),(49465,23,36),(0xae60a,24,36),(0x2b2a5,24,44),(0x140c92,24,45),(0xb3fe2,24,50),(0x48abd,25,46),(81273,25,49),(0x65849,25,51),(99418,25,52),(3752,26,35),(0x48a08,26,44),(0x43c85,26,46),(0x4d5ec,27,50),(0x32c4b,29,36),(0x25265,29,46),(0x173bf8,31,34),(0x79b12,31,46),(96694,31,50),(0x2032a9,34,44),(93352,34,46),(0x22b0ae,35,43),(0xfa3d6,35,45),(83917,36,38),(0x3f110,36,43),(88811,36,48),(0x97ad2,36,52),(1912,38,50),(2519,39,45),(16430,40,45),(0x505bd,44,44),(0xb0c4b,44,45),(0x48f69,44,46),(0x3f86c,44,50),(0xf3062,45,46),(0x144035,46,46),(0x3b24b,46,51),(0x8083c,49,51),(0x8cee6,49,52),(0x1f586,50,50),(0x24b30,50,51),(0x7270f,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1583,![13,40,-8,11,9,1,9,-24,1,1,-16,2,-7]),(23030,![2,-1,-2,-1,3,0,-2,2,0,0,-1,0,-4]),(721,![9,2,-40,-19,-38,12,-3,-21,12,12,32,-26,-17]),(368,![19,31,14,8,-29,-26,3,31,-26,-26,40,25,-22])]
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
theorem conclusion : AffineWireTree.Solves t11790 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11790

namespace W113Vega13.C00.N11792
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11792
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11792.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2a02c,0x110201000111,[.raw 2 0x35fdfd5 32 0x131025a345a30192e018c2d02290128018224141f0a1a0a1942180a10029819]⟩,⟨2,93789,0x120101011000,[.raw 2 0x37ddd7f 10 0x12e02012b0222020206]⟩,⟨2,0x212d9,0x1001210111000,[.raw 2 0x1f7757f 32 0x5a345a30192e018c2d02290128018224141f0a1a0a1942180a10029819013102]⟩,⟨2,32692,0x110101012000,[.raw 2 0x35dddff 8 0x12e020133020004]⟩,⟨2,66294,0x1001010102110,[.raw 2 0x1f777d7 8 0x13302012e020004]⟩,⟨2,0x190aa,0x1120100111100,[.raw 2 0x17df55f 12 0x12e0222020c020208013002]⟩,⟨2,0x18f4d,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013002]⟩,⟨2,97042,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d02012f020204]⟩,⟨2,6145,0x21011000011,[.raw 2 0x3f75ff5 12 0x13002012e0222020c020208]⟩,⟨2,0x1d663,0x12011000011,[.raw 2 0x3df5ff5 12 0x1300201340131012d020208]⟩,⟨2,70855,0x11021000011,[.raw 2 0x3d7dff5 10 0x1300201340224020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11792.length) := [(26200,0,0),(52531,0,1),(52244,0,2),(52354,0,3),(52447,0,4),(52274,0,5),(52339,0,6),(52162,0,7),(52251,0,8),(52209,0,9),(52231,0,10),(52389,0,11),(52392,0,12),(0x4fb379,0,35),(0x5b498a,0,36),(0x6e09b,0,45),(0x3503a,0,52),(26639,1,1),(52258,1,2),(52542,1,3),(52876,1,4),(52091,1,5),(52373,1,6),(51897,1,7),(52190,1,8),(52200,1,9),(51743,1,10),(52593,1,11),(0x176f6f,1,12),(0x57534,1,49),(26139,2,2),(52113,2,3),(52337,2,4),(52304,2,5),(52290,2,6),(52429,2,7),(52483,2,8),(52465,2,9),(52017,2,10),(52346,2,11),(51982,2,12),(0x4f3a87,2,35),(0xa99520,2,36),(0xa44c0,2,51),(0x1e9bb3,2,52),(25935,3,3),(52589,3,4),(52224,3,5),(52453,3,6),(52417,3,7),(52565,3,8),(52643,3,9),(51554,3,10),(52529,3,11),(51660,3,12),(26326,4,4),(52216,4,5),(52353,4,6),(51965,4,7),(52101,4,8),(52093,4,9),(52106,4,10),(52442,4,11),(52605,4,12),(0x3e35ba,4,35),(0xcbc39,4,52),(26171,5,5),(52266,5,6),(52391,5,7),(52320,5,8),(52349,5,9),(52366,5,10),(52239,5,11),(52271,5,12),(26145,6,6),(52222,6,7),(52234,6,8),(52179,6,9),(52405,6,10),(52324,6,11),(52486,6,12),(26190,7,7),(52252,7,8),(52199,7,9),(52818,7,10),(52120,7,11),(52494,7,12),(26039,8,8),(52115,8,9),(52765,8,10),(52173,8,11),(52705,8,12),(26036,9,9),(52816,9,10),(52171,9,11),(52757,9,12),(25970,10,10),(52309,10,11),(51409,10,12),(0x2b2992,10,36),(26169,11,11),(52521,11,12),(0x1a3bd3,12,12),(0x9efda,12,26),(78912,12,33),(0x73693e,12,35),(0x40400,12,45),(0x2ae6bc,12,46),(0x2b33be,12,51),(38272,13,18),(0x38271,14,44),(0x34ae1,15,35),(54093,15,45),(0x2c1ed,15,51),(40749,18,25),(0x4835d,18,34),(0x402fd,18,46),(0x240f8,19,46),(0x4ffc8,21,45),(71565,22,36),(0x1a2a7,23,45),(0xd5d9e,24,36),(0x6d0bd,24,45),(51997,24,50),(0x9db9a,24,52),(0x235dd,25,45),(57929,25,46),(0x22f22,26,36),(0x83a1a,26,45),(0x13db12,26,49),(0x26469,26,51),(0xb5a43,26,52),(0x1536a7,31,34),(0x3b1f9,32,45),(0x5974c,33,46),(0x5817d,33,49),(0x5e9a7,34,35),(0x106ce1,34,36),(2679,34,42),(0xab0fb,34,44),(0xbc034,34,45),(0xfed40,34,50),(0x12ff8c,34,51),(0x84ca6,34,52),(0x6c12f,35,35),(0x331d65,35,36),(0x72841,35,44),(56428,35,45),(0x88844,35,46),(0x1ee9d3,36,36),(0xd31f2,36,45),(0x4debc7,36,46),(0xc2d28,36,48),(2958,39,44),(5646,40,50),(0x1c23eb,44,45),(60024,44,46),(0x1eae06,44,49),(0x8511e,44,50),(0x5a38b,44,51),(0x74878,44,52),(0x28b68,46,46),(0x16af54,46,52),(0x13bc45,48,50),(53467,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(971,![10,40,-2,11,25,-8,4,-18,-6,-6,-22,12,7]),(640,![2,-2,-14,-30,9,-1,7,13,19,21,-35,8,-40]),(1060,![40,-11,-38,-17,7,12,7,-5,-5,-7,11,1,14]),(59448,![1,-1,0,0,0,-4,-2,3,1,2,-1,4,4])]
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
theorem conclusion : AffineWireTree.Solves t11792 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11792

namespace W113Vega13.C00.N11793
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11793
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11793.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x30651,0x110201000111,[.raw 2 0x35fdfd5 8 0x13102012d020704]⟩,⟨2,98507,0x1102100111100,[.raw 2 0x17df55f 10 0x12d020b020206013002]⟩,⟨2,81435,0x120101011000,[.raw 2 0x37ddd7f 19 0x12e0205341422021802160215020e020d0f0f]⟩,⟨2,63019,0x110101012000,[.raw 2 0x35dddff 8 0x12e020133020004]⟩,⟨2,17625,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204012f02]⟩,⟨2,2573,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013102]⟩,⟨2,96281,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d02012f020204]⟩,⟨2,16521,0x1001200111000,[.raw 2 0x1f7f57f 27 0x12d0205340a300f2c282414220a1f061b021a020f060e040d3217]⟩,⟨2,0x26f43,0x1120100111100,[.raw 2 0x17df55f 12 0x12e0222020c020208013002]⟩,⟨2,85241,0x1001010102110,[.raw 2 0x1f777d7 8 0x13302012e020004]⟩,⟨2,0x242c7,0x12011000011,[.raw 2 0x3df5ff5 10 0x13002012d020b020206]⟩,⟨2,24331,0x12011000111,[.raw 2 0x3df5fd5 10 0x130020204012d020b04]⟩,⟨2,8520,0x110211000111,[.raw 2 0x35f5fd5 27 0x5340a300f2c282414220a1f061b021a020f060e040d3217012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11793.length) := [(22430,0,0),(45130,0,1),(44773,0,2),(44906,0,3),(44976,0,4),(44697,0,5),(44828,0,6),(44614,0,7),(44709,0,8),(44706,0,9),(44640,0,10),(0x1dfd2f,0,11),(44879,0,12),(0x2c25e9,0,35),(0x63bf53,0,36),(22911,1,1),(44936,1,2),(45386,1,3),(45446,1,4),(44538,1,5),(44978,1,6),(44137,1,7),(44397,1,8),(44357,1,9),(44477,1,10),(44965,1,11),(45475,1,12),(0x19e81,1,18),(22219,2,2),(44393,2,3),(44753,2,4),(44874,2,5),(44651,2,6),(44841,2,7),(45050,2,8),(45089,2,9),(44545,2,10),(44800,2,11),(44102,2,12),(0x4f6a63,2,36),(0x25df41,2,51),(22256,3,3),(44988,3,4),(44775,3,5),(44722,3,6),(44574,3,7),(45009,3,8),(45040,3,9),(44346,3,10),(44876,3,11),(44151,3,12),(0x87761,3,45),(0x3dc24,3,46),(22566,4,4),(44628,4,5),(44868,4,6),(44418,4,7),(44649,4,8),(44661,4,9),(44508,4,10),(44890,4,11),(44923,4,12),(0x4f7b9,4,35),(0x4e604d,4,36),(22388,5,5),(44762,5,6),(44863,5,7),(44739,5,8),(44730,5,9),(44892,5,10),(44729,5,11),(44846,5,12),(22390,6,6),(44682,6,7),(44813,6,8),(44841,6,9),(44656,6,10),(44797,6,11),(44645,6,12),(22550,7,7),(44856,7,8),(44803,7,9),(45076,7,10),(44652,7,11),(44643,7,12),(22275,8,8),(44560,8,9),(45038,8,10),(44712,8,11),(45305,8,12),(22248,9,9),(45076,9,10),(44724,9,11),(45320,9,12),(22396,10,10),(44683,10,11),(44169,10,12),(22405,11,11),(0x2ced67,11,12),(0x695c9,11,14),(0x2cb878,11,26),(0xa6ea5,11,33),(0x563d33,11,44),(60140,11,52),(0x13bb95,12,12),(0x2299e,12,18),(0x9c004,12,26),(0x745ca6,12,35),(0x76aaa,12,45),(0x14dc77,12,46),(0x42238d,12,51),(0x461bf,13,35),(0xa0559,14,36),(0x1ff56,14,45),(0x1bd8d,15,35),(0x237a9,15,36),(0x1fe70,15,46),(96154,15,51),(0x8e544,16,46),(830,17,46),(34275,18,44),(0x9e32d,18,46),(1164,18,52),(0x30f09,19,52),(0x47643,23,45),(0x109dca,24,35),(0x1349ed,24,36),(0x275a1,24,44),(0x6a13f,24,45),(97109,24,50),(0x8913f,25,35),(0x548d0,25,46),(84029,25,52),(0x463de,26,35),(0x5e8ce,26,36),(15708,26,44),(0x65898,26,45),(0x3b7dc,26,46),(0x2fe24,26,51),(0x1664ae,31,34),(0x4a440,32,46),(0x1682e0,34,34),(95783,34,40),(0x12b1b2,34,44),(16331,34,50),(0x4b504e,34,51),(0xdf90a,35,35),(0xb14ee,35,44),(0xc127a,35,46),(0x463468,35,52),(0x11b489,36,44),(0x31d9a2,36,46),(0x23c7b1,36,52),(389,40,50),(0x1ed5f3,44,45),(0x69e1e,44,50),(0x5db9d,44,51),(0x4c285,45,51),(0x9b07f,48,50),(0x71a6b,49,49),(0x2d9fc,50,50),(0x10cac4,51,52),(0x85718,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1010,![12,40,-2,12,22,-7,5,-21,-6,-6,-16,7,8]),(590,![1,14,-20,-21,1,4,-5,1,17,18,-15,2,-40]),(0x1f2ca,![4,-1,-4,-2,1,2,1,-2,-1,-1,2,-1,1])]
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
theorem conclusion : AffineWireTree.Solves t11793 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11793

namespace W113Vega13.C00.N11794
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11794
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11794.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x25c3d0b2c9b442,0x1001020111000,[.raw 2 0x1f7f57f 27 0x131020f300f2c322414220221081f061b021a020f080e020d3217]⟩,⟨2,0x1a47cc23442ca,0x1102100111000,[.raw 2 0x17df57f 10 0x12d020b040130020204]⟩,⟨2,0x61684ad027b76,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x26ed68fe0f6c4,0x1120100111100,[.raw 2 0x17df55f 12 0x12e0222020c020208013002]⟩,⟨2,0x6a3d653ed683a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1310224020206012f02]⟩,⟨2,0x14639fccd3da38,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d02012f020204]⟩,⟨2,0x414bf97654c1a,0x120101011000,[.raw 2 0x37ddd7f 10 0x12e02012b0222020206]⟩,⟨2,0xacc1d7e7dbd0,0x11012000011,[.raw 2 0x3d77ff5 10 0x13002012c020c020306]⟩,⟨2,0x40e19d9744f22,0x1021010100111,[.raw 2 0x1f777d5 10 0x12b0222020206012e02]⟩,⟨2,0x4394a4f6e4616,0x110121000111,[.raw 2 0x35ddfd5 27 0xf300f2c322414220221081f061b021a020f080e020d3217013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11794.length) := [(0xe166fe892b298,2,16),(0x6debf5e6d835c,2,39),(0x753fbd74b20c0,11,15),(0x753fbd74b20c0,11,26),(0x2ad93899663b10,11,33),(0x1a3dbf15be88b4,12,18),(0x195df904aa458c,12,26),(0xd678943e882d78,12,33),(0x29fc64ef97412,12,39),(0x1b2929c0e9ef7e6,12,49),(0xfa52c1b6847f4,13,35),(0x1a39cb0a510eea,13,49),(0x1df93d7c6f25b8,14,14),(0x40c8b0f6f26e0,14,19),(0x40847c7bbe1420,14,35),(0x1ea5710bbc1d4,14,42),(0x4eae3a1470c60,14,44),(0x67653470fb826,14,48),(0x273cf9c727a6a8,15,35),(0x508f6baf1b63b8,15,45),(0x2941d4408814ac,16,35),(0x3f7d71674bd904,17,34),(0x4e8d3fc57f69cc,17,36),(0x2395598f466eb8,17,44),(0x3bd61497da08c8,18,36),(0xc359eba750a4,18,44),(0x204b0b65895ec,19,33),(0x138b38758ad9a4,21,35),(0x262a2a03161840,21,45),(0xc234c7858f6a8,22,34),(0x6ff5fcdb546b98,22,36),(0xcccf866c73336,22,44),(0x23853cc21b1a50,24,34),(0x142160a11d3fe4,24,45),(0xda22f4878ed0,25,25),(0x265f7095e82480,25,35),(0x33aa22ea5ea1ce,25,45),(0x442aec6a5ca10,25,46),(0xda22f4878ed0,26,26),(0xa29f81bf5fa50,26,33),(0x60d3ffa7e054e4,26,35),(0x247ccd81ad2ace,26,45),(0xb721a6d25daaa,26,49),(0x110065c77e82e8,27,34),(0x12c53d06369816,27,44),(0x3e608ee233084,29,29),(0x1afe49bc3a588,29,44),(0x2b1c5a06adadd4,29,45),(0x1026b2da18ad8,30,35),(0x259fb3134e0b98,31,34),(0x1574daf95bc0a8,31,35),(0xc1cb4b0784ebc8,31,36),(0x822baa81587c60,33,35),(0x9d291e139d9c0,33,36),(0x239656d0107e7c,33,45),(0x202f7deac4ba5a,33,46),(0xecad01b357018,33,49),(0x6efbd9e18ffc2,34,42),(0x4dd0db8846d10,35,38),(0x43a0657d0f65a,35,40),(0x29e30f0b5383e,35,41),(0x5fbcedbfc3414,36,39),(0x5049dca14e252e,36,46),(0xbd375e9b1e5f2,36,49),(0x1388fdf721aa,39,44),(0x1e1241a663bce,41,45),(0x150eb8be4f90a,42,44),(0x586833083aa1a,42,48),(0x3b648314446961,44,45),(0x2c60fe6cf338db,44,48),(0x20f05db95f6f13,46,49),(0x60bc236201d59,48,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 77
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
theorem conclusion : AffineWireTree.Solves t11794 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11794

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve11794 : AffineWireTree.Solves t11794 goal := N11794.conclusion
theorem solve11793 : AffineWireTree.Solves t11793 goal := N11793.conclusion
theorem solve11792 : AffineWireTree.Solves t11792 goal := N11792.conclusion
theorem solve11791 : AffineWireTree.Solves t11791 goal := AffineWireTree.combine t11791 l11791 goal solve11792 solve11793
theorem solve11790 : AffineWireTree.Solves t11790 goal := N11790.conclusion
theorem solve11789 : AffineWireTree.Solves t11789 goal := N11789.conclusion
theorem solve11788 : AffineWireTree.Solves t11788 goal := AffineWireTree.combine t11788 l11788 goal solve11789 solve11790
theorem solve11787 : AffineWireTree.Solves t11787 goal := AffineWireTree.combine t11787 l11787 goal solve11788 solve11791
theorem solve11786 : AffineWireTree.Solves t11786 goal := N11786.conclusion
theorem solve11785 : AffineWireTree.Solves t11785 goal := N11785.conclusion
theorem solve11784 : AffineWireTree.Solves t11784 goal := AffineWireTree.combine t11784 l11784 goal solve11785 solve11786
theorem solve11783 : AffineWireTree.Solves t11783 goal := N11783.conclusion
theorem solve11782 : AffineWireTree.Solves t11782 goal := AffineWireTree.combine t11782 l11782 goal solve11783 solve11784
theorem solve11781 : AffineWireTree.Solves t11781 goal := AffineWireTree.combine t11781 l11781 goal solve11782 solve11787
theorem solve11780 : AffineWireTree.Solves t11780 goal := AffineWireTree.combine t11780 l11780 goal solve11781 solve11794
theorem solve11779 : AffineWireTree.Solves t11779 goal := N11779.conclusion
theorem solve11778 : AffineWireTree.Solves t11778 goal := N11778.conclusion
theorem solve11777 : AffineWireTree.Solves t11777 goal := AffineWireTree.combine t11777 l11777 goal solve11778 solve11779
theorem solve11776 : AffineWireTree.Solves t11776 goal := N11776.conclusion
theorem solve11775 : AffineWireTree.Solves t11775 goal := N11775.conclusion
theorem solve11774 : AffineWireTree.Solves t11774 goal := AffineWireTree.combine t11774 l11774 goal solve11775 solve11776
theorem solve11773 : AffineWireTree.Solves t11773 goal := AffineWireTree.combine t11773 l11773 goal solve11774 solve11777
theorem solve11772 : AffineWireTree.Solves t11772 goal := N11772.conclusion
theorem solve11771 : AffineWireTree.Solves t11771 goal := N11771.conclusion
theorem solve11770 : AffineWireTree.Solves t11770 goal := AffineWireTree.combine t11770 l11770 goal solve11771 solve11772
theorem solve11769 : AffineWireTree.Solves t11769 goal := N11769.conclusion
theorem solve11768 : AffineWireTree.Solves t11768 goal := N11768.conclusion
theorem solve11767 : AffineWireTree.Solves t11767 goal := AffineWireTree.combine t11767 l11767 goal solve11768 solve11769
theorem solve11766 : AffineWireTree.Solves t11766 goal := N11766.conclusion
theorem solve11765 : AffineWireTree.Solves t11765 goal := AffineWireTree.combine t11765 l11765 goal solve11766 solve11767
theorem solve11764 : AffineWireTree.Solves t11764 goal := N11764.conclusion
theorem solve11763 : AffineWireTree.Solves t11763 goal := N11763.conclusion
theorem solve11762 : AffineWireTree.Solves t11762 goal := AffineWireTree.combine t11762 l11762 goal solve11763 solve11764
theorem solve11761 : AffineWireTree.Solves t11761 goal := AffineWireTree.combine t11761 l11761 goal solve11762 solve11765
theorem solve11760 : AffineWireTree.Solves t11760 goal := AffineWireTree.combine t11760 l11760 goal solve11761 solve11770
theorem solve11759 : AffineWireTree.Solves t11759 goal := AffineWireTree.combine t11759 l11759 goal solve11760 solve11773
theorem solve11758 : AffineWireTree.Solves t11758 goal := N11758.conclusion
theorem solve11757 : AffineWireTree.Solves t11757 goal := N11757.conclusion
theorem solve11756 : AffineWireTree.Solves t11756 goal := N11756.conclusion
theorem solve11755 : AffineWireTree.Solves t11755 goal := AffineWireTree.combine t11755 l11755 goal solve11756 solve11757
theorem solve11754 : AffineWireTree.Solves t11754 goal := AffineWireTree.combine t11754 l11754 goal solve11755 solve11758
theorem solve11753 : AffineWireTree.Solves t11753 goal := N11753.conclusion
theorem solve11752 : AffineWireTree.Solves t11752 goal := N11752.conclusion
theorem solve11751 : AffineWireTree.Solves t11751 goal := AffineWireTree.combine t11751 l11751 goal solve11752 solve11753
theorem solve11750 : AffineWireTree.Solves t11750 goal := N11750.conclusion
theorem solve11749 : AffineWireTree.Solves t11749 goal := AffineWireTree.combine t11749 l11749 goal solve11750 solve11751
theorem solve11748 : AffineWireTree.Solves t11748 goal := AffineWireTree.combine t11748 l11748 goal solve11749 solve11754
theorem solve11747 : AffineWireTree.Solves t11747 goal := N11747.conclusion
theorem solve11746 : AffineWireTree.Solves t11746 goal := AffineWireTree.combine t11746 l11746 goal solve11747 solve11748
theorem solve11745 : AffineWireTree.Solves t11745 goal := AffineWireTree.combine t11745 l11745 goal solve11746 solve11759
theorem solve11744 : AffineWireTree.Solves t11744 goal := AffineWireTree.combine t11744 l11744 goal solve11745 solve11780
theorem solve11743 : AffineWireTree.Solves t11743 goal := N11743.conclusion
theorem solve11742 : AffineWireTree.Solves t11742 goal := N11742.conclusion
theorem solve11741 : AffineWireTree.Solves t11741 goal := AffineWireTree.combine t11741 l11741 goal solve11742 solve11743
theorem solve11740 : AffineWireTree.Solves t11740 goal := N11740.conclusion
theorem solve11739 : AffineWireTree.Solves t11739 goal := N11739.conclusion
theorem solve11738 : AffineWireTree.Solves t11738 goal := N11738.conclusion
theorem solve11737 : AffineWireTree.Solves t11737 goal := AffineWireTree.combine t11737 l11737 goal solve11738 solve11739
theorem solve11736 : AffineWireTree.Solves t11736 goal := AffineWireTree.combine t11736 l11736 goal solve11737 solve11740
theorem solve11735 : AffineWireTree.Solves t11735 goal := AffineWireTree.combine t11735 l11735 goal solve11736 solve11741
theorem solve11734 : AffineWireTree.Solves t11734 goal := N11734.conclusion
theorem solve11733 : AffineWireTree.Solves t11733 goal := AffineWireTree.combine t11733 l11733 goal solve11734 solve11735
theorem solve11732 : AffineWireTree.Solves t11732 goal := N11732.conclusion
theorem solve11731 : AffineWireTree.Solves t11731 goal := N11731.conclusion
theorem solve11730 : AffineWireTree.Solves t11730 goal := N11730.conclusion
theorem solve11729 : AffineWireTree.Solves t11729 goal := N11729.conclusion
theorem solve11728 : AffineWireTree.Solves t11728 goal := AffineWireTree.combine t11728 l11728 goal solve11729 solve11730
theorem solve11727 : AffineWireTree.Solves t11727 goal := AffineWireTree.combine t11727 l11727 goal solve11728 solve11731
theorem solve11726 : AffineWireTree.Solves t11726 goal := AffineWireTree.combine t11726 l11726 goal solve11727 solve11732
theorem solve11725 : AffineWireTree.Solves t11725 goal := N11725.conclusion
theorem solve11724 : AffineWireTree.Solves t11724 goal := N11724.conclusion
theorem solve11723 : AffineWireTree.Solves t11723 goal := N11723.conclusion
theorem solve11722 : AffineWireTree.Solves t11722 goal := N11722.conclusion
theorem solve11721 : AffineWireTree.Solves t11721 goal := AffineWireTree.combine t11721 l11721 goal solve11722 solve11723
theorem solve11720 : AffineWireTree.Solves t11720 goal := AffineWireTree.combine t11720 l11720 goal solve11721 solve11724
theorem solve11719 : AffineWireTree.Solves t11719 goal := AffineWireTree.combine t11719 l11719 goal solve11720 solve11725
theorem solve11718 : AffineWireTree.Solves t11718 goal := AffineWireTree.combine t11718 l11718 goal solve11719 solve11726
theorem solve11717 : AffineWireTree.Solves t11717 goal := AffineWireTree.combine t11717 l11717 goal solve11718 solve11733
theorem solve11716 : AffineWireTree.Solves t11716 goal := AffineWireTree.combine t11716 l11716 goal solve11717 solve11744
end W113Vega13.C00

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C00 FlatVega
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 0 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = false
      rw [pair1]
      exact decide_eq_false (not_le.mpr h1)
    · change decide (11 / 50 ≤ pairMass w 2) = false
      rw [pair2]
      exact decide_eq_false (not_le.mpr h2)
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
    have v0 : Valid t0 x := CanonicalCaseTable.valid 0 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 2364 := eval_mask w 2364 l0 (by decide +kernel)
    have v8832 : Valid t8832 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e8832 : evalLinear l8832 x = signedMass w 5771 := eval_mask w 5771 l8832 (by decide +kernel)
    have v11714 : Valid t11714 x := by
      refine push_valid 38 t8832 ⟨negLinear l8832, true⟩ x v8832 ?_
      change 0 < evalLinear (negLinear l8832) x
      rw [evalLinear_neg, e8832]
      exact neg_pos.mpr (hneg 5771 (by decide))
    have e11714 : evalLinear l11714 x = signedMass w 4920 := eval_mask w 4920 l11714 (by decide +kernel)
    have v11715 : Valid t11715 x := by
      refine push_valid 38 t11714 ⟨l11714, false⟩ x v11714 ?_
      change 0 ≤ evalLinear l11714 x
      rw [e11714]
      exact hpos 4920 (by decide)
    have e11715 : evalLinear l11715 x = signedMass w 3416 := eval_mask w 3416 l11715 (by decide +kernel)
    have v11716 : Valid t11716 x := by
      refine push_valid 38 t11715 ⟨l11715, false⟩ x v11715 ?_
      change 0 ≤ evalLinear l11715 x
      rw [e11715]
      exact hpos 3416 (by decide)
    exact solve11716 x (fun j => hw.nonneg _) (weights_mass w hw) v11716
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
