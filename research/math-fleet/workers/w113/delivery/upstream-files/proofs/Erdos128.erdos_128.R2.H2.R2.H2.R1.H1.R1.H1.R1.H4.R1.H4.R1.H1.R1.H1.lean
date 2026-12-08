import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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

namespace W113Vega13.C12
open QuadraticCertificate FlatCases
def t0 := roots 12 true
def l0 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t2 := AffineClosure.positive t1 l1
def l2 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3 := AffineClosure.positive t2 l2
def l3 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4 := AffineClosure.positive t3 l3
def l4 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t5 := AffineClosure.positive t4 l4
def l5 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t6 := AffineClosure.positive t5 l5
def l6 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t7 := AffineClosure.positive t6 l6
def t8 := AffineClosure.negative t6 l6
def l8 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t9 := AffineClosure.positive t8 l8
def t10 := AffineClosure.negative t8 l8
def l10 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t11 := AffineClosure.positive t10 l10
def l11 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t12 := AffineClosure.positive t11 l11
def t13 := AffineClosure.negative t11 l11
def t14 := AffineClosure.negative t10 l10
def t15 := AffineClosure.negative t5 l5
def l15 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t16 := AffineClosure.positive t15 l15
def l16 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t17 := AffineClosure.positive t16 l16
def t18 := AffineClosure.negative t16 l16
def l18 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t19 := AffineClosure.positive t18 l18
def t20 := AffineClosure.negative t18 l18
def l20 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t21 := AffineClosure.positive t20 l20
def t22 := AffineClosure.negative t20 l20
def t23 := AffineClosure.negative t15 l15
def l23 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t24 := AffineClosure.positive t23 l23
def l24 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t25 := AffineClosure.positive t24 l24
def t26 := AffineClosure.negative t24 l24
def t27 := AffineClosure.negative t23 l23
def t28 := AffineClosure.negative t4 l4
def l28 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t29 := AffineClosure.positive t28 l28
def l29 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t30 := AffineClosure.positive t29 l29
def l30 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t31 := AffineClosure.positive t30 l30
def t32 := AffineClosure.negative t30 l30
def l32 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t33 := AffineClosure.positive t32 l32
def t34 := AffineClosure.negative t32 l32
def t35 := AffineClosure.negative t29 l29
def t36 := AffineClosure.negative t28 l28
def l36 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t37 := AffineClosure.positive t36 l36
def t38 := AffineClosure.negative t36 l36
def l38 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,1]
def t39 := AffineClosure.positive t38 l38
def l39 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t40 := AffineClosure.positive t39 l39
def t41 := AffineClosure.negative t39 l39
def l41 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t42 := AffineClosure.positive t41 l41
def t43 := AffineClosure.negative t41 l41
def t44 := AffineClosure.negative t38 l38
end W113Vega13.C12

namespace W113Vega13.C12.N7
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x5140d780142c07ba5a,0x1110010000112,[.raw 2 0x15f7fd7 8 0x130020c04012802]⟩,⟨2,0x3b048f1f0dbcb23128,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020128020c04]⟩,⟨2,0x58e99eacfe82dbe4da,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x2b1f9b2f9fd612deb0,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x1103d862856b6b8ccc,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7.length) := [(0x20a3b0c81781ab5100,6,25),(0xb092fa63012c02c50,6,38),(0x1d5b8fcc3e2880b890,10,23),(0x75654d2766b581b08,10,24),(0xce00515e304bfe9e18,10,48),(0x25b6e7606026795acc,11,44),(0x5c350bc42aeb085f6c,12,24),(0xe972675dec47f7e838,13,40),(0x1c6f6553ec46f139c6,13,50),(0x48d3fccdd1c7cb4c94,14,25),(0x397e678f2ae138d974,14,29),(0x564b7620dc06c09188,14,35),(0x4234624cba810d5ae6,14,39),(0xf57c61ee77a849216c,14,49),(0x41aece241bf7127262,14,50),(0xb5819f4662665a248c,14,51),(0x1575b212857eba95c,16,18),(0x57ac1231e7698aec90,17,35),(0x61382bddd2d3096d4,18,29),(0x358c7ff1ec6228fa78,18,32),(0x6733e46382311b43ec,18,34),(0x6105b58c6f1269876c,18,36),(0x1f664cbda5434b0190,18,49),(0x1e6287efeec193f672,18,50),(0x47cf9b7e50e4589060,20,40),(0x731cf24965da49470e,20,45),(0x108b8832c4ebe5c642,21,50),(0x756c752f0ea5e90b8,23,25),(0x85421564f6eaa67b60,23,35),(0x7ec0cc0b7b79be0e5e,23,45),(0x3abf50c56d81839984,24,35),(0x17b1deff34b7a78a8a,24,46),(0x1352059862ca4104c6a,24,51),(0x35ade032a53e424a80,25,35),(0x317a9f461bdebe29a,25,38),(0x4bd3100c8739cc3c14,25,40),(0x3e9bab7ac7a975c648,25,50),(0x5db554b26f1daeae88,25,51),(0x31056087d56fd20330,26,50),(0x87f66c914ff44dda30,28,49),(0x27ea40fcb57bb76260,28,50),(0x7fecdebb5fc33e268,29,31),(0x2655f51ca1406e1fd0,29,37),(0x774cb1ec48bc2d688,29,38),(0x5df6e084e9bbd03a86,29,40),(0x85202b7b313e2489c8,29,45),(0x1dd99c398f79079466,29,48),(0x20fc137b8e6fcb3190,30,50),(0x49aae2ffec34c40084,31,35),(0x1f664cbda5434b0190,31,39),(0xb4a2b59601811f6fa,31,50),(0xa71d22b8ca45fc80,32,44),(0x1cee528620b064df6e2,32,48),(0xb4067d1437d94597c,32,49),(0x11465b62ee84d65d2a,33,50),(0x994e37df734c66a9e,35,38),(0xecb406608d06538a4,35,42),(0x103eb6068d3c9bce02,35,44),(0xb1b36e466718994a46,35,46),(0x1330ebb3ea4bf504f60,35,48),(0x25d7d332f1a82d5fbc,37,39),(0xc47393dbfa5572e69a,37,40),(0x13d6c80a426ba1ca65,37,44),(0x4eb628084bb388d6e9,37,48),(0x583da9039ef8b0593,37,51),(0x1da1f9ece41edcbff,38,38),(0x98affa874a7fa007,38,43),(0x107ab1c6159c2a601,38,44),(0xeb0c13820c74dcf06,38,50),(0x13bf760f4772e6ec88,38,51),(0xf59bc33e9e80312736,39,40),(0xb6e0160a176f89952f,39,45),(0x1e2671012ef77afcb,40,45),(0x1143aa2dfd12b63c3f0,40,49),(0x156b52a3aa96d672e,41,50),(0x25cd28f11db508f5d1,43,46),(0xa7a6ef4f0c74498f,44,44),(0xb8f1fb1539c09b077,44,45),(0x20ead90fbd67f8ab1a,44,46),(0x44ea123e96d0ed5d0,44,48),(0x1cc0fc60983a339746,44,49),(0xf6793188530b380044,47,51),(0x235fbd9d4ad61d05c55,48,51),(0x16be387d4aae5a0ef78,49,51)]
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
theorem conclusion : AffineWireTree.Solves t7 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N7

namespace W113Vega13.C12.N9
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xeda40f700bdb2f2dd02,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020128020c04]⟩,⟨2,0x101708906f52750cdc70,0x1110010000112,[.raw 2 0x15f7fd7 8 0x130020c04012802]⟩,⟨2,0x672754be2a8b7ae1222,0x1010110201100,[.raw 2 0x1dd7f5f 19 0x12d0219331932012c012b012a01293223320f]⟩,⟨2,0x36f547d4aaa8ea6efec,0x201101111000,[.raw 2 0x3f5d57f 8 0x133020130020c04]⟩,⟨2,0x27ebeccc28bffa177c8,0x102101111000,[.raw 2 0x37dd57f 6 0x13302012f02]⟩,⟨2,0x3f4c4dcbf94f7d20f9c,0x210010000111,[.raw 2 0x3df7fd5 8 0x130020133020c04]⟩,⟨2,0xdbc11dad82cbd055c4e,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x2c8c87e42229cd8bf04,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x1f0afb4b6df229a77c,0x210110101100,[.raw 2 0x3dd775f 10 0x1330130012d06012e02]⟩,⟨2,0x2d984441a54582b240e,0x121001010011,[.raw 2 0x377ddf5 8 0x134020904012d02]⟩,⟨2,0x325895238e0fbc367b6,0x101001210011,[.raw 2 0x377ddf5 19 0x19331932012c012b012a01293223320f012d02]⟩,⟨2,0x4a9f8cfd57e74e8064,0x1001110121100,[.raw 2 0x1f5775f 24 0x12a0229032614210a1f1e1a66180a140a12029813013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9.length) := [(0xe52c68c344fbd89306,3,41),(0x5f548565e895af7b102,3,43),(0x30955cf807f783cb9bb4,6,25),(0x42373371b4b845482a8,6,38),(0x3e851abd64542453ed0,11,44),(0x3e28138c0a673356108,12,43),(0x2360ac6791c2dc14d20,13,40),(0x4a3a0939bbb0a7f7820,13,50),(0x235223cb7c7ad939154,14,20),(0x4f4ad7bc7d0bf3df584,14,24),(0x1676be26bcd78ac14bf8,14,49),(0x44b1be9d346b7882a40,16,18),(0x195c6a7c80b39be695c,16,44),(0xdf0ff3e1711bb033a20,16,45),(0x16e30567e6e1a23108e0,18,34),(0x304ccade14cdeea7a3e,18,46),(0x2c106311a4675b1ebf46,18,51),(0x31b19334537fa2e9e1b4,18,52),(0x244f9460d8143262dcc,20,31),(0x2c5bdcd6822ede2b5604,20,40),(0x79c65239a20f84e7a98,21,25),(0x194ae156903c658a2dc0,21,48),(0x157e5d5a87dd8c5ece90,21,49),(0x2cc3492f32f99c16c7a,22,39),(0xee6e208cf3693657d26,22,49),(0x7976645ed441486aca0,22,50),(0x907b08369c84625f50,23,25),(0x6c3daa398d282da54e,23,43),(0x1f8e1505932b21c5a60,23,52),(0x8b36f119827d519b0,24,44),(0x2bf8f0c5a74024b6c1a,24,45),(0xb1ec45aaf47131b204,25,38),(0x18b95ff747ff1c318d96,25,40),(0x78ab28b0c7ed414a4e,25,43),(0x1d6a19799c30835d2284,25,47),(0x1adf61add8352bc08e96,25,50),(0x7dce44b2a4dd95f97a8,26,45),(0x5c797d010c43c2f44a0,26,52),(0x9a1a0b79f2abd97cdc4,27,47),(0x3179a76598cfab011ea6,27,52),(0x16b05e0a5d51255b39e,28,48),(0x612a1fcb21377f13904,28,49),(0xa5772f5a856b640d920,28,50),(0x7cc634cd42727de32ac,28,52),(0xd4273ec7b794ad0ae,29,38),(0x32bf53bfe93621ae920,29,40),(0x32bf53bfe93621ae920,29,48),(0x3f7d4573afeaebb6782,29,51),(0x115e428a55c1b300193a,31,49),(0x21160670116c5adde3e,31,52),(0x379e8392435a2bca7c40,32,48),(0x16b5b3108fe4e342263c,32,49),(0xd21fba2937bddbe3c,32,50),(0x214c3a721a2f45690a3e,32,51),(0xd54d576bc6c5a4a230c,33,50),(0x2b2e03ea7c87cd646e,34,44),(0x9f81a538fbd50f291a,35,41),(0x80d39dc54d67567e0,35,44),(0x7350c5152ccaf494e,36,43),(0x680d303a3ba66f6cbbe2,37,40),(0x2440910d7edc35d81d8,37,44),(0x393ee2f404a991b0f3,38,38),(0x236908301d7bcea2de,38,43),(0x507f76efae1b2028a6,38,44),(0x68cdbf1e811a887ba97,38,47),(0x516dcd2396851e67d92,38,52),(0x15eca41bff665450beb5,39,47),(0x38ab80775a5299c53fba,40,49),(0x55fc6d09b9ae0b54a1,41,45),(0x29f19f88ce7595218f,42,45),(0x2340467ab12f2e84b1,42,52),(0xcafd09909c478f089,43,43),(0x463af7dbae662a5a657,43,46),(0x2673e74ac76df4e77f2,43,48),(0x160eea12c8d4f235721,43,52),(0x15c1b13b4a815eeaa4,44,44),(0x815a3f450750fe3d250,44,46),(0x5a3a3d9e965bfaaee9f,44,48),(0xc656131b24c7c6ec24,44,51),(0x1776a07c7b998bf21e30,47,47)]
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
theorem conclusion : AffineWireTree.Solves t9 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N9

namespace W113Vega13.C12.N12
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1dc9e,0x210110101100,[.raw 2 0x3dd775f 10 0x1330130012d06012e02]⟩,⟨2,0x1affe,0x1010110201100,[.raw 2 0x1dd7f5f 19 0x12d0219331932012c012b012a01293223320f]⟩,⟨2,0x31c83,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,13692,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,78321,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12e0201330130012d06]⟩,⟨2,0x20022,0x1110010000112,[.raw 2 0x15f7fd7 10 0x130012e012d06012802]⟩,⟨2,0x41491,0x110010000112,[.raw 2 0x35f7fd7 10 0x13002012e012d012806]⟩,⟨2,40648,0x1001101111200,[.raw 2 0x1f5d57f 15 0x192e192d012c19280126190b013002]⟩,⟨2,25113,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013302]⟩,⟨2,7201,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020133012e012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12.length) := [(28762,0,0),(57862,0,1),(56807,0,2),(57036,0,3),(56824,0,4),(58300,0,5),(57247,0,6),(55860,0,7),(58137,0,8),(57099,0,9),(56529,0,10),(58008,0,11),(56980,0,12),(29519,1,1),(57905,1,2),(56768,1,3),(56668,1,4),(57424,1,5),(56607,1,6),(56500,1,7),(57382,1,8),(56668,1,9),(56549,1,10),(56750,1,11),(56398,1,12),(29201,2,2),(57067,2,3),(57601,2,4),(56503,2,5),(57227,2,6),(57593,2,7),(56323,2,8),(57087,2,9),(57336,2,10),(56687,2,11),(57425,2,12),(28736,3,3),(57266,3,4),(57494,3,5),(57484,3,6),(57486,3,7),(57525,3,8),(57465,3,9),(57489,3,10),(57494,3,11),(57494,3,12),(0x2b1f0,3,54),(29205,4,4),(56258,4,5),(58049,4,6),(58098,4,7),(56131,4,8),(57573,4,9),(57790,4,10),(56970,4,11),(57856,4,12),(28950,5,5),(56323,5,6),(57177,5,7),(58229,5,8),(57235,5,9),(57230,5,10),(57686,5,11),(57026,5,12),(29277,6,6),(59217,6,7),(56548,6,8),(57632,6,9),(0x257950,6,10),(55769,6,11),(56901,6,12),(0x69fb5,6,13),(0x53a73d,6,35),(39434,6,38),(43617,6,43),(0x135921,6,49),(0xf1541,6,53),(0x9c9ff,6,54),(28956,7,7),(56945,7,8),(57658,7,9),(57691,7,10),(56678,7,11),(57218,7,12),(0x430edb,7,35),(0x1dfd1c,7,45),(29255,8,8),(57284,8,9),(57173,8,10),(57819,8,11),(56959,8,12),(28759,9,9),(57538,9,10),(57299,9,11),(57491,9,12),(28802,10,10),(57089,10,11),(57390,10,12),(0x2b4d3,10,31),(62514,10,43),(0x5d25a,10,48),(0x412673,10,52),(0xd9d8e,10,53),(29328,11,11),(58044,11,12),(29088,12,12),(0x4aa61,12,50),(0x460c5,12,51),(11441,13,43),(0x1137e1,13,45),(0x88394,13,50),(0xa2a24,13,53),(11670,14,44),(4214,15,44),(0x50161,15,45),(31069,16,44),(0xb3c64,16,50),(8347,17,44),(28942,18,32),(0x54649,18,36),(0x2c736,18,50),(28993,18,51),(17494,25,44),(0x465b3,25,50),(0x3e1c2,29,32),(25210,30,45),(10625,32,32),(77469,32,45),(0x3cf77,32,48),(0x11f0c1,32,49),(19514,32,52),(70125,32,53),(0x25cfbc,35,35),(0x4c98a6,35,36),(0x1bfcd,35,38),(0x1c2b9,35,43),(20915,35,44),(0x199060,35,48),(0xcc935,35,50),(0x2bfe2,35,51),(0x3d5721,35,52),(42444,36,44),(0x17c32c,36,45),(0x9dff5,36,50),(79676,37,50),(476,38,43),(2520,38,44),(27059,38,46),(0x10066b,39,40),(0xe55a5,39,45),(0xe975b,40,49),(12213,40,51),(0x37148,40,54),(14063,41,45),(10316,41,50),(10717,43,49),(7755,43,53),(65,44,44),(60734,44,46),(0x1d247,44,48),(46982,44,52),(0x178078,45,49),(0xd6525,46,50),(84011,46,51),(0x1347a5,47,49),(0x17e34e,49,53),(0x7eac9,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(743,![27,16,-20,0,-35,30,-40,-33,34,-7,-17,30,-3]),(754,![9,19,-18,0,-23,16,33,17,22,0,5,-36,-40]),(0x19bb0,![0,0,1,0,-1,-1,1,0,-1,-3,4,4,-2]),(732,![40,3,-6,0,-1,-23,-31,25,-12,-3,12,-14,-3])]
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
theorem conclusion : AffineWireTree.Solves t12 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N12

namespace W113Vega13.C12.N13
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x10f6cc33ab3166099ee0,0x210110101100,[.raw 2 0x3dd775f 10 0x1330130012d06012e02]⟩,⟨2,0x2c58f919912e86fd4e30,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x26a11f5e1d9da2ee9ce0,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x78039fae1b8cf0f62e0,0x1010110201100,[.raw 2 0x1dd7f5f 19 0x12d0219331932012c012b012a01293223320f]⟩,⟨2,0x18de61bbb9e264bcf970,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12e0201330130012d06]⟩,⟨2,0x7aaa336da9261a98b70,0x1010210101100,[.raw 2 0x1df775f 12 0x12d0201350133012e022408]⟩,⟨2,0x7c22d81056a1490b1d0,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x4a4bf6bae2a7e8fde930,0x1110010000112,[.raw 2 0x15f7fd7 10 0x130012e012d06012802]⟩,⟨2,0x26ad34be9f18c65d9450,0x110010000112,[.raw 2 0x35f7fd7 10 0x13002012e012d012806]⟩,⟨2,0x19f453f137f2ab5b4770,0x101201010011,[.raw 2 0x377ddf5 12 0x1350133012e022408012d02]⟩,⟨2,0xd85283ad5861a9d65a0,0x101001021011,[.raw 2 0x377df75 15 0x13202192d012c012b01290126190b]⟩,⟨2,0xa7b744987c2b0aa4a90,0x100101111200,[.raw 2 0x37dd57f 23 0x1936193419331932012c012b0226642432233213012f02]⟩,⟨2,0x139fbdf292eeaa4cde90,0x1100101111200,[.raw 2 0x17dd57f 27 0x1936193419331932322e322d012c012b0226642432233217013502]⟩,⟨2,0xd856c1962ef14f4410,0x1001101111002,[.raw 2 0x1f5d57f 10 0x12e012d012806013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13.length) := [(0x7a440514134a6407320,3,42),(0x2126bda83695d0a6b220,6,38),(0x1e6b9a377ec24a4eb920,13,14),(0x1a47d7c2685770710800,13,23),(0x283019bab0ddf14ce80,13,31),(0x5b03744cb9e1bef2390,13,38),(0x622cf8f2d11ccd2b30,13,43),(0xa8724ec5e76bbe74770,13,50),(0x58932d6c6f5b28675b10,13,52),(0x4d37b4b912fe2cc91c80,13,53),(0xd21c679e8df0db1cc6,14,43),(0x47155d6d5a82a873ed6,15,43),(0x2afe54091cefe127208,16,43),(0x1593c16735855a34fd0,16,44),(0x1b6db028a58faa45ea70,17,50),(0x241870d7c769ce996b8,18,43),(0x2487278d5c0a05366c0,18,44),(0x8915ab332025a75466d0,18,50),(0x8ed7d75fcdb36e889e0,18,51),(0x3caa0b2fc11a7370b00,19,50),(0x3562301b07b449943bc0,20,52),(0xa00ae994bb829f67eb0,20,53),(0x5dad73aa9f8436f4c5d0,21,49),(0x2f3b80e46d0c7dfc3c0,22,25),(0x4425788b934fcac56460,22,49),(0x1bb515f35af156dc1b40,22,53),(0x2714281726ebb12fce0,23,25),(0x20600f814d9d0ad5a1a0,23,29),(0xabce6686ee0dd90289a0,23,35),(0x15d949577c0abd8f240,23,43),(0x15061d7a7663d3acbbfa0,24,45),(0x17bd7902c2bda3d3fc60,25,25),(0x392d30049316fdd3cb0,25,38),(0x1c389ee01a9549b356b0,25,40),(0x241a4d9bf598dd32fd0,25,43),(0x1e5eb338fe5c4b42810,25,51),(0xb6e0e3df4ac59bdd1b0,25,52),(0x5cf90198c390beb1b40,25,53),(0x4bbb6bf4b4fd16177c00,26,50),(0x36ab98d68957d9330480,27,54),(0xbed625018873e489e80,28,36),(0x2fd3a6b315c25fffc8c0,29,29),(0x7383dd04edf89be8a2a0,29,52),(0x2245284f3d197ef7cc0,30,35),(0x1f8c1146a81159d7c150,30,54),(0x18792f341b75fb86ac00,31,35),(0x800d1289c37cb7fc40b0,31,39),(0x299e4230d64501983580,31,50),(0x1a9c6ef2836f4da7c120,31,53),(0x22f32eafd1b5a2ec220,32,38),(0xba5e9dbc5099979a8fe0,32,48),(0xb2cc5ea3a39d2d496480,32,49),(0x840abadfc29470246c60,32,51),(0x1c95f67a8f3e7886d210,35,42),(0x6adb382a0e926913760,35,43),(0x14a6b9fdfe361efa8a00,35,44),(0x111f651b3f62b78643e0,36,42),(0xa31edac09651b16fb20,37,44),(0x7a0de33a789c3f0c30,38,38),(0x154f48bd26ecd46a4b5,38,43),(0xeac410530cf2de47a0,38,44),(0xd3e51462f37306146c0,38,54),(0x10a7d56b7eac0c7a6ec8,40,41),(0x9992ec175ccbc42b008,41,50),(0x4a4737dd6562d620310,41,51),(0xcc0f50d0d6db5b545c8,41,52),(0x14e6b45371a269caaf50,41,54),(0xc4d39cb715e6ca03c88,42,45),(0xd67c82c22c4291f9275,43,45),(0x1c84da2f2cfb8a4b50d9,43,46),(0xb9aff215d30aa47566d,43,48),(0x11ad3a328eb27baf68f0,43,54),(0x359706b9bee91a234548,44,46),(0x16f04b4e666b9275f300,44,48),(0x1f66ad4adab7660781b0,44,52),(0x11fafd2dd3a6910baa20,44,54),(0x1132eb0a759a66c92df68,49,54),(0x8840fa79be2958986b60,53,53)]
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
theorem conclusion : AffineWireTree.Solves t13 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N13

namespace W113Vega13.C12.N14
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x12aa89ee590c76426f6,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0xc943ed63431d40b1d6,0x1010110201100,[.raw 2 0x1dd7f5f 19 0x12d0219331932012c012b012a01293223320f]⟩,⟨2,0x10a674fc35620704742,0x110010000112,[.raw 2 0x35f7fd7 10 0x130020135012f012806]⟩,⟨2,0xe9b02ad6f14d0693fe,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1350130012f06012802]⟩,⟨2,0x102ad5389048e240a48,0x100101111200,[.raw 2 0x37dd57f 30 0x4b3532344b331930042c042b012a022632231420141f3206019619012f02]⟩,⟨2,0xfa946f1aa7f547a0a2,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x48acddbfb216baa3c8,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x13e750f9296a7d6620,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12e0201330130012d06]⟩,⟨2,0x1514ecbcce943eaaf4,0x210010000111,[.raw 2 0x3df7fd5 10 0x1300201350133012f06]⟩,⟨2,0x122203a63fae083830,0x102101111000,[.raw 2 0x37dd57f 6 0x13302012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14.length) := [(0xb2c5884bdfe47562ee,3,39),(0x55d256463a08a40b80,3,41),(0x6d621858f7a2e75a2a4,6,25),(0xf774851730d9d76adc,6,38),(0xd5492345030b109c98c,10,48),(0xac8c53d0b63bd709656,10,51),(0x619c2a44fc7c272280,13,32),(0xb138367193a668eea,13,43),(0x162a28ba121c93d5338,13,50),(0x686322d4eb9d7eb66a,14,39),(0x1145718fcb334d8a40,14,43),(0x42c4fdcd7b667b4161a,14,49),(0x89ffd4cc1199894290,15,50),(0x3e877f98780bb2ab68,16,40),(0xea4784b3331b75d6,16,43),(0x28c04a82f5ac688898,16,44),(0x16e2942eca32f9fa76e,16,50),(0x6deb236e07321e7994,18,34),(0xab09921afc9c61addc,18,35),(0x10df823db40b8282f68,18,53),(0x69a9207c70844c2128c,20,45),(0x92cf2e241e0846217c,20,50),(0x1117ea07c2e537e9300,21,48),(0x10c327b047d332311c0,21,49),(0x37588a8e53672d41e2,22,43),(0x75ff00bbf58703862c,22,48),(0x4351b9fe9d835838718,22,52),(0x5c773d6956054888428,23,35),(0x1145718fcb334d8a40,24,43),(0x122f91d16e2d523060,24,44),(0x193b6ed21cc94b9b0fc,25,35),(0xe36b766b19893ce1e,25,43),(0x6d51f5b7fd3fd8d98,25,44),(0xd4ebf393804f586ebc,25,52),(0x222c4a2761055717214,26,50),(0x269b4357d3a67672554,28,49),(0x172285777480076356,28,50),(0x996f07bf8fe39f068,29,32),(0x65fd833016af1f6fd5a,29,40),(0x1e10b9bfa9429d93c8e,29,45),(0x19c29ae30a19157e9b8,29,48),(0x2293081ec92110a559c,29,52),(0x1142c223122ad3c0a46,30,50),(0x8784721d4f61969f3c,31,35),(0x8ff935c40f1683ae20,31,48),(0x7e847ba7a7b5a6d258,32,32),(0x23766d1cbfb64d66d78,32,48),(0x2fc88881fb1941e93ec,32,49),(0x415ca0e03dd9ac6652,34,53),(0x44162fff3b17e6b2b2,35,42),(0x1fc8c4eafaff0ea0,35,44),(0x9808de4d9aec1af28dc,35,52),(0x972f95a8c57b37e6f96,36,40),(0x177d801d8c331882d52,36,45),(0xf3c7943da5f982c7b,37,44),(0x2b40de0b3defa8e7e,38,38),(0x60bbcaded6e112d6c,38,43),(0x2fcb93c56b4ad4b25,38,44),(0x3007e3b0b82e219ded0,39,40),(0x2b7582a6a2cd320348c,39,45),(0x2a51c63347fcc4042e9,40,49),(0x370f48ea0a7d4aa576c,40,53),(0xbf2f3bebd225ca9,41,44),(0x42e5180cc62d1e849,41,50),(0x22e2e9d2b2c3727a6,42,44),(0x13d067a8a70808bc92,43,45),(0x79233c0a412f098578,43,48),(0x8cb46abc1516c1e6a,43,52),(0xbd0795e85445072f2e,43,53),(0x10ce0864d6c9f3f52,44,44),(0x844e15522bbe7f08d1,44,46),(0xc29858a5afcecd05e1,44,48),(0x5f1a7c9c10a2ffaf0b,44,51),(0x48d29ace37fcb41573,44,53),(0x12c7552d5bf70f6fff4,45,48),(0x8dde0b1c8a42d998a5f,45,49),(0x1b766ec755e4c9ba53d,46,51),(0x641055a592ab8047cba,48,53),(0x29574edd104e7aa5b60,50,50),(0x54b86fd74de15c27008,51,53),(0x50fd72dad1bfb086915,52,53),(0x4367afdad7f2385a860,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t14 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N14

namespace W113Vega13.C12.N17
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x673c3028542548ec,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x8c5d1c81d23518b2,0x1110010000112,[.raw 2 0x15f7fd7 8 0x130020c04012802]⟩,⟨2,0x5c73cec48c5207c,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020128020c04]⟩,⟨2,0xd8b721798e1b12,0x110010001112,[.raw 2 0x35f7f57 12 0x1300203040132012e012806]⟩,⟨2,0x1142606315cb7a42,0x110210001110,[.raw 2 0x35f7f57 10 0x131020132012e012806]⟩,⟨2,0x3a7f33270c854524,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1320131012e022308012802]⟩,⟨2,0x1629f0da84944cc6,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1320131012e06012802]⟩,⟨2,0x19046ae5101343c2,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0xe75b481c9646152,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17.length) := [(0x1761024f29eb3477c,3,29),(0x32b8f41bd9b88f38,3,30),(0x7278b010762407bc,3,32),(0x28afa51b3582f14be,3,37),(0x150fc7c221124862,3,38),(0x1c5e34093716e8300,6,25),(0x3563e0c238a40f3c,6,38),(0x1413e049017b00442,6,39),(0x118dcf8b32cac250,6,49),(0x3bd47aae12db0100,7,29),(0x15a6917b406421170,7,52),(0x2def7f15addb65dc,9,25),(0x5042fa2efee642a8,9,29),(0x287f79ba9a8e6860,9,38),(0xeb25ab8132506660,9,52),(0x4facb3857bb8ace4,10,14),(0xe362e61d885bd7ea,10,40),(0x188c920a1ee509156,10,48),(0x3d0f46d2197625a4,11,44),(0x926249b08f6cd3a,13,38),(0x126e582d598ddc0e,13,40),(0xabef6920c870b398,14,35),(0x380d9b905cfd8482,14,39),(0x239d1459bdd88d8,14,44),(0x3b99b6548328880a,14,49),(0x961fc0bb1af968d8,14,51),(0x48ed484a8f825426,14,52),(0x7627e1ce482a008,16,18),(0x5ddcded3ca48b2c,16,44),(0xb612b68367776e8c,17,35),(0x2be241243cde4428,18,32),(0x3390713f2eddbbc8,18,46),(0x124cfbdcbbf3d200,18,50),(0x4e7b9fa23d00552,20,40),(0xea455e19365641da,23,52),(0x1232b8e01488e996,24,46),(0xeb383cbe18d15524,24,50),(0xe110b7b2d6ae50f0,24,52),(0xbf74bbc6a2bcd00,25,25),(0xc967aed14251128,25,40),(0xf41b5dd6613cafe6,25,47),(0x33816969509c77dc,27,52),(0xa1e22956d4b896,28,44),(0x50f48bb94177ecc,28,51),(0xbb1b4686fadaeb0e,29,37),(0xa18320349ef5e98,29,38),(0x8b7b3948e1ec2178,29,40),(0x1bbf11f361f670ee4,29,48),(0x8a059e871e523acc,29,49),(0x50afcb74bbdec58c,30,35),(0x5a7c20bc74e6028,32,44),(0x1cec074cc348e6704,32,48),(0x4d2d0858e4e96b7c,32,49),(0x1698cdad988fa4c20,35,35),(0xffd4dccbeeea76,35,38),(0x3eab9ac21c873490,35,46),(0x46acfe35fad3ae5b0,35,48),(0x30d648084ec59a05e,35,49),(0x23b681ace152bb21,37,39),(0xa3c9d32457a36337,37,40),(0x1121380c8ccee3a4,37,44),(0xc8ef59fd0369e0,38,38),(0x17867d8df4d9551,38,43),(0x1b05aee22b97e85,38,44),(0x7ec22047ae873aa,42,51),(0x3ab5f05c61a63b2f,43,46),(0x187475cce048a6c0,44,45),(0x55a0c6e955c47beb,44,46),(0x1226be6c989c4086,44,47),(0x17b7061e40c70096,44,49),(0xf00a810860ef90e,44,51),(0x1243478f73672d6c,44,52),(0x14758fed7d16713f,46,46),(0x13b7d7b1f99795e44,47,52),(0x8ccb527488492274,48,50),(0x425f09cb1e2eb186,48,51),(0x25a685d299cfbf3b9,48,52),(0x1e73cb22c2f656124,49,52),(0x4a5ad802687ef783,50,50),(0x65d83e386cdafff9,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 87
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
theorem conclusion : AffineWireTree.Solves t17 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N17

namespace W113Vega13.C12.N19
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t19.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xa34cd20620ca536c,0x2010110100100,[.raw 2 0x3dd77df 8 0x13202012e020304]⟩,⟨2,0x63ee8aff1c7c9fe,0x1010110200100,[.raw 2 0x1dd7fdf 12 0x132020131012e0128022308]⟩,⟨2,0x4fe1466fb65b68a8,0x110210000110,[.raw 2 0x35f7fd7 10 0x13302012e012d012806]⟩,⟨2,0xb440f89ec047b4d4,0x1110210000110,[.raw 2 0x15f7fd7 10 0x133012e012d06012802]⟩,⟨2,0x2a3822386ea7cf2ec,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x2b395e4a53b1e4356,0x1110010000112,[.raw 2 0x15f7fd7 10 0x130012e012d06012802]⟩,⟨2,0x803abf837d3a8ce,0x101201011011,[.raw 2 0x377dd75 10 0x131012e012806013202]⟩,⟨2,0x6ba508941c64865a,0x1110010200110,[.raw 2 0x15f7fd7 12 0x133012e012d022308012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t19.length) := [(0x6646d8059b11a7c74,3,26),(0x388d13af8c3a4fb38,3,28),(0x1c1be2cdbdea5ce00,3,30),(0x1bcdbe1861058900,3,32),(0x11783a93b67f6905e,3,38),(0x9fb3241f264bf4da,3,41),(0x160b73e7d550887a,3,43),(0x5e04de09b9f7054a,3,44),(0x4c64b57568f35e384,6,25),(0x1746df4b29bdbff8,6,38),(0xe140dea57ca38112a,6,47),(0x22bd1bb7057297e80,9,29),(0x597f7c67a0fe60ebc,10,23),(0xe176361a4655be48,10,24),(0x5205da0a0db2ca638,10,27),(0xd4b7984375114c92,10,40),(0x8db1dbff6760a5a90,10,47),(0x225c0581d3b4912232,10,48),(0xdeaa11ea69f9dbe0,12,43),(0x41f26df5e628ffcc,13,23),(0x9c9e5838801ee3e8,13,24),(0x4ac135c9700e45d6,13,38),(0x110269341131a8a32,13,40),(0xa9e49846d2ad9658,13,47),(0x214dc666acf4f79a8,13,48),(0xc86bb98fe5a9ae1c,14,25),(0x115d9eee4a769a85a,14,39),(0x908ff1ed108bfa,14,43),(0x268c29f1cab17338,14,44),(0x1cbe541258d786d50,16,52),(0x39003abc72f2737a4,18,35),(0x164e8f9989bafcf68,18,36),(0xfc9eb66a00b3a44,18,43),(0xeaaad4ce8abf6e7c,18,45),(0x1824369fc7c421b6c,18,50),(0x34b90a87f116ab7c,21,49),(0x111c0d4dfe50e0dcc,22,49),(0xbb3a81ba24780f4a,23,50),(0x15aad55a69eb25fcc,23,51),(0x26a8994f1953221e,24,44),(0x3adaba7e6ba045b0a,24,50),(0x8297262988db7d50,25,25),(0x18706b2e8d1f6c088,25,47),(0x67620373ef91e4e,25,53),(0x1fcb33f1993f24b88,28,53),(0x5c5b419a3b0ccb18,29,47),(0x3799f6415944fcdea,29,52),(0x8323db5182cc091a,30,49),(0x28e4d6dd75bacb2cc,30,53),(0x24ed7e9b84eddc9bc,32,48),(0x3aec22312f1ab5540,32,52),(0xa7f9cdc69b627880,35,44),(0x995b665c8fe8da36a,35,48),(0x97fe363a5a6508fa4,35,52),(0x9e1e25dbd5a12e22c,35,53),(0x8a84ef51b374a280a,36,48),(0x4ce8cc681d5891106,37,39),(0x53d35ae1ff9af3e,37,43),(0x3f5e5e68bae6f66c,37,44),(0x331cd8cc5b4cb53,38,38),(0x769230e56e9e526,38,43),(0x65ee991c7a020c7,38,44),(0x445e6581646864b8,38,53),(0x363a097ebad6f80a,39,47),(0x29ea64c28a0788573,39,48),(0x244fb4c067dfca5,41,53),(0x13889a023b88de6b,42,49),(0x10e66a079679634b6,43,46),(0x813e3e88fefa3f31,43,48),(0x3ac7870a9887d17f,43,53),(0xaf9d5f336be6cd,44,44),(0x1d9b4562ed1c6df82,44,45),(0x278172a5acfe595fd,44,46),(0xfccd1d27c9801ef6,44,48),(0x94d238739d0ed881,44,49),(0x94790014edb0643,45,49),(0x1e17076274d5113a3,46,52),(0xa64562917fec4997,47,47),(0x4e3e4f0f21745031d,47,50),(0x2bd31bda38c5d499d,48,53),(0x111a89da5f93d50e99,49,53),(0x2484287ba9f47c2c8,50,50),(0x18f9754441c4e6e1b,50,51),(0x7f29f9aa3837dffa9,52,53)]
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
theorem conclusion : AffineWireTree.Solves t19 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N19

namespace W113Vega13.C12.N21
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t21.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x109b4d41bd12ac0634,0x1110010000112,[.raw 2 0x15f7fd7 10 0x130012e012d06012802]⟩,⟨2,0x122f6e9ccbae972f4,0x110010000112,[.raw 2 0x35f7fd7 10 0x13002012e012d012806]⟩,⟨2,0x2882b38f86b69ed56,0x110010001112,[.raw 2 0x35f7f57 12 0x1300203040132012e012806]⟩,⟨2,0x8100973aeb1691be,0x210010000111,[.raw 2 0x3df7fd5 12 0x130020134012e012d020308]⟩,⟨2,0x2e928dc5690f71016,0x210010001111,[.raw 2 0x3df7f55 12 0x1300203040134012e012d06]⟩,⟨2,0xd3a2243efd83f69a,0x110020000111,[.raw 2 0x35fffd5 8 0x130020135020604]⟩,⟨2,0xa20577e9043a3b46,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020134020304]⟩,⟨2,0x3a28d0a0297e974ac,0x2010110100100,[.raw 2 0x3dd77df 8 0x13202012e020304]⟩,⟨2,0x934eadc47f7fc1bd0,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0xe14c884ef1cd059a,0x1001101110200,[.raw 2 0x1f5d5ff 17 0x1932192e012c19280126190b0130020304]⟩,⟨2,0x31c955536e4fef496,0x210110101100,[.raw 2 0x3dd775f 12 0x1340130012d020308012e02]⟩,⟨2,0x5a01beb522845ab10,0x1010010201110,[.raw 2 0x1df7f57 30 0x1360206b93401e130182b132a01e128321e321c321b321a01be120a9415]⟩,⟨2,0x184f4c377c85353ee,0x110021000111,[.raw 2 0x35fdfd5 8 0x130020604013502]⟩,⟨2,0xd53211369d532298,0x1001120111000,[.raw 2 0x1f5f57f 8 0x135020130020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t21.length) := [(0x19b74c28e5c3f7b234,3,13),(0x3c50e17af8493b814,3,33),(0x819272db1a1ad40bc,3,38),(0x76802ee5499d6bf2,3,43),(0x337f06a0d909ec7ad4,6,13),(0x19818ed894c5df1a2c,6,25),(0x3146f6457446aa384,6,38),(0x18aaaf10d39014574e,6,39),(0xa78c40fb47a44ea46,6,53),(0x5b68b88930f793354,10,38),(0x51c8ce48300a5706a,11,44),(0xd3beedf5f7f31ee62,12,53),(0x51dbff52b9ea4064,13,38),(0x2b725d346cefbbf4a,13,40),(0xb9de8a3410741064,13,43),(0x1226bb7f159b5599c4,13,47),(0x57f3b9357e17acce,14,43),(0x1ecff85a328af246,14,49),(0x8812be342507eb618,14,54),(0xc3c16217c1400bd0,16,50),(0x5d7d84fc7823da730,18,18),(0x3610cd6b639707dd0,18,50),(0x14169b58256455b7a,18,52),(0x1ef8da10dfe50e3d7e,21,51),(0xa33ce5addb1d2d2a,21,54),(0x65444cf197a00be30,22,54),(0xcba1d059c47fd2416,23,54),(0x13b5ccfb5d86fcadc6,25,40),(0x5f0c4799d12ac6e60,25,45),(0x1557948283b33f6d34,25,47),(0xee28b9f9c73667c5a,26,54),(0xcaca57549c4ad6826,27,54),(0xd6d7416ac7a3eab1c,28,48),(0xbb054271aecf27234,28,51),(0x1a44fe4488c024c4f4,29,40),(0x1bbfd9e8039a7d236,29,48),(0xfe32cf0e7c1e0af06,29,49),(0x780ecf94451ea503e,31,40),(0xa7ad9f70006a41724,31,48),(0xb2bdbaad891656496,31,54),(0x2a34798a1cc18b000c,32,48),(0xc472dfb0376dd5aea,32,49),(0x14442f0abbe6fceab6,32,52),(0x2ab2524d48b9d5e0c0,35,35),(0x1404fd397faa3dadbe,36,45),(0x1e267608dd956eab00,36,50),(0x241deb90d1f1e7be96,37,40),(0x13764d0d9808d1b8,38,38),(0x139badf0f527079a,38,43),(0x3d17ca3efd41c168,38,44),(0x166c13426efbdd8cd,38,47),(0x55f3797d1a9c4253,38,54),(0x140d25daf9b387248,40,51),(0x2cb8c50553cd22b980,40,54),(0x264a51f203a9e37fe,43,45),(0x60b52053e59204dc4,43,46),(0xe575a8b5501ba657,43,48),(0x23e923ecc0f38c1e1,43,53),(0x53b1b44f6c078d938,44,45),(0xcd6d7d79efb1cbdad,44,46),(0x271d565fc615c1702,44,48),(0x340adf33fb1a56943,44,49),(0x37b0f10188bc9819b,44,50),(0x2613ddd4c86470e22,44,54),(0xcadb118751b2835de,45,46),(0x1a6e3134df69a9e39,45,53),(0x5281b66a0e09232420,46,52),(0x157900b78f48c7b04b,47,47),(0x1218cfbe4eae163153,47,49),(0x252d0e86bd0cd9ed19,47,51),(0x2c154dba43c6c5df7,47,53),(0x12dc27f1a9be81c967,48,48),(0xdb98e26bea016f505,50,51),(0x1043361733aa7df86a,50,52),(0x305e6993e55fae0e5e,50,53)]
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
theorem conclusion : AffineWireTree.Solves t21 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N21

namespace W113Vega13.C12.N22
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t22.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3fec1261a3fe591e14,0x210110101100,[.raw 2 0x3dd775f 12 0x1340130012d020308012e02]⟩,⟨2,0x4970150a30ffadbe6c,0x2010110100100,[.raw 2 0x3dd77df 8 0x13202012e020304]⟩,⟨2,0x7378ab2e278db02b7c,0x100101110200,[.raw 2 0x37dd5ff 17 0x1936012c012632243223190b012f020304]⟩,⟨2,0x3c78f788093c65908,0x100101111200,[.raw 2 0x37dd57f 17 0x1936012c0126322432233203190d012f02]⟩,⟨2,0xdcac331fe33de4d160,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0xb11b7422075794e118,0x1110010000112,[.raw 2 0x15f7fd7 10 0x130012e012d06012802]⟩,⟨2,0x458b0f68b3f9dd725a,0x110010000112,[.raw 2 0x35f7fd7 10 0x13002012e012d012806]⟩,⟨2,0x1f80b36e7bb3db025e,0x1101001020011,[.raw 2 0x177dff5 11 0x12e02012b192701261907]⟩,⟨2,0x1812f7391811d753f0,0x110210000110,[.raw 2 0x35f7fd7 10 0x13302012e012d012806]⟩,⟨2,0x10aa89b660f70c983a,0x110210001110,[.raw 2 0x35f7f57 10 0x131020132012e012806]⟩,⟨2,0x5095fc6d6c0525dfc,0x1001101110200,[.raw 2 0x1f5d5ff 17 0x1932192e012c19280126190b0130020304]⟩,⟨2,0x1338611e11b2a78f12,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x132012e012806013102]⟩,⟨2,0x637db4d01b916b56c6,0x1010210100110,[.raw 2 0x1df77d7 13 0x192d012c012919070136020304]⟩,⟨2,0xf3af9ff3939f2a6ce,0x1010210101110,[.raw 2 0x1df7757 21 0x372d012c02210a1d0c1902140c1032033c11013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t22.length) := [(0x11e2817af9c238cb36,3,38),(0xce655dd8013e961d2,3,42),(0x2659e43003a69ef064,6,13),(0x36b8bd344203a27c678,6,25),(0x5dbd6af877606ca9d4,6,30),(0x6d3bd95884def69bb6,6,38),(0x9bf8040e98c4a0f09d4,6,51),(0x1fca2cc558942a986a,7,43),(0x1eb39a0aea8ee22d834,10,31),(0x198d7201eafc66a62bc,10,48),(0x231d551306a81b07c66,10,51),(0x71bd85897d95c529aba,10,54),(0x31b8454066e544b5e,11,43),(0x172ba57c51132bd4dc,13,38),(0x7098661d99733a6dc8,15,35),(0x1bc2a266e1e62f5364,16,44),(0x7de2d98f32e5e20cac,16,45),(0x541b91e65efde110d8,16,50),(0x1f8a7f1ce47d594460,17,35),(0x24eff231b33a261f8,17,44),(0x3d28ad0ee2bd42e700,18,18),(0x9d19c87a8ede6d96d0,18,36),(0x5d7facf17be1db8de,18,44),(0x5789b7a1d6eaad3ecc,18,45),(0x2c54863f6b144fa0b8,19,35),(0x327ec85e0d1b28b69e,19,45),(0x846abfe493eff4b110,21,39),(0x6c4f189884156da636,21,51),(0x28961d9b3de2964abe,22,53),(0x123d644e4dcacf9350,23,29),(0x785adecabe4283d9c,23,35),(0x17a9a79bdb64fb1b4,23,44),(0x1a20da318e23b54f2b0,24,35),(0x1406c0290a9c4f7d1e6,24,45),(0xbe4423ad4f8fc536a6,24,50),(0x123d644e4dcacf9350,25,25),(0xcce6ed94f4aa38e98,25,40),(0x5855f47d445ea9d4,25,44),(0x15906ab68292ff3e932,29,54),(0x154e7cc4b55e26fdc1c,30,35),(0x11a510d9367958d3344,31,35),(0x915ca5a58a0336797a,31,39),(0x514657bbcdf49052a,31,44),(0xcb53f83f65a71d47fa,31,48),(0xe2c79c175fc2f2618,32,38),(0xdb1f8cd1c9a7dce2d4,32,48),(0x13a44423928d41b9598,32,49),(0x98c725bc22a190078,32,51),(0x26a4355d5038f35297a,32,54),(0x21e79db840e07e07e0,35,38),(0x2e813ff92a47fec2c,35,42),(0x71e7aef2526048884a,35,43),(0x3fd28c570a5b1f52ce,36,43),(0x1b8f2b7860e5a6470a,36,44),(0x80217e46c71bd2e99,37,43),(0x5c57dd7c40115f4ec,37,44),(0x33fd7b74c5156fdbb,38,43),(0x424363d80aa599ff7,38,44),(0x1f6cd14063f55bb07cd,39,47),(0x2e77cff5503ccd50f3,40,40),(0xc5601d2c97eaa5086,41,50),(0x1114f27274c2aea0b2,42,45),(0x3e2145ddced418dc9e,43,45),(0x95ee513df21c6c24f2,43,46),(0x1f0e40444295711acc,43,48),(0x3f7163fbafcfac3b6,43,50),(0x35238f199aceaf2e8,43,53),(0x131927414d1408f1b0,43,54),(0xa7a03973e5ae710802,44,46),(0x476ba01024225f4773,44,48),(0x29a7be15acf5686df1,44,50),(0x21c95ba13e36725da38,45,51),(0x3fd4edba85a17f9ea3,46,52),(0x320d6254fd56977ff99,46,53),(0x37d0f5831cb4abb7a54,47,47),(0x17aef7536ba688e6efa,47,53),(0x12690ab1467caf5f506,48,48),(0x2790676f18431346ce7,50,53)]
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
theorem conclusion : AffineWireTree.Solves t22 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N22

namespace W113Vega13.C12.N25
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t25.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1ebf3268c82749de3a58,0x1110010000112,[.raw 2 0x15f7fd7 8 0x135020b04012802]⟩,⟨2,0xaeac1d4659efcb22c80,0x110010000112,[.raw 2 0x35f7fd7 23 0x130021e330532142d012c02210a1d0c1702140c123c13]⟩,⟨2,0x1849dff3fdfc86310680,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x3512719ac231e98146c,0x1101001020011,[.raw 2 0x177dff5 11 0x12e02012b192701261907]⟩,⟨2,0x361a00c32f92fd0f02c,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x124f03d3be7bb175232,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x97e12970e0598ee886a,0x1010010200110,[.raw 2 0x1df7fd7 8 0x134020128020b04]⟩,⟨2,0x15e8a3c09612c4f45a4,0x110110020110,[.raw 2 0x35d7fd7 15 0x1931012c012b01290126190b013302]⟩,⟨2,0x5d7ef0ca4fa572b8e62,0x110210001110,[.raw 2 0x35f7f57 10 0x131020132012e012806]⟩,⟨2,0x678cb8f62347334dda,0x101101111200,[.raw 2 0x375d57f 13 0x12c19280126320b1909013502]⟩,⟨2,0x3e88c9d71835d053ddc,0x2101001011011,[.raw 2 0x377dd75 8 0x12e020304013202]⟩,⟨2,0x23fcf2af22c286c138a,0x1000101111200,[.raw 2 0x1fdd57f 15 0x1933012c0126322419090130020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t25.length) := [(0x4a26ba9f19d67f69f50c,6,25),(0xc2e34f6b5bf6a9075f0,6,27),(0x56e452b19356618f2b6,6,38),(0x2b617d837515281b356,11,44),(0x581029a3d77019a5294,13,25),(0x24e7c86e8fbf7bda300,13,38),(0x336424cd792287f33142,13,40),(0x187f8a2d43c0f045916c,13,48),(0x92e0d8802acf1122d4e,13,49),(0x79d4094e46875236b26,14,39),(0x42e6a6fc4edaf06040,14,44),(0x126a96620bca27c8bba4,14,48),(0x1c714d89b9c2b686489e,14,49),(0x2d4daf861bf3fbe4dca,16,44),(0x720badab6f59f1562ac,18,18),(0x9f8e2c1e6ea1e9a6690,18,32),(0x120a41a570cbeeed3db0,18,34),(0x60ff758d5248a9d9f6,18,43),(0x3128ed26f07acf15d3a,18,50),(0x1cedba32cace4738bda,20,40),(0x6fb9ae798108561b90a,21,39),(0xcee3b06030f536aa67a,21,48),(0x3a84a601c953759eed70,21,49),(0x1ec1595cb50fd64f980,22,29),(0xccf01084c75074f00ee,22,48),(0x3f4ce1bb73f3dbfc9a6,22,49),(0xc2e34f6b5bf6a9075f0,24,36),(0x2e23404b7b369eaef326,24,45),(0x30c5944df5be4e81cb82,24,53),(0x25a1332f08890053e20,25,31),(0x7d7a6551a458d2a415e,25,37),(0x8957454e6502232d10,25,38),(0x2aad20ff490e0f4e15fc,25,47),(0x2d9e8f8efa545370fb16,25,51),(0x164dafe608ad36f6661c,25,53),(0x718bf18179cb4d4a530,27,29),(0x68dbabef2e18670036,27,39),(0x7f550bb17003286c408,27,51),(0x1b0798299a18ffe30c2e,27,52),(0x59aa43618ab4845490e,27,53),(0x4784b8094f1e949ddd4,29,31),(0x15e199265121a9a00faa,29,37),(0x28203d4f0f8a65e2120,29,38),(0xcb07f54d93ad3d42704,29,40),(0xba3b2feb888050f5716,30,40),(0x4d49a9aa33613733d7c,30,51),(0x6fa6e161c0e45eeeda6,31,39),(0x17a52cdc4d5d6b54c118,31,49),(0xf9fbfa005bfba8c975c,32,35),(0x2db5f5835394c51ea,32,44),(0x81044f3cb1b3f3ad160e,32,48),(0x62d4f88a3d70e1f6b22,33,48),(0x9f76c0f10357d400ea4,33,49),(0x3bae07979fa3582a3f4,35,42),(0x24a06152c377f202d874,37,40),(0x9be90c55e32bba6c4c,37,43),(0x3d141e299cb83044566,37,44),(0x584e4211328d583d8d,38,38),(0x42aabd40568064ffb0,38,43),(0xafec21f14690fb3c1c,38,44),(0x3325be10d99a4fc973a,38,49),(0x80f8f4d0f48b0103c1c,38,51),(0xfd9c8f0e3100049d743,39,47),(0x13e51461a04943d3c5c,41,51),(0x1c22562c5ed9caaf0,42,52),(0x1187d3feb70bd905c5f,43,45),(0xe18de23b8ed8f50567d,43,46),(0x295667a57fd1cace583,43,48),(0x203d8b9a1e893a0b15c,43,49),(0xa36fcc8b84f1904f2f,43,53),(0x10af142cbd40fa691d,44,44),(0xfd3104d0b6fcd5d6e5b,44,46),(0x47d18d69ea31f6e0902,44,48),(0xc21f6dabd8d91662f2,44,52),(0xf97a0328af2d9620e5,44,53),(0x2b575fcd36573e7b87a9,47,47),(0x55b2b2922ee127544325,47,53),(0x89d6b2ff6eaa38c36fe,48,53),(0xa900d4c90fd32a2b845,50,50)]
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
theorem conclusion : AffineWireTree.Solves t25 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N25

namespace W113Vega13.C12.N26
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t26.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x19c3d3c34e5cb9ee518c,0x1110010000112,[.raw 2 0x15f7fd7 10 0x130012e012d06012802]⟩,⟨2,0xb57c429ef8e56d098e4,0x110010000112,[.raw 2 0x35f7fd7 23 0x130021e330532142d012c02210a1d0c1702140c123c13]⟩,⟨2,0x4fc43a048ac1e18d024,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x372dd9cea651d5b7bbc,0x1010210100100,[.raw 2 0x1df77df 10 0x132020131012e012806]⟩,⟨2,0x15b9452e1bb7268120,0x1010110200100,[.raw 2 0x1dd7fdf 28 0x132022d352d300a2e022c46230c1d081c14190e12021001aa035a17]⟩,⟨2,0x19ed495a649c12c87ce8,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x210495878a7ec6eaabc,0x1101001020011,[.raw 2 0x177dff5 11 0x12e02012b192701261907]⟩,⟨2,0xde95a9278e33719f56,0x1001101110200,[.raw 2 0x1f5d5ff 17 0x1932192e012c19280126190b0130020304]⟩,⟨2,0xa3359362ce05b05692,0x210110100100,[.raw 2 0x3dd77df 12 0x1350132013006012e020304]⟩,⟨2,0x2a66fea403c20d9d3bc,0x210110101100,[.raw 2 0x3dd775f 10 0x1350130012d06012e02]⟩,⟨2,0x120da549d9719d1231c,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020135012e012d06]⟩,⟨2,0x5e5a6f3ecb92467b7c2,0x1010010200110,[.raw 2 0x1df7fd7 23 0x1340203a9350b2b062a3c1f0a1c0a1a32163c1203c211]⟩,⟨2,0x431bc7bf4ac48fd7184,0x1010010201110,[.raw 2 0x1df7f57 13 0x1340203041935012b012a1907]⟩,⟨2,0xaf1934268608b608d00,0x100101111200,[.raw 2 0x37dd57f 17 0x193519331930012c01263224190d012f02]⟩,⟨2,0x24ecd4880327c9fcdb6,0x210110001110,[.raw 2 0x3dd7f57 14 0x131020135013301320130012e0a]⟩,⟨2,0x2c620e9ca094d86d208,0x110210001110,[.raw 2 0x35f7f57 10 0x131020132012e012806]⟩,⟨2,0xc005c08539f72970a6,0x101201011011,[.raw 2 0x377dd75 10 0x131012e012806013202]⟩,⟨2,0x1163474bc0ac8747440,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12e0201350130012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t26.length) := [(0x7826dcdb5f95e159136,3,43),(0xf5aee0145cbfa0793b4,6,38),(0x3702f1f886bb2d42fd4,13,38),(0x22134d26aa393b58db72,13,40),(0x12eb61940db2bb4c12,14,44),(0x393099b2bec7eef06524,14,49),(0x3115f330bab9173cf64,16,44),(0x1256e571fbcbd2c01fca,16,45),(0x4598b018c69ad3521bc,16,50),(0x893200a994a8b535f68,18,18),(0xdea7b208b9464a1cd8c,18,36),(0x2c7d48e9efc9de33e4,18,43),(0x10db3b3aec8490cfe438,18,53),(0x108c1c7a846c4a49f34,21,31),(0x7d74f2fe2df013d7a86,21,40),(0x1f6b7fd12c308203c34c,21,48),(0x20e2e8aa05b447e663dc,22,47),(0x30fbc4056632e499764a,22,49),(0x8a7aa3203f9d289bd20,23,29),(0x15523a22cef2ff3f9a14,23,52),(0x3593c8abcdc4ee8d9e9c,24,45),(0x81c533d66a06be95ab2,24,46),(0xd8929d9ae714f30a83c,24,50),(0x15b0ba30cae8a8ad4de8,24,51),(0x7dd76367d6a2bb505a,24,52),(0x6ea8f5c8a0a27cc5568,25,25),(0xc506c21a8c3d9f19534,25,31),(0x5cf86a5b7d6a5aecf60,25,40),(0x3a6028bd5640444938,25,44),(0x13364aab5ee42d32a582,25,47),(0x4d32fe1fe2878d0c090,25,51),(0x117afe814718c3694874,26,51),(0x77b581680730a003f04,27,29),(0x18bf1eee4c10dd36c472,27,52),(0x1bd1ad579efaabd67b8,29,29),(0x1b7c724003610724c60,29,31),(0x73e3f572ad5f1fa2bc0,29,37),(0x2038f6f8b6ddcc4048,29,38),(0x7a67f4fc17e9b0869d6,29,49),(0x377c0eaada41c40850,30,31),(0x3c0cd9aead95d893714,31,31),(0x2e953ec4f65b76b06a0,31,32),(0x124f36372230d0a6d0be,31,39),(0x2bfa50666bce71d470,31,44),(0x3406de4cadae397894c,31,48),(0x5a1d16d62122a9211a,31,52),(0x44f8fee1cd7ea19b08,32,43),(0x5ba91a3ace4d161604d2,32,48),(0x3351a1373e32ce22461e,32,53),(0x177a4b8c3588df60ad04,33,49),(0x171df36ddd895eb279be,33,53),(0x49877892886642d0b26,36,43),(0x14042dc4f7e98fc77a6,37,43),(0x128b371492ae9485e4e,37,44),(0x17125b0cbebb970038,38,38),(0x6e210615b94a284c4e,38,43),(0x91c85fe49a9452260a,38,44),(0x16b8378d10956bf1fc3,38,49),(0x4d4a7858e5b3aed1ce9,41,51),(0x1175ab10838daf5e1c0,42,45),(0x22e3bddb37977c85445,42,49),(0xd9e34eac44866f468,42,50),(0xcda8099acecc10f3f0,42,52),(0x6907c2071d82be7834b,43,45),(0x127ee37435f212d70ebf,43,46),(0x8f01a93f6a254ef93c4,43,48),(0x23987807f79db23ae5c,43,49),(0x166ead89ece87af0fa8,44,45),(0x13b7be20229fa3e7f8ce,44,46),(0x672a98c6f710937deba,44,48),(0x387c79ae7b356dbef69,44,50),(0xb6a2921f89cd648e41,44,51),(0x1414fa3fd15e52f8338,44,52),(0xb92522c3295bc773341,47,47)]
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
theorem conclusion : AffineWireTree.Solves t26 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N26

namespace W113Vega13.C12.N27
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t27.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xd105477035e496b987c,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x3308a146e7fce2fb8412,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x275a4181884f8355d3a,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x12e02013401320131022308]⟩,⟨2,0xdb9ab9c8764785b994c,0x101201010011,[.raw 2 0x377ddf5 11 0x1934012c01291907012d02]⟩,⟨2,0x61553239e5886b5f248,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0xff8bef79cfcc4c1bcd2,0x210110101100,[.raw 2 0x3dd775f 12 0x13401320131022308012e02]⟩,⟨2,0x383e5de51657b588d416,0x1110010000112,[.raw 2 0x15f7fd7 8 0x130020c04012802]⟩,⟨2,0x11ee9bad646c2bad88c,0x110010001112,[.raw 2 0x35f7f57 33 0x13002030401c83401fa3303db320a2c012b012a6e1d5a19141764120a11048d17]⟩,⟨2,0x2c8976027f4f9ecd82,0x1001201110001,[.raw 2 0x1f7d5fd 31 0x1c83401fa3303db320a2c012b012a6e1d5a19141764120a11048d17013102]⟩,⟨2,0x439c19400a0b2446a1a,0x1001001211001,[.raw 2 0x1f7dd7d 31 0x13302323432327d31062c042b7d25322401962364220a1e0a1d0a19019619]⟩,⟨2,0x25837e5f7e4c59dae58,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x5e72611b9cab89e9196,0x110210001110,[.raw 2 0x35f7f57 31 0x1310201c83401fa3303db320a2c012b012a6e1d5a19141764120a11048d17]⟩,⟨2,0x129172ae024dd1041cfe,0x100101111200,[.raw 2 0x37dd57f 15 0x1934012c012632243223190b012f02]⟩,⟨2,0x749a77e3bb41cc886b0,0x2001001111001,[.raw 2 0x3f7d57d 10 0x1330201320131012e06]⟩,⟨2,0xce59cd67f7c0f0344de,0x1010210100110,[.raw 2 0x1df77d7 11 0x192d012c01291907013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t27.length) := [(0x127537d57951c3acdb90,6,38),(0x41038461b09a0e34c46,7,43),(0x1ec85c09011dc4226580,11,32),(0xff9da2d5d1bfd8a2a1e,11,43),(0x17c277be0252c43f2572,12,43),(0x66674424379f3e4b1cc,13,25),(0x6e2bea42fb4712b5d9e,13,38),(0xf2e1b6cb0abe7114fa,13,44),(0x2c80276dc12b19face8a,13,48),(0x98e3327b1367895ae0e6,13,52),(0x2dfc56eb31c9e99be4f6,14,39),(0x3026f9ab581fd4ce656,14,44),(0x2457f633d3cc48d4a272,15,50),(0xc3e34ee0790446156cc,16,18),(0x1ca6e45f13632115d350,16,36),(0x74d77558dcafb4ac624,16,44),(0x352bf9b59b41450c9c2,16,45),(0x29eef5b4a9b46c7a90c6,16,49),(0x1ba9c386d438dfef0046,16,50),(0x349d3da494350e683914,16,52),(0x14719549fbdae254984,17,36),(0xf34101f993dbf856e8,18,18),(0x38a083d1d7695f743f0,18,36),(0x11513fe3ae7c4862c5c,18,44),(0x113a0c853cc478c5cb9a,18,51),(0x1e94aa4a72ddc4421898,21,25),(0x9173d497e59d6a1357e,21,48),(0x4819e89c227b8195ef2e,21,49),(0x30c165e2374886744394,22,49),(0xa42653339341349263a,23,51),(0x24dedeb996ccc11c0a0,24,36),(0x6929457ac329fff6d198,24,45),(0x1a215dfbe832160008f0,24,50),(0x4b7ccc3fbf80185ada3a,24,51),(0x109e988bd6f14791ad88,25,31),(0x1e5979173c74786f244,25,38),(0xb43c6fbd3983d921534,25,47),(0xa1d2e9ecc6a790ee422,25,51),(0x10afc4dcf205aa1bbad0,26,51),(0x3e395214cb376f7d758,27,39),(0xc523e97fabf51335ce4,29,31),(0x41ba7a4771c0c817a968,29,37),(0x51e14dd25a7ad055f61a,29,40),(0xd4213b1e30e9f04812,29,44),(0x16306e8bd0b2154d43aa,29,52),(0x40d38b0ca46cf43b7c,30,32),(0x6fbe52b7791df6ccbb48,30,35),(0x34792788ae1cf879498,30,48),(0xa22cab50455c3b449ec,31,35),(0x1ed697e58df14d83d378,31,39),(0x296e60ff9f5467adf28e,31,48),(0x84e61a2d1b55a64b9a,32,37),(0x487e350b198cc91315c,32,38),(0x12e665bc2b218763512,32,44),(0xa44fb744a2b58e2345a2,32,48),(0x839a5fb7e9a58d1d6bca,32,52),(0x2a123f57ddaa330c74b4,33,52),(0x7293c9fdc71b42dc7c4,35,43),(0x2211e772ab155755b86,37,44),(0x7a9a00b21505154d77,38,43),(0xcd67415a12176077a4,38,44),(0x3ac0218e12885f165130,39,48),(0xdf1dca305f6259b997,41,50),(0x88d7c0a026972ce3dbd,41,51),(0xf26276af44e7bb128,41,52),(0x3b85beba2999a2c095,42,49),(0x14664ea9ddc4d66829e1,43,46),(0x80240bb0a2d946c5279,43,48),(0xb5dff95b575d2017d3,43,50),(0x1fe72b784a1bbabfa854,44,46),(0x5c09e3eb62ad9556e20,44,48),(0x720e5595b13bca108dd,44,50),(0x562c0ade29b24eb9574,44,52),(0xe96658c08d910ad32768,47,47),(0x406fca8b5270563e444a,51,52)]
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
theorem conclusion : AffineWireTree.Solves t27 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N27

namespace W113Vega13.C12.N31
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t31.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2bb3d657aba67542c,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x10344d061b37e53a28,0x1101001020011,[.raw 2 0x177dff5 11 0x12e02012b192701261907]⟩,⟨2,0xf59454e3a39e93eae,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0xf68d9d8f0f1a520aa,0x1101001210001,[.raw 2 0x177ddfd 8 0x131020b04012702]⟩,⟨2,0x277798a639d22b8394,0x1110010000112,[.raw 2 0x15f7fd7 8 0x130020c04012802]⟩,⟨2,0x7c1dbccfd1bd7947c,0x1010010000112,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,0x38e840a375231942c,0x110110201110,[.raw 2 0x35d7f57 19 0x5300a22041e021d021802100a030f0f013102]⟩,⟨2,0x4d5ad6e4ef1c023cc,0x1001001010012,[.raw 2 0x1f7ddf7 19 0x1340214300a2d0528021e021c021804120f0f]⟩,⟨2,0x15a520eb6de291124,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x13402012d020b04]⟩,⟨2,0x1f188509f9c7ff604,0x1001101110200,[.raw 2 0x1f5d5ff 27 0x4b31192d042c012a03263224141d0a180a170a1164150130020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t31.length) := [(0x17dd018a0737a59ba0,3,21),(0x11468df392379b8,3,22),(0x2225f60bda45a97720,3,26),(0xb1f38b93cdfca06b0,3,31),(0x3282cd581caac3108,3,33),(0x8abe6681594c7a464,3,38),(0x6f396229bd81921bc,3,41),(0x2bb0da554619cf31c0,7,14),(0xd07b0166e46b37e20,7,22),(0xe9182f85892168824,7,38),(0x17246fa41cd23c6a70,9,30),(0xb173a3e513294333f8,9,39),(0x609f3e21d2b75408,9,41),(0x97e8e184270a0ef48,11,17),(0x2ba6fdc81959cabfb0,11,18),(0xcfcecca32c2465266,11,43),(0x30001e86915760c8,13,14),(0x6ac6f5aaeff95cd8,13,31),(0x9a16c5e42168a98514,13,40),(0x2cb111a8181b8f0a3c,13,48),(0x3cb937870719495b90,13,52),(0x13eb5906935491e916,14,39),(0x346adc4a3ce419238c,14,52),(0x2eecfbd33ea386e80,15,24),(0x3df775fc1dfca20c08,15,48),(0x3b05971733d180bf8,16,18),(0x319f3acac6eda80b8,16,24),(0x2677e3d3f6154363c,16,44),(0x3f48131e33a0dcadc,16,52),(0x2be3b0c4279d9b8e0,18,24),(0x391a647ec02bf32b0,18,29),(0x3725003e4d7403460,18,34),(0x1270c2fcb584c7f2a,18,43),(0x7927ddf1aeda54688,20,20),(0x898f1d86b06ae4f84,20,50),(0xebbadffa40606dc64,20,52),(0x1acfa8b5e9604ce8ec,21,48),(0x1781d48e74c8fca10,22,39),(0x19a220d5fff9d0da8,24,29),(0x2f19abe485d32cad8,24,32),(0x76c49cfd8057af34,24,43),(0xc4399be7c10f5d3b9c,24,45),(0x184d9a24db47d1a7f8,24,49),(0xf83e9caa5538af74c,24,50),(0xba892e589ab7608d40,24,52),(0x1b661305cc8796fe54,25,37),(0x3108bfb739dfdb064,25,49),(0x8386bd0bf8f33b8c0,26,52),(0x3c59dd00925a80fd8,27,29),(0x5563c5618e17f2d20,27,39),(0xbc9b13f8003a4fa94,27,51),(0x48bbccba85ccfd880,28,29),(0x4e2345241124523b8,29,31),(0x140a102a179e980338,29,37),(0x3311de4461b85b708,29,38),(0x12db8d5bf54ab2d09c,29,45),(0x280c9924b34c8c40,30,35),(0xb2f86ba943cdeb0b0,30,40),(0xcea6811ad2629b6b8,31,35),(0x5563c5618e17f2d20,31,52),(0x19dd4be4520315134c,33,48),(0x659db1ba5a372bccc,35,38),(0x1e49f77c6bb6951a2,37,43),(0x3eb1f681617ddd2ce,37,44),(0x910575cb2a22e67a,38,38),(0x201ad9be020c4193,38,43),(0x7d5450841f3c54a6,38,44),(0x12ab89997ed9764d1c,38,48),(0x44df88ada1f4378b6,38,52),(0xafe2a7e357ab6838c,39,40),(0x287fa9f4e099bc9f51,39,47),(0x14eae4184ec43d1b2,41,48),(0x18dee91d3cadbc0ba,41,49),(0x734ae036bdabe3a79,43,46),(0x16e2d721e354684af,43,48),(0xc11906da2344d0c,44,44),(0x1081d088fdfb182290,44,46),(0xbde422fd4956a08a4,44,48),(0x16b5ab01a89e0631d6,47,50),(0xb399a2454c2876350a,48,50),(0x18a0a6378fd46e0fd2,50,50),(0x690168ac630781a9d6,50,52)]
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
theorem conclusion : AffineWireTree.Solves t31 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N31

namespace W113Vega13.C12.N33
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t33.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xe5f3ef67c76c421c,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x3ef5d4fba371b1052,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x19775ae0fcab9a9e2,0x1101001020011,[.raw 2 0x177dff5 11 0x12e02012b192701261907]⟩,⟨2,0x2dea7ac1afe7daade,0x1010010000112,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,0x70abfa8cee2f44af4,0x1110010000112,[.raw 2 0x15f7fd7 8 0x132020b04012802]⟩,⟨2,0xf66e8b8630871b74,0x110110200110,[.raw 2 0x35d7fd7 13 0x1934012c012919070131020304]⟩,⟨2,0xda29993568f25c0c,0x110110201110,[.raw 2 0x35d7f57 19 0x5300a22041e021d021802100a030f0f013102]⟩,⟨2,0x14f5ec6df6f7b9160,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x198b43a6d0677ad2a,0x1101001210001,[.raw 2 0x177ddfd 8 0x131020b04012702]⟩,⟨2,0xf2e57c8e7295b072,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12e02013402]⟩,⟨2,0x30a9e7bdbda99150,0x1001001211001,[.raw 2 0x1f7dd7d 13 0x1310203041934012c01291907]⟩,⟨2,0x9c016e4580c951e,0x1001101110200,[.raw 2 0x1f5d5ff 27 0x4b31192d042c012a03263224141d0a180a170a1164150130020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t33.length) := [(0xbee7b676ea95915c4,3,13),(0x9777a0e9dfaeced24,3,20),(0xcfadef1a3a535912c,3,23),(0x7ce1e2d949f02254c,3,25),(0x2de9ce7b15a98ae24,3,26),(0xb00d77f6e73deed44,3,30),(0x384e790947aa78d34,3,33),(0x1859051adafb88b0a,3,38),(0x97c1aef33835235a,3,41),(0x21384d31d0c538df6,3,44),(0x26d3f6cfa5ee6bed42,6,53),(0x2c8bc4910e3dc1450e,9,39),(0x398e20c76e762cfda,9,51),(0x7570f397fb71d669e,9,53),(0x106a937aba62e81c50,13,40),(0xe26f62593dcfb6ef2,13,48),(0x49a0706597a179ac4,14,48),(0x29a35dcefa616d7cc,14,53),(0x7c96be5d9ac8d326,16,44),(0x2195e887550104128,16,49),(0x1b495dd8f018e326c,18,24),(0x1009ec10f943f7f50,18,29),(0x8010ebd43046a2054,18,36),(0xcd091273e4340da,18,43),(0x6f05cba21f8181884,20,50),(0x4cd1b53123af7490,23,29),(0x1378d013c8a273c,24,38),(0x9b0d701ffe5df6f10,24,45),(0x19df11cede7dd6dc8,24,49),(0x1dd4a466a83e6b4458,24,50),(0x51b63b9402b36fcce,25,37),(0x32ff3f12061402e20,27,29),(0x333ec89d137dcc5c,27,39),(0xb059036c249b5a3f0,27,51),(0x33d43c31883bda78,29,29),(0x17df516cb49e801e4,29,31),(0x41395bc5cedbce824,29,37),(0xa5e376405e8c65d8,29,38),(0x3d0463862e72a087c,29,40),(0x3121a42072132ca,29,43),(0x89e7e2faa916ee84,29,45),(0x3bae4b8fc38c404ba,29,47),(0x35d21010ad3c40828,29,52),(0xc5d47a2d22154de8,30,35),(0x98e7cc2b3617dffbe,30,48),(0x29cee595fe062fe04,31,48),(0x195a2f4a7f8daaa2d6,32,48),(0x800e55389dedfdf46,32,52),(0xc19f99986f40448c,35,38),(0x58ddb9225bd33b61e,35,53),(0x5e9ecc1a191d64f5e,36,49),(0x9aef61b43cdeee0f,37,39),(0xa30d51c6e5c0a7269,37,40),(0x18c28c65f23f05772,37,44),(0x18b4c0a067836e80,38,38),(0xd088d6406f50af7,38,43),(0x1f1a74700e2d2424,38,44),(0x1673260786939f5e9,38,53),(0xb2e8e786a3c7e671f,40,51),(0x5712457c7c40360,42,48),(0x2c4bb600aaf9b3c77,43,46),(0xb275b924c6faefa,44,44),(0x3666720b1ea75aa3e,44,46),(0x5ee59ea82119c033,44,48),(0x1089b4723ec9ba1ee,44,50),(0x6de26c9bd4dc10e,44,51),(0x13abb54a3e26f1f9,44,53),(0x10df86bd6e729f5b13,46,46),(0x125e8d6fd782fd7ce0,46,52),(0x22d8f1b42c64f3d7c,47,50),(0xfbe73cb131ba74352,47,53),(0x9dae435f6b7085e1,48,48),(0x2d4b8fb354db232751,48,50),(0x122f1bb7ba98303fce,49,52),(0x1c5448e782fff31939,49,53),(0xb295916c6d9fef242,50,50),(0x9c30343d8b928316,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 91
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
theorem conclusion : AffineWireTree.Solves t33 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N33

namespace W113Vega13.C12.N34
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t34.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x9a0c905ddc2eb4d7a0d8,0x1101001020011,[.raw 2 0x177dff5 11 0x12e02012b192701261907]⟩,⟨2,0x1481e28bd35ad2263806,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12e02013402]⟩,⟨2,0x8309030d3311dffc11f4,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x28279ca5f9ca1c101e6e,0x210110101100,[.raw 2 0x3dd775f 6 0x13402012e02]⟩,⟨2,0x51e19022403dc37effb4,0x110110200110,[.raw 2 0x35d7fd7 13 0x1934012c012919070131020304]⟩,⟨2,0x65d685d1290c854be2ec,0x110100200110,[.raw 2 0x35dffd7 15 0x1935012c0129190701310207020306]⟩,⟨2,0x3fa1bf4d5192dcea7ed8,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x1310205300a22041e021d021802100a030f0f]⟩,⟨2,0xc51448fe62a624bde3e2,0x1110010000112,[.raw 2 0x15f7fd7 8 0x132020b04012802]⟩,⟨2,0x681653269c9420d66c46,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0xb90872c0cd43194ded96,0x1001100111200,[.raw 2 0x1f5f57f 31 0x64356431642e642d042c012b281d50180a140a1101c80301e1170130020604]⟩,⟨2,0x6d1051aad21121582f18,0x1110000000112,[.raw 2 0x15fffd7 12 0x1350132012e060128020704]⟩,⟨2,0x1cd5a5a23702cd31036c,0x210100101100,[.raw 2 0x3ddf75f 8 0x13502012e020704]⟩,⟨2,0x18dc98ba9cc8c17c6cb6,0x1001101110002,[.raw 2 0x1f5d5ff 25 0x4b31192d012c012a3224141d0a180a170a1264130130020304]⟩,⟨2,0x2f96f0c284915af82624,0x1201011010011,[.raw 2 0x1f75df5 8 0x12e020704013502]⟩,⟨2,0x2c0168893233ddcca5b2,0x111010001211,[.raw 2 0x3577f75 17 0x13002090203061931012c012632241909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t34.length) := [(0xd421c5b5aeb0f9ee65a4,3,15),(0x14dc4fffe45a75521df50,3,20),(0x25aeefca94677c210f32,3,38),(0x1509a033b64bc497b554,3,41),(0x125b16a502083ce9c748,3,42),(0x858be21070109c62f874,3,43),(0x1930d4f6a7af86518af4,9,41),(0x5a823a631f2d73da3510,13,13),(0x18df054dbce6f67f9f38,13,14),(0x4c6a9fb7a8f7c84e76a,13,44),(0x8dc277db33c3fcd2d7ea,13,50),(0x14a62a47a346527e64b4,15,29),(0x228388d8106f4d034c082,15,53),(0x1c8784d0a71c38e05fde,16,44),(0x95ef288e2a73aa3c8b86,16,53),(0x72a018d12a62629f2b1c,17,46),(0x2581b6e0b15ed49fcb8,18,29),(0x13128343f49c1c9c9c0,19,46),(0x9655c3de683536ab7996,19,53),(0x41552335db743ac8b580,20,20),(0xa8cdb74b9203ab09ac80,20,24),(0x63e7bc1878299f88778,20,47),(0x79dd102973a43dcd79d2,21,48),(0x5e67f385d0c86a5b55c,22,29),(0x97d799893ff63e01ef44,22,50),(0xb8b3b7a99cdb414d4798,23,25),(0xbb9488558c8fe228a988,24,29),(0x188d44218594d088af86,24,38),(0x2b226494811ecbac833c,24,43),(0x73633d5a0706da798a,24,44),(0x1aa21692a664b031c0efc,24,45),(0x2bf032e6789df4df0d384,24,49),(0xb874bdb0596c457c3886,24,50),(0x281901c12c25c3f09a3d0,24,51),(0x2d360c3f784cdaa8df74,25,25),(0xa9ffc8c91807965dd706,25,37),(0x51ae1a9733a939ffb384,25,49),(0xed5f5faea23f94561b8,27,36),(0x168e480fa9c9f8f2fca16,27,51),(0x8871a0acf75904829e24,28,29),(0x778a59104a9c0e4fa988,29,29),(0x161eff90ce75a71084ba,29,38),(0xfa0420ce13f9f4b4556,29,42),(0x44ebb20d119163e999e,29,43),(0x1584b9869b421c4c058,29,53),(0x8d7bce13a2f931106298,30,31),(0x7ac8d41f308153f41082,30,49),(0x22db793b136f93cc70a68,30,53),(0x4ff5a94b1eaf00222bc8,31,32),(0x86bf0049d1263b05f1a,31,43),(0x2b6e741e4ee1240e2a92,31,49),(0xdc97df1fa9715a69742a,31,50),(0x51e6dfb63be1793380c8,31,51),(0x129ca47bcb4592c99f92a,32,48),(0x37718384763239d63e94,33,48),(0x46d8ab791fa78e7e1866,36,43),(0x1da2dd8c3c3bc3937c30,37,43),(0x3dc87bfab34751d3cd4a,37,44),(0x1a2d1e65d93a8dfb2b3,38,38),(0x2503413b2cb36a87167,38,43),(0x3878d3217c843aba096,38,44),(0x4fc85abfa58706c0b1a,41,46),(0x164d35302406c34e1720,41,48),(0x3a054920f7aa4e9123ed,41,53),(0x661f88ab17d2fd8e1ec,42,48),(0x5e157dcf482aa6d86bc3,43,46),(0x3a8644667d2f5b9851fc,43,50),(0x579d43c402e335b2fb75,43,53),(0x15091feda37fe08d635,44,44),(0xc6c34c0a05abd1bc5d23,44,46),(0x11a3467288ac6177c23a,44,47),(0x30b63d96ce4b58b07c28,44,48),(0x13d23ce8681254b537d9,44,50),(0xf6ddc4f7a2ce2b31091,44,51),(0x5018d35629b53a656043,44,53),(0x220da324be7ec896fe50e,47,50),(0x472dc144636a6e2aff6a,48,50)]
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
theorem conclusion : AffineWireTree.Solves t34 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N34

namespace W113Vega13.C12.N35
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t35.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xd9131948f112455a9e6,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x306f8918fb9bcdb4e1e,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x168236ba90b2ac23e0a,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0xcdff404493ccf9404,0x1010210101100,[.raw 2 0x1df775f 25 0x12d026433052e022c021e161d021a1219021714105a036915]⟩,⟨2,0x33603d8b0d7fd5b6b70,0x110110201110,[.raw 2 0x35d7f57 19 0x5300a22041e021d021802100a030f0f013102]⟩,⟨2,0x22987de8d19702232e4,0x1010210100110,[.raw 2 0x1df77d7 13 0x192d012c012919070133020304]⟩,⟨2,0x91796cae4b3b221501c,0x1110010000112,[.raw 2 0x15f7fd7 8 0x130020c04012802]⟩,⟨2,0x150afed325055cb7fc0,0x1110010001112,[.raw 2 0x15f7f57 14 0x130020c02030601330131012706]⟩,⟨2,0xe40499f049a23ca7bc,0x1101201010001,[.raw 2 0x177ddfd 8 0x133020c04012702]⟩,⟨2,0x2e4d32b35460aad8480,0x100101110200,[.raw 2 0x37dd5ff 17 0x1933012c012632243223190b012f020304]⟩,⟨2,0x1070d462ae3e661e130,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x1310205300a22041e021d021802100a030f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t35.length) := [(0x1bd2aa37493291f96b18,3,26),(0x144327b5918b5c2d5f5c,3,27),(0x12dee980502a328bab48,3,33),(0x8faef4418675222d9dc,3,38),(0x828a713e258ce91376,3,41),(0xf777daca27692c96c4,3,42),(0x12846aa0b665bb46f5e0,6,25),(0x4e22ae1a558c64b09e4,7,21),(0x1cf2a68b983e9418e,7,44),(0x297816e19b167948160,11,43),(0x15e02b9f3028bc8ad60,12,43),(0x21df8086feb872231f4,13,14),(0x18b766f49e9c917d5b2,13,38),(0x42d7fbeea5dde20d6ea,13,40),(0xa239c68120770a415e4,13,48),(0x800a221585c3d4c2dc8,13,49),(0x67998d184a35f9bc8b6,13,51),(0x2ec690bbc8017f101a0,14,25),(0x179b964967a8e80a0448,14,39),(0x2988ead71dfb8b2fe04,16,16),(0x3aed6ca112174260148,16,32),(0x93f71854b75d151b2c,16,43),(0x126dc2cf963ea129b52,16,44),(0x4cfc1b3973b60719fea,16,45),(0x227c5a49fde369434d0,18,36),(0x3c79bf4f3b934493db4,20,20),(0x235db5e57513a06350c,20,51),(0x1e8908d6fed103eb050,21,39),(0x2624e70b3cfd9b289e8,21,48),(0x9ae2fab06fa714e8ea,21,51),(0x2f294bce555da5c8738,22,29),(0x704c8abed83f8167eea,22,50),(0x46a667904af864c4450,22,51),(0x2a558c57c893d3d2210,23,29),(0x1f128fd31294fe99087e,24,45),(0x5ff7c3a2fd8f78b1d8c,24,46),(0x1eb11ee7d74903520590,24,49),(0x19b4523a559fdea9c99a,24,50),(0x1ce69fe564f55265d94,25,25),(0x8190522128c8093140,25,38),(0x350010d2ed2cc22291c,25,49),(0x422dd1a89b02c9d2932,25,51),(0x72d60895492165e25ac,27,50),(0x43758c130b47ac008dc,29,31),(0x6945219abb7858a8d62,29,37),(0x55da7e44056af28b88,29,38),(0x6f04140f794c8e5ed40,29,40),(0x69a7d990bd774aad0c,30,30),(0xc173c0bfdb81b059c4,30,32),(0x15cdaab5b22414d2a658,30,35),(0xc1c67c24cffd71caf18,31,35),(0x207a006defdcd6c02a,31,44),(0x36bf361c79680f4960e,31,48),(0xd6eec72639e816c47c,32,32),(0xa6b8d561cc56bfa310,32,38),(0x195c0d6b1afcb144bdec,32,48),(0x142306486436abdde836,32,51),(0x865842be117e1904082,33,48),(0xa449a3cc8c97f202e5c,33,51),(0xff8be672b107b23016,35,38),(0x10dd1b579288f453280,35,43),(0xca61b9f0ab3822d9ee,36,43),(0xacd9d81f1f76fe4cf82,37,39),(0x1a69f6642f5dd2ab43,37,43),(0x1d227d71be687e7aac5,37,44),(0xbf74ca6db74c19520,38,38),(0x16c003e60021fd34a0,38,43),(0x43e5ecc9a823a61826,38,44),(0x3ca79829dd56e978d16,38,51),(0x466b389c7d37aad346,41,49),(0x189d3687cc159ea7bb3,41,51),(0x56935a224f82bed8ce7,43,46),(0xc2b8416be2198a6663,43,48),(0xfea530f3da08cc29c2,43,49),(0xbe8b0700b8f245c48,44,44),(0x5cc927be48d02f52d4c,44,46),(0x1f40f338cb01049fcac,44,48),(0x6c6a65c9c8c66443b3,44,50),(0x16c2b02fc28626f8e6c,44,51),(0x1b8fcc2007d6361515ed,47,50),(0xb1a306de4d08b7e1b35,48,50)]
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
theorem conclusion : AffineWireTree.Solves t35 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N35

namespace W113Vega13.C12.N37
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t37.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xb3c6e63dc1224e3fea,0x210110101100,[.raw 2 0x3dd775f 10 0x1320130012d06012e02]⟩,⟨2,0x4d6a597d13e5baf734,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12e0201320130012d06]⟩,⟨2,0x2be65158d510e19d9ee,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x2b5e8dd8b97d2b46904,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x1dd97c0bfd71b0de050,0x1101001020011,[.raw 2 0x177dff5 11 0x12e02012b192701261907]⟩,⟨2,0x417e4b0a2ada9a0834,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x2518248d411842fd964,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x919e2c793cb8e32036a,0x1110010000112,[.raw 2 0x15f7fd7 8 0x130020c04012802]⟩,⟨2,0x4379b6de36b72effa0,0x1110010001112,[.raw 2 0x15f7f57 16 0x130020c020306013301320131022408]⟩,⟨2,0x100634ed8bc34013d18,0x1010210101100,[.raw 2 0x1df775f 12 0x12d0201330132012e022408]⟩,⟨2,0xdb51b925b9bf5d05d6,0x110110201110,[.raw 2 0x35d7f57 23 0xa320f300a27041e021d021c021a021808102313013102]⟩,⟨2,0x1a8dd27e0f03870a432,0x1101001210001,[.raw 2 0x177ddfd 8 0x131020b04012702]⟩,⟨2,0x15677854010aa5d04fe,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x131020a320f300a27041e021d021c021a021808102313]⟩,⟨2,0x2c3f79c5ec98e42606,0x1001001211001,[.raw 2 0x1f7dd7d 25 0x13102030419323230022c0129192701261925322432224b13]⟩,⟨2,0x122f6ff9b6309dbcac8,0x1201101111000,[.raw 2 0x1f5d57f 8 0x132020c04013002]⟩,⟨2,0xd31fdd8cb81cf095c4,0x1001001111002,[.raw 2 0x1f7d57f 23 0x13102030405330f301424021d021b0218021202101411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t37.length) := [(0x39303758a60607ceea8,3,13),(0x6da6b870d90afcc925c,3,20),(0x5b4e57f28db7913ed8,3,24),(0x1619c2ca0fff2e1fcb34,3,26),(0x5f9451d8805816408,3,33),(0x1b5e2467c19a1c66224,3,38),(0x196beae064e4fa3da56,3,41),(0x2a91db0308c5a2e7f6c,7,49),(0x1a72c0b28fdf6bf72210,10,24),(0xd24a23bdc708c2e4508,10,31),(0x244a45dd57f228e8c2,11,44),(0x1b680cec8c60a6b7998,13,14),(0x14ea5bbdd2eddbfd7b4,13,24),(0x6eff01cbdbe01822708,13,31),(0xe5c30da2b946b43e86,13,38),(0x136e967a28e5c144d36c,13,49),(0x9af42c3c139d3855db2,13,50),(0x18a2906e3ac0892cee74,13,51),(0x349b1d596e48cbae6,14,43),(0x81fe098c85bf843f4a,14,44),(0x810fbe5a0d9754d17c,16,16),(0xaa08b21789be4b8e84,16,18),(0x5491ea9c9d745f7f6dc,16,34),(0x753637610b1a1badbe,16,44),(0x1924beef5af02a89ad8,18,29),(0x445000896171a3528c,20,20),(0x506833506ae7c896f94,20,45),(0x401504544cc4aac8744,21,51),(0x8b3cbd181072a0d2a58,22,36),(0x23318f98eb4424c35fc,23,25),(0x52ab67496f6e667fa6,23,49),(0xc4644b888ea2caecd8,24,36),(0x349b1d596e48cbae6,24,43),(0x9854e4186ea844d878,24,44),(0x1a0a7cc27f28bb7b4910,24,45),(0xf382aa43ff32b278d40,24,49),(0x9c2f10f053f8dc7a8a,25,37),(0x131a0bcfeda424ed634,25,49),(0x961a4a8a8053b978ba,25,50),(0xd56390385bc1fc7ffa,25,51),(0x71bd69e1eb2cd25e46,27,49),(0x3170d908e12067ed0d4,29,29),(0x39cad269599dff92e,29,38),(0x9e1ed73abe864a9dafe,29,45),(0xadf74352c4d09b287e6,29,50),(0xbd2e1d88ac17b543a2,29,51),(0x2d41ed0dd5bcc2c902c,30,50),(0x13042ddb4ff044c6b52,30,51),(0x2c6d192928609344370,31,32),(0x1af79038bf8c862800c,31,51),(0x14bcb382a10f59e342,32,38),(0x1b1fd2e824a1ce573f0c,32,48),(0xea785cd61668e8ea6ac,32,50),(0x531747f4654dd49db56,35,37),(0x16ac54f8b32d8b45ef08,35,50),(0x9dea6cb4ba8cc22d88,36,38),(0x16bb5d821e8db35ec93,37,44),(0x4be8bbd6be77feb88de,37,49),(0x9b48ad829aed23608,38,38),(0x148cdc11dfeacc348e,38,43),(0x1b5764655bf819f7bd,38,44),(0x13ba3ff39db4bdcecdf2,39,51),(0x737597f46c21c1ce5d,41,49),(0xbd03c18a496ebcbff,42,48),(0x27fd969d7aeb34d5ef0,43,45),(0x4846fcab7ff8fcd9ce5,43,46),(0x1c38eaa90850a148d40,43,48),(0x84aee87ac0a2e97cb,44,44),(0xedad8703e27d6e8733,44,45),(0x42e4ae64cc4a2a2d3fe,44,46),(0x588c5ed485829aeae6,44,47),(0x1ea5846551d86afa914,44,48),(0xe44a2012c3ee8361421,45,51),(0x46438b567c45da7bf18,48,48),(0x218eee3a5159e581655,48,49),(0xec8363471c033af1f03,49,50)]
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
theorem conclusion : AffineWireTree.Solves t37 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N37

namespace W113Vega13.C12.N40
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t40.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3e3bf55f419dcfe704,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x12f791f5bf9718e0d5c,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x1f0399f3a3471a41ce4,0x1110010000112,[.raw 2 0x15f7fd7 15 0x13501340130012e020b020b012802]⟩,⟨2,0x769458a67321f05f0c,0x1101001210001,[.raw 2 0x177ddfd 8 0x131020b04012702]⟩,⟨2,0x90a57aeae4562c3518,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x26d4a0fecf8e7e3d00,0x110110201110,[.raw 2 0x35d7f57 23 0xa320f300a27041e021d021c021a021808102313013102]⟩,⟨2,0x1ae915afcb61d78e58,0x110010000112,[.raw 2 0x35f7fd7 30 0x13002323519333731192d012c32280221141d16170c1416120a1101a019]⟩,⟨2,0x201adbbbf671bd7ec,0x100101111200,[.raw 2 0x37dd57f 25 0x143314320f311930012c0a20061f0618041702112d15012f02]⟩,⟨2,0x105c88c560e911231c,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13502013202]⟩,⟨2,0x2bfeffbf860805c0f8,0x1010010001112,[.raw 2 0x1df7f57 11 0x135021932012b012a1907]⟩,⟨2,0x704d097ff7c54541c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013202]⟩,⟨2,0x15c2b78bfb6e056d80,0x210010000111,[.raw 2 0x3df7fd5 10 0x1300201330132012f06]⟩,⟨2,0x188f69d7c1ffb265b0,0x1001001211001,[.raw 2 0x1f7dd7d 32 0x13102030402de34058a32068730132c052a182902ac2732203218781008b315]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t40.length) := [(0x2884382bb1c513d9180,6,13),(0x374e2e100b317e6f47c,7,49),(0xc1bdd484bf531732d4,11,44),(0x112010fad366ed01cc,12,44),(0x16bb11e384d643ca4f8,13,14),(0x3ed2a20fccf6661e40,13,31),(0x265ce085aeafb90888,13,38),(0x55a85d13cd5edc19178,13,40),(0xcb61364b100364cb54,13,48),(0xe28304ca0d3c53b14,14,44),(0x179dd814151bf0f7f4,16,49),(0x14a6c62ac6408fa504,18,50),(0x18c3df4c3fa650b93f0,18,51),(0x15006e0212104511e8,20,20),(0xd18678302b6973948,20,29),(0x8171a25cb4a42f4144,20,40),(0x26fae6f3bbdcb74708,20,52),(0x60f7b8a3fe0cee8364,20,53),(0x3bdf097fd0c7ef7478,22,36),(0x11c072f3248ca56f570,22,53),(0x22f108a79ce84f80f0,23,50),(0x5962bcb79fedb10a18,24,29),(0x7b70fa2e01761aae0,24,38),(0xdb15fbdff31e598ec,24,44),(0x17f37595909c1234a58,24,49),(0x3bdf097fd0c7ef7478,24,51),(0x282556a5a97be463800,24,52),(0x404e9272c301fefad8c,24,53),(0x29e30eb5ba88f22448,25,25),(0x6dd684a054499ad754,25,37),(0x13c12e4126762a41ce8,25,47),(0xc6f5821c7b622bb40,25,49),(0x28be6a9196af5da031c,25,50),(0x855224f7c1a4bbc6a0,27,29),(0x1b8044951222fe5e684,27,53),(0x2f7fae01e564bee5d0,28,29),(0xa23d046f450601df08,28,50),(0xd58edc099efe6abc,29,38),(0x1ace44e9482955502c,29,39),(0xec05933cea9a7ed0,29,44),(0x24be90283cabfb45540,29,45),(0x1bf84d5a22ea31bc8a0,29,48),(0x221609e741e3f256f18,29,50),(0x12ef265bb6cf824a38,30,31),(0x13b071be3fe12556920,30,53),(0x1a484d49395c45dcc48,31,35),(0x69f1be110bbb7de53de,32,48),(0x44a255845242b8bb4c8,32,50),(0x4f4af3cb9661c94b62,33,48),(0xad74fa276c33572cd4,33,50),(0x23599772d30aa520a4e,35,48),(0x30a1847128089cd9ad2,37,40),(0x4bbc996edb3e0928e,37,43),(0x9021bdafe83feb98de,37,44),(0x31d75a58118a2ae02,38,38),(0x43268b0769d7e5278,38,43),(0x6b485ab7c1a2cbb9a,38,44),(0x1ba696e4bd6c0b9052,38,53),(0x21ce340854b99d7fbca,39,40),(0x6d70bd4562447fb81e4,39,47),(0x1fed9e336f167a2629e,40,51),(0x14baa7878b58699033,41,48),(0xd1090a16649704636,41,49),(0xfeb622efd89f430338,43,46),(0x87e7fabb090879450,43,48),(0x37adf0779ba293310,43,51),(0x31e794f6a8e9f9a376,43,52),(0x6687c39ff62a5252de,43,53),(0x4e8347a56728e933a,44,44),(0x87939f46b53b873f42,44,46),(0x2cc8da47dc8d6aceef,44,48),(0x32be613341e7bd63da,44,51),(0x6aeb2640b28a86f53e,44,53),(0xc65f82baafa2f4857a,46,48),(0x5475023b275fd60d5b1,48,48),(0x318c4784a66e566af19,48,49),(0x2f2aa557e6797598fd6,48,51),(0x194d844e57c5b085ad2,49,50),(0xb581a2fa759682fefc,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t40 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N40

namespace W113Vega13.C12.N42
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t42.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xfa1677fbb00768b3f2,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x3c4ee5567d9203260,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x1ece828f2c137c9000,0x1020110100100,[.raw 2 0x1fd77df 8 0x134020136020304]⟩,⟨2,0x34a61bc66c34fb865c,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x12d0219321930052e012c2823061d041c0a19021306123215]⟩,⟨2,0xf0970da5f8c5715f08,0x1110010000112,[.raw 2 0x15f7fd7 10 0x130012e012d06012802]⟩,⟨2,0x318b34cf66d1e74fc,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0xfcedc464ced64d620,0x2101001011011,[.raw 2 0x377dd75 8 0x12e020304013402]⟩,⟨2,0x2efaabd1059f5904fc,0x121001010011,[.raw 2 0x377ddf5 6 0x13602012d02]⟩,⟨2,0xd87b279a7c07b5290,0x102101111000,[.raw 2 0x37dd57f 6 0x13202012f02]⟩,⟨2,0x3e5447c2670ea95120,0x1000110120100,[.raw 2 0x1fd77df 27 0x19354b3432331930032c022b14180a170a0d320764150136020304]⟩,⟨2,0x908dd46a6a2c4248cc,0x1000110121100,[.raw 2 0x1fd775f 26 0x4b3319304b2d022c032b0a1f0a1e0a1932180a0d019615013602]⟩,⟨2,0x2e04e23c3473eb7d70,0x110110200110,[.raw 2 0x35d7fd7 29 0x4bf35193404bf300b2c0a2a0b2904a6277810640f08e5130131020304]⟩,⟨2,0x484a327e1bcee59200,0x100101110200,[.raw 2 0x37dd5ff 40 0x5ee3501c83404a63303db3103db30212c112b062a0e266e2001be1f1e1e6e1808cc1b012f020304]⟩,⟨2,0x79040e37dbe3fb53a6,0x1101001210001,[.raw 2 0x177ddfd 8 0x131020b04012702]⟩,⟨2,0x41642638186463d3c,0x1001101111002,[.raw 2 0x1f5d57f 23 0x1e31192d012c02210a1d0c1702140c1232033c13013002]⟩,⟨2,0x67e1cf7d8f65b6324,0x210010000111,[.raw 2 0x3df7fd5 8 0x130020133020904]⟩,⟨2,0x1a83da846671ab4378,0x210010001111,[.raw 2 0x3df7f55 17 0x130020304013501340133012e0209020b]⟩,⟨2,0x519435de0077e33494,0x110010001211,[.raw 2 0x35f7f75 37 0x13002030403903403a931222c012b012a13260a2101a01d01aa170a140a1301a01106d219]⟩,⟨2,0x1871eb2ea7ada038c4,0x1001001211001,[.raw 2 0x1f7dd7d 29 0x13102030404bf35193404bf300b2c0a2a0b2904a6277810640f08e513]⟩,⟨2,0x4a576a2fde8e27afbc,0x1210010000111,[.raw 2 0x1df7fd5 10 0x130012e012d06013202]⟩,⟨2,0x1433e3973c84de9148,0x1010010201111,[.raw 2 0x1df7f55 34 0x7d3301af3101af30642d042c012b64270196240a1f5a16280d02ac0302ac19013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t42.length) := [(0x31e3a03057bd54d9b8,3,38),(0x3e59e84e047fc1d174,3,41),(0x784aa97b15a9821774,3,43),(0x4f91c92f579f1dada0,7,38),(0x18a928843bc0d98be4,11,43),(0x570473d707eab3f824,12,43),(0xdbf5c0a78fefd73098,13,24),(0x379d0fe4e05cabc330,13,31),(0xabeaced0faee2f290,13,38),(0x1bc85e83e2d721ee6,13,44),(0x26ff7d745f4eb4e29a8,13,49),(0x5e52fae4f8c061e190,14,25),(0x1c6e4d70e8ceef04c,14,43),(0xa82d87d61c9d45b01c,15,48),(0x261344559250234a28,16,34),(0x13dfad819f26cbd12a,16,44),(0x11945dbebabda88b280,16,48),(0x569a324357c1ab0f98,16,52),(0x16492ad05a5c5bc03fc,17,51),(0x4e5acd37a7087ffd34,18,45),(0x89af983e32c5ad5978,18,51),(0xb19ac4452524bc4270,20,20),(0x1b5eaf25dc46d625ce,20,39),(0x700b51ceffb76736b4,20,40),(0x14b906f1bc9eac21f5c,21,48),(0xa51fdc6ca3a2b59830,22,36),(0x30f31c9c14ca3504b0,23,25),(0x133bbec254cdc40544,24,43),(0x29ca0caba46bb792d6,24,44),(0x3b6dfbef672a52a4100,24,45),(0x4421f664a2ec5198f20,24,49),(0x253575195396d67130,25,25),(0x6f5ad6734db037ae8,25,27),(0x4fd6ab6ec38b9ddea8,25,31),(0x97e3e5dc0c8275108,25,50),(0xf150ba500a0fdeb5a,27,44),(0xa9e176bf438e56fca0,28,29),(0xe39ffc3bd613a71c78,28,51),(0x9dba2fe4f68674c158,29,29),(0x380e9f4dda6d38dfa8,29,34),(0x39d7809189f27c6ce0,29,40),(0x28fc2a9cdf386299a,29,44),(0x11fde4794ffa4a39934,29,50),(0x61dddee9a8c4ae5478,31,35),(0x172292d5199e354fb8,31,38),(0x3de3219de47c030e08,31,49),(0x530014a2a385183f48,32,46),(0x1364c9e6a4c7973a30,32,48),(0x1c6b52791fc4bdeadf4,32,53),(0x2308a501caa03cfaec8,33,48),(0x2ba420cc2fa214b46c,37,43),(0x1b520a827a3db161b8,37,44),(0x1fdab0d28f35d3f26,38,38),(0xdda360a1664b63b8,38,43),(0x44759a1721bc4f810,38,44),(0x17c85e644d0b3fcd34,39,42),(0xa35ae256274f05caa,41,48),(0x445184b906c373ab52,41,49),(0x5976d359fe235bf346,43,46),(0x47deb3c731847c4262,43,48),(0x30155ce5d4026a0d2a,43,51),(0x67a5f43ab41f3157,44,44),(0x8a95f08b0bd9fcb8f5,44,46),(0x21206392f2e2a66e79,44,48),(0x2fb059d78f77a18b01,44,51),(0x24fc17c282c5c1d37c,44,52),(0x5bed5938c7554c08e,45,48),(0x29c55438dc9922ca3f0,48,51),(0x2600bcb5f30f816c526,48,52),(0x2388ec945c7ae114042,50,51),(0x591e90a6f454643712,51,53)]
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
theorem conclusion : AffineWireTree.Solves t42 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N42

namespace W113Vega13.C12.N43
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t43.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x10c25545942285cab1e30a,0x1000210101100,[.raw 2 0x1ff775f 26 0x13602012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x7e257f2f83f6e64ec7e82,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13602482c25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117]⟩,⟨2,0x84885ddbd3b174860e7b0,0x2000110101100,[.raw 2 0x3fd775f 8 0x13602012e020a04]⟩,⟨2,0xd31f89c075c427b4a5890,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x139aec48688a4ec21b6de,0x2101001011011,[.raw 2 0x377dd75 8 0x12e020304013402]⟩,⟨2,0xd2a7a8e2875a7ed0ea06,0x1010210100100,[.raw 2 0x1df77df 25 0x134021e361e3219301e2e012c021f181d021a0a176e033c15]⟩,⟨2,0x43f7ed19d890574aee5b4,0x1011001211011,[.raw 2 0x1d7dd75 34 0x37336e31022c372702210220161d18160214180d5a0a01d2036e1901360135013006]⟩,⟨2,0xb69da5e346214156ee796,0x1110010000112,[.raw 2 0x15f7fd7 10 0x130012e012d06012802]⟩,⟨2,0x3a6bb04f8f13d9b1374e6,0x200110100100,[.raw 2 0x3fd77df 14 0x1360135013006012e020a020306]⟩,⟨2,0x124761052251a2efe33a8,0x100110200100,[.raw 2 0x37d7fdf 34 0x136013501300637336e31022c372702210220161d18160214180d5a0a01d2036e19]⟩,⟨2,0xcd39dc9ea7ecc4eb64fc4,0x100101110200,[.raw 2 0x37dd5ff 39 0x3db3607b635193403c23301e130242c242b102a10260298205a1f5a196e0e0adf1b012f020304]⟩,⟨2,0x5b73e365a13cfebcdb040,0x101201011011,[.raw 2 0x377dd75 25 0x1e361e3219301e2e012c021f181d021a0a176e033c15013402]⟩,⟨2,0x2bf6f6beff3c47e657764,0x1100010000211,[.raw 2 0x17f7ff5 17 0x1360130012e06012c19280126320a1909]⟩,⟨2,0x86400d9bfc879d73bd74,0x1200010001111,[.raw 2 0x1ff7f55 14 0x1360130012e0203080135020a04]⟩,⟨2,0x458c687c18e2b3018a8fc,0x1010010201111,[.raw 2 0x1df7f55 34 0x7d3301af3101af30642d042c012b64270196240a1f5a16280d02ac0302ac19013502]⟩,⟨2,0xae5ce6e7616542db2d1e,0x1010010100102,[.raw 2 0x1df77df 29 0x1310130012d061e361e3219301e2e012c021f181d021a0a176e033c15]⟩,⟨2,0xa390a1564cd7eb592b94,0x102101110000,[.raw 2 0x37dd5ff 8 0x13502012f020304]⟩,⟨2,0x4cfc2e125bf985c491dd8,0x201101110000,[.raw 2 0x3f5d5ff 12 0x135020130012e012d020308]⟩,⟨2,0x13db9b58afdc904c92bb6,0x100101110002,[.raw 2 0x37dd5ff 32 0x1e1367d3501fa3301e13102de30062b012a7d28321e5a1d02f715012f020304]⟩,⟨2,0x26fe072e115e72461d524,0x210010001111,[.raw 2 0x3df7f55 17 0x130020304013501340133012e0209020b]⟩,⟨2,0x74dda86d2f4d6a4deb22,0x1000101110200,[.raw 2 0x1fdd5ff 31 0x19364b344b334b31062c022b03260a1f141d0a1732067d1701300209020306]⟩,⟨2,0x1691e4fdcc243a0eeb37a,0x1012010001111,[.raw 2 0x1df7f55 8 0x12f020304013502]⟩,⟨2,0x2b5142d8af276bbbfc748,0x1011010001211,[.raw 2 0x1d77f75 39 0x12f02030403db3607b635193403c23301e130242c242b102a10260298205a1f5a196e0e0adf1b]⟩,⟨2,0xca96d131062e242858e,0x1001001110002,[.raw 2 0x1f7d5ff 25 0x1310214364630012b141f121d0a180a140a120a105a035f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t43.length) := [(0x1ac07c58400453e782472,3,38),(0x3ec971fb3952952485d8a,3,42),(0x1304694487877869053d1c,13,14),(0x14b987e6fc3f631a3c12c,13,21),(0x91376a239c05b924e245c,13,31),(0xaada0ea362f684b147ba0,13,32),(0xde04ee97d9ee5790075c,13,43),(0x55c3b631437aa4ecb523e,13,49),(0x68a95c824cc84b412200,14,25),(0x1b01818a44fc857935f30,14,43),(0x199eead3a210f9a8deb68,14,44),(0x1d1a64e9ba838fd701caae,15,54),(0x40c5e45954e55952b8fb8,16,16),(0x2d046c969ab6a3805e2f0,16,22),(0x18cf1aa0208e5d7fc7d2a,16,43),(0x4e9bd70aec23880badce,16,44),(0x1a1366595ce0217c43f7c0,17,51),(0x7c627cc800bcf4338dc8,18,43),(0x7bf91fa65249a42c15de,18,46),(0x35cdfe329060aa4091a90,19,44),(0x5ce356ca27aa85b4fd6fc,20,22),(0x9983d0831e61030153a80,22,22),(0x142f1cc088c41cf62d48,22,43),(0x1b050b35844ebc230449e,23,49),(0x2d0796d89046309a55aa2e,24,49),(0x6f859ba9ab7596c50c438,25,25),(0x1103fbbd849352decb4c8,25,38),(0x17485c9cda67f1c483378,26,43),(0x859488ea72f385608ae6,27,44),(0x1ef9fd4b796da2d7ce064,27,49),(0x233e16adf4b5d046774a48,28,29),(0x615c5b08d2e0486e953e,28,44),(0x8272deafdc5773d07e7b0,29,32),(0x20cef96fd52faafe3a46a,29,44),(0x1823c684a549474ec7175c,29,49),(0xfd6ad1748d3226f29cf5e,29,53),(0x253b714629cdc50efb530,30,30),(0x9ca6fe3d76160c4528124,30,32),(0x464e8cb5db59e035cc0c,30,38),(0xc69b9a466d44eff6a56,30,44),(0x47685d2b6e22b48e0bc8c,31,32),(0xbaef2e9be707dd12687b0,31,35),(0xa33cb145ec7443e36c98,31,38),(0x1b1c5b109f7116edc0212,32,43),(0x78af9b99518a65b963dfa,35,38),(0xc00e28b5e19ab1532b38,35,41),(0x323651fd9c7e8e7fb9e02,35,43),(0x44f8ed1192103b198dd6,38,38),(0x2a88b3ab163e7c87c620,38,43),(0x74846949cdf0871b38d6,38,44),(0x1f03fd9f8e0ed4dd81e57,38,48),(0x4478fc8e54e5f5478ea7f,38,50),(0x2d64a8721b6b145cc7620,38,54),(0x4024b2a255b385c803ff5,39,42),(0x38823b92ea601405213da,40,41),(0x58d20e7652931579b7,41,44),(0x3cd93b5f29f7f3101291e,41,48),(0x659e851e222e63a8e3464,41,49),(0x31a39b3ea6908f1cf2c79,41,50),(0x1895a3185e851a229bd6e,41,54),(0x55fdcdb863326630f7a,42,44),(0x2b6365d38b2b28ffa8d8,42,48),(0x1867e9a2e1ecc0fa91762,42,54),(0xe16925867fe01feeeea1,43,46),(0x29fce9babeaf90c3ee1aa,43,48),(0x4536efd9f6bcda5ba96b7,43,51),(0x9d6f8eebca4a4abe9a1,44,44),(0x1ff47c80e373c3d1389fc,44,48)]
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
theorem conclusion : AffineWireTree.Solves t43 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N43

namespace W113Vega13.C12.N44
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t44.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3d82ea75235a6e059e,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x361cdd82bf909c5470,0x1110010000112,[.raw 2 0x15f7fd7 8 0x130020c04012802]⟩,⟨2,0x288bf7d1953cc76e98,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x39420b86c40664c1c,0x1010110201100,[.raw 2 0x1dd7f5f 19 0x12d0219341932012c012b012a01293223320f]⟩,⟨2,0x10775ac7f5743e43ba,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x9d4b522834a52d69e,0x100101111200,[.raw 2 0x37dd57f 28 0x6433643264316430042c012b2820281f0a1e28180a1101e117012f02]⟩,⟨2,0x1823fbf677d89c6fc,0x110110201110,[.raw 2 0x35d7f57 23 0xa320f300a27041e021d021c021a021808102313013102]⟩,⟨2,0x23e63f4a4da521fbb6,0x1101001210001,[.raw 2 0x177ddfd 8 0x131020b04012702]⟩,⟨2,0x3c55f7a602dbe9e5e,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x131020a320f300a27041e021d021c021a021808102313]⟩,⟨2,0x9ca31d5dca85c5fa2,0x1210010000111,[.raw 2 0x1df7fd5 8 0x130020c04013202]⟩,⟨2,0x12dea83594e2253ece,0x110010001112,[.raw 2 0x35f7f57 25 0x1300203044b31192d012c012a3224141d0a180a170a126413]⟩,⟨2,0x933346f2e896d021c,0x1001101111200,[.raw 2 0x1f5d57f 28 0x196317d2d0b2c06260a21321d3c170a143c1101fa0302ac15013002]⟩,⟨2,0xafe2af61b991775b2,0x210010000111,[.raw 2 0x3df7fd5 8 0x130020133020904]⟩,⟨2,0x178a4459f370b367a,0x1001101110002,[.raw 2 0x1f5d5ff 25 0x4b31192d012c012a3224141d0a180a170a1264130130020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t44.length) := [(0x30d03eb40e7c65cc9a,6,38),(0x155be44689f94a5b00e,7,49),(0x61b45eb211d3deb528,10,24),(0x1c6e3ec671ccb334cc,10,31),(0x7ab37a0a51721d8,11,43),(0x1f2cddc16a32f63f74,11,44),(0x2e1523bc4d3cfa9090,13,24),(0x207b7a47ad2bdcc2fc,13,27),(0xec74af916b3065368,13,31),(0xf500c306070c352,13,38),(0x165abce1defb44f6b2,13,47),(0x2e5159e7f718c399e0,14,48),(0x12a434cef25e101c0a,14,52),(0x364fe90cfc6fedc0,16,44),(0x44368d7b0d82316358,16,45),(0x84cd41f6d8ae997c0,17,48),(0x24a381eeef8d67fe2,18,43),(0x60c44c2d764c446202,18,51),(0x19c0136e75fcd1770c,18,52),(0x8605767d4f4e1c580,20,20),(0xb3e2b70c50b9f04e5c,20,45),(0x41f32252760eff694,20,47),(0x3a1b6c4c24795d1794,21,52),(0xee9e468a4a01d24fc,23,25),(0xc8a03ede3e3967cc,23,49),(0x533c80bafb6e5afc64,24,35),(0x162aeb7e999be4f5e,24,43),(0x79fb12110a3a281a4,24,44),(0x16af5083cc5fca5ec1e,24,45),(0xa2f970879b0f2c617e,24,49),(0x22a30ff5d00395c02e,25,47),(0x20081662e72850f3d8,25,48),(0x425cdd6b3c6159b4e4,25,49),(0x374dd52db51a9a77c8,25,52),(0x6f7112917e7bccf564,26,52),(0x5f0470504ba6655db8,27,39),(0x35457547f1b4c5f2a,28,52),(0x4a094ee2bbd75cc0c,29,29),(0x519b1eab554a4aae6,29,38),(0xad126befdd1a0a38c8,29,40),(0x866461b30b6d230,29,44),(0x7273b789d8cffd2ef4,29,45),(0x572a31096be7c47e58,29,50),(0xdaae72f694d52c60c,30,48),(0x78bf6bc9a46956498,30,52),(0x32bc17d5dd3cee8e3c,31,35),(0x5113ba4ba719c7bde,31,37),(0xfb1a9559ee08eeb5a,31,48),(0x16b3c6b7988992f7ba,31,52),(0xd410f747cf1412785e,32,48),(0x39cece83e985fd194c,35,50),(0x87fb218bfe765837de,36,49),(0x1bb80e66c1acd2c88f,37,39),(0x3f86df5daa551d2ce,37,43),(0xfe3ee67ff41349f24,37,44),(0xf514c7a82c369afec0,37,49),(0x9ffd36867ebf8296,38,38),(0xfe43df84ca80d13f,38,43),(0x539b4423c2ece8fb,38,44),(0x3cc238ffbf60abde5,38,48),(0x16bd958005900a1ade,38,52),(0x16a5890eefb2d8c9df,39,47),(0x7f9cf97df81d535c6,41,49),(0x6c76030fdfe9a168a,42,48),(0x221673fb0bbf350e9,42,52),(0xca8538efb88137dbd,43,46),(0x233f60b554c0966a76,43,47),(0x16b621d4bd58afcc87,43,48),(0x2737ceab2f65e83d44,43,51),(0xd0a46623e0e7da73d,43,52),(0x7c89cfe9d80c0dad,44,44),(0x20563bf0740b796a9,44,45),(0x1ac0791b19ed18f030,44,46),(0x60a82e9904edfc883,44,51),(0x3c3ab88993b4307fe5,47,47),(0x15574a7d895b49bd27e,48,51),(0x759fb4d8d7027f4a46,49,51),(0x1c1ddad7cc32de3ca95,50,51)]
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
theorem conclusion : AffineWireTree.Solves t44 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N44

namespace W113Vega13.C12
open QuadraticCertificate FlatCases
theorem solve44 : AffineWireTree.Solves t44 goal := N44.conclusion
theorem solve43 : AffineWireTree.Solves t43 goal := N43.conclusion
theorem solve42 : AffineWireTree.Solves t42 goal := N42.conclusion
theorem solve41 : AffineWireTree.Solves t41 goal := AffineWireTree.combine t41 l41 goal solve42 solve43
theorem solve40 : AffineWireTree.Solves t40 goal := N40.conclusion
theorem solve39 : AffineWireTree.Solves t39 goal := AffineWireTree.combine t39 l39 goal solve40 solve41
theorem solve38 : AffineWireTree.Solves t38 goal := AffineWireTree.combine t38 l38 goal solve39 solve44
theorem solve37 : AffineWireTree.Solves t37 goal := N37.conclusion
theorem solve36 : AffineWireTree.Solves t36 goal := AffineWireTree.combine t36 l36 goal solve37 solve38
theorem solve35 : AffineWireTree.Solves t35 goal := N35.conclusion
theorem solve34 : AffineWireTree.Solves t34 goal := N34.conclusion
theorem solve33 : AffineWireTree.Solves t33 goal := N33.conclusion
theorem solve32 : AffineWireTree.Solves t32 goal := AffineWireTree.combine t32 l32 goal solve33 solve34
theorem solve31 : AffineWireTree.Solves t31 goal := N31.conclusion
theorem solve30 : AffineWireTree.Solves t30 goal := AffineWireTree.combine t30 l30 goal solve31 solve32
theorem solve29 : AffineWireTree.Solves t29 goal := AffineWireTree.combine t29 l29 goal solve30 solve35
theorem solve28 : AffineWireTree.Solves t28 goal := AffineWireTree.combine t28 l28 goal solve29 solve36
theorem solve27 : AffineWireTree.Solves t27 goal := N27.conclusion
theorem solve26 : AffineWireTree.Solves t26 goal := N26.conclusion
theorem solve25 : AffineWireTree.Solves t25 goal := N25.conclusion
theorem solve24 : AffineWireTree.Solves t24 goal := AffineWireTree.combine t24 l24 goal solve25 solve26
theorem solve23 : AffineWireTree.Solves t23 goal := AffineWireTree.combine t23 l23 goal solve24 solve27
theorem solve22 : AffineWireTree.Solves t22 goal := N22.conclusion
theorem solve21 : AffineWireTree.Solves t21 goal := N21.conclusion
theorem solve20 : AffineWireTree.Solves t20 goal := AffineWireTree.combine t20 l20 goal solve21 solve22
theorem solve19 : AffineWireTree.Solves t19 goal := N19.conclusion
theorem solve18 : AffineWireTree.Solves t18 goal := AffineWireTree.combine t18 l18 goal solve19 solve20
theorem solve17 : AffineWireTree.Solves t17 goal := N17.conclusion
theorem solve16 : AffineWireTree.Solves t16 goal := AffineWireTree.combine t16 l16 goal solve17 solve18
theorem solve15 : AffineWireTree.Solves t15 goal := AffineWireTree.combine t15 l15 goal solve16 solve23
theorem solve14 : AffineWireTree.Solves t14 goal := N14.conclusion
theorem solve13 : AffineWireTree.Solves t13 goal := N13.conclusion
theorem solve12 : AffineWireTree.Solves t12 goal := N12.conclusion
theorem solve11 : AffineWireTree.Solves t11 goal := AffineWireTree.combine t11 l11 goal solve12 solve13
theorem solve10 : AffineWireTree.Solves t10 goal := AffineWireTree.combine t10 l10 goal solve11 solve14
theorem solve9 : AffineWireTree.Solves t9 goal := N9.conclusion
theorem solve8 : AffineWireTree.Solves t8 goal := AffineWireTree.combine t8 l8 goal solve9 solve10
theorem solve7 : AffineWireTree.Solves t7 goal := N7.conclusion
theorem solve6 : AffineWireTree.Solves t6 goal := AffineWireTree.combine t6 l6 goal solve7 solve8
theorem solve5 : AffineWireTree.Solves t5 goal := AffineWireTree.combine t5 l5 goal solve6 solve15
theorem solve4 : AffineWireTree.Solves t4 goal := AffineWireTree.combine t4 l4 goal solve5 solve28
end W113Vega13.C12

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C12 FlatVega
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro w cut hpos h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 12 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = true
      rw [pair1]
      exact decide_eq_true h1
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
    have v0 : Valid t0 x := CanonicalCaseTable.valid 12 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 5548 := eval_mask w 5548 l0 (by decide +kernel)
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 5548 (by decide)
    have e1 : evalLinear l1 x = signedMass w 6739 := eval_mask w 6739 l1 (by decide +kernel)
    have v2 : Valid t2 x := by
      refine push_valid 38 t1 ⟨l1, false⟩ x v1 ?_
      change 0 ≤ evalLinear l1 x
      rw [e1]
      exact hpos 6739 (by decide)
    have e2 : evalLinear l2 x = signedMass w 5767 := eval_mask w 5767 l2 (by decide +kernel)
    have v3 : Valid t3 x := by
      refine push_valid 38 t2 ⟨l2, false⟩ x v2 ?_
      change 0 ≤ evalLinear l2 x
      rw [e2]
      exact hpos 5767 (by decide)
    have e3 : evalLinear l3 x = signedMass w 3207 := eval_mask w 3207 l3 (by decide +kernel)
    have v4 : Valid t4 x := by
      refine push_valid 38 t3 ⟨l3, false⟩ x v3 ?_
      change 0 ≤ evalLinear l3 x
      rw [e3]
      exact hpos 3207 (by decide)
    exact solve4 x (fun j => hw.nonneg _) (weights_mass w hw) v4
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
