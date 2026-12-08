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
def t45 := AffineClosure.negative t3 l3
def l45 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t46 := AffineClosure.positive t45 l45
def l46 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t47 := AffineClosure.positive t46 l46
def l47 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,-1]
def t48 := AffineClosure.positive t47 l47
def l48 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t49 := AffineClosure.positive t48 l48
def l49 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t50 := AffineClosure.positive t49 l49
def l50 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t51 := AffineClosure.positive t50 l50
def t52 := AffineClosure.negative t50 l50
def l52 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t53 := AffineClosure.positive t52 l52
def t54 := AffineClosure.negative t52 l52
def t55 := AffineClosure.negative t49 l49
def t56 := AffineClosure.negative t48 l48
def l56 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t57 := AffineClosure.positive t56 l56
def l57 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t58 := AffineClosure.positive t57 l57
def t59 := AffineClosure.negative t57 l57
def l59 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t60 := AffineClosure.positive t59 l59
def l60 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,1,1]
def t61 := AffineClosure.positive t60 l60
def t62 := AffineClosure.negative t60 l60
def l62 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t63 := AffineClosure.positive t62 l62
def t64 := AffineClosure.negative t62 l62
def l64 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,1,-1]
def t65 := AffineClosure.positive t64 l64
def t66 := AffineClosure.negative t64 l64
def t67 := AffineClosure.negative t59 l59
def t68 := AffineClosure.negative t56 l56
def t69 := AffineClosure.negative t47 l47
def l69 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t70 := AffineClosure.positive t69 l69
def l70 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t71 := AffineClosure.positive t70 l70
def l71 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,1,-1]
def t72 := AffineClosure.positive t71 l71
def t73 := AffineClosure.negative t71 l71
def t74 := AffineClosure.negative t70 l70
def t75 := AffineClosure.negative t69 l69
def l75 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t76 := AffineClosure.positive t75 l75
def t77 := AffineClosure.negative t75 l75
def l77 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t78 := AffineClosure.positive t77 l77
def t79 := AffineClosure.negative t77 l77
def l79 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t80 := AffineClosure.positive t79 l79
def t81 := AffineClosure.negative t79 l79
def l81 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,1,1]
def t82 := AffineClosure.positive t81 l81
def l82 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t83 := AffineClosure.positive t82 l82
def t84 := AffineClosure.negative t82 l82
def l84 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t85 := AffineClosure.positive t84 l84
def t86 := AffineClosure.negative t84 l84
def t87 := AffineClosure.negative t81 l81
def t88 := AffineClosure.negative t46 l46
def l88 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t89 := AffineClosure.positive t88 l88
def l89 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t90 := AffineClosure.positive t89 l89
def l90 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,1,1,1,-1]
def t91 := AffineClosure.positive t90 l90
def l91 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t92 := AffineClosure.positive t91 l91
def l92 : Linear 13 := ![-1,1,-1,1,-1,1,1,1,-1,1,1,-1,1]
def t93 := AffineClosure.positive t92 l92
def l93 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t94 := AffineClosure.positive t93 l93
def t95 := AffineClosure.negative t93 l93
def t96 := AffineClosure.negative t92 l92
def t97 := AffineClosure.negative t91 l91
def t98 := AffineClosure.negative t90 l90
def l98 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t99 := AffineClosure.positive t98 l98
def l99 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t100 := AffineClosure.positive t99 l99
def t101 := AffineClosure.negative t99 l99
def t102 := AffineClosure.negative t98 l98
def l102 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t103 := AffineClosure.positive t102 l102
def l103 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t104 := AffineClosure.positive t103 l103
def l104 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t105 := AffineClosure.positive t104 l104
def l105 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t106 := AffineClosure.positive t105 l105
def t107 := AffineClosure.negative t105 l105
def t108 := AffineClosure.negative t104 l104
def t109 := AffineClosure.negative t103 l103
def l109 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t110 := AffineClosure.positive t109 l109
def l110 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t111 := AffineClosure.positive t110 l110
def l111 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t112 := AffineClosure.positive t111 l111
def t113 := AffineClosure.negative t111 l111
def t114 := AffineClosure.negative t110 l110
def t115 := AffineClosure.negative t109 l109
def t116 := AffineClosure.negative t102 l102
def t117 := AffineClosure.negative t89 l89
def l117 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,1,-1,-1,1]
def t118 := AffineClosure.positive t117 l117
def t119 := AffineClosure.negative t117 l117
def l119 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t120 := AffineClosure.positive t119 l119
def t121 := AffineClosure.negative t119 l119
def t122 := AffineClosure.negative t88 l88
def t123 := AffineClosure.negative t45 l45
def l123 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t124 := AffineClosure.positive t123 l123
def l124 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t125 := AffineClosure.positive t124 l124
def l125 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t126 := AffineClosure.positive t125 l125
def t127 := AffineClosure.negative t125 l125
def t128 := AffineClosure.negative t124 l124
def t129 := AffineClosure.negative t123 l123
def l129 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t130 := AffineClosure.positive t129 l129
def l130 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t131 := AffineClosure.positive t130 l130
def l131 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t132 := AffineClosure.positive t131 l131
def l132 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,1]
def t133 := AffineClosure.positive t132 l132
def l133 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t134 := AffineClosure.positive t133 l133
def l134 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t135 := AffineClosure.positive t134 l134
def l135 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t136 := AffineClosure.positive t135 l135
def t137 := AffineClosure.negative t135 l135
def t138 := AffineClosure.negative t134 l134
def t139 := AffineClosure.negative t133 l133
def t140 := AffineClosure.negative t132 l132
def t141 := AffineClosure.negative t131 l131
def l141 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t142 := AffineClosure.positive t141 l141
def l142 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,-1,-1,1,1]
def t143 := AffineClosure.positive t142 l142
def t144 := AffineClosure.negative t142 l142
def t145 := AffineClosure.negative t141 l141
def l145 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,-1,1]
def t146 := AffineClosure.positive t145 l145
def t147 := AffineClosure.negative t145 l145
def t148 := AffineClosure.negative t130 l130
def l148 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t149 := AffineClosure.positive t148 l148
def t150 := AffineClosure.negative t148 l148
def t151 := AffineClosure.negative t129 l129
def l151 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t152 := AffineClosure.positive t151 l151
def l152 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,1]
def t153 := AffineClosure.positive t152 l152
def l153 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,1]
def t154 := AffineClosure.positive t153 l153
def l154 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t155 := AffineClosure.positive t154 l154
def t156 := AffineClosure.negative t154 l154
def t157 := AffineClosure.negative t153 l153
def t158 := AffineClosure.negative t152 l152
def l158 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t159 := AffineClosure.positive t158 l158
def t160 := AffineClosure.negative t158 l158
def t161 := AffineClosure.negative t151 l151
def l161 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t162 := AffineClosure.positive t161 l161
def l162 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t163 := AffineClosure.positive t162 l162
def l163 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t164 := AffineClosure.positive t163 l163
def t165 := AffineClosure.negative t163 l163
def t166 := AffineClosure.negative t162 l162
def l166 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,-1,-1,-1,1,1]
def t167 := AffineClosure.positive t166 l166
def t168 := AffineClosure.negative t166 l166
def l168 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t169 := AffineClosure.positive t168 l168
def t170 := AffineClosure.negative t168 l168
def t171 := AffineClosure.negative t161 l161
def l171 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t172 := AffineClosure.positive t171 l171
def t173 := AffineClosure.negative t171 l171
end W113Vega13.C12

namespace W113Vega13.C12.N51
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t51.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x6efb3086151c1ea7d396,0x1000100111200,[.raw 2 0x1fdf57f 15 0x1936012c0126322419090135020904]⟩,⟨2,0x1736ff262ce5b29225d8,0x1001000111002,[.raw 2 0x1f7f57f 19 0x13602032c032b022a022902261925321f7d0f]⟩,⟨2,0x30c1bcb9bc11160e38d6,0x1001000211001,[.raw 2 0x1f7fd7d 19 0x13602032c032b022a022902261925321e7d0f]⟩,⟨2,0x28384ddeb7eb0b5ff22c,0x1001000121001,[.raw 2 0x1f7f77d 30 0x136020b2c062b01290b2601fa240a1f3c1e321d0a183c0d01c807029317]⟩,⟨2,0x2707811e1183d03d3f96,0x1101001020011,[.raw 2 0x177dff5 11 0x12e02012b192701261907]⟩,⟨2,0x267533db53c884539b8e,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x70bea282e1d3007a0e4,0x1001000111200,[.raw 2 0x1f7f57f 24 0x1936012c01261907032c032b022a022902261925321f7d0f]⟩,⟨2,0x478405ea33a78007783c,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,0x404d7658ac3fb272da44,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x13202012d020b04]⟩,⟨2,0x2438fc3f59048b5151e,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x12ae16ab46be7fabc55a,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0xb5a57bc669d36906ed4,0x1010010000211,[.raw 2 0x1df7ff5 13 0x13102012c19280126320b1909]⟩,⟨2,0x2fb03a4a7727a3c0ea8,0x1000010121100,[.raw 2 0x1ff775f 26 0x13402012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x163626b23fc7a209212,0x110110121100,[.raw 2 0x35d775f 13 0x12b19270126320b1909013202]⟩,⟨2,0x339b82504e8fb315ad0,0x110111000112,[.raw 2 0x35d5fd7 19 0x32c032b022a022902261925321f7d0f013602]⟩,⟨2,0xcdec1758346c402af3e,0x110111200110,[.raw 2 0x35d5fd7 19 0x32c032b022a022902261925321e7d0f013602]⟩,⟨2,0xb5d0f678241f043dd64,0x1101111002,[.raw 2 0x3f5d57f 8 0x128020131020b04]⟩,⟨2,0x156941197197d9ba2dc,0x111011000211,[.raw 2 0x3575ff5 15 0x1350209041936012c012632241909]⟩,⟨2,0x5441c829ae4cd8228fc,0x2010010000111,[.raw 2 0x3df7fd5 8 0x131020130020b04]⟩,⟨2,0x7b122f7b8e124dde406,0x101101111200,[.raw 2 0x375d57f 13 0x12c19280126320b1909013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t51.length) := [(0x106a58fc1192113ed918,3,42),(0x7b39be3d2c6f4fb9ea6,3,43),(0x10fa8161a2058e8883c0,7,42),(0x1632c1d4c6121aee36ea,11,43),(0x2d599969d068d90ba0f8,13,14),(0x31649b27439ef83059c,13,18),(0x23bafe0ad526995f89b8,13,31),(0x1e0ab979c91741ca7a6,14,44),(0x3e7db86f2fdb1637a14,14,52),(0x33df9801f81879317f90,15,16),(0x9315ac9414635e506a8,15,31),(0x42314ce6603bcd7e530,15,38),(0x16544226e2bba526a1a30,15,54),(0x251fb6f24d7432c41ee0,16,16),(0x1a34157eac7209bbe720,16,31),(0x9e5ebe1e31c11b0831c,16,44),(0x3a99e87f929ed54ff522,16,51),(0x27040b2f796331bc3590,16,54),(0x63275c4daa3e524a528,17,44),(0xc95b7d1bde05d737a4,18,44),(0x41dd992c1d481a79d4c,20,23),(0x17d29cd76c7b22ce89e4,21,24),(0x25a65d60d2496f143682,22,49),(0x3f0c8ed756744d1b1cd6,22,50),(0x1853b5a5b8002c5013e6,22,52),(0x2e24894c8eccc72ab2,23,38),(0x1e966c0bf962220a017c,24,32),(0x3d310f57fff7cbefac2,24,38),(0xba9e2bd8d9b3f9a4512,24,43),(0x71f206198fe5b1f582,24,44),(0x9c9cb76ed695e4adf02e,24,45),(0x9a40fe17c92b07424e,24,49),(0x573a8000c74f15b77ee,25,37),(0x286b21d91cbff908421a,25,48),(0x74264dcf3a401e1586fa,26,48),(0x8adcf13d2a8cd9bcf6c,26,49),(0x789f5eb66ba9b843a9b8,26,50),(0x3decf1dd1581471d501a,26,54),(0x5253293a1da886190af0,27,48),(0x93a179ed2a3e626c784,28,37),(0x89846718fb04ae20e766,28,48),(0x12612b95449cc6f4d950,29,31),(0x248c7355484716821ecc,29,32),(0x68aea7f1413bd4bd8ec,29,42),(0xab5b8d27039eb24fc26,29,43),(0xebcb2bbc19806d3a484,30,30),(0x9c52c594bc4b6088c0,30,38),(0x492c4e1fb4aa575ab678,30,48),(0x1ee9e2fff85e4d3f4398,31,32),(0x7d98a49c22452f058078,31,39),(0x468c6d87b5ce299d9de,31,41),(0x4408981c10dc87c9d4a,33,38),(0x1d793ec3cfe31fccb198,36,43),(0x12af8cce6f258d63b46c,37,41),(0x22b944075fcafbfbaa1b,37,44),(0x88d46432e3053bfcfc,38,38),(0x2c3967e2ef6b9dda4f5,38,39),(0x1078e92bddbc60b13a8,38,41),(0xcc90c4fcbae8da93d3,38,43),(0x1c9e1d2a52c8faadc4,38,44),(0x7612c24d9725d94a522,38,48),(0x710c9cf6fb1d74ccf62,39,42),(0x35dfd872ddf69c164c8,40,41),(0x1ffba65759deac65c5a4,41,48),(0x163d5fa8c766ac44afda,41,54),(0x2c3f04a198dc3acd5706,42,51),(0x14f434881f3715a4562e,43,46),(0x1bd51d79d5bb0cff9a2c,43,49),(0xaec62dc4fdbada31f5b,44,46),(0x6278fb5173d38aecef1,44,48),(0xaa8bd59b6fa8e231469,44,50),(0x128da78435c652e88235e,45,51)]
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
theorem conclusion : AffineWireTree.Solves t51 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N51

namespace W113Vega13.C12.N53
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t53.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2f4dfdc09f9e3ed2b45a2,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x14a50b4fb66f7833fc8b0,0x1010010000112,[.raw 2 0x1df7fd7 8 0x131020128020b04]⟩,⟨2,0xd2b746ef82f26cea2674,0x2010010000111,[.raw 2 0x3df7fd5 8 0x131020130020b04]⟩,⟨2,0xbc7769e83b8a31627c26,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013502]⟩,⟨2,0x27a0899764584cbdcfa9e,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0xa4bd1897aa4a1fda45e6,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0xcd844e345d01208f6922,0x110210001110,[.raw 2 0x35f7f57 11 0x137021930012b012a1907]⟩,⟨2,0xe9095e82d083bae5172,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x13202012d020b04]⟩,⟨2,0x107d93c88fb3976e272f8,0x1001001010021,[.raw 2 0x1f7ddfd 29 0x132025f371933012c012b0129018c223a1e141c0a1a0a181e10028917]⟩,⟨2,0x3278dd8e96fe3831dc3a,0x101101111200,[.raw 2 0x375d57f 13 0x12c19280126320b1909013102]⟩,⟨2,0xd678ea326660d7e51cc,0x1001000110021,[.raw 2 0x1f7f5fd 12 0x13202220401370135013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t53.length) := [(0x48c19c563894a74130298,3,25),(0x75de06d9647b1b9b0fee,3,43),(0x3656480ca32e5cfd5f160,10,27),(0xbeb1eb05a77bd4974916,11,43),(0x12d87cf3d78bf2d001a2c,11,44),(0x110da2db9c0001414bfc0,13,23),(0x7c2baa9f0f8e3c5c6935c,13,40),(0x6d1decfa0b2c201adaa0,13,50),(0x469da0fe081ca0da2de4c,13,51),(0x1d2da49665cd09b825fc4,13,53),(0xb273666f95fecbaa6f2a,14,50),(0x36c67808b39da75778500,14,52),(0x30d0a06064935a8bb5e2a,14,55),(0x5ba8151b1aa60d9ef618,15,52),(0x47c50a45a96bda05996,16,44),(0x159d1fea4da26a037296a,16,52),(0x2159c885d3c2b4de455f4,17,52),(0x5bc4ae5042efb65320c28,17,55),(0xa116bfdf79afb0e19ee04,18,34),(0x77bdefd3892da4d3b12b0,18,48),(0x92499a4d73c2a114cf6c,20,22),(0x307d9d438040dd9a1f3b6,20,51),(0x78abd7697c8c7096158e,21,37),(0x2039a6065f41b3babf580,21,55),(0x10b6c1a52c66f3b9de4f4,22,25),(0x16a86825a906cd72ca440,22,39),(0xca9de9406ba86021a0e6,22,49),(0x19405bcf6ddf320cbcc18,22,55),(0x19b769b37eb97d652d74a,24,45),(0x75ff5b8c6a9ac9df1b876,24,48),(0x95446a0ea30c7e7560e5a,24,49),(0x24c6d4deed54466138cba,25,50),(0x14bf33a2cac9416226994,26,35),(0x27a3453f1f611f0916e16,26,50),(0x2da8890603d82d4140808,27,35),(0x1f8221c94d1af687083d2,27,37),(0x2270671b72fe055709c8a,27,49),(0x15a0d9bd019646bf88636,27,50),(0x2b608b3c8aa354ee77d2,28,40),(0x2c23c046fdf98ac2eb1e,29,38),(0x1851ab14e19f702939708,29,40),(0x296ffc67a24f972207e88,29,53),(0x2dd0070db3bc047c6074,30,31),(0x2c55f5b0388628f3effb2,30,40),(0x4b7420ad2e450f9e4f84,30,53),(0x2df10df814b70fb07de50,31,39),(0x1f87dc165421d1d67a050,31,55),(0xc849593ce0c7a53f4d0,32,43),(0x5338e0849150f872b3aea,32,51),(0xd42f398bf0c82b6e9c56,33,55),(0x1414f76f4678394f1ae74,35,38),(0x24d481203eccc8f03d4,35,41),(0x3cea4911f786e7903aca,35,42),(0xfe8d4b192eb08200eb8,35,43),(0x3e430e391f4b353873dc,35,44),(0x33c72b1a8e82ee61b245c,37,40),(0x11fd6d27ccdd91d4073,37,42),(0xd1cc44bc8107e8686d55,37,44),(0x3b59e3826cc744e77b6,38,38),(0x6d741ba33b3c67df6f1,38,43),(0x2db83faddd2ec070a55,38,44),(0x13a7b7664a181e4adb3dc,38,50),(0x674b77fa37b42cbbd824,38,51),(0x72c86a58f048ed473b21,38,52),(0x92b20913fc7e59f980a9,38,54),(0x144ce09d58918fc5a424,38,55),(0xad8ad1ccb5807e19984,40,41),(0x8435132ad226d4d8463,42,45),(0x3312aa55127840a72dc,42,49),(0x1a5acada5f8e93c670,43,43),(0x112ca02d5b2bbe7e918ce,43,46),(0x96fa9fe1fb77240b35ba,43,49),(0x5a9d4365299ea60212d,44,44),(0x1159e19da39a457589fb6,44,46),(0xbf447c9055b702c4e85a,44,49),(0xeda17651d2ee3a18dbe,44,52),(0xdfc418f67713906dd75,44,55),(0xa66e5afa2866f953abb8,45,51),(0x4491f3663bfb449fa9308,46,46),(0x4f4e8624e6c0b1c96fa1b,47,49)]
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
theorem conclusion : AffineWireTree.Solves t53 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N53

namespace W113Vega13.C12.N54
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t54.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x41c37,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x364b6,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,30289,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,21059,0x1001001020011,[.raw 2 0x1f7dff5 13 0x13202012b19270126320b1909]⟩,⟨2,0x23fe2,0x1010010000112,[.raw 2 0x1df7fd7 8 0x131020128020b04]⟩,⟨2,22502,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013502]⟩,⟨2,20799,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x1997c,0x1101001210001,[.raw 2 0x177ddfd 8 0x137020b04012702]⟩,⟨2,96864,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013702]⟩,⟨2,17672,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,37142,0x110110121100,[.raw 2 0x35d775f 13 0x12b19270126320b1909013202]⟩,⟨2,9663,0x1000010121100,[.raw 2 0x1ff775f 26 0x13402012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t54.length) := [(6848,0,0),(13502,0,1),(14344,0,2),(13801,0,3),(14069,0,4),(13431,0,5),(13518,0,6),(13606,0,7),(13463,0,8),(13383,0,9),(14173,0,10),(14158,0,11),(13607,0,12),(7655,1,1),(14703,1,2),(13601,1,3),(13185,1,4),(13088,1,5),(13752,1,6),(13347,1,7),(13423,1,8),(13437,1,9),(13303,1,10),(13812,1,11),(13736,1,12),(6809,2,2),(13660,2,3),(13069,2,4),(13625,2,5),(13730,2,6),(13990,2,7),(13788,2,8),(13789,2,9),(13817,2,10),(13020,2,11),(13592,2,12),(6912,3,3),(13832,3,4),(13800,3,5),(13794,3,6),(0x24c0e3,3,7),(13825,3,8),(13793,3,9),(13856,3,10),(0x2e8263,3,11),(13791,3,12),(0x126d6f,3,24),(0xb0251,3,28),(0x36650,3,30),(0x5c9f9,3,31),(0xf1211,3,34),(0xac71b,3,36),(0x13669b,3,37),(0x197ab3,3,39),(6822,4,4),(14399,4,5),(13803,4,6),(14183,4,7),(14194,4,8),(14196,4,9),(14283,4,10),(13145,4,11),(13625,4,12),(6978,5,5),(13873,5,6),(13593,5,7),(13751,5,8),(13819,5,9),(13416,5,10),(14431,5,11),(14054,5,12),(6951,6,6),(13744,6,7),(13871,6,8),(13897,6,9),(13595,6,10),(13880,6,11),(13929,6,12),(6862,7,7),(13639,7,8),(13564,7,9),(13713,7,10),(14278,7,11),(13937,7,12),(0x369c7,7,14),(76242,7,38),(0x3549b9,7,55),(6846,8,8),(13746,8,9),(13481,8,10),(14295,8,11),(14024,8,12),(6886,9,9),(13411,9,10),(14295,9,11),(14029,9,12),(0x239856,9,50),(7008,10,10),(14171,10,11),(13694,10,12),(0x264a3,10,24),(0x2f1631,10,51),(6355,11,11),(13573,11,12),(0x28afa,11,43),(0x2767b,11,44),(6921,12,12),(0x24a09,13,31),(0x72f2e,13,40),(0x20336,13,51),(33318,14,29),(0x60d1d,14,52),(14605,16,44),(0x19781,18,29),(82032,20,49),(0x22294,20,50),(0x2e387,20,51),(0x3757e,24,34),(77793,24,35),(1510,24,44),(0x57c2f,24,45),(11044,24,47),(0x8abc0,24,48),(0x112ac4,24,49),(0x21034,24,55),(32988,25,51),(18556,27,29),(60039,29,31),(0x282d8,29,37),(31763,29,38),(75639,29,40),(7601,29,50),(26489,29,55),(0x4e143,30,51),(0x5438a,31,35),(0x303fb,32,54),(0x278c2,35,50),(0x15d5d1,36,49),(0x4e894,37,39),(0x309a0,37,40),(82,37,43),(33171,37,44),(1323,38,43),(1326,38,44),(41291,38,51),(56283,38,52),(14320,38,54),(0x8b06a,39,50),(0x18a89,39,51),(0x7ff61,40,49),(0x190f8,43,46),(24503,44,46),(44175,44,49),(22963,44,51),(7834,44,54),(0x602d2,49,49),(0xd7417,49,51),(0x1322cc,50,50),(0xa9496,50,51),(0x106487,50,52),(0x56729,51,52),(0xce2da,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(41014,![2,1,0,0,-1,0,-4,-3,3,0,-1,1,3]),(75769,![1,1,-2,0,-3,2,0,2,2,2,1,-4,-1]),(286,![13,12,-19,0,-28,19,1,17,16,16,14,-40,-9]),(18644,![4,-3,-2,0,2,0,-2,0,-1,-1,2,0,-1]),(805,![40,-28,-16,0,20,-4,-15,1,-9,-12,22,-2,-14]),(1837,![15,38,28,0,-18,-40,-6,4,-13,-21,22,-5,-12])]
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
theorem conclusion : AffineWireTree.Solves t54 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N54

namespace W113Vega13.C12.N55
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t55.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4a08f8ef4c5b99acc642,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13502032c032b022a022902261925321f7d0f]⟩,⟨2,0x14f513ddbb36cbad19ce2,0x2001100111000,[.raw 2 0x3f5f57f 23 0x1350205340a310a2e05250a240a230220041f040e1413]⟩,⟨2,0x4dff79a4fb2cafa434dae,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13502492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115]⟩,⟨2,0x2cf8388e6a089abfa8698,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x9f3ee059c00da5133da6,0x1010010000112,[.raw 2 0x1df7fd7 8 0x131020128020b04]⟩,⟨2,0x32453c797533d916df7b2,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x232aafb3a058358ba43b6,0x2010010000111,[.raw 2 0x3df7fd5 8 0x131020130020b04]⟩,⟨2,0x76cabd2b6099c7907324,0x1010010000211,[.raw 2 0x1df7ff5 13 0x13102012c19280126320b1909]⟩,⟨2,0xe78e488a8edb3795a138,0x1001001010021,[.raw 2 0x1f7ddfd 24 0x1320246354b33032b3e1e021d021c021a0218221001a013]⟩,⟨2,0xdb8682a0a7a4a2a884ae,0x1001011020011,[.raw 2 0x1f75ff5 24 0x13202070464356433012c042b50200a1c28100a0f01e111]⟩,⟨2,0x32f672ed4935886690be,0x110110121100,[.raw 2 0x35d775f 26 0x46354b33062b03263e1e021d021c021a0218220f01a015013202]⟩,⟨2,0x242cf80b5645efb5f45e8,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0xb58d801ed717f6b7d104,0x110100121100,[.raw 2 0x35df75f 24 0x64356433012c042b50200a1c28100a0f01e1110132020704]⟩,⟨2,0x1abac199472f88dbf3e2a,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x13202012d020b04]⟩,⟨2,0x313a36bb880168dea388,0x1000010121100,[.raw 2 0x1ff775f 26 0x13402012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t55.length) := [(0x89b0b1679569137ebbf4c,3,22),(0x21aa169f8b14a2c1f4c4c,3,26),(0x733d2c37e4e1f92ad80,3,41),(0x11e2b600cff5bc539cb8c,3,43),(0xaad4769184ee7da98a80,11,43),(0x1d9c85fc9ec11148af140,11,44),(0x6293e477b5151ade1f728,13,14),(0x4b86a667397f691ad7138,13,40),(0x563c6bbc312a441aa748,13,43),(0x266451e0bcb5ae1def484,13,51),(0x26fbc21e00490b8258aa,14,43),(0x9b1cf634a7581784ccdc,14,44),(0xe7d78a862df6769a9820,16,16),(0xc6d041ca339f69f97d8,16,31),(0x723929b15ac3cab73760,16,32),(0x1355f9911a2dfcecff08,16,43),(0x1647e899d5407b4c124e,16,44),(0x1ab3e70a1c2800930cd54,16,52),(0x41d8e4ba97ade634af89c,17,35),(0x359fc994c7de383ab5648,18,30),(0x82aa49f23227b37ff71c,18,43),(0x62e0da7f8810c40d53e96,18,52),(0x9135f07a0d71be7da3ce,18,53),(0x245b37b855415765f858,20,32),(0x244be2cdd04dfcbc324ae,20,45),(0x300103fe160406d13893a,20,52),(0x4c4ab59cd8802b6e41010,21,39),(0x56065ce18f41e00c8af36,21,51),(0x5a7f313778a8f79cd14,22,22),(0x3b31d044b6b3c7ecf37f0,22,31),(0xfa6525edd0cbd053be8,22,39),(0x155340dbc135cd4fb8522,22,49),(0xf42b11429b660601b460,22,52),(0x419d2b8c391ccd3a48e38,23,30),(0xa320834a432b9a9578d4,24,32),(0x4c00f1dfc19c01c2b3066,24,49),(0x2eddfbcb338b6f9b31bda,24,50),(0xb772773afc0109d0269b8,25,50),(0x61d490e4bc2bad888e3e0,26,35),(0x4a1c0a2e1994e606804a6,26,52),(0x3fbe7c841a9bb6552858,28,32),(0x30e5175239b33ec06ae94,29,32),(0x38a283ee2ea44d5d96ae4,30,31),(0x1ff8450c5eec447d5912,30,42),(0x40f33b14b4ac6f63095e4,31,32),(0x1675a0cdccf709e6fdbac,31,39),(0x4d8bd53b511daa4040d6,31,41),(0x483fdc254e7f1e403d62,31,43),(0x9557c2bd682ff2a14eea,31,49),(0x229cc82bf5787ce09442,32,43),(0x478948b1cfcf1c11b120,32,44),(0x668defd34a8864a6efc96,32,51),(0x2819017641632689d11c0,33,52),(0x20c81d5a774b4e803a696,35,38),(0x6b395b6f4037b86deb66,35,41),(0x11fb5a17cd3aaba660648,35,42),(0x3f4497cbef8474fbc91a,37,44),(0xec92ba852b48971db56,38,38),(0xdeef662f30e3d46c90e,38,43),(0x69424a3aeb95c2e4813,38,44),(0xa0e926ac7211d6225427,38,50),(0x71afe8d10cbc06161098,38,51),(0x5dd43dc3387628b07886,38,52),(0x27016b019174ff9836e1,39,42),(0x64255d42de089a0bb2632,39,45),(0x16a646ff52e15ea2b6f3e,40,41),(0x117f94dfe18448cb2eb33,41,51),(0x73a8f3c26992dbb89ebc,41,52),(0x7d2493a0dc77c4ca322d,42,51),(0x2b06ad849437729e169f,42,52),(0x170f38b8ebba42b217a0e,42,53),(0x1dbb113681e900c98bc4,43,46),(0x10a2c3556f729618fb84a,43,49),(0x1090544e6f7351bd24dee,43,53),(0x3660e37a56a1e8a3a9b,44,44),(0x1d718b0f21ee8a98c259,44,46),(0x9d51f3b5b05847c40381a,49,51)]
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
theorem conclusion : AffineWireTree.Solves t55 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N55

namespace W113Vega13.C12.N58
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t58.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1db4565d56d1b35691c6e,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x20f117836eb9d9f7008ba,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x2cd51e3e63af1a57e546,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x11bdae98d8f504d796864,0x1010010000112,[.raw 2 0x1df7fd7 8 0x131020128020b04]⟩,⟨2,0x5f1fe6955ab2659dc48a,0x2001101111000,[.raw 2 0x3f5d57f 8 0x130020131020b04]⟩,⟨2,0x94cc0a9e6521cf58df3a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013502]⟩,⟨2,0x1aff328d92d16d7f0ea8,0x110110101120,[.raw 2 0x35d775f 8 0x127020b04013202]⟩,⟨2,0x6a3ef3b383b6e30a4164,0x2010010000111,[.raw 2 0x3df7fd5 8 0x131020130020b04]⟩,⟨2,0xa2a144a6c215b0a43cee,0x1001001020011,[.raw 2 0x1f7dff5 13 0x13202012b19270126320b1909]⟩,⟨2,0x752a72e845b61d70e05e,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t58.length) := [(0xdc571d5ff51cb819eb70,3,16),(0x17e94a06c443f51fea538,3,19),(0x1c9d562846982290b3d48,3,26),(0x404febb607d36ed91b44,3,30),(0xcab2400efd4203821568,3,33),(0x336096112e723e8680c,3,41),(0x753399a1a06a9f8277cc,3,43),(0x9b3c4d3848f54988098e,3,44),(0x2058f25c029934d7b21a,11,44),(0x6d22d60697e5a00260dd8,13,40),(0xf7907579c496cdd994,13,43),(0x24c2ceefb0d762954f954,13,51),(0x6a89859000e175f7db34,14,29),(0xf721af9e41d8bebe1ac8,14,32),(0x366544d7c64f91d68d1fe,14,39),(0x779791487b71d55c87778,14,54),(0x14b880eaac12e72f03634,16,18),(0xf52493cf55b383282800,16,24),(0x12b72194f824394b0b2e,16,44),(0x28333a2396083ecb06368,17,35),(0x991708362d750ad90648,18,32),(0x1a7df37c47f62f4e15144,18,48),(0x52c834939bff4ba1a0210,18,54),(0x85602455c0ad389451e6,21,52),(0x28ce788243fd1f9108848,21,54),(0x61fee607342e7b1a3188,22,35),(0x56ce96a799185560b156,22,39),(0x1d2ad5558f16acfdc3da8,22,45),(0x3766fac479846de57f2c,22,52),(0xf4bd924e92d0ae5f18a6,22,54),(0x885b28b714742d5327fc,23,35),(0x363348fe3323afe4d5d72,23,39),(0x1ab5b7dede19e5263a592,23,48),(0x1fa70cf4b61040dfa1dc,23,52),(0xfd3867a5b08206fd0ee,23,54),(0x461a9c9abfe455b565b2a,24,45),(0x9bc86f1574106ef5d972,24,48),(0x30998818d94b77802ee96,24,50),(0x304402fce3dda9b13120,25,50),(0x1e4904caba52130700390,26,35),(0x1e4a943e1f3be7ff9a9fc,27,35),(0x5ae1304954a07ae945f6,27,52),(0x2ae8bf292aa996acce924,28,35),(0xfd3867a5b08206fd0ee,28,52),(0x859349e1c997a6aa95a0,29,51),(0x6c60ea35062a2e2337f0,30,31),(0x161a5382e1111a94fd4ec,30,40),(0xf45223904db4940eff9c,30,50),(0x36d0b1a01860a5fe09896,30,52),(0x13486b3e343a60e1eaa82,30,53),(0x10bd33f2408d3149be0c8,31,49),(0x8b753af1d5fbbfd64a3e,31,50),(0x3eeaec926594a308ae882,32,51),(0x3a0cdb022883166b7b24,32,53),(0x83bafb2c3cea196018e,35,38),(0x153313040066def4dcd4,35,42),(0xc953a7a934d985844c1e,36,43),(0x1714bec21c23c463d77df,37,40),(0x9d57db1249187563a83,37,43),(0x7e185fdcaa44fbece948,37,44),(0xf9b9bff085ac54f4da27,37,51),(0x8414a278ef460658fc9,38,38),(0x7a6258b1ba3538ca452,38,43),(0x70630e68b33aa15e766,38,44),(0x78b52cbc3c978f3bde7a,38,50),(0x273d23142f969a3629e,38,51),(0x3333c2a583a24853b59b,38,52),(0xcca76cb7d5034dffc4f4,38,53),(0x5c7de380e07f67992e9b,38,54),(0x81aeea40bd52abeafb41c,40,52),(0xc7f5efb1aa510119e13,42,45),(0x158bfec972a09b1fc40,43,43),(0xbbd2a83e32757e115882,43,46),(0x344921688e06a9ba7152,43,54),(0x4fb0245c6f56a340985,44,44),(0xb6cedad959e97af5c28b,44,46),(0xac14e1f9cec2de8a61d9,44,49),(0xf9aa7005f1454d8665ed,45,45),(0xff1aa24880edb4ac27e5,49,49),(0xc6c67b7f7f67e65eb7138,49,51),(0x8cd04bbe7f6b4c4fa02e7,50,54),(0x1370c6c127b4149b80beb,53,53)]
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
theorem conclusion : AffineWireTree.Solves t58 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N58

namespace W113Vega13.C12.N61
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t61.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x11fbcb7eb29660d2edc,0x2011011000011,[.raw 2 0x3d75ff5 13 0x137021938012c012632241909]⟩,⟨2,0x6c28513ad6bc204d354,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x4fcf1c21efca7dfcaa0,0x1001002010011,[.raw 2 0x1f7fdf5 8 0x132020136020704]⟩,⟨2,0xcf27d87b3583ee00bc,0x1001001020011,[.raw 2 0x1f7dff5 13 0x13202012b19270126320b1909]⟩,⟨2,0x181e64b8247ad6e1730,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x13202012d020b04]⟩,⟨2,0x11fbcb7eb29660d2edc,0x110110101120,[.raw 2 0x35d775f 8 0x127020b04013202]⟩,⟨2,0x4610ce64f1b4ffa2708,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x4dd0939fc2aa240ca48,0x1001100111200,[.raw 2 0x1f5f57f 25 0x323832343230322d042c032b022614180a140a117d15013502]⟩,⟨2,0x2f3feb7936caa88fe30,0x1010010000112,[.raw 2 0x1df7fd7 8 0x131020128020b04]⟩,⟨2,0x297ba6c7fa0e42a612c,0x2100100111100,[.raw 2 0x37df55f 13 0x1938012c012632241909013702]⟩,⟨2,0x54472c054327b2cc44,0x110102101100,[.raw 2 0x35df75f 8 0x136020132020704]⟩,⟨2,0xd7aec5775d6f8b1074,0x2101000111001,[.raw 2 0x377f57d 13 0x138021937012c012632241909]⟩,⟨2,0xce5c7ba88f6eaf15ac,0x2010111000110,[.raw 2 0x3dd5fd7 13 0x1937012c012632241909013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t61.length) := [(0x8e582a26afae5199598,3,18),(0x38ace14e75d6830908,3,26),(0x9250d3d33b6e1fc7f8,3,33),(0xcf36f49c0f403f933c,3,41),(0xc131bc89f21142ab98,7,42),(0x957c6c4f83c0218e764,13,40),(0x6ed12e0d204d633a10,13,43),(0x9cd406a916152c41d5c,13,55),(0x10dd29893d8a5d73f08,15,24),(0x384fc8fac7e456ba920,16,31),(0x94df996944ed85fa94,16,51),(0xd8e8c76eba33922ce98,16,56),(0x749a7469e43593a826,18,43),(0x5d16942e6411fcee5f4,19,56),(0x75f29a4ccdb579285e0,20,24),(0x23c2af4af45bc0629e4,20,55),(0x4b15e719c7c0177ff20,20,56),(0x1326ce0be0fdca53540,21,55),(0x6554db4df4a0fbe438,22,39),(0x1470e02993173e4418a4,22,55),(0xbbfdfcfb6ec43b5f868,23,39),(0x2916c633a2748cf56b8,24,32),(0x5d750d3b6e021e1348,24,38),(0xbc068dc7f6c2bcbb38,24,41),(0x4eb363d1d45b748d28,24,43),(0xad07d584b1f31c72f8,24,44),(0xc30285379c906f51058,24,49),(0x2c514a3181e8273f798,24,50),(0xc9c88fe8bb77a16e458,24,56),(0x72c994eb77f5d3734a8,25,40),(0x2fb4adc539d7358a424,25,54),(0x4ae9e7a3f59ea069100,25,55),(0x32fa7ef48549649c990,26,56),(0xe996e5a99e6e9ed8c,28,48),(0x26a843efb17d1a18ce0,29,40),(0x2a2b2c5babec84c6378,29,48),(0x966d9d464ffa95efcf0,29,54),(0x3cafe3e14c9712afa8,30,31),(0x1997d929e79d9eea1c8,30,40),(0xb9af453fb49325599ec,30,54),(0x1812a8ba779041264e0,31,31),(0x774a61905e35186791c,31,39),(0x5d614b565af3d70826,31,43),(0x1131be7fd8a921373704,32,51),(0x2eac3e22035f70c5964,33,56),(0x46006fbb7941f4ff070,36,43),(0x3da162be9bf284204f0,36,44),(0xad0dbc49ee20afdde3,37,43),(0xc8fb0be68756fe538c,37,44),(0x5b72753cc57850922,38,38),(0x213e0d8413e784dac6,38,43),(0x1d0c57657c6df0fa40e,38,50),(0x6c6c13214ea0828bc8,38,51),(0xa263ac2777fa077c8,38,55),(0x20437f7c2b80c7c3500,39,40),(0x11f3de51cc17a1f449c,39,42),(0x28c236fd3515279298d0,39,54),(0x134ce6b3ef297d8256a,41,52),(0xbeb0980b9cb397280a,41,55),(0x257a02d0c4b08d41c6,41,56),(0x2914e1e61f996f488,42,44),(0xca5824a25232d5868,42,51),(0x1262e915ced902a00,43,43),(0x936554ec6b3a8628b7,43,46),(0x92863fbc99f1f1b706,43,49),(0xb47cf19737ba7f1faa,43,52),(0x1a2d1d194701ce6738d,43,55),(0x2e2d27427e01d477097,43,56),(0xdcca589b6cd5c6c60,44,44),(0x165c9b615aa1cbc8eb0,44,46),(0x27c5b097669476dbf28,44,49),(0x739a9f9e8585af10a2,44,51),(0x7e0e7c0c4098ef4168,44,52),(0x24b0354a1d0d1516b28,44,55),(0x23e779898deb7293cf2,44,56),(0x82ade6636203c2caba0,45,51),(0x121b0297d407224029b8,48,48),(0x2d0fc3ca20eb300d1e,48,56),(0x394c2c8499101e7bde2,49,49)]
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
theorem conclusion : AffineWireTree.Solves t61 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N61

namespace W113Vega13.C12.N63
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t63.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2a1523d8bf8934532862,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x1069f3fa984490d68b40,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,0x1a9e9c2dea7a9d85a504,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0xa5c3d5acf464edac566,0x2110110101100,[.raw 2 0x35d775f 8 0x12d020b04013202]⟩,⟨2,0x7ae9f4c14f88d43bb2e,0x1101001011021,[.raw 2 0x177dd7d 10 0x139020c040138022204]⟩,⟨2,0x8273f465bc9cec048a8,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x180e8d04c90f80fbc4c4,0x1010010000112,[.raw 2 0x1df7fd7 8 0x131020128020b04]⟩,⟨2,0xd714bc85776c94b79d4,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013502]⟩,⟨2,0xe20427297bd28909ba0,0x1011011000021,[.raw 2 0x1d75ffd 15 0x137021939012c012632243222190b]⟩,⟨2,0x12c5cb7a4073eedd052,0x2110010000111,[.raw 2 0x35f7fd5 8 0x131020b04013002]⟩,⟨2,0x3f88a5a9e651b487344,0x100100111120,[.raw 2 0x37df55f 15 0x1939012c012632243222190b013702]⟩,⟨2,0xa34c32d0da4c46ff360,0x110001001211,[.raw 2 0x35fdf75 23 0x1390136013106032c032b022a02290226192532187d0f]⟩,⟨2,0x289886824f8353489a,0x110111000120,[.raw 2 0x35d5fdf 14 0x138020b04013901310130022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t63.length) := [(0x2d94c8688e711675270,3,31),(0x3697ab1854a4916b4b0,7,28),(0x1a6192aae7a9bc1e7b14,11,44),(0xe510b8523c7fc12cad2,13,40),(0x4b24332914a0b8cea70,13,43),(0xa2018de22b79b9f18c,13,44),(0x2a428a4ae78a84d4f6b0,13,51),(0x222564b866fa503a398,14,43),(0xd356c5f5caa72947fdc,14,56),(0x13d01f96322cba34b518,14,57),(0x20f1777153b5e3802a4,15,43),(0x31daac6f880f061e4f18,16,18),(0x29a5143a9f4ed0d65174,16,24),(0x32f4941a7f6f94ac7df4,16,45),(0x20b877e4ce5b9d53137e,16,51),(0x6540f8ad5b2c1436f78,17,24),(0x959a23276998793f34,18,24),(0x107bc37462ca327d2288,18,34),(0xa3d3f61725cee1e1e,18,41),(0x3eb8460d473a78b7432,18,43),(0x10f9bb2cefe1b8ef4602,18,57),(0x12d9e4de1508fea8ec44,22,24),(0x87763d5868cb2f495ba,22,45),(0x9f55c9e61aecd423d6c,23,29),(0x98e201dadbdd8aaa2a08,23,34),(0x2ee30e9102002455e0c4,23,55),(0x1e2c273f534bdf751834,24,34),(0x1b5ea3884fbc6e5dfdc,24,35),(0x5a22882429a48196942,24,38),(0x1810718d3cb2ffbda72a,24,49),(0xbe73a27ec11a01f82728,24,50),(0x3bdf77130a1edff6746e,25,50),(0x1f4ce66e2c32feece8de,25,55),(0x3a4b95a5c2be1297e6f0,25,57),(0x2076e5985a39866740ec,27,55),(0x1f9541cf93be790571ca,28,57),(0x519a4ade4c2dffddc0,29,43),(0x7b346bf8d2666d23eaa,29,53),(0x1a9a24e4b6da25b0f3e6,29,54),(0x1b59a439e62df3c3a7b2,30,51),(0x4c07cef6c61714afafe,30,52),(0x222bbf4a3bc1847d0b26,30,54),(0x51310d049f06a69134,31,31),(0x2711dc0f43966a154e70,31,39),(0x87d215bc6a7e5df56a,31,43),(0xfe855059663d3402502,31,57),(0x31736e3646a1d2c85772,32,51),(0x448bb2b2f94ac9188f9c,32,57),(0xd340806dae6804a5e7a,33,51),(0x14b7d4c3cae70c18cdba,33,57),(0x2414787442ff348b3954,34,42),(0x462c411db7bd976eef0,34,44),(0x2b469c751a548b07990,35,38),(0x8e168fe610a8fec0e4,35,44),(0xafab4f0983c68794d7e,36,43),(0x9b2dc61fad46356956e,37,38),(0xf3b989d8a4ae7ef8a2,37,43),(0xd0aefc53e523db4289,38,43),(0x6949274d390d28ce14,38,44),(0x3b2fadfd196179dda0e,38,51),(0x6151c868ca5ba7c7e4b,38,53),(0x212cf09b7d098b4867a,38,54),(0x432399c636e5baecb1f,38,56),(0x495f99ca0926629e3ec,38,57),(0x9ecd0e6244bad6a16f,40,41),(0x63c949d35986ccf6b7f,41,54),(0x529fa2ff93045d87b6b,41,57),(0x3a1f3ff6cb347e605f,42,43),(0x102c8dcaedb58c8af75e,42,56),(0x716f7b1a8e13e66fa0f,42,57),(0x1b46681283f1dde0b1,43,43),(0x3432d141fc618ccd023,43,46),(0x9041262e598ba13d7a5,44,46),(0x10584e8d6ed55a93476f,44,49),(0x264fc96953468aa9e6de,45,45),(0x5f5c3b32e82b0004997,45,51),(0x9ce570c350d1f396c3e7,49,51),(0x5badb1b15c93b7bec7dd,51,55),(0x6da471969ff684d381ed,54,56)]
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
theorem conclusion : AffineWireTree.Solves t63 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N63

namespace W113Vega13.C12.N65
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t65.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x29ea2,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x6df6c,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,64469,0x2110110101100,[.raw 2 0x35d775f 8 0x12d020b04013202]⟩,⟨2,54370,0x110110101120,[.raw 2 0x35d775f 8 0x127020b04013202]⟩,⟨2,28150,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,0x25bf8,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,76301,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t65.length) := [(3041,0,0),(7229,0,1),(8462,0,2),(6666,0,3),(7583,0,4),(6972,0,5),(8422,0,6),(7885,0,7),(7350,0,8),(7753,0,9),(7826,0,10),(8089,0,11),(7652,0,12),(3413,1,1),(8430,1,2),(6398,1,3),(9316,1,4),(7211,1,5),(7588,1,6),(6285,1,7),(6707,1,8),(7482,1,9),(6659,1,10),(7986,1,11),(7198,1,12),(3290,2,2),(8290,2,3),(7073,2,4),(8510,2,5),(6861,2,6),(6757,2,7),(8157,2,8),(7431,2,9),(6755,2,10),(6514,2,11),(7083,2,12),(3015,3,3),(8854,3,4),(6391,3,5),(8670,3,6),(7787,3,7),(7062,3,8),(7552,3,9),(7717,3,10),(0x3b433e,3,11),(7421,3,12),(0x50f03,3,24),(0xb79e6,3,31),(42370,3,43),(0xa9e54,3,49),(0x1ce597,3,51),(0x82774,3,53),(0x149b74,3,57),(2432,4,4),(8203,4,5),(7070,4,6),(8296,4,7),(8430,4,8),(7570,4,9),(8135,4,10),(7070,4,11),(7493,4,12),(3155,5,5),(8149,5,6),(7949,5,7),(6909,5,8),(7329,5,9),(7806,5,10),(7701,5,11),(7562,5,12),(3290,6,6),(7457,6,7),(7506,6,8),(7520,6,9),(7629,6,10),(7722,6,11),(7857,6,12),(3612,7,7),(7481,7,8),(7788,7,9),(7506,7,10),(8147,7,11),(7791,7,12),(0x18dd7,7,43),(3290,8,8),(7458,8,9),(7616,8,10),(8305,8,11),(8053,8,12),(3718,9,9),(7657,9,10),(7378,9,11),(7663,9,12),(3695,10,10),(7427,10,11),(7937,10,12),(3087,11,11),(7562,11,12),(0x4259b,11,43),(0x928f9,11,44),(3411,12,12),(22304,13,23),(0x1ad6f,13,24),(0x1d0df,13,31),(0x8117b,13,40),(6819,13,43),(0x9ae6d,13,51),(0x4b65b,13,53),(0x4c3fb,13,54),(7746,14,56),(1532,15,43),(0x41a22,15,51),(0x23884,16,24),(0x74ade,16,40),(16218,16,51),(0x89e2c,16,54),(0xa0362,18,34),(16821,18,39),(0x28f74,18,56),(3858,18,58),(3069,23,29),(0x9bf57,23,34),(0x5568a,23,56),(21581,24,24),(0x35caa,24,34),(0x82beb,24,35),(8352,24,38),(0x6e5b6,24,39),(0xb0cf5,24,45),(0x74a4d,24,49),(0x11bcb9,24,50),(0x3acea,24,55),(0x1cd3f,29,53),(0x39cab,29,54),(0x46b39,31,34),(23922,31,39),(0x17f330,34,54),(0x3417be,34,55),(60541,35,44),(0x1baca,35,50),(28888,35,51),(0x12c7c8,35,55),(0xa6c0c,35,58),(6774,37,44),(38414,37,58),(1057,38,43),(42,38,44),(29465,38,51),(0x9ddc7,39,51),(295,43,43),(12387,43,49),(18559,43,52),(4828,43,58),(688,44,44),(89012,44,49),(21882,44,51),(56816,44,57),(0x184610,48,58),(0x2d5ca,49,49),(0xb882f,49,55),(0xca1be,50,50),(0x97b02,50,55),(0xd324e,50,58),(0xa54c8,51,56),(0x108d30,54,56),(0x13c601,54,58),(0x14f58d,55,56),(0xc9eb5,55,58),(0x23297,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1033,![28,32,-31,39,-40,27,-23,3,23,-2,-1,-24,-3]),(11,![12,5,22,20,-5,2,-40,-14,-35,-5,2,34,21]),(2589,![3,4,-4,2,15,-8,0,4,-11,-9,-20,-31,40]),(41780,![4,-2,-1,-3,1,0,-2,3,-2,0,2,-2,-1]),(2781,![7,-40,-33,14,25,28,0,-18,7,13,-9,14,9])]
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
theorem conclusion : AffineWireTree.Solves t65 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N65

namespace W113Vega13.C12.N66
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t66.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x214e2,0x2110110101100,[.raw 2 0x35d775f 8 0x12d020b04013202]⟩,⟨2,0x31a4d,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x22c7e,0x1010010000112,[.raw 2 0x1df7fd7 8 0x131020128020b04]⟩,⟨2,99093,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x33a13,0x1001100111200,[.raw 2 0x1f5f57f 25 0x643a642e042c012b281c50180a140a1101c80301e113013502]⟩,⟨2,67410,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,3172,0x1001002010011,[.raw 2 0x1f7fdf5 8 0x132020136020704]⟩,⟨2,0x19048,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x13202012d020b04]⟩,⟨2,34157,0x110011000211,[.raw 2 0x35f5ff5 25 0x13502643a642e042c012b281c50180a140a1101c80301e113]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t66.length) := [(18099,0,0),(37365,0,1),(36978,0,2),(37590,0,3),(35854,0,4),(37904,0,5),(38574,0,6),(37570,0,7),(38055,0,8),(36875,0,9),(37362,0,10),(37826,0,11),(36854,0,12),(19300,1,1),(38012,1,2),(36858,1,3),(36385,1,4),(37321,1,5),(36523,1,6),(37549,1,7),(36494,1,8),(36394,1,9),(36333,1,10),(36891,1,11),(37413,1,12),(19052,2,2),(36919,2,3),(36983,2,4),(37053,2,5),(36048,2,6),(37169,2,7),(36105,2,8),(37784,2,9),(36833,2,10),(36782,2,11),(37500,2,12),(18562,3,3),(37676,3,4),(37111,3,5),(37043,3,6),(37064,3,7),(37094,3,8),(37087,3,9),(37050,3,10),(0x1d9c8,3,11),(37107,3,12),(0x4bd96,3,15),(0x17df2a,3,16),(0x6fc49,3,18),(0x12bd10,3,23),(0xb84e9,3,24),(67917,3,25),(15265,3,30),(15844,3,41),(43473,3,43),(0x3688e,3,46),(0x41ec9,3,51),(0x2c2930,3,53),(18145,4,4),(37180,4,5),(37962,4,6),(36765,4,7),(38534,4,8),(37763,4,9),(38738,4,10),(38002,4,11),(36655,4,12),(18729,5,5),(36882,5,6),(37529,5,7),(37270,5,8),(36095,5,9),(36442,5,10),(37056,5,11),(37399,5,12),(18656,6,6),(37282,6,7),(37691,6,8),(36295,6,9),(37016,6,10),(36528,6,11),(37204,6,12),(18523,7,7),(37525,7,8),(36126,7,9),(36894,7,10),(37626,7,11),(36604,7,12),(21220,7,49),(0x69383,7,51),(0x1a097,7,54),(0x1fef2f,7,55),(0x3a5ef1,7,58),(18300,8,8),(37439,8,9),(36413,8,10),(36553,8,11),(37411,8,12),(18522,9,9),(38225,9,10),(37955,9,11),(37112,9,12),(18609,10,10),(36648,10,11),(37566,10,12),(17914,11,11),(37884,11,12),(0x32b53,11,43),(31738,11,44),(18152,12,12),(40397,13,18),(0x2a680,13,24),(0x6ea9c,13,40),(33767,13,51),(99978,13,54),(0x340a5,15,51),(0xb25b4,16,51),(0x240b9,16,54),(60068,16,58),(73764,18,29),(0x75596,18,34),(48201,18,35),(0x78e0e,18,39),(13876,18,43),(7621,18,44),(48168,23,35),(0x3924d,23,39),(6787,23,43),(0x3aec4,23,56),(4133,24,29),(0x199a06,24,34),(0x53d43,24,35),(28542,24,38),(12737,24,44),(0xdc38e,24,50),(0x20eb4,24,58),(0x6a38a,31,35),(1769,31,43),(0x42816,31,56),(0x72a60,34,40),(0x183ed3,34,54),(0xae129,34,58),(0x138f1a,35,46),(0x179316,35,49),(0xafdbb,35,50),(0x6c6b1,35,51),(0xe0c26,35,52),(0x13536e,35,55),(0x456a9,36,51),(13661,37,43),(2299,38,43),(314,38,44),(435,38,50),(12698,40,43),(1133,43,43),(26990,43,51),(1688,43,52),(50717,43,55),(84837,44,49),(10063,44,55),(14956,44,58),(68992,49,49),(0xe0a4c,50,50),(0xcccbc,51,55),(0xcc22e,51,56),(0x8f567,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(46284,![2,3,-1,0,-2,3,1,3,1,-4,-4,-1,0]),(462,![21,25,-10,0,-24,31,14,26,6,-40,-36,-5,-1]),(1480,![17,-13,9,0,8,-26,-35,1,17,-40,6,-3,28]),(947,![10,8,-9,0,-27,4,-19,5,24,19,21,-40,-9]),(92,![24,-24,-40,0,21,-6,29,-4,18,-8,10,-4,-13]),(1531,![13,-9,-13,0,32,1,-7,27,-32,28,-30,-40,36])]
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
theorem conclusion : AffineWireTree.Solves t66 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N66

namespace W113Vega13.C12.N67
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t67.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x313482f632f128a2ad282,0x1000100111200,[.raw 2 0x1fdf57f 14 0x137013101300601350133013006]⟩,⟨2,0x30ac6f1df6b050d990034,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0xaafed0c50b8c6d32c018,0x110110101120,[.raw 2 0x35d775f 23 0x537053305270a22041e021d04100a070a031913013202]⟩,⟨2,0x185f8b9643f2e6c332076,0x1010010000112,[.raw 2 0x1df7fd7 8 0x131020128020b04]⟩,⟨2,0x1d99a0aa8229790446c82,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x7e87c2ca014d09556834,0x100100121100,[.raw 2 0x37df75f 10 0x137020132020a020706]⟩,⟨2,0xa7e99d74ce4346993e04,0x1011011020011,[.raw 2 0x1d75ff5 10 0x132020a020706013702]⟩,⟨2,0xe2ef09cf92b46074538,0x1001011020011,[.raw 2 0x1f75ff5 10 0x1320207040137020a04]⟩,⟨2,0x15a5e19af0d1c25f79a6,0x111211000011,[.raw 2 0x3575ff5 12 0x13402070401370131013006]⟩,⟨2,0x89a94a59813a4196c020,0x101101111002,[.raw 2 0x375d57f 8 0x128020b04013102]⟩,⟨2,0x8636ed2dcbf9067790c2,0x110102101100,[.raw 2 0x35df75f 8 0x136020132020704]⟩,⟨2,0xdeb7da7c9665bc60e9a,0x2110110100100,[.raw 2 0x35d77df 12 0x13701310125060132020304]⟩,⟨2,0x1f9544ee46729c7a7f0,0x2110010000111,[.raw 2 0x35f7fd5 8 0x131020b04013002]⟩,⟨2,0xfbae61faa572d86b0470,0x2001001011011,[.raw 2 0x3f7dd75 12 0x13202030401370131012506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t67.length) := [(0xdd9249c91a47d7e3436c,3,15),(0x432dd33863618aed0008c,3,16),(0x3e4b753a50fec6cd035f8,3,30),(0x3ed612cc0f383b0709178,3,33),(0x120caa720c878583b036,3,41),(0x729becfd3d579f999936,3,42),(0xb6f7fd4ef8db838f23ae,3,43),(0x48161a43e15254d41bcec,7,14),(0x98ec1305d36760f35b7b6,7,54),(0x89ffd2ccc694576fb888,11,43),(0x1100b67549a0b9e3c3108,11,44),(0xc720b83c550debc74e0,13,18),(0xe879ca1b6dd8cd38c348,13,23),(0x6f801711d2a6f4bd97ce,13,48),(0x163f79fb0ad031ed750c,14,44),(0x2d67ecff1b7b0751be12,15,43),(0x129b9cd3e0350fc05f45c,16,24),(0x1eb6ade040444a22bf348,16,35),(0x2dc2dac33000142a7736a,16,45),(0x5e73eaa0abd3dbc7354,16,49),(0x2a070efbe76502b485e0a,16,55),(0xe1412bf6ad8fa30e6d2c,18,34),(0x32495630f23d3c47433c2,18,39),(0x301369ed414a84bb1a20a,18,55),(0x345c575f7a7b8df1be84,20,24),(0x27ed78c7bfb471b2dd124,20,35),(0x10775294b408f379d6b58,22,25),(0x148bb296fda8f181c316,22,49),(0xa90d8ea1d08c0e2be560,23,25),(0x4348f3baea347929b7358,23,34),(0x4c10a2ebae140802c80c,23,35),(0x795de0a593951936e8082,23,39),(0x18590e0c6b25e2dfd8ac,24,24),(0x983bdfc3e49c337c0660,24,37),(0x3cc265ad5c85f185ab908,24,48),(0x3b3a90dc2778d7cab7776,24,49),(0x5b2f8f62a7361f3a3bed0,24,50),(0x2104ed355320cdd5afe6a,25,37),(0x10bb4eb8dd86bcb698c4c,25,50),(0x29020679d0cdb97789466,25,52),(0x28c87d66ae6313497ea98,29,52),(0x7c2e822be1f10594260,30,31),(0x83a1e8a65d29a7dec689c,30,52),(0x2df68e91274e5f801b014,31,35),(0xd32cc1e4996142eb1fe8,31,51),(0x1511e9460d635708310d0,32,55),(0x13632e3865dd8af2e0004,34,45),(0x836e0e9b437ad8e9fffc,35,44),(0x85c8c9a747cb21742f18,35,49),(0x42200a4a7618dadc69bc,36,43),(0x7f104158cb31762fe7001,37,40),(0x857908cdf0d1dfc7d8f6,37,43),(0xb515d85dccc92ac0ab2c,37,44),(0x1c03de247a83acea112,38,38),(0x101eb631729e625923c,38,43),(0xf3f375498592ce6cc4,38,50),(0x24ac1f79ec7c5a2dc030,39,42),(0x2535806c5b79abfb0e128,39,45),(0x5e9bf17f1632db0e0d3b6,39,54),(0x4e1db611a885b98acf661,40,52),(0x257bf36ddeda9fbc142e,42,51),(0x59ef1b6331ef515731b,43,43),(0x1daf1b2815d90e80ffa4,43,45),(0xef6ee3835ea8bf9c47da,43,46),(0x5f8c1cfe8356e5602ca2,43,48),(0x55d6be8f01151ec7b2f,44,44),(0xcc90eec6148371d0ec3,44,45),(0xf4a78a88a2643f04b8b1,44,49),(0x122ec0b494f7e68f8553,44,51),(0xb2f99121935075b87be,44,54),(0x4467e25bf79dc75faa7c,44,55),(0x164dc87ba9df1d918caf34,45,51),(0x6a99cec21f81a1b524364,46,50),(0x101302157c5f7b8545cab,48,55),(0x6a06fec25aad3db08e6c0,49,51),(0xabd8737fcb812c57e8308,51,52),(0xc8e76f953169c79e01cf,52,52),(0x6049fd588867484ecaa9f,55,55)]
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
theorem conclusion : AffineWireTree.Solves t67 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N67

namespace W113Vega13.C12.N68
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t68.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x29e26b603d4391ba2252,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13502492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115]⟩,⟨2,0x1f0785ef601a883fb224,0x2001100111000,[.raw 2 0x3f5f57f 10 0x135020131020b020606]⟩,⟨2,0x26db0fa133954a53bb76,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13502032c032b022a022902261925321f7d0f]⟩,⟨2,0x477367f141af31249326,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x4d569230375ed2b2e2a,0x1001011020011,[.raw 2 0x1f75ff5 24 0x13202070464356433012c042b50200a1c28100a0f01e111]⟩,⟨2,0x467c4cc92bbf6373e66,0x1001001010021,[.raw 2 0x1f7ddfd 24 0x1320246354b33032b3e1e021d021c021a0218221001a013]⟩,⟨2,0x28c604d199a12a0410f8,0x1101001020011,[.raw 2 0x177dff5 11 0x12e02012b192701261907]⟩,⟨2,0x66892c4effe74d38712,0x110110101120,[.raw 2 0x35d775f 24 0x46354b33032b3e1e021d021c021a0218221001a013013202]⟩,⟨2,0x1c4b60d0b9b2d410d734,0x2010010000111,[.raw 2 0x3df7fd5 8 0x131020130020b04]⟩,⟨2,0x1ac8f14464929d9b14c,0x1110010000211,[.raw 2 0x15f7ff5 13 0x131020b04012c192801261907]⟩,⟨2,0x597976354d6835342006,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x224198894b2dd876cc36,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x13202012d020b04]⟩,⟨2,0x43ed83c4d5af8733f3c,0x110110121100,[.raw 2 0x35d775f 26 0x46354b33062b03263e1e021d021c021a0218220f01a015013202]⟩,⟨2,0x17632a74c3109609afaa,0x110100121100,[.raw 2 0x35df75f 24 0x64356433012c042b50200a1c28100a0f01e1110132020704]⟩,⟨2,0xebd0c41f690667ec58c,0x110211000111,[.raw 2 0x35f5fd5 19 0x32c032b022a022902261925321f7d0f013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t68.length) := [(0x13d9fbda6deae7b86617c,3,16),(0x118989201c811f235fb08,3,26),(0x7e7f51f06a4a2d22a16,3,41),(0x20dbed72e18ac77753f4,7,21),(0xa9576fdf0c0ba21bdaa,7,42),(0x1431aac70d10be934282,11,43),(0x3bdb8314e80b07c64a4a,11,44),(0x73cdf671fadfbaefe234,13,14),(0xc23c50d5aad1ab66628,13,18),(0xf1c2cd5d09e1438c1e60,13,40),(0xebecedd4029e25d4ce,13,43),(0x2e05c2af314fc4d4d5d8,14,30),(0x4afce92a61970f0beb0,14,43),(0xc514fd7ad77085ff4e0,15,43),(0xc7be96d667ebe81dee0,16,18),(0x1fe2f5efa2c6ad885028,16,35),(0x146959d8f7a5e6ac59c,16,43),(0x3562e73261ea6f7fdd8,16,44),(0x1f1f0097b8ae16ac68a6,16,45),(0x5db217e511a1ea31414c,17,35),(0x37bb922edf1cd55fac0,17,44),(0x35e475dbdb3cb0c0ecbe,17,53),(0x6cc5ed2656e583b54644,18,30),(0xb5d8d18b2a5266a748a,18,43),(0xc4bbe734e62b50d3c436,18,53),(0x48db4507522863b7546e,21,51),(0x8686a227f71a03c4b92c,22,49),(0x111b1cfadbcdefb5ca98,23,25),(0x1bb56db3e54839af31c,23,30),(0xa138a9668aaf1427b4a,23,39),(0x5a5fb66ae52787a0ed70,23,53),(0x191547c49604d463200,24,38),(0x129ca35149cc6969e0a42,24,49),(0x414263c91bc911403f20,24,50),(0x1b497f37313829a6baf0,25,25),(0x1164fa8db909cc3e0fc,25,38),(0x61a37dc8640e6d8a1116,25,40),(0x2be06c4aa540a10215f8,25,50),(0x85c30da5fd0afea2366,25,51),(0x5111b139aa950931b8fc,26,35),(0x2567d77ace18e4583266,29,40),(0x75dadda0bd87a0616458,30,31),(0x84eafd3445467fa30dc,30,38),(0x4539ce5501e053c91b84,30,40),(0x7f0569e532353fd399e,30,42),(0x266d020bdafe9fed48a0,31,32),(0xfde0e5a93860519c510,31,39),(0x3d057df5848fe1e4f74,31,41),(0xa15c1302159619e174e,31,43),(0x18f67be851f21479b2d0,31,45),(0xc0c8afd8006ed0d3620,32,32),(0xe28bbc833b767dc30e6e,32,51),(0x95496f43a5a171528c54,33,35),(0x142ce9dd939ed25b2bb2,35,38),(0xba9de2555549e074e04,35,41),(0x1098cd0e62b10b7db380,35,42),(0x1ac52aee600d8d9dc8a,35,44),(0x91b217dddfd84cdcab2,37,43),(0xdd1dddd4ba10aae3e7c,37,44),(0x147d7e2e7ca14e073a9,38,38),(0x3312ee87cde00ceebb,38,41),(0x13fe3c7e1c394cb179a,38,43),(0xf50ae885e06a63bf8c,38,44),(0xcf5ae4837e9d1524eaa,38,51),(0x1f38b0796e8338361879,38,53),(0x8c48f0557d41b1135a7,39,42),(0x78dfaf02a8df352e1ef,41,51),(0xda956ca0a20cbf6abfd,42,51),(0x224c96773efa65cf63cf,42,53),(0x10460b7bb22eab73376e,43,46),(0xb46a8deeda0c7343d4b,43,52),(0x3457a41430d24b2bfc,44,44),(0x190b35e3bdbbdce0cdf9,44,46),(0x10b838e48e3888bb796d,44,49),(0x115da4cd277a5166b31c,45,45),(0xbcaec0fb786bc4f236ba,49,51)]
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
theorem conclusion : AffineWireTree.Solves t68 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N68

namespace W113Vega13.C12.N72
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t72.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x23f9f,0x1010010000112,[.raw 2 0x1df7fd7 8 0x131020128020b04]⟩,⟨2,0x1b27a,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x1c340,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x45482,0x1000110121100,[.raw 2 0x1fd775f 32 0x19347d331931022c042b012a3223141f50181410140f640b640701fa1b013502]⟩,⟨2,62148,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020134020b04]⟩,⟨2,94714,0x2101101111000,[.raw 2 0x375d57f 8 0x130020b04013102]⟩,⟨2,66205,0x2010010000111,[.raw 2 0x3df7fd5 8 0x131020130020b04]⟩,⟨2,3641,0x101101111002,[.raw 2 0x375d57f 8 0x128020b04013102]⟩,⟨2,0x198f2,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,10720,0x111001020011,[.raw 2 0x357dff5 32 0x1350219347d331931022c042b012a3223141f50181410140f640b640701fa1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t72.length) := [(8065,0,0),(16618,0,1),(16036,0,2),(16498,0,3),(16370,0,4),(16766,0,5),(16277,0,6),(15486,0,7),(16614,0,8),(16721,0,9),(16360,0,10),(16120,0,11),(16051,0,12),(9110,1,1),(16761,1,2),(16019,1,3),(16342,1,4),(15710,1,5),(15543,1,6),(14550,1,7),(15290,1,8),(16757,1,9),(16546,1,10),(15638,1,11),(16373,1,12),(8746,2,2),(15879,2,3),(15731,2,4),(16193,2,5),(16423,2,6),(17285,2,7),(16667,2,8),(15049,2,9),(15433,2,10),(16615,2,11),(15659,2,12),(8291,3,3),(16016,3,4),(16938,3,5),(15963,3,6),(0x6fa634,3,7),(16102,3,8),(16958,3,9),(16539,3,10),(16325,3,11),(16708,3,12),(0x3ddef,3,13),(46870,3,16),(0x25ba1f,3,34),(0x5ce87,3,37),(2447,3,38),(0x233b4,3,44),(0x2d85de,3,49),(0x184f71,3,51),(7799,4,4),(17179,4,5),(16836,4,6),(17145,4,7),(16884,4,8),(17018,4,9),(16224,4,10),(16057,4,11),(15606,4,12),(7862,5,5),(15492,5,6),(16243,5,7),(14900,5,8),(16536,5,9),(16664,5,10),(16698,5,11),(18052,5,12),(8705,6,6),(16759,6,7),(16526,6,8),(15796,6,9),(16025,6,10),(16551,6,11),(16274,6,12),(9063,7,7),(16233,7,8),(14694,7,9),(14354,7,10),(17613,7,11),(17397,7,12),(0xf57db,7,35),(8350,8,8),(15079,8,9),(17318,8,10),(16754,8,11),(16334,8,12),(9138,9,9),(16947,9,10),(15594,9,11),(17429,9,12),(25721,9,13),(0xbf8bf,9,29),(0x411975,9,51),(76742,9,54),(8957,10,10),(15668,10,11),(15577,10,12),(8587,11,11),(16230,11,12),(0x9bad3,11,24),(62579,11,44),(0x15840a,11,51),(8158,12,12),(63729,13,18),(0x3ba7d,13,35),(57862,13,40),(0x36b4b,14,24),(0x62e0b,14,34),(0x410d5,16,35),(0x5373c,16,40),(13130,16,44),(0x2d891,16,52),(30063,17,54),(17412,18,24),(0x4d338,18,34),(0x7b3a5,18,39),(0x541c6,18,51),(0x58c40,18,54),(0x1a494,20,35),(37327,20,52),(0x38b77,24,24),(0x11aeee,24,35),(6280,24,42),(14182,24,44),(0x57c5f,24,45),(0xc9ab3,24,49),(0x2a0d0,24,51),(95533,24,52),(0x3dfe1,28,54),(0x79559,29,35),(29718,29,40),(5535,29,44),(4145,31,44),(7444,34,38),(0x11dc75,34,40),(0xadba0,34,48),(0x57835,34,50),(0x353ac,34,52),(0x1289b3,35,37),(0x38585e,35,49),(0x23840,35,54),(16584,37,43),(68141,37,44),(0x3dc30,37,52),(16297,38,40),(1263,38,44),(0x6c521,39,40),(0x59756,39,52),(1641,43,48),(85641,43,50),(32303,43,51),(1702,44,44),(0x1d9f2,44,49),(2597,44,51),(22164,44,54),(0x2638b,45,52),(0x64b9f,45,54),(0x27ba4,47,54),(37372,49,49),(64849,49,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(522,![9,25,-27,0,-13,14,-12,-39,4,40,39,-30,-13]),(15723,![0,1,-1,2,1,2,-2,1,-4,3,-2,0,4]),(1095,![1,7,-7,20,6,22,-23,8,-40,28,-24,4,39]),(441,![4,-20,17,10,38,-37,-8,-7,-31,-25,-12,19,40]),(2056,![20,14,-15,-3,6,-2,-17,-40,1,2,18,21,-10]),(2875,![3,15,-18,-15,15,-16,40,-17,-20,33,-20,-15,2]),(2430,![33,6,-1,-26,-21,-28,-6,35,-23,9,40,-5,8])]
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
theorem conclusion : AffineWireTree.Solves t72 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N72

namespace W113Vega13.C12.N73
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t73.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x36061,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,52158,0x1001100111200,[.raw 2 0x1f5f57f 27 0x64366435042c012b50180a1428120a1101c80301e1130134020b04]⟩,⟨2,0x29106,0x1000100111200,[.raw 2 0x1fdf57f 27 0x32363233022c032b14180a110a10320b64037d130134020b020906]⟩,⟨2,37389,0x1010010000112,[.raw 2 0x1df7fd7 8 0x131020128020b04]⟩,⟨2,0x1880b,0x1000100121100,[.raw 2 0x1fdf75f 25 0x32363233022c032b14180a110a10320b64037d130135020704]⟩,⟨2,39319,0x1000110121100,[.raw 2 0x1fd775f 32 0x19347d331931022c042b012a3223141f50181410140f640b640701fa1b013502]⟩,⟨2,0x1b2fc,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,81225,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,44459,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020134020b04]⟩,⟨2,19135,0x111011000211,[.raw 2 0x3575ff5 27 0x134020b02090632363233022c032b14180a110a10320b64037d13]⟩,⟨2,44430,0x110110101120,[.raw 2 0x35d775f 8 0x127020b04013202]⟩,⟨2,80688,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t73.length) := [(18295,0,0),(36091,0,1),(35933,0,2),(36193,0,3),(36080,0,4),(36343,0,5),(36191,0,6),(36516,0,7),(36226,0,8),(36552,0,9),(36415,0,10),(35823,0,11),(36215,0,12),(18229,1,1),(36459,1,2),(36544,1,3),(36135,1,4),(36098,1,5),(35964,1,6),(36502,1,7),(36028,1,8),(36120,1,9),(36128,1,10),(35804,1,11),(36193,1,12),(18320,2,2),(36498,2,3),(36082,2,4),(36043,2,5),(36116,2,6),(36357,2,7),(36117,2,8),(35923,2,9),(36083,2,10),(36109,2,11),(36084,2,12),(18026,3,3),(36068,3,4),(36149,3,5),(36163,3,6),(36130,3,7),(36137,3,8),(36118,3,9),(36184,3,10),(0x1f4f5d,3,11),(36138,3,12),(0x32d9a,3,15),(0xde68d,3,16),(0x9dde1,3,17),(0x86b1b,3,24),(0x43a7c,3,25),(0xdce70,3,26),(0x4deb8,3,30),(0x120bae,3,35),(0x245631,3,36),(47123,3,42),(48947,3,44),(0xc77f1,3,52),(18881,4,4),(35859,4,5),(35999,4,6),(35366,4,7),(35674,4,8),(36280,4,9),(35177,4,10),(36235,4,11),(36775,4,12),(18206,5,5),(36361,5,6),(36272,5,7),(36484,5,8),(36266,5,9),(36584,5,10),(36394,5,11),(36045,5,12),(18211,6,6),(36251,6,7),(36494,6,8),(36161,6,9),(36420,6,10),(36538,6,11),(36122,6,12),(18460,7,7),(36191,7,8),(0xd127f,7,9),(36604,7,10),(35766,7,11),(36135,7,12),(0x49c4a,7,23),(0x1fa00,7,31),(0x6d0ac,7,37),(0x2af443,7,40),(50314,7,42),(0x39f8d,7,47),(0x1e4c24,7,54),(18349,8,8),(36097,8,9),(36720,8,10),(36686,8,11),(35854,8,12),(18222,9,9),(36348,9,10),(35968,9,11),(36336,9,12),(0x3a63b,9,16),(0x1b5e7a,9,50),(0xd8af9,9,51),(18524,10,10),(36288,10,11),(35823,10,12),(18546,11,11),(36133,11,12),(0x66dbba,11,34),(94536,11,43),(0x29395,11,44),(0x1d7c71,11,52),(0xc1494,11,54),(18327,12,12),(0x1b1d9,13,24),(0x79bd9,16,35),(0x4b44d,16,40),(8167,16,43),(4509,16,44),(17488,17,34),(0x6ee36,18,35),(0x2cfe6,18,53),(10115,23,29),(96443,23,53),(0x261de,24,24),(0x5e35a,24,34),(0x9a7c5,24,35),(4638,24,43),(1629,24,44),(0x7120a,24,49),(0x3605e,24,50),(0x3b3ef,24,51),(0x53f1b,24,54),(23530,27,34),(0x571f2,29,40),(0x6377a,31,34),(8435,31,39),(72,31,44),(0xb8b9f,34,35),(41116,34,38),(0x1a8cc9,34,40),(4457,34,44),(0x127a11,34,54),(0x16bb11,35,37),(0x1b559d,35,49),(0x2ae7e7,35,50),(0x3d3b3,35,51),(7848,37,43),(26029,37,44),(0x46b87,40,51),(2122,42,44),(30296,43,46),(28042,43,49),(63274,43,51),(137,44,44),(45420,44,49),(50143,44,54),(0x8171b,49,49),(0x1d6aa,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(50596,![1,-4,3,0,0,-2,-2,-1,-2,0,3,0,1]),(3157,![9,6,6,0,-40,9,4,20,13,1,26,-7,-18]),(37879,![3,-1,-4,0,2,1,-1,-1,0,2,2,-1,-1]),(1210,![25,-13,-40,0,16,11,-9,-14,5,18,24,-6,-10]),(1990,![17,15,0,0,3,-9,-13,25,-25,15,-8,-40,15])]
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
theorem conclusion : AffineWireTree.Solves t73 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N73

namespace W113Vega13.C12.N74
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t74.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x103b6e7f05ec7f5c8,0x2000110101100,[.raw 2 0x3fd775f 8 0x13502012e020a04]⟩,⟨2,0x20fa6c55cb03cbda8,0x1000210101100,[.raw 2 0x1ff775f 26 0x13502012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x176468c1e122535d0,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13502482c25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117]⟩,⟨2,0x13dee3c594d47d140,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x18fa869eb339f850,0x2100110101100,[.raw 2 0x37d775f 10 0x135020b040132020a04]⟩,⟨2,0xaaca92398f3aacc0,0x1010010000112,[.raw 2 0x1df7fd7 8 0x131020128020b04]⟩,⟨2,0x14306d0d35c355c28,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x3491415fb2dc2c10,0x1110010000211,[.raw 2 0x15f7ff5 13 0x131020b04012c192801261907]⟩,⟨2,0x3b6593edb13420,0x1101111200,[.raw 2 0x3f5d57f 13 0x12c1928012619070131020b04]⟩,⟨2,0x4909d11589607a58,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x4d3f51cd04c85208,0x2011001010011,[.raw 2 0x3d7ddf5 10 0x132020a040135020b04]⟩,⟨2,0xbc93c728c89f98,0x11001210011,[.raw 2 0x3d7ddf5 25 0x19341930012b64230220161d021902160a1437130135020b04]⟩,⟨2,0x8c1e11cc370e2468,0x2010010000111,[.raw 2 0x3df7fd5 8 0x131020130020b04]⟩,⟨2,0x344a869865185288,0x1000102111000,[.raw 2 0x1fdf57f 10 0x133020134020b020906]⟩,⟨2,0x1863cf95d18e5c30,0x1100110101200,[.raw 2 0x17d777f 37 0x135020b0403c23403c232272c132b26260a2101be1d01be1c0a1701be160a150a0d07b619]⟩,⟨2,0x6b064556d9299c80,0x11012000111,[.raw 2 0x3d77fd5 10 0x1340209040133020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t74.length) := [(0x17e71e81600917d380,3,26),(0x2012d3836985753a0,3,33),(0x59c65d2aabce8058,3,38),(0xf0fa9fd71bb1fc78,3,41),(0xe1f65f9952c919a8,3,42),(0x88bd3e605d714480,7,14),(0xae43c0cca8f58980,7,21),(0xd2021fa6e83dbc0,7,38),(0x67333254ad4afbb8,7,42),(0x1977e04bff92713c8,9,41),(0x16677b00d504114b8,13,14),(0x5cde5b256c1bd7238,13,35),(0x233b7656624253dc,13,38),(0x3b057ded2ddd227c,13,43),(0x2d92460a08724742,13,44),(0x3bb98c53352aac1c8,13,52),(0x8b15b18fc0d6f720,14,24),(0x1cc54a253cd2be18,14,38),(0x2f46eea4536ec7180,14,39),(0x7c5968feb76c0a8,14,43),(0xe20636d4a3841b0,15,43),(0x4db0545049a51130,15,44),(0x125357c4a9c45bc30,16,28),(0x167618023a388f2,17,44),(0x8c4a00026a696048,18,51),(0xb7a9bcafc6daa7c,19,44),(0x111b1d59b5e08e100,20,52),(0x468cab1fd784e9f08,20,53),(0x1231b1981b8f81a0,22,22),(0xc35c67cbaf3efa50,22,24),(0xc79dae3c36174e0,22,31),(0x239992a933ddf9d30,22,52),(0x11e64287af0fdc7a0,24,32),(0x2f7af9869ebcef08,24,38),(0x199ef64870c15bd0,24,44),(0x16470b1ab02a9dff0,24,50),(0x203f918e2086c9650,25,50),(0x2a599be5f96915320,26,35),(0x1252b02c4bf9e1f60,27,49),(0xf281fead87ed2c60,27,52),(0x3060dce422c1a1050,28,29),(0x7f7a32471a0e27b0,28,30),(0x289b623093ce77750,28,39),(0x36ba393da3b5904,28,41),(0x25fc6b1fe3e8d3c60,29,29),(0x73d4fe1c41f1d980,29,32),(0x1d87cf08b4ac98bb0,29,40),(0x1e1d48d7bf6d9f0,29,42),(0x374fdf5f47e82418,29,44),(0x1a6a11d40c1875970,31,32),(0x5728c32bae851908,31,39),(0x8a356141e0f6589f0,33,35),(0x65a182bca66c7388,34,42),(0x83c4ce2ddfd6a708,34,43),(0x110afdf5bc9bcd0c0,35,38),(0x1b0f5a19ed58b3d60,35,41),(0x662abddf4b380440,35,42),(0x1be1c8fb5d5dae98,35,43),(0x682ca2931c88edfc,37,43),(0x2dd3b754c98f124,38,43),(0x10a07f590b24803,38,44),(0x14e606f73fd50b28,38,52),(0x3308e108978130dac,39,52),(0x17e703952e5c54fc,40,41),(0x10c1153445e4478,41,43),(0xf0c9ff7e8b94c432,41,53),(0x8e7f0859ce814c8,42,44),(0x3597d0a62e90300,43,43),(0xf5ea95a85d3388,43,44),(0x4bc24ab1c105c4b0,43,46),(0x3001bb00c82eabac,43,49),(0x6d45678c90fbdb8c,43,53),(0x46ab074307b1308,44,44),(0x1d7cf00c3f309e3d,44,46),(0x18ae6e4561f973fc,44,47),(0xe336d47d563204c,44,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t74 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N74

namespace W113Vega13.C12.N76
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t76.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xa1842af7e75e4ceb8fe0,0x1001000111200,[.raw 2 0x1f7f57f 24 0x1935012c01261907032c032b022a022902261925321f7d0f]⟩,⟨2,0x1aa95d96eb6ba596c404,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,0x8ee14dbc6104dc5f2a14,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x45b961950732cd5ee028,0x1001000211001,[.raw 2 0x1f7fd7d 19 0x13502032c032b022a022902261925321e7d0f]⟩,⟨2,0x9d1041db788cecded958,0x1001000111002,[.raw 2 0x1f7f57f 19 0x13502032c032b022a022902261925321f7d0f]⟩,⟨2,0x81b5b480b72d3130b754,0x1001001020011,[.raw 2 0x1f7dff5 13 0x13202012b19270126320b1909]⟩,⟨2,0xcabc3ddf709ac3f0cd50,0x1001000121100,[.raw 2 0x1f7f75f 31 0x1935012c01261907062b012901fa240a1f3c1e321d0a183c0d01c807029313]⟩,⟨2,0xe67e392f9dec9b5ba4c,0x2101100111000,[.raw 2 0x375f57f 8 0x134020131020604]⟩,⟨2,0x96adc5fe38d566e84ab8,0x1001000121001,[.raw 2 0x1f7f77d 30 0x135020b2c062b01290b2601fa240a1f3c1e321d0a183c0d01c807029317]⟩,⟨2,0x1f2a71867b45dbcbc860,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0xe879d3fbac90d3e74300,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x24abc7653b84d3b9164,0x1110010000211,[.raw 2 0x15f7ff5 13 0x131020b04012c192801261907]⟩,⟨2,0x3334e5e9ddf7d922a268,0x2010010000111,[.raw 2 0x3df7fd5 8 0x131020130020b04]⟩,⟨2,0xd9c34a7a07f33a7dffb8,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x13202012d020b04]⟩,⟨2,0x462307f5fb4dcaf3f938,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x629042dad5789e0d43f8,0x2000101111000,[.raw 2 0x3fdd57f 8 0x13302012f020b04]⟩,⟨2,0x61572301273999d739a4,0x110110101120,[.raw 2 0x35d775f 8 0x127020b04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t76.length) := [(0x198fcfe65863434efd8c,3,41),(0x629918c1a9e6755ad7c4,7,42),(0xc1e1035b8de91cc0485c,9,41),(0x107ffbd0b1772a757b0,9,42),(0x1cd1776b6e971663dcc8,13,14),(0x165113c3d20b0d815e38,13,18),(0x8be6ffd070436abc8f20,13,23),(0x1bc28b5923b86f26210,13,28),(0xc14c291701e6c40c8af0,13,31),(0x1af51354af0101b41bac,13,38),(0x85d71ef88a0dba7362e,14,38),(0x39e02e995d2774e8dfac,14,43),(0x52f82af4c75c8e0b57e4,14,44),(0x186be07e14786b6ddb11c,15,49),(0x1c73a611f537e1a5202b4,15,52),(0x2510be9aaf0352c3db4b4,15,53),(0x4f98619974a1d03de180,16,16),(0x154d7356a69428cab8768,16,31),(0xd50dd83e9d03fda9680,16,44),(0x114414ce251d33f347008,16,49),(0x29ecb751d97926ef31e10,16,53),(0xca57350440625060970,17,44),(0x163d3d762088fbcd96568,17,52),(0x119d7d314abf5dc0c190,20,22),(0x152c7d7a0f02666b40d8c,20,37),(0x21af25fcf6bc81adc0,20,53),(0xbbb99aba59a5145ded4,22,38),(0x1b2b5be8144a548bd4e2c,22,49),(0xb889236bbc006cd2c68,23,51),(0x3a25f0969f90b9dbbf98,24,32),(0x21cdb2190de8ac19098,24,42),(0xce2c4ce2612e7d56e8c,24,44),(0x30fab0a1e3ef6f39d15d4,24,45),(0x81874a599ad383bb2aa8,24,49),(0x1e1d6e65c05b530749770,24,51),(0x51903a4090b1e7fa239c,24,53),(0x331f9fccb0c6869dfb18,25,25),(0x39080267c73b66b57098,25,30),(0x157c862462e097818fd0c,25,48),(0x20451db6b99a8b8e72248,25,50),(0xb1b46d36508577db658,26,38),(0x1198552ec27aeb308d3c,26,51),(0x27ff26fd0cbd6cfb4dfbc,26,53),(0x2bb0f2889ee166073d078,27,37),(0x9dcff01fa6a3facc700,27,38),(0x2867ab2258a81247d6c9c,27,49),(0x60b5b3d67598c6ee064,28,38),(0x70650c9eeca333dc480,29,29),(0x858527285831e6122d78,29,37),(0xbed6a61b0d7803c69f0,29,42),(0xa457f32686c9f7b95b0,29,43),(0x102e3cd821440036bf60,29,50),(0xed1160968766da49d388,29,51),(0xa798f74c7217a43cf890,30,30),(0x4d3754a72a4a48f773c,30,44),(0x6d1fc683f2a5b2f4edf0,31,32),(0x1ae37dc5d558492e9948,31,43),(0x4fb0e25a84d0649aaf0,31,44),(0x306d241a125cad771d2d0,31,51),(0x14f7b77962d8ea6e1efc4,32,52),(0x3061835a7ed91a076e94,33,51),(0x7c6b0f9a8a63678b98d6,35,38),(0x3add0778244ee75052d,38,38),(0xc3102be9ec92a7fe6f,38,41),(0x5223182050e7ff150d5,38,43),(0x3695c4d23587f28028d,38,44),(0x1054afe5a68b5af0a66e,39,42),(0x5783c2061bf1eabbd7e4,41,53),(0x223b848371f90f37cc0,42,44),(0x3a96bfa2b275ee40e206,42,52),(0x13ef40a0463c78f4386,43,43),(0x249babbc0faa8e835dae,43,52),(0xe13bca3b1e8a9a58d2,44,44),(0x25022db8f3fab00ff04e,44,52),(0x3a5769598218b3303296,44,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t76 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N76

namespace W113Vega13.C12.N78
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t78.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,97941,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x1f063,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,20851,0x1010010000211,[.raw 2 0x1df7ff5 13 0x13102012c19280126320b1909]⟩,⟨2,44459,0x1010010000112,[.raw 2 0x1df7fd7 8 0x131020128020b04]⟩,⟨2,89678,0x1001200111001,[.raw 2 0x1f7f57d 10 0x1340131012806013502]⟩,⟨2,22345,0x101101111002,[.raw 2 0x375d57f 8 0x128020b04013102]⟩,⟨2,0x18904,0x1001010121100,[.raw 2 0x1f7775f 34 0x1936012c012619077d337d31192e062b01290a200a1f321e6e1d0a1001c80b02ac17]⟩,⟨2,0x19406,0x2010010000111,[.raw 2 0x3df7fd5 8 0x131020134020604]⟩,⟨2,54758,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13501340131022308012802]⟩,⟨2,8175,0x110121000110,[.raw 2 0x35ddfd7 6 0x13502013602]⟩,⟨2,27989,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1350134013106012802]⟩,⟨2,34905,0x1001001020011,[.raw 2 0x1f7dff5 13 0x13202012b19270126320b1909]⟩,⟨2,0x1947b,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,56727,0x110211000110,[.raw 2 0x35f5fd7 10 0x1350201340131012806]⟩,⟨2,91512,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,15996,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t78.length) := [(7862,0,0),(17248,0,1),(17805,0,2),(18345,0,3),(16852,0,4),(17819,0,5),(18750,0,6),(17964,0,7),(17813,0,8),(17570,0,9),(17745,0,10),(18016,0,11),(17584,0,12),(8719,1,1),(17209,1,2),(17407,1,3),(16630,1,4),(17713,1,5),(17880,1,6),(17946,1,7),(17979,1,8),(18174,1,9),(18243,1,10),(17472,1,11),(17292,1,12),(8779,2,2),(17022,2,3),(18265,2,4),(17294,2,5),(16597,2,6),(17519,2,7),(16716,2,8),(17423,2,9),(16576,2,10),(17453,2,11),(18631,2,12),(8380,3,3),(18387,3,4),(17083,3,5),(17521,3,6),(16582,3,7),(16746,3,8),(17825,3,9),(17628,3,10),(18285,3,11),(16876,3,12),(0x2c1668,3,34),(0xad1d9,3,37),(37336,3,43),(0x86e8f,3,49),(0x1d085c,3,51),(0x2e0ed9,3,53),(0xc41f7,3,54),(9070,4,4),(17199,4,5),(17032,4,6),(17709,4,7),(17084,4,8),(16808,4,9),(17595,4,10),(18012,4,11),(17929,4,12),(8792,5,5),(17491,5,6),(17489,5,7),(17895,5,8),(17694,5,9),(17496,5,10),(16763,5,11),(17076,5,12),(8587,6,6),(16594,6,7),(18023,6,8),(17214,6,9),(18655,6,10),(18052,6,11),(16124,6,12),(8401,7,7),(17147,7,8),(0x13f2ce,7,9),(16659,7,10),(17296,7,11),(17906,7,12),(0x43f19f,7,35),(13863,7,38),(0x328a1,7,50),(9026,8,8),(17890,8,9),(17148,8,10),(16851,8,11),(17034,8,12),(8418,9,9),(17031,9,10),(16848,9,11),(17604,9,12),(0x19f2fb,9,39),(8477,10,10),(18187,10,11),(16907,10,12),(9127,11,11),(16378,11,12),(9089,12,12),(0x26719,13,14),(0x1eacb,13,40),(2218,13,44),(0x2071d,14,29),(0x50e53,14,39),(1684,14,43),(65155,14,44),(0x2e92c,14,52),(0xbe75a,14,54),(14745,16,44),(0x425e8,17,54),(0x71568,18,52),(52779,20,54),(89282,21,54),(0x2a7cb,22,54),(10758,24,38),(0x7d8af,24,49),(82679,24,50),(75889,24,51),(0x332c2,24,54),(445,25,44),(23543,25,54),(0x2191f,27,35),(5221,27,38),(0x42a80,27,51),(18996,29,35),(10414,30,44),(0x2e75b,31,35),(0x53c19,31,49),(32271,31,51),(0x139d91,34,49),(13863,35,43),(39842,35,44),(0x25c02,35,52),(49155,37,38),(6178,37,44),(1756,38,43),(2745,38,44),(232,38,54),(0x64f0c,40,52),(9110,43,49),(64689,43,50),(26705,43,52),(1092,44,44),(69038,44,51),(92549,44,52),(12509,44,53),(0x2985c,45,49),(0x51077,45,52),(0x93516,47,49),(0x202a9,48,54),(0x29dce,49,52),(0x51c8c,50,50),(19691,50,51),(0x8841c,50,54),(0x662f3,51,52),(0xd019a,51,54),(0x9031b,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1006,![5,-11,16,24,33,-26,-5,-6,-40,-21,7,39,-1]),(399,![13,17,-20,12,-21,17,-40,-26,12,-28,-8,24,22]),(535,![30,-19,3,-30,8,-7,-40,-10,5,25,37,2,-16]),(1184,![1,12,-16,-40,18,5,14,-30,-19,21,-31,17,8]),(658,![13,7,-34,13,-9,4,38,-16,12,-2,27,25,-40])]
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
theorem conclusion : AffineWireTree.Solves t78 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N78

namespace W113Vega13.C12.N80
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t80.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x12435633cccfb3014558dc,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x123a085aaf3bcf12795970,0x2010010000111,[.raw 2 0x3df7fd5 8 0x131020130020b04]⟩,⟨2,0x5ddc5dda80ac8fe3d8c8,0x1010010000211,[.raw 2 0x1df7ff5 13 0x13102012c19280126320b1909]⟩,⟨2,0x4f00f562b74761ee6bbec,0x1110010000211,[.raw 2 0x15f7ff5 13 0x131020b04012c192801261907]⟩,⟨2,0xb450243102915ceb64150,0x110201000110,[.raw 2 0x35fdfd7 30 0x13602019637019634642f072b012a012901c8220a1801a017141603a915]⟩,⟨2,0xcd62ec2f538a95b374612,0x110101001120,[.raw 2 0x35ddf5f 37 0x13602030401fa3701fa3401c82f012c0b2b012a012903c22202a2190a1814160a0d05ee19]⟩,⟨2,0x9d05fccd39cf61e5577c,0x2000101111000,[.raw 2 0x3fdd57f 33 0x1330202933702933401e12f012c0c2b022a012603c222141602ac0e0a0d068717]⟩,⟨2,0x93171a51d333a252d2412,0x2101100111000,[.raw 2 0x375f57f 8 0x134020131020604]⟩,⟨2,0x7678e672278e0f42273fe,0x101101111002,[.raw 2 0x375d57f 8 0x128020b04013102]⟩,⟨2,0x17d00e90569c07b37e1f6,0x1101200111000,[.raw 2 0x177f57f 10 0x1340201350131012806]⟩,⟨2,0xe1353c9fec947ed01a05e,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x7210071ff1a3d6739f7bc,0x110210001110,[.raw 2 0x35f7f57 11 0x137021930012b012a1907]⟩,⟨2,0x3b64136ea712565816b78,0x1001010111201,[.raw 2 0x1f7757d 29 0x122b032604a623461f1e1a01dc18461646126e0e01c80304f115013602]⟩,⟨2,0x61644caaf01376a942866,0x1001010110021,[.raw 2 0x1f775fd 37 0x1fa3701fa3401c82f012c0b2b012a012903c22202a2190a1814160a0d05ee190136020304]⟩,⟨2,0x275541dfb10eeef08eb88,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13501340131022308012802]⟩,⟨2,0x79850ce13c29394f7607c,0x1001001010021,[.raw 2 0x1f7ddfd 28 0x13202019637012c012901fa22461e141c0a1b141a14100a0f02de15]⟩,⟨2,0x95533e5e48a1fa85d9e1e,0x110100121100,[.raw 2 0x35df75f 27 0x64376434642f012c042b01c82278200a1c0a0f02c5130132020704]⟩,⟨2,0x102086242d17e16f7c28e,0x1001011010021,[.raw 2 0x1f75dfd 12 0x13202070401360222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t80.length) := [(0x3fb98e059518d5d5b5294,9,41),(0x9f98a36f256f1adf017f0,13,14),(0x166b339da4507d879c1de,13,43),(0x18b0778ff8ccf7305e912,13,44),(0x637319069865332688098,14,20),(0xf84a33ea7c208342c8514,14,29),(0x20522191dd154ff916e2a,14,39),(0x3b2c44071265c19e13526,14,43),(0x1670fb5d47cb7f9c852dc,14,44),(0x3b08630fa4827040acb92,14,51),(0x191e6c9d3447ed7b580284,14,55),(0x11a630c2e5c9a1df24b68,15,43),(0x5157e532561cace848766e,17,52),(0x81420990345babc4c906,18,43),(0x26db15d8f0dfc3941f7fde,18,51),(0x1cffb553ac9ffdcb204a6e,18,55),(0x1d4eec67bfe12de980c208,21,35),(0xbf863489a13bcce582ee,21,55),(0x18c02f22fb74eb8dca8f0,22,22),(0x15ecb515ac0def0787b70c,22,34),(0x90e68051226a5b90de014,22,35),(0x344455a64a3560d22bf62,22,38),(0xc6ea0cef9d96bf4593a26,22,39),(0x2748a93a28f4182e486d2,22,43),(0x2774d4a036ead06b771c9e,22,47),(0xe8236f804e70ca4b0906c,22,55),(0x7f696c61fdbd189faf8,24,24),(0x4f0933eb1dc18b9441214,24,25),(0xc3ca7b07e5b3d6450a70,24,38),(0x12eed04dde08ce812672c,24,42),(0x1a24753ed94f01a9f80276,24,49),(0xb97a4b6bc3601d7979b08,24,51),(0x2d792a5bb63db3e717c08,25,25),(0x121ffd1edf5cd5f3be3d6,25,38),(0x36f79255b09d71ff52d048,25,50),(0xe41b6aad6fb71a3381088,26,35),(0xbfc81d404552aab8ff0ec,27,29),(0x3dc81a24e5c3bbbdec1dd4,27,35),(0xd43966dceb56402c1a36,27,38),(0x22692d357dda572083ad16,27,51),(0x1c729dafacef82e3e5450,28,28),(0x13524fdff29de23b934700,28,35),(0x91321759ae577593d5ed8,29,32),(0x9daf4d67d7eb773197ea,29,38),(0x10b1df2426005fb86d5e8,29,42),(0xe499a6ac431fc945c100,29,43),(0xdb411bb05ee26248abe4e,31,52),(0x204262628b126cb98c6a0,32,43),(0x15f52124aa61f944214bbc,33,35),(0x59179a09fe2c50efe6e05e,33,55),(0x8230bc5e63c96f87b0f8a,35,41),(0xd7c86c5d493c8d40280c4,35,44),(0xa9066aa4dc71d6c1b649,37,44),(0x4170f2623a915cfc5b5c,38,38),(0x7191c2d493080cb8e754,38,39),(0x143b7fd40786d5fd9fae,38,41),(0x39dd539529b9d23f2b68,38,43),(0x62394fe0fbd247708634,38,44),(0x1937f99ae94a82cda4812,38,47),(0xb67e205b3aebf6fac46d,38,55),(0x5059fad3ecf1f43516338,40,41),(0x817d6b7a931e987b440c,42,47),(0x2c734cb9e0fbc4fdedbf8,42,49),(0x11c9b56428fa8065dc543,42,50),(0x484e351762e96a7ec4b9a,42,55),(0x333cae2d75840cc57523,43,43),(0x249bb3220c66ec64075f9,43,49),(0x6e980b212e016af7bcce0,43,50),(0xab46a7a302c1b3ed76b4a,43,52),(0x29a1f5a0c7b5e603c6c4,44,44),(0xa488b324fd56467efbf9,44,46),(0x63e27f556e1e417b3ad5e,44,49),(0x9317ea3fd077dd4361f51,44,52),(0x4687d65f3a7ce048483df,44,54)]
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
theorem conclusion : AffineWireTree.Solves t80 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N80

namespace W113Vega13.C12.N83
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t83.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x66ff4f5a00f892356a90ea8,0x1000100111200,[.raw 2 0x1fdf57f 29 0x53805360a340f33192d012c012b021804112813013901370135020908]⟩,⟨2,0x802f35d5b7e6f307e2d570,0x1001100111200,[.raw 2 0x1f5f57f 31 0x143814360f342330192f192d022c012b0a1c12180611551701390137013506]⟩,⟨2,0x39fa4879da135427929b2b6,0x110201000110,[.raw 2 0x35fdfd7 19 0x136020539053405310a22021d021806170f0f]⟩,⟨2,0x13e9d1df0ead09180bfe5e2,0x110102001110,[.raw 2 0x35dff57 12 0x13901360130060137020704]⟩,⟨2,0x4fe1c8716d0973cad0e9d86,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x374297b2edcddad3d2f4f8c,0x1110000000211,[.raw 2 0x15ffff5 17 0x1380136013106012c1928012632071909]⟩,⟨2,0x9d5ebfc9e25fa5cd1ca026,0x1101001210001,[.raw 2 0x177ddfd 8 0x137020b04012702]⟩,⟨2,0x7892ae67200bcfb13afcf0,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1350134013106012802]⟩,⟨2,0x57e1a75cf2d9f047583ed1a,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x4574cc4313c240b9fa2d8c2,0x1001010110021,[.raw 2 0x1f775fd 23 0x539053405310a22021d061902180f0f01390136013006]⟩,⟨2,0x1366ae9abbe3ad1c9d0f4fa,0x110112001110,[.raw 2 0x35d7f57 10 0x1390135013006013702]⟩,⟨2,0x7d520f37973535ffd9c9ee,0x1110200000110,[.raw 2 0x15fffd7 12 0x13601340131060128020704]⟩,⟨2,0x39ed1c1214e530f8e82fdc6,0x2010010000111,[.raw 2 0x3df7fd5 8 0x131020134020604]⟩,⟨2,0xe7961b6e2fed879c33b168,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13501340131022308012802]⟩,⟨2,0x1e407146d8b2c8b0b5ca82,0x210010001111,[.raw 2 0x3df7f55 10 0x1390201370135013406]⟩,⟨2,0x59221096a1124ae076b5a,0x1101000111200,[.raw 2 0x177f57f 15 0x1938012c0126190701350131012806]⟩,⟨2,0xb9142e2914088bf93a414a,0x111210000111,[.raw 2 0x3577fd5 19 0x539053405310a22021d061b02180f0f013302]⟩,⟨2,0x3f62760e45a1c636c27f0cc,0x2000100111100,[.raw 2 0x3fdf55f 27 0x53805360a340f33192d012c012b02180411281301390132012506]⟩,⟨2,0x3c67b77307d476a4525c662,0x110100121100,[.raw 2 0x35df75f 31 0x643964366434012c082b042601c82250200a1c28140a0f02c5170132020704]⟩,⟨2,0x1476e2011f7df06e9a32910,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x13202012d020b04]⟩,⟨2,0x40870f6a01921cad1a6015e,0x1001001010021,[.raw 2 0x1f7ddfd 17 0x1320205390a22041e021d021802100f0d]⟩,⟨2,0x31711ff987fd8924ecff4c,0x2101000111001,[.raw 2 0x377f57d 10 0x1380201350133012f06]⟩,⟨2,0x65d9eb7e3d9f8b09023e40,0x1101100211000,[.raw 2 0x175fd7f 12 0x13402013501310128022308]⟩,⟨2,0x27031379174c0d5a82bc256,0x2101000011011,[.raw 2 0x377fd75 14 0x139013401320601370135012d06]⟩,⟨2,0xce9bbcaf20dc7a41d8aa60,0x1101000121001,[.raw 2 0x177f77d 15 0x1380219351932012b19270126190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t83.length) := [(0x54dbac2f5eb759a4235fb2,9,42),(0xd77932d4bc4fc2cb9d6884,13,22),(0x5ab4252c406dd839d81fcc2,13,56),(0x147a023800befba1253a30,14,44),(0xbba6ba79cc55b2b3c72d00,15,22),(0x542501d600938109b155f34,15,56),(0x880b6c8e56d471ad87863c,16,16),(0x6d6f790c47400d9fd7addea,16,57),(0xa4a5bb39de2409647a3aa46,17,52),(0x26cfc4602689837fa624b3e,19,52),(0x42815e835eaa0f2869e3694,20,20),(0x72a8fbfd111d9de8acd90,20,22),(0x1e694e8a2df7a0368a337fc,20,24),(0xfcfa320d3cb00a3681fd30,20,38),(0x7de4496f98edb5798aa1f8,20,43),(0xab8b4d76fa6aa8873c7bee,20,45),(0x19267870bb8c662fa7b2e28,21,24),(0x211207ff8ace9c4011f344,22,22),(0x750fff8cebf5c2b976244f6,22,47),(0x4d5ae53fae26ff3faecf41a,22,49),(0x133e7c1d310ad112e659254,22,57),(0x3262ad9de1c20728e5b0ba,24,38),(0xd9b826284dc2d215917c,24,41),(0x98fa3e30f39f74a1cff7d2,24,42),(0x136bb4e5b3a992b6d5719ea,24,45),(0x11dd84e990d8a2efc49becea,24,51),(0x2ebb74aab37164fab6b4778,25,25),(0x8dc02390d7a180bbebcb75c,25,50),(0x14f9293af3772e1c7184e70,25,52),(0x2369ba4e3b7d49e22da648a,25,56),(0x31deda1a2ad3a64eeb4dd9e,26,52),(0x2bd0d3312407ba9121457b0,27,29),(0x1f82fb1134023134260e892,27,49),(0xe285e529e5b776af8f5c38,28,29),(0x7a73fc31408a44a7c052d8,28,31),(0x1ebc97b3d6e820b62298dbc,28,32),(0x2021e5a4a5f927633c32a14,29,31),(0x1d2f0434e6f3f02cd275b58,29,32),(0x22e5b78e4b0c93c1bd4124,29,38),(0x7b0433f4f9045805cd9904,29,42),(0x70585edb5866909ededf3c,29,43),(0x1e07f9d33e4e4fc787021c0,33,52),(0xc6452dd206822f5e69d536e,33,57),(0xc51662dd8287beade031ba,34,38),(0xff230db06d97bf2dd3f2e8,34,42),(0x214aed01c0e4bec02fb432b,37,44),(0x4be3ea63b665f9b15a989,38,38),(0x2867057f822f91ea341348,38,43),(0xade6f2b685f1ccfaba127,38,44),(0x231313986418d8822395ca4,39,42),(0xc000274149ed0123e3102d,40,41),(0x2f84c40b846a4b410c172db,41,55),(0x43b280c647dc371cfed2d8,42,47),(0x209dcb0d7963b88b47c1fe9,42,57),(0x11e1f9b08a22e9fb45b745,43,43),(0x3d90991bef4cdb49f3dcc35,43,49),(0x977929c7ec2eae3c1c68b4,43,50),(0x10195d2ec903307a039415e,43,51),(0x573a09716606a738efbd8d3,43,52),(0x13208ba5cc8b89d0cfe4cb,44,44),(0x9a366e5601fdf45a3ab554,44,46),(0x29a2e63d49d5c5538eadd3e,44,49),(0xd00206a9c80fcaa6174366,44,51),(0x18cde26b20b3d5757ea415b,44,52),(0x1fe1fa4d0faf1e096c5ef9c,44,54),(0x3b914b0ef4f7d5825521f5,44,55),(0x243dbec9059acb295f47fee,44,56)]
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
theorem conclusion : AffineWireTree.Solves t83 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N83

namespace W113Vega13.C12.N85
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t85.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xd0a65fc00c599fddaa8,0x1001200111000,[.raw 2 0x1f7f57f 20 0x13a021935052c062b062a052905266e1f02ac0f]⟩,⟨2,0x16b86db3a34de051da7ec,0x2001100111000,[.raw 2 0x3f5f57f 23 0x13a0205380f3514330531012b1423041f0610120e2813]⟩,⟨2,0x2e760a737dd8f5a1f478a,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13a023238012c272b122a0129012606d22303901e141501be0e07b615]⟩,⟨2,0xd15c68afaa0c0680f41e,0x1001011010021,[.raw 2 0x1f75dfd 12 0x13202070401380136012706]⟩,⟨2,0x29c835f6ed4776fe4b3ca,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0xbbcbcc9db0c04affb7f4,0x1001011020011,[.raw 2 0x1f75ff5 17 0x13202070419381936012b19270126190b]⟩,⟨2,0x4e02f51f2182fdb7b540,0x1101001020011,[.raw 2 0x177dff5 11 0x12e02012b192701261907]⟩,⟨2,0x25d9bd7832fa2ece1ab8a,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x137020135020304]⟩,⟨2,0x21ab4e091c419eeff8a1a,0x1001010110021,[.raw 2 0x1f775fd 35 0x7d3a0196386431192f062c012b0229192701c822281d641903f4070390190136020304]⟩,⟨2,0x67ed06cd89bf1b161fa6,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1370201380135012706]⟩,⟨2,0x39208974259f2f7844e8,0x2000101111000,[.raw 2 0x3fdd57f 10 0x1330201380135012f06]⟩,⟨2,0x2be30c1b5391777ab7e,0x2100101111000,[.raw 2 0x37dd57f 10 0x1380135013306012f02]⟩,⟨2,0x69831893b76e40ded894,0x2010010000111,[.raw 2 0x3df7fd5 10 0x1310201380135013006]⟩,⟨2,0x7e127446c76402f731e4,0x2010010001111,[.raw 2 0x3df7f55 12 0x13102030401390138013506]⟩,⟨2,0x1fbe27deac49ffae98444,0x1110000000211,[.raw 2 0x15ffff5 17 0x1380136013106012c1928012632071909]⟩,⟨2,0x54d492405eb6c78e5a02,0x1110000000112,[.raw 2 0x15fffd7 12 0x13801360131060128020704]⟩,⟨2,0x14580266e68b0291d4794,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1380135013106012802]⟩,⟨2,0xaa2b15662bf241aa60bc,0x110100121100,[.raw 2 0x35df75f 17 0x19381936012b19270126190b0132020704]⟩,⟨2,0x3e0de1af1b37908db818,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907012e02]⟩,⟨2,0xa373cb6036a60ae6bc14,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13501340131022308012802]⟩,⟨2,0xc03926c8bd8236b6ccfe,0x1010010200110,[.raw 2 0x1df7fd7 16 0x13a0135013102230801380135012806]⟩,⟨2,0x58e19a8c4bb98cffb020,0x1101000111200,[.raw 2 0x177f57f 15 0x1938012c0126190701350131012806]⟩,⟨2,0x2dbe621b7f974d8e9a54,0x2101000111001,[.raw 2 0x377f57d 10 0x1380201350133012f06]⟩,⟨2,0xace7f689a41f93d6ae4a,0x110100101120,[.raw 2 0x35df75f 12 0x13801360127060132020704]⟩,⟨2,0x53bbe2b97142a1f4d96c,0x110100120100,[.raw 2 0x35df7df 17 0x1936012b01263222190901320207020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t85.length) := [(0x184daef63ad7d88ec128a,7,42),(0x4b1b819dea81a909ec014,9,38),(0x256e5f5b79656fe93fee0,9,41),(0x214075a3fc56eadf85b7c,13,14),(0x1a9374ddeb3c57ba0bee8,13,26),(0xae6de8304a6bbb645158,13,31),(0x1d18a90ef38f6cfbb7d44,13,40),(0x1d2821731eef75d7b222,13,44),(0xa7a28a8c15368aa6bab2,14,43),(0x4c584662f903ac1b1f38,15,43),(0xc33d5d01fbddbec6df34,15,56),(0x22e31197485354bd04054,16,24),(0x179bf4b8ba873d76b0170,16,49),(0x5f10576bd738d80664ca,17,43),(0x195d7a4fe9ea6c8e9bb8,18,43),(0x226864924cd6a3e89520,19,44),(0x4c451afdfd5a20cfb4860,20,49),(0x53739782672dcc474cfc,22,22),(0x2138e0ae287de65c8c74,22,38),(0x1d5a74fabc3063d5bcae,22,43),(0x52411d4419e9792174a8,22,44),(0x4a9e65766dbd4e046a152,22,47),(0x30e4c6e10a64c4b000b8,22,49),(0x181a60f1cc2b6683854e2,23,58),(0x17e45b0bb13c3638353cc,24,25),(0xef9f97c33df5ea6acf8,24,41),(0xb0f4a2a017e61f4150a4,24,45),(0x6ba1d5865446a568d4334,24,51),(0x19f089b493c0b441665d4,25,25),(0x4dffce87b539997f9c24c,25,50),(0x4069abbea9d1dd4ebf840,25,58),(0x54665ca41c133bf22f792,26,56),(0x1f4a0ee8ef56313422590,27,35),(0x179bf4b8ba873d76b0170,27,49),(0x858940a5ab69ba628120a,27,53),(0x4394d3caf5487a0781e1c,27,54),(0xa4c9fdcc9663d1970ea,28,38),(0x56173d764c1bb5a42a98,29,32),(0x3f50d505b77aa8c5a5d6,29,43),(0x479563b0c31aff2abce,29,44),(0xfef2fe9e23fe320811a8,31,31),(0x1d490c44a7c75dd65fa,32,44),(0xe5a885dc864dcd196120,33,56),(0x193231539f9408562212,34,42),(0x2592aad24040ac9fd9c72,35,38),(0x14c1b53fef31031399ba4,35,41),(0x1c40565ceb113e7423c30,35,42),(0x7f76921ce8b96521902,38,38),(0xbdc0f794847ef84ee7f,38,43),(0x18fc733566e17e8d8fb4,38,44),(0x9ec3f534f4cbd538a9a,38,56),(0x4e71307e41c97ce3832a,38,58),(0xa5ef907eef7f52d3bcf,41,43),(0x592156b65ec93d71b9,41,44),(0x3c98652d697d2670e96d,41,56),(0x81654380165961e7b6b,42,44),(0x361e01ade3a7788fb8ce,42,47),(0x1b01ac065261fd611a1e4,42,58),(0x44a1f6e1d0db1904d52,43,43),(0x99a560fc166fdc6262a5,43,49),(0x49c62c0604a216d0d4d3,43,50),(0x6164f84493edac7035b0,43,56),(0xf1ffec5009d6ba81c021,43,58),(0x9760708b24ee4853c67,44,44),(0x9019543300e0cf2a2402,44,50),(0x112c56f2b5dceb59559b1,44,56),(0x625eab48387d74cbeef2a,51,52)]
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
theorem conclusion : AffineWireTree.Solves t85 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N85

namespace W113Vega13.C12.N86
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t86.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x2a5870a6cc56bf8aa2010,0x1000100111200,[.raw 2 0x1fdf57f 25 0x53805360a340f33192d012c012b021804112813013a020904]⟩,⟨2,0xf44997ccb311c0660f8,0x1001100110200,[.raw 2 0x1f5f5ff 40 0x2933901e1387d37048d3601c82f192d042c0a2b022a022602de220a1c01dc1804f11b013a020304]⟩,⟨2,0x15e39d792f8aa464ac3c8,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x924c550d993c7e3e180,0x1101001210001,[.raw 2 0x177ddfd 10 0x1380137013506012702]⟩,⟨2,0x9df232be619e07fba6e8,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13501340131022308012802]⟩,⟨2,0xf32bac0e74d76521d960,0x1001010110201,[.raw 2 0x1f775fd 23 0xd2b072a012602ac230a1a78183c0e02c50f0136020304]⟩,⟨2,0x2cad2d394c156e7783e0,0x1001010110021,[.raw 2 0x1f775fd 12 0x13202220207060136020304]⟩,⟨2,0xf7f89b0c2da730765f50,0x1110000000112,[.raw 2 0x15fffd7 12 0x13801360131060128020704]⟩,⟨2,0x163e32adb20028b51e90,0x1110000000211,[.raw 2 0x15ffff5 17 0x1380136013106012c1928012632071909]⟩,⟨2,0x41871af0b0582cefff70,0x110102001110,[.raw 2 0x35dff57 10 0x1360203040137020704]⟩,⟨2,0x352b0270bd5ab166c460,0x110112000110,[.raw 2 0x35d7fd7 8 0x135020137020304]⟩,⟨2,0x1098b09f05892ff560890,0x1010010000211,[.raw 2 0x1df7ff5 15 0x1310219381935012c19280126190b]⟩,⟨2,0x6a11a4934559a8af3ac0,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x137020135020304]⟩,⟨2,0xf9a27d81f7fddc4c5a18,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0xa27164461ec8e8777f20,0x1001001010021,[.raw 2 0x1f7ddfd 10 0x1320201380135012706]⟩,⟨2,0x4afaf030d09a9b19d4e0,0x110100101120,[.raw 2 0x35df75f 12 0x13801360127060132020704]⟩,⟨2,0x629ecebf2a2ed97a65e0,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x2b094670fb8dd4840c08,0x110110121100,[.raw 2 0x35d775f 15 0x19381935012b19270126190b013202]⟩,⟨2,0x20e3e393d4bc7eb91a00,0x1001011021011,[.raw 2 0x1f75f75 17 0x13202070203061936012b012632221909]⟩,⟨2,0x43c518d27b19242ce7f8,0x110110120100,[.raw 2 0x35d77df 15 0x1935012b0126322219090132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t86.length) := [(0x1ca71c844d8026d6ebfd0,3,23),(0x1980a7c205fd11c272440,3,26),(0x1885b6a476f074373b3b0,7,18),(0xf30a8b80b50d4461d260,7,42),(0x10abbc0f9016c463bfa80,9,42),(0x527240f05221ac3880180,9,51),(0x141dedf0e84a969e2e964,11,44),(0x7b0e879995db4949fc4,13,44),(0x14c5ca53167e5dcc67e38,13,51),(0x4591f0d711c64c766a7e0,13,56),(0x29b3dc815b4d7589888,16,44),(0x42cba094e67864bb28218,16,56),(0xb3dec7a9daebd54697e,17,43),(0x17bef3ce391c011af466,18,43),(0x2123eee0fdfdee71d6ea0,20,24),(0xe17606060166366cba18,20,56),(0xc38e5d847160398caac0,22,24),(0x3513d4fe4c62cebe5de0,22,39),(0x280612dbc2db89add2bf8,22,47),(0x4566636615acfad5b0880,23,35),(0x139d237a429887aba5c38,23,56),(0x1e81cf57c62850c13170,24,43),(0x2a0cea0f9ab2261651540,24,50),(0x31085b212f48c1dc13c88,24,51),(0x23da61213f8e7fda2d430,24,57),(0x45e4cd40337f2ccf24c70,25,50),(0x1c2892395e8a4ba582ae8,26,56),(0x14f304414644e47bcaea8,27,39),(0xfa21b313ade202646f48,27,49),(0x11e01ad1687bf1fcf298,29,38),(0x33dea8ffa3d76d8b0ed60,29,40),(0x4169bc92ef5c9bf38b8,29,42),(0x13bf4d9e588c2af314a98,29,45),(0xa47371e327ae799d8200,29,54),(0x377f0168b5f01984d1b0,31,31),(0x2427c89d1a089ef514b28,32,52),(0x44836cc558fec966038,34,42),(0x8a030393824fb219be70,35,38),(0x47eceeeb0a17cd9a6e80,35,41),(0x67f09ccd4794979fce60,35,42),(0x5744da563ef430cee4d0,35,44),(0x9f3e0f7e5d01ada55a880,35,51),(0xd1708dea355869dcfb20,35,57),(0x4b0695c8c104756016e4,37,44),(0x424b0b7d29891a443a0,38,38),(0xa79309613c9b0ca4e65,38,43),(0x48a0f1e2b94b867d8c2,38,44),(0x18af464a58c4de7b3870,38,49),(0x5ce1cbd175ae0c779e88,38,52),(0x27e7dc321ea1c9a9d22c,39,42),(0x9383da97b6d94901cf60c,39,45),(0x1b86839096c3dacecaf8,40,52),(0x232723f450a5131ecc5,41,43),(0x17a2c36d8886851553e,42,43),(0x564b0a9a81eb9fa941b,43,43),(0xf09af89fcf3948bf4819,43,49),(0x2c013c25b3141be16c63,43,50),(0x34fbc06cf20dfcbb2a97,43,51),(0xb6ba939653925a601c93,43,52),(0x4ca2d9ba6c8e806f1130,43,56),(0x328e51e59939cf63d8f1,43,57),(0x3c5277a970eab3baa7e,44,44),(0x89248a0e464496216d1e,44,49),(0x9797e7c016456fbd9852,44,51),(0xad31ccc8595dee0fbc60,44,54),(0xf1a1899771a39f7a9d24,44,56),(0x3439aab20a40e336f76,44,58),(0x1a5690462bf6108824610,47,47),(0x203d7b5ff702b8a409ee0,47,49),(0x340f5cbfa368c78ff61e0,51,52),(0x1d0edf1678af5c7541e7c,51,56),(0x56745e2f38a5c0bde2c20,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t86 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N86

namespace W113Vega13.C12.N87
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t87.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4cf2764,0x2101100111000,[.raw 2 0x375f57f 36 0x1340203c23806873304a631022c142b022603c22301821f5a16281502fc0e140d0aad19]⟩,⟨2,0x200feb9,0x1101200111000,[.raw 2 0x177f57f 28 0x13402048d384b3332304b2f172b0d2a4b2801b41f3215321406d215]⟩,⟨2,0x2e63917,0x101101111200,[.raw 2 0x375d57f 13 0x12c19280126320b1909013102]⟩,⟨2,0x7118f57,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x5d3fb7c,0x1010010000112,[.raw 2 0x1df7fd7 8 0x131020128020b04]⟩,⟨2,0x2c6e6e5,0x1001010110201,[.raw 2 0x1f775fd 23 0xd2b072a012602ac230a1a78183c0e02c50f0136020304]⟩,⟨2,0xd65f296,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,0x4c4f4e,0x1001001011021,[.raw 2 0x1f7dd7d 10 0x1320203040135022204]⟩,⟨2,0x6ad2653,0x110102000110,[.raw 2 0x35dffd7 10 0x1360201370207020306]⟩,⟨2,0x4bc5b7,0x110102001110,[.raw 2 0x35dff57 10 0x1360203040137020704]⟩,⟨2,0x4b474db,0x1010010200110,[.raw 2 0x1df7fd7 14 0x138013401310223080128020b04]⟩,⟨2,0x24f552e,0x110100121100,[.raw 2 0x35df75f 17 0x1936012b012632223203190b0132020704]⟩,⟨2,0x2080c63,0x101101211001,[.raw 2 0x375dd7d 14 0x128020b04013801340131022308]⟩,⟨2,0x169eb98,0x101101111002,[.raw 2 0x375d57f 8 0x128020b04013102]⟩,⟨2,0xe2810,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x12daf2,0x110110120100,[.raw 2 0x35d77df 15 0x1935012b0126322219090132020304]⟩,⟨2,0x1388c95,0x2110110101100,[.raw 2 0x35d775f 8 0x12d020b04013202]⟩,⟨2,0x1bd798a,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t87.length) := [(0x7618c,0,0),(0xec74b,0,1),(0xec256,0,2),(0xebf01,0,3),(0xec221,0,4),(0xebe4c,0,5),(0xec0fd,0,6),(0xec16a,0,7),(0xebe2c,0,8),(0xec001,0,9),(0xebd35,0,10),(0xec031,0,11),(0xec107,0,12),(0x75f3d,1,1),(0xebd1f,1,2),(0xec113,1,3),(0xec1d0,1,4),(0xec501,1,5),(0xebe5c,1,6),(0xebf17,1,7),(0xec24b,1,8),(0xec0f6,1,9),(0xec4de,1,10),(0xebe82,1,11),(0xebdbe,1,12),(0x75e28,2,2),(0xec2f9,2,3),(0xec3e5,2,4),(0xebea7,2,5),(0xec485,2,6),(0xec4fa,2,7),(0xec193,2,8),(0xec25c,2,9),(0xebffd,2,10),(0xec599,2,11),(0xec56d,2,12),(0x760db,3,3),(0xec06c,3,4),(0xec1c7,3,5),(0xec1b7,3,6),(0xe97e30c6,3,7),(0xec1ba,3,8),(0xec1ab,3,9),(0xec17b,3,10),(0xb5daf7fd,3,11),(0xec187,3,12),(0xda0951d,3,13),(0x4c0e06a,3,15),(0xc36625d,3,16),(0x20a536e5,3,34),(0x2d24bcc0,3,39),(0x204e80e,3,41),(0x60bb8d6,3,44),(0x75fd0,4,4),(0xec014,4,5),(0xebede,4,6),(0xec001,4,7),(0xec138,4,8),(0xec100,4,9),(0xec47a,4,10),(0xec1f4,4,11),(0xebf4e,4,12),(0x7619b,5,5),(0xec35f,5,6),(0xec097,5,7),(0xec214,5,8),(0xec17b,5,9),(0xebbe3,5,10),(0xebe9f,5,11),(0xec48e,5,12),(0x75fa2,6,6),(0xec179,6,7),(0xec02f,6,8),(0xec16e,6,9),(0xec726,6,10),(0xebdf0,6,11),(0xec102,6,12),(0x3db4cac,6,43),(0x7639b,7,7),(0xebc0f,7,8),(0xec167,7,9),(0xec485,7,10),(0xebe11,7,11),(0xec4b1,7,12),(0xc7fbded0,7,40),(0xf88e9c0,7,47),(0x10d60aa3c,7,49),(0x2ddbce5b,7,54),(0xfdfa6adb,7,55),(0x763ca,8,8),(0xec195,8,9),(0xebfb5,8,10),(0xec5e3,8,11),(0xebdac,8,12),(0x7609b,9,9),(0xec156,9,10),(0xec15c,9,11),(0xec164,9,12),(0x30656429,9,13),(0x4b49a76,9,14),(0x2127542b4,9,35),(0x3ed8f70,9,38),(0x11ae1e4c,9,47),(0x9aa1ed0,9,49),(0x8b57a13b,9,50),(0x786d9bec,9,55),(0xb26501f1,9,56),(0x75be7,10,10),(0xec4cc,10,11),(0xec7a0,10,12),(0x2fbe4c5,10,43),(0x763f0,11,11),(0xebd90,11,12),(0x1c870dc,11,44),(0x1f60679,11,52),(0x75fad,12,12),(0x99fe3e,13,24),(0x6a3eb,13,38),(0x4cfc0e,13,43),(0xd2241f,14,43),(0x52fb11,14,44),(0x20c43bc6,14,52),(0x1541c7d1,14,56),(0x2e2301,17,44),(0x33dc69,21,43),(0x121e28,23,43),(0x626dc7e,24,29),(0x167b0455,24,35),(0xe25b211,24,39),(0x1d4e2625,24,49),(0x4be68b5d,24,52),(0xf84000c,24,56),(0x1b391d76,27,56),(0x2af0fc,29,43),(0x1c4bf401,31,52),(0x177157,33,43),(0x6a336d0e,35,47),(0x50f919a8,35,54),(0x5232738d,35,56),(0x175605,38,43),(0x1e5072,38,44),(0x23b33d8,38,56),(0xf246c,43,49),(0x2f58cfe,43,50),(0x104ccfb,43,51),(0x38f8752,43,55),(0x4b094,44,44),(0x903173a,44,49),(0x1d6dcee,44,52),(0x2a2cf82,44,54),(0x3286b45,44,55),(0x173b5cb6,45,56),(0x3f585d4,46,52),(0x86c73627,52,55),(0x117babaf,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x8f9f4,![10,19,-27,0,-17,40,-2,-1,3,0,-9,-38,-10]),(0x1df7c1b,![1,-2,2,0,-2,0,-3,-1,1,0,4,-1,0]),(0x138d3d,![15,-16,15,0,-17,4,-34,-14,8,0,40,-10,-3]),(0xca25a,![6,-11,12,0,-1,-1,12,40,-39,0,15,-25,15]),(0x2f31ce,![6,-6,15,0,3,-23,-14,6,18,0,9,40,-15]),(0x1a9dd,![8,-20,15,0,-8,26,-8,6,-8,0,40,-16,-33]),(0x10120a,![29,4,9,0,-22,-8,-38,35,-21,0,7,-6,40])]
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
theorem conclusion : AffineWireTree.Solves t87 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N87

namespace W113Vega13.C12.N94
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t94.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x8e36434860a107cbf8,0x2010010000111,[.raw 2 0x3df7fd5 8 0x131020130020b04]⟩,⟨2,0x35af5fa20e427aaf80,0x2110010000111,[.raw 2 0x35f7fd5 8 0x131020b04013002]⟩,⟨2,0x220c2e83c6d75a1d5c8,0x1010010000112,[.raw 2 0x1df7fd7 8 0x131020128020b04]⟩,⟨2,0x70f1d8496c471055f8,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x1ab4f87ecfb2b7e9ab8,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x9c953925d6b6459fc0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013602]⟩,⟨2,0xb9d6c17852fbda570,0x2001101111000,[.raw 2 0x3f5d57f 8 0x130020131020b04]⟩,⟨2,0xa51bb3aac9670128e0,0x110110201100,[.raw 2 0x35d7f5f 30 0x13202323719314b30192e032c042b022a64230a1d0a190a130a12019619]⟩,⟨2,0x9cf11737ea507eee98,0x210110101100,[.raw 2 0x3dd775f 6 0x13202012e02]⟩,⟨2,0x6b64d82b5b2dad341c,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13802013602]⟩,⟨2,0x52c6069959f2331738,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x148c15910d8beadfa0,0x101101111002,[.raw 2 0x375d57f 8 0x128020b04013102]⟩,⟨2,0x1d7514c956942fb22c,0x1001110121000,[.raw 2 0x1f5777f 34 0x1380201c83601c83301c82e0e2c132b03291e2101be20321d1e1c6e0e1e0d05ee19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t94.length) := [(0xb62e18e269f0e7dc1f0,3,16),(0xdd24b5441198891c0,3,41),(0x1041fe2de83990e7510,9,13),(0x6d6bf55c3d46f6a320,13,14),(0x160db8d1331df22d0,13,24),(0x15abd2de80c39cb38,13,38),(0x3e9aa61ce3e55b9b58,13,43),(0x27291949bf928ef620,13,44),(0x1a50610b1d5493628c8,13,53),(0x18c4ba89f73895b518,14,38),(0x1ecf158745b01e69e8,14,43),(0x153257c0682db0a5780,14,55),(0x1994c445f4297986c0,15,43),(0x12974b0428e73385de,16,44),(0x51a7f8bad6f23aa7c0,17,44),(0x3f81737e3d42a11943c,17,56),(0x8ba4db5ba7546844ef0,18,36),(0x2c34b058ca0c5ca0e0,18,43),(0x2b64bb65168b8841a70,18,56),(0x185292b69fb9ec96d8,20,43),(0x1f609402b29da56ed0,22,36),(0x24d5eccc425a611110,22,49),(0xe55a620346f0a45088,22,55),(0x1cc44e4fb27d409a01c,22,56),(0x24b4e528ddfe365bb90,23,35),(0x8c4e1df91606cf7c0,23,43),(0x122f9216fbac487f64,23,44),(0x3866da8da8fc3f22e20,23,55),(0x1017d5fdc188795d20,24,43),(0x39411a7febf9062da,24,44),(0x521b55f22d493056908,24,49),(0x1b2a2cd32d28aab1018,24,55),(0x12f4807700ced2c6fd4,24,56),(0x3451b06eca5f538300,25,35),(0xf99cd41b407a2d46f0,25,48),(0x14baef1a6e24cf9fc28,26,55),(0xc24be25b8b6495ad80,27,29),(0x2fb763c6f4fa8d5f300,27,49),(0x3c1fb46e866ea96ee48,27,55),(0x1cc7bd6bd61050d9f0,29,31),(0x26be475ece071ab5de0,29,40),(0x7a6bf603714c41f26,29,44),(0xb4896cd92146c840b0,30,35),(0xcf35910cae4365d440,30,40),(0x112dd9c58ceccd3c80,31,31),(0xf4eda043d4a0c9f90,31,43),(0x6ad164c9089b0457a,31,44),(0x167cc3d3b60a9b8cd58,31,50),(0xec53230f8757c993d8,31,55),(0x9bfe9f815c083df4f8,32,52),(0x3653037a8af2f53e218,32,53),(0x21aff1afe34553b150,32,54),(0x18a0efa27baff1c40,35,38),(0x39c8c85aa64c8a0f648,36,40),(0x4080221b19209d658,38,38),(0x39d4ea064342e3acc,38,43),(0x28fc8019a4bafd09b,38,44),(0x46ea02d4e6cd5d0c34,38,54),(0x4df924a9afa410af130,39,50),(0x10c4ba5195b2e37eec,40,41),(0x1ec62dfb5bd5a3ab9,41,44),(0x46657b51ef5919a624,41,50),(0x3a5a6980aef2a216c,42,44),(0x1453119962edc3d2e8,42,49),(0x449406443452663b00,42,50),(0x3cb796ebd47b13eea0,42,56),(0x5f63f7bcd40e6c78,43,43),(0x1a69bc7cf77bfd4a78,43,49),(0x2da46da11a63febcb8,43,52),(0x12901a0e9911f760b,44,44),(0x21ce9925175391cc79,44,48),(0xdc58fa4dcc55457168,44,49),(0x32a33f2672d8c923014,46,46),(0x2e6b0fd97fa33a5b40c,46,48),(0x73c7c86fded896eaa94,48,56),(0x12df9919ab314c1d18c,49,49),(0x900fadbc1273993970,49,50),(0x2b721253b91db2e5df8,49,53),(0x6fba87d2a863056280,54,54)]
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
theorem conclusion : AffineWireTree.Solves t94 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N94

namespace W113Vega13.C12.N95
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t95.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,92345,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x1ced8,0x210110101100,[.raw 2 0x3dd775f 6 0x13202012e02]⟩,⟨2,16168,0x110110201100,[.raw 2 0x35d7f5f 27 0x13202053819371e300f2e012c022b012a14230a22021904133717]⟩,⟨2,0x2917b,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x33c02,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x1ca2e,0x1010010000112,[.raw 2 0x1df7fd7 8 0x131020128020b04]⟩,⟨2,47293,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,76676,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813013802]⟩,⟨2,48646,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013602]⟩,⟨2,36832,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12e02013202]⟩,⟨2,6764,0x110012000111,[.raw 2 0x35f7fd5 6 0x13602013002]⟩,⟨2,59208,0x110001000211,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t95.length) := [(7410,0,0),(15343,0,1),(14983,0,2),(15942,0,3),(14480,0,4),(15658,0,5),(15022,0,6),(15300,0,7),(15541,0,8),(15037,0,9),(15048,0,10),(15202,0,11),(16312,0,12),(8045,1,1),(15084,1,2),(15302,1,3),(14043,1,4),(15279,1,5),(14821,1,6),(14913,1,7),(15990,1,8),(14770,1,9),(15403,1,10),(15243,1,11),(14909,1,12),(7728,2,2),(14984,2,3),(15538,2,4),(15132,2,5),(15508,2,6),(15324,2,7),(14490,2,8),(15317,2,9),(15553,2,10),(15445,2,11),(14004,2,12),(7977,3,3),(14911,3,4),(14562,3,5),(15643,3,6),(15063,3,7),(14926,3,8),(14191,3,9),(15457,3,10),(15143,3,11),(15325,3,12),(0x4c555,3,13),(0x99faf,3,16),(73755,3,29),(0x2b805b,3,36),(0x275bd,3,43),(0x15283e,3,46),(7985,4,4),(15010,4,5),(15773,4,6),(15872,4,7),(14498,4,8),(15711,4,9),(15550,4,10),(15092,4,11),(15124,4,12),(7336,5,5),(14805,5,6),(14809,5,7),(16090,5,8),(14937,5,9),(15014,5,10),(14936,5,11),(15408,5,12),(7820,6,6),(15313,6,7),(14090,6,8),(15040,6,9),(15048,6,10),(15200,6,11),(15425,6,12),(7379,7,7),(14801,7,8),(15089,7,9),(14896,7,10),(15812,7,11),(14996,7,12),(0x1251e7,7,35),(0x3ece40,7,56),(8123,8,8),(15444,8,9),(14489,8,10),(14693,8,11),(15660,8,12),(7872,9,9),(15059,9,10),(15219,9,11),(14801,9,12),(0x2fea93,9,36),(7225,10,10),(15130,10,11),(15860,10,12),(6810,11,11),(15726,11,12),(40268,11,44),(6992,12,12),(0x2a648,12,44),(0x6be07,13,24),(380,13,43),(0xc5300,13,56),(18809,14,43),(12484,14,44),(0x69647,14,55),(0x78cd5,16,40),(0x40c46,18,36),(18685,18,43),(15698,18,44),(73223,18,55),(0xb0e68,23,55),(0x354a7,24,24),(0xc83bb,24,34),(0x56707,24,49),(0x2d534,24,51),(0x1d531,27,55),(8638,29,31),(0x2a0c7,29,40),(11881,29,43),(30157,29,49),(0x339c2,29,53),(0x2bf3f,29,56),(0x5a9a2,31,34),(911,31,43),(2285,31,44),(0x57eab,31,50),(0x82fe9,36,40),(19819,36,44),(0xbc390,36,50),(0x91ed9,36,56),(70855,37,43),(9203,37,44),(0x2f4ec,37,50),(1520,38,43),(16438,38,50),(50567,38,53),(0x9c2d5,39,50),(1926,43,43),(10436,43,46),(22667,43,49),(38538,43,52),(37356,43,53),(1341,44,44),(49563,44,49),(40037,44,50),(10396,44,53),(41524,44,56),(3618,45,50),(94523,45,53),(39131,46,48),(0x6faeb,47,53),(0x5c8ad,48,53),(0x940bd,49,49),(0x10fbc7,49,50),(73764,49,55),(0x5fac2,50,50),(3628,50,55),(0x6bdc4,50,56),(59262,53,53),(0x13ff59,53,55),(0xa1a59,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(605,![25,24,-24,1,-26,16,-27,-15,40,-11,-9,-8,11]),(1278,![8,-4,-3,-7,-12,-5,7,24,4,0,22,-40,-9]),(282,![17,8,-4,40,-10,-11,17,-1,-20,-33,8,3,10]),(1362,![8,-9,16,-18,3,-40,3,-12,22,-17,4,5,7]),(61607,![1,-1,-2,0,0,1,1,0,1,0,2,3,-4]),(453,![14,-15,-23,-1,2,6,12,-3,13,-2,24,29,-40])]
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
theorem conclusion : AffineWireTree.Solves t95 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N95

namespace W113Vega13.C12.N96
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t96.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x67f5581b69d5cf4c392c,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x107e65616a432dda774ba,0x1000100111200,[.raw 2 0x1fdf57f 12 0x13701330130060136020904]⟩,⟨2,0x14c664edff37b1756837c,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x19a336c9e413a5e2dbb22,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1320131012e06012802]⟩,⟨2,0xaae7a1c459a3c8a064f0,0x210110101100,[.raw 2 0x3dd775f 6 0x13202012e02]⟩,⟨2,0x2394f2c754669aa21a58,0x110110201100,[.raw 2 0x35d7f5f 36 0x13202323302933102c530192e0d2c022b04d82301821d01821914150a1301821205bc19]⟩,⟨2,0x3b02938952231aefe27a,0x1001100111200,[.raw 2 0x1f5f57f 19 0x19373230192f012c012632223203320f013602]⟩,⟨2,0x4ee13bcea2873b29465a,0x1010010000112,[.raw 2 0x1df7fd7 10 0x131020132012e012806]⟩,⟨2,0x2883e4ec4a5cf766ba90,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12e02013202]⟩,⟨2,0x555134e85913fac87622,0x1001001210011,[.raw 2 0x1f7ddf5 36 0x323302933102c530192e0d2c022b04d82301821d01821914150a1301821205bc19013202]⟩,⟨2,0x145c15ff53068e8de6a0,0x101101111002,[.raw 2 0x375d57f 10 0x132012e012806013102]⟩,⟨2,0x40b3067b0492f1dca8b8,0x101101111200,[.raw 2 0x375d57f 15 0x1932192e012c19280126190b013102]⟩,⟨2,0x34e879625d912adc5d4,0x101101010201,[.raw 2 0x375ddfd 12 0x13701360130020908013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t96.length) := [(0x39dde23a20a287ce6f32c,3,16),(0x1bd223536cd8295c78468,3,19),(0x41056c87c2585c15d679c,3,25),(0xea7504627bf291e837c8,3,26),(0xf68160e6c9c35c66610c,3,30),(0x52deed6d7d830863e9d9c,3,33),(0x23fcccb5f5a920dec08,3,41),(0x3f790e05d5ce4b05e608,3,43),(0xf7db7308f62cae21b92c,3,44),(0x3b4bcfc19d0d41243eee,11,43),(0x1091eeee9bf30ab0f072,13,38),(0x7570dc93f271c86feb80,14,53),(0xc522910481691eb7bed0,15,55),(0x3a17304b2882be8f96a58,16,35),(0x5bfde238634c455d192,16,43),(0x13538ba1eae0025accce8,16,48),(0x1af6e3388e92a95209750,16,55),(0x78c7fa422aba8e4635c0,18,34),(0x1b693a165a4edfcd208c,18,39),(0x12ae3b880d674de15a8ca,18,48),(0x80a0a36c0902adf54ae4,21,53),(0x9349e6c72829057a08,22,25),(0x725ac47ae1d7dc04c976,22,39),(0x151fd8642c120dd4a36a6,22,49),(0x1914d09fc18fa3f673ac6,22,52),(0x7662c70a0628922ddec4,23,35),(0x1e62ab0cbc1b4d98dbd58,24,35),(0xbbb6fee9e481d7aa822,24,38),(0x81597c8c3f4419470a6,24,44),(0x22e2fcf200472e491c4c2,24,48),(0x2a056e940fc410718728a,24,49),(0x1c220a0b57e0fba74c26e,24,51),(0x26c7a0dc1f8b79aa9312c,25,35),(0x41a096b5b6d45ffeec00,25,37),(0xb7de99dddf371bffeaca,25,40),(0x1fcccca4b86f0771749fc,25,48),(0x385f544afa9f54bb1d12e,25,49),(0x531db1a3e8a51651b87c,26,35),(0x44a815a29c88549f5a24,27,37),(0x1e1d055582ffed24150de,28,53),(0x50d7edd7a78a8fcc667c,29,31),(0x887b3be56c0607801436,29,55),(0x1c7463e6505608521514,31,31),(0x1c6b7c10811a7a2e55610,31,35),(0xcd3f370e9912b9e730e4,31,39),(0x1a4c619a6f1d0d425b48,31,40),(0x7b08bffffdba3b329b32,32,53),(0x298298c3ba1afff7cae2,34,45),(0x1c899647b978a4a93fb20,37,40),(0xcf37216ee9a7b391e408,37,44),(0x1f2907d5a8cfff8d4b0,38,38),(0x36a1acdab8d2cb805b4,38,43),(0x1a0609e31dce6cb7c923a,39,40),(0x1673e57711c737af83b2,39,42),(0x113d3a89788db9f8afb11,39,45),(0x4d7acb02a6737e5fd4467,39,50),(0x701c2d166b0797450734,40,41),(0x1722dc629a19740cc510,41,48),(0xe984115a26e20a275a5,42,50),(0x1d2ef5e2cbd703530d16,43,45),(0xaa27f43f4bb40fb5cfbf,43,46),(0x6d6fd21eedf2d543b1a9,43,48),(0x5d113a61028843c5f526,43,55),(0x598239693d1049c3b0f,44,44),(0x4c77d8ba768720bf6268,44,45),(0xe39a5cb0b499f427f2c6,44,46),(0x145ad17d101da4802a84,44,49),(0xd792981e40f5670532a,44,50),(0x7c27803643a99ed21a5,44,53),(0x3ccb98a84e5c36b6a191,44,55),(0x383decd4c930af144ba9c,46,48),(0x40c97b7dfe27ed387c53e,48,52),(0x6c5d1c3ba2a4fa815570a,48,53),(0x509d980fc95301a1ac7ec,49,49),(0x30a7a8c14973754dd1fd,49,50),(0x66c4ee6827ae6eefbac41,49,53),(0x5308805dfa8c3ba31a73f,51,55),(0x3635ea3d506eeb0b40f35,54,54)]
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
theorem conclusion : AffineWireTree.Solves t96 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N96

namespace W113Vega13.C12.N97
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t97.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x18b72a64cbdc3fb74d0,0x2001100111000,[.raw 2 0x3f5f57f 10 0x136020131020b020606]⟩,⟨2,0x902da4c05cfdd334f98,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13602032c032b022a022902261925321f7d0f]⟩,⟨2,0xcbc4609d4aa3a6aa758,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13602492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115]⟩,⟨2,0x79854f9600149859588,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x9274f8eed0582698ce0,0x1010010000112,[.raw 2 0x1df7fd7 8 0x131020128020b04]⟩,⟨2,0xbe59f22febf7dfb35d0,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x2883460f730f93d93c0,0x110110201100,[.raw 2 0x35d7f5f 36 0x13202323302933102c530192e0d2c022b04d82301821d01821914150a1301821205bc19]⟩,⟨2,0xa1f9da3ef003248e68,0x210110101100,[.raw 2 0x3dd775f 6 0x13202012e02]⟩,⟨2,0x2408cc8e31c5575c370,0x110110101200,[.raw 2 0x35d777f 30 0x1320208b330332c312b282128172815281414123c1103c20e3c0d09fb17]⟩,⟨2,0x75af26870af8d32f090,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12e02013202]⟩,⟨2,0x63dcf6c56a698c1cab8,0x1001001210011,[.raw 2 0x1f7ddf5 36 0x323302933102c530192e0d2c022b04d82301821d01821914150a1301821205bc19013202]⟩,⟨2,0x787602e92a8099d4b10,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x3e5bed7a5f826de2c38,0x110211000111,[.raw 2 0x35f5fd5 19 0x32c032b022a022902261925321f7d0f013602]⟩,⟨2,0x8501eb199cc2717678,0x2110011000111,[.raw 2 0x35f5fd5 10 0x131020b020606013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t97.length) := [(0x10b5c535ab241119c660,3,16),(0xc13bfe528765c467b60,3,18),(0xbfa9970199177ab36a0,3,19),(0x1d1f1461f393d9939230,13,14),(0xe56fed7f193522aab8,13,38),(0x18d68b3503e4cfbdddc0,13,40),(0x212f9b36dc2e4f57338,13,43),(0x1a39115f27e1cc9dc08,14,25),(0x2c4151c0c5cdb406cf8,14,29),(0xb63cd3face1b670e24,14,43),(0xfc51fe22250fb000b0,14,44),(0x188ca9ecc9c8ae443618,15,35),(0xf2db59f40f5a0c4df8,15,43),(0xa074cc7b89e605fb7c,15,44),(0x237901d56334c00700,15,50),(0x1c288590fff3386f28,16,43),(0x2c182518ef21558538,16,50),(0xb549c95f07675533de,17,43),(0x485c2415d391e2f6ad8,17,46),(0x1d7d0d79ac813cca6328,17,54),(0xf9545463bb1e540ffa,18,43),(0xd2c5ee3592b99f6ba,18,44),(0x7ac97fc13de891c9e18,18,46),(0xc860785fc21943888b8,18,51),(0x89b3d0d77e03beb07b8,18,52),(0x67a41c8bee7b783570,21,25),(0xcaf05169cd8d9d6bc28,21,52),(0x5cd6a798c1189a211c8,21,53),(0x4b37e68d0432ccefbb0,22,25),(0x53ad488b09ecec7fc8,22,49),(0x28975a522d6267f2040,24,32),(0x32f2616e44ca9f79dc60,24,49),(0x3fd32b6d3e72616f528,24,51),(0xd5bffd9904a2fce4a4,25,38),(0x1d5226da51309ec84b88,25,40),(0x40f22a1d156a3fe9a0,25,44),(0x657a61cd717603dd0a0,25,52),(0x5154923e321b6ecd78,26,35),(0x6c70de03243e39bd0,26,43),(0xcae21b03b39b9f4a2f8,26,49),(0x1832326556785b8a92b8,26,51),(0x522c23d1c6ef91805a0,27,29),(0x2bd58ebf80884e429e0,27,32),(0xeede37adcdcec659798,27,39),(0x1ccb1bbc7b235c07098,27,49),(0x3e8022cc824f8fc348,28,43),(0x40941bbaca9be65e4,29,38),(0x138f115555e8c0818320,30,31),(0xc53a5b5e5abcc790838,30,40),(0xbae1ca214da2e3f5cb0,31,32),(0x20c7df16402e7324b20,31,40),(0x212f7befb4fae6db884,31,43),(0x29847d81345ade33e770,31,51),(0x1075b878835cbb2e598,31,54),(0xa9e9f09d763cba82a8,32,43),(0x114ab0c088ad651bda38,32,50),(0x1712a4328e7b0ab99b00,32,53),(0x2cc5ae301cfa2916fd8,33,35),(0x2d71556530515751a0,33,43),(0x8b1899984ff78afd960,35,38),(0x3545bf6ce6b9457e1a8,35,41),(0x2e95525d4c0d7b033fc,35,42),(0x4e8488b51baa19cf73e,35,44),(0x3278c357bf7e64a9cc,38,38),(0x1d59383f2f02c168cd,38,43),(0x47817b3a146407fb9f,38,44),(0x2245f023cd55474f46c,38,53),(0x206cf91a9f8f988f29c,38,54),(0x3797473f70ad337ac5a,40,41),(0x338bdff0778c634f2b,42,44),(0x275a2e323a10bc69260,42,50),(0x487ae3aab6d1a7e6e2,43,53),(0x7156da2269436a4501b,44,46),(0x2ef000fe22dd5e8a562,44,49),(0x2066e1385d62747d8a,44,51),(0x275700d7417305b120,44,54),(0x1b9981a87e780e7509ac,49,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t97 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N97

namespace W113Vega13.C12.N100
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t100.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,36678,0x101101111200,[.raw 2 0x375d57f 15 0x1932192e012c19280126190b013102]⟩,⟨2,71542,0x2001101111000,[.raw 2 0x3f5d57f 10 0x1300201320131012e06]⟩,⟨2,0x18ade,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,58179,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x32804,0x1010010000112,[.raw 2 0x1df7fd7 10 0x131020132012e012806]⟩,⟨2,0x25990,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1320131012e06012802]⟩,⟨2,25688,0x2010010000111,[.raw 2 0x3df7fd5 10 0x1310201320130012e06]⟩,⟨2,28512,0x210110101100,[.raw 2 0x3dd775f 6 0x13202012e02]⟩,⟨2,58467,0x110110201110,[.raw 2 0x35d7f57 23 0x19343732012c32220c1e0c1d021a0c1055110135020904]⟩,⟨2,11007,0x1001001210011,[.raw 2 0x1f7ddf5 29 0x19360196357d307d2e0c2c062901263c1c3c193c160a1303c217013202]⟩,⟨2,0x246fb,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12e02013202]⟩,⟨2,98745,0x1001110121000,[.raw 2 0x1f5777f 32 0x1370232351933192e0b2c092b32235a201e1f141d1e1c14103c0e3c0d02de1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t100.length) := [(16609,0,0),(34068,0,1),(33707,0,2),(33629,0,3),(33412,0,4),(33248,0,5),(32306,0,6),(32825,0,7),(32941,0,8),(33450,0,9),(32921,0,10),(34375,0,11),(33697,0,12),(16118,1,1),(32627,1,2),(32361,1,3),(34004,1,4),(33280,1,5),(32744,1,6),(32817,1,7),(33795,1,8),(32871,1,9),(33387,1,10),(34541,1,11),(33587,1,12),(16186,2,2),(32576,2,3),(33139,2,4),(34028,2,5),(34115,2,6),(34653,2,7),(33712,2,8),(33869,2,9),(33746,2,10),(32488,2,11),(33134,2,12),(16748,3,3),(33615,3,4),(33614,3,5),(33685,3,6),(33701,3,7),(33664,3,8),(33161,3,9),(33478,3,10),(33636,3,11),(33812,3,12),(33038,3,43),(0x1f7798,3,50),(0x2a3a55,3,53),(0x797416,3,55),(16190,4,4),(33910,4,5),(34442,4,6),(34528,4,7),(33894,4,8),(33678,4,9),(33317,4,10),(31705,4,11),(32980,4,12),(16341,5,5),(32873,5,6),(31989,5,7),(33373,5,8),(32665,5,9),(33325,5,10),(34204,5,11),(33407,5,12),(17222,6,6),(34401,6,7),(31656,6,8),(34419,6,9),(34501,6,10),(33113,6,11),(32835,6,12),(16388,7,7),(32413,7,8),(32869,7,9),(34492,7,10),(33416,7,11),(32455,7,12),(6129,7,38),(16306,8,8),(33783,8,9),(32810,8,10),(34875,8,11),(34078,8,12),(16326,9,9),(33938,9,10),(32790,9,11),(32576,9,12),(0x1f34f9,9,13),(0x4c459,9,30),(0xe5113,9,53),(0x4643b9,9,55),(16999,10,10),(32084,10,11),(32802,10,12),(16161,11,11),(33938,11,12),(82298,11,43),(0x1d45a5,11,53),(0x28aece,11,54),(16958,12,12),(0x38b75,12,44),(61457,13,24),(0xa835d,13,50),(0x617db,13,54),(91401,15,50),(10466,16,43),(0xed2d8,16,50),(0x5987d,16,54),(17918,18,55),(0x3f1bb,22,35),(11358,22,53),(17297,22,55),(0x6f9f2,24,49),(0x2dc17,25,53),(1660,25,54),(4052,27,38),(0xa90f9,27,51),(55320,29,29),(0x19299,29,31),(0x9f55a,29,40),(5960,29,43),(3376,29,44),(0x7a157,29,50),(0x312e9,29,54),(34088,31,34),(0x7fe6b,31,35),(4980,31,38),(54879,31,48),(89768,31,50),(0x2033b,31,51),(0x5b073,31,54),(17194,32,50),(0x19712,34,44),(0x2d2be,34,53),(0xa91c1,34,54),(0x8e3c1,35,49),(0x6dd92,35,53),(11246,37,43),(39762,37,44),(0x9920e,37,55),(713,38,38),(1888,38,43),(3909,38,44),(0x167c76,39,50),(51337,43,49),(24657,43,50),(30453,43,51),(45002,44,46),(24365,44,47),(13054,44,49),(40382,44,55),(0x261dd,45,55),(0x45a8d,46,46),(0x48ecd,47,49),(0x3aebd,47,55),(0xb7dc1,48,55),(0x30225,49,49),(0x100fc1,49,54),(79373,50,50),(0x8389e,53,54),(0x2fa481,53,55),(0x3c855,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(711,![17,13,-18,2,-14,12,-40,-28,23,-14,-30,27,25]),(614,![13,17,-18,-2,-36,22,16,27,27,1,-12,-40,0]),(1120,![20,-16,2,-8,4,-21,22,-27,29,-40,8,-8,-16]),(189,![12,-5,-16,40,4,-4,16,11,-14,-16,-2,5,17]),(3486,![5,-40,-29,-20,11,14,2,16,11,8,8,14,9])]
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
theorem conclusion : AffineWireTree.Solves t100 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N100

namespace W113Vega13.C12.N101
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t101.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,11706,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,76133,0x210110101100,[.raw 2 0x3dd775f 6 0x13202012e02]⟩,⟨2,76588,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1320131012e06012802]⟩,⟨2,71316,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,82997,0x110110201110,[.raw 2 0x35d7f57 23 0x19343732012c32220c1e0c1d021a0c1055110135020904]⟩,⟨2,0x2c653,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x304cf,0x1010010000112,[.raw 2 0x1df7fd7 10 0x131020132012e012806]⟩,⟨2,0x24869,0x1000110111200,[.raw 2 0x1fd757f 31 0x7d3564344b32042c012b01c8240a1f0a1e6e180a10320f02f7170137020904]⟩,⟨2,18155,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12e02013202]⟩,⟨2,65093,0x1001001210011,[.raw 2 0x1f7ddf5 29 0x19360196357d307d2e0c2c062901263c1c3c193c160a1303c217013202]⟩,⟨2,59299,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020137020704]⟩,⟨2,9421,0x101101111200,[.raw 2 0x375d57f 15 0x1932192e012c19280126190b013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t101.length) := [(6576,0,0),(14670,0,1),(15738,0,2),(14613,0,3),(13439,0,4),(14221,0,5),(14790,0,6),(15198,0,7),(13493,0,8),(14756,0,9),(14658,0,10),(14964,0,11),(14852,0,12),(6975,1,1),(13898,1,2),(14337,1,3),(14703,1,4),(14201,1,5),(14442,1,6),(14830,1,7),(14365,1,8),(14526,1,9),(14674,1,10),(14854,1,11),(14278,1,12),(6298,2,2),(14242,2,3),(14538,2,4),(14741,2,5),(14610,2,6),(14970,2,7),(14324,2,8),(14445,2,9),(14996,2,10),(14430,2,11),(14395,2,12),(7185,3,3),(14553,3,4),(14367,3,5),(14353,3,6),(14329,3,7),(14402,3,8),(14376,3,9),(14347,3,10),(14363,3,11),(14380,3,12),(0x5b7c3,3,13),(0x215f4,3,15),(1627,3,43),(0xa0f3f,3,49),(53445,3,51),(0x1257da,3,52),(6712,4,4),(15215,4,5),(15284,4,6),(14704,4,7),(14287,4,8),(14841,4,9),(14471,4,10),(13881,4,11),(14280,4,12),(6723,5,5),(14326,5,6),(14039,5,7),(15042,5,8),(14876,5,9),(14461,5,10),(14333,5,11),(13873,5,12),(6174,6,6),(12690,6,7),(16195,6,8),(13521,6,9),(13894,6,10),(13054,6,11),(14743,6,12),(6758,7,7),(14186,7,8),(0x301cfd,7,9),(13902,7,10),(14744,7,11),(15503,7,12),(0x5a802,7,35),(0x2ae0b,7,37),(0x90742,7,47),(0x255915,7,53),(0x2b63ca,7,55),(6902,8,8),(14908,8,9),(13441,8,10),(15597,8,11),(13356,8,12),(6503,9,9),(13386,9,10),(14324,9,11),(14567,9,12),(28712,9,13),(0x1badaa,9,37),(0x2a99d9,9,39),(0x12dacc,9,45),(0xb45fb,9,48),(0x3a72c3,9,49),(0x92c66,9,51),(0x14debe,9,52),(6756,10,10),(15408,10,11),(14990,10,12),(0x60602,10,24),(5450,11,11),(14616,11,12),(87308,11,44),(7250,12,12),(43118,12,44),(63163,13,50),(0x18fb5,15,54),(4562,16,43),(0x7366d,16,50),(52247,16,55),(17414,17,54),(0x1b2e0,18,29),(0x8ea6c,18,34),(4811,18,44),(47167,18,54),(0x8ad24,19,54),(7939,20,43),(9429,23,54),(0x2c7e1,24,35),(9771,24,38),(9123,24,43),(64948,24,49),(0x6190c,24,51),(0x22b43,24,53),(62119,27,51),(0x18725,29,31),(7017,29,43),(3316,29,44),(0x87ac0,29,50),(0xa6ac3,29,55),(0x1a205,30,50),(0x29679,31,34),(0x8018e,31,35),(0x21dab,31,54),(0x1d28e,33,54),(603,34,38),(0x8163e,34,53),(0x8a263,35,49),(0x195691,36,50),(21292,37,43),(67377,37,44),(2648,38,43),(159,38,44),(45517,39,50),(2704,41,50),(12547,43,45),(3561,43,49),(74123,44,49),(554,44,50),(25251,44,55),(0x9c177,46,53),(0x12c72b,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(11732,![3,2,-3,0,-4,4,2,1,1,0,0,-3,-2]),(525,![5,14,-10,0,-1,22,-28,-40,20,-26,-20,10,18]),(440,![7,-4,0,0,11,-23,-26,-4,40,11,24,-39,-2]),(2843,![18,23,29,0,-18,-19,-15,14,-27,-40,6,-21,14]),(873,![3,14,-29,0,-37,29,19,24,3,14,22,-40,-3]),(121,![7,-15,16,0,8,-40,4,11,18,18,21,-24,-20]),(1751,![10,-10,3,0,12,14,-33,-10,13,-20,-10,-40,11]),(1800,![28,-36,-40,0,22,4,6,15,2,-11,13,16,0]),(280,![24,9,18,0,-14,-20,-14,31,-40,-26,16,-2,23])]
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
theorem conclusion : AffineWireTree.Solves t101 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N101

namespace W113Vega13.C12.N106
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t106.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6e981bbe40935475f4,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0xb9275772e0801595c6,0x110110201110,[.raw 2 0x35d7f57 23 0x19343732012c32220c1e0c1d021a0c1055110135020904]⟩,⟨2,0x23925d655207b9831a4,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x18bff948d3ce154c0a,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x105aae3ee93df0e58c,0x2010110100100,[.raw 2 0x3dd77df 12 0x1360131013006012e020304]⟩,⟨2,0x409f0d8558131b94fe,0x210110101100,[.raw 2 0x3dd775f 6 0x13202012e02]⟩,⟨2,0x227a0c58ae7ba2348a,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12e02013202]⟩,⟨2,0x130d24e3c0888a38f1c,0x1010010201110,[.raw 2 0x1df7f57 10 0x133020136012e012806]⟩,⟨2,0x1b5dc297d715969661c,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0xb505231e263feb8226,0x1000110110200,[.raw 2 0x1fd75ff 36 0x19390196360196351931082c022b0229032602de240a19018218320d02f719013a020904]⟩,⟨2,0xb69940692f0dc63d66,0x1001110110200,[.raw 2 0x1f575ff 19 0x32c032b022a02290226192532187d0f013a02]⟩,⟨2,0xd94e064001268ced04,0x1010010000112,[.raw 2 0x1df7fd7 8 0x131020128020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t106.length) := [(0x5097e5fbbf21f4689bc,3,16),(0x2c2f3d2619916dd4cac,3,29),(0xe410539c0eadb8af88,3,31),(0x4edcf28da004967cc4,3,38),(0x5d57e39821050147c7c,3,56),(0x2bba0557a5298cf5cd1c,7,35),(0x21647b270eacb925048,7,37),(0x106ec9efb24a2faa641e,7,58),(0x12585b65aeb041d873ce,9,37),(0x268d9266a52589e33e,9,38),(0x84e826ac46525134e2,9,45),(0xdde6b5208519d7db356,9,48),(0x227c1cff12eea1e680e,9,49),(0x86db3b3a281287fc80c,9,51),(0xaadaf7bcf403d8be18,9,53),(0x74a02a30862b9c0d58,13,24),(0x3ce8c756a1cfe613b0,13,38),(0x404f06f64b14d5baf6,16,44),(0x232d148d04207ccb15a,16,50),(0xd255676c8895251e02,18,57),(0x154d1ffaca5a2efdc8,20,44),(0x15f051935f9ac31a9c,22,49),(0x143d5fc6d08abbdaf3c,24,24),(0x161d1028545b7f4520,24,38),(0xad06c4f51fb30636a,24,43),(0x223cb1b13ad40910d04,24,49),(0x20aa51e64d765dde5c,24,51),(0x518db89bd816f7324,25,27),(0xe8d092edf706d48b58,25,40),(0xf9a9e2958c76336c8c,27,35),(0x6ed1164c147889f4ac,29,29),(0x16478f31913e2bccec,29,43),(0xc2a6e4faaadadd30,29,44),(0x944d16760dda4b19e0,29,48),(0x4442a7014a94abbce30,29,50),(0xea2b0504cf38ed748,29,53),(0xf065d4acf2cba2e68a,29,57),(0x10668076de639ca0c66,29,58),(0x442bcf58c6cf1a1c6e,30,54),(0x1bdbd652b94ce05c4c,31,40),(0x899316231ffeb05620,31,58),(0x1f5b958f93778928ed6,32,54),(0x4d5983f5f385d82950,34,43),(0x669585d055539301926,34,57),(0x7ada99fc17dcb4af642,35,52),(0x6fe4187518693aa747a,35,57),(0x6be3e7136b205726f2,37,44),(0x9ad190f28c1507f5594,37,52),(0x7b6c9cd96f2787642,38,43),(0x9d9673edbd5a5129f,38,44),(0x1d2c079d2b379b8bb5,38,50),(0x2592a26f0b2a71afa6c,39,40),(0x8fa1aa7bdd2a25fb9c6,39,47),(0x17e32bd37153158bcfd,40,49),(0x21ca8d6b8e79a7f516,42,54),(0x1637dd4d9db9ec65781,43,46),(0x3c77b10d26b97c6e4a,43,48),(0x6aac068041f49f61ad,43,49),(0x1561f94a04f8592af6,43,55),(0x30992e54cd0050235e,43,57),(0x1304edd53eafe5ca0,44,44),(0x198b70f6f5f1a95acb0,44,46),(0x184f3ee7fd15af6239,44,48),(0xec96afa17730e57406,44,49),(0x3e8b1a9663345794c,44,51),(0x33fe47c49b5b24fc31,44,54),(0x67dfadfeafe172bb51,44,58),(0x66aef7cbb061e8ebb8,46,57),(0x83ddd41028de503f983,47,49),(0x7a88115c638e14e788f,47,52),(0x791f7c5f53c600c871a,48,57),(0xdb74faeedf2b1aa44cf,49,50),(0x41483de0240fe684cd5,49,52),(0x11bdaa1aae5f25bc5982,50,58),(0xcc162998d451c41849,52,52),(0x305b58858fec851fd5e,52,53),(0x5cf7511747d82e903d9,52,58),(0x4c29f6385b23f827152,53,57),(0x42c4c3cf960f2831011,54,54),(0x2672a2bcd7792d87e8f,57,57)]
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
theorem conclusion : AffineWireTree.Solves t106 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N106

namespace W113Vega13.C12.N107
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t107.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2d2c65113d5a9ae3ab0,0x2001101111000,[.raw 2 0x3f5d57f 8 0x130020131020b04]⟩,⟨2,0xa4543d54bf24d592e98,0x2010110100100,[.raw 2 0x3dd77df 12 0x1360131013006012e020304]⟩,⟨2,0x3fc866da4b9b41aebbd8,0x1010010201110,[.raw 2 0x1df7f57 10 0x133020136012e012806]⟩,⟨2,0xc24581b8c4d87968728,0x101101110200,[.raw 2 0x375d5ff 17 0x1936192e012c19280126190b0131020304]⟩,⟨2,0x2bcfc8f87961937c7880,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x4149d4828f6ca9a64c08,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x4e44def44ffe0aee1d80,0x1010010000112,[.raw 2 0x1df7fd7 8 0x131020128020b04]⟩,⟨2,0x460533936882555e090,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12e02013202]⟩,⟨2,0xed7a6de9bb8dad1d9c8,0x210110101100,[.raw 2 0x3dd775f 6 0x13202012e02]⟩,⟨2,0x11e35c5a5afa466392b8,0x110120100100,[.raw 2 0x35df7df 6 0x13602013402]⟩,⟨2,0x13f809db6849dc872858,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x13502090419343732012c32220c1e0c1d021a0c105511]⟩,⟨2,0x2378364beacd207ad550,0x1001110120000,[.raw 2 0x1f577ff 31 0x13a027d337d2e092c0b2b32236e20321f141d1e1c3c0e280d04d803039019]⟩,⟨2,0x13414d5dc5d1d2d216a8,0x1001110121000,[.raw 2 0x1f5777f 34 0x13a02030432351933192e0b2c092b32235a201e1f141d1e1c14103c0e3c0d02de1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t107.length) := [(0xaaf54bc1019209188180,3,15),(0xd7e0defe9ad20b0f0370,3,16),(0xb1016e14e29c5b2def0,3,41),(0x128365d6b24383ef3260,3,43),(0xe822d4e22a3549439c0,7,38),(0x4be576ca3d956e73aba0,9,13),(0x23a73f6c25f70cc2b9c0,9,25),(0x2c8a3e74cc53edd4bda0,9,30),(0x1df0fba4638a101ce880,9,38),(0x18e3582ccaf8b9445e0,13,14),(0x77a60ec5023ecf42ed0,13,38),(0xe0021d6b056dfa3632,13,44),(0x8e4b6f7129b234d74e0,14,29),(0x2a699b178dd734c0ed8,14,38),(0x5aea86ac22c7d79b430,14,39),(0x5a977eca8ec59462808,14,44),(0x527ac94c08a62c61c318,14,52),(0x263abbabc518889c850,16,43),(0xdce460283af83fe6b10,16,44),(0x43f6a7121088d9f6dc2,17,44),(0x273cdca51ea12fc66b80,18,53),(0x6a43d9e869765bbac10,20,44),(0x45f80772711dc6b925c8,21,52),(0x35ffc84eaa2188d80ef0,22,35),(0xe522f4c107d1c85680,22,44),(0x79d25f1d2434a546c348,22,49),(0x4515ad5c695e56d77f80,22,50),(0xa153e9a989218cb99208,22,52),(0x354bc365e49bb18d4858,22,54),(0x3d0428ee478bb017cad8,22,58),(0x2aadcd8de828b8e8bed8,23,58),(0x37fb066b05d3e5b61350,24,49),(0x25133cae5aa105c5a840,24,51),(0x298556c22b523df30e80,25,35),(0x27310a97324cbbd7ff30,25,58),(0x1321962e3eb007a13170,27,29),(0xf272154257c6b4dca20,27,35),(0x17c53662157c97527a08,27,39),(0x5a97a00c8b6b64e2ad98,27,51),(0x5d06957389a29aa29d78,27,53),(0x4000257e81d34cf50750,27,54),(0x19ff730dcb7b5b2d3930,28,54),(0x162b4cecb68c39fb9810,29,31),(0x34b7597cf50f540aa08,29,43),(0x7a26c21acae3f5e4be8,29,44),(0x503fa45d4e3e56bf5a8,29,50),(0x2e15a0f1ecd4ad229b20,29,54),(0x39458a0fc20764ed40b8,29,57),(0x1b59f91201537faada8,32,43),(0x7c1d1a1d29e2259bd988,32,50),(0x3ad364755bbd85530d0,35,38),(0x7a5369fe49fc0f959544,37,52),(0x53d1843107643ad62c,38,38),(0x1153df37756f802f108,38,43),(0x21334e95ae1f6348c13,38,44),(0x2adcbfaed9f9c225358,38,52),(0x2755a622c1edf79eee8,42,58),(0x2e81b1f7144364b945f0,43,46),(0x785f00c796ae2e9433c,43,48),(0x15f4d05511ef665d1460,43,49),(0x507666d8a5b36b72a68,43,53),(0x20ac271219c04dc6638,43,56),(0x22bc414ae34474c134,44,44),(0x1fc87cfbbba24a5c841b,44,46),(0x2c3376efa707de820084,44,49),(0x11a7eb1ace92539f4c64,44,53),(0xbda71ca3ab6d7a56a050,46,57),(0x64c058070fb96a981af4,47,49),(0x5f8c79707bf5fce65ac,47,51),(0xc6488387644db292544,48,52),(0x250c9c1e9b5d85aa55d4c,49,50),(0x2703ffe62f8c767737b8,50,51),(0x96de5dd0f3fe157a5890,52,53),(0x135b11616a2b2d0539898,53,57),(0x9e536bd8027821d9e2bc,53,58),(0x9b469e7c5568526452dc,54,54),(0x144bcab8848ff99f4e954,57,57),(0xec5d2b752aac4cd38e58,57,58),(0x3d75d3964f03d2e854a8,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t107 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N107

namespace W113Vega13.C12.N108
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t108.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4f77e569100f7195a32,0x110110201110,[.raw 2 0x35d7f57 23 0x19343732012c32220c1e0c1d021a0c1055110135020904]⟩,⟨2,0x3c8788bea7af96dc994,0x1000110120100,[.raw 2 0x1fd77df 43 0x193807b636089a3519312c2c012b082902260e8824321f06be18280f02e80d109b1b01390132012e020308]⟩,⟨2,0x5f1cb86287d298eb9ea,0x1000110121100,[.raw 2 0x1fd775f 33 0x7d3564344b32042c012b01c8240a1f0a1e6e180a10320f02f71701390132012e06]⟩,⟨2,0x65aea1ebf7a22423ab8,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x68433129c04de65596a,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1320131012e06012802]⟩,⟨2,0x13482d1b4f87ac41542,0x1010010201110,[.raw 2 0x1df7f57 10 0x133020136012e012806]⟩,⟨2,0x1f50f8f2847ac73603e,0x2010110100100,[.raw 2 0x3dd77df 12 0x1360131013006012e020304]⟩,⟨2,0x1d2067d0350d80d8148,0x1010010000112,[.raw 2 0x1df7fd7 10 0x131020132012e012806]⟩,⟨2,0x1244bfc507fb744ad50,0x1001001210011,[.raw 2 0x1f7ddf5 30 0x32397d3519336430642e082c02290126281c3c193216281303a919013202]⟩,⟨2,0xcb02b0dcafd7b0e59a,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12e02013202]⟩,⟨2,0x1496ac5872745f60720,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x13502090419343732012c32220c1e0c1d021a0c105511]⟩,⟨2,0x3815a8638dbde55d7de,0x121101010001,[.raw 2 0x375ddfd 10 0x1390138013206013302]⟩,⟨2,0x138e06d15ef6aa6dd02,0x2001101111000,[.raw 2 0x3f5d57f 10 0x1300201320131012e06]⟩,⟨2,0xf8f7350507b7211454,0x101101210001,[.raw 2 0x375ddfd 10 0x136012e012806013302]⟩,⟨2,0x2bbc4c60708c5827c92,0x2010010000111,[.raw 2 0x3df7fd5 10 0x1310201320130012e06]⟩,⟨2,0x461be4064c8baa5d24,0x2010010001111,[.raw 2 0x3df7f55 12 0x13102030401360130012e06]⟩,⟨2,0x109c47dd99683a8d23a,0x1020010000111,[.raw 2 0x1ff7fd5 12 0x13102013902320130012e08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t108.length) := [(0x3f17afb7549dc37db90,3,15),(0x1320e87a877b16258f14,3,16),(0x4e294db1f574899551e,3,41),(0x10822a19b61e3ff601f0,7,53),(0x8c536e6cd48d7b103b8,9,16),(0xab4acb994741cc39c78,9,20),(0xdd5fc5626e2ee23478,9,41),(0x16c066f8839b6cd6c40c,9,48),(0x6ca5439523a15972c0,13,44),(0xcef7a192086104f7d24,13,50),(0xc856ba275990bac9ae,13,57),(0x8531014da95dbe58d5c,14,24),(0xde33bf6ac5c3aa112e,14,44),(0x47b5beed330625b4944,14,49),(0x8228d3f3e622fa8a86a,14,51),(0x1e6b5846d089d54726a8,14,52),(0xe7eea58945c7625e766,14,54),(0xf3f9bcd7e032a604556,15,50),(0xe143b28836640539d78,16,35),(0x84f03c5ecd5974753e,16,43),(0x2205d0d148232af0d2a,16,44),(0x109c4069907a8cd3f2,17,44),(0x58398af225bfa8a0f7c,18,46),(0xae7e04bc7b04f7a96fe,21,54),(0xa14efa4553b625394d6,22,52),(0x5dc58da83a52155645a,23,52),(0x8bf277c37b4b28b0a38,24,24),(0x6c17675d1ed6a57cdc,24,31),(0x5a0aeab8033f4e59e0,24,44),(0xc6dd3e49906161a530,24,45),(0x36a09426f8723f284ec,24,49),(0x1da2617a5e59c002fb70,24,53),(0x10f675aff0d0e106584,25,25),(0x12cb552d44c4f59f4fc,25,40),(0x4c4097ea5ae95820ca,25,44),(0xe0e31ce32fd12218258,25,53),(0xe993023cfb152b4ff7c,27,48),(0x63cac4c51dffc2eac20,27,53),(0x88d7590454616eb8d1c,27,57),(0x3f049208716e0c84e80,29,29),(0x693593276b99cf7fdea,29,46),(0x483a0fc904ba1998f70,29,57),(0x10d85bcd3ecddf2d4c74,31,35),(0x18d49c5f7ebc46310a,31,38),(0xb3559488c81dc5d99a,31,44),(0x504cb088b7de612da32,31,50),(0x37862e971a90be34bce,31,53),(0x120826ac38059f8a4cbe,32,56),(0x12452312370518d78418,33,50),(0x4e676d0fdb539025c,35,41),(0x14828de6751da1208c,37,40),(0x3cfdc1940340e7704,38,38),(0x11a2ee5f2659f76a80,38,43),(0x25f21074a179c4db94,38,44),(0x2da6f9f4d8ae9370908,38,52),(0x209ff6ef15f54d0a92a,38,54),(0xd5708b3b77701079cbb,40,52),(0x8806c4090858a7afc,41,44),(0xda34881378324fac9f,41,50),(0x1701b319535dfe86c8d,42,54),(0x359e233caa7c2701f73,43,46),(0xbce3048f5f3f5f547e,43,49),(0x33ffc88296deb8dd16,43,50),(0x16a2318d9097c7afca,43,53),(0x2201e8fb64eae7f881,43,56),(0x109d6f398954317d5e,44,44),(0x222e4adcb99a928c8d,44,46),(0x1a5626f848ea31d1cd3,44,56),(0x23297c6f4bc6efc99449,46,46),(0x148c1982430321461b5f,46,53),(0xe4400533fda6d10121a,47,49),(0x1051192af8eba580e9ed,49,49),(0x31c3a2d2fb3b7885655,50,56),(0xe6bad2340fe42ba6c08,52,53),(0x9bf9c7bd8b9dd4fa537,57,57)]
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
theorem conclusion : AffineWireTree.Solves t108 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N108

namespace W113Vega13.C12.N112
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t112.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0x3d71e02e70cad61f424ac,0x1000010101120,[.raw 2 0x1ff775f 27 0x13b0138012e0601290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x45987031081591013ed80,0x2000110101100,[.raw 2 0x3fd775f 8 0x13b02012e020a04]⟩,⟨2,0x5e9e6e9e009df1b9e8168,0x1000210101100,[.raw 2 0x1ff775f 23 0x13b0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x87dcc48d61aeb3eb61240,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13b02482c012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x94021a3091627b666c14,0x1010010000211,[.raw 2 0x1df7ff5 13 0x13102012c19280126320b1909]⟩,⟨2,0x54be7de56d0a3f216de72,0x1110010000211,[.raw 2 0x15f7ff5 13 0x131020b04012c192801261907]⟩,⟨2,0x88ffed5a63b2840cf1956,0x2010010000111,[.raw 2 0x3df7fd5 8 0x131020130020b04]⟩,⟨2,0x152f23a91affda6fd26c96,0x1000010101210,[.raw 2 0x1ff7777 34 0x13b0138012e06643b3239322f052c0a2b022a0826321d3c1c141b1411280e01e119]⟩,⟨2,0xd16b90c4dbf57ee9b988,0x1100210100100,[.raw 2 0x17f77df 33 0x13b0136012e061939143819341430142f142d012b1428181d021c02141e034119]⟩,⟨2,0x173d27e4d4319f63e45ca,0x110210100100,[.raw 2 0x35f77df 32 0x13602283b373a2d395f343230282f022c021f261d021802141212040e01911b]⟩,⟨2,0xcea58ddff45a09d70b88,0x1100010100120,[.raw 2 0x17f77df 35 0x13b01380136022e081939143819341430142f142d012b1428181d021c02141e034119]⟩,⟨2,0x7241aa7bcb0625177a34,0x110210000111,[.raw 2 0x35f7fd5 21 0x283b14381431012b101d0a1b0210500b2d11013002]⟩,⟨2,0x2280f09d48968bbb1dc5c,0x1000010121100,[.raw 2 0x1ff775f 32 0x193b1938192e012b0126190b01290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x229e4218f5261d23d5c10,0x100101111200,[.raw 2 0x37dd57f 21 0x193b193919381936322e012b192801261911012f02]⟩,⟨2,0x628780f9001efeed7c6e,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12e02013202]⟩,⟨2,0x11ed3fdd3d31e000fcd3a,0x1101001010012,[.raw 2 0x177ddf7 30 0x12e0203a93b01e13801af31322d0b2b012a0a1f01aa1c5a1b0a1603db15]⟩,⟨2,0x1ab6b3b95538cb4888e98,0x1100010120100,[.raw 2 0x17f77df 40 0x193b19381936322e012b0126190d1939143819341430142f142d012b1428181d021c02141e034119]⟩,⟨2,0x4016c368db786b2260d10,0x1000010111200,[.raw 2 0x1ff757f 39 0x193b1938192e012b0126190b643b3239322f062c012b022a321d3c1c141b0a120a11280e01e119]⟩,⟨2,0x56ed7a288b962f6c5a1a,0x1001010111200,[.raw 2 0x1f7757f 22 0x193b1938192e012b01263209190d1939012b012a1907]⟩,⟨2,0x96cba3ba9a9f023fe038,0x110102001110,[.raw 2 0x35dff57 10 0x1390201350209020706]⟩,⟨2,0xd519a7ff434343027dc0,0x1001010110201,[.raw 2 0x1f775fd 21 0xd2b072a012602ac230a1a78183c0e02c50f013902]⟩,⟨2,0x14a5200991faadad8f64a,0x110101010201,[.raw 2 0x35dddfd 19 0x1939022b012a01261909013b0138012e020908]⟩,⟨2,0x915707f3e239c022dbaa,0x110102100100,[.raw 2 0x35df7df 12 0x13901360135020908013402]⟩,⟨2,0x1c55595765691384e00aa,0x101101111002,[.raw 2 0x375d57f 8 0x128020b04013102]⟩,⟨2,0x468e8a4adab261c296dec,0x1101111002,[.raw 2 0x3f5d57f 8 0x128020131020b04]⟩,⟨2,0x3229bd07098b90322f892,0x1000002110001,[.raw 2 0x1fff5fd 10 0x1350201390209020706]⟩,⟨2,0x18d3002ce78cf249e3cf6,0x10010101120,[.raw 2 0x3df775f 27 0x13802233b232e0421021f0e1d0418021406130212020e040d3217]⟩,⟨2,0x12b95dd7fa00130a9d44,0x1000001111002,[.raw 2 0x1ffd57f 35 0x13502030401c83b4b38193432327d2f012c042b32225a1d321b03900b01c80901fa19]⟩,⟨2,0x198b1ddbd598ca17df154,0x1001001111002,[.raw 2 0x1f7d57f 25 0x1350209020306283b14381431012b101d0a1b0210500b2d11]⟩,⟨2,0x23de21b15577e9ddff474,0x1100001110002,[.raw 2 0x17fd5ff 27 0x135020b04323b1e3805371e2f012b161d0e1b0218280978033c15]⟩,⟨2,0x776cae12df353c5d6998,0x1100001111002,[.raw 2 0x17fd57f 27 0x135020b020306323b1e3805371e2f012b161d0e1b021828093c13]⟩,⟨2,0x2d3dc57f39b2fc4a29fa8,0x111001210011,[.raw 2 0x357ddf5 31 0x482c012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013b02]⟩,⟨2,0x6752c6effa2d04eb85c4,0x11101020011,[.raw 2 0x3d5dff5 32 0x193832311930012c19280126281d0a174b11193b1938192e012b0126320b190d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t112.length) := [(0x2314b3daf8bc69a408e38,9,41),(0xf5a86f22e70340dd2d94,9,42),(0x172c97ff638f5de1bff628,13,14),(0x223a5da5af7b1df65d766,13,43),(0xf0750d979a0516b3f1d0,13,44),(0xa26b3c3a5d6c6fbd2a3c,14,26),(0x5cdfe73a4d59f7173eee0,14,30),(0x34424a699db1d44da8e8,14,41),(0x38522b53eb0699aa3ac98,15,22),(0x2f8cec1fa21eccbe24c2,15,43),(0x3bd6caae8ab03448201a,16,38),(0xb23b34cfe6826c16f13a,16,43),(0x4a0355abb1c6502187054,17,17),(0x54b65a5a801136a9f3c4c,17,18),(0xead3f4023077ce14bd5c,17,19),(0x2d682a02edc0eb476db84,17,24),(0x11baa3e1f5930c68a1668,18,24),(0x1c04a85dcf255dd28febc,18,43),(0x6b00940bda78246bbac0,20,38),(0x1362741417c77143bfc20,21,24),(0x4f14734189fd6217b69f4,22,22),(0x8aabc64f6e77bd5bc634,22,43),(0x56150a9b4383a75f189aa,22,49),(0x62c62cf9a5ddeabaa154,23,38),(0x65cb954ea29f6f2e04cc8,24,25),(0x31d59bff737ab7b086f58,24,53),(0x31faf31f7a28e323fbac,25,38),(0x21bd88e94c040182d524e,26,38),(0xcf6b82c4b3ed53433cae,26,43),(0x2ceb50073f52566f2a99c,27,28),(0x214c5b67ab3d3c52462c4,27,29),(0x1c9f86fd144471e646334,27,32),(0xed861df3c54220f3f5aa4,29,29),(0x65edc89be3234a681ef34,29,32),(0x1b9cc947228edbb7c7cb0,29,44),(0x1f0826e7441c68ad1cd26,30,38),(0x8e453aac3ecdebbfb94c,30,43),(0x58e2407b791d44ec57d64,31,33),(0x148c95de5f104e3388184,32,38),(0x136f816c6efdbad952456,32,43),(0xae85f0bd3e3c5fd8ab0,35,43),(0x18dda11ada2f67e1c2fc,38,44),(0x12822f9e2ca6f547f399a,38,51),(0x346b717aca001a7d5e4,38,58),(0x1af54ecdcb44c02380361,40,41),(0xf702f10a740ceff353d,41,44),(0x2c7b8bce09665b73496d9,41,53),(0x1132fd6ae6edc9ad383e0,41,59),(0x7f4b6c8b37e528a13fd,42,44),(0x131d2d98d9db7dca7fb27,42,47),(0x1b408bac50dd3c1bb9cee,42,56),(0x7f9eac444a2594479bfa,42,57),(0x31f15fbba5dbf44c94c4a,43,51),(0x57caa1af3f0b89f01d91,43,56),(0x2190876e3b6d9a410341,44,44),(0x1b320db5f386750f0b86a,44,46),(0xbac386dcbfa73a43d2b6,44,49),(0x3eb39864083df7a50184d,44,59)]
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
theorem conclusion : AffineWireTree.Solves t112 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N112

namespace W113Vega13.C12.N113
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t113.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x28f93099f65c05b229a1c,0x1000100121100,[.raw 2 0x1fdf75f 13 0x193a012c01261907013b020704]⟩,⟨2,0x1fa79a37f4ef05f047450,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x818fb736df6ee53261d4,0x1000110120100,[.raw 2 0x1fd77df 37 0x48d3604bf35182c012b012a03290126089a24141f03cc18140f01d20d08fe19013b020304]⟩,⟨2,0x42fd5de46059e015da70,0x1000110121100,[.raw 2 0x1fd775f 29 0x7d3564344b32042c012b01c8240a1f0a1e6e180a10320f02f717013b02]⟩,⟨2,0xa40e6ff37dcd8ae909f8,0x210110101100,[.raw 2 0x3dd775f 6 0x13202012e02]⟩,⟨2,0x5ac3905ca2b7784444f8,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x292d5cc04a13acc51318,0x2010010000111,[.raw 2 0x3df7fd5 8 0x131020130020b04]⟩,⟨2,0xbc6e3e83ae0259b32b20,0x1010010000112,[.raw 2 0x1df7fd7 8 0x131020128020b04]⟩,⟨2,0x242fc90e40b36af667cc,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x5b8adc1dc194c16911a6,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x13102013b0132013006]⟩,⟨2,0x1d3dd1b85b3a03d695e8,0x1110010000211,[.raw 2 0x15f7ff5 13 0x131020b04012c192801261907]⟩,⟨2,0xd64d38f3cc8765d7c9e0,0x1010010200110,[.raw 2 0x1df7fd7 16 0x138013601310130012e0a0128020b04]⟩,⟨2,0x1e0454116f98fca7d48e4,0x1101001020011,[.raw 2 0x177dff5 11 0x12e02012b192701261907]⟩,⟨2,0x701f07724630fff88e8,0x1010010001211,[.raw 2 0x1df7f75 17 0x1310203041936192e012c19280126190b]⟩,⟨2,0x6404d819adbfb9e541b6,0x101101210001,[.raw 2 0x375ddfd 10 0x136012e012806013302]⟩,⟨2,0x7c7b3970fadb36649066,0x1101111002,[.raw 2 0x3f5d57f 8 0x128020131020b04]⟩,⟨2,0x189ae474a2db5ceded74,0x110100120100,[.raw 2 0x35df7df 15 0x193b193a1936012c0126190b013402]⟩,⟨2,0xef9d15ee449c9e45dc54,0x1001010110201,[.raw 2 0x1f775fd 21 0xd2b072a012602ac230a1a78183c0e02c50f013902]⟩,⟨2,0x26783656d6ad0b4a68ba,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x135020904193819346e32022c041e181d041a0a190a1218107815]⟩,⟨2,0x34a9fc5eaf68891e4274,0x1101001210001,[.raw 2 0x177ddfd 10 0x135020b020906012702]⟩,⟨2,0x6527395a5579d9569d02,0x1001002110001,[.raw 2 0x1f7f5fd 10 0x1350209040139020704]⟩,⟨2,0x3989d11bef9c68936594,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020135020b020906]⟩,⟨2,0xcdd1325dd6c1e61ba586,0x110110200110,[.raw 2 0x35d7fd7 15 0x1932012c0129190701350209020306]⟩,⟨2,0x307f150370fc2e3c3e72,0x101101110200,[.raw 2 0x375d5ff 17 0x1936192e012c19280126190b0131020304]⟩,⟨2,0x27f4ff52e3ab185784cc,0x121101110000,[.raw 2 0x375d5ff 12 0x13b01360130060131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t113.length) := [(0x7c9466f7a5c96a35e988,3,41),(0x1da81a659aebe9aa4c792,9,41),(0x30a7006b46fa28e1391a,11,43),(0x432317550da26d5fdf6c,13,43),(0x14c6f7057f9532aba814,13,53),(0xf421f0d59baaba989940,13,56),(0x5cf344e0f783d57d32b6,13,59),(0x7691f04959cb7e762acae,14,49),(0xa28ad53ee93ebb28e45a,14,58),(0x921b28cd668fff06b6d6,15,50),(0x34f8e3eb5be2570c3ee6,16,44),(0x4693d476f8dfcd346004,17,24),(0x46257506fbb745bdab70,17,44),(0x7d7fb8f58dc17aa8a58c,17,58),(0x87407dac8cb1022c0bdc,18,18),(0x15a51ea515e9138e4eb32,18,46),(0x75f724946c4a3ac38450,18,53),(0x1aeabaf2fbf9e817f45a8,18,58),(0x18ab7da8c1fbe0846074a,19,46),(0x3ba63873328831c1c228c,20,56),(0x1f2d11cf7283d29f03404,21,52),(0x408a200c7bf067e1d0988,22,24),(0x126f1a229ea51d44daee0,22,49),(0xb771064b24c6af4a3db8,23,23),(0x7c1eb1893b30d3bd9fe2,24,38),(0x29d71dde295d64698358,24,42),(0x3232f1a0f3a125490ea6,24,43),(0x33c27e2e25e03eda30d6,24,44),(0x16d1a9e440a06e775aa22,24,45),(0x56783944c068123eb4a30,24,53),(0x2496e413b8cab5edfe450,24,58),(0x2aa484961ade1eb9561d4,25,37),(0x1ad382caf7561e0e3d562,25,46),(0x75e83606f86cd7cdc21a,25,48),(0x4575e53d5697fb6bfd0a6,27,48),(0x10f8074e80f001d7b7cc,27,53),(0x118dc554aa2dbe7c40db4,27,56),(0x41ba6aa642d32d09a38,28,29),(0x10dc5697f5ed834f2a9f4,28,52),(0x16aabd6c39577aab28c48,29,29),(0x45c865e641955fe1722,31,38),(0x67151d8c267e0271882a,31,56),(0x492c9bfb820eb68c4e36e,32,54),(0x3a003ee35558b97b6abb4,33,50),(0x714d6cd7ee045e5bf384,33,54),(0x979bc2e62e4f9a41b6d1,37,43),(0x479d0e7ae2d7e66dbc,38,43),(0x35c3455869556b1b815,38,44),(0x40fb844c013257839216,38,57),(0x104c0150e339817cf2e4,41,53),(0x947e67560cf30a9a55c6,41,56),(0xfb1ecc4ff87623dc79e,42,50),(0x9433ada871296c35dc0a,42,54),(0x26ab8be8c0e23014e8b1,42,57),(0x454b81b4d27c924be4b8,43,49),(0x2b544b48bd6d5c96fa15,43,50),(0x845fb1aab0d1ef2004b,43,54),(0xa98f3f5ab8ede05b6008,43,58),(0x1b45eb5bc4ae449529,44,44),(0x101921d24c72c5e24ac98,44,46),(0x10a86abad472288d72a62,44,49),(0x70d388bbb02549625e1,44,50),(0x239e42beaac421a1da03,44,54),(0x2ff8cf2cd7d33266d35f,44,57),(0x8063be377568d5b9efcd,44,58),(0x318d92b9d2870ef454688,46,53)]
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
theorem conclusion : AffineWireTree.Solves t113 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N113

namespace W113Vega13.C12.N114
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t114.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3aa2a9581d7678910452,0x1001100111200,[.raw 2 0x1f5f57f 28 0x1937012c01261907143a143814361435142e012b101f021e0a0e4113]⟩,⟨2,0x2d47941fe3bc5222eb86,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x1729e92b066cae377b72,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x679e5280e5cc7fae596,0x210110101100,[.raw 2 0x3dd775f 6 0x13202012e02]⟩,⟨2,0x96505f9fe3ee4c56e5a,0x1001101210001,[.raw 2 0x1f5ddfd 13 0x1930012b012a19070138020b04]⟩,⟨2,0x15c15b43e7f48f2161b4,0x1010010200110,[.raw 2 0x1df7fd7 16 0x138013601310130012e0a0128020b04]⟩,⟨2,0xaf261795db6d4bd7606,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x2ab34865301c99e2a88,0x1010010000112,[.raw 2 0x1df7fd7 8 0x131020128020b04]⟩,⟨2,0x3ba7d0246634eaddade4,0x1101001020011,[.raw 2 0x177dff5 11 0x12e02012b192701261907]⟩,⟨2,0x13bbe97d4937f146d86,0x101101210001,[.raw 2 0x375ddfd 10 0x136012e012806013302]⟩,⟨2,0x759d4cf3eb28829f5d0,0x1010010001211,[.raw 2 0x1df7f75 27 0x131020304193a23360f30012c012b0a28041d041906120c112d15]⟩,⟨2,0xa7b45e876e991beb54,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x6bca4d7b3aad7b53c52,0x110101001210,[.raw 2 0x35ddf77 21 0x139020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0xe23ba28ae5c20391cac,0x110110200110,[.raw 2 0x35d7fd7 15 0x1932012c0129190701350209020306]⟩,⟨2,0x70aecad2357f7696842,0x1100101010021,[.raw 2 0x17dddfd 10 0x12e0224040138020904]⟩,⟨2,0x3eb6fad4b5f500394de,0x1001200111001,[.raw 2 0x1f7f57d 8 0x13702013a022404]⟩,⟨2,0x12f778897a020ece96e,0x1001001210011,[.raw 2 0x1f7ddf5 26 0x643564304b2e082c0329281c281928160a130a0d02ac15013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t114.length) := [(0x16c35d6735c1fc62bc6c,3,15),(0x8a8310f9912f4bb2d80,3,38),(0x10a80f13957410320484,3,41),(0x24f558e4af9a0ff4ad8e,13,47),(0x1b21d932d89ce2ab4140,13,49),(0x1638bf5553ecd7d37a7c,13,56),(0x486f53723bdd90428c14,14,56),(0xc0969a21da6106e144c,16,18),(0x9392e38c523dd9bf66c,16,22),(0xb6f401434389376178,16,43),(0x54e5b3bfe653df53a62,16,44),(0x3f709d7454ec7f412648,16,50),(0x4b880607ab6306201c0,18,18),(0x1d8d1fbb5a200b785248,18,25),(0x19f77bb687afbaa3f2c,18,41),(0x2d64fee4ccaaa4da0b38,20,24),(0x369de1660e5d2c858bae,20,47),(0x2f5f69dc1c103961bf04,20,58),(0x28fc2b4656a4bcba900c,22,24),(0x5773022de0c92549ab0,22,46),(0x27856f195187f4957146,22,49),(0x2c49579e1777724e11de,22,52),(0xe3e14eda6d8a307c5e4,23,29),(0xbcfdc61424cdd6bbf54,23,40),(0x168ee32eec932b517126,23,56),(0x19d4ecfd90e94c8fe4,24,29),(0x14db5e980dab562677a8,24,32),(0x6aebe77f49fa44196f4,24,38),(0x445a62468ec91838740,24,43),(0x5794f83c384e3584a8,24,44),(0x292b23ee9f612475e582,24,48),(0xbc8e3fb1f82632582ea,24,49),(0x34e0e3fc3b0c39ab52f4,24,53),(0x4d0bce6e70c4e88fe40,25,25),(0x21bbb92358d0c97437c,25,37),(0x2882d147b51a7c8dc4c,27,29),(0x7267dbebde4b611c1dd0,27,53),(0x1e628b8bcb0893f1cf30,29,29),(0x46416d3b4d6eb6c5a9c,29,38),(0x201d0e5b2e69cbc9711a,29,58),(0x329d698c79389c5f5320,31,31),(0x29ce561945113feb89ce,31,50),(0x24a20d4336d94e380bd8,31,53),(0x1515c09ccc026ebfdd2a,31,54),(0x229da5205ab15c344534,31,56),(0xa1054279d0518794bec8,32,50),(0x99f977afcac7217f42c,33,50),(0xa82047746afd56f58,36,43),(0x86d221449eaae2f1b77,37,44),(0xc310df1473f39af2f3,38,43),(0x24a89b2caa73dc7bbc,38,44),(0x566540af2b8dcc70b94,38,52),(0x68ed2d6a6439a180999,38,58),(0x2e217aba7522b8f2ea2,40,41),(0x4e4a9ae370b3a3437e,41,55),(0x245534897c896f362ac,41,58),(0x6f1f882f9331f036d9d,42,54),(0x7c0e4c0e3ef9bf8fd7c,42,56),(0x2f7cccff1b3839f8b5b,42,58),(0x9eb59aeee2f76f1ef9b,43,45),(0x1aee85667e1904e0ee59,43,46),(0x96264fac0cea4997a6f,43,49),(0x8a5689fa938352570f7,43,50),(0x58ccb3d4312233771a8,43,54),(0xc170dbdc06e985ecef9,43,55),(0x5b4ad33ee2f06bbe0ea,43,57),(0x27279a72ad599268a831,44,46),(0xf8d6dc1680bdc7ec77,44,47),(0xa70a2171135150b58d5,44,49),(0x86c5fa677fcea8d859f,44,50),(0x17ca0aa2c778fe8b36c,44,55),(0x702f9b257997fb0eec1,44,57),(0x2c5c9e960dfb18291b55,47,47),(0x5211e0406b7638a81e18,50,53),(0xacd6cae4223d401edaac,52,53)]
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
theorem conclusion : AffineWireTree.Solves t114 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N114

namespace W113Vega13.C12.N115
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t115.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,12974,0x1010010201110,[.raw 2 0x1df7f57 10 0x133020136012e012806]⟩,⟨2,5204,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x1fb59,0x2001101111000,[.raw 2 0x3f5d57f 10 0x1300201320131012e06]⟩,⟨2,0x1f654,0x1010010000112,[.raw 2 0x1df7fd7 10 0x131020132012e012806]⟩,⟨2,0x27522,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1320131012e06012802]⟩,⟨2,0x3144b,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x2873d,0x1001010121100,[.raw 2 0x1f7775f 44 0x1939012c01263203190901963801e135193401962e012c092b05bc245020501f0a1e02ca1d6410500d07e81b]⟩,⟨2,0x19f9a,0x1101001020011,[.raw 2 0x177dff5 11 0x12e02012b192701261907]⟩,⟨2,12523,0x210110101100,[.raw 2 0x3dd775f 6 0x13202012e02]⟩,⟨2,75874,0x1101101210001,[.raw 2 0x175ddfd 26 0x19361935192e092b0a2a09260a1d0a185a136e12048d15013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t115.length) := [(12162,0,0),(24202,0,1),(24641,0,2),(24363,0,3),(24137,0,4),(24124,0,5),(24339,0,6),(24528,0,7),(24356,0,8),(24189,0,9),(24092,0,10),(24127,0,11),(24617,0,12),(11670,1,1),(24438,1,2),(24418,1,3),(24833,1,4),(23791,1,5),(24525,1,6),(24488,1,7),(23997,1,8),(24557,1,9),(24996,1,10),(24291,1,11),(24243,1,12),(11304,2,2),(24313,2,3),(24494,2,4),(25198,2,5),(24510,2,6),(23960,2,7),(24623,2,8),(24743,2,9),(24918,2,10),(24736,2,11),(23151,2,12),(12129,3,3),(24292,3,4),(24259,3,5),(24262,3,6),(24240,3,7),(24272,3,8),(24283,3,9),(24292,3,10),(24284,3,11),(24287,3,12),(0x1a1bd5,3,24),(0x89be90,3,36),(87456,3,43),(0x434336,3,46),(0x7c0b33,3,49),(0x38035f,3,50),(0x14ba75,3,52),(0x13d6f1,3,53),(0xb3695,3,54),(0x21e20e,3,56),(0x97656,3,57),(11796,4,4),(24756,4,5),(24174,4,6),(24429,4,7),(24867,4,8),(24209,4,9),(23527,4,10),(23990,4,11),(24838,4,12),(11772,5,5),(24223,5,6),(24347,5,7),(23816,5,8),(24213,5,9),(24433,5,10),(24141,5,11),(24606,5,12),(12034,6,6),(24147,6,7),(24257,6,8),(24204,6,9),(24233,6,10),(24290,6,11),(24518,6,12),(11987,7,7),(24178,7,8),(24272,7,9),(24588,7,10),(24569,7,11),(24066,7,12),(0x21b399,7,53),(11843,8,8),(24160,8,9),(24689,8,10),(24539,8,11),(23982,8,12),(12039,9,9),(23985,9,10),(24388,9,11),(24551,9,12),(0x787c2,9,13),(0x1da40,9,24),(0x248542,9,36),(0x1413c9,9,37),(0x484672,9,46),(0x3a372,9,48),(0x3c3d6c,9,52),(0x160f5c,9,54),(0x586d06,9,56),(11623,10,10),(24009,10,11),(25165,10,12),(11905,11,11),(24884,11,12),(87221,11,44),(0x1a4714,11,50),(0x21c70e,11,53),(0x8678c,11,56),(11539,12,12),(0x62b00,12,57),(42732,13,14),(10603,13,18),(0x1de72,13,27),(992,13,43),(44187,14,24),(0x2b079,14,54),(0x5c8d4,14,56),(20,16,44),(48725,17,54),(0x19b9e,17,57),(0x295aa,18,29),(0x4bf4b,18,52),(80187,18,54),(0x3ad22,18,56),(0x1ac3c,18,57),(61329,22,57),(35066,23,57),(0x51ffb,24,37),(13973,24,38),(29176,24,44),(23706,24,46),(0x1e68d,24,50),(0x6091e,24,53),(0x4da74,24,57),(0x1a3db,27,37),(22935,29,31),(0x5a338,29,53),(19425,31,38),(14263,31,56),(51472,37,43),(33035,37,44),(2437,38,44),(1868,38,54),(63930,38,57),(0x24877,43,46),(14642,43,49),(70652,43,50),(14276,43,57),(40924,44,46),(0x2cc60,44,49),(0x7674b,45,57),(0x8224c,46,48),(0xbbc74,47,54),(0x377ca,49,49),(0x28d48,49,53),(0x2b9ab2,49,57),(0x7b55a,50,50),(0x1ffd9,50,56),(0x3d14d,53,57),(0x46f14,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(883,![5,38,-32,0,-36,40,1,0,35,0,-29,-1,5]),(50787,![1,0,0,0,0,0,-4,-4,1,0,2,0,3]),(73,![12,-4,-4,0,-4,0,-40,-37,10,0,22,-1,27]),(1240,![13,-2,-40,0,15,12,4,-11,-6,8,28,17,-38]),(1728,![7,24,11,0,7,1,-10,-15,-25,-32,-20,40,-4])]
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
theorem conclusion : AffineWireTree.Solves t115 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N115

namespace W113Vega13.C12.N116
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t116.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1fe48,0x1010010000112,[.raw 2 0x1df7fd7 10 0x131020132012e012806]⟩,⟨2,47515,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1320131012e06012802]⟩,⟨2,56755,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,10414,0x101101210001,[.raw 2 0x375ddfd 10 0x136012e012806013302]⟩,⟨2,22595,0x1010010000211,[.raw 2 0x1df7ff5 32 0x1310204f137182c012b141e0a1d02841c0a1b141a01fa1801f012281105bc17]⟩,⟨2,19515,0x2010110100100,[.raw 2 0x3dd77df 12 0x1360131013006012e020304]⟩,⟨2,0x4a9a6,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,84276,0x1001102111000,[.raw 2 0x1f5f57f 22 0x1300201c837092b042a01c823501f0a1e320e03a90f]⟩,⟨2,30194,0x210110101100,[.raw 2 0x3dd775f 6 0x13202012e02]⟩,⟨2,78485,0x110112000110,[.raw 2 0x35d7fd7 31 0x2ac37072c0129012601962502ac24461f3c1d3c1803db1301350209020306]⟩,⟨2,68985,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,10874,0x1011010000211,[.raw 2 0x1d77ff5 23 0x12f0219370f320f30012c012b0420041e04180e122313]⟩,⟨2,48268,0x1001100110201,[.raw 2 0x1f5f5fd 38 0x1c83601c83502ac2f642d102c0e2b052a501d281c7818321401a0123211048d1b0137020304]⟩,⟨2,85919,0x1001100111201,[.raw 2 0x1f5f57d 30 0x7d2f01c82d0d2c112b321c1e1b32181e163c1401a0123c1103db17013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t116.length) := [(1274,0,0),(3891,0,1),(2783,0,2),(3279,0,3),(3764,0,4),(3766,0,5),(4211,0,6),(1957,0,7),(4290,0,8),(2405,0,9),(2381,0,10),(3373,0,11),(3342,0,12),(1004,1,1),(3216,1,2),(3485,1,3),(4717,1,4),(2564,1,5),(3901,1,6),(4176,1,7),(3511,1,8),(3042,1,9),(3408,1,10),(3698,1,11),(2933,1,12),(1383,2,2),(3486,2,3),(3504,2,4),(3887,2,5),(4510,2,6),(3849,2,7),(3918,2,8),(3004,2,9),(2941,2,10),(3234,2,11),(2950,2,12),(1713,3,3),(3312,3,4),(3421,3,5),(3459,3,6),(3439,3,7),(3439,3,8),(3477,3,9),(3476,3,10),(3460,3,11),(3439,3,12),(0x205a0,3,15),(0x9dffd,3,18),(0x2de24,3,33),(0x514f49,3,36),(40081,3,43),(0x2e89e,3,45),(0x4a6fc5,3,46),(0x188c2b,3,52),(1157,4,4),(4026,4,5),(2643,4,6),(2975,4,7),(3296,4,8),(4092,4,9),(3792,4,10),(2335,4,11),(3546,4,12),(915,5,5),(3427,5,6),(3566,5,7),(4075,5,8),(3708,5,9),(4369,5,10),(3075,5,11),(3037,5,12),(851,6,6),(3590,6,7),(2128,6,8),(4400,6,9),(4183,6,10),(3976,6,11),(4391,6,12),(889,7,7),(4151,7,8),(2926,7,9),(2983,7,10),(3908,7,11),(4131,7,12),(780,8,8),(3765,8,9),(3290,8,10),(4603,8,11),(4192,8,12),(1167,9,9),(2353,9,10),(4514,9,11),(3511,9,12),(0x13a0f3,9,13),(0x1743a8,9,20),(0x81800,9,25),(0xb6c06,9,29),(0xaa610,9,45),(0x487fb5,9,48),(0xfc5a1,9,51),(0x23ff86,9,52),(1026,10,10),(4788,10,11),(3792,10,12),(768,11,11),(2627,11,12),(0xff8cf,11,24),(0x36e75,11,43),(45255,11,44),(0x57c69a,11,55),(1279,12,12),(10708,14,24),(0x1bac9,14,29),(10074,14,43),(0x202a2,14,55),(0x39d02,17,24),(59222,17,29),(28654,17,55),(51760,18,24),(0x82122,18,29),(0x237e43,18,34),(12598,18,43),(0x42b4e,18,55),(67018,19,55),(0x32ee9,20,47),(0x7343f,20,54),(25201,24,32),(0x4f95c,24,35),(16718,24,43),(2965,24,44),(0x671a3,24,46),(0xb28e3,24,49),(0x61f0c,24,53),(0x75372,27,55),(73937,28,55),(43200,29,43),(19522,29,44),(0x2ba4a,29,53),(0x2daa9,29,54),(0x6725a,29,55),(0x3ce11,31,34),(0xdfc5d,34,49),(0x9fea5,35,55),(63997,37,43),(12913,37,44),(2948,38,43),(0x9398f,40,54),(2420,43,43),(16316,43,46),(83282,43,47),(11777,43,49),(29074,44,46),(23912,44,47),(37685,44,49),(4516,44,55),(0x2485d,46,46),(0x1e341e,46,53),(0x19e71,47,47),(0x2d27b,47,49),(0xfe29a,48,50),(84541,48,54),(0x5be35,49,50),(0xded92,52,53),(0x9808d,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(181,![8,7,-27,0,-11,40,14,36,-19,2,-14,-9,-14]),(656,![3,-16,-13,0,4,-24,26,15,35,9,23,-40,-30]),(72,![23,-37,-2,0,40,-19,1,25,-18,-14,-8,25,-8]),(481,![38,4,20,0,-17,-10,-40,24,-26,36,35,-16,5])]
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
theorem conclusion : AffineWireTree.Solves t116 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N116

namespace W113Vega13.C12.N118
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t118.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2ac1be743133c62374,0x210110100100,[.raw 2 0x3dd77df 10 0x134020704012e020304]⟩,⟨2,0x59875d6f1bc1b22cdc,0x110100200100,[.raw 2 0x35dffdf 25 0x1340205300221041e041a0a19021702160212040d28032315]⟩,⟨2,0x347f01b851fc01fc64,0x110100201100,[.raw 2 0x35dff5f 28 0x134020304012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0xe6a931e285daee7f50,0x210100100100,[.raw 2 0x3ddf7df 10 0x13402012e0207020306]⟩,⟨2,0x72c49e716e58a517bc,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x2e0808df52ba9f74d4,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0xbac6f28ae802755a0,0x2101001011011,[.raw 2 0x377dd75 14 0x12e020304013401310130020708]⟩,⟨2,0x2242491a6cf4ce2c40,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12e02013202]⟩,⟨2,0x4962b8f87d9d5f48bc,0x1101001020011,[.raw 2 0x177dff5 11 0x12e02012b192701261907]⟩,⟨2,0xbfed1a540dbcf96754,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0xa7a39767c6a3829010,0x1110000000112,[.raw 2 0x15fffd7 14 0x1340131012e0203080128020704]⟩,⟨2,0x365d56aa52fa85fa5c,0x1010010000112,[.raw 2 0x1df7fd7 8 0x131020128020b04]⟩,⟨2,0x65e8c2edf713a25080,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1340133012e020708012802]⟩,⟨2,0xa6a31b1716d7b24b38,0x1201011010011,[.raw 2 0x1f75df5 10 0x12e0207040134020304]⟩,⟨2,0xdb89fb638bbd54ae94,0x1001110100200,[.raw 2 0x1f577ff 31 0x135027d337d2e092c0b2b32236e20321f141d1e1c3c0e280d04d803039019]⟩,⟨2,0x4bfcf5fb782d383c74,0x110100100200,[.raw 2 0x35df7ff 26 0x134021930052c022b02260a1f0a1a1e17140e140d0196036415]⟩,⟨2,0x87a353b23b4668989c,0x2001101111000,[.raw 2 0x3f5d57f 8 0x130020131020b04]⟩,⟨2,0x8aac82bac65a8740c,0x2110010000111,[.raw 2 0x35f7fd5 8 0x131020b04013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t118.length) := [(0x4a0109c4d38cf9c58a0,3,15),(0x1bbb7b95332d5d2ed10,3,16),(0x1274fcacfe3b219cbb8,3,19),(0x4406d1038dbd149b04,3,41),(0x454a28e63f732b8904,3,42),(0x471fec300a611b29cc,3,43),(0x57abf80e66dc20a7f68,6,29),(0x183a934864c421deff8,13,14),(0x51baadb726e3062a4,13,43),(0x1d235159f532e32249c,13,49),(0xc043dc6e4f35cee9f0,14,24),(0xf95c9f0744c3bb670,14,43),(0x19d7a0f7bc3c8733cc,14,44),(0x199b05ab1dd908696b8,14,50),(0x16bcfa43b50495c8cc,15,43),(0x2722fc64fecb74bf88,16,35),(0x140276d3fc5ecb84d0,16,43),(0x239b914983b1f78bee,16,44),(0x45af711799332736bc,16,49),(0x58317390ecbcfca76,17,44),(0xb7c2a93de2fce403b8,17,52),(0x450981a0586dd8acc88,18,36),(0x920012dbb8f57e160,18,43),(0x30e127c638183bc2e8,18,44),(0x4dbc6d907acee1a888,18,46),(0x8462a5e51d6a05d454,20,49),(0xcb98df01e1345e2a94,20,53),(0x4e6744b26decfa7768,22,49),(0x1074aeeec53454655d4,22,53),(0x184d50d70819453310,23,48),(0xf8463a1811e8e544f4,24,46),(0x1a6982ef329bf69b518,24,48),(0x2ef6e2d8f1332e20178,24,49),(0x3109dfd9a7635d3168,25,25),(0x2774092ae40c4123d38,25,40),(0x3f3ac22549a63c9b9b4,25,53),(0x9d1a8aaefe657b9260,26,49),(0x6d04c7a9298e766d40,27,29),(0x1801c4d9740aa12918,29,29),(0x29a6ffa7ff3d971fa8,29,31),(0x69ad350fb9dfd1bec,29,38),(0x714bae0047c5699efc,29,53),(0x7aefe349d7fe67f598,30,31),(0x1d33eea9ac8cf6dcfa,30,44),(0x128ed7df728b18ab61c,30,52),(0x768bfccfe4246cca00,31,32),(0x3630d5865fc3de1300,31,36),(0x3864360199362d20,31,43),(0xc96ae396554e2ea408,31,49),(0x24a62f8cdda730ccc04,31,51),(0xc62048c755ee65e9c,32,43),(0x1049e048161c05ab36,32,44),(0x5b23cd8bfeb075ae4,33,43),(0x7db3f11d6aff96ae8f8,36,40),(0x645627a77b496bdc5,37,44),(0x34ddead7fa474a034,38,38),(0x2fb42b66b33451934,38,43),(0x51751d5a586de097f,38,44),(0xe7b2d980571200ff6,38,52),(0x395138163fcb4e13c4,41,52),(0x22e6a974feb0e76c2,41,53),(0xf9a5adc48970099a,42,52),(0x3c1f6c301607c42bf0,43,46),(0x43287ef3ec60f76f40,43,49),(0x4ad8825b451abd60e0,43,52),(0x9baeacffd66ccd1b50,44,46),(0xacdf456bc75d5cce09,44,49),(0x2656ab26312fb3a1d8,44,51),(0x635b6b0d097537de89,44,52),(0x2369872152756f0127c,48,53),(0x11d300c5fb878580076,49,50),(0x6d7d086a87079124b26,50,52),(0x40e777b3a544e7ed010,51,53),(0x483cc8fdb3f501ab770,52,52)]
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
theorem conclusion : AffineWireTree.Solves t118 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N118

namespace W113Vega13.C12.N120
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t120.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x3922ba2b7bdf4ff0208,0x2001101111000,[.raw 2 0x3f5d57f 8 0x130020131020b04]⟩,⟨2,0xa0fe0fd31815d201c98,0x1001110121000,[.raw 2 0x1f5777f 25 0x13602039035202c202b13291e2102de201e1a02de0e09fb11]⟩,⟨2,0x7f8fec4858685dbd260,0x2001110111000,[.raw 2 0x3f5757f 14 0x1360201340131012e020602030a]⟩,⟨2,0x5d50ac29415a7bea674,0x1001210111000,[.raw 2 0x1f7757f 36 0x136027d3502f73401af3102f7307d2e0c2c0a2b0c2a142001dc1f461d1412320e05d51b]⟩,⟨2,0x11fb31d0777c74528c2c,0x2110010000111,[.raw 2 0x35f7fd5 8 0x131020b04013002]⟩,⟨2,0xbde80b80c5524bd1ca0,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x43bbd498f0febcb539c,0x1110000000112,[.raw 2 0x15fffd7 14 0x1340131012e0203080128020704]⟩,⟨2,0x102458e138a6def92398,0x1110000000211,[.raw 2 0x15ffff5 19 0x1340131012e020308012c1928012632071909]⟩,⟨2,0x16818cf7631408a5154,0x1010010001211,[.raw 2 0x1df7f75 19 0x1310203041934192e012c192801263207190d]⟩,⟨2,0x1b13e54b2caa28f57cc,0x2010010001111,[.raw 2 0x3df7f55 14 0x13102030401360134012e020608]⟩,⟨2,0xeca41bafcffc96f81c8,0x110201000111,[.raw 2 0x35fdfd5 36 0x7d3502f73401af3102f7307d2e0c2c0a2b0c2a142001dc1f461d1412320e05d51b013602]⟩,⟨2,0xa66fdd7ef5a1e5ad440,0x2110001000111,[.raw 2 0x35fdfd5 14 0x1340131012e020602030a013602]⟩,⟨2,0xef7fe1db758699989dc,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12e02013202]⟩,⟨2,0x22ec54b2a3661d3d06c,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0xea512f79f9105165a14,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x79dee83f6e0a6cf7b10,0x2101100110000,[.raw 2 0x375f5ff 14 0x1360134012e0601310206020306]⟩,⟨2,0x269dc1839831b1b7d34,0x2010110100100,[.raw 2 0x3dd77df 14 0x13601340131020608012e020304]⟩,⟨2,0x5535d45128d427f3de8,0x1020110100100,[.raw 2 0x1fd77df 14 0x136013401310206080135020904]⟩,⟨2,0x104ffbbc45fcc4ee98b8,0x210100100100,[.raw 2 0x3ddf7df 10 0x13402012e0207020306]⟩,⟨2,0x21b3bc2e8d007d95888,0x210100101100,[.raw 2 0x3ddf75f 10 0x134020304012e020704]⟩,⟨2,0x71ff33d16af0a3b534,0x110100200100,[.raw 2 0x35dffdf 25 0x1340205360a350530052e041e041a041904170216020e1915]⟩,⟨2,0xa4a33d82a96324312d4,0x1001100120100,[.raw 2 0x1f5f7df 35 0x3db3403db3002932f01c82e0f2c0f2b042a0429072601be181e1305ee170135020704]⟩,⟨2,0x9e9ca5098e186e55790,0x1001110120100,[.raw 2 0x1f577df 19 0x32c032b022a02290226192532187d0f013502]⟩,⟨2,0x1ff9a66509623d65e6e0,0x110200100100,[.raw 2 0x35ff7df 32 0x134027d36193519314b30192f4b2e042c012b3c1f0a1d28170a14140d01af1b]⟩,⟨2,0x4f9a1869be69404424,0x1001101121000,[.raw 2 0x1f5d77f 30 0x1300208b332312c332b281e281c281b281a14103c0f140e03ea0d09fb17]⟩,⟨2,0xdc6acfa5bd653a81a0,0x110010020111,[.raw 2 0x35f7fd5 30 0x8b332312c332b281e281c281b281a14103c0f140e03ea0d09fb17013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t120.length) := [(0xe68fe154a7bccc71e20,3,41),(0x12ab8afa0d55a15187a8,3,43),(0xb640fa7fb00acb02e70,9,38),(0x3c857ff69b11f1366308,13,14),(0xe4999b305bcba550f34,13,47),(0x582ed877e44f5916210,14,29),(0x1ba6e43069fb808785e0,14,53),(0x1645f1dd3ceb966dd28,15,44),(0x17931ba7a33cf2d77ae0,16,18),(0xacbb5218d582a4f8a14,16,31),(0x1b88360b94415518b04,17,44),(0x70cb26f63ef1ad968c0,18,18),(0x1d634134f8f95f788848,18,53),(0x74e100886102a427114,19,44),(0xd166f8f904748e8bd94,19,48),(0xa67f568c01a94b4ed28,20,25),(0x579d3494a5012f3348,20,44),(0xfc129fba0407d512b70,20,49),(0x28e52edb3cef5b51898,22,44),(0x24261f1a28e19f15f11c,22,49),(0x27f004ca98b6a63ec510,23,25),(0x2ba94526397e58c60ed0,23,48),(0xa64d277e6e139e91dc,24,44),(0x17e3d5e5a5560da89930,24,49),(0xc60f7f91b6574142f78,25,27),(0x124b1d36065379ac0e8,25,42),(0x49126b61e570b74bce0,25,48),(0x35bc11f7b3b4623738c0,26,49),(0xaa6ba8a251a84fe7bd0,27,29),(0xdc751d2bbac65eb7528,27,52),(0x555a2caf0df89be9a05c,27,53),(0x177aaa18d29dbda5c6c,28,31),(0x1d2c1ba1f5204db54,29,43),(0x1672740b150020b90900,29,53),(0x6590729a669b48728b0,30,31),(0x158b274f5507a8a60c4,30,52),(0x1ba3d6ef64aef15b3a8,31,31),(0x1c3fb37f3f8c6513cf1c,31,39),(0xa89b9e09276e569a1a,31,41),(0x28cbb8a60c3622dd1dc,31,43),(0x239daae317a49af5c10c,31,45),(0x56c678e637f9f181f0ca,31,52),(0x3cfbff87096b45773ea8,33,53),(0x54a3ac6367bd06c1b91,37,43),(0x56ee7180a4189bb35e,38,38),(0x4a201e54b8629c887b,38,43),(0xff60dca814d0038912,38,44),(0x10027e7ec3b1e9079e0,38,47),(0x7d9f44dbe2dcda59c2c,38,52),(0xca52bcda1ce2a65262,38,53),(0xe1b58ca6f415cea06ba,38,54),(0x8f6643ccb385421e420,40,41),(0x7b190c66141df4bb346,41,52),(0x28e0f9c03b5e0f3bac,42,44),(0xb44133a2a0882acd7ca,42,52),(0x71583bcd4a7c831be96,42,54),(0x175ce819365fb454632e,43,46),(0x55602bdf08aea84a414,43,48),(0xbf2890e4cdf841c5a3e,43,49),(0x1d21bbe34e47d90a42ac,43,52),(0xa7defb574bcb2b84c53,43,53),(0x15ee4122cd8bf45699d7,43,54),(0x13c5c82424cd4d6ed2,44,44),(0x2a608b256ca3b1afb20,44,49),(0x15840bf149ee679b1d2,44,51),(0x6af650723f08556e8b4,44,52)]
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
theorem conclusion : AffineWireTree.Solves t120 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N120

namespace W113Vega13.C12.N121
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t121.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x88c1254944bd384a86a,0x210110101100,[.raw 2 0x3dd775f 6 0x13202012e02]⟩,⟨2,0x260be12e965df22c6e06,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x1867e8d9e1a935087840,0x1101001020011,[.raw 2 0x177dff5 11 0x12e02012b192701261907]⟩,⟨2,0xcf9bcff166d4c1b454e,0x110110201100,[.raw 2 0x35d7f5f 31 0x13202323632354b3401af304b2e032c032b0129461928160a15141302ac19]⟩,⟨2,0xfed46345619158cd84e,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12e02013202]⟩,⟨2,0x303d72a792bdf5326a40,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x142c3da0447ca2270066,0x1020110100100,[.raw 2 0x1fd77df 14 0x134013101300207080135020904]⟩,⟨2,0x34981c195394d4ea7a68,0x1001100110200,[.raw 2 0x1f5f5ff 37 0x3db3403db3002932f01c82e0f2c0f2b042a0429072601be181e1305ee1701360207020306]⟩,⟨2,0xe8c535bfa153c967824,0x1110000000112,[.raw 2 0x15fffd7 14 0x1340131012e0203080128020704]⟩,⟨2,0x28caf7948265a95e1a8,0x1001112111000,[.raw 2 0x1f5757f 8 0x130020704013602]⟩,⟨2,0x2c0ec2fe4bba7e648644,0x210100101100,[.raw 2 0x3ddf75f 10 0x134020304012e020704]⟩,⟨2,0x1644a8aafa09ee0f634c,0x110100201100,[.raw 2 0x35dff5f 28 0x134020304012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x2b5179756bdf08efed18,0x1001110120100,[.raw 2 0x1f577df 19 0x32c032b022a02290226192532187d0f013502]⟩,⟨2,0xef4282fb0ca003444e8,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1340133012e020708012802]⟩,⟨2,0xef1d612346b93b4334c,0x101101210001,[.raw 2 0x375ddfd 12 0x134012e0128020708013302]⟩,⟨2,0xa5b813b1aa0c05dbb08,0x2110010000111,[.raw 2 0x35f7fd5 8 0x131020b04013002]⟩,⟨2,0x12a8c54dc16149407b8c,0x110001000211,[.raw 2 0x35fdff5 24 0x13602012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x2b7dd68555d02e3b9a3a,0x110001001211,[.raw 2 0x35fdf75 21 0x136020304032c032b022a02290226192532187d0f]⟩,⟨2,0x1005208b14f9854b1834,0x110011021011,[.raw 2 0x35f5f75 35 0x13502070403db3403db3002932f01c82e0f2c0f2b042a0429072601be181e1305ee17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t121.length) := [(0x1bd0b144abc40a7a0218,3,15),(0xbe6588457926340c8d50,3,16),(0x1116ddf4f3d6ff3bbfea,3,41),(0x31e6c0083b4f472c45fe,3,43),(0x5ec7a2c0b2aa28068c4,7,38),(0x274296195da84dbd8a8c,13,13),(0x3a428a3018a1d2ab4a50,13,24),(0x504a45a57b4768798168,13,47),(0x635a0a2120315db3b0e0,14,49),(0x126a6c117fca39a7512,14,53),(0x69a9f77580140945f9ca,15,52),(0x26ef5af2ad66e80470a8,16,18),(0x360f83e9a0b6268c4e4,16,22),(0x150e9cc458a9a4769528,16,35),(0xa0b14a240b3a910be22,16,44),(0x461e27d5d3a9ebb0750a,17,52),(0x57114f1f38e742f5f92c,18,36),(0x2d886203b27e256b316,18,44),(0x3030d650e6dbaf1599d4,19,52),(0x3ca0c01b642f0736f8,20,25),(0x123c37c0e4aa5dd29816,22,49),(0x677376e8953d915f77f8,23,25),(0x5354de9f3b3862f21038,23,34),(0xecb301c402ea78bcb58,23,39),(0x2e06251ac1acbcc2288,23,44),(0x290ba5ba041e66ae4e54,24,24),(0x7610ff51c122a8ee714,24,38),(0x6bd310d9d8f6971ae7e,24,43),(0xce9e5f5170251e8f74c,24,44),(0x353befd7fad30a3c464e,24,49),(0x5f7ca041d565c2e40af0,24,51),(0x782316e2fcc26d0d658,25,27),(0x43003038b1acfee16e10,25,31),(0x1330541ece1d247fcf7c,25,34),(0x53dd8f76d08ec0daafa,25,42),(0x6508377cf8a79445cda,25,44),(0x3fb973c0a8c9f2004dfc,26,52),(0x26f41d6822c65dc5c22c,27,48),(0x9a44426a0bb20ffb8256,27,52),(0x6fb4c0648db52b237636,27,53),(0x1143e8110646a5832364,29,29),(0x14e2dabdb03abfb61d6,29,38),(0xf192e1916f3ba1a5b6,29,43),(0x16e84b46aa20f999c528,29,48),(0x330fad96c1f9f57c2ecc,30,31),(0x14ba1fe2f6c833fe1f762,30,52),(0x2d821d214aabd98c1d84,31,31),(0x277d7a2804841caf4204,31,36),(0x34c3bf5111f8ecbfab30,31,52),(0x58b99b6341e0e5e1f302,31,53),(0x7937a609a7d2037eba48,31,54),(0xaf879143dc644a439ae4,32,46),(0x3348abc2397e787e17d2,34,48),(0x2cb39e6b6836cd768418,35,46),(0x229291cd5a833aec79ea,36,43),(0x60024fc83163bfcd8a1,37,43),(0x1bcd77b91e8655aa61cb,37,44),(0x4030e40e7eb0438cb3,38,43),(0x59805edbe0fab9f0128,38,50),(0x186914da58b92d88e50,42,52),(0x267103c03ebfb29ef6e0,43,46),(0x8d8cafd8d1900e2a5a9,43,49),(0x280dbcd9329de8e3b541,43,52),(0x9d48efa9a9ad5e1a26,44,44),(0x24f3691a65cc066d9579,44,46),(0x188e7a043a57f20f5bf0,44,49),(0x94a213d2894dfd2b268,44,52),(0x11d1b7d852f211b3db231,45,50),(0x3082f679d4594b5e2cb,46,51),(0x7464471b55084192a11f,46,53),(0x419cf12c4a1c6c2a0aed,49,49),(0x10f5acbb867cfb388f86d,49,50),(0x4ea3a6bca6bff449dcdd,49,51)]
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
theorem conclusion : AffineWireTree.Solves t121 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N121

namespace W113Vega13.C12.N122
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t122.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xbec022d56d8d718b86,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x26d8e4be4f7778a28,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x35a92425a455b0c207e,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x635f489bcf65bdc316,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12e02013202]⟩,⟨2,0x1dfe5111bf1c95d1a2,0x210110101100,[.raw 2 0x3dd775f 6 0x13202012e02]⟩,⟨2,0x61a76b38071a98fbac,0x1101001210001,[.raw 2 0x177ddfd 10 0x1330223020c06012702]⟩,⟨2,0x2668e999aa1a3e6cc7c,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1320131012e06012802]⟩,⟨2,0x55b401fc00c50750da,0x1110010001112,[.raw 2 0x15f7f57 20 0x1320131012e020308023301310130012702230a]⟩,⟨2,0x8bde2fd1451f212940,0x110110200110,[.raw 2 0x35d7fd7 19 0x1932012c01291907013301310130022302030a]⟩,⟨2,0x43a5a74ebb7fe81e5c,0x1010210100110,[.raw 2 0x1df77d7 13 0x192d012c012919070133020304]⟩,⟨2,0x7dfc0e5ba78004167a,0x100101110200,[.raw 2 0x37dd5ff 17 0x1933012c012632243223190b012f020304]⟩,⟨2,0x35a9281b4fbc514662,0x1001001211001,[.raw 2 0x1f7dd7d 19 0x13301310130022302030a1932012c01291907]⟩,⟨2,0xfc4955e6d81f42ee4,0x101100110200,[.raw 2 0x375f5ff 17 0x1933012c01263222190901310206020306]⟩,⟨2,0x3c94457f844f122942,0x101101011002,[.raw 2 0x375dd7f 28 0x13302030402ac31642d092b042a6427039023321528133210048d13]⟩,⟨2,0x221e32d8a99d3cd0d8,0x101201011001,[.raw 2 0x377dd7d 13 0x133020304192d012c01291907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t122.length) := [(0x33be6724c9b36890804,3,26),(0x2129ecdbcbd0041b1a8,3,27),(0x2e0af8feac6d5f88e24,3,33),(0x1382e4554c7d925386e,3,38),(0x3087681395e4bc75e8,3,41),(0x4d42c529f24dec23b44,6,13),(0x1b529dbd5264ceb16e0,7,21),(0x113ab1b8bad0fd29448,7,28),(0x97daf8e9264e33c740,7,32),(0x1548df992088833c20,7,38),(0x601d49dca7ba2fbb5a,12,43),(0x9fe44f0632fc0e1a4c,13,14),(0x5df84c28afdc0d2c88,13,31),(0x3c034c6b945f116dfa0,13,35),(0x95510d0ba7843f4a0a,13,38),(0x36628b2d93cf33d89d6,13,40),(0x29295ed96d30749b694,13,49),(0x620bc639aaf5cefcfb2,14,39),(0x4bd147ef222737486,14,44),(0x9acbeb64d1a3baf582,15,50),(0xb6de1c12c2d7493564,16,16),(0x4b08c65e9b9658f638,18,24),(0x495bd01083ff4fe44,18,43),(0x85d1a5263021ec26a,18,48),(0xd2af1f28eee6067864,20,20),(0x2d51eecdc772478a3ec,20,49),(0x884608cce63cb5efa2,20,51),(0x6235a8c6c0c247db3e,22,49),(0x3535e40f13d1a61b82,22,51),(0x3191bd4361d3ce27b6,23,51),(0x71b9484f621d328dd78,24,35),(0x3203ea84366ecdcf5a0,24,45),(0xa5b7b2fcb3d3d4c1e62,24,48),(0xa832d98c7730f9a86d2,24,49),(0x5f84e04c7ca936c10a8,25,35),(0x163ad860b2f8b4a332e,25,40),(0x20491880122298bb2be,25,51),(0x162aa672724facd0b84,26,51),(0x1f8341305e37f226736,27,39),(0x2df48847d978cefadb2,27,49),(0x7059f6116ae341603e,28,51),(0x5581374a90ac67abe8,29,29),(0x1e5efe9507a93d8e40,29,31),(0x8ea77175ffff5ba7d0,29,37),(0x21baa6b9ff8fbf1b0ae,29,40),(0x13dd230a6f604916b2,30,44),(0xac1d52a21c02850e3a,30,51),(0x1f892abcdb03e85dc8,31,31),(0x69a9de3aa174f55a11c,31,35),(0x114b32e2c26ef05954,32,44),(0x8a5e7affcd850d802dc,32,50),(0x3fd1f9c101cdd613caa,33,51),(0x115192b37cce3c62d10,35,38),(0x799b22163adaad0e28,35,41),(0x2059e75f07a399567c,35,43),(0x43b9b39c4bf0fafaf8,35,44),(0x55a0517a157e2b535e,37,44),(0x1669ca41c8ca59ccc,38,38),(0x5cb7431f05b8bc580,38,43),(0x10acda0b2987a89c56,38,44),(0x50c4c12eb122dd5a1c,38,49),(0x19cac5fe3709462f1fa,38,51),(0x3117e7c8d2f78da89c,41,48),(0x27b66cef1e38c6b610,41,49),(0x763378ff7f28ea14af,41,51),(0x26bc61089be2eac96a7,43,46),(0xd66d5ba09c501cd06d,43,49),(0x11c61ff2d82fb4ad853,43,50),(0x1a04ea16377585b30,43,51),(0x1ffd7c19e220b97fc,44,44),(0x264b33ea0a8b58fc823,44,46),(0xc68aef4d6367b9ab73,44,49),(0x12575b21a1a906b9875,44,50),(0x8a8dc4806c418590ca,46,48),(0x1020830b9d8a28aa884,47,47),(0x1dbfb88f117ecab9de1,47,49)]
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
theorem conclusion : AffineWireTree.Solves t122 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N122

namespace W113Vega13.C12.N126
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t126.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x24548da5adaa1584bc,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13202032c032b022a022902261925321f7d0f]⟩,⟨2,0x4954791b3e81ecc6b4,0x2001100111000,[.raw 2 0x3f5f57f 8 0x132020133020604]⟩,⟨2,0xaa9fb4b9db9c21314,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13202492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115]⟩,⟨2,0x21158e09cd0749f26c,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x813e517c238330938,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13302012c192801261907]⟩,⟨2,0x426fc1442089488e4,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x14b28744908d4210c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x27ca27ba8451482084,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302013102]⟩,⟨2,0x1dc11427cdf4cb1b0,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13002013302]⟩,⟨2,0x2e55b75f2cad97a800,0x1001001010021,[.raw 2 0x1f7ddfd 10 0x1340201330131012706]⟩,⟨2,0xe1bb7052cbb8d27c8,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013302]⟩,⟨2,0x9ca51ff41d49ed190,0x110110101120,[.raw 2 0x35d775f 10 0x1330131012706013402]⟩,⟨2,0x1a3c953fcf20a8a7d0,0x110110121100,[.raw 2 0x35d775f 15 0x19331931012b19270126190b013402]⟩,⟨2,0x9450bffa2370f5d60,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x1340201330131012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t126.length) := [(0x29aead7490ec16e85c0,3,16),(0x17afaa5d4b09d9b340,3,23),(0x11c453065a06576df60,3,25),(0x8b7226987bebfb17c8,3,32),(0x2842e1ae46db00c310,7,18),(0x11bc04bfc2daf68bcd8,7,21),(0x47486c76ec4bfb0b30,7,23),(0x47486c76ec4bfb0b30,7,32),(0x29cb4d65e332a04e8,10,38),(0x4c04e59937b34cb6d8,13,14),(0x1de127735c0bffd88,13,17),(0x4f87cd652959096550,13,35),(0x2f7186ccb2a872200,13,38),(0x3b7f16a52a8303e46c,13,40),(0x4692c9b6dce831564,13,43),(0x5500c492e6c0b95fc,13,44),(0x39a75e7e5512bc9d8,13,45),(0x8ca5a4e7ccab223670,14,35),(0x3da586e9d8c56e5cc,14,43),(0xc9d0a5776116c9d8,14,44),(0x8c4ec09df5a952908,14,50),(0x7b2b9825b8724a1e8,15,50),(0xbe4ba3fa7b83cfc40,16,18),(0x28eeb387896b0e53c,16,43),(0xf1570084f1d9e364,16,44),(0x7b31cdecf31d0c1020,16,45),(0xb1f8c898731fa926,17,43),(0x2d7182a8a5ca33cd2,17,44),(0xf54d148430a165f38,17,50),(0x59256edd1b9e6a44e,18,43),(0x907e9130f23736fe0c,19,50),(0x3112692c70cb15d00,20,43),(0x6bab1bfe64b985d0,21,43),(0xf9a22e5a107d22e,21,44),(0x4c9aec726ecd3b6f0,23,43),(0x8f023ad09fa829bc8,24,36),(0x414cade944602593c8,24,45),(0x1b425b1b6f0371da4,25,49),(0x1b212ed86ff57bd0ec,25,50),(0xa785f84321566550,25,52),(0xa6e25c5071f0d0afc8,26,35),(0xf017b9ce72476eec,26,43),(0x31de893b0e153a640,26,45),(0x5a57be9051464e41c8,26,52),(0x468a9319dfa9c1c6e8,27,35),(0x59104d16c1ec02328c,27,37),(0xadcbf71be0cd51154,29,37),(0x1b038c95f5e79c450,29,42),(0x45417ebd58da5d8e00,30,31),(0x2f94fb4db2fcd7cf0,30,43),(0x3352d438c67e541d20,31,32),(0x18034ea747d4c39d80,31,35),(0x169c2e1f9f11c889c,31,45),(0x443a1b2ce6cdd392,32,44),(0x7353f954650e0f4640,32,47),(0x175924e63a02371ae34,32,49),(0x48547a8f4a724b4b60,33,35),(0x8641c86408e7aa070,33,43),(0x2b00c06a0f7822e2,33,44),(0x1e2901a9a600f4408c,35,38),(0x260fb28f9eaada2da0,35,42),(0x972cc9ca030e63ba,38,38),(0x3477f14956c36f800,38,39),(0xdedc3138f4a674b5,38,43),(0xaff5ffdc502c0ac3,38,44),(0xe9a3e63d0d774e2c4,38,47),(0x8f882560470842a30,38,50),(0xe9a6f6c2878920ffc0,39,40),(0x110f43d345cf79f364,39,42),(0x422f0866136aa5a8,41,43),(0xc4d17607dcba9246,42,44),(0x10bf795e1a85be62c4,42,49),(0xa56e722b6b7c75e2e,42,50),(0x38f3fda83f522891,44,44),(0x8c9795ba1ccc559d,44,52),(0x143b2eb6153bfb2678e,49,52),(0xbd626dcb162f676e22,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t126 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N126

namespace W113Vega13.C12.N127
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t127.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xdddba184765e00,0x2001100111000,[.raw 2 0x3f5f57f 8 0x132020133020604]⟩,⟨2,0xd2e63a35431ab0,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13202032c032b022a022902261925321f7d0f]⟩,⟨2,0x203cf720f5b030,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13202492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115]⟩,⟨2,0x3e70ab36e718b0,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13002013302]⟩,⟨2,0x106f3b4d1776d30,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0xcc75b8ed774eb0,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0xfc799aa050b20,0x102101111000,[.raw 2 0x37dd57f 6 0x13102012f02]⟩,⟨2,0xa7e22fa7e1eea0,0x210110101100,[.raw 2 0x3dd775f 6 0x13402012e02]⟩,⟨2,0x639091f8d3cd30,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12e02013402]⟩,⟨2,0x353b0570d79f20,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t127.length) := [(0x5c056300bcaf920,3,16),(0x4c9ce8a2123da0,3,18),(0x101d0ac4a66480,3,25),(0x52bbb2c15863530,3,46),(0xa37f2ed59fd2a20,3,51),(0x36e9453e22c9160,6,26),(0x1765b66154bf2a0,7,21),(0x19fce75de05f960,13,14),(0x41e1e6edd125c0,13,22),(0x239ab1286cb280,13,38),(0x201166aceb1f4c0,13,40),(0xdfdc8c875afa2,13,43),(0x4bbf63515f220,13,44),(0x26a5be6b23828c0,13,48),(0xa559d8e0570540,14,32),(0x4ec7a4c432b2a0,14,35),(0x1d8f91208c213a,14,44),(0x433c55c9070b5e0,15,35),(0x1bc8d99779860,15,43),(0x1102040ecd5cec,15,44),(0x12c1ed598300520,16,35),(0x1cc19023713658,16,43),(0x1246eb4e9350b6,16,44),(0x82f66d60fc02f0,17,50),(0x2e259acf1be000,18,36),(0xcfed910cb544a,18,43),(0x284343bed6ea8,18,44),(0x2c8cd3bbefe6a40,19,50),(0x13b27cd060bcc00,20,45),(0x1de54e80438740,21,39),(0xa2f648bde27f30,23,50),(0x37422d1f85960,24,35),(0x9efe50aa70150,24,44),(0x2fc5acc7cffd370,24,45),(0x455d469aaefb40,25,39),(0x1f133b1b1cc9a00,25,40),(0x145c94c8d94ae0,25,49),(0x80cec80b384c80,25,50),(0xb900599f491e90,25,52),(0x3713e76065a1d40,26,35),(0x1354d73b2b6770,26,43),(0xa2e5ae740442e0,27,29),(0x4c25ecdb2dfd860,27,35),(0x6f9a275a8fdaf0,27,39),(0x1c586b7bc394c40,28,36),(0xd8aa8c0a14e0,29,42),(0x15a577443f5270,29,43),(0x533eed5910f30,29,44),(0x1c7d53c64110d20,30,31),(0xca1a7c6e731e80,31,32),(0x1f790552ce14280,31,35),(0x362e4f16eb8ace0,31,36),(0x751e72bd6078e0,31,39),(0x2979a159882870,31,43),(0x1ac3d41a9de9ce0,31,45),(0x3777d29d10d3250,32,49),(0x178175309156480,32,52),(0xecc6e7cf781c0,33,43),(0x4bbf63515f220,33,44),(0x2488079ca40f560,33,50),(0x33f7bccb5a5d80,35,42),(0x386663953a60550,36,49),(0x381b91c20054ea0,37,52),(0x104c022c243a8,38,38),(0x5f60173d30f6c,38,43),(0x3aa5a1bee1d06,38,44),(0x1cc8b643dc0620,38,47),(0xb1f4b0d9fef70,39,42),(0x1fff6916fd4618,41,52),(0x33600729b3a98,42,44),(0x59dfb6a201cb0,42,49),(0x1302e6ce452340,42,50),(0xbc2586c6079e8,42,52),(0x1045c1150c6f17,43,46),(0x3505489cd3788,43,49),(0x5dbac0dca1e2fc,43,51),(0x504a014072b9d4,44,46),(0xb9eae50efcd08,44,50),(0x29f46522c6ccf3,44,51),(0x31f6b6bb8ae42f8,45,50),(0x1c12cea757104b8,48,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t127 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N127

namespace W113Vega13.C12.N128
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t128.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x8acf6b671e46d77e888,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13202032c032b022a022902261925321f7d0f]⟩,⟨2,0x2c116bc3cfd08099088,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13202492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x44c20c4a1de6a833c98,0x2101111000,[.raw 2 0x3fdd57f 8 0x13302012f020b04]⟩,⟨2,0x5cac4e60cd95006cc58,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x5bdf4f6fce2fb64250,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12f020b04013302]⟩,⟨2,0xfa862986c8de012b0,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x3fad84176600f9ad500,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907012e02]⟩,⟨2,0x1aec3a9222919201c60,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x18ebd02bdf8ac1c6260,0x1110010020111,[.raw 2 0x15f7fd5 28 0x102c202b032a1e211e1a01a01001be0f01a00e01be0d06eb13013302]⟩,⟨2,0x22f0256532691698608,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t128.length) := [(0x9ee3b2da1147569a7e0,3,15),(0xf2b387e07a121503e20,3,16),(0x1fb7fd2f4d6433e048c0,3,25),(0x9216aaf2137cce2b8,3,41),(0x3f63cf6ea8a80e02db0,7,18),(0x1f415151bf062d204e0,7,42),(0x11ec0767bb0dbf4700,10,38),(0x5967ff6fcdf63f6b010,11,16),(0x3ee546768dc220db780,11,25),(0x228fa758fcb119f40ff0,11,32),(0x109f9ac291c0cf351b8,11,41),(0x919a537bc083c9a5880,13,14),(0xd67979e5b97b180b20,13,17),(0xf1c8f6af60c5275650,13,24),(0x11812ad07d042393a8,13,38),(0x193250395b22fb5d68,13,44),(0xb460b1ab68faabe9378,14,39),(0xcdbfc7b511ab718de8,14,43),(0xa6afd059b6a55b5388,14,44),(0x97b08b2c27d3591e290,14,51),(0x156eef1a6b293396a140,15,35),(0x4d440a07f693f130d8,15,43),(0x62e91bc2021f0ab950,16,16),(0xd38f9bd14c24928fb0,16,35),(0xcdd7b5d1a0a2dd660,16,44),(0x2a50732f3e2139aa220,16,50),(0x2ea4dc69edaf4a91b8,17,44),(0x20c727e526a1d33c1a,18,43),(0x37c2ec5b8cc2df7cf8,18,44),(0x4fed954da00c91400e8,18,50),(0x10ddbb50df97626d8070,19,35),(0xba0e0ac877d2ea822a,20,43),(0x19cfa404d9c1e297f8c8,20,45),(0x28887d400ca78b7c5a8,22,45),(0x5fc19415a2fb048300,23,43),(0x1fbe12aed53db08f95f0,24,35),(0xc60983f4755838b6500,24,36),(0x5522f6179f31d3eaae,24,43),(0xa165c728fd8ec26518,24,44),(0x267c8a0c2fa6c3e5d58,24,45),(0x89dc6d57fdcfd826828,25,49),(0x271dc62d56b940a2520,25,50),(0xfdaa1a54bd98109fec0,26,35),(0xf0798e65ecb249df6,26,43),(0x1762829ac79adb1835b0,27,35),(0xb693fcb0fa94a490ac0,27,37),(0x16b502aee7f9fe5bb0,27,44),(0x7f6d46de96e98b43a80,27,45),(0xecf5f73abcb7da9a808,27,51),(0x32590d2d511a2aa338,29,42),(0x893814e440ae3e7610,29,44),(0x3f03f50b6014246a938,29,51),(0xefc6eab74ff05fa49e0,30,31),(0x654e7862b4514174f60,31,32),(0xf0fc1eaf782b41c6de0,31,36),(0x19e5babf4d17e63024a,31,43),(0x49d8e06d10e3eedf90,31,44),(0x7cbb796cfc83a4b1e98,31,45),(0x1b7ececc6110e47cb88,32,39),(0x3df23d21911e9c59af8,32,49),(0xd1a02d4c24fbe6ddfc,33,43),(0xc15d3129ded847eb910,33,50),(0xbb0f08264205b43990,34,42),(0x231953c1ddd8e1c0c8,35,41),(0xa732d83862a15bfc68,35,42),(0x3ac0558b52f148327e28,36,49),(0x135e023586a8497268,38,38),(0x202670285e8141c373,38,43),(0x3e52be6818e71e0cc,38,44),(0x797d609c0941d0981c,38,45),(0x17a91a7249253128248,38,47),(0x139f79659ef417dcb54,38,51),(0x56b4e9ee0fddc6dd80,39,42),(0x4e12ad15169e1eb9f00,39,45),(0x138e4d50fd10cceae2,41,43),(0xb17dd1913350fb881,42,43),(0x11dff2ca11ed7f1b08,42,44),(0x606bccb40ca20a04b4,42,51),(0x90d76bdfe26ed2250,43,43),(0x2114cca549703f46064,47,47),(0x38fe944bc04960742a44,48,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t128 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N128

namespace W113Vega13.C12.N136
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t136.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,41851,0x1010010201110,[.raw 2 0x1df7f57 15 0x13701330131061931012b012a1907]⟩,⟨2,0x2e29c,0x2101101010001,[.raw 2 0x375ddfd 10 0x1380201370133013106]⟩,⟨2,9006,0x2101101011001,[.raw 2 0x375dd7d 10 0x1380133013106013702]⟩,⟨2,0x488e0,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x2f849,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013202]⟩,⟨2,33215,0x1010010001112,[.raw 2 0x1df7f57 11 0x133021931012b012a1907]⟩,⟨2,93532,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13302013102]⟩,⟨2,14612,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,54672,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013102]⟩,⟨2,69860,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,2351,0x1001100110201,[.raw 2 0x1f5f5fd 27 0x4b381930192f322d042c032b022a32233222141c14186417013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t136.length) := [(4050,0,0),(7451,0,1),(7523,0,2),(8237,0,3),(7769,0,4),(8243,0,5),(7739,0,6),(8283,0,7),(7803,0,8),(7597,0,9),(8547,0,10),(7996,0,11),(8097,0,12),(4049,1,1),(8562,1,2),(7094,1,3),(8034,1,4),(7548,1,5),(8256,1,6),(7606,1,7),(8258,1,8),(8298,1,9),(7282,1,10),(8091,1,11),(7296,1,12),(22171,1,43),(4063,2,2),(8016,2,3),(8104,2,4),(7588,2,5),(8202,2,6),(7236,2,7),(7414,2,8),(8324,2,9),(7096,2,10),(7967,2,11),(8198,2,12),(3527,3,3),(7608,3,4),(8438,3,5),(7594,3,6),(9076,3,7),(8668,3,8),(7460,3,9),(8420,3,10),(8111,3,11),(7054,3,12),(0xc0d32,3,55),(4032,4,4),(7538,4,5),(8250,4,6),(7696,4,7),(7976,4,8),(8272,4,9),(7622,4,10),(8029,4,11),(7780,4,12),(4047,5,5),(7412,5,6),(8180,5,7),(8138,5,8),(7328,5,9),(8790,5,10),(7527,5,11),(8142,5,12),(4039,6,6),(7354,6,7),(7992,6,8),(8090,6,9),(7210,6,10),(8055,6,11),(7854,6,12),(0xe10bc,6,49),(74976,6,57),(3918,7,7),(7530,7,8),(7406,7,9),(8942,7,10),(7331,7,11),(8608,7,12),(0xbbe38,7,56),(3561,8,8),(8000,8,9),(7718,8,10),(7747,8,11),(8508,8,12),(4067,9,9),(6990,9,10),(8337,9,11),(7958,9,12),(45687,9,43),(0x16a07e,9,48),(0x56580c,9,55),(4314,10,10),(8087,10,11),(8318,10,12),(3571,11,11),(7697,11,12),(3428,12,12),(39658,13,43),(0x2a1d1,13,57),(59956,14,29),(20141,14,43),(20774,14,57),(6471,16,43),(20206,17,43),(0x22f6c,17,57),(33120,18,43),(5626,18,44),(19600,19,43),(0x6c010,23,49),(0x2fe46,24,32),(0x154e14,24,35),(7166,24,38),(0x258ec,24,45),(0x9392f,24,51),(0x9de45,24,53),(0x49e47,24,55),(0x9d576,24,56),(1766,26,43),(71660,27,52),(0xb8a17,27,57),(12400,28,43),(88009,28,57),(0x8afe4,29,35),(0x29d9b,29,40),(6283,29,44),(0x61f05,29,50),(0x9e69a,29,56),(0x2deac,29,57),(0x17a20e,34,48),(0xb942c,34,53),(42982,35,43),(51548,35,44),(78283,35,49),(0x27eba8,35,54),(8333,36,44),(0x60922,36,49),(51392,37,44),(0x1359ef,37,49),(0x71575,37,54),(1112,38,43),(0x5de08,40,54),(78877,43,57),(28592,44,48),(10293,44,53),(10780,44,55),(4834,44,56),(0x12cb02,45,49),(0x15f1f0,45,54),(0xc06df,46,57),(0x140923,47,52),(0x133ea2,48,49),(0xf343a,48,54),(0x1ce548,49,56),(0x11c576,49,57),(0x38fc6,51,53),(0xec57d,51,55),(0x1499ed,52,56),(15756,53,57),(34623,54,55),(0x22fdc,55,56),(0x50772,56,57),(0x82736,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(633,![2,17,-13,15,3,2,-12,1,-3,-33,-31,33,40]),(1797,![7,17,-17,22,-1,13,12,3,-40,26,-7,-17,8]),(745,![20,-23,-21,21,-14,21,-20,27,1,-22,40,-10,8]),(44073,![0,1,-1,4,0,-1,0,-3,-2,0,1,-2,3]),(1300,![2,-11,12,-40,-2,10,4,31,20,0,-12,18,-30]),(2099,![1,-4,7,-6,2,-9,9,1,-18,40,9,-10,-10]),(971,![24,-6,9,6,-21,-24,-13,10,40,-5,37,-37,-8])]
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
theorem conclusion : AffineWireTree.Solves t136 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N136

namespace W113Vega13.C12.N137
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t137.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,1073,0x1101201010001,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x390a9,0x1001100111200,[.raw 2 0x1f5f57f 15 0x193919331931012c0126190b013202]⟩,⟨2,46602,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013202]⟩,⟨2,0x47b0d,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,71412,0x1101001210001,[.raw 2 0x177ddfd 8 0x138022304012702]⟩,⟨2,47707,0x101101210001,[.raw 2 0x375ddfd 15 0x1931012b012a190701370133013106]⟩,⟨2,15830,0x1110010200110,[.raw 2 0x15f7fd7 8 0x137020b04012802]⟩,⟨2,0x18ac0,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13302013102]⟩,⟨2,71427,0x1010010001112,[.raw 2 0x1df7f57 11 0x133021931012b012a1907]⟩,⟨2,80031,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,834,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,36742,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t137.length) := [(12098,0,0),(22919,0,1),(22436,0,2),(21995,0,3),(21015,0,4),(23454,0,5),(23191,0,6),(23369,0,7),(23489,0,8),(22945,0,9),(22352,0,10),(21261,0,11),(20675,0,12),(11577,1,1),(22765,1,2),(22354,1,3),(22582,1,4),(22322,1,5),(22490,1,6),(22522,1,7),(22253,1,8),(22244,1,9),(22003,1,10),(22632,1,11),(22570,1,12),(11214,2,2),(22771,2,3),(22934,2,4),(22267,2,5),(22289,2,6),(22311,2,7),(22259,2,8),(22412,2,9),(22480,2,10),(22829,2,11),(23201,2,12),(11830,3,3),(23039,3,4),(22648,3,5),(21982,3,6),(22382,3,7),(22576,3,8),(22011,3,9),(22363,3,10),(22740,3,11),(23284,3,12),(0x396e0,3,35),(13641,3,38),(0x18e10,3,43),(12372,3,44),(0x2bfbe1,3,45),(0x14e55e,3,48),(0xe5029,3,50),(0xa13fc,3,52),(0x24f501,3,55),(0x68ad5,3,56),(12025,4,4),(21616,4,5),(21918,4,6),(21711,4,7),(21582,4,8),(22032,4,9),(22579,4,10),(23732,4,11),(24291,4,12),(11682,5,5),(22873,5,6),(23191,5,7),(23418,5,8),(22948,5,9),(22669,5,10),(21728,5,11),(21602,5,12),(11684,6,6),(23234,6,7),(22814,6,8),(22748,6,9),(22459,6,10),(22730,6,11),(21904,6,12),(13186,6,49),(11562,7,7),(23073,7,8),(22675,7,9),(22463,7,10),(22338,7,11),(21594,7,12),(0x5601c,7,28),(0x4f10ff,7,35),(0x2f40d9,7,56),(11764,8,8),(23152,8,9),(22948,8,10),(21431,8,11),(21410,8,12),(11762,9,9),(23451,9,10),(21606,9,11),(21617,9,12),(0x240c7,9,43),(0x49306a,9,48),(0x291506,9,55),(11758,10,10),(21931,10,11),(22435,10,12),(46634,10,43),(12333,11,11),(24138,11,12),(0x2ede4,11,43),(0x139fe1,11,53),(12177,12,12),(58280,12,43),(15290,13,24),(0x673be,13,35),(0x1fdb7,13,51),(0x625eb,16,35),(30496,24,24),(31461,24,29),(0x2e1a2,24,34),(9556,24,38),(0x3fc7f,24,47),(0x9fcdf,24,53),(0x95a6e,24,55),(36994,25,51),(35091,30,51),(0x27c63,31,50),(8811,34,38),(26960,34,45),(0x63ae8,34,48),(71144,35,36),(0x1e2c3,35,43),(60359,35,44),(0x13339f,35,49),(0x32ce7,35,55),(37349,36,44),(0xb8b62,36,49),(0xe6dda,36,51),(11452,37,44),(302,38,39),(1546,38,43),(561,38,44),(67740,38,49),(0x52aaa,39,56),(0x4687a,40,54),(52369,43,48),(60328,43,53),(5393,43,54),(0x26af0,43,56),(19207,43,57),(13002,44,45),(38,44,48),(25139,44,56),(0x56c46,45,49),(0x7abeb,45,54),(74962,46,53),(0xab1bc,47,53),(0x7e8ab,47,55),(0xf0dd7,48,49),(0x21438a,49,56),(56408,50,50),(0x3bbb0,52,56),(0xe65f3,55,56),(0x157fdb,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35111,![1,1,-1,1,-1,1,-1,0,1,-4,-4,3,2]),(123,![40,4,-11,-5,-37,24,20,25,21,1,-13,-17,-38]),(31,![11,-23,-28,-8,1,-5,-1,31,7,31,-2,0,40]),(1927,![10,38,-16,-7,-7,-2,34,-24,-40,28,-14,4,11]),(972,![16,-9,-6,-12,-17,12,-2,2,21,31,26,-40,-26]),(0x35119,![1,1,0,0,-1,1,0,1,2,-4,0,1,-3]),(2600,![5,5,-5,-40,-5,-12,27,8,-12,13,4,21,-7])]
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
theorem conclusion : AffineWireTree.Solves t137 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N137

namespace W113Vega13.C12.N138
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t138.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1007c700,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013202]⟩,⟨2,0x256d454,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a012919250a13141214117d0f013802]⟩,⟨2,0x2b6139b,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13302013102]⟩,⟨2,0x9d15db1,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013102]⟩,⟨2,0x13a7ede5,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x119d381,0x1010010201110,[.raw 2 0x1df7f57 20 0x13801370135012d020b020b1931012b012a1907]⟩,⟨2,0x2aeec6f,0x1110010200110,[.raw 2 0x15f7fd7 8 0x137020b04012802]⟩,⟨2,0x5239dc2,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x2071ca,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t138.length) := [(0x1009fa,0,0),(0x2017f3,0,1),(0x202084,0,2),(0x201c99,0,3),(0x201ec3,0,4),(0x2018e5,0,5),(0x201ecd,0,6),(0x201e90,0,7),(0x201a05,0,8),(0x201f90,0,9),(0x201d81,0,10),(0x2022ce,0,11),(0x201bf3,0,12),(0x100c8b,1,1),(0x201be0,1,2),(0x201ee9,1,3),(0x201b51,1,4),(0x201c59,1,5),(0x201e14,1,6),(0x201dda,1,7),(0x201d15,1,8),(0x201eb6,1,9),(0x201f1c,1,10),(0x201c99,1,11),(0x201a6f,1,12),(0x1009b1,2,2),(0x202173,2,3),(0x201991,2,4),(0x202249,2,5),(0x201d0d,2,6),(0x2019f6,2,7),(0x202147,2,8),(0x201b25,2,9),(0x201ab2,2,10),(0x201700,2,11),(0x201ef5,2,12),(0x10081f,3,3),(0x201c7f,3,4),(0x20195e,3,5),(0x201da8,3,6),(0x202049,3,7),(0x20177d,3,8),(0x201b45,3,9),(0x20197d,3,10),(0x202115,3,11),(0x20160e,3,12),(0x40951da,3,55),(0x100d29,4,4),(0x202075,4,5),(0x201afa,4,6),(0x201b87,4,7),(0x202084,4,8),(0x201a3f,4,9),(0x201b21,4,10),(0x201793,4,11),(0x201da0,4,12),(0x100b34,5,5),(0x201ad6,5,6),(0x201b6d,5,7),(0x201591,5,8),(0x201c13,5,9),(0x201d07,5,10),(0x2021f9,5,11),(0x2018fc,5,12),(0x100be0,6,6),(0x201a23,6,7),(0x201e16,6,8),(0x2019e9,6,9),(0x201d04,6,10),(0x201779,6,11),(0x201e9e,6,12),(0x412915,6,44),(0x100cda,7,7),(0x201d89,7,8),(0x2019fd,7,9),(0x201b48,7,10),(0x201b16,7,11),(0x20212b,7,12),(0x100ca9,8,8),(0x201b27,8,9),(0x2018a3,8,10),(0x20236f,8,11),(0x2018a8,8,12),(0x101067,9,9),(0x201d36,9,10),(0x2011c0,9,11),(0x201e22,9,12),(0x60d27e,9,36),(0x32022,9,43),(0x20aed56e,9,48),(0x4368ca23,9,52),(0xf76fbb33,9,55),(0x100ce9,10,10),(0x201cad,10,11),(0x201d53,10,12),(0x100ce3,11,11),(0x201e4d,11,12),(0x38e40a00,11,36),(0x1c30d74,11,43),(0x34d739ef,11,52),(0x52388c,11,56),(0x100aab,12,12),(0x690aa569,12,24),(0x2f666b4,12,43),(0x2667493,13,43),(0x3694297,13,51),(0xafa0519,14,29),(0xfe757d,14,43),(0x1895bb38,14,56),(0x48714ca,16,51),(0xcfa0f9,17,43),(0xf2f4595,18,24),(0x4121a80,18,29),(0x1ea600b,18,43),(0x3cd4062,18,52),(0xbe72b42,18,53),(0x2b2e9f79,18,56),(0x3023c40,23,29),(0x159eff2,24,28),(0x7a95196,24,32),(0x581c68e0,24,35),(0x3cb7e3c,24,37),(0x4d5861,24,43),(0x121b77ad,24,48),(0x164d2f24,24,51),(0x666eb87,24,53),(0x53738f8,24,55),(0x1742c7fe,29,35),(0x7a0a3,29,43),(0x27ab4f6e,29,50),(0xd67194,29,51),(0x4b9d01b2,34,36),(0x33260e51,34,48),(0x4cbff7b,34,53),(0xa455f62,35,53),(0x4cda2f7e,35,54),(0x70cd03,36,44),(0xd4272449,36,49),(0xa160c083,36,51),(0x162f907,37,43),(0x9e5587,37,44),(0x8c69cc2,37,49),(0x115182,38,43),(0x25b557,38,44),(0x32f9a70,38,54),(0x1ed8b82,43,46),(0xcb69fd,43,53),(0x700ca,44,50),(0x1793a19,44,52),(0x1745f02,44,54),(0x1123240,44,55),(0x66d246c6,45,54),(0x3818687,45,56),(0x3cabfbf7,46,51),(0x16e3f7bd,46,53),(0x2cf6fcf3,47,52),(0x14095a81,47,56),(0x44191e71,48,49),(0x49cc0722,49,54),(0x16cfdca4,50,54),(0x2e891016,51,55),(0x22c53f54,51,56),(0x1f9d892,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6546b,![8,2,8,-13,-4,-14,15,25,40,-20,-22,6,-14]),(0x18a985,![0,16,-22,11,-2,26,-24,-35,-9,-6,-6,1,40]),(0xdecec,![12,6,27,-8,-19,-4,-40,3,22,-24,24,-31,2]),(0x23b65a,![10,-1,-7,1,-4,-15,6,8,-9,40,8,-34,24]),(0x2bc8df9,![1,-3,-3,4,0,2,0,1,2,-1,2,-1,-1]),(0x74c77,![7,-34,-31,40,1,18,3,7,24,-5,24,-9,-10]),(0x732cc,![16,6,-7,-40,-20,21,17,27,17,-9,-15,-4,-28]),(0x9b8ac,![28,13,-35,28,-25,30,-11,-18,28,-11,-6,-40,33]),(82037,![10,-20,-13,16,-1,7,-4,17,7,-36,11,40,6]),(0x2424c5,![3,2,-40,-8,9,8,38,-9,-15,34,-32,35,29])]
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
theorem conclusion : AffineWireTree.Solves t138 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N138

namespace W113Vega13.C12.N139
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t139.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x38280,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x3990d,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x25de8,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,24209,0x101201011001,[.raw 2 0x377dd7d 11 0x13702192d012c01291907]⟩,⟨2,0x1e5a8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013202]⟩,⟨2,14475,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013102]⟩,⟨2,0x1b66f,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x19597,0x100101111200,[.raw 2 0x37dd57f 15 0x1937012c012632243223190b012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t139.length) := [(1566,0,0),(4107,0,1),(5397,0,2),(4455,0,3),(7467,0,4),(5919,0,5),(6489,0,6),(4741,0,7),(4808,0,8),(5429,0,9),(5198,0,10),(6359,0,11),(5575,0,12),(3111,1,1),(5628,1,2),(4664,1,3),(6016,1,4),(5273,1,5),(6060,1,6),(4802,1,7),(4458,1,8),(5532,1,9),(5225,1,10),(5908,1,11),(4818,1,12),(3061,2,2),(6686,2,3),(5452,2,4),(5067,2,5),(4364,2,6),(5111,2,7),(5832,2,8),(4926,2,9),(4945,2,10),(4462,2,11),(5122,2,12),(16489,2,43),(1981,3,3),(6666,3,4),(5521,3,5),(5392,3,6),(4638,3,7),(5194,3,8),(6524,3,9),(4455,3,10),(3766,3,11),(5922,3,12),(31279,3,42),(91590,3,45),(2126,4,4),(5044,4,5),(3912,4,6),(5526,4,7),(6507,4,8),(4766,4,9),(5475,4,10),(4324,4,11),(4512,4,12),(2229,5,5),(6093,5,6),(6191,5,7),(5158,5,8),(5330,5,9),(6338,5,10),(5865,5,11),(6077,5,12),(2685,6,6),(5885,6,7),(5614,6,8),(5538,6,9),(5697,6,10),(6076,6,11),(5094,6,12),(0x98f09,6,49),(2656,7,7),(5500,7,8),(6028,7,9),(5322,7,10),(5637,7,11),(5630,7,12),(0x14c6c5,7,14),(0x33323,7,32),(0x1224be,7,35),(5016,7,42),(46984,7,48),(2401,8,8),(5535,8,9),(5029,8,10),(5236,8,11),(6574,8,12),(1813,9,9),(6247,9,10),(7452,9,11),(5484,9,12),(2432,10,10),(5575,10,11),(5707,10,12),(2364,11,11),(5296,11,12),(0x37c34,11,43),(99393,11,44),(0x317c1,11,53),(2715,12,12),(0x1333d6,13,35),(0x1370f0,13,55),(0x42d35,14,39),(12222,14,43),(1576,15,43),(0xa7fad,16,35),(54431,16,55),(2887,17,43),(18929,18,43),(3424,23,29),(0xd90c2,24,35),(810,24,43),(7632,24,45),(0x5b634,24,48),(0x4a5f7,24,51),(17357,25,43),(1881,25,44),(5797,25,55),(7754,27,43),(22986,29,35),(5449,29,44),(0x10ce15,29,45),(0x32492,29,50),(0x209dd,29,55),(66,30,44),(0x6a6f9,32,55),(0x13adeb,34,35),(74566,34,44),(0x411059,34,45),(0x28965e,34,48),(0x13d55b,34,51),(0xd4398,34,55),(87116,35,44),(0x374dc6,35,49),(0x130014,35,52),(0x1f4863,35,55),(44754,36,44),(0x4fed2b,36,49),(0xbb9aa,36,51),(0x4ac94,37,51),(9703,39,42),(0x150370,39,45),(0x384e9,39,50),(0x134a23,39,55),(45514,40,47),(17,42,43),(1349,42,44),(48686,42,49),(745,43,43),(7688,43,50),(1489,44,44),(41959,44,49),(45834,44,50),(51343,44,54),(65121,44,55),(0xe068b,45,51),(0x5da37,48,55),(70694,49,50),(0x21fb2d,49,55),(0x8ddc2,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(49413,![0,0,0,0,1,0,-2,0,-1,-3,-3,4,3]),(52,![25,13,-13,-22,12,-13,10,8,-40,23,-13,-7,16]),(1129,![20,4,-6,-17,-22,8,-4,-2,17,40,0,-38,-9]),(23765,![0,4,-4,2,0,1,0,-2,0,-1,-3,-1,4]),(19730,![2,4,-4,-4,-2,2,3,1,-1,-2,1,4,-4]),(52601,![4,1,0,4,-3,-3,-2,2,2,-3,2,0,0]),(8,![40,11,-1,40,-30,-30,-15,20,18,-26,25,-3,-2]),(138,![14,7,-7,-13,-14,-13,-10,-7,21,40,38,-37,-17]),(1776,![8,-15,16,-20,-7,-12,4,29,16,-27,25,29,-40]),(600,![40,23,-22,26,-39,35,-35,4,14,-13,-19,9,-18]),(1437,![9,30,-29,-40,-8,9,27,2,-35,22,-1,27,-9])]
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
theorem conclusion : AffineWireTree.Solves t139 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N139

namespace W113Vega13.C12.N140
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t140
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t140.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x37408,0x1000100111200,[.raw 2 0x1fdf57f 12 0x136012e012d060132020904]⟩,⟨2,0x20a28,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x46598,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,77607,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013202]⟩,⟨2,15317,0x102101111000,[.raw 2 0x37dd57f 6 0x13102012f02]⟩,⟨2,17827,0x100101111200,[.raw 2 0x37dd57f 10 0x136020b020606012f02]⟩,⟨2,59553,0x1001100111200,[.raw 2 0x1f5f57f 12 0x136012e012d020908013202]⟩,⟨2,18807,0x101101110002,[.raw 2 0x375d5ff 11 0x1931012b012a1907013302]⟩,⟨2,0x18a8d,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13302013102]⟩,⟨2,35138,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013102]⟩,⟨2,14918,0x2010010001111,[.raw 2 0x3df7f55 10 0x133020136012e012506]⟩,⟨2,11693,0x110112100100,[.raw 2 0x35d77df 10 0x1360132012506013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t140.length) := [(880,0,0),(3435,0,1),(2952,0,2),(3281,0,3),(775,0,4),(3606,0,5),(3243,0,6),(2972,0,7),(3138,0,8),(3123,0,9),(3073,0,10),(2998,0,11),(2775,0,12),(1472,1,1),(2573,1,2),(2655,1,3),(2774,1,4),(2962,1,5),(2731,1,6),(2658,1,7),(2446,1,8),(2366,1,9),(2188,1,10),(2813,1,11),(2437,1,12),(1592,2,2),(1796,2,3),(3079,2,4),(2312,2,5),(2704,2,6),(2913,2,7),(2645,2,8),(2513,2,9),(2213,2,10),(2405,2,11),(2520,2,12),(1978,3,3),(3256,3,4),(3072,3,5),(2408,3,6),(2196,3,7),(2552,3,8),(2639,3,9),(3031,3,10),(2992,3,11),(2752,3,12),(0x1a3e1,3,18),(0x3b58e5,3,36),(0xdb7d2,3,45),(1035,4,4),(2528,4,5),(2840,4,6),(3060,4,7),(3077,4,8),(2992,4,9),(3412,4,10),(3447,4,11),(3663,4,12),(1757,5,5),(2749,5,6),(2600,5,7),(2482,5,8),(2501,5,9),(2140,5,10),(2781,5,11),(2405,5,12),(1358,6,6),(2640,6,7),(2611,6,8),(2636,6,9),(2487,6,10),(2459,6,11),(2385,6,12),(1419,7,7),(2490,7,8),(2456,7,9),(2188,7,10),(2659,7,11),(2686,7,12),(0xcd0e8,7,18),(0x316bf9,7,37),(1390,8,8),(2900,8,9),(2948,8,10),(2168,8,11),(2382,8,12),(1561,9,9),(3198,9,10),(2057,9,11),(2363,9,12),(0x2c8869,9,37),(1849,10,10),(2081,10,11),(2443,10,12),(1743,11,11),(3102,11,12),(0xc7d26,11,25),(0x226cb0,11,54),(1578,12,12),(0x2b3d4b,12,34),(0x1b1e2,12,43),(0x2cff5,13,18),(48721,13,24),(6421,13,43),(85621,13,53),(1578,13,54),(94107,15,51),(15925,16,43),(1608,16,51),(0x22c87,16,54),(47897,18,34),(0x5d9c6,18,35),(0x338e3,18,39),(0x5f0b0,18,54),(67420,20,47),(3483,22,51),(0x1e253,23,29),(87735,23,54),(12791,24,24),(0x17d2e1,24,35),(1960,24,38),(4477,24,43),(0x5f34b,24,45),(68667,24,51),(0xef831,24,53),(0x10125e,24,54),(55315,27,39),(0x20f05,28,51),(33325,29,31),(48157,29,35),(89236,29,40),(0x38bc0,29,45),(0xa600e,29,54),(15934,31,31),(35679,31,39),(5109,31,44),(98741,31,51),(48261,31,54),(0x57d3b,32,49),(35760,32,51),(0xbd040,34,36),(3787,34,38),(0x35ae4,34,45),(0x47433,34,50),(28656,34,51),(0x62631,34,53),(0x18e02f,35,36),(0x1a2ffa,35,53),(0x1b58de,36,49),(0xfca36,36,54),(0x16fec2,37,54),(10276,38,53),(46739,39,42),(0x10d1c8,39,51),(9759,42,51),(1958,43,43),(23985,43,46),(24985,43,48),(1359,43,54),(1692,44,49),(74223,45,47),(0x5ce12,45,51),(0x990b0,46,53),(2404,47,47),(0x56d16,47,52),(0x70e93,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(991,![27,8,1,-7,-40,23,14,-4,15,21,8,-37,-37]),(777,![8,19,7,-6,-17,26,5,12,-13,-21,-40,20,2]),(1154,![15,-10,4,9,-1,-26,24,17,11,-29,13,29,-40]),(1041,![9,4,-26,40,-2,19,-2,-12,-2,1,10,14,2])]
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
theorem conclusion : AffineWireTree.Solves t140 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N140

namespace W113Vega13.C12.N143
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t143.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3154338d47824010a04dc,0x210110101100,[.raw 2 0x3dd775f 10 0x1350133013106012e02]⟩,⟨2,0x6450290d2daa821318e04,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1350133012e06012802]⟩,⟨2,0x2e53c0f942b2237807b12,0x1010110201100,[.raw 2 0x1dd7f5f 14 0x12d0201360131012e022402230a]⟩,⟨2,0x1fb9f52af00518bc75e9a,0x1010210101100,[.raw 2 0x1df775f 12 0x12d0201360131012e022408]⟩,⟨2,0x20afdfa1c327b4b16764,0x2001101111000,[.raw 2 0x3f5d57f 10 0x1300201350133012e06]⟩,⟨2,0x2c0bd0f54fbf348dc5318,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013202]⟩,⟨2,0x19976ce2b24000aac237e,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x130020132022204]⟩,⟨2,0xcf596e61c42e81cd0af6,0x1101001020011,[.raw 2 0x177dff5 11 0x12e02012b192701261907]⟩,⟨2,0x59a9df64912b76401051c,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x42dc227388d9fc297fb9c,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12e0201350133013106]⟩,⟨2,0xb79e28a61b9a4511bf14,0x102101111000,[.raw 2 0x37dd57f 6 0x13102012f02]⟩,⟨2,0x1458d2ec8e8fd10d8aa10,0x110120101100,[.raw 2 0x35df75f 10 0x1350133013106013402]⟩,⟨2,0x2dd558f42a54eb0f12330,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1350133012e06013102]⟩,⟨2,0x1cd1e63d8c469cd4549b0,0x1010010200111,[.raw 2 0x1df7fd5 19 0x1933192d012c012b012a01293223320f013102]⟩,⟨2,0x586593ac5bd5e648a4c0,0x1010020001111,[.raw 2 0x1dfff55 10 0x1330201350134013106]⟩,⟨2,0x1fd2a4217acbf4d5e1370,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1370136013006013202]⟩,⟨2,0x9b71613fc0b82989aa8,0x110210000111,[.raw 2 0x35f7fd5 35 0x7d3701af3601c8356433192f4b2e052c012b012a019624321f321d281202c51b013002]⟩,⟨2,0x23675222547cba70bf22a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t143.length) := [(0x306a64388974e8b5003b0,3,41),(0x1a36b1ea6adcd47a222bc,13,14),(0xf882fb5ab2362968cc96,13,38),(0x3f56fdd0ad6d020803aa,13,40),(0x49db8075a28eff3651e,13,44),(0x16a4ec965af01236347d4,13,50),(0x271bd57aec18820a42e86,13,54),(0xb1cdf0bba76169e0f3a,14,44),(0x11fdfe9cb4957e761b00,15,44),(0x5447bfa71ec02c66820e,16,44),(0x24199a1ba4c4c86a09198,16,45),(0xd2105c417fe8a1a69d9dc,18,29),(0x1b3b63f4d8d52ec23b04a4,18,35),(0x5447bfa71ec02c66820e,18,44),(0xb7145e1cc4ece0b3ab3c4,18,48),(0x1ebdd97eeffeaeb0093800,18,55),(0x215adb630e47e1b1db2ce,20,51),(0x89535700c41db1edb1520,21,54),(0x311f90a3632b3dcbc78b4,23,25),(0x13c511dd50b69b6eb5c894,23,35),(0x2e29304985995f81f32c,24,29),(0x1018ba4086f2573dd30ec4,24,35),(0x4c16b49d63cdad594384,24,44),(0x14340d8beadd9eb4048650,24,48),(0x1189ac8d5bab85860b065c,24,51),(0x9898f6eb4f87630921154,26,35),(0xffe26764b7bc66aa60ffc,26,51),(0x11b2477de707a449519338,27,35),(0x3437cd2e0d2df3d196728,29,31),(0x7350fe4b8ba53c47b5a46,29,40),(0xc6898da1aaae38669098,29,43),(0x42db448eaf7bcd727948,29,44),(0x6f3d4a7748386bb23054,29,49),(0x2226c42fa00a981e94302,29,53),(0x274f363055f9910318ae0,30,31),(0xbe72a84e82c9cda91561c,30,53),(0x50ba05a52293d7b924318,31,32),(0xb6c086c2c7b1218b92c84,31,39),(0x327ecaf8477472c0bf456,31,51),(0x8b52e954d50da8fb0378e,31,54),(0x1a385d85f3f282bb60a0b8,32,49),(0xd18da5777f78625d5fbde,32,54),(0x73987a0cfb0c239124dd4,32,55),(0x59ab1859cf9af4e726cce,33,51),(0x3ded52c52579a39ed59ca,34,44),(0x875c0c744d303d5e84e4,35,42),(0x2f53186b08456997856688,35,55),(0x8dc5b961ebb3fc31a159,37,43),(0x1826b05c39d3dc45536e,38,38),(0x2949dcce05ccc618e145,38,43),(0x33a6922ecc0e0fca6930,38,44),(0x1ee9caf32b6dda3fb193f,38,54),(0x35aa4c9b792fd38a56148,39,53),(0x3343b8b423698f56db8c,40,41),(0x18862619a7ba2e1f85899,41,48),(0x6e5c38980a8af22890ce,41,49),(0x38c244ee7591fd8c8c32e,41,54),(0x102021fbee3a2ce55241,42,44),(0x17a0e7ea161c702f6d865,42,48),(0x5bf995835b3bbc9979d0,42,51),(0xc6d6919f974c22285cd3,42,54),(0x18fa63ff07ae02b66bb4a,42,55),(0x29808a3cce92b74df457f,43,46),(0xac28dbd0ccae1f4aaa1c,43,47),(0x1e86ee55dcbf47c70bda3,43,51),(0x1f7e2009ecdacae8f1931,43,53),(0x735a4eb23d2c14e638c6,43,54),(0x230b519457339816b5863,43,55),(0x50b65cf1fe94c32838b51,44,46),(0x3383e7962f262c605ac5,44,47),(0x10ffeb1ca41e482a26127,44,53),(0x23d933fe02d1352dff0fe0,45,55),(0x79f7af08a1db4dc47b940,50,50),(0x124bf3c57dece8070ba36c,53,53)]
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
theorem conclusion : AffineWireTree.Solves t143 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N143

namespace W113Vega13.C12.N144
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t144.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x20d76,0x210110101100,[.raw 2 0x3dd775f 10 0x1350133013106012e02]⟩,⟨2,68956,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,34483,0x1101001020011,[.raw 2 0x177dff5 11 0x12e02012b192701261907]⟩,⟨2,0x5134a,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1350133012e06012802]⟩,⟨2,67811,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12e0201350133013106]⟩,⟨2,0x20290,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x1340201350133013106]⟩,⟨2,78141,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,23667,0x1110010000211,[.raw 2 0x15f7ff5 15 0x1350133012e06012c192801261907]⟩,⟨2,9534,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,330,0x2001101111000,[.raw 2 0x3f5d57f 10 0x1300201350133012e06]⟩,⟨2,0x1cdc6,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t144.length) := [(17663,0,0),(36354,0,1),(36993,0,2),(37442,0,3),(36125,0,4),(37262,0,5),(37525,0,6),(37025,0,7),(37501,0,8),(37108,0,9),(37229,0,10),(37386,0,11),(36976,0,12),(17941,1,1),(36394,1,2),(36919,1,3),(36615,1,4),(37358,1,5),(36720,1,6),(37764,1,7),(36921,1,8),(37164,1,9),(37191,1,10),(36910,1,11),(37613,1,12),(18423,2,2),(36592,2,3),(37213,2,4),(36836,2,5),(36335,2,6),(36858,2,7),(36557,2,8),(36924,2,9),(36733,2,10),(36620,2,11),(37131,2,12),(18256,3,3),(37058,3,4),(36697,3,5),(36533,3,6),(36896,3,7),(36516,3,8),(36687,3,9),(36616,3,10),(36515,3,11),(36805,3,12),(18469,4,4),(36816,4,5),(37148,4,6),(36366,4,7),(37075,4,8),(36839,4,9),(36796,4,10),(37031,4,11),(36589,4,12),(18252,5,5),(36769,5,6),(36469,5,7),(36664,5,8),(36611,5,9),(36633,5,10),(36680,5,11),(36459,5,12),(18385,6,6),(37276,6,7),(36570,6,8),(36611,6,9),(36667,6,10),(36474,6,11),(36729,6,12),(0x3a6f7,6,54),(18326,7,7),(36912,7,8),(36453,7,9),(36695,7,10),(36752,7,11),(36071,7,12),(18261,8,8),(36646,8,9),(36632,8,10),(36531,8,11),(36742,8,12),(18338,9,9),(36683,9,10),(36744,9,11),(36626,9,12),(18333,10,10),(36657,10,11),(36674,10,12),(18306,11,11),(36853,11,12),(54754,11,44),(18193,12,12),(0x2e510,13,14),(81242,13,18),(20524,13,23),(8103,13,24),(0x21834,13,31),(6,13,43),(9817,13,49),(33707,13,53),(0x22daf,13,54),(0x48bf2,13,55),(15259,14,44),(0x2ca6e,16,18),(0x19e1e,16,23),(97336,16,24),(2526,16,38),(0x8a341,16,55),(93536,18,29),(0x241f2,18,39),(2943,18,48),(0x1f927,20,51),(46049,23,29),(0x4b9ef,23,34),(0x386ef,23,39),(0xb47b9,24,35),(0x297be,24,37),(14550,24,44),(0xa9590,24,48),(0x75795,24,51),(0x298b9,26,51),(0xc7f7b,29,49),(0x8ff00,29,51),(0x589b5,29,53),(0x30118,29,55),(32032,31,34),(0x55719,31,35),(20925,31,39),(19004,31,43),(0x5646b,32,49),(0x84af6,32,54),(0xfb370,34,51),(0x29d982,35,49),(0x2c5f6,35,54),(0x109b9b,36,49),(30514,37,43),(37947,37,44),(0x1172d2,37,49),(0x81ce4,37,54),(3550,38,43),(813,38,44),(27254,38,53),(5518,38,54),(0x7fb06,39,51),(0xdce45,39,53),(0x536ca,40,51),(386,43,43),(0x23552,43,46),(233,43,51),(6617,43,53),(19449,43,54),(0x28b70,44,46),(0x1b73d,44,51),(0x24387,44,53),(0x3d889,45,52),(0x30453,45,54),(0x19bdf7,46,48),(0xb35da,46,49),(0x227349,48,52),(0x4e7b3,49,51),(0xb6f01,49,55),(43087,52,53),(0x1532f6,52,54),(0x13bb65,52,55),(0x8feca,53,54),(0x9bec0,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1ba2d,![2,2,-3,0,-3,4,-2,-1,1,1,-1,-1,0]),(1069,![11,3,-22,6,-4,1,35,40,9,-16,2,-9,-24]),(2476,![21,-40,-22,-16,28,13,-22,29,-14,7,-2,-13,28]),(47993,![3,-1,0,0,2,-1,-2,-3,3,-4,0,-1,-2])]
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
theorem conclusion : AffineWireTree.Solves t144 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N144

namespace W113Vega13.C12.N146
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t146.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x19b50,0x210110101100,[.raw 2 0x3dd775f 8 0x135020304012e02]⟩,⟨2,0x1f5d2,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1350133012e06012802]⟩,⟨2,0x302f7,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,11530,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1350133012e06013102]⟩,⟨2,84725,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013202]⟩,⟨2,0x35b1d,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,24748,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,60016,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12e020135020304]⟩,⟨2,0x28fef,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t146.length) := [(2714,0,0),(5213,0,1),(4520,0,2),(4953,0,3),(4562,0,4),(5843,0,5),(4975,0,6),(5050,0,7),(5156,0,8),(4829,0,9),(4636,0,10),(5145,0,11),(4983,0,12),(2520,1,1),(5019,1,2),(4502,1,3),(4227,1,4),(6506,1,5),(3822,1,6),(5199,1,7),(5815,1,8),(3754,1,9),(4425,1,10),(4864,1,11),(4960,1,12),(2782,2,2),(5227,2,3),(5685,2,4),(3599,2,5),(5777,2,6),(5156,2,7),(4241,2,8),(6136,2,9),(5408,2,10),(4977,2,11),(4853,2,12),(0x1f7b60,2,51),(2383,3,3),(4850,3,4),(5979,3,5),(0xf2550,3,6),(5135,3,7),(5609,3,8),(3851,3,9),(4711,3,10),(4926,3,11),(5222,3,12),(0x1f3611,3,35),(0x1d647,3,43),(0x4dad68,3,48),(2820,4,4),(4299,4,5),(5004,4,6),(5250,4,7),(5035,4,8),(5322,4,9),(5763,4,10),(5054,4,11),(4645,4,12),(3234,5,5),(5306,5,6),(3930,5,7),(4572,5,8),(3951,5,9),(3321,5,10),(5662,5,11),(6219,5,12),(2215,6,6),(6299,6,7),(4898,6,8),(5011,6,9),(5655,6,10),(5112,6,11),(4002,6,12),(0x3be40,6,29),(2818,7,7),(3565,7,8),(6579,7,9),(5416,7,10),(5397,7,11),(4429,7,12),(0x27a4e5,7,35),(3485,8,8),(4912,8,9),(5015,8,10),(3640,8,11),(5882,8,12),(2976,9,9),(6768,9,10),(4887,9,11),(3212,9,12),(3046,10,10),(4305,10,11),(4775,10,12),(0x5716b,10,51),(2931,11,11),(5472,11,12),(2694,12,12),(0x5b04f,13,40),(8491,13,43),(0x1e019,13,50),(0x18d2c,13,51),(0x1d679,13,55),(4576,14,24),(0x6c2e4,14,39),(29040,14,44),(0xcb0d8,14,49),(0x2a6cd,14,51),(0x79729,14,52),(0x86b99,15,51),(5088,16,43),(15285,16,44),(3338,17,44),(7066,18,43),(78185,24,32),(0x8ddca,24,50),(87178,25,55),(0x51694,27,51),(729,28,43),(5133,28,44),(0x3e7c4,28,52),(0x3d9b5,29,32),(44968,29,35),(29906,29,40),(1810,29,43),(0x199ae,29,48),(0x8dace,29,55),(558,31,34),(0x45b11,31,35),(10678,32,44),(0x476bd,32,51),(0x57fb0,32,52),(0xead47,32,53),(52405,34,43),(0x1fd0a7,34,55),(0x1774b5,35,36),(22575,35,44),(0x1c7bee,35,49),(0x15640f,35,52),(0xfa91f,35,55),(2362,37,43),(5329,37,44),(1523,38,43),(9172,38,51),(0xcf901,39,40),(0x196699,39,55),(0x370a9,40,52),(0x11dd3e,40,53),(4874,41,55),(94488,43,46),(53424,43,48),(28330,43,54),(26,44,44),(51977,44,46),(4217,44,48),(6999,44,49),(39251,44,54),(0xc0de2,45,51),(0x2a298,48,49),(0x183d83,48,55),(0x2c26a3,49,54),(0x20092,50,53),(0x53816,51,53),(0x66df0,53,53),(0x1056c6,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(230,![21,26,-30,-1,-25,40,-15,-20,18,-31,-24,4,18]),(672,![2,3,-5,17,-4,40,-4,-3,-36,-34,-40,33,21]),(120,![22,8,-4,-8,-17,8,19,32,-30,21,0,9,-40]),(878,![14,12,-9,40,-11,17,-9,-19,24,-7,1,-8,-32]),(39,![3,34,-21,30,10,-30,40,-27,-21,32,-13,-2,23]),(1389,![6,12,-14,24,-8,15,-9,-22,40,-19,-12,-24,2]),(5773,![13,13,-9,8,-9,-9,15,-3,6,-20,27,26,-40])]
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
theorem conclusion : AffineWireTree.Solves t146 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N146

namespace W113Vega13.C12.N147
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t147
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t147.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3206b,0x1000110121100,[.raw 2 0x1fd775f 34 0x4b36193519341933322d022c032b0a1f0a1e0a1932180a0f01af1901370131012f06]⟩,⟨2,84909,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1350133012e06012802]⟩,⟨2,45850,0x102101111000,[.raw 2 0x37dd57f 6 0x13102012f02]⟩,⟨2,20081,0x101101112000,[.raw 2 0x375d5ff 6 0x13102013302]⟩,⟨2,0x2a8da,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013202]⟩,⟨2,0x31122,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,35931,0x1020110101100,[.raw 2 0x1fd775f 10 0x12d0201370131012f06]⟩,⟨2,0x1fba8,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1350133012e06013002]⟩,⟨2,43515,0x1010010001112,[.raw 2 0x1df7f57 11 0x133021931012b012a1907]⟩,⟨2,59554,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t147.length) := [(2026,0,0),(2751,0,1),(4002,0,2),(3679,0,3),(5027,0,4),(3468,0,5),(3906,0,6),(4620,0,7),(2890,0,8),(3942,0,9),(3976,0,10),(4630,0,11),(4622,0,12),(1833,1,1),(5700,1,2),(3831,1,3),(5079,1,4),(2809,1,5),(3453,1,6),(3688,1,7),(3611,1,8),(3894,1,9),(3059,1,10),(4119,1,11),(4368,1,12),(1712,2,2),(4511,2,3),(2265,2,4),(4953,2,5),(4536,2,6),(3222,2,7),(5001,2,8),(4005,2,9),(4021,2,10),(3404,2,11),(3123,2,12),(1867,3,3),(4180,3,4),(3656,3,5),(3735,3,6),(4047,3,7),(4284,3,8),(4002,3,9),(3606,3,10),(3483,3,11),(4104,3,12),(1117,4,4),(5407,4,5),(4615,4,6),(3749,4,7),(4679,4,8),(4116,4,9),(4686,4,10),(3423,4,11),(3288,4,12),(1435,5,5),(3412,5,6),(4243,5,7),(3310,5,8),(3823,5,9),(3670,5,10),(4451,5,11),(4560,5,12),(1944,6,6),(4352,6,7),(3918,6,8),(3846,6,9),(3488,6,10),(3718,6,11),(3924,6,12),(2253,7,7),(4057,7,8),(3837,7,9),(4275,7,10),(3984,7,11),(3653,7,12),(11028,7,44),(0x92f99,7,48),(1451,8,8),(3905,8,9),(3626,8,10),(5145,8,11),(4474,8,12),(1928,9,9),(4091,9,10),(4234,9,11),(4004,9,12),(0x5427a,9,48),(0x38386,9,54),(0xb1271,9,55),(2068,10,10),(4062,10,11),(4603,10,12),(1248,11,11),(3834,11,12),(41643,11,44),(1759,12,12),(0x47e45,14,24),(0x78f42,14,39),(0x2a669,16,35),(25141,16,43),(19078,16,44),(0x1db0e,16,51),(0x2ae21,18,24),(0x36e2a,18,34),(0x32660,18,39),(65572,18,49),(0xdf6e1,18,55),(0x4198f,20,40),(6668,23,24),(0x7c9eb,23,51),(0x45459,23,53),(35085,24,24),(0x123886,24,35),(0x2320a,24,40),(15250,24,43),(18967,24,44),(0x57b13,24,45),(0x70357,24,48),(0x5ead1,24,51),(0x3fb34,25,51),(0x1f129,25,53),(0xebdaa,29,35),(297,29,43),(0x47baf,30,53),(3000,31,44),(0x343ae,32,34),(0x41abb,34,40),(0x206a18,34,45),(0xc3e17,34,48),(0x350480,34,49),(0x2cbdd8,34,51),(0x15a68d,35,46),(0x107822,35,52),(30155,36,43),(53569,36,44),(0x43a67d,36,49),(6997,37,43),(49876,37,44),(0x1f2f5,39,51),(0x73751,39,53),(0xecf92,40,49),(0xfb96d,40,52),(12585,42,49),(64712,43,46),(30593,43,53),(11562,43,54),(2049,44,49),(47013,44,51),(8322,44,54),(0x1155a2,45,49),(0x1f2ce0,45,51),(0x1cc6c,45,53),(0x196c3a,47,55),(0xcbb9e,48,49),(0xe91a0,48,52),(0x90b5e,49,51),(0x1d02db,49,54),(0x53059,51,51),(0x1bdbf8,51,54),(0x62aa9,53,53),(0x2a8ab,53,54),(48452,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(503,![12,15,-19,0,-11,20,-33,-40,9,15,30,-1,1]),(38,![3,-20,20,-2,40,-27,-29,-17,-21,0,8,22,-8]),(1280,![24,16,-7,3,2,-31,20,-15,31,-34,10,3,-40]),(938,![37,-39,-40,0,10,7,3,26,-3,-6,21,4,10]),(1317,![7,-12,8,-19,11,-7,-17,2,26,5,-11,-40,3]),(603,![27,32,-37,6,-40,35,-2,-22,26,8,24,-17,-22]),(30523,![1,0,-1,0,1,1,-3,-4,0,-4,0,3,3]),(3376,![14,12,1,-2,11,-36,16,-11,-6,-14,23,25,-40]),(34,![38,-40,-40,-15,15,9,-4,27,-22,5,28,7,11])]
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
theorem conclusion : AffineWireTree.Solves t147 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N147

namespace W113Vega13.C12.N149
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t149.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x39875990a0e5c504230,0x110210001110,[.raw 2 0x35f7f57 11 0x135021930012b012a1907]⟩,⟨2,0x3dd7845aef3490693e0,0x110110001120,[.raw 2 0x35d7f5f 27 0x13502373419333230282e012c012b14230a1d20190a1504136417]⟩,⟨2,0x4cecae2cfbcf326970,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013202]⟩,⟨2,0x195e83b828bfcb66cd0,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x130020132022204]⟩,⟨2,0x27721e5e95cf67f2160,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x319fc180ce15fcec060,0x1001100111200,[.raw 2 0x1f5f57f 26 0x1c83401c830642f642e042c0b2b50184614461103db13013202]⟩,⟨2,0x49754f477b28b8e38d0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x16f98e4efd0d6a71720,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x2baad0b6a52a2f8c5d0,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x3b149f15ae058b8d4d0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013102]⟩,⟨2,0x2b42821e2e74acd7c50,0x1010010001211,[.raw 2 0x1df7f75 15 0x133021931012c012b012a0126190b]⟩,⟨2,0x7fa3f3bb606177940f0,0x210100101100,[.raw 2 0x3ddf75f 8 0x13402012e020704]⟩,⟨2,0x247f4216febb3368490,0x110100201100,[.raw 2 0x35dff5f 26 0x13402012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x4a9bd1dddb7088485c0,0x110100101200,[.raw 2 0x35df77f 27 0x13402332c102b032913261e211e1a02de1701be0e01a00d06eb13]⟩,⟨2,0x25b915c9dcd4c048be0,0x110010200111,[.raw 2 0x35f7fd5 8 0x132022204013002]⟩,⟨2,0x1dcea48b069d7e06890,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x1930012b012a1907013502]⟩,⟨2,0x715d2363ded424d6b0,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013402]⟩,⟨2,0x464507b90e5af16d50,0x101001010211,[.raw 2 0x377ddf5 30 0x8b331332c312b281e281c281b281a14123c1103c20e3c0d09fb17012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t149.length) := [(0x4959bc8e9d2bd0b1170,3,38),(0x2d757b649d2d0e3f830,11,44),(0xff47e776c0c2ef281e0,13,14),(0xd9bddb891263f99bc0,13,24),(0x293b4d022fea18441c0,13,31),(0x720b2b3f03f4d3e80e,13,43),(0x67a000b7f8dd31b320,13,44),(0x277ba9aa8b45a2bd320,13,53),(0x356ff179cca735ac760,14,29),(0x270d19928ccec04dc0,14,44),(0x3679de7251deaae110,15,43),(0xa31daceea92414ee0,15,44),(0x10afe2a39a66f77e9c50,15,51),(0x705f8ae1bc3b9ef4a60,15,52),(0x5eeeb655022679280,16,43),(0x90a69eaf0143164a5d0,16,53),(0x80c1da4b743721a26e,17,43),(0xabce1b3c5fd0b57d0c0,17,46),(0x3c14ed89c8ea0c58520,17,52),(0x25a84a4f3f62054070,18,43),(0x13f75e8c062f64abe660,18,46),(0x327bde2fae3f1d5340,18,48),(0x34e3bf8b04fd2f66c80,18,52),(0xd1874e5afa56efaf210,19,52),(0x33b8a876e41ba24f30,20,43),(0x1e107ae2f80239131e0,21,27),(0x52bbe08e4d521c2a060,22,24),(0x45454f18c4ee359468,22,43),(0x882f5f56c48f9621310,22,45),(0x5384638305a518de1d0,22,51),(0x4a4fa5bcfb672d216b0,22,53),(0x6e8a17cb057a8717b00,23,25),(0xfd310a31e7e1df73a0,24,25),(0x51a82a7b97381cb3840,24,32),(0xde348c394e2e9c37e0,24,38),(0x8e54b9b8297dfdb870,24,41),(0x17bde7e094c40cd31a0,25,27),(0x13e9601b6a6d1c2ed30,25,44),(0xf933548027c6e9760,26,44),(0x92f80cd9ade365bca80,26,51),(0x1a8885b7654f9890560,27,29),(0x13c931f2b188c7f1c40,27,32),(0xf5bf8ec403e5426ac00,27,39),(0x41d86664beb3acf83f0,27,45),(0x12c103148282c78fc9d0,27,51),(0x102d1e0202209010850,28,45),(0x1de7999bb2a5b796ce0,28,48),(0x1c49863b70b5de752c0,29,29),(0x1b873ee0d8c9adc820,29,31),(0xfad204d8b0756127b0,29,38),(0xb7f394446d7dbaba98,29,43),(0x3f08efd7b5136469460,31,32),(0x57d728b9fa7c76ecaa0,31,50),(0x32120ad0199c1199f8,32,43),(0x178aef2ba4e70813a230,33,53),(0x2ff68a96993c97cc830,34,44),(0x2cc87e5ad94429cc50,35,44),(0x13d93072a771a49458,38,38),(0xa95a973c082a044d1,38,43),(0x34649a971bbba860c0,38,44),(0x2c100565f5e2b4d320,38,47),(0xaa09ddb21aac5b8550,38,48),(0x3b49adc1cd414125f0,38,51),(0x155b1d6322e319a6fc,41,43),(0xbc7eeec5f20aa48700,41,47),(0x1677ece0d3c4e8c5eb8,41,49),(0x6bf56185d0a9184648,41,51),(0x13d7a760efe854ff88,42,44),(0xb94ebd956715649920,42,48),(0x1986b60a82cfc765bb0,42,52),(0x48eb0dddb53b15c105,43,46),(0x1c9a5e06bc598d5b004,43,51),(0x14b086d579046a8178,44,44),(0x118406a5c87130e1978,44,46)]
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
theorem conclusion : AffineWireTree.Solves t149 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N149

namespace W113Vega13.C12.N150
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t150
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t150.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1780f7f06a74e991124,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0xaa8d57bc5ac5fd7688,0x110011000211,[.raw 2 0x35f5ff5 26 0x1320201c83401c830642f642e042c0b2b50184614461103db13]⟩,⟨2,0x986eec4c080714585e4,0x1001100111200,[.raw 2 0x1f5f57f 26 0x1c83401c830642f642e042c0b2b50184614461103db13013202]⟩,⟨2,0x1a141867e99e7b2edf4,0x1101001020011,[.raw 2 0x177dff5 11 0x12e02012b192701261907]⟩,⟨2,0xc1a195ea932f984206,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x38f69cb28c79d616b56,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12e020134020704]⟩,⟨2,0x2a4762fd30ac70f8fe2,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x4de1c81c10877716576,0x110110201110,[.raw 2 0x35d7f57 37 0x1fa3401fa31092c012b01fa2703c2225a1f0a1e0a1b0a1a6e10640d03c20705ee1b013502]⟩,⟨2,0x2ab02501c86f8c2a718,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x56d98b28191b49bb9c0,0x210100101100,[.raw 2 0x3ddf75f 8 0x13402012e020704]⟩,⟨2,0x259e7dede2d91152ec0,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020135020b04]⟩,⟨2,0x5cb9155eca32db46fc,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x13c855532131994ab76,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013102]⟩,⟨2,0xcc5c8a3f4943f4b0bc,0x1001011010211,[.raw 2 0x1f75df5 27 0x332c102b032913261e211e1a02de1701be0e01a00d06eb13013402]⟩,⟨2,0xb982a985f341a27844,0x1201011010011,[.raw 2 0x1f75df5 8 0x12e020704013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t150.length) := [(0xeffefc0181c5ae309c0,3,17),(0x1523c3b363b6a30231a,3,38),(0x161b33459a17482c5a8,3,42),(0x32d2ba609e281b047c,7,41),(0x9c896ea38a47a8b056,11,44),(0x1bbdd5a1eac6692ac68,13,13),(0x14205069ac3a1c6e0b2c,13,24),(0x20f1169e574e4f572b8,13,29),(0x1fdbd2110c772cdff0,13,31),(0x12aca251c228862a50b6,13,46),(0x145b6202dfb094d197c0,13,51),(0x883095e506105941b24,15,49),(0xcb2992ce85d1d89c2d0,15,51),(0xbf08af351a80d51825a,15,52),(0xc824992314886e24f4a,16,49),(0x10fbf898c79d00abd58,16,51),(0x468159df89433930988,17,52),(0x2d04e4c1c8f2f3914ec,18,35),(0xe93de1ee5d577f2144,18,43),(0x28145c5e54ff5053c50,18,51),(0x48b3567d21ce40d1a2e,19,49),(0x9801b0eb99d36bc3b4,19,51),(0x78875555913d9be78d2,19,52),(0xae55b2225de93edc60,20,20),(0x687d1b5750be0528ea8,20,24),(0x114a0b62a2bda57d86,20,44),(0x57725a4329266e506ac,20,47),(0xd712421a0cdbdadbce6,20,51),(0x5472fae5a67ee95060c,22,36),(0x390db5488be41c00124,23,25),(0x779adf55a14f74ce9c6,23,53),(0xb6651ff7fb0689314c,24,29),(0x9fc8bcaede42b350318,24,35),(0xc0f7356039d313a726,24,38),(0x21d80705c4fb5c76c96,24,43),(0x123d9bccab04aa6bb22,24,44),(0x1432ea124f510e6c36b6,24,48),(0x1d03d275fc9f5704824a,24,52),(0xd6ee1ed14c2242f099a,24,53),(0x594254ab7f0012af870,25,27),(0x2fdec1a7f01c14cfe2,25,42),(0x178d3bfc446cf5251e2,26,51),(0x9c436b2da867923bf4,26,52),(0xa43afafc26231b26fd0,27,45),(0x3448d9701d54893d04c,27,53),(0x779d5b6f5379d793880,29,29),(0x253d8bf2bac72356654,29,36),(0xddb6b6683cd223e688,29,38),(0x1833a1c95fcf5ce69a,29,43),(0x72f61aabca35ea21510,30,31),(0x115be3cc6c5176506a8,31,32),(0xeb756b0a30a97e8a96,31,43),(0x96fac7ba7dc05b71996,31,50),(0x12590519177a83908550,31,52),(0xe02fda82b815cc94234,33,51),(0x76ce563f914e90b02b6,33,52),(0x159a044400bf49de9bc,34,44),(0x5bad83be95787a5b1c,36,43),(0xa1c7294ed20e82be9d,37,43),(0xb3ded4a9e94ee6e2e2,37,44),(0x19156a5b482ca683,38,38),(0xb21c544ed68a3b10,38,51),(0x11e52e2b09eb348cb21,41,51),(0x2df61da595ac07e6160,41,52),(0x11b8db26f9bdd32a64,42,44),(0xfd0b61220474deebda,42,49),(0xd361634896bce6bddb,43,46),(0x17135e976761a0fdc2b,43,48),(0xa0bd0968fce05496e4,43,52),(0x282599d3239b5e6bb,44,44),(0x200808f4c24ac14cf79,44,46),(0x11943f7896677fb3e9,44,47),(0x5540ea00fed335260b,44,49),(0x115c9d3fa01cc742fad,44,52),(0x118657ae28486c75ab82,46,46),(0x21a46f9e8c8862ae9863,47,48),(0x51a53c8ff8bb112f27f3,48,49)]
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
theorem conclusion : AffineWireTree.Solves t150 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N150

namespace W113Vega13.C12.N155
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t155.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x14e32f5e5446de0bf0,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x135020132020304]⟩,⟨2,0x1732c5ab32f98d5bf8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013202]⟩,⟨2,0xa526ef9c691c58cdb0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x4a34c2462d3f07500,0x112010000111,[.raw 2 0x35f7fd5 8 0x134020b04013002]⟩,⟨2,0x1fcacd9ddfb3be698,0x112010001111,[.raw 2 0x35f7f55 10 0x134020b020306013502]⟩,⟨2,0x81262169b5a423050,0x102101110000,[.raw 2 0x37dd5ff 8 0x13302012f020304]⟩,⟨2,0x3e6d581150f3d3ff78,0x102101111000,[.raw 2 0x37dd57f 6 0x13102012f02]⟩,⟨2,0x8349348e1ab4ae7de8,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x639018931d61ca3910,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x29d7ccd4777f83ae98,0x1010210101100,[.raw 2 0x1df775f 17 0x12d02013701340133022e01280224020d]⟩,⟨2,0x1b70fb983364e10278,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x447a107f729e9436f8,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x1930012b012a1907013702]⟩,⟨2,0xb1706286a029ce3b8,0x110210001110,[.raw 2 0x35f7f57 11 0x137021930012b012a1907]⟩,⟨2,0xc014d72141300caa0,0x1111011000021,[.raw 2 0x1575ffd 26 0x1360232374b317d30082c072b4b27322432233222141001c815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t155.length) := [(0x248402c8d265851b540,3,13),(0x88d3243cf2595f4d40,3,26),(0x828f001f844fbc408,3,38),(0x668699f54efe2b25dd8,6,52),(0xef0cd294e694ebbb38,10,52),(0x230b7ed45aa10ca74c,11,44),(0xd0db7515cbc9c9e10,13,14),(0xcf5b903a4d949beb0,13,38),(0xc64bbf90fda519220,13,43),(0x61687dd16a7b86bf6,13,44),(0xdbbaf5420a83ae9a78,13,52),(0x15faa3cbdf47560418,14,43),(0x176258b98c11b9d42,14,44),(0x2db1bd110ed4e1e9f8,14,48),(0x11d0e74f5e2d9133f0,15,43),(0x11cae53597badb10020,16,34),(0x3e2870e2a2a71c8be,16,44),(0x48166d8b0fec058ea,17,43),(0x73a18db1f50b996470,18,29),(0x436eead853ce2067bd0,18,35),(0x14b559b15287ec583e,18,43),(0x234360ce94df4a0eac0,18,48),(0xb63583bc5a807017f8,18,53),(0x1b2e200b80aa69262b0,18,55),(0x1638b804ebdf5bcb7f0,20,45),(0x6d3d36d726d0833330,21,55),(0x1b7e10201a9a3d28d0,23,35),(0x2eca50a6b81676db8f0,24,35),(0x3f4e224a6000761b0,24,43),(0x2eaf7360cf95d90fa,24,44),(0x8f3fbd588d221c8718,24,45),(0x5ddeebe4b059fa5408,24,54),(0xca785e2530208e77b0,25,35),(0x4172f8e65bb3adff0,25,43),(0x161d22b9fef82ba2a80,25,52),(0x79abe916a8af8aa7f0,25,54),(0x848cc19aff4deb40,26,43),(0x5b43007340703e9be,26,44),(0x1893f2ba2ee02e9fb0,29,31),(0x8af57f7fac18fd8150,29,40),(0xa8cc651b5b49a40ea8,29,48),(0x140206542307e200b40,31,35),(0xa28b0c0000c2044f0,31,43),(0x4538a3ef26f6d07478,31,48),(0xc967e6b92d28ce4628,31,49),(0x16b19787ba97d66df28,31,55),(0x8a6f9b937bd994a38,32,38),(0xc2d3eb17c54d9e2490,32,51),(0xf767a6aba10a9143a0,32,52),(0x176019e898f7a5d23e8,32,55),(0x3a0d6b5f4b48d2370,35,42),(0x5f463bbd9d307edd4d8,35,46),(0x1ee1f3f5e6abf70a310,35,55),(0x5e6db14c1b9402af98,36,49),(0xc3b383a5e4208aec,38,38),(0xc2c2992122e3bcc3,38,43),(0x1febce3fb9557f541,38,44),(0x213063a96d00204d80,38,54),(0x578bd17d0598400,42,43),(0x40e447a5028dfed8,43,43),(0x3c39ff614b8669fc,43,51),(0x1f42ed0ee71c20a7,44,44),(0x21dcaa96610fd21c7f,44,46),(0x1d5211c692bd298c67,44,51),(0xe71e7ca21315416d4,44,52),(0xc6605620c381ecaf3,44,55),(0x1672fb332a4b50d8cc,45,47),(0x1fec77d892a8d62768c,45,52),(0xc18a5874f8a718b320,46,46),(0x444ebb687e8202b4c8,47,48),(0x2ccd000aeb86a43a0,48,52),(0x2c115d887aab8ec4680,50,50),(0xf242991eb791cf40b4,50,51),(0x2705047b6a5f480243c,50,55),(0x2dda217cfdfd2d8117c,52,52),(0x9d4fbfbb796b0253bc,52,53),(0xec954308dd538bc,53,53)]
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
theorem conclusion : AffineWireTree.Solves t155 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N155

namespace W113Vega13.C12.N156
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t156
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t156.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x29117,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x344c7,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,85150,0x1101001210001,[.raw 2 0x177ddfd 8 0x137020b04012702]⟩,⟨2,35321,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x135020132020304]⟩,⟨2,62794,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013202]⟩,⟨2,94715,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,87766,0x1001001210001,[.raw 2 0x1f7ddfd 26 0x137027d347d31052b361e021d021c021b041a6810020f028915]⟩,⟨2,86975,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x190bd,0x110012001111,[.raw 2 0x35f7f55 8 0x132020304013502]⟩,⟨2,1996,0x112010000111,[.raw 2 0x35f7fd5 8 0x134020b04013002]⟩,⟨2,60264,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t156.length) := [(3583,0,0),(8589,0,1),(7682,0,2),(9993,0,3),(8775,0,4),(11285,0,5),(12400,0,6),(8838,0,7),(10352,0,8),(11090,0,9),(7751,0,10),(10979,0,11),(9484,0,12),(4534,1,1),(7471,1,2),(9714,1,3),(9160,1,4),(10730,1,5),(12477,1,6),(8857,1,7),(9439,1,8),(10341,1,9),(7456,1,10),(11340,1,11),(9127,1,12),(4554,2,2),(9281,2,3),(11456,2,4),(10378,2,5),(8850,2,6),(7932,2,7),(10740,2,8),(9195,2,9),(8750,2,10),(8849,2,11),(11111,2,12),(4590,3,3),(9562,3,4),(9180,3,5),(9179,3,6),(9140,3,7),(9162,3,8),(9188,3,9),(9137,3,10),(9163,3,11),(9198,3,12),(79835,3,14),(0x53c8d,3,18),(0x6b5f1,3,23),(94454,3,27),(0x33cc3,3,37),(0x2146f,3,38),(11685,3,43),(1421,3,45),(0x335f3,3,47),(4454,4,4),(8458,4,5),(7197,4,6),(10655,4,7),(9259,4,8),(8707,4,9),(11641,4,10),(8548,4,11),(10041,4,12),(3800,5,5),(8971,5,6),(10679,5,7),(7991,5,8),(8681,5,9),(10587,5,10),(9372,5,11),(7777,5,12),(4675,6,6),(10058,6,7),(7170,6,8),(9658,6,9),(8549,6,10),(9473,6,11),(8160,6,12),(0x2c7873,6,52),(3590,7,7),(10602,7,8),(10168,7,9),(7328,7,10),(9043,7,11),(9516,7,12),(64580,7,43),(0x101703,7,46),(0x152f3c,7,52),(4492,8,8),(8266,8,9),(11410,8,10),(8063,8,11),(9780,8,12),(4228,9,9),(9608,9,10),(10437,9,11),(8208,9,12),(4224,10,10),(7948,10,11),(11110,10,12),(0x6e88d,10,24),(4290,11,11),(9011,11,12),(0x90f47,11,39),(64285,11,43),(0x2da4a,11,44),(3988,12,12),(0x22da8,13,14),(0x404be,13,18),(30237,13,31),(9159,13,38),(8359,13,43),(0x880b9,13,52),(22126,14,43),(0x24902,14,49),(6805,16,38),(0x41b76,16,45),(0x41a87,18,39),(31008,18,43),(95966,18,48),(30196,24,32),(0x11f106,24,35),(8804,24,44),(0x679f9,24,45),(36977,25,46),(97284,25,52),(9718,29,31),(8485,29,38),(0x6ae93,29,45),(0x2d372,29,50),(87009,29,55),(0x237e1,30,52),(0x40461,31,35),(2535,31,44),(0x377c8,31,49),(77423,31,51),(5371,32,51),(5379,35,43),(0x10badd,35,46),(0x153298,35,54),(6524,36,38),(0xf3e93,36,52),(2099,38,43),(718,38,44),(13721,38,52),(886,43,43),(67750,43,46),(4420,43,49),(5206,43,50),(6219,43,54),(35345,44,46),(57226,44,52),(31486,44,54),(0x104ad1,45,52),(0xd6068,46,48),(0x4170d,46,49),(0x8abb6,48,52),(0x8aae3,49,54),(0x884eb,50,51),(0xf9876,51,55),(0x9a5e6,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(275,![9,0,-9,0,-13,3,14,-12,13,21,13,-17,-40]),(0x199ce,![1,-1,0,0,-1,0,-1,2,-1,2,1,-4,2]),(1211,![30,29,29,0,-30,-25,-34,25,-14,-36,40,13,-27]),(1698,![6,12,-17,0,-12,27,-35,-19,15,19,-16,-40,32]),(249,![32,30,-40,0,-29,15,40,0,-17,22,-36,16,-21]),(1144,![15,-3,-10,0,-7,4,-7,31,-26,-18,5,12,40]),(1029,![9,21,2,0,-4,-10,38,5,-35,-1,-19,40,-24]),(84065,![1,-1,-2,0,-1,0,1,0,3,0,3,1,-4]),(2070,![30,28,36,0,-28,-39,-29,40,-34,4,38,-30,-9])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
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
theorem conclusion : AffineWireTree.Solves t156 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N156

namespace W113Vega13.C12.N157
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t157.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x13ba1a7d23c1d07d3a,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0xd931ef03b181029a0,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x135020132020304]⟩,⟨2,0x1e24636a66bd72090,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013202]⟩,⟨2,0x5f1e802255826c7e4,0x102101111000,[.raw 2 0x37dd57f 6 0x13102012f02]⟩,⟨2,0x1183a8edfa4b3f5572,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x56f2be9b412e7cf20,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x130020132022204]⟩,⟨2,0x26b3c230ca1594dfc,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x1360135012f020b080132020304]⟩,⟨2,0x6a7eb94848d8820a8,0x1000100111200,[.raw 2 0x1fdf57f 33 0x136012e012d067d340196327d31012c01260a1e141c141b141a460e0a0d02de17]⟩,⟨2,0xd8c4ba0ad25d2e954,0x1000100121100,[.raw 2 0x1fdf75f 34 0x136012e012d0604f13404f1311a2b0126028e1e0a1d0a1c0a1b141a04920d0aad15]⟩,⟨2,0x501873566105fdc08,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x2748de80184d34b6e,0x110210000111,[.raw 2 0x35f7fd5 10 0x1340224020b06013002]⟩,⟨2,0x171c02be72fcc776e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x61bc87558a6edbabc,0x110012001111,[.raw 2 0x35f7f55 8 0x132020304013502]⟩,⟨2,0x8c7f05d31f7da6046,0x1111011000211,[.raw 2 0x1575ff5 22 0x12902260a210a1f0a1a0a160a13420e01a511013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t157.length) := [(0xa3c8196528a688428,3,18),(0x2bb3c36543a02b56d8,3,22),(0x28fad99a5917bba3e8,3,23),(0x20bc693acf3036de10,3,26),(0xefc6081a18bcf085e,3,38),(0x9d462c246c4ae33d8,3,41),(0xa2f2e61a4a22b0d26,3,43),(0x116cd2ce9848ee1e2,11,43),(0x134054773b294f55334,11,54),(0x3847d079169f2273b8,12,24),(0xe7f00e6a38bfea9e,13,43),(0x4418591d090b83b1c,14,54),(0x631fdb946dc1ebc590,16,35),(0x3ad9f7a3f72f36a5c,16,54),(0x360723c95fba32cfa,17,54),(0xa5e4d72f6a0aae21c,18,25),(0x33d7833ed123566a8c,18,34),(0x408ecb37f085df9a60,18,35),(0x18d89b9f8fc791ccdc,18,39),(0x18132ba46dee9c110,18,44),(0x57201e08f96ca696a,18,48),(0x184288725a848d6a92,18,54),(0x284f77277901e02032,21,52),(0x533e60586dd92bf7a,22,52),(0x17c92b47cc1e52344,23,29),(0x84456ce3a4dd10b0c,23,35),(0x7d3da6d51bf7301228,24,35),(0x13b3adfe025a214f6,24,43),(0x1329ea9cc71b8561e,24,44),(0x199271508ef2ea1390,24,45),(0x89af3efdaa06ca848,24,48),(0x17c92b47cc1e52344,25,25),(0x124826b3b19a102eb4,25,34),(0xefe4c232c8c965b9c,25,37),(0x786bbb8d380beb616,25,46),(0x1f6360c80fab2692c2,25,52),(0x1aaabd63d0225e35c,28,36),(0xffb51809a50149b6,28,52),(0x140747aff33db7f58c,29,31),(0x32e4f5939b8216918,29,40),(0xcb6926d5e6aa437c,29,43),(0x5e4c2a1133e35a11f6,29,45),(0x1a46d984dddf306ed0,29,49),(0x2b71337b74b57d8a50,29,51),(0x29fe488e9c0047536,29,52),(0xb3bc3ae92a9ad3528,29,54),(0xc8fb688b192a9b108,30,36),(0x174878c556db389580,31,31),(0xb1b8e876e89837000,31,36),(0x1f1710d2ea1a72153c,31,49),(0x2cd1db93f4e525540c,31,51),(0x2778161f4e919b27e34,34,36),(0x13db2a3a3917b86d090,35,36),(0x5eb83e360dbf6513c0,35,37),(0x1474ca350e6d7076fec,35,46),(0x54e8463f7494d2ff98,35,49),(0x60988298981f8f4c44,35,51),(0xc272e626f9d75d52be,35,52),(0x44cde8de84d2c67600,36,39),(0x399040fca76909160,36,43),(0x42fa8e1b2f61525a86,36,54),(0x3c8a4b4162191a5ee,37,43),(0x7c0fe39add5d20f81,37,48),(0x486d52e42b748bb,38,38),(0x285d4297f0e0f83a,38,43),(0x48735b075e49393819,39,52),(0x1fe0add664cd26f7d,41,52),(0x2b65e2876d617b22,43,43),(0x563648b565deddd41,43,46),(0x1490734c02cbfb4c,44,44),(0x28e9fa404754bad5e,44,54),(0x6f2b0c2297a7d8e3d6,45,45),(0x40a6331e08e95d2d96,45,52),(0x7ef0eadf6ce2d7f73d,45,54),(0x5389bb28f67b1f25ce,46,46),(0x10293eec5c6c61856e,48,52),(0x58aaaca8e79436b36e,51,53),(0x517d4061dd310dbb08,53,53)]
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
theorem conclusion : AffineWireTree.Solves t157 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N157

namespace W113Vega13.C12.N159
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t159.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xae4d3e7deda3f8d218,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013202]⟩,⟨2,0x2624fe5515e08843978,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0xfa7ba0d84a0f4164d4,0x110010001211,[.raw 2 0x35f7f75 15 0x135021930012c012b012a0126190b]⟩,⟨2,0xb87c3f67cac72a1480,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x35214d1aa81e11af9c,0x210110101100,[.raw 2 0x3dd775f 10 0x1350133012d06012e02]⟩,⟨2,0x16012f6c95566c623bc,0x102101111000,[.raw 2 0x37dd57f 6 0x13102012f02]⟩,⟨2,0x38993da17807d441c44,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x1923c29f1752dff58ec,0x1010210101100,[.raw 2 0x1df775f 17 0x12d02013601340133022e01280224020d]⟩,⟨2,0x3b067d1a033c85dfab4,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0xa43cd257663ab881b0,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x1fc1d564e0d4a95f350,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x1930012b012a1907013602]⟩,⟨2,0xde365c7e29ee7fd6b0,0x201101110000,[.raw 2 0x3f5d5ff 10 0x133020135012e012d06]⟩,⟨2,0xfa2f9ea7b2902ce030,0x110210001110,[.raw 2 0x35f7f57 11 0x136021930012b012a1907]⟩,⟨2,0x104e9de72c9bb2968a8,0x1010010201111,[.raw 2 0x1df7f55 14 0x1350130012f022402230a013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t159.length) := [(0xd8d1a136d3934d071c,3,38),(0x60fb5f43e991f736ed0,10,24),(0x2519dbbf3cd66507cb8,13,14),(0x6c1c8edff80bb1c290,13,38),(0x2a63a87ace175f4ec0,13,43),(0x24dd1b9849dd94f0e8,13,44),(0x467fe3f218584634ac8,13,52),(0xbeca7f2ac4d51575bd8,13,53),(0x19e25a88f7d7ceb428,14,38),(0x76d5742ded80c64e52,14,43),(0x6629f0245feef24070,14,44),(0x10111a807a0e9b0c7e68,14,48),(0x3c0d6b0db0594b077bc,14,54),(0x14c4aabfdd41fa5b7e,15,43),(0x18b52d9fd25c9c3d458,16,18),(0x12fdc7704f13f583b8,16,43),(0x7b276128797b00dd4c,16,44),(0x51cea3d55c9b4d15b4c,16,45),(0x12c6227cf3bc6b63888,18,29),(0x2436815777525a4c890,18,34),(0xa5ee928f288520c96d8,18,35),(0x52b346feaa2e5aa39c,18,43),(0x3d0489c00c9e44b90f8,18,48),(0x34370d53df12df77e28,18,54),(0xa1f86915e2a61845348,20,45),(0x27b218f204549fce6a8,21,54),(0x12a260af4d32ad1e4,22,43),(0x5f6b9e13422f103c3e,23,48),(0x1db2a8ab1af730116190,24,35),(0x362843806d76568fdc,24,43),(0x3e1184a6580b7f7f50,24,44),(0x4c80ff24f5b92dc38c,24,45),(0x65f1aeed3a035ef163c,24,48),(0x13657973fb8397d7c90,25,25),(0x4b30319464ca303fa70,25,52),(0x3bb8b5e89ef042d1330,25,53),(0x4fbd3afdfb3efd28b04,29,40),(0x5a0168098e616393ad8,29,48),(0x3bf0269d2b18249e64,29,51),(0x3bdaf7cdbf09328c204,29,52),(0x4adf3645d986b26c134,30,53),(0x244ab518f3349457028,31,32),(0x76827cbeb5d8ebe1768,31,35),(0x1d6ac8666fa9e6e3ede,31,48),(0x6db6e60ec56490146a8,31,54),(0x78e437c060b6360ab48,32,51),(0x39924ee310fb74f1968,32,52),(0xbbb6240249956a10734,32,54),(0x5130a2eec691842838,33,43),(0x1b351d10723a0c190ce,33,48),(0x75d8be2a6c7fbe9588,35,42),(0x2c7fdac02ed4f532a3f8,35,46),(0x67460ce1e8fe13726,38,38),(0xbde05734aed0178e9,38,43),(0x6d5313a60e55b13fa,38,44),(0x150615383eb75128820,38,48),(0xa48f5ebeaeb780efc8,38,50),(0x34edf4d24b8a4207ba,42,51),(0x177f449948a34404697,43,45),(0x1735b075b5177ca3faf,43,46),(0x3b8ede08ed485eb64a,43,47),(0x64bd717889541e340a,43,53),(0x953c2082fbfbb820,44,44),(0x15a67f74c987e3a3392,44,46),(0x1459459195ed7cbf39e,44,51),(0x82fb79c96a8d95088a,44,52),(0x7242f5b9bdd721da28,44,53),(0x4fcb688a7d068a5dc2,44,54),(0xb6d4c10ae2d7dcab66e,45,47),(0x17e7a60b5b501b261fac,45,52),(0xcb5778d3626f7c9fa20,45,54),(0x24ff29b4acbdfcba900,46,46),(0x7067fd5ab1de6700f7d,48,48),(0x1a080ddda5d78dacb0c6,48,52),(0xab844b2843df0a8a98c,50,50),(0x231deacee2ace7d5a900,50,52),(0x3f3c6247cb2cbcab5a2,50,54),(0x133753b21a15b780c1fe,52,52)]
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
theorem conclusion : AffineWireTree.Solves t159 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N159

namespace W113Vega13.C12.N160
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t160.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x5b8ace7b86f98d61628,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x15f7c82a97d3a2aa574,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x23f4ab022bfcb8a160c,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x89aba5928d904cf684c,0x1110010001112,[.raw 2 0x15f7f57 19 0x135012e012d0601360134013301280224020b]⟩,⟨2,0x11a78890570b30f7da0,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x27ed1d64ace81753d2a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013202]⟩,⟨2,0xebc0f8f4e5de68eaa2,0x1101001210001,[.raw 2 0x177ddfd 8 0x136020b04012702]⟩,⟨2,0xc984036be9499a8f2c,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020136020b04]⟩,⟨2,0x12e16f579dd06c9abec,0x110110201110,[.raw 2 0x35d7f57 23 0x32351933012c012919270a1e0a1c0a1814106413013602]⟩,⟨2,0x1ec0263ebef12f269e4,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x1360232351933012c012919270a1e0a1c0a1814106413]⟩,⟨2,0x22254d66ba14a1d1478,0x1010210101100,[.raw 2 0x1df775f 12 0x12d0201340131012e022408]⟩,⟨2,0x2309d2c84c1bcfd5f4e,0x101201010011,[.raw 2 0x377ddf5 12 0x1340131012e022408012d02]⟩,⟨2,0x1e85fde059f2aa216a,0x1210010001111,[.raw 2 0x1df7f55 10 0x135012e012d06013302]⟩,⟨2,0x10e67e736677295876,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x6258418306abf4df54,0x112010000111,[.raw 2 0x35f7fd5 8 0x134020b04013002]⟩,⟨2,0xb017441cd105a9f16,0x210010001111,[.raw 2 0x3df7f55 10 0x135020133012e012d06]⟩,⟨2,0xa74114a5c830d9d0c8,0x1001001111002,[.raw 2 0x1f7d57f 14 0x136013501300601340224020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t160.length) := [(0x756ad2431d1c7e4563e,3,38),(0x31bd2dc227c26f158672,7,54),(0x98aecc2329811695734,10,24),(0x33882f9bef97b2f0346,11,44),(0x50edbcb2ca8c44832f4,13,14),(0x3cec05c3d783fce15c4,13,24),(0x95c5e5e09e6f9467308,13,31),(0x858695b0a23b400cce,13,38),(0x109c821ec2f35834cf4,13,49),(0xc681a74090b4d65befe,13,52),(0xd01620587fa65b63872,13,54),(0x28157d45774acd0fe8,14,43),(0xb709c41ea688b997fe,14,44),(0x1a0fb76be152a77c5aec,14,48),(0xf8d568d404d1b705f48,14,53),(0x1070d8421c0890c5cd8,15,53),(0x28e9f3890e1e04a6904,16,18),(0x85a6e29359a5ea6e320,17,53),(0x1fbc72aa48152c046b4,18,29),(0x210161c2d69c03613c,18,43),(0xf05ddd4265b6ad3c1e4,22,53),(0x457d2bce0b45d6443c,23,25),(0x86162715148213cc7ae,23,54),(0xe7f71ee0daa7c43d4fc,24,35),(0x54d8f70bfde3df75c,24,43),(0xbab2e4cf8d423ba596,24,44),(0x1cc1a5dd62a6d37944b8,24,45),(0xcbbb6b150985aabb7e2,24,48),(0xb8cd5edee643978d542,24,54),(0x493e37a2290902d9fe0,25,37),(0xc9d02070b0d19be91e4,25,52),(0x1f3ca10290f05171314,25,54),(0x91041bd70a2fcad4864,28,36),(0x8697bc6e572c773388,29,29),(0x11c80d834225dfacce0,29,32),(0x23ff9f5eb21d20bc0a,29,38),(0x9475db6cfd791cce500,29,45),(0x169480bf01995c961d9c,29,51),(0x17fbb57a65885f28ae2a,29,52),(0x1e813ab410f3c834bb0,30,51),(0x3884f8a16d98ebba7cc,31,32),(0x1eeda67cbf0c2bac5e6,31,50),(0x2f019385aadebdb348,32,46),(0xb409bc3e37149382d10,32,51),(0x4c88d071e11b2ddb68c,32,53),(0x7f5a120612a32c18514,33,53),(0x30f4a738289243c355e8,35,46),(0x17e073b179ee7831bd5e,35,51),(0x1882cd6fd4c48f2e882,36,43),(0x13a4f82a81fc768786e,36,44),(0x24361bb764526be1f47,37,44),(0x13a77b08439f466a82,38,38),(0x211052465b5f7b9ded,38,43),(0x1189151c13a503809d,38,44),(0x2322504bdcf0a50a6b4,38,53),(0xaced91ba294db01695,41,51),(0x17fa9ccc6a09adfdf,43,43),(0xe7b74e52ea0d3cbbbb,43,45),(0x5f25d10dfaa67999d8a,43,46),(0x96765ce9f746b51bcf,43,47),(0x1c720abcbbb548f7706,43,53),(0x11caf6b32c0f1f6448,44,44),(0xaef35c83f5a82cee5a,44,45),(0x3427b9892301e302921,44,46),(0xc997c07b657dc05f5f,44,47),(0x1f832c007fd368f6a8d,44,53),(0x1f4c93852d72519b0f3f,45,52),(0x1dbdfa89fff40cd5b5c3,46,48),(0x21a214ac8607e91c5b7d,46,49),(0x1bed646d8809aaa61b36,47,48),(0x1b7c233250ee3e12e7b9,50,51),(0x1c95033e8c47a3aef70d,50,52),(0x1d06baeb5357798db59c,51,54),(0x1abf01bff9e00c72f93,52,52),(0xd7aacb09048fc3842ca,53,53)]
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
theorem conclusion : AffineWireTree.Solves t160 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N160

namespace W113Vega13.C12.N164
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t164
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t164.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3c74f,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,66996,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,2280,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013202]⟩,⟨2,14201,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13002013602]⟩,⟨2,0x319d4,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13602012802]⟩,⟨2,43108,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,67561,0x101101210001,[.raw 2 0x375ddfd 13 0x1931012b012a19070135020304]⟩,⟨2,21349,0x1001110110200,[.raw 2 0x1f575ff 21 0x32c032b022a02290226192532187d0f0137020304]⟩,⟨2,45864,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13602013002]⟩,⟨2,28010,0x1110010200110,[.raw 2 0x15f7fd7 8 0x135020b04012802]⟩,⟨2,0x2aae8,0x1000110111200,[.raw 2 0x1fd757f 26 0x64356434012c042b281f50180a170a0f01e11101370131012f06]⟩,⟨2,29917,0x100101110200,[.raw 2 0x37dd5ff 28 0x32374b347d334b32322d032c032b012a0a201e18019615012f020304]⟩,⟨2,18104,0x1010010201110,[.raw 2 0x1df7f57 13 0x1350203041931012b012a1907]⟩,⟨2,36936,0x1010010200110,[.raw 2 0x1df7fd7 23 0x1350203a9310b2b062a3c1f0a1c0a1a32163c1203c211]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t164.length) := [(9483,0,0),(17838,0,1),(17294,0,2),(17313,0,3),(18425,0,4),(17337,0,5),(16867,0,6),(17134,0,7),(17527,0,8),(17368,0,9),(17498,0,10),(17217,0,11),(17186,0,12),(8279,1,1),(17569,1,2),(17750,1,3),(18581,1,4),(17442,1,5),(18069,1,6),(18214,1,7),(17326,1,8),(18254,1,9),(17436,1,10),(17861,1,11),(17856,1,12),(8735,2,2),(17879,2,3),(17507,2,4),(17791,2,5),(18441,2,6),(17989,2,7),(17570,2,8),(17836,2,9),(17565,2,10),(17936,2,11),(18149,2,12),(8839,3,3),(17430,3,4),(17735,3,5),(17716,3,6),(17748,3,7),(17728,3,8),(17715,3,9),(17727,3,10),(17709,3,11),(17728,3,12),(0x2c764,3,15),(0x751a6,3,16),(0x4ca6f,3,17),(0x3e7e0,3,18),(0x1c205,3,26),(0x3a6af,3,31),(41125,3,42),(0x7eb2e,3,46),(8571,4,4),(17753,4,5),(16974,4,6),(16958,4,7),(17978,4,8),(17163,4,9),(17901,4,10),(17254,4,11),(17040,4,12),(8668,5,5),(18238,5,6),(18491,5,7),(17165,5,8),(18276,5,9),(17412,5,10),(17829,5,11),(18177,5,12),(8376,6,6),(16563,6,7),(18644,6,8),(16847,6,9),(18237,6,10),(17888,6,11),(16865,6,12),(8089,7,7),(18880,7,8),(0x81301,7,9),(18374,7,10),(17785,7,11),(16966,7,12),(0x39056,7,18),(0x281cce,7,35),(0x72201,7,37),(0x202e48,7,48),(0x39e2a7,7,55),(8393,8,8),(18591,8,9),(17168,8,10),(17789,8,11),(18534,8,12),(7812,9,9),(18248,9,10),(18213,9,11),(17009,9,12),(8703,10,10),(17649,10,11),(18272,10,12),(8729,11,11),(17647,11,12),(0x25d50,11,43),(0xc307e,11,45),(0x2077b1,11,55),(8515,12,12),(73948,12,43),(29847,13,23),(48105,13,24),(0x294a1,13,49),(9790,16,49),(22704,18,44),(0x21103,18,49),(9748,19,49),(61031,24,29),(88751,24,35),(79,24,38),(20935,24,43),(0x7cc6e,24,48),(0x62728,24,53),(75741,25,46),(0x46917,25,47),(15498,29,35),(5513,29,43),(5612,29,44),(0x3e172,29,45),(0x909b0,29,55),(87394,31,34),(0x19d9c,31,35),(23353,31,49),(1757,34,38),(0xbea88,34,45),(0x1ee40,34,55),(0xd7703,35,46),(93203,36,49),(14472,37,43),(22002,37,44),(244,38,43),(1769,38,44),(0x19f9f,39,47),(56776,41,49),(8623,42,49),(88672,43,46),(1257,43,51),(60653,43,52),(26237,44,52),(98737,44,54),(906,44,55),(0x78369,45,54),(0x6274e,47,53),(0x818ef,49,52),(0x4ccd2,49,54),(70208,49,55),(0x1e683,51,51),(0xd6140,51,52),(0x8b916,51,55),(0xc1925,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(15734,![4,2,-2,0,-4,4,1,2,1,0,-2,-1,-2]),(13255,![0,1,0,0,0,0,-4,-3,4,1,4,-3,-3]),(11738,![2,-3,1,0,-1,2,-1,0,0,-4,2,4,-3]),(549,![18,-32,9,0,-9,16,-12,2,-2,-40,18,37,-26]),(1359,![38,-39,-39,0,40,1,-16,18,-5,5,5,-22,20]),(506,![31,22,-40,0,-35,29,20,-1,17,22,6,-40,-6]),(507,![8,-14,-9,0,16,-18,30,40,-30,37,-17,-3,24]),(1016,![29,-26,-6,0,-5,-17,8,25,12,-2,39,25,-40]),(472,![19,9,-31,0,10,-3,19,-9,-10,-40,-7,20,15])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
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
theorem conclusion : AffineWireTree.Solves t164 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N164

namespace W113Vega13.C12.N165
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t165.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x206bf,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013202]⟩,⟨2,0x2a1a3,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13602012802]⟩,⟨2,0x19fe9,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13602013002]⟩,⟨2,7363,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013102]⟩,⟨2,0x294bf,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,55372,0x1101001020011,[.raw 2 0x177dff5 11 0x12e02012b192701261907]⟩,⟨2,0x216e8,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13702013202]⟩,⟨2,68431,0x1010010200110,[.raw 2 0x1df7fd7 23 0x1350203a9310b2b062a3c1f0a1c0a1a32163c1203c211]⟩,⟨2,74985,0x1010010201110,[.raw 2 0x1df7f57 13 0x1350203041931012b012a1907]⟩,⟨2,76039,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t165.length) := [(18338,0,0),(37091,0,1),(35656,0,2),(35647,0,3),(34901,0,4),(36135,0,5),(35589,0,6),(36307,0,7),(36404,0,8),(35332,0,9),(35560,0,10),(35007,0,11),(35636,0,12),(19234,1,1),(35863,1,2),(35257,1,3),(34340,1,4),(35574,1,5),(35372,1,6),(36262,1,7),(35865,1,8),(35209,1,9),(35559,1,10),(34514,1,11),(35343,1,12),(18557,2,2),(35631,2,3),(36353,2,4),(34736,2,5),(34691,2,6),(35653,2,7),(34308,2,8),(35593,2,9),(36046,2,10),(35705,2,11),(36766,2,12),(18012,3,3),(36025,3,4),(36003,3,5),(35980,3,6),(36001,3,7),(36036,3,8),(35943,3,9),(36043,3,10),(35982,3,11),(35999,3,12),(0x91740,3,14),(0xcdf79,3,28),(0x43a24,3,29),(0x72bf7,3,31),(74603,3,43),(35733,3,44),(0x2433e3,3,45),(0x2708d4,3,52),(0x3364cb,3,53),(0x289278,3,54),(18730,4,4),(35437,4,5),(36240,4,6),(34949,4,7),(35115,4,8),(36657,4,9),(35755,4,10),(36822,4,11),(35904,4,12),(18413,5,5),(36208,5,6),(35404,5,7),(36978,5,8),(35503,5,9),(35547,5,10),(36394,5,11),(35563,5,12),(19079,6,6),(35978,6,7),(36545,6,8),(37383,6,9),(36005,6,10),(36310,6,11),(33883,6,12),(0x3e1d6,6,55),(19361,7,7),(35840,7,8),(36462,7,9),(37121,7,10),(34010,7,11),(36103,7,12),(0xba179,7,48),(18648,8,8),(35659,8,9),(35644,8,10),(36061,8,11),(35215,8,12),(18700,9,9),(36348,9,10),(35759,9,11),(34799,9,12),(77473,9,43),(0x48d2f,9,50),(0x701ce,9,53),(18259,10,10),(35193,10,11),(36052,10,12),(18793,11,11),(35461,11,12),(86749,11,43),(18958,12,12),(0x2e7eb,12,43),(54637,13,14),(78692,13,24),(95,13,38),(74971,13,40),(0x2e2ea,13,47),(10432,13,48),(28774,14,25),(0xb876d,14,35),(3233,14,44),(71203,14,48),(73238,14,49),(0x4114b,14,55),(503,17,43),(57836,18,35),(5872,18,43),(12772,18,44),(0x8dc95,18,55),(9850,23,44),(43724,23,55),(70341,24,29),(0x29718,24,35),(0x18c13,24,53),(48654,25,47),(21389,27,35),(0x2474a,29,35),(91303,29,49),(0x58244,29,50),(0x28d13,31,35),(0x4de23,32,51),(21335,34,43),(0x17bd53,34,53),(7241,35,44),(0x65692,35,46),(0x2327e4,35,48),(0x1e367c,35,49),(0x22c0b,35,55),(15544,37,44),(0x3e019,37,51),(601,38,43),(3994,38,44),(29140,38,47),(0x64d13,40,55),(52064,43,46),(993,43,52),(55245,43,55),(25024,44,45),(35222,44,52),(92820,44,54),(23291,44,55),(0x1a13d4,45,55),(0x3104a,46,48),(0x6f744,47,50),(0x1830eb,47,53),(0x2acaab,48,55),(0xa1cfd,49,52),(0x1b2984,49,54),(0x4b7e2,50,51),(73837,51,51),(0x1255d2,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(719,![14,8,-14,0,-21,26,-27,-30,23,-40,-21,15,18]),(431,![29,29,-40,0,-34,17,28,33,33,9,6,-24,-29]),(57296,![0,1,0,0,1,0,-4,-1,1,1,3,0,-3]),(3727,![15,-40,-7,0,5,7,-4,23,2,-22,25,19,-9]),(29,![11,15,18,0,-18,-14,-38,40,-13,-16,16,-37,38])]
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
theorem conclusion : AffineWireTree.Solves t165 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N165

namespace W113Vega13.C12.N167
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t167.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1f231399fbc26207f994,0x1102111000,[.raw 2 0x3f5f57f 30 0x1360203a93503db34012c132b01be1f14150a100a0f02f20e0a0d07b615]⟩,⟨2,0xa4163fd7d5ab3121366,0x1101211000,[.raw 2 0x3f5dd7f 26 0x1360232374b32042b032a012932231e160a1232100a0d01af15]⟩,⟨2,0x1d57ebe2c4398a5967a0,0x1100100110200,[.raw 2 0x17df5ff 34 0x1af37192d012c012a0196241e1d0a1b1e1814120a1001c81501360132012f020308]⟩,⟨2,0x395327c78ba62cf823a,0x1100100111200,[.raw 2 0x17df57f 36 0x2c5371934642d042c012b6424281f461d46184612281003c20303a91901360132012f06]⟩,⟨2,0x218ae03dc51910def2de,0x1000100111200,[.raw 2 0x1fdf57f 18 0x1370136012f022402030a01320131012f06]⟩,⟨2,0x1d836bb88984ec25456c,0x1001100111200,[.raw 2 0x1f5f57f 27 0x14370f360530142f142d012c081d021c0a18081228032d17013202]⟩,⟨2,0x215b77f12bfe4c43e304,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12f0224020b06013602]⟩,⟨2,0x7594da4b4b6b4e55570,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12f020b04013602]⟩,⟨2,0x4c2869c97b92dbbbe2de,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x14c6c73b9d694fcaccac,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x1ea52f55dd22d8557b0e,0x1101210001,[.raw 2 0x3f5ddfd 15 0x1936012b012a19070135020b020306]⟩,⟨2,0x2b241a010e99d0738b0,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x323e6f8d8e7bcdf2dba,0x1001010121100,[.raw 2 0x1f7775f 30 0x1370136012f020702030a019635019634062b01290a213c1f781d02c50f]⟩,⟨2,0x1a83c457e257209cadec,0x1010010201110,[.raw 2 0x1df7f57 13 0x1350203041931012b012a1907]⟩,⟨2,0x10d12d16eb7a3b3677f4,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x1908771cbc0a3ef85c0,0x110101020011,[.raw 2 0x35ddff5 30 0x19635019634062b01290a213c1f781d02c50f01370136012f020702030a]⟩,⟨2,0x2346b990e96c61b697a,0x11111020011,[.raw 2 0x3d55ff5 25 0x32361935192f012b0129141f0a1d0a180a0d32130137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t167.length) := [(0x1074e222b8eae452cdf64,3,15),(0x167e9228f791af2bcff4,3,18),(0x8c98f633038c17e216d4,3,24),(0x6934a069ba9d724d7c0,3,38),(0xffd62b1ba0b4fd53230,3,43),(0xe4d917ed613d21800434,7,18),(0x158f2cb9b44f1c03c370,7,42),(0x4337c18873ccbf38d0e6,11,43),(0x9ffb4355e5802851bed2,11,55),(0x65dc5ec33bdf387cbc,13,13),(0x622dcabd60e84ff2b56,13,43),(0x86d5ec51316853e15d66,13,46),(0x5056da91fe274b54264c,13,47),(0x5f67231a31e625810a42,13,52),(0x19ba917071507417370,13,55),(0x3b169e5b10a8f395d998,14,24),(0x5227d891d8cd7517a480,16,16),(0x8cd65b9694832b8ee70,16,35),(0x1f393a5e287e83e234a,16,43),(0xd1e0a99eb576d0f416c,18,25),(0xdb1f94d35cfb56fb955c,18,35),(0x8f37c3aadf75ea23a58,18,43),(0x6964e3a1a3fb0f76a6e,18,44),(0xb8c9e4a51fa5111b6452,18,54),(0x5dd2d84b2a940973688,20,22),(0x39775195cf6c80eaa728,20,54),(0x381f9cb33c680644a1b8,22,36),(0x98cb20ea9867ee0d9fb8,22,47),(0x147e4e62a43d0994b14,23,25),(0x469f6e72d072854eeaa,24,38),(0xbc64210c5f30b20e9a8,24,43),(0xc5a1bd2a7cc9bd3d948,24,45),(0x7635ce105451f3470c88,24,48),(0x5d7f1a2758a250967404,24,52),(0xe1b1135c040073dddff4,24,53),(0x5857f19a66cc528e4ee8,24,54),(0x579698e828aa40974ff0,24,55),(0x501c6a72794be27c9728,25,47),(0x26c1eaec9ee1c37f9424,27,50),(0x240b963390ef7008824,27,55),(0x368c36a30321049ca1a2,28,54),(0x820f7ef1f0cf1041be0,29,32),(0x34518f9eb7d10b7c608,29,38),(0x36a12726a259be2fc80,29,43),(0x794f8412ea0d95194f14,29,45),(0x26a29feedae3b4ab3752,29,50),(0x6aa851e8cc4c2a9580e,29,53),(0x45382ec0242bb4422d20,29,54),(0x3cdcb49387b6d30e92dc,29,55),(0xdc79a5f2b4100e3680,30,37),(0x1a4b5a1547e6337a4528,31,31),(0x47df1e603740c0739618,31,36),(0x432845196ae70ffc6fe,31,42),(0x3d42ef663a15110b406,31,55),(0x24839156b24be534c60a,32,51),(0x2fe2f130e8af7a4a104,34,41),(0x1ce35fec03b777efa3d4,36,43),(0xc6595268a49c2021a3e,36,44),(0x49427fc61b7d0f165cf,37,43),(0x452924d7f4d88d539ce,37,44),(0x2ae9b2688eb9624f9820,37,50),(0x158f36182f594774e,38,38),(0x7bb20ba0494241be53b,42,54),(0x47c7c0a095352f7fd5,43,43),(0x5516fc5ce425ae559ec,43,45),(0x17bc1802fcadc83c56ac,43,47),(0x1a614c6f3bd02872aed2,43,52),(0xe944626c838353af986,44,46),(0x15937ec6642bc1de4fb,44,47),(0x52a824b18bb1a41d4ef,44,55),(0x4397256d690e9fe69f8b,46,55),(0xc08b4b8b31c3aad49113,47,53),(0x7a5f774263b7a0d8f6d1,50,51),(0x462783e00b8207d5ca26,51,51),(0x1a67a43b8211c0667dc,54,54)]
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
theorem conclusion : AffineWireTree.Solves t167 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N167

namespace W113Vega13.C12.N169
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t169
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t169.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x138cf09938d53c83530,0x1102111000,[.raw 2 0x3f5f57f 30 0x1360203a93503db34012c132b01be1f14150a100a0f02f20e0a0d07b615]⟩,⟨2,0x4008e466706a20c204,0x102101111000,[.raw 2 0x37dd57f 6 0x13102012f02]⟩,⟨2,0x1d4980e1782876e0bc,0x102101110000,[.raw 2 0x37dd5ff 8 0x13302012f020304]⟩,⟨2,0x8137915fe81e67f13c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013102]⟩,⟨2,0xfaf84b63bd4623d5c4,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12f020b04013602]⟩,⟨2,0x4824c585c4aa1770b0,0x1110012000111,[.raw 2 0x15f7fd5 30 0x3a93503db34012c132b01be1f14150a100a0f02f20e0a0d07b615013602]⟩,⟨2,0x90d66d4a48a67482f0,0x1100102111000,[.raw 2 0x17df57f 10 0x1340201360132012f06]⟩,⟨2,0x267e343badfbba33414,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x5010c044180e086d68,0x2100101111000,[.raw 2 0x37dd57f 6 0x13402012f02]⟩,⟨2,0x4b02cd713e60080a18,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117013602]⟩,⟨2,0x1494c71c5565d91c248,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13802013202]⟩,⟨2,0x80e2e6ae9d09998a3c,0x1010010201110,[.raw 2 0x1df7f57 13 0x1350203041931012b012a1907]⟩,⟨2,0xa3c08d49d24c3fdea0,0x1010010200110,[.raw 2 0x1df7fd7 23 0x1350203a9310b2b062a3c1f0a1c0a1a32163c1203c211]⟩,⟨2,0x23fd53a9f5bcc580fc,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x1285e4e89e5dd0e470,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907012e02]⟩,⟨2,0x411bb0e37d2df927d4,0x1001110121000,[.raw 2 0x1f5777f 28 0x1380219351932192e022c032b322314211e200a1d140e0a0d019617]⟩,⟨2,0x19415563885e177204,0x10112101100,[.raw 2 0x3dd775f 10 0x1360132012d06012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t169.length) := [(0x4e369528ad6a22a9200,3,15),(0x8adee6fe5e0a4148a0,3,41),(0x961078852423a11440,11,30),(0x30f277c49f1964b4740,11,32),(0x776ed40891a7f8b94c,11,38),(0xd864d8fa4217406428,13,14),(0xec06958f6c6d54230,13,24),(0x24c91272f0bdf5e058,13,38),(0x350027269f5689af26,13,43),(0x8ec07666ebe1a4c5a,13,44),(0x21c50588b4d114c4ce8,13,46),(0x36ad36c18468333801c,13,47),(0xe1cfb893ec111c380,14,38),(0xbb53990cde196956c,14,44),(0x1447e41ae91744bb7c,15,43),(0x26aa864b0d0cf2f0650,16,16),(0x26c8cc051da0c8cae8,16,18),(0x4b611aa99693fa0678,16,31),(0x53cddac1a60b90fec4,16,43),(0xa53837921a68d78a,17,43),(0xa84d27f9f2efbb1ee,17,44),(0x5334f97923b6471664,17,56),(0x640ace236aae60968,18,30),(0x6ff067960e3e47ba08,18,31),(0x6a78daf3aa6871af74,18,43),(0xc828b607c45ae5a60,18,44),(0xae7df8e01691bd1048,18,52),(0x17dbbfbae27b11976d0,18,53),(0x44650246f95947e6118,18,56),(0xd7c1da8dc290caa58,20,43),(0x13c3047197cb095e84,20,44),(0xd49407528588681c,20,55),(0x2fc9f902c16dc996148,21,56),(0x4b4e48bf9de9cf04a8,22,22),(0x1a5dbe81d418e2c1c,22,43),(0x1a2dffbaa01f8479784,22,53),(0x11d911805fa5d3c2290,23,56),(0x2cc609bd4903bcd788,24,43),(0x2e6123e65df5bff5c88,24,53),(0x1d900696c6d37afdea8,27,50),(0x17c77e04a7cca72d1e0,27,53),(0xffd582afc9d0d7508,29,29),(0x24c3b0e89101a55488,29,31),(0x1c20068522d84f4b20,29,43),(0x50d1113e812d17d34,29,44),(0xf35f64a7a0eb826914,29,50),(0x22b55c19fc1315128c8,29,53),(0x15edc1ca3800257124,29,54),(0x2d6856e6f92eeda008,31,31),(0xc48a5e58e087b909d8,31,45),(0x89837d50d581d56100,32,49),(0xae5c75496208eed98,33,43),(0x2db4bf1cf93a03b8e,38,38),(0x54080691c83eb94ef,38,43),(0x66b104a3c2964c947,38,44),(0x4503e6e7065b2f0116,38,47),(0x1884fe174f16b71eee,41,49),(0x1a8fe86252365f6716,41,54),(0x132ce584c26d7b4e,42,44),(0x2f8532df44401f4776,42,51),(0x1b008dde12f8a43a02,42,54),(0xb7f612e1d5d89e84e,42,55),(0x89f9fb08de2dd38bc1,43,46),(0x763b8a8eb3dd9ecd82,43,47),(0xc67fe9a497dbb37d68,44,45),(0x128cd08bb81aacdc6b1,44,46),(0x2ed7330274b6563568,44,48),(0x1f9bf02a632912e6c5c,45,55),(0x114f50a217d8110b0,46,52),(0x121346552acd19005826,47,53),(0x11f7ecd16c862e3294aa,48,56),(0x1575e6ce6056c0e11ec,51,51),(0x3d8a223c5ee16498dda,52,52),(0x2e2462643f1c17b3b92,52,56),(0xd0264115308e3e86ca,55,55)]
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
theorem conclusion : AffineWireTree.Solves t169 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N169

namespace W113Vega13.C12.N170
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t170.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x25404467767131e90f0,0x1102111000,[.raw 2 0x3f5f57f 30 0x1360203a93503db34012c132b01be1f14150a100a0f02f20e0a0d07b615]⟩,⟨2,0x3578409ae55a9ca810,0x1101210001,[.raw 2 0x3f5ddfd 15 0x1936012b012a19070135020b020306]⟩,⟨2,0x4e790ff035d2cd0350,0x101101210001,[.raw 2 0x375ddfd 13 0x1931012b012a19070135020304]⟩,⟨2,0x333fd23cbc2cc10f970,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x130b070883aed3a78e0,0x1110012000111,[.raw 2 0x15f7fd5 30 0x3a93503db34012c132b01be1f14150a100a0f02f20e0a0d07b615013602]⟩,⟨2,0x40a6cd972af4ca79a0,0x102101110000,[.raw 2 0x37dd5ff 8 0x13302012f020304]⟩,⟨2,0x1b3288683d96f9aee0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013102]⟩,⟨2,0xbbf7718359ce41a2f0,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x3ce65756cf7db7cdc0,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12f0224020b06013602]⟩,⟨2,0x1a104cd0b2760a02b0,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x1f396d00c6998fe9150,0x1000110111200,[.raw 2 0x1fd757f 28 0x4b356434192d012c042b281f0a1950180a0f01e11301380131012f06]⟩,⟨2,0x141838344e87ce7b240,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117013602]⟩,⟨2,0x130c7f155added5a30,0x1010010201110,[.raw 2 0x1df7f57 13 0x1350203041931012b012a1907]⟩,⟨2,0xffd2b3852b3ba38aa0,0x1010010200110,[.raw 2 0x1df7fd7 23 0x1350203a9310b2b062a3c1f0a1c0a1a32163c1203c211]⟩,⟨2,0x143635880f2691a220,0x10112101100,[.raw 2 0x3dd775f 10 0x1360132012d06012e02]⟩,⟨2,0xb6311b250b7dd6b6d0,0x1100110111200,[.raw 2 0x17d757f 35 0x4b3405335032052e032b021f021a3e1802122010040f018c0b01a01901380136012f06]⟩,⟨2,0xf3da2e2a24c3499940,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t170.length) := [(0x6234340948c529bb020,3,15),(0xb71acd49656b4c6120,3,18),(0x7943c4ef518a64308c0,3,24),(0x92b8a31644a5e9b7b0,3,41),(0xdaded7a3a4b182b5960,7,14),(0x67a66660da127662a60,7,18),(0x6623240da03e36f71a0,7,56),(0xf4f840f8f1b0ba17960,11,32),(0x2d7170811767b0370ea,11,43),(0x1e756c97bbccc3b3b80,11,44),(0x73a7bed9e7ef8988c10,11,53),(0xe091673fe9968dd670,11,56),(0xce3884b2457796d3e0,13,14),(0x1a08d49a60af8a6ab0,13,38),(0x3ef7ee9bfd9af9fc8a,13,43),(0x14c2763c3b93533de90,13,46),(0x1f7d40aa7b622887630,13,47),(0xb3a4ea78a8bb8ba590,14,47),(0xff6bf439b2712d3c60,16,16),(0x66e4050793d1d667dc0,16,36),(0x32e32d5b8cc43cd0d0,16,52),(0x5061f3cd09564f25b80,18,34),(0x18e4035deb4a4ad774,18,43),(0x1cf8db01bd33e166f0,18,44),(0x16fcf2a7c4c608570d0,18,55),(0x1c2279abc8a516f0540,22,34),(0x3577d64a867b05ece80,22,55),(0x386205baee3f8ed8f60,23,34),(0x228468ca67d2b6c220,24,38),(0x6a9bc6e4e859e051cc,24,43),(0xa0689e84e4eb89aa10,24,46),(0x47f4f7b3f8274577400,24,47),(0xae84b641c7e750b26d0,24,48),(0x967eeacba7977d7840,24,52),(0x72a77e806c306504ea0,24,53),(0x698b96ae478bca1d060,24,56),(0x1504026b7a8e79dcd80,25,46),(0x3ef135c9673ed1fd10,25,47),(0x3ff04456a36c1fc2980,27,56),(0x1a36094dbf69ff0e40,29,29),(0x118cd1355574d63f80,29,31),(0x1871d06199b12ca2980,29,36),(0x1e2c5177ac6283370,29,38),(0x200219c9421218783c,29,43),(0x688852d76619d21ee20,29,45),(0x618d9dcbb8f3363940,29,54),(0x79e092d674e2deda9e0,29,56),(0xc8b4b8360a4a65e2,31,43),(0x12145282b77726a33400,34,34),(0x164166a93f10480f8d0,35,55),(0x1095d706b3caea97d0,36,44),(0x1e7f6a3853efb0f472,37,43),(0xac1fdaf30b0a316c8,37,44),(0x13d0b7c46c2187eecd0,37,54),(0x5c7c6529afa3aa90c8,37,55),(0x21d20bcd6cebadb43,38,43),(0x539ad9182eaae2280,38,47),(0x2a2f592a5225bce5e0,42,55),(0x5fd7eb465cad8bc26,43,43),(0x1fbccaf2f03bf454c3,43,45),(0x141d5d385ab325a8017,43,47),(0x1dad225ef168c3b8ec0,43,52),(0x5141950c7be7cde75d,43,55),(0x1fe44668b4a98e1aa0,44,45),(0x121eab5f17f5ecc6810,44,47),(0x1009c8a7fdc30491fb0,44,52),(0x3376476e8864caf1d8,44,56),(0xa0f315074221df7c620,46,46),(0x291568fac3e60e963c0,46,52),(0x153a141e79e68923c6f0,47,53),(0x7c572feb204dfd59b78,51,51),(0x219b871f498d313ddb8,51,56),(0xbe8d885258baa534618,54,54),(0xca3a6cc2545c88fb0,55,55),(0x131a21f38638f9fcc38,55,56)]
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
theorem conclusion : AffineWireTree.Solves t170 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N170

namespace W113Vega13.C12.N172
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t172.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2a990,0x100101111200,[.raw 2 0x37dd57f 30 0x32354b3432333232192d042c012b64231e20141f1e180a1201af19012f02]⟩,⟨2,64612,0x1010210101100,[.raw 2 0x1df775f 11 0x12d021935012c01291907]⟩,⟨2,40483,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,95661,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013202]⟩,⟨2,0x2c7b8,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x302fd,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x18ec1,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13602013202]⟩,⟨2,78426,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,64683,0x1010210100110,[.raw 2 0x1df77d7 11 0x192d012c01291907013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t172.length) := [(17220,0,0),(34237,0,1),(33514,0,2),(33789,0,3),(34443,0,4),(33776,0,5),(33843,0,6),(33427,0,7),(33782,0,8),(33736,0,9),(33630,0,10),(33668,0,11),(34025,0,12),(16979,1,1),(34375,1,2),(33532,1,3),(33552,1,4),(33916,1,5),(33984,1,6),(34238,1,7),(33794,1,8),(34137,1,9),(34159,1,10),(33863,1,11),(33882,1,12),(17146,2,2),(33655,2,3),(33191,2,4),(34214,2,5),(33882,2,6),(33949,2,7),(34127,2,8),(33930,2,9),(34094,2,10),(34014,2,11),(34381,2,12),(17105,3,3),(34154,3,4),(34015,3,5),(34019,3,6),(33994,3,7),(34086,3,8),(34031,3,9),(34006,3,10),(34015,3,11),(34021,3,12),(99260,3,14),(0x4d911,3,18),(31069,3,28),(65512,3,42),(0x2c7e79,3,45),(0x2d993f,3,52),(0x123633,3,53),(17099,4,4),(33955,4,5),(34086,4,6),(34178,4,7),(33999,4,8),(34053,4,9),(33931,4,10),(34097,4,11),(33826,4,12),(16908,5,5),(34000,5,6),(33980,5,7),(33859,5,8),(34006,5,9),(34032,5,10),(33916,5,11),(33706,5,12),(16901,6,6),(33838,6,7),(33991,6,8),(33747,6,9),(33822,6,10),(34020,6,11),(34018,6,12),(0x3e24dd,6,51),(0x94699,6,53),(16613,7,7),(34032,7,8),(33769,7,9),(33755,7,10),(33709,7,11),(34362,7,12),(14338,7,44),(16942,8,8),(34038,8,9),(33985,8,10),(33909,8,11),(33794,8,12),(16830,9,9),(33756,9,10),(34002,9,11),(34007,9,12),(16906,10,10),(33976,10,11),(34015,10,12),(16906,11,11),(34121,11,12),(0x2d4ac,11,35),(64753,11,43),(10250,11,44),(16635,12,12),(0x9d6d9,13,35),(3752,13,43),(99124,13,45),(0x87d98,13,53),(41663,14,39),(0x230d1,14,54),(14794,15,43),(0x333d3,16,35),(10663,16,44),(13594,17,43),(2589,17,44),(28630,18,43),(24249,18,44),(0x4791a,18,54),(1406,19,44),(55854,22,35),(10553,22,44),(5402,23,43),(3562,24,43),(68131,25,34),(0x20b67,25,35),(0x3aa01,26,35),(0x33a0d,29,45),(0x1c63a,29,52),(0x6aab5,29,53),(0x2e612,29,54),(2262,30,44),(1571,31,43),(6742,32,38),(35140,32,50),(95544,32,51),(0x3a0b5,32,53),(0x2df9fb,34,45),(0x11e560,34,48),(25870,35,41),(25510,35,44),(0xa96dc,35,46),(0xd2f61,35,47),(0x225e65,35,53),(0x1eb46f,35,54),(10079,37,44),(1051,38,43),(0xa0d43,39,45),(0x73447,39,50),(0x12fee2,39,53),(53,42,44),(5662,42,54),(27878,43,49),(786,43,51),(4983,43,52),(19391,43,53),(33405,44,49),(0x22a17,45,47),(0x1bc339,45,54),(87080,46,48),(0x49427,47,48),(0x9501b,47,54),(4479,48,48),(0x10a10d,48,54),(0xe2b63,49,52),(0x7344a,49,53),(0x9e2ac,50,50),(0x495b7,50,51),(0x26511,50,53),(0x85ce8,51,51),(0x76b6f,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(84004,![3,1,-1,0,-3,3,-2,-2,3,2,1,-4,-3]),(476,![13,21,-21,4,-13,19,-30,23,19,-40,-22,40,-11]),(200,![20,-14,21,1,-13,-12,9,40,-12,13,10,10,-40])]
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
theorem conclusion : AffineWireTree.Solves t172 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N172

namespace W113Vega13.C12.N173
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t173
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t173.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x39c4b,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x3305d,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,74959,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013202]⟩,⟨2,0x1d6b6,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,81208,0x1010210101100,[.raw 2 0x1df775f 11 0x12d021935012c01291907]⟩,⟨2,81016,0x100101111200,[.raw 2 0x37dd57f 27 0x1af36643419326431012c042b0a20281e50180a1201e115012f02]⟩,⟨2,35491,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813013602]⟩,⟨2,49202,0x1000110111200,[.raw 2 0x1fd757f 25 0x1934192d012c012b041f04190e18040f1e073c130136020904]⟩,⟨2,0x1b58c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t173.length) := [(13557,0,0),(26920,0,1),(28698,0,2),(27742,0,3),(29255,0,4),(26924,0,5),(28864,0,6),(28408,0,7),(27367,0,8),(28093,0,9),(28650,0,10),(28627,0,11),(28365,0,12),(14016,1,1),(28700,1,2),(28314,1,3),(27921,1,4),(27631,1,5),(28492,1,6),(28218,1,7),(27756,1,8),(28405,1,9),(28458,1,10),(28025,1,11),(28599,1,12),(13939,2,2),(28094,2,3),(27075,2,4),(28569,2,5),(27518,2,6),(28098,2,7),(28666,2,8),(27677,2,9),(27942,2,10),(28171,2,11),(27511,2,12),(14107,3,3),(28261,3,4),(28117,3,5),(28024,3,6),(27808,3,7),(27696,3,8),(28199,3,9),(27652,3,10),(27727,3,11),(28477,3,12),(0x89dec,3,23),(0x9f520,3,24),(0x1fb6d,3,42),(0x27cc58,3,45),(0x9343a,3,50),(0x354ae,3,52),(0x1a9094,3,53),(14083,4,4),(29208,4,5),(27319,4,6),(27533,4,7),(28659,4,8),(27988,4,9),(27505,4,10),(27378,4,11),(27628,4,12),(13556,5,5),(28690,5,6),(28090,5,7),(26960,5,8),(28244,5,9),(28087,5,10),(28126,5,11),(28988,5,12),(13781,6,6),(28108,6,7),(28661,6,8),(27759,6,9),(27818,6,10),(28215,6,11),(27547,6,12),(13913,7,7),(28331,7,8),(28507,7,9),(28372,7,10),(27455,7,11),(27635,7,12),(0x3a57cf,7,35),(4938,7,38),(0x142f11,7,50),(0x252915,7,54),(13644,8,8),(28153,8,9),(28354,8,10),(28401,8,11),(28465,8,12),(13595,9,9),(27465,9,10),(29158,9,11),(28232,9,12),(13964,10,10),(28831,10,11),(27535,10,12),(13265,11,11),(27340,11,12),(7149,11,38),(0x26c91,11,43),(10119,11,44),(0xd23f7,11,54),(14047,12,12),(0x1e935,12,43),(0xe4144,13,35),(0xb2541,13,53),(0x1fb60,13,54),(17603,14,43),(0x10c5b3,16,35),(10451,16,44),(0x34e86,16,54),(2432,20,24),(58299,23,39),(98855,24,24),(14843,24,35),(7636,24,38),(6158,24,43),(0x1d19d,24,47),(0xe833e,25,35),(14943,25,44),(0x532c5,25,47),(0x8f6a6,25,51),(0x5e7d0,25,53),(0x35bd5,29,35),(0xabba1,29,45),(0xcd9a7,29,53),(94726,30,51),(4043,31,44),(0x1cd61,34,44),(0x340f69,34,45),(0x1cd9bf,34,48),(96805,35,43),(42564,35,44),(0x8cbf0,35,49),(0x215f3,35,51),(12674,35,52),(0x3b420b,35,53),(40382,37,44),(775,38,43),(3331,38,52),(26482,39,42),(0x6a12d,39,45),(74058,39,47),(0x1c890b,39,53),(0xbace1,40,47),(1749,43,43),(57225,43,45),(40829,43,51),(32944,43,52),(96236,43,53),(29990,43,54),(9279,44,51),(0x1bb93,44,53),(0x1fd41,44,54),(0xfbd33,45,49),(0x22bbe,47,48),(0x9fb18,48,51),(0x78ba1,49,50),(0xea4b6,49,52),(0x2168a8,49,53),(0x1b2856,49,54),(25444,50,50),(0xafcaa,51,51),(0xaaf59,51,54),(0x150718,52,53),(95068,52,54),(0x4afbd,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1423,![1,-8,6,-2,-3,-2,9,-16,0,31,18,-40,-5]),(670,![35,21,-23,5,-37,40,-25,-8,32,-3,-11,-13,-22]),(1872,![25,-12,12,-35,-25,-30,14,18,14,-4,38,26,-40])]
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
theorem conclusion : AffineWireTree.Solves t173 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N173

namespace W113Vega13.C12
open QuadraticCertificate FlatCases
theorem solve173 : AffineWireTree.Solves t173 goal := N173.conclusion
theorem solve172 : AffineWireTree.Solves t172 goal := N172.conclusion
theorem solve171 : AffineWireTree.Solves t171 goal := AffineWireTree.combine t171 l171 goal solve172 solve173
theorem solve170 : AffineWireTree.Solves t170 goal := N170.conclusion
theorem solve169 : AffineWireTree.Solves t169 goal := N169.conclusion
theorem solve168 : AffineWireTree.Solves t168 goal := AffineWireTree.combine t168 l168 goal solve169 solve170
theorem solve167 : AffineWireTree.Solves t167 goal := N167.conclusion
theorem solve166 : AffineWireTree.Solves t166 goal := AffineWireTree.combine t166 l166 goal solve167 solve168
theorem solve165 : AffineWireTree.Solves t165 goal := N165.conclusion
theorem solve164 : AffineWireTree.Solves t164 goal := N164.conclusion
theorem solve163 : AffineWireTree.Solves t163 goal := AffineWireTree.combine t163 l163 goal solve164 solve165
theorem solve162 : AffineWireTree.Solves t162 goal := AffineWireTree.combine t162 l162 goal solve163 solve166
theorem solve161 : AffineWireTree.Solves t161 goal := AffineWireTree.combine t161 l161 goal solve162 solve171
theorem solve160 : AffineWireTree.Solves t160 goal := N160.conclusion
theorem solve159 : AffineWireTree.Solves t159 goal := N159.conclusion
theorem solve158 : AffineWireTree.Solves t158 goal := AffineWireTree.combine t158 l158 goal solve159 solve160
theorem solve157 : AffineWireTree.Solves t157 goal := N157.conclusion
theorem solve156 : AffineWireTree.Solves t156 goal := N156.conclusion
theorem solve155 : AffineWireTree.Solves t155 goal := N155.conclusion
theorem solve154 : AffineWireTree.Solves t154 goal := AffineWireTree.combine t154 l154 goal solve155 solve156
theorem solve153 : AffineWireTree.Solves t153 goal := AffineWireTree.combine t153 l153 goal solve154 solve157
theorem solve152 : AffineWireTree.Solves t152 goal := AffineWireTree.combine t152 l152 goal solve153 solve158
theorem solve151 : AffineWireTree.Solves t151 goal := AffineWireTree.combine t151 l151 goal solve152 solve161
theorem solve150 : AffineWireTree.Solves t150 goal := N150.conclusion
theorem solve149 : AffineWireTree.Solves t149 goal := N149.conclusion
theorem solve148 : AffineWireTree.Solves t148 goal := AffineWireTree.combine t148 l148 goal solve149 solve150
theorem solve147 : AffineWireTree.Solves t147 goal := N147.conclusion
theorem solve146 : AffineWireTree.Solves t146 goal := N146.conclusion
theorem solve145 : AffineWireTree.Solves t145 goal := AffineWireTree.combine t145 l145 goal solve146 solve147
theorem solve144 : AffineWireTree.Solves t144 goal := N144.conclusion
theorem solve143 : AffineWireTree.Solves t143 goal := N143.conclusion
theorem solve142 : AffineWireTree.Solves t142 goal := AffineWireTree.combine t142 l142 goal solve143 solve144
theorem solve141 : AffineWireTree.Solves t141 goal := AffineWireTree.combine t141 l141 goal solve142 solve145
theorem solve140 : AffineWireTree.Solves t140 goal := N140.conclusion
theorem solve139 : AffineWireTree.Solves t139 goal := N139.conclusion
theorem solve138 : AffineWireTree.Solves t138 goal := N138.conclusion
theorem solve137 : AffineWireTree.Solves t137 goal := N137.conclusion
theorem solve136 : AffineWireTree.Solves t136 goal := N136.conclusion
theorem solve135 : AffineWireTree.Solves t135 goal := AffineWireTree.combine t135 l135 goal solve136 solve137
theorem solve134 : AffineWireTree.Solves t134 goal := AffineWireTree.combine t134 l134 goal solve135 solve138
theorem solve133 : AffineWireTree.Solves t133 goal := AffineWireTree.combine t133 l133 goal solve134 solve139
theorem solve132 : AffineWireTree.Solves t132 goal := AffineWireTree.combine t132 l132 goal solve133 solve140
theorem solve131 : AffineWireTree.Solves t131 goal := AffineWireTree.combine t131 l131 goal solve132 solve141
theorem solve130 : AffineWireTree.Solves t130 goal := AffineWireTree.combine t130 l130 goal solve131 solve148
theorem solve129 : AffineWireTree.Solves t129 goal := AffineWireTree.combine t129 l129 goal solve130 solve151
theorem solve128 : AffineWireTree.Solves t128 goal := N128.conclusion
theorem solve127 : AffineWireTree.Solves t127 goal := N127.conclusion
theorem solve126 : AffineWireTree.Solves t126 goal := N126.conclusion
theorem solve125 : AffineWireTree.Solves t125 goal := AffineWireTree.combine t125 l125 goal solve126 solve127
theorem solve124 : AffineWireTree.Solves t124 goal := AffineWireTree.combine t124 l124 goal solve125 solve128
theorem solve123 : AffineWireTree.Solves t123 goal := AffineWireTree.combine t123 l123 goal solve124 solve129
theorem solve122 : AffineWireTree.Solves t122 goal := N122.conclusion
theorem solve121 : AffineWireTree.Solves t121 goal := N121.conclusion
theorem solve120 : AffineWireTree.Solves t120 goal := N120.conclusion
theorem solve119 : AffineWireTree.Solves t119 goal := AffineWireTree.combine t119 l119 goal solve120 solve121
theorem solve118 : AffineWireTree.Solves t118 goal := N118.conclusion
theorem solve117 : AffineWireTree.Solves t117 goal := AffineWireTree.combine t117 l117 goal solve118 solve119
theorem solve116 : AffineWireTree.Solves t116 goal := N116.conclusion
theorem solve115 : AffineWireTree.Solves t115 goal := N115.conclusion
theorem solve114 : AffineWireTree.Solves t114 goal := N114.conclusion
theorem solve113 : AffineWireTree.Solves t113 goal := N113.conclusion
theorem solve112 : AffineWireTree.Solves t112 goal := N112.conclusion
theorem solve111 : AffineWireTree.Solves t111 goal := AffineWireTree.combine t111 l111 goal solve112 solve113
theorem solve110 : AffineWireTree.Solves t110 goal := AffineWireTree.combine t110 l110 goal solve111 solve114
theorem solve109 : AffineWireTree.Solves t109 goal := AffineWireTree.combine t109 l109 goal solve110 solve115
theorem solve108 : AffineWireTree.Solves t108 goal := N108.conclusion
theorem solve107 : AffineWireTree.Solves t107 goal := N107.conclusion
theorem solve106 : AffineWireTree.Solves t106 goal := N106.conclusion
theorem solve105 : AffineWireTree.Solves t105 goal := AffineWireTree.combine t105 l105 goal solve106 solve107
theorem solve104 : AffineWireTree.Solves t104 goal := AffineWireTree.combine t104 l104 goal solve105 solve108
theorem solve103 : AffineWireTree.Solves t103 goal := AffineWireTree.combine t103 l103 goal solve104 solve109
theorem solve102 : AffineWireTree.Solves t102 goal := AffineWireTree.combine t102 l102 goal solve103 solve116
theorem solve101 : AffineWireTree.Solves t101 goal := N101.conclusion
theorem solve100 : AffineWireTree.Solves t100 goal := N100.conclusion
theorem solve99 : AffineWireTree.Solves t99 goal := AffineWireTree.combine t99 l99 goal solve100 solve101
theorem solve98 : AffineWireTree.Solves t98 goal := AffineWireTree.combine t98 l98 goal solve99 solve102
theorem solve97 : AffineWireTree.Solves t97 goal := N97.conclusion
theorem solve96 : AffineWireTree.Solves t96 goal := N96.conclusion
theorem solve95 : AffineWireTree.Solves t95 goal := N95.conclusion
theorem solve94 : AffineWireTree.Solves t94 goal := N94.conclusion
theorem solve93 : AffineWireTree.Solves t93 goal := AffineWireTree.combine t93 l93 goal solve94 solve95
theorem solve92 : AffineWireTree.Solves t92 goal := AffineWireTree.combine t92 l92 goal solve93 solve96
theorem solve91 : AffineWireTree.Solves t91 goal := AffineWireTree.combine t91 l91 goal solve92 solve97
theorem solve90 : AffineWireTree.Solves t90 goal := AffineWireTree.combine t90 l90 goal solve91 solve98
theorem solve89 : AffineWireTree.Solves t89 goal := AffineWireTree.combine t89 l89 goal solve90 solve117
theorem solve88 : AffineWireTree.Solves t88 goal := AffineWireTree.combine t88 l88 goal solve89 solve122
theorem solve87 : AffineWireTree.Solves t87 goal := N87.conclusion
theorem solve86 : AffineWireTree.Solves t86 goal := N86.conclusion
theorem solve85 : AffineWireTree.Solves t85 goal := N85.conclusion
theorem solve84 : AffineWireTree.Solves t84 goal := AffineWireTree.combine t84 l84 goal solve85 solve86
theorem solve83 : AffineWireTree.Solves t83 goal := N83.conclusion
theorem solve82 : AffineWireTree.Solves t82 goal := AffineWireTree.combine t82 l82 goal solve83 solve84
theorem solve81 : AffineWireTree.Solves t81 goal := AffineWireTree.combine t81 l81 goal solve82 solve87
theorem solve80 : AffineWireTree.Solves t80 goal := N80.conclusion
theorem solve79 : AffineWireTree.Solves t79 goal := AffineWireTree.combine t79 l79 goal solve80 solve81
theorem solve78 : AffineWireTree.Solves t78 goal := N78.conclusion
theorem solve77 : AffineWireTree.Solves t77 goal := AffineWireTree.combine t77 l77 goal solve78 solve79
theorem solve76 : AffineWireTree.Solves t76 goal := N76.conclusion
theorem solve75 : AffineWireTree.Solves t75 goal := AffineWireTree.combine t75 l75 goal solve76 solve77
theorem solve74 : AffineWireTree.Solves t74 goal := N74.conclusion
theorem solve73 : AffineWireTree.Solves t73 goal := N73.conclusion
theorem solve72 : AffineWireTree.Solves t72 goal := N72.conclusion
theorem solve71 : AffineWireTree.Solves t71 goal := AffineWireTree.combine t71 l71 goal solve72 solve73
theorem solve70 : AffineWireTree.Solves t70 goal := AffineWireTree.combine t70 l70 goal solve71 solve74
theorem solve69 : AffineWireTree.Solves t69 goal := AffineWireTree.combine t69 l69 goal solve70 solve75
theorem solve68 : AffineWireTree.Solves t68 goal := N68.conclusion
theorem solve67 : AffineWireTree.Solves t67 goal := N67.conclusion
theorem solve66 : AffineWireTree.Solves t66 goal := N66.conclusion
theorem solve65 : AffineWireTree.Solves t65 goal := N65.conclusion
theorem solve64 : AffineWireTree.Solves t64 goal := AffineWireTree.combine t64 l64 goal solve65 solve66
theorem solve63 : AffineWireTree.Solves t63 goal := N63.conclusion
theorem solve62 : AffineWireTree.Solves t62 goal := AffineWireTree.combine t62 l62 goal solve63 solve64
theorem solve61 : AffineWireTree.Solves t61 goal := N61.conclusion
theorem solve60 : AffineWireTree.Solves t60 goal := AffineWireTree.combine t60 l60 goal solve61 solve62
theorem solve59 : AffineWireTree.Solves t59 goal := AffineWireTree.combine t59 l59 goal solve60 solve67
theorem solve58 : AffineWireTree.Solves t58 goal := N58.conclusion
theorem solve57 : AffineWireTree.Solves t57 goal := AffineWireTree.combine t57 l57 goal solve58 solve59
theorem solve56 : AffineWireTree.Solves t56 goal := AffineWireTree.combine t56 l56 goal solve57 solve68
theorem solve55 : AffineWireTree.Solves t55 goal := N55.conclusion
theorem solve54 : AffineWireTree.Solves t54 goal := N54.conclusion
theorem solve53 : AffineWireTree.Solves t53 goal := N53.conclusion
theorem solve52 : AffineWireTree.Solves t52 goal := AffineWireTree.combine t52 l52 goal solve53 solve54
theorem solve51 : AffineWireTree.Solves t51 goal := N51.conclusion
theorem solve50 : AffineWireTree.Solves t50 goal := AffineWireTree.combine t50 l50 goal solve51 solve52
theorem solve49 : AffineWireTree.Solves t49 goal := AffineWireTree.combine t49 l49 goal solve50 solve55
theorem solve48 : AffineWireTree.Solves t48 goal := AffineWireTree.combine t48 l48 goal solve49 solve56
theorem solve47 : AffineWireTree.Solves t47 goal := AffineWireTree.combine t47 l47 goal solve48 solve69
theorem solve46 : AffineWireTree.Solves t46 goal := AffineWireTree.combine t46 l46 goal solve47 solve88
theorem solve45 : AffineWireTree.Solves t45 goal := AffineWireTree.combine t45 l45 goal solve46 solve123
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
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
    have v45 : Valid t45 x := by
      refine push_valid 38 t3 ⟨negLinear l3, true⟩ x v3 ?_
      change 0 < evalLinear (negLinear l3) x
      rw [evalLinear_neg, e3]
      exact neg_pos.mpr (hneg 3207 (by decide))
    exact solve45 x (fun j => hw.nonneg _) (weights_mass w hw) v45
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := W113Vega13.PhysicalCase.solution
