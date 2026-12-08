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
def t174 := AffineClosure.negative t2 l2
def l174 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t192 := AffineClosure.negative t174 l174
def l192 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t193 := AffineClosure.positive t192 l192
def l193 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t194 := AffineClosure.positive t193 l193
def l194 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t195 := AffineClosure.positive t194 l194
def l195 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t196 := AffineClosure.positive t195 l195
def l196 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t197 := AffineClosure.positive t196 l196
def t198 := AffineClosure.negative t196 l196
def t199 := AffineClosure.negative t195 l195
def l199 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t200 := AffineClosure.positive t199 l199
def l200 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t201 := AffineClosure.positive t200 l200
def t202 := AffineClosure.negative t200 l200
def t203 := AffineClosure.negative t199 l199
def t204 := AffineClosure.negative t194 l194
def t205 := AffineClosure.negative t193 l193
def l205 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t206 := AffineClosure.positive t205 l205
def t207 := AffineClosure.negative t205 l205
def l207 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t208 := AffineClosure.positive t207 l207
def t209 := AffineClosure.negative t207 l207
def t210 := AffineClosure.negative t192 l192
def l210 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,1]
def t211 := AffineClosure.positive t210 l210
def l211 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t212 := AffineClosure.positive t211 l211
def t213 := AffineClosure.negative t211 l211
def l213 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t214 := AffineClosure.positive t213 l213
def t215 := AffineClosure.negative t213 l213
def t216 := AffineClosure.negative t210 l210
def l216 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,1,1]
def t217 := AffineClosure.positive t216 l216
def l217 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t218 := AffineClosure.positive t217 l217
def l218 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t219 := AffineClosure.positive t218 l218
def l219 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t220 := AffineClosure.positive t219 l219
def t221 := AffineClosure.negative t219 l219
def t222 := AffineClosure.negative t218 l218
def l222 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t223 := AffineClosure.positive t222 l222
def t224 := AffineClosure.negative t222 l222
def t225 := AffineClosure.negative t217 l217
def l225 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t226 := AffineClosure.positive t225 l225
def t227 := AffineClosure.negative t225 l225
def t228 := AffineClosure.negative t216 l216
def l228 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t229 := AffineClosure.positive t228 l228
def t230 := AffineClosure.negative t228 l228
end W113Vega13.C12

namespace W113Vega13.C12.N197
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t197
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t197.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6d6e9d72536d0cf600,0x100101211000,[.raw 2 0x37ddd7f 19 0x12f02032c032b022a02290226192532167d0f]⟩,⟨2,0x3f0e919fbd5ffafc8,0x100101121000,[.raw 2 0x37dd77f 27 0x12f02102c332b032913261e211e1a02de1401be0e01a00d06eb13]⟩,⟨2,0x7385b9aaaef70a40c,0x1001201111000,[.raw 2 0x1f7d57f 11 0x133021934012b012a1907]⟩,⟨2,0x350a23e6062c01faec,0x110210000111,[.raw 2 0x35f7fd5 11 0x1934012b012a1907013302]⟩,⟨2,0x161e678587b3382938,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x2adb2abb13e82aad90,0x1101100211000,[.raw 2 0x175fd7f 13 0x135021930012b012a32061909]⟩,⟨2,0x1183ac762a98598178,0x101101210001,[.raw 2 0x375ddfd 17 0x192f012b012a320919090130012e012d06]⟩,⟨2,0x1370e1c2e148927f64,0x1010010201110,[.raw 2 0x1df7f57 17 0x130012e012d06192f012b012a32091909]⟩,⟨2,0xb0429201e6d62170c,0x1011010200111,[.raw 2 0x1d77fd5 19 0x32c032b022a02290226192532167d0f012f02]⟩,⟨2,0x1042b2c024bc315000,0x110010200111,[.raw 2 0x35f7fd5 13 0x1930012b012a320b1909013302]⟩,⟨2,0x1cc8c184e21f6e2170,0x110110001120,[.raw 2 0x35d7f5f 15 0x1340219331930192e012b012a190b]⟩,⟨2,0xb66bf62e289741738,0x1001110121000,[.raw 2 0x1f5777f 31 0x1310201fa3001fa2e072c112b0429019624282101aa201e1d01aa0e04d815]⟩,⟨2,0x2cc8d2acced4c82bbc,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x4859495f59a8336d4,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907012e02]⟩,⟨2,0x8e4933a12e350f798,0x1010110101200,[.raw 2 0x1dd777f 27 0x12d027d2f192e062c052b01260a1c0a1b0a1a320e01c809019615]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t197.length) := [(0x26a760ccee4c4097ee8,3,53),(0x6b1d1eec2cc554e888,13,14),(0x310040009e38da6b8,13,24),(0x755769a90d4bff676,13,43),(0x19e818cb119bab22e,13,44),(0x8657af624f496768c0,13,48),(0x13ee7e422ea8e306f4,14,25),(0x6635656ea6950ca34,14,26),(0x641e2d0f89fb9dfc8,14,29),(0x380959aee747344388,14,30),(0xacececa826613b19e,14,38),(0x16022a36d6d65b574be,14,47),(0x44b58e6d0cd0e03b3e,14,48),(0x90b475fb0916096d90,14,49),(0x8b8dc5b587e81cc8b6,14,52),(0x85873c28651d4f83c,16,43),(0xe6c929d5cf41a23044,16,52),(0x57fefe75700324f98,17,44),(0x5483ffb6e6ee50500,18,44),(0x6ce17d9afd8272d9f4,18,52),(0x1cbe5be6268edf14a8,18,53),(0x529aed67f998c489a,20,43),(0xbdcd4dcd73b676b3b4,20,45),(0x17f8aedfed37cdd140c,20,48),(0x4e1e83a35e020d70c,21,44),(0xfd14b1e04b16b6ee4,21,52),(0x4f4ee725432e0be52,22,43),(0x1fd57346803133b96c,22,52),(0x4e31860abe2b6d1f24,23,37),(0x767b20583386cca1e,23,43),(0x2ea9041d3fd2c69548,23,48),(0x50458519f4c463f40,24,25),(0x9072b0b3ae02ef069c,24,48),(0x46c5c02bf6fa1e07a,25,43),(0x79c4679ea533254f0,25,44),(0x8392e311539b4c7da,26,43),(0x30225fd27a70be1440,26,52),(0x3e2698fc8ec71d9930,27,29),(0x4b68ab5e6a4fd8314c,27,48),(0x8e138a74c663891dc,28,43),(0x6bb5d8905e1685b138,28,45),(0x11c9267425c6a1ef30,29,32),(0x24bdcd50fbe649d80,29,38),(0x37b041a02e5695968,29,40),(0x2c7fa0a9585c536b0,29,44),(0x3325aa0109c0ada728,29,45),(0xa9fe6cb5f745b5bdc,30,43),(0x363f707c3eaaf8fe30,30,52),(0x23957b0dae00b29d60,31,47),(0x3f1352e6d81bf38930,31,52),(0x39b543d3f25a8d31c,32,44),(0xf8ef8a6ab1dbed09d4,32,52),(0x6f76f33b2f4890baa,33,43),(0x119dd4c9ba20058c,33,44),(0x60a9bfcf97329e8ce4,33,52),(0xcc9f504bb48059af0,36,38),(0x1a6afbdfce9996410fa,37,40),(0x17796db7f9c6fcc6714,37,51),(0x9872e3535ddf6c6c,38,38),(0x14683065aa21a201c,38,43),(0xa0de9c8649dcdf5e,38,44),(0x4b1f8aad91c1a616c,38,45),(0xd4e36feb1e63f5088,38,47),(0x2d915339ebd3dcd20e,38,51),(0x144e26b9dbdfc89b,41,44),(0x7ff2eb5b2a9cb615e,41,48),(0x5f99f45e4a69eb93,42,44),(0x93f4a33d2800246da,42,45),(0x47f8aba524b5b1100,42,51),(0xb8254ba868dad6c9e,43,51),(0x148e3dfe188dcd1426,44,51),(0x8ab366110c7c1c4e2,46,47),(0x146be96c2b0ec9191ee,46,53),(0x4356758ba16336e7b78,47,47),(0xcce81ef5be1ce4a68e,48,49),(0xc989a3b8c99df4fe18,53,53)]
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
theorem conclusion : AffineWireTree.Solves t197 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N197

namespace W113Vega13.C12.N198
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t198
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t198.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x19fa5730b0a9d861b5920,0x1001100111200,[.raw 2 0x1f5f57f 29 0x1932012c0126190764356434643001c82f092b042a0a1e01820e02c511]⟩,⟨2,0x10e00ec928cc93824d052,0x1101100111200,[.raw 2 0x175f57f 13 0x1932012c0126320b1909013502]⟩,⟨2,0x25715a32f407707c90590,0x100102111000,[.raw 2 0x37df57f 32 0x12f0205d53505d533012c1e2b012614211417141502b61404e20e0a0d0c8e17]⟩,⟨2,0x4a445c3f817d956bd17c,0x101101210001,[.raw 2 0x375ddfd 17 0x192f012b012a320919090130012e012d06]⟩,⟨2,0x241b79238a989e161bd74,0x110012000111,[.raw 2 0x35f7fd5 24 0x64356434643001c82f092b042a0a1e01820e02c511013302]⟩,⟨2,0x1cc63effc116ed15fa874,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x183f7cd9944bcc3aa9f8a,0x1101101010021,[.raw 2 0x175ddfd 27 0x53405330532692e012a5024081f101d1018061406126917013002]⟩,⟨2,0x203d8ee81444c7f0460f6,0x1001101210001,[.raw 2 0x1f5ddfd 13 0x1933012b012a19070130020b04]⟩,⟨2,0x17a106a5d6f5294431e40,0x110011000211,[.raw 2 0x35f5ff5 29 0x64356434643001c82f092b042a0a1e01820e02c5111932012c01261907]⟩,⟨2,0x114a190e3bdf61808ab68,0x1011010200111,[.raw 2 0x1d77fd5 19 0x32c032b022a02290226192532167d0f012f02]⟩,⟨2,0x1675a2d87331f15e459ba,0x1011012000111,[.raw 2 0x1d77fd5 32 0x5d53505d533012c1e2b012614211417141502b61404e20e0a0d0c8e17012f02]⟩,⟨2,0x153ae61088f5a66a2ba5e,0x1010010201110,[.raw 2 0x1df7f57 17 0x130012e012d06192f012b012a32091909]⟩,⟨2,0x2f175672f4e187e030f9a,0x100101121000,[.raw 2 0x37dd77f 27 0x12f02102c332b032913261e211e1a02de1401be0e01a00d06eb13]⟩,⟨2,0x1fccb9ba9cebad51bef4,0x110010200111,[.raw 2 0x35f7fd5 13 0x1930012b012a320b1909013302]⟩,⟨2,0x17218dee893c7368c642,0x1100101010021,[.raw 2 0x17dddfd 10 0x12e0224040130020904]⟩,⟨2,0xee1812cfd748c7b8d686,0x1010012000111,[.raw 2 0x1df7fd5 12 0x135012e012d06012f020904]⟩,⟨2,0x8e9b57b2aab5a989e20,0x11012000111,[.raw 2 0x3d77fd5 12 0x135020904012f012e012d06]⟩,⟨2,0x24960abfc5886b1caf4a6,0x110121100,[.raw 2 0x3fd775f 26 0x64356434643001c82f092b042a0a1e01821802c511012e020a04]⟩,⟨2,0x20d7c38ba5a323d31446,0x1001100121100,[.raw 2 0x1f5f75f 30 0x1932012c0126190764356434643001c82f092b04290a1e280e5a0d02c513]⟩,⟨2,0x5964409b6750fd125e68,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x17f37eaaa70f56c04a252,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x303c2755a39058748130,0x110110001120,[.raw 2 0x35d7f5f 19 0x13402193519331932192e012c01293223320f]⟩,⟨2,0x2db2f8841e95d9e54b69c,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0xa73309546d1e993f5bf8,0x1010110101200,[.raw 2 0x1dd777f 27 0x12d027d2f192e062c052b01260a1c0a1b0a1a320e01c809019615]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t198.length) := [(0x9a730da84bd1f697aec94,13,14),(0x1c5819a266ad7dae3378c,13,22),(0x58095c4bb68d31a1481a,13,43),(0x79299c0491be7dc6314c,14,43),(0x2f8609b7ae8e12a28f3a,14,44),(0xe4d87e6cd6c7e1ae8656,14,52),(0x5087ab46922333c16d5a,15,43),(0x787e8008df531ac3a06,15,44),(0x48c60321e7a4daefefb2a,15,52),(0x65abaf905d9c597ae514,16,22),(0x754f009749868be968b4,16,43),(0xb215db64e21d580af4032,16,52),(0x530df45f322147a75018,18,18),(0x5f61e1304e07b651913cc,18,46),(0x510311d39e2524268c360,20,22),(0xc1876bd04f74c11f4054,21,48),(0x4d5cfb8b323e2a01653e8,21,52),(0x51ec0756096fef21506c,22,43),(0x7334956cde36995e451da,22,45),(0x220bbf18bd6f4d832a6b8,22,48),(0x67f20bc40b027496284b4,22,49),(0x4b63cd1c244f63d28fc4,23,34),(0x9d445d4465e11b9a85ea,23,43),(0x5127583cbbe74beaa5046,23,48),(0xe5d5ca2dbb0e93919914,24,25),(0x3c18920f64a52d2316b2,24,38),(0x1b9663357cefb3305dee,24,42),(0x4574eb6f4d0c62039fa0,24,44),(0x21c2ed4be5e5625699d8,26,43),(0x19ef66c95bba9ad27f956,26,49),(0x4ca0d864ee7e1a0e79bc,27,37),(0x6ae10a3441f34b7049a0e,27,47),(0xbf14b70b79d84ae071584,27,53),(0x6b8c4e4a7d2570f62e938,28,47),(0x1dc30259fae918f71ad0c,29,29),(0x12abf3cbc2f8fc81c3f70,29,32),(0x2c5dcb49f6f638830f76,29,38),(0x9bf1af233ae0c94a07a,29,42),(0x97b3cdaf7210a709e92c2,29,51),(0x1a9bfe6113ae8df007638,30,52),(0x4d1d64cecfab473d6c82,31,48),(0x2362010e659c4385a3cdc,31,52),(0x534c76e85bbf03460e89a,32,52),(0x63ad8703056bd8c6efa0,33,43),(0x45cbcdf8376a3fcb2eed0,33,52),(0x10421987c589ede243356,34,44),(0x8226a67ab481c8c791ce,37,44),(0x40ba333711c167d07fb,38,38),(0xc06b15054ac3ef98e4a,38,43),(0xdc427e05264e446773e,38,44),(0xb5bf8f22f024881835bb,38,45),(0x1074387f13b6007f8dcd6,38,49),(0x140d3981362c52272b2c,38,50),(0x64d2996a76382b7c1f40,38,51),(0x316143541d3188e8c50a,40,41),(0xf3bdde8ecb229581ff36,41,50),(0x4e73f74cc9d509a17634,41,51),(0x5194484091b260c8668,42,44),(0x7b896ecb8dbca518c97b,42,45),(0x5bf26afcbfa26fdf5507,42,47),(0x8af684c1d731f1f97bb3,42,49),(0x14633eb43f7862ab3b62,42,52),(0x19213f1d07f34f9147f91,42,53),(0x38513679199397751016,43,45),(0x103f3d5cafdc4e2a6ad9,43,51),(0x5dce6bae6b16a071599,44,44),(0x151afb4552172a6e76fc1,44,45),(0x1be0f1c9d752620494db1,44,46)]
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
theorem conclusion : AffineWireTree.Solves t198 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N198

namespace W113Vega13.C12.N201
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t201.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1fb00,0x200101111000,[.raw 2 0x3fdd57f 6 0x12f02013502]⟩,⟨2,0x19bd2,0x1001101211000,[.raw 2 0x1f5dd7f 15 0x1330219351930192f012b012a190b]⟩,⟨2,61642,0x100101211000,[.raw 2 0x37ddd7f 19 0x12f02032c032b022a02290226192532167d0f]⟩,⟨2,0x3034a,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,22724,0x101101210001,[.raw 2 0x375ddfd 39 0x2933603c23403f42f012c0c2b032a3223039022141c02a21b0a190a180687190130012e012d06]⟩,⟨2,81683,0x1101100211000,[.raw 2 0x175fd7f 27 0x136027d3401af30052c072b022a7d251420461f1419141501e115]⟩,⟨2,29216,0x1011010200111,[.raw 2 0x1d77fd5 19 0x32c032b022a02290226192532167d0f012f02]⟩,⟨2,97677,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13502012f02]⟩,⟨2,0x286ee,0x1001110121000,[.raw 2 0x1f5777f 27 0x1310219341930192e022c032b1e200a1f0a1d0a10140e0a0d6417]⟩,⟨2,15662,0x1010010201110,[.raw 2 0x1df7f57 39 0x130012e012d0602933603c23403f42f012c0c2b032a3223039022141c02a21b0a190a18068719]⟩,⟨2,93115,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t201.length) := [(23555,0,0),(47128,0,1),(46388,0,2),(47314,0,3),(45991,0,4),(46962,0,5),(45469,0,6),(45829,0,7),(47455,0,8),(46020,0,9),(46813,0,10),(46562,0,11),(47136,0,12),(23340,1,1),(46508,1,2),(46794,1,3),(46105,1,4),(47114,1,5),(45723,1,6),(45869,1,7),(47139,1,8),(46464,1,9),(46813,1,10),(46278,1,11),(47254,1,12),(23447,2,2),(45918,2,3),(46752,2,4),(46444,2,5),(47252,2,6),(47362,2,7),(46025,2,8),(46967,2,9),(46396,2,10),(46531,2,11),(46196,2,12),(23360,3,3),(46152,3,4),(47116,3,5),(46292,3,6),(46126,3,7),(47471,3,8),(46509,3,9),(46702,3,10),(46127,3,11),(46452,3,12),(0x473c6,3,13),(0x39abb2,3,36),(0x23cc56,3,37),(38601,3,43),(0x1bca82,3,46),(0x1b955e,3,48),(0xe2050,3,49),(0x55f4b,3,53),(0xaaad8,3,54),(23551,4,4),(46422,4,5),(47730,4,6),(47361,4,7),(46142,4,8),(47025,4,9),(46506,4,10),(46533,4,11),(46052,4,12),(23046,5,5),(46434,5,6),(46490,5,7),(46619,5,8),(46193,5,9),(47066,5,10),(47417,5,11),(46400,5,12),(23502,6,6),(47281,6,7),(45548,6,8),(47113,6,9),(45774,6,10),(46763,6,11),(47254,6,12),(23160,7,7),(45968,7,8),(47063,7,9),(46815,7,10),(46006,7,11),(46782,7,12),(23649,8,8),(45983,8,9),(46924,8,10),(47157,8,11),(46917,8,12),(23419,9,9),(46511,9,10),(46944,9,11),(46572,9,12),(0xd282f,9,13),(0x533aed,9,36),(22764,10,10),(46481,10,11),(47130,10,12),(65549,10,43),(73241,10,44),(22590,11,11),(46565,11,12),(22720,12,12),(20455,12,44),(0x74ab6,12,48),(10208,13,27),(720,13,40),(24418,13,43),(75079,14,29),(16848,14,43),(0x55d60,14,48),(0x34304,14,49),(0xca2c6,14,51),(15890,16,43),(50580,18,43),(768,19,44),(12253,22,44),(0x18b76,22,49),(92769,24,46),(59473,24,49),(0x3c798,24,52),(3192,25,44),(68339,27,29),(0x5ca1c,28,47),(47860,29,31),(56317,29,32),(1342,29,43),(0x8c88c,29,45),(0x88ba7,29,47),(35137,29,48),(0x49b17,29,52),(4613,31,43),(344,31,44),(0xc5107,31,45),(0x3a3f6,31,47),(53612,31,48),(36212,31,54),(18614,33,43),(23410,33,44),(2699,36,44),(0xc4cb0,36,54),(3048,37,43),(11337,38,52),(323,42,44),(6113,42,47),(30769,43,45),(19547,43,50),(34201,43,51),(0x19c30,44,47),(11595,44,51),(13333,44,52),(0x1177f4,45,45),(0x1f1251,45,47),(0x100e59,45,48),(0x58c31,45,49),(0x62601,45,54),(0x24f545,47,47),(0x85cf9,47,50),(0x112d30,48,49),(0x1ca512,48,50),(0x98a54,48,53),(0x180ac3,49,52),(0x791a1,49,54),(0x38f94,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(830,![7,13,-15,-8,-9,11,-5,34,5,4,-40,1,-7]),(0x19c8c,![0,0,1,2,1,-2,-2,1,-2,-1,-1,4,3]),(951,![5,-1,-6,-21,-12,17,22,-10,17,11,10,-40,-25]),(28856,![4,3,-2,2,-3,1,-4,-3,4,-2,1,0,1]),(237,![35,26,-23,25,-33,13,-40,-28,38,-22,12,3,7]),(1408,![16,20,-12,4,-9,-26,24,17,-6,-8,25,29,-40])]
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
theorem conclusion : AffineWireTree.Solves t201 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N201

namespace W113Vega13.C12.N202
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t202.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xee52b60a9b25d5ada,0x1001100111200,[.raw 2 0x1f5f57f 15 0x1932012c0126190701360135012f06]⟩,⟨2,0x67bbba268b9ddbca4,0x1101100111200,[.raw 2 0x175f57f 15 0x19351932192f012c0126190b013602]⟩,⟨2,0x102806300f52f2caf4,0x100102111000,[.raw 2 0x37df57f 32 0x12f0205d53605d533012c1e2b012614211417141502b61404e20e0a0d0c8e17]⟩,⟨2,0x3589b3f0aa381581a,0x101101210001,[.raw 2 0x375ddfd 17 0x192f012b012a320919090130012e012d06]⟩,⟨2,0xc2ae307a66d7b0090,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x3525bcf557cafdadc,0x1101101010021,[.raw 2 0x175ddfd 30 0x193101962e012c012a0196240a1f1e1d14180a1414120a0e01af17013002]⟩,⟨2,0xdfacc28e573046ff4,0x1111010000211,[.raw 2 0x1577ff5 15 0x1350219361932192f012c0126190b]⟩,⟨2,0x20c349fc7498c2f60,0x101111200,[.raw 2 0x3fdd57f 15 0x19361932192f012c0126190b013502]⟩,⟨2,0xe03e7dbe63218c70,0x1001101210001,[.raw 2 0x1f5ddfd 15 0x1933012b012a190701350130012f06]⟩,⟨2,0x8144c126dc48a9d44,0x110012000111,[.raw 2 0x35f7fd5 10 0x1360135012f06013302]⟩,⟨2,0x2fc484414206cd94a,0x1101001020011,[.raw 2 0x177dff5 11 0x12e02012b192701261907]⟩,⟨2,0x304da58e2771ce776,0x100101121000,[.raw 2 0x37dd77f 27 0x12f02102c332b032913261e211e1a02de1401be0e01a00d06eb13]⟩,⟨2,0xb7756677c6f4d1d46,0x1010010201110,[.raw 2 0x1df7f57 17 0x130012e012d06192f012b012a32091909]⟩,⟨2,0x9b3f50fc95bd79ce,0x1010012000111,[.raw 2 0x1df7fd5 12 0x136012e012d06012f020904]⟩,⟨2,0x25448c5effc588850,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x1964b861a1709f430,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x4fe2d31c99080e704,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907012e02]⟩,⟨2,0x269b3a7797c5ddd94,0x1001110121000,[.raw 2 0x1f5777f 27 0x131021936192e022c032b32230a211e200a1d0a10140e0a0d7d17]⟩,⟨2,0x8da80e3f93c9df832,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t202.length) := [(0x3b4570d11260076400,3,13),(0x39b8c49e69536276ec,3,15),(0x106bca5348b05711a,3,38),(0x168c098bda4c59152,13,43),(0x253b2c57f2c13379e2,13,51),(0xf7d5929e90f8b2808,14,14),(0x206692b89b100aa0,14,29),(0x102695f4a9827e604,14,43),(0xb1f4c9ded40593bec,14,54),(0x2673283aabfebfff6,15,43),(0x6ed4442fede24cee6,15,45),(0xa64e42fb66c2c5c4,16,16),(0x215864f93a6ecbc124,16,31),(0x108c0a0e6518e99e4,16,43),(0x254e41d36ddb19f92,16,44),(0x13de820a52f5967c8,16,47),(0x144d9bb5f60e30122e,16,48),(0x1209f0ba0e95b5a38c,17,47),(0x23e208083952394b70,17,49),(0x3dcf9e97676a99972,18,43),(0x2a4102bee1f8462e48,18,47),(0x946e9d361ddec79e8,20,20),(0x15b2a6d56ffb2b0ea,20,43),(0x9b7a9173404b8a93e,20,45),(0x23af1e880e1f177e,20,48),(0x5eaaa8df2b67fbf30,20,49),(0x102314767a76dc0f56,20,50),(0x174181676f9b4708fa,21,49),(0xe6435ed0a86bb03c0,22,49),(0xdf5b8744bef64d118,22,50),(0x233f1f6f587deae2,24,43),(0xb609b0e4009ceb9a,24,45),(0x3c2f43eccc8a33674,24,51),(0x6b612cc65950b7d72,25,49),(0x73535d9be3f30d68,26,43),(0xb0996ab08e4b0b894,27,36),(0x718f593effe23252,27,42),(0x614a3400b0b78dd2,27,43),(0x2d42f620acc4dd4c88,27,54),(0x3f7fb1ac942623870,29,31),(0x2242c96ca56b72294,29,33),(0x22bac3e939242412a,29,38),(0xe23988e305e67d22,29,44),(0xe25b72827f2342ad8,30,47),(0x1ce6b4dfdf77f5290,31,43),(0xaeb0a1b3ecdf6a492,31,45),(0x2e9f3561acd117f6be,31,47),(0x42f6384ca01a87988,31,48),(0x27ab288e86dbe5dfbc,32,47),(0x55fe3b649f22f96a,33,43),(0x8f6f53128a7f90ce,37,44),(0x1cfa5b9667bdbdf3,38,38),(0x34253a86aad03afe,38,43),(0x65e0e02edb515053,38,44),(0x587adb9c05aaf61d0,38,45),(0x327e560ea375837ec,38,49),(0x20be791b1b113371c,41,49),(0x24c2107af7b3d1958,41,50),(0x21dfcd96490461307,42,47),(0x19b5e35d96218747f,42,54),(0x9185427975b1a44d,43,53),(0x1c5c205f1fbadf1b,44,44),(0x3e7c6c753b3b42a87,44,45),(0x715582795add3d225,44,46),(0x15008d386bc1111d1,44,47),(0x21d1dafdbb8652f4,44,49),(0x23666841a9a2127c6,44,50),(0x522e6a8bc7a6b93d6,44,52),(0x68ee7e69039b3a9efd,45,48),(0x74cd5e8a70a872ebd,46,46),(0x5a6ca2e09f2f511f3a,49,52),(0x207c35ce63ac3a579f,54,54)]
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
theorem conclusion : AffineWireTree.Solves t202 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N202

namespace W113Vega13.C12.N203
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t203.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x7a9d18675cca059b0,0x1102111000,[.raw 2 0x3f5f57f 25 0x1350209044b350534032b0221021f02192010020f400e5513]⟩,⟨2,0x14322f29b2e35a85e0,0x1101101010021,[.raw 2 0x175ddfd 30 0x193101962e012c012a0196240a1f1e1d14180a1414120a0e01af17013002]⟩,⟨2,0xcbea71adbb733ad40,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a01261925141314120a117d0f013002]⟩,⟨2,0x36eaf46aa35218b200,0x101211000,[.raw 2 0x3fddd7f 25 0x13502012c012a012901d222141c141a0a100a0f3e0e019b13]⟩,⟨2,0x3d289043fd6b75af10,0x100102111000,[.raw 2 0x37df57f 29 0x12f0203a9353233012c142b0126141f141501be1402f20e0a0d048d15]⟩,⟨2,0x24ae4a04b3ab7af230,0x1000102111000,[.raw 2 0x1fdf57f 37 0x135012e012d06048d30048d2f012c142b0126141c01e61b141a03ae0e0a0d07b60908cc17]⟩,⟨2,0x1824557f1cbd5f4700,0x101101210001,[.raw 2 0x375ddfd 17 0x192f012b012a320919090130012e012d06]⟩,⟨2,0x31d211fd3897777850,0x1110012000111,[.raw 2 0x15f7fd5 25 0x4b350534032b0221021f02192010020f400e55130135020904]⟩,⟨2,0x16536fc1ebc712270,0x1101210001,[.raw 2 0x3f5ddfd 19 0x1935012b012a320919090130012e012d020b08]⟩,⟨2,0x40db78bcae915dc0a0,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x52ec3e379bdfba290,0x1101001020011,[.raw 2 0x177dff5 11 0x12e02012b192701261907]⟩,⟨2,0x1816cec2840ef45e00,0x1010010201110,[.raw 2 0x1df7f57 17 0x130012e012d06192f012b012a32091909]⟩,⟨2,0x2160bede4beb2f2a0,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x3f6c7cb94d4e738480,0x1011012000111,[.raw 2 0x1d77fd5 29 0x3a9353233012c142b0126141f141501be1402f20e0a0d048d15012f02]⟩,⟨2,0x2259adbfdd1dd8fc50,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x259e8b50215b688c30,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x50cb7310949e68b460,0x1001110121000,[.raw 2 0x1f5777f 32 0x131024b3501af3001af2e072c112b04292821018c201e1d1e1001aa0e048d17]⟩,⟨2,0x63ebd0b7db0e7bb30,0x1010110101200,[.raw 2 0x1dd777f 27 0x12d027d2f192e062c052b01260a1c0a1b0a1a320e01c809019615]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t203.length) := [(0x381f142dbde9777aa0,3,13),(0x149032dbbb8310f2e20,3,15),(0x11a9274ec2e0189a880,3,16),(0x78c61176a22ef8a10,3,41),(0x11d0a75bfeeaa6a3f0,9,41),(0x6b67af5e2f123b5fc0,11,15),(0x94dd1a246945aad660,11,30),(0x6efc572767e0703f0,11,38),(0xc173e7c7dd348e7820,13,14),(0x62df631ae7d0bda4c0,13,24),(0x5f5d2857afb62aee8,13,43),(0x295bcf5205ffdcb8a,13,44),(0x1f14a219562602e1b0,13,50),(0x11a229b169db2eae40,14,14),(0x3c5029912e4f525660,14,24),(0x1bfdbf2e641e248d60,14,29),(0xc2b2d6654328a458e0,14,36),(0x3ba3aaabb60c0b660,14,38),(0x17ab94c44dced73df8,14,43),(0x7c3a1f6980a537c48,14,44),(0x11282aeec62203f248,15,43),(0x317b8827033483250,15,44),(0x5b2533baade63afc20,16,16),(0xde55dfcd6e34360e0,16,22),(0x48c8bf5827c718760,16,43),(0x87fa0ced5f7f7155b0,16,50),(0x3a2d130737d938708,17,43),(0x810bd6ef4db9690d2,17,44),(0xfe523b837ba1dcd80,18,43),(0x633134d7057458add0,18,46),(0xd48dcd4a0c649ed5a0,18,47),(0x12f66cb6fe50f53db0,18,53),(0x254dcdeb6767a4930,19,43),(0x6808aa85c65a1ab10,20,43),(0xf8c7d0b9b4963938,22,43),(0xa9c72063ed4e09afc0,22,49),(0x9b77a3759aa9538c0,22,50),(0x7f31bb281585641610,24,45),(0x35dd6ee0262e3f6f90,24,46),(0x561bc702fe1a741e00,24,53),(0x456941b2a41741b410,25,49),(0x233c717b01d6d0f8d0,25,50),(0x9220682530ddbdcec0,27,37),(0x1988ece4cb98851100,28,29),(0x669a3fcd32a485f680,28,47),(0x4a6e8d1234a2d56b30,28,53),(0x188f1a3bb8b15e9e0,29,29),(0x3fa89bebb89c7e6660,29,31),(0x6ac153b793a9828c40,29,32),(0x26aef4c9d9015ac80,29,42),(0x533f1c2e0104bbf78,29,43),(0x3076da8c32aea43a0,29,44),(0x47af517457ac202040,29,48),(0xf6d36e09b11088b400,29,53),(0xf18c22ed445df1420,31,31),(0x1c0f8a16def4bbbd50,31,48),(0x488cc37fab2c35fd8,33,43),(0x32c56e89c3eaed280,33,44),(0x68cefb228e62c058,38,38),(0xbc27d4e9a8e22bbf,38,44),(0xf182dfdb50317c2e8,38,45),(0xbdc2f4190cbb5590,42,44),(0x89100cb23f2419a58,43,50),(0x13fbadb8c88bfa75c,43,52),(0x790ecdd646769374,44,44),(0x22b8ad45703dfc76c0,44,45),(0x167d8ca4aa43586a7b,44,46),(0x6561649f9c3c35b58,44,52),(0x1566c4bf3fdc75ceb80,45,45),(0xb5604571c24fef8150,46,46),(0x166a7209394a21778f8,47,47),(0x99b7d75550efea3990,48,50),(0x19e585dffa8c424c0d0,49,52),(0x125d9426eac4164200,50,52)]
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
theorem conclusion : AffineWireTree.Solves t203 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N203

namespace W113Vega13.C12.N204
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t204
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t204.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x31d4f59ebb34630f2be42,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1932012c012619070133020604]⟩,⟨2,0x5cf4c60d04fa9c2d01458,0x1110010000112,[.raw 2 0x15f7fd7 8 0x133020c04012802]⟩,⟨2,0x8751d7c8acc26c04b8a98,0x210010000111,[.raw 2 0x3df7fd5 19 0x133021932192f192e012c012619253203320f]⟩,⟨2,0x2e701efb8a4e769bf4fb2,0x110020000111,[.raw 2 0x35fffd5 8 0x133020131020604]⟩,⟨2,0x217dd2540bd70d48da8c4,0x1210010000111,[.raw 2 0x1df7fd5 10 0x133020c04012f020904]⟩,⟨2,0x1b114021acc9d95beebae,0x1200101111000,[.raw 2 0x1fdd57f 10 0x12f020c040133020904]⟩,⟨2,0x351abc920ae4bd32c493c,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x1f7e3f342915c5825ed48,0x1101001020011,[.raw 2 0x177dff5 11 0x12e02012b192701261907]⟩,⟨2,0x1ce26719621a5b7817820,0x211010000111,[.raw 2 0x3d77fd5 10 0x133020904012f020c04]⟩,⟨2,0x545c2ac20b339b00d2a60,0x1010010201110,[.raw 2 0x1df7f57 15 0x130020c04192f012b012a32091909]⟩,⟨2,0x39a6c860d82cfc277973e,0x1010110201100,[.raw 2 0x1dd7f5f 33 0x12d027d3301962f4b2e062c012a0196233222141d281c3c19141201fa09029319]⟩,⟨2,0x4625c59245f1f16fc5ce0,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x2a54470db6759a4f6b042,0x1100101010021,[.raw 2 0x17dddfd 10 0x12e0224040130020904]⟩,⟨2,0x1c87def0757157b1fb83e,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x19491f5fbc76764bbbaa0,0x1100101210001,[.raw 2 0x17dddfd 15 0x192f012b012a320c19090130020904]⟩,⟨2,0x28a96562231220fe4c0d4,0x101001010211,[.raw 2 0x377ddf5 27 0x7d2f192e062c052b01260a1c0a1b0a1a320e01c809019615012d02]⟩,⟨2,0x146fc6e472090d478bd86,0x1010110101200,[.raw 2 0x1dd777f 27 0x12d027d2f192e062c052b01260a1c0a1b0a1a320e01c809019615]⟩,⟨2,0x11a82cc69be7f67e3a296,0x1011010200111,[.raw 2 0x1d77fd5 19 0x32c032b022a02290226192532167d0f012f02]⟩,⟨2,0x3cc9f776ca5c92f240242,0x100101121000,[.raw 2 0x37dd77f 27 0x12f02102c332b032a13261e211e1a02de1401a00e01be0d06eb13]⟩,⟨2,0x2f83c9de52da1425a322,0x101001210011,[.raw 2 0x377ddf5 33 0x7d3301962f4b2e062c012a0196233222141d281c3c19141201fa09029319012d02]⟩,⟨2,0x8c49b248ac025cb6e0aa,0x110011000112,[.raw 2 0x35f5fd7 8 0x133020604013202]⟩,⟨2,0x26c86ec0173242f3161f0,0x1001110121000,[.raw 2 0x1f5777f 34 0x13102643301963001fa2e072c0d2b019624282101aa201e1d28155a0e280d04d819]⟩,⟨2,0x9a40e888aa54408420de,0x110001020111,[.raw 2 0x35fdfd5 34 0x643301963001fa2e072c0d2b019624282101aa201e1d28155a0e280d04d819013102]⟩,⟨2,0x12b7a280186e6ca52b2b6,0x10010101120,[.raw 2 0x3df775f 30 0x13002193101962e012c012a0196240a1f1e1d14180a1414120a0e01af17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t204.length) := [(0x296266c61269e6740dbb98,3,15),(0x1738cf45c4b8030fab7fe0,3,16),(0xc70bc460ff3aa533a900,3,41),(0xf2e0b849d2a369f9eccc0,13,14),(0x4fc3ac532861b78c71b0c,13,22),(0x4fe6215b5c82bc5413284,13,31),(0x1fd32734b61d24f1709a8,13,43),(0xa95c34c38f79134d8dba,13,44),(0x143b6838ba0b9a45b9ce0,14,21),(0x57e757f072ae6e27892cc,14,25),(0x10139bc77a66e7e8ad68c,14,31),(0xc7789adf1c75c009f4856,15,45),(0x9c75ea9eff0f6ccfaf1e,15,47),(0xfe52f995758b73670b92,16,43),(0xcab35c9dfd0c4b16d67c,16,44),(0x156adeeacc291ed0fb86d6,17,46),(0x3f39661833fdced5f2388,17,47),(0x1acb56908abd955ca0fac6,18,47),(0x2ffe8e3534b3b02c26884,20,20),(0x4c0d8dbac4da6c6cf9334,21,23),(0xd835aacaf1383e8c18d8,21,27),(0x136c71dd660e4ef642e90,21,31),(0x29da7010be3233d8678a,21,44),(0x1c70f9e144906640d738c,21,48),(0x1f2b11b451074812f689da,21,49),(0x15d0143e3a7db51834734,22,22),(0x2cb3786672e0fb6581308,22,48),(0x1f4865372c8904b0c34d8,22,49),(0x10d2b03c4fc280caf0c30,23,25),(0x129f97ab61274bcf264c4,24,43),(0xd3fd04f440323a122290,24,50),(0x9e0c349f287005839cf00,26,48),(0x3308affea531ce33e3752,27,48),(0x4965747847c8fe4299e2,28,47),(0x40cae0778b28072cfb53c,29,29),(0x67bad1af4fe0ede9cc960,29,31),(0x16ce768ba57d8d62ff47a,29,38),(0x121128eac3ca91d8d77592,29,40),(0x1d12808c1d311d9df3c60,31,31),(0x4c1455e9c491b70a8f52c,31,32),(0x1f63f2086395efba7d52,31,43),(0x17b2e21ce801da97edacd6,31,48),(0x6ec8793a7964f56e62610,31,51),(0xcf56017e8a19b08ff10c,32,44),(0xd51a99117db36743bb2f8,32,51),(0xf3b69dd68c485fec4430,33,33),(0x2c512fc725a0e0b5bb00,35,44),(0x269c006881d84555e0dd8,37,44),(0x2c09e0105f787dedd15b,38,38),(0xe447572e037ecd2ed2d,38,43),(0x3022b48c2a5836d7580f,38,44),(0x38f6209a3e81f9865274,38,45),(0x1375d18534164e765427e,38,47),(0x1b084d2df4810549de703,38,48),(0x1a4916f5bb36c6a0b69e,40,41),(0x14a675cd99b6410039c,41,44),(0x6f5fc1566b1fd3736bdb,41,47),(0xffc80cab4869a113a0f,42,44),(0x307362bdfc5a2200ff99b,42,47),(0x14505dcdcd81e5e96ff,42,48),(0x26d75338dd9c4ac7c8909,42,51),(0x2fbeeb369f403e948d4f6,43,46),(0x35622fbfc6c4c1da411e1,43,47),(0x73a1d7a683af48d6f5d8,43,49),(0x5c4e4778f59e114594bb,43,51),(0x2091e295ec784ea8d086,44,44),(0x22215f712162c603ab061,44,45),(0x53327439472e8a050ea46,44,46)]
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
theorem conclusion : AffineWireTree.Solves t204 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N204

namespace W113Vega13.C12.N206
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t206.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x9606793745e58f20,0x100101211000,[.raw 2 0x37ddd7f 19 0x12f02032c032b022a02290226192532167d0f]⟩,⟨2,0x6d3fc562f758ec20,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x5bc54075711d6f80,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1320222020c06012802]⟩,⟨2,0x7a87b56f1c6dc9d0,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x8ba3ece3408e7980,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a012919250a13141214117d0f013002]⟩,⟨2,0x733596fdb419040,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x502b27c11c5c4a10,0x1100101010021,[.raw 2 0x17dddfd 10 0x12e0224040130020904]⟩,⟨2,0xa4897002965a690,0x1010110201100,[.raw 2 0x1dd7f5f 12 0x12d020132012e0128022208]⟩,⟨2,0x7693012b82beb410,0x1011010200111,[.raw 2 0x1d77fd5 19 0x32c032b022a02290226192532167d0f012f02]⟩,⟨2,0x98ca86767ef9680,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907012e02]⟩,⟨2,0x97c0ebe84c1e8b0,0x1001102111001,[.raw 2 0x1f5f57d 8 0x128020c04013202]⟩,⟨2,0xdd07fcf033b8b680,0x110021000111,[.raw 2 0x35fdfd5 22 0x1c832092b042a01c823501f0a1e320e03a90f013102]⟩,⟨2,0x2faf33134b692ab0,0x1010110101200,[.raw 2 0x1dd777f 31 0x12d02323202c52f642e112c0d2b3c1c141b141a281801960e03c20903a917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t206.length) := [(0x9948e64be06ee0c0,3,16),(0x12474c7f65d1d87a0,3,29),(0xd440f0b4ac020f00,3,34),(0x8ccf50e02c5bf040,10,14),(0x36a2746ce6f7eae0,10,24),(0x95c5c2ddef2e134b0,10,51),(0x126c4406c334dcc60,11,18),(0x2d098e7e7d869fd20,12,24),(0x3f3f97bf7a9fd90e,12,43),(0x1df54d04f28c2380,13,43),(0x69744b7ff17ab6c0,14,16),(0x4a8098a74e6e0880,14,28),(0x7823af2641aea580,14,29),(0xfc57be98c5a7b5e0,14,35),(0x4cab996202bc37ac0,14,46),(0x337907c6d4bd3eff0,14,48),(0x6e711c5709892360,14,50),(0x3e620e4a9983ef4,15,43),(0x17befd87cb8c8a26,16,43),(0x751edaa71675b2b0,16,46),(0x15f896df999ba96a0,16,51),(0x1d6cea5a8ed858b70,17,47),(0x183bb5451a939302,18,43),(0x17c95c2f9eeacaad0,18,47),(0xa1a14589721b9a2,20,43),(0x39ca0ec8c0b533990,20,45),(0x6083f035ce0b2060,22,22),(0x9da517006864240,22,43),(0x1861de610d3aaa810,22,49),(0xacfc967c91e3e8d0,22,51),(0x37fcaa99d0af2b40,23,29),(0x5e2cadd9ba9767c0,24,29),(0x14427726197b41e0,24,38),(0x15480567bfa373370,24,46),(0x4acdf92fdd427920,24,47),(0x7b02d37597d0bca,25,43),(0x60f0451d166bffc0,25,49),(0xe974dc2ab0be4d60,28,45),(0x9fe397096d304eb8,28,50),(0x609ab1203f3dd6d0,28,51),(0x7a5020e416e68ee0,29,29),(0x23699ef169cdb00,29,31),(0x1534df845a6dd84d0,29,40),(0x167ba5ad44bde560,29,44),(0x19ba16e552f5f9ca0,29,45),(0x13d0140bb6182658,29,50),(0xac2e454be2172ac0,31,34),(0x162a19a132357046,32,43),(0xe6eb66ea946be5c8,32,50),(0x29fe824ac454565a0,32,51),(0x926b3e80c25175a,33,43),(0x21b8118b44b815c48,33,50),(0x9494dfe79c0e0b90,34,44),(0x530020d7648a250,35,44),(0x2e6ccb65c2335ac0,36,38),(0x55d425938ca900,38,44),(0x7f1c4b99907e48,38,49),(0x82a388300889cd08,40,49),(0x192a4991f33f428,41,50),(0xd3d33589461f958,42,45),(0x3d6ca11a18154af0,42,47),(0x1a74cb6e7a60776c,42,50),(0x5faae07f2da3b3,43,43),(0x16c0ae44d9dda970,43,45),(0x22e61f4b08285c5f,43,49),(0x21380cd58554100,44,44),(0x6045b65bfdd59660,44,45),(0x47a3feb3fdf70cd8,44,46),(0x17eba80dd86abad0,44,47),(0x1e9fa894bef74590,44,48),(0x3d99349088f7bf60,44,49),(0x22d9aff4981a597b0,46,46),(0x13577cc35ae8bc9b0,46,50),(0x3c9631bfdede2e230,46,51),(0x2eb3004b8d3214068,47,47),(0x61cc22cb7444a5a8,47,50),(0x9ed151ebaa9f15548,48,49),(0x2b2e2c77823d650d8,50,50),(0x10c4a12cc059d7930,51,51)]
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
theorem conclusion : AffineWireTree.Solves t206 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N206

namespace W113Vega13.C12.N208
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t208.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x40bba31a30bf39f85538,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13402012f020904]⟩,⟨2,0x264a0685daec081fc2ac,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x13de81c260808eca59cc,0x1110020000111,[.raw 2 0x15fffd5 10 0x1340201320131012806]⟩,⟨2,0x26a2648551c4adedb180,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13402012c192801261907]⟩,⟨2,0x41006b85d2385f3dd2f8,0x1010010201110,[.raw 2 0x1df7f57 15 0x130020c04192f012b012a32091909]⟩,⟨2,0x2414a44d4d860a29650,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1320222020c06012802]⟩,⟨2,0x3d0f1300aedb1b94deb4,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013402]⟩,⟨2,0x3c52553007095704dfa0,0x200101111000,[.raw 2 0x3fdd57f 8 0x12f020134020904]⟩,⟨2,0x5d95dabedbcd9a0f104c,0x1211010000111,[.raw 2 0x1d77fd5 8 0x134020904012f02]⟩,⟨2,0x1914d6bf2f9d52e8b650,0x1100101010021,[.raw 2 0x17dddfd 10 0x12e0224040130020904]⟩,⟨2,0xc73953a48ebe90ae4f58,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x14b395d87474b5442558,0x1100101210001,[.raw 2 0x17dddfd 31 0x7d347d337d2f032b022a0126192501fa24141314120a1101fa170130020904]⟩,⟨2,0x43c1593b82481952b430,0x100101210001,[.raw 2 0x37dddfd 15 0x192f012b012a19070130020c020906]⟩,⟨2,0x6d56d9ee4cc527cf4c0,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x289bf690102e24f5dc70,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x9e7460a61207546dec0,0x1010110201100,[.raw 2 0x1dd7f5f 39 0x12d0201963301fa3002ac2f03902e012c042b19280196230390220a1d781b0a1901c80903c21b]⟩,⟨2,0x20b6fb18041125b36e04,0x1000102110001,[.raw 2 0x1fdf5fd 12 0x13302240401320209020306]⟩,⟨2,0x25f9cb918218af85b06c,0x1001120110001,[.raw 2 0x1f5f5fd 13 0x1931012b012a19070132020304]⟩,⟨2,0x631375a5958789ca1a88,0x1001110121000,[.raw 2 0x1f5777f 28 0x131026434193364324b2e082c072b28214620281c1e15280d02f717]⟩,⟨2,0x8eb210e9ffe6fae4904,0x110021001110,[.raw 2 0x35fdf57 13 0x1320203041931012b012a1907]⟩,⟨2,0x195a12a07569e3fd7fe4,0x10110120100,[.raw 2 0x3dd77df 29 0x19323230192f322d022c052b012a01263225141d14184b17012e020304]⟩,⟨2,0xd92ccb62ce3575fa174,0x110001020111,[.raw 2 0x35fdfd5 28 0x6434193364324b2e082c072b28214620281c1e15280d02f717013102]⟩,⟨2,0xcc520b7c55c4c9c99c0,0x101001010211,[.raw 2 0x377ddf5 31 0x323202c52f642e112c0d2b3c1c141b141a281801960e03c20903a917012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t208.length) := [(0x10bd39d28c95ebdaf9e8,3,13),(0x13a2a245cbed4bfac74,3,38),(0x1107fe134d3453713db38,13,14),(0x1c9d2d4fd8576bdeb08,13,23),(0x839a71318dd3653121f8,13,24),(0x131992fbfd8c4fb7d268,13,43),(0xe742563276be314268,14,43),(0x57b523eff271d7da24a4,15,45),(0x1aa729fd3d02cb76a5e0,16,18),(0x31fbbc6078abcfb290d8,16,31),(0x114e38be0f380698d188,16,43),(0x436c211416c717b8de2,16,44),(0xda5bd427a3a305bf5fbc,16,47),(0x67a10f8f49533ced5c8,17,29),(0x3b66b2ecfdb6dd42cec,17,44),(0x568787d51b7a6a2ce3f0,17,47),(0x9efcc0599fd6ea9e6f8,18,29),(0x1f3e9c2434c94b1a1230,18,43),(0x1e6d62dc668041d42f1bc,18,47),(0x6bfdfb341a459953fbf0,18,49),(0x8a0830621a51768a52d0,20,20),(0x10538f529b256090aa310,21,49),(0x308d7d2d627d70d3a9d8,22,22),(0x545db395951c5108630,22,43),(0x8e17199db3271fcec38,22,48),(0x1db7b2b77add870ae9b0,23,46),(0x7e9027f615f102ad49f0,23,49),(0x506844465b43b2b33b4,24,38),(0x76b17848afc18b1a3c,24,41),(0x148ddfd950aeeb9c0d6a0,24,51),(0x841201444725589e2fdc,25,46),(0x6e9efc240abcad20b08c,25,51),(0x42e03d80d094bebfbdc8,27,29),(0x71c6681bc7e101164e8,27,32),(0xd573444eaba08b0bcf80,27,45),(0x11faec37d859a20126268,27,50),(0x14abc1e17e1e6175f9584,27,51),(0x4b8d7a03e93a597b0740,28,29),(0x18bc2ddf31c79f4039ffc,28,47),(0x203d1ea8ba0b93f3f979c,28,50),(0x631efab792d49af98658,29,32),(0x140c29024cb8854088f34,29,40),(0xb69dbb1fe83ed96204,29,42),(0x32e3fa1bc8f9278b0ea,29,44),(0x152e5e219d706c8cfbd0,31,31),(0x4e25bf19f3cef837048,31,48),(0xb1a45fe3bb2f086b2678,31,50),(0x90ea462e1cc9b9ccf58,32,43),(0x5a157553c85206c9eba,32,44),(0x101bf1948bfdedf6e6a94,32,47),(0x9cd8972192c0d4345e8,33,43),(0x2325d7c79dad3716b15a,36,44),(0x28c02030ad993facc618,37,44),(0x10850065a3940643b84,38,38),(0x1e0e9815813a7bca696,38,43),(0x343967798ae7d36cd5e,38,44),(0x2fdd2cbb2f4703ebfd2,38,45),(0x3e18be7b9cc7e3fc1ec,38,48),(0x4673159d4ebac7363d4,41,49),(0x2b04f10613870087a688,42,47),(0x102e3cfbeba9584470c8,43,45),(0x42c8655ca4be6959effe,43,46),(0x7d2e0e64373a80ab698,43,52),(0x23f9b8f9d2cbe0a7131,44,44),(0x167fc393127d81185f58,44,45),(0x50130cd362f26d59f064,44,46),(0x19ed4b83d3ce9ab687b8,44,47),(0x13178614267ae1a6ceb1,44,52),(0xf4c3ec1c5b33511efee6,46,46)]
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
theorem conclusion : AffineWireTree.Solves t208 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N208

namespace W113Vega13.C12.N209
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t209
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t209.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x14513151b907a659138,0x1001102111000,[.raw 2 0x1f5f57f 24 0x134020c0401c832092b042a01c823501f0a1e320e03a90f]⟩,⟨2,0x31a2a3fa7d299dde10,0x100101211000,[.raw 2 0x37ddd7f 19 0x12f02032c032b022a02290226192532167d0f]⟩,⟨2,0x856b3cb2b22e831768,0x1001101210001,[.raw 2 0x1f5ddfd 25 0x4b33192d012c012a3224141d0a180a170a1264130130020b04]⟩,⟨2,0x3a79b1b8e2987d2320,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a01261925141314120a117d0f013002]⟩,⟨2,0x279cde33ae42e71500,0x101101210001,[.raw 2 0x375ddfd 15 0x192f012b012a320919090130020c04]⟩,⟨2,0x15490b26ad1fff12028,0x1101101010021,[.raw 2 0x175ddfd 30 0x193101962e012c012a0196240a1f1e1d14180a1414120a0e01af17013002]⟩,⟨2,0x11a82004b493a6aada8,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0xe329649ea3dc5ceb90,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117013402]⟩,⟨2,0x2a767b8b6f0a6e6880,0x1001120110001,[.raw 2 0x1f5f5fd 13 0x1931012b012a19070132020304]⟩,⟨2,0x356ce1e27498397448,0x1000102110001,[.raw 2 0x1fdf5fd 12 0x13302240401320209020306]⟩,⟨2,0x584a0497949571fe90,0x1000102111001,[.raw 2 0x1fdf57d 12 0x13302240203060132020904]⟩,⟨2,0x413cb6e59eb32c1ed0,0x110012000111,[.raw 2 0x35f7fd5 24 0x1c832092b042a01c823501f0a1e320e03a90f0134020c04]⟩,⟨2,0x195ba5d3ff0498a6560,0x1110012000111,[.raw 2 0x15f7fd5 27 0x50334b32032b0221201f02192010020f220e01960c01a015013402]⟩,⟨2,0x76d169d670e56fd4a0,0x1011010200111,[.raw 2 0x1d77fd5 19 0x32c032b022a02290226192532167d0f012f02]⟩,⟨2,0xbe98c83c7d4f1f4680,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0xfd0c1fba62df089aa0,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x6937be137ccf8b7cc0,0x1001110121000,[.raw 2 0x1f5777f 27 0x1310219321930322e012c042b0a211e200a1d0a150a10140e7d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t209.length) := [(0x3ed6fb954c3c122bed0,3,13),(0x3c8dee944f04b4cd820,3,15),(0x2bc38b765dd9e7fe00,3,33),(0xa3baa7ec2994b7f88,3,38),(0x29acc114ab41a698cd0,3,48),(0x53a91a1dca7b41a940,9,41),(0x9d5f07885dcf2c9b6f0,11,32),(0x232daa5d571d048900,11,38),(0x1b1e0320ab9f3db178,11,41),(0x1422703888d845b948,11,42),(0x14eb626268fec9d6d8,11,44),(0x40b05e0b86ab90893b0,13,14),(0x2118e34a79a246f0cc0,13,24),(0x5af8c31c01aa28e0b8,13,43),(0x6e8d5ea24c7475e118,13,49),(0x157ada0520979c6edc,14,14),(0x195a9ea83aa2b69ba48,14,16),(0x2c00d3b06f2607591d0,14,22),(0x692bd4ed1278a797fc,14,43),(0x29c56b69b12201fb98,14,44),(0x27d6b53817f7779c50,15,43),(0x2a032f8a3eb132d83fc,16,16),(0x62a0c627326ad2a324,16,43),(0x3535e7d8b40ae6d040,16,44),(0xd5952c1bf583d7b0,17,44),(0x21d692ab2d9810c4f20,17,50),(0x23cd019c86ffe32e88,18,43),(0xdba5fabc9fa55cfe8,18,44),(0x44bb0b187e4b5537680,18,47),(0x3b6639b1e35ce555f70,18,49),(0x130a594db2225ddf138,18,50),(0xa5f8a7866de3500208,20,45),(0x219b5d8af5f3651c3b0,21,49),(0xdaba68d454359496f0,22,22),(0x3901464c18f9953010,22,46),(0x291718985b4212815d8,22,49),(0x1873d15f5b067f85af0,24,32),(0x626df155f339f79d8,24,38),(0x2e7fcada1b1ab813b0,24,43),(0x35eb89007446e749f0,24,44),(0x7dd76d19cf14f77f6e0,24,45),(0x1d8871f1cf1c55b6e00,24,46),(0x2eb5a424d2b35168b08,24,51),(0x18aadc670689f637e78,25,49),(0x1b25316a518c2976880,27,29),(0x3a723acdd0672c03548,27,47),(0xa189b2282059f4b32a8,27,50),(0x4e60ae1d7d9e811e60,28,29),(0xcea38d10e5f9363d60,29,31),(0x16d6cc7d235c26669e0,29,32),(0x262dc635503dd4d1e0,29,43),(0x9a2f71ec0956cf030,29,44),(0x3f68a6f58c1bd9f9bf8,29,45),(0x5691e50ab298709b58,29,48),(0x29b182f7d7ae88f7508,29,52),(0x3cf71319cc1e90060,31,31),(0x208b01f29d1a75cae0,31,43),(0x4cf11368586e08f9a28,31,45),(0x1715bd9350aa815dcd8,31,48),(0xc7bc0361c48202988,31,50),(0x1b9254a624fdf42cf0,33,43),(0x1ce1082e07b7ccb7d8,36,43),(0x51ebabe72098470f8,38,44),(0x4e514b3306453ac8c,38,45),(0x2836ba4a2d28194c3c,38,50),(0xf1604a73c6d0466c,42,42),(0x4e8590cceb838ed10,42,43),(0x1ce63df6d23b86a60,42,44),(0x17611743f0183c093,43,43),(0xb2dfd3c1de4c349308,43,46),(0xa5620eb61ab1af600c,44,46),(0x52d893ca032731283e0,46,46),(0x132034e78365013ac35,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t209 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N209

namespace W113Vega13.C12.N212
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t212.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x6dc69beb56508a70a20,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x990950c0a160d792940,0x100101211000,[.raw 2 0x37ddd7f 19 0x12f02032c032b022a02290226192532167d0f]⟩,⟨2,0x98d87da71117af8e30,0x1110210000110,[.raw 2 0x15f7fd7 6 0x13202012802]⟩,⟨2,0x196705bcef43ce38380,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x41280e53c32b91980d0,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907012e02]⟩,⟨2,0x61a838caab48f396dd0,0x1110010200110,[.raw 2 0x15f7fd7 8 0x132022304012802]⟩,⟨2,0x94f98b36361daef9950,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x6534fb5f157c8e8d4e0,0x101101210001,[.raw 2 0x375ddfd 15 0x192f012b012a320919090130020c04]⟩,⟨2,0xbe5f19abeb2e7883d90,0x110001000211,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xd7545d640ccfe2710,0x1110001000211,[.raw 2 0x15fdff5 33 0x131020c0402f73002f72f012c0e2b141c01a01b0a1a02c0180a0d058a09068715]⟩,⟨2,0x33cee6d155b97ccd730,0x1011010200111,[.raw 2 0x1d77fd5 19 0x32c032b022a02290226192532167d0f012f02]⟩,⟨2,0xe3149e061fab5b5560,0x1100101010021,[.raw 2 0x17dddfd 10 0x12e0224040130020904]⟩,⟨2,0xa0c39679896ec66d50,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813013102]⟩,⟨2,0x163a23decae97e58f40,0x1000110111200,[.raw 2 0x1fd757f 29 0x4b2f4b2d022c032b0a1f0a1928180a100a0e0a0d320c7d170131020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t212.length) := [(0x1ebd494e43df50a8bb00,3,34),(0x32f9cb6669d17bc2,3,43),(0xf5ea4a721efa8545d80,3,51),(0x42c39eefe8891e738320,9,23),(0x1d91db07be55edf973e0,11,46),(0x9657dfb8b4da4677770,11,47),(0x407db172684b70a586a0,12,34),(0x239cacc8ad2c7184ea10,12,50),(0x1519c7a3daa3348b280,13,13),(0xb83018949c211e4fe40,13,14),(0x11ff81c3003ce56f3ce,13,43),(0xcb97808451b4ed2eb10,13,48),(0x142925afb92ef8bee9a0,13,51),(0x22ee3af72c38d71d9f0,14,37),(0x17c3f701ca0b60320,14,38),(0x2a25d23e9d5aee19a4,14,43),(0x597797308fc86c8d5d30,14,47),(0x174839644e519ec32d10,14,48),(0xd53316317054dce4ba,15,43),(0x554c4893a4658d71d30,15,51),(0x6dda049feee9221cb6,16,43),(0x192fcd361b40734807e0,16,51),(0x944a6ae71986c0fef60,17,50),(0x172d3466a41e0899166,18,43),(0x5e9f674c3d9bd3a4ed0,18,47),(0x19378114d3c1b3e275f0,18,51),(0x73ba39e8c8f3ca00820,20,24),(0xf30c16dd7eda54b80f0,20,45),(0xc5f1eb2cdb28eb14e00,20,51),(0x87451f7f785f2ca6f80,22,34),(0x397aa3fcd5ebedce78,22,43),(0x49594a128ba342d3610,22,48),(0x28d33636f49b06f9f70,22,51),(0xb287c06cf54671cea30,23,37),(0xbb77a346cdab8c4cbd0,23,49),(0x1108ded0ebcdca6f700,24,38),(0x4a20e67e27184ba500,24,44),(0x505f79634b8ed7adc80,24,45),(0x198895559ba38abc1190,24,46),(0x131f5738b1a6b13fa810,24,47),(0x1c7a351c6bd0b99b2de0,24,48),(0x5de02d76a3f441c7ae,26,43),(0x23c2243a9aa9028ed430,27,49),(0x47e231592896404a20,28,51),(0x32891d9a5880518ee20,29,29),(0x59b7571af39fa13efa0,29,31),(0xfe7824e72f8e99cdc0,29,38),(0xa0b488527263c05f70,29,44),(0x17eb45d80f8c6260dfa0,29,45),(0x3d20d944f06ac067880,29,49),(0x8db2c4c155a7529b26,31,43),(0x186e0a0b8e30d6826820,31,49),(0xcb7b91ed5fd3422d4b0,32,51),(0x514d0191923421779c0,34,44),(0x2aa38ef6662d5da6060,34,45),(0x461a80661051749610,37,44),(0x128a84b6c8452b7570,38,38),(0x203ef855181d77f94a,38,43),(0x98c7294a55136d578,38,44),(0x1201ed9d932f4d7ba08,38,49),(0x27863c5b2bcfcd3490,38,50),(0x246a7c005eada35c0e8,38,51),(0xa114b49d8ca45bfb60,42,45),(0x20615d6dfa601e5a6e8,42,47),(0xcdf5d11d97fd9d1640,42,48),(0x2789a2fd4aa1d75cc05,43,47),(0x74e1541cb3776ba313,43,49),(0x28322539e8464c42b60,44,45),(0x400875e19a7ad5d0608,44,46),(0x9689c6a6d669602570,44,47),(0x626d54fd7f0462fac0,44,50),(0x1db6daca2e0c45665b18,45,45),(0x7d02742f751111eaf0,45,51),(0x36990875b7acf5bb2e50,46,46),(0xf24382ca2f5d82928,46,50),(0xcfc075c2a7efda1ea588,47,47),(0x34a23e73bdfd0219eb0,47,50),(0x3b59056fca3155b9c2b0,48,51)]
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
theorem conclusion : AffineWireTree.Solves t212 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N212

namespace W113Vega13.C12.N214
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t214
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t214.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x22d2ba061d3dd329ac,0x110012000111,[.raw 2 0x35f7fd5 8 0x131020704013402]⟩,⟨2,0x12f4f3dc89face4c4c,0x100101211000,[.raw 2 0x37ddd7f 19 0x12f02032c032b022a02290226192532167d0f]⟩,⟨2,0x1b6620d0287cc092b8,0x1101101010021,[.raw 2 0x175ddfd 19 0x14320f2e012c081d08170a12020d280f013002]⟩,⟨2,0xf0f6f8e81d5ba7f3e,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x18d18dfe663cc9d5e2,0x1110010200110,[.raw 2 0x15f7fd7 8 0x132022304012802]⟩,⟨2,0xb8e8ecbef5ebc876a,0x101101210001,[.raw 2 0x375ddfd 15 0x192f012b012a320919090130020c04]⟩,⟨2,0x16296505b96dee482,0x101101211001,[.raw 2 0x375dd7d 25 0x372f012b021c0c1b021a0a160c1232093c1101330132013006]⟩,⟨2,0x26e7f40a13fa9b7ec,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x2166df641d9394af30,0x1011010200111,[.raw 2 0x1d77fd5 19 0x32c032b022a02290226192532167d0f012f02]⟩,⟨2,0x1c897180022adf09a8,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x1ed7c09b9aaa17925a,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813013102]⟩,⟨2,0x4ccc29df20b0006ca,0x1110210000110,[.raw 2 0x15f7fd7 6 0x13202012802]⟩,⟨2,0x19c104448a3c0207bc,0x1000110111200,[.raw 2 0x1fd757f 29 0x4b2f4b2d022c032b0a1f0a1928180a100a0e0a0d320c7d170131020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t214.length) := [(0x10275bda900fd83350,3,13),(0xd803637234110cfcdc,3,15),(0x6d739b7e52a6ed0,3,38),(0x5812c0919bb414a66,3,44),(0x84e98bea5d8cdda47c,3,45),(0xb28d9c36d2b4f67814,3,50),(0xb83a3485c47d135076,3,52),(0x3b10548a0e0e386e90,7,14),(0x239a03f8af026ee22,7,38),(0x1181e4c3330853fe2c6,7,49),(0x8f02a20e17dfade934,9,23),(0xe4c627e5ceea38384,9,24),(0x1f64c89a0d8b8e59cf0,11,47),(0xab2bd8f617d261f4,13,13),(0xc8a4f13e55a5a8280,13,14),(0x4fcfd233eb9eff708,13,43),(0x55683f18f988d65dfc,13,48),(0x29da149b88c67e2158,14,14),(0x25ff26a086586bee8,14,43),(0x1cc83f75c14d364d10,14,47),(0xf619a6c06d9139b2de,14,48),(0x4ad77c006ac17390e,15,43),(0x76ee4bfbf7c16c017c,15,50),(0xc69bf2909a54f7ce,16,43),(0x76848d8f7e8a17fd6,16,46),(0x2b94a9a862fb90e0,17,43),(0x3748eddcbea5a52cc,18,43),(0x422d4de6c9f10a60f4,18,48),(0x31a8c9d199f47414a,20,43),(0x330d5c285439aa4158,20,48),(0x2454f9f663e377de08,20,52),(0x10275bda900fd83350,22,34),(0x25c575f40e8370a44,22,43),(0x79cbc6114aed895e22,22,46),(0xd440d4532ef82f5e54,22,48),(0x7e7f23160a75f2a04c,22,50),(0x38f5e2953af8f1e80,23,34),(0x10120f1bf116a58ee,23,43),(0x6d330ac318c7aabec,24,29),(0x13a5dfabeb1ff516a4,24,34),(0x485e866c4ab367cfe,24,38),(0x21ab6d6acb1872f1e,24,43),(0xbc81a4cd7e2f5d9b3a,24,46),(0xde2700adf7dc09ad02,24,48),(0x729a85fee37c0c7a8c,24,51),(0x554bc360859ca0e164,24,52),(0x1db745cf8c931d6956,27,49),(0x144045f0764105a48c,28,50),(0x1d3c03919197239f58,29,29),(0x28ea7bc1797a82ec6,29,38),(0x285ad07170c13c5ae,29,44),(0x7e7f23160a75f2a04c,29,45),(0x15451ecba8cd4ca90e,29,50),(0x21cdbce962132ba218,31,48),(0x1ca28ed9ae30dd32c6,31,49),(0x1cd5f7a7502183aa6,33,43),(0x30ab3fe2b9f71d466,33,48),(0x9f8e26fb6883305ac,34,44),(0xb1756602fb4e35154,34,45),(0x22b5cd53765f7fa7e6,34,50),(0x234fe160520e6fa4,38,44),(0xde4670e25a082ad16,38,47),(0xc5cdd6b2c0e293dad,38,50),(0x2be3c02baf90c42c,43,44),(0x2aff6da0eb860c3eb,43,52),(0x57cd5d87bbe2f13,44,44),(0x3a29dc29c06f2cd46,44,45),(0x10c75f2cd1445cf872,44,47),(0x4e638e0f667230b83,44,49),(0x1a6073e75830d81bfd,44,50),(0x3336f479618860b82,44,52),(0x20867b1e7f9ff87a68b,46,46),(0x42eb22208d00b407f,46,48),(0xd9441f6b012db21f4d,47,47),(0x10f0445cc873f514009,47,49),(0x1284b61e6bc593bf97,48,50),(0x2dec37ddb6119bfda6,49,50)]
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
theorem conclusion : AffineWireTree.Solves t214 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N214

namespace W113Vega13.C12.N215
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t215
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t215.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xc8b5efdcdfad9dd6e32e00,0x1110010000112,[.raw 2 0x15f7fd7 8 0x134020c04012802]⟩,⟨2,0x8ad10a588f88510667c54,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0xbdf133724c4022446a3a5e,0x210010000111,[.raw 2 0x3df7fd5 10 0x13402012f020c020906]⟩,⟨2,0x4070cb4273c4a04c4c4f58,0x1010110201100,[.raw 2 0x1dd7f5f 33 0x12d027d3401962f4b2e062c012a0196233222141d281c3c19141201fa09029319]⟩,⟨2,0x111dc0dffec204c644af510,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x4d7b9ec7f9005023caa5ca,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x998d52550faa9c35ca56c,0x200101111000,[.raw 2 0x3fdd57f 10 0x12f020134020c020906]⟩,⟨2,0x2a7ec040272d49e5f9bca8,0x1100101010021,[.raw 2 0x17dddfd 10 0x12e0224040130020904]⟩,⟨2,0x682943f732596c2515fba,0x1110010200110,[.raw 2 0x15f7fd7 8 0x132022304012802]⟩,⟨2,0x3bfd0fe78fb7036746b86,0x111010000211,[.raw 2 0x3577ff5 17 0x1340209041933012c012632243203190b]⟩,⟨2,0x606c2086292e0a5eede13e,0x110001000211,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x314245b10b5724a4860e94,0x1110001000211,[.raw 2 0x15fdff5 33 0x131020c0402f73002f72f012c0e2b141c01a01b0a1a02c0180a0d058a09068715]⟩,⟨2,0x54d9254abd339940534e32,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x49a2a57690fc7ab875a332,0x1101111002,[.raw 2 0x3f5d57f 8 0x128020134020c04]⟩,⟨2,0x4f3ac85e278dd37d2d2ec,0x1000101110200,[.raw 2 0x1fdd5ff 17 0x1933012c01263224190901340209020306]⟩,⟨2,0x13d28466ba3a1ba0392e3a,0x1110210000110,[.raw 2 0x15f7fd7 6 0x13202012802]⟩,⟨2,0x270e8f7acf58f21abbe774,0x1200101110000,[.raw 2 0x1fdd5ff 14 0x1330132012f0601340209020306]⟩,⟨2,0x221c697486b48ff5f775f6,0x1100101210001,[.raw 2 0x17dddfd 36 0x29333019632193102932f0b2b062a02ac240a19461232100a0f320e03c2190130020904]⟩,⟨2,0x64129588efaa6ad6cea64c,0x1001110110200,[.raw 2 0x1f575ff 21 0x32c032b022a02290226192532187d0f0131020304]⟩,⟨2,0x58f033ff6fe3c15690db06,0x100101121000,[.raw 2 0x37dd77f 27 0x12f02102c332b032a13261e211e1a02de1401a00e01be0d06eb13]⟩,⟨2,0x12aefa8c4cdd4c550b8588,0x1000110111200,[.raw 2 0x1fd757f 29 0x4b2f4b2d022c032b0a1f0a1928180a100a0e0a0d320c7d170131020904]⟩,⟨2,0xae34dc6fc9fa6848df0e72,0x1010010200110,[.raw 2 0x1df7fd7 25 0x133013201300605340a2f0528021c021b021a04120a091411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t215.length) := [(0x3394a57b1692022c42d28a,3,38),(0x77536403ac983f0509ae0,13,13),(0xf68ad3841303e20bba4ba8,13,14),(0x1cec0670b8790c7a662a3c,13,21),(0x4674e71524819cb4ffeffc,13,22),(0x3477ab8746f9759e28e028,13,23),(0xeb3f7354b58b40a3188b8,13,25),(0x18d3dff165e4bf696abf22,13,38),(0xb81dbbef3647560f6e776,13,43),(0x9d319879c73ec035cb910c,14,25),(0x5a116b6e01e084127142fc,15,24),(0xa698cf9a9f335426e08b6,15,43),(0x113b6bb52fbee515824bf4,16,16),(0x14e83456098ccd84681b6c,16,43),(0x11e2ea0b612561b130509c,16,44),(0x210548908613758ca1021d4,17,47),(0x8eb3d4a65b1ef9cfb7ca0e,17,50),(0x3a2dd3111b1d1a0f84ab68,18,18),(0x4019b66fb40743afb6ec6,18,44),(0x123d5255d3e2e664488fd22,18,47),(0xe4aed7fb95a48a67c0ccfc,20,20),(0x105aa9763cb6e1080a9a12,20,44),(0x6128c8cdcde349d273aaf8,20,45),(0x2644a5256517eba4a4e948,21,52),(0xe652b50e1eb1dbd3a04c0,22,22),(0xbb8ae07fb5516977ae403c,22,24),(0xa0ce4831ed39ff72b7980,22,43),(0xa0f25455d925a3e7039496,22,48),(0x686f2f80f6070e2b12e0c6,22,50),(0xb703240f1d207c27657574,23,29),(0x1b10d0b22f36faf93d2d78,24,38),(0x391ad908e8de6efb4f0ee,24,43),(0x531077cbfb7802ebee84ce,24,45),(0x27248bb2ed10acde772c7e2,24,51),(0x14ffbe4ad7212ded6e76a8,25,25),(0x13dafd036beabf3787d6ec,27,29),(0x721a5ef1cc5f3ef901613e,27,48),(0x19329a364d65e061f3b584c,27,49),(0x10baffc8a27765249134ed6,28,47),(0x582b610769735795c8df88,29,29),(0x29260174b3a3d2e9a02638,29,31),(0x49d804bcdc8bf6a42e1f44,29,32),(0x2a6f283d685e4f3350dbd6,29,38),(0xa49ac3bc1719a0e3904e2,29,42),(0x746cef3db5e251385c38e,29,43),(0x1323763e0ed01d8bd1212ca,30,52),(0x391d60aac790b648095840,31,31),(0x14e23ad116aea326d255c1c,31,48),(0xb00ac0fceb0114135938aa,31,49),(0x664d5d67aeff92dda2cfd2,31,52),(0x1366a83c2fcfd0bce9dc1b6,32,52),(0x2f730176d19ccc696f3268,33,47),(0x519244631888396ddd0d6,34,43),(0x1579d39ae410aa044fb096,37,44),(0x2363a0f0b83afcb8281ad,38,38),(0x1827c22733d146cb139a9,38,43),(0x661311a7d7d1eb57c270b,38,44),(0x67ba4c5a057bcc57d5076,38,48),(0x2a305b7abf36553e660517,38,52),(0x205d5fccba477443bfbaa4,40,41),(0x18e4918f8f4d50874ea4,41,44),(0x1d587e45c0f73ac50d5a6,41,48),(0x1f7abd2bc0831b7b49f8c9,42,47),(0x1b7bd64b640e8b20c8427d,42,48),(0x8a2feb362bc48c868480d5,43,46),(0x1ef11a547faaf015397a7f,43,50),(0x68aff58e3cf2aee99146f,43,52),(0x9cfaf21a4e02c610ae9ef0,44,46),(0x40074020e2e28c63fd56e9,44,50),(0xf1a65a31af5ebd1dfb588,44,51)]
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
theorem conclusion : AffineWireTree.Solves t215 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N215

namespace W113Vega13.C12.N220
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t220.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x196c43966a980b8178002,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x1f09f11124dc6806656ae,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x4abb0d2d5132f8ecf290,0x1101101012001,[.raw 2 0x175ddfd 6 0x13502013002]⟩,⟨2,0xe9b032cb9f65afb42ce,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907012e02]⟩,⟨2,0x1064c64e640db3805a3a0,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x33474f6842cc0977b90c,0x1110110201100,[.raw 2 0x15d7f5f 15 0x1330131012d061932012c01291907]⟩,⟨2,0x104cd93c3ec6ce6eccdbc,0x101101210001,[.raw 2 0x375ddfd 17 0x192f012b012a320919090130012e012d06]⟩,⟨2,0x6e91b0c6c79a99ece92e,0x1010010201110,[.raw 2 0x1df7f57 17 0x130012e012d06192f012b012a32091909]⟩,⟨2,0xd7e1cb372e8b40910a8,0x110110001210,[.raw 2 0x35d7f77 19 0x136021932192e192d012c012b012a0126190f]⟩,⟨2,0x1f1f224bc533fe3479216,0x100101211000,[.raw 2 0x37ddd7f 19 0x12f02032c032b022a02290226192532167d0f]⟩,⟨2,0x27a4cdc9bb26300fc171c,0x110001000211,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x3007fd707f4ffedb9002,0x1110001000211,[.raw 2 0x15fdff5 42 0x131012e012d06193601fa3302ac32048d3002932f0a2c102b062632223c1d281c028e1b03ea1809c91b]⟩,⟨2,0x62ee35496fabeb3b0fa2,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813013102]⟩,⟨2,0x7802ba2a02923521e41c,0x1011010200111,[.raw 2 0x1d77fd5 19 0x32c032b022a02290226192532167d0f012f02]⟩,⟨2,0x2ea60612884067ab1270,0x1010010200111,[.raw 2 0x1df7fd5 17 0x1930192e192d012b012a190b012f020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t220.length) := [(0x737eca63cc7d35f32c4,9,23),(0xda10a5a567ccaa87f09a,12,43),(0xcd21f2d88824974de3c0,13,13),(0x41dcec5841d7009e7f8e4,13,14),(0x1616448e4044dbf78e6,13,43),(0x5701d2e725b9fe438c846,13,50),(0x4f21c559817c78005c35e,13,54),(0x29a1398ac08bf136582c,14,29),(0x1096f1c5556f6ed7f9e9b2,14,47),(0x271890e4bb2cd98a8e5c,15,43),(0x6ede58209ad9abb81024,16,24),(0x55db075358208f5bbd8,16,34),(0x5788a9974561009a69c,16,43),(0x496430f0a6e2eeb76aa14,16,54),(0x113a6bc6536e83d3a0e6,18,43),(0x25a9cb860bf31095fb23c,18,47),(0x10a08696452e5d8384b12,18,54),(0x996fa725b168f80286ac,20,24),(0xfb54b0b6635e115e65c,20,44),(0x95fac650f15f249682150,20,45),(0x60c039d2abeca741b6f4,22,22),(0x2a9f1407979715dce730,22,34),(0x5241a3be57e12b2684b68,22,54),(0x10002948cdc7a83edf8b0,23,29),(0xae8d8f2aebff57a8aa028,23,34),(0x4316844313e0be336d6d0,23,49),(0x34ee4f3cd5c6290d6384,24,32),(0x2c6289ca6649b7828d5a,24,38),(0x31c560929d8208870c,24,44),(0x579ab3b0cdced6a42f85a,24,46),(0x59e24e4ca4ae12b3b0b36,24,48),(0x113f11ae9b250940dd3c8,25,46),(0x37650850d44030007028,25,50),(0x8b082f8c04ef8d0e1f02,25,51),(0x156086e54c286bffcc026,26,50),(0x195723f2d5b54cbc80370,27,47),(0x27dd31afbf996548ef938,27,50),(0x26fb755e3bd42fd2f048,28,43),(0x2ac2849e27f1359fc05d2,28,45),(0x77ae84c72b3de9a46a68,28,50),(0xf8d4a5df6263a74739fa,28,53),(0x1cae3364f739cab8ed0dc,29,29),(0xbd901f8836a8bd083698,29,31),(0x260657ef9d9fe9c94628,29,38),(0x3d13eca917e9930bf466,29,44),(0x8041d8d8a730df30a7822,29,45),(0x33f8c2fe32c4561ee102e,29,50),(0x37f9cf33b4756d2fdc0a,29,53),(0x6c0ca80769ede1bc9502e,31,49),(0x6f4ae6f85e11db11900e2,32,54),(0x1bfc1cfbdb569592bf8da,33,54),(0x151c6120dc9da151ef31a,34,44),(0xa247b553d69d8b112dce,35,43),(0x5620dc059239675c73a4,36,38),(0xfdab5a232445fbc0df,37,42),(0x318a9c50534d89d05372,37,44),(0x3d77a9882b6a52b2918,38,38),(0x48ad58017c670bf59cc,38,43),(0x63d1455b9ab50482446,38,44),(0x1263dbec05f474f99b9f,38,47),(0x30fa2f34b8f54665cddf,38,53),(0x1b2aa488077e1ba30eb3,41,50),(0x2dc440204ee20219c028,41,54),(0x1728b3c4c5985e663ce8,42,45),(0x473a70822cafb73420d0,42,47),(0x9f7414965c487abe9915,42,49),(0x86e5ab1cbe5e38fe43f2,43,46),(0x363852990ceb618cb41f,43,47),(0x60621cc9418910651fb6,43,49),(0x6a7cb42c591f1c81a0cc,43,52),(0x16e073595d303fc3a8c,44,44),(0x19e25f9961a9dcfcee37,44,45),(0xfaf08060df829d4ee27a,44,46),(0xfcae2f5efff98983c0e,45,54),(0x34fa6af29e3c60dd17ebc,46,46),(0x231738720141906f7a1f6c,47,47),(0x576c5afd91647e04c3269,51,51)]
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
theorem conclusion : AffineWireTree.Solves t220 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N220

namespace W113Vega13.C12.N221
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t221
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t221.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x426b2,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x2072b,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x1f7ba,0x1101101012001,[.raw 2 0x175ddfd 6 0x13502013002]⟩,⟨2,17801,0x101101210001,[.raw 2 0x375ddfd 17 0x192f012b012a3209190901360134013006]⟩,⟨2,15101,0x2110110001110,[.raw 2 0x35d7f57 6 0x13402013602]⟩,⟨2,0x329da,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813013102]⟩,⟨2,97196,0x100101211000,[.raw 2 0x37ddd7f 19 0x12f02032c032b022a02290226192532167d0f]⟩,⟨2,0x1a0bd,0x1011010200111,[.raw 2 0x1d77fd5 19 0x32c032b022a02290226192532167d0f012f02]⟩,⟨2,21985,0x110001000211,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t221.length) := [(7322,0,0),(15922,0,1),(17315,0,2),(17096,0,3),(17388,0,4),(17334,0,5),(15898,0,6),(16227,0,7),(17650,0,8),(16168,0,9),(15857,0,10),(16787,0,11),(17242,0,12),(8061,1,1),(16495,1,2),(18420,1,3),(15916,1,4),(17719,1,5),(15277,1,6),(16947,1,7),(17832,1,8),(16250,1,9),(17267,1,10),(15779,1,11),(17542,1,12),(8099,2,2),(16773,2,3),(16397,2,4),(16437,2,5),(16789,2,6),(17006,2,7),(16319,2,8),(16760,2,9),(17078,2,10),(16510,2,11),(16477,2,12),(7660,3,3),(16032,3,4),(16165,3,5),(17065,3,6),(14725,3,7),(16532,3,8),(16885,3,9),(16051,3,10),(16747,3,11),(16502,3,12),(0x1a842e,3,24),(0x68ad2,3,53),(8504,4,4),(16114,4,5),(17568,4,6),(16907,4,7),(15928,4,8),(17226,4,9),(17179,4,10),(16751,4,11),(16148,4,12),(8245,5,5),(16653,5,6),(15511,5,7),(16429,5,8),(16853,5,9),(16596,5,10),(16424,5,11),(16766,5,12),(8169,6,6),(18265,6,7),(16663,6,8),(15956,6,9),(16214,6,10),(16918,6,11),(16186,6,12),(8497,7,7),(15935,7,8),(16809,7,9),(15628,7,10),(17970,7,11),(15281,7,12),(0x246c61,7,49),(0x1b0068,7,51),(7902,8,8),(16995,8,9),(16995,8,10),(16319,8,11),(16920,8,12),(7995,9,9),(16043,9,10),(16501,9,11),(16600,9,12),(0x1649dd,9,13),(0x478c3c,9,36),(28120,9,43),(85192,9,44),(0x3055a2,9,45),(94412,9,47),(0x31a736,9,54),(7660,10,10),(16882,10,11),(16641,10,12),(27665,10,43),(8362,11,11),(16039,11,12),(0x21380a,11,47),(8437,12,12),(12243,13,34),(0x1e5bb,13,51),(0x672a4,13,53),(0x9da7b,14,46),(5775,14,48),(13894,20,44),(2870,20,50),(4686,22,44),(0x1b118,22,52),(0x8b443,23,34),(0x2fe84,23,51),(0x3ec28,24,29),(16527,24,38),(33543,24,46),(0x4acf5,24,47),(42658,24,49),(56381,24,50),(0x51533,24,53),(0xb1f72,24,54),(0x30fb9,25,50),(7339,25,51),(0x2f755,27,47),(0x541b6,27,50),(75491,29,29),(3992,29,38),(0x1c048,29,45),(60702,29,49),(17893,29,50),(0x45889,29,53),(0x9bf73,31,49),(84084,31,53),(0x1893e,34,43),(0xbb3b4,34,48),(0x13e5bf,34,52),(0x2d9203,36,49),(0xe88f6,36,53),(6389,37,44),(0x3bf28,37,47),(0xc9589,37,50),(1674,38,43),(13858,42,48),(320,43,43),(0x190c8,43,45),(0x28e37,43,46),(69274,43,48),(39339,43,49),(86691,43,53),(42718,43,54),(5461,44,46),(53134,44,51),(17686,44,53),(38664,44,54),(0x30fde,45,45),(0xd84de,45,52),(41268,45,53),(0x12d336,46,50),(0x136a27,47,47),(0x181ee3,47,49),(0x13f908,47,53),(0xdf2d4,48,53),(0x23a63,50,51),(62184,50,52),(0x87fc6,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(13028,![3,0,-1,0,-3,3,-1,2,0,-1,-4,3,0]),(773,![12,23,-4,15,-12,15,-27,-40,13,-2,5,-23,24]),(97810,![1,-2,0,-1,-1,0,1,-1,4,0,1,-1,-3]),(775,![6,-18,1,-15,-12,2,10,-9,40,-4,10,-12,-26]),(1382,![36,-7,-19,14,-23,-1,10,20,-18,19,40,-13,2]),(443,![14,40,2,-39,-18,-20,32,-32,-17,19,-6,14,-10])]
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
theorem conclusion : AffineWireTree.Solves t221 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N221

namespace W113Vega13.C12.N223
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t223.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x17a192c8c858c151f73b2,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0xca114dbd692cec05a80c,0x100101211000,[.raw 2 0x37ddd7f 24 0x12f021935192e042c062b062a0429052664160a14029313]⟩,⟨2,0x23aad3edfb60d758b06a,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x456a8067c85613504140,0x1101101010021,[.raw 2 0x175ddfd 23 0x19344b2e012c012a3224141d0a180a170a126413013002]⟩,⟨2,0x4878779aa41d4817373e,0x1101101011021,[.raw 2 0x175dd7d 29 0x1963405334b325a2e032c0421021f1e1d20170414201201a517013502]⟩,⟨2,0xc6e9298c4a9cf997f6ac,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0xbdea5efc4fed072f4f70,0x1001100111200,[.raw 2 0x1f5f57f 19 0x1360209041435142f012b081f021e120e2d0d]⟩,⟨2,0x84e2d7a64d4c608e8e94,0x1100101010021,[.raw 2 0x17dddfd 10 0x12e0224040130020904]⟩,⟨2,0x12b50cedcbe258ebb20fc,0x1110010200110,[.raw 2 0x15f7fd7 14 0x13501330131012e012d0a012802]⟩,⟨2,0xf08f2122942ce210eeee,0x101101210001,[.raw 2 0x375ddfd 17 0x192f012b012a320919090130012e012d06]⟩,⟨2,0xe5d96c3f6be2843a082,0x101101211001,[.raw 2 0x375dd7d 34 0x1c83301c8324b2f082c052b032a1e1f141e501c321b6412048d170135012e012d06]⟩,⟨2,0x3962f790761fe613420a,0x1110110001120,[.raw 2 0x15d7f5f 11 0x134021932012c01291907]⟩,⟨2,0x7ca8b560d75f29dab60a,0x110121100,[.raw 2 0x3fd775f 19 0x1435142f012b081f021e12182d0d012e020a04]⟩,⟨2,0x57356d63dc7803b1e1fc,0x1000100121100,[.raw 2 0x1fdf75f 36 0x1360202de3302de32193105a33002c52f0c2c142b0726501d321c02ca1b04ce0d0bdc19]⟩,⟨2,0x1428e9662874e6eea8b16,0x1000100111200,[.raw 2 0x1fdf57f 34 0x136020196330196327d3101af30192f042c042b03260a1c01821b780e1e0d03f419]⟩,⟨2,0x491b0ff0e3a12eb140be,0x110011000211,[.raw 2 0x35f5ff5 19 0x1435142f012b081f021e120e2d0d0136020904]⟩,⟨2,0x49f577bcdb41c536af46,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x9c7f5e55fcb8ad060fe4,0x100101121000,[.raw 2 0x37dd77f 27 0x12f02102c332b032913261e211e1a02de1401be0e01a00d06eb13]⟩,⟨2,0xa90c1493e8df8c5c2972,0x1011010200111,[.raw 2 0x1d77fd5 24 0x1935192e042c062b062a0429052664160a14029313012f02]⟩,⟨2,0x1913d792b3247fd6ece22,0x110001000211,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x1d6108afb2f8d575d3e,0x1010010200111,[.raw 2 0x1df7fd5 29 0x64356431642e01c82d092b042a281928160a15321002c515012f020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t223.length) := [(0x21aee5347ef0b902bbf2,3,41),(0x733f3eb0e4b44929ebc0,13,22),(0x12516128f03e7be4aa60,13,23),(0x2900d6e4e2f06faa4844,13,43),(0x3c49f84c06e5c0672ecfa,13,46),(0x8c9e9b8453a7671d1ba6,13,51),(0x247506f17075f1ea04a2,13,52),(0xaf9c244d5e3eec3b6f04,14,23),(0xa7eab74b1dbe084b6a2,15,43),(0x34fcfc7e482fa0eb180,15,52),(0x2825e1fd1d709fb564fe,16,43),(0x104100dde9289863632c6,16,51),(0x584cef85ff2ab37d5f422,16,52),(0x4df17e44770937d2b5ba8,17,47),(0x3dbd45c9baec658e3e50,18,43),(0x7b02dee0722f7623d64,18,44),(0x101bf56a1edddb10e83d2,18,47),(0xe2e32804449ec9b65432,18,51),(0x29b94488064d28a245038,20,24),(0x4bc2c4472a66abdf456,20,38),(0x54a4cb439cf8ed8b7dc0,20,50),(0x19dc1d5b3a821e36ca70e,20,53),(0x11428255efbfb22e85ac8,22,22),(0x53bd288a7a6cf374c48,22,43),(0x212a15d1feeac6ec4c0c0,22,52),(0xbbe41f3a235c29d7186,23,43),(0xa3c7989aa836445ea7c4,23,53),(0x8ca9801e03af68db8798,24,29),(0x1a1587cf800a9fe9204c,24,38),(0x2f728c8d4e8a637039e78,24,45),(0x30098484b9fbea9b8752c,24,54),(0xb39acbb6b2fbee73337c,25,51),(0xe170bf2e627f972cbb8,26,43),(0x8cb152169d0c226d9e7c,27,29),(0x21b6f1c90bbc2c33577b4,27,36),(0x7749327f0da527b83e0,27,42),(0x57f30faf7f2d2bcc28970,27,47),(0x2c0f2edf78102f7f6f024,27,49),(0x1ed4de05fd53b1aa62dc,28,52),(0x13e23663037a29062df14,29,29),(0x78f2e8c90f20601cd434,29,31),(0x14febf08bab6ba16a414,29,38),(0x681d97b786264da185c,29,44),(0x8afab9a4919695f27e178,29,45),(0x26fa8e4176447e80df5c,29,54),(0x91d70eca5984eaf88738,31,31),(0x234f89bf8e16eaaf636a,31,37),(0x13489755ef6f0285916e,31,42),(0x23c75a6e921e92aaf0ed2,31,49),(0x19cd6ab1d1ac8cd385da,32,43),(0x5df1ebc7255e4f3115d4a,32,52),(0xe7f51dd8b0cded115f6,33,43),(0xa00355dee343a5422e4a,34,44),(0x45899d6eff30eda539ff,37,44),(0x17e13a6b0f7eb72f3fd,38,43),(0x2d61bb697195586038d6,38,47),(0x17b84d25918877c38f1f,41,50),(0x4089643e56815e0e7c4b,42,47),(0x44557dba1826d5379a6b,42,49),(0x57a4fcf415772597bd8d,42,50),(0x610cd500ce33f037ee53,42,53),(0x66ab9d01327a0deb9023,43,47),(0x342ca52eb99c530527c8,43,54),(0xe8b79cb76ca89e05baa1,44,46),(0x2219583889048d13407,44,49),(0x4a68a8cd41bcb2589141,44,54),(0x6f4a256af6302d6c00451,45,53),(0x286bcbec9d4a6ce9c965f,46,46),(0x571fbdaf5b311a71ed8cc,46,51),(0xa1c1cb484fa5be6d0b093,47,47),(0x5b0d4753fe5c782aba56c,48,52)]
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
theorem conclusion : AffineWireTree.Solves t223 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N223

namespace W113Vega13.C12.N224
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t224.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x8735c2eb35ebc7e6f74,0x1010210101100,[.raw 2 0x1df775f 23 0x12d026436192f192e042c012b64241e1d1e181e127d13]⟩,⟨2,0x490fafb31ffde774534,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x12d024b3619331932192f042c022b012664230a1c1e137d15]⟩,⟨2,0x23968f04236ea6852e8,0x1010110101200,[.raw 2 0x1dd777f 30 0x12d0208b336332c312b281e281c281b281a141203ea11140e3c0d09fb17]⟩,⟨2,0x7ba9566f045f2130b28,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x16faa0bbe9cc63775b64,0x101201010011,[.raw 2 0x377ddf5 23 0x6436192f192e042c012b64241e1d1e181e127d13012d02]⟩,⟨2,0x2a5e63236d3655bf9c,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x66e17b9af3908eee234,0x111012000011,[.raw 2 0x3577ff5 17 0x136021932192e192d012c01263224190d]⟩,⟨2,0x7b7c95ac67be5e5ea6a,0x111011000021,[.raw 2 0x3575ffd 29 0x1360201af2f01af2e01af2d072c082b0a210a1950140a110a1001c815]⟩,⟨2,0xd679a3c36ba21681d5e,0x1110010200110,[.raw 2 0x15f7fd7 14 0x13501330131012e012d0a012802]⟩,⟨2,0x71802f9638f374a48fa,0x1100101010021,[.raw 2 0x17dddfd 10 0x12e0224040130020904]⟩,⟨2,0x87c10dd08d41562b13c,0x101101210001,[.raw 2 0x375ddfd 37 0x643632324b3101962f012c062b072a19256422281d46181e120a1101fa1b0130012e012d06]⟩,⟨2,0x5d11b316510334d41dc,0x1110110001120,[.raw 2 0x15d7f5f 11 0x134021932012c01291907]⟩,⟨2,0x1f7d2918ad6578d9166,0x1110110000112,[.raw 2 0x15d7fd7 11 0x1934012b012a1907013202]⟩,⟨2,0x3479fb23918ccaafbd0,0x1110110001210,[.raw 2 0x15d7f77 15 0x134021932012c012b012a0126190b]⟩,⟨2,0x33940765fad81659448,0x1010010201110,[.raw 2 0x1df7f57 37 0x130012e012d06643632324b3101962f012c062b072a19256422281d46181e120a1101fa1b]⟩,⟨2,0x4d62df0f4d22dbb5128,0x1000102111100,[.raw 2 0x1fdf55f 17 0x1932192e192d012c01263224190d013602]⟩,⟨2,0xcb7fe5077a04fc96a38,0x1000120111100,[.raw 2 0x1fdf55f 28 0x643401c82f01c82d072c082b281950181e171e0f280e02f715013602]⟩,⟨2,0xb5355af8b39d7ba6f12,0x110121100,[.raw 2 0x3fd775f 19 0x1435142f012b081f021e12182d0d012e020a04]⟩,⟨2,0x533be5db765678fff4c,0x100101211000,[.raw 2 0x37ddd7f 24 0x12f021935192e042c062b062a0429052664160a14029313]⟩,⟨2,0x293d82fcb12ba8f43d8,0x100101210001,[.raw 2 0x37dddfd 17 0x192f012b012a19070130012e012d020908]⟩,⟨2,0x52855b7efb7ef01916e,0x1010010200110,[.raw 2 0x1df7fd7 34 0x135012e012d0601c83301c8324b2f082c052b032a1e1f141e501c321b6412048d17]⟩,⟨2,0x4067b69fc17f29022c0,0x100101121000,[.raw 2 0x37dd77f 27 0x12f02102c332b032913261e211e1a02de1401be0e01a00d06eb13]⟩,⟨2,0x61b9e985fa0a4c8777c,0x102111100,[.raw 2 0x3fdf55f 17 0x1932012c0126322419090136012e012d06]⟩,⟨2,0x4157be6dd96cb492ac6,0x1000100111120,[.raw 2 0x1fdf55f 29 0x1af2f01af2e01af2d072c082b0a210a1950140a110a1001c815013602]⟩,⟨2,0x1b59654becaf2ac514b2,0x110001000211,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x2e3edb08f3b7d849ca8,0x210001000111,[.raw 2 0x3dfdfd5 6 0x13102013302]⟩,⟨2,0xcbca73787b3c16b05ea,0x1011010200111,[.raw 2 0x1d77fd5 24 0x1935192e042c062b062a0429052664160a14029313012f02]⟩,⟨2,0x5111736f3be97dbae2c,0x101211001,[.raw 2 0x3fddd7d 19 0x1320224041936192e192d012c01263222190d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t224.length) := [(0x1bc45809cf562d07d82c,13,22),(0x32ed1d8ff2b36fe683bc,13,46),(0x105b3e8ccc8301e6618,14,25),(0x24b1e4fc62d3387e4d4,15,43),(0x15a5d3d92309852a062e,15,47),(0x12a052910421f40ab12a,15,52),(0x11ace60f29ac8a72b2bc,16,16),(0x26d68581dca2884924e,16,43),(0x30db581565a23ac9760,16,44),(0xbcaeccf7e21af36e444,16,48),(0x1d8ae588e80a502989b2,16,52),(0x396ad96a7b503da798a,17,44),(0xe7fb5b03b5abdbff602,17,47),(0x284768edb850ec10c0f0,18,18),(0x3ace1431d9087fba748,18,43),(0x5df3dc85ffa1bd0da86,18,44),(0x363ec646cddc4b9850ae,18,47),(0x1609a00a3f499dddf6,19,44),(0x56ed6e22dab8657c1b4,19,46),(0x20fb46ad97f3b6eeb1d0,20,24),(0x1925078b5c2b0434dbc,20,44),(0x60aa2adf2d02c9f7568,22,22),(0x18d319f1b3a6368573c,22,25),(0x13c3ef1b8345199069c4,22,48),(0x166dcda159395b2694,23,43),(0x758e7f8a7572ab2c5a0,24,24),(0x8ced1dda4c399b045e,24,41),(0x1dac01dbe99a180b84,24,45),(0x119b68cf1a4b849038e,25,43),(0xdbbe31768f9ce77fc00,25,46),(0xa3a24b51a615797af4,26,43),(0xe6c5ac46a8fed198bfc,27,29),(0x1aaa169c4554ce867740,27,50),(0x98eb9ca0938c1527b68,28,31),(0x2233e9374ba1565cf044,28,47),(0xa80289aaf241c581870,29,29),(0xce99f92cfee8e1e3e6,29,38),(0x5e6e7c295295b419d6,29,44),(0xc0202fd5fed05090032,29,49),(0x12346b55e3950d796fc,30,52),(0x550d53ff7139d41dcdee,31,49),(0x6d4ab8e71e37375881a,31,54),(0x3e0168a201a83abbb42,32,43),(0x1abc08ab2c9f61ff522,32,44),(0x349fcf2850d62dd4c98c,32,52),(0x1ce5728107014c40da4,34,38),(0x388ffcb20442c103082,34,44),(0x2f4a15d5bc0be4edbf,37,42),(0xb2b23f98f4e6cce2c,38,43),(0xe867c6ade4d76967eb3,38,45),(0x102fea16f246539fea2b,38,47),(0x298afec1f0b3ed04e,41,46),(0x4aefc452c9b46821a5b,41,49),(0x1f6bb23fb109e00d9b,42,44),(0x18a907cb273579617c3,42,45),(0x76d6e1ad677dbf48095,42,47),(0x388d7021be7c1e1a409,42,49),(0x2b48b46c1758cb178de,42,50),(0x2b94382dccc0dc1b32f,42,53),(0xbf8d1d8ff624f4f023,43,45),(0x18070836d049f746d6,43,47),(0x67cf70268d5fd4a1ce,44,45),(0x1b2bdf8ec7030ff80c3,44,46),(0x38db134c33c3495b19,44,49)]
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
theorem conclusion : AffineWireTree.Solves t224 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N224

namespace W113Vega13.C12.N226
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t226.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x88ab7e36f5cb45d6c05,0x1001102111000,[.raw 2 0x1f5f57f 14 0x135012e012d0203080131020704]⟩,⟨2,0xb65ad340daca7ec0b1d,0x1001102110000,[.raw 2 0x1f5f5ff 31 0x135012e012d06053205313730372f022b1a1f021a020f2c0e020d6e037817]⟩,⟨2,0x22bde1fbe4dd5c099a8e,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0x560ae7914a53f3c26d5,0x1102110000,[.raw 2 0x3f5f5ff 27 0x1350205311930192f372e372d012b0c1f0219020f160e46033c17]⟩,⟨2,0xf797c537c3d61005fb9,0x1102111000,[.raw 2 0x3f5f57f 34 0x13502030419313230642f4b2e7d2d012c042b64240a1f0a190a10640e0a0d01c81b]⟩,⟨2,0x288582eb96ed084c858,0x1101210000,[.raw 2 0x3f5ddff 25 0x135026e32052b0220041e021a041604125e10300e020d7d15]⟩,⟨2,0xbc822fc32bb30cf53bc,0x1101101010021,[.raw 2 0x175ddfd 19 0xa2e0a24011d011b0118011401120a0f013002]⟩,⟨2,0x18d887e62e742130a1f6,0x1101101210001,[.raw 2 0x175ddfd 22 0x1935192e052b062a042628133c120a0f029311013002]⟩,⟨2,0xa50ee222648ca06c986,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x1053c2a76c14e7923084,0x1010110201100,[.raw 2 0x1dd7f5f 13 0x12d021932012c0129320b1909]⟩,⟨2,0x70f357e0d20bfa9680,0x1001101210001,[.raw 2 0x1f5ddfd 32 0x7d354b3401c82e02ac2d042c052b042a281d28170a15321202c5170130020b04]⟩,⟨2,0x60dbde0958968540644,0x1101210001,[.raw 2 0x3f5ddfd 19 0x1935012b012a192832090130012e012d020b08]⟩,⟨2,0x1e3d48b9320b3bb138ea,0x1110012000111,[.raw 2 0x15f7fd5 34 0x19313230642f4b2e7d2d012c042b64240a1f0a190a10640e0a0d01c81b0135020304]⟩,⟨2,0x7d512f5ee7966a99e22,0x1110012001111,[.raw 2 0x15f7f55 27 0x5311930192f372e372d012b0c1f0219020f160e46033c17013502]⟩,⟨2,0x2957d0219b802784cb4a,0x1000110111200,[.raw 2 0x1fd757f 29 0x4b2f192e642d022c032b0a1f0a1928180a100a0e0a0d7d170131020904]⟩,⟨2,0x7591724c52c421da1f8,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x11583adc91f9c5c0fc98,0x1110010201111,[.raw 2 0x15f7f55 25 0x6e32052b0220041e021a041604125e10300e020d7d15013502]⟩,⟨2,0x583f5ef6677d38dd98c,0x1110010200111,[.raw 2 0x15f7fd5 33 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea1170135020304]⟩,⟨2,0x263dfaab388497f10e6,0x110012001111,[.raw 2 0x35f7f55 31 0x53205313730372f022b1a1f021a020f2c0e020d6e0378170135012e012d06]⟩,⟨2,0xe0d4cdc7823cf3c8c0,0x1010010201110,[.raw 2 0x1df7f57 40 0x130012e012d06643501af3401af3301af2f062c0c2b0d2a0a1d3c1c3c1b32120a1101c80b04d81b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t226.length) := [(0x56b3baa78d09ae63b5a8,3,13),(0x30306adfaa648d98ec06,3,38),(0x16f2bbb6dc25a0207a4c,9,25),(0x29c6bd0830e1dd89c880,11,16),(0x449404e0d61e9c701864,13,14),(0x54d97463619845c21a88,13,24),(0x6c93c4c982240a66f00,13,43),(0x1017b1f33babb2a7c70c,14,25),(0x766d37ff9d347e6d4aa,14,46),(0x35a4bc87bd3dcf53ece,14,51),(0xd7685cda6fe8deb53c,15,43),(0x1aeabca479ff8a4348b4,15,49),(0x16fb49492f68414f301c,16,16),(0x878bf2bbfab82bb4c1c,16,31),(0x74a70ecaa4062b2df8a,16,43),(0x396a645667b10805fc1a,16,51),(0x11855d91b418dff62c00,17,47),(0x6c30ef026cc698867c2,18,43),(0x7effea4cd9d6e0c2406a,18,47),(0x17984183848971a27d6e,18,48),(0x35c5b0e0598df7f5efae,18,51),(0x9509e2eca3a04fbce56,18,52),(0x215aa5483c3e873e9ea8,20,20),(0xd1410e64f73aed1728c,20,50),(0x3002b8c247deed3f843e,21,51),(0x140fe07eec9ae4ce121c,22,22),(0x1b5549774644f8fc2ec,22,23),(0x21b1381a9fd358cced4,22,25),(0x352317ce91f659303fde,22,46),(0x28224193e6445334376,24,38),(0x234300f676ac502097e,24,43),(0x4b7768307d6918cdc6c,24,44),(0x95e8274774c5ca68b22,24,48),(0x2e55f5f2239a53cb3bda,24,52),(0x174734c430272c25e312,25,46),(0x1a1344686af85eb8f510,25,51),(0x299142ec5faa19f728e6,27,47),(0xe87223450f8702e03380,27,49),(0x6c561c4c29750b2afb0,28,29),(0x693f510f0663c2a9ff8,29,29),(0x1da1a0a4abaa9aede53c,29,31),(0x1e95d6aec0644709e9bc,29,32),(0x609c569b931c9c95feda,29,47),(0x381c63f5ed6b15eca330,29,48),(0x1e9bbec71277e9157710,29,49),(0x1c41405673c9fc42ae4,29,53),(0x9ea0dea21e1b8fc8e90,31,31),(0x37b5682de847a01e9de6,31,48),(0x87602656413783517bfa,32,51),(0x3656cca27560e927c0c,33,43),(0x94b1a5ef3b6d6077738,34,44),(0x1c2a410aaf13b1384ae,36,43),(0x2766f1ac9b396bf1b4,38,43),(0x5896bc4d053418c2a5,38,44),(0xd240e24d8f669254963,38,45),(0xc5553a5ef113c24fcc4,38,49),(0x230c6f69e07261e25c,41,43),(0x1b8f403b7defc65eba0,42,51),(0x13e53103f8e8fc1058e,42,52),(0x125fa715e0a188e0e992,43,45),(0x16c975d74eb41e95a17f,43,46),(0x3e4b7bfe66f869f63a,44,44),(0x2400e4127c4e3e2fbd94,44,45),(0x1ef31a7dc28603e600a0,44,46),(0xd49fc6ec7fade2d5560,44,47),(0x10b8ab3ed644040eaa3e,44,49),(0x8c2abe5a93aa0855ba7,44,51),(0x2636d0227236a93fdd,44,53),(0x88dda3da11fe5fe9d834,46,46),(0x147bc95e77aa786f6934,47,49),(0x4ddc049ae7b1579d7f10,49,51),(0xf46a5f3e8d66156ef653,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t226 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N226

namespace W113Vega13.C12.N227
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t227
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t227.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x67da82475ac45a28625e,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0xa187e22cf55506e24da,0x100101211000,[.raw 2 0x37ddd7f 19 0x12f02032c032b022a02290226192532167d0f]⟩,⟨2,0x46acb3a214278d7b6c74,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x1af5731abeebd8c10e64,0x101101210001,[.raw 2 0x375ddfd 29 0x32341933322f022b022a32220a1d141b0a120a117d150130012e012d06]⟩,⟨2,0x292085909e750fae7f5e,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a01261925141314120a117d0f013002]⟩,⟨2,0x3bacae50e5371a9a3c88,0x1110010001112,[.raw 2 0x15f7f57 19 0x135020a340a24011d011b0118011401120a0f]⟩,⟨2,0xdb2a82ba53aac5e2cbe,0x1001101210001,[.raw 2 0x1f5ddfd 27 0x4b344b2e642d012c012a3224141d0a180a170a1264150130020b04]⟩,⟨2,0x461f01f97c8ca89e15bc,0x1110010001211,[.raw 2 0x15f7f75 33 0x1350201af34192f322d092c022a192807266424281d0a1b1e180a170a1101e11b]⟩,⟨2,0x21e7aec892f6884cb2b4,0x1100101010021,[.raw 2 0x17dddfd 10 0x12e0224040130020904]⟩,⟨2,0x110800e41142db46a5e6,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907012e02]⟩,⟨2,0xf5f2191236a3fe14612,0x110001000211,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x1a47314bda5421ccc80,0x1110111200,[.raw 2 0x3f5757f 34 0x323332327d304b2f022c042b01260a1d0a1c3c1b6e1832090293190131012e012d06]⟩,⟨2,0x4eca0029dfd3b4d32d86,0x1000110111200,[.raw 2 0x1fd757f 31 0x6435642f642d052c042b042601c824281950180a170a0f02c5170131020904]⟩,⟨2,0x2a77c6ea8b3f214ce106,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813013102]⟩,⟨2,0x152a1bac3a1977247f26,0x1010010201110,[.raw 2 0x1df7f57 29 0x130012e012d0632341933322f022b022a32220a1d141b0a120a117d15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t227.length) := [(0x69450fb5da8fa13cfbfc,3,38),(0x2ac90dfcf5b301d0d77c,9,25),(0x7570e42da9d7e0846098,12,24),(0x64c62acb09638383bed4,12,43),(0x1cfebeb3352f9998f9b4,13,14),(0x1d229f8d9be0fe0271cc,13,23),(0x8987e9f859dfbaa9caa8,13,24),(0x139a078696fc408422b8,13,50),(0xbca8764290fee98df670,14,46),(0x1cf0ed7db937a1ff9de30,14,50),(0x6c83ae985c763b029136,15,47),(0x118b1efc1100fa90dfbc,16,34),(0x6e725799bffd45b62b62,16,49),(0x9c43e66433fa9201c98,17,43),(0x9c496a8e97d8c93cf6ae,17,47),(0x73a58b7a6c4d1eb0f1c,18,43),(0x4c19cad29ba77561966,18,44),(0x11dfa590c920fbc695744,18,47),(0x4308934f58aec2f01a2,18,48),(0xafa4a2a213ba97defc66,18,51),(0x1a84872f6057883a4130,20,20),(0x5c5913540c8ebdd86e34,20,24),(0x846632017931fda6fe2a,20,45),(0x15aa55a68e2754b4768c,22,23),(0x5bda7b260dab6198674a,22,53),(0x4bba8e0a262f1ffdcc4a,23,52),(0x83a8353423336731378,24,38),(0x2cbac4f4bbd8f3a2926,24,43),(0xf26277ff857542d6be6,24,44),(0x753fa21f481e38d8c7e,24,46),(0x5a0cb93788c0b4452ce8,24,50),(0x8fcc8ab8311ba759cbb0,25,46),(0x66ab217c94cc1db28300,25,51),(0xd1b6b8e73b3024eee18,27,29),(0x55431cd671b567c0c866,27,37),(0x7d54774d662e42fdbf52,27,45),(0xcf942e679128eb7953a2,27,47),(0x36bf0adff168572966b6,27,48),(0x1ab36900de30a81566b12,27,49),(0x14603f385f9a57d76a44,28,31),(0x4d4a6a1c14cf56cfd55c,29,29),(0x41c0c2d3aac7fe85a804,29,36),(0x7558948725e6e9055c0,29,38),(0x830f217c12fa27f5ac8,29,43),(0x54e8dfbd34b7bd3e196,29,44),(0x923bcada05bb303f7d5c,29,45),(0xac8489fb8092642ff908,29,47),(0x1aee98cdfb5dc589aaec,30,51),(0x620c6fc7011847fb617e,31,37),(0x229982c95a70dd66d86a,31,48),(0xeeb1c23769e5b704136a,31,49),(0x4e97f1be7412afb85ca,31,53),(0xc023d8e6941206808f4,32,47),(0x3681c93a8decabeb1fa4,32,51),(0x2383693d53027641302,34,42),(0x12524e271e6f175fae00,34,44),(0x1c423541e0d2475c5768,37,44),(0x692295b4c771f1a641,38,38),(0x5511727d98826e5305,38,43),(0xc0c7ae9655ac9eed972,38,45),(0x1bb866604ae60d8e9b70,41,52),(0x47697e5af5205cfaa2c,42,47),(0x7a1cceb475e74b8311d,42,51),(0x1a7b2ade2df8bec250a,42,52),(0x830e7b5063a599ec71,43,43),(0x90c142dff7d75a11c8a,43,46),(0x1d46e712985f8e49b397,43,47),(0x201407a32351de642e0e,43,53),(0xbf9f93c889f35684eb,44,44),(0x30ead70b9bb97f43f6cf,44,45),(0x419eb48781a3bc4a18ae,44,46),(0x1a46f2626545c4a7489a,44,47),(0x15fcbd3bf83060951bfb,44,49),(0x672ac50e9b467866a2,44,51),(0x1331e85065b79acb00ac2,47,47),(0x25b7873d4933e7b056de5,49,51),(0xd8a4c00490a4aba7e063,53,53)]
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
theorem conclusion : AffineWireTree.Solves t227 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N227

namespace W113Vega13.C12.N229
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t229
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t229.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xf6f5812e2804c00f1c,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0xa2f714108cdba08d00,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a01261925141314120a117d0f013002]⟩,⟨2,0x655017e91105063f0c,0x1101101010021,[.raw 2 0x175ddfd 19 0xa2e0a24011d011b0118011401120a0f013002]⟩,⟨2,0xcf522cc61fdbdd3a3c,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x758538b5b42975b770,0x100102111000,[.raw 2 0x37df57f 27 0x12f02019133032c032b032602213c1702153c145a0e1e0d02ac15]⟩,⟨2,0xf0f75d117af5276970,0x1110010001211,[.raw 2 0x15f7f75 28 0x134027d337d327d2f092c042b062a012906264b25321d641801fa17]⟩,⟨2,0x6c97c71a50997664,0x1010010201110,[.raw 2 0x1df7f57 15 0x130020c04192f012b012a32091909]⟩,⟨2,0x784a496bfc8f01823c,0x1000110111200,[.raw 2 0x1fd757f 31 0x6434642f642d052c042b042601c824281950180a170a0f02c5170131020904]⟩,⟨2,0xb490c2bd748d2470bc,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813013102]⟩,⟨2,0x9a7a42887f7fceda4,0x1101110111200,[.raw 2 0x175757f 31 0x192f02260a1d1e1b281a541814120a111410140f0a0d02f20b029d19013302]⟩,⟨2,0xcd7611e62665c680,0x1100101210001,[.raw 2 0x17dddfd 15 0x192f012b012a320c19090130020904]⟩,⟨2,0x69f41e87365fa14610,0x1010012000111,[.raw 2 0x1df7fd5 12 0x133020c020706012f020904]⟩,⟨2,0xfda326d1149570b0,0x1011012000111,[.raw 2 0x1d77fd5 27 0x19133032c032b032602213c1702153c145a0e1e0d02ac15012f02]⟩,⟨2,0x1753d5b7427fa9b000,0x110001000211,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t229.length) := [(0x524c9d6fe87d1f9c3c,3,38),(0x723281fe3bafbcf74,7,38),(0x3b7ce19123f079cfe0,9,23),(0xbb09c29c84d938cd18,9,25),(0x3d3793e57bc1c9040c,9,41),(0x1bdf9adde6ef3f25d58,11,31),(0x9bd956782096b961f8,13,14),(0x9cfeccf507714eb868,13,24),(0x100e5d7041c9405f4e,13,43),(0x38b3a5b68541ba8009c,13,50),(0x2aa445070cef3eb248,14,25),(0x17de915809b7a1febcc,14,46),(0x142511370a2fdfc06,15,43),(0x11f993c28284ea3e94,16,43),(0x1316117da09825b16dc,16,47),(0x1358cd65dd496d9abe0,17,47),(0x119dbe0729621b7d80,18,34),(0x2b91998173e5d69abc,18,43),(0x332c4fe24c85fa65bcc,18,47),(0x172f66fe448d9902848,18,48),(0x47078fda04a58e7ef4,18,52),(0xc0e72a5f2b20b03948,19,34),(0x826a60ac9827b68c30,20,20),(0x1a1e7cc36a6886d9bf8,20,24),(0x17776102655d9c146a8,23,34),(0x94642c154299f7018c,23,50),(0x3b64a2ed21f1719218,24,25),(0x5803e3729eb18c9270,24,29),(0x8bf4a815ff5e2b5790,24,32),(0x38960ecc675557863c,24,38),(0x2ad25cc5d1321ed514,24,43),(0x782c1d0d188811120,24,44),(0x445074734302840751c,24,46),(0x3e828cb1eec6dd8bb4,24,47),(0x1363b9f61d7b4e750e0,24,50),(0x30c51e751d0654a1c60,24,51),(0x59daf9a6c4b3c29280,25,37),(0x15eaa1c4ce48c568414,25,46),(0x2e5db067182f374ca0,27,29),(0x5e5c2e995f3eaa4810,27,37),(0x20cab9f7290aab93898,27,47),(0x340329d9c663b04fdc,27,50),(0x2904214eabcea7aece0,27,51),(0x18a4443ea59f7edeca8,28,47),(0xcdd84ee89248eb4098,29,29),(0xe578ccfad06076ccb0,29,32),(0x9ff7ee72d113ff370,29,38),(0x10722f8abaa88a7660,29,43),(0x1431d6b151ce1c2e180,29,45),(0x1d88a906776bce80064,29,47),(0x7178e71e100984d6f0,29,51),(0x8fe6b9c01d5f0dabe8,31,34),(0x2377ac4fbf3652c6ba4,31,37),(0x23269bf1220d80bee70,31,49),(0xeef4f2b5877f490e60,31,52),(0x2144131a339234cf44,34,42),(0x310602e253523c79b0,34,44),(0x34f08a96ec181fff54,36,43),(0x336acfbd96f8b62348,36,44),(0x1d7959970ebd223749,37,43),(0x10c00a2b3fdf02ee08,37,44),(0x81112c019f8ca7b7a,38,48),(0x20689dbcd601a31e74,42,46),(0x156a2e070e0a0c0efa,42,48),(0x42cb5c89a5710dac4,42,52),(0x464d6eabb8840635f2,43,45),(0x8f1af923122299c820,43,46),(0x1e1bb44f21d3b49970,43,47),(0x63d4d7359a8b2be277,43,52),(0x4f827aeb3d730d08,44,44),(0x2947def8f209689b30,44,45),(0x5abfe6120b2ab3ddf8,44,46),(0x4ff4008236baa03194,44,47),(0xc9e64264b7cf5e5cc0,45,52),(0x39f6817bab61fe864b4,46,46),(0x3f003e816b564a5b436,47,47),(0x7d9c3c9d19d90ff410,51,52),(0xdff56297dea8580884,52,52)]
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
theorem conclusion : AffineWireTree.Solves t229 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N229

namespace W113Vega13.C12.N230
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t230
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t230.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x16266c8876cd6c,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0xdf4378d5f2de8,0x1001102111000,[.raw 2 0x1f5f57f 12 0x134020c0203060131020704]⟩,⟨2,0x2590219cb1b0c,0x1101101010021,[.raw 2 0x175ddfd 19 0xa2e0a24011d011b0118011401120a0f013002]⟩,⟨2,0xa6f75757a9428,0x1101101210001,[.raw 2 0x175ddfd 22 0x1934192e052b062a042628133c120a0f029311013002]⟩,⟨2,0x112e646cbed736,0x1001101210001,[.raw 2 0x1f5ddfd 30 0x4b3401af33032b022a06293c180a170a14501201960c0293150130020b04]⟩,⟨2,0x2833177df6c62,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0xe23c4d17dbf78,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012e02]⟩,⟨2,0x1599e99b41ab2,0x1110012001111,[.raw 2 0x15f7f55 27 0x5331430192f012b0a1f02190210020f160e5a0c46033717013402]⟩,⟨2,0x90c0b07b2fda,0x1010010201110,[.raw 2 0x1df7f57 37 0x130020c04048d3402933202932f1b2b102a062604a62201dc1b3c1301a012089a0b0ac617]⟩,⟨2,0x4084ce31f5b94,0x2101001010011,[.raw 2 0x377ddf5 6 0x12e02012d02]⟩,⟨2,0x16efd7fb1b21e4,0x1110012000111,[.raw 2 0x15f7fd5 34 0x19331930642f322d012c042b32240a1f0a1914105a0e0a0d640c01af1b0134020304]⟩,⟨2,0xd51b695ed390b,0x1000110111200,[.raw 2 0x1fd757f 29 0x4b2f4b2d022c032b0a1f0a1928180a100a0e0a0d320c7d170131020904]⟩,⟨2,0x9de48ae90c011,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t230.length) := [(0x4358c2f40e146c,3,13),(0x488af8eebe9cbc,3,18),(0xb4f55b5ca51100,3,20),(0x6aad5af1ead1c,3,24),(0x29c9392e76cdc0,3,29),(0x11cd076e6963bb,3,37),(0x9e9d04c7f9c1a,3,38),(0xaa01846acc90d,3,43),(0x48f859b9bb5e5f,3,45),(0x3092ed299e792c,7,14),(0x657b34b397dcb8,9,13),(0x7af1636ba02fc2,9,20),(0x1e6fc1d43e0177c,9,37),(0x38a5956d5ae25,9,43),(0xc4d113a4639cc,9,48),(0x6601733d0fec8c,9,50),(0x7dbf3d5a7422d0,11,15),(0xd803201090af4,11,31),(0xd81fa4ca14f584,11,36),(0x41c2ef4ef40dc,11,38),(0x4f8fb2d5eb25f,11,43),(0x10427dab064336,11,44),(0x7c1bd084688c28,11,47),(0x6459bab8b81b0,11,51),(0x27e997a1d1c0d2,12,46),(0x4db7e1dc30c1e,13,43),(0x202c6b31c3f800,14,14),(0x1fa606ef8d890,14,31),(0x524c4f165dcb0,14,43),(0xd203d5011361,16,43),(0x9573795a2e6a,16,44),(0xd01180d806226,16,45),(0x6efe1b71d4886,18,43),(0x18e264c1aca70,18,44),(0x5ecfe1f5a22a64,18,47),(0x1a9e68acf79928,18,48),(0xe9cc275bd70a3,18,50),(0x1c8308a4c5dcac,18,52),(0x3b2f80f4b2531a,20,34),(0x465f637b77afcc,20,45),(0x56f78b5bb1a532,22,46),(0x18497694cf3c96,23,50),(0x20593586683302,24,29),(0x3828dd3f120b56,24,34),(0x43578fca9207e,24,38),(0x61d0b6b3c569d,24,43),(0x1c560c515d852,24,44),(0x46ad21b4eefa10,24,45),(0xbfba8ff3fb05ec,24,46),(0x19979b247540ac,24,47),(0x60693698378cd0,24,48),(0x5bc12482b89746,24,51),(0x2c32f44cd630e,27,29),(0x2f5737e00a462,27,31),(0x6b2fa1a6adbbe,27,37),(0x211ccc0ddd6ccb,27,47),(0x250ba793906fd,27,50),(0x858ee2c1fb5b9,27,51),(0x26ad55233636a1,27,52),(0xea36dd38dbfce,29,29),(0x6c789c644508,29,38),(0x33b0ab9cd55c2,29,43),(0x89f885a472072a,29,47),(0x2f27e5611b4a1b,29,48),(0x32593c02f58b0f,29,49),(0x55ae5bbee52c39,29,51),(0x388efdb68bbe8,29,52),(0x41fcd27c28f4a,31,31),(0x253bc95ce8eaf5,31,49),(0x2ac7f9c5c5d3a,34,46),(0x7aea232bc03218,35,46),(0xf36de584eaffd,43,45),(0x472ac88878e89,43,46),(0xb0bf1c3aa3d95c,46,46)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t230 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N230

namespace W113Vega13.C12
open QuadraticCertificate FlatCases
theorem solve230 : AffineWireTree.Solves t230 goal := N230.conclusion
theorem solve229 : AffineWireTree.Solves t229 goal := N229.conclusion
theorem solve228 : AffineWireTree.Solves t228 goal := AffineWireTree.combine t228 l228 goal solve229 solve230
theorem solve227 : AffineWireTree.Solves t227 goal := N227.conclusion
theorem solve226 : AffineWireTree.Solves t226 goal := N226.conclusion
theorem solve225 : AffineWireTree.Solves t225 goal := AffineWireTree.combine t225 l225 goal solve226 solve227
theorem solve224 : AffineWireTree.Solves t224 goal := N224.conclusion
theorem solve223 : AffineWireTree.Solves t223 goal := N223.conclusion
theorem solve222 : AffineWireTree.Solves t222 goal := AffineWireTree.combine t222 l222 goal solve223 solve224
theorem solve221 : AffineWireTree.Solves t221 goal := N221.conclusion
theorem solve220 : AffineWireTree.Solves t220 goal := N220.conclusion
theorem solve219 : AffineWireTree.Solves t219 goal := AffineWireTree.combine t219 l219 goal solve220 solve221
theorem solve218 : AffineWireTree.Solves t218 goal := AffineWireTree.combine t218 l218 goal solve219 solve222
theorem solve217 : AffineWireTree.Solves t217 goal := AffineWireTree.combine t217 l217 goal solve218 solve225
theorem solve216 : AffineWireTree.Solves t216 goal := AffineWireTree.combine t216 l216 goal solve217 solve228
theorem solve215 : AffineWireTree.Solves t215 goal := N215.conclusion
theorem solve214 : AffineWireTree.Solves t214 goal := N214.conclusion
theorem solve213 : AffineWireTree.Solves t213 goal := AffineWireTree.combine t213 l213 goal solve214 solve215
theorem solve212 : AffineWireTree.Solves t212 goal := N212.conclusion
theorem solve211 : AffineWireTree.Solves t211 goal := AffineWireTree.combine t211 l211 goal solve212 solve213
theorem solve210 : AffineWireTree.Solves t210 goal := AffineWireTree.combine t210 l210 goal solve211 solve216
theorem solve209 : AffineWireTree.Solves t209 goal := N209.conclusion
theorem solve208 : AffineWireTree.Solves t208 goal := N208.conclusion
theorem solve207 : AffineWireTree.Solves t207 goal := AffineWireTree.combine t207 l207 goal solve208 solve209
theorem solve206 : AffineWireTree.Solves t206 goal := N206.conclusion
theorem solve205 : AffineWireTree.Solves t205 goal := AffineWireTree.combine t205 l205 goal solve206 solve207
theorem solve204 : AffineWireTree.Solves t204 goal := N204.conclusion
theorem solve203 : AffineWireTree.Solves t203 goal := N203.conclusion
theorem solve202 : AffineWireTree.Solves t202 goal := N202.conclusion
theorem solve201 : AffineWireTree.Solves t201 goal := N201.conclusion
theorem solve200 : AffineWireTree.Solves t200 goal := AffineWireTree.combine t200 l200 goal solve201 solve202
theorem solve199 : AffineWireTree.Solves t199 goal := AffineWireTree.combine t199 l199 goal solve200 solve203
theorem solve198 : AffineWireTree.Solves t198 goal := N198.conclusion
theorem solve197 : AffineWireTree.Solves t197 goal := N197.conclusion
theorem solve196 : AffineWireTree.Solves t196 goal := AffineWireTree.combine t196 l196 goal solve197 solve198
theorem solve195 : AffineWireTree.Solves t195 goal := AffineWireTree.combine t195 l195 goal solve196 solve199
theorem solve194 : AffineWireTree.Solves t194 goal := AffineWireTree.combine t194 l194 goal solve195 solve204
theorem solve193 : AffineWireTree.Solves t193 goal := AffineWireTree.combine t193 l193 goal solve194 solve205
theorem solve192 : AffineWireTree.Solves t192 goal := AffineWireTree.combine t192 l192 goal solve193 solve210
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H4 := by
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
    have v174 : Valid t174 x := by
      refine push_valid 38 t2 ⟨negLinear l2, true⟩ x v2 ?_
      change 0 < evalLinear (negLinear l2) x
      rw [evalLinear_neg, e2]
      exact neg_pos.mpr (hneg 5767 (by decide))
    have e174 : evalLinear l174 x = signedMass w 6993 := eval_mask w 6993 l174 (by decide +kernel)
    have v192 : Valid t192 x := by
      refine push_valid 38 t174 ⟨negLinear l174, true⟩ x v174 ?_
      change 0 < evalLinear (negLinear l174) x
      rw [evalLinear_neg, e174]
      exact neg_pos.mpr (hneg 6993 (by decide))
    exact solve192 x (fun j => hw.nonneg _) (weights_mass w hw) v192
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H4 := W113Vega13.PhysicalCase.solution
