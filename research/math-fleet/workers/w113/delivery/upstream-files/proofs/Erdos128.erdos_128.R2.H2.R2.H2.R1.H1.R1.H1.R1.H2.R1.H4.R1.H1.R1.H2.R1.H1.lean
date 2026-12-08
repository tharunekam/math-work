import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
def t2 := AffineClosure.positive t1 l1
def l2 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t3 := AffineClosure.positive t2 l2
def l3 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t299 := AffineClosure.negative t3 l3
def l299 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t300 := AffineClosure.positive t299 l299
def l300 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t301 := AffineClosure.positive t300 l300
def l301 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t302 := AffineClosure.positive t301 l301
def l302 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t303 := AffineClosure.positive t302 l302
def l303 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t304 := AffineClosure.positive t303 l303
def l304 : Linear 13 := ![-1,-1,-1,-1,-1,1,1,1,1,1,1,-1,-1]
def t305 := AffineClosure.positive t304 l304
def l305 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t306 := AffineClosure.positive t305 l305
def l306 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t307 := AffineClosure.positive t306 l306
def t308 := AffineClosure.negative t306 l306
def t309 := AffineClosure.negative t305 l305
def l309 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t310 := AffineClosure.positive t309 l309
def l310 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t311 := AffineClosure.positive t310 l310
def t312 := AffineClosure.negative t310 l310
def l312 : Linear 13 := ![1,-1,1,1,1,-1,-1,1,1,-1,-1,1,-1]
def t313 := AffineClosure.positive t312 l312
def t314 := AffineClosure.negative t312 l312
def l314 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t315 := AffineClosure.positive t314 l314
def t316 := AffineClosure.negative t314 l314
def t317 := AffineClosure.negative t309 l309
def l317 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,1,-1]
def t318 := AffineClosure.positive t317 l317
def t319 := AffineClosure.negative t317 l317
def l319 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,-1,1,1]
def t320 := AffineClosure.positive t319 l319
def t321 := AffineClosure.negative t319 l319
def l321 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t322 := AffineClosure.positive t321 l321
def t323 := AffineClosure.negative t321 l321
def t324 := AffineClosure.negative t304 l304
def l324 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t325 := AffineClosure.positive t324 l324
def l325 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t326 := AffineClosure.positive t325 l325
def l326 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t327 := AffineClosure.positive t326 l326
def l327 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t328 := AffineClosure.positive t327 l327
def l328 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t329 := AffineClosure.positive t328 l328
def t330 := AffineClosure.negative t328 l328
def t331 := AffineClosure.negative t327 l327
def t332 := AffineClosure.negative t326 l326
def t333 := AffineClosure.negative t325 l325
def l333 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t334 := AffineClosure.positive t333 l333
def t335 := AffineClosure.negative t333 l333
def t336 := AffineClosure.negative t324 l324
def t337 := AffineClosure.negative t303 l303
def l337 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t338 := AffineClosure.positive t337 l337
def l338 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t339 := AffineClosure.positive t338 l338
def t340 := AffineClosure.negative t338 l338
def t341 := AffineClosure.negative t337 l337
def t342 := AffineClosure.negative t302 l302
def l342 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t343 := AffineClosure.positive t342 l342
def t344 := AffineClosure.negative t342 l342
def t345 := AffineClosure.negative t301 l301
def l345 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t346 := AffineClosure.positive t345 l345
def l346 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t347 := AffineClosure.positive t346 l346
def l347 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t348 := AffineClosure.positive t347 l347
def l348 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,-1,-1,1,1]
def t349 := AffineClosure.positive t348 l348
def t350 := AffineClosure.negative t348 l348
def l350 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t351 := AffineClosure.positive t350 l350
def t352 := AffineClosure.negative t350 l350
def l352 : Linear 13 := ![1,-1,1,-1,-1,-1,1,1,1,-1,1,1,-1]
def t353 := AffineClosure.positive t352 l352
def l353 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t354 := AffineClosure.positive t353 l353
def t355 := AffineClosure.negative t353 l353
def t356 := AffineClosure.negative t352 l352
def t357 := AffineClosure.negative t347 l347
def l357 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t358 := AffineClosure.positive t357 l357
def t359 := AffineClosure.negative t357 l357
def t360 := AffineClosure.negative t346 l346
def l360 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t361 := AffineClosure.positive t360 l360
def l361 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t362 := AffineClosure.positive t361 l361
def l362 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t363 := AffineClosure.positive t362 l362
def t364 := AffineClosure.negative t362 l362
def l364 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t365 := AffineClosure.positive t364 l364
def t366 := AffineClosure.negative t364 l364
def t367 := AffineClosure.negative t361 l361
def l367 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t368 := AffineClosure.positive t367 l367
def t369 := AffineClosure.negative t367 l367
def t370 := AffineClosure.negative t360 l360
def l370 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t371 := AffineClosure.positive t370 l370
def l371 : Linear 13 := ![1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t372 := AffineClosure.positive t371 l371
def t373 := AffineClosure.negative t371 l371
def t374 := AffineClosure.negative t370 l370
def l374 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t375 := AffineClosure.positive t374 l374
def t376 := AffineClosure.negative t374 l374
def l376 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t377 := AffineClosure.positive t376 l376
def t378 := AffineClosure.negative t376 l376
def t379 := AffineClosure.negative t345 l345
def l379 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t380 := AffineClosure.positive t379 l379
def l380 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t381 := AffineClosure.positive t380 l380
def t382 := AffineClosure.negative t380 l380
def t383 := AffineClosure.negative t379 l379
def l383 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t384 := AffineClosure.positive t383 l383
def l384 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t385 := AffineClosure.positive t384 l384
def t386 := AffineClosure.negative t384 l384
def t387 := AffineClosure.negative t383 l383
def l387 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t388 := AffineClosure.positive t387 l387
def t389 := AffineClosure.negative t387 l387
def t390 := AffineClosure.negative t300 l300
def l390 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t391 := AffineClosure.positive t390 l390
def t392 := AffineClosure.negative t390 l390
def l392 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t393 := AffineClosure.positive t392 l392
def l393 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t394 := AffineClosure.positive t393 l393
def t395 := AffineClosure.negative t393 l393
def t396 := AffineClosure.negative t392 l392
end W113Vega13.C04

namespace W113Vega13.C04.N307
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t307
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t307.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x333017a5d8eb7640,0x1000210101100,[.raw 2 0x1ff775f 24 0x137020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0xe1b16cad3ca6830,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13702482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x4f7eef35f498d4,0x110211000111,[.raw 2 0x35f5fd5 17 0x52d0a240a23041f041b020d0f0d013202]⟩,⟨2,0x9a9a5bac2b9a9bc,0x1001200110000,[.raw 2 0x1f7f5ff 25 0x13602012a0329012703261e2101921f1e1a0a160a1202d413]⟩,⟨2,0x3860f16aba1f874,0x110211001111,[.raw 2 0x35f5f55 25 0x12a0329012703261e2101921f1e1a0a160a1202d413013602]⟩,⟨2,0x1947536862034c0,0x1000110201101,[.raw 2 0x1fd7f5d 27 0x13702000419361930192f012b012764230a20141d140d320b4b15]⟩,⟨2,0x4be03cba0a87c30,0x1001000211100,[.raw 2 0x1f7fd5f 13 0x134020f361423081f020d0509]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t307.length) := [(0xd5e2a50c49fb8e8,0,26),(0x8cdc1a29cf8a2d8,3,26),(0x37b04c1c0fa40d8,3,38),(0x18f934d65b23758,11,27),(0x3a5904652f85fe4,11,41),(0x2a78e11c920bd0,11,42),(0x76adef4e61a190,11,43),(0x522040052b3caa90,13,35),(0x5fdfb3c60e09a5c,13,48),(0x75b9db493c7f630,15,31),(0x286074cef41160,15,33),(0x475aa2a98c431dc,15,52),(0xbc65be7da32768,16,28),(0x2789cddefc6018,16,32),(0x84bf6021baa584,16,43),(0x1a82231b86023d64,16,52),(0x7f2ec712e0390cc,17,52),(0x10c199219dd42e0,18,18),(0x10c199219dd42e0,18,22),(0x772d75ae84e88f8,18,28),(0x2eead4444e354a0,18,32),(0xc1c21b0a240dac,18,43),(0x3676ab19cc9c2ff0,20,35),(0x3dddd7531b73850,20,52),(0x1d5ae447fb8806e,20,55),(0x6b571e9a77ce64c,21,52),(0xfaa78ba2f08bdbe,21,55),(0x3aec4c95b5c1188,22,31),(0x4b652f5a77c9714,22,52),(0x22e5f3d85f492e18,23,35),(0x515877252fc85d0,23,52),(0x1c88132009bd94e,23,55),(0xfb929ca986d7428,24,48),(0x54f1c2392417a0,26,26),(0x1a1a0f7faaa2e050,26,31),(0x44f6b197eedc2580,26,35),(0x14d17b4ce9139164,26,44),(0x1a0dfa0c5fe756e8,26,52),(0x21d2b914af1dc56,26,55),(0x1c233b733b3ed4,27,43),(0x19c260c41b356bc,27,48),(0xcbb967a45c3aaf0,28,28),(0x36d0f41defad7740,28,29),(0x3aff3f868765978,28,31),(0x1e72461a902b8898,28,34),(0x4074a90cbb04f30,28,43),(0x7763a927c026b44,28,55),(0x186e2cae035ef8d0,29,29),(0x700fcdcc3b3b4e8,29,32),(0x55473db5e1f7a8c,29,43),(0x234ae4fc64ab5988,29,53),(0x281295951414c14c,29,54),(0x9af265bfca15928,30,31),(0x6e58b7e692a1e80,31,31),(0x11484a6a5c590118,31,32),(0x2e94c5f66894448,31,41),(0x4100d71615d824,31,42),(0xddaf3b686b46d38,31,48),(0x5cc5b347e539f50,32,33),(0x36206bcc0f7c04,32,42),(0x4b6713d6b8f2c60,32,49),(0xbd7922f8c83f03c,32,50),(0x5fa8ecdee488ce90,33,35),(0x3477eb3d4e6cc3c,33,55),(0x6efa5f45b3a778,34,43),(0xac0999fa189c27c,35,38),(0xb0fc41ce9906d4,35,39),(0x11295846b7a24410,35,41),(0x4c8488733584f74,35,42),(0x488b8efbcb2c86,38,44),(0x4981491799bea86,38,52),(0x38bcd8b4d679f41,38,55),(0xf5dddcd52b3622,39,45),(0x9e27377bf1806,39,47),(0x17d4597050cdc5c,41,48),(0x811e121bb6c869e,41,52),(0x66c26140f88e55d,41,55),(0xf121d617a960,42,43),(0xb59fd1689ede2,42,47),(0x72b51e5e9cdb6,42,55),(0x40dba840bfe484,43,43),(0x531aa3b46010c4,43,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t307 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N307

namespace W113Vega13.C04.N308
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t308
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t308.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,78208,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013702]⟩,⟨2,0x395a4,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020704]⟩,⟨2,0x3db46,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13202052d0a240a23041f041b020d0f0d]⟩,⟨2,0x1e777,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013702]⟩,⟨2,73020,0x1001010121100,[.raw 2 0x1f7775f 8 0x133020137022404]⟩,⟨2,92315,0x110211000111,[.raw 2 0x35f5fd5 17 0x52d0a240a23041f041b020d0f0d013202]⟩,⟨2,0x23287,0x110211001111,[.raw 2 0x35f5f55 25 0x12a0329012703261e2101921f1e1a0a160a1202d413013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t308.length) := [(10606,0,0),(21110,0,1),(21535,0,2),(21157,0,3),(21156,0,4),(21094,0,5),(20952,0,6),(0x2da30b,0,7),(21080,0,8),(21100,0,9),(20879,0,10),(21120,0,11),(21400,0,12),(0x3db97,0,13),(8268,0,25),(0x67bc57,0,36),(0x1ad011,0,47),(0xdb176,0,48),(0x8033d,0,53),(12590,0,55),(11174,1,1),(19997,1,2),(21141,1,3),(21744,1,4),(20949,1,5),(21014,1,6),(20857,1,7),(21010,1,8),(21028,1,9),(21698,1,10),(21125,1,11),(20892,1,12),(11542,2,2),(21134,2,3),(20334,2,4),(21165,2,5),(20962,2,6),(21572,2,7),(21222,2,8),(21240,2,9),(20022,2,10),(21153,2,11),(21689,2,12),(10566,3,3),(21164,3,4),(21159,3,5),(21146,3,6),(21150,3,7),(21136,3,8),(21139,3,9),(21141,3,10),(21140,3,11),(21139,3,12),(0xc8e1f,3,13),(62184,3,14),(12866,3,38),(0x1d1fa8,3,49),(10871,4,4),(20965,4,5),(20950,4,6),(21333,4,7),(20966,4,8),(20947,4,9),(21461,4,10),(21163,4,11),(21470,4,12),(10669,5,5),(21394,5,6),(20775,5,7),(21317,5,8),(21316,5,9),(21198,5,10),(21165,5,11),(20640,5,12),(10762,6,6),(20598,6,7),(21361,6,8),(21375,6,9),(21395,6,10),(21146,6,11),(20396,6,12),(11263,7,7),(20751,7,8),(20769,7,9),(20799,7,10),(21132,7,11),(22833,7,12),(0x377b17,7,34),(0x2cab09,7,48),(10644,8,8),(21301,8,9),(21175,8,10),(21145,8,11),(20679,8,12),(10638,9,9),(21190,9,10),(21152,9,11),(20604,9,12),(10930,10,10),(21141,10,11),(20636,10,12),(10573,11,11),(21158,11,12),(0x1e34e,11,22),(73594,11,27),(0xcf42a,11,28),(0x19ac63,11,31),(0x96a96,11,33),(0x5ff78,11,40),(80003,11,42),(77190,11,43),(0xe80a8,11,44),(0x8810a,11,49),(0x408e07,11,52),(11615,12,12),(0x50d7df,12,35),(0x236cab,12,52),(41916,13,35),(0xdcb62,14,36),(0x765fd,14,48),(75576,14,50),(31630,15,35),(0xf3e22,16,35),(0x241eb,18,45),(0x4adbb,21,35),(13983,25,28),(0xaea25,25,35),(26496,25,49),(0x46767,27,48),(0x1cf67,28,36),(0x236e1,28,55),(0x2dcff2,31,36),(0x33fd8,31,40),(15058,31,43),(0x10252e,31,45),(0x49252,31,47),(0x1bafbb,31,48),(0x74575,31,55),(74363,32,35),(0x77fc4,32,36),(2970,32,43),(0x1d081,32,48),(0x5e437,32,50),(0xa48ca,32,54),(0xc0d72,33,35),(0x48348,34,53),(4406,35,39),(0xf045b,35,44),(2302,35,48),(0x7904c,35,49),(49477,36,38),(0x84f93,36,52),(0x780c1,36,55),(23236,38,50),(0x6ff5f,40,48),(25141,43,45),(2771,43,49),(40764,43,52),(78361,43,54),(0x1ccf12,45,48),(0x104436,45,50),(0xf4bd2,45,54),(0x123aa0,48,51),(33030,49,51),(0x1c4d42,49,52),(0xd26b0,50,52),(90067,51,54),(0x69434,52,54),(0x1129ed,53,54),(70550,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1535,![13,-10,40,0,-1,-7,-19,19,-7,-7,-30,0,33]),(68923,![4,1,-1,0,-1,1,-3,1,1,1,1,0,-1]),(897,![0,20,-29,0,24,-14,-15,33,-14,-14,11,0,40]),(1208,![1,40,-29,0,19,0,-1,-32,0,0,12,0,-29])]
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
theorem conclusion : AffineWireTree.Solves t308 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N308

namespace W113Vega13.C04.N311
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t311
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t311.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x199f0a267c51bd60f2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020138020b04]⟩,⟨2,0x6338682a6ea523e86,0x2100100111100,[.raw 2 0x37df55f 8 0x12c020b04013802]⟩,⟨2,0x8b19766f774be745a,0x1010010200110,[.raw 2 0x1df7fd7 14 0x1380130012d020b080128020b04]⟩,⟨2,0x113fcfaf328176c70,0x1010010200111,[.raw 2 0x1df7fd5 14 0x1380136012d022208012f020b04]⟩,⟨2,0x100e2bf15a5ec1bf8,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1380130012d040b08012802]⟩,⟨2,0x229505296db74c06c,0x1110010200111,[.raw 2 0x15f7fd5 14 0x1380136012d0222020b0a012f02]⟩,⟨2,0x12fafb55018a6c594,0x1110012000111,[.raw 2 0x15f7fd5 12 0x1380136012d020b08012f02]⟩,⟨2,0x59a76a885d45666d2,0x110211000111,[.raw 2 0x35f5fd5 17 0x52d0a240a23041f041b020d0f0d013202]⟩,⟨2,0x11f7c745406f0bbfe8,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13202052d0a240a23041f041b020d0f0d]⟩,⟨2,0x115de31a44da06c5a,0x1001000111200,[.raw 2 0x1f7f57f 17 0x13402052d0a240a23041f041b020d0f0d]⟩,⟨2,0x5d2aa7d929d2b1f3e,0x110210001110,[.raw 2 0x35f7f57 30 0x137023c380535782d012a3c280c1d0a1c0c190a171a120c0e0a0001b419]⟩,⟨2,0x2299a1da6f4359a00,0x110110001120,[.raw 2 0x35d7f5f 29 0x13702373805341932192d022b64230c21081d021c1619041312126e19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t311.length) := [(0x2e333b7537f52a9d8,0,25),(0xa554947cc365c6fa0,7,31),(0xed4145a693424a5ba,7,49),(0x12e2f2e049f8401e,10,43),(0x113294c9297ece7fa4,11,14),(0x5e008f0b540a59b8f0,11,18),(0x3b865a5721a8ce763c,11,33),(0x796eb4abd83628024,11,43),(0x14827024ed5f85aa34,13,13),(0xfb49b72eda8464e8,13,34),(0x35f193b2603ed0bfb8,13,35),(0x1304dd2a382f032bdc,13,36),(0x235c880b2d836eda52,13,48),(0x33b70a37a673ef5c22,13,50),(0x13350a466b17575092,13,56),(0x29135db7c735c9ce64,14,35),(0xc14d6101177af4b6,14,43),(0x574ac8306f413b8ec,15,31),(0x2d93c1144178eb779c,15,34),(0x208b808f2d51cfb216,15,48),(0x30d8f03f275fc5aa2,15,50),(0x1680f4e56b8eb3ddbc,16,54),(0x1bdf4e1b45f01629c,18,32),(0x1eb993ed26612675ec,18,35),(0x232313be0a7b3b2bba,18,45),(0x385877a7f2750c13aa,18,52),(0xc63c23cffffbb87e4,21,35),(0x67055eb9bf8b77630,21,48),(0xc252ef14e49fe59c8,22,35),(0xd79da8e01e9a64b38,22,48),(0x425144a7506e6fb754,23,36),(0x2ae5626f4ae8868cdc,23,54),(0x20b52b1fae26a68818,24,34),(0x161a2e59f1ebf01258,25,36),(0x42056655c60da0736,25,48),(0xb0381c22558c0ce3c,26,34),(0xc4c9e684e7f12d860,26,36),(0x20e5386995893028cc,27,34),(0x59b0610fc642677e,27,55),(0x1f7a1063970fb7080,28,36),(0x355a603a9af7a2e88,28,53),(0xf6a42a133b45f1e6,29,55),(0x1a2f8fbd97846058b2,31,48),(0x3fa4b41c236f5ec08,31,54),(0x5ee6e8a907b41dbe4,32,47),(0x51abc072a84cbe3fa,32,50),(0x172786fb342ff6b4a8,32,55),(0x1da38f12a435c819a0,33,34),(0x1598ed1d2527a0c9f4,33,35),(0x637d4de01a4c29b2b8,33,36),(0x1ec1524b1251b7710,33,55),(0x30fe17cd11e748d9f8,34,45),(0x89fb82cf62866bb8,35,39),(0x132fd4f806aada2cb0,35,56),(0x1ae7ca274ddce15b5,38,55),(0x1c6ce3ba77c0474d5,39,45),(0x38633a373d16141ee,39,52),(0x30350ea89ba1d5f1b1,40,53),(0x3d0f1e7d19c6637ed,41,48),(0x337667bf824c1569,42,45),(0x32998acb5d9cda868,43,45),(0x4d606a498ae4db739,43,48),(0x7a5557a38c1f0700,43,49),(0xc3df88f83418e67,43,53),(0x2ec8bad372d9d208f,43,55),(0x1981d6299b68c3ee4,43,56),(0x36e484bf3c29610584,44,50),(0x419dddb2861f3ecaaf,45,50),(0x33275fcbb8206afce4,45,53),(0x19905699ba784e8573,45,55),(0x1d7ee63f21cf47e6a6,45,56),(0x2501c639cf4d6f15e2,46,50),(0x62b77145d62e64507,47,53),(0x1aa54b831f703eb886,48,56),(0x4d62a76926cf2c6265,50,51),(0x76a0a2d349a1252dd,51,56),(0x8b4ae62a80e60377af,52,56),(0x5ba58a7c7e65c4432,53,53),(0x3b5cabac72bd7133cc,54,56)]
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
theorem conclusion : AffineWireTree.Solves t311 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N311

namespace W113Vega13.C04.N313
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t313.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x8c205d1c4ec1e6240f61e4,0x1002100111000,[.raw 2 0x1fdf57f 19 0x1320205390530052f0a23021d021b060e0f0f]⟩,⟨2,0x4a772d4a1d44fda785161a,0x1001200111000,[.raw 2 0x1f7f57f 30 0x132024b394b363235642d032b052a03290a205a1f141d0a151e0d02c519]⟩,⟨2,0xc51f56bb08fdbc8ab79924,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c0205390530052f0a23021d021b060d0f0f]⟩,⟨2,0xa696b848c7b18b14e554a,0x110211000111,[.raw 2 0x35f5fd5 30 0x4b394b363235642d032b052a03290a205a1f141d0a151e0d02c519013202]⟩,⟨2,0x18d94d529d7bffc3608e84,0x110011020111,[.raw 2 0x35f5fd5 42 0x6b93907e83601e13502933005d52d162b022903c22301f02001c81d6e1901821504920d0cc01b013202]⟩,⟨2,0xa69b36121579b25925a7e,0x10010201110,[.raw 2 0x3df7f57 33 0x130024b3901af38193502c52d122a02263c1d3c1c5a1902a212280e640d07b619]⟩,⟨2,0x594db7aa1972e7dadf3cdc,0x10010101210,[.raw 2 0x3df7777 21 0x130020a3905320a2f0f2d0221021d04120c0e1411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t313.length) := [(0x50e6d285290dd80e5738b4,0,25),(0x22cc7e0023120d7c4d400,0,38),(0x4751b80f25c3855ca959f4,12,32),(0x9bf19b4cb2fca62105b5d0,13,13),(0x359dd68f55f8582d67d114,13,18),(0x192ed8a5ff2e284f9f06a8,13,22),(0x1354c1022fb702a27981b20,13,35),(0xdc2085f3aa593e66712c84,13,48),(0x30a6d1668f43a9460b7490,14,14),(0x145b4b923a68c841442f4e8,14,35),(0x726545d32e4baecffcac5e,14,52),(0x5c3c8eef501ba2df105dba,15,48),(0x34e75ede162740f127c946,15,52),(0x2d25926764679ff95c4fde,15,54),(0x5212bae6e3a8068bce0da,16,52),(0x3001e65d1a68051949c99a,16,54),(0x9bb33b63820c5c8eacc9b8,16,57),(0x102e0b0596631cdc0d35f4,18,18),(0x5f6b2453a10e6407de31b0,18,25),(0x2f2ce2f39de97579b4e79c,18,32),(0x148b85850c77781b9f9716,18,40),(0x125664eca1159fa97b10d8a,18,52),(0x13eab4302f1bb5efd4de24,20,35),(0x7dd441f184a9ac780950,22,25),(0x194ed3bef55a759f95b3ac,22,35),(0x1764709a7621555911a3e2,22,45),(0x17cc8e1f20f56e9036a64,22,47),(0x1ece1487655cefff7f8fa2,22,56),(0x5214ae2d1ea1da62a98dfc,23,36),(0x10bb4f95bb42e0dad947308,23,48),(0x69a1867142ac95689f0d4,23,57),(0x803cadf96879d1ef9ffbc,24,45),(0x14fa784819c47d8268658e,24,48),(0xce2d11e510a79f1274f84,25,29),(0x127e2b61aea395a87aea24,25,34),(0x56a6fd0af6491fd403cbfc,25,36),(0x3c0b1f5a671dfdde9f49ae,25,48),(0x44168ab3d037bf75a7d688,25,50),(0x3e5e557527844a6eb20e78,26,35),(0x16b2e5940b3749468ee46a8,26,36),(0xe02137e2f01b138801a5e,26,45),(0x3eb721c387c887e3f1022,26,50),(0x226191d6548503b29cd71a,27,45),(0x1540956e87e781de3171a5c,28,36),(0xf1a907d2e029fd052d131a,28,50),(0x5a0d06d1fa6694d12b2be,29,41),(0x2a5de2dacd4bdaeef835e,29,43),(0x8e99866c2b2880f31fecb6,29,53),(0x5288f15ca0c9cd2a49c81c,29,55),(0x51301f2a659e19760d24c0,29,56),(0x6b25133198599ddb5eeb20,31,32),(0x25379a233b062a7343f6a4,32,36),(0x1edd2fd6a23b3412ab6d66,32,49),(0xf5befd792d68e1f8df99f8,33,35),(0xb9c77e0984a9b2bde4c954,33,36),(0x14be5f4bb7d5ac6e3240d0,34,43),(0x2cd3d024b96ff2ffec1006,35,38),(0xde4263bff9f4b7823b246,35,39),(0x62504aec40466ed4ed5798,35,42),(0x1e5acd218f4ed0cf59159c,36,38),(0x398d4ce4c3b0910c0e71d,38,45),(0x1f1d4ee3ce9a5be035b001,38,50),(0x100cdc0d928f45017da023,39,45),(0x20b2974c44d4810e9004b6a,40,57),(0x192fd2dd5705cc29bc3950,41,47),(0x18626fe8124a22c7788052,41,57),(0x32ddb209812082b641225,42,45),(0x58be1c6123bd79dcf872f,42,47),(0x87b0c14177877c28572b8,42,53),(0x1279ff5f1ed5646110f226,42,57),(0x85a6ac9bc0f67349f74d,43,43),(0x19efc12eddb659eca65bf7,43,45),(0xc7bf5e201eb8d2986485,43,48),(0x16517786ea2071d5cb23d1,43,53),(0x62aba096728d068377fb4,43,55),(0x1eb88594ca75108acf9498a,44,52),(0x23d22d3edf94e2fe3ccdb51,44,54),(0xc3ba10c215f889171f9afa,45,57),(0x437ba2d9a29ca4fa3110d6,48,57),(0xe5c4f234b270f79fbf7f89,49,52),(0x1aa98723ad92cd7dd0796c4,52,52),(0x9a7fc92c057d6c3a952aed,53,53),(0xbba06e82d5077b35cd1dda,53,57),(0x8ea09ae25c54281f9dede3,56,57),(0x40085dfbc81682cadcd6e7,57,57)]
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
theorem conclusion : AffineWireTree.Solves t313 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N313

namespace W113Vega13.C04.N315
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t315
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t315.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5e7436776cf288ae4c858,0x1001100112000,[.raw 2 0x1f5f5ff 6 0x13202013602]⟩,⟨2,0x53f06bb9a4987980b4208,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13202052d0a240a23041f041b020d0f0d]⟩,⟨2,0x7cd2714aa1b50d9756dae,0x100121100,[.raw 2 0x3fdf75f 26 0x13a020429012703261e210a1f1e1a0a160a120a0e7e0d02d415]⟩,⟨2,0x3bf6f42797306bd32a4f4,0x1001100211000,[.raw 2 0x1f5fd7f 17 0x13202052d0a242823041f041b020d0f0d]⟩,⟨2,0x58d8043198cc3ab12f96,0x1001100110020,[.raw 2 0x1f5f5ff 11 0x1932012b01291907013602]⟩,⟨2,0x43b2bec1df0ca29aa03d0,0x110110001120,[.raw 2 0x35d7f5f 31 0x137020a3a193905340532052d012b0a230421021d10190a12060d3200411b]⟩,⟨2,0x1aac048e44e0a2c6d32d8,0x1001001110021,[.raw 2 0x1f7d5fd 31 0xa3a193905340532052d012b0a230421021d10190a12060d3200411b013702]⟩,⟨2,0x451109f3fbffd60354afa,0x100211100,[.raw 2 0x3fdfd5f 27 0x13a020f390f25142332220c1f061902160612060e080d0a0b3217]⟩,⟨2,0x1cc1854bd0fd3df911c74,0x10010201110,[.raw 2 0x3df7f57 28 0x1300223380a35322d0229041d061c061b0a192c12180e1400018717]⟩,⟨2,0xbf9b3483f23e3bf5d9e2,0x100211101,[.raw 2 0x3fdfd5d 12 0x13a0200040139020b020706]⟩,⟨2,0x1081199b249a457207866,0x1011011200011,[.raw 2 0x1d75ff5 27 0x23390f350a310a250a23081f0e1908160210080d50005017013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t315.length) := [(0x80c0a12ddd59d09f38664,0,23),(0x6638f67140fa458d09c8,0,38),(0x1bf513b3215fa95803eb2,0,41),(0x10f90b4394e4370149abb0,3,15),(0x5e94aa26e20487369ebfc,13,13),(0xab142be9a1142156a2d6c,13,18),(0x30b4f340d8b98d6e99834,13,23),(0x146b8736e7a4d97e550b0,13,31),(0x1293f8198a191c260af404,13,36),(0xf499d978b16d092baf9a,13,41),(0x16e09067e9a959e2cbef12,13,48),(0x6bf7b5c8104c297f8bc68,13,57),(0x8a2d662b3be01ad2c8d0,14,14),(0x1cfb6121382c9efadd610,14,18),(0x230a69295293639f5d090,15,18),(0x7917125db2b6fdfe3910,15,28),(0x3038662e3685be24aaf0,15,31),(0x10d5db759abf8232964b32,15,48),(0x80a59f3c25c84f9b9169c,15,50),(0x4e5a6ab8b46f7c4630504,17,35),(0x17424814909c24cc38724,18,28),(0x2c3fb86efafab471e854,18,32),(0x30286f33187775384df8e,18,45),(0x45936502c91028b1256c2,18,52),(0x867acd162bf3e89e975f0,18,56),(0xa322cf865b6ad362d47fc,20,35),(0x6ea4e9fc4ab316404169c,21,35),(0xdc0bde9a1ad6429725f4,22,22),(0x1f83c88026c32e988748c,23,28),(0x13056f55d79f4e8c0f86f4,23,35),(0x24271eb2120a495a7748,23,36),(0x6cc057ed18e7547f8985a,23,48),(0xb4ac17adfaa68a50c83e6,23,58),(0xe8dc2df180cf58a83594,25,25),(0x88ed0b0bd9e904ebc3ec0,26,35),(0x9df6761e28e2d83928118,26,36),(0x3d980eb7b5064822340f0,27,45),(0x527da8f9ddb284e5c58b0,27,53),(0x4e8613057fef97b1fe60,27,58),(0x1a2b4165648b2d7c1c18,28,28),(0x66ae53c2e9e2381842638,28,36),(0x392669e2282814042a7a,28,41),(0x2203859a3d21a65ed88b2,28,45),(0x743d562a8a31fa50ad1e,28,58),(0xf53518ab86d8636422e0,29,29),(0x200d5539c031184a0862,29,41),(0x12252f70c85672ea896cc,29,53),(0x7fab1333a28be0ec77264,29,56),(0x5df8a1527a5b062f74338,31,31),(0x4d8684143f3c89eca0ba0,31,32),(0x3f7a55b770ff828b38a0dc,31,36),(0x52b2071c04d0e507b138e,31,58),(0x27333ae798063b218a44a,32,56),(0x1466690d7377d5f5604be8,33,35),(0xd2ddcda0eb610fbab2cba,33,48),(0x854d4b2eca25d4fa8a0,33,56),(0x5fa97b2a897171a6d2ca,34,42),(0x19ebcbe178031cf6b86dc,34,43),(0xe2a2696fcfcd9ee06d12,35,38),(0x19a58bec36c4ec6745a98,35,39),(0x28ec09a654dfa1eb7af0e,35,42),(0x54351e8858f4d81986f0,35,43),(0x8cd1393fe383a88b0ec0,36,38),(0x16c29d7590e9cd6af7d34,38,50),(0x99a62817a13c5d758b5d,41,48),(0xa902e2081d8883ad4b60,41,50),(0x58dcab9148e4765eb4a9,41,53),(0x100500bb6dbf29684d046,41,58),(0x5e80010c6295bfce649c,42,52),(0xd6c3beadfd428bdad180,42,56),(0xde14f7161676255e2b2d,42,58),(0x39d63a47c35b91e47be,43,43),(0x9252ff5332a814e8c7c3,43,50),(0x1154d79515a2a25194c95,43,53),(0x20409c964b2f207a4aa8,43,56),(0x3ec2a629eb3f000d42a5,43,57),(0x2d3507fca897202888ec,43,58),(0x568600277d03adb35445d,45,47),(0x103c4bb5e70aecaa30a84b,45,56),(0x8f991e9b5d88732b37098,53,53),(0x1c41607a6a510dbb8de7a,55,57)]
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
theorem conclusion : AffineWireTree.Solves t315 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N315

namespace W113Vega13.C04.N316
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t316
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t316.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xdd98187dbcc656eee4,0x200100111100,[.raw 2 0x3fdf55f 6 0x13802013a02]⟩,⟨2,0xf1962b280315e71e70,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013a02]⟩,⟨2,0x50dcbab725b2d48a86,0x2001100111000,[.raw 2 0x3f5f57f 10 0x13202013a0136012d06]⟩,⟨2,0x10e8ccac95ff3929ee,0x100100211100,[.raw 2 0x37dfd5f 29 0x13802193a28390f360f3519310129041f041c14190a1604153c007319]⟩,⟨2,0xb9067201fe27a0d6b2,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13202052d0a240a23041f041b020d0f0d]⟩,⟨2,0x62337264f8a77963ac,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a012f012d06013602]⟩,⟨2,0x14333e70f9118da60,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13a0136012d022208012f02]⟩,⟨2,0xa4639ddee6da9cd16,0x1110210000111,[.raw 2 0x15f7fd5 12 0x13a0137012d020008012f02]⟩,⟨2,0xa676b76ee7e5059e0,0x1110210000110,[.raw 2 0x15f7fd7 10 0x13a0137012d06012802]⟩,⟨2,0x242ac8700196784286,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13a0137012d022308012802]⟩,⟨2,0x4e32b82fbc6dbb97c,0x1201111000,[.raw 2 0x3f7d57f 12 0x12f02013a0137012d020008]⟩,⟨2,0x54cca6d3d2045a92a,0x1201111001,[.raw 2 0x3f7d57d 10 0x12802013a0137012d06]⟩,⟨2,0xb22e136ad5dcc0fab0,0x110210001110,[.raw 2 0x35f7f57 10 0x13702013a012d012806]⟩,⟨2,0x2efc982774d18b4bb6,0x1110012000111,[.raw 2 0x15f7fd5 10 0x13a0136012d06012f02]⟩,⟨2,0x74a79bb7b38ca20684,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13a0130012d060128020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t316.length) := [(0x8ccddd92184de6bb50,0,15),(0x43b3036d50fd9c5b86,0,41),(0x330e204aa1041a2cda,0,42),(0x15f98801bf7a5510bfc,13,13),(0x6fe550ae9db8f7ac8c,13,16),(0x1e3229ad269dcc700,13,18),(0x27fd4c2d35900756e8,13,31),(0x29678e7345b4a5db0e2,13,48),(0x3637953c1c578740616,13,50),(0x19a61f126b1f620978,13,57),(0x1893907c97cb9934868,13,58),(0x15cbff5fe6dd8702f44,14,58),(0x298e510419cc6ff938,15,23),(0xadf2168282d499cf20,15,31),(0x269e042037da09bc508,15,48),(0x209896b8097f257b1be,15,50),(0xc947ae6cf99feaf734,16,56),(0x3edc02569cb4ff5f4c8,18,52),(0x5cac3b89d8a3377568,18,56),(0x319cd0279448d06b26,19,45),(0xe80e0f196e12bc3bf4,19,56),(0xf6626ae99a1d52b27c,20,48),(0x16276c8180fc6b36c90,22,35),(0x1f09e1e9317d3f84a4,23,23),(0x18d79d0003fe6432ac,23,28),(0x32517cc61635b785d44,23,36),(0x667d085a8152768c10,24,34),(0x22afe4f9b8a9c09ecae,24,48),(0x2c13a929d86ecaf4e6,24,50),(0x63244e92d7edb51f8,25,33),(0x438b9edffb72f5a300,25,49),(0x3eb8d2ebd110782df4,25,50),(0x8a9c30d4ca79b10dd0,26,49),(0x541f1f92c6d4234fe,26,50),(0x79071f0d048d7f397c,27,35),(0x1fc0e2f612cceaf93c,27,45),(0x5735d0fe930552aa4,27,48),(0x1871902a03f465bf4ae,28,53),(0x4e3f71bb8f4aa9bd4,29,35),(0x1857a8ff8664c1d984,29,36),(0xa0f9ee954c168aeca,29,41),(0x369e9e7442f7cf7278,29,45),(0xdefb4512568ed3d968,29,56),(0x4c7dd9165f424bc234,31,31),(0x6285ed8dbccfb4cfc2,31,48),(0x4bc7ee40994c45f8ee,31,53),(0x186c0b045f9785f6b20,31,54),(0x847dbbd42b8482e708,32,55),(0x144b2e06bbb12140534,33,34),(0x16b3b6dd065bced5e88,33,35),(0x2544941816ba4ead518,33,36),(0x550af0fcde6bf7ab9c,33,48),(0x1451c06db10a4dabc1a,33,56),(0x7ce09831e960a7504,34,38),(0x23820a4093e17a5464,35,38),(0x8ee46c31aa3a33e76,36,38),(0x48a8c5cdf83e1c7824,36,41),(0x23fec1c97e67bc8c5d,38,58),(0x28b1d3afe7e7ce382c,39,45),(0x57b0bffa1ef0834b2,39,56),(0x39032a65efe7c1fa79,41,48),(0x77bc99acb794880ec,41,54),(0x288b2d81f2dbe2f475,41,56),(0x1b470a9c6fdd38041d,42,45),(0x3ba1ec3a374e245edc,42,52),(0x1e3e30cee4bd070ced,42,56),(0x1eb4ccf55592384292,43,45),(0x5e517e978625c91a37,43,48),(0x9236ab1a7672b3928,43,50),(0x1c2a40bb9a6cf8aea0,43,53),(0x28148ef5f2443e7bc5,43,55),(0x58785c39502640ec,43,57),(0x79e4849194a2ec40b4,43,58),(0x42670c48e77d87bc896,45,50),(0x10aee03fa5b5f50d671,50,51),(0x188f5fb4ab6b03cf875,52,58),(0xf1c55305654403e3f5,53,53)]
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
theorem conclusion : AffineWireTree.Solves t316 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N316

namespace W113Vega13.C04.N318
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t318
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t318.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x4e406,0x1000100110200,[.raw 2 0x1fdf5ff 8 0x12d020136020904]⟩,⟨2,0x31c17,0x1001200111000,[.raw 2 0x1f7f57f 21 0x1320219381937192d012b01291e1f0a1b0a0d4b11]⟩,⟨2,0x536ea,0x110110201100,[.raw 2 0x35d7f5f 33 0x1380203a9377d327d300b2b01271421281f3c1d50190a163c123c10320d03db1b]⟩,⟨2,0x18f5b,0x1001000111200,[.raw 2 0x1f7f57f 21 0x1340219381937192d012b01291e1f0a1b0a0d4b11]⟩,⟨2,14173,0x110211000111,[.raw 2 0x35f5fd5 21 0x19381937192d012b01291e1f0a1b0a0d4b11013202]⟩,⟨2,17537,0x10110201110,[.raw 2 0x3dd7f57 30 0x19386430192e192d012b012919283224141f0a1d14140196170137020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t318.length) := [(4254,0,0),(7865,0,1),(7856,0,2),(8395,0,3),(8598,0,4),(8444,0,5),(8480,0,6),(8418,0,7),(8591,0,8),(8583,0,9),(8495,0,10),(8568,0,11),(8516,0,12),(0x22db8,0,14),(0x27376,0,18),(0x8734a,0,36),(14911,0,39),(0x76f4e,0,55),(4798,1,1),(10045,1,2),(8084,1,3),(7979,1,4),(8097,1,5),(7793,1,6),(7967,1,7),(7824,1,8),(7734,1,9),(8254,1,10),(7875,1,11),(7929,1,12),(4970,2,2),(8111,2,3),(7846,2,4),(7920,2,5),(7988,2,6),(7942,2,7),(7928,2,8),(7840,2,9),(7813,2,10),(7970,2,11),(7918,2,12),(4311,3,3),(8533,3,4),(8363,3,5),(8485,3,6),(8443,3,7),(8221,3,8),(8619,3,9),(8360,3,10),(8697,3,11),(8649,3,12),(0x5797e,3,31),(0x475a1e,3,55),(0x74e6b,3,56),(4174,4,4),(8616,4,5),(8550,4,6),(8716,4,7),(8512,4,8),(8470,4,9),(8483,4,10),(8221,4,11),(8418,4,12),(0x78b1af,4,36),(0x768b3,4,45),(4129,5,5),(8470,5,6),(8340,5,7),(8506,5,8),(8780,5,9),(8321,5,10),(8811,5,11),(8634,5,12),(4171,6,6),(8598,6,7),(8295,6,8),(8745,6,9),(8629,6,10),(8460,6,11),(8568,6,12),(4095,7,7),(8558,7,8),(8476,7,9),(8345,7,10),(8904,7,11),(8628,7,12),(0x48d51c,7,48),(0x7e28cd,7,55),(4314,8,8),(8618,8,9),(8742,8,10),(8277,8,11),(8318,8,12),(4036,9,9),(8540,9,10),(8436,9,11),(8488,9,12),(4085,10,10),(8609,10,11),(8445,10,12),(3925,11,11),(8343,11,12),(0x20608,11,28),(0x7375c,11,29),(0x1456e3,11,31),(0x1838f1,11,45),(0x122a84,11,49),(0x18b73d,11,50),(0x316e9e,11,52),(0x1041ae,11,55),(0x5447c,11,56),(4280,12,12),(0xaf64d,12,48),(0x1db946,12,52),(0x5b028,13,48),(54519,13,50),(0xb1fbe,13,52),(0x3db5b,14,40),(0x562b6,14,56),(0x3531d,16,54),(24033,17,50),(10613,18,43),(94021,23,48),(0x27e0d,23,50),(0x7abf7,24,48),(2775,25,43),(22974,25,50),(0x65146,25,55),(0xcb0c6,26,50),(73175,27,50),(0x7a3b5,28,50),(0xc5390,28,56),(0x29cb1,29,36),(0x1980a,29,40),(36951,29,45),(0x37592,29,46),(0x22bf9,29,47),(0x5c20a,29,56),(0x39ac8,30,50),(0x40c1c,31,35),(22041,31,40),(7192,31,43),(0x1d6f6,31,47),(0xa0e70,31,48),(0xbfb2e,31,54),(0x4eb09,32,50),(0x1dd25,34,43),(0x7d7f0,34,49),(0x13b677,34,54),(62987,35,43),(0x4015d,35,50),(0x24cefc,36,36),(0x1d6c18,36,40),(0x69a92,36,48),(0x1d7690,36,54),(84219,40,43),(0x274b8b,40,55),(35426,42,54),(2595,43,43),(24885,43,47),(34073,43,53),(59133,43,55),(0x80522,44,48),(0x308bf,45,45),(0x9e31f,45,52),(0x7c146,47,49),(0x7c75a,47,50),(0x577df,48,49),(0xf9785,49,52),(0x3d6ef,53,55),(0x8fccb,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(82726,![0,1,-1,0,4,-1,-1,2,0,-2,-1,-1,0]),(291,![4,40,-21,3,-25,-9,8,22,9,26,-36,-22,-8]),(143,![4,2,-13,13,-3,14,31,-9,21,-40,-16,6,-3]),(1089,![13,-6,-15,-36,3,-5,-9,-6,40,1,16,-11,-22]),(269,![7,-15,1,12,-15,25,-3,24,-9,-12,18,-40,-11])]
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
theorem conclusion : AffineWireTree.Solves t318 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N318

namespace W113Vega13.C04.N320
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t320.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x47f9c86e0a07d378f8ee5434,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c020a3905370a360535053405300220021d041b020d1415]⟩,⟨2,0x28221520c072e376c9bf0974,0x1112010000111,[.raw 2 0x15f7fd5 8 0x139020a04012f02]⟩,⟨2,0x2110530063705c0f785d97ec,0x1000100110200,[.raw 2 0x1fdf5ff 23 0x12d021e394136053505340532192f01260c1d0a163c13]⟩,⟨2,0x15bea93b0ffd9f7c77b689a2,0x1000200111100,[.raw 2 0x1fff55f 23 0x12c020f390f3505320a300a24061f061d0412040d1913]⟩,⟨2,0x27eb4e94ce0777af10fd23d6,0x1001001010021,[.raw 2 0x1f7ddfd 21 0x1380205300a22021f021e021d021802100a0b0f11]⟩,⟨2,0x3281748606e646ac66c0c020,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x138020131020b04]⟩,⟨2,0xb379bffd0c8fe74f92e45ca,0x1010010200111,[.raw 2 0x1df7fd5 16 0x139013701300224020a0a012f020b04]⟩,⟨2,0x1eacec1cef2139a15e9bd732,0x1001200111000,[.raw 2 0x1f7f57f 21 0x1320205391e3605351e2d01290c1f021d081b3711]⟩,⟨2,0x117e6fb7c468f7aee08dcc08,0x1002100111000,[.raw 2 0x1fdf57f 25 0x132020a3905370a360535053405300220021d041b020d1415]⟩,⟨2,0x10132efd224a970e2359ee56,0x1001100112000,[.raw 2 0x1f5f5ff 6 0x13202013602]⟩,⟨2,0xed9fb74757b6316ecf3d3ba,0x1102010000111,[.raw 2 0x17f7fd5 25 0x13902053805360f3505340f32053004210220021c020d1415]⟩,⟨2,0x1a8271f0f41df83d1f94b144,0x110112101100,[.raw 2 0x35d775f 12 0x1360135012c020b08013802]⟩,⟨2,0xf0dd1a6b0dbd096b77c2eec,0x111211000011,[.raw 2 0x3575ff5 23 0xf390f3505320a300a24061f061d0412040d1913012c02]⟩,⟨2,0x1369ea004a4c0a62fd6d9db4,0x2010110101100,[.raw 2 0x3dd775f 8 0x131020138020b04]⟩,⟨2,0xc33e66b73ad5be8e7af3f00,0x1101010000121,[.raw 2 0x1777fdd 36 0x1390202c53801fa32039030322f0829022702ac246e20501f141d141c0a121e0d02f71b]⟩,⟨2,0x61e71c7fa65b5f2cf29e7cc,0x111011000211,[.raw 2 0x3575ff5 25 0xa3905370a360535053405300220021d041b020d1415012c02]⟩,⟨2,0x2a4f9e0b2f691f4a032427a,0x1001000111200,[.raw 2 0x1f7f57f 21 0x1340205391e3605351e2d01290c1f021d081b3711]⟩,⟨2,0x19a53147b6d43ddf79cdf7ea,0x1001102110000,[.raw 2 0x1f5f5ff 13 0x138012f012d01250209013602]⟩,⟨2,0x10598ceb14955fbc757c7672,0x10110101120,[.raw 2 0x3dd775f 38 0x3235019632048d3001af2d022b07294b28642201b41f321d321832141e1005bc1b0138020b04]⟩,⟨2,0xfaf7f28c0c2b5d111c102f0,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1390224020a06012f02]⟩,⟨2,0xf28148ef1cdfe4aec79fdae,0x1000010200111,[.raw 2 0x1ff7fd5 39 0x1390137013002240801c8327d307d2f032b0527082632201e1e321d01a01c500d01fa0b058a19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t320.length) := [(0xc6d99f92588506fabc2aabfc,0,15),(0x46e25b0e8c6211b1cc9f1576,0,41),(0x39a7e4d2eebb1d538d0fc634,11,43),(0x24275bac94b81dcf345c44e8,13,13),(0x8c4efb463dfef4c14e9a0c0,13,22),(0x2b8e864fa75930e085fc1e90,13,49),(0xba9a8c15ffc647b8462599ce,13,52),(0xe83efde947bc33c841152fc,13,54),(0x3655990c6aa5f4c35ba35b2e,13,55),(0x14cd79ca3aea0b879a326946,14,48),(0x761e8ccf161f293077f10530,14,54),(0x2b547f33ea9ca08add903aa4,14,57),(0x10a54612b09f802582f97848,15,15),(0x37aafc212aea959df567122,15,48),(0x77145d44f123e28b8b778f1c,15,49),(0x6535fac2796a4da90b56fb42,15,50),(0x21917f32aab986cf77a01db0,16,28),(0x2a57d437938c2b522303dcf4,16,48),(0x4e1d1b8b9e32fff4335608dc,18,28),(0x18196034bbc8fbb341ca584c,18,32),(0x1ffa427b544d129dec49358,18,43),(0x3c0315ab2dd303adc5ba01ea,18,47),(0xcc03e74a8251951e4d24b78e,20,48),(0x4b1d9962d26591e5a4095f34,22,48),(0x11423109108ec02a725b1d9e,22,52),(0x32140bc5da7693ae3259bc6c,22,54),(0x5f20bb5bd70bcbd5d78d45e4,22,57),(0x22daa5618113c2abdcdd6b00,23,23),(0x238e664fae6a937b1390bdbe,23,46),(0xe69670a3bafb9796deb38396,23,48),(0x12aa35bc8679b78eae02596,24,50),(0x97999922a8423c475cacac12,24,55),(0x6032bda376fb3b826c183978,25,55),(0x10d6ef00e5ae5f926511f7570,26,36),(0x141855b0ef5555ae139da088,26,49),(0x74589ed70258404ae94f2ccc,26,50),(0x1e054e62ea23d65b92c1c36,26,55),(0x2848ded405844f1e2d7c485c,28,31),(0xa57606c0c2cc461dcb2d061c,28,36),(0x7c7d3664380289d84c879eac,28,57),(0x2a664fe7a9832d7d2edb4f84,29,37),(0x6526f016f30033e21cf48766,29,49),(0xcd90ede59d9fc2b4758a25da,29,53),(0x41bfae85d7e8009befc56cd8,31,31),(0xb704ca954a671e28bd2c11d2,31,48),(0x58df646416ff0ad73afd4980,31,53),(0xb814404f8f6caca052222c,32,32),(0x4766ae5791a108f8febe0780,32,36),(0x24d5ac171f2a1701745077a,32,39),(0x2515cea7ac7bb1c22d5a9612,33,48),(0x86714da6942136ca88235a2,35,43),(0x1206d3164ceb7977c50469ce,36,41),(0x33492d0e025f2a8deb432468,36,43),(0xe8cdea31e20705d2791dcb9,38,45),(0x159a0c1dcd6c4ab8e096cc3c,38,48),(0x5c61f0bb06524333690c538,39,45),(0xdc4cf3a86e4442b2c9f4006,39,47),(0x4d5f291de90d0108074bf38,39,52),(0x10485750b76caea335160ba1,39,55),(0x1ba4a0ae2892bc2ffae675ca,39,57),(0x8b02282dfe02c87fff80ac6,41,54),(0x1e3c839ffe35b92fff03efa4,42,48),(0x14e4fe89410bbce6f4858f61,42,57),(0x3ad56d7801c7071df31a0,43,43),(0x9b3623079eae8b2a9746f91,43,47),(0x81c6e581f0c6df8b1480ac,43,55),(0x179e068a9826fc0aa29e8f091,47,53),(0x6c572bf481a7d3b0a6a709e9,49,51),(0x1a524a03e1cad51e41ed597c,52,56),(0x6c85e4e554e0e136dc726811,53,53),(0x10ddc5896c0fbcd12c48e397f,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 118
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
theorem conclusion : AffineWireTree.Solves t320 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N320

namespace W113Vega13.C04.N322
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t322
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t322.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x10aa4dde177cc4338cf29a,0x1001200111000,[.raw 2 0x1f7f57f 28 0x1320219371935642d012b0129322332225a1f1e1b1e0d320b01c817]⟩,⟨2,0x4697fc851b02814fc7e572,0x1001100110200,[.raw 2 0x1f5f5ff 34 0x1937193501e1344b3202ac2d012b062a3222501d1e1b5018140e320b048d1b013602]⟩,⟨2,0x11dc4855e309438f4f1a0a0,0x1001100112000,[.raw 2 0x1f5f5ff 6 0x13202013602]⟩,⟨2,0x62c4beed926ac25ef65940,0x100111200,[.raw 2 0x3fdf57f 27 0x13a02012a0329012703261e210a1f1e1a0a160a1201880e02d415]⟩,⟨2,0x96d58bc783c5d9b9d700e0,0x100100111200,[.raw 2 0x37df57f 29 0x13a020b040f3a14380a350a310221041f0218041602150c0e040d2317]⟩,⟨2,0x172c4e173b2e27cf90834c,0x1001102110000,[.raw 2 0x1f5f5ff 13 0x138012f012d01250209013602]⟩,⟨2,0x6396ae463329b5f4800458,0x1102110000,[.raw 2 0x3f5f5ff 14 0x13a01380135020b080136020c04]⟩,⟨2,0x8f105dcf4059caaba2ba2,0x101102110000,[.raw 2 0x375f5ff 16 0x13a01380135040b0801380136013106]⟩,⟨2,0x32d28a21418bc37f35a10e,0x2110110101100,[.raw 2 0x35d775f 8 0x131020b04013802]⟩,⟨2,0x205e677f05e40fb5ec2732,0x2010110101100,[.raw 2 0x3dd775f 8 0x131020138020b04]⟩,⟨2,0x3c72b8d1f06835590525aa,0x1010010201110,[.raw 2 0x1df7f57 16 0x130020c04013a01380135040b02000a]⟩,⟨2,0x1c78080fa40b43ab831e0,0x1110010201110,[.raw 2 0x15f7f57 18 0x130020c020b06013a01380135020b02000a]⟩,⟨2,0x2225bbfaf737d3a46c804a,0x110121100,[.raw 2 0x3fd775f 12 0x13a0207040138020b020a06]⟩,⟨2,0x9164ad473047d9630aec50,0x10110101120,[.raw 2 0x3dd775f 34 0x2ac3a193502f730192e012b0b296424322201821f0a1d01821405d5170138020b04]⟩,⟨2,0x8d16f7b3f473d58c007b2e,0x1101210001,[.raw 2 0x3f5ddfd 18 0x13a01380135020b02000a0130020c020b06]⟩,⟨2,0x65945459faf6ca17202dbe,0x1001001010021,[.raw 2 0x1f7ddfd 21 0x1380205300a22021f021e021d021802100a0b0f11]⟩,⟨2,0x941cc1e59c58baf560d7ba,0x1101001010021,[.raw 2 0x177ddfd 34 0x138020b0402ac3a193502f730192e012b0b296424322201821f0a1d01821405d517]⟩,⟨2,0x19e7cc8844e492ccd4e8e0,0x1101011020011,[.raw 2 0x1775ff5 12 0x138020b020706013a020a04]⟩,⟨2,0xd8f2eeffc47a477f553622,0x200111100,[.raw 2 0x3fff55f 23 0x13a02053805350a320a240a22041f040e020d0a0b0a13]⟩,⟨2,0x163db5245d392f66cfbe04,0x110011200111,[.raw 2 0x35f5fd5 29 0x19371935642d012b012903c22332225a1f1e1b1e0d320b01c817013202]⟩,⟨2,0x2a295d25b1d8b6eb42c00e,0x110011020111,[.raw 2 0x35f5fd5 19 0xa3a0536052d0a23021f021b060d0a0f013202]⟩,⟨2,0x53be76e2411a1abf8517ea,0x10011020111,[.raw 2 0x3df5fd5 27 0x193a0538053705350a30052d061f040e0a0d0a000f150132020b04]⟩,⟨2,0x1a089d517118c8eb513872,0x110110201110,[.raw 2 0x35d7f57 21 0x5300a22021f021e021d021802100a0b0f11013702]⟩,⟨2,0xee784773d4a0e211427f8,0x100211101,[.raw 2 0x3fdfd5d 14 0x13a020004013801300125020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t322.length) := [(0x1211aff85f557f570a27c98,13,13),(0x17012265b20e7989183f2c,13,18),(0x1c3d40d0824fcbf2c633b0,13,22),(0x29c22fce2541c211b4d358,14,22),(0x161535873b28caf4726ae0,14,39),(0x2bd11aadb9108c301ba580,15,15),(0x20f543e8654ba558205440,15,28),(0xc60e905d726ecc7a1cf404,15,31),(0x6b7817f630aa2fbd93a242,15,46),(0xff54b9fc01f6a1f886211a,15,50),(0x1298923a5e64e51d736b48,16,22),(0x180fa089bc1cc73533364c,18,25),(0x1ff783f990db1b5112178c,18,26),(0x205d480a70f893ca340dc34,18,58),(0x2076536f5a1fbabadde1138,20,48),(0x5f593385f234909d6f26a8,21,31),(0x56b6c791408f9bb4943f78,22,22),(0x929fca1f519d2e16ff47fa,22,49),(0xe6d098ff6b070decb47b7c,23,28),(0x20d5cd15587c6b48c3a0b84,23,48),(0x276737a5860eab4520f6476,23,55),(0xf2103a986393f915277b7c,23,58),(0xefb152b631b88a0305725c,24,48),(0x2c15bab27b4d20f5bd5e06,24,49),(0x157b20b26306846eead584a,24,55),(0x8f73f3b162dd58119072a0,25,25),(0x23e5b01aae39a910895f60,26,55),(0x1b6de5505b31b751278374,27,53),(0x2756c54065d1c11d9f96e04,27,55),(0x3693161c3e28c47a1ae36,28,38),(0x36937e3dac9df86d1bce94,28,45),(0x23e52e3703a6a17903b000,29,30),(0x8cd3280f8dfa42004e444c,29,32),(0x7102f4dffeca745c95d3e,29,39),(0x2232bde954ceae3dc1a2fd6,29,55),(0xd2646fb1a683c2e51b2ae4,29,57),(0x222da6844cff7f671c355f6,30,58),(0x22a991113df7f5db5ca3f58,31,31),(0x9fa5ad99a55269a44c53f0,31,32),(0x3cfbacad71ca268b26a892,31,41),(0x58b53c0e99fc0cc7b5230,31,43),(0xa050c986791fd1e270aa06,31,45),(0x177456963fc7798c061fd02,31,48),(0xb33d97d925abc15c42f562,31,49),(0x11b9d4e51c8b0ec281b43a,31,57),(0x2bc90c05487f210bbdb1aa,32,46),(0xcf92922471867cc6533f78,33,48),(0x4d21ca967d1269749e6564,34,38),(0x7f9b4b95b8ec1ad7cd3230,34,41),(0x59146c10f0cbb6d52ef3c8,34,43),(0x1a4911970d685428dddc60,35,38),(0x19b0215e03fcd05dd150a2,38,48),(0x2a18cac6f9e131b4ee68ae,38,50),(0x37a8e04c7c3b07dc0d60d,38,58),(0x9b0f3a12df3a2870d509,39,43),(0x1856f5a28d0a54ddb436d0,39,53),(0xd2ac31cc4eb6ab07f1100,39,55),(0x7141baa21f777ee979fb3,39,58),(0x42eaa8f451e539f1a2562,41,46),(0x1b30e9c9905a6562bad9a,41,48),(0x13c35a368dae9ef7de7e8b,41,50),(0x3dbf95e3fd434ce3ccbefa,41,58),(0x73ae88732e16a24b545f,42,43),(0x2a957eaae981a1f906b6c1,42,48),(0x13dcaadb2944cf0d22fa8b,42,53),(0xd581a566dfc66257a77ce,42,58),(0x972155c2b8c4743b41e8,43,50),(0x90930f203da8e188bf60f,43,53)]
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
theorem conclusion : AffineWireTree.Solves t322 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N322

namespace W113Vega13.C04.N323
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t323
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t323.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xf04416695e6ebc8570ac,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013a02]⟩,⟨2,0x3e8d44718c281a439a8,0x2110110101100,[.raw 2 0x35d775f 8 0x131020b04013802]⟩,⟨2,0x257c53ddd13e10dfabfe,0x1001102110000,[.raw 2 0x1f5f5ff 13 0x138012f012d01250209013602]⟩,⟨2,0xcf845346f1bf72c6bf0a,0x1001200111000,[.raw 2 0x1f7f57f 28 0x1320219371935642d012b0129322332225a1f1e1b1e0d320b01c817]⟩,⟨2,0x24c93ac672fec180d30c,0x1001000111200,[.raw 2 0x1f7f57f 28 0x1340219371935642d012b0129322332225a1f1e1b1e0d320b01c817]⟩,⟨2,0x11469c64a5ee9ba0c1fe,0x2111011000011,[.raw 2 0x3575ff5 6 0x13a02012c02]⟩,⟨2,0x1322d9621df582ae1b04,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13a0130012d020b08012802]⟩,⟨2,0x58788844ec7e21830160,0x10110101120,[.raw 2 0x3dd775f 38 0x3235019632048d3001af2d022b07294b28642201b41f321d321832141e1005bc1b0138020b04]⟩,⟨2,0x44c15760e860a387f7b6,0x1001001010021,[.raw 2 0x1f7ddfd 21 0x1380205300a22021f021e021d021802100a0b0f11]⟩,⟨2,0x2570177cdf3baaeb88f2,0x1101001010021,[.raw 2 0x177ddfd 38 0x138020b043235019632048d3001af2d022b07294b28642201b41f321d321832141e1005bc1b]⟩,⟨2,0x1efec6d0fd44d345f860,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x138020131020b04]⟩,⟨2,0x2114c50f527f8568fee4,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13a0130012d060128020b04]⟩,⟨2,0x2376a723c7ec28ca57a4,0x1010010200111,[.raw 2 0x1df7fd5 14 0x13a0130012d020008012f020b04]⟩,⟨2,0x769387789a968b2b3b6,0x110012001111,[.raw 2 0x35f7f55 13 0x136020138012f012d01250209]⟩,⟨2,0x652065063644a513c9ec,0x110211000111,[.raw 2 0x35f5fd5 28 0x19371935642d012b0129322332225a1f1e1b1e0d320b01c817013202]⟩,⟨2,0x15dc7dce4451e9965372,0x1110012000111,[.raw 2 0x15f7fd5 10 0x13a0136012d06012f02]⟩,⟨2,0x11c581d2a69a04629858,0x110110201110,[.raw 2 0x35d7f57 21 0x5300a22021f021e021d021802100a0b0f11013702]⟩,⟨2,0xc1cdd2b4593305db888,0x11011200011,[.raw 2 0x3d75ff5 14 0x13801360135022208012c020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t323.length) := [(0x18000924a7e0165b04094,0,15),(0x26fdc2592926fe4bb118c,0,23),(0x79e98640a74ca83b60c0,0,25),(0x4a42ca08700ae356e3d0,0,26),(0x56b00368388665575788,0,41),(0x5399ae135cc61708c60c,11,18),(0x18dac24c23a2696699b14,11,32),(0x1c4e5a53ad044d61b7da,11,42),(0x48602f7d014ae6840ea,11,43),(0xbce41613dfe6ee5508e8,13,13),(0x67e6a459ffb0b0cb47bc,13,48),(0x13cf9d2736a363aa9b9e4,13,54),(0x57f4066914fc77a88150,13,56),(0x1527b571ec26337874866,14,48),(0xb6270c2ae0b5779cd462,14,52),(0x15376489a8c00cc4bd528,15,34),(0x16f056b02b6660404c898,15,48),(0x249c889f95949b2f0a4aa,15,50),(0x814a0fa0a736e4c9a8c,18,18),(0x571fbb052529c210dc20,18,35),(0x8c75bd92e2f5a365bc82,18,47),(0xc20b3c4f5986f1603fd0,18,54),(0x5eb1d60ef0ec87897696,18,55),(0x146b1f57863dc05545ef0,22,48),(0x95f0b3950e9a9bff6d24,23,34),(0x6918feb15948cd8eb420,23,36),(0x172258d44fef9ab115166,23,48),(0x7db30359a54dde0f5910,24,50),(0x48b69b90d52c743ce41a,25,54),(0x191d7ecce32098cd99a2,25,55),(0x5ba4351a0b163459cf14,27,45),(0x2f68509d3b0c9c5f082,29,45),(0x565f4025f0ef2d1d3278,29,49),(0x2d77042bfe64d004616a,29,53),(0x3d61d9ad9ee80f03e15e,29,55),(0x4049a63d155c4e4174a4,29,57),(0x14a6b82264c6adf4e7b44,31,31),(0x66dc3d2e8893b068baa0,31,32),(0x2c9fa5d6f1a129d368adc,31,34),(0x1300611ebeaafd90da4,31,40),(0x2116caabb9f176db37e8c,31,45),(0x333d3d258e437d5bd1394,31,48),(0x36b9b2834a9f2bf3cde4,32,36),(0x80686509133e89ce8cae,32,47),(0x485954e941f5fd382448,32,50),(0x4a7ab2a94d50b64917d4,33,34),(0xd7aebf531702fd08c630,33,36),(0xa43653bdab7bc69c98a,33,48),(0x399812e0ad5458dc5012,34,38),(0x4704d7fd38241672a5f2,34,42),(0x2ca5a294d30596aedb4a,34,43),(0x4dd54023aa6593ab3b9e,35,43),(0x45f6dfce19774a3d54,39,43),(0x5d0b52bc8eef53cf365,39,45),(0xdaf552e0a5ea1d55e4f,39,52),(0x2c6e10ef206ebf9f33a3,41,48),(0xe656a49c843abdbdda,43,43),(0x578851b6ad7d350bd1c,43,45),(0x231db2565a44ff8bfe6,43,49),(0x225ef72e1ccb7dfbaa57,43,50),(0x13cdb26135a6d75c6176,43,53),(0x36620108b7bd83acb64a3,44,50),(0x64621218dfada2ad3dad,45,46),(0x895410399c31140db741,45,47),(0x7fcd324f80d1acd2a2e4,45,50),(0x34831c7493c1a4bbb0f79,46,55),(0xa0b81f98b566c3a3a39a,46,57),(0x77528c1cad2bc780df0,47,47),(0x2c170cb98f1a6e0e19486,47,53),(0x118b94d5420d2a44f2101,49,51),(0x3fcb0b5277c4f11f3032b,50,52),(0x528b13bb0695475983fe3,52,58),(0x2479a7bbc102c2989176,53,53),(0xe438dedade71a5bbe05,56,58)]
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
theorem conclusion : AffineWireTree.Solves t323 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N323

namespace W113Vega13.C04.N329
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t329
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t329.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x33b1da09d445a4daa4a1fc,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13202052d0a240a23041f041b020d0f0d]⟩,⟨2,0xc818ea745c0ff22403b6e2,0x1000210101100,[.raw 2 0x1ff775f 24 0x13a020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x57c57ef61e1d4c7fb52aae,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13702012f02]⟩,⟨2,0x355b7d20881117992a98f6,0x1101112000,[.raw 2 0x3f5d5ff 6 0x12f02013702]⟩,⟨2,0x1a6e85e770692d1e228722,0x1000100120100,[.raw 2 0x1fdf7df 21 0x12d02053905340530052f041f021d040d0a0b0a11]⟩,⟨2,0x48c285898cdc0406306c1c,0x1000100110200,[.raw 2 0x1fdf5ff 21 0x12d02053905340530052f041f021d040e0a0b0a11]⟩,⟨2,0xb9f1e3637284131023a4a8,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13a02482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117]⟩,⟨2,0x8329428a5189de605c2ff4,0x1001010121001,[.raw 2 0x1f7777d 23 0x139020d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0x15a85107889f4fce8a6db0,0x1110010001121,[.raw 2 0x15f7f5d 11 0x13702192f012b01291907]⟩,⟨2,0x1c40e00555f52179cda5a,0x1001000111200,[.raw 2 0x1f7f57f 17 0x13402052d0a240a23041f041b020d0f0d]⟩,⟨2,0x1d1cf296d8a2582e683d54,0x110101020110,[.raw 2 0x35ddfd7 23 0xd2b0129072602ac240a213c203c1d3c0d02c511013902]⟩,⟨2,0x1e5206f59f37455c771818,0x10010101120,[.raw 2 0x3df775f 36 0x1300203a93a3235192d112b02270a1f01c81d0a181417141301aa120a0e01b40d048d1b]⟩,⟨2,0x20320d805af6c5147d4,0x111001010211,[.raw 2 0x357ddf5 17 0x1939012b0c200c1d021a0c0e1e0d013a02]⟩,⟨2,0x202a367f17ed11ed8d7a44,0x111001210011,[.raw 2 0x357ddf5 31 0x482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117013a02]⟩,⟨2,0xb01517533d27950f350dc,0x1101101010021,[.raw 2 0x175ddfd 36 0x3a93a3235192d112b02270a1f01c81d0a181417141301aa120a0e01b40d048d1b013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t329.length) := [(0x1ae91fe69ee09117783db8,6,39),(0xf291b72c2aa7a9c6d4440,11,42),(0x34db23cc1a39d5a6506688,13,21),(0xa61929bbf08ea0742dfa8,13,23),(0x7003c00500005137586576,13,53),(0xe38e93328362ceba48574,14,14),(0x472fb695089cead65534fc,14,21),(0x10d6e62c58b8eafb10da00,14,25),(0xc6b9cb8c9d5e09191ee3c,14,39),(0xc7a856d843fae91bb8b04,15,31),(0xc0208e2cdf01c3f33ddbf8,15,35),(0x91a0e16f41ebaea805b92a,15,53),(0x19796119c4917e673b443c,16,32),(0x2c15841cdf3ce4f09ee02,17,43),(0x20abcedc70f466dde38354,18,32),(0x6c9d6b6f6be00c8e7d246,18,43),(0x2c3969365c51574f195038,20,32),(0x105aa8256f45fe87ad575f0,20,35),(0x4e1ff161f9dce144fbf366,20,48),(0xa93da32fed167c84898a,21,38),(0xdbccce1188b95593d2077c,21,53),(0x68e956fa2162456c828b5a,22,56),(0x445e0ed89b4e1c977fe050,23,25),(0xa9f0154b1ce13e1f22da2,23,48),(0x10b0d6d0ec1f580ba4f8ee,24,48),(0x13de5aa42a959f899c87fe8,26,35),(0x31edcd54311e57126b71b0,26,45),(0x590f59063cb0baae41bba8,26,48),(0x43988968414aec3fcbd34e,26,55),(0x141d4f23e906e8be7973a0,27,28),(0x7c29eb275ba17c2157bd6,27,42),(0x80bbdf7ef7d43140c3b044,27,45),(0x145db33a66bc5a1c40b6290,28,29),(0x5f63600f6c0db24e9e082,28,41),(0xe05512d9ff384ccfcc698,28,43),(0x216bfcb9e377a48513b51e,28,45),(0xd12dccbcd6eb41b1dfd9da,28,54),(0x1698631f8ac6e5027b56fa,28,56),(0xb7388b93f278bc5d9a510c,29,29),(0x9531518a20a52b35a77394,29,32),(0x19f6c626965b08f9ddec26,29,42),(0x214e87f17291e79a62e868,29,43),(0x360edf554bef93f664f5c0,30,53),(0x868ba12a722a8d31183632,30,55),(0x8aaa7758e6b53ebe504ee,31,41),(0x12b972455da43892d89bbda,31,48),(0x9725394aaf9b45339c48e4,32,33),(0x7fa7a10790194688c2f7c,32,39),(0x166ca81cecac447a16e3d90,33,35),(0x41d7ead44ac39319d0b176,35,38),(0x2c6b774c4f31fa27584492,35,39),(0x62287706eab7b2e08712f0,35,41),(0xca9e3a9803f6154378f62,35,42),(0x29c0f30dceab218dc1e800,38,40),(0xb8427cf2f05590900446c,38,45),(0x1fbe30b8fa346044e84f37,38,47),(0x9a1a6474e75eebd2c25a0,38,48),(0x3007e938d31864f30ffe13,38,52),(0x2024e957a428df36550574,38,58),(0xa442cc671fb881fb3221,39,43),(0x845267765352f5b4f677,39,47),(0x8574070a9f68efc506fa4,39,48),(0x3316c518eaf112dec660c,41,47),(0x9c1df3f9bb80da7f04252,41,48),(0x3dfda05da630c1d5c3b714,41,52),(0x8e8ca51305fa020c6478a,41,58),(0x11bbe100c2bfcef4c94bb,42,43),(0xf29d86397fc7c1dd9eaed,42,48),(0x199802574fac751144fd67,42,56),(0xcbf2ba1913d790efd6e9a,42,57),(0x16afad3273d46db82f0ae,43,43),(0x1cc3e9087f2704a656feaf,43,44),(0x8fb3d232f1da61c13a58d,43,45),(0x18d9ddb1f366f6dd9a57d0,43,50),(0xed2761882f9f670ac4bc3,43,52),(0x1623027b6e52722c5173237,53,53),(0x46e9672ba60872d01ccfa5,55,55)]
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
theorem conclusion : AffineWireTree.Solves t329 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N329

namespace W113Vega13.C04.N330
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t330
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t330.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x16f58ac3e63362d646b3315e,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013a02]⟩,⟨2,0x1604ba9fb104f33c39a3b86a,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13202052d0a240a23041f041b020d0f0d]⟩,⟨2,0x216e3d4ccdbc4c1244a73140,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013a020704]⟩,⟨2,0x1ead53595e0a27b0d1ab9fac,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13702012f02]⟩,⟨2,0xe798b60ebaf7d0ecdfd3f78,0x1001010121001,[.raw 2 0x1f7777d 23 0x139020d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0x6ea18cc2d2e0dff46b07a3c,0x1000100110200,[.raw 2 0x1fdf5ff 25 0x12d02053a05390537053405300a2f041f021b040e0a0b0f15]⟩,⟨2,0x69f750ae3760ff87162faae,0x1101112000,[.raw 2 0x3f5d5ff 6 0x12f02013702]⟩,⟨2,0x745855c5f1a468904a91408,0x110121100,[.raw 2 0x3fd775f 8 0x13802013a020c04]⟩,⟨2,0x36412369efcba3bc8bcfb74,0x110211000111,[.raw 2 0x35f5fd5 17 0x52d0a240a23041f041b020d0f0d013202]⟩,⟨2,0x6bbea88d66c1d716a9618a8,0x1111001020011,[.raw 2 0x157dff5 8 0x13a020c04013802]⟩,⟨2,0x1da71a8a3604eaf059dca4a,0x110101020110,[.raw 2 0x35ddfd7 23 0xd2b0129072602ac240a213c203c1d3c0d02c511013902]⟩,⟨2,0x31d17395dfe1b90f5ed3686,0x1101110020,[.raw 2 0x3f5d5ff 11 0x192f012b01291907013702]⟩,⟨2,0x280eb13ff4e352debadfc96,0x10010201110,[.raw 2 0x3df7f57 19 0x130020536052d021d021c02190212020e0a0f]⟩,⟨2,0x78cbdb5dbbe68f40d624646,0x10010101120,[.raw 2 0x3df775f 21 0x13002053605350532052f0a24041d0219040e0a11]⟩,⟨2,0x1cd2333df4bc671aa945ff6,0x1101101010021,[.raw 2 0x175ddfd 21 0x53605350532052f0a24041d0219040e0a11013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t330.length) := [(0x3e83f53b9fd04c7fcf05344,13,14),(0x3fa168b98d76ded4a3336cc,13,18),(0x1ba8e6b530e53ddae63ac58,13,25),(0x484b4e019d880e634634f06,13,52),(0xc1dc7117cf258df9a6b99fc,14,25),(0x31212225f000e218b1cc8d0,14,39),(0xc006a1bbf8b21fcc7642e96,14,50),(0x1d578c96a1dccfdb22c50b00,15,48),(0x211640ef3aa89d3fe6d82b48,15,53),(0xe7a6e2522378ff213229380,16,31),(0xe3c6782514e082f7cd7f14,16,45),(0xee439a122d9af857645da74,16,53),(0x4c40e70b4e4879f2a7f3a94c,17,45),(0x182ea6e2b95869fdc88e5a0,18,43),(0x56136feac9e9614b74da11e4,20,35),(0xddc988c144f5ca91eebbfe,21,50),(0x240f8dd7a2ab3d02a53e3a3e,21,55),(0x5d3a735239becff08ceb1c,22,45),(0xcff361451c28d5d7a1d0270,22,54),(0xed8efe1238efb30f7653054,22,55),(0x2935359ec3ab88a9b995b40,22,57),(0x5cb02fa9ca4db6da8761b90,23,23),(0xf1e97c772868b3a64af067c,23,25),(0x3eacc3abd4199d8d60499c0,23,49),(0x1186ab843a5f5fdb1cebf218,23,55),(0x2273823d50b5dab064579a0e,24,45),(0x3d6734858171df91da299526,24,48),(0x17d0d124e9002e9376c42598,25,50),(0x9ada157fd7d7fb822a30a36,25,53),(0x1d65270385e1f83c76c1b046,25,55),(0x19f234930b23e28085a828e4,26,45),(0x75676233000b054bf1decc8,26,48),(0x59e10856bb65ccfb31f3c00,26,49),(0x17e85ed7d8d1d46fbbdcf6,27,42),(0xe20d08489b50c36e61eb68a,27,48),(0x117393519a24c64c9e723178,28,29),(0x5fc75239c5ffad38ea23e530,28,54),(0x61db8b183b7357f694df792,28,56),(0x3245542f8e6daf9638691fd4,29,29),(0x45e6ba775b4aa67131e54c8,29,32),(0x3755b7e98832c6701cc25e2,29,42),(0x196d9e9050b13cdce720c110,30,31),(0x9282b6d533e2c9bd12627cc,31,32),(0x10c9813044c4a946fe96392,31,41),(0x100ff6738476718fc1364c5e,31,45),(0x4c4681398aee58dd75b15f4,32,32),(0x3a7883d60874da0d89b4d84,32,33),(0x5615d26cecb1b65424925e,32,43),(0x9129c6ccad4ec1b14b9d0e,33,45),(0x4ab4e6decf65a6a369ce21e4,33,48),(0x9a4bc9a8218efc2a2cd3b84,33,53),(0x1a1e3227af5894d78dd6f40,35,38),(0xb83394d6b116e0c6c659370,35,39),(0xae4de8bbd8e1cef845d8eec,35,41),(0x364d27c99bef40124981a6,36,38),(0x2fdc1c959dde049509be352,36,43),(0x49853c7825ee4fa2cb6c476,38,40),(0xdf2785cf502f3bc51194d9d,38,47),(0x12af9802812612436bdffb0,38,48),(0x7958294ab3c47b7afd9082e,38,50),(0xc8630e770a18cb02f5b8d2,38,57),(0x2e2b301fa54639b55ad2fc,39,43),(0x18d49b066e236bb60bf2637,39,45),(0x669e870dedf6e08e5620da7,39,52),(0x997152f77dc43db1ae346e,40,41),(0x1ea6ad93d8bdc1da0fb8829,41,47),(0x739ae3e6587bcbf33f80524,41,48),(0x5835f1f713d00766f2c06d7,41,57),(0x30c350e49f36fe0b88d0b3,42,43),(0x464b029053e51974ff15e74,42,45),(0x2680a1736c982e38b6f486b,42,48),(0x3e94939d57cd406994fea6c,42,54),(0x7752ded1eda729907c329ba,42,56),(0xfb470ccd96b239e9f8f348,43,45),(0x5d3a14fb73aabc6f572db0b,43,50),(0x3b1151749cca72ea667bfb,43,54),(0x3fc981acc3b7fa27b3475b6b,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 116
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
theorem conclusion : AffineWireTree.Solves t330 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N330

namespace W113Vega13.C04.N331
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t331
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t331.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x67e24,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13702012f02]⟩,⟨2,0x189a5,0x1001010111201,[.raw 2 0x1f7757d 8 0x133020004013902]⟩,⟨2,0x41a20,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13202052d0a240a23041f041b020d0f0d]⟩,⟨2,0x27739,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020139020004]⟩,⟨2,43294,0x110201000110,[.raw 2 0x35fdfd7 8 0x13902012e020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t331.length) := [(1979,0,0),(2828,0,1),(3049,0,2),(1806,0,3),(2673,0,4),(3318,0,5),(1572,0,6),(3083,0,7),(3419,0,8),(3755,0,9),(3307,0,10),(2867,0,11),(2090,0,12),(0x48db3e,0,54),(1325,1,1),(2907,1,2),(2578,1,3),(2985,1,4),(3236,1,5),(2946,1,6),(3057,1,7),(3129,1,8),(3391,1,9),(3071,1,10),(2733,1,11),(2270,1,12),(976,2,2),(3265,2,3),(2627,2,4),(3582,2,5),(4108,2,6),(3427,2,7),(3295,2,8),(2312,2,9),(2770,2,10),(2175,2,11),(3103,2,12),(0x318e01,2,48),(1379,3,3),(3426,3,4),(2740,3,5),(3735,3,6),(2920,3,7),(2626,3,8),(3649,3,9),(3146,3,10),(3075,3,11),(2310,3,12),(0x19cf1e,3,45),(1550,4,4),(2869,4,5),(3693,4,6),(3026,4,7),(2817,4,8),(2610,4,9),(2821,4,10),(2855,4,11),(3313,4,12),(1332,5,5),(1926,5,6),(2633,5,7),(2855,5,8),(3079,5,9),(2975,5,10),(3383,5,11),(3147,5,12),(1577,6,6),(2259,6,7),(2094,6,8),(3007,6,9),(2800,6,10),(3882,6,11),(3342,6,12),(1334,7,7),(2804,7,8),(3066,7,9),(2970,7,10),(3396,7,11),(3093,7,12),(1495,8,8),(3102,8,9),(3031,8,10),(3195,8,11),(2962,8,12),(926,9,9),(2598,9,10),(2740,9,11),(4101,9,12),(0x21e0e4,9,35),(1433,10,10),(2942,10,11),(3335,10,12),(1193,11,11),(2811,11,12),(0x69537,11,35),(0x58349b,11,57),(820,12,12),(0x4713b,13,22),(0x2974b,13,25),(0x42a99,13,26),(0x51df5,13,27),(0x20417,13,29),(11520,13,34),(0x10eb9e,13,40),(5392,13,42),(14229,13,43),(0x3620d,13,45),(0x59778,13,50),(0x900f6,13,52),(23589,14,25),(0x760bb,14,45),(0xac537,14,50),(0x1dec2,14,54),(0x2d9e7,16,48),(0x42540,21,54),(0x2886c,22,45),(0x1919d,22,48),(0x2805b,25,34),(0x79fa8,25,45),(0x4bef0,25,49),(57534,25,54),(0x103b28,25,55),(26297,26,48),(7778,27,35),(0x1fffa,27,45),(0x311e6,27,48),(0x2cfbe,29,34),(0x166aaf,29,35),(32278,29,37),(0x4c90f,29,45),(77066,29,49),(74192,29,54),(0x3c9eb,29,55),(0x4892f,31,45),(0xc18b0,31,48),(0x29a4e,32,48),(3259,33,48),(9946,34,43),(17998,34,48),(0xec5d1,34,50),(0x1d1e7e,34,53),(0x23fa55,35,35),(0x13409a,35,37),(65314,35,43),(0x85443,35,47),(0x226863,35,51),(0x9a74d,35,52),(0x22511a,36,36),(0xbd742,36,53),(0x1ffe46,36,55),(0x192e2d,37,50),(0xca92f,37,56),(11025,38,56),(0xc423a,40,54),(43633,42,48),(78751,43,45),(3506,43,48),(21231,43,49),(0x217f18,45,47),(0x2e23e,45,50),(0x399e1,47,56),(69307,48,54),(0xb02e2,48,55),(0x24010,49,50),(0xa79db,49,56),(73147,50,51),(0x3567fe,50,52),(0x1f5fa5,50,56),(0x100dfd,52,54),(0xf118c,52,56),(0xfce7f,53,55),(0xac3c6,54,57),(59920,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2524,![40,5,-6,-23,-15,12,-37,5,15,5,5,-5,-6]),(681,![22,10,-38,23,-15,15,27,14,11,-40,-11,-21,31]),(0x1a362,![2,-2,-2,3,4,1,-1,-1,0,-3,4,3,-3]),(1187,![12,20,24,21,1,-24,-33,-20,-13,-22,-10,26,40])]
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
theorem conclusion : AffineWireTree.Solves t331 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N331

namespace W113Vega13.C04.N332
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t332
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t332.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xfa321f40a3a299319e57648,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020138020704]⟩,⟨2,0x2c91e7fa55999349455c934,0x1001000111200,[.raw 2 0x1f7f57f 17 0x13402052d0a240a23041f041b020d0f0d]⟩,⟨2,0xf1a1a3c0d93c81c6dd259c,0x2110010001111,[.raw 2 0x35f7f55 12 0x137020138012f012d020708]⟩,⟨2,0x396bc8064bd7924406ff8e8,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13702012f02]⟩,⟨2,0x90b5ca3c87f616084d5a4b0,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13202052d0a240a23041f041b020d0f0d]⟩,⟨2,0x2e16b49507ceca6e22cd158,0x110211000111,[.raw 2 0x35f5fd5 17 0x52d0a240a23041f041b020d0f0d013202]⟩,⟨2,0xd323d42bf73c8e56564130,0x2111001000011,[.raw 2 0x357dff5 8 0x138020133022404]⟩,⟨2,0x38f3b04458a7abe3c6859cc,0x1100110201100,[.raw 2 0x17d7f5f 21 0x1360205380f300a2d0f280a23041d020e040d0f11]⟩,⟨2,0x3b176b6a1dfb85f04d8e5e4,0x1110010200110,[.raw 2 0x15f7fd7 21 0x5380f360f300a2d0a23041d020e040d0f11012802]⟩,⟨2,0x2f23e4380ed869f3a38b5a4,0x1010010200110,[.raw 2 0x1df7fd7 14 0x1380130012d0207080128020b04]⟩,⟨2,0x13b744b7923e296d12eb344,0x1010000200110,[.raw 2 0x1dfffd7 14 0x1380130012d060128020b020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t332.length) := [(0x9e68f051fce02fe81b90ec,0,39),(0x19b26c6d7f3a2c6fd8781f8,0,41),(0x913596f33d465b6a9056da8,13,13),(0x3f3f76d3b4834c788af2940,13,25),(0x25bd7e82b775bf2260d340,13,39),(0x4fee6edb346492e8239c7c4,13,47),(0x269fbb4df54f46ae677e89b4,13,48),(0xbac6d960b640039c193cd78,13,53),(0x105fdcadba904a397751780,13,56),(0xda1db45cdc9cbec8a3354f0,14,35),(0x58f2c9778edfa9b3db67988,14,56),(0x7f59b8cb522d9e7f286b468,15,34),(0xd4c0d26c9030b68468264d8,15,48),(0xf0abb5d4467c35ec1f34a14,16,53),(0xfe3cc6aaad90e3c3c244570,18,53),(0x1717cb7fbbb06cdb55f4d98,19,45),(0x39319d388aea76a27bc3704,20,45),(0xb47fbdf0d342639940e7f64,20,48),(0xb84db9685fe3f4f96dc08b0,21,48),(0x4dc1495568cf79310bcde4c,22,51),(0x177a9b8ab691d645f7621b0,23,23),(0x7512c8fff207b5232b0cd98,23,25),(0x116be60369d949a0c1a9e4d0,23,44),(0x35e791828d4ffed0644b5a4,23,45),(0x5f490cfdc767f2c7f81ecf4,24,48),(0x74bde12ad57c6c906cda710,25,31),(0x29553fb170159dc0256040,25,33),(0x2741908f812a5737be6894,25,38),(0x670f7f30b2cc5ec0da24e9c,25,49),(0x328879bff5e83e3eb948324,25,52),(0xc48b0778e4dedcf03b97d8c,25,56),(0x6ca5b25b6456b790e5e8572,26,50),(0x909b8ede663c77b649fdd0,26,55),(0x21970c485e171ce6d343ea0,27,27),(0x3e7aa9d5701499bef452788,27,34),(0xeed804f89189944572f380,27,48),(0x106fb58a91dbaf2a8aab34c0,27,54),(0x5ff7592badd6c48d3a0b30,28,28),(0x55e8c8b517062da241fdda0,29,29),(0x4cef9aa7f390e6443aac630,29,32),(0x30256a5e7f46a0115999e8,29,38),(0x35509e1c93362969ca73a4,29,41),(0x4623ddd7705961bfd4f140,29,42),(0xff38b83160281984bdfa48c,29,45),(0x738a535bd4e19c3f0fa5ac0,30,45),(0x84a71df32cc1a8827ba3d28,31,31),(0x5c55176a31bb371439001a0,31,32),(0x2ae11974296a74d6c971380,31,36),(0x28f20c815008ace6ab19f4,31,41),(0xab6cd45ec598836965fe3c0,31,45),(0x17d403c4159552bbcd38eea8,31,48),(0x9f6b518cc51811897bb54,32,41),(0x153ad4c07848853dd306f34c,32,54),(0xefd0a6e36e78c6816ef2b0,32,56),(0xf029b117a3d128b3f5a7bc8,33,36),(0x166c32ac2d03458dbc1c0914,33,48),(0x2ecc06b8a1876129200b9cc,33,54),(0x10f32a4e5c84ba877eb69a4,35,39),(0x2bbaee9de02087c0ec53aa4,35,42),(0x20c1cc3ab86269e1ba4c522,38,47),(0x88b408948b258028b04496,38,48),(0x29e75ec3a429200c7c38627,38,50),(0x28713bfdf523dad17897d72,38,56),(0x6e5de5b20c44071ebc073a,39,45),(0x17c486a47e21455c2c10648,39,52),(0xc56fc0dff747a205dd1f8c,40,41),(0x5a86ae75a15ddefcb7d9070,40,45),(0x32cb200f7916f38c6e2200,41,45),(0x2f5e3722c761d4829e02f5c,41,48),(0xafbc277b8c01a3dfcd319a,41,52),(0x72403df1bcd4e594d6bce2,41,53),(0x98fd3a8120363dc47d87c,43,43),(0x25ab099506d4b84294b599e,43,45),(0x16a7bc2a768ea5a95d2a142,43,46),(0x1b908c7fc8351ab9595e6fe,43,48),(0x10986a936544ab8c31917f8,43,54),(0x2fb9cb106fa4794b42ff8cc,43,56),(0x395b628bda4de365c8dbd10e,45,46),(0x8c08f3bd818d503b75c68cb,50,51),(0x561a5327d0cd73eeb9b8826,51,56),(0x17b9bc7c5a64dbd0acb7350a,53,56)]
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
theorem conclusion : AffineWireTree.Solves t332 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N332

namespace W113Vega13.C04.N334
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t334
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t334.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x18b9088b23a12a3c19ec,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13202052d0a240a23041f041b020d0f0d]⟩,⟨2,0x1c2e9e8d2c3a1c1f8fda,0x100111200,[.raw 2 0x3fdf57f 27 0x13802012a0329012703261e210a1f1e1a0a160a1201880e02d415]⟩,⟨2,0x341a9ea2de66a040b3aa,0x100121100,[.raw 2 0x3fdf75f 26 0x138020429012703261e210a1f1e1a0a160a120a0e7e0d02d415]⟩,⟨2,0x83054d428cf32c28338,0x1110010201111,[.raw 2 0x15f7f55 29 0x5360f350a3132230a22061f021c04160a10020e060d28003219013702]⟩,⟨2,0x74ab8861d8e04a7fa04,0x1110010201110,[.raw 2 0x15f7f57 12 0x13501300125060137020004]⟩,⟨2,0x53f544e3c565d39e28,0x110211000111,[.raw 2 0x35f5fd5 17 0x52d0a240a23041f041b020d0f0d013202]⟩,⟨2,0xad29fc49849490010a6,0x1101210001,[.raw 2 0x3f5ddfd 12 0x13702000401350130012506]⟩,⟨2,0x956d03945dfb94735c2,0x1001100211000,[.raw 2 0x1f5fd7f 17 0x13202052d0a242823041f041b020d0f0d]⟩,⟨2,0x1014993e64964e082e70,0x1010010201111,[.raw 2 0x1df7f55 12 0x130020c0200060137020b04]⟩,⟨2,0x13f2e435bf09fbdba8,0x1010010201110,[.raw 2 0x1df7f57 12 0x130020c040137020b020006]⟩,⟨2,0x88ac396f7ef8f4c5518,0x10010101120,[.raw 2 0x3df775f 31 0x130020a370f360a351932012b1e24041f0c1d0419021708120a0e080d2d1b]⟩,⟨2,0x6adb3cb406db06d310c,0x110011200111,[.raw 2 0x35f5fd5 17 0x52d0a242823041f041b020d0f0d013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t334.length) := [(0x355a632558b2c26972c,0,41),(0xb3e1e33db34485aeae0,13,13),(0x1a60adc46f85bc5ffc,13,16),(0x2f7a82a5cdcfd99af58,13,18),(0x33cea5d8c6f1b93a14,13,23),(0x1cd408d4d67f5249a25c,13,28),(0x14d93518ecbc9ccdd60c,13,31),(0x4ca3d5bfe62f8ea9b00,13,41),(0x88b1ed84f62ebbe230a,13,46),(0x89c65b3f7b0d65702be,13,48),(0x4584548652394b8e6c7a,13,50),(0x3384dcfc3009660f7c2,14,39),(0xb84052b6372d1f40c9c,15,29),(0x51cd1387046dbaedbe4,15,31),(0x375f5e22805362647fba,15,48),(0x1f7d703815932aa2be36,15,50),(0xabf028c7c5e5fc9418,15,53),(0x5e1303fd8100759af024,16,53),(0x9c0707e0d3ff7c33a50,18,25),(0xf030d57a9c1c429f382,18,45),(0x1dcce77b30bda850e34c,18,52),(0x1f32cb6a609d2e4bb29e,20,48),(0x78b923ac84a80581dec,21,31),(0x103096848c372d010120,22,22),(0x181cf5bfebd6a710efc4,22,48),(0xefe7cc8a7530dcaf2ba,22,53),(0x89ad6dae131974f5778,23,23),(0x61a88205898de7c5c34,23,25),(0x4620ba7bb8a8fea841dc,23,36),(0x1f162f64ad5db41ab214,24,36),(0x2ba9da2358292e916162,24,56),(0x1d7a5cee0cdd5b0d2500,25,50),(0x1ae0f0fc2b69e28da8dc,26,35),(0x6f6600b1b287de4822a4,26,36),(0x28401847ccd937b4079e,26,48),(0x21f79b8c0e74087891c,26,53),(0x3ce0c3f967afcd51a58,27,35),(0x90bc61fec37155ebe78,27,48),(0x9982b5c4c422ce6d104,27,56),(0x50377856ce6eb3f4280,28,28),(0x1ef881b1935b5927e5ec,28,35),(0x20f6d85f65b91f57db76,28,54),(0x1c4376d4d23b46b7f576,28,56),(0x21dffaa1c183f49c1a8,29,32),(0x6f732bc1d3ddcdb1630,29,45),(0xf791453515fa598e84c,29,54),(0x115134a22358a5d5c3fc,31,31),(0x39caea575eeeffc2c82c,31,32),(0x47e58f1e1ca8b8ba6de,31,41),(0x277802e9f5a2c34fec4,31,45),(0x82f1f4eb1fff165c208,31,48),(0x4801408b05eac0bf5ee4,31,49),(0x6292ab82fdf4be307d0,32,54),(0x27009fbe176ffc3f6840,32,56),(0x24b3c957c0a35053ec94,33,48),(0x4da1f6a87e94518e1e6,33,56),(0x8c4b3f439407f400cae,34,42),(0xde637ea285872df9914,35,38),(0xaac4613c5d86ea4b24a,36,41),(0x5d74be44f6d7786128,36,43),(0x907167aa24852241c4b,38,48),(0x12d94c4b6ad2ac793f89,38,50),(0x16a8d70a5defb1a4fca,38,53),(0x8c1c3ebca2010c16e92,38,54),(0x7caac98a57e1b9d8f27,38,55),(0x3e276e7faa46212f11f,40,45),(0xd4a3fcad4f245a3d35b,41,48),(0x36cbe0c76c40d7f5396,41,50),(0x16577707aafbef48f9e,41,53),(0xb89db28c4ac852dae3,41,54),(0x4823fe7cd8db1f2c39d,42,54),(0x60cb9a44bb5bda45a68,42,55),(0x2e687bd865899790,43,43),(0x2a04cefd87438e94be3,43,45),(0x28ddbda4079cf508758,43,48),(0x50425db7fb556ab9885,43,54),(0x6d0eb52b0494fe57adc,43,55),(0x10d2242aa04735d7f20,43,56),(0x35d5a79563888c80496b,45,47),(0x37f67a83e0314ab296ba,45,50)]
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
theorem conclusion : AffineWireTree.Solves t334 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N334

namespace W113Vega13.C04.N335
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t335
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t335.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x56945ccc1d2df49dab0b58,0x2010110101100,[.raw 2 0x3dd775f 10 0x1310201380137013506]⟩,⟨2,0x1b111b22ce63e5c25945bee,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13202052d0a240a23041f041b020d0f0d]⟩,⟨2,0x292fc602c110d0d880e8d60,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013802]⟩,⟨2,0xa50a18d76053026712e136,0x110211000111,[.raw 2 0x35f5fd5 17 0x52d0a240a23041f041b020d0f0d013202]⟩,⟨2,0x2d059c257a7abb32c6dfc8,0x1110010201111,[.raw 2 0x15f7f55 34 0x463819360191354631012a032902a2235a223a1f0a1c28160a10140f02a21b013702]⟩,⟨2,0x100de0ecaab2759a966f308,0x1110010201110,[.raw 2 0x15f7f57 25 0xa380536053505340a300a2302200610020d19130137020004]⟩,⟨2,0x21a1ab09db8ab4c58aca0c,0x1001000111200,[.raw 2 0x1f7f57f 17 0x13402052d0a240a23041f041b020d0f0d]⟩,⟨2,0xa2ff2bd8e918f5bd6d528e,0x1101001010021,[.raw 2 0x177ddfd 33 0x13801370135060a3714324b30192d0129052814221c1f061d06180a1402106419]⟩,⟨2,0x7e7fc89b323eaa2d2b002,0x10110101120,[.raw 2 0x3dd775f 33 0xa3714324b30192d0129052814221c1f061d06180a140210641901380137013506]⟩,⟨2,0x2bbba85036e2212af82854,0x1100110201100,[.raw 2 0x17d7f5f 16 0x136020138023701350130020a02000c]⟩,⟨2,0x1889f80a589a692761c07e,0x1101210001,[.raw 2 0x3f5ddfd 25 0x1370200040a380536053505340a300a2302200610020d1913]⟩,⟨2,0x124e07b553b1164a5ff6f4,0x2111011000011,[.raw 2 0x3575ff5 6 0x13802012c02]⟩,⟨2,0x615be4997d059b8caeb286,0x1010010200111,[.raw 2 0x1df7fd5 14 0x1380130012d020008012f020b04]⟩,⟨2,0x16449419ed9e659c7d6428,0x1100010201111,[.raw 2 0x17f7f55 18 0x138013701360135013002000c0137020a04]⟩,⟨2,0xc0a7f63f002465f22a2ae,0x1100010201110,[.raw 2 0x17f7f57 18 0x13801370136013501300a0137020a020006]⟩,⟨2,0x571e9c25e4ef6360500d1e,0x1010010200110,[.raw 2 0x1df7fd7 12 0x1380130012d060128020b04]⟩,⟨2,0x555e1f41d70d13104d544c,0x1101120000,[.raw 2 0x3f5d7ff 21 0x137020a350530021f0218020f040d0a0a0a000f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t335.length) := [(0x635889a5167a478c1447dc,0,41),(0x350936fe9952780f837c5a,0,42),(0x1aa7bd98978c8bf5fc5c200,13,13),(0x1b39ff6916e26f27d452004,13,18),(0x469159d99ca29975483768,13,22),(0xaafa8e050f5bc6aa33e4,13,28),(0x7dfc43ded56a4cb021ea7cc,13,48),(0x12b1c08b20bf94af26e8bf2,13,56),(0x15bebd28da3b460efa5568,14,35),(0x1af65ce994bac0e2b0e06c8,14,56),(0x1af8e130a822eefcf94814,15,28),(0x88a851ce8d7b3606f2d1f4,15,29),(0x4925bb54ef1c4323a49fc0,15,31),(0x28db558ffb89fd26a143f10,15,48),(0x3d13ca990a16a711d3b7528,16,53),(0x699e2f44d8c5998e9f42fe,18,51),(0xa1431b1bdf4e629daa7ea6,18,52),(0x1b351d83e0e95711a0c5f02,18,53),(0x20abc5eec64b19a208f83f8,20,45),(0x3b11fa58fe6cf67bc0ac8c6,20,48),(0xa77eeb9309e8253555228c,22,22),(0x724795c18e4d5873392962,22,53),(0x1521f821da8700a6bf0debc,23,23),(0x2c7d4977a05a2b41c0f71a6,23,45),(0x5c9f205c79faa18300e15c,23,48),(0x29a6441c289643b86c29c0,24,28),(0xe3f3d51a8e7bb5e8960c10,24,36),(0x7394a2eb48d701e20ebeac,24,48),(0xae417967ad62d53476a652,24,49),(0x1ec899b702786b36c29ecc,25,25),(0x4df6f0e4dab32177379164,25,53),(0x8cf76e0577e46472380a10,26,53),(0x15baf1151dae30cf3b69270,26,56),(0x25ecaf74671d3cd0d96a58,28,28),(0xa652fb812a796fece3da34,28,31),(0xf306c7a8c922e9559903b4,28,54),(0x949d39edcf5a3aa61be68,29,29),(0x376aad888afca24d7013c8,29,32),(0x1bfeb4fd9c8d6ad2b510d0,29,38),(0xe8cb9ee896a09bda9f630,29,41),(0x2f6fb24cde850dd80087702,29,45),(0x73001f0880257ef81e3202,29,55),(0x21c19f6151d3e8102354fcc,31,31),(0x10f65036445b76ccd38426c,31,32),(0x2a8a413d8d13e8c14ea570,31,41),(0x30bb44007da6abc93c30cb8,31,45),(0x5e14561eb796552b01e3cfe,31,48),(0x18800bdc2307e904a9ec12,32,53),(0x33fb0cd2a02515a69c56514,32,54),(0x16be6e38f970e720d96c9e0,33,48),(0x5183833b81699044b9976,34,38),(0x1a9b222e52d911a38a9896,34,42),(0x51a28010f3bea2411b16f4,35,38),(0x113c5c8076b52b469e8e06,36,41),(0x36598b428a727403020eb4,38,48),(0xa7de97282910c765c3e022,38,50),(0x599d627b5ba08dae96423d,38,56),(0x56c62896f1c056b012b98f,39,52),(0x1dd2660c4be2a0c4bc50fc,39,53),(0x1da9efb869b8acc20bc47f,39,55),(0x697190b830e96dfe17c357,41,48),(0x41a0918350739aed660fb5,41,53),(0x84c298465b69ccf837b87d,42,48),(0x5294e61a6009385a863858,42,54),(0x51a3881987214c8926a3b2,42,55),(0x70dbd1a37cb77333596b,43,43),(0x389529e99d24865831307c,43,45),(0x1dc931ea2f7685e17277b,43,50),(0x2cf91a1ab362115ad62127,43,54),(0x6172dbfc6111025f77cf47,43,56),(0x6226c25947fcbd8c7bb582f,45,46),(0x283dbfa2de5342fdaf683c3,45,50),(0x2b6221139e4bba3894790b2,46,49),(0x977df869b5f23f2339a2f1,53,53),(0x15e89acc2d76dc613cbd1ef,55,55)]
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
theorem conclusion : AffineWireTree.Solves t335 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N335

namespace W113Vega13.C04.N336
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t336.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x150e601b634a5c84ac8,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020136020b020706]⟩,⟨2,0x1f9b1d76a5f00d52052,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13202052d0a240a23041f041b020d0f0d]⟩,⟨2,0x8a6bfb9de85551cb06,0x1000110121100,[.raw 2 0x1fd775f 10 0x1330224040136020b04]⟩,⟨2,0xa7c6d0aa4e95ca068e,0x110211000111,[.raw 2 0x35f5fd5 17 0x52d0a240a23041f041b020d0f0d013202]⟩,⟨2,0x50045fd32a6004e95a,0x1001000111200,[.raw 2 0x1f7f57f 17 0x13402052d0a240a23041f041b020d0f0d]⟩,⟨2,0x5689f724bfb9d99098,0x1020110101100,[.raw 2 0x1fd775f 8 0x131020136020b04]⟩,⟨2,0x447d9e7f1a62181cd8,0x110011200111,[.raw 2 0x35f5fd5 17 0x52d0a242823041f041b020d0f0d013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t336.length) := [(0x3011665c0d78b67b9e0,0,7),(0x7fa54eba90b89655150,3,13),(0x20b68f2086a45d97d88,7,23),(0x366acff6ec0f6b1a80,7,28),(0xd4c6e0162476ec982b4,7,34),(0x18b67a84d0cfde66b8c,11,27),(0x4be9f33829cc33e826c,11,28),(0xe9267c3a1f104213b4,11,31),(0x8e7fa74ee854877ada,11,43),(0x9bced6db74f175937c6,11,45),(0x3be8951b0ae490a5ee8,11,54),(0x9d8e792cba47ce0648,13,13),(0x62e6c0f43f46f38154c,13,35),(0x194e3501e5e754f6d3c,13,36),(0x10b204b2cfbd1ed50e6,13,53),(0x6e733f0e2ac0031bb8,13,54),(0x716c0c402a3e6557ec,14,35),(0x3f01d16e1e898995a90,14,50),(0x985aeb513bd65b242,15,48),(0x11b25396b37bacafe4,16,35),(0xa855bb6c38ebf033dc,18,32),(0x220ab5cb45b077405cc,18,35),(0x29862bf40cec606f058,18,53),(0x19f8c0fd45b8c4c2bf8,21,35),(0x6c16086781294e6b1a8,22,35),(0x60199e1654b645bd00,22,47),(0x2c168572f52be67eb34,23,35),(0x226aee2500c07a0b6b8,23,36),(0xad875b565b05f4198c,23,53),(0x193f0925d53767a058c,24,34),(0x113d97b22c1f8fbe4d8,24,45),(0x1b281a34941f1057da0,24,48),(0x3b3377c4020ed5b118,25,28),(0x324aeffb694e5b4d550,25,36),(0xa17e8b9c295e735f30,25,48),(0x8873658f6b93490e7c,25,53),(0x7ca7621fb2faa8a040,26,36),(0x164a39bff5858c76a78,27,34),(0x9086a4256593ee1f18,28,29),(0x9a598b0825691c7e25c,28,36),(0x61b85da3ba4ddb7aa4,29,29),(0x1187dd89bad5183712e,29,47),(0x2c61c9c510d1e62fea,29,48),(0x1da2b8533119adb3790,31,31),(0x1faf1e710795b569b8,31,34),(0x1e035d612b383882c14,31,35),(0x42ed31a8450df31a464,31,36),(0x46fbd80e4d09e26d7ec,31,45),(0x7ba79d207a4e19e05c,31,47),(0x6bba160caf81515e61c,31,48),(0xf1835b7d4a79b2f158,32,36),(0x7ab15222e7345b708,32,39),(0x51ddf28277351b7a4,32,43),(0xb4b9ff782906633d94,32,53),(0x3e8e7cfe691370f712c,33,35),(0x1f4524899d6f464fa8c,33,48),(0x79cf3a4f23edacf6ca8,34,34),(0x187080218e8cd389666,34,40),(0x2e13aa6bb4b226940fe,34,45),(0x72cf45ba70e3d65e16,35,38),(0x9a85421e2ba7323662,35,39),(0x5967bc350b33a2954,35,49),(0x10d8bd9bd8a639c4c2,36,38),(0x122db8d6b798391976e,36,51),(0x2a5a6d0c363c8ee5b1,38,49),(0x54e4a25e6d4b609283,38,50),(0xac0c74efcafb2e4da,39,50),(0xee07a5a734550b77b,39,52),(0x28486084b1254bdf7b,39,53),(0x148754b496e8a38f8dc,40,47),(0x5209bc4cf53b7723fc,41,48),(0x1db2e5b4532f1d3836,42,47),(0x4937358a96533ed003,43,45),(0x4ebb657366fe8670c,43,47),(0x4a2562cee818559daca,45,48),(0x2a85ff66b1092b6564d,45,52),(0x4caec70831959b0a6b3,47,50),(0x338c32a8d87acfb6919,48,53),(0x66911b1ede5503a64ce,49,52),(0x3def8625963e6de4b04,49,53),(0xb6a3c22ee3cb94d0117,50,52),(0x40d326ffd8a46031c14,50,54),(0x2dca0e4c4a020d63ad7,53,53),(0x62978d27625788b022,53,54)]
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
theorem conclusion : AffineWireTree.Solves t336 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N336

namespace W113Vega13.C04.N339
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t339
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t339.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x63402,0x1001200111000,[.raw 2 0x1f7f57f 29 0x132024b364b3564344b2d032b062a02291e20018c1f1e1b3c0d03c217]⟩,⟨2,72504,0x1000200110100,[.raw 2 0x1fff5df 10 0x12d0201340209020306]⟩,⟨2,0x6fd6f,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020904]⟩,⟨2,4613,0x1001100211000,[.raw 2 0x1f5fd7f 27 0x13202643664357d34042b082a012905bc2328206e1f3c0d039015]⟩,⟨2,42204,0x1000100210100,[.raw 2 0x1fdfddf 12 0x12d02013402230209020308]⟩,⟨2,16054,0x110011200111,[.raw 2 0x35f5fd5 27 0x643664357d34042b082a012905bc2328206e1f3c0d039015013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t339.length) := [(18790,0,0),(37264,0,1),(37396,0,2),(37269,0,3),(37222,0,4),(37311,0,5),(36860,0,6),(37347,0,7),(37278,0,8),(37739,0,9),(37262,0,10),(37218,0,11),(36813,0,12),(0x48eef,0,32),(0x363aa2,0,44),(18536,1,1),(37089,1,2),(37370,1,3),(37369,1,4),(37392,1,5),(37405,1,6),(37273,1,7),(37393,1,8),(37293,1,9),(37215,1,10),(37227,1,11),(37369,1,12),(18553,2,2),(37323,2,3),(37378,2,4),(37363,2,5),(37356,2,6),(37292,2,7),(37366,2,8),(37398,2,9),(37214,2,10),(37234,2,11),(37248,2,12),(0x1b3668,3,3),(37280,3,4),(37207,3,5),(37285,3,6),(37250,3,7),(37218,3,8),(37197,3,9),(37278,3,10),(37294,3,11),(37324,3,12),(0x266a75,3,13),(44535,3,15),(0x68e5e,3,18),(0x9e3fe3,3,44),(0x2fe27,3,46),(0x174b31,3,50),(0x15a27a,3,54),(18627,4,4),(37266,4,5),(37260,4,6),(37248,4,7),(37235,4,8),(37158,4,9),(37286,4,10),(37244,4,11),(37282,4,12),(0x4525b7,4,35),(18605,5,5),(37219,5,6),(37256,5,7),(37211,5,8),(37284,5,9),(37269,5,10),(37282,5,11),(37227,5,12),(18783,6,6),(37176,6,7),(37232,6,8),(36744,6,9),(37260,6,10),(37271,6,11),(37718,6,12),(18655,7,7),(37259,7,8),(37400,7,9),(37290,7,10),(37308,7,11),(37172,7,12),(0x57a0e,7,48),(0x21c954,7,52),(18616,8,8),(37273,8,9),(37280,8,10),(37295,8,11),(37218,8,12),(19023,9,9),(37294,9,10),(37305,9,11),(36604,9,12),(0x7a7578,9,35),(0x4c5644,9,47),(18647,10,10),(37300,10,11),(37322,10,12),(0x1aa279,10,50),(18656,11,11),(37329,11,12),(0x36d90,11,13),(21496,11,16),(14503,11,20),(0x674a4,11,23),(0x346dc,11,28),(0x60808,11,29),(58007,11,30),(42098,11,33),(0x196dc,11,39),(0x1c0f5,11,49),(0x655c1e,11,52),(18927,12,12),(0xb4d035,12,35),(0x3b0cc,13,13),(0x6fdd4,13,34),(8411,13,46),(99251,13,48),(0x19b5a7,13,50),(0x170a8b,13,52),(0x46ea8,13,54),(0x1e5b0,14,50),(62164,14,54),(44688,17,35),(973,18,43),(0x3d2d6,18,54),(20363,20,35),(11493,22,48),(17988,22,50),(15381,23,35),(549,23,43),(0x38674,25,48),(25856,25,54),(0x910fa,26,35),(64476,27,48),(0xc0f4e,28,35),(0x524a7,28,48),(0x233ac,29,47),(0xb5f40,29,52),(12016,29,53),(0x8ed31,31,48),(0x4a597,31,52),(0x3a202,32,34),(0x49564,32,50),(0x20d73,32,52),(0x58166,33,35),(65810,34,43),(0x188126,35,44),(0x209ac1,35,51),(0x94a4c,36,53),(392,37,43),(31070,39,48),(39126,39,54),(1037,40,43),(453,43,47),(47676,43,50),(4231,43,52),(2397,43,54),(0x220288,44,50),(0x4f81a,45,49),(87545,47,47),(0x3eead0,47,52),(96104,47,54),(46862,48,48),(0x2c7032,48,52),(0x1bd492,50,50),(0x206f97,50,53),(0xb0237,50,54),(0x1133eb,51,52),(0x4f8bbe,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2452,![26,-4,2,-2,-3,2,-26,7,2,40,0,0,-34])]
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
theorem conclusion : AffineWireTree.Solves t339 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N339

namespace W113Vega13.C04.N340
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t340
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t340.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xc3cf9a71ef2a2bc,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020136020004]⟩,⟨2,0x25114ae45361874,0x1001020110100,[.raw 2 0x1f7f5df 8 0x135020134020304]⟩,⟨2,0x5f4767ff47cfe90,0x1001200111000,[.raw 2 0x1f7f57f 31 0x1320202ac3502de34192d012b0b2a6e210a2001821f0a1b0a0e320005a317]⟩,⟨2,0x4965cc6dd9386e0,0x1010010200110,[.raw 2 0x1df7fd7 14 0x1360130012d0200080128020b04]⟩,⟨2,0xa5cf972c651c18,0x1010010200111,[.raw 2 0x1df7fd5 14 0x1360130012d040008012f020b04]⟩,⟨2,0x265396095678f18,0x2111011000011,[.raw 2 0x3575ff5 8 0x136020004012c02]⟩,⟨2,0x3d510e89510bf14,0x110211000110,[.raw 2 0x35f5fd7 13 0x1934012b012619070132020004]⟩,⟨2,0x164fc9b36cbc51c,0x110211000111,[.raw 2 0x35f5fd5 31 0x2ac3502de34192d012b0b2a6e210a2001821f0a1b0a0e320005a317013202]⟩,⟨2,0xdc6368fd1696e8,0x1101211001,[.raw 2 0x3f5dd7d 14 0x1280201360130012d020b02000a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t340.length) := [(0x16a4bd561def768,0,15),(0x108049d700b3f568,0,26),(0x1fa50d62ea2d0e00,3,13),(0x12d33058020537f8,3,16),(0xfdc38e97f3a1640,3,33),(0x2ec7be0cb689818c,4,52),(0x1749a5f6efc2cf8,11,14),(0xb939ec0e024ad4,11,42),(0x7e16e683360bc68,11,52),(0x8f736b30979840,12,33),(0x67354660583550c,12,44),(0x838acd4ed3eb1d8,13,13),(0x1df6bfd6008ec484,13,35),(0x22a04f440c0206,13,43),(0x19569207cf724b00,13,50),(0x94fc2e0d4b329ac,13,54),(0x2ad4c54b6f143618,14,35),(0x99ec221302ee8,14,43),(0xa81a7592ef55608,15,48),(0x208e8e9f1f4f258,16,35),(0x5f66b880caef64,16,43),(0x98126c5e7e11a00,16,44),(0x23307d36a512ec,17,43),(0x798a3fb48197580,18,18),(0x118d5d61ebe2628,18,32),(0xbb44c684eda2240,18,35),(0x63fbb4d5838af8,18,44),(0xa1daba45971cb10,18,45),(0x224ab5561068fb4,20,48),(0x490f022ee2529fc,21,48),(0x21e24889e4a950,22,43),(0x3f94c08a3dbf5c0,22,51),(0x1c8889fef039eb8,23,48),(0x1a794af11ac733c,23,50),(0x408fcc62e079c7c,24,45),(0xc14b644ef573b8,24,50),(0x4282e9651cc8d54,25,48),(0x1ccdf65344b2494,25,50),(0x68907e51533f8,26,43),(0x7f02112343939c4,26,45),(0x462ae0d216f3cd4,26,48),(0x569a33321042570,26,52),(0x3a9f1dfdc988220,27,34),(0x4f6e9f32c8ca28,28,31),(0x1295eaea3ba3df3c,29,45),(0xa270e8162bfc20,31,31),(0x66c276b23a7b1d8,31,34),(0x56e6fcf9efed8b8,31,45),(0x9b6f53a12295480,31,48),(0x44d408c2f9dd44,31,52),(0x10a375a942cb04c0,32,34),(0x1c22e9ef9e7564,32,43),(0x35035010bf0188,32,49),(0xe9e69e68ae72b38,32,50),(0x94e636584de412c,32,52),(0x1262dc10cf3ba458,33,35),(0x4e63ff38dbe8aec,33,48),(0x196d0a7b5fb33fec,33,52),(0x37c8f02fad12818,33,54),(0x330f6ffd48c614,34,38),(0x2998a62726fb8be0,34,53),(0x10544bef9699b2,35,39),(0x1edd474686d5ec,35,43),(0x20d5176e6c576272,35,54),(0xb5d57a9c27360,38,48),(0x2227eae512d9d,39,43),(0x28c3430ea49a5d8,41,48),(0x876e6d48ee614,42,47),(0x1f2b3fad7b6aa,43,43),(0xe9ac018c418efc,43,44),(0x30b3937f10d69a,43,51),(0x153cbb0e86b8f9b,43,54),(0x8b76587730ae43c,44,44),(0x11bfd93ac612989a,45,46),(0x908d6f430ab2432,45,50),(0xac2daa05b9a5e54,47,47),(0x16c9815c538d9b2,47,52),(0x130250834178684,48,48),(0x24edda6e96390386,50,51),(0x1094213075025510,50,53),(0x1c84a1ebffdd6d0e,52,52),(0x34c5e3488d1b4b04,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 82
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
theorem conclusion : AffineWireTree.Solves t340 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N340

namespace W113Vega13.C04.N341
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t341
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t341.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x68d1d,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020904]⟩,⟨2,0x39818,0x110211000111,[.raw 2 0x35f5fd5 35 0x4a63402932d0b2b012a0a216e2001e61f01e61b7819780f6e0e04a6000b9119013202]⟩,⟨2,0x1fc37,0x1001020111100,[.raw 2 0x1f7f55f 6 0x13302013402]⟩,⟨2,0x320d5,0x1001200111000,[.raw 2 0x1f7f57f 35 0x1320204a63402932d0b2b012a0a216e2001e61f01e61b7819780f6e0e04a6000b9119]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t341.length) := [(4376,0,0),(8737,0,1),(8657,0,2),(8874,0,3),(8867,0,4),(8634,0,5),(8646,0,6),(0x1b3d2b,0,7),(8610,0,8),(8349,0,9),(8626,0,10),(0x27d0ca,0,11),(8988,0,12),(24917,0,38),(0x14bd94,0,47),(0xc5466,0,48),(0x657a45,0,52),(4367,1,1),(8746,1,2),(8601,1,3),(8616,1,4),(8610,1,5),(8815,1,6),(8806,1,7),(8688,1,8),(8572,1,9),(8703,1,10),(8735,1,11),(8683,1,12),(4402,2,2),(8528,2,3),(8478,2,4),(8643,2,5),(8728,2,6),(8607,2,7),(8718,2,8),(8864,2,9),(8754,2,10),(8737,2,11),(8536,2,12),(4469,3,3),(8924,3,4),(8669,3,5),(8757,3,6),(9012,3,7),(8638,3,8),(8177,3,9),(8617,3,10),(8689,3,11),(9089,3,12),(0x23b1fe,3,13),(0x28762a,3,35),(0x47dc06,3,45),(0xa4893,3,50),(0x465268,3,53),(4464,4,4),(8673,4,5),(8703,4,6),(8924,4,7),(8623,4,8),(8350,4,9),(8625,4,10),(8684,4,11),(9077,4,12),(0x2c7db,4,14),(0x200eed,4,35),(4383,5,5),(8659,5,6),(8574,5,7),(8748,5,8),(8928,5,9),(8734,5,10),(8697,5,11),(8582,5,12),(4241,6,6),(8527,6,7),(8643,6,8),(8845,6,9),(8720,6,10),(8673,6,11),(8726,6,12),(0xc3e86,6,53),(4403,7,7),(8576,7,8),(8298,7,9),(8627,7,10),(8673,7,11),(9151,7,12),(0x128e9f,7,48),(4353,8,8),(8892,8,9),(8716,8,10),(8678,8,11),(8544,8,12),(4687,9,9),(8753,9,10),(8658,9,11),(7855,9,12),(0x224eca,9,35),(4342,10,10),(8669,10,11),(8514,10,12),(4333,11,11),(8651,11,12),(0x117f33,11,14),(3536,11,27),(0x14fa3b,11,31),(0x104f3b,11,32),(0x137bd1,11,40),(91038,11,43),(0x159888,11,45),(0x1d943,11,48),(0x3d7287,11,52),(4689,12,12),(0x842ea9,12,35),(0x48f4e2,12,45),(0x182eb7,12,51),(0x19e4f,13,13),(71133,13,14),(41861,13,29),(75099,13,32),(0x14f426,13,35),(902,13,43),(0x3dc8e,13,47),(0x880c6,13,50),(0x32d61,13,51),(2394,14,43),(0x9b7d8,14,44),(0x5e9ac,14,48),(0xe2819,14,53),(0x80e06,15,35),(0x26293,16,35),(0x767dc,18,35),(0x53b09,18,53),(0x85b2c,22,35),(0x5363b,22,51),(0x4a45a,23,53),(13770,25,28),(10866,25,29),(0x4328d,25,48),(0x18108a,28,35),(86348,28,52),(0x494c1,29,50),(0x1d2b62,29,52),(0x14776a,31,48),(34108,31,52),(0x757d3,32,48),(0x1a0c17,32,50),(88329,32,52),(0x1f153,32,53),(49817,33,35),(4521,34,47),(0x1982d8,34,51),(0x37c8c,35,43),(0xcadc4,35,50),(4967,38,53),(0x45591,40,48),(0xd48f2,40,52),(9836,43,47),(12192,43,48),(42902,43,50),(27794,43,52),(0x2a75f2,44,53),(0xa7060,45,48),(79716,45,49),(3116,47,53),(0x300310,48,52),(0x41d17,49,51),(0xec451,50,50),(0x2461f7,50,51),(0x17f7b0,51,52),(0x54fc6,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1746,![17,3,-10,22,19,-9,-2,23,-9,-40,-6,0,39]),(34399,![4,0,0,1,-1,0,-1,4,0,3,-1,0,-1]),(0x20783,![0,2,0,2,1,-1,-4,-2,-1,3,1,0,2]),(246,![2,-19,2,-18,-6,10,40,25,10,-28,-7,0,-24])]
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
theorem conclusion : AffineWireTree.Solves t341 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N341

namespace W113Vega13.C04.N343
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t343.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4e9747b0d27e56c,0x1000200110100,[.raw 2 0x1fff5df 12 0x12d02013302090207020308]⟩,⟨2,0xbf8fa43f1d2260a,0x1001200111000,[.raw 2 0x1f7f57f 21 0x1320205330a2d0a23081f061b0219020f020d1911]⟩,⟨2,0x174d0687712f5400,0x1001210111000,[.raw 2 0x1f7757f 24 0x12e0201963301962d062b012a0a213c1f3c1c3c0e02c511]⟩,⟨2,0x19be766b798fdeea,0x100100211100,[.raw 2 0x37dfd5f 27 0x134020f330a320a3005250a230219041702160615020e040d1e17]⟩,⟨2,0xa7287fa93f67e8e,0x110211000111,[.raw 2 0x35f5fd5 21 0x5330a2d0a23081f061b0219020f020d1911013202]⟩,⟨2,0x9e5c028e6bbf8e6,0x1000100210100,[.raw 2 0x1fdfddf 14 0x12d02013302230209020702030a]⟩,⟨2,0xbb36e7fc71492d0,0x110201000111,[.raw 2 0x35fdfd5 24 0x1963301962d062b012a0a213c1f3c1c3c0e02c511012e02]⟩,⟨2,0x96617f43df16a5e,0x110201000110,[.raw 2 0x35fdfd7 13 0x1933012b01261907012e020004]⟩,⟨2,0x312715a141d2668,0x1001010110120,[.raw 2 0x1f775df 25 0xd2b0129072602ac220a1a3c193c183c0d02c5110133020304]⟩,⟨2,0x4b5c119d66108da,0x1011011200011,[.raw 2 0x1d75ff5 27 0xf330a320a3005250a230219041702160615020e040d1e17013402]⟩,⟨2,0x165f36308750de4,0x111011200011,[.raw 2 0x3575ff5 12 0x13302230209020708012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t343.length) := [(0x9fc0904e58928a0,0,23),(0x50130acde8d2671,0,41),(0x134c465d8eb8de9,0,42),(0x324430c9deb85700,0,49),(0x120c54fbd224305a6,0,51),(0xdf7d11c9cf271c0,3,15),(0x56222370f43c3664,3,18),(0x5f79a62cfea25a8,3,31),(0x3ef0fa18bddf86a8,3,33),(0x1c5a9ad59277f5136,3,44),(0x3924bd2cd0f9dc84,10,25),(0x17436de1c6cee742,13,13),(0x5ab1f8327e42788,13,16),(0x23fd58563c46ba0c,13,18),(0xfc12d8f0f8e3874,13,22),(0x8fb39f3b89c18c,13,25),(0x124fcdd59879fee4,13,32),(0xd6072ab1e3c84fe,13,33),(0x108a88f57bd5bb9,13,39),(0xa1e8c5dab4f2de,13,43),(0xe990df078be4e48,13,48),(0x2fa275af7ce9c58c,13,50),(0xe8e4c60a79ebeb1,13,51),(0x831f3ab3e86206,14,15),(0xd16f237c03d44b6,14,20),(0x73d3d4b92fb6a58,14,24),(0xd8edf52e4b8477,14,38),(0x6c34a526c7e750,14,41),(0x1c4dcca3cf8dd46,14,43),(0x13294ce82f39ce39,14,45),(0x5ba995283436b1d,14,50),(0x711c435ee80514a1,14,52),(0x16d193b898c95bcc,15,48),(0x1deea0a49b3f056,17,35),(0x3f3df1767bf44b46,21,35),(0x24f0d469a2c568d6,21,48),(0x84042171421ccc,22,23),(0x2c34075e300f5488,22,35),(0x188de3be07761cdc,22,40),(0xe804062748471dc,22,45),(0x1ef173cc8c004c9a,23,35),(0x5581b7a30767186,23,48),(0x4841216b08f3250,24,27),(0x148b26fbd73f2de0,24,28),(0x18eca2cc0b5e360,24,38),(0x13714abb4ae60b84,24,48),(0x4b48410d65e31894,24,50),(0x24db243079b065a8,24,51),(0x6664df94896f720,25,45),(0x24f0d469a2c568d6,25,47),(0x550412c7fc13de6,25,50),(0xef81153ed282338,26,48),(0x48f30355ff95c74,27,29),(0xcc3f05d05d7b0cc,27,48),(0x543b8c0ba566e64,29,29),(0x851477648ea1794,31,31),(0x375376f67c008c40,31,48),(0x7c0cd05721a498a,31,52),(0x66fb828b93d4624c,32,50),(0x97a199bb61aa9b42,32,51),(0x9bd119af3e5adbaa,33,35),(0x21f03d208df2448a,33,48),(0x447f9d447eb53b5e,33,51),(0x3df1ab3531ba482,35,38),(0x215a6198bbf9bab,35,39),(0x6e8bc4fe364975c,35,43),(0xb106b558c4a946ad,35,50),(0x3adfedc2f7bceea5,37,40),(0x577bc670623a437,38,48),(0x644e8ed037bdaf3,38,50),(0x2f72a55795442cb,38,52),(0x8aac0216012f0fbc,40,51),(0x36fb7777adc5098,41,48),(0x1d41ea12d99675,43,43),(0x1e09e6a411799e1,43,48),(0x826f2ccc93afb08,43,50),(0xaf7e2e639648dc2,43,51),(0x17288c413f7caa0,43,52),(0x776f8b1ba06b1137,45,50),(0x12052a2fa5055cafb,52,52)]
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
theorem conclusion : AffineWireTree.Solves t343 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N343

namespace W113Vega13.C04.N344
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t344.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x312893b89d31ae12726c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020134020b04]⟩,⟨2,0x11276a7f30019e88468,0x2100100111100,[.raw 2 0x37df55f 8 0x12c020b04013402]⟩,⟨2,0x850ee0f09af3ddc11d4,0x1001210111001,[.raw 2 0x1f7757d 13 0x12e0200041933012b01261907]⟩,⟨2,0xda98a162d4695e4c36,0x110211000111,[.raw 2 0x35f5fd5 21 0x5330a2d0a23081f061b0219020f020d1911013202]⟩,⟨2,0x26b045461e839391dd8,0x1001200111000,[.raw 2 0x1f7f57f 21 0x1320205330a2d0a23081f061b0219020f020d1911]⟩,⟨2,0xd3a74be69ba864ced46,0x2111011000011,[.raw 2 0x3575ff5 8 0x134020b04012c02]⟩,⟨2,0x176763ab98540100f98,0x111211001011,[.raw 2 0x3575f75 12 0x13302090207020308012d02]⟩,⟨2,0xb35edec0cdc2265d634,0x1001010110120,[.raw 2 0x1f775df 25 0xd2b0129072602ac220a1a3c193c183c0d02c5110133020304]⟩,⟨2,0xd8dac1f6cff746cbaaa,0x110201000111,[.raw 2 0x35fdfd5 24 0x1963301962d062b012a0a213c1f3c1c3c0e02c511012e02]⟩,⟨2,0x71adf271f9ab32ce8aa,0x110201000110,[.raw 2 0x35fdfd7 13 0x1933012b01261907012e020004]⟩,⟨2,0x32832185210b5da656e,0x111201000011,[.raw 2 0x357dff5 10 0x133020904012c020704]⟩,⟨2,0x2bc1a2bf15e0469a67e,0x111201001011,[.raw 2 0x357df75 12 0x1330209020306012d020704]⟩,⟨2,0x53c1339487f6ee8fb02,0x110101001021,[.raw 2 0x35ddf7d 25 0x1330203040d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x3d8a78b8089f3edc80a,0x1101211001,[.raw 2 0x3f5dd7d 12 0x1280201340130012d040b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t344.length) := [(0xcd89d30daf6c364d6a4,0,28),(0x3c713014842cdfdac3c,0,42),(0x4f8170cd4f591db79754,3,13),(0x66daa1d880853b13414,3,14),(0x22148abc511b96662774,3,17),(0x70bd466ebd7afa2ff60,3,33),(0x3e95d698e21f12a641c,3,38),(0xcdf6e37ab5f4b2a3d60,11,14),(0x2331c2a51046c1daa0,11,15),(0xbe1f42fbded61c1514c,11,17),(0x12951a03fec5eac253c,11,22),(0xa29deb654f91ae860a8,11,26),(0x63652d8775f20cdcbe7c,11,33),(0x483da40a04d3c686a60,11,38),(0x2f43bb8b8a8e761421e,11,43),(0x169d66510fd3517d3a1c,13,13),(0x835f49b7e20fe3d6ab0,13,18),(0x316f9bb0e9bb4fa2a5bc,13,35),(0x24569371c366367e1d70,13,48),(0x2be4f1369fe6508efef4,13,50),(0x1d9bc87c8df8e534ba10,13,51),(0x1bd7fcfb93e98c3ed8b6,13,52),(0x4fc6cf8cb210e80c724,14,14),(0x5455b36f388278f4e34,14,18),(0x5383dbb4f69936782840,14,35),(0x706d45083047ed7ef0,14,43),(0x76c1812fac274fec354,15,15),(0x74fd6a5155d48b8a99c,15,35),(0x2a46ea8607e60a93bc8,15,48),(0x875a8212ddc78ee70a4,16,32),(0x2a36121f0ff36767a60,18,32),(0x1c44827a148429af4cd0,19,35),(0x16ba3a30892473d65ab8,22,31),(0x598a8baa9472b74fc328,22,35),(0xa3b5dc0ac01d8ef941e,23,50),(0x212f0ab0323ee3c373dc,24,24),(0x2c8a6f1c3b5bc238f7e8,24,45),(0x2173ad67f82f5f5e78d4,24,48),(0xfdd97abee40a48f358c,24,49),(0x2acd3ca799dc1d4a7ef4,24,50),(0x7f1b7bb637df6bb95fb0,24,51),(0xb980a18bc3959d2129c,25,28),(0xc351a534599efefab50,25,29),(0x7ef270eccf6bed2e480,25,48),(0x8444dcd6f876e9879bc,25,50),(0x2a90c3fb2c8d964a9c08,26,35),(0x223439bf18453acaf74c,26,50),(0x3b80c3c359f32060bfc,27,27),(0xdbed1061fbdd8e3bd8c,27,47),(0x292d5c70df63d484e78,27,48),(0xa9339f8d321e2a0cf7e,29,45),(0x642f0ad7e936ee9edb6,29,47),(0x4dd60e642ada95ac400,29,51),(0x96c5177757abf99faa,30,45),(0xc6430ac5a9cdee7937a,31,48),(0x244e07668f79afbcbe,32,39),(0x4c8fffa4e08050a14532,32,46),(0x1e151606ebb3662740f2,32,50),(0x88d6c37f587bd10d92fe,32,51),(0x1306dff47312e7adf86c,33,35),(0x1ebcf45b7ffc553a8656,33,48),(0x20a7336847ec41425418,33,50),(0x50173d963495763a6030,33,51),(0xfba5a26b0531e09ecca,35,38),(0xed10eda7a6ddf8b2f3c,35,41),(0xe10d1991bc385d9704a,35,43),(0x18210b0db8a85b6e2a,38,43),(0x334ed5cf803bbc82033,38,47),(0x2f1e8cd41a6d107445a,38,48),(0x2a2381c51d0c362414,39,43),(0x22cefbc04bc43ed2cc,43,43),(0x1370f50d455750f3197,43,45),(0x17a1ddc5c5473b0a10f,43,48),(0x2b904db3151ec586b4f,43,50),(0x8de0af5acad9139991e,43,51),(0xcab26be90b2382d75fe,45,46),(0x10331be7c71910ff02a8,45,47),(0xeeb64d936a9f94c257c,47,47)]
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
theorem conclusion : AffineWireTree.Solves t344 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N344

namespace W113Vega13.C04.N349
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t349
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t349.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x11e41116,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13402012f02]⟩,⟨2,0xcc392b,0x1112010000111,[.raw 2 0x15f7fd5 8 0x133020b04012f02]⟩,⟨2,0x15979bbd,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0xd8698ac,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013202]⟩,⟨2,0x5cc4b56,0x10010201110,[.raw 2 0x3df7f57 39 0x1300207843607842d442a07264621049c1d01b41c461a01b41901b41708fe126e0e460d1dbf1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t349.length) := [(0x6cd0d,0,0),(0xd9dc3,0,1),(0xd9e26,0,2),(0xd9b96,0,3),(0xd9f55,0,4),(0xd9862,0,5),(0xd9ab2,0,6),(0xd9dc6,0,7),(0xd9f47,0,8),(0xd99d5,0,9),(0xd9d34,0,10),(0xd9e95,0,11),(0xd9c74,0,12),(0x541aa2d,0,39),(0x6cf11,1,1),(0xd9d4f,1,2),(0xd9b67,1,3),(0xd9dc2,1,4),(0xd9a7b,1,5),(0xd9ad1,1,6),(0xd9d38,1,7),(0xd9ce1,1,8),(0xd9a3a,1,9),(0xd9c73,1,10),(0xd9ba2,1,11),(0xd9f60,1,12),(0x6cfcf,2,2),(0xd9b0a,2,3),(0xd9947,2,4),(0xd9cc6,2,5),(0xd9cf2,2,6),(0xd9ace,2,7),(0xd994a,2,8),(0xd9d6f,2,9),(0xd9bdc,2,10),(0xd9db0,2,11),(0xd9eb1,2,12),(0x6d286,3,3),(0xda075,3,4),(0xda09c,3,5),(0xd9d94,3,6),(0xd964b,3,7),(0xd984a,3,8),(0xda05c,3,9),(0xd9b6e,3,10),(0xd9d02,3,11),(0xd9c0a,3,12),(0x118332013,3,36),(0x9d6c14d0,3,45),(0x6d0df,4,4),(0xd9d9d,4,5),(0xd9aa1,4,6),(0xd9ba9,4,7),(0xd9bfa,4,8),(0xd9a5c,4,9),(0xd9c35,4,10),(0xd98f8,4,11),(0xd9f91,4,12),(0x6cfda,5,5),(0xd9c3c,5,6),(0xd9881,5,7),(0xd9cbd,5,8),(0xda0b1,5,9),(0xd9d3c,5,10),(0xda22a,5,11),(0xd9772,5,12),(0x6cfbf,6,6),(0xd9d6e,6,7),(0xd9d0f,6,8),(0xd9e2b,6,9),(0xd9ca2,6,10),(0xd9cb1,6,11),(0xd9aea,6,12),(0x6d26b,7,7),(0xda1d7,7,8),(0xd98ad,7,9),(0xd9d6d,7,10),(0xd97f5,7,11),(0xd9d97,7,12),(0x6d03d,8,8),(0xd99ec,8,9),(0xd9d12,8,10),(0xd9763,8,11),(0xd9bfd,8,12),(0x38e942eb,8,48),(0x6d153,9,9),(0xd9c57,9,10),(0xda0f2,9,11),(0xd98f5,9,12),(0x6ce82,10,10),(0xd9c1f,10,11),(0xd9c2f,10,12),(0x6d00f,11,11),(0xd9c01,11,12),(0xf0b421d,11,50),(0x6282fdc2,11,51),(0x6d08e,12,12),(0xe4580ca3,12,47),(0x12a385041,12,54),(0x8c4fff,13,23),(0x2fda539a,13,34),(0x3cb56da,13,40),(0x9370cc,13,43),(0x2de5bd11,13,47),(0x1b389627,13,51),(0x19e8cc87,14,48),(0x50645b9,15,48),(0x16c1032c,16,40),(0x714748,16,43),(0x1871fc50,16,47),(0x10c7c8ba,16,51),(0x8cb4add,16,54),(0x430cb7,17,48),(0x2bc1287,18,29),(0x123addc7,20,48),(0x8c2887a,24,48),(0x813891b,25,45),(0x125bba0f,25,53),(0xabe1e8,25,54),(0x2386c892,26,36),(0x1bf5fbee,28,46),(0x14347c9e,29,35),(0x65494778,29,36),(0xbc78c9,29,42),(0x6e0a2f6,29,45),(0x41ae0c7,29,49),(0x13131d99,29,50),(0x15455414,29,54),(0x11f7327,31,48),(0xa6859d7,32,46),(0xd5dc439,33,48),(0x4004c4d,34,43),(0x79159cfa,34,52),(0x1cead54a,34,53),(0x55a4f32a,34,54),(0x5db7bc6d,35,46),(0x12c8ad7e,35,54),(0x5e88c09a,36,40),(0x27c392e,36,43),(0x8424b94a,36,48),(0x98cacf03,36,52),(0xd7a5c605,36,54),(0x221424a,37,43),(0x655f15f8,37,47),(0x252b9af,38,48),(0xbb6628,39,50),(0x16792c,39,51),(0x1ac3990,39,52),(0x63a9f6,39,54),(0x13ab7835,40,46),(0x5532552,41,52),(0x679e0d,43,45),(0xbd3b5,43,48),(0x23a5157,43,53),(0x89531e,43,54),(0x31922f1a,45,46),(0x78f5e4a4,45,47),(0x117fa5d9,45,48),(0x25411110,45,54),(0x2e246b0c,46,47),(0x107dfab0,46,50),(0x14871953,46,51),(0x1bc00d02,47,47),(0x42aff36,47,53),(0x5a0d1db0,47,54),(0xf853472,48,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7073a,![4,17,6,15,29,11,-20,-40,-23,-5,-9,6,10]),(0xc4bd8,![40,2,-24,-8,-9,29,-4,9,-12,3,-4,-31,18]),(0x1583f4,![13,19,15,-40,-2,-15,-17,3,5,-29,4,6,8]),(0x299b6,![8,0,-24,20,35,-25,1,25,23,-35,3,-40,20]),(0x103392,![32,8,-5,-14,1,15,-7,7,-33,6,-19,-9,40]),(0x3337c1,![2,6,-12,40,32,-4,-12,-8,-4,-7,-2,-13,22]),(0xc145d,![38,14,-30,-37,2,13,-24,40,14,-12,0,-37,19]),(0x19494f,![3,17,32,-13,-10,-31,-1,4,-28,-7,-9,3,40]),(0x128250,![7,-4,-2,32,11,33,-16,-40,-31,22,0,27,-1]),(0x1012bf,![7,14,17,-40,-15,7,-2,-10,-17,3,-6,9,-4]),(0x58ad41,![4,-4,5,5,-4,-2,-5,19,-22,6,-10,-5,40])]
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
theorem conclusion : AffineWireTree.Solves t349 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N349

namespace W113Vega13.C04.N351
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t351
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t351.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x5403b,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13402012f02]⟩,⟨2,0x7bd13,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,10450,0x1000200110100,[.raw 2 0x1fff5df 12 0x12d0201360132012e020b08]⟩,⟨2,22177,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13302012f020b04]⟩,⟨2,0x1c57f,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202012f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t351.length) := [(3788,0,0),(7527,0,1),(7499,0,2),(7731,0,3),(7496,0,4),(7646,0,5),(7618,0,6),(7582,0,7),(7529,0,8),(7642,0,9),(7571,0,10),(7537,0,11),(7641,0,12),(0x149503,0,13),(12375,0,39),(0x49565,0,54),(0x25b540,0,55),(3914,1,1),(7907,1,2),(7215,1,3),(7545,1,4),(7586,1,5),(7251,1,6),(7581,1,7),(7553,1,8),(7409,1,9),(7232,1,10),(7510,1,11),(7860,1,12),(4045,2,2),(6936,2,3),(7659,2,4),(7546,2,5),(7063,2,6),(7605,2,7),(7561,2,8),(7266,2,9),(7071,2,10),(7529,2,11),(7934,2,12),(4227,3,3),(7485,3,4),(7504,3,5),(8253,3,6),(7445,3,7),(7539,3,8),(7902,3,9),(8331,3,10),(7549,3,11),(6858,3,12),(0x902d2,3,53),(3788,4,4),(7640,4,5),(7454,4,6),(7638,4,7),(7568,4,8),(7537,4,9),(7433,4,10),(7569,4,11),(7753,4,12),(0x302ebf,4,36),(3768,5,5),(7568,5,6),(7548,5,7),(7537,5,8),(7569,5,9),(7550,5,10),(7584,5,11),(7573,5,12),(4056,6,6),(7518,6,7),(7626,6,8),(7859,6,9),(8165,6,10),(7603,6,11),(7081,6,12),(3788,7,7),(7598,7,8),(7541,7,9),(7503,7,10),(7603,7,11),(7597,7,12),(0x1699d4,7,45),(0x40528,7,54),(3794,8,8),(7580,8,9),(7648,8,10),(7636,8,11),(7521,8,12),(3870,9,9),(7862,9,10),(7594,9,11),(7350,9,12),(4114,10,10),(7614,10,11),(6964,10,12),(3824,11,11),(7574,11,12),(4602,11,43),(0x1b6203,11,52),(4052,12,12),(65869,13,24),(8646,13,25),(0xff8cb,13,34),(0x4caae,13,40),(11781,13,43),(0x1b1e4,13,45),(0x3c668,13,46),(87622,14,48),(0xc9b16,14,50),(0xa9554,24,36),(0xa611d,24,48),(0x16f5a0,25,35),(0x1c33f,25,45),(28905,25,51),(0xf4cd8,25,52),(0x77404,25,53),(0x1ef9c3,26,36),(0x387e6,26,37),(0x23bdf,26,53),(0x1e0f9,26,54),(7943,27,48),(0xf00a5,28,48),(0x9dd86,28,55),(0x11492d,29,36),(32818,29,37),(5718,29,39),(0x21aba,29,47),(23746,29,54),(0xc20a5,31,48),(0x53fc4,32,48),(0x1375c7,32,55),(0xb5fe8,34,36),(21868,34,43),(0x19edb0,34,52),(0xc428c,34,54),(25394,35,37),(93415,35,43),(0xda722,35,46),(0x2a27db,35,55),(87582,36,40),(0xafe69,36,47),(43643,37,40),(3342,37,43),(0x16b5a3,37,47),(49635,39,50),(27083,42,50),(31006,43,45),(9821,43,48),(8188,43,52),(51039,43,53),(0x2a1e7,43,55),(41566,45,45),(0x11a07a,45,47),(0x1ce446,45,48),(0x3dc541,45,50),(0x1103c1,46,47),(0x129b2e,47,53),(0x24184,48,49),(0x3e98a3,48,50),(0x155eaf,48,51),(0x4cc820,50,50),(0x5afe23,50,54),(0x354b75,50,55),(0x40edd,51,52),(16775,51,54),(0x117518,51,55),(0xb81aa,52,52),(0x23d0f,52,54),(0x9dacd,52,55),(0xe074d,53,53),(0x78c29,53,55),(0x100f9c,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3cae8,![1,0,0,-1,-4,1,-2,1,2,4,0,1,-1]),(75130,![3,2,-4,0,2,1,-4,1,3,-3,2,-1,-1]),(171,![40,31,-24,18,-8,7,6,-22,-32,22,-21,-23,27]),(874,![3,-17,-26,40,-6,-1,29,-4,1,14,33,-1,-30])]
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
theorem conclusion : AffineWireTree.Solves t351 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N351

namespace W113Vega13.C04.N354
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t354
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t354.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3823b83ba4de8a0c1c2acc88,0x1000210101100,[.raw 2 0x1ff775f 24 0x139020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x1f40289e80b361817f86f1c,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d0201340132012f020908]⟩,⟨2,0xa914f5afbc806d7ff419e6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x7b1176f45c7c5973db8ca0e,0x1110010001121,[.raw 2 0x15f7f5d 11 0x13402192f012b01291907]⟩,⟨2,0x121d64faf1c2ee86d17b8a92,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13302012f020b04]⟩,⟨2,0x7aa39c3e46b260744e0ae28,0x1010010200111,[.raw 2 0x1df7fd5 38 0x29339079d3702933606d2347d33079d2d032a252909e22305bc2201b4160def17012f020b04]⟩,⟨2,0x1972b551115a8645e339cc6,0x1110010001211,[.raw 2 0x15f7f75 37 0x1340202de3805bc2f02f72d112b0226058a2301821d1e1c0a1b1419018c18018c0e05ee19]⟩,⟨2,0x2b2ae1ddc587cc47a0a7dc0,0x1000200110100,[.raw 2 0x1fff5df 12 0x12d0201360132012e020b08]⟩,⟨2,0xe05ec8238a46da951f59dea,0x10012000111,[.raw 2 0x3df7fd5 10 0x13702012f020c020b06]⟩,⟨2,0x1631c0631c74f85a7146bac,0x111211001011,[.raw 2 0x3575f75 12 0x1360132012e020b08012d02]⟩,⟨2,0x22cbbcfad5815fa13e33f7c,0x11211001011,[.raw 2 0x3d75f75 12 0x1360132012e06012d020b04]⟩,⟨2,0x6256846bec49cd4dbfc4f4a,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020132020c04]⟩,⟨2,0xdc43df2479e2d991aabbf76,0x1000100210100,[.raw 2 0x1fdfddf 14 0x12d0201360132012e0223020b0a]⟩,⟨2,0x93e4441891aa998cb243744,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13902482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x24984678e203e5284d56146,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013902]⟩,⟨2,0x71ffbf24375a626a24e79b4,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013902]⟩,⟨2,0x2e8b004cc7c2df38bc49010,0x10021000111,[.raw 2 0x3dfdfd5 8 0x13702012e020b04]⟩,⟨2,0x4dae854d8f18c4c30b7cb6e,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202012e02]⟩,⟨2,0x527682d01b809d3166af9d2,0x110201000111,[.raw 2 0x35fdfd5 12 0x1360132012d020b08012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t354.length) := [(0xd4db969bf9ea6356efe9b44,0,41),(0x3998ac25ee3b55df2a926ee,11,39),(0x2139851c93c714c12bd732c,11,43),(0xd82e3d5251585449400b720,13,14),(0x1a61bd1b22dda664e5e69110,13,18),(0x6d8113bcd3218d82028ea4c,13,32),(0x18fc0b6c7b5d30d19a902c0,13,43),(0x16fdaf150c81a059966136b2,13,55),(0x1d35ac1b29d7487644c696c,14,43),(0x1f5bc50f6b38a231d60f09e,14,52),(0x439e468fe3616d5078c875c,14,55),(0x2b218a87cd16b90527035e8,15,45),(0xf93c98edf014186aa37d7c,15,52),(0x62790227651dfdd89e26c8,17,43),(0x33abf3a1003f8479522cc71c,18,18),(0x454d73fbb08243c339eb7d8,18,43),(0x5716ed226a504b9478e532c,18,47),(0x301867d82747a04a21cfde26,18,48),(0xe6244d38acc2a1cb159e7dc,20,35),(0x1f7602b399f6b0138f99c9cc,20,56),(0x1f3ff59c1c1b24c44719d2c0,21,52),(0x13ddf0e49ddc49481922c31a,21,55),(0x130e9998f97490ec56bd2dc,22,26),(0x1bf2af9b37b2f2992b0a44e8,22,48),(0x28f5d79fa1b9ebcf74c79e0,24,24),(0x1643c56d047870faed66ba4,24,25),(0xabf63cbe46abf7fa87b54,24,43),(0x1d6c4b3a786b933b3a196666,24,48),(0x78a7074e24f57b1e42d512c,25,26),(0x4d7a19298d67d557e06868e,25,44),(0xb80f2bd05747caf17397008,25,53),(0x1cb3db3cf8d1ee4ae75ac78c,26,35),(0x40c58648630fb765fd70e4ac,26,48),(0xf92f342ffc45dfb51a96036,26,52),(0x244d2be8fa63d8281b07f58a,26,53),(0x14e37dcae1de9580d9d7a1ae,26,57),(0xc0eb6b6de3f5424160d19c8,27,29),(0x1454c3136b3664be7736ce7a,27,48),(0x69ddc913ce1588cf17debe18,28,29),(0x4508bd99088dc4ec2f6c618,28,31),(0xd4589b190f018ceb39f2f0,28,46),(0xae934fba07c59528bee1ea2,28,48),(0xbaa3440b49e2fa3681877bc,29,43),(0x5736c5f370d6b6c8b8338d0,29,48),(0xc46f9285b3232c9a5fe1f48,30,52),(0x23538484cf0af51d5d2b934,32,32),(0x1101422d2cf49304edb81514,32,52),(0x30b6084985e3376a7c5de908,33,35),(0x62e70351b3cc74f06fdd9b56,33,48),(0x148af6b20cc087604e73d278,33,50),(0x81aded6483cde3ac52f24ee,33,52),(0x2a73d5eb2786904e2438288,33,57),(0xb3f285d871d2926bcc3a02,34,41),(0xab523482f1a27ee9eccc792,35,38),(0x841fed863023938f1f3bec2,35,39),(0x1254d10fa782f89fa1a5e668,35,41),(0x1afae182db80e64ada37906,37,43),(0xa4702c180c3817c910163,38,38),(0x11f77e8f81b8c29de181c5,38,43),(0x25054a6a800f99b9ad2dd88,38,53),(0x85bab933bce27b7c8abb13a,38,57),(0x29af688d86f2fac197a3088,39,40),(0x683c44248942a117d06ee2,39,43),(0x1a655feb70264237a8e6b26,39,47),(0x7874e5a1042d6bd174af17,39,56),(0x45d09387c99991b67e38fda,40,41),(0x1cb0cb4ca3790f0235999a6,41,56),(0x57e4a188b9cc655163c2275,42,48),(0x24427216888d76c92256664,42,53),(0x16640a97c92754fdc364b0e,42,55),(0x80d7a1237041fe8001d74a7,43,45),(0x3e628c8864d530ddbb69f631,52,52),(0x3a6bb5ffa950f00408768fc,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 116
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
theorem conclusion : AffineWireTree.Solves t354 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N354

namespace W113Vega13.C04.N355
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t355
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t355.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xa0986373db33d6875f02f8,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201390132012e06]⟩,⟨2,0x4d82d75b2e09e8726bd060,0x1110010001211,[.raw 2 0x15f7f75 37 0x1340205a33905bc380adf2f05bc2d1f2b0e2a0226058a231e1c1419029818018c0e0b9119]⟩,⟨2,0x67c5056238a9725e61c6f4,0x1000110121100,[.raw 2 0x1fd775f 10 0x132012e012c06013902]⟩,⟨2,0x11219cc131838231dda268,0x1010010200111,[.raw 2 0x1df7fd5 38 0x3903701af3603c23464337d3103902d032a0729322503f42304d822461906a019012f020b04]⟩,⟨2,0x799c8a9906eb22fa1fe1ba,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013902]⟩,⟨2,0x7060f359e15da2521811b6,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202012f020c04]⟩,⟨2,0x2912b3d3a74608d61bec2c,0x10011000211,[.raw 2 0x3df5ff5 27 0x1370219350534192d012b0a22021d0a1c0c180a120411640b3c17]⟩,⟨2,0xd9be2f21306033d70be94,0x110011000211,[.raw 2 0x35f5ff5 25 0x132021935192d052c012b021d0a1c0c1802160a1202113c15]⟩,⟨2,0x9031df1038f1d4993ab2,0x111011020011,[.raw 2 0x3575ff5 10 0x1390132012e06012c02]⟩,⟨2,0x3e2e3b205d84d78da73186,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13302012f020b04]⟩,⟨2,0x1b825eb6b1d797b88d6364,0x11011000211,[.raw 2 0x3d75ff5 12 0x1330132012f06012c020b04]⟩,⟨2,0x4bc71003e0af873ca185e,0x2101111000,[.raw 2 0x3fdd57f 8 0x12f020133020b04]⟩,⟨2,0x410acac7fa907a7e04e86,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020132020c04]⟩,⟨2,0x55ab819f71dc391d084d66,0x1101112000,[.raw 2 0x3f5d5ff 6 0x12f02013402]⟩,⟨2,0xd2e80fbf9e0e2089f6622,0x101102111000,[.raw 2 0x375f57f 10 0x12f020b040137020c04]⟩,⟨2,0x258728dca0ff0f6e786ca0,0x1101110020,[.raw 2 0x3f5d5ff 11 0x192f012b01291907013402]⟩,⟨2,0x230d1a5f511fb2a505a06,0x111001020011,[.raw 2 0x357dff5 10 0x139020132012e012c06]⟩,⟨2,0x5104f5ee94d3653d530da,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t355.length) := [(0x97d33ea64677a24b2b4de,0,41),(0x1ff0a604e3b18ba0ec15a40,11,29),(0x3b5896108d5922366198c8,11,43),(0xe4b4d6257d4f5ec610b58,13,25),(0x62556239c205ee117ec398,13,47),(0xad0c7a3c537cc70e0b23b6,13,52),(0x42867fe5232672233d4e80,14,53),(0x347a75f7947eec7c930d30,16,34),(0x2c4914334918535e28f38d4,16,35),(0xa11dcef836a15fe8e5910,16,40),(0x10b0db087bc3f5034453bda,16,52),(0xd7acedaf12c175d5c1e76a,16,56),(0x1c47640b3860a7b8ad70ca,17,45),(0x17b9345e80bbf411671da8,18,18),(0x4d8354e3b80c10609c700,18,43),(0x283ee93e509ecdb536a4ce,18,47),(0x533b8bde14d2c655c86346,21,52),(0xd3596a9a8935b41282db44,22,48),(0x15587599009dade44684b0,22,52),(0x1b0983c5c005d41388b100,23,45),(0x15d285e9bcd3eb9919439a,23,48),(0xbb0828afed1ef7cf56d00,24,39),(0x1df674ef19364f5ea03848a,24,45),(0x2bad6ca8412cce8f93a0814,24,48),(0x277353eaba58fba6ea4a78,25,25),(0x457d0261c59d0d6b839e90,25,36),(0x3e00da8414ba38c6ab88e2,25,46),(0x40c7a05f96c0f944ceab1a,25,54),(0x95548d5dcfd22adb852f64,25,55),(0x5cbbff8e82f0e6a730dfb0,26,36),(0x146ebccd46fc32b24e20796,26,46),(0x7e0af1ddd37655b523e7a6,26,48),(0x241c367b6c2bdac26b7f16,27,48),(0x1e5cf015727b0ceb8424b40,28,36),(0xf276ee7a342bc88b471d2e,28,46),(0x9fafbf78b7e3e07bc6e894,29,29),(0x1b5fb8913cb96bd58d74c0,29,31),(0xc10750ffa72fb260e02f9c,29,34),(0x92b20403c97989fa729fc,29,43),(0x2cbfa0c0a50d01ca9c86d7c,29,47),(0x19fa216dadaea27a13a3046,29,48),(0xc29efc520fd8f0be9969e6,30,45),(0x1ffd005488be83958c55484,31,34),(0x11b512b496a5ffca3ec76f0,31,36),(0x46d4c4d9528c74202cf434,31,48),(0x31b895ce727fa4c6b822ec,32,46),(0x1636db7994ed4a974f07094,33,36),(0x10695ee81550d9d8b2c3362,33,48),(0x52e54f6f2209bb8ce95ade4,34,34),(0x3df48c5e76dc8f960dc21c,34,41),(0xa1ac3c5a074772dbe1240,34,42),(0x29b59048f5933014d575de,35,39),(0x17a4ec7f3c58f42e1220a20,35,44),(0xebcc4605a8f07bfb62074,36,43),(0x36b3a664050bbbda6070,38,43),(0x262f1d9c1776d03881e6b,38,45),(0x2934287d8f113b970f72a,39,43),(0xf232f83f07e4b75ab19d5,39,44),(0x4ac21fd66d704b70b9ed3e,39,47),(0x59a0b48a2a4aa8fdb090b,39,56),(0x351706f0d44481fc3a4,40,41),(0x1fcea4cdf19fa52a7caa0d,41,55),(0x65a3a8e5ee6188a328d7,43,44),(0x3cecf21379d1f8743dab84,43,45),(0x2107e1ab22a1fc1dacec3c,43,52),(0x149f17d3507a73a983414b,43,56),(0x53fb966bce053236df2c7a,44,44),(0x1bb84825e2ed239f77e2bc,44,45),(0x143f50568ad25a3990da504,46,50),(0x247075ab0344aeb5f2e4521,48,56),(0x2c9d3b3bbec06fab288e52d,50,53),(0x1cbe25c9494f69e99cd7a3a,50,54),(0x13ac0f8b2804b6a3ef0bb9b,55,55),(0x192852061ff9acc5abe8055,56,56)]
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
theorem conclusion : AffineWireTree.Solves t355 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N355

namespace W113Vega13.C04.N356
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t356
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t356.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x56531,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13402012f02]⟩,⟨2,11895,0x1112010000111,[.raw 2 0x15f7fd5 8 0x133020b04012f02]⟩,⟨2,0x48985,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x2ca87,0x1100100111200,[.raw 2 0x17df57f 12 0x12c020b0401330132012f06]⟩,⟨2,61603,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13302012f020b04]⟩,⟨2,51958,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202012f020c04]⟩,⟨2,15644,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013202]⟩,⟨2,25047,0x1000200110100,[.raw 2 0x1fff5df 10 0x12d020136020b020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t356.length) := [(16103,0,0),(32650,0,1),(31076,0,2),(30094,0,3),(32576,0,4),(31533,0,5),(30159,0,6),(31064,0,7),(32231,0,8),(29416,0,9),(30701,0,10),(31412,0,11),(31339,0,12),(0x320ff2,0,37),(0x3bbd8,0,52),(0x113638,0,56),(15892,1,1),(30280,1,2),(30950,1,3),(32266,1,4),(31707,1,5),(29943,1,6),(31662,1,7),(32485,1,8),(30304,1,9),(31655,1,10),(31192,1,11),(31413,1,12),(15539,2,2),(32654,2,3),(30586,2,4),(31526,2,5),(31882,2,6),(31516,2,7),(31175,2,8),(32836,2,9),(32259,2,10),(31618,2,11),(31327,2,12),(15629,3,3),(30926,3,4),(30858,3,5),(32602,3,6),(31830,3,7),(30341,3,8),(32104,3,9),(30711,3,10),(31030,3,11),(31871,3,12),(87520,3,45),(15581,4,4),(31771,4,5),(30657,4,6),(30950,4,7),(31945,4,8),(31148,4,9),(31483,4,10),(31180,4,11),(30885,4,12),(0x30691f,4,36),(0x4e469,4,52),(15612,5,5),(31281,5,6),(31485,5,7),(31311,5,8),(30839,5,9),(31106,5,10),(30993,5,11),(31484,5,12),(16043,6,6),(31923,6,7),(31115,6,8),(32943,6,9),(31530,6,10),(32053,6,11),(31808,6,12),(15134,7,7),(31033,7,8),(31528,7,9),(31679,7,10),(32098,7,11),(30685,7,12),(0x6e5b7,7,52),(0x31c4f1,7,56),(15663,8,8),(30177,8,9),(31248,8,10),(30621,8,11),(31040,8,12),(16066,9,9),(31045,9,10),(31876,9,11),(31821,9,12),(15185,10,10),(31401,10,11),(31842,10,12),(0x283c653,11,11),(31611,11,12),(0x20722,11,32),(0x9872a0,11,45),(0x670327,11,48),(0x4807dc,11,49),(0x1baa95,11,53),(0xc4181a,11,54),(15423,12,12),(0x2e0c6,13,31),(0x103595,13,34),(9568,13,43),(0x8f8cf,13,47),(0x730d3,13,56),(0x41e2a,14,56),(0xfb8a0,18,56),(44959,23,56),(0x27a2e5,24,36),(0x932c4,24,37),(0x2b6f9,24,45),(0x2b47e,24,46),(54893,24,48),(23970,24,53),(49061,25,56),(0x6f34a,28,36),(0x6eac1,28,46),(37724,28,48),(0x7d0e1,29,36),(72397,29,46),(0x73103,29,48),(99216,29,52),(36149,34,38),(10850,34,39),(0x22a0fb,34,48),(0x2b999d,34,50),(0x37041f,34,52),(0x1aae8a,34,53),(0x27c1fe,34,55),(0x296ba0,35,46),(0x2d5f4,35,56),(0x2814e2,36,40),(0x2580e,36,47),(0x2f6038,36,55),(8504,37,43),(0x3c837,37,47),(0x2ac663,37,55),(0x10f8d8,37,56),(95537,39,55),(58427,42,55),(18638,43,45),(27859,43,48),(43015,43,52),(58852,43,53),(0xaf527,45,47),(0x283562,45,48),(0x3094c0,45,56),(0x327da,46,51),(0x234419,46,52),(0xec551,46,53),(77743,46,55),(0x44a80f,47,48),(0x20ca4c,47,53),(0x7e947,48,53),(0x124932,48,54),(0x6ace0,50,56),(0x19ea8d,52,52),(0x852390,52,55),(0x3c14c4,52,56),(0x295a7,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(777,![5,14,5,-11,-40,8,0,5,7,28,-23,0,1]),(645,![31,-6,-38,29,-17,15,-6,-17,8,22,40,0,-24]),(13334,![4,-1,-1,0,0,1,1,0,-1,-2,-2,0,3]),(1837,![12,15,-5,-10,-33,2,-17,-5,11,40,6,2,-12]),(0x20c84,![4,3,-2,-3,2,1,-3,-1,2,-4,0,-1,-1]),(224,![40,32,-25,-26,22,8,-35,-8,24,-40,0,-9,-9]),(246,![11,-21,-10,-1,5,-3,-12,40,8,13,3,-28,20]),(2212,![7,18,9,-22,-6,-10,23,-2,-28,-2,1,-40,-7])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 46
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
theorem conclusion : AffineWireTree.Solves t356 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N356

namespace W113Vega13.C04.N358
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t358
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t358.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,63356,0x1110010001112,[.raw 2 0x15f7f57 10 0x1340201350133012f06]⟩,⟨2,0x1f46f,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13402012f02]⟩,⟨2,0x2e598,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202012f020c04]⟩,⟨2,0x6154c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,6158,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13302012f020b04]⟩,⟨2,19870,0x1110010001121,[.raw 2 0x15f7f5d 11 0x13402192f012b01291907]⟩,⟨2,0x1b81c,0x1010010201110,[.raw 2 0x1df7f57 10 0x130020c040135020904]⟩,⟨2,81321,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t358.length) := [(9283,0,0),(18079,0,1),(16527,0,2),(16683,0,3),(18165,0,4),(18109,0,5),(16883,0,6),(17859,0,7),(17327,0,8),(17436,0,9),(18311,0,10),(17023,0,11),(17817,0,12),(8952,1,1),(17031,1,2),(16993,1,3),(18424,1,4),(17427,1,5),(16776,1,6),(17936,1,7),(18099,1,8),(17219,1,9),(18212,1,10),(17044,1,11),(17724,1,12),(9472,2,2),(18505,2,3),(16929,2,4),(16735,2,5),(18310,2,6),(17361,2,7),(18722,2,8),(17691,2,9),(17442,2,10),(18885,2,11),(16721,2,12),(8932,3,3),(17437,3,4),(17146,3,5),(17734,3,6),(17877,3,7),(17903,3,8),(18047,3,9),(17428,3,10),(17715,3,11),(17939,3,12),(25350,3,39),(0x19e31c,3,45),(0x51591,3,49),(0x42f5a3,3,54),(9086,4,4),(17631,4,5),(17358,4,6),(17561,4,7),(17532,4,8),(16957,4,9),(17340,4,10),(16790,4,11),(17965,4,12),(0x956e1,4,54),(9183,5,5),(17324,5,6),(17864,5,7),(17524,5,8),(17529,5,9),(18640,5,10),(18253,5,11),(17134,5,12),(8761,6,6),(17834,6,7),(18299,6,8),(17844,6,9),(18048,6,10),(18536,6,11),(17074,6,12),(8807,7,7),(16986,7,8),(17937,7,9),(17406,7,10),(17048,7,11),(18085,7,12),(0x64f08,7,29),(8389,8,8),(17374,8,9),(15701,8,10),(16864,8,11),(18629,8,12),(9504,9,9),(18036,9,10),(17576,9,11),(17685,9,12),(8201,10,10),(16726,10,11),(18830,10,12),(33298,10,43),(9511,11,11),(17384,11,12),(0x10b68e,11,29),(0x23bdbb,11,51),(8534,12,12),(39029,13,18),(0x38fce,13,22),(54764,13,23),(33287,13,25),(0x823c2,13,36),(0x3850b,13,40),(10951,13,43),(89693,13,44),(0x71a97,13,45),(0x416c4,13,47),(0x45a98,13,51),(0x57840,13,54),(18724,14,43),(0x47441,14,52),(0x2b6da,15,48),(0x3e9bf,18,52),(0x1f4fd,20,48),(0x39d93,21,48),(0x18eac,21,52),(0x18d060,24,36),(5850,24,45),(0x9d1b2,24,48),(0x72e3e,25,35),(0x3320c,25,52),(0x111c07,26,36),(2941,26,39),(0x24ae0,27,48),(75021,29,31),(0xf0a91,29,36),(8885,29,39),(0x49af7,29,50),(0x2ebf5,29,53),(0x3952d,30,52),(21703,31,48),(0x5bfa2,32,54),(0xdedd9,33,48),(0x1b2d1,33,54),(0x902f8,35,36),(41185,35,39),(6045,35,43),(0x1040c9,35,46),(0x2594f9,35,54),(0xe5ad9,36,48),(0x1efcba,36,53),(24489,37,43),(0x1323b6,37,47),(182,39,43),(49282,39,50),(5373,39,51),(46105,43,45),(11046,43,48),(0x201dd7,44,54),(0x75b10,45,46),(0x484fd,45,47),(720,45,53),(0x16861f,46,51),(0xa1d68,47,49),(0xd45a1,47,54),(0xafbb1,48,49),(0xf5ef4,48,51),(0x19a6a6,49,50),(0x7cb2a,49,53),(0x6f117,50,52),(0x9b19a,51,54),(0x72469,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(37153,![2,1,-1,-1,-4,2,-1,1,0,3,-2,0,-1]),(191,![22,14,-12,-9,-40,18,-9,5,5,29,-15,4,-8]),(95,![11,23,-10,30,1,9,36,-20,-40,-6,-33,-20,18]),(341,![27,30,-29,-16,25,-6,-28,4,14,-18,4,-40,8]),(58877,![2,-4,-2,3,-1,1,2,4,1,0,1,-2,0]),(1985,![4,-5,18,-22,-40,9,-11,2,14,29,-1,23,-18]),(844,![6,-1,-27,17,8,-17,-7,6,38,-5,40,11,-34]),(610,![30,5,-40,-16,-2,30,-8,10,-27,16,20,-6,6]),(881,![6,1,2,-20,9,21,-2,-13,-3,-40,-5,28,-14])]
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
theorem conclusion : AffineWireTree.Solves t358 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N358

namespace W113Vega13.C04.N359
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t359
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t359.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x21f44e4,0x1110010001211,[.raw 2 0x15f7f75 15 0x1340219351933192f012b0126190b]⟩,⟨2,0x399a13c,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13402012f02]⟩,⟨2,0x1d00096,0x1112010000111,[.raw 2 0x15f7fd5 8 0x133020b04012f02]⟩,⟨2,0x5f9b9f2,0x1110010001121,[.raw 2 0x15f7f5d 11 0x13402192f012b01291907]⟩,⟨2,0x62bbb99,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202012f020c04]⟩,⟨2,0x113fbcb4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x816228f,0x1100100111200,[.raw 2 0x17df57f 10 0x12c020b040136020904]⟩,⟨2,0x24ff778,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013202]⟩,⟨2,0xc469703,0x1010010201110,[.raw 2 0x1df7f57 10 0x130020c040135020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t359.length) := [(0x11c244,0,0),(0x238031,0,1),(0x237c33,0,2),(0x237eb9,0,3),(0x2380ab,0,4),(0x2380ec,0,5),(0x238131,0,6),(0x23881b,0,7),(0x237d56,0,8),(0x237f1f,0,9),(0x237eef,0,10),(0x237732,0,11),(0x238381,0,12),(0x11bf1a,1,1),(0x237f14,1,2),(0x2381d6,1,3),(0x2384d6,1,4),(0x237f4f,1,5),(0x237f92,1,6),(0x237ed6,1,7),(0x238005,1,8),(0x237d66,1,9),(0x237fa2,1,10),(0x237f08,1,11),(0x2380e2,1,12),(0x11c168,2,2),(0x23839e,2,3),(0x2382d2,2,4),(0x237d90,2,5),(0x237da3,2,6),(0x237aa7,2,7),(0x23849c,2,8),(0x237f77,2,9),(0x237f9e,2,10),(0x2384df,2,11),(0x237d93,2,12),(0x11bd9b,3,3),(0x2376f4,3,4),(0x238226,3,5),(0x2380dd,3,6),(0x237cd1,3,7),(0x237de2,3,8),(0x2387b9,3,9),(0x23807e,3,10),(0x238764,3,11),(0x237cd3,3,12),(0xa1190502,3,45),(0x11c212,4,4),(0x238145,4,5),(0x2379f4,4,6),(0x238099,4,7),(0x237cdf,4,8),(0x237b47,4,9),(0x237c28,4,10),(0x237a2b,4,11),(0x238555,4,12),(0x297a0e24,4,46),(0x11be9e,5,5),(0x238190,5,6),(0x23818f,5,7),(0x23832d,5,8),(0x237dba,5,9),(0x23834f,5,10),(0x237eb1,5,11),(0x237df3,5,12),(0x11c223,6,6),(0x2382e2,6,7),(0x237c43,6,8),(0x23878f,6,9),(0x238182,6,10),(0x23810d,6,11),(0x237f92,6,12),(0x11c3d4,7,7),(0x237ebc,7,8),(0x237c66,7,9),(0x238012,7,10),(0x23785c,7,11),(0x238162,7,12),(0x18834791,7,29),(0x11c01a,8,8),(0x2383ab,8,9),(0x237be4,8,10),(0x2383d6,8,11),(0x23827e,8,12),(0x11c04c,9,9),(0x23861f,9,10),(0x23876a,9,11),(0x237788,9,12),(0x11bf8a,10,10),(0x2382b3,10,11),(0x2381d8,10,12),(0x11c64d,11,11),(0x237b06,11,12),(0x837d1b,11,28),(0x3e8e3e42,11,29),(0xfefdd651,11,47),(0xe0dc4ee5,11,49),(0x3474152d,11,51),(0x5818ea2a,11,52),(0x11bfe2,12,12),(0x409f94a,13,18),(0x5f178c7,13,22),(0x1913cca8,13,34),(0x4d7e090f,13,36),(0x2ea7e7,13,39),(0x15918b9,13,43),(0xe12a07e,13,45),(0x21813dd,13,49),(0x7ba45e2,13,51),(0x26b6ff8,15,48),(0x6a2848c,17,52),(0xfb89ddb,20,48),(0x60862213,24,36),(0x1780595,24,46),(0x7471b44,25,52),(0x209df8a5,26,36),(0x11cd56f,26,39),(0x88d6386,26,52),(0x9bd37fb,28,46),(0x1944ded,29,31),(0x1fb2145c,29,36),(0x28ab40,29,43),(0x8bace18,29,46),(0x1a181495,29,48),(0x46fafed,29,53),(0x37f9b62,31,48),(0x7c66419,31,52),(0x5b72ccd,32,46),(0x5ce9bd,32,48),(0x241d9865,33,48),(0x17c8889,34,43),(0x39d4a916,34,50),(0x22a69d0f,34,54),(0x10546f643,35,46),(0x19744a60,35,52),(0x3547682c,36,47),(0x2f69efe,37,43),(0x47c1b321,37,47),(0x13b20b,38,48),(0x4feba,39,43),(0x799d37c,39,54),(0x4b75159,43,45),(0x807da5,43,48),(0x2e61ab,43,51),(0x6c973d,43,52),(0x5a5299c8,44,46),(0x1559626,45,46),(0x37289963,45,47),(0x2146c552,45,48),(0x2f5b6f5f,45,53),(0x20dd08ce,46,47),(0x34cd0ae5,46,51),(0x7294002,46,54),(0x5de54d6d,48,49),(0x3876862e,48,51),(0x10bb9688,49,53),(0x1a2a1bcd,50,52),(0x5496f9a,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x58725,![27,5,-14,-24,8,-8,-23,21,40,-27,10,-15,-20]),(0x3855d,![11,-3,5,-11,-40,-7,5,29,32,23,1,11,-28]),(0x90083,![22,16,1,-40,-14,25,-7,2,-29,11,-18,-6,10]),(0x11cc14,![25,-14,-32,6,11,1,10,40,-2,-8,12,-34,9]),(0x95ff6,![14,-19,-5,-4,-23,-13,0,19,40,4,30,9,-35]),(0x62a8c,![17,15,-4,-21,11,-20,-7,7,5,-8,6,-40,4]),(0xff713,![5,13,9,-40,-31,-4,-14,19,14,24,-8,0,-8]),(0xac789a8,![3,1,-1,-2,1,0,1,1,-3,-1,-1,-4,2]),(96117,![25,13,-14,-23,12,3,13,15,-32,-11,-9,-40,18]),(0x3ab95,![18,-6,-26,15,-33,15,40,5,-30,31,20,17,-20]),(0x135057,![23,7,3,-20,-3,-9,18,-17,13,-40,14,5,-36]),(0x184f0b,![20,-8,-2,-10,-40,-2,12,20,11,21,4,-7,-15]),(0x4ab9d,![31,9,-12,-38,16,9,-18,26,-4,-24,-16,-40,18]),(0x81801,![8,5,-26,25,19,-22,-1,14,40,-20,19,-7,-24]),(0x99a2e7d,![2,0,1,-2,-1,1,1,-2,1,-4,0,3,-3])]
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
theorem conclusion : AffineWireTree.Solves t359 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N359

namespace W113Vega13.C04.N363
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t363
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t363.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1572a4e3,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x3d15577,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013202]⟩,⟨2,0x1814955,0x1112010000111,[.raw 2 0x15f7fd5 8 0x133020b04012f02]⟩,⟨2,0x11fc9ea,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13302012f020b04]⟩,⟨2,0x2ca5d7c,0x1110210001110,[.raw 2 0x15f7f57 10 0x136020c040134020004]⟩,⟨2,0x2ab3d05,0x1110210001111,[.raw 2 0x15f7f55 10 0x136020c020006013402]⟩,⟨2,0x35a9485,0x1010010201111,[.raw 2 0x1df7f55 12 0x130020c0200060134020b04]⟩,⟨2,0x9d2d4d6,0x1010010201110,[.raw 2 0x1df7f57 12 0x130020c040134020b020006]⟩,⟨2,0x9ca8160,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202012f020c04]⟩,⟨2,0x2fee78,0x110012001111,[.raw 2 0x35f7f55 10 0x1320203040134020c04]⟩,⟨2,0x1629112,0x111011000211,[.raw 2 0x3575ff5 8 0x132020904012c02]⟩,⟨2,0x1b5b7a1,0x1100100111200,[.raw 2 0x17df57f 17 0x12c020b0401350134013302320128020b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t363.length) := [(0xd33a3,0,0),(0x1a6358,0,1),(0x1a6902,0,2),(0x1a6a85,0,3),(0x1a6adf,0,4),(0x1a68f7,0,5),(0x1a6ac3,0,6),(0x1a69e2,0,7),(0x1a701f,0,8),(0x1a6343,0,9),(0x1a69d6,0,10),(0x1a6732,0,11),(0x1a6557,0,12),(0x5cbdee4a,0,13),(0xd3434,1,1),(0x1a6da2,1,2),(0x1a63ff,1,3),(0x1a6791,1,4),(0x1a693f,1,5),(0x1a6b47,1,6),(0x1a6614,1,7),(0x1a6b67,1,8),(0x1a6691,1,9),(0x1a6612,1,10),(0x1a6a90,1,11),(0x1a657f,1,12),(0xd34ce,2,2),(0x1a66e2,2,3),(0x1a6ad3,2,4),(0x1a688c,2,5),(0x1a67b1,2,6),(0x1a676c,2,7),(0x1a6493,2,8),(0x1a68ac,2,9),(0x1a67f6,2,10),(0x1a69e8,2,11),(0x1a6c42,2,12),(0xd359f,3,3),(0x1a68fa,3,4),(0x1a6a3a,3,5),(0x1a680a,3,6),(0x1a6a7b,3,7),(0x1a6eb5,3,8),(0x1a68d7,3,9),(0x1a6a7d,3,10),(0x1a64eb,3,11),(0x1a66ad,3,12),(0x26fbfa51,3,13),(0x14bbed55a,3,35),(0x7895517,3,37),(0x3412a1a,3,45),(0xf90bcae6,3,49),(0x52485f6,3,55),(0xd3321,4,4),(0x1a69c0,4,5),(0x1a67ae,4,6),(0x1a68ff,4,7),(0x1a69aa,4,8),(0x1a6ae4,4,9),(0x1a683b,4,10),(0x1a698b,4,11),(0x1a68fa,4,12),(0x537255e2,4,36),(0x44814756,4,48),(0x56faee19,4,55),(0xd341e,5,5),(0x1a696c,5,6),(0x1a698f,5,7),(0x1a6892,5,8),(0x1a681b,5,9),(0x1a696a,5,10),(0x1a6984,5,11),(0x1a697b,5,12),(0xd333c,6,6),(0x1a6979,6,7),(0x1a66ba,6,8),(0x1a6db8,6,9),(0x1a692f,6,10),(0x1a6827,6,11),(0x1a6ab8,6,12),(0xd34e7,7,7),(0x1a6be6,7,8),(0x1a6854,7,9),(0x1a6aae,7,10),(0x1a673c,7,11),(0x1a674f,7,12),(0x6a8ab61,7,51),(0xd31a0,8,8),(0x1a6c82,8,9),(0x1a6bdc,8,10),(0x1a6926,8,11),(0x1a6e1e,8,12),(0xd3277,9,9),(0x1a6939,9,10),(0x1a68cd,9,11),(0x1a64ab,9,12),(0xd351f,10,10),(0x1a67e4,10,11),(0x1a6739,10,12),(0xd8233b15,10,48),(0xd33f8,11,11),(0x1a6879,11,12),(0x56c0302,11,43),(0x8ca114dd,11,53),(0xd32ae,12,12),(0x5e18ef9,12,13),(0x398d8da,12,43),(0x3f61e766,13,36),(0x16a8b5,13,43),(0x10bf6c18,13,44),(0x5929d0e,13,48),(0x21758c2,13,49),(0x21b8ae1d,13,53),(0x121637ea,14,50),(0x11d251a8,16,50),(0xd58ada1,22,50),(0x56c2e23,23,48),(0x2d4fe6d9,25,35),(0x1769b4e2,25,53),(0x729aa204,26,36),(0x71ccbc2,26,49),(0x520360e,26,51),(0xc8305f4,26,53),(0xe731dfb,28,54),(0x19d5dc83,29,36),(0x485a47a,29,46),(0x567008,29,49),(0xb5c10d7,29,54),(0x29300047,31,48),(0x8049ed6,33,48),(0xd91ab2e,33,55),(0x62036a17,34,46),(0x8a59398d,34,50),(0xab03b0e,34,53),(0x39f4a2d,35,35),(0x54500f55,35,51),(0xd5ea74f5,35,55),(0x22c67b9c,36,48),(0x1a1237ea,36,52),(0x13d5c6a,39,50),(0x76edca2,40,55),(0x15e8f85,42,50),(0x1f23c9d,43,49),(0x16c1d76,43,50),(0x1bac947,43,53),(0x10c0397,43,54),(0x6043614d,44,55),(0x183c8a9,45,46),(0x67e2bc5b,45,48),(0xca97ea0,45,54),(0x12260496,46,51),(0xc0f15f5,47,55),(0x3c3d99e,48,48),(0x3edc7f06,48,51),(0x2ab4d77c,48,52),(0x1137bbdb,48,53),(0x2bf990f1,49,54),(0x191a1f7f,53,53),(0x19b7af3d,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x12879a,![6,-7,2,-3,-37,6,-3,-8,6,40,6,0,-15]),(0x4d979,![9,40,-19,9,5,-20,-25,13,-27,30,10,7,34]),(0x83361,![2,-5,18,-18,-38,7,-12,11,6,40,-14,10,-9]),(0x1bec9,![37,-16,-21,40,-10,1,2,17,-3,18,28,8,-4]),(93255,![31,34,-10,-16,14,11,-34,-4,-40,18,-4,-14,36]),(0x51b2e81,![2,2,-1,0,-3,0,-1,1,-1,4,0,1,-1]),(0x479df,![40,-16,-25,-7,14,22,-27,26,12,-10,10,-26,7]),(0x1482ff,![20,-4,9,-3,-19,-20,6,13,40,-29,15,31,-38]),(0x46efd,![20,-3,-1,12,33,1,-13,2,0,-40,0,-11,22]),(0x99309,![30,12,-10,34,-10,-6,5,12,-40,21,12,26,22]),(0xb8400,![7,-38,-21,40,-8,-2,13,19,33,3,20,-12,-18])]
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
theorem conclusion : AffineWireTree.Solves t363 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N363

namespace W113Vega13.C04.N365
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t365
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t365.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x55463a0c2f7ff4937f3be,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1330224022306012f020b04]⟩,⟨2,0xf14fdac79b9d71ffeb38a2,0x1000210101100,[.raw 2 0x1ff775f 24 0x138020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x600f236ed280a1f0fdc352,0x1010010201110,[.raw 2 0x1df7f57 12 0x130020c040134020b020006]⟩,⟨2,0x1f6bf158603550fe227162,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02013501320128020b08]⟩,⟨2,0x18f99f45f04c3a346d9fc8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0xeaf953e5aa0a3b470387c,0x1100100110200,[.raw 2 0x17df5ff 12 0x12d020b0401350132012806]⟩,⟨2,0x56457b58c99a0d4877bce8,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13302012f020b04]⟩,⟨2,0x6a7588f077f8b09c5e6fc,0x10012000111,[.raw 2 0x3df7fd5 10 0x13702012f020c020b06]⟩,⟨2,0x42237c250cbf3c45668dbc,0x10012001111,[.raw 2 0x3df7f55 12 0x1370203040134020c020b06]⟩,⟨2,0x6f84529653e64cbb8fec0,0x101101210000,[.raw 2 0x375ddff 12 0x134020b040130020c020006]⟩,⟨2,0x9805228ae78b23252f78c,0x100101110200,[.raw 2 0x37dd5ff 14 0x132012f012d020b080133020304]⟩,⟨2,0x1bbacd97842e36e1e6776e,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020132020c04]⟩,⟨2,0x2d8a509796becff99abeec,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13802482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x1a2389b422470d0f97cdbc,0x1101210001,[.raw 2 0x3f5ddfd 12 0x1340200040130020c020b06]⟩,⟨2,0xa2d5953c0314cfb4b4eca,0x101101210001,[.raw 2 0x375ddfd 12 0x134020b0200060130020c04]⟩,⟨2,0x3048d46c82d528f3b8186,0x1011010000211,[.raw 2 0x1d77ff5 12 0x133020132012f012c020b08]⟩,⟨2,0xa8dbad2d46da0d97bc6a4,0x111011000210,[.raw 2 0x3575ff7 14 0x13501340132020b08012c020004]⟩,⟨2,0x639ad3733f3e4554c2a0e,0x111011001211,[.raw 2 0x3575f75 12 0x13501320128020b08012d02]⟩,⟨2,0x1eda0a3f37eaa6336d243a,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013802]⟩,⟨2,0x140871309d3fd7a118ef52,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013802]⟩,⟨2,0x1b8135f2ac6ede65daa84e,0x10021000111,[.raw 2 0x3dfdfd5 8 0x13702012e020b04]⟩,⟨2,0x19c626153e618452283d2c,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t365.length) := [(0x56ae4f17c138752af65f7c,0,33),(0x11b259f00c06c724cf7176,0,38),(0x1396a3a46274859c5acefa,0,41),(0x3e5b6e3255b153d5bd830e,3,38),(0x9c01d628b3ed6d3329f48,3,39),(0xe837a95a06dcaf4112708,11,43),(0x662a296766194235ebd288,13,14),(0xbfed5b5ee60b53873a7a8,13,15),(0xc0d23bb66cc018cc263a8,13,26),(0x7ca1cac6cb4b4cbb3f10f0,13,35),(0xa6bb9d69158a807af054c,13,43),(0x115926895a55c9c70ef4268,13,44),(0x22681da377f88839871e50,13,45),(0x5f9470ba2be6bea4b030d0,13,50),(0x22ef7a689a97d89962368c,13,56),(0xf56a323cf4d95fbccddc,14,43),(0x91cffa6e05c6374f681c0e,14,50),(0x50afe95cddb114b27b3fe4,14,53),(0xb4c2b7c2d82d014758094,15,15),(0x188b50a2eabcc1f968b524,15,26),(0x124c57bbda06194d607533c,15,44),(0x9325a71ab77717ab8e4cd6,15,48),(0x96894bb59a396532180cf4,15,54),(0x3284f26987a0c011c1ea96,15,56),(0x58eb71e694ebdcdc303550,18,18),(0xc3e3d1ff7a5ad9e858550,18,43),(0x52cd24f70ca4d63cfca418,20,48),(0x93bc921440d8dc79238ca8,20,55),(0x1fe0ceb683fc8ccc47962c,22,26),(0xa7c4ffb8c5b5b5b8ff730a,22,48),(0x5d1cc3962282757659df1c,22,53),(0x280518c8756f75c5d3c97a,22,54),(0x6482131af6c5a90072d8d0,22,55),(0x5756767e4de87f81e69234,23,35),(0x1cf08da5eb16e4f97224a2,23,55),(0x23d07b8798328b80c7a010,24,48),(0x1717316f7c49c3487bc208,25,44),(0x5301f9e82f5a646b808b54,25,56),(0x320f6e627342921848bfe4,26,26),(0x8794d086a491fad57a4124,26,35),(0x55e2bfb42d812f99b8335e,26,56),(0x58ce7f44db3681f186ba08,27,48),(0x16439766927052edec19de8,28,29),(0x30d9027fe58163e280d908,29,29),(0x28377a7f9c7d2e04564ae6,29,43),(0x2b53d2a86e6f8cb97fcb46,31,48),(0x98738d6a7462dba5f3d02,31,55),(0x30be3543ced91d6acb678,32,43),(0x59bab1f397a14a7a79d224,33,35),(0x1706ed2943b722894d088fe,33,48),(0x7d1152c68470a909abb37e,33,50),(0x8997594aa622fc60f04a0c,33,55),(0x165526c715dc17deb2002,34,41),(0x1d466761899b9baa1b915c,35,38),(0x1b9260154b13a7d2903246,35,39),(0x421a169084fdd76c085704,35,41),(0x10410a17e33594018111,38,43),(0x4d8641c7de1c7e321b0f7,38,53),(0x74f3f0fe8144296da672f,38,55),(0x1b0e3be90da3b9ba68be0b,38,56),(0x213f17bfb91a0e931b6d8,39,43),(0x4488f3d17be82fa2d8e14,39,55),(0x2adb47a730f78e4920347,41,45),(0x19d0ef13023b44fb3d8f5,41,55),(0x5a155bfcef9dcaf0b8b12,42,54),(0x369f12512244adf7633239,43,45),(0xda0ff09610ae0ed5fbca2,43,53),(0x1facd107b854399737b7ee4,48,51),(0x973eac782e27b14f5ee3e9,52,52),(0x11b8613361232486b6417a,53,53)]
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
theorem conclusion : AffineWireTree.Solves t365 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N365

namespace W113Vega13.C04.N366
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t366
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t366.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x187e1607f9cd14dee4,0x1100100111200,[.raw 2 0x17df57f 12 0x12c020b0401330132012f06]⟩,⟨2,0xc098aad08e9b5a96e,0x1100100110200,[.raw 2 0x17df5ff 12 0x12d020b0401350132012806]⟩,⟨2,0x50e9825726d52da730,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,0x35dea7ba29616abca,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1330224022306012f020b04]⟩,⟨2,0xe92d654c6067468e,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1320222020c06012f02]⟩,⟨2,0x22732563f5951db71e,0x110210001110,[.raw 2 0x35f7f57 21 0x136020537053405330531052d021d021906120f11]⟩,⟨2,0x43b5be9f1d5bcb29d0,0x1010010201110,[.raw 2 0x1df7f57 12 0x130020c040134020b020006]⟩,⟨2,0x8f46f847c3c85076c,0x1110010201110,[.raw 2 0x15f7f57 12 0x130020c020b060134020004]⟩,⟨2,0x1a0c1849a47fe26940,0x10011000211,[.raw 2 0x3df5ff5 31 0x13702413505333c2d032b0a22021d1a1c1c181e120411040f02840b019119]⟩,⟨2,0x60b0ffbfd7b107716,0x10012000111,[.raw 2 0x3df7fd5 10 0x13702012f020c020b06]⟩,⟨2,0x20a86a9f3bc831ea58,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202012f020c04]⟩,⟨2,0x82a1ca41730386418,0x110012001111,[.raw 2 0x35f7f55 10 0x1320203040134020c04]⟩,⟨2,0xfdda48af6d50b1922,0x1102110000,[.raw 2 0x3f5f5ff 10 0x134020132020c020306]⟩,⟨2,0x21f881f17f5c8345de,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020132020c04]⟩,⟨2,0x88a6c5f41ace55d34,0x101102111000,[.raw 2 0x375f57f 10 0x12f020b040137020c04]⟩,⟨2,0x66b9e3483f0d28f9a,0x101101210000,[.raw 2 0x375ddff 12 0x134020b040130020c020006]⟩,⟨2,0x18912161b6eedd3450,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13302012f020b04]⟩,⟨2,0x161bc74f24afe0b2d4,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013802]⟩,⟨2,0x7965d6cc93da61166,0x101101210001,[.raw 2 0x375ddfd 12 0x134020b0200060130020c04]⟩,⟨2,0x5eaef665e68475722,0x111001020011,[.raw 2 0x357dff5 8 0x13802012c020704]⟩,⟨2,0x4f42e1d013800c786,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202012e02]⟩,⟨2,0x170c56f14ae6327010,0x121001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t366.length) := [(0x82bd622827818134a4,0,13),(0x886a983f28ec49ac84,0,23),(0x6cb5c725b718568d74,3,15),(0x24564ebc55ce10a0c8,3,22),(0x47cda3b9b80a64c28,3,28),(0x278d121fdf37e17128,3,38),(0x2492693493d202ff22,11,43),(0xf7921417350412b8a,12,43),(0x6e6569dcdb62425e48,12,53),(0x603676bf449d9a576c,13,13),(0xbd5deccbcd08eae44,13,26),(0x5567880ebc60d6b080,13,34),(0x1c8f131b3c10bb4f2,13,43),(0x33085239deea44bcbe,13,54),(0x3c98423d36f627f1ce,14,45),(0xac4d1eef63a7ad526,14,53),(0xc19e0fd56ea9471d0c,15,44),(0x743df28c85809e962,15,48),(0x8261f1159aeb560f1a,15,54),(0x2fc28bcf811fa23dbe,16,44),(0x937eacc9948763bec,16,55),(0x1fc71ea0ae1537138,18,18),(0x50997eea38ac84823e,20,55),(0x9d82b7861345afd500,22,48),(0x19c5fcc4ae23a270e44,24,34),(0x1d96acffd80964b3aa,25,45),(0x11732c9d3b0bcc4c20,25,51),(0x18264423e4352880c4,26,34),(0xd89c3a7d6b99ad29d8,26,36),(0x1d7800bc470c20d2bc,26,53),(0x5caf4308a5a9938194,28,34),(0x21d40d63a796dc25b8,29,34),(0x523ed71cb801230878,29,48),(0x4725d328544acf7f4,29,52),(0x7fdf64e5617debe956,29,54),(0x1d96acffd80964b3aa,29,56),(0x141252c379aa976886,31,48),(0x587b8fce4bfb4164a4,31,54),(0x55f4cfbe758829c0bc,31,55),(0x4616f04c6adf737786,33,48),(0x89b274a73826d2da,34,41),(0x22afa7be16fa09ce6,35,38),(0x20552667bfd250ade,35,39),(0x41d085c4ea19a34dc,35,43),(0x50d0df884116ae7d66,35,44),(0x2283ada58dd86f8399a,35,53),(0x1c6e010793ab786d0a2,36,56),(0x6c8fb240f2abf074,39,43),(0x7dea33e5e4f36484e,39,45),(0x18bff290a9f95f3480,41,48),(0x69ad4f64e88b42b60,41,54),(0x49a737e372b8fb897,41,55),(0x17d2f62b32d9f12dab,43,45),(0xab662fb48a0dfa3ab,43,50),(0x1170ebd6a5ea177d9b,43,53),(0x343963f239fb912771,45,50),(0xc3b58d616e35dd5881,46,48),(0x53f857a470e490e17c,48,51),(0x1076c4df8e021a6659b,48,54),(0x2fe4de92601fa0771a,49,50),(0x1811949a43b24aae293,49,55),(0xecebfea51f12f74311,50,51),(0x1f67e3caa9981abb76,50,53),(0x107eae0ae6cf7639b88,50,54),(0x2cab176f92bcaaed,51,51),(0x675d63c7cf763f0c6f,52,52),(0x125b610047544730bb8,53,53),(0x2aa2e584805aa955f3,54,54)]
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
theorem conclusion : AffineWireTree.Solves t366 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N366

namespace W113Vega13.C04.N368
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t368.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1271f3f2ae6ee4238a428,0x1000210101100,[.raw 2 0x1ff775f 24 0x137020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x2f1aba65d9cd5fdb9a1e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x10b1adf2b4875af2a9ce,0x1100210101100,[.raw 2 0x17f775f 21 0x137020b04053605350530052d021f061d02170a0f]⟩,⟨2,0xdc69ea52c929c73d372,0x1110010201110,[.raw 2 0x15f7f57 12 0x130020c020b060134020004]⟩,⟨2,0x68804c29e0c2494a0a92,0x1010010201110,[.raw 2 0x1df7f57 12 0x130020c040134020b020006]⟩,⟨2,0x231da522056c98485276,0x1100100110200,[.raw 2 0x17df5ff 12 0x12d020b0401350132012806]⟩,⟨2,0x1131f334c4b36c9e0e68,0x1100100111200,[.raw 2 0x17df57f 17 0x12c020b0401350134013302320128020b]⟩,⟨2,0x69edc335dfae0232cc7a,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13302012f020b04]⟩,⟨2,0x3484dd3815d3e20210ee,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13702482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0xed1a26880d7388505cc,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202012f020c04]⟩,⟨2,0x2b994cfa20f3788b9d0c,0x110012001111,[.raw 2 0x35f7f55 10 0x1320203040134020c04]⟩,⟨2,0x3e2020d00329005603ee,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202012e02]⟩,⟨2,0x2b2076e82baee1d45772,0x110011001211,[.raw 2 0x35f5f75 10 0x132020304012d020904]⟩,⟨2,0xc6024f0cc4b58592a58,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020132020c04]⟩,⟨2,0x18f23551706f073cea2e,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x134020c040132020304]⟩,⟨2,0x3532e64e97131569a0da,0x1101210001,[.raw 2 0x3f5ddfd 12 0x1340200040130020c020b06]⟩,⟨2,0x634a574fc0288f9b240,0x1011010001211,[.raw 2 0x1d77f75 14 0x13502000401340132012c020b08]⟩,⟨2,0x12055fab51de9b4301c8,0x111011001210,[.raw 2 0x3575f77 14 0x1350132012f020b08012d020004]⟩,⟨2,0xbb4da11c6b4ea6a1352,0x100101110200,[.raw 2 0x37dd5ff 14 0x1340132012c020b080135020004]⟩,⟨2,0x116ae81c9b0faf56ad94,0x11201010011,[.raw 2 0x3d7ddf5 21 0x53605350530052d021f061d02170a0f0137020b04]⟩,⟨2,0x2af5ea87506cdd42dace,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013702]⟩,⟨2,0x8c75f5f1e388ddc38a,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t368.length) := [(0x141bca728f763d5da034,0,38),(0x12347074109adeca1192,0,41),(0x4aa3b815ce00c83e7148,3,38),(0x6117946b7197ed95fa,3,39),(0x58cec40849f6ee148c0,3,42),(0xed83197b8a3ea25a500c,11,17),(0x479de8bfe61d6b6f4102,11,38),(0x48ef3fd3d86b3b9ede62,11,43),(0x34e9365ea3ecc7a86550,13,14),(0x56870d3a751d4e9b1508,13,15),(0x1beb70cd35c5cf5cee90,13,22),(0x84f2689cb867d2c5c28,13,32),(0x21ea0b2bafedb0ebe4904,13,35),(0x1494856efa2eaea88df4,13,43),(0x473d2f925cde23ddf532,13,44),(0x473d2f925cde23ddf532,13,50),(0x48d3c13fe627bc03de0e,13,55),(0x8394e530fd4b66f1535a,14,53),(0x7be32ded8bd3614890,15,15),(0x2384b2d8c094d482d554,15,26),(0x1b641fe939a622f45faee,15,44),(0xe686be6906936b9f6916,15,48),(0x5feb5d5e53a8486b01a2,15,55),(0x71aa8c537b568d909f6,16,44),(0x7b97362b556524e92494,18,18),(0x10c41858c70a9f05d290,18,43),(0x178fa9ab1d0e467e0d1ec,20,48),(0x2511a041d20a222d4008,22,26),(0x8dbec010a5aac9ba15da,22,48),(0xe8e58f25508bc786110a,22,50),(0x4312c3b34370f8317cd8,22,53),(0x353cef525feb865fe076,23,48),(0x5fcd2d70a9a8a892260e,23,54),(0x714017e5c349c2bb4080,24,34),(0xc3ee9ba56e23771ff20a,24,48),(0x1875f9f99a0abaeee2fc,25,44),(0x2401be144a08050e9a44,25,45),(0xba604851e1b042882730,25,54),(0xdc5c3519a82a2f6a71cc,25,55),(0x366b8835473f438c7458,26,26),(0x1ed76dbc62cf6aa2efb64,28,29),(0x3703e68837314ba2e44a,29,43),(0x7b704ff95f07c0eec562,29,52),(0x6bd7b01805a3bd3ce5ac,31,50),(0x8c2fa029b49bb4ea7b64,33,35),(0x1a0a84d6291f6d5a80496,33,48),(0x15dd6043930d23c00a4ea,33,50),(0x1c3f3fac87f34391b1a2,33,55),(0xd99f4ce6b8e51b7fba,34,41),(0x525e61bad0b994b33a8,35,38),(0x31a090be9a248111ad,38,43),(0x2e01b2c72a52605d62f,38,50),(0x7342f10c0a960e8635f,38,53),(0x49b5c5aca4926c978e6,38,54),(0x2ecaa67fbfbb5119f1f9,38,55),(0x27f4b60ecb6ba41aabe,39,43),(0x127a89243d37469392ee,39,50),(0x1e0e2662b3b100bc0312,39,54),(0x3ab143fa5bfa5e8ae15,41,45),(0x32e45277963f4524ef9,41,48),(0x1c4399e8d52a1a67d4e,41,50),(0x8b7009cf97dea5c2b78,41,54),(0x290578b330f7a79656b6,42,48),(0x9fcce8031319b11814c,42,50),(0x465ddc3ac3c7aa3be6a6,43,45),(0x33af13cd53316970489,43,52),(0x134ebb4c7ba7e28bb851,43,53),(0xbe8b66de927b24da2c,43,54),(0x80b70ba1a48efa6e6717,52,52),(0x608c819d51f4d5777bdf,53,53)]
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
theorem conclusion : AffineWireTree.Solves t368 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N368

namespace W113Vega13.C04.N369
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t369
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t369.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1b559,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201370132012e06]⟩,⟨2,0x23ea2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,14016,0x1012010001111,[.raw 2 0x1df7f55 10 0x1350200040134020b04]⟩,⟨2,47788,0x1000110121100,[.raw 2 0x1fd775f 10 0x132012e012c06013702]⟩,⟨2,0x1b798,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202012f020c04]⟩,⟨2,47257,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13302012f020b04]⟩,⟨2,9934,0x1112010000111,[.raw 2 0x15f7fd5 8 0x133020b04012f02]⟩,⟨2,0x1a840,0x1102110000,[.raw 2 0x3f5f5ff 10 0x134020132020c020306]⟩,⟨2,35974,0x1101210000,[.raw 2 0x3f5ddff 12 0x134020130020c020b020008]⟩,⟨2,64143,0x1010010201110,[.raw 2 0x1df7f57 12 0x130020c040134020b020006]⟩,⟨2,20014,0x1110010201110,[.raw 2 0x15f7f57 12 0x130020c020b060134020004]⟩,⟨2,56686,0x110012001111,[.raw 2 0x35f7f55 10 0x1320203040134020c04]⟩,⟨2,22151,0x10112001110,[.raw 2 0x3dd7f57 14 0x1350132012f0224080136020b04]⟩,⟨2,5868,0x110110200110,[.raw 2 0x35d7fd7 18 0x1350134013202240222020b0c0136020304]⟩,⟨2,13406,0x11011000211,[.raw 2 0x3d75ff5 17 0x1350134013302320128020b012c020b04]⟩,⟨2,8390,0x111011000211,[.raw 2 0x3575ff5 8 0x132020904012c02]⟩,⟨2,84904,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013702]⟩,⟨2,18161,0x1100100110200,[.raw 2 0x17df5ff 12 0x12d020b0401350132012806]⟩,⟨2,6280,0x1100100111200,[.raw 2 0x17df57f 17 0x12c020b0401350134013302320128020b]⟩,⟨2,27099,0x121001010011,[.raw 2 0x377ddf5 6 0x13702013102]⟩,⟨2,33774,0x101101210000,[.raw 2 0x375ddff 12 0x134020b040130020c020006]⟩,⟨2,3945,0x111011020011,[.raw 2 0x3575ff5 10 0x1370132012e06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t369.length) := [(16209,0,0),(32754,0,1),(32576,0,2),(34450,0,3),(33610,0,4),(33081,0,5),(33875,0,6),(32844,0,7),(33355,0,8),(33566,0,9),(33670,0,10),(33637,0,11),(33123,0,12),(0x200a59,0,46),(16314,1,1),(34296,1,2),(32738,1,3),(32468,1,4),(33449,1,5),(33553,1,6),(32806,1,7),(33307,1,8),(33654,1,9),(33292,1,10),(33608,1,11),(33153,1,12),(16649,2,2),(32891,2,3),(34070,2,4),(32690,2,5),(32982,2,6),(33360,2,7),(33442,2,8),(32941,2,9),(33156,2,10),(32921,2,11),(33349,2,12),(16919,3,3),(33051,3,4),(33847,3,5),(33132,3,6),(33993,3,7),(33275,3,8),(33143,3,9),(33443,3,10),(33303,3,11),(33484,3,12),(0x63fd1,3,15),(0x6fd32,3,29),(0x2bfa2,3,32),(0x273281,3,45),(0x25d164,3,53),(0x81590,3,55),(16078,4,4),(33790,4,5),(33510,4,6),(32938,4,7),(33158,4,8),(33679,4,9),(33218,4,10),(33588,4,11),(33085,4,12),(16557,5,5),(33332,5,6),(33375,5,7),(33286,5,8),(33174,5,9),(33426,5,10),(33216,5,11),(33326,5,12),(16473,6,6),(33705,6,7),(33247,6,8),(33003,6,9),(33168,6,10),(33060,6,11),(33466,6,12),(16435,7,7),(33192,7,8),(33565,7,9),(33520,7,10),(33564,7,11),(33035,7,12),(0x965f9,7,48),(16595,8,8),(33307,8,9),(33263,8,10),(33279,8,11),(33217,8,12),(0x2a7b04,8,48),(16500,9,9),(33176,9,10),(33052,9,11),(33418,9,12),(16649,10,10),(33260,10,11),(33317,10,12),(16559,11,11),(33387,11,12),(86731,11,17),(0x59729,11,18),(0x95576,11,26),(0x498b2,11,31),(0x1dc77,11,43),(0x133561,11,44),(16553,12,12),(0x7e9a4,13,34),(0x191a2,13,55),(0x2391c,15,34),(0x40386,15,48),(0x1901f,20,48),(0x1ddc4,23,48),(0xf3c89,24,36),(0x30322,24,48),(15816,25,50),(0x36d95,25,54),(0x61ddb,26,53),(64005,29,55),(57068,31,31),(0x605d2,31,50),(3248,31,52),(0x63e41,32,34),(1757,32,43),(0x141862,34,36),(6930,34,38),(0x11514c,34,45),(0x462da,34,48),(0x171e27,34,50),(39209,35,43),(0x8bae6,35,46),(0x199aa,35,53),(0xc2a47,36,40),(0x22d9d7,36,44),(0x8f3e3,36,45),(0x339683,36,50),(0x3452ae,36,55),(27,38,43),(5302,39,45),(72151,40,48),(4511,41,48),(13621,43,44),(55903,43,49),(5046,43,53),(30331,43,54),(0x8bc6e,44,46),(0x6383e,46,54),(53255,47,47),(5090,48,49),(0xe95d6,48,51),(0x1efa2d,50,53),(8519,52,52),(0x1d82c,53,53),(0x21a54,53,54),(24323,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(620,![5,34,-31,0,40,-15,-16,21,3,-19,-2,-16,10]),(2481,![11,16,-19,-1,-6,15,1,-10,18,13,-7,-4,-40]),(17588,![0,1,-2,0,0,4,4,-2,-3,-2,-3,-1,1]),(48757,![1,2,-1,0,0,0,-2,-1,-4,4,1,1,1]),(1361,![40,-3,8,-23,-13,15,-14,20,-1,-6,-8,-6,8]),(2505,![17,-25,-25,40,1,15,4,16,2,0,13,6,5])]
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
theorem conclusion : AffineWireTree.Solves t369 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N369

namespace W113Vega13.C04.N372
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t372
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t372.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x890be,0x1110010201111,[.raw 2 0x15f7f55 12 0x130020c020b020008013402]⟩,⟨2,0x610c92,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13302012f020b04]⟩,⟨2,0x21aeab2,0x1112010000111,[.raw 2 0x15f7fd5 8 0x133020b04012f02]⟩,⟨2,0x144756c2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x42d0fe6,0x1102110000,[.raw 2 0x3f5f5ff 10 0x134020132020c020306]⟩,⟨2,0x2b8d076,0x1110210001110,[.raw 2 0x15f7f57 15 0x136020c0401350134013301280209]⟩,⟨2,0xe053d0,0x1100100111200,[.raw 2 0x17df57f 12 0x12c020b0401330132012f06]⟩,⟨2,0xb556ef2,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202012f020c04]⟩,⟨2,0x11f4052,0x111011000211,[.raw 2 0x3575ff5 8 0x132020904012c02]⟩,⟨2,0xdbfe7bb,0x1010010201110,[.raw 2 0x1df7f57 10 0x130020c040135020904]⟩,⟨2,0x2d42011,0x1010010201111,[.raw 2 0x1df7f55 12 0x130020c0200060134020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t372.length) := [(0x9f674,0,0),(0x13ee94,0,1),(0x13ed3f,0,2),(0x13f42e,0,3),(0x13efea,0,4),(0x13efdc,0,5),(0x13f056,0,6),(0x13ec33,0,7),(0x13ed0b,0,8),(0x13f011,0,9),(0x13f069,0,10),(0x13f243,0,11),(0x13eda5,0,12),(0x1430b2e0,0,54),(0x9f81b,1,1),(0x13efb7,1,2),(0x13ee2c,1,3),(0x13efc0,1,4),(0x13ee22,1,5),(0x13edd4,1,6),(0x13ee33,1,7),(0x13efe7,1,8),(0x13ed19,1,9),(0x13ed59,1,10),(0x13ed8f,1,11),(0x13efd5,1,12),(0x9f84b,2,2),(0x13e95f,2,3),(0x13eeea,2,4),(0x13edc5,2,5),(0x13ed82,2,6),(0x13ee46,2,7),(0x13f071,2,8),(0x13eed0,2,9),(0x13ed82,2,10),(0x13ebe9,2,11),(0x13ef3f,2,12),(0x9f881,3,3),(0x13f091,3,4),(0x13ee7c,3,5),(0x13f0bf,3,6),(0x13f299,3,7),(0x13ef7e,3,8),(0x13ebb9,3,9),(0x13f20f,3,10),(0x13ee80,3,11),(0x13ec64,3,12),(0x71230cfe,3,13),(0x16f31c04,3,15),(0x9ade52d4,3,34),(0xe6635c6f,3,49),(0x22a76203,3,52),(0x9f890,4,4),(0x13ee94,4,5),(0x13eda1,4,6),(0x13ef59,4,7),(0x13edde,4,8),(0x13eb4b,4,9),(0x13ee3f,4,10),(0x13efa7,4,11),(0x13f163,4,12),(0x5a421db0,4,48),(0x9f76c,5,5),(0x13ef0f,5,6),(0x13f049,5,7),(0x13ef4c,5,8),(0x13eee2,5,9),(0x13ef59,5,10),(0x13ee37,5,11),(0x13ee1b,5,12),(0x9f744,6,6),(0x13f0e5,6,7),(0x13f20e,6,8),(0x13ef32,6,9),(0x13ed85,6,10),(0x13ecc6,6,11),(0x13ecdc,6,12),(0x9f5d3,7,7),(0x13eaf8,7,8),(0x13f184,7,9),(0x13f128,7,10),(0x13f3bf,7,11),(0x13ee5a,7,12),(0x7975c16b,7,34),(0x9f3cc,8,8),(0x13f0aa,8,9),(0x13f15c,8,10),(0x13f596,8,11),(0x13ef9d,8,12),(0x9f8a9,9,9),(0x13ef1e,9,10),(0x13ec40,9,11),(0x13ec96,9,12),(0x9f70b,10,10),(0x13ed76,10,11),(0x13ee88,10,12),(0x9f41b,11,11),(0x13ec43,11,12),(0x190b8d7,11,29),(0x30a0a183,11,34),(0x10f2e9e1,11,49),(0x9f837,12,12),(0x216222de,12,13),(0x8e59f96,12,24),(0x3a71cf92,12,26),(0xa47dc9f,12,43),(0x75b97803,12,50),(0x3608fb7,13,31),(0x356641d1,13,36),(0xcb9031,13,39),(0x528bce,13,43),(0x9d7b3e2,13,48),(0x352eb0c4,13,51),(0x4d49c3a,13,55),(0x50a3f57,20,48),(0x16f5d41d,24,34),(0x2a284636,24,36),(0x7cb7b4,24,45),(0x4d9d38f,24,55),(0x741ee77,25,48),(0xd82d809,27,48),(0x57d5bf8,27,54),(0x8a86972,28,54),(0x102c61f6,29,48),(0x3419ef9,29,54),(0x11fcd8cf,29,55),(0xb70aab,31,48),(0xabd799e,31,54),(0x1ff8e110,32,54),(0x1569934,33,48),(0xd4101,34,38),(0x1910a23,34,44),(0x11b4c71f,34,50),(0x2b088b07,34,53),(0x200c6f2d,35,45),(0x1393906e,35,49),(0x174a9949,36,48),(0x416287e,36,50),(0x18b77cf6,36,53),(0x137b749,37,43),(0x1aa0891,39,50),(0x1040519a,40,54),(0xbcbfaf,41,48),(0x3abeca9,43,48),(0xb7190,43,49),(0x3caca41,43,54),(0x71b9f2,43,55),(0x56f820,45,45),(0x264c42ea,45,46),(0x1b693a3f,45,53),(0x3af0ceb,46,51),(0x62f3135b,48,49),(0x637d682f,48,51),(0x973d0d,49,53),(0x229464f8,50,54),(0x3aab4208,50,55),(0x141e6bfb,51,53),(0x5724d6b1,51,54),(0x12177ff7,51,55),(0xde5ed26,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(9131,![40,-9,-23,17,-6,-1,4,33,20,-15,0,-21,-5]),(0x12c358,![10,-18,10,-13,-40,6,11,15,1,35,0,6,-21]),(0x1d8b7,![17,-20,-17,40,2,8,-2,14,1,3,10,7,7]),(0x13b8ce,![17,-1,3,1,-40,-3,18,-1,-1,22,0,-3,-13]),(0xbd4ed,![18,-19,-40,27,11,8,7,28,21,-5,16,-12,-19]),(0x71a31,![8,-6,-20,0,6,-3,-3,13,37,-6,-4,-40,-22]),(0x68d19,![40,6,-21,1,-2,-4,40,8,-21,-22,31,17,-31]),(0x15dd48,![23,-2,18,-11,-40,-3,6,11,-5,16,-10,4,-1]),(0x4babd,![23,-11,-15,-14,5,-2,-18,40,40,-17,-7,-37,-6]),(0xfa0da,![4,-21,-3,40,-4,11,-5,4,8,10,-5,5,8]),(0x3baa0,![40,9,-24,19,2,-4,36,7,-11,-25,20,17,-33])]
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
theorem conclusion : AffineWireTree.Solves t372 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N372

namespace W113Vega13.C04.N373
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t373
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t373.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x26e6f53bdaa1629386028a,0x1000100121100,[.raw 2 0x1fdf75f 14 0x12c020137013501330132012e0a]⟩,⟨2,0x89d183527cd11a8397da,0x1001120111000,[.raw 2 0x1f5f57f 6 0x12e02013202]⟩,⟨2,0x6d3ba6715a8a7b6eb1c44,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x134020c040132020304]⟩,⟨2,0x1ad35016c55082ac341bce,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201320209020306]⟩,⟨2,0x5707e63589329b0278d7a,0x1000110121100,[.raw 2 0x1fd775f 14 0x132012e012c0601370135013306]⟩,⟨2,0x1498208948cb65287fe228,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202012f020c04]⟩,⟨2,0xddad5fd49d4758ec2b0fa,0x110012001111,[.raw 2 0x35f7f55 10 0x1320203040134020c04]⟩,⟨2,0x5bedef47ec3452609e1ea,0x1010010200111,[.raw 2 0x1df7fd5 14 0x13501330130020c08012f020b04]⟩,⟨2,0xb8bac7b6d699425b3083c,0x1102110000,[.raw 2 0x3f5f5ff 10 0x134020132020c020306]⟩,⟨2,0x2838340748c72d2083ab9a,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020132020c04]⟩,⟨2,0x41792a87bb3479bc28348,0x110210001110,[.raw 2 0x35f7f57 15 0x136020135013401330128040c020b]⟩,⟨2,0x3d20b5badac748ea921a6,0x1110210001110,[.raw 2 0x15f7f57 15 0x136020c0401350134013301280209]⟩,⟨2,0x722749380ec5be41c9034,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13302012f020b04]⟩,⟨2,0x2c9639177b49b23d1066c,0x1021010000111,[.raw 2 0x1f77fd5 10 0x1330201370135013106]⟩,⟨2,0x13f478f3891d1a91e42ca2,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202012e02]⟩,⟨2,0x18695c8b2745ae1c9df3fa,0x1010010201110,[.raw 2 0x1df7f57 10 0x130020c040135020904]⟩,⟨2,0x516efeea7dc3392d6b140,0x1101210001,[.raw 2 0x3f5ddfd 17 0x13501340133012802090130020c020b06]⟩,⟨2,0x1e6e638a9b1f07335a2b3e,0x1020110101100,[.raw 2 0x1fd775f 10 0x1310201370135013306]⟩,⟨2,0xf7b2562bf28ccc5923d62,0x101101210001,[.raw 2 0x375ddfd 10 0x1350209040130020c04]⟩,⟨2,0x14e1f966d624a2b347626,0x100101110200,[.raw 2 0x37dd5ff 13 0x1935012b012619070133020304]⟩,⟨2,0xd90bdd1f19649e6176f6,0x120101111000,[.raw 2 0x37dd57f 10 0x1370135013106013302]⟩,⟨2,0x148880d36f750ee040cc48,0x121001010011,[.raw 2 0x377ddf5 10 0x1370135013306013102]⟩,⟨2,0xea49ca87c8a7032044d7e,0x111001020011,[.raw 2 0x357dff5 14 0x13701350133060132012e012c06]⟩,⟨2,0x56d036c717b00229c5fd0,0x1100100110200,[.raw 2 0x17df5ff 14 0x12d020b0401330132012f020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t373.length) := [(0x2642145347222091f7ae8,3,38),(0x86d99ba2be552d7a950ee,3,41),(0xe3d63a1874b106bc573b4,11,32),(0xd814dcbbb25ebbf37c628,11,43),(0xaa5d6623f700d88f08f5f6,11,45),(0x2f977b19cd3e38661e9124,13,13),(0x229df01430e8544321e4,13,33),(0x1f1bba8f3e57058f713ce,13,43),(0x1a9b9d3803d442a6507016,13,44),(0x299121d67649a23e6d10fc,13,51),(0x9f8fd71cf509a0b33fc0c,13,54),(0x180737ef5c522bc0cd34e0,14,14),(0x3fcba6c2d42291d33abb2,14,43),(0x801a950490bad4df2c40,15,15),(0x734ce4756f1a78306e5b6c,15,44),(0x3cabe9b113a41111165aa,15,54),(0xe56f549583b4aba8b1db6,16,45),(0xd667789a9823d89b33e38,16,50),(0x1886a0406ec3bb1c45c138,18,18),(0x302e7b8c89e483344db4e4,18,35),(0x374393a4e1da28daa97bc,18,43),(0x273438e0b2ff4c10a0f392,18,52),(0x286c2db02c8b920ecbb630,18,55),(0xaf2b4126cd256919020e2e,20,48),(0x667958e3b8879256b5ca0,22,24),(0xce61c8b8055891b65caf6,22,48),(0x228d8d327736efd319761c,22,54),(0xf0c0e9f649ca74e4271c8,23,48),(0x12484313ae1ec48142ec4e,23,53),(0x3107a67b6a3f1cf10982a8,24,34),(0x3a22f03bf70a8c2c3d18f8,24,35),(0x6353cb753ab1ba9f19080,24,45),(0x2c23dddfbdfe4ed0c3e64e,24,48),(0x607494886a2eeb36fd515e,24,53),(0x9e56d276a9df6b4cb78f0,25,29),(0x19c3b4fa8e0c306d3642cc,25,44),(0x46775c9750cce63eb49576,25,51),(0x29e5a48ef2a14f65d6915c,26,34),(0x6e19b42f16b688f94c04e,26,44),(0x2c561cc90d596580aee282,26,46),(0x289dc662af9240a8998fd0,28,53),(0x1fe6691c9671f61342d934,29,29),(0xb89661ab8e655d0723a6e,29,40),(0x8bb853f6f77382e552c72e,29,48),(0x1e4682643c2e56f49fa708,29,52),(0x776d6de626fc58679e734,29,53),(0x110f48d2ea89d7e01f3ac,29,55),(0x137af0a462f80000ab26fa,31,48),(0x16514d25a3119ce67485a8,31,50),(0x291f3d852ea0ef1a581770,31,53),(0x20f766ac4a5350c6bd7d58,33,53),(0x68e56d15ea6a437e9bdff6,33,54),(0x144a3a2b419ee83c416ae,35,39),(0x2006a541242eb537cb10,37,43),(0x48710196604896f36b1d,39,43),(0x3cf806e0420d4810fc812,39,45),(0xf3fd46a521a76161e3dd2,40,40),(0x510d7c28e48f53549d0de,41,48),(0xe5e8a9d5d0e10f39a6209,41,53),(0x11cf5a8a96ebfd27ae4d85,43,45),(0x38cbac8d70c6a378f31ce,43,52),(0x1f5a7970d14a612de9ed1,43,55),(0x5048006bb7a419b257e23a,46,48),(0x5fd9bab1a05dca6ead2,48,51),(0x219e200d0cb44560cfc94a,49,50),(0x1355248c8fe6c03c9b7524c,50,54),(0x23c36015d88bdc383f1715,52,52),(0x242e1ad59b63a839dc7a2b,53,53)]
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
theorem conclusion : AffineWireTree.Solves t373 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N373

namespace W113Vega13.C04.N375
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t375
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t375.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xa4d9c7959aca697b5cf,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013202]⟩,⟨2,0x7864558f4e2cfaa4d4e,0x2101110000,[.raw 2 0x3fdd5ff 10 0x134020133020b020306]⟩,⟨2,0xaaecc8d1dfb494d3ac1,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020132020c04]⟩,⟨2,0x19709b8ca9031798547f,0x1102110000,[.raw 2 0x3f5f5ff 10 0x134020132020c020306]⟩,⟨2,0xa5f82b6ed95685e4d43,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x134020c040132020304]⟩,⟨2,0x490a4bace96e5765248,0x1100100110200,[.raw 2 0x17df5ff 14 0x12d020b0401330132012f020308]⟩,⟨2,0x4c5ff58b8470b0949bc,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201320209020306]⟩,⟨2,0x141ddbe94a75a25a00b0,0x100100111200,[.raw 2 0x37df57f 29 0x137020b042d3632333231322f022b0221121f02170215160e140d6917]⟩,⟨2,0x5716056826cc4f0aeac,0x101101210000,[.raw 2 0x375ddff 12 0x134020b040130020c020006]⟩,⟨2,0x67b605bbe1821839d0e,0x1112010000111,[.raw 2 0x15f7fd5 8 0x133020b04012f02]⟩,⟨2,0x6ab94383b1ab989ab42,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x12d0209040132020304]⟩,⟨2,0x1559326cc6716dc0d94e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,0x210647b8878c3c68ce6,0x1001120111000,[.raw 2 0x1f5f57f 6 0x12e02013202]⟩,⟨2,0x2f4554fa917be10632d8,0x100121100,[.raw 2 0x3fdf75f 27 0x13702012a0329012703261e210a1f1e1a0a160a1201880d02d415]⟩,⟨2,0x73bbf8dff400b6cb990,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13302012f020b04]⟩,⟨2,0x4b3cef0058c68cd7096,0x1011010000211,[.raw 2 0x1d77ff5 13 0x133021935012b012632031909]⟩,⟨2,0x13c35b015afa1ef41e,0x1110210001111,[.raw 2 0x15f7f55 12 0x1330224020b020308013402]⟩,⟨2,0x12f54db8c9a7fdf91834,0x101101210001,[.raw 2 0x375ddfd 10 0x1350209040130020c04]⟩,⟨2,0x9a7a84456d39103e5d6,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04012f02]⟩,⟨2,0xf9767fcfdb040898d8a,0x110110201110,[.raw 2 0x35d7f57 21 0x5300a22021f021e021d021802100a0b0f11013602]⟩,⟨2,0x1f6690903a402b124322,0x1010010201110,[.raw 2 0x1df7f57 10 0x130020c040135020904]⟩,⟨2,0x485c3106fb2330d2066,0x1111011020011,[.raw 2 0x1575ff5 27 0x12a0329012703261e210a1f1e1a0a160a1201880d02d415013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t375.length) := [(0x1696f6646076522f60be8,3,13),(0x13407b722587e6423978,3,15),(0x5714bebbe139a7bdc6,3,38),(0x4cbb059f71913b65cda0,11,18),(0x18b082e74d04980108c,11,39),(0xa42cb7eb1a92103bca,11,43),(0x796b1af3f76ff33f9e6,12,43),(0x616b8624bb1515fd36f0,13,16),(0x5853c6bcc0e5767ded98,13,29),(0x18bc2e6f2a7717a7ff28,13,36),(0x157cde836eafeec7550,13,43),(0x7d49ffd34baf5b60a428,13,46),(0x191bc09eef41d801fd4,15,29),(0x1e61f2980d05003a5454,15,34),(0x45c2d64804ec1fcd59d8,15,36),(0x572c77648274ccb93ca,15,46),(0xb2472a449000fdd0de4,16,16),(0x1022c24081d1cc020ea4,16,29),(0x340045dbb8a9ab17f8,16,36),(0xf4c5762a0ccc85c60494,16,55),(0x172521d7e00ed4beb240,18,18),(0x1804fefba6e0cbcb858,18,29),(0x1d34a02cb525a7acd6fe,18,45),(0x132989ce255a1777f51c,18,52),(0x2a6f4f628a40759d93ac,18,55),(0xa5367aaf9ec6d00983c8,20,48),(0xd0afd40ccaea0516b7c,22,46),(0x3b12ba4a64f580c3a424,24,34),(0x4ddd83c0369d371ad0d6,25,46),(0x2070db17e7639d4fce70,25,54),(0x18cdc7914d5efc4901f0,26,34),(0x18e85377e7a0164e025e,26,55),(0x9b4383f780c674e8b64,27,53),(0x180e1e1252aa2b7600c4,28,46),(0x983f8abf39b5b0d79134,28,55),(0x50f978a6d46f55f68a08,29,35),(0x83188469f5b774e00000,29,48),(0x27d5195c6ee8d033cf6c,29,53),(0xf0e411df706ed2bd40c,30,55),(0x49b9826db66bedc715c,31,31),(0xf65cbf1fea5d71fc0db4,31,36),(0x328f179021d5af4c12,31,39),(0x1e359ce43b5df9cb9bcc,31,49),(0x3448f450712e08998bda,32,46),(0x2a125d77f90b05e61dcc,32,55),(0x37776eee8fcace3f7214,33,36),(0x186715d72c5030b4438,33,46),(0x275ccc40b07c1ecc665a,33,55),(0x65b753dc3a182b24250,34,41),(0xda12ccecdd01a3ede9f4,35,51),(0xc3a9966ce9809c891bc,36,41),(0x1ea1e6085bfe3ec33394,37,51),(0x15611659b491717b65,39,39),(0x366c81e7fdab4d391f,39,43),(0x50ff198ea3e631b9f2e,41,46),(0x80248940c4c3f272ee,41,51),(0x8794de48afef9bf27f,42,51),(0x32cad67281bcfa2817,42,53),(0x38773f2ec68c76d6e84,43,44),(0x106095157575be8cd9ac,43,45),(0x1d5cf3b112b65384e4a4c,44,46),(0x9d57c556231fa51063b6,46,48),(0x11be123371e06691db94d,46,54),(0x33c4c56b9fd62e40f097,48,49),(0x52919689d2acbb5db77e,48,51),(0x76217fcc7fcb4abd89df,51,54),(0x4b367de4ee0c5fa521c3,52,52),(0xa6236e50705f9a50e621,52,53),(0xbfbeaf3a23cbd496e57,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t375 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N375

namespace W113Vega13.C04.N377
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t377
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t377.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x70f009d77138c563be7c,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201320209020306]⟩,⟨2,0x4a97984a7475a5c13ab4,0x110012000111,[.raw 2 0x35f7fd5 10 0x132020137012f012c06]⟩,⟨2,0x15a58ce3ed55489f2962,0x1112010000111,[.raw 2 0x15f7fd5 8 0x133020b04012f02]⟩,⟨2,0x6da3e4966fbbfddc7d0e,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x137012f012d060132020304]⟩,⟨2,0x3dd398f08a465d61ae7c,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1370132012c022208012f02]⟩,⟨2,0x11249d08e53b0aa4f10e,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1340201370132012c020308]⟩,⟨2,0x53d64ecd3a40287ab2a8,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0xe4f0390d6bcc0110e186,0x1100210101100,[.raw 2 0x17f775f 21 0x1380205360f3305300f2f14240221061d020d1411]⟩,⟨2,0x1824874fe91959a3c2de,0x1012010001111,[.raw 2 0x1df7f55 10 0x1330203040134020b04]⟩,⟨2,0x2343d1bdc9d72bb7928e,0x110012001111,[.raw 2 0x35f7f55 12 0x1320203040137012f012d06]⟩,⟨2,0x3c119dcef87797a3b90e,0x1011010201110,[.raw 2 0x1d77f57 27 0xf331430052e142c01271423021d0416060d1e0914032d17013502]⟩,⟨2,0x1875185e7b6b86a884c,0x11201010011,[.raw 2 0x3d7ddf5 21 0x5360f3305300f2f14240221061d020d1411013802]⟩,⟨2,0x17cb1cce10cb17f3b39c,0x2111011000011,[.raw 2 0x3575ff5 6 0x13702012c02]⟩,⟨2,0x14d79f91c42b9045ba76,0x1010010201110,[.raw 2 0x1df7f57 12 0x1370130012c060135020904]⟩,⟨2,0x17f3812183c89229856,0x110110200110,[.raw 2 0x35d7fd7 36 0x1af38323419334b32019630192d032b032919256422461d0a1b140f01e11b0136020304]⟩,⟨2,0x73c6c75ddb65ef6cce2,0x101101210001,[.raw 2 0x375ddfd 12 0x13502090401370130012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t377.length) := [(0x17a882d82423611ad894,3,38),(0x26de44a34890bd8f0772,3,41),(0x2cadbadd8acf597539fe4,11,51),(0x35006b1783b45c4acb20,13,13),(0xc1fe690ec133d3019964,13,36),(0xa9b71faa944dc5f1cd4,13,43),(0x1752b86666303f449e49c,13,44),(0x6ca27ac28bfba6b703d4,13,48),(0x7ff9db28a8f933689612,13,51),(0x13dbfbd12fcd124b3612,13,55),(0x8852439606cc42de55ac,13,56),(0x1396ac79d33d9ad6c2158,16,44),(0x16a5307a50daeb4313f0e,16,54),(0x1868eb9d1cb901eb0074,18,54),(0x453ffa8227154baf6246,20,48),(0x102bd912b9a4b8f4c0ac0,23,48),(0x51efa20df6e3d28ee612c,24,36),(0x222db0ab4a8755a9101e0,24,48),(0x1249a672f2b25e401ab22,24,56),(0x794707a86fa43287c510,25,45),(0x27a9cc29600b8db9d128,25,46),(0xdd25520468f7e8d2fd0a,25,54),(0x1077925625118274571c8,26,36),(0x2ee38d471dde9bc0e47c,26,46),(0x12ab72c006e01738b0690,26,51),(0x2009801df6aea6ae832e,27,51),(0x8afd772c0ed5bf8522c4,28,29),(0x8102f74c43d7592b69fc,29,29),(0x1be2620d6d50630f22bbc,29,34),(0x11aab44786c867c63f9a,29,43),(0x996f672a274a2c78c020,29,44),(0x761352e49fdd7238bf0c,29,45),(0xc8405b30c30b8e336228,29,48),(0x15e69e75f78dd9d94b44e,29,53),(0x77ed54bed4f8d4db0fea,30,51),(0x595d9b1db118d97d185c,31,31),(0xf06182b652e45f820718,31,48),(0xa486f699746caa236e4,31,50),(0x18a094ca31d6c95ba14c4,33,48),(0x1bb0f75852bba20d5c1a,34,43),(0x14f9351e324104006b7fa,34,44),(0x200e838d2408d6623e0e,35,43),(0x97144f6627f13d714251c,36,53),(0x83d36a61a23e44c7f18a,36,54),(0x4ed7f64337f6870894,38,43),(0x695f72f85c498f95795,38,48),(0x59e7cfcf944a665cfff,38,51),(0x1ffbd31c208c5e607d7,39,43),(0xd486dea7bf12f6555f,39,50),(0x9eab0f8072a29e343e0,39,54),(0x1031d91d18a67c1439e31,40,52),(0xc8153204f638c65415,41,44),(0x4dbfe36053d68c9a674b,41,48),(0x1beb716820f9d7f198c0,41,51),(0x4ed7f64337f6870894,43,43),(0xbd77322ef4175a0b4a9,43,44),(0xf66a957cae0292f6205,43,45),(0x35195e0a2fe3a433a63,43,47),(0x4edfb8e8aff605e3b90,43,48),(0x169513ef498da0ebbba96,44,44),(0x317351a73d37962a8476,44,46),(0xe4a0cc8429afce6e086,45,45),(0xeed4b5289814114ca16c,46,46),(0x5cb650819260b05ddc9f2,46,54),(0x10d9c6e9bb0e227a15f99,48,48),(0x4337a20aaf8a74bfb1e82,48,49),(0x2d358a1af5c0f98b66be6,48,51),(0xe3e4d9b9a94992eb3e5d,49,53),(0x17739a7ab0253c0114908,50,51),(0x9b3e3aa4dd05d254023b,50,55),(0x2d02cc838562bc45ba90,50,56),(0xfc9d0c33fc6df482288f,51,53),(0x1d256924f198e427e6c56,52,52),(0x41bd16161253acbb2cfd,52,53),(0x354476894cf012ef231dc,54,54),(0xa2a8b0e1d11fe90d9ccf,54,56)]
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
theorem conclusion : AffineWireTree.Solves t377 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N377

namespace W113Vega13.C04.N378
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t378
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t378.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x3bca3542f32250b0c,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x137012f012d060132020304]⟩,⟨2,0xf7647300d9795daf4,0x1100100110200,[.raw 2 0x17df5ff 14 0x12d020b0401330132012f020308]⟩,⟨2,0x2e66159dab75e5389e,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020138020b020706]⟩,⟨2,0x1947ee5ab4092e1662,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201320209020306]⟩,⟨2,0x166c4a81cabef801d4,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x12d0209040132020304]⟩,⟨2,0x10d87eab7f7087bfa0,0x1001120111000,[.raw 2 0x1f5f57f 6 0x12e02013202]⟩,⟨2,0x62347055c08df3342,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0x6cdeab4ab192dd0e8,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1340201370132012c020308]⟩,⟨2,0x325797b9aaa6faa788,0x1102111000,[.raw 2 0x3f5f57f 10 0x12f0201370132012c06]⟩,⟨2,0xfb409f37eb7a36168,0x1101210000,[.raw 2 0x3f5ddff 14 0x1340201370130012c020b02000a]⟩,⟨2,0xb24f49b3e6c1a1bb4,0x101101210000,[.raw 2 0x375ddff 14 0x134020b0401370130012c020008]⟩,⟨2,0x63101b5d055f878b0,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13302012f020b04]⟩,⟨2,0x2ae13412fece2ce80,0x1012010001111,[.raw 2 0x1df7f55 10 0x1330203040134020b04]⟩,⟨2,0xe7b509f46d5d229c,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1370130012d020b08012802]⟩,⟨2,0x15a2f13a69637b94c,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1370132012c022208012f02]⟩,⟨2,0x499b6ea6520a7ef30,0x1110210001111,[.raw 2 0x15f7f55 12 0x1330224020b020308013402]⟩,⟨2,0x1ad765f4bc236eb31a,0x110012000111,[.raw 2 0x35f7fd5 10 0x132020137012f012c06]⟩,⟨2,0x2423d37d9b1178b1f6,0x110012001111,[.raw 2 0x35f7f55 12 0x1320203040137012f012d06]⟩,⟨2,0x1544f88cc677a2334a,0x111001020011,[.raw 2 0x357dff5 10 0x138020b04012c020704]⟩,⟨2,0x18508d1d34c290d38,0x111011020011,[.raw 2 0x3575ff5 10 0x138020b020706012c02]⟩,⟨2,0xd85ab41695e540bca,0x2111011000011,[.raw 2 0x3575ff5 6 0x13702012c02]⟩,⟨2,0x109f565d588d9542e,0x1101210001,[.raw 2 0x3f5ddfd 19 0x135013401330128020901370130012c020b08]⟩,⟨2,0x4f998ebc1541e9ad2,0x101101210001,[.raw 2 0x375ddfd 12 0x13502090401370130012c06]⟩,⟨2,0x30613757ff5871a136,0x1020110101100,[.raw 2 0x1fd775f 8 0x131020138020b04]⟩,⟨2,0x24831df82dba349cb8,0x1010010201110,[.raw 2 0x1df7f57 12 0x1370130012c060135020904]⟩,⟨2,0x3137f90873e7eb808,0x110110200110,[.raw 2 0x35d7fd7 16 0x134013301300224040b0a0136020304]⟩,⟨2,0x1bc3cb09dfeda52e18,0x121001010011,[.raw 2 0x377ddf5 8 0x138020b04013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t378.length) := [(0x2185613002b76338f4,3,15),(0x13e177a1358f51f3c4,3,38),(0x12942a0cff98030640,11,15),(0x48282f1167d8470ab8,11,33),(0x13dbef1cbe44854b38,11,38),(0xf259751d072e81562,11,43),(0x36d4fac1bc70bddf9a,11,44),(0x2cabe12d26eb730888,13,13),(0x1c8d62fac4bdcd576,13,43),(0x6efda97227bbf3834,13,51),(0x6550d5b868343683c,14,43),(0x53c4aafbbdbea9e314,15,34),(0xb7ecb4d3f7b6851d68,15,36),(0x3b383eccd788843602,15,44),(0x8f84a3c5432894d48,16,34),(0xb3bb90a4615e496c,16,43),(0x63e83bfbac8648a4c,16,44),(0x5053664e824fd81d08,16,48),(0x60626f185993c2e85e,16,53),(0x13ffa51e0d64cd5dc,17,43),(0x2635cbc81af259acc,18,18),(0x4d907f84966daa1e2,18,43),(0x17cdd3012c84d3ebf8,18,54),(0xcf645938b499b45c1c,20,48),(0x313df27c94673e18fc,20,53),(0x22a266066037e074a0,22,46),(0x6bcdbb23831fdd8f3c,23,34),(0xfbeeb824d0d12ab06,23,53),(0x2d49c6314e3b02c158,24,34),(0x68b9724c37c164cd8,24,35),(0xc780e2614c5fc546,24,43),(0xc8f1379d5d656e292,24,44),(0x4805bffddd9c3b30c8,24,48),(0x2a4ec9ae4ff36bd8be,24,53),(0x4b3c046df9c67ebd50,25,51),(0xa05ec5dddfc8f60478,26,34),(0x289cbf5cf306369734,26,45),(0x5f6653ece83294c368,26,46),(0x3ab72e9ccc1c90d73c,29,29),(0x498658574d38470ee,29,43),(0xc630f500bf0267bd0e,29,48),(0x8c3eb5d51bbb5cd0a0,29,53),(0xfb1792dcd2d8d95a2,29,56),(0x2e10ed1d515fff93b4,31,31),(0x1df43ee32b59534798,31,36),(0xb3d416c87ef19270e8,31,48),(0x3fdeee5f60711ffc46,31,53),(0x35b44667430eded54e,33,46),(0x138279dc977ca97c0c,36,48),(0x6a213d90808c6f3f,39,43),(0xcc7bbb964c60faa36,39,54),(0x9894f9531a2b4b23f4,40,53),(0x1414c5c9af60b56e0,42,48),(0x137f906e129a5bdb85,43,45),(0x14f5c74212f16fa1b3,45,48),(0xc1f75e642eca89d210,46,53),(0xe5a077e88c5df7fbfe,46,54),(0xf4939134e8a6468970,46,56),(0x8d433c515179bf8230,48,51),(0x1bf0689504a0b8eed10,50,51),(0x2536d77167a2c2427e,51,55),(0xd18ab18a76f178d056,52,52),(0xd93925036f3f7958e4,53,53),(0x3e036728e06ae3f57d,54,54)]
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
theorem conclusion : AffineWireTree.Solves t378 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N378

namespace W113Vega13.C04.N381
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t381
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t381.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xeb930db6427b3e81e4,0x1000210101100,[.raw 2 0x1ff775f 24 0x135020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x56da330a9a7cd2fc14,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x27a2b7c07209af2144,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201320209020306]⟩,⟨2,0x187bb428e68e9948b0,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1320222020c06012f02]⟩,⟨2,0x45c2e5056911379070,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52d0a22021b04160215020d0f0d013302]⟩,⟨2,0x5369f3a6542792cebc,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202012f020c04]⟩,⟨2,0x7879b9c426164c703c,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020132020c04]⟩,⟨2,0x2238658b27cc9caa4c,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202012e02]⟩,⟨2,0x5ea8a79ce0689e978,0x111011000211,[.raw 2 0x3575ff5 8 0x132020904012c02]⟩,⟨2,0x1ec325dd9e9d0c9678,0x100101211000,[.raw 2 0x37ddd7f 17 0x13302052d0a22021b04160215020d0f0d]⟩,⟨2,0x2e4bf8a3fe454e4a94,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t381.length) := [(0x1dedd2ebaa6b31523a8,0,13),(0xb954e7add487437c40,0,16),(0x103e688043bdf16480,0,22),(0x1987eaf66545af668,0,26),(0x7488f481ed82726490,0,31),(0xfcc0e0a564502835b8,0,33),(0x513108ba93e1162f78,0,41),(0x38cf8b485bf14875a0,3,15),(0xad4914aef169ed26b8,3,16),(0x377bd629c35e547cbb8,3,18),(0x88d8539971c9e8d968,11,14),(0x118b83226918e12ea4,11,38),(0x2c4831d9d2aae6d32a,11,43),(0x131a339730fb6b0160,13,24),(0x125037b57f2e9e4768,13,26),(0x51d0e4a3f4c9e26bc0,13,35),(0x13878754fd20b86c0,13,43),(0x1616ce834d478df1c34,13,44),(0x58e9ad59dd04d5a0f4,13,50),(0x2514ab7149f4450788,14,14),(0xc36069ff61d876aa80,14,50),(0x1003c11ea7fdbc3b984,15,44),(0x459fee8bedd8616edc,15,52),(0x4b8edc360b5432cde,16,43),(0x1688d7c22156a801e88,17,35),(0x5db428a8418d610f6,17,43),(0x212ddc067acc942b4,17,51),(0x6881d5b2e0db2fc950,18,51),(0x38d0cbd9858434a4a,19,43),(0x44c3b9709b803531f0,22,26),(0x2104a68721b95c6fd8,22,29),(0xde828d3129f81c8a08,22,34),(0x156a02de475c1b45b18,22,48),(0x6f41469894fc0e4504,23,48),(0x2e90056bc3fce533d8,24,25),(0x6b636e23f83714a858,24,34),(0xe609f80f7621d7bc90,24,36),(0x128b5c1d86394754678,24,48),(0x8d7eda64464f85e0b8,24,51),(0xed478b57717c6991e0,24,53),(0xce47d391c019e502e0,26,34),(0x79ab0bb2a3aa0bb478,26,44),(0x1e4c3d2ffa4a2015090,28,29),(0x19a58cae3fb4585da70,28,34),(0x16a3af3bd205161b2,28,43),(0x73cba2b30630831dc0,28,51),(0x74bd1b058d77711798,28,53),(0xbbf3a5063e74c4c738,29,35),(0x2fb445a74d2ef2cc08,29,43),(0x5387a5bcd373fdb978,29,48),(0x526ab4c66d5dc2760,29,50),(0x4329de783c98c5c8d8,29,53),(0x4307f679e469222528,31,34),(0xab968c2314b5c3d5c8,31,48),(0x29e1a4e630f8a5202,32,43),(0xaef153a7ddc040fdf0,32,51),(0x50163774761f79bda8,32,52),(0x95a53c6f412e2c2ef4,32,53),(0xabaeafe88dd65a6c78,33,48),(0x362dade79f630e440c,33,53),(0x15944fcfdd63568bc8,35,38),(0x1156991e5811e5c814,35,39),(0x139417ef7992c649f8,35,41),(0x2d7b9dcaa24c14a6e,35,43),(0x3b8b32c27216f8b5,38,43),(0x71e134655466f189a,38,45),(0x3258e069cd9fe280,39,43),(0xc5932e0c82681cb3c,41,48),(0x47df40033ad969a6,43,43),(0x439862c521c5dd799,43,51),(0xfec076ebbdedab1490,44,44),(0x57797c64a1efcee77e,45,48),(0x91326859c5111a828e,45,50),(0x5a9a157ef5b8b006e4,45,51),(0xa0f13719122743ee2a,45,52),(0x83fa77a16f59887772,47,47),(0x4b3a33b1c920d04d6,48,48),(0x80d3b17f67b8155fb8,48,49),(0x2595680918a6a6df796,49,50),(0x2ebdd08f806d0b6c08a,50,52)]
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
theorem conclusion : AffineWireTree.Solves t381 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N381

namespace W113Vega13.C04.N382
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t382
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t382.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x643f799cdbe13060ac,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x47bfd3924d19f2f6c4,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,0x4108afbaa0e4bded14c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020135020704]⟩,⟨2,0x10cad2b2b6f61afffdc,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013502]⟩,⟨2,0x3a5752e9329cd10a1cc,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202012f020c04]⟩,⟨2,0x5077592e8cd7da497f8,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020132020c04]⟩,⟨2,0x4b37709b022851e3d0,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202012e02]⟩,⟨2,0x15c3c5a6767007e0adc,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1320222020c06012f02]⟩,⟨2,0xd935b0340f24d5c6f0,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52d0a22021b04160215020d0f0d013302]⟩,⟨2,0x2e756f335c51ed28294,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013502]⟩,⟨2,0x16b3b2cb5c7c4eb148,0x111001020011,[.raw 2 0x357dff5 8 0x13502012c020704]⟩,⟨2,0x11552e3309e662817e4,0x100101211000,[.raw 2 0x37ddd7f 17 0x13302052d0a22021b04160215020d0f0d]⟩,⟨2,0x183e6093546b83af1f8,0x121001010011,[.raw 2 0x377ddf5 6 0x13502013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t382.length) := [(0x7bfd5c4f03d55aa6498,0,13),(0x425ad1dd035c82b7d8,0,16),(0xda14efef454f75559f0,0,23),(0x176535e848090aa7030,0,31),(0x3aab6ff1e622613c7ba0,0,36),(0x27e471081b3ea598024,0,41),(0x86afd6ae0fd87042824,0,52),(0x25814f18536b13c1b58,3,13),(0x17de08ce32914a32660,3,16),(0x8c970c50bbdbe045968,3,18),(0xae57bf4b95f13c7768,3,22),(0x3ee4f9c2c061e5b0b20,3,26),(0x3999aaa9cfe72f330,9,43),(0xfa275a3e06ea171640,13,13),(0x1f63922c760895b5d60,13,26),(0x507393da511d1f318e8,13,53),(0x239f4ff099c0c942550,14,14),(0x3d4d28bdc1f91ab5a4,14,43),(0x71e7fbb5917efe7458,14,50),(0x1091ee78c35c486c3ec,16,44),(0x2a1ab527a474ba11036,16,48),(0x3a0f3740d9203300080,18,34),(0x2ba78dfc8cc58cd840,18,43),(0xa7b07159556dee06ebc,18,44),(0x4e1b9c7dc911d83d22,18,48),(0x5eebf448303deabc8b0,18,51),(0x40e3489b22128c4d0d0,20,34),(0x4080738f228ea21ce96,20,48),(0xd183717a77be44ba0c0,22,34),(0x83140216206cff3fc,22,43),(0x116360eaf4ab3182064,22,44),(0xe04f4c633527a61e7c,22,52),(0xda52e3e9ea60128395c,23,48),(0x815873e4833f9e4158,24,25),(0x666c79168daf15d9a30,24,34),(0x44f8e99102688c1ed70,24,35),(0x35e2227ea8715a0f910,24,36),(0xf8976ed1743051bd8,24,43),(0x4c0f04bc85a48a850b8,24,45),(0x64526ee080850e1a1ca,24,48),(0x2b7c40b903db13f902c,24,51),(0xc8a0250178d70a9328,25,46),(0x95a3d2560d91834d38,26,36),(0x129673bcbd3fa00ba948,28,34),(0x247f1d987b23e746fc,28,43),(0x3768d9a672ca0724aa4,28,51),(0x17529393bb0f327b2e0,29,29),(0x5bf7330d2ed268b99f4,29,40),(0x4d42a84a08e4697d5c2,29,48),(0x5fc09ba11b5ad07b964,29,51),(0x274a0e4dfe2e4c61968,31,48),(0xbd9305d7aad621e8d0c,33,52),(0x1ced8a376f85fd972d4,34,43),(0x6068104b8b18ea910e8,34,46),(0x119077582a795b7bce7c,34,52),(0x11e9225607e4c210c8,35,39),(0x10bc03e858977611d4c8,35,44),(0x11f30780e9c9021261f4,35,52),(0x1208bb87f9d5a3895a0,36,40),(0x30b49dc1423c41f6dfc,36,48),(0x47cc473883e4ba1688,38,45),(0x41b0031c8ad6a7960,39,43),(0x8f2602c7f51bf5877e,39,45),(0x8da65b755a846b7fa4,39,51),(0x5b852f39014ba792,42,43),(0x1da3826324517f2c4c,42,47),(0x5a37942b3c7789021,42,48),(0x3a64fc272b6ca53e6,43,43),(0x7e2cc9a0810f9c97ee,43,45),(0x67fde1ac6fe7a4240,43,52),(0x15825a8edfae9974d27e,44,44),(0x216289e9cfeada09919c,45,50),(0xbdd397d289046854866,45,52),(0x838b6bdf74ad869a080,47,47),(0x2ba631278842b4548a4,47,51),(0x5b6c7c44b55eb14c4b1,48,52),(0xc46b94ee49c4186c820,49,50),(0x2006faef126762d16dc4,50,52),(0x16b3bffd0a6fd231d0c,52,53)]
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
theorem conclusion : AffineWireTree.Solves t382 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N382

namespace W113Vega13.C04.N385
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t385
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t385.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x44029,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013202]⟩,⟨2,0x6f39a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,94169,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1320222020c06012f02]⟩,⟨2,77420,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04012f02]⟩,⟨2,79739,0x110110201110,[.raw 2 0x35d7f57 34 0x1a5366935028e30142e0529321f101e081d101c421b101a5a10080d03ef1b013402]⟩,⟨2,14524,0x1101101210001,[.raw 2 0x175ddfd 32 0x1963601963401962d072a072901260a213c1b0a1a01be123c0d04f117013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t385.length) := [(19922,0,0),(40339,0,1),(40005,0,2),(0x254c43,0,3),(41888,0,4),(40919,0,5),(39585,0,6),(40146,0,7),(41476,0,8),(39584,0,9),(39835,0,10),(39747,0,11),(0x18b67a,0,12),(0x2f586,0,29),(0x249422,0,36),(59415,0,39),(0x4b7b4,0,49),(0x172758,0,52),(21029,1,1),(40373,1,2),(41081,1,3),(41413,1,4),(39845,1,5),(39272,1,6),(39660,1,7),(39923,1,8),(39889,1,9),(40218,1,10),(40094,1,11),(41050,1,12),(20081,2,2),(40054,2,3),(40034,2,4),(40785,2,5),(39931,2,6),(40216,2,7),(40547,2,8),(41493,2,9),(40878,2,10),(40631,2,11),(40519,2,12),(20133,3,3),(40952,3,4),(39464,3,5),(40416,3,6),(41421,3,7),(39819,3,8),(39722,3,9),(40994,3,10),(40163,3,11),(0x10c44e,3,12),(0x4617b,3,13),(0x48310,3,15),(0x30b61,3,34),(0x6405e1,3,36),(0x343f91,3,44),(0x666c1,3,46),(0x12145a,3,49),(0x1b666d,3,52),(0x49ed29,3,53),(20770,4,4),(39317,4,5),(40412,4,6),(40924,4,7),(39727,4,8),(39020,4,9),(40443,4,10),(40121,4,11),(41288,4,12),(20283,5,5),(41254,5,6),(41089,5,7),(40476,5,8),(40869,5,9),(40706,5,10),(40628,5,11),(40030,5,12),(20028,6,6),(40869,6,7),(41213,6,8),(41567,6,9),(41128,6,10),(40551,6,11),(40395,6,12),(19937,7,7),(41347,7,8),(39744,7,9),(39409,7,10),(40327,7,11),(39442,7,12),(20331,8,8),(40184,8,9),(40463,8,10),(40288,8,11),(39854,8,12),(0x113e26,8,48),(20589,9,9),(40007,9,10),(41177,9,11),(39938,9,12),(0x366f7,9,53),(19695,10,10),(40690,10,11),(39989,10,12),(20389,11,11),(40725,11,12),(0x61e8c,11,52),(20567,12,12),(0x11c169,12,13),(0x3809e,12,44),(0x310ccb,12,48),(0x199d4a,12,52),(71023,13,22),(19657,13,29),(0xa5014,13,36),(0x111a34,13,44),(0x2fecc,13,46),(0x4b118,13,48),(0xec27d,13,53),(12933,14,43),(69877,14,48),(0x3bbaf,14,53),(0x1f92a,15,48),(94044,16,48),(0x7b1e7,20,48),(0x6ef6d,22,34),(0x99cad,22,50),(0xe1eaa,22,53),(0x66ca6,23,48),(0xdf110,24,36),(0x47d6a,24,48),(0x33c60,24,53),(0x396e6,26,48),(86911,28,29),(8261,29,29),(5094,29,31),(0x128d12,29,34),(0x15b62e,29,36),(0x6362d,29,46),(0xcef48,29,50),(0x470af,29,51),(99333,29,54),(2210,32,43),(0x32a1e,33,48),(0x11fa77,36,44),(0x1d3e86,36,46),(0x170b38,36,48),(0x5e4441,36,54),(214,38,43),(20948,43,45),(4490,43,49),(17157,43,52),(45428,43,53),(54812,43,54),(0x26d92,44,44),(0xa6d19,44,46),(0xbcd5f,44,48),(0x28d340,44,52),(0x1ea4e,46,46),(0x6a957,46,49),(0x2657ef,46,52),(0x514bd,47,47),(0x2b51f,49,52),(0x21cd1f,49,54),(0xb1de0,50,53),(0x46806,51,52),(0x3dbd6,52,52),(0x19ccb9,52,53),(0x2fa231,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1095,![21,24,-17,26,40,-20,-16,2,-8,-33,-3,-12,19]),(383,![37,-28,-18,3,0,16,8,33,38,-22,-7,-22,-40]),(206,![4,11,24,8,-10,-4,30,-30,-9,-30,-40,5,-21]),(3670,![40,17,12,-34,-24,-24,16,26,-24,-5,14,0,9])]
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
theorem conclusion : AffineWireTree.Solves t385 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N385

namespace W113Vega13.C04.N386
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t386
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t386.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xbaf5574a4b260,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201360135013206]⟩,⟨2,0x2a53c79c79a40,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0xec8cd2d8eea0,0x2100100111100,[.raw 2 0x37df55f 10 0x1350132012c06013602]⟩,⟨2,0x190dc39a86b4e,0x1001102111000,[.raw 2 0x1f5f57f 23 0x2836053505333c2f3c2c01270a1202110a0d5f13013202]⟩,⟨2,0x79204fc36782,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52d0a22021b04160215020d0f0d013302]⟩,⟨2,0x1053e1617ac00,0x1011012000111,[.raw 2 0x1d77fd5 30 0x6936323419321931022b012616210a1b16180a160215160e01a019013302]⟩,⟨2,0x2a1833ba43442,0x1001102110000,[.raw 2 0x1f5f5ff 32 0x6436193532344b33322f642d012b01271925141d14180a0e01af190132020304]⟩,⟨2,0x16ceecc7d9b90,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020132020c04]⟩,⟨2,0x4a1fed990781e,0x1011010200110,[.raw 2 0x1d77fd7 15 0x1936012b0126322219090133020004]⟩,⟨2,0x4e79d4094f2c2,0x110012000111,[.raw 2 0x35f7fd5 23 0x132022836053505333c2f3c2c01270a1202110a0d5f13]⟩,⟨2,0xc3d21f4befbe,0x110012001111,[.raw 2 0x35f7f55 32 0x1320203046436193532344b33322f642d012b01271925141d14180a0e01af19]⟩,⟨2,0x82d055b45ca0,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04012f02]⟩,⟨2,0x1d3c9ee1f6b60,0x2101100111000,[.raw 2 0x375f57f 10 0x1350201360132012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t386.length) := [(0x1094f41e720544,0,25),(0xe02e7635c200,0,26),(0x1d2625634fd618,0,31),(0xcc8cf00339998,0,36),(0x233c024fb97bb0,0,46),(0x1b75e8399c7e8c,3,13),(0x21358f2b910472,3,46),(0x26a7be91484a86,3,53),(0x92460830399ac0,4,36),(0x8b34fc6bc337a0,4,54),(0x5d9d75e16c8c0,13,13),(0x6d61aeffa2c4,13,43),(0x17d02adad378a8,13,48),(0x1a29bf3b659062,13,53),(0x166a3188684e,14,43),(0x78f44e6ef7740,14,50),(0x2832c13ccd80e,14,53),(0x9968d6b4d59f2,16,48),(0x45f163725fc0,17,43),(0x6277f9e88e348,17,53),(0x4d3e56e1ff12,18,43),(0x92c269ec7efb2,18,48),(0x1239cf82ca2a54,18,53),(0x170d796007b2,20,43),(0x13900c9885a64a,20,48),(0xaa3c8c3c94db8,21,34),(0x80744836b72,22,43),(0x2e426a45fb84,22,48),(0x20f593ba0bc48,22,53),(0x26ed682549fb0,23,34),(0x58b0a6f8c9b96,23,48),(0x25b983a010d3f0,24,34),(0x3034e060429b40,24,36),(0x2aef6be866580,24,46),(0x8e6c2fe6e9550,24,48),(0xb25ede6b36aa0,24,51),(0x9a9dad6919e20,24,54),(0xe8aa8d6eed1cc,26,34),(0x40843333142a0,26,46),(0xf1a1ab59088c,26,53),(0x68e9975796758,28,34),(0xb2e3b5eddce80,28,36),(0xdae32d41a26c0,28,51),(0x2e6dd9b752260,29,29),(0x1a674a284b89c8,29,34),(0x100adf38549ac0,29,36),(0x294a5e352ba0,29,43),(0xdf863f65c7e10,29,46),(0xb3f8c500084ea,29,48),(0x87b845143ab30,29,51),(0x1c95a24c00f32,31,48),(0xcab2fbb9baff8,32,34),(0x5e703f230dd00,32,54),(0x36f852de4332c,33,34),(0xceb3f62adacc0,33,36),(0x68d6669ef9260,33,48),(0x46766aef02be,34,41),(0x3c011c795f7d14,34,45),(0x2c8f48c162e510,36,44),(0xe5b7bd2f6d5,39,43),(0x1b7b06feac1b60,40,51),(0x4f0ac4cdaa0,42,50),(0x99e0c6f583f4,43,44),(0x9ddde0f4ae8c,43,45),(0x91b70c7d2085,43,53),(0x10505fe229a66,43,54),(0x158d82f50f288,44,46),(0x1b07591da5da00,44,51),(0x1afd0c6a4ab896,44,53),(0xfca3e21c449b8,44,54),(0xf584cc7e4c02,45,48),(0x1cb6a8f280d9f0,45,51),(0xd8273c95256a8,48,54),(0x473222e351278,50,52),(0x27a826f1f7110,51,51),(0x5ddbca4b8d50,51,52),(0x3b43ed56e58ee6,52,53),(0x6dff70daab5ca8,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 76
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
theorem conclusion : AffineWireTree.Solves t386 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N386

namespace W113Vega13.C04.N388
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t388
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t388.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,79021,0x1100100111200,[.raw 2 0x17df57f 10 0x12c020b040135020904]⟩,⟨2,0x1a1f7,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x23ce8,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013202]⟩,⟨2,0x5d2d3,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13602072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,20369,0x110110201100,[.raw 2 0x35d7f5f 36 0x136020b04048d341930192c0b2b01270a216e1d78190a16141264100a0d03c20304bf1b]⟩,⟨2,63645,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1320222020c06012f02]⟩,⟨2,32324,0x1011012000111,[.raw 2 0x1d77fd5 21 0xa350534021d02180214040e0a0c0a030f11013302]⟩,⟨2,0x1a482,0x111011000211,[.raw 2 0x3575ff5 8 0x132020904012c02]⟩,⟨2,6377,0x10012000111,[.raw 2 0x3df7fd5 10 0x135020133020c020906]⟩,⟨2,27126,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202012f020c04]⟩,⟨2,28175,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t388.length) := [(3074,0,0),(5545,0,1),(5318,0,2),(5846,0,3),(5651,0,4),(6082,0,5),(6021,0,6),(6007,0,7),(6006,0,8),(6379,0,9),(5577,0,10),(5977,0,11),(5655,0,12),(0x136732,0,13),(0x41f5a,0,14),(0xbdfe5,0,16),(0x1eb5b,0,25),(0xc534c,0,48),(0x8d7ad,0,51),(3107,1,1),(6111,1,2),(5977,1,3),(5234,1,4),(6044,1,5),(5907,1,6),(5977,1,7),(5688,1,8),(6139,1,9),(5663,1,10),(5819,1,11),(5697,1,12),(3196,2,2),(5989,2,3),(5642,2,4),(5756,2,5),(5437,2,6),(6197,2,7),(5565,2,8),(5461,2,9),(6392,2,10),(5805,2,11),(6264,2,12),(2858,3,3),(5870,3,4),(5728,3,5),(5781,3,6),(5758,3,7),(5812,3,8),(5766,3,9),(5751,3,10),(5774,3,11),(5732,3,12),(0x88be6,3,13),(0x4f73f,3,15),(0x720fa,3,16),(0x2a7435,3,31),(0x29488f,3,36),(62200,3,38),(0x656338,3,46),(0x471619,3,49),(0x952bc,3,50),(0xf9cad,3,51),(0x67db0,3,53),(3643,4,4),(5365,4,5),(5472,4,6),(5397,4,7),(6170,4,8),(4517,4,9),(6639,4,10),(5920,4,11),(6703,4,12),(3270,5,5),(5696,5,6),(5981,5,7),(5671,5,8),(6404,5,9),(4800,5,10),(5761,5,11),(5604,5,12),(3363,6,6),(5151,6,7),(6239,6,8),(6629,6,9),(5289,6,10),(5887,6,11),(4819,6,12),(3493,7,7),(5418,7,8),(5944,7,9),(6024,7,10),(5739,7,11),(6183,7,12),(2949,8,8),(5679,8,9),(5800,8,10),(5867,8,11),(5656,8,12),(3709,9,9),(4649,9,10),(5840,9,11),(4642,9,12),(3745,10,10),(5798,10,11),(6596,10,12),(2915,11,11),(5757,11,12),(0x338b0,11,15),(0x1e888,11,18),(74849,11,24),(0x8b74e,11,31),(0x972e1,11,44),(0xd3e5a,11,51),(3458,12,12),(0x14a6e5,12,51),(54801,13,24),(0x5ab3e,13,34),(31903,13,43),(0x5a251,13,46),(40021,14,50),(71641,14,52),(0x5df03,14,53),(26639,15,34),(0x2dddf,16,24),(6763,16,43),(21306,16,54),(3749,17,43),(0x25f48,18,29),(17785,18,43),(0xa3a8d,18,52),(9558,19,43),(4008,22,43),(94214,22,53),(17650,23,43),(10598,24,29),(43503,24,34),(1419,24,36),(3753,24,43),(70775,24,48),(3743,26,43),(9814,27,43),(0x1f8b3,28,36),(0x5e3b3,29,31),(89249,29,36),(0x404c9,29,46),(0x430ed,29,51),(0xf5b5a,29,54),(15438,30,43),(0x160d16,31,34),(0xd6c37,31,52),(0x495e0,34,36),(0x176163,34,46),(0x4ad11,34,54),(0x1be8a7,35,46),(0x7416a,36,54),(332,39,43),(0x5f60c,44,45),(0x14bbe2,44,48),(59572,44,51),(0x3f864,44,54),(0x100a5e,45,54),(0x403a4,46,48),(0x38e07a,46,52),(0x9d7ba,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(553,![14,9,-10,0,-33,25,15,9,-8,38,-40,0,-24]),(52157,![4,0,2,0,-3,1,-3,2,-1,0,3,0,1]),(804,![4,-1,-4,0,-34,16,21,-25,-10,40,-6,1,-22]),(2446,![2,0,10,0,-25,-15,-4,40,-11,14,33,1,-1]),(1114,![27,8,-7,0,-21,23,24,9,-40,11,-22,1,-8]),(36,![1,-3,10,0,3,23,-40,33,-19,-14,1,-2,38]),(0x550f9,![1,1,-1,0,3,1,-1,-4,0,2,-4,1,2])]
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
theorem conclusion : AffineWireTree.Solves t388 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N388

namespace W113Vega13.C04.N389
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t389
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t389.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2ceb7,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x32d59,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1360131012f06013202]⟩,⟨2,15624,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1360132013106012f02]⟩,⟨2,0x19c5c,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52d0a22021b04160215020d0f0d013302]⟩,⟨2,56670,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13601320131022208012f02]⟩,⟨2,59338,0x110012000111,[.raw 2 0x35f7fd5 10 0x1320201360131012f06]⟩,⟨2,10424,0x1101001010021,[.raw 2 0x177ddfd 29 0x136020533018230012a14286e240a220c1f141d14180e14061001a017]⟩,⟨2,0x1f2d9,0x111011000211,[.raw 2 0x3575ff5 8 0x132020904012c02]⟩,⟨2,0x36947,0x2010110101100,[.raw 2 0x3dd775f 6 0x13102013602]⟩,⟨2,8907,0x2101001010011,[.raw 2 0x377ddf5 6 0x13602013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t389.length) := [(4653,0,0),(8771,0,1),(9275,0,2),(8491,0,3),(8167,0,4),(8176,0,5),(8308,0,6),(8827,0,7),(9515,0,8),(9103,0,9),(9528,0,10),(7814,0,11),(8123,0,12),(0x87994,0,16),(0x7ff7a,0,29),(35055,0,39),(0x1221fe,0,46),(0x40a9c7,0,48),(0x290f82,0,54),(3211,1,1),(7607,1,2),(9213,1,3),(9101,1,4),(9058,1,5),(9221,1,6),(8351,1,7),(10620,1,8),(7858,1,9),(9797,1,10),(9247,1,11),(8511,1,12),(3601,2,2),(9101,2,3),(8719,2,4),(9260,2,5),(9244,2,6),(9222,2,7),(8930,2,8),(9925,2,9),(8782,2,10),(9060,2,11),(8780,2,12),(4225,3,3),(8481,3,4),(8879,3,5),(8824,3,6),(8620,3,7),(8422,3,8),(8616,3,9),(8224,3,10),(8772,3,11),(8298,3,12),(0x57ed3,3,13),(0x97088,3,16),(0x311706,3,36),(0x1d6a1b,3,44),(0x101000,3,45),(0x17382e,3,46),(0x199381,3,48),(0x3842ec,3,49),(0xecbc2,3,51),(0x5e12d3,3,54),(4177,4,4),(9134,4,5),(9177,4,6),(8571,4,7),(8592,4,8),(9397,4,9),(7934,4,10),(8816,4,11),(7559,4,12),(4300,5,5),(8705,5,6),(7912,5,7),(8063,5,8),(7362,5,9),(8569,5,10),(9243,5,11),(9630,5,12),(4263,6,6),(8198,6,7),(7658,6,8),(7518,6,9),(8438,6,10),(9110,6,11),(9938,6,12),(4244,7,7),(10416,7,8),(8637,7,9),(10070,7,10),(7748,7,11),(7846,7,12),(24084,7,43),(3467,8,8),(11065,8,9),(8082,8,10),(7476,8,11),(9658,8,12),(3164,9,9),(10674,9,10),(7852,9,11),(9055,9,12),(4067,10,10),(7900,10,11),(8008,10,12),(4682,11,11),(9214,11,12),(18494,11,43),(0xc49a0,11,45),(0x5c874,11,48),(0x1f407,11,49),(12105,11,52),(2928,12,12),(0x1891a,13,34),(15228,13,43),(0x5371d,14,53),(0x317ca,15,34),(833,15,48),(0x1f4ff,16,24),(92744,16,34),(2080,16,43),(56346,16,52),(98035,22,50),(0x1da35,22,51),(0x37cd2,22,53),(33016,24,29),(0x118e25,24,36),(73371,24,46),(0xae681,24,48),(0x21e89,24,54),(4012,28,31),(0x69a71,28,36),(0x79d9f,28,46),(0x45eda,29,31),(0xbf5ab,29,34),(0x9f0b2,29,48),(0x3a5b9,29,49),(0x26fec,29,51),(0x4f3fc,29,53),(0x58a57,31,48),(0x15015f,34,36),(3000,34,38),(74979,34,43),(0x5ca3e,34,44),(0x3acee,34,45),(0x10ba6d,34,46),(0x28d331,34,49),(0x3799f6,34,54),(28445,36,43),(57301,36,48),(0x6a085,36,52),(33857,37,43),(790,43,43),(23195,43,45),(9491,43,46),(42149,43,48),(22232,43,51),(38751,43,54),(0x28860,44,51),(0xd439f,46,48),(0x230d9d,46,52),(0x23fa8c,48,49),(0x27d23,49,51),(0xf99e4,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(603,![13,1,8,2,24,-19,-19,28,-4,-36,4,5,40]),(391,![27,2,4,-9,-5,-24,-25,36,32,37,20,-40,-15]),(3393,![6,22,-11,6,0,-1,-1,11,-40,38,-15,0,22]),(1874,![40,6,-9,1,-15,4,3,3,-7,-6,18,29,-12]),(401,![14,10,-9,-12,-26,17,17,20,-7,40,-29,4,-40]),(1816,![40,4,5,-7,-16,-17,-17,37,1,1,36,-16,4]),(1140,![36,7,-1,-8,-40,13,19,-7,-14,32,-9,7,-23]),(540,![10,28,7,-11,4,0,-23,29,-40,13,-13,-20,33])]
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
theorem conclusion : AffineWireTree.Solves t389 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N389

namespace W113Vega13.C04.N391
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t391.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2ab5979bf4ab60,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13202052d0a240a23041f041b020d0f0d]⟩,⟨2,0x12cda8828db7e8,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020131020a020706]⟩,⟨2,0x2f656c38bf67c,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040131020a04]⟩,⟨2,0x4783f73e9f9d4,0x111001020011,[.raw 2 0x357dff5 10 0x131020a04012c020704]⟩,⟨2,0x44389caaf947a,0x1101001010021,[.raw 2 0x177ddfd 31 0x131020c0464320293304b2d022a03291928501f1e1d1e180a140a1002ac17]⟩,⟨2,0x4193b74bff314,0x110011200111,[.raw 2 0x35f5fd5 17 0x52d0a242823041f041b020d0f0d013202]⟩,⟨2,0x6e74ac1c63bf6,0x110211000111,[.raw 2 0x35f5fd5 17 0x52d0a240a23041f041b020d0f0d013202]⟩,⟨2,0xb02b14806160,0x101001010021,[.raw 2 0x377ddfd 27 0x131022330232c01277824042104170a160415121408100e0d7317]⟩,⟨2,0x125f2e45d5814,0x1010110121100,[.raw 2 0x1dd775f 23 0x530052d052c021f02180217020f020d140a0f13013102]⟩,⟨2,0x89f71809408a8,0x1010110101120,[.raw 2 0x1dd775f 27 0x2330232c01277824042104170a160415121408100e0d7317013102]⟩,⟨2,0xcf00bf181874,0x111011020011,[.raw 2 0x3575ff5 10 0x131020a020706012c02]⟩,⟨2,0x1e64503581ee6,0x111011200011,[.raw 2 0x3575ff5 12 0x13101300125020008012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t391.length) := [(0x326452fd51a4a0,0,15),(0x33dc99525c228,0,16),(0x136279d1f6098,0,30),(0x5bdbc391e2278c,0,31),(0x192a2dbe94c652,0,37),(0x7bda7769edcc8,0,41),(0x1822861fa4e0,0,42),(0x9df9c4772f5688,3,13),(0x52be973124c474,3,14),(0x217bdd5d4cbfc10,3,44),(0xee59b8dde5478,7,23),(0x1fec90f200c050,7,28),(0x21d4192c507d60,7,31),(0x2199c0ccce8b6,7,41),(0x8d87181ca838,7,42),(0x118882470a8fb2,10,49),(0x12d824fef482f2,11,45),(0x168145f695b04,12,32),(0xdd57c92a5f1cc,13,13),(0x35aafe66126354,13,35),(0xaeb3b0f4a5110,13,36),(0x3f7a41ad56740,14,18),(0x6853791f86e260,14,35),(0x4555a17f083a,14,38),(0x7ad26e73222f7a,14,50),(0xfdc566593cdd8,15,35),(0x2821ad3d7e5840,15,36),(0xa30d1a96e26f8,16,32),(0x2e70961331d380,16,35),(0x5b2e8174ea9dc,16,45),(0x4f901c7611ce6c,18,35),(0x14b0600eb66db2,18,44),(0x93f721da1a1ee,20,48),(0x2fd44859098864,22,35),(0x7fe114659513e,22,50),(0x50c0389866728,23,23),(0x24831865c7b3b4,23,34),(0xe82cd5cd63db8,23,35),(0x2821ad3d7e5840,24,34),(0x21c6b9d689ada0,24,45),(0x265b1840513b4e,24,48),(0x17691ab89aac88,26,35),(0x271263a39fcb8,27,27),(0x4c80d1d183de8,27,28),(0x486d5eab81846c,27,45),(0xd38f39305f570,28,29),(0x4a4a99fa4bcd4,28,31),(0x4afd37a878b158,28,36),(0xa64103ead7084,28,37),(0x13d688cc7f8976,28,47),(0x13a3825c4f1272,28,48),(0x1249e210bce96,28,49),(0x4777f4f0c21a6,29,49),(0x1d929b8c833f34,31,31),(0x12ef789498bb4c,31,34),(0x16611fd8847578,31,35),(0x773dd6f161489c,31,36),(0xd80e2fbb5430e,31,45),(0x63822b7e5496c6,31,48),(0x1359bd85ecd90c,31,49),(0x27cf5e994122d0,32,36),(0x4f8aab5a088524,33,35),(0x125e579d551c2e,33,49),(0x393253ab3eee4,35,39),(0xfcf197460967d6,35,44),(0x9ac40f5d8f41a4,36,49),(0xe18c863b19be7,37,40),(0x1e727bb62cb10,38,50),(0xa7df7ad49174,39,45),(0x772ea016d0424,41,48),(0x478de6ee6b149,41,49),(0x3f7612bf6a487,42,48),(0x3afa347b39bb7,42,49),(0x5245c1f32c3a10,44,44),(0x40f8ef72b73b85,44,50),(0xe18c863b19be7,47,47),(0x129f027155e996,47,50),(0x9afa9232541c12,50,50)]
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
theorem conclusion : AffineWireTree.Solves t391 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N391

namespace W113Vega13.C04.N394
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t394
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t394.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4aa747a52f2af6e4c0,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020a3205310530052e021d021c0218040d0f11]⟩,⟨2,0x1802d2e108dfadf2ce,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013202]⟩,⟨2,0x13c927a0cd4e189612,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202012f020c04]⟩,⟨2,0x3ce24d71a064c24786,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,0x6bb2fb5b9685f72a20,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020132020c04]⟩,⟨2,0x1f5e268fa0bed09584,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04012f02]⟩,⟨2,0x599d9fedf2167f3dc,0x1000110121100,[.raw 2 0x1fd775f 12 0x132012e012c060131020a04]⟩,⟨2,0xd3664143d07b1286a,0x101101010021,[.raw 2 0x375ddfd 27 0x3731192e012b3224021f0c1d0a1b021802130a1255150130020c04]⟩,⟨2,0x8c20cf29157b6bfca,0x1010010101120,[.raw 2 0x1df775f 27 0x130020c043731192e012b3224021f0c1d0a1b021802130a125515]⟩,⟨2,0x1604dd95c7b327c8a0,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1320222020c06012f02]⟩,⟨2,0x2e38982099b8902b12,0x111001020011,[.raw 2 0x357dff5 12 0x131020a040132012e012c06]⟩,⟨2,0x26b15349850c923230,0x1010110101120,[.raw 2 0x1dd775f 27 0x2330232c01277824042104170a160415121408100e0d7317013102]⟩,⟨2,0x23d2edbf94a17aaa92,0x101001010021,[.raw 2 0x377ddfd 27 0x131022330232c01277824042104170a160415121408100e0d7317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t394.length) := [(0x53b7610cc3ce7801f8,0,13),(0x82eea62e74783c3a60,0,15),(0x7fe64b3ca479ab6f88,0,16),(0x3abbc90e21228245e,0,41),(0x18931bc1b05ba79c7a2,0,46),(0x1027177a6efcf4fb8dc,10,49),(0xfb036704b92eed9138,12,49),(0x1d118960574a4be898,13,13),(0x24ee9282c1fc24e186,13,46),(0x3e3eb9f8a120881382,13,49),(0x708159edbd42f576fa,13,52),(0x3debcaffc2e0e6c290,14,14),(0x173d4ae5b5fe71b248,14,45),(0x4da38cdedda33090c,15,15),(0xde19bff30d0175904,15,34),(0x6d22097c98ca41aba4,15,36),(0x5e5c3a01d578528dae,15,44),(0x41c13e8f52724158b2,16,45),(0x111b6107493dc831126,16,48),(0x3837e8aa0f54f0562a,16,49),(0x1d38258f5813423ec4,18,18),(0x124a02be27f6006d3f4,18,34),(0x10cf0402c833d16a1a4,18,44),(0x607eb68cf5d53c63d6,18,48),(0xe402daad5057d25c64,20,35),(0xa3ebe291d1ed979d02,20,48),(0x274d6582042356fe4,20,50),(0x55af11e4080b9df40,22,22),(0x14714cadd2ce79871c,22,23),(0x151db9ae9d6d617f60,22,25),(0x41a69b2b371ad8d0f6,22,49),(0x3b4935882d7988938c,23,34),(0x9cb9bbdbc6b9ea2a68,23,46),(0x1017d9d676021887164,24,35),(0xdecf7b8a687a02b290,24,45),(0x83565ba448e5cb50cc,24,48),(0x26d2c887fa10786208,25,34),(0x20b77e0dd3be143f34,25,52),(0x168a7742abb90e6ffe,26,45),(0x301b31750bfc1194d8,27,36),(0x8af7ff479a9c58c52c,27,45),(0xa2b139b8fe24d9a30,28,28),(0x4324bd39b34b8cb430,28,29),(0x5a356e10cfeca35aa0,28,34),(0x1372eddff48df44a4dc,28,36),(0xe230c19a8d234c016,28,37),(0x5ae50b53926ab353b2,28,46),(0x3391dc3ebfc2b61e3c,28,47),(0xb243fbcb6a98f97390,28,48),(0xc76f6fd1d12e055a0,28,51),(0x2c0446690e461c44b6,29,48),(0x5a40f0bec2e66ed9a0,29,49),(0x85b1a73b83bcd9274,29,50),(0x2523b4e1c59d1e9de8,31,31),(0x27f3f9599498cd86858,31,36),(0x204c4ec54b36ed377e,31,37),(0x99754921b71c23ed6,31,45),(0x65c9103e4cfd0c3cb8,32,34),(0xc947b12d13759d260,32,52),(0x882f103a96b104f264,33,34),(0x42e7bc073313d14e6,34,41),(0x2a99f99daa401ae24,35,39),(0x607d21348006e2a96,35,43),(0x8eed1c740e5e7b91a6,35,47),(0x24149892e3e668d2e56,35,52),(0x506913f017a643719d,37,50),(0xe4c799d6a3c382147,39,45),(0xc08dd4960cecd275,39,47),(0x4c314ac49d3883cb3,39,49),(0x13cd76a89dc5792adf,41,49),(0x265297094c33928c7,43,44),(0x84c769a12871434a8,43,45),(0x257737c68fcc08989,43,52),(0x12c4cf2a7791e815979,44,49),(0x8139d8dff99b33f1f9,44,51),(0x25e02b0d9bb1714c237,44,52),(0x15e31e95e66141656f9,47,47),(0x5b4efc099e2f05e3b2,48,52),(0x13877bc4ac1ff64b14d,51,52)]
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
theorem conclusion : AffineWireTree.Solves t394 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N394

namespace W113Vega13.C04.N395
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t395
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t395.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x32f52fd360,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c0205340531021f021c0218040d0a0d]⟩,⟨2,0x2c1e036b30,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013202]⟩,⟨2,0x10da7124ce,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,0x6958012ba,0x1001120111000,[.raw 2 0x1f5f57f 6 0x12e02013202]⟩,⟨2,0x21c3084be,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202012f020c04]⟩,⟨2,0x18e015f83e,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04012f02]⟩,⟨2,0x205f82e1e0,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020132020c04]⟩,⟨2,0x1aebe60512,0x1010010200110,[.raw 2 0x1df7fd7 19 0x134020c0405340531021f021c021804120a0d]⟩,⟨2,0xffdf61032,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩,⟨2,0x4cb104d2,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202012e02]⟩,⟨2,0x14f1d31e2,0x1110010200110,[.raw 2 0x15f7fd7 10 0x134020c020b06012802]⟩,⟨2,0xdbbd0c600,0x101001010021,[.raw 2 0x377ddfd 27 0x131022330232c01277824042104170a160415121408100e0d7317]⟩,⟨2,0x10d7cfe414,0x1010110101120,[.raw 2 0x1dd775f 27 0x2330232c01277824042104170a160415121408100e0d7317013102]⟩,⟨2,0x1ce2597c2c,0x111001020011,[.raw 2 0x357dff5 12 0x131020a040132012e012c06]⟩,⟨2,0x547d23f54,0x101101211001,[.raw 2 0x375dd7d 19 0x5340531021f021c021804120a0d0134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t395.length) := [(0x1a54484ee74,0,0),(0x1704a8536b0,0,11),(0x44ab05d530,0,15),(0x5eae7730b4,0,31),(0xcfce5ccf8,0,36),(0x2f9e76104e8,0,46),(0x1527d6a7cc,0,49),(0x14b25878e14,3,13),(0x3a163ae738,3,22),(0x3573a19390,3,28),(0x1c57506c98,3,39),(0x4061e5faf78,3,44),(0x3709d08bcc,9,47),(0x10dea0de23a,9,52),(0xf6efa24540,11,11),(0xfdcfc7b0,11,14),(0x8294ca4a56,11,45),(0x2a122814a3c,12,12),(0xe76cae64d4,12,13),(0xe023f3eb1c,12,22),(0x5a7b153077e,12,49),(0xae000ee4c,13,29),(0x6cd0914adc,13,46),(0x21d432b770,14,14),(0x7b1efa1704,14,45),(0x3c34aff878,14,49),(0x32c327f0,15,29),(0x2549cc491c,15,36),(0x639b99a45e,16,44),(0x1d7f0a2b64,18,24),(0x12ff129a910,18,34),(0x13440f59c,18,43),(0xcc56830d6,18,44),(0xc95bb548c8,18,47),(0x76ee086d2,18,48),(0x16c6c37eb8,18,52),(0x2b8ec7036c,20,35),(0xb9bdb39fbc,20,52),(0x45aed6590,22,22),(0x2c20d64e48,22,35),(0x14fdd7f912,22,46),(0x1e1a57fc3c,22,49),(0x244bfc816c,23,34),(0xa2b396bbfc,24,45),(0x14d5ddc3c4,24,52),(0x29169657be,27,52),(0x345c941170,28,29),(0x8324529fac,28,36),(0x1b62e6ae60,28,44),(0x1d79a2d2b2,28,46),(0x120d81918,29,32),(0x758fff26c,29,35),(0x5adf554440,29,36),(0x5e6778baac,29,48),(0xa452ce4a68,29,49),(0x160b3793b4,29,51),(0xa9901686b0,29,52),(0x155acea9f4,31,31),(0xd92bad3cd4,31,36),(0x1304259e16,31,45),(0xba70fd6d8c,34,35),(0x1a70f1655fa,34,44),(0x8bde5d0f42,34,50),(0x10912d9ecc2,34,51),(0x7ee6b3800c,36,36),(0xaf298305d,39,44),(0x4cdb91c73d,40,46),(0x10881d901f9,44,44),(0x8fb91caa86,45,49),(0x646d919511,46,46),(0x1401a104ef5,46,48),(0x94f1f30553,46,49),(0x117deb17dc,46,52)]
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
theorem conclusion : AffineWireTree.Solves t395 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N395

namespace W113Vega13.C04.N396
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t396
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t396.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x12b259af526087efc60b4,0x1000100110200,[.raw 2 0x1fdf5ff 19 0x12d0205310530021f021c0218040e0a030a0f]⟩,⟨2,0x26723b8b32ba61e5a4d4c,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020a3205310530052e021d021c0218040d0f11]⟩,⟨2,0x7c3f5822d12d2e0394aa,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩,⟨2,0xd15a02ef6f5f60fee438,0x1001120111000,[.raw 2 0x1f5f57f 6 0x12e02013202]⟩,⟨2,0xb2fbb7af60cf5467fc38,0x1000110121100,[.raw 2 0x1fd775f 12 0x132012e012c060131020a04]⟩,⟨2,0x6b16bde00317a18d920e,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202012f020c04]⟩,⟨2,0x6235f3e584c85daab4ac,0x1001100110002,[.raw 2 0x1f5f5ff 8 0x133020132020304]⟩,⟨2,0x1080b261bc9495336518,0x1001100111002,[.raw 2 0x1f5f57f 8 0x133020304013202]⟩,⟨2,0x36e06fd8aa6dcafc2abcc,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020132020c04]⟩,⟨2,0xa54bc81f0dbfb355de18,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04012f02]⟩,⟨2,0xfb4b96a639fc5d51cae4,0x1101210001,[.raw 2 0x3f5ddfd 14 0x1330132012f060130020c020b06]⟩,⟨2,0x4c3bed535d950ac46308,0x110011001211,[.raw 2 0x35f5f75 13 0x1320203041933012b01261907]⟩,⟨2,0x93913f9e3e97d5a7bd00,0x1010010200111,[.raw 2 0x1df7fd5 14 0x13301320130020c08012f020b04]⟩,⟨2,0x1ad83c9783404609479b2,0x1010010201110,[.raw 2 0x1df7f57 14 0x130020c0401330132012f020b08]⟩,⟨2,0x2e1077bb5fafba792ee64,0x101001010021,[.raw 2 0x377ddfd 27 0x131022330232c01277824042104170a160415121408100e0d7317]⟩,⟨2,0x826cff91c88c56bc0698,0x1010110101120,[.raw 2 0x1dd775f 27 0x2330232c01277824042104170a160415121408100e0d7317013102]⟩,⟨2,0x10a583b978b82c27a3b34,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t396.length) := [(0x4f19aee6b29a019c8f0dc,3,25),(0x40e17b438823a3cbd4c0,11,43),(0x16f0f5378080b3e4512de,12,43),(0x2f8542d3a277cec2bbde8,13,13),(0x33579baf49c5271d888,13,22),(0x12b0699f7ed4db2cba9ba,13,48),(0x2e6c5a3f88f21d282b314,14,14),(0x36977642a6009d09ac5c,15,15),(0x487449cd97c4cd293788,15,16),(0x43da9c46a8a643e56ae4,15,18),(0x6509f9a55f6fcac677a24,15,34),(0x813ac15760645a5adc034,15,44),(0xc79e018d553a02319f6c,16,44),(0x94da7c94dd8308510182,16,48),(0x51846d72a25a87ddbd66,17,45),(0x77b98abe0be215ff89a8,18,18),(0x1cc18aa497c260e9dff78,18,35),(0x319bb3bb6ac08c9c8e522,18,44),(0x3e4eef5e3912843620ba8,18,48),(0x250141d26a8703dc580aa,18,49),(0x212b8f31cb52f41e6d0e,19,49),(0xb3ab73387a264afcc4c3c,20,48),(0x14c80a1bc81ca16c89b8,21,49),(0x1dc19cc7e82512f0d00e4,22,46),(0x67d972b46274db4c94c2,22,48),(0x12961b38920491d960c4,23,31),(0x26b964424fee6bf014ea8,23,46),(0x5c18c5fb2ec1a48842a4c,24,35),(0x536a7ba9a97469ecdd124,24,45),(0x21283b54a31ee2f7a1a2a,24,51),(0x14952e1359df7c12c3692,25,46),(0x5342109dda6dc9a0384c8,25,51),(0x630160a1a007bf40c266,26,51),(0x10e7381817b62f1f2d640,27,36),(0xa866bb241a2a85355fe4,27,37),(0x32bb8ef33f0b4cec4c7e0,27,45),(0x46dc8a5e80f98f95c40ee,27,48),(0x786e0bcf97262d572fae,27,51),(0x136ce7388e2e7c89cdd7c,28,28),(0x49e2abfac52339f7ad920,28,36),(0x2d2069b2db8260f523fbe,28,46),(0x2b810c1e8c0fd78b8bf44,28,47),(0x9a42449f278be46b5816,28,48),(0x6bb4e770d251d54dca52,28,51),(0x255aade4bbb9c96d6590,29,32),(0x1d636e6fb5adea60d888a,29,45),(0xfcd86371dbe10774c5f6,29,47),(0x47f03caf050b5db639e48,29,48),(0x112e6e645d4dde9229ec2,29,50),(0x1006d977f11341b4c3fc,31,31),(0x10468a699df9382cd63508,31,36),(0x34eba5340a7e7e8aa6488,31,37),(0x12aa41473f0b8e1f8876,31,41),(0x4d9d17179723ba352526,31,48),(0x268145973af406c712c6,31,50),(0x3c0173472d7d4b510c0,32,39),(0xca5ec7520d3fb7ed0002,32,46),(0x3b2aa57aea197f23ec5aa,32,49),(0x131827492063e8388bf8e,32,51),(0x69ae1b6f7ad16a50027c,33,49),(0x97f19a1256c0e9c0ac9c,35,39),(0x184a0bc68d83906425695,37,47),(0x704ee6ad1ff806c43c,38,39),(0xaba056dec7c8407f6fa,38,47),(0x163fb6c669f412a58b5,39,39),(0xcc11698478ea5613656b,39,45),(0x2a8411c78afcf44d00c2,39,49),(0x9952632e09cea8319329,41,49),(0x6a80606fbf85647820e9,41,51),(0x22ae897eba27b28596e9,43,45),(0x69e0d4e23f5f5c25aab41,44,49),(0x91295c69d376be30ecc2f,45,49),(0x5bcadee6672134665bbb7,46,48),(0x427a15451373894b9089f,46,50),(0x1465fe9ccde04df3eff24,47,47)]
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
theorem conclusion : AffineWireTree.Solves t396 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N396

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve396 : AffineWireTree.Solves t396 goal := N396.conclusion
theorem solve395 : AffineWireTree.Solves t395 goal := N395.conclusion
theorem solve394 : AffineWireTree.Solves t394 goal := N394.conclusion
theorem solve393 : AffineWireTree.Solves t393 goal := AffineWireTree.combine t393 l393 goal solve394 solve395
theorem solve392 : AffineWireTree.Solves t392 goal := AffineWireTree.combine t392 l392 goal solve393 solve396
theorem solve391 : AffineWireTree.Solves t391 goal := N391.conclusion
theorem solve390 : AffineWireTree.Solves t390 goal := AffineWireTree.combine t390 l390 goal solve391 solve392
theorem solve389 : AffineWireTree.Solves t389 goal := N389.conclusion
theorem solve388 : AffineWireTree.Solves t388 goal := N388.conclusion
theorem solve387 : AffineWireTree.Solves t387 goal := AffineWireTree.combine t387 l387 goal solve388 solve389
theorem solve386 : AffineWireTree.Solves t386 goal := N386.conclusion
theorem solve385 : AffineWireTree.Solves t385 goal := N385.conclusion
theorem solve384 : AffineWireTree.Solves t384 goal := AffineWireTree.combine t384 l384 goal solve385 solve386
theorem solve383 : AffineWireTree.Solves t383 goal := AffineWireTree.combine t383 l383 goal solve384 solve387
theorem solve382 : AffineWireTree.Solves t382 goal := N382.conclusion
theorem solve381 : AffineWireTree.Solves t381 goal := N381.conclusion
theorem solve380 : AffineWireTree.Solves t380 goal := AffineWireTree.combine t380 l380 goal solve381 solve382
theorem solve379 : AffineWireTree.Solves t379 goal := AffineWireTree.combine t379 l379 goal solve380 solve383
theorem solve378 : AffineWireTree.Solves t378 goal := N378.conclusion
theorem solve377 : AffineWireTree.Solves t377 goal := N377.conclusion
theorem solve376 : AffineWireTree.Solves t376 goal := AffineWireTree.combine t376 l376 goal solve377 solve378
theorem solve375 : AffineWireTree.Solves t375 goal := N375.conclusion
theorem solve374 : AffineWireTree.Solves t374 goal := AffineWireTree.combine t374 l374 goal solve375 solve376
theorem solve373 : AffineWireTree.Solves t373 goal := N373.conclusion
theorem solve372 : AffineWireTree.Solves t372 goal := N372.conclusion
theorem solve371 : AffineWireTree.Solves t371 goal := AffineWireTree.combine t371 l371 goal solve372 solve373
theorem solve370 : AffineWireTree.Solves t370 goal := AffineWireTree.combine t370 l370 goal solve371 solve374
theorem solve369 : AffineWireTree.Solves t369 goal := N369.conclusion
theorem solve368 : AffineWireTree.Solves t368 goal := N368.conclusion
theorem solve367 : AffineWireTree.Solves t367 goal := AffineWireTree.combine t367 l367 goal solve368 solve369
theorem solve366 : AffineWireTree.Solves t366 goal := N366.conclusion
theorem solve365 : AffineWireTree.Solves t365 goal := N365.conclusion
theorem solve364 : AffineWireTree.Solves t364 goal := AffineWireTree.combine t364 l364 goal solve365 solve366
theorem solve363 : AffineWireTree.Solves t363 goal := N363.conclusion
theorem solve362 : AffineWireTree.Solves t362 goal := AffineWireTree.combine t362 l362 goal solve363 solve364
theorem solve361 : AffineWireTree.Solves t361 goal := AffineWireTree.combine t361 l361 goal solve362 solve367
theorem solve360 : AffineWireTree.Solves t360 goal := AffineWireTree.combine t360 l360 goal solve361 solve370
theorem solve359 : AffineWireTree.Solves t359 goal := N359.conclusion
theorem solve358 : AffineWireTree.Solves t358 goal := N358.conclusion
theorem solve357 : AffineWireTree.Solves t357 goal := AffineWireTree.combine t357 l357 goal solve358 solve359
theorem solve356 : AffineWireTree.Solves t356 goal := N356.conclusion
theorem solve355 : AffineWireTree.Solves t355 goal := N355.conclusion
theorem solve354 : AffineWireTree.Solves t354 goal := N354.conclusion
theorem solve353 : AffineWireTree.Solves t353 goal := AffineWireTree.combine t353 l353 goal solve354 solve355
theorem solve352 : AffineWireTree.Solves t352 goal := AffineWireTree.combine t352 l352 goal solve353 solve356
theorem solve351 : AffineWireTree.Solves t351 goal := N351.conclusion
theorem solve350 : AffineWireTree.Solves t350 goal := AffineWireTree.combine t350 l350 goal solve351 solve352
theorem solve349 : AffineWireTree.Solves t349 goal := N349.conclusion
theorem solve348 : AffineWireTree.Solves t348 goal := AffineWireTree.combine t348 l348 goal solve349 solve350
theorem solve347 : AffineWireTree.Solves t347 goal := AffineWireTree.combine t347 l347 goal solve348 solve357
theorem solve346 : AffineWireTree.Solves t346 goal := AffineWireTree.combine t346 l346 goal solve347 solve360
theorem solve345 : AffineWireTree.Solves t345 goal := AffineWireTree.combine t345 l345 goal solve346 solve379
theorem solve344 : AffineWireTree.Solves t344 goal := N344.conclusion
theorem solve343 : AffineWireTree.Solves t343 goal := N343.conclusion
theorem solve342 : AffineWireTree.Solves t342 goal := AffineWireTree.combine t342 l342 goal solve343 solve344
theorem solve341 : AffineWireTree.Solves t341 goal := N341.conclusion
theorem solve340 : AffineWireTree.Solves t340 goal := N340.conclusion
theorem solve339 : AffineWireTree.Solves t339 goal := N339.conclusion
theorem solve338 : AffineWireTree.Solves t338 goal := AffineWireTree.combine t338 l338 goal solve339 solve340
theorem solve337 : AffineWireTree.Solves t337 goal := AffineWireTree.combine t337 l337 goal solve338 solve341
theorem solve336 : AffineWireTree.Solves t336 goal := N336.conclusion
theorem solve335 : AffineWireTree.Solves t335 goal := N335.conclusion
theorem solve334 : AffineWireTree.Solves t334 goal := N334.conclusion
theorem solve333 : AffineWireTree.Solves t333 goal := AffineWireTree.combine t333 l333 goal solve334 solve335
theorem solve332 : AffineWireTree.Solves t332 goal := N332.conclusion
theorem solve331 : AffineWireTree.Solves t331 goal := N331.conclusion
theorem solve330 : AffineWireTree.Solves t330 goal := N330.conclusion
theorem solve329 : AffineWireTree.Solves t329 goal := N329.conclusion
theorem solve328 : AffineWireTree.Solves t328 goal := AffineWireTree.combine t328 l328 goal solve329 solve330
theorem solve327 : AffineWireTree.Solves t327 goal := AffineWireTree.combine t327 l327 goal solve328 solve331
theorem solve326 : AffineWireTree.Solves t326 goal := AffineWireTree.combine t326 l326 goal solve327 solve332
theorem solve325 : AffineWireTree.Solves t325 goal := AffineWireTree.combine t325 l325 goal solve326 solve333
theorem solve324 : AffineWireTree.Solves t324 goal := AffineWireTree.combine t324 l324 goal solve325 solve336
theorem solve323 : AffineWireTree.Solves t323 goal := N323.conclusion
theorem solve322 : AffineWireTree.Solves t322 goal := N322.conclusion
theorem solve321 : AffineWireTree.Solves t321 goal := AffineWireTree.combine t321 l321 goal solve322 solve323
theorem solve320 : AffineWireTree.Solves t320 goal := N320.conclusion
theorem solve319 : AffineWireTree.Solves t319 goal := AffineWireTree.combine t319 l319 goal solve320 solve321
theorem solve318 : AffineWireTree.Solves t318 goal := N318.conclusion
theorem solve317 : AffineWireTree.Solves t317 goal := AffineWireTree.combine t317 l317 goal solve318 solve319
theorem solve316 : AffineWireTree.Solves t316 goal := N316.conclusion
theorem solve315 : AffineWireTree.Solves t315 goal := N315.conclusion
theorem solve314 : AffineWireTree.Solves t314 goal := AffineWireTree.combine t314 l314 goal solve315 solve316
theorem solve313 : AffineWireTree.Solves t313 goal := N313.conclusion
theorem solve312 : AffineWireTree.Solves t312 goal := AffineWireTree.combine t312 l312 goal solve313 solve314
theorem solve311 : AffineWireTree.Solves t311 goal := N311.conclusion
theorem solve310 : AffineWireTree.Solves t310 goal := AffineWireTree.combine t310 l310 goal solve311 solve312
theorem solve309 : AffineWireTree.Solves t309 goal := AffineWireTree.combine t309 l309 goal solve310 solve317
theorem solve308 : AffineWireTree.Solves t308 goal := N308.conclusion
theorem solve307 : AffineWireTree.Solves t307 goal := N307.conclusion
theorem solve306 : AffineWireTree.Solves t306 goal := AffineWireTree.combine t306 l306 goal solve307 solve308
theorem solve305 : AffineWireTree.Solves t305 goal := AffineWireTree.combine t305 l305 goal solve306 solve309
theorem solve304 : AffineWireTree.Solves t304 goal := AffineWireTree.combine t304 l304 goal solve305 solve324
theorem solve303 : AffineWireTree.Solves t303 goal := AffineWireTree.combine t303 l303 goal solve304 solve337
theorem solve302 : AffineWireTree.Solves t302 goal := AffineWireTree.combine t302 l302 goal solve303 solve342
theorem solve301 : AffineWireTree.Solves t301 goal := AffineWireTree.combine t301 l301 goal solve302 solve345
theorem solve300 : AffineWireTree.Solves t300 goal := AffineWireTree.combine t300 l300 goal solve301 solve390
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
    have v2 : Valid t2 x := by
      refine push_valid 38 t1 ⟨l1, false⟩ x v1 ?_
      change 0 ≤ evalLinear l1 x
      rw [e1]
      exact hpos 4404 (by decide)
    have e2 : evalLinear l2 x = signedMass w 5048 := eval_mask w 5048 l2 (by decide +kernel)
    have v3 : Valid t3 x := by
      refine push_valid 38 t2 ⟨l2, false⟩ x v2 ?_
      change 0 ≤ evalLinear l2 x
      rw [e2]
      exact hpos 5048 (by decide)
    have e3 : evalLinear l3 x = signedMass w 7303 := eval_mask w 7303 l3 (by decide +kernel)
    have v299 : Valid t299 x := by
      refine push_valid 38 t3 ⟨negLinear l3, true⟩ x v3 ?_
      change 0 < evalLinear (negLinear l3) x
      rw [evalLinear_neg, e3]
      exact neg_pos.mpr (hneg 7303 (by decide))
    have e299 : evalLinear l299 x = signedMass w 1198 := eval_mask w 1198 l299 (by decide +kernel)
    have v300 : Valid t300 x := by
      refine push_valid 38 t299 ⟨l299, false⟩ x v299 ?_
      change 0 ≤ evalLinear l299 x
      rw [e299]
      exact hpos 1198 (by decide)
    exact solve300 x (fun j => hw.nonneg _) (weights_mass w hw) v300
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
