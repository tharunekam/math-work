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
def t397 := AffineClosure.negative t299 l299
def l397 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t583 := AffineClosure.negative t397 l397
def l583 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t584 := AffineClosure.positive t583 l583
def l584 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t585 := AffineClosure.positive t584 l584
def l585 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t586 := AffineClosure.positive t585 l585
def t587 := AffineClosure.negative t585 l585
def l587 : Linear 13 := ![1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,-1]
def t588 := AffineClosure.positive t587 l587
def t589 := AffineClosure.negative t587 l587
def l589 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t590 := AffineClosure.positive t589 l589
def l590 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,-1,1,1]
def t591 := AffineClosure.positive t590 l590
def l591 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t592 := AffineClosure.positive t591 l591
def l592 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t593 := AffineClosure.positive t592 l592
def l593 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t594 := AffineClosure.positive t593 l593
def t595 := AffineClosure.negative t593 l593
def t596 := AffineClosure.negative t592 l592
def t597 := AffineClosure.negative t591 l591
def l597 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t598 := AffineClosure.positive t597 l597
def t599 := AffineClosure.negative t597 l597
def t600 := AffineClosure.negative t590 l590
def l600 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t601 := AffineClosure.positive t600 l600
def t602 := AffineClosure.negative t600 l600
def t603 := AffineClosure.negative t589 l589
def l603 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1]
def t604 := AffineClosure.positive t603 l603
def l604 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,-1]
def t605 := AffineClosure.positive t604 l604
def t606 := AffineClosure.negative t604 l604
def t607 := AffineClosure.negative t603 l603
def t608 := AffineClosure.negative t584 l584
def l608 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t609 := AffineClosure.positive t608 l608
def l609 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t610 := AffineClosure.positive t609 l609
def t611 := AffineClosure.negative t609 l609
def l611 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t612 := AffineClosure.positive t611 l611
def t613 := AffineClosure.negative t611 l611
def t614 := AffineClosure.negative t608 l608
def t615 := AffineClosure.negative t583 l583
def l615 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t616 := AffineClosure.positive t615 l615
def l616 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t617 := AffineClosure.positive t616 l616
def t618 := AffineClosure.negative t616 l616
def t619 := AffineClosure.negative t615 l615
def l619 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t620 := AffineClosure.positive t619 l619
def l620 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,1]
def t621 := AffineClosure.positive t620 l620
def l621 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,1,-1,1]
def t622 := AffineClosure.positive t621 l621
def l622 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,1,1,-1,-1]
def t623 := AffineClosure.positive t622 l622
def l623 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,1,-1]
def t624 := AffineClosure.positive t623 l623
def l624 : Linear 13 := ![1,-1,1,1,1,-1,-1,1,-1,1,-1,-1,1]
def t625 := AffineClosure.positive t624 l624
def t626 := AffineClosure.negative t624 l624
def t627 := AffineClosure.negative t623 l623
def t628 := AffineClosure.negative t622 l622
def t629 := AffineClosure.negative t621 l621
def t630 := AffineClosure.negative t620 l620
def l630 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t631 := AffineClosure.positive t630 l630
def l631 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t632 := AffineClosure.positive t631 l631
def t633 := AffineClosure.negative t631 l631
def t634 := AffineClosure.negative t630 l630
def l634 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t635 := AffineClosure.positive t634 l634
def l635 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t636 := AffineClosure.positive t635 l635
def l636 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,-1,1,1,1,-1,1]
def t637 := AffineClosure.positive t636 l636
def t638 := AffineClosure.negative t636 l636
def l638 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,1,1,1,-1,-1,1]
def t639 := AffineClosure.positive t638 l638
def t640 := AffineClosure.negative t638 l638
def t641 := AffineClosure.negative t635 l635
def l641 : Linear 13 := ![-1,1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t642 := AffineClosure.positive t641 l641
def t643 := AffineClosure.negative t641 l641
def t644 := AffineClosure.negative t634 l634
def t645 := AffineClosure.negative t619 l619
def l645 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t646 := AffineClosure.positive t645 l645
def t647 := AffineClosure.negative t645 l645
def l647 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t648 := AffineClosure.positive t647 l647
def t649 := AffineClosure.negative t647 l647
def l649 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,1,1,-1]
def t650 := AffineClosure.positive t649 l649
def l650 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t651 := AffineClosure.positive t650 l650
def l651 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t652 := AffineClosure.positive t651 l651
def t653 := AffineClosure.negative t651 l651
def t654 := AffineClosure.negative t650 l650
def t655 := AffineClosure.negative t649 l649
end W113Vega13.C04

namespace W113Vega13.C04.N586
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t586
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t586.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x528ca,0x10210101100,[.raw 2 0x3df775f 23 0x134022330012b081d0619021702120810020d1e032813]⟩,⟨2,0x331f7,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13402072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x1a3ce,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,2045,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04012f02]⟩,⟨2,0x19263,0x110012000111,[.raw 2 0x35f7fd5 8 0x13102012f020c04]⟩,⟨2,0x18f7c,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310222020c06012f02]⟩,⟨2,39549,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013102]⟩,⟨2,8324,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013102]⟩,⟨2,63790,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201310209020306]⟩,⟨2,26022,0x111011001211,[.raw 2 0x3575f75 10 0x1310209020306012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t586.length) := [(17028,0,0),(34926,0,1),(35863,0,2),(34777,0,3),(34791,0,4),(34794,0,5),(35025,0,6),(34679,0,7),(34568,0,8),(34526,0,9),(34727,0,10),(35046,0,11),(0x119e48,0,12),(49807,0,22),(0x31fc9a,0,36),(25154,0,39),(0x31df3c,0,50),(16771,1,1),(34871,1,2),(34956,1,3),(35860,1,4),(34645,1,5),(34924,1,6),(34931,1,7),(34604,1,8),(34756,1,9),(35357,1,10),(35095,1,11),(35454,1,12),(16685,2,2),(34907,2,3),(34867,2,4),(35442,2,5),(35019,2,6),(35006,2,7),(35382,2,8),(34722,2,9),(34212,2,10),(34712,2,11),(34244,2,12),(17438,3,3),(34745,3,4),(34874,3,5),(34911,3,6),(34868,3,7),(34870,3,8),(34921,3,9),(34878,3,10),(34891,3,11),(34869,3,12),(0x10226e,3,13),(0x97147,3,16),(0x16dc56,3,18),(32437,3,19),(0xb5d6b,3,29),(0x3f872,3,31),(0xb16bd,3,33),(0x1cc06e,3,36),(0x228af8,3,37),(41796,3,39),(0x3896a7,3,46),(0x17d76b,3,48),(16682,4,4),(35478,4,5),(34687,4,6),(34463,4,7),(35362,4,8),(35282,4,9),(34080,4,10),(35516,4,11),(34088,4,12),(24313,4,45),(17236,5,5),(34656,5,6),(35052,5,7),(34142,5,8),(34841,5,9),(35658,5,10),(34607,5,11),(35547,5,12),(17226,6,6),(34941,6,7),(34661,6,8),(35558,6,9),(35464,6,10),(34789,6,11),(35236,6,12),(17432,7,7),(34852,7,8),(35028,7,9),(34776,7,10),(35096,7,11),(34810,7,12),(0x18819c,7,45),(17441,8,8),(34937,8,9),(35454,8,10),(34730,8,11),(35378,8,12),(17077,9,9),(34543,9,10),(34359,9,11),(34653,9,12),(16866,10,10),(35127,10,11),(33939,10,12),(0x32e863,10,50),(17160,11,11),(35031,11,12),(0x1ec9d,11,43),(17052,12,12),(0x3a3d7,12,29),(27642,13,43),(0x316ca,13,44),(0x32ec5,13,50),(0x607a8,13,52),(0x3dc27,14,49),(43212,16,43),(0x2624cb,18,35),(55201,18,43),(62553,18,47),(0x6a038,18,48),(0x23297,22,26),(3358,22,29),(36601,22,48),(0x9bb7f,22,49),(1759,22,50),(0x1fd14,24,45),(0x28e190,25,35),(0x541a9,25,52),(54738,26,45),(0x73a7c,28,36),(0x30251,29,36),(20524,29,43),(0x1e569,29,46),(0x11c192,29,48),(0x547d4,31,48),(0xe330a,34,47),(0x31906d,34,48),(0x205ec,35,43),(95021,35,46),(0x6c6aa1,35,48),(0x826974,35,50),(0x548b4e,35,52),(97972,36,43),(0x31aa7e,36,48),(92729,36,52),(573,39,43),(78874,39,48),(7133,39,52),(3635,43,43),(92063,43,47),(34675,43,50),(0x818a1,44,44),(0x1e2c3,44,46),(54310,44,50),(0x49b82,47,48),(0x14e8b0,47,52),(0x24304,49,49),(0xc6b4c,49,50),(0x68c7b,49,52),(0x330dba,50,52),(0xa4d3c,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(24512,![1,2,-3,0,-4,3,1,-1,2,0,-4,1,-4]),(228,![8,23,-32,0,-37,31,12,-5,25,-1,-40,11,-36]),(2525,![0,0,1,0,-3,0,-2,-1,0,4,1,3,1]),(773,![3,-1,11,0,-30,3,-22,-8,0,40,14,27,9]),(27297,![1,1,-1,0,2,1,-3,-1,1,-4,0,4,1]),(736,![9,10,-5,0,17,6,-31,-10,11,-36,4,40,9]),(493,![40,31,-26,0,4,-9,-26,10,0,12,16,-30,2]),(3463,![10,2,1,0,-3,29,4,9,-40,-5,2,4,2])]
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
theorem conclusion : AffineWireTree.Solves t586 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N586

namespace W113Vega13.C04.N588
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t588
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t588.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x308eb,0x1102111000,[.raw 2 0x3f5f57f 10 0x12f0201340133013106]⟩,⟨2,66600,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1340133012f06013102]⟩,⟨2,20520,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013102]⟩,⟨2,0x223f9,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13401330131022208012f02]⟩,⟨2,43630,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1340133013106012f02]⟩,⟨2,0x3be8a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,51364,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x3330b,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,23652,0x210110001110,[.raw 2 0x3dd7f57 8 0x132020130022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t588.length) := [(11087,0,0),(19827,0,1),(18767,0,2),(19221,0,3),(19526,0,4),(18908,0,5),(19414,0,6),(20461,0,7),(18877,0,8),(19940,0,9),(21246,0,10),(20783,0,11),(19503,0,12),(0x1e4d6,0,50),(10047,1,1),(20512,1,2),(18712,1,3),(19387,1,4),(18776,1,5),(19765,1,6),(19604,1,7),(18767,1,8),(19785,1,9),(19741,1,10),(19880,1,11),(20246,1,12),(10239,2,2),(19158,2,3),(19575,2,4),(19225,2,5),(19795,2,6),(19382,2,7),(19210,2,8),(19131,2,9),(18520,2,10),(19316,2,11),(20516,2,12),(10391,3,3),(19939,3,4),(20632,3,5),(18865,3,6),(19598,3,7),(20655,3,8),(20245,3,9),(19708,3,10),(19152,3,11),(19166,3,12),(0x9a7c4,3,13),(0x50a90,3,29),(0x12218c,3,34),(0x9f3ac4,3,36),(16956,3,43),(0x3aba62,3,44),(0x4a4059,3,46),(0xc51f9,3,52),(9854,4,4),(19887,4,5),(19314,4,6),(19628,4,7),(19899,4,8),(19919,4,9),(19717,4,10),(19483,4,11),(19523,4,12),(10334,5,5),(19420,5,6),(19445,5,7),(20683,5,8),(19873,5,9),(19519,5,10),(19146,5,11),(18962,5,12),(10709,6,6),(19330,6,7),(19399,6,8),(18788,6,9),(19828,6,10),(20051,6,11),(18917,6,12),(9979,7,7),(19420,7,8),(19910,7,9),(20164,7,10),(19977,7,11),(19778,7,12),(0x2e9eb,7,22),(10358,8,8),(19899,8,9),(19512,8,10),(19125,8,11),(18958,8,12),(9885,9,9),(19415,9,10),(19485,9,11),(19960,9,12),(10238,10,10),(20367,10,11),(19238,10,12),(0x49b93,10,24),(0xa0be3,10,49),(0x131beb,10,51),(10149,11,11),(19524,11,12),(59603,11,43),(10413,12,12),(34999,12,43),(0xc0bed,12,50),(0x378f85,12,53),(0x54a27,13,36),(0x4820f,13,44),(0x7ef25,13,46),(0xa0614,13,51),(14976,14,43),(0x29a83,14,49),(0x31a73,16,53),(0x1aa68d,18,35),(56843,18,47),(25337,22,22),(0x73718,22,35),(6407,22,49),(97480,22,50),(0x3613e,22,51),(0xbdbf7,24,35),(0x558cb,24,36),(0x19511,24,45),(19666,24,51),(57502,25,52),(0x32f41,26,35),(0xa8bf3,28,50),(0xeaf5c,29,35),(57368,29,49),(0x78ce2,29,50),(0x6e6f0,29,53),(0xd5be7,34,35),(0x1251e5,34,49),(32590,34,50),(0x138c41,34,53),(0x18a3d,35,43),(0xb651f,35,44),(0x24e2ec,35,46),(0x9042c,35,47),(0x27a5b8,35,50),(0x165f46,35,52),(0x2605d7,36,50),(0x7b5b7,36,52),(0x289ae1,36,53),(24638,37,53),(152,38,43),(2884,43,44),(57989,43,46),(33510,43,49),(73890,43,50),(6941,43,51),(0x456da,44,44),(0x36b32,44,47),(0x1c52a,45,45),(0xa409b,45,46),(0x4a829,45,53),(87924,46,53),(0xb8451,47,47),(0x433dd,47,48),(0x107977,47,51),(0x131c10,47,53),(0x75830,48,50),(0x1b97f5,50,51),(0x8c55e,51,53),(0x1091f2,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(64773,![1,1,0,-1,-4,1,0,-1,1,2,-2,1,-1]),(275,![11,38,-34,16,12,6,1,9,6,-40,-34,-2,9]),(85772,![0,0,0,2,2,-1,-1,-3,-1,0,-1,4,0]),(697,![40,-21,-40,23,7,16,-11,13,16,10,32,12,-26]),(791,![9,6,4,8,4,-5,-40,9,-5,18,-4,-6,26]),(2570,![40,21,1,-30,-8,-31,12,11,-31,-6,20,25,9])]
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
theorem conclusion : AffineWireTree.Solves t588 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N588

namespace W113Vega13.C04.N594
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t594
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t594.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1cee7,0x1112010000111,[.raw 2 0x15f7fd5 8 0x138020b04012f02]⟩,⟨2,93782,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c0219393238323719357d31322f012b012632230a1d141c141b01af19]⟩,⟨2,0x538e6,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02013a020b04]⟩,⟨2,87700,0x1010010201110,[.raw 2 0x1df7f57 18 0x13a0132012c02230801310130012f022208]⟩,⟨2,0x1a6b4,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x2990c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04012f02]⟩,⟨2,28274,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020131020c04]⟩,⟨2,17493,0x1101211000,[.raw 2 0x3f5dd7f 10 0x12f0201310222020c06]⟩,⟨2,33539,0x110210001111,[.raw 2 0x35f7f55 17 0x132020004013a0134022f022d0125030b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t594.length) := [(3301,0,0),(8077,0,1),(7249,0,2),(7282,0,3),(7292,0,4),(7009,0,5),(7259,0,6),(7257,0,7),(6995,0,8),(7840,0,9),(6684,0,10),(7431,0,11),(7412,0,12),(0x181d42,0,31),(0x587bf8,0,36),(0x1faa06,0,50),(0x2c776f,0,53),(0x26291b,0,58),(2552,1,1),(7184,1,2),(7617,1,3),(7925,1,4),(8250,1,5),(7328,1,6),(7722,1,7),(8244,1,8),(6659,1,9),(7827,1,10),(8312,1,11),(6891,1,12),(2826,2,2),(7670,2,3),(7745,2,4),(8690,2,5),(7844,2,6),(6822,2,7),(8708,2,8),(6591,2,9),(7113,2,10),(7250,2,11),(6401,2,12),(3614,3,3),(7152,3,4),(6970,3,5),(7243,3,6),(7393,3,7),(6984,3,8),(7570,3,9),(7312,3,10),(0x2ca959,3,11),(7550,3,12),(59589,3,13),(26784,3,38),(0x15e7cd,3,45),(0x469752,3,46),(0x8b5f8,3,47),(0x24633f,3,48),(0x187129,3,52),(0xc725c,3,53),(3730,4,4),(6535,4,5),(7027,4,6),(7613,4,7),(6542,4,8),(7477,4,9),(7548,4,10),(7149,4,11),(8002,4,12),(0xb5f61,4,36),(3031,5,5),(7043,5,6),(7516,5,7),(6076,5,8),(8308,5,9),(7075,5,10),(7023,5,11),(8071,5,12),(3629,6,6),(7386,6,7),(7015,6,8),(7701,6,9),(7202,6,10),(7405,6,11),(7463,6,12),(3593,7,7),(7509,7,8),(7018,7,9),(7377,7,10),(7150,7,11),(7211,7,12),(527,7,43),(3038,8,8),(8314,8,9),(7060,8,10),(7010,8,11),(8052,8,12),(3316,9,9),(7708,9,10),(7227,9,11),(6699,9,12),(3406,10,10),(7581,10,11),(7464,10,12),(0x280935,10,35),(0x30f607,10,50),(3328,11,11),(7555,11,12),(0x1df9b8,11,35),(0x4cf26,11,43),(0x53576,11,49),(0x33094,11,55),(3458,12,12),(40852,25,45),(0x6fdcf,26,34),(0x41ac7,26,58),(0xfd3e6,28,34),(4875,28,43),(3924,29,34),(31622,29,36),(10723,31,43),(3542,32,43),(0x8098f,33,36),(0x4a595,33,55),(0x70df9,34,34),(66521,34,43),(0x32e1c8,34,49),(24518,34,50),(0x6f39b,34,55),(0x2c03b,34,56),(0x315caf,34,57),(0x1b8eae,35,35),(0x17cf26,35,44),(0x2ddeed,35,48),(0x1ad15e,35,49),(0x170d27,35,51),(0x14c33e,35,52),(0x386ffd,35,54),(0x79c91,35,55),(16076,36,43),(0x38dd1d,36,45),(0x1263a3,36,49),(0x246c07,36,56),(0x38497a,36,57),(84010,43,47),(63083,43,49),(5303,43,50),(0x23679,43,51),(54980,44,46),(0x26e31,44,50),(0x555f8,44,53),(0x35083,44,55),(0x1dc703,45,55),(0xbaa7f,45,58),(0xaef81,46,51),(0x20f2c,47,47),(0x32196,47,51),(58007,48,50),(0x556e2,49,49),(0x2e941f,49,53),(0x54e41,49,55),(0x8cbde,49,58),(0x10a66a,50,51),(0xd1091,50,54),(0x49f0d,51,57),(0x68152,52,55),(0x703c1,55,55),(0xecdbd,56,58),(0x24d901,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(797,![1,-8,16,0,-40,13,14,-16,13,18,-14,-8,-20]),(2694,![17,-40,29,-1,-2,-5,-7,14,-5,2,13,17,6]),(290,![38,15,7,-3,-14,0,7,-7,0,-27,40,-40,4]),(2859,![12,-35,-37,11,20,40,10,-6,40,-27,8,11,-24])]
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
theorem conclusion : AffineWireTree.Solves t594 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N594

namespace W113Vega13.C04.N595
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t595
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t595.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2d081,0x100100111200,[.raw 2 0x37df57f 8 0x13a020138020604]⟩,⟨2,89094,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310222020c06012f02]⟩,⟨2,0x19824,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c0219393238323719357d31322f012b012632230a1d141c141b01af19]⟩,⟨2,64439,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1350131012d022208012802]⟩,⟨2,60382,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,99428,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12d020135020004]⟩,⟨2,28877,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1380224020b06012f02]⟩,⟨2,27838,0x110012000111,[.raw 2 0x35f7fd5 8 0x13102012f020c04]⟩,⟨2,53050,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04012f02]⟩,⟨2,91708,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,65845,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020131020c04]⟩,⟨2,42136,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013102]⟩,⟨2,43465,0x110210001110,[.raw 2 0x35f7f57 14 0x1320201380130012f022402230a]⟩,⟨2,44806,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1380224022306012f020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t595.length) := [(1189,0,0),(3691,0,1),(4069,0,2),(3653,0,3),(2750,0,4),(2344,0,5),(2900,0,6),(3762,0,7),(2534,0,8),(4749,0,9),(3995,0,10),(3406,0,11),(3457,0,12),(0x3a7bb,0,48),(0x1fe105,0,53),(1340,1,1),(3114,1,2),(3372,1,3),(3959,1,4),(2924,1,5),(2991,1,6),(3459,1,7),(2826,1,8),(3754,1,9),(3538,1,10),(3373,1,11),(3350,1,12),(1417,2,2),(3124,2,3),(3897,2,4),(3302,2,5),(3413,2,6),(3465,2,7),(3172,2,8),(3110,2,9),(3046,2,10),(2721,2,11),(3434,2,12),(0x4f145,3,3),(3047,3,4),(3219,3,5),(3494,3,6),(3561,3,7),(3410,3,8),(3414,3,9),(3586,3,10),(3539,3,11),(3390,3,12),(0x49c18,3,13),(0x250751,3,34),(0x1027cd,3,44),(0x22a8c3,3,46),(1606,4,4),(3912,4,5),(3372,4,6),(2760,4,7),(3681,4,8),(2486,4,9),(2565,4,10),(2814,4,11),(3091,4,12),(0x1719e1,4,36),(2457,5,5),(3486,5,6),(2281,5,7),(4326,5,8),(1896,5,9),(2160,5,10),(3030,5,11),(3128,5,12),(1583,6,6),(3136,6,7),(3428,6,8),(3445,6,9),(3473,6,10),(3802,6,11),(3195,6,12),(1976,7,7),(2753,7,8),(4343,7,9),(4405,7,10),(4124,7,11),(3405,7,12),(0x158ed4,7,36),(1985,8,8),(2714,8,9),(2722,8,10),(3200,8,11),(3302,8,12),(2148,9,9),(4620,9,10),(4221,9,11),(3532,9,12),(2215,10,10),(3661,10,11),(3744,10,12),(0x1a5806,10,34),(0x2b7a1d,10,50),(0x74fc1,10,55),(0x4caa5,10,58),(1418,11,11),(3823,11,12),(1577,12,12),(0xb4818,13,34),(0x24755,13,50),(12414,14,43),(0x1ac96,15,35),(6282,16,35),(0x548e3,20,35),(35048,22,35),(9590,25,45),(0x1ed64,25,51),(0x4fb74,26,35),(1512,28,43),(0x36bb9,28,49),(0x57792,29,35),(1416,29,43),(0x305e6,29,49),(59023,29,55),(0x2386b,29,58),(0x2a4488,34,36),(0x320f64,34,44),(0x1532ff,34,49),(0x2563c,34,54),(0xa6572,35,44),(0x8c7d3,35,46),(0x7197e,35,50),(0xcc6b3,35,54),(0x9327b,35,55),(0x236974,35,56),(0x2feca5,36,45),(0x17b24f,36,49),(0x197814,36,50),(0x2bfee1,36,54),(0x32dd8d,36,56),(0x3c5a4,36,57),(0x18b948,36,58),(20344,37,43),(1235,39,43),(88932,40,51),(24969,43,47),(31212,43,49),(36801,43,53),(46690,43,55),(33744,43,58),(0x430cf,44,46),(0xca02d,44,50),(0xc9652,45,47),(0x3bf9b,47,47),(0x20e426,47,51),(0x4609a,49,49),(0x21370,49,50),(0x15183a,49,51),(0x10d298,49,53),(0x5dc04,50,50),(0x3351b,50,54),(63609,50,56),(0x1b33bd,51,56),(0x574f2,53,56),(73037,53,58),(0xf7c5a,55,56),(0xf998d,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(70362,![0,1,-2,0,4,0,-2,2,0,-2,1,0,0]),(2390,![4,-2,-3,-9,-12,17,-14,7,19,15,19,-16,-40]),(1241,![2,7,-23,0,-8,5,22,19,4,9,-11,-40,18]),(2515,![40,21,-2,-13,-7,-2,8,0,5,-27,-2,5,-5]),(292,![23,7,-2,5,-18,-40,-2,28,-23,38,33,14,7])]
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
theorem conclusion : AffineWireTree.Solves t595 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N595

namespace W113Vega13.C04.N596
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t596
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t596.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xfecc366f26560b2ee474e,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1340133013106012f02]⟩,⟨2,0x74c0ea9ac24216a509be2a,0x2000100111100,[.raw 2 0x3fdf55f 19 0x12c0201390138013501310130012e0223020f]⟩,⟨2,0xbceca1cc133957e684b20,0x1000200110100,[.raw 2 0x1fff5df 29 0x12d020a3905370a350f320531052e0f28021c021b02170216020d1919]⟩,⟨2,0xefd887281c5707d8263a0,0x1000100111200,[.raw 2 0x1fdf57f 32 0x12c027d387d371935193201fa3101962f032b03266423321c1e1b140d02de19]⟩,⟨2,0x107e43a7b482ba15b24816,0x2111011000011,[.raw 2 0x3575ff5 19 0x1390138013501310130012e0223020f012c02]⟩,⟨2,0x7cbb52d6d1f732b95ff08,0x110012000111,[.raw 2 0x35f7fd5 27 0x1310205390f350530192f0a2d0f2c0217021602150212020d2317]⟩,⟨2,0x1082dae58227e79650f724,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13802012f020b04]⟩,⟨2,0x21ff05c105c3b72a359c5e,0x1001010110120,[.raw 2 0x1f775df 25 0xd2b0129072602ac220a1a3c193c183c0d02c5110139020304]⟩,⟨2,0xa4e262f3841aaa2aeefda,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x3b102e22068a73d234010c,0x110201000110,[.raw 2 0x35fdfd7 13 0x1939012b01261907012e020004]⟩,⟨2,0x16690570250628f913e2dc,0x1110010200110,[.raw 2 0x15f7fd7 35 0x5f392d385f375f35323301eb322d3102982d01292d2505bc2310102e0d02f21b012802]⟩,⟨2,0x8e52ea7fcd76f8d0abeb4,0x110012001111,[.raw 2 0x35f7f55 25 0x13102030401390138013501310130022f012e022d02230213]⟩,⟨2,0x3323bffe6bc3f5b70106be,0x110201000011,[.raw 2 0x35fdff5 24 0x13902012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xd1eef2c85e8e3c30dd22e,0x1011010000211,[.raw 2 0x1d77ff5 12 0x138020131012f012c020b08]⟩,⟨2,0x18a573f645d0b71741df4,0x1011010001211,[.raw 2 0x1d77f75 12 0x136020131012f012d020b08]⟩,⟨2,0x1f2296e4652cd69f238552,0x1102111000,[.raw 2 0x3f5f57f 10 0x12f0201340133013106]⟩,⟨2,0x1832ec3664f9e1a4ea9320,0x101201010011,[.raw 2 0x377ddf5 12 0x1390137012f020408013302]⟩,⟨2,0x5dafe65a5405ea2dc528a,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1380224022306012f020b04]⟩,⟨2,0x55951f9f501b389a0d94,0x110210001110,[.raw 2 0x35f7f57 23 0x1320205390a30052f0a2d021c02190217021602151413]⟩,⟨2,0x5a5bfbec8ef8e4473381a,0x10110101120,[.raw 2 0x3dd775f 14 0x1380132012f022402230a013402]⟩,⟨2,0x3487b8bf2be495bc2b9d6,0x10112101100,[.raw 2 0x3dd775f 10 0x1330131012f06013402]⟩,⟨2,0x14289df8ca5aee443d261c,0x1101001010021,[.raw 2 0x177ddfd 14 0x1340201380132012f022402230a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t596.length) := [(0x9ae54ec2862c2f3f6bd8c,3,38),(0x7722cf813ec97b572a340,3,39),(0x407db1fe095b6975fa7d20,13,13),(0xf9c0c7a3e0416d6275b3b4,13,35),(0x30e95739c059af0680e6b4,13,53),(0x1474fd6d61c26d5ca1ad54,15,15),(0x2d62b23a2d7232b4105e16,15,44),(0x479e25663e0ea11647880,16,32),(0x1ba03350a2e34bc7307af4,16,49),(0x5b5ca19c72b8bd472a8278,17,35),(0xdb5fb394ddc327eeef614,18,18),(0x35234f64eb23afb54de506,18,44),(0x8f8629f8a98a525804f12,18,52),(0x8cc61e6e30156508ec60c,20,47),(0x50c20ed82e36e8f4f4f56,20,56),(0x137a9f3f2d889bbb6e15f8,21,56),(0xb533b76e4dfb68c213b38,22,22),(0xc789d1cd13dbd31d433f48,22,49),(0x1c4701261089f20bfcdc04,22,50),(0x1aaaca46b5e66185800d82,22,56),(0x11c27ee98a8ee6ecdfe322,23,45),(0x1b9ba72d4c4f4c13a5f3f8,23,57),(0x2ba0491e7ffe5b2e76328a,24,45),(0x5d7c913c05cacc7e999c98,24,47),(0xea42185117427266e53094,24,51),(0x32206786d553528f4863e0,25,28),(0x2cc6250124c3ca7f18ef98,26,53),(0xb5eaecfc538a600ad0598,27,56),(0xef783c261cedf147dea7c,27,57),(0xc7ca60674e2f886ebdee70,28,34),(0x2dbf20ac536ea8399720e0,28,35),(0x4ea187cf09249776df5bd8,29,47),(0x3be4880cd0a0cc36cf9166,31,57),(0x7669f489aa8712d1dc8a4c,32,46),(0x56fa128ec4f9366ed90530,32,50),(0x1d97ae360b75e5c4b23404,32,55),(0x1545c7f6dbedcd671837de0,33,35),(0x8684302265fdd596822bd4,33,50),(0x127274e37b33b1fde3f86a,33,53),(0x12cee4cbe179c931069abf8,33,57),(0xf4a406e577acb4af577a,34,42),(0x14400af3d92303fd61e4b2,34,43),(0x5b090ec43dd955e99e034,35,38),(0x2082399fa72e507407b554,35,39),(0x1fce0390cd1950a1562cdc,35,41),(0x89b70df6278135de5b9ec,35,42),(0x18bd0416e9e4e2e0622080,35,43),(0x76ccab8d855a205e97219,38,50),(0x10881cb3432cf9fe58db3,38,54),(0x13ab4845a6b978cb4b01b3,38,57),(0x2bc9716ae16fbf1c2ad2,39,43),(0x723ac77fb4d7e09658f8b,39,47),(0x9879d77a8534f6c3391a9,39,49),(0x8f5087eddcf1c0ec4224f,41,45),(0x21f17ac2c9cb34d9edb53,41,49),(0xfb8dd324ff3fe1e8a15c,41,56),(0x30ff8fffed1c4af91d9d9,41,57),(0x1783bf7e4fc140550e338,42,45),(0x5c64f213abfd565a38ac2,42,49),(0xa4d5b5cf3b35185dff668,42,50),(0x1e85f96823e22c3cb32752,43,45),(0x6f4144ff0e47ad20b5b3f,43,47),(0x3b91ca0639f6ad4f24cc8,43,50),(0x2be821d307e78cd275cb8,43,51),(0x1d7a1cd6be55fae382bfef,43,53),(0x1528e3681c5cf0a08ddc11,43,55),(0x1f52a23975475e501322c0,43,57),(0x3af99c855be590615e70de,45,45),(0x9845940e2bcdd4a6861871,47,47),(0x658392fd146a27d0c13654,52,52)]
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
theorem conclusion : AffineWireTree.Solves t596 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N596

namespace W113Vega13.C04.N598
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t598
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t598.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x42906,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,37905,0x1112010000111,[.raw 2 0x15f7fd5 8 0x137020a04012f02]⟩,⟨2,76338,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13401330131022208012f02]⟩,⟨2,0x2a3fc,0x1102111000,[.raw 2 0x3f5f57f 10 0x12f0201340133013106]⟩,⟨2,0x21adc,0x1010210101100,[.raw 2 0x1df775f 30 0x1330264385f37042b021f501d021b021a0218261702130212020d01cd19]⟩,⟨2,52255,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,37216,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1350131012d022208012802]⟩,⟨2,0x1d4b7,0x100101211000,[.raw 2 0x37ddd7f 17 0x13802052d0a22021b04160215020d0f0d]⟩,⟨2,11185,0x200101111000,[.raw 2 0x3fdd57f 8 0x138020137020a04]⟩,⟨2,77104,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12d020135020004]⟩,⟨2,4360,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52d0a22021b04160215020d0f0d013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t598.length) := [(10696,0,0),(22322,0,1),(21393,0,2),(19928,0,3),(21017,0,4),(19983,0,5),(21691,0,6),(20276,0,7),(21333,0,8),(21038,0,9),(20345,0,10),(20921,0,11),(20353,0,12),(15698,0,25),(31221,0,29),(0x3b02c5,0,34),(0xcd9b7,0,50),(10691,1,1),(20576,1,2),(20001,1,3),(21819,1,4),(20055,1,5),(21616,1,6),(20327,1,7),(21177,1,8),(21088,1,9),(20497,1,10),(21013,1,11),(20348,1,12),(10466,2,2),(21297,2,3),(21532,2,4),(21251,2,5),(20528,2,6),(21145,2,7),(20602,2,8),(20855,2,9),(21157,2,10),(20881,2,11),(21085,2,12),(11177,3,3),(20499,3,4),(22308,3,5),(20107,3,6),(21888,3,7),(20663,3,8),(20908,3,9),(21718,3,10),(21038,3,11),(21800,3,12),(0x4e5f22,3,34),(0x15d491,3,44),(0xdba6e,3,46),(0x36c18,3,54),(0x985cf,3,56),(10342,4,4),(20592,4,5),(21299,4,6),(20647,4,7),(21159,4,8),(21035,4,9),(20660,4,10),(20924,4,11),(20656,4,12),(11107,5,5),(20133,5,6),(21866,5,7),(20635,5,8),(20882,5,9),(21717,5,10),(21042,5,11),(21810,5,12),(10972,6,6),(20486,6,7),(21552,6,8),(21235,6,9),(20599,6,10),(21189,6,11),(20577,6,12),(10796,7,7),(20856,7,8),(20982,7,9),(21494,7,10),(21034,7,11),(21552,7,12),(10651,8,8),(21206,8,9),(20875,8,10),(21198,8,11),(20919,8,12),(10548,9,9),(21007,9,10),(21099,9,11),(21025,9,12),(10684,10,10),(21066,10,11),(21441,10,12),(10549,11,11),(21023,11,12),(10746,12,12),(0x71a26,13,36),(0x37ef8,13,44),(0x71f15,13,54),(0x298ef,13,56),(12987,14,43),(0x34b83,18,56),(0x1b56c,18,57),(59249,22,35),(0x8f42d,22,57),(0x33aa7,25,35),(0x31331,25,44),(0x2db2c,25,45),(56264,25,54),(0x7b6a2,28,34),(17798,28,43),(0x18cbc,28,50),(0x215f1,29,31),(0x11e5c8,29,34),(4629,29,43),(0x422d9,29,51),(0x1ace4,29,56),(0x29c22,29,57),(0x2e9e2,31,49),(8879,33,34),(19169,33,55),(0x805ae,33,56),(6884,34,35),(82418,34,43),(0x4ea9a,34,44),(84019,34,55),(0x174a5a,34,57),(0x362eb5,35,36),(26536,35,43),(0x34221b,35,46),(0x75ed6,35,53),(0x2bb913,35,55),(0x7d844,36,44),(0xc1ad9,36,45),(0x27567b,36,54),(0x66ff3,36,55),(0x477ce1,36,57),(772,39,43),(379,43,43),(26185,43,45),(24283,43,53),(8633,43,55),(0xba176,44,44),(0x9abb7,44,55),(0xe66c2,45,50),(0x1c530,45,55),(0x11364f,45,57),(0x22ac0,47,47),(0x1f82f1,47,57),(0x372ed,48,57),(0x7b497,49,50),(0xe595d,49,51),(0x3855b,49,55),(0xa082a,50,50),(0x565db,50,55),(0xd15c7,51,57),(0x54a61,52,56),(0x1ab34,53,56),(0x12ebd6,53,57),(0xe20b8,54,54),(0x31447,54,55),(0x22c60,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1610,![1,-14,12,-6,-40,12,13,-3,14,17,-9,-2,-13]),(518,![0,2,-2,7,-5,-3,19,16,-13,-4,-40,-2,31]),(554,![5,19,-23,11,2,20,-2,5,9,9,-5,-40,-8]),(35483,![0,4,2,2,-2,0,-1,-3,-1,-1,-1,1,0]),(1399,![32,27,-14,-40,13,-38,33,-24,16,7,-20,3,-21])]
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
theorem conclusion : AffineWireTree.Solves t598 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N598

namespace W113Vega13.C04.N599
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t599
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t599.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x20eda3c380804fc95b397c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,0x71b874e558ebff96dcfdc0,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201390131012e06]⟩,⟨2,0x6acdd6fcc13aabb18c6c74,0x110201000110,[.raw 2 0x35fdfd7 16 0x13901320131012f012d0a012e020004]⟩,⟨2,0x1f05a57156b188957715bc,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x6a64cb505af3c653d5540,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1340133013106012f02]⟩,⟨2,0x8508e13a73ac2bfe05d2c,0x1110010200111,[.raw 2 0x15f7fd5 29 0xa3905370f31052d0a240a231422021902160210040f0a001919012f02]⟩,⟨2,0xf1da59e0390952deee578,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x1a9a5c7274e17af9b169dc,0x1112010000111,[.raw 2 0x15f7fd5 8 0x137020a04012f02]⟩,⟨2,0x185ee2b8ffa1010795ec6c,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1350131012d022208012802]⟩,⟨2,0x2a051b185ec21c7b0318d8,0x101201010011,[.raw 2 0x377ddf5 30 0x64385f37042b021f501d021b021a0218261702130212020d01cd19013302]⟩,⟨2,0x54fac5652d6e8d5233c84,0x110201000111,[.raw 2 0x35fdfd5 14 0x13901320131012d01280a012e02]⟩,⟨2,0x1b760ec1198c782e7d1d8,0x1001210111000,[.raw 2 0x1f7757f 14 0x12e02013901320131012d01280a]⟩,⟨2,0x1649eca81a79e5eadfeb1c,0x1102111000,[.raw 2 0x3f5f57f 10 0x12f0201340133013106]⟩,⟨2,0xe4117fc7762476feb7aa0,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52d0a22021b04160215020d0f0d013802]⟩,⟨2,0x37dd4d31278ab5f08df2c,0x1011012000111,[.raw 2 0x1d77fd5 16 0x13901360231012f012e012d0c013802]⟩,⟨2,0xef8be4810e8fc39daec,0x110210001110,[.raw 2 0x35f7f57 19 0x132020a390f2d0528021c021b02190417140f]⟩,⟨2,0x4fe72ab5c11de808e5150,0x110110001120,[.raw 2 0x35d7f5f 28 0x132026939692c042b02210220021d281c581904160213021101dc17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t599.length) := [(0xffa47e8e87e1b7089c58f8,0,18),(0x4ff710e9abf5ff51bdbe18,0,28),(0x21744ae0dc340f5bd3b698,13,13),(0x19c9094ac1bca9f92dd2958,13,35),(0x826a3344287424db339d24,13,54),(0xd8a8b53834048b68e50c04,13,56),(0xaac669f141151f92735ea4,13,57),(0x93d43e9e517f2be7cdf748,14,56),(0x45fed7d8d9c70fd524b370,15,34),(0xe47489561c77b4eed424,16,43),(0xf2f3f79ae8897b33b078,16,49),(0xd7f1c8da8f4496b3c793f0,18,35),(0xf2867c699d7c30aeab0718,18,56),(0x22a5a28aeb1169e4898920,19,35),(0x12b0b9efe0e45959dd33dc,21,50),(0x991923a18a0b0eb139d498,22,49),(0x2c1a9ee26e8954dec43a68,22,50),(0x1d7393f6dfa0349d3f8eb0,23,54),(0x122a865ef07a92e40b2580,24,34),(0x86039b82e70d909f416c58,24,36),(0x209f382fa82899b1202838,24,45),(0x196ca6f6ef08e22d0f6a88,24,51),(0x12665879a9ddbce65c5510,25,32),(0x5f44a68c6c2e8fd90a2d2,25,43),(0x10f2139baac9f08f9715e8,25,49),(0x65d00c6880d87028f48124,25,56),(0x63a4933da9813f618647d8,26,34),(0x7344f3d5c130d79a05cec8,26,54),(0x39ca4a3f6ea04aa1ded054,26,57),(0xca70ff9051aac6db1232d8,27,34),(0x6cc64eefe22942f864fc90,28,34),(0x2b44e932d3e5deccf1df74,28,55),(0x504f8686d0941acfdd33fc,28,57),(0x51f9a77ad1eaf746360e8,29,29),(0x24bf2b3dc52ba37b4149c8,29,40),(0x50acc30f9ad38a70ce573c,29,49),(0xabc8095751ac25fe2fa48,31,54),(0x1d4095e751a9acdbdad52a8,32,34),(0x1f661da6cb7024a2a7bef48,32,36),(0x144a4027fcfa7e25fe31488,32,50),(0x6589ca51aa1143ae319364,32,57),(0x7e5aca293f0f13d5368810,33,50),(0x1ed17b86d1ac2402fa4204,33,55),(0x10b60034933f49aa713b14,33,57),(0x68bd92a0ec2c569fa5a38,34,38),(0x1dd151acd131143a7bf92e,34,43),(0x97dde6e50e6b30815070f4,34,55),(0x15f7b5cb57b7b08cfa91fc,35,39),(0xae0d870ec2cc35e40d8d6,38,54),(0x3421ff97024a45f9305f,39,43),(0x3f276fdf79d19a382c8c,39,54),(0x128838de6555d9b865cee,39,56),(0x115fcd3dd781826d955b86,41,49),(0x312e982f2fc08e1237822,41,54),(0x7ac49e681790c9c23a02,42,43),(0xb3d1e36d927b83c550054,42,54),(0xa67d00986e4c6ce366e5,43,43),(0x698d05e6c63e791d0c039,43,49),(0x160c2cd02022ce8267289a,43,50),(0x24808d9b29f11bbd912fa,43,51),(0xbbb9ac9452481125594c0,43,55),(0x2223181cbdeca935e3cd46,43,56),(0x3a74428780275a4fb20141,43,57),(0x2d2e457f09c0a22c1add4a,44,55),(0xbb254a84d36050d33086,45,45),(0xbbe3d8adf5b2360f2ae3a6,45,46),(0x1f71917e81ce2420714c53a,47,47),(0x13591d31a119acb052ebb2,47,51),(0xe0003fd69dc50aea251972,49,53),(0x1b48e1c8da28b58fe0484e,52,56),(0x5032c005b3865c5520dbca,53,53),(0x4e4ee3b563be9ae35ecc8,53,56),(0x794dbd42d8a7c1bcee66d0,55,55),(0xb793f3618145d2990d5b6e,55,57),(0x440c5cf66904651ce45c40,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t599 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N599

namespace W113Vega13.C04.N601
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t601
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t601.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1e4c80013fb83aca170,0x1000210101100,[.raw 2 0x1ff775f 24 0x138020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x89d0bbf0b86a4e4164,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12d020135020004]⟩,⟨2,0x374bef74cd12eef02c,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13401330131022208012f02]⟩,⟨2,0x5cabe81b1c603f80a8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,0x5cf2afd0e2308dc1a0,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1350131012d022208012802]⟩,⟨2,0x3ecd37a790523822c8,0x1101010200111,[.raw 2 0x1777fd5 14 0x13801340131022202090a013702]⟩,⟨2,0x5dc063135c9c81a50,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x7f79f09f5db9186104,0x110012000111,[.raw 2 0x35f7fd5 28 0x13102323732364b351930642f642d012b01270a190a171e1201c817]⟩,⟨2,0x1a6d1e3880b9d11fd8,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1340133013106012f02]⟩,⟨2,0x61fa9100c3915ed9fc,0x1011010001211,[.raw 2 0x1d77f75 12 0x136020131012f012d020b08]⟩,⟨2,0x78d5a715467d8e01b0,0x1102111000,[.raw 2 0x3f5f57f 10 0x12f0201340133013106]⟩,⟨2,0x1a7f4650388a769330,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013802]⟩,⟨2,0x5d5d7991523529a070,0x2111001010011,[.raw 2 0x357ddf5 8 0x134020a04013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t601.length) := [(0x189f869fa6c6438ef88,0,25),(0x12f6ab26bcfabfa7d8,0,26),(0x7d6c3540939ee4d1e4,0,41),(0x10e920a30557dbf5c8,3,18),(0x1916aa35a3c28e5d260,3,33),(0x1c4506e24b4ebf4eb6c,3,53),(0xe35b2d62ad62fa080,11,16),(0x23f39f374386d4d3540,11,18),(0x6587c8d98175efa32c,11,43),(0x5731528bfac3e5b30c8,13,35),(0x1c7bdc906d9b3d93af8,13,49),(0x1c076a5b840ea7b374,14,49),(0x2c810b74830ad9d0310,15,35),(0x8e669fdc9fbd579094,15,49),(0x21e458a73e6e28325c,15,50),(0x1eb7df6d941b204192c,15,56),(0x89229c3914fe4c58a8,16,49),(0x6f9ff394e6ac259844,16,50),(0x940748122871800c98,17,35),(0x5033a06214a7bee708,19,35),(0xa51f090dc236a27eb0,20,49),(0x1374af65a21c515d26c,21,56),(0x6721b216f5684eaa0c,22,49),(0xa23e1171a8f60c7170,22,56),(0x14121e8d1aa9db99cac,23,56),(0xabfa484b802f04a698,24,25),(0x79a9a5635c16ce308,24,29),(0x15caae95fba7d4f6d8c,24,55),(0x17ef61c2f25c3cf36f4,24,56),(0x7e9501c90fe9058624,25,54),(0xa02d5469ca4f303f18,26,34),(0x2597b84249b1d633a48,26,35),(0x18a2d77a9a7af34c8a4,26,54),(0x26137829cc5c0f08d14,26,56),(0x9ae525a1372ac2148,27,34),(0x1981438878dea89130,27,43),(0x7ca110ebe933123ab8,28,28),(0x22e561c7c8c3eaf0930,28,29),(0x220846cb1c33329f7c8,28,34),(0x14755acabffdd3632,28,43),(0x79d3dda2a2207e0b4,28,50),(0x5fb81b73b0eff0ea28,29,34),(0x32caed9f9959c973ae,29,43),(0x754dad5b70cd8e06ac,32,45),(0xc58bef8f95628c26fc,32,50),(0x187c66782ef8063f5c,32,56),(0x5c96af37a584c2b97f0,33,35),(0x1d30e0726826166021c,33,49),(0x1c12ed7a892fbc4fdc4,33,50),(0x676ef25200f4d0f4b10,34,34),(0x4c0a4baeb8c8b3131c,34,43),(0x9ed9c48e6516735658,35,39),(0x1e166cc58e1b65fc60,35,41),(0x14badf78139a869672,35,43),(0x145159ef73ea4b9b534,36,44),(0x1b6100c0a65584d49dc,36,45),(0x228853028c46db7045,37,43),(0x9205a0740d69943f,38,43),(0x28b8814dfe135aea8,38,49),(0x78f4a5a5d9f668ffe,38,56),(0x4954acfcd970f64a,39,48),(0x6f94d8d48aafde3d,41,43),(0x1bed2d422f9ced371,42,43),(0x20c934da09c7446384,43,47),(0x93d8241f25d75af53,43,48),(0x2ea9d44fca033bff23,43,52),(0x34a784f39ff80e878fc,44,44),(0xaba18354e02f094888,44,50),(0x8d1b3909a281a422d4a,44,52),(0x814fe432177fc5fb68c,45,50),(0x2b79257bea944bcdd9c,45,55),(0x4e01d4585a66a05eee2,47,55),(0x99b3840ac16a14fa70,48,53),(0x40ffe83ed69ad650fd2,49,51),(0x252ad11a5de448c9c64,50,50),(0x2db52ea7c323d7463e4,50,54),(0x8b3b14c465d562791c,52,52),(0xaa413bfe5a862f8634,53,54),(0x1a36ef5e5d35e4f78bc,55,56)]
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
theorem conclusion : AffineWireTree.Solves t601 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N601

namespace W113Vega13.C04.N602
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t602
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t602.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x35462,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,0x21d94,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201380131012e06]⟩,⟨2,0x19ba1,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13401330131022208012f02]⟩,⟨2,49199,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1350131012d022208012802]⟩,⟨2,0x26d5d,0x110012000111,[.raw 2 0x35f7fd5 28 0x13102323732364b351930642f642d012b01270a190a171e1201c817]⟩,⟨2,0x23027,0x1102111000,[.raw 2 0x3f5f57f 10 0x12f0201340133013106]⟩,⟨2,21343,0x1101211000,[.raw 2 0x3f5dd7f 12 0x12f02013401330131022208]⟩,⟨2,9965,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,85579,0x1020110101100,[.raw 2 0x1fd775f 6 0x13302013802]⟩,⟨2,15997,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,53218,0x121001010011,[.raw 2 0x377ddf5 6 0x13802013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t602.length) := [(3111,0,0),(6034,0,1),(4989,0,2),(6885,0,3),(6393,0,4),(6274,0,5),(6566,0,6),(6277,0,7),(6297,0,8),(6852,0,9),(6687,0,10),(6745,0,11),(5895,0,12),(0x912dbf,0,36),(0x410e14,0,50),(0x353c6,0,53),(3402,1,1),(5473,1,2),(6208,1,3),(6599,1,4),(5298,1,5),(5266,1,6),(7189,1,7),(6504,1,8),(6961,1,9),(7193,1,10),(7483,1,11),(7019,1,12),(5189,2,2),(5524,2,3),(4550,2,4),(5529,2,5),(5402,2,6),(7478,2,7),(7501,2,8),(4603,2,9),(6376,2,10),(6220,2,11),(6648,2,12),(3328,3,3),(6978,3,4),(6795,3,5),(6500,3,6),(5213,3,7),(5262,3,8),(7083,3,9),(5234,3,10),(5727,3,11),(7190,3,12),(0x34495,3,18),(0x68677,3,25),(0x42f074,3,34),(0xc3622,3,45),(0x6c4b6,3,46),(0x61f07,3,48),(0x99dbc,3,53),(4166,4,4),(6752,4,5),(6700,4,6),(5102,4,7),(5508,4,8),(5755,4,9),(5582,4,10),(5894,4,11),(7304,4,12),(3785,5,5),(7584,5,6),(5175,5,7),(6197,5,8),(6587,5,9),(5334,5,10),(5529,5,11),(5471,5,12),(3769,6,6),(5274,6,7),(6276,6,8),(6623,6,9),(5464,6,10),(5579,6,11),(5382,6,12),(4180,7,7),(6463,7,8),(5319,7,9),(7334,7,10),(5630,7,11),(6128,7,12),(15550,7,43),(0x1e479,7,54),(3816,8,8),(4606,8,9),(6375,8,10),(6541,8,11),(4491,8,12),(4978,9,9),(5528,9,10),(5890,9,11),(5953,9,12),(0x40735,9,34),(4024,10,10),(7112,10,11),(5688,10,12),(3972,11,11),(5482,11,12),(0x225783,11,34),(24364,11,43),(4735,12,12),(0x20134,18,50),(0x18a0a,18,55),(17874,18,56),(0x1c24cc,22,35),(0x194ca,23,55),(0x6f5a7,24,34),(0xc72ef,24,36),(0x24d8d,24,55),(0x207e9,25,44),(0x1fc7e,25,54),(0x4921f,26,34),(0x2c938,26,54),(0x25ad1,28,50),(0x42185,29,35),(0x1f22b,31,56),(0x1b3412,34,35),(44251,34,38),(35292,34,43),(0x67476,34,47),(0x2fa88d,34,49),(0x1b6e5e,34,50),(0x141f7e,34,53),(0xd99fe,34,56),(0x62d5d5,35,36),(0x3d5604,35,45),(0x263270,35,47),(0x1c457b,35,48),(0xaee56,35,52),(0x9d91d,35,54),(0xcdd23,36,44),(0x461a6,36,45),(0x114856,36,56),(35984,37,43),(171,38,43),(47053,43,45),(22439,43,47),(54084,43,48),(55103,43,49),(0x22cab,43,50),(9999,43,51),(2555,43,55),(0x45c8a,45,54),(0x3c80d,46,55),(0x7304d,47,55),(0x484f6,48,50),(0x69569,48,55),(0xb9733,49,49),(0x2fcef,49,51),(0x21b7d1,49,53),(0x6480c,49,54),(0x15288c,50,51),(0x3b151,50,53),(0x1d624c,50,55),(0x350a9,52,54),(87994,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(558,![1,17,-32,-1,39,-12,-12,40,-12,-25,14,-21,21]),(1568,![0,0,3,-8,-19,7,7,26,7,14,-12,-40,-15]),(836,![3,-33,-18,-12,19,29,29,-4,30,-40,10,0,-33]),(46156,![2,1,-4,-1,-1,0,0,1,0,3,3,2,-3]),(89,![22,14,-40,-14,-8,-1,-1,5,-3,35,26,20,-29]),(542,![3,26,39,-34,-27,-29,-29,28,31,-40,24,23,-22]),(394,![0,21,-19,0,24,-16,-16,14,-16,-14,14,-5,40]),(962,![1,8,-10,0,-11,6,6,11,5,8,-11,-40,2]),(748,![6,29,-38,10,33,8,6,-40,7,10,-36,9,-14]),(2283,![40,1,-19,-35,-4,5,-8,9,8,6,12,8,-10])]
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
theorem conclusion : AffineWireTree.Solves t602 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N602

namespace W113Vega13.C04.N605
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t605
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t605.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xb7b4c4e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,0x23e101c,0x1001102111000,[.raw 2 0x1f5f57f 30 0x32374b3519343230642f192d4b2c012b0127141714160a1201c819013102]⟩,⟨2,0xb0800a9,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12d020135020004]⟩,⟨2,0x8b71725,0x1102111000,[.raw 2 0x3f5f57f 10 0x12f0201340133013106]⟩,⟨2,0x956fc87,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x35cf6ec,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13401330131022208012f02]⟩,⟨2,0x10a72ea,0x1011010200111,[.raw 2 0x1d77fd5 19 0x52d0a22021b04160215020d0f0d0136020304]⟩,⟨2,0x4c8de5,0x1011010201110,[.raw 2 0x1d77f57 34 0x4b3701c8357d2e0f2b0229082664233222141c01b4161414140f04bf190136020004]⟩,⟨2,0x8ed9e1f,0x110012000111,[.raw 2 0x35f7fd5 30 0x1310232374b3519343230642f192d4b2c012b0127141714160a1201c819]⟩,⟨2,0x329c369,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t605.length) := [(0x80730,0,0),(0x100f86,0,1),(0x100e0f,0,2),(0x10074d,0,3),(0x100c22,0,4),(0x1009f4,0,5),(0x100e7a,0,6),(0x100d26,0,7),(0x100b55,0,8),(0x100cf3,0,9),(0x100ef2,0,10),(0x100fb6,0,11),(0x100a42,0,12),(0x6753b07b,0,22),(0x18567944,0,25),(0xd0181aa,0,29),(0x152bc59af,0,36),(0x1044657a1,0,50),(0x64afa905,0,53),(0x11c9a9f4b,0,54),(0x804c0,1,1),(0x10070b,1,2),(0x100e3d,1,3),(0x100efb,1,4),(0x100e40,1,5),(0x100ed3,1,6),(0x101054,1,7),(0x100ebd,1,8),(0x100d20,1,9),(0x100dd8,1,10),(0x100b97,1,11),(0x100fd6,1,12),(0x8056b,2,2),(0x100e9e,2,3),(0x100c94,2,4),(0x100eab,2,5),(0x100d50,2,6),(0x100be3,2,7),(0x100f90,2,8),(0x100ee7,2,9),(0x100ee5,2,10),(0x101054,2,11),(0x100d39,2,12),(0x65258ab3,3,3),(0x100d10,3,4),(0x100f11,3,5),(0x100bee,3,6),(0x100bf1,3,7),(0x100b90,3,8),(0x100d6b,3,9),(0x1009f3,3,10),(0x100a24,3,11),(0x100d8f,3,12),(0x1e526410,3,29),(0x3e4375a7,3,44),(0x10e5937b8,3,46),(0x8de9ff75,3,52),(0x42f54062,3,55),(0x80680,4,4),(0x100d7b,4,5),(0x100cd7,4,6),(0x100f3b,4,7),(0x100c73,4,8),(0x100c01,4,9),(0x100ace,4,10),(0x100af5,4,11),(0x100e05,4,12),(0x806fe,5,5),(0x100c62,5,6),(0x100b48,5,7),(0x100bf3,5,8),(0x100d75,5,9),(0x100bc6,5,10),(0x10091d,5,11),(0x100d38,5,12),(0x806a4,6,6),(0x100d09,6,7),(0x100b01,6,8),(0x100d11,6,9),(0x100d2c,6,10),(0x100df8,6,11),(0x100c37,6,12),(0x807c4,7,7),(0x100cd1,7,8),(0x1009fe,7,9),(0x100b4a,7,10),(0x100abd,7,11),(0x100eb0,7,12),(0x8068e,8,8),(0x100b38,8,9),(0x100ba8,8,10),(0x10102c,8,11),(0x100c4b,8,12),(0x8074a,9,9),(0x100d80,9,10),(0x100e15,9,11),(0x100b3e,9,12),(0x80691,10,10),(0x1013fc,10,11),(0x100a00,10,12),(0x8052a,11,11),(0x1009bf,11,12),(0x80751,12,12),(0x1d60a6b4,13,34),(0x14ba408,13,45),(0x2944284,13,51),(0x6b796b,14,43),(0xaf76ec,15,34),(0xea5e480,18,34),(0x5e36ed,22,26),(0x338118ac,22,34),(0x2ef306d9,22,49),(0x66e719fb,22,56),(0x16c2e1e6,23,34),(0xabdcb40,25,34),(0xc8628,25,43),(0xfa0c35,25,45),(0x3b00618,26,34),(0xd59efec,26,36),(0x9e2b0b1,27,54),(0x1b8ffbd6,28,50),(0xaf375d6,28,54),(0x1b52b016,29,35),(0x507fcd4,29,54),(0x5213cb7f,34,35),(0x87db632d,34,44),(0x2ea8d73c,34,46),(0x2bf6a1d9,34,48),(0x230f79b3,34,52),(0x43b659c0,34,55),(0x144a011d9,35,36),(0x1bc0ba73,35,48),(0xdf0f98ce,35,53),(0x15cb2834,36,49),(0x66a96642,36,55),(0x6c628091,36,56),(0x95023f4,40,55),(0x1e00e3,42,43),(0x478da2,42,49),(92517,43,43),(0x180da6a,43,46),(0xed0d76,43,48),(0x4609396,43,50),(0x199ddd8,43,53),(0x3ec9bd7,43,54),(0x19863b2f,44,52),(0x886d616,44,55),(0x2961ef8e,45,50),(0x36260da6,46,55),(0x1b9d8a39,47,55),(0x132057a8,48,50),(0xf6dcfe0,48,54),(0x1c9b6b4f,48,55),(0x5504e58,49,50),(0x5e68d26d,50,50),(0x4f07e7df,50,51),(0x17783dc,50,54),(0x41701189,50,55),(0xd39c508,50,56),(0x283b4552,51,55),(0x1dce4c83,54,54),(0xb4893d73,54,56),(0x250e00,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x60d52,![2,-16,15,-3,-40,15,14,-14,9,25,-5,6,-22]),(0x152603,![0,10,-7,-1,-1,12,-3,4,-22,-1,-27,40,1]),(0x11d8c6,![40,0,-9,-26,-4,-20,8,13,4,-4,26,23,-10]),(0x65d7b,![3,-28,28,-2,-30,3,3,-40,8,29,24,27,-31]),(0x9d3d82,![0,1,-1,1,0,0,0,0,2,3,0,-4,-3]),(0x1ae849,![3,-8,-3,35,24,4,4,-40,11,-8,-26,1,9]),(0x64494,![13,9,-16,4,-2,19,19,-5,-40,22,-9,1,-6]),(0x2af0e,![40,-11,-12,12,-2,-1,-1,11,9,-3,14,6,4])]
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
theorem conclusion : AffineWireTree.Solves t605 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N605

namespace W113Vega13.C04.N606
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t606
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t606.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x139f357b365fb63942408,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201310209020306]⟩,⟨2,0x10f97dbab3b4990d3c68,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,0x360d7327c8dd6a388df14,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020138020904]⟩,⟨2,0xe5db0871e740a1d5a1ec,0x1110012000111,[.raw 2 0x15f7fd5 26 0x73385a31412c022b0a210a170a150a12140f2e0e01e615012f02]⟩,⟨2,0x15d2d5b64d60708cf39c,0x1011010200111,[.raw 2 0x1d77fd5 19 0x52d0a22021b04160215020d0f0d0136020304]⟩,⟨2,0x70bcd0455e388569a258,0x1011010201110,[.raw 2 0x1d77f57 34 0x4b3701c8357d2e0f2b0229082664233222141c01b4161414140f04bf190136020004]⟩,⟨2,0xc9692b01bcfaced083d4,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013602]⟩,⟨2,0xb4d860cc33ce2fce5694,0x110012000111,[.raw 2 0x35f7fd5 30 0x1310232374b3519343230642f192d4b2c012b0127141714160a1201c819]⟩,⟨2,0xd744177a34df3cd1bcf0,0x110012001111,[.raw 2 0x35f7f55 14 0x1310203040138012f012d020908]⟩,⟨2,0xbd8f87dc4e7f40131cc,0x1110010200111,[.raw 2 0x15f7fd5 26 0x323819344b31192d012b012a01962214160a12140f7d15012f02]⟩,⟨2,0x9aed774c6efeee934290,0x1110012000110,[.raw 2 0x15f7fd7 11 0x1938012b01261907012802]⟩,⟨2,0x1172d231bf9808feaa410,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0xb84d0cd25413c168136c,0x101101011020,[.raw 2 0x375dd7f 27 0x1340132012f060a38053705320a310f2d0a22021908160a001913]⟩,⟨2,0x511ce13fab489a779080,0x100101210001,[.raw 2 0x37dddfd 34 0x1360200044b3701c8357d2e0f2b0229082664233222141c01b4161414140f04bf19]⟩,⟨2,0x9ee127668a51dee93a4,0x1110210000110,[.raw 2 0x15f7fd7 12 0x1380132012d020908012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t606.length) := [(0x27b5d1877531e474bd480,0,16),(0xf5e3bb3493603d21e328,0,23),(0x295842836955a0a1f198,0,39),(0xc801e798ea74a6801fec,0,41),(0x7dd0e8914c10d137538d0,3,18),(0x301c3ddaf319a48d8838,13,13),(0xbe26a50a71e0be8da3d8,13,22),(0x30717498e9658fef0320,13,29),(0x4e941df805365bbe95918,13,56),(0x1aa80c8dc26bd95950a60,14,35),(0x1e6249e57f9e7187fcdc,14,43),(0x5c1b8380c7c6d3d47f0,15,50),(0x1654b6f11446129d3ebbc,18,44),(0x458361a654582c1a26c,18,48),(0x4f5a655c138ce864b0ec,18,54),(0x1400aa27ac7a8df279ad0,22,22),(0x151ac978880074272afb8,22,24),(0x6dcddc980cbcf6f8d48,22,26),(0x218d92ddbc2249fb61da8,22,29),(0x42bdd9bedc1b5c94405c0,22,49),(0x8d760f59f785bb28c8b4,22,50),(0x434e462383a71d3f2dc8,23,34),(0x33fec7b5e45389d5e1f68,24,34),(0x2f0e81a35f50da444e58,24,36),(0x1c604dd17606a2d2099c4,24,40),(0x51410f8530d9adda6e8c,24,43),(0x5dd63d15d07fb44a21928,24,46),(0x5881dede454ee434258c0,24,50),(0x135ec48cc8fc955f6c7dc,24,55),(0x7831a207cef6fccb21d40,24,56),(0x67d5b97711f839f5b0c0,25,29),(0xdd23eb20d3146ee23534,25,55),(0x3b83eb5099cf6c018f80,26,29),(0x3de2c23f6f83227f77ba8,26,34),(0x4a691f923ed7f8786710,26,46),(0xebd652b92f524826a564,26,50),(0x1ee0c5e0b033820de9f48,26,55),(0x4cc7005d76e57c3b0fffc,26,56),(0x4704c4daa30d001f089c,27,49),(0x1b54aa8831c2d0ba7fa90,27,50),(0x59670ce06b283e8be8548,28,54),(0x6d126439c95363b3c9a58,29,47),(0xc0bf0b04f34e5bc2a40c,29,49),(0x1e263b3b4f2b5604a316c,29,55),(0x1b4e8cb6318175263a200,32,50),(0x191a33ac643ed28a92104,32,54),(0x3aaa6eb8b75b1fb283464,32,56),(0x52616c14813fa6fdc96c8,33,34),(0x7a6b496421a9cdc59e8bc,33,50),(0x49b05754998b4757320,34,38),(0x6dcbdbbda8389ffb1064,34,41),(0x49027208b9cbf1065bc,34,42),(0x2cdbbae4f8e5a23dc984,34,43),(0x1098c273eea753c824964,35,39),(0x59f493a1c2bac48f951,37,43),(0xa3f35556603fa54c9f4,38,50),(0x693b0d87d36dfcc7938,39,43),(0xd162a63b3255b931572,39,49),(0x1473e7f35366d8ac21302,40,40),(0x461d442d5d5cc3746d0,42,43),(0x2cf3dc5ac9b3cae6f61e,42,49),(0x3a3617b0560e4d6ca2d4,43,45),(0x3b8b1d6876f9aa5bc5f4,43,48),(0x17a1ecb7feae64d090d4,43,50),(0x29fb6d49f1ab964f955b,43,51),(0x8c390bd03f2d7c57c931,43,54),(0x47ac0498ceb49503508f,43,56),(0xf3cbfb56a6b5646bc8b2,44,44),(0x35fed9672b7d639ebe7a6,45,46),(0x1a959edc8d22377f3bdbc,45,54),(0x7e8d1e11f5d8d9f0ab89a,46,55),(0xdbbade4dea75746a4f95a,48,54),(0x11b3a440bc5a555912d8,49,50),(0xc2f146cc3177ba3284cee,49,56),(0x465529614a20203963918,50,55),(0x9d304918133364724ad16,52,52),(0x1cf0ff851be8ea12354ec,55,55)]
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
theorem conclusion : AffineWireTree.Solves t606 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N606

namespace W113Vega13.C04.N607
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t607
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t607.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x8b96fc8,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0xefefeeb,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,0x4a9bdb8,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13401330131022208012f02]⟩,⟨2,0x316110a,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1350131012d022208012802]⟩,⟨2,0x315b130,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x2d891e1,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12d020135020004]⟩,⟨2,0x32751cb,0x110012000111,[.raw 2 0x35f7fd5 10 0x1310201340133012f06]⟩,⟨2,0x4ab28cd,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1340133013106012f02]⟩,⟨2,0x537d215,0x1001010201111,[.raw 2 0x1f77f55 30 0x3903702f736102b012a0a1e141a01a01702c0160a1206d2130136020a04]⟩,⟨2,0x3a9e357,0x101201010011,[.raw 2 0x377ddf5 28 0x69376936042b041f581d021a0219021828170213021101dc17013302]⟩,⟨2,0x626a7d,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1340133012f06013102]⟩,⟨2,0x51daef8,0x110101210000,[.raw 2 0x35dddff 30 0x136020a0403903702f736102b012a0a1e141a01a01702c0160a1206d213]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t607.length) := [(0x57b65,0,0),(0xaf5c4,0,1),(0xaf4fa,0,2),(0xafc5a,0,3),(0xaf636,0,4),(0xaf4e7,0,5),(0xaf1dc,0,6),(0xaf49d,0,7),(0xaf587,0,8),(0xaf160,0,9),(0xaf659,0,10),(0xaf5dc,0,11),(0xaf414,0,12),(0x42f7488,0,25),(0x467122bf,0,36),(0x5dc5c6b0,0,49),(0x9622b4d,0,50),(0x991d362e,0,53),(0x57bef,1,1),(0xaf5b4,1,2),(0xaf39e,1,3),(0xaf3ac,1,4),(0xaf47a,1,5),(0xaf3a6,1,6),(0xaf29f,1,7),(0xaf5a5,1,8),(0xaf659,1,9),(0xaf3a7,1,10),(0xaf4fe,1,11),(0xaf552,1,12),(0x57b14,2,2),(0xaf1f4,2,3),(0xaf2a5,2,4),(0xaf425,2,5),(0xaf32a,2,6),(0xaf821,2,7),(0xaf78b,2,8),(0xaf428,2,9),(0xaf753,2,10),(0xaf2b7,2,11),(0xaf60a,2,12),(0x57750,3,3),(0xaf31d,3,4),(0xaf2c7,3,5),(0xaf569,3,6),(0xaf9d7,3,7),(0xaf56c,3,8),(0xaf6ac,3,9),(0x6ec810b9,3,10),(0xaf5b3,3,11),(0xaf574,3,12),(0x8e7cd051,3,34),(0x29cf20d4,3,45),(0xbf4540e,3,53),(0x3f546abb,3,54),(0x57a81,4,4),(0xaf79c,4,5),(0xaf310,4,6),(0xaf416,4,7),(0xaf5d9,4,8),(0xaf91a,4,9),(0xaf2f8,4,10),(0xaf17c,4,11),(0xaf3cf,4,12),(0x1db4c42e,4,51),(0x57a88,5,5),(0xaf6ee,5,6),(0xaf0e6,5,7),(0xaf1d2,5,8),(0xaf4a3,5,9),(0xaf010,5,10),(0xaf6a0,5,11),(0xaf683,5,12),(0x57c44,6,6),(0xaf714,6,7),(0xaf2fc,6,8),(0xaf69e,6,9),(0xaf609,6,10),(0xaf413,6,11),(0xaf051,6,12),(0x579ec,7,7),(0xaf3e1,7,8),(0xaed1f,7,9),(0xafac8,7,10),(0xafba8,7,11),(0xaf53d,7,12),(0x57a66,8,8),(0xaf112,8,9),(0xaf4f3,8,10),(0xaf61a,8,11),(0xaf758,8,12),(0x57be6,9,9),(0xaec7c,9,10),(0xaf4f8,9,11),(0xaf76e,9,12),(0x57ddf,10,10),(0xaf974,10,11),(0xaf51b,10,12),(0x640444b3,10,50),(0xe2e98c7,10,54),(0x57a36,11,11),(0xaeec3,11,12),(0x1941002,11,43),(0x579c9,12,12),(0x149b2e0e,13,35),(0xcd33307,13,55),(0x11c1e6c,14,43),(0x4820d7,16,43),(0x51f95c5,22,24),(0x18501f5,22,26),(0x149fddf5,22,49),(0xfac803b,22,50),(0x1e56a279,23,35),(0x62a81586,24,36),(0x2495ac,24,51),(0x89978eb,25,34),(0xc2cb27,25,55),(0x87e0e,27,43),(0xff80f62,28,50),(0x1ac9655c,28,54),(0x2552095,29,36),(0x5070ba,29,43),(0x5e219e4,29,49),(0x14f16b94,29,51),(0x131fa993,29,54),(0x53d71f5,29,55),(0x3e0a37e,31,35),(0x513a65,31,43),(0x80c1e60,32,54),(0x2d89b6d,33,54),(0x2eeee3f6,34,49),(0x285311ae,35,36),(0x4e2ef4,35,44),(0x1237ff694,35,45),(0x15e267ec,35,51),(0x75cda397,35,53),(0xa4c1f4d2,35,55),(0x1851aa6,36,43),(0x6e1b8639,36,49),(0x2fedb7c2,36,55),(0xaf68a,41,43),(0x130c10,42,43),(0x8111cf,43,49),(0x209c7e6,43,50),(0x308d77b,43,54),(0x321ef33,43,55),(0x25af1758,44,50),(0x26708e15,45,50),(0x1e8b0956,47,51),(0xc69ff33,49,49),(0x325ee858,49,51),(0x6da49085,49,53),(0x2ffa2c6b,49,54),(0x17f6d2bb,50,51),(0x63d9cd4,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x307e7,![40,4,0,-1,-4,-1,-34,12,14,-9,12,10,7]),(67523,![19,-20,-19,7,-13,8,40,20,-18,-13,25,40,-24]),(0x2bb55,![1,0,0,-3,-2,1,0,1,3,3,1,-4,-4]),(0x1a01bc,![3,6,-9,13,24,16,4,-6,-9,4,-31,-40,13]),(44172,![18,3,3,-18,11,-27,24,-19,-16,-19,-17,40,19]),(0x20e010,![5,12,-16,18,9,-5,4,-12,-8,40,-40,-14,10]),(0x356272,![40,11,-4,-18,-15,10,0,1,-4,9,3,-3,-18]),(0xce608,![32,11,-5,-4,31,-11,-9,2,-13,-25,-30,9,40]),(0x3d5f8,![34,0,0,-40,-18,1,-9,10,5,11,8,5,-6]),(0x233704,![2,13,-12,-1,-1,-11,21,-14,-9,0,-5,40,-19]),(0x82f47,![10,-3,17,20,-12,-29,0,26,11,-36,40,15,4]),(0x2d591,![8,12,-18,-36,-1,7,-8,39,7,28,-23,-40,-2]),(0x1d94d5,![40,11,-5,-4,15,-2,-10,-10,-2,-11,-18,11,11]),(0xbab06,![34,29,-10,23,-33,-19,-14,21,2,24,40,14,-21])]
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
theorem conclusion : AffineWireTree.Solves t607 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N607

namespace W113Vega13.C04.N610
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t610
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t610.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x18f99,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020133020a020706]⟩,⟨2,0x2eba3,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c020535053305320a31052f0a23021c021b0218040e1415]⟩,⟨2,6025,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040133020a04]⟩,⟨2,39112,0x1112010000111,[.raw 2 0x15f7fd5 8 0x135020b04012f02]⟩,⟨2,0x1b197,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020131020c04]⟩,⟨2,85345,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013102]⟩,⟨2,65717,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04012f02]⟩,⟨2,77748,0x110210001110,[.raw 2 0x35f7f57 14 0x1320201350130012f022402230a]⟩,⟨2,12022,0x1001201110001,[.raw 2 0x1f7d5fd 14 0x1350130012f022402230a013202]⟩,⟨2,37056,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13502012f020b04]⟩,⟨2,51006,0x111001020011,[.raw 2 0x357dff5 10 0x133020a04012c020704]⟩,⟨2,19588,0x101001020011,[.raw 2 0x377dff5 10 0x13302012c020a020706]⟩,⟨2,0x24ca6,0x101001010021,[.raw 2 0x377ddfd 21 0x133021935192e012b012764243223320a32033211]⟩,⟨2,5075,0x102101111000,[.raw 2 0x37dd57f 8 0x12f020b04013502]⟩,⟨2,45922,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1350224022306012f020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t610.length) := [(1226,0,0),(3048,0,1),(3176,0,2),(2015,0,3),(2289,0,4),(2563,0,5),(1928,0,6),(2531,0,7),(2573,0,8),(2412,0,9),(2763,0,10),(2545,0,11),(2525,0,12),(0x14a8cf,0,36),(1316,1,1),(2370,1,2),(2419,1,3),(2709,1,4),(2510,1,5),(2412,1,6),(2383,1,7),(2576,1,8),(2602,1,9),(2779,1,10),(2681,1,11),(2295,1,12),(890,2,2),(2942,2,3),(2785,2,4),(2558,2,5),(3338,2,6),(2347,2,7),(2593,2,8),(2973,2,9),(2515,2,10),(2479,2,11),(2201,2,12),(1461,3,3),(2454,3,4),(2870,3,5),(2117,3,6),(2710,3,7),(2835,3,8),(2334,3,9),(0x114b72,3,10),(2636,3,11),(2468,3,12),(0x4cc41,3,13),(0x546da,3,15),(0x1b3fb,3,36),(0x4f097,3,37),(0x7a2f1,3,45),(0x21cde8,3,46),(0x551cc,3,48),(0x20178a,3,52),(1271,4,4),(2731,4,5),(2217,4,6),(2688,4,7),(2723,4,8),(2517,4,9),(2952,4,10),(2482,4,11),(2270,4,12),(1223,5,5),(2754,5,6),(2392,5,7),(2413,5,8),(2518,5,9),(2283,5,10),(2812,5,11),(2869,5,12),(1058,6,6),(3279,6,7),(2741,6,8),(2217,6,9),(2501,6,10),(2149,6,11),(2975,6,12),(1486,7,7),(2371,7,8),(2660,7,9),(2138,7,10),(2298,7,11),(3060,7,12),(0x450256,7,36),(1197,8,8),(2493,8,9),(2255,8,10),(2811,8,11),(2828,8,12),(1170,9,9),(2449,9,10),(2652,9,11),(2944,9,12),(1186,10,10),(3084,10,11),(2898,10,12),(19320,10,31),(0x1e77ae,10,49),(0xfaa84,10,51),(0x8e974,10,52),(1454,11,11),(2170,11,12),(0x16192d,11,36),(0x2e943,11,45),(1180,12,12),(0x40b88c,12,35),(0x14ca83,12,44),(0x10bd9b,12,49),(0x12cfeb,12,53),(15552,13,46),(0x5a5ed,13,51),(0x3ec75,13,52),(0x2ddd4,14,53),(0x6b892,15,35),(0x2cfc5,15,36),(0x7147d,16,35),(0x22fd3,16,49),(46416,16,53),(91525,17,35),(0x75bca,20,35),(26487,22,22),(57784,22,31),(78841,24,45),(0x10d519,28,36),(1171,28,43),(0x25949,29,35),(13269,31,43),(1842,31,47),(33940,34,43),(0x186b9c,34,47),(0xc9482,34,53),(40188,35,38),(0x28f63,35,45),(0x2dd49,35,46),(0x22c82,35,48),(0xe48f4,35,50),(0x22545d,35,51),(0x3a8377,35,52),(0x32a182,36,50),(0x23ce45,36,51),(0x1e320a,36,52),(0xab647,36,53),(1673,39,43),(11517,39,47),(25654,39,49),(7540,43,47),(7959,43,50),(0xa0880,44,45),(0x2295f,44,46),(0xc5f19,44,48),(62982,45,51),(0x6b1a2,46,53),(0x4a51c,47,47),(0x43bb7,47,51),(0xd5dd2,47,52),(0x38910,50,52),(0x30d69,51,51),(0x40417,51,52),(0x586fd,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(481,![3,6,14,0,-40,7,6,-22,7,9,-21,1,-2]),(915,![1,-9,-24,-4,-20,25,8,15,25,25,38,-19,-40]),(571,![14,17,-4,7,9,1,-33,-40,1,-1,24,38,-23]),(342,![21,0,-33,21,12,-10,40,-17,-10,17,-12,7,-2]),(2126,![25,10,-4,-40,-3,-9,-1,1,-9,10,4,-3,7])]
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
theorem conclusion : AffineWireTree.Solves t610 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N610

namespace W113Vega13.C04.N612
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t612
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t612.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x14fd66d9a7d5ffacf9a,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020131020c04]⟩,⟨2,0x2366e55a4f5fa63f88,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013102]⟩,⟨2,0xfb0fbf551abeabdcf2,0x100101211000,[.raw 2 0x37ddd7f 17 0x13502052d0a22021b04160215020d0f0d]⟩,⟨2,0xbb734fb45968988a9b,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c0201330131012e020a08]⟩,⟨2,0xaed231adf3a86c19ca,0x100111200,[.raw 2 0x3fdf57f 27 0x13602012a0329012703261e210a1f1e1a0a160a1201880e02d415]⟩,⟨2,0x1a200a8df10e3225f4,0x1001120111000,[.raw 2 0x1f5f57f 6 0x12e02013102]⟩,⟨2,0xe7a1e1bb08d65007a,0x1101001020011,[.raw 2 0x177dff5 14 0x133020c0401360131012e020a08]⟩,⟨2,0x6efb2169b31f0bf6f,0x1010110121100,[.raw 2 0x1dd775f 12 0x131012e012c020a08013302]⟩,⟨2,0x512d8ea9d1981e2027,0x1000110121100,[.raw 2 0x1fd775f 12 0x131012e012c060133020a04]⟩,⟨2,0xbe3c8ad298d46cf3d,0x1010100121100,[.raw 2 0x1ddf75f 12 0x12c020a0401330131012e06]⟩,⟨2,0x2296ced9d657d6985c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04012f02]⟩,⟨2,0x4eba10e4337ba46378,0x1111001020011,[.raw 2 0x157dff5 14 0x133020c020a0601360131012e06]⟩,⟨2,0x2d0a90f3fdb200472a,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310222020c06012f02]⟩,⟨2,0x5c6c65b8a752f4c23e,0x210110001110,[.raw 2 0x3dd7f57 8 0x132020130022304]⟩,⟨2,0x407219495d24faab52,0x101001020011,[.raw 2 0x377dff5 12 0x133020131012e012c020a08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t612.length) := [(0x2fbef393d9c1a13b8a0,3,15),(0x2eede5db05a3e287de8,3,16),(0x99566d9192810d93c,3,41),(0x198170cd2edf868d8,10,39),(0x5076d6b2764d3cd216,10,41),(0x74422c2555f9feafa8,13,13),(0x124bfabbadf420ccfc,13,36),(0xb0d13b350c1f6e140,13,46),(0xa5c0d0056ed1b11abc,13,50),(0x1a18fcdeeb528f494a4,13,52),(0xda381a7f49eb978088,13,53),(0x7a174e0f1cf44976d0,14,14),(0x3dbdd121db32c8188,14,39),(0x10d885832ba86dd44f8,14,45),(0x3a6874e2655af2be774,15,36),(0x6008b18f6e56eaa36c,15,50),(0x15d994bde3d1e31399a,15,53),(0x460bdb4648026d37c0,15,54),(0xabf2b6d59cafd357b2,16,51),(0x728ebc3e1eddb52ece,16,52),(0x2d0b111e84cfe4ad412,16,54),(0xbb531a900e3e2e7826,18,45),(0x3af4e2fe2ec8d683854,20,35),(0x506667c94f9926e49c,20,54),(0x1130217db4b3332763c,22,29),(0x413180567b39c092298,22,34),(0x1e05aab3fb182d5123a,22,46),(0xc3b48f8aa4c1279e0a,22,51),(0xb4ad7758ac9e3728f0,22,52),(0x1a2935454678b8263a6,22,54),(0xff99cd7e1b1655fafc,23,46),(0x671e8391b37bb6701e,23,49),(0x3182727e4855ff35e2a,23,54),(0x20cbf8f7a1eb4f0f2a8,24,35),(0x2178ff4f48b798a380,24,36),(0x94e7f63e90a548ab4c,24,54),(0x38af45582332af339c,25,29),(0x1049c041ff7837a1968,25,46),(0x15aeb6d2cb64470054,25,52),(0x111eabb51efddfaa7bc,26,36),(0x1c849d4dbd3b267cba,26,52),(0x4f17aeeb2c3865a81cc,27,36),(0x328ac241add7c74f2,28,50),(0x2015fad7a215492dfd8,28,54),(0xc1ca285c129da1d12c,29,29),(0x47d25ac53f4f00dd1d0,29,35),(0x184f042f843ff20d1dc,29,36),(0x1eb485630b1dbeeddf8,29,53),(0x13affd8fbcc3fb27c50,31,36),(0x63f5d76d989e39fb2c,31,50),(0x48c15922137b6c3f54,32,50),(0x2f24ef55c5c0bc536c,32,54),(0x1ca2b424b33e9181266,33,52),(0x3f9eea9ba0823a567e,33,53),(0x8ae69020db5d14cb6,35,39),(0x2f69c0172ff5cdea980,35,46),(0x70fd832d1e3ecdd9348,35,52),(0x7b3c692c4e182a8a88,36,48),(0x12908207af0731c1d4,37,38),(0x4fc9c162d786bfab80,38,54),(0x170994c1f75ee862ba,39,49),(0x1232a9e0769ec9a416,39,51),(0x2d6f5380c037a6b99,41,47),(0x5344884cf7bca2c80,41,50),(0x208e441eea3ab89cca,42,47),(0x5aecbebc17c64eab,43,43),(0x3b07a2137bf0d03487,43,45),(0x156e386c5bdf3c2cb5,43,51),(0xc1bd6515df5d6fdc4,43,52),(0xe3faeadc199c81d6aa,44,45),(0x114996d5849aa35cd2b,45,48),(0x142ee58034f57b8e0ff,47,47),(0x8ecaed37e9dc3968faf,51,53),(0x17706753e874ad4d209,52,52),(0x361d0b864cdbd5ea366,52,53),(0x62a2ce992e7c4e73ca1,53,53),(0x17fcbb08688238b469f,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t612 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N612

namespace W113Vega13.C04.N613
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t613
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t613.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x33d89,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,97556,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c0201330131012e020a08]⟩,⟨2,30923,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013602]⟩,⟨2,91242,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04012f02]⟩,⟨2,22191,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310222020c06012f02]⟩,⟨2,25965,0x1000110121100,[.raw 2 0x1fd775f 12 0x131012e012c060133020a04]⟩,⟨2,59202,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1360132012d022308012802]⟩,⟨2,77908,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020131020c04]⟩,⟨2,0x221b0,0x100101211000,[.raw 2 0x37ddd7f 17 0x13502052d0a22021b04160215020d0f0d]⟩,⟨2,22383,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52d0a22021b04160215020d0f0d013502]⟩,⟨2,20867,0x111001020011,[.raw 2 0x357dff5 12 0x133020a040131012e012c06]⟩,⟨2,0x2d4fa,0x101001020011,[.raw 2 0x377dff5 12 0x133020131012e012c020a08]⟩,⟨2,14115,0x110210001110,[.raw 2 0x35f7f57 10 0x132020136012d012806]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t613.length) := [(121,0,0),(1157,0,1),(2234,0,2),(1370,0,3),(1093,0,4),(1526,0,5),(1540,0,6),(883,0,7),(1376,0,8),(1161,0,9),(1065,0,10),(1232,0,11),(660,0,12),(0x28f88,0,45),(247,1,1),(585,1,2),(1379,1,3),(1430,1,4),(1829,1,5),(1797,1,6),(712,1,7),(1666,1,8),(1861,1,9),(1532,1,10),(1803,1,11),(205,1,12),(351,2,2),(1572,2,3),(1399,2,4),(1528,2,5),(898,2,6),(1451,2,7),(1783,2,8),(1340,2,9),(1581,2,10),(1438,2,11),(1858,2,12),(714,3,3),(1351,3,4),(1232,3,5),(1050,3,6),(1585,3,7),(1206,3,8),(953,3,9),(0x248415,3,10),(1306,3,11),(1870,3,12),(0x1d25f8,3,34),(0x476be,3,37),(36107,3,38),(0x14457c,3,46),(0x1c0101,3,48),(0x8eb54,3,54),(802,4,4),(1091,4,5),(1419,4,6),(1856,4,7),(861,4,8),(898,4,9),(1308,4,10),(1355,4,11),(1921,4,12),(633,5,5),(1038,5,6),(1021,5,7),(1300,5,8),(1323,5,9),(1251,5,10),(1352,5,11),(1155,5,12),(760,6,6),(1547,6,7),(1104,6,8),(1589,6,9),(1382,6,10),(1222,6,11),(1338,6,12),(1333,7,7),(915,7,8),(704,7,9),(0x52e32,7,10),(915,7,11),(2819,7,12),(0x86e99,7,36),(811,8,8),(1536,8,9),(1129,8,10),(989,8,11),(946,8,12),(1039,9,9),(1183,9,10),(1024,9,11),(196,9,12),(596,10,10),(1341,10,11),(1283,10,12),(0x1c17db,10,34),(0x2352ff,10,35),(0x862d5,10,40),(0x3a2c9,10,46),(0x1301ad,10,50),(0x8865d,10,51),(923,11,11),(1000,11,12),(1675,12,12),(0x4db36f,12,35),(0xb3d29,15,36),(31208,15,45),(85210,22,24),(28344,22,40),(0x1fb0e,22,46),(0xd640c,22,49),(0x75289,22,50),(0x32e41,22,51),(0x594d7,22,52),(25286,23,45),(0xf6a59,24,36),(0x19a44,25,52),(0xe88a1,28,36),(22339,28,47),(0x3272b,31,53),(1744,34,43),(0xcb36d,34,47),(0x78b2c,35,44),(0x89c92,35,45),(0xeadd1,35,46),(0x26a99,35,47),(0x1a043,35,48),(0x2843f,35,50),(0x280bfe,35,52),(0x12700a,36,48),(0x358e9f,36,49),(0xd2562,36,50),(0x2a8307,36,51),(0x39613,37,47),(4875,38,44),(1730,39,43),(75378,39,49),(1788,43,43),(15940,43,50),(3774,43,51),(51721,43,52),(26665,43,53),(22791,43,54),(0xb55fd,44,46),(0xdd5f3,44,48),(0x3f193,44,52),(56014,44,54),(0x53c6b,45,49),(0x1cf8c6,47,52),(0xcd559,47,53),(0x71442,49,52),(0xac0fe,49,53),(0xdf266,50,52),(0x113ee7,50,53),(0x15aab6,51,53),(0x18b723,51,54),(0x31e70,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2566,![1,2,-1,0,2,0,-3,-4,0,0,3,4,-3]),(628,![7,18,11,-7,-22,7,-10,-36,15,16,-3,1,-40]),(62641,![1,1,2,2,2,-2,-1,-3,-2,-3,-1,4,1]),(2802,![40,24,-19,-9,-3,-11,-15,7,0,8,7,-3,15]),(8605,![0,0,2,0,-4,1,-1,0,1,1,-3,1,-2]),(767,![7,28,-1,1,8,-13,7,-1,-22,-3,-40,-8,21]),(1342,![8,-7,-4,-9,-10,-10,8,20,20,27,-2,-40,9]),(71825,![0,2,-3,-2,0,0,2,-1,-1,3,0,1,-4]),(664,![2,-22,28,16,-3,3,-24,12,9,-28,-2,-7,40])]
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
theorem conclusion : AffineWireTree.Solves t613 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N613

namespace W113Vega13.C04.N614
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t614
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t614.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,63808,0x1000110121100,[.raw 2 0x1fd775f 12 0x131012e012c060133020a04]⟩,⟨2,0x44165,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c02053405330531021c021b02180216020e0f11]⟩,⟨2,44452,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c0201330131012e020a08]⟩,⟨2,98143,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1340222020c06012802]⟩,⟨2,56722,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310222020c06012f02]⟩,⟨2,4363,0x110012000111,[.raw 2 0x35f7fd5 8 0x13102012f020c04]⟩,⟨2,0x18b6b,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04012f02]⟩,⟨2,0x1e210,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020131020c04]⟩,⟨2,16106,0x1101211000,[.raw 2 0x3f5dd7f 10 0x12f0201310222020c06]⟩,⟨2,8479,0x111001020011,[.raw 2 0x357dff5 12 0x133020a040131012e012c06]⟩,⟨2,30736,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013102]⟩,⟨2,14052,0x1010110101120,[.raw 2 0x1dd775f 21 0x534052f052c1424041602140210020d0f11013302]⟩,⟨2,0x26f85,0x101001010021,[.raw 2 0x377ddfd 21 0x133020534052f052c1424041602140210020d0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t614.length) := [(812,0,0),(1424,0,1),(1299,0,2),(1446,0,3),(1432,0,4),(1468,0,5),(1356,0,6),(1522,0,7),(1400,0,8),(1393,0,9),(1380,0,10),(1306,0,11),(0x329b7b,0,12),(0x6cb52,0,16),(0x28d66,0,36),(1012,1,1),(1661,1,2),(1350,1,3),(1624,1,4),(1088,1,5),(1032,1,6),(1356,1,7),(1146,1,8),(651,1,9),(1322,1,10),(1724,1,11),(1951,1,12),(1142,2,2),(1352,2,3),(965,2,4),(1441,2,5),(989,2,6),(1287,2,7),(1452,2,8),(881,2,9),(1503,2,10),(1745,2,11),(1088,2,12),(716,3,3),(1457,3,4),(1454,3,5),(1435,3,6),(1387,3,7),(1445,3,8),(1451,3,9),(1417,3,10),(1395,3,11),(1466,3,12),(0x501f9,3,20),(0xf3aa1,3,22),(61415,3,28),(0x68fb9,3,29),(0x11f896,3,34),(0xdfffc,3,36),(0xf035f,3,44),(0x166bf5,3,47),(1017,4,4),(841,4,5),(1508,4,6),(1682,4,7),(750,4,8),(1478,4,9),(1364,4,10),(1381,4,11),(2505,4,12),(990,5,5),(1502,5,6),(1434,5,7),(1916,5,8),(1892,5,9),(1517,5,10),(1001,5,11),(716,5,12),(885,6,6),(1466,6,7),(1487,6,8),(1962,6,9),(1452,6,10),(1159,6,11),(1147,6,12),(703,7,7),(1434,7,8),(1279,7,9),(1190,7,10),(1288,7,11),(1613,7,12),(0x2f6fc,7,22),(929,8,8),(2048,8,9),(1600,8,10),(1016,8,11),(564,8,12),(917,9,9),(1250,9,10),(1195,9,11),(674,9,12),(770,10,10),(1716,10,11),(975,10,12),(0x536d16,10,34),(83261,10,46),(0xdbf06,10,51),(991,11,11),(1555,11,12),(0x100175,11,22),(0x1c6b5,11,36),(1721,12,12),(61344,12,22),(0x685d8,12,34),(0x18b6d,12,43),(0x1cdf6b,12,49),(0x68856,18,35),(7766,18,43),(0x3a729,18,44),(6525,18,45),(64710,18,52),(87497,19,35),(34086,20,35),(0x8735b,22,35),(0x384ec,22,44),(0x4189d,22,46),(0x2e072,22,48),(0x11fd6d,22,52),(49406,23,45),(0x108608,24,36),(97943,25,44),(46502,26,35),(0x57b5a,28,34),(0x58482,28,36),(62998,28,50),(0x2ca5d,29,35),(0x812cb,32,36),(0x50979,34,35),(0xd1426,34,36),(92532,34,43),(12455,35,43),(0x12c89b,35,44),(0x1f717a,35,46),(0x1982b9,35,48),(0xd7ea7,35,50),(3367,36,38),(0x2a9145,36,49),(0x3408f7,36,50),(0x24801b,36,51),(17062,37,43),(5971,39,45),(19919,39,49),(41555,39,52),(15250,43,48),(0x78358,44,44),(0x132d00,44,46),(0x70e40,44,47),(0x212cc,45,46),(0x19ccf,45,51),(0xa53ee,45,52),(0x3ea3f,47,47),(24460,47,50),(70343,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(47147,![2,2,-4,0,1,3,-1,-2,0,1,-1,1,-2]),(521,![2,22,-20,1,27,-16,-1,1,-18,-18,0,4,40]),(711,![3,-40,-35,6,29,6,32,-6,9,9,5,7,-5]),(1472,![33,-11,-9,11,-14,16,-6,25,11,11,0,-40,29]),(1634,![1,0,-1,0,-25,18,1,-9,20,9,15,4,-40]),(1053,![6,-13,-39,0,8,12,20,14,13,35,-19,-40,3]),(1033,![7,29,28,0,-40,0,-31,24,-17,27,12,-37,16]),(813,![12,18,-1,1,14,-19,-16,0,-18,-18,-3,19,40]),(1994,![18,-12,-40,5,18,15,2,0,9,11,-6,-4,12]),(1606,![24,9,15,4,-25,19,-25,18,2,8,2,-40,21])]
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
theorem conclusion : AffineWireTree.Solves t614 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N614

namespace W113Vega13.C04.N617
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t617
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t617.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x311bf,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201310209020306]⟩,⟨2,0x2cae6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,0x3e0d1,0x1000210101100,[.raw 2 0x1ff775f 24 0x133020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x2f4a1,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310222020c06012f02]⟩,⟨2,24689,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013102]⟩,⟨2,6517,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04012f02]⟩,⟨2,0x21642,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t617.length) := [(13960,0,0),(28893,0,1),(28939,0,2),(28253,0,3),(28149,0,4),(28153,0,5),(28312,0,6),(28476,0,7),(28154,0,8),(28281,0,9),(28258,0,10),(28139,0,11),(28325,0,12),(79348,0,16),(0x6c4a2,0,35),(50412,0,39),(13814,1,1),(27836,1,2),(28446,1,3),(28892,1,4),(28502,1,5),(28315,1,6),(28265,1,7),(28439,1,8),(28482,1,9),(28229,1,10),(28540,1,11),(28586,1,12),(13800,2,2),(28428,2,3),(29130,2,4),(28563,2,5),(28380,2,6),(28539,2,7),(28512,2,8),(28179,2,9),(28345,2,10),(27954,2,11),(28164,2,12),(14181,3,3),(28237,3,4),(28343,3,5),(28415,3,6),(28405,3,7),(28368,3,8),(28411,3,9),(28432,3,10),(28414,3,11),(28361,3,12),(0x157593,3,13),(0x2bdd8,3,16),(0x5a305,3,17),(0x32f8c,3,18),(0x505a2,3,19),(0x6f8a1,3,20),(83114,3,21),(0x111c96,3,22),(0x2bcf7,3,28),(0xe1c52,3,37),(1108,3,39),(13039,4,4),(28374,4,5),(28501,4,6),(27811,4,7),(28394,4,8),(29999,4,9),(28481,4,10),(28391,4,11),(28178,4,12),(0x10e552,4,51),(14101,5,5),(28309,5,6),(28553,5,7),(28231,5,8),(28260,5,9),(28356,5,10),(28470,5,11),(28578,5,12),(14157,6,6),(28458,6,7),(28314,6,8),(28233,6,9),(28401,6,10),(28619,6,11),(28635,6,12),(13826,7,7),(28550,7,8),(28771,7,9),(28414,7,10),(29061,7,11),(28395,7,12),(0x139930,7,50),(0x2d9201,7,51),(14133,8,8),(28294,8,9),(28365,8,10),(28484,8,11),(28637,8,12),(13404,9,9),(28336,9,10),(28293,9,11),(28334,9,12),(0x19d8a,9,43),(14202,10,10),(28637,10,11),(28571,10,12),(0x3506ab,10,34),(0x18868,10,48),(0x1c0a9,10,50),(0x12cfcc,10,51),(0x4ad9e,10,52),(13660,11,11),(27852,11,12),(0x1b23b,11,14),(0x72498,11,22),(0xd9e24,11,28),(0x698fc6,11,35),(91244,11,43),(13858,12,12),(0x241b1,12,43),(0xed531,13,34),(0x56346,13,35),(7222,13,43),(0xe8c9e,13,50),(0x22c71,13,51),(0xc115f,14,35),(0x47ae3,15,51),(0x2791a,16,34),(0x5df23,16,49),(215,19,43),(46188,22,25),(0x10a3c1,22,35),(0x9d081,22,49),(56378,25,28),(0x44d76,28,29),(0x1cc246,29,34),(23622,29,43),(0x140381,29,49),(0xaf77a,29,52),(28907,31,49),(15555,32,36),(0x1e4ee,32,51),(0x3196bd,34,36),(47099,34,43),(0x3db1c,34,44),(46714,34,46),(0x5980f,34,47),(0x2ea86,34,50),(0x1d67bc,35,44),(0x10c064,35,45),(0x698a6,35,49),(0x41075,35,50),(0x36abab,35,51),(0x1e53a2,35,52),(0x1b61b5,36,49),(0x168f03,36,52),(627,39,43),(72322,39,49),(507,43,43),(22440,43,46),(8471,43,48),(16423,43,50),(66386,45,45),(0x14d921,45,47),(0x2cf86,46,50),(0x11f22f,47,47),(0x4a100,49,49),(0x53059,50,52),(0x24e038,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(137,![2,-5,8,0,-40,3,2,-18,3,35,1,16,7]),(572,![1,-7,14,0,18,-8,-10,-13,-8,-11,-10,40,25]),(1495,![15,2,-5,0,7,17,8,-40,17,-14,2,12,-33]),(2862,![5,-1,2,0,36,-4,-11,-3,-4,-40,-4,13,15]),(2103,![40,13,-5,0,-14,3,-18,-1,3,-1,8,4,4]),(71196,![2,-1,1,0,-2,0,4,0,0,-3,-1,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t617 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N617

namespace W113Vega13.C04.N618
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t618
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t618.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4dafe3e394c684,0x1000200110100,[.raw 2 0x1fff5df 14 0x12d0201340131012e020902030a]⟩,⟨2,0xb168801cbc22dc,0x1000210101100,[.raw 2 0x1ff775f 24 0x133020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x141b26dc4b4be6,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201310209020306]⟩,⟨2,0x81dc24ec4c7896,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,0xa1a5f7b58c04a,0x110011000211,[.raw 2 0x35f5ff5 8 0x13102012c020904]⟩,⟨2,0x15245fa85d9244,0x110012000111,[.raw 2 0x35f7fd5 8 0x13102012f020c04]⟩,⟨2,0x1f1126eff65a90,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04012f02]⟩,⟨2,0x58b8fbcf66fab2,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013302]⟩,⟨2,0x7a171ce32b266,0x1001210110100,[.raw 2 0x1f775df 27 0x531142d05250a230a22021d061b02191018040d28150134020304]⟩,⟨2,0x18b851da0bcae0,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013402]⟩,⟨2,0x70ebd883a2e6e4,0x1001010110120,[.raw 2 0x1f775df 25 0xd2b0129072602ac220a1a3c193c183c0d02c5110134020304]⟩,⟨2,0x1b1647b50d1bae,0x110201000110,[.raw 2 0x35fdfd7 13 0x1934012b01261907012e020004]⟩,⟨2,0x3539341f4b2b4,0x110011001211,[.raw 2 0x35f5f75 10 0x131020304012d020904]⟩,⟨2,0x77c0ab09de994,0x110012001111,[.raw 2 0x35f7f55 17 0x13102030419341932192e012b0126190b]⟩,⟨2,0x1ffb6e74496864,0x1110010200111,[.raw 2 0x15f7fd5 25 0xa3405330531052c0a231422021a020f040e020d0f15012f02]⟩,⟨2,0x78b879e315f8f4,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020131020c04]⟩,⟨2,0x964b579e9755c,0x1101211000,[.raw 2 0x3f5dd7f 25 0x12f020a3405330531052c0a231422021a020f040e020d0f15]⟩,⟨2,0x15a5869079076c,0x110201000011,[.raw 2 0x35fdff5 24 0x13402012a0229032614210a1f1e1a66180a140a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t618.length) := [(0x2534da97805220,3,22),(0x1fac9673ea968,3,31),(0x187eee0fb646f14,3,33),(0xd5340383f0ed18,7,28),(0x1a4aedcef06f60,9,43),(0x4ad86ae62b1fc8,11,32),(0x2352caf93ea5154,11,33),(0x1aee6c9d06d1128,11,45),(0xd6d7e06f96bf14,13,35),(0x1d8d1dfcc3db1ae,13,44),(0x1fe041ab4d50f2,13,45),(0x59d0804766f2f0,13,48),(0x106daa020ed6bb8,13,50),(0x3e0fd7b9c104a0,14,14),(0x13df7f3f3f9f77c,15,35),(0x256c3573158fe4,15,44),(0x27ed52bd66fc68,15,49),(0x99bd46e2843ef8,15,51),(0x10874d600df18e,16,49),(0x3d4b9729c179c4c,17,35),(0x55ce9ba0433d10,20,35),(0x322a2fb866cc9c,22,31),(0x316224153319924,22,35),(0x17f355685fb84,22,39),(0xabba519f0f8668,22,46),(0x13afdbc4360f32c,22,49),(0x562e285ce29d08,22,51),(0x34644ad451630c,22,52),(0x5441c0a98ef4dc,24,25),(0x20ac3fad4952640,24,35),(0x82f8d448955680,24,37),(0x3e0db05a3c970,24,39),(0x5e4a0cf17572e4,24,46),(0x195f80d7524bd3e,24,51),(0xe6985e4f847326,24,52),(0x20337da12e95de4,26,34),(0x1da77f0132eab74,26,35),(0x118f8cb83a01bec,28,29),(0x17101dcd83de004,28,34),(0x5163ed773ccc32,28,46),(0xe60256ac223ddc,28,47),(0x1c5dd8e1f518112,28,52),(0x21c474ed43b3390,29,34),(0x1fc02913b95a4d0,29,35),(0x2009fcbc947e5a,29,43),(0x181da9983366d0,29,47),(0xccbb203013780,31,49),(0x17cd16ecf2d2d54,32,51),(0x1a6e916a0cfec,33,35),(0x12fef7c6155746,33,51),(0x2c098b1e130636,34,38),(0xb45cf43c68cea,34,43),(0x711bcd97e8be4,35,38),(0x3679e2fa3dee58,35,41),(0x1a48e54be775b9a,35,45),(0xa71ed4b774417a,37,49),(0x11951fc7a17b7,39,43),(0x1053d33965cc50,39,49),(0xfb1c28a715a4c,42,49),(0x1836eb9496a72,43,46),(0x3be05584ef4ca,43,48),(0xa2fd87516ce3e,43,50),(0x297c4ddbfaa79d,43,52),(0x4980ebcec2169a3,44,44),(0x7b8466d6e5820f,45,45),(0x20531c1217bd3e0,47,47),(0x2a48ed57eb8f4,48,49),(0x36be500078531b1,49,51),(0x40fac15af6d8231,49,52)]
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
theorem conclusion : AffineWireTree.Solves t618 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N618

namespace W113Vega13.C04.N625
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t625
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t625.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x27421c1cff362471dfad2da,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201330131012e06]⟩,⟨2,0x2782fc859a8135a9676c3c0,0x1000110121100,[.raw 2 0x1fd775f 10 0x131012e012c06013302]⟩,⟨2,0x4025ea21f5f6571739fc9e4,0x1020110101100,[.raw 2 0x1fd775f 8 0x135020304013302]⟩,⟨2,0x156291ff8ae374cb936b044,0x1000100110200,[.raw 2 0x1fdf5ff 23 0x12d020539053705340533052f1423061f040e0a030f13]⟩,⟨2,0x2ab896830fd5e96aca93b92,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x132021e381933192e012b32220a1f0c1e021d021a0c105515]⟩,⟨2,0x1aa49f03f750ad92ab94fd0,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310222020c06012f02]⟩,⟨2,0x1f11ad08c4d855013dcd02a,0x1001001210011,[.raw 2 0x1f7ddf5 27 0x5f32052f022b0221121d1419021602121410020d50036417013802]⟩,⟨2,0x394877715d80c460e83eeda,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020131020c04]⟩,⟨2,0x447b26e9d4c01d0cfcfef2,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04012f02]⟩,⟨2,0x14418ec210c529a4c9a3f20,0x110012000111,[.raw 2 0x35f7fd5 8 0x13102012f020c04]⟩,⟨2,0x435309479ce05a1f0aab3a,0x10110201110,[.raw 2 0x3dd7f57 16 0x1370224022302030801340132013106]⟩,⟨2,0x151457a8282e5ef1e13e95c,0x1002001110001,[.raw 2 0x1ffd5fd 12 0x13202013701340131020308]⟩,⟨2,0x1bb4327db415af0bd84c22,0x12010101110,[.raw 2 0x3df7757 10 0x1370223020306013002]⟩,⟨2,0xc401c78172b79078ea0b04,0x121001010011,[.raw 2 0x377ddf5 8 0x133020135020304]⟩,⟨2,0x9a61dedafdcce39d6a53f4,0x121001011011,[.raw 2 0x377dd75 8 0x133020304013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t625.length) := [(0x5a0a56dd882310a5261098,3,16),(0xb69892fce7f6006dd5fdce0,3,26),(0xf4251c0910f41403bb0ffc,3,41),(0x1ddc234e446ef9cd38fe5b0,13,57),(0x238a675e49099cffb5ab604,15,52),(0x541f204653b7ef674b438b4,15,57),(0xec30cd3a7416ac03b455910,16,34),(0x278e4f9619f33e1914321f4,16,57),(0x3a4e7878de860dab92181a8,17,57),(0x1364b378d2196a2d835ce54,18,34),(0x11f80e16b241b222c59a15c,18,44),(0x203fd430b935f91b34a28e,19,43),(0x9304ea793a0f1948ad8b174,20,34),(0x20880c1a22377c41250aea,20,43),(0x2deb10c50933aec3f539f6,21,43),(0x61ad643c752b723187cfb2c,21,57),(0x2f6bef953941cab4141d14,22,22),(0x164ae3de812e8df0ec43aec,22,46),(0x3fc47dd55f4134e1379a9f8,23,36),(0x2f9414d177e9c3cd74ba66,23,43),(0x9628cb33826cf9f8cc80fe,23,44),(0x4a9b183c3d6a2327f34d2a4,23,50),(0x1b72a19c633948d6d8e97ae,23,53),(0x141265602273123f4d924468,24,35),(0x273fd284dc6c2156e4e0372,25,50),(0x13cc8ca66d968d63df7dafe,25,53),(0x2fcf885405250b050c3fd3c,25,54),(0x2668d4920ec58cb54c4a4fe,25,57),(0x644223a858e7886076eb160,26,36),(0x20f94a8add219c68e7931b8,28,29),(0x235c4d623cf517dc1519d74,28,34),(0x5d4a866e6c2a0d30ebdcdb4,28,36),(0x457a9820a3d386954b9cc46,28,52),(0x2aa15b9a77485bdbfb3735c,29,29),(0x2bf2b512b766b854c20b94,29,31),(0xab10440eb21246e27a064c,29,34),(0x78a870cdccaa5347fd3dd0,29,35),(0x23b8964937a99641f6f6f2,29,43),(0x2b35f1f2ba2aec6c42808c0,29,49),(0x381316e8adaefd8f625398,31,44),(0x15af5732280c227be20e81e,31,47),(0x4d87ef73319907fe86e72b8,32,36),(0x62afa3ccd67512f14b247c,32,47),(0x2c117e23d249924dd040f82,32,56),(0x442abe8c49a9c8c4411e84,32,57),(0x13857b36789397f882ef2b8,33,34),(0x1999d96a98add0863a1506c,33,57),(0xa0b9e26388bf6eea55f3e02,34,52),(0x168a2b52588a138df8ccb9c,35,39),(0xe8700f36d57ff8ad1da6ec,35,41),(0x28c5aac25a9e285c9652a70,35,48),(0x5982160fd93a5d347dc412,38,56),(0xd64e95a0d0f7e28b5c8fe,39,43),(0x2e10d28a1a96269a233ebe,39,53),(0x13cd801e555f7c4637a644,39,55),(0x7c2932e529171abb1939f7,39,56),(0x3b3bead8a8edccd42f447d1,40,40),(0xa1f7ab199b6503e43861e2,40,45),(0x5bd6bcdeb24d395f0547e,41,43),(0x44c1063c2a133c6f6db2e,42,50),(0x3b973ac9fa0a54d74997f,43,43),(0x118f773e691bba9fd48ceb5,43,44),(0x3f8df5493984be80e23188,43,45),(0x1269276d3f91a51cc3c9575,43,48),(0x184293105f7f417ae28c48,43,50),(0x78eef3e49a5904967b4998b,44,44),(0xca698bde7a23a79403291d7,44,56),(0x15eb92e484c6a3eeb537d04b,45,56),(0x1c78303775f622510ec96523,47,47),(0x6fb992fd1bfc7699d1bbaf9,47,55),(0x2963ba56c8ff5008f0f8c00,47,56),(0x129110fab0914e4db70d36d7,48,50),(0xe6be6fe8cac38bf724605b1,49,55),(0x13d0def3e18e8dfdc5052e4,52,52),(0xd26be0f086793dfaa957e8,52,56),(0x23e69e27fb53f5fd6470b5d,53,53),(0x72c4769eee5519cb7d963b9,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t625 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N625

namespace W113Vega13.C04.N626
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t626
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t626.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1e74b,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,33173,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201310209020306]⟩,⟨2,36936,0x1020110100100,[.raw 2 0x1fd77df 8 0x135020133020304]⟩,⟨2,0x36704,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201330131012e06]⟩,⟨2,26030,0x1000100120100,[.raw 2 0x1fdf7df 12 0x12d0201330131012e020308]⟩,⟨2,37237,0x1000110121100,[.raw 2 0x1fd775f 10 0x131012e012c06013302]⟩,⟨2,38568,0x1001001210011,[.raw 2 0x1f7ddf5 29 0x19392d32052f192c022b0221081d14190c160c120c0d1e036419013802]⟩,⟨2,0x1c9e5,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020131020c04]⟩,⟨2,14610,0x1101211000,[.raw 2 0x3f5dd7f 10 0x12f0201310222020c06]⟩,⟨2,32001,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013102]⟩,⟨2,65780,0x110012000111,[.raw 2 0x35f7fd5 8 0x13102012f020c04]⟩,⟨2,8688,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04012f02]⟩,⟨2,0x23fc8,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310222020c06012f02]⟩,⟨2,20792,0x110110201110,[.raw 2 0x35d7f57 25 0x1e381933192e012b32220a1f0c1e021d021a0c105515013202]⟩,⟨2,41308,0x121001010011,[.raw 2 0x377ddf5 8 0x133020135020304]⟩,⟨2,32530,0x121001011011,[.raw 2 0x377dd75 8 0x133020304013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t626.length) := [(1313,0,0),(1336,0,1),(2263,0,2),(2420,0,3),(2206,0,4),(2479,0,5),(2638,0,6),(2392,0,7),(1020,0,8),(3151,0,9),(2628,0,10),(2900,0,11),(2982,0,12),(0x11c2a8,0,57),(1292,1,1),(2123,1,2),(2502,1,3),(1470,1,4),(2721,1,5),(2896,1,6),(2116,1,7),(1676,1,8),(3527,1,9),(2738,1,10),(3118,1,11),(2174,1,12),(1338,2,2),(2541,2,3),(1719,2,4),(2208,2,5),(2411,2,6),(3081,2,7),(2913,2,8),(1956,2,9),(2545,2,10),(2265,2,11),(3183,2,12),(1122,3,3),(2452,3,4),(2250,3,5),(2167,3,6),(2192,3,7),(2242,3,8),(2183,3,9),(2192,3,10),(2184,3,11),(2206,3,12),(0x1bca4,3,20),(0x421981,3,34),(0x242d2,3,43),(0x34061e,3,44),(0x567e64,3,46),(0x193df,3,47),(0x55d76,3,48),(0x162343,3,52),(0x1421ef,3,56),(0x605ab,3,57),(1433,4,4),(2653,4,5),(2759,4,6),(2478,4,7),(2595,4,8),(2069,4,9),(2296,4,10),(2168,4,11),(2326,4,12),(1170,5,5),(2095,5,6),(2104,5,7),(2371,5,8),(2256,5,9),(2149,5,10),(2170,5,11),(2050,5,12),(993,6,6),(2359,6,7),(2597,6,8),(1760,6,9),(2038,6,10),(1698,6,11),(2181,6,12),(1767,7,7),(1638,7,8),(1565,7,9),(2164,7,10),(1052,7,11),(3154,7,12),(0xbe84b,7,34),(2089,8,8),(1188,8,9),(1796,8,10),(1869,8,11),(1220,8,12),(1837,9,9),(2559,9,10),(3291,9,11),(1821,9,12),(1162,10,10),(2416,10,11),(2266,10,12),(1735,11,11),(1768,11,12),(1733,12,12),(0x20805,12,43),(78924,13,34),(1138,14,43),(0x27142,16,49),(0xcbef5,22,35),(0xd5136,22,49),(0x10d072,24,36),(6979,24,43),(0x188f7,25,54),(0x36897,26,57),(0x3e3e4,29,35),(0x380ed,31,34),(12053,31,51),(0x261e4,31,54),(40944,34,38),(0xc6f26,34,45),(0x9efcd,34,49),(0x360c9,34,50),(0x1b3e86,34,53),(0x1430f9,34,55),(0x55677,35,36),(0x133beb,35,44),(0x1b8196,35,48),(0xbb595,35,52),(0xcb99e,35,53),(0x16fdc3,36,47),(0x22fe21,36,49),(0x9d839,36,50),(0x192ce1,36,51),(0x22457b,36,56),(875,39,43),(3816,43,43),(60696,43,46),(47382,43,48),(83250,43,50),(58461,43,52),(29114,43,53),(67277,43,56),(0x2cf79,44,50),(0x6a785,44,56),(0x25d116,46,50),(0x43bc6,46,54),(0x35cd4,46,56),(0x94462,47,50),(0x991fd,47,56),(0x28b99,48,57),(0x59758,49,53),(0x560c8,49,57),(0x2fc2f,50,50),(0xa0586,50,52),(0x168185,52,54),(0x13d7af,52,56),(0x70964,55,56),(1984,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2396,![15,16,-13,0,3,4,0,10,-40,18,6,1,12]),(1016,![2,1,-1,0,21,-2,0,-34,17,-40,-8,30,11]),(1830,![40,22,-12,0,10,-12,-28,14,9,-5,2,-13,17]),(479,![17,19,-13,0,-13,-1,-11,-28,-11,37,9,40,-17]),(1084,![37,-12,24,0,0,-8,-8,-12,-20,-16,0,28,40]),(1176,![30,36,-27,0,-2,-2,-2,-24,11,5,3,40,-30]),(51651,![2,4,-3,0,2,-1,-2,1,-2,-3,3,4,1]),(227,![1,15,-17,0,13,2,-6,35,28,-18,-3,-40,-21]),(1003,![21,-12,20,0,-11,-12,-12,37,-22,0,7,-19,40])]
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
theorem conclusion : AffineWireTree.Solves t626 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N626

namespace W113Vega13.C04.N627
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t627
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t627.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x70531,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201310209020306]⟩,⟨2,0x79488bd,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,0xc9799d8,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201330131012e06]⟩,⟨2,0x2873ace,0x1000110121100,[.raw 2 0x1fd775f 10 0x131012e012c06013302]⟩,⟨2,0x27b5866,0x1001102110000,[.raw 2 0x1f5f5ff 15 0x138012f012d012502090131020304]⟩,⟨2,0x238c808,0x1001001010021,[.raw 2 0x1f7ddfd 14 0x13802013702240223020b02030a]⟩,⟨2,0x1ad27b5,0x1010010200111,[.raw 2 0x1df7fd5 16 0x13801350131022202030a012f020b04]⟩,⟨2,0x87c2478,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310222020c06012f02]⟩,⟨2,0x751814a,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020131020c04]⟩,⟨2,0x12491a1,0x2010110101100,[.raw 2 0x3dd775f 10 0x1350203040138020b04]⟩,⟨2,0x40fee8b,0x110012000111,[.raw 2 0x35f7fd5 31 0x1310201c83864351934193201c82f0127042632241e121e1001fa0302c517]⟩,⟨2,0xae52ea,0x110012001111,[.raw 2 0x35f7f55 15 0x1310203040138012f012d01250209]⟩,⟨2,0x19eeba,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04012f02]⟩,⟨2,0x1c327b5,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x138020135020b020306]⟩,⟨2,0x62b4f75,0x121001010011,[.raw 2 0x377ddf5 8 0x133020135020304]⟩,⟨2,0xc6408e,0x110110201110,[.raw 2 0x35d7f57 14 0x13702240223020b02030a013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t627.length) := [(0xf8155,0,0),(0x1effce,0,1),(0x1f0544,0,2),(0x1f0483,0,3),(0x1f0576,0,4),(0x1f0507,0,5),(0x1f0535,0,6),(0x1f06f1,0,7),(0x1f090c,0,8),(0x1f0040,0,9),(0x1f042e,0,10),(0x1f01cf,0,11),(0x1f03b5,0,12),(0x1c2a1d67,0,16),(0xf302cc7d,0,35),(0xf8260,1,1),(0x1f0a36,1,2),(0x1f03ed,1,3),(0x1f028d,1,4),(0x1f041e,1,5),(0x1f0410,1,6),(0x1f06f3,1,7),(0x1f0845,1,8),(0x1f0043,1,9),(0x1f0274,1,10),(0x1efe2d,1,11),(0x1f028f,1,12),(0xf833c,2,2),(0x1f0437,2,3),(0x1f0145,2,4),(0x1f02c4,2,5),(0x1f02e8,2,6),(0x1f0509,2,7),(0x1efe85,2,8),(0x1f0899,2,9),(0x1f04b2,2,10),(0x1f0241,2,11),(0x1f067f,2,12),(0xf8235,3,3),(0x1f04a9,3,4),(0x1f0469,3,5),(0x1f0461,3,6),(0x1f0487,3,7),(0x1f0473,3,8),(0x1f0466,3,9),(0x1f0468,3,10),(0x1f045b,3,11),(0x1f046e,3,12),(0x2d289d51,3,16),(0x9411042,3,19),(0x372dc439,3,24),(0xb41d089,3,25),(0x1682ca85,3,30),(0x69987e4d,3,34),(0x2e08005b,3,36),(0x2443c9a,3,43),(0x5ae97bf8,3,44),(0x20a5df7b,3,45),(0x1fdbead2,3,52),(0xf83f9,4,4),(0x1f04ce,4,5),(0x1f04e6,4,6),(0x1efffc,4,7),(0x1f068a,4,8),(0x1f01e6,4,9),(0x1f04c1,4,10),(0x1f0af2,4,11),(0x1f03c8,4,12),(0xf8282,5,5),(0x1f04cb,5,6),(0x1f03cd,5,7),(0x1f024a,5,8),(0x1f068f,5,9),(0x1f0475,5,10),(0x1f051c,5,11),(0x1f0519,5,12),(0xf8259,6,6),(0x1f038d,6,7),(0x1f02a2,6,8),(0x1f05fb,6,9),(0x1f049f,6,10),(0x1f0596,6,11),(0x1f0511,6,12),(0xf856d,7,7),(0x1efcfc,7,8),(0x1f0a9c,7,9),(0x1f0625,7,10),(0x1efe48,7,11),(0x1f07da,7,12),(0xf8354,8,8),(0x1f06d6,8,9),(0x1f04c7,8,10),(0x1f0ee8,8,11),(0x1f0296,8,12),(0xf8068,9,9),(0x1f0409,9,10),(0x1efda8,9,11),(0x1f0258,9,12),(0xf825d,10,10),(0x1f0245,10,11),(0x1f0519,10,12),(0xbf4f7ab7,10,34),(0x34df2c06,10,49),(0xf84ac,11,11),(0x1f0160,11,12),(0xf82d5,12,12),(0x321e62b4,12,34),(0xf5e388a,13,34),(0x148f16d,13,54),(0x9e3c44,14,43),(0x1e2bab40,16,49),(0xa7f031,18,43),(0x78cfae7,22,34),(0x17fcca6a,22,49),(0x1c4779ba,24,35),(0x35ed9592,24,36),(0x11b2fb,24,43),(0xd0dd4e,24,44),(0x3de1e8c,24,53),(0x6e76a1f,28,46),(0x1ff2ed8,31,34),(0x11253386,31,51),(0x880e6360,34,36),(0x3d5524d1,34,37),(0x35e1db63,34,49),(0xb91aa8,34,50),(0x51f50a5d,34,53),(0x14928009,34,56),(0x28bee93a,35,40),(0x1361a84,35,43),(0xd0da7f2,35,50),(0x8bcb1a37,35,52),(0x5f3d81e,35,54),(0x4a6683e2,35,55),(0x6a7665f6,35,56),(0x10eb84c6,36,40),(0xffea423,36,47),(0x3d55d581,36,50),(0x162426e6,36,51),(0xbe35ea2,36,54),(0x199d7,39,43),(0x253e0f,43,43),(0x1b74b7a,43,46),(0x16f7108,43,50),(0x7a3df39,43,52),(0x48c8992,43,53),(0x2b487548,46,50),(0x78a0558,46,54),(0x5544a5d7,49,53),(0xc2402cc2,49,56),(0x30147f10,50,52),(0xf913a98,51,56),(0x3cd3322a,52,54),(0xd31d7a4,54,56),(0x877856d,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x58855,![3,21,-7,0,-29,-1,-7,25,1,40,-7,-29,-9]),(0x9cf587,![0,3,0,0,0,0,0,-4,3,1,-3,2,-4]),(0x67a47e,![0,1,-4,0,-1,1,1,2,1,3,3,-4,-3]),(0x8157def,![4,2,-3,0,2,-2,-2,1,-2,0,1,0,4]),(0x226c2,![40,18,-31,0,20,-17,-18,11,-15,0,6,4,39]),(0x1075ab,![9,-15,-24,0,11,10,9,-11,10,0,10,40,-17]),(0x2a7d0b,![16,19,16,0,-17,-20,-13,12,20,-18,13,13,-17]),(0xd8ece,![22,23,-28,0,-1,2,2,22,26,9,2,-27,-40]),(0xd4dcf,![31,34,-25,0,-5,-10,-10,-16,-35,40,8,29,12]),(0x13d892,![0,2,20,0,-23,3,2,40,-39,13,10,-39,15]),(0x2853cd,![11,22,29,0,-30,-3,-1,17,-8,-40,29,40,-31])]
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
theorem conclusion : AffineWireTree.Solves t627 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N627

namespace W113Vega13.C04.N628
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t628
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t628.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x35512,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201330131012e06]⟩,⟨2,0x24cb5,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,72961,0x1000110121100,[.raw 2 0x1fd775f 10 0x131012e012c06013302]⟩,⟨2,78164,0x1110010200111,[.raw 2 0x15f7fd5 32 0x7d374b364b3501fa317d30062b0129039022281646100a0e140d02f719012f02]⟩,⟨2,0x32874,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013102]⟩,⟨2,35492,0x1102111000,[.raw 2 0x3f5f57f 35 0x12f0209fb3709c935342b022a142103fe1f141714150a101e0f04880e04880d14a819]⟩,⟨2,77997,0x1110012000111,[.raw 2 0x15f7fd5 35 0x9fb3709c935342b022a142103fe1f141714150a101e0f04880e04880d14a819012f02]⟩,⟨2,9584,0x1020110101100,[.raw 2 0x1fd775f 8 0x135020304013302]⟩,⟨2,14768,0x110012000111,[.raw 2 0x35f7fd5 8 0x13102012f020c04]⟩,⟨2,0x20f3d,0x121001010011,[.raw 2 0x377ddf5 8 0x133020135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t628.length) := [(2595,0,0),(5221,0,1),(6214,0,2),(5657,0,3),(5264,0,4),(6046,0,5),(6002,0,6),(5429,0,7),(5404,0,8),(6314,0,9),(5845,0,10),(5694,0,11),(5518,0,12),(2776,1,1),(6803,1,2),(5624,1,3),(4591,1,4),(5853,1,5),(5751,1,6),(5322,1,7),(5349,1,8),(5937,1,9),(5730,1,10),(6027,1,11),(5873,1,12),(2305,2,2),(5763,2,3),(6152,2,4),(5553,2,5),(5535,2,6),(5713,2,7),(6086,2,8),(5544,2,9),(5447,2,10),(5208,2,11),(5340,2,12),(0x764df2,3,3),(5728,3,4),(5662,3,5),(5731,3,6),(5738,3,7),(5669,3,8),(5732,3,9),(5730,3,10),(5718,3,11),(0x174cf3,3,12),(0xa6ab0,3,13),(0xdd063,3,22),(0xc11b53,3,36),(0x1cc11,3,43),(0x35d49c,3,46),(0x2ad0b5,3,48),(0x2f4b6c,3,52),(0x300784,3,53),(0x170b90,3,54),(0x10656c,3,55),(2771,4,4),(5945,4,5),(5940,4,6),(5723,4,7),(5763,4,8),(5616,4,9),(6017,4,10),(6148,4,11),(5772,4,12),(2696,5,5),(5602,5,6),(6118,5,7),(5741,5,8),(5452,5,9),(5579,5,10),(5655,5,11),(5885,5,12),(2801,6,6),(5832,6,7),(5637,6,8),(5536,6,9),(5697,6,10),(5724,6,11),(5979,6,12),(2434,7,7),(5523,7,8),(5721,7,9),(6078,7,10),(5757,7,11),(5565,7,12),(0x122339,7,52),(2902,8,8),(5286,8,9),(5895,8,10),(5985,8,11),(5710,8,12),(3159,9,9),(5487,9,10),(5992,9,11),(6296,9,12),(2804,10,10),(5523,10,11),(5679,10,12),(0x13af8e,10,55),(2791,11,11),(5232,11,12),(2613,12,12),(15982,12,43),(0x2b6ca,13,55),(86178,14,55),(10392,17,43),(1631,18,43),(5874,20,43),(0x1c74eb,22,35),(17921,22,43),(93846,22,46),(0x3f1f1,22,49),(15804,22,54),(0x9fb34,24,36),(23202,24,43),(0x5bfab,24,53),(39160,25,49),(0x3486b,25,50),(14535,25,51),(0x1b099,25,54),(0x1962ab,29,34),(0x56ef2,29,51),(0x1ea620,31,34),(0xb1c9d,31,47),(0x3338d,31,49),(0x22435,32,47),(0x4a1bd8,34,36),(24157,34,38),(0x11991b,34,45),(0x3d942,34,47),(0xb1a9c,34,48),(0x198e0e,34,52),(0x18b9b5,34,53),(4646,35,39),(0x1d6244,35,46),(0x6fab0,35,48),(0xae696,35,50),(0x29b6d1,35,52),(0x21b7ed,36,47),(0x53ecc7,36,49),(471,38,43),(17320,38,55),(1562,39,43),(21456,39,49),(20298,39,54),(9032,43,44),(325,43,50),(73537,43,52),(43469,43,55),(0x4f403,44,53),(0x105f84,44,55),(0x3e3b4,45,45),(0xbf877,46,50),(0x399a5,46,51),(0x4fe87,46,52),(0xc20fa,46,54),(0x1002b4,47,47),(0x179c46,47,52),(75530,47,53),(0x5175b,51,55),(0xae2b1,52,54),(0x12683e,52,55),(0x19fb5,54,55),(92060,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(748,![25,40,-37,0,28,-14,-10,15,11,-7,-13,-18,-7]),(488,![14,11,-5,0,-16,-2,2,-3,-21,40,-8,1,14]),(78,![11,6,-10,0,8,10,-10,-40,-14,-12,16,8,8]),(494,![26,-5,15,0,-3,-20,-16,21,-6,-25,-5,25,40])]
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
theorem conclusion : AffineWireTree.Solves t628 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N628

namespace W113Vega13.C04.N629
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t629
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t629.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2dc80,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201330131012e06]⟩,⟨2,11604,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201310209020306]⟩,⟨2,0x30ebe,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,22245,0x1000110120100,[.raw 2 0x1fd77df 12 0x131012e012d060133020304]⟩,⟨2,9283,0x1000110121100,[.raw 2 0x1fd775f 10 0x131012e012c06013302]⟩,⟨2,20654,0x1001210111000,[.raw 2 0x1f7757f 12 0x12e02013601350133020008]⟩,⟨2,3820,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04012f02]⟩,⟨2,0x1acc4,0x110201000110,[.raw 2 0x35fdfd7 12 0x1360135013306012e020004]⟩,⟨2,4766,0x110102001110,[.raw 2 0x35dff57 12 0x136020a0401320131012e06]⟩,⟨2,0x1e322,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020131020c04]⟩,⟨2,32310,0x1020110100100,[.raw 2 0x1fd77df 8 0x135020133020304]⟩,⟨2,37580,0x1020110101100,[.raw 2 0x1fd775f 8 0x135020304013302]⟩,⟨2,0x19680,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310222020c06012f02]⟩,⟨2,11761,0x110012000111,[.raw 2 0x35f7fd5 8 0x13102012f020c04]⟩,⟨2,0x1d6f5,0x121001010011,[.raw 2 0x377ddf5 8 0x133020135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t629.length) := [(7555,0,0),(14655,0,1),(15090,0,2),(14719,0,3),(14629,0,4),(14504,0,5),(14483,0,6),(14466,0,7),(14765,0,8),(14903,0,9),(14801,0,10),(14856,0,11),(14835,0,12),(0x11c8b1,0,52),(7441,1,1),(14519,1,2),(14757,1,3),(14482,1,4),(14889,1,5),(14854,1,6),(14811,1,7),(14844,1,8),(14846,1,9),(14770,1,10),(14541,1,11),(14360,1,12),(7943,2,2),(14744,2,3),(14487,2,4),(14302,2,5),(14289,2,6),(14302,2,7),(14305,2,8),(14973,2,9),(14569,2,10),(14852,2,11),(15457,2,12),(7330,3,3),(14744,3,4),(14702,3,5),(14737,3,6),(14747,3,7),(14703,3,8),(14711,3,9),(14697,3,10),(14712,3,11),(14744,3,12),(0xea4bc,3,15),(96458,3,16),(0x758dd,3,23),(83176,3,25),(0x422769,3,36),(93195,3,44),(0x348d5,3,46),(0x1085cd,3,48),(0xc1891,3,52),(0xa7a18,3,54),(7029,4,4),(15063,4,5),(15072,4,6),(15001,4,7),(15154,4,8),(15126,4,9),(14838,4,10),(14015,4,11),(14084,4,12),(7393,5,5),(14877,5,6),(14869,5,7),(14657,5,8),(14445,5,9),(14707,5,10),(14888,5,11),(14683,5,12),(7425,6,6),(14848,6,7),(14681,6,8),(14451,6,9),(14694,6,10),(14855,6,11),(14700,6,12),(7494,7,7),(14843,7,8),(14359,7,9),(14749,7,10),(14718,7,11),(14653,7,12),(0xb4779,7,50),(7443,8,8),(14375,8,9),(14864,8,10),(14979,8,11),(14664,8,12),(7354,9,9),(14572,9,10),(15251,9,11),(15186,9,12),(7415,10,10),(14799,10,11),(14626,10,12),(0xb8a3f,10,54),(7118,11,11),(14273,11,12),(7437,12,12),(0x3b9812,12,35),(0x4e8a4,13,35),(0x44b7b,15,34),(40834,15,50),(88429,22,22),(0xd22c4,22,35),(12531,22,43),(0xc40e0,22,49),(54557,22,54),(0xa71cf,24,34),(87688,24,36),(0x40eba,24,50),(0x4f126,24,53),(0x3ea1f,24,54),(0x7eb31,27,34),(0x82206,28,34),(0x1b7f3,28,47),(0x2eb77,28,54),(0x53b6b,29,34),(0x3f68c,29,49),(0x2ef2c,30,34),(0x2f806,31,34),(0x1b9ab,31,47),(0x87ce5,32,34),(30108,32,36),(11917,32,47),(0x1c13c,32,54),(0x30b0b,34,34),(0x4901bc,34,36),(0xa33f2,34,53),(0x47331,35,36),(0xe1dce,35,46),(0x92c2c,35,48),(0xa5987,35,52),(0x4d042,35,53),(0x170255,36,47),(0x4b72d4,36,49),(0x1488e6,36,51),(0x7311c,37,49),(0x1adce,40,52),(8309,43,50),(58098,43,52),(14662,43,53),(63590,43,54),(0xadf14,44,44),(0x69e7a,44,52),(0x6012c,45,50),(0x2711d,45,53),(0x789fd,46,47),(0xddd3f,47,47),(0xc4b68,49,50),(0xcd5c0,49,52),(0xc18f0,49,53),(0x1b1268,49,54),(0x5cc8f,50,52),(0x76813,51,51),(0xae284,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(17554,![0,1,-1,0,4,-1,-1,-1,-2,-3,0,3,2]),(592,![0,12,-7,0,40,-11,-11,-7,-15,-25,-3,34,24]),(38,![15,-10,40,0,-12,-14,-14,-17,-12,15,-5,3,22]),(15362,![4,1,-1,0,0,-2,-2,-1,3,1,2,2,-2]),(395,![40,7,-10,0,2,-16,-16,-13,27,10,21,18,-25]),(816,![8,-30,16,0,9,-10,-10,30,32,-40,23,-23,18])]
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
theorem conclusion : AffineWireTree.Solves t629 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N629

namespace W113Vega13.C04.N632
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t632.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2afc0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,0x25fb9,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201330131012e06]⟩,⟨2,47414,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04012f02]⟩,⟨2,60086,0x1000110121100,[.raw 2 0x1fd775f 10 0x131012e012c06013302]⟩,⟨2,59801,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013102]⟩,⟨2,0x24073,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020131020c04]⟩,⟨2,5623,0x1110210000111,[.raw 2 0x15f7fd5 12 0x13601340131022408012f02]⟩,⟨2,25100,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310222020c06012f02]⟩,⟨2,62732,0x110012000111,[.raw 2 0x35f7fd5 8 0x13102012f020c04]⟩,⟨2,64129,0x1010010200111,[.raw 2 0x1df7fd5 14 0x136022402230601340131012f06]⟩,⟨2,10811,0x101001210011,[.raw 2 0x377ddf5 21 0x193519311930192f012b0129322332223211013702]⟩,⟨2,0x2d304,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t632.length) := [(3739,0,0),(8517,0,1),(10055,0,2),(9089,0,3),(9502,0,4),(9318,0,5),(9335,0,6),(8108,0,7),(9298,0,8),(8826,0,9),(8632,0,10),(9752,0,11),(8217,0,12),(43466,0,16),(0x1268ca,0,35),(0x255101,0,36),(3680,1,1),(8416,1,2),(9222,1,3),(9811,1,4),(9572,1,5),(9705,1,6),(8511,1,7),(9614,1,8),(9272,1,9),(9113,1,10),(9843,1,11),(8414,1,12),(3523,2,2),(9558,2,3),(8997,2,4),(9967,2,5),(9034,2,6),(9199,2,7),(10017,2,8),(9919,2,9),(9927,2,10),(8867,2,11),(8830,2,12),(3822,3,3),(8585,3,4),(8513,3,5),(10338,3,6),(9353,3,7),(8505,3,8),(8853,3,9),(9869,3,10),(9435,3,11),(8688,3,12),(0xff1ed,3,46),(89087,3,55),(4692,4,4),(8700,4,5),(9075,4,6),(9784,4,7),(8666,4,8),(8794,4,9),(9906,4,10),(9014,4,11),(9295,4,12),(4234,5,5),(9524,5,6),(9362,5,7),(8459,5,8),(8880,5,9),(8857,5,10),(9015,5,11),(9438,5,12),(3946,6,6),(9063,6,7),(9529,6,8),(9358,6,9),(8362,6,10),(8560,6,11),(9723,6,12),(4352,7,7),(9364,7,8),(8920,7,9),(9140,7,10),(9648,7,11),(8657,7,12),(0x1e562,7,50),(4225,8,8),(8842,8,9),(8859,8,10),(9021,8,11),(9443,8,12),(4488,9,9),(8641,9,10),(9173,9,11),(9139,9,12),(4120,10,10),(9168,10,11),(9803,10,12),(0x15fa1f,10,53),(4308,11,11),(9755,11,12),(40098,11,35),(4071,12,12),(0x4f6f3,13,50),(0x71385,13,53),(0xd1782,15,36),(52715,15,50),(0x20e6d,16,49),(769,16,53),(75083,16,54),(14245,18,43),(0x320c8,18,53),(0x483de,22,49),(0x2be19,24,36),(0x3cf12,25,34),(88433,25,49),(0xa5d26,28,36),(0xf6a0b,29,34),(0x28035,30,34),(37969,30,50),(8227,31,43),(0x44853,31,47),(0x2b0ca,32,53),(99553,34,34),(1478,34,39),(24739,34,43),(0xb18b6,34,46),(0x279b52,34,47),(0x3fc2e2,34,49),(36684,35,43),(0x8f1ac,35,44),(0xf0c7e,35,46),(0xbc58d,35,48),(0x19e60c,35,50),(0x49969b,35,52),(0x28401e,35,53),(0x21dc7f,35,54),(0x5c2025,35,55),(0xc98c6,36,46),(0x23dbdd,36,49),(0x208c85,36,53),(0x20b0a1,36,55),(1335,39,43),(4211,39,47),(41110,39,49),(85,41,49),(16140,41,53),(10673,42,47),(1158,43,43),(6621,43,47),(23248,43,50),(23752,43,55),(0x2a1fc,44,44),(0xe956f,44,52),(0x26db5,44,55),(55501,45,45),(88931,45,52),(59990,46,46),(0x7b84c,46,50),(0x22533,46,54),(0x2d09b,46,55),(0xecb8d,47,47),(0x60952,47,50),(0x5d5ff,47,53),(0x686a9,50,51),(0x24a04,52,53),(0x59321,52,54),(0x484d6,54,54),(0x52139,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(337,![0,10,15,-1,-40,8,7,-20,8,15,-21,-11,-10]),(1101,![10,1,-40,-8,-13,18,7,0,18,16,36,-3,-22]),(1058,![40,33,-11,14,-11,-5,-24,23,-5,6,-3,-27,31]),(12495,![1,0,1,2,-1,-1,-1,-4,-1,-1,3,2,2]),(2578,![14,9,12,-40,-15,-24,32,15,-24,-7,17,2,0])]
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
theorem conclusion : AffineWireTree.Solves t632 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N632

namespace W113Vega13.C04.N633
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t633
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t633.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x37f49,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,95852,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201330131012e06]⟩,⟨2,11855,0x1000110121100,[.raw 2 0x1fd775f 10 0x131012e012c06013302]⟩,⟨2,40065,0x111001020011,[.raw 2 0x357dff5 10 0x133020131012e012c06]⟩,⟨2,4717,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310222020c06012f02]⟩,⟨2,58056,0x1112010000111,[.raw 2 0x15f7fd5 10 0x1360134013106012f02]⟩,⟨2,6521,0x2101111000,[.raw 2 0x3fdd57f 10 0x12f0201360134013106]⟩,⟨2,6041,0x1201111000,[.raw 2 0x3f7d57f 12 0x12f02013601340131022408]⟩,⟨2,71165,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020131020c04]⟩,⟨2,11994,0x1101211000,[.raw 2 0x3f5dd7f 10 0x12f0201310222020c06]⟩,⟨2,0x1ae9f,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013102]⟩,⟨2,9513,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1360201340131012f06]⟩,⟨2,39295,0x1110210000111,[.raw 2 0x15f7fd5 12 0x13601340131022408012f02]⟩,⟨2,49322,0x110012000111,[.raw 2 0x35f7fd5 8 0x13102012f020c04]⟩,⟨2,17992,0x1010110101120,[.raw 2 0x1dd775f 21 0x1936192e012b012764243223320a32033211013702]⟩,⟨2,57747,0x101001020011,[.raw 2 0x377dff5 12 0x137020131012e012c020a08]⟩,⟨2,0x2432a,0x101001010021,[.raw 2 0x377ddfd 21 0x137021936192e012b012764243223320a32033211]⟩,⟨2,32167,0x1010010200111,[.raw 2 0x1df7fd5 14 0x136022402230601340131012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t633.length) := [(1541,0,0),(3118,0,1),(2478,0,2),(2458,0,3),(2303,0,4),(2400,0,5),(2819,0,6),(2685,0,7),(2727,0,8),(2678,0,9),(3044,0,10),(2522,0,11),(2685,0,12),(0x20139,0,55),(1685,1,1),(2364,1,2),(2528,1,3),(3025,1,4),(2110,1,5),(2257,1,6),(2479,1,7),(2542,1,8),(2521,1,9),(2320,1,10),(2746,1,11),(2689,1,12),(1892,2,2),(2571,2,3),(3161,2,4),(2073,2,5),(2666,2,6),(2421,2,7),(2000,2,8),(1997,2,9),(1728,2,10),(2622,2,11),(3129,2,12),(1380,3,3),(2685,3,4),(2812,3,5),(2572,3,6),(2655,3,7),(2704,3,8),(2746,3,9),(2552,3,10),(2740,3,11),(2607,3,12),(0xd573f,3,13),(0x32c288,3,35),(0x2ecc62,3,36),(26997,3,43),(0x22881c,3,44),(0x183867,3,46),(0x3cc200,3,52),(0x6f113,3,53),(1395,4,4),(2475,4,5),(2311,4,6),(2514,4,7),(2457,4,8),(2495,4,9),(2001,4,10),(2661,4,11),(2846,4,12),(1712,5,5),(2632,5,6),(2911,5,7),(3014,5,8),(3099,5,9),(3122,5,10),(2533,5,11),(2297,5,12),(1643,6,6),(2640,6,7),(2677,6,8),(2618,6,9),(3217,6,10),(2733,6,11),(2524,6,12),(1454,7,7),(2737,7,8),(2800,7,9),(2761,7,10),(2335,7,11),(2896,7,12),(0x248e79,7,34),(1494,8,8),(2997,8,9),(3141,8,10),(2722,8,11),(2277,8,12),(1500,9,9),(3110,9,10),(2612,9,11),(2344,9,12),(1989,10,10),(2692,10,11),(1919,10,12),(0x214030,10,34),(0x75a84,10,50),(0xc736b,10,53),(1578,11,11),(2227,11,12),(0x3c7d36,11,36),(1912,12,12),(0x6685a,13,50),(0x2955d,13,53),(0x1961e,14,54),(0x631fe,15,36),(0x9f57b,16,49),(0x6c426,18,35),(2578,18,43),(75609,22,22),(0x128c05,22,35),(74404,22,46),(0x5cb4c,23,36),(0x4a9c2,24,36),(0x247c6,28,35),(0xc6e37,28,36),(38914,28,46),(0xb2693,29,34),(38000,30,34),(0x266cf,31,34),(0x1a058,31,35),(0xc089a,31,36),(0xc2125,31,47),(0x329c4,31,49),(0xc3755,31,54),(0x36421e,34,36),(7222,34,38),(4358,34,39),(55643,34,43),(0x31995,34,46),(0x7b875,34,47),(29065,35,39),(0xcc3af,35,44),(0x2a9125,35,48),(0x19403e,35,52),(0x10cdaf,36,46),(0xa2b39,36,49),(0x2bbd83,36,53),(6931,37,43),(0x1e1da,37,47),(1549,39,43),(6702,39,47),(13173,39,54),(45300,43,50),(8973,43,52),(0x35e23,44,44),(0x7b234,44,52),(0x67280,45,45),(36787,45,50),(0x19eb76,46,50),(0x6afcf,46,54),(0xbf4d5,47,47),(0x68fe7,50,51),(0x497e4,51,55),(0x1a26f,52,54),(0x221c9,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(66650,![0,2,1,0,-4,1,1,-1,1,1,-2,-2,-1]),(794,![10,-8,-34,-1,-16,20,9,5,19,18,40,1,-29]),(593,![12,40,-30,2,9,-4,-31,3,9,9,-12,-2,7]),(217,![23,-7,-6,-9,-10,0,10,24,-4,-1,10,-34,40]),(1841,![32,24,4,-12,-12,-40,24,-14,-6,-14,17,19,-4])]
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
theorem conclusion : AffineWireTree.Solves t633 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N633

namespace W113Vega13.C04.N637
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t637
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t637.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x10ff4ac8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,0xaa38ec,0x111001020011,[.raw 2 0x357dff5 10 0x133020131012e012c06]⟩,⟨2,0x8d2e13f,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201330131012e06]⟩,⟨2,0xa6e4d62,0x101001021011,[.raw 2 0x377df75 12 0x1350201390231012e012c08]⟩,⟨2,0x4017ff8,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013102]⟩,⟨2,0xbf65a3,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020131020c04]⟩,⟨2,0x80cd08a,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04012f02]⟩,⟨2,0x8551c62,0x100101211000,[.raw 2 0x37ddd7f 33 0x13602029339193702ac31192d012b0b2a32225a1a0a190a180196160a0d04f119]⟩,⟨2,0x18d4523,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310222020c06012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t637.length) := [(0xc996b,0,0),(0x192d04,0,1),(0x192676,0,2),(0x192ce8,0,3),(0x192f5b,0,4),(0x192fe2,0,5),(0x193198,0,6),(0x192e51,0,7),(0x192d3e,0,8),(0x19311c,0,9),(0x192f51,0,10),(0x192e89,0,11),(0x192c81,0,12),(0xc96d0,1,1),(0x192ad0,1,2),(0x192f0f,1,3),(0x192dab,1,4),(0x192ef0,1,5),(0x1932cc,1,6),(0x192d51,1,7),(0x193000,1,8),(0x192ef4,1,9),(0x192cdb,1,10),(0x193053,1,11),(0x192b39,1,12),(0xc9761,2,2),(0x1931bf,2,3),(0x193094,2,4),(0x192e54,2,5),(0x1930db,2,6),(0x192ae7,2,7),(0x192f8d,2,8),(0x1929c2,2,9),(0x192ca3,2,10),(0x193194,2,11),(0x1930e5,2,12),(0xc9a16,3,3),(0x19306e,3,4),(0x192b47,3,5),(0x192883,3,6),(0x193000,3,7),(0x192cf4,3,8),(0x192ab2,3,9),(0x192b34,3,10),(0x192cad,3,11),(0x19349a,3,12),(0xf134c9,3,16),(0x1935595ca,3,34),(0xf21f22d,3,57),(0xc96b1,4,4),(0x192d2e,4,5),(0x19298a,4,6),(0x193118,4,7),(0x192e4e,4,8),(0x192e4d,4,9),(0x192c13,4,10),(0x192bcb,4,11),(0x1930f6,4,12),(0xc9705,5,5),(0x192d2d,5,6),(0x192e77,5,7),(0x192c9e,5,8),(0x192ed9,5,9),(0x19307b,5,10),(0x192d95,5,11),(0x192dba,5,12),(0xc93ec,6,6),(0x19304b,6,7),(0x192df8,6,8),(0x19306a,6,9),(0x1933cc,6,10),(0x192c02,6,11),(0x192cb2,6,12),(0xc9692,7,7),(0x192c5d,7,8),(0x192d4b,7,9),(0x192d12,7,10),(0x192df2,7,11),(0x192fba,7,12),(0x4b03bcea,7,50),(0x1cf86fbe,7,57),(0xc97f5,8,8),(0x192d43,8,9),(0x192b59,8,10),(0x192eac,8,11),(0x192a7d,8,12),(0xc9872,9,9),(0x193076,9,10),(0x192d86,9,11),(0x192b8b,9,12),(0xc97d1,10,10),(0x192ccd,10,11),(0x192958,10,12),(0x17aff831c,10,34),(0xc96a4,11,11),(0x192b3e,11,12),(0xc9ae5,12,12),(0xadc30c7c,12,34),(0x6ca5db6,13,36),(0x1548de2d,13,50),(0x181bec12,15,36),(0xb60109,16,44),(0xa64f39d,16,47),(0xd71e4c,16,50),(0xd04ee9,22,25),(0x4ce3e9,22,43),(0x2f90f397,22,45),(0x102866b3,22,46),(0x200c8d89,22,49),(0xd29b742,23,34),(0x5d2ee4b2,24,36),(0x9eeb6d7,25,50),(0x14e9a3b7,26,36),(0x1af46d6d,31,34),(0xb453d5e,32,36),(0x66641e,34,38),(0x3e91b7,34,39),(0xc7c33d,34,43),(0x52010541,34,46),(0x9c9a4da,34,47),(0x199bf37a,34,56),(0xc0806bae,35,36),(0x908d0c,35,39),(0x7bac5d5f,35,52),(0x46c65aeb,35,55),(0x3f5f761,36,43),(0x18c01241,36,45),(0x196a00bed,36,49),(0x7562ec89,36,51),(0xbd30aee,36,53),(0x66d9e961,36,54),(0xb1b631a2,36,55),(0x1271a8,39,43),(0x2dfa91,39,45),(0x3e8d6ab,39,49),(0x1d5fbff,39,53),(0x24dda495,40,57),(0x282d0a8,43,50),(0x1f5af65,43,52),(0xb95803,43,55),(0xd0a27f7,44,46),(0x4caa61b4,44,54),(0x22b6158b,44,57),(0x2ddb949,45,45),(0x25f0011d,45,52),(0x2038d97,45,54),(0xa96e15f,46,56),(0x198376db,47,52),(0x184cdec,49,50),(0x3a3fc6a5,49,52),(0xc5514ba,49,57),(0xc8ce4c3,50,54),(0x928ae92,50,57),(0x19fefd72,51,54),(0x6edd530,53,54),(0x1938fbfb,53,57),(0x2815c81d,54,55),(0x146cd225,54,57),(0x13266823,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa5565,![2,0,-5,13,29,-11,-11,-3,-23,-24,3,24,40]),(0x37c00,![7,-40,28,-1,-5,0,0,15,-2,-2,-10,8,3]),(0x2609a60,![2,4,-3,-1,0,0,0,0,1,1,-1,0,-2]),(70927,![24,40,-28,-15,-4,0,-5,2,13,13,-12,0,-21]),(0x16027e,![12,-5,2,-40,-15,8,10,-7,13,15,-6,4,-35]),(84398,![10,7,18,0,-2,3,20,-2,-40,-2,-38,-2,1]),(0x15121d,![19,25,28,-18,-25,-6,-40,21,-14,10,16,-14,13]),(0x23a166,![32,40,-16,3,-1,-7,1,-11,-15,1,-12,24,-21]),(0xc1ab8,![1,1,10,29,27,-13,-17,5,-12,-24,-40,8,40]),(0x73b19,![27,4,-25,0,1,6,-5,18,-18,40,0,-37,29]),(0x1c6852,![1,-7,-40,30,13,-4,1,8,40,-1,6,6,-6]),(0xcd176,![22,28,-34,-21,-13,4,16,3,13,26,13,-9,-40]),(0xef1b52,![1,-3,-4,2,1,1,2,3,2,-3,2,2,1]),(0x12bb12,![26,4,1,-12,-8,7,-2,15,-40,4,17,0,22])]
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
theorem conclusion : AffineWireTree.Solves t637 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N637

namespace W113Vega13.C04.N639
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t639
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t639.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x9429403,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020704]⟩,⟨2,0xe03c977,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,0x3887e08,0x111001020011,[.raw 2 0x357dff5 8 0x13302012c020704]⟩,⟨2,0x4079f7,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013302]⟩,⟨2,0x9502ee5,0x101001021011,[.raw 2 0x377df75 12 0x1350201380131012d020708]⟩,⟨2,0xa9bdb4b,0x100101211000,[.raw 2 0x37ddd7f 28 0x136024b3a64334b31642d042a01290a1b0a1a78160a150a0f02c517]⟩,⟨2,0x309ce46,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013102]⟩,⟨2,0x5502c7f,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310222020c06012f02]⟩,⟨2,0x3f94c00,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04012f02]⟩,⟨2,0x4c2393,0x1011010200111,[.raw 2 0x1d77fd5 28 0x4b3a64334b31642d042a01290a1b0a1a78160a150a0f02c517013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t639.length) := [(0x24d80,0,0),(0x49b62,0,1),(0x48648,0,2),(0x4904b,0,3),(0x493ac,0,4),(0x48d6e,0,5),(0x48ebc,0,6),(0x49138,0,7),(0x4983d,0,8),(0x495f1,0,9),(0x496d2,0,10),(0x492c5,0,11),(0x48ea7,0,12),(0x24cae,1,1),(0x48eb2,1,2),(0x48ced,1,3),(0x48f5a,1,4),(0x48e1b,1,5),(0x48d69,1,6),(0x48b6c,1,7),(0x4955b,1,8),(0x492b5,1,9),(0x49f5e,1,10),(0x4984d,1,11),(0x49065,1,12),(0x24e89,2,2),(0x4979b,2,3),(0x48ebe,2,4),(0x49552,2,5),(0x491fc,2,6),(0x491c8,2,7),(0x48f28,2,8),(0x48dd2,2,9),(0x48c4c,2,10),(0x48de1,2,11),(0x49549,2,12),(0x2499f,3,3),(0x4952b,3,4),(0x48f81,3,5),(0x49229,3,6),(0x48fbb,3,7),(0x48f19,3,8),(0x48be7,3,9),(0x48f2d,3,10),(0x49392,3,11),(0x497de,3,12),(0x16573891,3,34),(0x8f0d6339,3,58),(0x24ba8,4,4),(0x49051,4,5),(0x4933b,4,6),(0x49098,4,7),(0x48e88,4,8),(0x48fe2,4,9),(0x48faa,4,10),(0x49497,4,11),(0x49749,4,12),(0x24a01,5,5),(0x49403,5,6),(0x494a1,5,7),(0x4923f,5,8),(0x490f3,5,9),(0x48caf,5,10),(0x48f27,5,11),(0x49042,5,12),(0x24a31,6,6),(0x49019,6,7),(0x49126,6,8),(0x49342,6,9),(0x48e5d,6,10),(0x49007,6,11),(0x490e8,6,12),(0x24db4,7,7),(0x49342,7,8),(0x49172,7,9),(0x493a0,7,10),(0x49039,7,11),(0x49367,7,12),(0x247c2,8,8),(0x49542,8,9),(0x49725,8,10),(0x49394,8,11),(0x48d8d,8,12),(0x24a0e,9,9),(0x4976f,9,10),(0x495b0,9,11),(0x48a4b,9,12),(0x24967,10,10),(0x48f7f,10,11),(0x48a6d,10,12),(0x1538cb94,10,34),(0x24654,11,11),(0x492ae,11,12),(0x24d3f,12,12),(0x10473b31,13,34),(0xc0a3872,13,50),(0x91a555d,14,34),(0x6b9c52,14,50),(0x508b18a,15,36),(0x4b81d9,16,45),(0x103ef09,20,34),(0x19238d7e,22,34),(0x3c07c4,22,43),(0x3068e72c,22,45),(0xb95b95a,22,49),(0x310af4d,22,50),(0x74e2f7a,23,34),(0x4eed170b,24,36),(0x8ee5158,24,50),(0x48c4431,25,50),(0x68c682be,31,34),(0xfb22e02,32,36),(0x1023303,34,43),(0x47f9a1f7,34,46),(0x753a4439,34,56),(0xe2b7e4,35,36),(0x37d363,35,39),(0x6931164a,35,52),(0x203ff392,35,55),(0x1bf7c720,35,56),(0x5638730,36,38),(0xcef21c,36,43),(0x3af8227c,36,45),(0x209c7fb37,36,49),(0xce3dccbf,36,53),(0x3afb232a,36,54),(0x56bc6580,36,55),(0xfc916e6,36,58),(0x213845,37,43),(0x14d23c,39,43),(0x1462206,39,47),(0x1617157,39,49),(0x24c73b8,39,51),(0x25e4da7,39,57),(0x2098bce,43,50),(0x106d4df,43,52),(0x23ad7a0,43,55),(0x63718c,43,58),(0x241f42c6,44,58),(0x12f1b73d,45,45),(0x789c862,45,50),(0x3b0d76d4,45,52),(0x4b2c6392,45,54),(0x49e94c3f,45,56),(0x12aa6c67,47,52),(0x4df2fb93,49,50),(0x3276b38c,49,52),(0x4f989b3,50,50),(0x9fdce2d,50,55),(0x1a71e4b,50,57),(0x3ba68313,50,58),(0x4334a0e,51,52),(0xe5b8a4a,52,57),(0xf268ee6,54,54),(0x41fc0f35,54,55),(0x22d15f4b,54,56),(0x867f3a9,55,56),(0x5fe46af3,56,57),(0x133c68ed,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3d988,![3,-10,-2,12,28,-10,-10,3,-22,-22,5,26,40]),(0x48961,![0,14,-10,15,15,-10,-10,16,-3,-3,-40,1,18]),(0x1e7d12,![34,33,-40,-28,2,5,4,-5,7,7,1,4,-13]),(0xc4ec5,![9,6,-10,25,16,12,12,-23,-37,-37,15,40,10]),(0xbe188,![24,32,-6,40,24,-16,-15,-26,-27,-22,-7,17,36]),(0x78936,![2,25,-5,-13,-6,0,7,-40,2,4,27,9,-27]),(0x6924c,![40,17,-36,-7,-6,-7,-27,39,12,21,37,2,6]),(0x221f75,![2,21,40,-7,-26,0,-22,10,-7,-18,7,-9,1]),(0x2c853,![24,-39,10,-16,2,0,-8,-2,-14,-14,40,37,20]),(0x69bb4,![30,40,-19,-15,-7,-24,-9,-26,20,22,36,13,-31]),(0xb9a83,![12,-1,10,-36,-18,6,7,14,-10,19,12,-40,12]),(0x7b6a0,![27,25,-12,37,2,5,-21,10,-40,14,4,-4,28]),(0x1e500d,![18,32,40,-22,-22,-21,15,14,-38,-30,-32,27,-20])]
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
theorem conclusion : AffineWireTree.Solves t639 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N639

namespace W113Vega13.C04.N640
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t640.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5d2c7a0,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020704]⟩,⟨2,0x297e400,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013302]⟩,⟨2,0xd40d5ae,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,0x788d517,0x111001020011,[.raw 2 0x357dff5 8 0x13302012c020704]⟩,⟨2,0x263b09,0x1010110120100,[.raw 2 0x1dd77df 12 0x1380131012d020708013502]⟩,⟨2,0x60d600d,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04012f02]⟩,⟨2,0x6e9800a,0x101001021011,[.raw 2 0x377df75 12 0x1350201380131012d020708]⟩,⟨2,0x1fbf671,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013102]⟩,⟨2,0x9b3ffd,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020131020c04]⟩,⟨2,0xaf47bb1,0x100101211000,[.raw 2 0x37ddd7f 17 0x13602052d0a22021b04160215020d0f0d]⟩,⟨2,0x3bda65c,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310222020c06012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t640.length) := [(0xbc057,0,0),(0x178139,0,1),(0x178641,0,2),(0x178bd9,0,3),(0x1789b9,0,4),(0x17860b,0,5),(0x178506,0,6),(0x178257,0,7),(0x1787b9,0,8),(0x1782d1,0,9),(0x178694,0,10),(0x17886e,0,11),(0x17875c,0,12),(0xbc418,1,1),(0x17869c,1,2),(0x17860e,1,3),(0x178614,1,4),(0x178602,1,5),(0x1785f9,1,6),(0x1782ec,1,7),(0x178662,1,8),(0x1784ce,1,9),(0x1786d7,1,10),(0x178787,1,11),(0x178579,1,12),(0xbc4a8,2,2),(0x1781f8,2,3),(0x177ea6,2,4),(0x17860a,2,5),(0x17865d,2,6),(0x178a26,2,7),(0x17892c,2,8),(0x178a26,2,9),(0x1787e7,2,10),(0x1780e3,2,11),(0x178395,2,12),(0xbc426,3,3),(0x17890c,3,4),(0x17867e,3,5),(0x17876d,3,6),(0x17881c,3,7),(0x178040,3,8),(0x1784ae,3,9),(0x1781c5,3,10),(0x178939,3,11),(0x1788d7,3,12),(0xbc53e,4,4),(0x1786fe,4,5),(0x17873d,4,6),(0x178486,4,7),(0x178406,4,8),(0x178550,4,9),(0x1784c9,4,10),(0x178a5f,4,11),(0x17867b,4,12),(0x945453f0,4,36),(0xbc2c6,5,5),(0x17854b,5,6),(0x178553,5,7),(0x178593,5,8),(0x17852d,5,9),(0x1785c1,5,10),(0x178635,5,11),(0x1786a5,5,12),(0xbc24f,6,6),(0x17846a,6,7),(0x1786b7,6,8),(0x1784ad,6,9),(0x178646,6,10),(0x178676,6,11),(0x178656,6,12),(0xbc2ae,7,7),(0x1789c0,7,8),(0x17858a,7,9),(0x1786c3,7,10),(0x17836f,7,11),(0x178541,7,12),(0x131dc8f03,7,34),(0x7af30714,7,50),(0x122850d,7,52),(0xbc0f1,8,8),(0x17869a,8,9),(0x17847e,8,10),(0x17838a,8,11),(0x178779,8,12),(0xbc289,9,9),(0x178686,9,10),(0x1783fe,9,11),(0x17865b,9,12),(0xbc281,10,10),(0x178438,10,11),(0x17852a,10,12),(0xbc545,11,11),(0x178662,11,12),(0xbc1e7,12,12),(0x87fdd50,12,34),(0x438aae6,13,22),(0xe383892,13,50),(0x124069bf,13,58),(0x163bda17,15,36),(0x16ab9476,16,57),(0xd99c962,22,35),(0x33d573,22,43),(0x2f83de8c,22,45),(0x3812b0,22,49),(0x3a6145b,24,36),(0x3f96552,25,34),(0x363b764,25,50),(0x104e8c8a,26,36),(0x5ee450,29,58),(0x145251e2,32,36),(0x16b186b,34,39),(0xe9a3f8,34,43),(0x15dab0e2,34,44),(0x3528ec82,34,49),(0xe21e386d,34,56),(0xca6d70ae,34,58),(0xb82ca3bb,35,36),(0x2168b79,35,39),(0x6406ec,35,50),(0x9b6d16a,35,52),(0x59665695,35,55),(0x65625ab,36,38),(0x4ae57c3,36,43),(0x11aa1eb10,36,49),(0xe9289a4,36,51),(0x1172d8b9,36,54),(0xcb51690a,36,55),(0x1f48fcc,36,57),(0x240fbfb,37,58),(0x1b452a,39,43),(0x894f6d,39,47),(0x21bb609,39,49),(0x1164eae,39,51),(0x10d3d7a,39,53),(0x2355a81,43,50),(0x16861b,43,52),(0x2552632,43,55),(0x1587416,43,57),(0xb0f10c,43,58),(0xd524061,44,46),(0xdb57a76,45,45),(0x2221b8af,45,46),(0x1a5b71b8,45,50),(0x50645663,45,52),(0x1adaf5a5,45,54),(0x96d0fe9,45,57),(0x25486904,46,46),(0x1f005c6,46,50),(0x21464b4,46,56),(0x2e304736,47,52),(0x376899cc,49,52),(0x3860fcd,49,58),(0xfa1a179,50,51),(0x16fd11e,50,54),(0x111fbc47,51,52),(0x209e7625,52,57),(0x1a22fd6f,54,54),(0x3d5d9adc,54,55),(0x1c24f214,54,56),(0x5854ca,54,58),(0x1225c80,55,58),(0x1933c17e,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x59234,![3,40,-22,-8,2,-3,-3,-10,8,8,-1,-8,-6]),(0xe075c,![1,11,-6,7,26,-13,-13,-10,-20,-20,5,23,40]),(0x1d6682,![38,33,-40,-8,-5,-1,-2,-7,22,22,9,-2,-21]),(0x21f770,![15,17,17,9,-16,6,-40,30,-3,-3,-3,-4,11]),(0xcd916,![4,-40,16,40,-6,4,2,33,-6,-6,-18,-5,21]),(0x1102cc,![14,10,-39,31,37,1,2,-19,-20,-18,-10,40,16]),(0xaf456,![15,1,-30,18,-13,1,2,22,14,15,40,0,-6]),(0xde112,![40,12,-10,-33,-7,3,15,31,-38,11,-17,-2,9])]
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
theorem conclusion : AffineWireTree.Solves t640 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N640

namespace W113Vega13.C04.N642
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t642
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t642.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x8a47f3d,0x111001020011,[.raw 2 0x357dff5 10 0x133020131012e012c06]⟩,⟨2,0x1158c739,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,0x7ec8a6,0x1010110120100,[.raw 2 0x1dd77df 12 0x131012e012d020a08013502]⟩,⟨2,0x16387c5,0x1000110121100,[.raw 2 0x1fd775f 10 0x131012e012c06013302]⟩,⟨2,0x7b22473,0x101001021011,[.raw 2 0x377df75 12 0x135020131012e012d020a08]⟩,⟨2,0xc759238,0x100101211000,[.raw 2 0x37ddd7f 17 0x13602052d0a22021b04160215020d0f0d]⟩,⟨2,0x14dcbd4,0x110101010020,[.raw 2 0x35dddff 30 0x1390203a93803a934112b012a01270a1f1e1a01aa1702de160a12079d15]⟩,⟨2,0xb3e016,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013102]⟩,⟨2,0x14e0ead,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020131020c04]⟩,⟨2,0x395e06d,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310222020c06012f02]⟩,⟨2,0x3f10378,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04012f02]⟩,⟨2,0xbcddf8,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52d0a22021b04160215020d0f0d013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t642.length) := [(0x7089b,0,0),(0xe12b0,0,1),(0xe0f14,0,2),(0xe114e,0,3),(0xe0e4d,0,4),(0xe1891,0,5),(0xe1398,0,6),(0xe1439,0,7),(0xe17fa,0,8),(0xe1887,0,9),(0xe160f,0,10),(0xe0e27,0,11),(0xe09f8,0,12),(0x70580,1,1),(0xe0e18,1,2),(0xe12d8,1,3),(0xe11b3,1,4),(0xe178b,1,5),(0xe13e0,1,6),(0xe19bb,1,7),(0xe18da,1,8),(0xe18ab,1,9),(0xe115b,1,10),(0xe0bc3,1,11),(0xe0c5e,1,12),(0x708be,2,2),(0xe13fc,2,3),(0xe1375,2,4),(0xe1448,2,5),(0xe1611,2,6),(0xe1533,2,7),(0xe124e,2,8),(0xe12e3,2,9),(0xe1087,2,10),(0xe0ddf,2,11),(0xe12aa,2,12),(0x70998,3,3),(0xe13e1,3,4),(0xe10df,3,5),(0xe1370,3,6),(0xe10ab,3,7),(0xe1140,3,8),(0xe0f47,3,9),(0xe104b,3,10),(0xe168f,3,11),(0xe13da,3,12),(0xdec59731,3,34),(0x2bcdfa72,3,37),(0xeb77ef5,3,50),(0x4575a7b0,3,52),(0x2d4a4b9d,3,57),(0x70829,4,4),(0xe14f2,4,5),(0xe1407,4,6),(0xe13a6,4,7),(0xe153b,4,8),(0xe13c4,4,9),(0xe111a,4,10),(0xe1026,4,11),(0xe0edb,4,12),(0x706aa,5,5),(0xe0f86,5,6),(0xe0e9a,5,7),(0xe0e09,5,8),(0xe0ead,5,9),(0xe1468,5,10),(0xe1966,5,11),(0xe17e7,5,12),(0x7071b,6,6),(0xe11cd,6,7),(0xe10b4,6,8),(0xe1110,6,9),(0xe111d,6,10),(0xe1439,6,11),(0xe17ec,6,12),(0x705ae,7,7),(0xe0dbf,7,8),(0xe0e50,7,9),(0xe1366,7,10),(0xe1698,7,11),(0xe16a5,7,12),(0x7073e,8,8),(0xe0e5d,8,9),(0xe1473,8,10),(0xe19a3,8,11),(0xe164c,8,12),(0x70817,9,9),(0xe1624,9,10),(0xe1756,9,11),(0xe15e3,9,12),(0x70b55,10,10),(0xe135c,10,11),(0xe0ff3,10,12),(0x8c9ee702,10,34),(0x707eb,11,11),(0xe0c2d,11,12),(0x70769,12,12),(0x42514eda,12,34),(0x19a8d0f,13,34),(0x19681ea3,13,50),(0x1e16efd6,15,36),(0x8c05804,15,50),(0x43982ca6,22,34),(0xd1535d6,22,45),(0x15414a07,22,50),(0x2487e74,22,55),(0x20aa474a,22,56),(0x279ff6de,22,57),(0x1c08ba0,23,34),(0x2319a468,24,36),(0x957ef0a,26,36),(0x38d9927,29,56),(0x661beba,31,34),(0x15baf9d4,32,36),(0x27203bc9,34,36),(0x24916960,34,48),(0xceca42,34,50),(0x6cbdc34b,35,55),(0x565a8e7,36,38),(0x18564fa,36,41),(0xe5b71f9e,36,49),(0x6a05b99,36,50),(0xce2df3c4,36,51),(0xd1b14c8,36,54),(0x760b098e,36,55),(0x7f3bf63a,36,56),(0x73a0eb,37,43),(0x9b3c088,37,47),(0x59a30,39,43),(0x2a5f6,39,45),(0x1558f2,39,47),(0x1317c6,39,49),(0x2683178,39,51),(0x39ffba4,39,56),(0x740bbb,39,57),(0x1454faa,43,50),(0x51c8fa,43,52),(0x1c8c3b0,43,55),(0xc26c77,43,56),(0x4399ff70,44,46),(0x1af7c5fc,44,50),(0xf2a1af2,44,52),(0xdb3fa71,45,46),(0x6c392d46,45,54),(0x48c40280,46,50),(0x7bcd3c6,46,56),(0x40d8c8fe,47,52),(0x24ecd9c3,48,56),(0x41b1fca1,49,52),(0x1eef3c6,50,52),(0x577b7564,50,55),(0x21edaf27,50,56),(0x88f1cd6,52,56),(0xef646e6,52,57),(0xeef814f,53,56),(0x28f06748,54,57),(0x1f43f48,55,56),(0x73f7e119,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35071,![6,-6,-3,13,32,-14,-13,8,-23,-24,-3,29,40]),(0x4c598,![12,40,-15,-2,1,-4,-7,-34,-6,0,14,6,-2]),(0x5816d,![36,15,-28,-13,-4,8,-6,-15,6,14,40,16,-23]),(0x12566b,![11,-40,1,12,-19,7,0,23,40,30,-12,-15,-27]),(0x29ef48,![1,-7,-19,32,19,-2,-6,-2,14,-20,-17,40,-9]),(0x1d6945,![20,40,-21,-5,-6,-1,-9,-8,14,14,2,-16,-10]),(0x468f3,![36,32,22,-13,18,-40,-20,-26,-33,-31,0,40,34]),(0x28da87,![1,4,-17,-15,-1,1,40,-8,-12,-11,9,18,-23]),(0x9a68e,![7,30,4,-17,-10,3,13,-40,-9,-9,31,-2,-6]),(0x1b59bd8,![2,2,-2,-3,-3,1,-1,2,4,4,0,-3,-4]),(0xc9153,![21,0,30,-15,-16,13,-35,17,-10,-10,15,-26,40]),(0x7ed25,![26,9,-40,28,4,-4,4,16,0,0,31,6,18])]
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
theorem conclusion : AffineWireTree.Solves t642 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N642

namespace W113Vega13.C04.N643
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t643
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t643.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x829b305,0x1000110121100,[.raw 2 0x1fd775f 10 0x131012e012c06013302]⟩,⟨2,0x1cfa45f,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,0xb0c26df,0x111001020011,[.raw 2 0x357dff5 10 0x133020131012e012c06]⟩,⟨2,0xc64d63,0x1010110120100,[.raw 2 0x1dd77df 12 0x131012e012d020a08013502]⟩,⟨2,0xe3cf05b,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201330131012e06]⟩,⟨2,0x7190697,0x101001021011,[.raw 2 0x377df75 12 0x135020131012e012d020a08]⟩,⟨2,0x34f9afc,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310222020c06012f02]⟩,⟨2,0x233d262,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013102]⟩,⟨2,0x1dad293,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020131020c04]⟩,⟨2,0x91ac776,0x100101211000,[.raw 2 0x37ddd7f 17 0x13602052d0a22021b04160215020d0f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t643.length) := [(0x81ba3,0,0),(0x10343c,0,1),(0x103c21,0,2),(0x10326f,0,3),(0x1031f1,0,4),(0x103901,0,5),(0x10399b,0,6),(0x103599,0,7),(0x103c5a,0,8),(0x103c9c,0,9),(0x103ad3,0,10),(0x10331a,0,11),(0x103144,0,12),(0x81b06,1,1),(0x103e3b,1,2),(0x103181,1,3),(0x103691,1,4),(0x103575,1,5),(0x103969,1,6),(0x103981,1,7),(0x103812,1,8),(0x1037be,1,9),(0x10364c,1,10),(0x103174,1,11),(0x1033fc,1,12),(0x81ccf,2,2),(0x1038de,2,3),(0x1038e6,2,4),(0x10361c,2,5),(0x10336c,2,6),(0x1033b0,2,7),(0x103479,2,8),(0x103453,2,9),(0x103601,2,10),(0x1038c7,2,11),(0x103677,2,12),(0x819a3,3,3),(0x103674,3,4),(0x103768,3,5),(0x103c24,3,6),(0x103bc0,3,7),(0x103a18,3,8),(0x103a14,3,9),(0x103805,3,10),(0x1033b7,3,11),(0x1036bd,3,12),(0xa35a037,3,36),(0x17068fad,3,37),(0x54735238,3,45),(0x81c4e,4,4),(0x10364a,4,5),(0x1039ca,4,6),(0x103b52,4,7),(0x1036c8,4,8),(0x10371c,4,9),(0x1035a2,4,10),(0x1035bd,4,11),(0x103999,4,12),(0x81c80,5,5),(0x103828,5,6),(0x1036b4,5,7),(0x10397a,5,8),(0x10398e,5,9),(0x103973,5,10),(0x1037ef,5,11),(0x103689,5,12),(0x81aee,6,6),(0x10373e,6,7),(0x1035e1,6,8),(0x1035e5,6,9),(0x103750,6,10),(0x103bbb,6,11),(0x103b01,6,12),(0x81d0a,7,7),(0x10348f,7,8),(0x103487,7,9),(0x103515,7,10),(0x103b39,7,11),(0x103d2d,7,12),(0x7df7b7e2,7,36),(0x29ef66cb,7,50),(0xc2d03f,7,54),(0x10e94a835,7,57),(0x81c49,8,8),(0x10387f,8,9),(0x1039c9,8,10),(0x103a90,8,11),(0x10372f,8,12),(0x81c4e,9,9),(0x1039ce,9,10),(0x103a90,9,11),(0x103719,9,12),(0x81d1e,10,10),(0x1038bc,10,11),(0x1035b8,10,12),(0x2a77feb,10,16),(0x28ae27c6,10,34),(0x4e112825,10,36),(0x2ce3464,10,46),(0x39f91a06,10,54),(0x81a09,11,11),(0x103666,11,12),(0x81d8b,12,12),(0x1aa3e985,13,50),(0x309c448f,13,54),(0x3ee3516,15,54),(0x102552c0,22,29),(0x1ea3d2d8,22,34),(0x1af263a0,22,50),(0x11e81a9,25,50),(0x101c13a,25,55),(0x32ffbc9,25,57),(0x37af23d,27,50),(0x1dc227d6,29,34),(0xf894dd,29,43),(0x224d2dba,29,50),(0x34e9c6f,29,53),(0x11f3c650,31,34),(0x403bea47,31,36),(0xc86179,31,43),(0x1ad6c2ad6,34,36),(0x15bead5,34,39),(0x619dd126,34,47),(0x3360a83,35,39),(0x2dd00588,35,57),(0xaa57516,36,38),(0x57f41aa,36,43),(0x9eb39142,36,47),(0x14659085e,36,49),(0xccb2cf24,36,51),(0x97c731a,36,54),(0xd6538d4d,36,55),(0xf4e504e,37,50),(0xed5436,38,57),(0x1d1f47,39,43),(0x356fda2,39,44),(0x853df0,39,45),(0x2a30c68,39,47),(0x3afaaf8,39,49),(0x1e95d23,39,53),(0x3ae1ee,39,56),(0xb0354,43,43),(0x4f1c19,43,47),(0x2bd9a8f,43,50),(0x22cf9f9,43,55),(0x76c4e1e0,44,45),(0x7beab62d,44,54),(0x4e9e24d,44,56),(0xb3a73d0a,44,57),(0xfc8ccc2,45,50),(0x2d4c4d6,45,54),(0xa696b83,45,56),(0x3d06fae8,45,57),(0xb3b2e4d,46,47),(0x221e95af,47,47),(0x15a9672d,47,52),(0x48bdec2b,47,55),(0x27e38fea,47,57),(0x11698b17,49,50),(0x3bf2df22,49,52),(0x142fa0e2,49,54),(0x1fe2fbd8,49,57),(0x299dea2,50,50),(0xbf405cf,50,56),(0x10e996ea,52,56),(0x25bf92e9,54,54),(0x39cb9719,54,55),(0x2618c07c,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x33c80cd,![0,4,-3,-1,-1,1,-1,2,2,2,-3,-2,-2]),(0x5410a,![40,-2,6,-8,-27,15,-10,-36,22,22,26,-1,-36]),(0xf6970,![36,39,-25,40,16,3,-30,-24,-20,-20,-4,37,18]),(0x1584df,![0,3,-36,-40,31,-15,37,-24,-2,-2,2,24,-14])]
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
theorem conclusion : AffineWireTree.Solves t643 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N643

namespace W113Vega13.C04.N644
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t644
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t644.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4b802,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,66409,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201330131012e06]⟩,⟨2,0x1adff,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1370130012f06013102]⟩,⟨2,62368,0x111001020011,[.raw 2 0x357dff5 10 0x133020131012e012c06]⟩,⟨2,91234,0x101101210001,[.raw 2 0x375ddfd 12 0x1310130012f022208013702]⟩,⟨2,0x19da9,0x110012000111,[.raw 2 0x35f7fd5 10 0x1310201370130012f06]⟩,⟨2,29968,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1370131013006012f02]⟩,⟨2,1943,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52d0a22021b04160215020d0f0d013602]⟩,⟨2,51576,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13701310130022208012f02]⟩,⟨2,67192,0x101001021011,[.raw 2 0x377df75 12 0x135020131012e012d020a08]⟩,⟨2,0x19694,0x1010010201110,[.raw 2 0x1df7f57 12 0x1370201310130012f022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t644.length) := [(3557,0,0),(8467,0,1),(9335,0,2),(8551,0,3),(7375,0,4),(8403,0,5),(8435,0,6),(8213,0,7),(9510,0,8),(9191,0,9),(8706,0,10),(7162,0,11),(7087,0,12),(3518,1,1),(6164,1,2),(9296,1,3),(10184,1,4),(7994,1,5),(8060,1,6),(9642,1,7),(9351,1,8),(8604,1,9),(10465,1,10),(7905,1,11),(9488,1,12),(3818,2,2),(8368,2,3),(7936,2,4),(8846,2,5),(8978,2,6),(9622,2,7),(8524,2,8),(9743,2,9),(7669,2,10),(9361,2,11),(8922,2,12),(3769,3,3),(7877,3,4),(8878,3,5),(8744,3,6),(7605,3,7),(8098,3,8),(8673,3,9),(0x9a1bc,3,10),(8188,3,11),(7619,3,12),(0x90fb7,3,13),(87765,3,15),(0x19f961,3,34),(9216,3,38),(0x31f9a,3,45),(0xae5c0,3,46),(3894,4,4),(8828,4,5),(8805,4,6),(7541,4,7),(9095,4,8),(8781,4,9),(9661,4,10),(6553,4,11),(6482,4,12),(4008,5,5),(7942,5,6),(8960,5,7),(8334,5,8),(7953,5,9),(8038,5,10),(8799,5,11),(9194,5,12),(3967,6,6),(8957,6,7),(8342,6,8),(7999,6,9),(8028,6,10),(8720,6,11),(9070,6,12),(3156,7,7),(7775,7,8),(7671,7,9),(8113,7,10),(8140,7,11),(7206,7,12),(0x2287f,7,22),(0x5531d0,7,36),(3362,8,8),(6860,8,9),(7608,8,10),(9807,8,11),(9426,8,12),(3478,9,9),(6963,9,10),(10307,9,11),(9825,9,12),(4215,10,10),(8358,10,11),(8637,10,12),(0x376629,10,34),(0x6cf59,10,54),(0xf038f,10,55),(3573,11,11),(6649,11,12),(5920,11,43),(2911,12,12),(0x3c0d7,12,34),(0x3c130,13,34),(2961,13,43),(0x24b73,13,50),(50409,13,53),(0x19525,14,34),(17196,14,43),(0x2805b,14,50),(27662,15,34),(0x21c8a,15,36),(2466,16,43),(70894,16,53),(54905,22,34),(0x7c25b,22,35),(0x4b309,22,49),(0x1c706,22,54),(0x5c293,24,36),(0x3ebaf,28,54),(88888,29,35),(0x18b24,29,49),(88100,29,53),(0x86cf9,31,34),(0x1a570,31,54),(92353,34,43),(0x19c56c,34,46),(0x2e664,34,52),(0x103d7c,34,55),(0x8525d,35,36),(8478,35,39),(0x28bade,35,48),(0xba37e,35,52),(0x8f445,36,45),(0x104fbe,36,49),(0x2ce49a,36,51),(0x2eb4e8,36,53),(0x37270,36,54),(10088,37,43),(52543,39,49),(20,43,43),(3497,43,45),(1432,43,48),(6869,43,52),(2438,43,54),(0xb089e,44,45),(0xdcdc5,44,46),(0x8cc68,44,54),(0x100e04,44,55),(0xd680e,45,54),(0x20369,45,55),(0xe8449,46,50),(0xb41b6,46,55),(0x4107a,47,47),(0x457f5,48,53),(11861,50,50),(0x9def1,50,52),(0x946e6,50,53),(0xc112c,51,55),(0xa48e7,52,53),(0x572d4,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(889,![15,-23,9,16,22,-9,-9,-10,-19,-25,10,29,40]),(179,![0,24,-40,1,35,-6,-6,23,4,-19,32,-23,4]),(0x52c38,![1,-2,0,-1,0,0,0,0,4,-2,0,2,-2]),(1767,![31,-15,-17,-40,11,13,5,-1,-9,17,-4,2,3]),(292,![24,3,-21,7,38,-15,-14,37,-20,-27,-14,25,40]),(336,![12,-35,27,-16,-22,16,17,40,-3,-3,-35,1,-7]),(536,![15,28,19,-15,-9,7,9,-40,-32,-23,-28,24,-4]),(404,![22,10,-40,-19,-10,21,21,10,-16,14,14,0,-10])]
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
theorem conclusion : AffineWireTree.Solves t644 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N644

namespace W113Vega13.C04.N646
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t646
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t646.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x8a5c9e90c587c1483878,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020704]⟩,⟨2,0x386f13cca1c505e1f8ae,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020c04013102]⟩,⟨2,0x80b338c31144b3222fe8,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201310209020306]⟩,⟨2,0x677e2983d6aa416b022e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,0x1dec468fd501cc7f62bda,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020131020c04]⟩,⟨2,0x249dd9add500ea02f102,0x1101211000,[.raw 2 0x3f5dd7f 10 0x12f0201310222020c06]⟩,⟨2,0x1304a782d5c9b144435e,0x1101102110000,[.raw 2 0x175f5ff 12 0x135012c0125060134020304]⟩,⟨2,0x1db5500bbd40a16e31e2,0x1001120111000,[.raw 2 0x1f5f57f 6 0x12e02013102]⟩,⟨2,0x30cb373176a7376b059e,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x12d0209040131020304]⟩,⟨2,0x1b0b0ccbb7132ef6c222,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013302]⟩,⟨2,0x648d6711bc0a3494aefc,0x111001020011,[.raw 2 0x357dff5 8 0x13302012c020704]⟩,⟨2,0x20686509cf666d58aa12,0x111011000211,[.raw 2 0x3575ff5 8 0x131020904012c02]⟩,⟨2,0x6c51ce94e0178f0ea2b0,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310222020c06012f02]⟩,⟨2,0x709026d96c87f17d8ffc,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04012f02]⟩,⟨2,0x19ecf30d22c81d656580,0x1010110101120,[.raw 2 0x1dd775f 21 0x534052f052c0a24021602140410020d0f11013502]⟩,⟨2,0x33eddb243c6347f64c,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1340222020c06012f020b04]⟩,⟨2,0x6ef3f9806cdab4a99c22,0x101001020011,[.raw 2 0x377dff5 27 0x135020f34052f052e0f2c021d0217021602140a0f020d0a0a1e17]⟩,⟨2,0x1497575b9491ca0ecbf36,0x101001010021,[.raw 2 0x377ddfd 21 0x135020534052f052c0a24021602140410020d0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t646.length) := [(0xc949607065a40f1884c,3,15),(0x4db3f08d180932ac1854,3,23),(0x22f5ee6a3477ff609cb08,3,25),(0x33a6d7c1920d7d89c8e0,3,26),(0x60030b2c2c776f0509044,11,44),(0x281bf96bdade85317828,13,13),(0x5252db0707cd8cdd9c858,13,48),(0x7a4ea02c3dc2fa7b3be0,13,50),(0x63325e833148f661aac,14,14),(0x3c57dc9c7f1043faade,14,39),(0x12d1ae5935fecc29aa080,14,50),(0x4a03156a39519fac426dc,14,52),(0x5f2c9169dd282ed09da4,15,15),(0x5d579a224d554984f03c,15,36),(0x65838eb08a6a29091c1c,15,44),(0xe0f6a71a6a32b7f1d11c,15,48),(0xebeffbc1307c2cd8b310,18,35),(0x2fde07f605859bc33fb2e,18,44),(0x1352f9b28a8babcd357a4,19,34),(0x3891dc1f008a5b6f497a8,20,34),(0x230d5f555ddf30c2cd0fe,20,52),(0x5b254219e650edf8fb3c,20,53),(0x29491c218fa1c277164c,22,22),(0x25efe619a988e16d57558,22,35),(0xb4400d63d0fa69c485c,22,39),(0x1066e6bdbf5075c08b072,22,46),(0xb890a319f9cf3f96c1ca,22,53),(0x2fd6ea7c0189c01da2ff0,23,34),(0x1f02e30ea9cf4154a1a1e,23,46),(0x41403e0376b7d7f680f88,24,35),(0xcf4be844f1d8731f19a0,24,36),(0x25d17c89f74b3942c079a,24,45),(0x15016ececf9380502a1a2,24,50),(0x2bd0b36377abd9c462bd6,24,52),(0x648257de6876f2af05de,25,48),(0x1e827c37d867117e9334,25,50),(0xb4e7ebbf2e42c4db08da,27,37),(0x9b966e5e18ee46f51170,28,28),(0x13fe1a209816da782139c,28,34),(0x4c0b2942e0b3128dc6ca4,28,36),(0x59a956d91051c37c8d2,28,41),(0xf72c01829bb4d4f59020,28,46),(0x4282cb36c7ab75042770,28,47),(0x48239ff1c6f29f1e2908,28,53),(0x67d142233c4e68a65052c,29,35),(0x3174e1f621c192e6ca76c,29,52),(0xc16df52db6ea15677754,30,34),(0x166bf5c0960b0625585c,31,34),(0xaf31cfaf4253ea2c76f40,31,36),(0x7798d55b85f1a228c44e,31,44),(0x1b630fbba728beac81e0,32,48),(0x2e2f3595be48bbf758164,33,34),(0x1caa0866219ffeeb59e08,33,53),(0x5ac0962a913501b72fd4,34,41),(0x43fa316afee64b4d372,34,42),(0x418f16fd1a1ff00a864c,34,43),(0x1258e3d6b3e9bbd389c2c,37,52),(0x1d3affafb3e82e7af61c,38,45),(0x8f43d59b5b81f9ccea,38,48),(0xa5c5211dc7c1eb53e1,39,39),(0x431df5a9789dce382,39,42),(0x24b49975e0c09265e61,39,43),(0x4d3fa1a580242271c92,39,48),(0xd58bc90a6f32dea432f,39,50),(0x60b126aa985709b09a06,41,53),(0x5e4354f09ef4f6664d0d,43,48),(0x5071bd48f1e32960d5eef,44,53),(0xee636ce504cffa585197,45,45),(0x1305a78f8c6b3cda3059e,45,48),(0xf410b2b1e92a84516d99,46,50),(0x14c27d3164a8f5a260970,46,52),(0x831614590b3381b5828da,47,47),(0xf6fa6e950bc0c4cbfb3e,48,49),(0x3c84ffaf3774f52ed7691,48,52)]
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
theorem conclusion : AffineWireTree.Solves t646 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N646

namespace W113Vega13.C04.N648
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t648.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2a22f932411542a973e,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020131020c04]⟩,⟨2,0x2fe97eb6795f12a698,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201310209020306]⟩,⟨2,0x105e60b68a6e22dff70,0x1000110121100,[.raw 2 0x1fd775f 10 0x131012e012c06013302]⟩,⟨2,0x82e01438cd800a65e2,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201330131012e06]⟩,⟨2,0x47b2a127b06a244914,0x101102111000,[.raw 2 0x375f57f 10 0x12f020b040134020c04]⟩,⟨2,0x286308db1fea69d11e,0x100100111200,[.raw 2 0x37df57f 23 0x136020b040a340530052f052c02160214040e020d0f11]⟩,⟨2,0xa2b3134bf753971ecc,0x1101211000,[.raw 2 0x3f5dd7f 10 0x12f0201310222020c06]⟩,⟨2,0x74d979ee4e3bc33e4a,0x100100121100,[.raw 2 0x37df75f 23 0x136020b040a340532052e052c021d0214060d0a030f11]⟩,⟨2,0x28172901f39109f2bbe,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502013302]⟩,⟨2,0x14a78fb8ae5a48c1d0e,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x12d0209040131020304]⟩,⟨2,0x14f89041c21a0b8676,0x1101100110002,[.raw 2 0x175f5ff 10 0x1300222040134020304]⟩,⟨2,0x992d1a277ece1e730,0x100111200,[.raw 2 0x3fdf57f 27 0x13602012a0329012703261e210a1f1e1a0a160a1201880e02d415]⟩,⟨2,0xa50f57c7f1e51c6550,0x1101101010002,[.raw 2 0x175ddff 10 0x1300201340222020306]⟩,⟨2,0x2345abfa4cd913c650,0x110012000111,[.raw 2 0x35f7fd5 8 0x13102012f020c04]⟩,⟨2,0x1d0bad093eac4efe48,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013502]⟩,⟨2,0x15465aa971d7e34d26,0x110011001211,[.raw 2 0x35f5f75 10 0x131020304012d020904]⟩,⟨2,0xbb35ce2abb5cee348,0x10011001112,[.raw 2 0x3df5f57 10 0x1340203040130022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t648.length) := [(0xed133f8e84ba532e5c,3,15),(0x40bbb6a7907ba837280,3,16),(0x1ac4c935b1b225c0014,3,26),(0xb14a1ca20cd72353f4,13,13),(0xe102312e3d7091869c,14,14),(0x37aa27d99060ae4aa56,14,45),(0x62cd0b41b543266482,14,52),(0x374ad2a39dbc9ebec8,15,46),(0x22d66954b0cc58dc50,16,16),(0x289a0e7a38a5ab2f18c,16,36),(0x8a95153543bd3c9f9a,16,46),(0x4de650cc99e4e9350f2,16,54),(0x3f0d9f36fda2b89968,18,23),(0x24f26ef82f85be20c,18,25),(0x7b639c3c6788bdb30b4,18,35),(0x483243af12705813a2c,18,36),(0x132b55f23bc2c10ce90,19,34),(0x2b7014a2a3052b4f490,19,54),(0xd0d7151866256d2da04,20,35),(0x9f4465dbb9c867a596,20,54),(0x141decc228ac9108b0,22,25),(0x1b416d0c4978adbc896,22,46),(0x391894b3df7607d2a7c,23,35),(0x1b9ca83b0c8f3fe39ec,23,36),(0xa92accca6d809dc69c,23,46),(0x2feb692188189c8c360,23,54),(0xe11fee09f03f40fbaa4,24,35),(0x60fd92250b1cd627812,24,45),(0x1e45aefb06213cf0c,25,31),(0x12deaa0547ee94b8d92,25,46),(0x33a97fefc15f5a473c,25,48),(0xb6befd8bf1d9a7ede,25,53),(0x2e2d829b9830dcd1b86,26,46),(0x1c4634e945ff0d331bc,27,35),(0x199cfa78dc8d93b7f1c,27,49),(0x4ac352acc82a4ed2b38,28,34),(0x84e3462abb846d3468,28,36),(0x4426c4e467e049749c8,28,54),(0x1a027f0171d45fb1188,29,29),(0x154315777a29ab12a,29,43),(0x3fd2030a63004917e0a,29,47),(0xee1285d3ba771e7f9e,29,49),(0xfedd6707b31d4ff44,30,31),(0x1da106c592bb9887494,30,36),(0x116dff86fdb8789effa,30,46),(0x15c6e281c7d4908f454,30,54),(0x3e069e36783297f810,31,31),(0x4b3e010162d611ebdb8,31,35),(0x7843ebd0a8769d089f0,31,36),(0xbe6cb9bf28cbebb570,31,54),(0x3acd33606f63bc41e58,32,46),(0xae9e8b19126a050474,33,34),(0x3e18ae06f77822fabc0,33,36),(0x5738dfcae9707611d5e,33,54),(0x6dc884b563dde70732,34,41),(0x56aa646587395d897e,34,43),(0xc670a9fc693a7e26a2,35,48),(0x8b59a552c33163714,37,39),(0xc98b0bcd674de395d,37,43),(0x147b209d6c59dfdb27,38,48),(0x14bbd7af6df2e2332,39,42),(0x114d6d98d939a4df81,39,48),(0x2c6c8484a4f2b5f778,39,49),(0x1672afdae29150b054,39,52),(0x7fc9b0c0d3cbe28ba,41,47),(0x3b21db26952b85c79d,42,52),(0x84aa08c75d71aae97f,42,54),(0x8caef0de55b06b40,43,43),(0x1035b5edebc26bf679,43,45),(0x14e8aa0fc8c059f72d,43,48),(0x2e472ea2d76b29385b,43,54),(0x223b46b3d53981bf73d,44,53),(0x718025ee44297b5a002,47,47),(0x42ed8163d26b94698ab,48,49)]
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
theorem conclusion : AffineWireTree.Solves t648 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N648

namespace W113Vega13.C04.N652
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t652
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t652.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x13d67f660b366fdd24,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,0x19c36d57f1e5d53c88,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201330131012e06]⟩,⟨2,0x1215bf3738e83d3e18,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013102]⟩,⟨2,0x7a58674fb9fc6fc8,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x12d02090401390135013106]⟩,⟨2,0xfa919cb82ef2d48c,0x1001120111000,[.raw 2 0x1f5f57f 6 0x12e02013102]⟩,⟨2,0x965208ae902488d98,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013602]⟩,⟨2,0xb1a52f6e4c207a0b0,0x1000110121100,[.raw 2 0x1fd775f 10 0x131012e012c06013302]⟩,⟨2,0x3b66e382ea0e8914c,0x2111011000011,[.raw 2 0x3575ff5 6 0x13602012c02]⟩,⟨2,0x5d1fa75e4b4b575d0,0x1101211000,[.raw 2 0x3f5dd7f 10 0x12f0201310222020c06]⟩,⟨2,0xbd575b8937234a278,0x2010110101100,[.raw 2 0x3dd775f 10 0x1350201390136012d06]⟩,⟨2,0x3042746a7e60fbeb88,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020131020c04]⟩,⟨2,0x13edee4c538192e92c,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x136012f012d0601390135013106]⟩,⟨2,0xf90d739cd1fcd8f0,0x11011000211,[.raw 2 0x3d75ff5 10 0x134020904012c020b04]⟩,⟨2,0x6ef080dfa66c91140,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04012f02]⟩,⟨2,0x99541d3a258f217d8,0x111001020011,[.raw 2 0x357dff5 10 0x133020131012e012c06]⟩,⟨2,0x15766fdd2c36e91f5c,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310222020c06012f02]⟩,⟨2,0xeaf9b37632a579ab8,0x110012000111,[.raw 2 0x35f7fd5 13 0x131020138012f012c01250209]⟩,⟨2,0xf4d7dc32f8a32c3a8,0x2101001010011,[.raw 2 0x377ddf5 10 0x1390136012d06013502]⟩,⟨2,0x28e471619e3f0f0c2c,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t652.length) := [(0xf7420d91b801885f8,11,32),(0x56308e669505d5cd0,11,43),(0x251bb586ed86886a58,13,48),(0x646ee4d814d44f07d0,13,50),(0x1ecdb338823436539c,13,54),(0x16b040354d5cecb630,13,55),(0x42c217a5f430c8fa28,13,57),(0x2ab98d4aa95ebfbff8,14,52),(0x13242e210e719c00f8,14,54),(0xd75a4f4e99b72a2a8,15,15),(0x467819829f5a6a4308,15,36),(0x9929c46aec95b849c,15,52),(0x1554e08a11c6f14b84,15,53),(0xc563a086a2b4bcece,15,57),(0x39e51fd65b10312b50,16,34),(0xf09c1a9e03f77bd36,16,57),(0x44fb8c21b104331e38,18,35),(0x542616e90836d4c980,18,45),(0x2b5c582c83dd196316,18,57),(0x53f2f4844857c4bb20,20,34),(0xb8bc4db7eb237fb140,20,35),(0x659d1ad9a51dd1b960,20,52),(0x34fe6c1cdaca31d8e4,22,46),(0x94ab19b5a0ce61dd6,22,57),(0x6e6049b9ddfe582128,23,34),(0x1cc5bd42d31059a18,23,36),(0x476423c5d02396a7fc,23,46),(0x68bad4f67cf2426928,24,35),(0x6db20494549ce94158,24,45),(0x347301d7745a885050,24,52),(0x2e9f939a6005e8f204,25,48),(0x10def21cb0504d7d18,26,34),(0x469423b6ac480d8e1a,26,57),(0xa91a87c9fe366b4f0,27,47),(0x438dfa2c436c532df0,27,52),(0x5bef80888fa7d3280,27,57),(0x3f82ec81b41f74988,28,29),(0xd4fa2f012f67cb8298,28,34),(0xa916c750d2b1fe5108,28,36),(0xccc34153cd6989088,28,47),(0x3c71a83af6f633c45c,28,57),(0x1083ae2e9771476160,29,49),(0x229c545673a7d10680,30,34),(0xf81badb352e99298,31,31),(0x19cf7705a5641cadda0,31,36),(0x269014f0b085fceee,31,57),(0x1d9d2021b3e3607794,32,48),(0xdaac54d1218450250,32,55),(0x60413faf882e0abff8,33,34),(0x28dd619c11a496038e,33,57),(0x14593ce58ffe927afc,34,41),(0x178bc320a2197ca910,34,43),(0x63b8d187df900d60c,35,42),(0x4ac7ccca650f660e4,35,43),(0x13c0a4abf44e460ff70,35,48),(0x595dce4ca34e404d9a,37,55),(0x14375f5075c75b85a,38,48),(0x634d381e5199fc034,38,57),(0xb46ff097a3ac65f6,39,43),(0x2f2280aa8899b650,39,47),(0x3cacde08292df80e,39,48),(0x2b1a1540249bcb5a2,39,50),(0xb02e6236430158dc,41,55),(0x2d6883e1855f12ec3,41,57),(0xf02a8b51c540dd6f,42,57),(0xad8f8933871555e,43,43),(0x110e65a0f43aa6fa78,43,48),(0x127d82e4472faa3f26,44,44),(0x1154a6cfc3a7d12c2e,45,45),(0x1669b8d45e0579fe698,47,47),(0xb8e358782af604680,48,50),(0x4405cbc0a393c29d6,54,54),(0x151e58d1b8df42cd54,55,55)]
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
theorem conclusion : AffineWireTree.Solves t652 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N652

namespace W113Vega13.C04.N653
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t653
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t653.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,50404,0x1100100111200,[.raw 2 0x17df57f 10 0x12c020b040134020904]⟩,⟨2,95920,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,51609,0x1100100121100,[.raw 2 0x17df75f 12 0x12c020b0401340133012e06]⟩,⟨2,0x2980b,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201330131012e06]⟩,⟨2,45604,0x1000110121100,[.raw 2 0x1fd775f 10 0x131012e012c06013302]⟩,⟨2,2659,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1340222020c06012f020b04]⟩,⟨2,85674,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310222020c06012f02]⟩,⟨2,36014,0x1001102111000,[.raw 2 0x1f5f57f 13 0x138012f012c01250209013102]⟩,⟨2,0x20daa,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020131020c04]⟩,⟨2,19352,0x2111011000011,[.raw 2 0x3575ff5 6 0x13602012c02]⟩,⟨2,45691,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04012f02]⟩,⟨2,57704,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013502]⟩,⟨2,37849,0x2010110100100,[.raw 2 0x3dd77df 8 0x139020138020b04]⟩,⟨2,15633,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502013302]⟩,⟨2,13527,0x2001001011011,[.raw 2 0x3f7dd75 8 0x138020139020b04]⟩,⟨2,54234,0x2101001011011,[.raw 2 0x377dd75 8 0x138020b04013902]⟩,⟨2,83562,0x110012000111,[.raw 2 0x35f7fd5 13 0x131020138012f012c01250209]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t653.length) := [(1575,0,0),(2285,0,1),(629,0,2),(2147,0,3),(2868,0,4),(1899,0,5),(1861,0,6),(2634,0,7),(2203,0,8),(1126,0,9),(2287,0,10),(2601,0,11),(3072,0,12),(0x184978,0,34),(2620,1,1),(4226,1,2),(780,1,3),(1353,1,4),(974,1,5),(994,1,6),(1773,1,7),(1400,1,8),(151,1,9),(1944,1,10),(2766,1,11),(1827,1,12),(3252,2,2),(1476,2,3),(59,2,4),(1300,2,5),(1242,2,6),(967,2,7),(897,2,8),(1742,2,9),(1736,2,10),(3109,2,11),(955,2,12),(711,3,3),(2209,3,4),(2483,3,5),(2469,3,6),(2693,3,7),(2575,3,8),(2886,3,9),(1976,3,10),(0x61ae43,3,11),(2053,3,12),(1076,3,15),(0x38db8,3,29),(0x6f2d30,3,36),(0x203ac4,3,46),(0x40172,3,47),(0x198210,3,57),(1490,4,4),(2317,4,5),(2301,4,6),(2728,4,7),(2372,4,8),(2283,4,9),(2139,4,10),(1477,4,11),(2826,4,12),(1263,5,5),(2517,5,6),(2081,5,7),(2425,5,8),(2812,5,9),(2077,5,10),(1592,5,11),(1897,5,12),(1266,6,6),(2059,6,7),(2432,6,8),(2832,6,9),(2153,6,10),(1655,6,11),(1879,6,12),(1251,7,7),(1986,7,8),(1849,7,9),(2149,7,10),(2390,7,11),(2998,7,12),(0x29c038,7,34),(1044,8,8),(3032,8,9),(2184,8,10),(2287,8,11),(2100,8,12),(1299,9,9),(2043,9,10),(862,9,11),(1311,9,12),(0x25dd4d,9,35),(1113,10,10),(2316,10,11),(2063,10,12),(1171,11,11),(1906,11,12),(0xbbad3,11,29),(0x289579,11,36),(62503,11,43),(1722,12,12),(0x65510,15,34),(64110,16,24),(34587,16,34),(0x83814,16,52),(33007,18,43),(22982,18,47),(0x32cac,22,34),(0x27cc2,23,34),(0x7ad43,24,36),(0x3dc85,24,57),(28183,25,56),(0x4ed09,28,34),(0xd754a,30,34),(1835,31,43),(0x2dd80,31,47),(0x40acd,31,52),(0x908bc,34,35),(0xd775b,34,36),(36808,34,41),(0xf74a0,34,53),(0xa2a80,34,54),(9586,35,39),(8638,35,43),(0xb369d,35,44),(0x5b8d5,35,45),(0x906de,35,46),(0x4a34b,35,47),(0x1bfa8b,35,48),(0x12e8c7,35,53),(0x3ba0a,35,55),(0x267456,35,56),(0xcdd54,36,40),(30058,36,43),(0xfe009,36,47),(0xfd9d7,36,49),(0x2accff,36,55),(90,39,43),(14817,39,49),(10660,39,52),(2689,43,43),(13903,43,46),(48101,43,53),(25387,43,57),(0x62bc4,46,50),(0x62c37,46,52),(30647,46,55),(0x8b007,46,56),(0xbea2c,47,47),(0x74aef,48,54),(0x2bc6b,51,54),(0x1aef30,52,54),(93874,52,57),(0x30371,54,56),(88034,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1257,![7,19,-37,-25,0,10,10,-16,13,22,9,1,-40]),(20487,![3,3,2,-2,-3,-2,-2,4,1,-2,2,-4,-2]),(999,![31,15,-40,-4,24,-7,-7,19,0,-23,1,-1,30]),(47891,![2,0,-2,0,1,0,0,-1,2,-1,3,1,-4]),(1789,![12,12,-14,-23,-8,0,0,1,-16,40,1,5,-4]),(1716,![4,-2,11,-40,-6,-1,-1,14,15,-12,-1,-39,-9]),(728,![11,40,36,-24,-18,-18,-18,-4,-12,-30,5,39,0])]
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
theorem conclusion : AffineWireTree.Solves t653 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N653

namespace W113Vega13.C04.N654
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t654
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t654.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,16353,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020131020904]⟩,⟨2,0x21809,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201330131012e06]⟩,⟨2,59895,0x1100100121100,[.raw 2 0x17df75f 12 0x12c020b0401340133012e06]⟩,⟨2,71669,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502013302]⟩,⟨2,55791,0x1000110121100,[.raw 2 0x1fd775f 10 0x131012e012c06013302]⟩,⟨2,76482,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201310209020306]⟩,⟨2,2255,0x110110201100,[.raw 2 0x35d7f5f 29 0x1380203045f32052f022b0221121d1419021602121410020d50036417]⟩,⟨2,1827,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12d020136020304]⟩,⟨2,3367,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x136012f012d060131020304]⟩,⟨2,0x1ee16,0x1102111000,[.raw 2 0x3f5f57f 10 0x12f0201360131012c06]⟩,⟨2,6321,0x1101211000,[.raw 2 0x3f5dd7f 12 0x12f0201360131012c022208]⟩,⟨2,34883,0x101101211000,[.raw 2 0x375dd7f 14 0x12f020b0401360134012c022208]⟩,⟨2,88918,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013502]⟩,⟨2,0x1b874,0x110012000111,[.raw 2 0x35f7fd5 10 0x131020136012f012c06]⟩,⟨2,10842,0x110012001111,[.raw 2 0x35f7f55 12 0x1310203040136012f012d06]⟩,⟨2,85361,0x1010010200111,[.raw 2 0x1df7fd5 14 0x1360134012c022208012f020b04]⟩,⟨2,60704,0x1001001210011,[.raw 2 0x1f7ddf5 29 0x5f32052f022b0221121d1419021602121410020d500364170138020304]⟩,⟨2,48865,0x110110201110,[.raw 2 0x35d7f57 27 0x19381933192e012b2d220a1f0a1e011c011a0b102d034b17013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t654.length) := [(1883,0,0),(5392,0,1),(6467,0,2),(6067,0,3),(7092,0,4),(6001,0,5),(6891,0,6),(5573,0,7),(6290,0,8),(5240,0,9),(4834,0,10),(6296,0,11),(6415,0,12),(0x1b2a0e,0,36),(2249,1,1),(7293,1,2),(5808,1,3),(5128,1,4),(6397,1,5),(6845,1,6),(5429,1,7),(6968,1,8),(5504,1,9),(5692,1,10),(5740,1,11),(6615,1,12),(2557,2,2),(5867,2,3),(6433,2,4),(6158,2,5),(5788,2,6),(6722,2,7),(5808,2,8),(6310,2,9),(6259,2,10),(6089,2,11),(5484,2,12),(3077,3,3),(6185,3,4),(6063,3,5),(6052,3,6),(6089,3,7),(6049,3,8),(6080,3,9),(6050,3,10),(6090,3,11),(6091,3,12),(0xe5169,3,16),(0x58140,3,20),(0x2edb4,3,30),(0x21ebd4,3,34),(0x3932f6,3,36),(0xaf87a,3,40),(0x19cea4,3,44),(0xcefe6,3,46),(0x12c322,3,47),(0x260403,3,56),(2272,4,4),(6176,4,5),(6035,4,6),(5405,4,7),(5996,4,8),(7011,4,9),(6944,4,10),(6656,4,11),(6065,4,12),(2482,5,5),(5673,5,6),(6758,5,7),(6331,5,8),(5438,5,9),(6735,5,10),(6758,5,11),(6190,5,12),(2679,6,6),(6632,6,7),(5426,6,8),(6347,6,9),(6527,6,10),(6069,6,11),(6254,6,12),(2310,7,7),(6364,7,8),(6330,7,9),(5547,7,10),(5941,7,11),(5262,7,12),(2072,8,8),(7516,8,9),(5974,8,10),(6299,8,11),(6602,8,12),(2047,9,9),(5588,9,10),(5370,9,11),(6182,9,12),(2299,10,10),(4972,10,11),(6307,10,12),(1984,11,11),(6377,11,12),(0x209105,11,44),(2118,12,12),(0x7782c,13,34),(0x30ccf,13,52),(22978,16,48),(667,18,43),(0xaa649,22,35),(3227,22,43),(0x27f8b,22,52),(1583,23,43),(0x29337,24,36),(34553,28,47),(69620,29,29),(35018,29,31),(0x71ede,29,34),(40875,29,48),(3400,31,43),(0xcfc13,34,34),(0x228acc,34,36),(0x21ec2e,34,46),(0xcbf0e,34,50),(0xcbcf1,34,52),(0x2358f8,34,53),(0x1300eb,34,54),(70121,35,43),(0xc440b,35,46),(0x251fc1,35,48),(0xaeebd,35,53),(65,36,43),(0xcdb1c,36,50),(0x1a3ef5,36,52),(0x11d501,36,55),(0x3d663,36,56),(12164,39,47),(9750,39,48),(8205,39,56),(12809,40,43),(2564,42,43),(1513,43,43),(30532,43,44),(4072,43,50),(28746,43,53),(32983,43,56),(0x8c620,44,44),(39543,44,46),(0xacc6f,44,56),(9199,45,48),(1192,45,50),(0xcebfe,46,50),(0xfb9aa,46,52),(0x3f293,47,47),(0xe4e39,47,50),(0xc454f,47,56),(0x27afe,49,53),(0x1d234,50,50),(0xc1302,52,53),(0x110899,52,54),(0x1164e7,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(270,![6,-25,23,0,-40,11,10,-31,4,20,9,13,-9]),(2485,![4,13,-18,0,8,9,8,-16,15,-1,-2,-2,-40]),(628,![38,-5,4,0,-10,6,-9,3,14,-12,3,-40,3]),(438,![40,34,-18,0,-16,-7,-24,15,-30,35,31,21,-7]),(47,![4,-3,9,0,-9,-40,-4,14,40,-34,34,29,-10])]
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
theorem conclusion : AffineWireTree.Solves t654 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N654

namespace W113Vega13.C04.N655
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t655
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t655.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x25be6e72ba9215e9c1515e,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013602]⟩,⟨2,0x34dff30b60e1bd87ebc77a,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201330131012e06]⟩,⟨2,0x386dde2e2b2c34459acd0,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201310209020306]⟩,⟨2,0x229ec8663af52d432d25e,0x1100100110200,[.raw 2 0x17df5ff 12 0x12d020b0401340209020306]⟩,⟨2,0xfa484ef726723ae2cf4f6,0x1100100111200,[.raw 2 0x17df57f 10 0x12c020b040134020904]⟩,⟨2,0xf97c008175001cfe98430,0x1001010101120,[.raw 2 0x1f7775f 10 0x1370209040133022404]⟩,⟨2,0x20e226d228a7abb4e5d630,0x1000110121100,[.raw 2 0x1fd775f 10 0x131012e012c06013302]⟩,⟨2,0x28c8fae79564c53e298642,0x1000010201110,[.raw 2 0x1ff7f57 35 0x1370202933301e13202933104a62d022a16290b2603c22204a61c01c81b141a0cc017]⟩,⟨2,0x2082875c24d9cfd0651c36,0x1000010101120,[.raw 2 0x1ff775f 24 0x137020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x16161ce95c15060a7008a6,0x1010010201110,[.raw 2 0x1df7f57 14 0x137020a0401310130012f022208]⟩,⟨2,0x54196f154e7dccdda4a02,0x1001120111000,[.raw 2 0x1f5f57f 6 0x12e02013102]⟩,⟨2,0xd948b0ee0090680412926,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x136012f012d060131020304]⟩,⟨2,0x79f3c11961ab6d684ac4c,0x11101210001,[.raw 2 0x3d5ddfd 34 0x5f3501b4347d323c2f372d01291e25018222561d461c24180a1602ac190137020b04]⟩,⟨2,0xf9875b18c88047cf0d638,0x111101010021,[.raw 2 0x355ddfd 24 0x329012702261e21661d0a1b141a0a160a12029813013702]⟩,⟨2,0x4083124f531efba49d8c58,0x1102111000,[.raw 2 0x3f5f57f 10 0x12f0201360131012c06]⟩,⟨2,0x4d2fe42289b9bd0cd8c30,0x1101211000,[.raw 2 0x3f5dd7f 12 0x12f0201360131012c022208]⟩,⟨2,0xd45083a9ab83c086378c,0x111001020011,[.raw 2 0x357dff5 10 0x133020131012e012c06]⟩,⟨2,0x2d1228d4daeff4a4ae6aa,0x111001021011,[.raw 2 0x357df75 12 0x1330203040131012e012d06]⟩,⟨2,0x963513f9b66516bf5f6b6,0x1010010200111,[.raw 2 0x1df7fd5 14 0x1360134012c022208012f020b04]⟩,⟨2,0x21a47a143792f8cfc1cadc,0x2111011000011,[.raw 2 0x3575ff5 6 0x13602012c02]⟩,⟨2,0xc4a525c9fdaad389c06b6,0x2000010101110,[.raw 2 0x3ff7757 8 0x137020130020a04]⟩,⟨2,0x17187b260bf692bfe88260,0x110012000111,[.raw 2 0x35f7fd5 10 0x131020136012f012c06]⟩,⟨2,0x1290edbe6d15a4c4cad07e,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1360131012c06012f02]⟩,⟨2,0x14a06af2cc2507ceca0f2e,0x10021000111,[.raw 2 0x3dfdfd5 8 0x13402012e020b04]⟩,⟨2,0xbc42ac175c32e67739e9a,0x110021000111,[.raw 2 0x35fdfd5 6 0x13102012e02]⟩,⟨2,0x3e35770df2eb5edc2eccc,0x10011000112,[.raw 2 0x3df5fd7 10 0x1340201300222020306]⟩,⟨2,0x322028b209c70b32df2754,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013502]⟩,⟨2,0xe412c228991df93c21470,0x2101001010011,[.raw 2 0x377ddf5 10 0x1370133013006013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t655.length) := [(0x9df1cfa50d6f4b4f9e3ad8,0,23),(0x5e04e55c3b3602afc22cf8,3,13),(0xf04e0be2d94a6ead64074,3,23),(0x4261dfae50684f680a530,3,25),(0x198f749f69f31ebca471ae,11,43),(0x434de4ddc90357119f832c,13,13),(0x7599618021f0cedb37a7d2,13,48),(0x34c3a191413f5b0dccb03c,13,52),(0x12cfa1d9f1a7ad9cd1ce78,14,14),(0xfe999c15c0ea466cd946,14,38),(0x53d847e67fdde5e7e824ea,14,50),(0x45cb6c913b61afe7772c0,15,15),(0x5d8209ed6352eb0981bed4,15,31),(0x46556d8b0cecdd10d4f528,15,34),(0x379a8991548449a35546c0,15,44),(0xb77beeb7abf6b7ab1257c,15,53),(0xef08218f5b253c23e1ce8,16,34),(0x28fa7f3eafea768a1dcb4,18,35),(0x207a8a52ed979ec5b9c682,18,50),(0xe32a0ff54686bd68bc867a,20,52),(0xa7b08fccffbbcbcfd049d4,22,35),(0xe6be0f81546837d7814,22,38),(0xf19ac1134aa7baa0510a,22,50),(0x27971fdc2d40e7faa339fe,22,52),(0x107b0f64eb98e14d8f59550,22,55),(0x1e27fe77a8aa1836a30a1d0,24,34),(0x2e8973675b57e51740aff0,24,45),(0xbd2202c296a07c2c86450,24,53),(0x2c6611e644f6f772741ea6,25,48),(0x6f317bac96981b47b31c3a,26,46),(0x5f14bbdc343d4792434994,26,48),(0x10b71d4f3fff951c60d4aa,26,55),(0x6deda6d46009e45ed2518,27,45),(0x6874c67f3e814c2a1e0c7c,27,52),(0x2f3b69b1e1838ed65984cc,28,28),(0x10fae2efc01db666eec2ac,29,29),(0xf187b686e585fee30d20,29,43),(0x63e6f6c29c2072d3bf60ba,29,52),(0x23df875780686ee0ac00e8,31,31),(0x3cf7c38ffaa1d2306359f8,31,36),(0x4e7ba22f989dd16c99c0ea,31,45),(0x2a1d78788d7e6dd1d16a5e,31,52),(0x936633db6b100601022e26,32,48),(0xac02ff5cd4d9294bd0c2c0,33,34),(0x43ae2ac85c1a618e1e8016,33,55),(0x7dee09e311dad79f49798,34,38),(0x1c9e47e72d5e02722dd22a,34,41),(0x568941705fee53b10782,34,42),(0x273df4992bd607851cb34,34,43),(0x78f542a33ff0664b6f082,35,39),(0x2741952a58e7e002a104a,37,43),(0x46536626d7e8adef5896f,38,50),(0x2d91c72707cd6402af71f,38,53),(0xb7ba4e2169ea9abc0fab8,38,55),(0xb561a21b811ebfb91d88,39,43),(0x8ce1af762358f10f7f2784,40,46),(0x23eee8032e4dfade7549c,42,47),(0x770e362a2a70b1e0ef0e,43,43),(0x437b96e687c49efc7a237,43,45),(0x3c78317a2e2c44f06e759,43,46),(0x18fe970781491bf5705fbc,43,48),(0x7f2d569c01cbd2c69cab2,43,55),(0x1178e2ffc093cc5061f1c09,47,47),(0xb2bd9d2228a14b6735877d,51,54)]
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
theorem conclusion : AffineWireTree.Solves t655 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N655

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve655 : AffineWireTree.Solves t655 goal := N655.conclusion
theorem solve654 : AffineWireTree.Solves t654 goal := N654.conclusion
theorem solve653 : AffineWireTree.Solves t653 goal := N653.conclusion
theorem solve652 : AffineWireTree.Solves t652 goal := N652.conclusion
theorem solve651 : AffineWireTree.Solves t651 goal := AffineWireTree.combine t651 l651 goal solve652 solve653
theorem solve650 : AffineWireTree.Solves t650 goal := AffineWireTree.combine t650 l650 goal solve651 solve654
theorem solve649 : AffineWireTree.Solves t649 goal := AffineWireTree.combine t649 l649 goal solve650 solve655
theorem solve648 : AffineWireTree.Solves t648 goal := N648.conclusion
theorem solve647 : AffineWireTree.Solves t647 goal := AffineWireTree.combine t647 l647 goal solve648 solve649
theorem solve646 : AffineWireTree.Solves t646 goal := N646.conclusion
theorem solve645 : AffineWireTree.Solves t645 goal := AffineWireTree.combine t645 l645 goal solve646 solve647
theorem solve644 : AffineWireTree.Solves t644 goal := N644.conclusion
theorem solve643 : AffineWireTree.Solves t643 goal := N643.conclusion
theorem solve642 : AffineWireTree.Solves t642 goal := N642.conclusion
theorem solve641 : AffineWireTree.Solves t641 goal := AffineWireTree.combine t641 l641 goal solve642 solve643
theorem solve640 : AffineWireTree.Solves t640 goal := N640.conclusion
theorem solve639 : AffineWireTree.Solves t639 goal := N639.conclusion
theorem solve638 : AffineWireTree.Solves t638 goal := AffineWireTree.combine t638 l638 goal solve639 solve640
theorem solve637 : AffineWireTree.Solves t637 goal := N637.conclusion
theorem solve636 : AffineWireTree.Solves t636 goal := AffineWireTree.combine t636 l636 goal solve637 solve638
theorem solve635 : AffineWireTree.Solves t635 goal := AffineWireTree.combine t635 l635 goal solve636 solve641
theorem solve634 : AffineWireTree.Solves t634 goal := AffineWireTree.combine t634 l634 goal solve635 solve644
theorem solve633 : AffineWireTree.Solves t633 goal := N633.conclusion
theorem solve632 : AffineWireTree.Solves t632 goal := N632.conclusion
theorem solve631 : AffineWireTree.Solves t631 goal := AffineWireTree.combine t631 l631 goal solve632 solve633
theorem solve630 : AffineWireTree.Solves t630 goal := AffineWireTree.combine t630 l630 goal solve631 solve634
theorem solve629 : AffineWireTree.Solves t629 goal := N629.conclusion
theorem solve628 : AffineWireTree.Solves t628 goal := N628.conclusion
theorem solve627 : AffineWireTree.Solves t627 goal := N627.conclusion
theorem solve626 : AffineWireTree.Solves t626 goal := N626.conclusion
theorem solve625 : AffineWireTree.Solves t625 goal := N625.conclusion
theorem solve624 : AffineWireTree.Solves t624 goal := AffineWireTree.combine t624 l624 goal solve625 solve626
theorem solve623 : AffineWireTree.Solves t623 goal := AffineWireTree.combine t623 l623 goal solve624 solve627
theorem solve622 : AffineWireTree.Solves t622 goal := AffineWireTree.combine t622 l622 goal solve623 solve628
theorem solve621 : AffineWireTree.Solves t621 goal := AffineWireTree.combine t621 l621 goal solve622 solve629
theorem solve620 : AffineWireTree.Solves t620 goal := AffineWireTree.combine t620 l620 goal solve621 solve630
theorem solve619 : AffineWireTree.Solves t619 goal := AffineWireTree.combine t619 l619 goal solve620 solve645
theorem solve618 : AffineWireTree.Solves t618 goal := N618.conclusion
theorem solve617 : AffineWireTree.Solves t617 goal := N617.conclusion
theorem solve616 : AffineWireTree.Solves t616 goal := AffineWireTree.combine t616 l616 goal solve617 solve618
theorem solve615 : AffineWireTree.Solves t615 goal := AffineWireTree.combine t615 l615 goal solve616 solve619
theorem solve614 : AffineWireTree.Solves t614 goal := N614.conclusion
theorem solve613 : AffineWireTree.Solves t613 goal := N613.conclusion
theorem solve612 : AffineWireTree.Solves t612 goal := N612.conclusion
theorem solve611 : AffineWireTree.Solves t611 goal := AffineWireTree.combine t611 l611 goal solve612 solve613
theorem solve610 : AffineWireTree.Solves t610 goal := N610.conclusion
theorem solve609 : AffineWireTree.Solves t609 goal := AffineWireTree.combine t609 l609 goal solve610 solve611
theorem solve608 : AffineWireTree.Solves t608 goal := AffineWireTree.combine t608 l608 goal solve609 solve614
theorem solve607 : AffineWireTree.Solves t607 goal := N607.conclusion
theorem solve606 : AffineWireTree.Solves t606 goal := N606.conclusion
theorem solve605 : AffineWireTree.Solves t605 goal := N605.conclusion
theorem solve604 : AffineWireTree.Solves t604 goal := AffineWireTree.combine t604 l604 goal solve605 solve606
theorem solve603 : AffineWireTree.Solves t603 goal := AffineWireTree.combine t603 l603 goal solve604 solve607
theorem solve602 : AffineWireTree.Solves t602 goal := N602.conclusion
theorem solve601 : AffineWireTree.Solves t601 goal := N601.conclusion
theorem solve600 : AffineWireTree.Solves t600 goal := AffineWireTree.combine t600 l600 goal solve601 solve602
theorem solve599 : AffineWireTree.Solves t599 goal := N599.conclusion
theorem solve598 : AffineWireTree.Solves t598 goal := N598.conclusion
theorem solve597 : AffineWireTree.Solves t597 goal := AffineWireTree.combine t597 l597 goal solve598 solve599
theorem solve596 : AffineWireTree.Solves t596 goal := N596.conclusion
theorem solve595 : AffineWireTree.Solves t595 goal := N595.conclusion
theorem solve594 : AffineWireTree.Solves t594 goal := N594.conclusion
theorem solve593 : AffineWireTree.Solves t593 goal := AffineWireTree.combine t593 l593 goal solve594 solve595
theorem solve592 : AffineWireTree.Solves t592 goal := AffineWireTree.combine t592 l592 goal solve593 solve596
theorem solve591 : AffineWireTree.Solves t591 goal := AffineWireTree.combine t591 l591 goal solve592 solve597
theorem solve590 : AffineWireTree.Solves t590 goal := AffineWireTree.combine t590 l590 goal solve591 solve600
theorem solve589 : AffineWireTree.Solves t589 goal := AffineWireTree.combine t589 l589 goal solve590 solve603
theorem solve588 : AffineWireTree.Solves t588 goal := N588.conclusion
theorem solve587 : AffineWireTree.Solves t587 goal := AffineWireTree.combine t587 l587 goal solve588 solve589
theorem solve586 : AffineWireTree.Solves t586 goal := N586.conclusion
theorem solve585 : AffineWireTree.Solves t585 goal := AffineWireTree.combine t585 l585 goal solve586 solve587
theorem solve584 : AffineWireTree.Solves t584 goal := AffineWireTree.combine t584 l584 goal solve585 solve608
theorem solve583 : AffineWireTree.Solves t583 goal := AffineWireTree.combine t583 l583 goal solve584 solve615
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
    have v397 : Valid t397 x := by
      refine push_valid 38 t299 ⟨negLinear l299, true⟩ x v299 ?_
      change 0 < evalLinear (negLinear l299) x
      rw [evalLinear_neg, e299]
      exact neg_pos.mpr (hneg 1198 (by decide))
    have e397 : evalLinear l397 x = signedMass w 4920 := eval_mask w 4920 l397 (by decide +kernel)
    have v583 : Valid t583 x := by
      refine push_valid 38 t397 ⟨negLinear l397, true⟩ x v397 ?_
      change 0 < evalLinear (negLinear l397) x
      rw [evalLinear_neg, e397]
      exact neg_pos.mpr (hneg 4920 (by decide))
    exact solve583 x (fun j => hw.nonneg _) (weights_mass w hw) v583
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
