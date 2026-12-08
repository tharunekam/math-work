import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
def t1040 := AffineClosure.positive t1039 l1039
def l1040 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1041 := AffineClosure.positive t1040 l1040
def l1041 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t1042 := AffineClosure.positive t1041 l1041
def l1042 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t1043 := AffineClosure.positive t1042 l1042
def l1043 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t1044 := AffineClosure.positive t1043 l1043
def l1044 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1045 := AffineClosure.positive t1044 l1044
def t1046 := AffineClosure.negative t1044 l1044
def t1047 := AffineClosure.negative t1043 l1043
def l1047 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1048 := AffineClosure.positive t1047 l1047
def l1048 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1049 := AffineClosure.positive t1048 l1048
def t1050 := AffineClosure.negative t1048 l1048
def l1050 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t1051 := AffineClosure.positive t1050 l1050
def t1052 := AffineClosure.negative t1050 l1050
def l1052 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1053 := AffineClosure.positive t1052 l1052
def l1053 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t1054 := AffineClosure.positive t1053 l1053
def t1055 := AffineClosure.negative t1053 l1053
def t1056 := AffineClosure.negative t1052 l1052
def t1057 := AffineClosure.negative t1047 l1047
def l1057 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1058 := AffineClosure.positive t1057 l1057
def l1058 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1059 := AffineClosure.positive t1058 l1058
def l1059 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1060 := AffineClosure.positive t1059 l1059
def t1061 := AffineClosure.negative t1059 l1059
def t1062 := AffineClosure.negative t1058 l1058
def t1063 := AffineClosure.negative t1057 l1057
def l1063 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1064 := AffineClosure.positive t1063 l1063
def t1065 := AffineClosure.negative t1063 l1063
def t1066 := AffineClosure.negative t1042 l1042
def l1066 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1067 := AffineClosure.positive t1066 l1066
def l1067 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1068 := AffineClosure.positive t1067 l1067
def l1068 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1069 := AffineClosure.positive t1068 l1068
def t1070 := AffineClosure.negative t1068 l1068
def t1071 := AffineClosure.negative t1067 l1067
def l1071 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1072 := AffineClosure.positive t1071 l1071
def t1073 := AffineClosure.negative t1071 l1071
def l1073 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t1074 := AffineClosure.positive t1073 l1073
def t1075 := AffineClosure.negative t1073 l1073
def t1076 := AffineClosure.negative t1066 l1066
def l1076 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t1077 := AffineClosure.positive t1076 l1076
def l1077 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1078 := AffineClosure.positive t1077 l1077
def t1079 := AffineClosure.negative t1077 l1077
def t1080 := AffineClosure.negative t1076 l1076
def l1080 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1081 := AffineClosure.positive t1080 l1080
def t1082 := AffineClosure.negative t1080 l1080
def l1082 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t1083 := AffineClosure.positive t1082 l1082
def l1083 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1084 := AffineClosure.positive t1083 l1083
def t1085 := AffineClosure.negative t1083 l1083
def l1085 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t1086 := AffineClosure.positive t1085 l1085
def t1087 := AffineClosure.negative t1085 l1085
def t1088 := AffineClosure.negative t1082 l1082
def l1088 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1089 := AffineClosure.positive t1088 l1088
def l1089 : Linear 13 := ![1,-1,1,1,1,1,-1,1,1,-1,-1,1,-1]
def t1090 := AffineClosure.positive t1089 l1089
def l1090 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1091 := AffineClosure.positive t1090 l1090
def t1092 := AffineClosure.negative t1090 l1090
def t1093 := AffineClosure.negative t1089 l1089
def t1094 := AffineClosure.negative t1088 l1088
end W113Vega13.C04

namespace W113Vega13.C04.N1045
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1045
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1045.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x394c2901fc93408a38e9e6,0x111011000211,[.raw 2 0x3575ff5 27 0x193319321931192d012b012632230a1c141b0a180a0e6417012c02]⟩,⟨2,0x19fabdf6a99671b35956e,0x2111011000011,[.raw 2 0x3575ff5 13 0x1330130012d01250209012c02]⟩,⟨2,0x448ec0f2dd24e153862a32,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c02193319321931192d012b012632230a1c141b0a180a0e6417]⟩,⟨2,0x794271a46c2e471a7edb50,0x2000100111100,[.raw 2 0x3fdf55f 13 0x12c0201330130012d01250209]⟩,⟨2,0x1a30090517743652293ad3c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x62fc2a54c3574f6387b3e6,0x111001020011,[.raw 2 0x357dff5 10 0x131020a04012c020704]⟩,⟨2,0x899830809d2d3a240720aa,0x1001001010021,[.raw 2 0x1f7ddfd 15 0x13002192d012b012632243222190b]⟩,⟨2,0x4afd018bd2a4ed02d7b90a,0x1100100111200,[.raw 2 0x17df57f 10 0x12c020b040132020904]⟩,⟨2,0xca10b7ea33f382c2a3f82e,0x101001010021,[.raw 2 0x377ddfd 19 0x131020532052e14240a2306140210020f140f]⟩,⟨2,0x8d9588818848eac79c5d0,0x1010110101120,[.raw 2 0x1dd775f 19 0x532052e14240a2306140210020f140f013102]⟩,⟨2,0x2f2afcbee3d8b2d992f56e,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013302]⟩,⟨2,0xd23be05a865b7c0c6caa8,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1045.length) := [(0x2ad7c77511c468705ff8be,10,42),(0x2b90e02aeb4d0320e00f60,13,18),(0xa57bad9c5de71363b6c124,13,35),(0x16a6d45827d3de8e4df3b66,13,50),(0x778ce79e24b3407f145344,14,51),(0x2ff1d9f8ffed656d5521fc,15,18),(0xa8d9318904986e4966e810,16,18),(0x111e46ac59b0e067c06394,16,28),(0x2e14dcc9a71809594005c3a,16,40),(0x5a03b704ec73ee89500464,18,35),(0x968896767e68dea26231a,18,43),(0xa69fdb5be2b2ef17a18370,18,46),(0x111415ccbc8c1b611bb66b0,18,50),(0x2c8e8e925d651d7a72e5f8,19,34),(0x22b606dcd485dfb9e8cad8,20,31),(0x4259d20770b4e36efcad4,20,36),(0x177dbd8f523acd36bb6a8,20,39),(0xf9342c8cb6a9bb403de72e,20,40),(0x795949bbb5097cd2456e52,20,45),(0xc8c475d5909f6e812ea22c,20,50),(0x8ce0dd8749ea413fcef8ec,21,34),(0x96e06f2eeead7c44e3246c,21,45),(0x6d0bce6293e76686edc08,22,25),(0x206a1a23d2bfdc8479e1fc,22,34),(0x3e456c410e047b17c21d7c,22,35),(0x4b2def1c91e0a8562269c4,22,36),(0xb7796694ad7589663fca7a,22,45),(0x487ce6f6382247908cc484,22,50),(0x594bee258382ac2241c408,23,23),(0x70295e3ce0a12039ac9d8c,23,46),(0x18cc0967cb2f1a68056504,24,37),(0xacc1ace8ea6d3806e8eb4,24,39),(0x100c30a8614200e461bcce4,24,44),(0xe128fa05468ecd7c77f91a,24,47),(0x29f38434a7c22cbcd45c67c,24,48),(0x11ce49bc6800c32b2b04110,25,47),(0xe8532069d8886ab0157164,25,48),(0x118e832bc77d857625d5fd4,27,50),(0x6e3b3dc3b87ca91f1d0f30,28,30),(0xa3728dc3c80a6078e1df6c,28,34),(0x13c8f5069a481bab28fb960,28,36),(0x1232c3dc0cfbbefde7ae218,28,45),(0x1becd600f156667e8c8394e,28,49),(0x42ab99eda67b5f81f31010,29,32),(0x1578f8a2700bd625414022c,29,34),(0x102cae38b9383cdad5e1f6c,29,45),(0x150e8438894c60c6ae691f0,29,49),(0x30df8c4b7cf9db43d0ea94,30,44),(0x56d3f8978bb2a6ac3f09e8,31,36),(0x4c9989c78bcabb5e4e60fe,31,46),(0x9e831378304e1bd139bca,31,50),(0x2a00cc965cb09322da93b4,32,32),(0x247e414b3af98166e782fd6,32,49),(0x15085ac4648d933e0b5ceda,32,51),(0x315cdf6fea02fd3c89e096,33,45),(0x4fc7a05aac0a2fc68bdd28,34,39),(0xc5afa6d0fdf55d8a58e8,34,41),(0x23a06761494b35a5913b0,34,42),(0x19b6cf89a3c93ed7a1620a4,35,46),(0x7bfe11f8cc201ce7402372,35,48),(0x272ef3e95ecfcd1fe9c42d8,35,51),(0x50f66a41ce391fb271634,36,39),(0x3641fbd47fbdb2a00cfbc4,36,43),(0x143c607a08c9f6628e5926,37,43),(0x22665222c67bf359636d,38,38),(0x12da4efb794bd52a451446,38,50),(0x15cc58d41d493b23bab4a,39,39),(0x5725909ea82d340b574ca,39,43),(0x318d29d1f5caaa95926e2b,39,50),(0x4bfbab65c5655f51869893,40,41),(0x8ec8a206d3a7381f5c391,41,50),(0x120dac847dc69afa252671,42,45),(0x7a71e4357dc2682448cba,43,45),(0xa8eaceb91c3149a2acc9f7,43,51),(0x3680ed545e5b67478a886b2,44,49),(0x1c20db89ece120ef059e46e,45,46),(0x12f4739842ff96a284e6470,45,50),(0x1c6b6c81f6ed2ac797e8ca4,46,49),(0x6a499a97712295f9141bb30,48,49),(0x2fc488ea6ac45314cf85462,51,51)]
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
theorem conclusion : AffineWireTree.Solves t1045 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1045

namespace W113Vega13.C04.N1046
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1046
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1046.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x725df9c843b6f1ad87ab0,0x111011000211,[.raw 2 0x3575ff5 21 0x5320531052d0a220220021b0218040e0f11012c02]⟩,⟨2,0x691ba733c176a875907a8,0x111011020011,[.raw 2 0x3575ff5 34 0x193301fa3201fa3101e12d042901260196236422501d50185a0f3c0d03db19012c02]⟩,⟨2,0x95f516489b53585187460,0x1000100121100,[.raw 2 0x1fdf75f 34 0x12c02193301fa3201fa3101e12d042901260196236422501d50185a0f3c0d03db19]⟩,⟨2,0x93b506acd816a24c5f0bc,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c0205320531052d0a220220021b0218040e0f11]⟩,⟨2,0x111fa21ff7c81c922f7f4,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040131020a04]⟩,⟨2,0x4696c25740d5cdda6f634,0x111001020011,[.raw 2 0x357dff5 10 0x131020a04012c020704]⟩,⟨2,0x316178edb31b7d9151d48,0x1001001010021,[.raw 2 0x1f7ddfd 15 0x13002192d012b012632243222190b]⟩,⟨2,0x98a66714ceeac1f16b74c,0x1010110101120,[.raw 2 0x1dd775f 27 0x5330a32052e052c14240219021606140810020f0a0a2317013102]⟩,⟨2,0x543b6ba8ba5f2d6fc13a4,0x101001020011,[.raw 2 0x377dff5 21 0x131020a330532052f052c0a240216060f020d0f11]⟩,⟨2,0x111360b45dc759825c57e4,0x101001010021,[.raw 2 0x377ddfd 27 0x1310205330a32052e052c14240219021606140810020f0a0a2317]⟩,⟨2,0x79c65dd8ac6a3445f238,0x1110012000111,[.raw 2 0x15f7fd5 10 0x132020c020b06013302]⟩,⟨2,0x903daaf1c593b368eb32c,0x1001102111000,[.raw 2 0x1f5f57f 15 0x133012e012c012502090132020b04]⟩,⟨2,0x11688f1b5584795383b290,0x1102111000,[.raw 2 0x3f5f57f 10 0x133020132020c020b06]⟩,⟨2,0x278dcc353dddd6fac6d38,0x1101211000,[.raw 2 0x3f5dd7f 12 0x13302012f02240223020b08]⟩,⟨2,0x7db3a6300ae94fa01c7f0,0x110012000111,[.raw 2 0x35f7fd5 15 0x132020b040133012e012c01250209]⟩,⟨2,0x1e07a4eb79c87fa87dd3c,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12f0224020b06013302]⟩,⟨2,0x937e00707103f87f3e0c,0x1010010200111,[.raw 2 0x1df7fd5 12 0x12f02240223060133020b04]⟩,⟨2,0xd68a52c3126252af8aa00,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020133020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1046.length) := [(0x52df456622072ba3bd1520,0,13),(0x32a7ee7c647c1e530da2e0,0,15),(0x65880e43c0849744dc7b38,10,45),(0xa6bd3e57331a5996a6e78,10,49),(0x3cbce3a56bae8e3a3fab0,13,13),(0x1abb901ba486d8a41ff20,13,28),(0x2abd80ba0cdb027a15e104,13,49),(0x1759beaef57c08a909656c,14,48),(0x525453f0753ca489ce3e0,15,15),(0x5363a3ebbdf337797208,15,46),(0x165f74ef38dbe4b474ccc8,16,18),(0x252cbd3e79c6cbe7899450,18,35),(0xe83ad5a96f0aca87706c,18,43),(0x2bea43f963367ae17f7b70,18,48),(0x234ec4c8f844085b818aa4,18,51),(0x41d0917f67af53741d9c8,19,34),(0x57f1e38eed8451eca6dc38,20,34),(0x357499ba07f556ce7531ac,22,45),(0x6d1261dea22f6e2a4c160,22,51),(0x6988c489a64d2584b42e8,23,23),(0x48e3877f1395996ed67fca,23,34),(0xbeb1b0a2045b6cfe14198,23,51),(0x197204e086acab304c1790,24,35),(0x162470ba665add3ca1f654,24,47),(0x10f1d7ae2f6034160d79e4,24,48),(0x2bddd9c38d89c186510a44,24,50),(0x10a65a306c5c1eaabbd99c,25,47),(0x822c1acde91ea29722ba4,26,44),(0xeed8a24632e0df5307c00,27,34),(0x1fac6937ffecd3be399928,27,50),(0x45e40464caeeaf5489968,28,29),(0xd497b5857a1628251a60a,28,34),(0x75314c9542549c46da1900,28,36),(0x5c43f913969b0f01d93c,28,45),(0xdeff86d43d69490220590,29,34),(0x110972a0a4d9d3c28e0cf0,29,35),(0x16f5d60eac2b1131c07500,29,49),(0x52e0800a2518f6f786aa30,29,50),(0x53fcd8dc2cfcdf6822980,30,36),(0xe68cd4c39435ee70c27d8,31,34),(0xfaa9d37fc0cd1561ce1b0,31,35),(0x6cae6f8f22154b9db486a8,31,36),(0x2d21187c57a19f7a06e50,32,49),(0xaa1bfedb2e11a565fe6b9b,34,40),(0x3e76206d652204e38837c,34,41),(0x47ce8f42ee11188fd880d,34,43),(0x16bf5eec8a6309e198c48,35,43),(0x7da1357056b8b2a962ec8,35,44),(0x82c53af3303ed56d7c664,35,46),(0x35d9e83f779cacd3053888,35,47),(0x6a5ba02194d9dc31bbd38,36,43),(0xd0576a52a0c1e73ad38510,36,45),(0x4c75b8ec33b714f44cfa8,36,49),(0x1b60fbbc504c8ee4e3b75c,37,51),(0x205a98a70f7958589fe4,38,47),(0x1b4695b6c59c260372d74,38,48),(0x1e349449eccd4f25e2cf2,38,50),(0x109756ca1d1c48f0e986,39,42),(0x3a0380c34cc1ca67920c,39,43),(0x203373766356c0ce7d984,39,47),(0x3375dbd49c42eaf09e8ea,39,50),(0x2bbf20de0f2ef4531c4b6,41,45),(0x9f12441b8fcbc5372454,41,49),(0x5bf9c220777bf10aff2,42,43),(0x5992fde9693f3bade6a,43,43),(0x197bfb0d0fbcd0b356b060,44,44),(0x22d4c4f016b3aaa0c8a7aa,44,46),(0x1ad04210506219e487667e,45,45),(0x1d483b941861307e5f429c,45,46),(0x2e30aa8e03bcb4b150b32a,45,50),(0x610b8d43e7074332d50d6c,45,51),(0xb405a1a09d7a5508100bd2,47,50),(0x4bac5640ff9864561abcec,48,49),(0x68b38846d1c3e686c8317c,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1046 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1046

namespace W113Vega13.C04.N1049
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1049.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x9248f6142d545777838c,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020131020a020706]⟩,⟨2,0x92b0e8d4d4715cf5b6ab4,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201330130012506]⟩,⟨2,0x177377548dbbc78857400,0x2111011000011,[.raw 2 0x3575ff5 10 0x1330130012506012c02]⟩,⟨2,0x122ce63c9c57b8c44347c,0x110011002111,[.raw 2 0x35f5fd5 8 0x133020604013402]⟩,⟨2,0x2061775cc00c686ba198c,0x110211000111,[.raw 2 0x35f5fd5 17 0x53314240220041b0219020e0f0d013402]⟩,⟨2,0x406c1c79ad56cc1c4914,0x2110110101100,[.raw 2 0x35d775f 10 0x133012c012506013002]⟩,⟨2,0x5b404df476ef64e38de0a,0x1001100112000,[.raw 2 0x1f5f5ff 8 0x134020133020604]⟩,⟨2,0xdc5ed4b1425935a98eee,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040131020a04]⟩,⟨2,0x3e39b731185b64823844a,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x13402053314241e230220041b0219020e0f0f]⟩,⟨2,0x34b01d1dbff73459ad958,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13402053314240220041b0219020e0f0d]⟩,⟨2,0xbfd2780ec7cf4738596c,0x111001020011,[.raw 2 0x357dff5 10 0x131020a04012c020704]⟩,⟨2,0x8e3078e2caaddbea1fd2,0x1010100121100,[.raw 2 0x1ddf75f 10 0x12c020a040131020704]⟩,⟨2,0x1b7d510d3895ffc74fce,0x101001010021,[.raw 2 0x377ddfd 23 0x131021934192f012b012764243223320a320732033213]⟩,⟨2,0x1b6dee1541d26fa8fcd9c,0x1001001020011,[.raw 2 0x1f7dff5 19 0x1300205330a220420021d0218020f14070f0f]⟩,⟨2,0x4e7c50161439347842df8,0x1001001010021,[.raw 2 0x1f7ddfd 17 0x1300205330a22041e021d021802100f0d]⟩,⟨2,0x9ee1f5012b7552354106,0x1011010000121,[.raw 2 0x1d77fdd 19 0x12f0219341931192d012b012664243223190f]⟩,⟨2,0xb7f25a7d51572f21e238,0x100101111020,[.raw 2 0x37dd57f 19 0x19341931192d012b012664243223190f012f02]⟩,⟨2,0x63e205e4d777d4d1de8c,0x210010001111,[.raw 2 0x3df7f55 10 0x133020131012c012506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1049.length) := [(0x5c6b0cded717537e4761c,7,21),(0x8de49aa8bfb1de19c6c54,10,23),(0x2317cb0f43b7e28a79fa4,13,13),(0x34cdcf9dc01bda076b1070,13,35),(0x234ec87b399793f978a01e,13,48),(0x17148bb329bc35d63ef4de,13,51),(0x17f370d84b0a599ef0acfc,14,35),(0x82128fecc460e4cf00510,14,51),(0x13eb39aedb37deaa8d382,14,52),(0xfb50876dc3c64a2948fc8,16,51),(0xd00391699fdd4620de4ce,17,52),(0x11c60f1c5955bb7d43fa4,18,18),(0x3e2a45d1fb0c088e40d80,18,32),(0x2680706a4999f39e040ce4,18,35),(0x5a4c2e32bb734e921ffc4,18,44),(0x216e77132eb1f34f3c54a,18,48),(0x109aa373dc8949de450aa6,18,51),(0x57b9bbf3bb3a5f8130f74,18,52),(0x186d4dbfb00ed01d8d4bb0,20,35),(0x2b867eb3f6a750c476344,21,36),(0x94f42461f9ef170ec18c2,21,51),(0x104020083de1aca6b13ed4,22,35),(0x2afe541aee31233a6f3c8,23,25),(0x2c0a893a154043390952,23,41),(0x10f9aa74dfa7bd6b2a97e6,23,51),(0x330786a4a1640b0e836e2,24,37),(0x458ad4baf913727a56474,24,40),(0xc0ed3e67c023bb766f4,24,42),(0x249e8d2987b131c90cb86,24,52),(0xef6e74ebd5bd543e91cf0,25,40),(0x167999f47f4326ab58586,25,45),(0x51996af510ce75cf110fc,26,35),(0x1df4f11574ecf4fdce36d8,26,36),(0xbabf2217c07f18f05ff8,27,36),(0x604854ed3e8aab2c1d3f4,27,37),(0x35f871ccd4f713f4bfeaa,27,40),(0x24dcd7dd77e3243177bd4,28,32),(0x140eab80a8e81ce85ff890,28,36),(0xa33fbb3809068d43d236,28,41),(0x11d1f8774e107ce5f5000,29,32),(0x51f6dfda52a819593da8e,29,40),(0x2af74a3d28c34ebfc88158,30,36),(0x1b8abd95e795ab548dec,30,40),(0x4201f211110204a098144,31,31),(0x62c6dc253269e90aa084c,31,32),(0x55f5ad9f578198f806150,31,36),(0x1c239a3d50a15bfd787e,32,39),(0xc45b6b9b8fbd6e123ae40,32,45),(0x695f0e5427ff01f1bfbf4,32,48),(0x183ef4b5bdf154d66b7a84,33,35),(0xbbd1f5bafd3b19507a7e8,33,36),(0x2a0b77f34e91eacaa084e,35,38),(0x3df1cf0228ea13c6ef77a,35,39),(0x21573d4cfc647326ff198,35,42),(0x16fe59a9c298ad0262214,36,38),(0x13f3e09ea9d1cee7f27d4,36,41),(0x188731a4c730bb755a8c2,37,38),(0x4be205b3488654c94a1a4,37,49),(0x8b299dc1014ae86cd8db,38,47),(0x1f2a3a0cc5bed235b6de3,38,52),(0x7c8f6940a9972c837c0,39,43),(0xd857826a6bb9efca0256,39,47),(0x1049c5f9cad16dec239f0,39,48),(0xf5044c5fd03fe6d2b657,39,49),(0x6b4afbba4f9a45187acc,39,51),(0x4be608952a1e3ed74cf9e,40,40),(0x2fb28811cf72c59f913c,40,41),(0x1378a76a26d007d27aef9,40,43),(0x1236d05cfebf33adb418,42,43),(0x9124ca90dd36fc55839b,42,49),(0x4421fb2dfea1aa939b641,45,48),(0x542ed2de08a3febe7b104,46,51),(0x12e928b536142952bc031e,47,52),(0x18190c6c87f7f4670076ea,48,50)]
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
theorem conclusion : AffineWireTree.Solves t1049 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1049

namespace W113Vega13.C04.N1051
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1051
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1051.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,6432,0x111011000211,[.raw 2 0x3575ff5 30 0x7d3419337d31322f192d012b192806266423461b1e160a0e02de19012c02]⟩,⟨2,0x19190,0x2111011000011,[.raw 2 0x3575ff5 10 0x1330130012506012c02]⟩,⟨2,0x1de1f,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c027d3419337d31322f192d012b192806266423461b1e160a0e02de19]⟩,⟨2,83044,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020131020a020706]⟩,⟨2,45381,0x111001020011,[.raw 2 0x357dff5 10 0x131020a04012c020704]⟩,⟨2,59661,0x110011000211,[.raw 2 0x35f5ff5 17 0x134021932192f192c012b19280126320d]⟩,⟨2,90287,0x101001010021,[.raw 2 0x377ddfd 33 0x13102018735192e0229028e240a210a200a1f0a160a154a14140f01aa0a02c019]⟩,⟨2,2669,0x1010110101120,[.raw 2 0x1dd775f 33 0x18735192e0229028e240a210a200a1f0a160a154a14140f01aa0a02c019013102]⟩,⟨2,9006,0x1210110101100,[.raw 2 0x1dd775f 10 0x133012c012506013102]⟩,⟨2,0x28dfc,0x1010010101120,[.raw 2 0x1df775f 27 0x135020a0419323731012b3224021f0c1d0a1b02180a1702135515]⟩,⟨2,39019,0x110010001121,[.raw 2 0x35f7f5d 27 0x13302643532304b2c012b192801274b250a203c1d14190a187d17]⟩,⟨2,47780,0x210010001111,[.raw 2 0x3df7f55 10 0x133020131012c012506]⟩,⟨2,75233,0x1000010101120,[.raw 2 0x1ff775f 24 0x135020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,11328,0x210011000111,[.raw 2 0x3df5fd5 6 0x13402013202]⟩,⟨2,0x21945,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13202013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1051.length) := [(8618,0,0),(17294,0,1),(17048,0,2),(16909,0,3),(17248,0,4),(17394,0,5),(16988,0,6),(17240,0,7),(17271,0,8),(17302,0,9),(17019,0,10),(17144,0,11),(16844,0,12),(8528,1,1),(17212,1,2),(17625,1,3),(17170,1,4),(17109,1,5),(17477,1,6),(17040,1,7),(16969,1,8),(16978,1,9),(17300,1,10),(17372,1,11),(17570,1,12),(8706,2,2),(17403,2,3),(17102,2,4),(16943,2,5),(17407,2,6),(17404,2,7),(17363,2,8),(17332,2,9),(17342,2,10),(16720,2,11),(17028,2,12),(8467,3,3),(16823,3,4),(17563,3,5),(17111,3,6),(18083,3,7),(17925,3,8),(17926,3,9),(17152,3,10),(15567,3,11),(15387,3,12),(8738,4,4),(16900,4,5),(16858,4,6),(16818,4,7),(17032,4,8),(16979,4,9),(17071,4,10),(17944,4,11),(17890,4,12),(9224,5,5),(17240,5,6),(17014,5,7),(16566,5,8),(16661,5,9),(17208,5,10),(17715,5,11),(16994,5,12),(8667,6,6),(17978,6,7),(17813,6,8),(17830,6,9),(17248,6,10),(15689,6,11),(15884,6,12),(8739,7,7),(17024,7,8),(17065,7,9),(17697,7,10),(16732,7,11),(17344,7,12),(0x48c61,7,36),(8451,8,8),(16865,8,9),(17628,8,10),(17479,8,11),(18206,8,12),(8428,9,9),(17639,9,10),(17472,9,11),(18081,9,12),(8610,10,10),(16258,10,11),(16427,10,12),(0x7b279,10,23),(0x1160bd,10,51),(0xac945,10,52),(0x2f250,10,53),(8970,11,11),(16842,11,12),(8105,12,12),(46806,14,48),(0x41306,15,48),(0xa78aa,18,35),(799,18,38),(2045,22,38),(0x25434,22,53),(74234,23,23),(0x6fdcb,23,34),(0x6fc07,23,53),(12762,24,40),(0x7253d,24,44),(0x2ef45,24,47),(60174,25,28),(5554,25,40),(0x1c869,25,47),(0x1b263,27,36),(7412,28,35),(0xcc888,28,36),(33548,28,38),(0x2970e,29,36),(0x324be,29,47),(14526,32,48),(0x354b2,32,53),(0xa8bc2,34,37),(0x17bf21,34,44),(45921,35,39),(0x7eb77,35,45),(0x17857f,35,48),(0xdfc00,35,50),(0x21c5e9,35,51),(0x6be01,35,53),(0x206cc3,36,36),(0x31750,36,37),(40082,36,38),(0xda525,36,40),(0x2dd0bd,36,49),(0x26df4c,36,51),(0x19ba50,36,52),(0x296f5,37,40),(25667,37,43),(0x6d47a,37,44),(0x3be3f,37,47),(0xb1a59,37,48),(0x25c4f,37,50),(49482,37,51),(0xf0927,37,53),(2704,38,45),(8848,38,48),(6127,38,50),(12310,38,51),(21485,38,53),(24869,39,52),(0xd9136,40,47),(0xe8cad,44,44),(0x17e419,44,49),(68282,44,50),(0x24ae9c,44,53),(0x1ac27,45,47),(0x367d7,45,53),(0x7cfcd,47,49),(0x127c8e,47,53),(0x1de926,48,49),(98432,48,50),(0x5c160,48,51),(0xa8484,51,51),(0x8bdc1,51,53),(0x5c18e,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(968,![8,-11,2,33,-7,-8,24,-12,-23,-22,15,23,40]),(52333,![2,-2,-3,1,4,0,-2,4,-1,-1,2,-1,1]),(421,![2,-2,-12,-30,21,4,-30,-22,-4,-6,-18,40,19]),(1201,![4,0,-7,7,-9,40,-1,-1,-14,-10,-2,7,-17])]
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
theorem conclusion : AffineWireTree.Solves t1051 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1051

namespace W113Vega13.C04.N1054
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1054
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1054.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x7011d32e28dc82f2dd5498,0x111001020011,[.raw 2 0x357dff5 10 0x131020a04012c020704]⟩,⟨2,0x1ffb8a226995e78b91fa2a,0x2000100111100,[.raw 2 0x3fdf55f 13 0x12c0201360130012d01250209]⟩,⟨2,0x1af08d01a12e3dfcdf51b2,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c02053719341931052f052d01260a230c1b021808163c15]⟩,⟨2,0x18508b4d72a4eee4322298,0x110110101120,[.raw 2 0x35d775f 17 0x5330a22041e021d021802100f0d013002]⟩,⟨2,0x75f1ac79a2e8441e22a490,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13602012802]⟩,⟨2,0x1b7dc96215fd5a0af0ab54,0x1001001020011,[.raw 2 0x1f7dff5 19 0x1300205330a220420021d0218020f14070f0f]⟩,⟨2,0x433dc390c682403af5c56a,0x1001001010021,[.raw 2 0x1f7ddfd 17 0x1300205330a22041e021d021802100f0d]⟩,⟨2,0x1a5c0608182a9cbb3d3eec,0x201001010011,[.raw 2 0x3f7ddf5 10 0x131020133012c012506]⟩,⟨2,0x19c4d62cfdea6b62b9e46a,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x130020133012c012506]⟩,⟨2,0x12ac9e7559427a72bfed92,0x1010100121100,[.raw 2 0x1ddf75f 10 0x12c020a040131020704]⟩,⟨2,0x44e3819b7fc8c358a2c336,0x110001000211,[.raw 2 0x35fdff5 24 0x13702012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xb25821eb8064a2fae472e,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013602]⟩,⟨2,0x3c386eaf71f1f9a71cc5f4,0x210010001111,[.raw 2 0x3df7f55 10 0x133020131012c012506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1054.length) := [(0x113edaae188c9dc9168336,10,42),(0x138fdeafd061201191532c,13,22),(0x9d2a069ae6e82b8e3b618,13,23),(0x914a4bda20928a1384e570,13,47),(0xe6f5d5230ce04e61189bfc,13,55),(0x2ed67f11a39d0de97561ec,16,18),(0x488235ecc863cf7f541e2,16,42),(0xf9bca4f35f23a1296114fc,16,55),(0xd9df89e115fbb6c8334eb4,18,35),(0x21fb1317bbe5fe2125dce,18,43),(0x2854020d3af2d8807fd44e,18,50),(0x6ed3187e312324164e949c,19,55),(0x41155e48f956fa40ffce4e,20,37),(0x5cc3510d8fe6f8814abea0,20,45),(0x1672c128f302e9c0352d8,20,47),(0x9099f24090f80c2492bc44,21,45),(0xbef762e7e86bfe29c030,22,41),(0x203927ee69174b949a4726,22,51),(0x663f37e3bddfb3c9dfcc4,23,25),(0xbccc212f6e2671805798,23,38),(0x222ef909a65e83555a3792,23,45),(0x1078431ba56d713f2db748,24,24),(0x33d6593a0c38176a22df4,24,39),(0xe25c88124d51630c168bb2,24,44),(0x4c0dfd73f07c7a49893432,25,47),(0x3d3a63fa6bbfc7b4da0174,25,48),(0x31c05b3731d74248d555d0,26,36),(0x5495915d7511fd7983a9c4,27,36),(0x11830e95942487ec31a50,27,39),(0x45b8d50130662eaf00b600,27,48),(0x58d9131aca8db9173af998,28,29),(0x9b98982eca1595c6994a6c,28,35),(0x177274065dadc4bc1ae0010,28,36),(0x15250ccd96cf2fb8f5df4,28,41),(0xbcbd36cf00c6cecba380f4,28,45),(0x2dc854d4b04537936f79c8,28,48),(0x22d53626433abb30ae53f4,29,34),(0x30c182172061e72503d3a,29,39),(0x3760f6aa48031103e2ee2c,29,45),(0x307274226732d840ea76a8,29,50),(0x5f7efe3747fdeb0ac450e6,29,55),(0x8ded88ec440b76ec53bf80,30,45),(0x18b7d6edb45bc02487ac38,31,51),(0x109b746709d1b3013e6e38e,32,55),(0xd3cbb45f7e2f9edd66444,33,55),(0x10a890fa47ff91eadcef80,34,39),(0x1c92785ba08fa2dba916d2,34,42),(0x55a5b281e3cb4d00a4b7e,35,38),(0xe5cb9d852511175928a52,35,42),(0x98c74a54858a805e04c52,36,38),(0x263292a59345e74f003566,36,42),(0x26c8fb0d04f5ab401776d,37,38),(0x151b28611d4896ec50ba89,37,43),(0x640317ed3e431f009771,38,38),(0x566b7337cc1b694bc2e8f,38,47),(0x459f13b88f0b434ff2e3,38,54),(0x180669ae8c1461ad3f332a,39,40),(0x1a44a6ad39d1a6f3b4c68,39,43),(0x24405ff103559a5930b45,39,45),(0x16928a7462f4be2d848fb,39,47),(0x9f52daec30c28df9e4992,39,49),(0x225c78778c59da1a385e7f,40,41),(0x75ad0fb3f1c14548b4a6,41,45),(0xc03ea7b4a3d4cf93d2e47,41,48),(0x9070da6d1b185c9cc5c7,42,43),(0x81a0efaeeb680a9647062,42,48),(0x904e94ec9089149ba671e,42,51),(0x20e8cbe27f00698520d48f,43,47),(0xb843d8478170d420fe1b1,43,50),(0x11b66e9bfd25504a6e12d1,43,55),(0x12bcc1a61501711a2663016,44,49),(0x1500b15441fe94d49eb42bd,44,50),(0x3784d75d7961b7a9fd2924,44,51),(0x265e42e3fa271ff8e1291f,44,54),(0x61d84337bef6bd38eb13be,46,49),(0x2977e04bc2a49bd65f5e32a,48,49),(0x4150e52d46387e2a3fb003,49,55),(0x8119c96b626768d31737c2,50,50),(0x9a119324b2cad79594086,50,55)]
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
theorem conclusion : AffineWireTree.Solves t1054 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1054

namespace W113Vega13.C04.N1055
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1055
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1055.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xbce3470d3536dea442836,0x2111011000011,[.raw 2 0x3575ff5 13 0x1360130012d01250209012c02]⟩,⟨2,0xe42da9021742a3dcd6efd8,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13602012802]⟩,⟨2,0x6c6bfb536917dd0a5ab970,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c027d3419337d31322f192d012b192806266423461b1e160a0e02de19]⟩,⟨2,0x49c1e92239b69400e84c52,0x2000100111100,[.raw 2 0x3fdf55f 13 0x12c0201360130012d01250209]⟩,⟨2,0xe2bf9d865c801d4afc73c,0x1001100111200,[.raw 2 0x1f5f57f 17 0x1932192f192c012b19280126320d013402]⟩,⟨2,0xb70a9b71111ee8b55ff7b6,0x101001010021,[.raw 2 0x377ddfd 23 0x131021937192f192d192c012b012764243223320a3213]⟩,⟨2,0x74ca29badf48a270f20d6,0x111001020011,[.raw 2 0x357dff5 12 0x131020a0401370134012c06]⟩,⟨2,0x2393816b381d4d49298dbe,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13202013402]⟩,⟨2,0x33648f40e9ff521c5c5d4,0x1000010121110,[.raw 2 0x1ff7757 19 0x193719331930012b012632243223190f013502]⟩,⟨2,0xc08efff52042832c8be28,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013602]⟩,⟨2,0x32b6ac062a3515a4d50688,0x1201101110000,[.raw 2 0x1f5d5ff 10 0x131012c012506013302]⟩,⟨2,0xe35d9076b527351d2f7ac,0x210010001111,[.raw 2 0x3df7f55 10 0x133020131012c012506]⟩,⟨2,0x1af61fc2a13fcc298c4d52,0x110021000111,[.raw 2 0x35fdfd5 6 0x13402013702]⟩,⟨2,0x1a5830b1ec872ebab34122,0x1001001010021,[.raw 2 0x1f7ddfd 17 0x1300205330a22041e021d021802100f0d]⟩,⟨2,0x24d10c766172e735061b70,0x1001001020011,[.raw 2 0x1f7dff5 21 0x130020a370a3405330a220420021d0218020f0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1055.length) := [(0x285af9aebce87b145493ea4,10,23),(0x1ab7e50ba86dc68aba503e0,10,27),(0x18b6ec58f85614c8e340870,10,40),(0x32ae7203acf4f7ef16744,10,42),(0x611d5d24959cdf4f93cf68,13,35),(0xc60a4e9f9deb68c4f4e2d0,14,35),(0x5107ba5f358b2d87fc02b4,14,48),(0x124ce972cd4246cb21c1004,15,35),(0x815476e11dd8a208520dc2,16,40),(0x4354d9f68081c8e93caadf8,18,35),(0x2f2b7f8dd5cc4117f3fd178,18,36),(0x3747498101541040bc63a,18,43),(0x9ca11f0f063ebaecacd534,18,48),(0xa8e77b6276235f57b7fe44,18,51),(0x28a8e83d97d57886e3cddc4,20,35),(0x5947c21e788d3e6ee84930,20,40),(0x29c1e4d13d04915b9490f6,21,45),(0x3cfd936a5e04671d74826c,21,51),(0x7358e1b47fc3d26691ad64,22,35),(0x4d74e9be644b7691be3878,23,48),(0x313a4908d1ce2b1cbfed12,23,55),(0x10912d854f24daadaed7600,24,36),(0x375952b35717c60a535f4a,24,44),(0xe3a19550125246d658c658,24,47),(0x1564d35c72b4abd7ac6c92a,24,48),(0x49b496250459a586182232,25,47),(0x60b35ad19a0d89b94f3c80,25,48),(0x78e2a437b29ce94f03c7ac,26,48),(0xd6b6244a0a2fb74f65ddf8,27,36),(0x497423845170770ea8e7e0,28,29),(0x595396ce59bb1395c1c8,28,43),(0xfef2b3f6b9dc5281a4cdf4,28,49),(0x11ec6cbead8c046b87f2558,29,34),(0xafc097440791c0187b49a0,29,35),(0x3b9b07524b62a68967e37e,29,49),(0xefaac851c3cc0bb1a53e4c,30,36),(0xc0e012bfde2c6accec7fd8,31,36),(0x6d67bd5a4af58427468cc2,31,45),(0x9b614feab3a852a8facbc8,31,51),(0x1cdf602d20a0be4b86e6d4,32,32),(0x1e5117a23ed25ce278784a,32,37),(0x1bd341787ac2caa805d94,32,39),(0x1ae8c4df26ad4257ef5f3c0,32,49),(0x95c1a2eb04022d48f64968,32,51),(0x465b55002731249095aed0,32,53),(0x389c6ccab8697fe3979456,33,51),(0x4f2790829bbe60369485c,35,38),(0xb350e90cc05feae025734,35,42),(0x574b6437fc129d69d808886,36,40),(0x3046b0d4552be406a940fe,36,43),(0x4860e9969195605c698fa4,36,49),(0xb4e70eff04aad72d2f3bf,37,43),(0x4b99cd80ea5fb0dbe9e0,38,38),(0xb52f202b62089a897f91d,38,44),(0x102a61c812894cf6da560,39,39),(0x2c5f1a33ba6bb3039e70a9,39,40),(0x1e557a4af471b73e3fbb,39,42),(0x24b073435f31fc2f7e13e,39,43),(0x2043709908455153ab7264,39,47),(0x27aada79daa11c221fc85,39,53),(0x215ae4443c81d01b37b0b5,40,41),(0x14356d9f8aa1787d0724179,40,45),(0x4f23bfbe18e78ad5436d058,40,55),(0x6c8a67e82a08a20837a9,42,43),(0x28f2aac9cdce2646bdb3f,42,51),(0x1bfe7885047eb335cde00,43,44),(0x2c21ffdc72f3cae46c56c,43,53),(0x363d310450149dd86451df,43,54),(0x1565d67a08dedbed19f5948,44,49),(0x310039f4d25b254e8481d14,44,50),(0x58a0720cb58fe6b624dde4,44,54),(0xb30568424e2cf48ca5906,45,45),(0xd2a2cd9bdea1c2332d5b81,45,48),(0x8859e3a4afd5b96876fe4b,46,48),(0x50a7fb75de9cc17042f3f94,48,49),(0x5ff1754ff60ba345a83a44,48,51)]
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
theorem conclusion : AffineWireTree.Solves t1055 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1055

namespace W113Vega13.C04.N1056
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1056
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1056.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x255b92bc3ff90881a8cf09a,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020a360a3405330a22021d0218060d0f0f]⟩,⟨2,0x10a9caa42472b91689d04f08,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201330130012506]⟩,⟨2,0x53321eca052880cd1846382,0x2111011000011,[.raw 2 0x3575ff5 10 0x1330130012506012c02]⟩,⟨2,0x806052fdd84891546b882e,0x1110012000111,[.raw 2 0x15f7fd5 8 0x134020c04013602]⟩,⟨2,0x140c8908748218b2eeb6e524,0x1100100111200,[.raw 2 0x17df57f 14 0x1340132012c0601360134012f06]⟩,⟨2,0x278a56d2b8c36979ccec843c,0x1110010002111,[.raw 2 0x15f7fd5 8 0x133020c04013602]⟩,⟨2,0x365c63fef94f18519c8f4fa,0x100101111200,[.raw 2 0x37dd57f 12 0x13602340132012c08012f02]⟩,⟨2,0x1981365e3c5a582e266dbce,0x102101111000,[.raw 2 0x37dd57f 10 0x1360134013206012f02]⟩,⟨2,0x229cb6b086c45b703dc9e30,0x2110110101100,[.raw 2 0x35d775f 10 0x133012c012506013002]⟩,⟨2,0x184d7c80eee110a62d1862a,0x101011020011,[.raw 2 0x3775ff5 10 0x131020704012c020a04]⟩,⟨2,0x519ddf50781d58cb6392a36,0x110112101100,[.raw 2 0x35d775f 14 0x13601340133012c01250a013002]⟩,⟨2,0x595c6cce81cb9c0a6f365fc,0x101001020011,[.raw 2 0x377dff5 10 0x13102012c020a020706]⟩,⟨2,0x12efb357c807ae84182a6dd6,0x111001020011,[.raw 2 0x357dff5 10 0x131020a04012c020704]⟩,⟨2,0x17c7d79d33d84545e6c63a,0x1010100121100,[.raw 2 0x1ddf75f 10 0x12c020a040131020704]⟩,⟨2,0x9c2e7fc89cd9a7ae8ee16c2,0x1001001010021,[.raw 2 0x1f7ddfd 17 0x1300205330a22041e021d021802100f0d]⟩,⟨2,0x3d8c6179e9f3055a50805fc,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x130020133012c012506]⟩,⟨2,0x5a99b67e4ea2017367365ce,0x1101112000,[.raw 2 0x3f5d5ff 8 0x136020133020c04]⟩,⟨2,0x910db4b7a9fdc44c57fd4f6,0x1201101110000,[.raw 2 0x1f5d5ff 10 0x131012c012506013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1056.length) := [(0x9c7fa1d515728dd94619442,10,42),(0x43ed112c3416644be6941a84,13,35),(0x34207b855fddfc9a0fe1891a,13,48),(0xc76393401727eca8a69cfbc,13,51),(0x238fded3dd4a594b0df7f3c,15,18),(0x4fb135ef3809fe2137826e0,15,44),(0x139e72d977aa2c1a5df00820,16,18),(0x2f899246a525eeeeed3e44,16,28),(0x29b55cc556176759e249194,16,40),(0x1f03a6aad58b47649b0c553c,16,51),(0x19504aef93ea857a51109e38,18,34),(0x16c9773c6a5b5993d0e79070,18,35),(0x8479e89c8bcf3b250ad8e02,18,44),(0x17a493a1873aabf65872ed06,18,54),(0xdc6266a5cf3dccb36d2dba4,19,35),(0x4505bdb6bbf372920a740e0a,19,48),(0x373c73c07c9771266ce09664,20,35),(0x1dadcd9379916f72c4603b4,22,24),(0x1eee5044b83bf494753813c,22,25),(0x9553f8aa4d779d14a566cf8,22,34),(0x86f483384df74e8c9842a28,22,47),(0x39982467b6862b97ae4dbf1e,22,51),(0x99e2a50c7c98750964ec72c,23,23),(0x5f3924daa9392d034afe584,23,24),(0x97fb6284796e84a706a020,23,25),(0x46d3175fcfab72f467aebfc,23,54),(0xa815aba2b6b99113319e67c,24,35),(0x15220743a6b89fcdb4e02970,24,37),(0x3348c25aa4dc3953db6643ce,24,44),(0x8ece0a044b23dbd58271c1a,25,37),(0x6533f9b945247b434f4ed2f2,25,47),(0x42ba565f92d2ef649c3010c0,26,36),(0x6c1ddc6cc9958e7a22b2f68,28,29),(0x140e97100dfcacbb7a656448,28,36),(0x3ea4a4e18503eda29b10ae4,28,41),(0x1bb20138ed103602512038a,28,50),(0x3f4bb7e518b46d687669be0,29,32),(0x78d9850039c6d84781527a0,29,49),(0x2027016b41606c86132b1352,29,51),(0xd5d94de338de342c876c1a8,29,53),(0x15cc9ecf5b9be5fec636dd08,30,36),(0x47c605f59d4bcb3c028ab14,32,32),(0x2ef6265256c6cbb81f6d6bb4,32,49),(0xaf84dd97c3a57259697798c,32,53),(0x14ff74030d4cf29f5c4a9a4c,33,36),(0x729fcf26ca8306699cd0e244,33,51),(0x2c2da90910ef23e2da0cf3e,34,42),(0x70ef55907da3a66a411c066,35,39),(0x58c81f5770d3d68b709d57c,35,41),(0x6d45e4bba343a1c66dc59ee,35,46),(0x8dde618790308a3cd69a44e,36,38),(0x150d3ea1b4dfdfb6120aca64,36,41),(0x99227e09a61774b78b64736,36,42),(0xaf9e20d51a681a02c4b3f2c,36,43),(0x2b4cae00063a6b0664f825f,37,43),(0x2b41749ca1f5cfc3855455a5,37,47),(0x119d05dc2dd3101905dad341,38,54),(0x5dab2f69760ef03434d952,39,43),(0x97b53e5e084bc4296703623,39,47),(0xe0a86e974d1e076708c316,39,48),(0x17a505e2d9951e0b556c254,39,51),(0xa61086c65eb1fc0a492b8c2,39,52),(0x6570752ecc2aa218ee85772,39,53),(0xb2f84b2e25c959e059dea33,39,54),(0x7b0d9b6b747f8c97cd38c73,41,51),(0x1ca1025ed8b13fc86687d72,41,54),(0x5122c0abe59f7eccd8753f,42,43),(0x1abd127b9d0f6f52201030d,42,47),(0x4d69c5a6e10e7ff4d37d518,42,51),(0x5a113ebd379e869d2f67b20,42,54),(0x11d8e99a88a2f5557517908,43,48),(0x84d567bf2ce16f7edf210ef,43,50),(0x2d12e49c98c041179ef7c95,44,44),(0x44786c07c15f8997324f2bd6,48,49)]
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
theorem conclusion : AffineWireTree.Solves t1056 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1056

namespace W113Vega13.C04.N1060
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1060
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1060.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2f2aece3f9ee8be30c2,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13602012802]⟩,⟨2,0xb5f848eca6207e9d6,0x2110010001110,[.raw 2 0x35f7f57 10 0x1360201350133012806]⟩,⟨2,0x1692af5f913af606d4e,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13502012802]⟩,⟨2,0x9dfe4142badb6cee5a,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c0232341931192f192d012b012632230a1c141b0a180a0e7d17]⟩,⟨2,0x1f7638a753f459e2624,0x2000100111100,[.raw 2 0x3fdf55f 13 0x12c0201350130012d01250209]⟩,⟨2,0xade02f43cb27dd39ee,0x110012000111,[.raw 2 0x35f7fd5 10 0x134020133012d012c06]⟩,⟨2,0x19366f72dea7af56a92,0x111001020011,[.raw 2 0x357dff5 10 0x131020a04012c020704]⟩,⟨2,0x830a15a88d7eb9f148,0x1110012000110,[.raw 2 0x15f7fd7 10 0x1360134013306012802]⟩,⟨2,0x5e0b8e133ed965b60c,0x110012001111,[.raw 2 0x35f7f55 10 0x1360134012806013302]⟩,⟨2,0x22c2f3b6072c6398f14,0x1001100111200,[.raw 2 0x1f5f57f 17 0x1932192f192c012b19280126320d013402]⟩,⟨2,0x1549e92660f2c933e00,0x1001001010021,[.raw 2 0x1f7ddfd 17 0x1300205361422021f041e021d02180f0d]⟩,⟨2,0x1ca21f270af70fc50ae,0x101001010021,[.raw 2 0x377ddfd 17 0x131020536142402200219021604140f0d]⟩,⟨2,0x5b5ea4913f55125e08,0x101001020011,[.raw 2 0x377dff5 10 0x13102012c020a020706]⟩,⟨2,0x37f900d1cea8db27a,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1330201360134012806]⟩,⟨2,0xc606cb91283de8ab8a,0x1001102111000,[.raw 2 0x1f5f57f 10 0x133012d012c06013402]⟩,⟨2,0xa5752ee73177fe864c,0x1011010101120,[.raw 2 0x1d7775f 27 0x19361930192d012b012664230a180a161e14320a7d150131022404]⟩,⟨2,0x7ee135d1163702cb38,0x100101010021,[.raw 2 0x37dddfd 27 0x13102240419361930192d012b012664230a180a161e14320a7d15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1060.length) := [(0xd5d23d48d9215c18e72,7,48),(0x124eab6c99a13f36df6,10,52),(0x84e5ad4004c9f5beef8,13,35),(0xa3d5f9548a0163ce930,14,35),(0x2984da3a9f0db29c37a,15,40),(0x52e1877ad8095d69c24,16,35),(0x9ba02f3adab92ead44,17,36),(0x15528964fa3af267631c,18,35),(0x9bdeaa84233d072fdd0,18,36),(0x75e1ad95761541ce9de,18,44),(0x1768331a943a005e132,18,54),(0xa7a8a96c9ea47521588,20,35),(0x335884d6a2369617dee,21,45),(0xca240e60ce38125e4,22,23),(0x48952d9833c0953688,22,35),(0x38cf954f021ee8958,22,39),(0x24477b3cf8ecc37f158,22,45),(0x13590e95d5142a9780c,23,23),(0x164f50b81e71acd6150,23,40),(0x6778f505b127ca60f12,23,47),(0x1d00ed3c957be20efd4,23,48),(0x37cb84511bfb0b20882,24,44),(0x151f40bdf9f346792b4,24,47),(0x455f1e751c398f604ba,24,48),(0x8d0237d07dab94c512,24,51),(0x15ac3cd06d875774700,25,36),(0x2060fe3f50f38acfc78,25,47),(0x146691fce32ed2bd432,25,48),(0x33f0fcad50160cf06f4,26,36),(0x346d9e0a605c07a1bcc,27,36),(0xe40d20318db95c3838,28,28),(0x57027601c436107c0d4,28,34),(0x8660acfbb4af7dde1cc,28,36),(0x16e5ef886b605253f8,28,43),(0x2bb75fd123851112e30,28,45),(0x9678b1496022476ae0e,28,49),(0x1a352c3f821d8a467a,28,53),(0x10d2fe4ccf5f9e524e0,29,29),(0x1a96263f4d65df810,29,43),(0x23e7066ad7b64a66450,29,49),(0x2211d741818190ef2c4,30,36),(0x10ecfa6e0f13c6ab098,31,31),(0x494ebf3c435a548c46c,31,35),(0xacb09785b20a5b151c0,31,36),(0x248333688fd827e890e,31,53),(0x1a9dfdd2961b997faa2,31,54),(0x2a886373b1b4517c240,32,34),(0x19b29286d118d3204,32,43),(0x261cc51b6aa598d70b6,32,45),(0x58c4594b73504b6998,32,49),(0x318c9b3f4b5c0f318fe,32,52),(0x655b8e193dffdfa75a,34,43),(0x2910aaa362428c12d28,34,48),(0x1428d5152068bc64c,35,42),(0x6c50f83d426628e7a7c,35,47),(0x55c8aa28f26aadb38c,36,38),(0x2c59565b02da3c15964,36,45),(0x47092ccd615c3f44722,36,49),(0x540dc3800ca39a5ecb4,37,40),(0x3bc5b3fe99b723ecea,37,43),(0x8016634792522a0712,38,40),(0x131f213bd7f18297e4,42,43),(0x4720e2c117a7bb5722,42,45),(0x146d56b40004b39a3f,43,50),(0x3f4b045247b273077d,43,53),(0x12df025c847004abe39,43,54),(0x3d7a2213fd018c7d85c,44,44),(0x12036d4997098cf561cd,44,49),(0xe95b22e62f46ded8c,45,53),(0xea07b6d508cad52dc36,46,54),(0x1fe75fde1be2e3713988,48,49),(0x6b613c98e95002bbce1,49,54),(0xbb2d0ea8ff6fc22563,52,52),(0x43092a446825f1a3acc,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1060 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1060

namespace W113Vega13.C04.N1061
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1061
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1061.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x6235987,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c0232341931192f192d012b012632230a1c141b0a180a0e7d17]⟩,⟨2,0x7902fce,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020131020a020706]⟩,⟨2,0x1e28106,0x111001020011,[.raw 2 0x357dff5 10 0x131020a04012c020704]⟩,⟨2,0x1322ac65,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13502012802]⟩,⟨2,0xba7d0de,0x101001020011,[.raw 2 0x377dff5 10 0x13102012c020a020706]⟩,⟨2,0x470e4b1,0x1001001010021,[.raw 2 0x1f7ddfd 15 0x13002192d012b012632243222190b]⟩,⟨2,0x8c95db1,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x133020134012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1061.length) := [(0x2a271,0,0),(0x54507,0,1),(0x547d5,0,2),(0x54653,0,3),(0x54662,0,4),(0x5443d,0,5),(0x54606,0,6),(0x54579,0,7),(0x54448,0,8),(0x54512,0,9),(0x546e6,0,10),(0x546d2,0,11),(0x54684,0,12),(0x29e90,1,1),(0x53f6c,1,2),(0x54824,1,3),(0x549ab,1,4),(0x547b8,1,5),(0x54f07,1,6),(0x54a20,1,7),(0x54be2,1,8),(0x548d2,1,9),(0x546d9,1,10),(0x54117,1,11),(0x5446b,1,12),(0x29cbe,2,2),(0x546be,2,3),(0x549a3,2,4),(0x54bbf,2,5),(0x54dcb,2,6),(0x54765,2,7),(0x54f52,2,8),(0x54ad8,2,9),(0x542b7,2,10),(0x54115,2,11),(0x540c0,2,12),(0x2a128,3,3),(0x54759,3,4),(0x5444f,3,5),(0x544b7,3,6),(0x5423b,3,7),(0x540a5,3,8),(0x549c1,3,9),(0x54471,3,10),(0x5454d,3,11),(0x5470c,3,12),(0x3620bba,3,37),(0x1245de9,3,39),(0x33e4bd4d,3,50),(0x1ad80db0,3,53),(0x2a0cf,4,4),(0x544cc,4,5),(0x53f98,4,6),(0x547d5,4,7),(0x54437,4,8),(0x542cb,4,9),(0x54660,4,10),(0x546c6,4,11),(0x549b5,4,12),(0x2a0df,5,5),(0x5442e,5,6),(0x54641,5,7),(0x54179,5,8),(0x5446c,5,9),(0x54835,5,10),(0x54632,5,11),(0x5495f,5,12),(0x29d9c,6,6),(0x543cb,6,7),(0x540e2,6,8),(0x54076,6,9),(0x54696,6,10),(0x54b42,6,11),(0x547d7,6,12),(0x861287b,6,45),(0x29dd2,7,7),(0x5417b,7,8),(0x5464d,7,9),(0x543cc,7,10),(0x54cdf,7,11),(0x53fa7,7,12),(0x6ed9739b,7,22),(0x17060fc4,7,32),(0x120137d,7,39),(0x29dae,8,8),(0x543b3,8,9),(0x54820,8,10),(0x54a5b,8,11),(0x54887,8,12),(0x2a16a,9,9),(0x545dd,9,10),(0x547f5,9,11),(0x5480f,9,12),(0x2a1c8,10,10),(0x5468e,10,11),(0x541e1,10,12),(0xd7224a8,10,18),(0x338670f0,10,31),(0x533c4f4,10,52),(0xeed681d,10,53),(0x512f1459,10,54),(0x29f2e,11,11),(0x54869,11,12),(0x29f5c,12,12),(46626,13,22),(0xa78148f,13,54),(0x6c731a5,14,45),(0x4789ee9,15,32),(0x33ceecc5,16,54),(0x96e8d0,17,45),(0x1a9670ef,18,35),(0x10e1e856,18,36),(0x999ed7,18,43),(0x8bd2b64,18,45),(0x2df373,22,48),(0x7b18abe,22,50),(0x155a09f3,23,36),(0xce3b412,24,36),(0x2b2e9884,24,48),(0xa0d9ea9,28,35),(0x10d7ee7,28,43),(0x52a35da,29,35),(0x258c0ad0,29,45),(0x1f7a3bf,31,36),(0xefb380,31,43),(0x32b3ccab,32,34),(0x76a6210,32,45),(0x5209a98,32,49),(0xbb27b1,34,39),(0x61f8c9da,34,48),(0x5733d47f,34,54),(0x1cd3802c,35,36),(0xe20b969,35,37),(0x3322f14,35,39),(0x3987e080,35,45),(0x6d8744f1,35,47),(0xaf6ea7f1,35,48),(0x8f3531ba,35,50),(0x13a32c3d,35,53),(0x17cd0bd,36,38),(0x45845,36,39),(0x1a133a25,36,40),(0x15f7d1240,36,49),(0x7a0bb5b,36,54),(0x33048e7,38,44),(0x45b9dc,39,43),(0x2b31b3,39,45),(0xa0cda1,39,49),(0xa3eb7,39,53),(0x13aff0a3,40,48),(0x5bf40ca,40,50),(0xc005539,40,51),(0xb72d46,43,48),(0x49993aa,43,53),(0x80885ba,44,50),(0x4eb02f02,44,53),(0x1cf3200e,45,45),(0x3a1e1bd,45,46),(0xde951fe,45,49),(0x16eda9e7,46,46),(0xc122bd3,46,50),(0x394c0da,47,51),(0x176739b6,48,48),(0x4e2ee6c2,48,49),(0x1c965513,48,54),(0x1a9df0,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(89009,![6,-1,-5,31,7,-10,-21,-2,-10,40,-18,-24,27]),(0x284ea3a,![2,2,-3,0,0,3,-4,-4,1,1,1,2,-2]),(0x11ed58e,![1,-1,-4,0,0,1,2,2,4,2,-2,-3,0]),(0x775b5,![12,-12,-40,3,4,12,18,20,35,17,-15,-32,-1]),(0x8ec8e,![4,36,9,-3,-7,-1,-36,-40,-6,-1,-14,30,-19]),(0x147898,![5,19,21,-1,-24,-13,-33,25,-15,-2,11,-14,40]),(1401,![19,26,-24,-15,-12,40,-24,-22,-1,-5,-23,21,-26]),(0x1ae42b,![7,-34,-40,9,23,17,22,0,27,24,-1,-12,-15]),(0x19309f,![1,4,-1,-40,20,-11,14,-25,-34,31,-2,-6,3])]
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
theorem conclusion : AffineWireTree.Solves t1061 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1061

namespace W113Vega13.C04.N1062
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1062
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1062.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1f94a,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c0232341931192f192d012b012632230a1c141b0a180a0e7d17]⟩,⟨2,0x1f76d,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020131020a020706]⟩,⟨2,13158,0x111011000211,[.raw 2 0x3575ff5 27 0x32341931192f192d012b012632230a1c141b0a180a0e7d17012c02]⟩,⟨2,0x24779,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12f020b04013502]⟩,⟨2,26396,0x1110012000111,[.raw 2 0x15f7fd5 8 0x134020c04013502]⟩,⟨2,59640,0x111001020011,[.raw 2 0x357dff5 10 0x131020a04012c020704]⟩,⟨2,37100,0x1001102111000,[.raw 2 0x1f5f57f 13 0x135012e012c01250209013402]⟩,⟨2,59805,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12f0224020b06013502]⟩,⟨2,10858,0x110012000111,[.raw 2 0x35f7fd5 13 0x134020135012e012c01250209]⟩,⟨2,39586,0x102101111000,[.raw 2 0x37dd57f 8 0x135020b04012f02]⟩,⟨2,0x2d793,0x101001020011,[.raw 2 0x377dff5 10 0x13102012c020a020706]⟩,⟨2,7293,0x110110101120,[.raw 2 0x35d775f 15 0x192d012b012632243222190b013002]⟩,⟨2,14834,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020135020b04]⟩,⟨2,28345,0x1001001010021,[.raw 2 0x1f7ddfd 15 0x13002192d012b012632243222190b]⟩,⟨2,0x1aa46,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1062.length) := [(3940,0,0),(6689,0,1),(7317,0,2),(8338,0,3),(8921,0,4),(8333,0,5),(8493,0,6),(8042,0,7),(8170,0,8),(8386,0,9),(0x156aea,0,10),(7886,0,11),(8487,0,12),(0xb86c2,0,13),(0xcf915,0,16),(0x3245e,0,45),(4012,1,1),(7950,1,2),(9363,1,3),(8559,1,4),(8348,1,5),(8193,1,6),(6223,1,7),(8244,1,8),(8499,1,9),(7341,1,10),(8783,1,11),(7066,1,12),(3679,2,2),(8349,2,3),(8037,2,4),(8661,2,5),(8511,2,6),(7219,2,7),(8691,2,8),(8523,2,9),(7985,2,10),(8205,2,11),(6816,2,12),(3021,3,3),(6910,3,4),(8179,3,5),(7698,3,6),(8072,3,7),(8432,3,8),(7557,3,9),(9150,3,10),(8954,3,11),(6011,3,12),(4129,4,4),(7463,4,5),(7794,4,6),(8299,4,7),(7468,4,8),(8007,4,9),(8094,4,10),(7792,4,11),(9065,4,12),(4026,5,5),(7626,5,6),(8759,5,7),(8101,5,8),(7243,5,9),(8246,5,10),(8048,5,11),(8160,5,12),(3910,6,6),(8669,6,7),(7712,6,8),(7858,6,9),(8182,6,10),(7816,6,11),(8631,6,12),(4584,7,7),(8706,7,8),(8058,7,9),(8404,7,10),(7709,7,11),(8139,7,12),(0xffa45,7,22),(0x17fd02,7,36),(4071,8,8),(7231,8,9),(8269,8,10),(8174,8,11),(7974,8,12),(4398,9,9),(7741,9,10),(7616,9,11),(8595,9,12),(4203,10,10),(7866,10,11),(8337,10,12),(36622,10,23),(0x55d1f,10,49),(0x1ed68d,10,52),(4020,11,11),(7979,11,12),(0x49b0f7,11,36),(4169,12,12),(0x81f53,12,47),(0x10e042,12,52),(0x937c2,14,35),(69938,16,47),(99084,18,36),(9424,18,43),(3037,21,35),(0x2da67,22,35),(0x5f01a,23,44),(0x2fe90,23,48),(0x3e35a,24,36),(9883,25,35),(54222,25,48),(0x123b92,28,34),(0xc351b,28,36),(0x33d54,28,45),(0x34ef8,29,45),(0x48ae75,34,36),(5279,34,39),(7000,34,43),(0x22ce4,34,45),(0x27e554,34,48),(0xa5398,35,35),(0x4d2ee,35,37),(13605,35,38),(13756,35,43),(0x1fb815,35,47),(0x1d3dc,35,48),(0xfe586,35,49),(0x3c2946,35,50),(0x770b6,35,51),(30891,36,38),(0x94a06,36,45),(0x41779c,36,49),(0x1b90c8,36,52),(0xe4cb5,36,53),(0x2e9e0,37,44),(0x25a79,37,46),(0x2904a,37,47),(86564,37,48),(912,39,43),(20817,39,49),(11038,39,52),(0x32f1b,40,45),(1937,42,43),(19409,42,45),(0x4fc7f,44,50),(0x2f930,44,51),(0x5534d,45,45),(0x84a71,45,48),(0x13a93a,45,49),(0x2b966,47,47),(0x66f77,48,48),(0xc6dee,48,49),(0x3b05e,48,50),(0x8fa4c,48,53),(29128,50,53),(18617,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(211,![6,2,-40,24,15,13,-2,-11,14,14,-23,6,-8]),(1245,![11,-35,-26,-7,-1,16,17,40,14,13,-2,-32,14]),(1015,![13,-2,-4,-28,27,-10,-4,-7,-16,-14,-13,6,40]),(966,![22,35,2,-40,-27,-5,-6,17,-1,-1,9,-11,-9]),(281,![13,-40,-9,-1,27,-8,7,15,-8,-9,37,9,31]),(1969,![9,25,40,0,-6,-25,-23,-2,-25,-24,3,16,22]),(726,![2,0,1,40,-6,1,0,14,1,2,-16,-28,26]),(1170,![5,5,-5,-19,15,-22,5,-15,-22,40,-14,-15,15])]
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
theorem conclusion : AffineWireTree.Solves t1062 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1062

namespace W113Vega13.C04.N1064
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1064
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1064.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x58a52,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020131020a020706]⟩,⟨2,0x51df7,0x1001200111000,[.raw 2 0x1f7f57f 23 0x134020531052f1e240a230220021f041b020e0a071413]⟩,⟨2,0x1a272,0x1001010121001,[.raw 2 0x1f7777d 23 0x135020d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,14540,0x111011020011,[.raw 2 0x3575ff5 10 0x131020a020706012c02]⟩,⟨2,16247,0x1010110121100,[.raw 2 0x1dd775f 10 0x12c020a020706013102]⟩,⟨2,34356,0x101001020011,[.raw 2 0x377dff5 10 0x13102012c020a020706]⟩,⟨2,8675,0x101001010021,[.raw 2 0x377ddfd 15 0x131021935012b01273224320a190b]⟩,⟨2,41154,0x110211000111,[.raw 2 0x35f5fd5 23 0x531052f1e240a230220021f041b020e0a071413013402]⟩,⟨2,62849,0x1001001010021,[.raw 2 0x1f7ddfd 15 0x13002192d012b012632243222190b]⟩,⟨2,16616,0x1011010000121,[.raw 2 0x1d77fdd 19 0x12f0219341931192d012b012664243223190f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1064.length) := [(46155,0,0),(92329,0,1),(91712,0,2),(92253,0,3),(92380,0,4),(92388,0,5),(92548,0,6),(0x1c3c99,0,7),(92370,0,8),(92870,0,9),(92254,0,10),(92519,0,11),(92306,0,12),(3889,0,43),(45975,1,1),(92180,1,2),(92767,1,3),(92750,1,4),(92178,1,5),(92180,1,6),(92349,1,7),(92322,1,8),(92015,1,9),(92240,1,10),(92209,1,11),(92249,1,12),(45558,2,2),(93126,2,3),(93157,2,4),(92317,2,5),(92633,2,6),(91247,2,7),(92433,2,8),(93014,2,9),(91973,2,10),(92628,2,11),(91849,2,12),(46018,3,3),(91955,3,4),(92247,3,5),(92125,3,6),(92433,3,7),(92199,3,8),(91993,3,9),(92301,3,10),(92120,3,11),(92256,3,12),(45979,4,4),(92186,4,5),(92088,4,6),(92568,4,7),(92138,4,8),(91940,4,9),(92284,4,10),(92051,4,11),(92349,4,12),(46199,5,5),(92349,5,6),(92487,5,7),(92362,5,8),(92314,5,9),(92434,5,10),(92363,5,11),(92450,5,12),(46110,6,6),(92762,6,7),(92305,6,8),(92060,6,9),(92472,6,10),(92223,6,11),(92507,6,12),(45743,7,7),(92463,7,8),(93237,7,9),(92150,7,10),(92741,7,11),(92134,7,12),(0x67d81,7,28),(0x8d993e,7,36),(0xb49a1,7,45),(0xdcbd9,7,47),(46161,8,8),(92294,8,9),(92396,8,10),(92317,8,11),(92412,8,12),(45829,9,9),(92636,9,10),(92069,9,11),(92716,9,12),(46161,10,10),(92451,10,11),(92341,10,12),(0x45e94,10,32),(0x647ec,10,45),(39407,10,49),(46104,11,11),(92488,11,12),(46136,12,12),(0x416ed,12,53),(0x174001,13,35),(0x97b66,13,45),(0x57fd5,13,48),(0x3cc69,13,52),(0xcc5bc,14,52),(80827,15,45),(3704,15,47),(0x44a8d,16,35),(0xd2c93,17,35),(7411,18,43),(33092,18,53),(0xa0531,20,35),(0x1d698,20,52),(1782,22,43),(0x5a06a,24,52),(0x19898,25,52),(0x5f19a,26,35),(69925,28,32),(16969,29,29),(0x10121e,29,36),(0x2ce81,29,49),(0x21abc,29,51),(0x9d129,29,52),(32776,31,32),(0xfae8f,31,35),(0xb1544,31,36),(17161,31,43),(48765,32,32),(0x1a2c86,32,36),(5510,32,39),(23713,32,42),(0x8940d,32,45),(0x4aa1b,32,48),(25173,33,35),(0x1a7851,34,34),(0x140bfe,34,36),(0x3250b,34,40),(0x1972cb,34,51),(43773,35,38),(11978,35,43),(0x27556,35,45),(0x1887ae,35,46),(0x4619d,35,47),(0x11428b,35,50),(0xb2620,36,36),(0x5e382,36,40),(85965,36,43),(0x6ec794,36,45),(0x17d1fa,36,49),(0x248426,36,53),(0xf9abe,37,53),(74690,38,52),(0x2cb47,40,49),(2358,42,43),(63309,43,45),(4628,43,48),(38824,43,52),(0x3a056d,44,44),(0x3811b,45,45),(0x155b94,45,52),(0x14ba78,45,53),(85295,48,48),(4451,48,49),(0x9c0e1,48,52),(0x59713,48,53),(0x5ec7d,49,52),(0x39c2d,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(11481,![0,0,0,2,1,-2,-1,-2,-2,-1,1,2,4]),(1235,![1,-2,-3,-19,-14,22,7,17,22,13,-8,-25,-40]),(33722,![4,0,-3,-3,3,1,-3,-1,1,-1,3,0,-1]),(381,![18,-6,40,-10,-15,-4,-16,37,-4,-35,9,-15,13])]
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
theorem conclusion : AffineWireTree.Solves t1064 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1064

namespace W113Vega13.C04.N1065
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1065
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1065.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4daec,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020131020a020706]⟩,⟨2,44467,0x111011020011,[.raw 2 0x3575ff5 10 0x131020a020706012c02]⟩,⟨2,0x301fa,0x1001200111000,[.raw 2 0x1f7f57f 23 0x134020531052f1e240a230220021f041b020e0a071413]⟩,⟨2,44173,0x111001020011,[.raw 2 0x357dff5 10 0x131020a04012c020704]⟩,⟨2,27583,0x110201000110,[.raw 2 0x35fdfd7 10 0x1350201340207020006]⟩,⟨2,40452,0x110201000111,[.raw 2 0x35fdfd5 10 0x1350200040134020704]⟩,⟨2,0x1ce6b,0x1001010111021,[.raw 2 0x1f7757d 10 0x12e0222020706013502]⟩,⟨2,1082,0x1001200111001,[.raw 2 0x1f7f57d 10 0x1340200040135020704]⟩,⟨2,23873,0x110211000111,[.raw 2 0x35f5fd5 23 0x531052f1e240a230220021f041b020e0a071413013402]⟩,⟨2,66753,0x110211000110,[.raw 2 0x35f5fd7 10 0x1350207040134020004]⟩,⟨2,1697,0x1010110101120,[.raw 2 0x1dd775f 23 0x1934192f012b012764243223320a320732033213013102]⟩,⟨2,40140,0x1010110121100,[.raw 2 0x1dd775f 10 0x12c020a020706013102]⟩,⟨2,21690,0x101001020011,[.raw 2 0x377dff5 10 0x13102012c020a020706]⟩,⟨2,6586,0x1001001010021,[.raw 2 0x1f7ddfd 29 0x1300214351434192d012b64220a1f0c1e021d021802100a0f28075019]⟩,⟨2,47823,0x1011010000121,[.raw 2 0x1d77fdd 19 0x12f0219341931192d012b012664243223190f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1065.length) := [(9371,0,0),(17326,0,1),(17369,0,2),(18321,0,3),(18559,0,4),(18431,0,5),(18457,0,6),(18487,0,7),(18433,0,8),(18419,0,9),(18487,0,10),(18493,0,11),(18490,0,12),(0xaaca5,0,44),(0x104cb1,0,49),(0xb0a86,0,52),(9304,1,1),(18168,1,2),(18738,1,3),(18110,1,4),(18224,1,5),(18206,1,6),(17917,1,7),(18314,1,8),(18251,1,9),(18224,1,10),(18472,1,11),(18030,1,12),(9213,2,2),(19103,2,3),(18055,2,4),(18197,2,5),(18355,2,6),(18475,2,7),(18222,2,8),(18233,2,9),(18298,2,10),(18139,2,11),(18335,2,12),(9018,3,3),(17998,3,4),(17953,3,5),(18036,3,6),(18341,3,7),(17926,3,8),(17977,3,9),(18045,3,10),(17856,3,11),(18271,3,12),(0x241781,3,44),(9163,4,4),(18248,4,5),(18220,4,6),(18219,4,7),(18193,4,8),(18291,4,9),(18227,4,10),(18280,4,11),(18337,4,12),(0x352beb,4,35),(9144,5,5),(18213,5,6),(18167,5,7),(18265,5,8),(18248,5,9),(18211,5,10),(18197,5,11),(18140,5,12),(9118,6,6),(18318,6,7),(18216,6,8),(18205,6,9),(18252,6,10),(18110,6,11),(18193,6,12),(9350,7,7),(18170,7,8),(18170,7,9),(18299,7,10),(17903,7,11),(18359,7,12),(0x4cd9e1,7,34),(0x8bf230,7,36),(0x15ea03,7,45),(0x2e9b7,7,47),(0xe2300,7,52),(9136,8,8),(18224,8,9),(18205,8,10),(18202,8,11),(18148,8,12),(9126,9,9),(18203,9,10),(18193,9,11),(18137,9,12),(9116,10,10),(18165,10,11),(18229,10,12),(0x1d9997,10,34),(0x4d6050,10,36),(0xca927,10,45),(0xb7cee,10,49),(9222,11,11),(18163,11,12),(0x18659e,11,35),(4618,11,43),(0x15363c,11,44),(9237,12,12),(0x834806,12,35),(0x36bb3e,12,44),(0x8500a,12,49),(36077,13,13),(0xef541,13,45),(0x2094b,13,48),(0x1909a,13,52),(92135,14,35),(78516,14,52),(0x27930,15,47),(43637,18,32),(0x6ffb5,23,52),(0x2a6cf,25,45),(0xa87f9,26,35),(0x1c628,27,35),(89531,28,49),(9962,29,49),(76739,30,45),(95275,31,31),(8,31,43),(0x45cd0,32,34),(0x17ea31,32,36),(1692,32,42),(0x6366c,32,45),(0x561bf,32,52),(0x35c27,33,35),(0x19a3fb,34,40),(6368,34,43),(0x2634d,34,47),(89105,35,38),(24157,35,39),(32528,35,41),(0x25da47,35,45),(0xcc2b6,35,46),(0x76747,35,50),(0xaa517,36,40),(0x38a14e,36,45),(0x118321,36,47),(86053,36,48),(0x3d7f20,36,49),(0x3dff7,37,49),(99364,38,52),(667,39,43),(627,42,43),(11156,43,45),(7665,43,53),(0x12a199,44,44),(0x4bd35,45,45),(0x67aa8,45,46),(0xd28f5,45,52),(0x166529,47,52),(0xa368e,48,49),(7485,48,50),(0x4a865,48,52),(0x21c749,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(827,![13,3,0,16,13,-20,-14,-15,-20,-17,-4,31,40]),(56089,![2,-2,-3,-2,3,0,2,0,0,-1,4,-1,1]),(1127,![2,-31,21,28,-3,-5,9,40,-5,-4,8,-23,21]),(14236,![4,1,0,2,0,2,-2,1,2,-4,-1,0,-2])]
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
theorem conclusion : AffineWireTree.Solves t1065 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1065

namespace W113Vega13.C04.N1069
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1069
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1069.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x8fd7478474d36a1be50aa,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0xb5ca81991ca9e7ddbfbd6,0x2000100111100,[.raw 2 0x3fdf55f 13 0x12c0201340130012d01250209]⟩,⟨2,0x2661582ed7c9418c27060,0x111011000211,[.raw 2 0x3575ff5 8 0x132020904012c02]⟩,⟨2,0x184b02610ca024788e2280,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x1def14a4b02772cef78bc,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,0xaa7f3b6f601a656d4a2,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩,⟨2,0x735e40f7f370990a673d8,0x1001001010021,[.raw 2 0x1f7ddfd 15 0x13002192d012b012632243222190b]⟩,⟨2,0x69c9f655deb8c839fb8ce,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020b04013102]⟩,⟨2,0x6fbf21730529dd96135e0,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020131020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1069.length) := [(0x12da8967649fd207cbca8,7,21),(0x118afbaa67503708c2dcaa4,7,49),(0x3093a717768925135a1c9c,11,18),(0xb162c084ae6bc68e92798,11,28),(0x19e9ef268662f2b414f1a,11,43),(0x127e6f46d22468e88806d8,13,35),(0x1c04f3c98590382710b924,14,35),(0xb0d9b050d6bf8e56cd508,15,34),(0x4375e73e8d6eea1c5623e,15,40),(0xd8c91afc9d16a681319bc,16,34),(0x2b9195a2d13749ee1dcd16,16,40),(0x3d3355a85bd06f00c03fa,16,51),(0x67aa251dae4c704713d24,17,34),(0x6b1a44dd060e12c9487dc,17,45),(0x16d74d46fc8d59bcc8b064,18,35),(0x1b3147ea2748180ac6772,18,43),(0xb6802290432499f33d35e,18,44),(0x1f7577cf4869c6768fa28,18,46),(0x1bf3468bcaea7aaddde14,20,24),(0x13f4cd2f3913913ddba1e4,20,34),(0xec0b3061784350e537278,21,45),(0x68cf55e429179f16655e6,21,50),(0x14b26c6f8d1f3f0e57a930,23,45),(0x1b18c5be338d58a2494594,23,48),(0x353c7091818937ca34c6c,24,29),(0x9ece16365ef3ba7f31ce0,24,36),(0x6e5022f66448cc869dda0,24,40),(0x17cefd334849efc9ae8,24,42),(0xb0cc63f9477545d78a840,24,47),(0x312fe4ba5cdd797edd5fd6,24,48),(0x3219ff0d59fca9d6f57948,24,49),(0x1c1450ff720d4bce354fc,25,25),(0xfcf3ba5c5c587bcb51c94,25,48),(0xb554c3b27bb282cb604f8,25,51),(0xce03ff5af90b3abd2e1e8,28,34),(0x1aaedc645502101251a184,28,45),(0x121a099112625a940c920,29,31),(0x19281f920f7bebfbff770,29,32),(0x2f8a5f9f4b6556fc548,29,38),(0x286ff298e8fe99d3f326e,29,40),(0x1b9b7e59556ed1d6ab1da,29,45),(0x57464fb56ec002392b39c,29,49),(0x122483357c48ffef563eb8,29,50),(0x425e469270578a420f90c,31,34),(0x893a84cb7f1c68d4dc22,31,43),(0xc4747530b6e503e4fa92a,31,51),(0x2f8f30325a7486778dfd4,32,34),(0x1472875c9dd7c1f6a128e8,32,36),(0x69848bca72a43a04796,32,42),(0x44e0d2be44786295dde8a,32,48),(0x15606df557c074f0ad330,32,52),(0xa4897e4025d6b5a939d80,33,34),(0x4fe766448d5c66e6be956,33,45),(0x1c2e4203965c678b2ca22,34,39),(0x1a384d78b73690c195544,34,42),(0x73757383a0377b4b1c6dd4,34,49),(0x1d02ef355eb54b0e2510,35,42),(0x15ba048945fbacc184d6e2,35,48),(0x1398613fdd711c67ed1236,35,52),(0x591efa8bd4b3bf7db40c26,36,40),(0xa565fb7313f36aac2dbc,36,43),(0x2f27be9f7cdeb20dd40ba,36,51),(0x156f30a22f9112127f472,37,43),(0x581f51ec37e75ba4d0cc,39,43),(0x194120763b929d5ecb1f5,39,45),(0x129105f547780266e293e,39,47),(0x2eb111775baa6604a2ce1,39,50),(0x636a56400d2d9d32ae704,40,41),(0x34ed0f38025acda2901376,40,45),(0x169095756c3dace7aad8,41,49),(0x39dacb823c16cfa00ef,42,43),(0x1059277ea13837a709bba,42,45),(0x5f087aa8f5997c7673c5,42,50),(0x8855a56b9ff59f7689ea,43,49),(0x67d85860b538e335c9860,43,52),(0xa848bf0699dcc8af682bd,45,46),(0x6e9d86361b23a4b2254c8,46,46),(0x672c2e595e5c47a9a446d,47,49),(0x1efac074a03a6a749ccef5,47,50),(0xd1791cf5cf079e1408034,48,50),(0x295ced0ef738f77113f4,49,49),(0xf5117c31cf7f0a31089eb,51,51),(0x32dd30f78690e98eec0ffa,52,52)]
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
theorem conclusion : AffineWireTree.Solves t1069 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1069

namespace W113Vega13.C04.N1070
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1070
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1070.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x95af953aef6480f9f8,0x111011000211,[.raw 2 0x3575ff5 8 0x132020904012c02]⟩,⟨2,0xf57f2814fd4923edc44,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x7b8c0c62b05302a8594,0x1110010002111,[.raw 2 0x15f7fd5 8 0x133020b04013402]⟩,⟨2,0x3526f1888e1853a3b54,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020134020b04]⟩,⟨2,0x10da888045a265736f4,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12f020b04013402]⟩,⟨2,0x56f7afa1ab106c6119e,0x1001001010021,[.raw 2 0x1f7ddfd 15 0x13002192d012b012632243222190b]⟩,⟨2,0x2bdb1652b8a415e1780,0x110012000111,[.raw 2 0x35f7fd5 13 0x132020134012e012c01250209]⟩,⟨2,0xb3d28fb45164e4a3b0,0x2110110101100,[.raw 2 0x35d775f 8 0x131020b04013002]⟩,⟨2,0x1bb7dab69a74f3c514a,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020b04013102]⟩,⟨2,0x5fbc644bbb92e56fd24,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020131020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1070.length) := [(0xecb5558234a701e8268,0,13),(0x145e688b41edcaebc840,0,16),(0x378205216fee770ab12,0,41),(0x321475327082b894220,7,28),(0x1ccaf4f5bc213aca2d0,7,40),(0x11815635501c0f9f5a44,7,51),(0x26dc760aab42d2424750,11,18),(0xc264649942678e2f8c0,11,35),(0x41c3ce2806a22b0ddf2,11,43),(0x295783cab302cf1ad44e,11,44),(0x36d65c6ecb7290d83b4,11,46),(0x1d3d4d0b53ed6ae9da0,13,18),(0x24f4d595d9abdd04a50,13,23),(0x97c2255193ae9888bc,13,35),(0xe1804a19c224e7ebf70,13,44),(0xcd098b50f25fd6ff664,13,51),(0x1a2ecb713547baa8a,14,43),(0x1c4ada8b4264b0cf2c8,15,28),(0x240552dc6ced633248d8,15,34),(0x8cd9baa3b6ea5475822,15,44),(0x6f93ce9d0605172931a,15,48),(0xdad7cf667ffb135e322,15,51),(0xf598e1a96fc311bc620,16,34),(0x181dc74c48dada4c2380,18,34),(0xed2b39defacda5e4724,18,35),(0xb55dbb7be12741bfaa,18,43),(0xa54a42909780b1b24e4,18,45),(0x124a50d0c933dceb01ca,22,45),(0x7364505c12b45d90d0,23,25),(0x131aea54636a199b089a,23,48),(0x9e4a3b870adf506fdc0,24,34),(0x1f169041aadbe4dfb5c,24,37),(0x1f400f7431aa9ddde8,24,39),(0x11cdfcc47e61e2bb7d36,24,48),(0x270c398ce4c02f527efc,24,49),(0xded898662057c48aac8,24,52),(0x2cdd26abbbbabde2d0,25,25),(0x1b59845349dd6db6040,25,35),(0x7976401052a5b722958,26,51),(0x3215e1e66980d2f3634,27,37),(0x12a09a50a3c9674a458,27,45),(0xe2e7a99485864450d8,27,52),(0x8d9b8b3573595ae08d8,28,34),(0x9484e0d1834ae9b5634,28,45),(0x20f84d971d69fad517c,28,52),(0x594be9611f5038e6428,29,36),(0x2bbfd403383db4610fc,29,49),(0x2890706b7a33b961728,29,50),(0xaa6cca3813b7aba9278,31,34),(0xec9f33399d32ee335e2,31,45),(0x417d877c1af8f4b840,34,38),(0x3c538dcea2021e3709c,34,42),(0x934947f3001a056040f0,34,49),(0xf82eb216382cafffb0,35,35),(0x2d59989760e6ecb8110,35,46),(0x7e87dc8d02f350b4cb14,35,48),(0x7bcac4bec3fcaf94f568,36,40),(0xe31e823b272940ffa50,36,47),(0x10174e6f5bd46250ee1c,36,50),(0xad226f56d3e13b40b38,36,51),(0x225da977e1900f54ff20,37,50),(0xc33f2fa43a914ac3f40,37,52),(0x228490812d5ed6e5063,38,52),(0x165d9b827204584e15,39,43),(0x444c86b412661e6132,39,45),(0x6cb589d302961ef9ac,39,50),(0x225f8f24086b4f8285,40,41),(0xb1f3cee3277abef0d44,40,45),(0x5a5cdd9293865b70d4,41,50),(0x21d7046857dd7431cc,42,43),(0x3a9350e7caa9cde3588,42,45),(0x11c89a6d2111e736cd0,42,47),(0x6332492c7472792cc,43,43),(0xaf1e6f1a286857791,43,49),(0x179bc0d7e75f0f2e936,43,50),(0x1d72a91aee87c0d9fcd,43,51),(0x1274d90669c52ba248f9,44,46),(0x1bff2b333ffb3de1770,45,45),(0x2537544ebd611f90dc0,46,51),(0x684727730c96bbf6a5ec,49,50),(0x1c80cd535d6ca89286e3,49,52),(0xe9a7c04019ad8f70493,51,51)]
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
theorem conclusion : AffineWireTree.Solves t1070 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1070

namespace W113Vega13.C04.N1072
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1072.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x41462,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c02053419333732142f192d012b0c1c021b021a0a180c0e5517]⟩,⟨2,49366,0x1000200111100,[.raw 2 0x1fff55f 12 0x12c020133012f012d022408]⟩,⟨2,0x1c94e,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020133020304]⟩,⟨2,56357,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1340224020b06012802]⟩,⟨2,0x20d41,0x110012000111,[.raw 2 0x35f7fd5 10 0x1320201330131012e06]⟩,⟨2,20620,0x1010010201110,[.raw 2 0x1df7f57 14 0x134022402230203080133020004]⟩,⟨2,48956,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13402240223020b08012802]⟩,⟨2,61673,0x1001001010021,[.raw 2 0x1f7ddfd 31 0x130020a340a33232d012b282450220420061f081e021d06180610060f461b]⟩,⟨2,0x2a269,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020131020b04]⟩,⟨2,39318,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1330131012e06013202]⟩,⟨2,32164,0x101101210000,[.raw 2 0x375ddff 12 0x1330201320131012e022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1072.length) := [(9547,0,0),(19134,0,1),(19275,0,2),(19152,0,3),(19084,0,4),(19033,0,5),(19052,0,6),(0x602b3,0,7),(19186,0,8),(18949,0,9),(19182,0,10),(19233,0,11),(18971,0,12),(0x28fc1,0,13),(0x29b991,0,36),(0x94e5b,0,51),(0x7bc2d,0,52),(9625,1,1),(18915,1,2),(19188,1,3),(19042,1,4),(19326,1,5),(19254,1,6),(19038,1,7),(19073,1,8),(19318,1,9),(18954,1,10),(18981,1,11),(19290,1,12),(9836,2,2),(17822,2,3),(18536,2,4),(19149,2,5),(19097,2,6),(19814,2,7),(18631,2,8),(19224,2,9),(19691,2,10),(19134,2,11),(19584,2,12),(9261,3,3),(19643,3,4),(19136,3,5),(19184,3,6),(19126,3,7),(17961,3,8),(20949,3,9),(18852,3,10),(17659,3,11),(20590,3,12),(9739,4,4),(19170,4,5),(19143,4,6),(18875,4,7),(19225,4,8),(19342,4,9),(18864,4,10),(18931,4,11),(19211,4,12),(0x2a1cd2,4,36),(0x196af3,4,49),(9493,5,5),(19042,5,6),(19026,5,7),(19005,5,8),(19214,5,9),(19010,5,10),(18933,5,11),(19128,5,12),(9509,6,6),(19063,6,7),(19047,6,8),(19222,6,9),(19062,6,10),(18957,6,11),(19168,6,12),(9610,7,7),(19508,7,8),(18277,7,9),(19382,7,10),(19785,7,11),(18528,7,12),(5400,7,28),(0x7788e,7,47),(0x525ae,7,48),(0x10b757,7,49),(9003,8,8),(20412,8,9),(19267,8,10),(18104,8,11),(20263,8,12),(8962,9,9),(18536,9,10),(19993,9,11),(17729,9,12),(9750,10,10),(19583,10,11),(18738,10,12),(9237,11,11),(20105,11,12),(0x559ef,11,34),(0x23cec1,11,35),(81197,11,43),(0xd37b0,11,48),(8897,12,12),(24674,14,34),(0x1071be,15,34),(0x25cb2,15,48),(34762,16,34),(52646,16,35),(86110,17,34),(0x720cd,18,34),(0x2cbcb,18,35),(0x1ad38,20,45),(0x1acca,21,45),(0x623c6,22,34),(0x36ee0,22,45),(6361,23,29),(0x5b273,23,48),(0x46421,24,35),(0x5c7a4,24,36),(0x3598f,24,49),(19929,24,52),(28831,25,48),(0x25be4,26,45),(44229,27,45),(83993,28,34),(0x2613c,28,36),(0x1ee85,29,35),(2611,29,43),(0x250ec,31,34),(88749,31,45),(4007,32,34),(0x33021,33,45),(40497,34,42),(0x33956d,34,49),(0x35a71,35,36),(42606,35,43),(0x5dd24,35,44),(0x61e4c,35,46),(0x5ee87,35,47),(0x2b4aec,35,48),(0x562f1,35,52),(0x1ae35,36,43),(0x938de,36,45),(32421,36,46),(64254,36,48),(6634,37,43),(3078,42,43),(56588,42,45),(6356,43,45),(11940,43,49),(23213,43,50),(21079,43,52),(0x7ef96,44,44),(0x11b803,44,46),(0x28cf17,44,52),(0x13e8f7,45,52),(5893,46,46),(0x4d9f5,47,50),(0x18963,48,51),(0x1986b0,49,50),(0xeef41,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(24137,![0,1,1,3,2,-2,-2,0,-2,-2,-2,4,4]),(1579,![12,-32,-24,40,19,28,28,-19,28,-26,-18,32,-33]),(95513,![1,-1,-1,-1,0,1,1,1,2,0,1,-4,-3]),(522,![5,-16,35,-40,-21,-6,-6,28,-2,-21,30,22,-4]),(263,![4,-4,-16,-39,2,0,0,14,-35,40,6,-30,38]),(41969,![2,0,0,3,4,-2,-2,2,-2,-4,3,-1,4]),(27031,![3,-4,-2,1,1,2,2,2,3,-1,1,-2,-3])]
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
theorem conclusion : AffineWireTree.Solves t1072 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1072

namespace W113Vega13.C04.N1074
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1074
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1074.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,43325,0x111011000211,[.raw 2 0x3575ff5 32 0x1963302ac3201962f01962d062b01263c1c0a1b0a1a32183c0e03db17012c02]⟩,⟨2,0x46bba,0x1000100111200,[.raw 2 0x1fdf57f 32 0x12c0201963302ac3201962f01962d062b01263c1c0a1b0a1a32183c0e03db17]⟩,⟨2,14372,0x2010110101100,[.raw 2 0x3dd775f 8 0x131020130020b04]⟩,⟨2,48937,0x1001001010021,[.raw 2 0x1f7ddfd 29 0x130020a330a31192d012b14242822021f041e021d02180210060f2819]⟩,⟨2,16203,0x110110101120,[.raw 2 0x35d775f 29 0xa330a31192d012b14242822021f041e021d02180210060f2819013002]⟩,⟨2,34363,0x2110110101100,[.raw 2 0x35d775f 8 0x131020b04013002]⟩,⟨2,0x41964,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020b04013102]⟩,⟨2,6516,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12f021934012b01261907]⟩,⟨2,0x31255,0x110012000111,[.raw 2 0x35f7fd5 10 0x1320201330131012e06]⟩,⟨2,40933,0x1010010201111,[.raw 2 0x1df7f55 12 0x1320131012e022208013302]⟩,⟨2,2067,0x1010210001111,[.raw 2 0x1df7f55 10 0x12f0224020306013302]⟩,⟨2,33617,0x110001000211,[.raw 2 0x35fdff5 24 0x13502012a0229032614210a1f1e1a66180a140a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1074.length) := [(8760,0,0),(17597,0,1),(17873,0,2),(17496,0,3),(17662,0,4),(17168,0,5),(17195,0,6),(17410,0,7),(17258,0,8),(17110,0,9),(17728,0,10),(17037,0,11),(17277,0,12),(0x27ab3c,0,36),(8905,1,1),(17537,1,2),(16866,1,3),(16747,1,4),(17935,1,5),(17500,1,6),(17508,1,7),(17639,1,8),(17752,1,9),(16939,1,10),(17406,1,11),(17219,1,12),(8828,2,2),(16746,2,3),(17097,2,4),(17444,2,5),(17669,2,6),(17453,2,7),(17632,2,8),(17497,2,9),(17370,2,10),(17244,2,11),(17291,2,12),(9076,3,3),(18098,3,4),(17581,3,5),(17052,3,6),(17627,3,7),(17161,3,8),(17355,3,9),(17901,3,10),(18053,3,11),(18091,3,12),(0x544f2,3,44),(9514,4,4),(16586,4,5),(16845,4,6),(17368,4,7),(16751,4,8),(16801,4,9),(18624,4,10),(18391,4,11),(18455,4,12),(9223,5,5),(17096,5,6),(17728,5,7),(17689,5,8),(17973,5,9),(16808,5,10),(16957,5,11),(16890,5,12),(9317,6,6),(17159,6,7),(17851,6,8),(17445,6,9),(16861,6,10),(17004,6,11),(17055,6,12),(0x1e6aa5,6,34),(8813,7,7),(17387,7,8),(17466,7,9),(17465,7,10),(17201,7,11),(17276,7,12),(95548,7,47),(0x12dfee,7,53),(9001,8,8),(17876,8,9),(16990,8,10),(16733,8,11),(16652,8,12),(8999,9,9),(16931,9,10),(17021,9,11),(16722,9,12),(9232,10,10),(17697,10,11),(17982,10,12),(9373,11,11),(18436,11,12),(0x286974,11,48),(67345,11,52),(0x41be67,11,53),(9270,12,12),(0x1c605,13,34),(49612,13,40),(0x19a7e,13,49),(49495,13,52),(0x1fde4,13,53),(0x83594,14,34),(0x57d91,14,45),(0x6d7ac,15,44),(0x2f48e,15,49),(0x7d31e,16,52),(0x35295,18,29),(0x151ea9,18,35),(0x26b61,18,36),(0x472d5,18,48),(0x259da,18,51),(23587,20,45),(0x302a1,21,45),(0x2f681,22,45),(0x3d11b,23,45),(0x66905,24,34),(0xa4803,24,36),(2919,24,43),(0x38862,24,49),(0x43dc1,25,47),(52549,27,45),(0x273be,28,36),(52436,28,45),(30095,29,34),(23109,29,40),(0x322c8,29,45),(87122,29,47),(0xab150,29,49),(0x3a6c5,29,52),(0x6bf45,31,34),(0x79870,31,45),(0x257dd,33,45),(0x1c5552,34,36),(10558,34,38),(5206,34,43),(0xdeef9,34,48),(0x404ecd,34,49),(0x5060d,34,50),(0xcd9fd,35,48),(0x9f49a,36,40),(40069,36,47),(0x7c550,36,51),(0x191104,36,53),(0x70c05,37,53),(651,39,43),(0x55add,40,51),(3135,42,43),(62965,42,45),(13743,43,47),(39615,43,49),(3585,43,51),(62485,43,53),(0x10d1f2,44,45),(0x4cb81,45,49),(0x1a2a75,47,49),(0x1bbfc,47,50),(0x715af,48,48),(26735,50,53),(0x1a2a5,51,52),(0x4a5d6,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(233,![4,-12,-6,16,40,-20,-20,-3,-22,-19,27,30,31]),(352,![31,-21,3,-10,18,-10,-10,9,13,3,36,-40,-25]),(25556,![1,-1,0,-2,0,1,1,4,-2,-2,-1,0,1]),(0x1bfe7,![0,0,0,2,2,-1,-1,-1,-2,-1,-1,4,2]),(812,![28,-12,-1,17,-3,8,5,23,-24,-40,16,-26,32]),(96852,![2,-1,0,-4,0,0,-1,3,0,-1,0,3,-1]),(1784,![0,11,-8,14,-6,35,-40,15,-5,14,-1,0,-4])]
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
theorem conclusion : AffineWireTree.Solves t1074 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1074

namespace W113Vega13.C04.N1075
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1075
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1075.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xf4ce62f,0x1000100111200,[.raw 2 0x1fdf57f 32 0x12c0201963302ac3201962f01962d062b01263c1c0a1b0a1a32183c0e03db17]⟩,⟨2,0x3e6e1eb,0x1000200111100,[.raw 2 0x1fff55f 12 0x12c020133012f012d022408]⟩,⟨2,0x21a348c,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12f021934012b01261907]⟩,⟨2,0x6ff3e4c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020133020304]⟩,⟨2,0x4690e9a,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1330131012e06013202]⟩,⟨2,0x37ab757,0x1001001010021,[.raw 2 0x1f7ddfd 29 0x1300205350a330a31142d012b0a242822041f041e021d0210060f2819]⟩,⟨2,0x7cdd30a,0x110012000111,[.raw 2 0x35f7fd5 10 0x1320201330131012e06]⟩,⟨2,0x37fb67d,0x2110110101100,[.raw 2 0x35d775f 8 0x131020b04013002]⟩,⟨2,0xba74137,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020b04013102]⟩,⟨2,0x74fe5f,0x101101210000,[.raw 2 0x375ddff 12 0x1330201320131012e022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1075.length) := [(68175,0,0),(0x21345,0,1),(0x214d7,0,2),(0x213fb,0,3),(0x21312,0,4),(0x2143a,0,5),(0x21418,0,6),(0x215d4,0,7),(0x2161b,0,8),(0x213f6,0,9),(0x21644,0,10),(0x2142e,0,11),(0x21459,0,12),(0xfd5a2be,0,13),(68043,1,1),(0x21218,1,2),(0x2184c,1,3),(0x217fd,1,4),(0x2148d,1,5),(0x214b4,1,6),(0x21197,1,7),(0x214c3,1,8),(0x21319,1,9),(0x2119d,1,10),(0x21691,1,11),(0x2118a,1,12),(67669,2,2),(0x217c4,2,3),(0x21831,2,4),(0x21303,2,5),(0x2134a,2,6),(0x2149d,2,7),(0x2149d,2,8),(0x21675,2,9),(0x214b7,2,10),(0x210a1,2,11),(0x21608,2,12),(0x5d40109,2,45),(67680,3,3),(0x212bb,3,4),(0x214a2,3,5),(0x2148e,3,6),(0x213b9,3,7),(0x21049,3,8),(0x21452,3,9),(0x21291,3,10),(0x2149f,3,11),(0x214c0,3,12),(0x3a845a81,3,35),(0x30e771fb,3,36),(67896,4,4),(0x214dc,4,5),(0x214ba,4,6),(0x2129a,4,7),(0x2137d,4,8),(0x2122c,4,9),(0x21262,4,10),(0x21706,4,11),(0x211af,4,12),(0x372ae49d,4,49),(68345,5,5),(0x215d5,5,6),(0x2125b,5,7),(0x21429,5,8),(0x214b3,5,9),(0x21229,5,10),(0x21708,5,11),(0x213cd,5,12),(68309,6,6),(0x21274,6,7),(0x21404,6,8),(0x214aa,6,9),(0x21236,6,10),(0x216e1,6,11),(0x213d6,6,12),(68876,7,7),(0x2161c,7,8),(0x215d8,7,9),(0x219e4,7,10),(0x20eae,7,11),(0x2187d,7,12),(0x50a41b81,7,34),(67718,8,8),(0x2171a,8,9),(0x2163a,8,10),(0x210ee,8,11),(0x21869,8,12),(67656,9,9),(0x21644,9,10),(0x217b4,9,11),(0x211d5,9,12),(0x80626fc5,9,48),(68972,10,10),(0x20e1c,10,11),(0x21857,10,12),(68554,11,11),(0x214c9,11,12),(0x5adbe1,11,43),(68043,12,12),(0xb8692df,13,52),(0x13cf8ed,15,34),(0x1751167,16,35),(0x1a1be1c1,16,52),(0x3444e50c,18,35),(0x6ccb22,18,43),(0xf088ae9,18,48),(0xa27d401,20,34),(0xfb9831c,21,45),(0x1997a17c,22,34),(0x10373968,22,45),(0x15dcdd2f,24,34),(0x50c6de8,24,36),(0x47bb5f0,24,45),(0x1726e995,24,48),(0x2e0d84e2,24,49),(0xf4766a,25,47),(0x1368729c,27,34),(0x44df0b,27,43),(0x7e4c6c4,27,45),(0x158f6978,28,34),(0xc34173a,28,36),(0x8b81ccb,28,48),(0x4c1fba4,28,53),(0x1231b80,29,40),(0x3f1241,29,43),(0x11de42da,29,49),(0xfc6e9a9,29,52),(0xac576da,31,45),(0x46b31d0,32,34),(0x819ec54,32,45),(0x11e48475,32,49),(0x153a70b,34,38),(0xb57925a,34,40),(0x117d095,34,42),(0xd603345e,34,49),(0x73e3db37,35,36),(0x505d6b4f,35,44),(0x5011c3c3,35,47),(0xbde8b9fe,35,48),(0x1e5dd920,35,49),(0x34a30be1,35,53),(0x80e4472d,36,40),(0x2fc6b0b,36,43),(0x253e859e,36,44),(0x9fe1dd20,36,47),(0x5371ac30,36,52),(0x1e4385,39,43),(0x2e9ec30c,40,45),(0x23fe55d,40,53),(0x1a2a04,42,43),(0x3b5ad8a,42,45),(0x6707ac,43,45),(0x199ac5a,43,47),(0x21abf37,43,49),(0x9ecbf7,43,51),(0x23f963e9,44,48),(0x1294a2d2,45,49),(0x4739734,46,49),(0x182381d0,46,53),(0x1d1f74bb,47,49),(0x3803264,47,50),(0x2c88fe,48,51),(0x13022376,48,53),(0x3ef806a3,51,52),(0x187291d7,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4d94243,![0,0,0,2,1,-1,-1,-2,-2,-1,0,4,4]),(0x185e74,![2,17,38,-40,-20,-2,-2,14,-32,-20,10,4,1]),(0x9d6a0,![11,-17,1,-16,-9,-9,-9,16,20,5,40,-23,3]),(0x47fc462,![1,1,0,4,2,-1,-1,0,-1,-3,0,0,2]),(0xbe441,![7,8,-2,40,18,-9,-9,-3,-12,-27,-2,-1,19]),(0x13bf69,![5,-11,15,-4,-14,-16,-16,40,6,-3,33,-34,20]),(0x7235e,![10,14,-18,-15,15,0,0,-10,-38,40,-15,-31,35])]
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
theorem conclusion : AffineWireTree.Solves t1075 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1075

namespace W113Vega13.C04.N1078
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1078
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1078.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,5516,0x2111011000011,[.raw 2 0x3575ff5 13 0x1340130012d01250209012c02]⟩,⟨2,0x32079,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020a04]⟩,⟨2,0x1956c,0x2000100111100,[.raw 2 0x3fdf55f 13 0x12c0201340130012d01250209]⟩,⟨2,0x2885d,0x2110010000111,[.raw 2 0x35f7fd5 8 0x134020132020604]⟩,⟨2,0x4108a,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,15261,0x1001200111000,[.raw 2 0x1f7f57f 17 0x1320205340a240220021f041b02190f0d]⟩,⟨2,62472,0x1001001010021,[.raw 2 0x1f7ddfd 15 0x13002192d012b012632243222190b]⟩,⟨2,24650,0x110211000111,[.raw 2 0x35f5fd5 17 0x5340a240220021f041b02190f0d013202]⟩,⟨2,64845,0x1001000110021,[.raw 2 0x1f7f5fd 15 0x130022204192d012b012632241909]⟩,⟨2,86188,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020b04013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1078.length) := [(27610,0,0),(54648,0,1),(54596,0,2),(55337,0,3),(55622,0,4),(55169,0,5),(55089,0,6),(55277,0,7),(55075,0,8),(55668,0,9),(54985,0,10),(54861,0,11),(55327,0,12),(27907,1,1),(55869,1,2),(54652,1,3),(53907,1,4),(55323,1,5),(55452,1,6),(55325,1,7),(55471,1,8),(55190,1,9),(55386,1,10),(55594,1,11),(55325,1,12),(27927,2,2),(54614,2,3),(53906,2,4),(55270,2,5),(55440,2,6),(55394,2,7),(55415,2,8),(55401,2,9),(55323,2,10),(55468,2,11),(55364,2,12),(27694,3,3),(55560,3,4),(55181,3,5),(55146,3,6),(55245,3,7),(55136,3,8),(55356,3,9),(55151,3,10),(55066,3,11),(55217,3,12),(42969,3,42),(27925,4,4),(55404,4,5),(55357,4,6),(55332,4,7),(55330,4,8),(55405,4,9),(55361,4,10),(55334,4,11),(55396,4,12),(27463,5,5),(54947,5,6),(55076,5,7),(54924,5,8),(55260,5,9),(54904,5,10),(54808,5,11),(55043,5,12),(27456,6,6),(55032,6,7),(54907,6,8),(55175,6,9),(54870,6,10),(54799,6,11),(55002,6,12),(27424,7,7),(55058,7,8),(54572,7,9),(55155,7,10),(55207,7,11),(54872,7,12),(57201,7,36),(0x1309b0,7,40),(0x6d16d,7,45),(0x36d0d5,7,47),(0xabca6,7,48),(0x5a22f1,7,49),(27449,8,8),(55253,8,9),(54860,8,10),(54764,8,11),(55056,8,12),(26717,9,9),(55618,9,10),(55824,9,11),(54585,9,12),(0x11ec13,9,35),(20486,9,43),(27357,10,10),(54573,10,11),(55181,10,12),(27177,11,11),(55177,11,12),(24870,11,32),(0x19c9a,11,43),(27414,12,12),(0x874e3,13,40),(10849,14,43),(9086,16,43),(19099,17,43),(36957,18,32),(0x9d0af,18,35),(0x20c4e,18,52),(0x5b410,22,35),(7044,22,43),(0x30bcc,22,45),(0x62607,23,35),(10284,24,29),(0x3c74b,24,48),(0x398ba,24,50),(7297,25,45),(65200,25,51),(46751,26,35),(0x2ab28,26,45),(0x42908,27,45),(14938,28,32),(0x1ccad,28,35),(490,28,43),(0x6a512,28,45),(0x71d29,28,52),(0x2096c,29,31),(0x62f3d,29,34),(0x27fe0,29,45),(0x38e13,29,51),(14169,31,32),(1494,31,39),(431,31,43),(45592,31,45),(0x1c66e,31,49),(0xc0dd9,32,34),(0x3170c,32,52),(0x2b400,34,34),(0x25651b,34,36),(0x6e93b,34,45),(0x3fbd0,35,40),(72806,35,41),(0x86d8f,35,46),(0x1dd892,35,47),(0x557af,35,50),(0x1878db,35,51),(0x570585,36,40),(0x23bcbc,36,47),(0x299fa0,36,51),(53865,39,40),(1137,39,43),(26345,39,44),(95717,40,45),(0x19765,40,49),(0x35b70d,40,50),(1291,42,43),(78748,43,49),(57712,43,52),(0x7bd57,44,50),(0xa61ab,45,51),(0x3f66b,45,52),(0xf5951,47,48),(0xfcdc0,47,49),(0x117099,47,50),(0x17c1b2,48,51),(0x59721,49,51),(0x53013,50,51),(0x1e444e,50,52),(0x141e6c,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(41111,![0,2,-2,-1,2,0,0,3,0,-2,2,-4,-2]),(0x1ecf7,![0,1,0,4,0,-1,2,0,-1,-3,-3,-2,3]),(528,![11,-3,3,4,-1,7,5,-11,7,-40,16,23,-10])]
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
theorem conclusion : AffineWireTree.Solves t1078 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1078

namespace W113Vega13.C04.N1079
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1079
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1079.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x74add,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020a04]⟩,⟨2,0x1d9c4,0x1001200111000,[.raw 2 0x1f7f57f 21 0x132020533052f1e240a230220021f041b020e1411]⟩,⟨2,0x1e9f1,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020134020b04]⟩,⟨2,39031,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12f020b04013402]⟩,⟨2,0x1f8c2,0x110211000111,[.raw 2 0x35f5fd5 21 0x533052f1e240a230220021f041b020e1411013202]⟩,⟨2,0x1a276,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020131020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1079.length) := [(8249,0,0),(16457,0,1),(16086,0,2),(15919,0,3),(16278,0,4),(16775,0,5),(16438,0,6),(16397,0,7),(16769,0,8),(16189,0,9),(16475,0,10),(16600,0,11),(15765,0,12),(0x32c83f,0,36),(18289,0,39),(0x74bcc,0,45),(0x23775e,0,49),(0x1f8667,0,50),(8037,1,1),(16269,1,2),(16766,1,3),(16547,1,4),(16258,1,5),(16107,1,6),(16458,1,7),(16285,1,8),(16411,1,9),(16428,1,10),(16589,1,11),(16698,1,12),(8249,2,2),(16565,2,3),(16240,2,4),(16431,2,5),(15857,2,6),(17146,2,7),(16456,2,8),(16443,2,9),(16676,2,10),(15625,2,11),(16328,2,12),(7962,3,3),(15948,3,4),(16561,3,5),(16705,3,6),(16209,3,7),(16545,3,8),(16778,3,9),(16233,3,10),(15376,3,11),(15787,3,12),(0x104f13,3,14),(8098,4,4),(16651,4,5),(16857,4,6),(15627,4,7),(16649,4,8),(16658,4,9),(16063,4,10),(16336,4,11),(15659,4,12),(8115,5,5),(16127,5,6),(16339,5,7),(16236,5,8),(15871,5,9),(16420,5,10),(17260,5,11),(16753,5,12),(8583,6,6),(15674,6,7),(16115,6,8),(16675,6,9),(15969,6,10),(16480,6,11),(16809,6,12),(8031,7,7),(16340,7,8),(16741,7,9),(16603,7,10),(17220,7,11),(16492,7,12),(0x421f3c,7,34),(0xb6a17,7,45),(8111,8,8),(15848,8,9),(16395,8,10),(17247,8,11),(16726,8,12),(8209,9,9),(16316,9,10),(15733,9,11),(17182,9,12),(8302,10,10),(16699,10,11),(16423,10,12),(92388,10,34),(0x43b578,10,36),(0x3815d,10,47),(8017,11,11),(14960,11,12),(0x1dcded,11,35),(0x2781fc,11,44),(7704,12,12),(0x1c208c,12,35),(0x4ab32,13,35),(90582,13,45),(0x67d47,13,47),(0x8fa49,14,35),(4820,14,43),(0x5c9dd,14,44),(0x831c5,15,35),(0x35f9a,15,45),(53548,15,47),(45686,16,35),(1194,17,43),(35820,18,43),(0x6f7a5,18,50),(0xb5b2d,19,35),(0x556bb,22,35),(0x24e3e,23,45),(5072,24,43),(2409,25,29),(0x42aee,25,45),(0x75739,26,35),(0x3265f,27,34),(5992,27,43),(0x47370,28,45),(89632,28,51),(0xd5485,29,34),(79175,29,48),(3699,29,51),(0xad3e6,31,34),(0xe5485,31,36),(18820,31,43),(0x7c66e,31,45),(0x5ab72,32,34),(0x223925,32,36),(0x1a527,32,45),(96183,32,48),(0x875c3,32,50),(0x6194a,33,35),(0x4ab95,33,45),(0x6c994,34,37),(0x11d087,34,49),(0xf787f,35,46),(0x76826,35,47),(0x1272df,36,40),(0x3125a0,36,47),(0x6d46f9,36,51),(0x88e5a,40,49),(0x395ef,40,50),(61094,41,45),(114,42,43),(5770,42,51),(11612,42,52),(2877,43,43),(36593,43,44),(83114,43,49),(2822,43,52),(0x2e8e2b,44,49),(0x14707c,44,50),(0x68b7c,45,51),(0x27435,47,49),(97587,48,50),(0x9e5bb,48,51),(0x3cceb,49,51),(0x209d77,50,51),(23340,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12283,![0,1,-3,-2,2,1,0,2,1,-2,4,-3,-1]),(489,![7,-5,0,26,25,-20,-3,18,-20,-23,1,4,40]),(1463,![40,5,-7,-26,14,2,21,-8,2,-30,-20,21,-9]),(1062,![7,-8,15,14,-1,-12,-11,-27,-12,7,-5,40,25]),(345,![22,9,-4,24,0,0,2,5,0,-40,9,-11,23]),(180,![24,-3,-16,-21,7,21,-7,-3,21,-27,2,40,-28]),(1907,![5,-9,-31,6,26,-2,40,-28,-2,4,-22,-5,1])]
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
theorem conclusion : AffineWireTree.Solves t1079 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1079

namespace W113Vega13.C04.N1081
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1081
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1081.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x187575f7bd3d9548f68227e,0x2000100111100,[.raw 2 0x3fdf55f 15 0x12c0201340130012d0125020b020b]⟩,⟨2,0x2697314effc0add7e65cac,0x2111011000011,[.raw 2 0x3575ff5 15 0x1340130012d0125020b020b012c02]⟩,⟨2,0x21d96ba9b8eca636962e94,0x1010010000211,[.raw 2 0x1df7ff5 13 0x13402012b19280126320b1909]⟩,⟨2,0x1fbf92918ed93983afd05c,0x1020010000111,[.raw 2 0x1ff7fd5 26 0x134027d32642d032b03290526322328200a1e141d281c01fa15]⟩,⟨2,0x6d26a7ae144b831ec270fa,0x2010010000111,[.raw 2 0x3df7fd5 10 0x134020132020b020606]⟩,⟨2,0x1ff5a2f5e7a7b109975598,0x1010010000112,[.raw 2 0x1df7fd7 8 0x134020128020b04]⟩,⟨2,0x5b1cab9f2d6b03f38e96f6,0x1110010000112,[.raw 2 0x15f7fd7 8 0x134020b04012802]⟩,⟨2,0x6498aecbf6af1fd9df78f4,0x1001200111000,[.raw 2 0x1f7f57f 19 0x1320205340a240220021f041b02190a0b0f0f]⟩,⟨2,0x415e1e846a9551d516b746,0x1001001010021,[.raw 2 0x1f7ddfd 15 0x13002192d012b012632243222190b]⟩,⟨2,0x794ba593e00d5dfb5a8314,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020131020b04]⟩,⟨2,0x1dab9c904cdbdf7364490e,0x110111001120,[.raw 2 0x35d5f5f 15 0x192d012b0126322419090130022204]⟩,⟨2,0x5d9b8884800d18b7b3f930,0x110211000111,[.raw 2 0x35f5fd5 19 0x5340a240220021f041b02190a0b0f0f013202]⟩,⟨2,0x19a4dc05691a570dc8410,0x1001000110120,[.raw 2 0x1f7f5df 15 0x1930012b012632221909012d022404]⟩,⟨2,0x59d048703867aa7f5a1340,0x1001000110021,[.raw 2 0x1f7f5fd 15 0x130022204192d012b012632241909]⟩,⟨2,0x3a31e8522fe3625a040f6c,0x2001011010011,[.raw 2 0x3f75df5 10 0x1300207040133020b04]⟩,⟨2,0x184135e8d3e98f2738a6f8,0x2110100101100,[.raw 2 0x35df75f 10 0x133020b040130020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1081.length) := [(0x1933c81aa9ab448f3d4eea4,0,16),(0x399057fdcce3218b6f96b4,7,20),(0xb7e9dc571e5cfc70b8e80,7,42),(0x3ff56dcecbd9ca7884f07c4,11,18),(0x442bafe00d5677ab496200,11,19),(0x7df9062c0e26fc42ecaab4,11,39),(0x2c54fa06f36c6be33a5440,11,43),(0x3d097506d889d5f5ca3178,13,18),(0x2d25d05c5a6cc8e10d24060,13,35),(0xc05c130395bd4dd58e70ac,13,45),(0x1592e23b041900c611a950,14,35),(0x7eabaadeb4f9a354e77746,14,45),(0xca0a6708bda3178d4d75c,15,27),(0x3a8904c8481a72c1fec4d1c,15,34),(0x1c5956e115c36f7cb6c84,15,40),(0x6bdebc074b1bf2f6b46334,15,52),(0x29c72a22106ff95d44d22dc,18,35),(0xf5b002b41586bed81f76c,18,43),(0x14528a01177267d1433466e,18,46),(0x2da4d16b8cb04055ea9bf74,18,50),(0x1498e410dfd8b5f48ef0b84,21,45),(0xe173d49b466e3f1dc91680,22,34),(0x6b5bc417707647eea8ec8c,22,45),(0x40def854df36b914b09262,23,50),(0x26dcdb3b705c2871eea52c,24,25),(0xd57d8eb5c3d98d6343e984,24,36),(0xb5416af82d6a150be88ca,24,39),(0x4aedd329ff2ba78d5158c,24,41),(0x10becb50d83ffc65ba4cc0,24,42),(0x6e44cd84eb803b1fa3b8,24,43),(0x76f2d18772d510ea5afb62,24,49),(0x464faa83ac413fc6f845fbe,24,50),(0xfb20e4ebfdeaa417a7a26,24,51),(0x8de0dfbfccdd5c0241061a,25,40),(0x19a56627676eed254885f34,25,48),(0xa837b0ebc292bb69a64144,26,34),(0xeeff67bbf3c1f5e5517e46,26,45),(0x22bb8b7d363c8764568979c,26,52),(0x7e8e9d33556d08bfaa7cd4,27,32),(0xc20a5b42dc242bb0ded144,27,50),(0x65947b3cab675cd45cb50c,28,34),(0x339f4a70e65a3f996dd358,28,36),(0xdc321b8a4c2c57ee08dd6,28,41),(0x6e05fb90614cff0e511f2e,28,45),(0xfecc98284366d29e6d9a0,29,32),(0x3d3c7db054a9a47c9224dc,29,35),(0x1987b8a588168e53cd916c,30,31),(0x228b5fe7838ac84352b850e,30,40),(0x48ca6b3e6eaf4ba178d8f0,30,52),(0xc40f4a6897d8aa0fb25fb0,31,31),(0x1e3a6f01b23d8736c01381c,31,34),(0x16457b886bab2a9475b1670,31,36),(0x1bc5fce98642f48e2dcd4b0,31,50),(0x618df27e3ee69ca9cd69c,32,36),(0x1ff41e98331e377b70dfe,32,41),(0x7468ebf39c4206a66f3cc,32,42),(0x3246be0f2128f77bf111716,32,50),(0xa41b5381b2338e420c78bc,33,34),(0xfac9886d5ac42e6df87198,33,36),(0xd722c5352992076c933266,33,45),(0x2f91b0e22a8809c8185bf4,34,42),(0x5a062111e3f9a1d1f588de,35,39),(0x3f25c8ff0b93e251237814,35,41),(0x38c6f612a0e2c9365d76,36,43),(0xad168f225955ab6d39971,37,43),(0x2b5637f897bc98e1dd8198,38,45),(0x14f84fedc5b61e60e6134d,38,52),(0x48d88764cb3e075a296ae,39,43),(0x54bcc5146424478822009,39,45),(0x1e14fbc636c952815f9344,39,52),(0x2e5471339b12bc64a069b9,40,41),(0x448da1cef8d0c62062a68b,40,50),(0x24bbdd2d7c94b4eed45748,41,52),(0x1d48845755a96e427b961,42,43),(0x694e073a7bdbe6658fd71,43,50),(0x12169f8baf8dbf8ad0e965,43,51)]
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
theorem conclusion : AffineWireTree.Solves t1081 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1081

namespace W113Vega13.C04.N1084
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1084
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1084.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4cae9b7ea4a7f46bd3471144,0x2000100111100,[.raw 2 0x3fdf55f 13 0x12c0201360130012d01250209]⟩,⟨2,0xff42b63189429a85c4a0d5e,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13602013402]⟩,⟨2,0xc05afb22168c4f00f3675d8,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1360201340131013006]⟩,⟨2,0x1ee9970e53328fb08ec3b5a2,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13602012802]⟩,⟨2,0xca2061b3e3f0eccfae75d4c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013402]⟩,⟨2,0x743ca9859a77b7386db5e9c,0x110211000111,[.raw 2 0x35f5fd5 17 0x5360a240220021f041b02190f0d013202]⟩,⟨2,0x39c9201bdf3dcec7263b390,0x2110011000111,[.raw 2 0x35f5fd5 8 0x136020604013202]⟩,⟨2,0x1131c165404742dfbbe8fd72,0x1001200111000,[.raw 2 0x1f7f57f 17 0x1320205360a240220021f041b02190f0d]⟩,⟨2,0x9e24e58429f322ac2dd3554,0x2001100111000,[.raw 2 0x3f5f57f 8 0x132020136020604]⟩,⟨2,0x208ed74e6689ac8b1facab04,0x1001001010021,[.raw 2 0x1f7ddfd 15 0x13002192d012b012632243222190b]⟩,⟨2,0x3fff343f9543ce5c1bfa13c,0x1001000110120,[.raw 2 0x1f7f5df 15 0x1930012b012632221909012d022404]⟩,⟨2,0x1d6670eac3490e0597f758f0,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x1300201360134013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1084.length) := [(0x45a0fdec256dd809a0de2548,4,25),(0x83303e3129bd335da2a13348,7,22),(0x2b4ffd1baeaa584fa670291c,7,25),(0xa8849300d08b9ef7b94e5bc,7,41),(0x75b6da127aa1b92fe8c5ba00,13,35),(0x5038a7f2ab4542de4b6c679c,14,35),(0x1a2047033d5c50db1cc0cd6a,14,50),(0x2533809e17803a39edbbbe6,14,54),(0x276c7c9ffde302375d720b0,15,40),(0x3bb88b691dcc64caf5d13fce,15,47),(0xbb3af84bedc80d5090af9b8,15,51),(0x1a8e3b3ce5ed11ccb5f7018e,16,51),(0x2e8ecbe11c625a9c20e8dbcc,16,53),(0x42ba7ead4d3adf3457301c38,17,45),(0x7be3ba7d35d89d7a41478c14,18,35),(0x2b574f2ee9cb608b43003ea,18,43),(0xf906d9d9bcd8c7234947716,18,45),(0x9049ab3293ea161fdb99e8e0,18,50),(0x18d0cea8e9e108ca3e87994c,18,53),(0x3857820723c8dd9aae2f04aa,18,54),(0x1def0491dfac894056613bdc,19,35),(0x38edeaad06334a3070266b4,19,53),(0x3fc689e1d91466570cde1c22,21,45),(0x2b97e3af59c71f6f1ca217c4,22,34),(0x2056049feaea8029c14ec2c,22,35),(0x798d6955e7bdaac6270eddec,22,45),(0x23100cfd0d5a57700583f77c,22,54),(0x496fdf5825e68410385414,23,43),(0x145c983133bf9181e42a5ca4,24,25),(0x6043b7077ede3554860292c8,24,36),(0x162632c2da5b928f902043a,24,42),(0x25f061d228d5884268d49ec,24,43),(0x1f7276e704c6a3da7db0a43a,24,47),(0x602ec676201bb954acf3e2bc,24,50),(0x648af650143d6441d0b8c43e,24,51),(0x568e2b89cd13214a2ef76a34,25,46),(0xe9308951253cca01d7630e8,25,47),(0x46306702f26e033722e801e6,25,49),(0x36a5aa7c4faecf98fb1d9380,26,36),(0x11f720ca07997d8b198fe0a6,26,45),(0x3b663aa5c9beab7a5d97bc0,26,54),(0xed962b780e4e093344ca6c,27,38),(0xb316482e49d51bbb46f833c,28,29),(0xae5e4c84c469a9edfd227d0,28,34),(0x2c17de445b6c542c16d1eca4,29,35),(0x93e5a2b61a89f10012f5a8a,29,40),(0x26fff3ef9e7e105a3cf99ea8,30,40),(0x729b2623793f1a4984296768,31,34),(0xa684989548b8f90dbe10ac50,31,36),(0x1ff3d7dd26546796c0a24ade,31,45),(0x64e610a43907568d02ee97bc,32,34),(0x19d2125ae5aa56307bb0b964,32,36),(0xe15ea9194264fa60bd7d146,32,40),(0x11cb6cdc9a3b861c7728666,32,42),(0x3cc40adc7af4c04dc52dced8,32,45),(0x5348d0f79d338ab22b8a841c,33,36),(0x22ea6a745134534ede79aca6,33,45),(0xca1d0bee03cd290b1573c98,34,41),(0x14a0c2cf650809ebbd48dd4,34,42),(0xe235f2aaf9f59bcde0771164,34,51),(0x110b92dee66b1af3a45fca3e,35,42),(0x2d2c95ba320064bbc8d68ec6,35,46),(0x1cc903529b9f1fcf6209472cc,36,40),(0x1ed94553fad903b02a3320,38,45),(0x16bb728f98df6412eee98a7,38,47),(0xc4ec5df2d23c9f41492515,39,43),(0x5aada9b0a54a7290b96ac8e,39,53),(0xa26e21e462d33e2fdfa9561,40,41),(0x353777c89ed37ec53f396af,41,47),(0x41bedda0a6a872f569e6ba,41,53),(0xa34d5aa6e33f5bbf612ebb,42,43),(0xf27afdf210846085ea5938,42,50),(0x973b291f54d13def170ae67,43,51),(0x697a26ed258dc8a7adb035b,43,54),(0x46dedcf5f9211de8996b6d97,46,48),(0x1f9c971305b68d32fb3f7428,48,53),(0x5f41f12dfba1c598c5d3a569,49,49),(0x88da3afbf9f49228f30ce563,50,53),(0x847d62ac3382627b3609733,51,53),(0x97e5dab3ef49fee1ea79c20d,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1084 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1084

namespace W113Vega13.C04.N1086
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1086
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1086.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x11fdaf26,0x100100111200,[.raw 2 0x37df57f 21 0x137020536053105300a2f0220021f0219040e0f11]⟩,⟨2,0xd93aa2a,0x100100121100,[.raw 2 0x37df75f 10 0x137020130020a020706]⟩,⟨2,0x1be499d,0x100100211100,[.raw 2 0x37dfd5f 21 0x137020a33052f052d05250a23021f021d06190f11]⟩,⟨2,0x23ee711,0x2110110101100,[.raw 2 0x35d775f 8 0x131020b04013002]⟩,⟨2,0xf54b22,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12f020b04013602]⟩,⟨2,0xa6d3f81,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12f0224020b06013602]⟩,⟨2,0x282ca7d,0x110111001120,[.raw 2 0x35d5f5f 15 0x192d012b0126322419090130022204]⟩,⟨2,0x440c416,0x1001001010021,[.raw 2 0x1f7ddfd 29 0x1300214371431192d012b3c22021f0c1e0a1d02180a10020f28075019]⟩,⟨2,0x5e626cc,0x2101111000,[.raw 2 0x3fdd57f 8 0x13602012f020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1086.length) := [(0x31daa,0,0),(0x6383c,0,1),(0x63d6a,0,2),(0x63ea8,0,3),(0x6398c,0,4),(0x63d2f,0,5),(0x63ee9,0,6),(0xa34da4b3,0,7),(0x63eb9,0,8),(0x63ee2,0,9),(0x63ebb,0,10),(0x63b11,0,11),(0x63daa,0,12),(0x9c4c14ae,0,36),(0x31cdc,1,1),(0x63f9c,1,2),(0x64684,1,3),(0x6397e,1,4),(0x63ba9,1,5),(0x63f49,1,6),(0x63cb3,1,7),(0x63e3f,1,8),(0x63dee,1,9),(0x63bb3,1,10),(0x63511,1,11),(0x63c70,1,12),(0x31f12,2,2),(0x63d56,2,3),(0x63f60,2,4),(0x63b9e,2,5),(0x639e2,2,6),(0x63ca7,2,7),(0x639a4,2,8),(0x63975,2,9),(0x63ab7,2,10),(0x63ceb,2,11),(0x63b6a,2,12),(0x6a281482,2,36),(0x31de2,3,3),(0x63f20,3,4),(0x63bec,3,5),(0x635fc,3,6),(0x63ef9,3,7),(0x639cb,3,8),(0x639aa,3,9),(0x637d7,3,10),(0x63d75,3,11),(0x63d6e,3,12),(0x31b84,4,4),(0x63f1d,4,5),(0x64097,4,6),(0x63c43,4,7),(0x63e35,4,8),(0x63e22,4,9),(0x63f6f,4,10),(0x6373f,4,11),(0x63aec,4,12),(0x1f5a980c,4,45),(0xd511978,4,50),(0x31c60,5,5),(0x63cc3,5,6),(0x63e8d,5,7),(0x63e53,5,8),(0x63e68,5,9),(0x63a4d,5,10),(0x64007,5,11),(0x6400c,5,12),(0x31e2b,6,6),(0x63b32,6,7),(0x63abd,6,8),(0x63aee,6,9),(0x63c1b,6,10),(0x64199,6,11),(0x63b0c,6,12),(0x1d4490b4,6,36),(0x32115,7,7),(0x63bf0,7,8),(0x63c1c,7,9),(0x63bac,7,10),(0x63b26,7,11),(0x63e35,7,12),(0x46fda51,7,35),(0xfc3e7d,7,43),(0x80216f79,7,45),(0x14c088b3,7,49),(0xa7d9c921,7,50),(0x4664086d,7,51),(0x31dda,8,8),(0x63bde,8,9),(0x63d28,8,10),(0x63ee7,8,11),(0x63c88,8,12),(0x31e06,9,9),(0x63d65,9,10),(0x63f2c,9,11),(0x63cb5,9,12),(0x31e68,10,10),(0x6428a,10,11),(0x63e5f,10,12),(0x31ccc,11,11),(0x63aeb,11,12),(0x376bcdb,11,43),(0x119ac8591,11,47),(0x31e46,12,12),(0x144d9cbd,12,36),(0x510f2aaf,13,36),(0x23a86fa3,13,45),(0x76365d6,13,50),(0x3f1dc4,14,43),(0x1637ebcd,14,55),(0x3400c24,15,36),(0x2b68a19,17,55),(0x15d74791,21,36),(0x4d3d25,23,43),(0x6f482d3,23,51),(0x911f775,25,47),(0x16c92a2a,26,36),(0x18b8544a,27,51),(0x52ec5e2,27,55),(0x1aeeac52,29,45),(0x10580182,29,50),(0x21c5ba88,29,55),(0x5178da9b,31,34),(0x255ff6a7,31,36),(0x167b19c,31,39),(0x94f7cb,31,42),(0x69a1d08,31,45),(0x14a53977,32,34),(0x264885a6,32,45),(0x253e6021,32,50),(0x1cbe9831,32,55),(0x328a33fd,33,36),(0x1093dc15b,34,44),(0xadcf49db,34,47),(0xe91d92a4,34,48),(0x99fb2b0a,34,49),(0x18233c7e,34,51),(0x5765c7ac,34,54),(0x378a7a71,35,36),(0x338ba20,35,43),(0x45e71e39,35,45),(0x650a02c5,35,47),(0x7b10ac47,35,50),(0x2d5ea43,36,38),(0x5bab2936,36,44),(0x6ecf4d,37,43),(0x9cce178,37,54),(0x34aab0d,38,55),(0x3b5fa96,39,47),(0x1a1a737,39,54),(0x225e3,42,43),(0x231a6e1,42,47),(0x11e3dc8,42,48),(0xdcdd96,43,49),(0x23d6b09,43,55),(0x588195a5,45,47),(0x63ecdc3,45,48),(0x4e9ab0bb,45,53),(0x22eaaa1c,45,55),(0x56940d2,48,50),(0x1ceb85d3,50,53),(0x13ab42e4,50,54),(0x48f9ef69,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x17eb449,![0,3,-3,-4,3,-1,1,-3,0,0,-1,2,-2]),(0x2a6a0,![30,34,-17,-37,32,4,-40,0,-23,-23,-6,40,3]),(0xc4087,![0,5,1,20,0,22,-14,40,-10,-10,-7,-21,0]),(0x19d681,![10,8,17,27,-1,-35,-19,-1,-7,-7,-17,13,40]),(0x1bc3d,![31,-8,-20,-30,21,15,-40,13,-9,-9,19,38,9]),(0x114f02,![1,5,-1,-14,22,-40,2,-9,11,11,-20,30,16]),(0x65f7c,![9,40,30,34,-17,-17,-40,4,-11,-11,-17,-12,22]),(0x15fc71,![26,9,-20,-24,26,21,-40,28,-13,-13,4,20,-4]),(0x12897a,![2,3,40,-29,-9,-7,11,0,-19,-19,7,12,-16])]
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
theorem conclusion : AffineWireTree.Solves t1086 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1086

namespace W113Vega13.C04.N1087
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1087
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1087.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x7d6bd,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020b04]⟩,⟨2,39081,0x2111011000011,[.raw 2 0x3575ff5 8 0x137020b04012c02]⟩,⟨2,77227,0x1001001010021,[.raw 2 0x1f7ddfd 15 0x13002192d012b012632243222190b]⟩,⟨2,52094,0x2110110101100,[.raw 2 0x35d775f 8 0x131020b04013002]⟩,⟨2,43462,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12f0224020b06013602]⟩,⟨2,806,0x2010110101100,[.raw 2 0x3dd775f 8 0x131020130020b04]⟩,⟨2,57954,0x110111001120,[.raw 2 0x35d5f5f 15 0x192d012b0126322419090130022204]⟩,⟨2,69513,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12f020b04013602]⟩,⟨2,31679,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013402]⟩,⟨2,68970,0x2101111000,[.raw 2 0x3fdd57f 8 0x13602012f020b04]⟩,⟨2,45490,0x102101111000,[.raw 2 0x37dd57f 6 0x13402012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1087.length) := [(3059,0,0),(5703,0,1),(6687,0,2),(5728,0,3),(4948,0,4),(4852,0,5),(4934,0,6),(5271,0,7),(4199,0,8),(5655,0,9),(4680,0,10),(5733,0,11),(7171,0,12),(2839,1,1),(4764,1,2),(6551,1,3),(6949,1,4),(5077,1,5),(4351,1,6),(5336,1,7),(4372,1,8),(4018,1,9),(5047,1,10),(6096,1,11),(5576,1,12),(2293,2,2),(5755,2,3),(6323,2,4),(4585,2,5),(4853,2,6),(4757,2,7),(5552,2,8),(4838,2,9),(5935,2,10),(4870,2,11),(5252,2,12),(0x1a8f8,2,45),(2803,3,3),(5248,3,4),(4958,3,5),(4686,3,6),(5074,3,7),(5047,3,8),(4321,3,9),(5188,3,10),(5903,3,11),(6239,3,12),(2890,4,4),(5349,4,5),(5333,4,6),(5324,4,7),(4416,4,8),(4782,4,9),(3900,4,10),(5903,4,11),(5329,4,12),(0x2fa23a,4,34),(0x5b6e3b,4,36),(0x90fb3,4,50),(2498,5,5),(6910,5,6),(4491,5,7),(6376,5,8),(5851,5,9),(5283,5,10),(5361,5,11),(4797,5,12),(2982,6,6),(6546,6,7),(6208,6,8),(6173,6,9),(5515,6,10),(5214,6,11),(3683,6,12),(2275,7,7),(5545,7,8),(6141,7,9),(5195,7,10),(4880,7,11),(6295,7,12),(16877,7,24),(0x6f190,7,31),(0x447837,7,34),(0x314ce,7,47),(0x2d3b0a,7,50),(0x243739,7,51),(0x3f41d1,7,55),(3527,8,8),(5794,8,9),(6121,8,10),(5807,8,11),(3062,8,12),(3692,9,9),(5951,9,10),(3792,9,11),(5584,9,12),(3279,10,10),(5043,10,11),(5333,10,12),(3445,11,11),(5242,11,12),(0x42b999,11,35),(0x100f5e,11,51),(0x58098,11,53),(0x1e628,11,54),(5116,12,12),(0x4df9d,13,34),(0x49da3,13,45),(0x39c76,13,55),(0x377b7,14,45),(0x26c1a,17,45),(3445,23,43),(0x67c7e,24,36),(7101,24,43),(0x1a0a7,24,45),(70193,24,49),(0x19d3e,25,45),(0x6890f,26,45),(0x7de66,27,35),(0x338be,27,45),(31073,27,49),(39616,27,51),(0x22cad,29,45),(0x74089,32,34),(0x141948,32,36),(4914,32,42),(0xf327f,32,45),(0x47ab6,32,50),(0x174381,34,35),(0x102901,34,45),(0x13d95a,34,46),(94842,34,47),(0xc4b70,34,49),(0x1ded75,34,53),(41422,34,55),(0xcb460,35,36),(16625,35,43),(0x191294,35,47),(0x17619d,35,50),(0x366c29,35,55),(0x253bfd,36,47),(0x2d34f6,36,53),(0x3ea29d,36,54),(63314,37,53),(743,39,43),(32745,39,53),(3768,42,43),(36422,42,44),(12488,42,49),(29398,42,51),(34862,42,53),(2182,43,45),(20559,43,49),(22793,43,50),(545,43,51),(811,43,54),(0x926fa,44,50),(0x5eb49,45,53),(0xd897e,47,50),(0x3dae5,48,48),(14519,48,55),(0xf7683,50,53),(0x23e9b1,50,54),(71399,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(955,![8,30,-18,16,22,-10,-19,0,-25,-31,-12,16,40]),(1416,![10,-8,-24,-13,38,13,27,13,-13,17,-40,-3,-11]),(654,![7,-9,-1,-10,-11,0,-9,21,-22,32,11,-36,40]),(719,![25,13,-40,-13,20,4,-12,11,7,-19,10,-16,7]),(520,![35,-5,16,14,1,-13,-16,-4,-21,-1,-10,9,40]),(0x2d18b,![0,1,1,4,-2,-1,-1,1,4,-2,0,-2,-1]),(271,![1,-15,10,1,-7,33,-24,40,-11,8,8,-1,-4])]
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
theorem conclusion : AffineWireTree.Solves t1087 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1087

namespace W113Vega13.C04.N1091
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1091
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1091.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xb06a126f3011bb3456b43a6,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13802013402]⟩,⟨2,0x2850761e3fdd8cf1c7b908d2,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13802012802]⟩,⟨2,0xa5e34967c5955090dfcc41a,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13802012b192801261907]⟩,⟨2,0x62de1738430fbe8cce2c4dd4,0x2000100111100,[.raw 2 0x3fdf55f 21 0x12c020f380a350a2d0525021d02190412020e1e11]⟩,⟨2,0x1c6b2f5d13dd18ff895d17d0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013402]⟩,⟨2,0x57ad3e71c1bc2768f7b8a0a,0x110211000111,[.raw 2 0x35f5fd5 17 0x5380a240220021f041b02190f0d013202]⟩,⟨2,0x9e7dfbb3f84747745e063e4,0x2110011000111,[.raw 2 0x35f5fd5 8 0x138020604013202]⟩,⟨2,0x152826a1917a5166620ea5c6,0x1110010200110,[.raw 2 0x15f7fd7 21 0x19381935012b0126322432233222320b3211012802]⟩,⟨2,0x273cd06f3ee7fa9ded107d04,0x1001200111000,[.raw 2 0x1f7f57f 17 0x1320205380a240220021f041b02190f0d]⟩,⟨2,0x1f6e3bbe40d9faa797e63ba2,0x1001001010021,[.raw 2 0x1f7ddfd 27 0x1300214351434052d012b6422121f041e021d021802100a0f3c17]⟩,⟨2,0x337e5aa61a38f137d00f7f4a,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020131020b04]⟩,⟨2,0x193de0ab1e965c556e2105a4,0x1001000110120,[.raw 2 0x1f7f5df 15 0x1930012b012632221909012d022404]⟩,⟨2,0x39d5c195712f5d9dfd9e098,0x2001011010011,[.raw 2 0x3f75df5 12 0x13701350130060133020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1091.length) := [(0xab141511f654bfd1fe8b3c94,13,35),(0xea2bbfcd3358995994ad3250,14,35),(0x269a30601205f64436479bac,14,45),(0x4da17d9eabda77a85bd01864,15,34),(0x2fe5586f45d80ce2588aacc2,15,40),(0x3a7df07d3df54d1e9da62d6a,15,47),(0x168f18c940409f9c864f3902,15,56),(0xfa4e3be0624c3a6d1d04eb0,18,18),(0xc2d83c4c6f7512851a105954,18,35),(0xa4626074eba1c956eb40342,18,43),(0x5c3c88b87dec84b61cda197a,18,45),(0x113272fa0e7e783106079b782,18,50),(0x8d4303114a7a298b526f8dc,18,52),(0x6a1c004486b93ea1b702a664,18,56),(0x323e7842c99960d74083bb3c,19,35),(0x57bd30b71c25a17e1f230230,20,34),(0xf98c37039b89f5854b318074,22,34),(0x5a02ad064bfeee290711f700,22,36),(0x5cd2085b2edaeee18dfa934a,22,45),(0x2ccae39ad15707a785494242,22,53),(0x38d05aa87e1639a7bb51ab0c,22,55),(0xcfa1efff5393553bfeb4262,22,56),(0x86fff5edac0966b993d3c9c,23,24),(0xd913c35fdba2798104d21bc,23,31),(0x5018f8194d9101ce50f9aa,23,43),(0x796c11b7e5f289d21b9de8d4,23,44),(0x155a8fdbc16fd53ed2b5ce56,23,46),(0x29ff51c7cc6db8d6eb5e0478,23,54),(0x23387480fe4102c6de6e45e6,23,55),(0xe5163ed2d4a2be766424b30,24,36),(0x344b689d1868134d1c50280,24,43),(0x86f02adaf3023f51aa26f72a,24,50),(0x2b5826ba6653a44fa951ff3e,24,51),(0x198a814512ea84f4ccea5224,24,53),(0xa93071e6901f4fad02bc8488,25,40),(0x2f0c786325b28e693672c0a0,25,46),(0x7729968247cbadadac7c0892,25,53),(0x2432e6f367d808da94f6ba88,25,54),(0x6c82b6674e31469980fb4a4,26,36),(0x36ac7aff1c0f06fa49122d48,26,53),(0xa92113e262f4817016436abe,26,56),(0x8f35993dffbe3c3cf75d294,27,32),(0x7d7a1c27a6979634b8138e0c,27,34),(0x239251ef8c921dacdf15fe4,28,34),(0x456e007d21ea73a12145dd0,29,32),(0x2a77a7964a4992c56bfe4c64,29,35),(0x14dc6a2debf8677b098af81e,30,40),(0x9b794972de00abd2ced3e58,30,47),(0x3086bebb6430ba862c0e25e4,31,31),(0x630264934a68397a6c104c0a,31,40),(0xe3d12fe8587f1f7d3e41f1d8,32,34),(0x352cb9ed8147e917f5875636,32,45),(0x4ed1f4a1f780049487ac3f2e,32,53),(0x27a5a119920a9186a74d40c,33,35),(0x285d433eb3e563b89692fe52,33,53),(0x8ed94aa9911687caa07b7e0,34,38),(0x75fddb6ae71a6a04e56ddde,35,39),(0x9cc71403e625c0f29795c68,35,43),(0xc912f8df5fa656835aa6dbc,36,43),(0x5011d16f643f1f3ae1d15b1,38,45),(0x16541694892c9c1fa4f7622,39,43),(0x17934316075211dc0cb613c,39,45),(0x18496a42a90313f73cad22b,39,51),(0xa4391a1f39af0549f3e0c03,40,41),(0xc6e6aebdd073e8fb7aa7a59,41,55),(0x37a9fbdb0b37b9bf5f1223,42,43),(0x5bdf3e48150d04436dab2f,42,50),(0x29cd933cb3d435e579bc6d1,42,54),(0x2e8d5cfd9edbd62bafb273,43,43),(0xdb2ae71756d43f4ccb941ba,43,51),(0x7bc541ef7cc78061c7b939c,43,55),(0xf17986c2a78b291c98671db,43,56),(0x393ff2c0335b3b03ae2f8940,45,46),(0xce564c1fa7337ba1ba11105,46,46),(0xbf45e25d3398ed6bc434dc1,47,49),(0x19a3e00dc43b709be9d99cd63,47,53),(0x624757536e2351463264cdd2,49,49),(0xff09448636f311b134589347,51,55),(0x66e326327d651a293eeca129,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1091 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1091

namespace W113Vega13.C04.N1092
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1092
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1092.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x86e10,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c020135020b020006]⟩,⟨2,2717,0x2111011000011,[.raw 2 0x3575ff5 10 0x135020b020006012c02]⟩,⟨2,19497,0x2110110101100,[.raw 2 0x35d775f 8 0x131020b04013002]⟩,⟨2,75626,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013402]⟩,⟨2,69610,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12f020b04013802]⟩,⟨2,87049,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12f0224020b06013802]⟩,⟨2,21291,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020131020b04]⟩,⟨2,29222,0x1001001010021,[.raw 2 0x1f7ddfd 27 0x1300214351434052d012b6422121f041e021d021802100a0f3c17]⟩,⟨2,72207,0x2101111000,[.raw 2 0x3fdd57f 8 0x13802012f020b04]⟩,⟨2,56617,0x110111001120,[.raw 2 0x35d5f5f 33 0x293350293340b2b01260a2101e61f0a1e0a180a10640f0a0d04d8170130022204]⟩,⟨2,13701,0x102101111000,[.raw 2 0x37dd57f 6 0x13402012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1092.length) := [(4660,0,0),(9164,0,1),(9105,0,2),(9772,0,3),(9970,0,4),(9320,0,5),(10316,0,6),(9593,0,7),(10054,0,8),(9919,0,9),(9084,0,10),(0x2bf766,0,11),(9246,0,12),(8767,0,15),(12007,0,32),(0x766230,0,35),(0x2790f,0,54),(4476,1,1),(10259,1,2),(9368,1,3),(9378,1,4),(9462,1,5),(9511,1,6),(9818,1,7),(9646,1,8),(10287,1,9),(9574,1,10),(9580,1,11),(9301,1,12),(4863,2,2),(9389,2,3),(9403,2,4),(10571,2,5),(7954,2,6),(10099,2,7),(8618,2,8),(9623,2,9),(10149,2,10),(9433,2,11),(9484,2,12),(4286,3,3),(9646,3,4),(9445,3,5),(10457,3,6),(9634,3,7),(10058,3,8),(9502,3,9),(9586,3,10),(9372,3,11),(8745,3,12),(4683,4,4),(9053,4,5),(10351,4,6),(8826,4,7),(10546,4,8),(9442,4,9),(9418,4,10),(9398,4,11),(9147,4,12),(0x3b0e74,4,34),(0x57770d,4,36),(0x35f8a1,4,45),(4655,5,5),(9173,5,6),(10244,5,7),(9000,5,8),(9530,5,9),(9914,5,10),(9732,5,11),(10078,5,12),(5152,6,6),(8563,6,7),(10701,6,8),(9562,6,9),(8783,6,10),(9063,6,11),(9714,6,12),(4246,7,7),(8973,7,8),(9688,7,9),(10082,7,10),(10474,7,11),(9517,7,12),(0x24516b,7,47),(4749,8,8),(9117,8,9),(8366,8,10),(9910,8,11),(10397,8,12),(3999,9,9),(9853,9,10),(9705,9,11),(10073,9,12),(4874,10,10),(10164,10,11),(10065,10,12),(4340,11,11),(9115,11,12),(0x7dce5e,11,35),(0x1c2a7,11,43),(0x954a4,11,51),(0xa11bc,11,54),(3973,12,12),(67477,13,45),(16064,14,43),(0x68ad6,14,45),(0x26a7a,15,45),(33520,18,43),(76202,18,45),(0x78a10,18,55),(0x47035,23,55),(9553,24,43),(0x4c34b,24,51),(20789,27,35),(96921,27,51),(0x2bb68,28,45),(0x4f7e5,29,36),(0x1d066,30,45),(21130,31,43),(0x9231f,31,51),(0x11d9ce,32,36),(0x2160e,32,45),(0x3e593,32,50),(0x121bac,33,34),(0x19561,33,45),(75855,33,53),(0x1ec205,34,44),(0x3b389,34,47),(0x128218,34,55),(34658,35,42),(0x905d7,35,45),(0x1cf343,35,47),(0x193a53,35,50),(0x47ee6b,35,53),(98065,36,43),(0x15cbf0,36,47),(0x1ca7f8,36,54),(0x2adb30,36,55),(0x1d0c01,36,56),(265,42,43),(38275,42,44),(33744,42,51),(3051,42,55),(1022,43,43),(17745,43,47),(35528,43,49),(27887,43,55),(0xcd6e0,44,50),(0x10aa66,44,53),(11248,45,45),(0x124abd,45,55),(65535,46,50),(0xfbfbc,46,53),(0xee6ee,47,53),(0x188e8,48,50),(0x73cea,49,55),(0xb870d,50,55),(0x1438af,50,56),(0x5ba83,51,55),(0xe33a1,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(248,![2,22,-3,27,11,-6,-4,-2,-30,-30,-16,14,40]),(26238,![1,-4,0,-2,2,-2,0,-1,-1,1,2,4,2]),(614,![16,-7,-35,12,24,-18,40,-21,32,-4,-27,-9,-1]),(669,![1,22,-33,-6,11,13,-10,29,13,-21,13,-40,-16]),(2938,![33,2,-11,-3,12,-9,-10,4,-11,-13,2,5,40]),(680,![2,-2,18,40,-29,-20,-33,2,29,15,17,-26,17]),(28420,![1,1,-1,1,-1,2,-2,-4,1,-1,1,1,-1]),(17,![13,15,-14,6,-9,19,-16,-40,5,-7,8,11,-10]),(493,![9,7,28,-19,-24,-11,14,2,8,-40,20,3,-6]),(1631,![0,13,26,-18,-14,28,-36,18,-40,15,8,-1,-1])]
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
theorem conclusion : AffineWireTree.Solves t1092 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1092

namespace W113Vega13.C04.N1093
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1093
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1093.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x92ef4,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c020135020b020006]⟩,⟨2,20700,0x2111011000011,[.raw 2 0x3575ff5 10 0x135020b020006012c02]⟩,⟨2,8094,0x2111001000011,[.raw 2 0x357dff5 12 0x137020b0200060136022404]⟩,⟨2,9602,0x2000110111100,[.raw 2 0x3fd755f 12 0x1360224040137020b020006]⟩,⟨2,0x232c5,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013402]⟩,⟨2,0x2f16c,0x110101001120,[.raw 2 0x35ddf5f 29 0x19637019632062b01270a213c20781f02ac0b02c51101300222020706]⟩,⟨2,12738,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404013402]⟩,⟨2,10077,0x102101111000,[.raw 2 0x37dd57f 6 0x13402012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1093.length) := [(0xb4b6b,0,0),(7802,0,1),(7263,0,2),(7812,0,3),(8237,0,4),(7628,0,5),(7654,0,6),(7861,0,7),(7651,0,8),(7447,0,9),(7504,0,10),(7880,0,11),(7986,0,12),(0x451e2f,0,34),(0xe764a5,0,35),(0x2e5f81,0,36),(0xd7802,0,45),(0x6bc80,0,50),(0xb221f,0,51),(0x18b561,0,53),(0x137e2d,0,55),(4251,1,1),(7720,1,2),(6827,1,3),(7252,1,4),(7533,1,5),(7439,1,6),(7824,1,7),(7116,1,8),(7446,1,9),(8295,1,10),(7195,1,11),(8417,1,12),(4479,2,2),(7402,2,3),(6526,2,4),(7970,2,5),(7863,2,6),(7332,2,7),(7927,2,8),(8274,2,9),(7985,2,10),(7435,2,11),(6881,2,12),(4475,3,3),(8274,3,4),(7907,3,5),(7932,3,6),(7666,3,7),(8444,3,8),(7829,3,9),(6855,3,10),(8997,3,11),(7729,3,12),(4396,4,4),(7743,4,5),(7777,4,6),(8107,4,7),(8003,4,8),(7342,4,9),(7170,4,10),(8597,4,11),(8511,4,12),(0x3cc395,4,34),(0x31bfab,4,36),(0x1194ee,4,45),(0x76513,4,55),(3866,5,5),(7754,5,6),(7639,5,7),(7894,5,8),(7847,5,9),(7577,5,10),(7791,5,11),(7356,5,12),(3887,6,6),(7680,6,7),(7973,6,8),(7872,6,9),(7575,6,10),(7801,6,11),(7392,6,12),(3928,7,7),(7632,7,8),(7499,7,9),(7638,7,10),(7768,7,11),(7924,7,12),(0x4de27,7,13),(0x4729b4,7,35),(0x73729,7,36),(0x447e1,7,47),(4196,8,8),(7920,8,9),(7064,8,10),(8413,8,11),(7129,8,12),(4055,9,9),(7752,9,10),(7563,9,11),(6980,9,12),(4258,10,10),(6454,10,11),(7499,10,12),(4610,11,11),(7898,11,12),(0x1be7df,11,31),(0xf40699,11,35),(0x44c19,11,40),(32278,11,43),(99962,11,50),(0x570bc,11,51),(0x1e3f9,11,52),(4359,12,12),(0x2b82f,13,45),(10993,15,23),(0x36d93,15,53),(32753,15,55),(992,18,32),(53372,23,32),(10488,23,33),(0x93a3f,24,31),(0x829a7,24,34),(0x5f64e,24,50),(0x5524f,27,35),(36396,27,51),(0x1329dc,29,36),(0x7c35a,29,45),(0x3936b,31,31),(0x61a0d,31,34),(28146,31,50),(0xf0655,31,51),(0x1a4218,32,34),(0x1d211c,32,36),(0x6f36c,32,45),(0x6a031,32,50),(0x539d2,32,55),(78437,33,34),(0x550cf,33,45),(0x1ada07,34,34),(0xc53d7,34,40),(49657,34,43),(0x2398f2,34,44),(0x12bd8d,34,47),(0x1d8c5d,34,54),(0x11df32,35,45),(0x5f4b83,35,53),(0x2468d8,36,40),(98596,36,43),(0x16afa2,36,54),(2006,42,43),(39287,42,44),(15122,42,54),(27381,43,45),(6148,43,50),(32669,43,51),(27728,43,55),(0x8929a,44,50),(0x35aed,45,45),(0x7ff6e,45,47),(0x43ce0,45,48),(0x2f739,45,54),(52431,47,47),(0x27610,47,49),(0xee103,50,52),(0x8bea9,50,54),(0xeaffd,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(136,![5,8,-35,-3,40,-21,-21,11,-15,-23,30,-6,17]),(176,![7,-23,-21,-38,9,20,20,16,22,9,21,-34,-40]),(45246,![2,-3,2,0,-2,-1,-1,0,0,1,4,0,2]),(1052,![16,20,-39,-11,29,-11,-11,15,-18,-26,3,0,40]),(690,![6,-8,33,16,-18,-24,-24,-2,-5,6,9,18,40]),(1154,![7,-20,-10,29,23,6,6,4,24,-2,-31,40,2])]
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
theorem conclusion : AffineWireTree.Solves t1093 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1093

namespace W113Vega13.C04.N1094
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1094
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1094.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2ea1aace77e7cb6b175a33ee,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c020135020b020006]⟩,⟨2,0x181a4b6e9e6a672984bd0042,0x2111011000011,[.raw 2 0x3575ff5 10 0x135020b020006012c02]⟩,⟨2,0x43796383aa10d9dd03fc76,0x2011011000011,[.raw 2 0x3d75ff5 10 0x135020004012c020b04]⟩,⟨2,0x5aa57dad41261428de72544,0x2100100111100,[.raw 2 0x37df55f 10 0x12c020b040135020004]⟩,⟨2,0xe1ce91a24a8e201044680b0,0x111201000011,[.raw 2 0x357dff5 10 0x136020904012c020704]⟩,⟨2,0x89add0f2633e87a44a5c86,0x110211000111,[.raw 2 0x35f5fd5 27 0x1936012b32240a20021f0c1b0219020f0a0e5a0732005017013202]⟩,⟨2,0x1a0077bece55513b1e182b20,0x110201000110,[.raw 2 0x35fdfd7 15 0x1936012b0126190701320207020006]⟩,⟨2,0x946be81cbfacb56a7e0d768,0x110201000011,[.raw 2 0x35fdff5 24 0x13602012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x3c9efdebf7a7fde060f219a,0x1001210111001,[.raw 2 0x1f7757d 15 0x13202070200061936012b01261907]⟩,⟨2,0x882cdffd18d5d49b5ba117a,0x1001010111120,[.raw 2 0x1f7755f 24 0x7d357d341932062b01260a1e781a320f0a0d02ac13013602]⟩,⟨2,0x9b9f86c9bf5683a33946e4a,0x1001200111000,[.raw 2 0x1f7f57f 27 0x132021936012b32240a20021f0c1b0219020f0a0e5a0732005017]⟩,⟨2,0x1d471380ed9ece28ac43864,0x1001210111000,[.raw 2 0x1f7757f 29 0x13202070402ac3601962c062b012a0a213c203c1b3c0e02ac0003db13]⟩,⟨2,0x118ba3eaf36a56cc298555b8,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020131020b04]⟩,⟨2,0x28128ce2e2f9207bccedf50,0x1001010110120,[.raw 2 0x1f775df 27 0xd2b0129072602ac220a1a3c193c183c0d02c5110136012d012c06]⟩,⟨2,0x617c3a4cda7467203b29132,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013402]⟩,⟨2,0xdd4fa2c58a2412e7c72f98,0x2110100101100,[.raw 2 0x35df75f 10 0x133020b040130020704]⟩,⟨2,0xc7227bccea80f34b41acd3c,0x1001010110021,[.raw 2 0x1f775fd 19 0x13002220207061936192d192c012b0126190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1094.length) := [(0x23c7f0ad6bce1fd7def62978,0,15),(0x16b8b96d1abb6c8f1a6788c4,0,22),(0x8719e01d702fb0cebe7bc6,0,41),(0x5a9dad13870e88a0fc3a650,0,42),(0x7837d0df75e535905228fd38,11,18),(0xb0cc92a4b00e5a4bd0b0b14,13,13),(0x3e314e10dbe6ac14b1beac0,13,14),(0xc6cdacdabe5a9db8c4cffb70,13,35),(0x2e818029dc4ee999605add8c,13,45),(0x2959836827b41183c682f456,13,46),(0x1892afe3cb96b8d6768705a4,13,51),(0xa5753fb71afeae9c9787394,14,22),(0x2dcf88468110526604afddda,14,45),(0x194832916b6d4b0659ac3368,15,15),(0x22ff6f80147fa9fc2f6f358,15,47),(0x96ea994e9a772e1d4e495f6,15,51),(0x16ccc684a5260e0b5b39918,16,32),(0x2a7fcaaa5822dac3a348432,18,43),(0x5e479ba03cb375c18078e7c,18,45),(0x1cb6fc04c3e608882ab89078,18,46),(0xf707fc92fce6071103084c0,21,45),(0x2b6c0ba747d0f72d86f72c3c,22,35),(0x6a73145a62d8511b100d80,23,24),(0x10eff6639565712ef5de0ce8,23,28),(0x3760863f491dc1537c02ae4,23,29),(0x125123ca453a3b9b56ff5c5a,23,50),(0x188e0e03c1222c6a311ddc98,24,24),(0x2edd694919f88c7090f090f2,24,40),(0xa613d591656207d53e6c58,24,42),(0x678d4e0a5e4a1181fd6370,24,43),(0x1593254b7cc78e0280c4345c,24,51),(0x1fd50ec89e17832163054ec8,25,28),(0xcd59a4f75718f451741a70,25,38),(0x2783e091613f505dc6aeec6e,25,53),(0x2b93e629dc36f6b5db895930,26,35),(0x1e54a7375f66a99a2220ead6,26,51),(0x25db299732f1bf4bd045ecc,27,35),(0x2129a7dbeec446c9fb2930a,27,51),(0x425ce7b2abdf586d65d4e00,27,54),(0x3785dd2e7edbebb82959920,28,34),(0xd2428e0c5eb531ea99eed8,28,42),(0x36aaac4d853f43832e270e9a,29,54),(0x1bbd2dedaa563ed49ad68ccc,30,45),(0x4658a1c505e877dcb0aa0e8,31,31),(0x1b686198ee78ee9e2cbe8d9c,31,45),(0x368a8a6600d2e01f450cfbce,31,51),(0x186fa697ca162f5cf23ffa,32,42),(0x26762a757269ce8e372a3864,32,45),(0x3b05706fefa65314bdc648b0,32,50),(0x44df7ea10495165bbb019ec8,33,34),(0x64802e41f91f1f4b01d057b8,33,35),(0x272ea78c641176e09768aedc,33,45),(0x61cdf30159a045647ae8c7bc,33,54),(0xfe0c674228b55edf5d93fc,34,38),(0x278006a7e4fcbd0277a898,34,42),(0x1516dbf509a9ff5dbd7ccc,35,38),(0xdf6c0912e8661135f3ec61c,35,39),(0x9555aadf3ea5380044c6a5e,35,41),(0x62d41996a24a7027f122bca,35,42),(0x2c4ac852b0fab34c0658465,38,45),(0x4a5a421beda7e1c1e5d108,38,48),(0x684f0dc356003440615cd32,38,50),(0x1412810bf7b6eca7e312d8e,38,53),(0xe1b5f796734f67b70c00d98,38,54),(0x64e2253ed04eac403f1c5b,39,43),(0x3f50bc0d6548943bbd66a0,39,48),(0x119ed6fcc7369c307dc9ff6,40,41),(0x2f3b4fbd0e9bf5e6a8374f,40,42),(0x1e2ac828ce8804befaa911,42,43),(0x3f56ee8d9d35e6d49575bd,42,47),(0x2eac8c562e576d9ddfd5f4,43,43),(0x1203b3da60c042d666025a5,43,52),(0x2e43e88f275c5e8b519c3e9,43,53),(0x98354435a893d2f93a58649,43,54),(0x2f6fae7e7e1a34756f8e17a0,46,46)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1094 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1094

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve1094 : AffineWireTree.Solves t1094 goal := N1094.conclusion
theorem solve1093 : AffineWireTree.Solves t1093 goal := N1093.conclusion
theorem solve1092 : AffineWireTree.Solves t1092 goal := N1092.conclusion
theorem solve1091 : AffineWireTree.Solves t1091 goal := N1091.conclusion
theorem solve1090 : AffineWireTree.Solves t1090 goal := AffineWireTree.combine t1090 l1090 goal solve1091 solve1092
theorem solve1089 : AffineWireTree.Solves t1089 goal := AffineWireTree.combine t1089 l1089 goal solve1090 solve1093
theorem solve1088 : AffineWireTree.Solves t1088 goal := AffineWireTree.combine t1088 l1088 goal solve1089 solve1094
theorem solve1087 : AffineWireTree.Solves t1087 goal := N1087.conclusion
theorem solve1086 : AffineWireTree.Solves t1086 goal := N1086.conclusion
theorem solve1085 : AffineWireTree.Solves t1085 goal := AffineWireTree.combine t1085 l1085 goal solve1086 solve1087
theorem solve1084 : AffineWireTree.Solves t1084 goal := N1084.conclusion
theorem solve1083 : AffineWireTree.Solves t1083 goal := AffineWireTree.combine t1083 l1083 goal solve1084 solve1085
theorem solve1082 : AffineWireTree.Solves t1082 goal := AffineWireTree.combine t1082 l1082 goal solve1083 solve1088
theorem solve1081 : AffineWireTree.Solves t1081 goal := N1081.conclusion
theorem solve1080 : AffineWireTree.Solves t1080 goal := AffineWireTree.combine t1080 l1080 goal solve1081 solve1082
theorem solve1079 : AffineWireTree.Solves t1079 goal := N1079.conclusion
theorem solve1078 : AffineWireTree.Solves t1078 goal := N1078.conclusion
theorem solve1077 : AffineWireTree.Solves t1077 goal := AffineWireTree.combine t1077 l1077 goal solve1078 solve1079
theorem solve1076 : AffineWireTree.Solves t1076 goal := AffineWireTree.combine t1076 l1076 goal solve1077 solve1080
theorem solve1075 : AffineWireTree.Solves t1075 goal := N1075.conclusion
theorem solve1074 : AffineWireTree.Solves t1074 goal := N1074.conclusion
theorem solve1073 : AffineWireTree.Solves t1073 goal := AffineWireTree.combine t1073 l1073 goal solve1074 solve1075
theorem solve1072 : AffineWireTree.Solves t1072 goal := N1072.conclusion
theorem solve1071 : AffineWireTree.Solves t1071 goal := AffineWireTree.combine t1071 l1071 goal solve1072 solve1073
theorem solve1070 : AffineWireTree.Solves t1070 goal := N1070.conclusion
theorem solve1069 : AffineWireTree.Solves t1069 goal := N1069.conclusion
theorem solve1068 : AffineWireTree.Solves t1068 goal := AffineWireTree.combine t1068 l1068 goal solve1069 solve1070
theorem solve1067 : AffineWireTree.Solves t1067 goal := AffineWireTree.combine t1067 l1067 goal solve1068 solve1071
theorem solve1066 : AffineWireTree.Solves t1066 goal := AffineWireTree.combine t1066 l1066 goal solve1067 solve1076
theorem solve1065 : AffineWireTree.Solves t1065 goal := N1065.conclusion
theorem solve1064 : AffineWireTree.Solves t1064 goal := N1064.conclusion
theorem solve1063 : AffineWireTree.Solves t1063 goal := AffineWireTree.combine t1063 l1063 goal solve1064 solve1065
theorem solve1062 : AffineWireTree.Solves t1062 goal := N1062.conclusion
theorem solve1061 : AffineWireTree.Solves t1061 goal := N1061.conclusion
theorem solve1060 : AffineWireTree.Solves t1060 goal := N1060.conclusion
theorem solve1059 : AffineWireTree.Solves t1059 goal := AffineWireTree.combine t1059 l1059 goal solve1060 solve1061
theorem solve1058 : AffineWireTree.Solves t1058 goal := AffineWireTree.combine t1058 l1058 goal solve1059 solve1062
theorem solve1057 : AffineWireTree.Solves t1057 goal := AffineWireTree.combine t1057 l1057 goal solve1058 solve1063
theorem solve1056 : AffineWireTree.Solves t1056 goal := N1056.conclusion
theorem solve1055 : AffineWireTree.Solves t1055 goal := N1055.conclusion
theorem solve1054 : AffineWireTree.Solves t1054 goal := N1054.conclusion
theorem solve1053 : AffineWireTree.Solves t1053 goal := AffineWireTree.combine t1053 l1053 goal solve1054 solve1055
theorem solve1052 : AffineWireTree.Solves t1052 goal := AffineWireTree.combine t1052 l1052 goal solve1053 solve1056
theorem solve1051 : AffineWireTree.Solves t1051 goal := N1051.conclusion
theorem solve1050 : AffineWireTree.Solves t1050 goal := AffineWireTree.combine t1050 l1050 goal solve1051 solve1052
theorem solve1049 : AffineWireTree.Solves t1049 goal := N1049.conclusion
theorem solve1048 : AffineWireTree.Solves t1048 goal := AffineWireTree.combine t1048 l1048 goal solve1049 solve1050
theorem solve1047 : AffineWireTree.Solves t1047 goal := AffineWireTree.combine t1047 l1047 goal solve1048 solve1057
theorem solve1046 : AffineWireTree.Solves t1046 goal := N1046.conclusion
theorem solve1045 : AffineWireTree.Solves t1045 goal := N1045.conclusion
theorem solve1044 : AffineWireTree.Solves t1044 goal := AffineWireTree.combine t1044 l1044 goal solve1045 solve1046
theorem solve1043 : AffineWireTree.Solves t1043 goal := AffineWireTree.combine t1043 l1043 goal solve1044 solve1047
theorem solve1042 : AffineWireTree.Solves t1042 goal := AffineWireTree.combine t1042 l1042 goal solve1043 solve1066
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
    have v1040 : Valid t1040 x := by
      refine push_valid 38 t1039 ⟨l1039, false⟩ x v1039 ?_
      change 0 ≤ evalLinear l1039 x
      rw [e1039]
      exact hpos 4699 (by decide)
    have e1040 : evalLinear l1040 x = signedMass w 5767 := eval_mask w 5767 l1040 (by decide +kernel)
    have v1041 : Valid t1041 x := by
      refine push_valid 38 t1040 ⟨l1040, false⟩ x v1040 ?_
      change 0 ≤ evalLinear l1040 x
      rw [e1040]
      exact hpos 5767 (by decide)
    have e1041 : evalLinear l1041 x = signedMass w 4691 := eval_mask w 4691 l1041 (by decide +kernel)
    have v1042 : Valid t1042 x := by
      refine push_valid 38 t1041 ⟨l1041, false⟩ x v1041 ?_
      change 0 ≤ evalLinear l1041 x
      rw [e1041]
      exact hpos 4691 (by decide)
    exact solve1042 x (fun j => hw.nonneg _) (weights_mass w hw) v1042
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
