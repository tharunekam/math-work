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
def t1095 := AffineClosure.negative t1041 l1041
def l1095 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1096 := AffineClosure.positive t1095 l1095
def l1096 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t1097 := AffineClosure.positive t1096 l1096
def l1097 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t1098 := AffineClosure.positive t1097 l1097
def l1098 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t1099 := AffineClosure.positive t1098 l1098
def l1099 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t1100 := AffineClosure.positive t1099 l1099
def l1100 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1101 := AffineClosure.positive t1100 l1100
def t1102 := AffineClosure.negative t1100 l1100
def l1102 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1103 := AffineClosure.positive t1102 l1102
def l1103 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1104 := AffineClosure.positive t1103 l1103
def t1105 := AffineClosure.negative t1103 l1103
def t1106 := AffineClosure.negative t1102 l1102
def t1107 := AffineClosure.negative t1099 l1099
def l1107 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1108 := AffineClosure.positive t1107 l1107
def t1109 := AffineClosure.negative t1107 l1107
def t1110 := AffineClosure.negative t1098 l1098
def l1110 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1111 := AffineClosure.positive t1110 l1110
def l1111 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1112 := AffineClosure.positive t1111 l1111
def t1113 := AffineClosure.negative t1111 l1111
def l1113 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t1114 := AffineClosure.positive t1113 l1113
def t1115 := AffineClosure.negative t1113 l1113
def t1116 := AffineClosure.negative t1110 l1110
def l1116 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1117 := AffineClosure.positive t1116 l1116
def t1118 := AffineClosure.negative t1116 l1116
def l1118 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t1119 := AffineClosure.positive t1118 l1118
def t1120 := AffineClosure.negative t1118 l1118
def t1121 := AffineClosure.negative t1097 l1097
def l1121 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1122 := AffineClosure.positive t1121 l1121
def t1123 := AffineClosure.negative t1121 l1121
def l1123 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1124 := AffineClosure.positive t1123 l1123
def t1125 := AffineClosure.negative t1123 l1123
def t1126 := AffineClosure.negative t1096 l1096
def l1126 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t1127 := AffineClosure.positive t1126 l1126
def l1127 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1128 := AffineClosure.positive t1127 l1127
def t1129 := AffineClosure.negative t1127 l1127
def l1129 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,-1,-1]
def t1130 := AffineClosure.positive t1129 l1129
def t1131 := AffineClosure.negative t1129 l1129
def l1131 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1132 := AffineClosure.positive t1131 l1131
def l1132 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1133 := AffineClosure.positive t1132 l1132
def t1134 := AffineClosure.negative t1132 l1132
def t1135 := AffineClosure.negative t1131 l1131
def t1136 := AffineClosure.negative t1126 l1126
def l1136 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1137 := AffineClosure.positive t1136 l1136
def l1137 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1138 := AffineClosure.positive t1137 l1137
def t1139 := AffineClosure.negative t1137 l1137
def t1140 := AffineClosure.negative t1136 l1136
def l1140 : Linear 13 := ![1,-1,1,1,-1,-1,1,1,1,-1,1,1,-1]
def t1141 := AffineClosure.positive t1140 l1140
def l1141 : Linear 13 := ![1,1,1,-1,-1,-1,-1,-1,-1,1,1,-1,1]
def t1142 := AffineClosure.positive t1141 l1141
def l1142 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,-1,1,1,-1]
def t1143 := AffineClosure.positive t1142 l1142
def t1144 := AffineClosure.negative t1142 l1142
def t1145 := AffineClosure.negative t1141 l1141
def l1145 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t1146 := AffineClosure.positive t1145 l1145
def l1146 : Linear 13 := ![-1,1,1,1,-1,1,-1,-1,-1,-1,1,-1,1]
def t1147 := AffineClosure.positive t1146 l1146
def l1147 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1148 := AffineClosure.positive t1147 l1147
def t1149 := AffineClosure.negative t1147 l1147
def t1150 := AffineClosure.negative t1146 l1146
def l1150 : Linear 13 := ![1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,-1]
def t1151 := AffineClosure.positive t1150 l1150
def l1151 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1152 := AffineClosure.positive t1151 l1151
def t1153 := AffineClosure.negative t1151 l1151
def t1154 := AffineClosure.negative t1150 l1150
def l1154 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1155 := AffineClosure.positive t1154 l1154
def t1156 := AffineClosure.negative t1154 l1154
def t1157 := AffineClosure.negative t1145 l1145
def l1157 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1158 := AffineClosure.positive t1157 l1157
def l1158 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t1159 := AffineClosure.positive t1158 l1158
def t1160 := AffineClosure.negative t1158 l1158
def l1160 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1161 := AffineClosure.positive t1160 l1160
def t1162 := AffineClosure.negative t1160 l1160
def t1163 := AffineClosure.negative t1157 l1157
def t1164 := AffineClosure.negative t1140 l1140
def l1164 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1165 := AffineClosure.positive t1164 l1164
def t1166 := AffineClosure.negative t1164 l1164
def l1166 : Linear 13 := ![-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1,-1]
def t1167 := AffineClosure.positive t1166 l1166
def t1168 := AffineClosure.negative t1166 l1166
def l1168 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1169 := AffineClosure.positive t1168 l1168
def l1169 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1170 := AffineClosure.positive t1169 l1169
def t1171 := AffineClosure.negative t1169 l1169
def t1172 := AffineClosure.negative t1168 l1168
def t1173 := AffineClosure.negative t1095 l1095
def l1173 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1174 := AffineClosure.positive t1173 l1173
def l1174 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t1175 := AffineClosure.positive t1174 l1174
def t1176 := AffineClosure.negative t1174 l1174
def t1177 := AffineClosure.negative t1173 l1173
def l1177 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,1]
def t1178 := AffineClosure.positive t1177 l1177
def l1178 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t1179 := AffineClosure.positive t1178 l1178
def l1179 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,1,1]
def t1180 := AffineClosure.positive t1179 l1179
def l1180 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1181 := AffineClosure.positive t1180 l1180
def l1181 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1182 := AffineClosure.positive t1181 l1181
def l1182 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1183 := AffineClosure.positive t1182 l1182
def t1184 := AffineClosure.negative t1182 l1182
def t1185 := AffineClosure.negative t1181 l1181
def t1186 := AffineClosure.negative t1180 l1180
def t1187 := AffineClosure.negative t1179 l1179
def t1188 := AffineClosure.negative t1178 l1178
def t1189 := AffineClosure.negative t1177 l1177
def l1189 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t1190 := AffineClosure.positive t1189 l1189
def l1190 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t1191 := AffineClosure.positive t1190 l1190
def l1191 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t1192 := AffineClosure.positive t1191 l1191
def t1193 := AffineClosure.negative t1191 l1191
def t1194 := AffineClosure.negative t1190 l1190
def l1194 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t1195 := AffineClosure.positive t1194 l1194
def l1195 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1196 := AffineClosure.positive t1195 l1195
def t1197 := AffineClosure.negative t1195 l1195
def t1198 := AffineClosure.negative t1194 l1194
def l1198 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1199 := AffineClosure.positive t1198 l1198
def t1200 := AffineClosure.negative t1198 l1198
def t1201 := AffineClosure.negative t1189 l1189
def l1201 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t1202 := AffineClosure.positive t1201 l1201
def l1202 : Linear 13 := ![-1,1,1,1,-1,1,-1,-1,-1,-1,1,-1,1]
def t1203 := AffineClosure.positive t1202 l1202
def t1204 := AffineClosure.negative t1202 l1202
def l1204 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t1205 := AffineClosure.positive t1204 l1204
def l1205 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t1206 := AffineClosure.positive t1205 l1205
def t1207 := AffineClosure.negative t1205 l1205
def t1208 := AffineClosure.negative t1204 l1204
def l1208 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t1209 := AffineClosure.positive t1208 l1208
def t1210 := AffineClosure.negative t1208 l1208
def t1211 := AffineClosure.negative t1201 l1201
end W113Vega13.C04

namespace W113Vega13.C04.N1101
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1101.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xd580a735ed303abccbc8be,0x100100111200,[.raw 2 0x37df57f 8 0x13202012f020604]⟩,⟨2,0x145745f323b1d7024c22980,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13602053414240a23021f021d041b020e0f0f]⟩,⟨2,0x175ed6147bfed72ad2b6f08,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02143405300a2d0a230a1d041b0219040d1911]⟩,⟨2,0x7a0b619a2deafb543bf94,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12f020604013202]⟩,⟨2,0xd50b62c5d5eafdadc6a82a,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f020132020604]⟩,⟨2,0x6f3e8ff426a522957f0e76,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x13602053414242823021f021d041b020e0f0f]⟩,⟨2,0x665e790a2c4b9d54ff4f90,0x110110102100,[.raw 2 0x35d77df 6 0x13002012e02]⟩,⟨2,0x892d4c3b97db56658b9ecc,0x10110001120,[.raw 2 0x3dd7f5f 27 0x13502072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x30674e12e4123078fbccc2,0x110011020111,[.raw 2 0x35f5fd5 19 0x19340a241423041f0a1d021b040e0f0f013602]⟩,⟨2,0x2d3b7977f1e679224f48ea,0x1101001110021,[.raw 2 0x177d5fd 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1101.length) := [(0x46f711703e74ee1bbd6b514,0,22),(0x56c87cb197a35e8b95a188,0,41),(0x728addb475ec15e53d1584,13,36),(0x317581b36fa83e719b8dede,13,45),(0x14195bf22fb6e8305f08028,13,46),(0x1801363f2e544ce98f957a0,13,50),(0x4f936ad115341779dd16cc,14,18),(0x3c9e96be543cd978469f2,14,39),(0x61d21a49ea12a8f6a53938,15,46),(0xd39a56b006b687f9ccca00,15,52),(0xf6c6ec1e16f2bfb0e3b0ba,16,46),(0x33a589bdd6f2a81b95d0d3e,16,52),(0x3701efc2f15163817ce828,18,32),(0x1c7cfc3416a625be1cf3ec2,18,46),(0xecd4444279363ff63120e4,18,47),(0xe5f0adda24b23d7b300798,21,35),(0xecd4444279363ff63120e4,22,47),(0x69a9a1b9e9b8a21b9d73b10,23,35),(0xad77106179459ce708b6d0,23,40),(0xb8bc9445b917c6feda955e,23,52),(0x1d059306b2e479e9db4d4da,24,54),(0x48df94cac984685b6c7a84,25,25),(0x4f2532d89c768d5000210,25,34),(0x7f9970757cfae1fd141cb0,25,36),(0x1a40f06a95baeebf75d91a,25,52),(0x1555b212bfd5daad8349d92,25,53),(0x1f5754e66e99c22c865f080,26,35),(0x3adc31cba28f98b968c2820,26,36),(0xa4a61934958c9ccfd62c26,26,54),(0xd873d59821007825f90a,27,42),(0x8d1afe54b26fff8ebd5294,27,53),(0x3df024bcfcb9ee452cc828c,28,36),(0x2e4242d0a0eb5c14c3317d8,28,53),(0x476e90e9b972bf31199a86,28,54),(0x57f84b6e4b5fb032dffc9dc,29,36),(0x3bba1c00fc5c7dc72b75a4,29,41),(0xe0d70a3823210eb1948622,29,45),(0x1cb6d38be70ac3e4d797afa,29,50),(0xf54b31290864a502b25e1c,29,54),(0xc69b1998fc122897299aa4,31,32),(0x9ec295e76e6eae9256f0480,31,36),(0x4be26ad90fd82e571512f30,31,53),(0xe293b4e77d008deb53d18,32,32),(0x212e4937cddb3746f9e793c,32,36),(0x8466e309efd75c3f7d25e,32,39),(0x58d7e21e0d7024b5f43714,32,46),(0x68c2ff9c56fd1d8c405f86,32,50),(0x806beef9bebd72362f0ed70,33,35),(0x3a4aa05be04316c203e4e0,33,45),(0xa0fac81ac83a78325d6e12,33,46),(0x1c2f0dfad403846dc73e8fc,33,50),(0x1ac938cef7225d0cfa4b97e,33,52),(0x5bf5636948336243fccf62,34,47),(0x777385867cd9d5743002ea,35,38),(0x6d74e1282c34f7728aefec,35,39),(0xcfa9cde753f36ccf70236e,35,41),(0x9147214857f6caa8d0346,35,42),(0x7c1fea6c3e55706e485de,35,43),(0x8639981f200be39102bef4,36,38),(0x1b183739b7ec3e2397228a8,36,45),(0x3865987e6a34f4bc713851,38,54),(0xc3e7a083ab47ebb79711,39,43),(0x39f1854162dd1581dc8a66,40,40),(0x728ab66aab372e2399767,40,41),(0x228c453740df7941047e9a,40,42),(0x22d0fbf140763828adf2549,40,53),(0xe4ce4ef6b9d9f473b8c96,41,45),(0x10cfde6f95111ef768da90,41,50),(0x365bed708c85919cbbaf5a,41,52),(0x2fb120eaf5d6a12bcd158d,41,53),(0x1a53e9da5ade98397f63,42,42),(0x1561b4e0ad5a749e85e91,42,43),(0x12e3e9ffc8a6313efaa550,42,47),(0x24ccf776f43f986921b56,43,43),(0x76630c91f9bc5e6198cf9,43,44),(0x426a5c2ad5611619d35c59,43,51),(0x23acbcbec72719fde199ce,43,54),(0x134b65b2fd969c997ed8148,44,50),(0x346143e14bbdbe4d18c1399,45,47),(0x918e5ffe43fe357f1c24ea,46,46),(0x819893e95ede82770f4fe6,46,50),(0x21148c7040161bb8d871108,47,54)]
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
theorem conclusion : AffineWireTree.Solves t1101 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1101

namespace W113Vega13.C04.N1104
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1104.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1a1af54eb914b0cc41fc6c,0x1010010000112,[.raw 2 0x1df7fd7 19 0x138020a32052d0528021c021b02190412140f]⟩,⟨2,0xae03304daf3e1f37fe182,0x1110010000112,[.raw 2 0x15f7fd7 8 0x138020b04012802]⟩,⟨2,0x123698992123fb23b1267c,0x2010010000111,[.raw 2 0x3df7fd5 10 0x138020132012e012506]⟩,⟨2,0xcc7e92064ad3c91fd972,0x1010010000121,[.raw 2 0x1df7fdd 23 0x1380219357d32322e192d01290427141d0a1c1e196413]⟩,⟨2,0x1071f11365c25792e68a28,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02143405300a2d0a230a1d041b0219040d1911]⟩,⟨2,0xf9a4332bc95ab21a83a20,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,0x45b018ecfb1fee9c6ef86,0x111011000211,[.raw 2 0x3575ff5 8 0x136020904012c02]⟩,⟨2,0x19eeaf53c563e863142f28,0x100100121100,[.raw 2 0x37df75f 23 0x132020a380f370535052e0126081d021c0a19020d1e13]⟩,⟨2,0x17303191364adefe08d212,0x10110001120,[.raw 2 0x3dd7f5f 27 0x13502072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x992a8fdd8d738a999730,0x111011020011,[.raw 2 0x3575ff5 21 0x143405300a2d0a230a1d041b0219040d1911012c02]⟩,⟨2,0x4a8a9f70719f769cfa038,0x110110102100,[.raw 2 0x35d77df 6 0x13002012e02]⟩,⟨2,0x7e12ace3a207f8f29e00a,0x1101001110021,[.raw 2 0x177d5fd 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15013502]⟩,⟨2,0x5ed97b3638a0f9c5c64bc,0x1001001012011,[.raw 2 0x1f7ddf5 6 0x12e02013002]⟩,⟨2,0x772caeb8c7551bb527346,0x2001001011011,[.raw 2 0x3f7dd75 10 0x12e0201380132012506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1104.length) := [(0x757ef04d7058b177495d8,13,13),(0xa81a1ffe323d090cc7f00,13,18),(0x8d6de85e9a96abcfbef8,14,39),(0xdebea84ff69172e21b008,15,50),(0x4b834fde1c85b7c20f276,15,52),(0x720aba85ec499ac223546,15,55),(0x2145db9aadda78ec2165e0,15,56),(0x103abe640a10bc31d8a5ca,16,56),(0xcc234a244e22317213ac,17,18),(0x16962113f5d9196cff4d22,17,50),(0xca05abb16368d718588d4,18,18),(0x1a3df73598f4eedb8754a,18,38),(0x1f4dbf0ad7d70d7d6dde98,20,52),(0x15215eae6d6a3669c3ffc2,20,53),(0x55582cc2db2f7edab2ed04,21,35),(0xf2dba4fb393567ea87b42,22,52),(0xdca402e3024e0c4476c48,22,53),(0xb4d1995cc54a0132ced00,23,28),(0x3259cbe220647250db05c,23,40),(0xa54194cd47b93a296c93c,23,51),(0x9cb20c14cf20a8c647a8a,23,53),(0x1b085bf22dfaa83c71e8e,24,39),(0x352eeccf450a637dbbafda,24,51),(0x2008b8328b492b0ee6afc,25,25),(0x387cfd7e1748815475628,25,28),(0x1dd58bce61d6ad37b0554e,25,37),(0x78006c5be868c6e7c90,25,38),(0x6927bb0b1fa8f2893112,25,39),(0x2ccf090fa8ca19a8e6cc30,25,46),(0xcdb69bad11c6b57b2318c,26,34),(0x5c4bdc85240157e39d50c,26,44),(0x1c62c254fc51874a904e48,26,46),(0x150ca7f949fdb5dd56e832,26,56),(0xe4e52a97d2ce82eb9337c,27,29),(0x555da40a946a081e2b504,27,39),(0x1a7cc192a2c584300567c2,27,44),(0x116609cd70063eacb7297e,27,46),(0x50ec6aba4cdc65a4f2bb2a,27,56),(0xcd45dea8514957785d82c,28,28),(0xe5249341bc6994d4da38,28,41),(0x91c781f566758e930750de,28,53),(0x138e6567d39a1d312c3b4,29,31),(0x495f186b2c17c2bce1aaa,29,41),(0x296ca35c67481b1539612,29,42),(0x2294b21721981f081cce22,30,46),(0x20a74dbcdf20e5111c012e,30,56),(0x356b7c2c7c37d41f0e27ac,31,53),(0x10cd3f7d9a77b2b3c6bc46,32,48),(0xcdb69bad11c6b57b2318c,33,34),(0x1ca3c07b8080b7b0f69e8c,33,35),(0x965051b0bfda22e45e936,33,45),(0x10516c4b51640672dd84f6,33,50),(0x30a841473bda040b21daa,34,41),(0x6a6bb19a06eb5fce96342,34,42),(0x7e4d238b933b4856cda0e,35,38),(0xbb35c177aaa908a95fb24,35,41),(0x5274a3433b1a38dcfcce8,35,42),(0x951e5b885e66d610211e,35,43),(0x4bc293e023f8ae4fc8bf8,36,38),(0x4c4d0ea9da779a140a738,37,43),(0x54cbd5631bf764dbe77,38,39),(0x1ba00837752a063a2bcd4,38,45),(0x1090fdefeac0074a31d9a,38,46),(0x5c084f25b9aae893393f5,38,50),(0x1f1f3871b5d79a1399fa2,38,52),(0x36c1c7228e52cbc2b3ae6,38,53),(0x15ee8310d3006e0907a2a,39,40),(0x36627a7f1f85176c3b83,39,43),(0x25fb83c40eb17648b2006,39,54),(0xa6f225999e556727f04fd,40,41),(0x2f1ec4dd923c240fd8bf2,41,45),(0x17bd52a754b4cfd96bcbb,41,47),(0xd4f59bbb1d30c46a23cb4,41,52),(0x2d2c5c00e88bb73059aa3,41,53),(0xc8b08f52aa02c414c01da,43,44),(0x27f6d4c0e9972bc3afb3f,43,50),(0x214fc24bc637674a1f21a,43,56),(0xdcd7c5f8fe703078fa501,45,46)]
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
theorem conclusion : AffineWireTree.Solves t1104 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1104

namespace W113Vega13.C04.N1105
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1105.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x448d7,0x100100111200,[.raw 2 0x37df57f 8 0x13202012f020604]⟩,⟨2,79192,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702013802]⟩,⟨2,88211,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02143405300a2d0a230a1d041b0219040d1911]⟩,⟨2,0x2b84f,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013802]⟩,⟨2,0x19117,0x111011000211,[.raw 2 0x3575ff5 10 0x1380136012f06012c02]⟩,⟨2,8357,0x111011020011,[.raw 2 0x3575ff5 21 0x143405300a2d0a230a1d041b0219040d1911012c02]⟩,⟨2,2064,0x1010010001121,[.raw 2 0x1df7f5d 11 0x137021938012b01291907]⟩,⟨2,26987,0x102101111000,[.raw 2 0x37dd57f 6 0x13802012f02]⟩,⟨2,0x22dce,0x10110001120,[.raw 2 0x3dd7f5f 27 0x13502072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,90666,0x110110102100,[.raw 2 0x35d77df 6 0x13002012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1105.length) := [(2866,0,0),(6041,0,1),(6501,0,2),(5796,0,3),(5832,0,4),(5693,0,5),(6175,0,6),(5427,0,7),(5982,0,8),(6026,0,9),(5968,0,10),(6530,0,11),(6368,0,12),(0x27c7f,0,29),(0x3a08c1,0,46),(0x144e1b,0,53),(3240,1,1),(6225,1,2),(5884,1,3),(5999,1,4),(6057,1,5),(5756,1,6),(6123,1,7),(5807,1,8),(5807,1,9),(5939,1,10),(5665,1,11),(5612,1,12),(2674,2,2),(6241,2,3),(6382,2,4),(6521,2,5),(5549,2,6),(6828,2,7),(5869,2,8),(5764,2,9),(6100,2,10),(5104,2,11),(5047,2,12),(3119,3,3),(5899,3,4),(5804,3,5),(6052,3,6),(5871,3,7),(5988,3,8),(6023,3,9),(5911,3,10),(6061,3,11),(6356,3,12),(2903,4,4),(5810,4,5),(6157,4,6),(5636,4,7),(5964,4,8),(6052,4,9),(5934,4,10),(6314,4,11),(6379,4,12),(2856,5,5),(6182,5,6),(5489,5,7),(6003,5,8),(6049,5,9),(5964,5,10),(6478,5,11),(6360,5,12),(3017,6,6),(6268,6,7),(6112,6,8),(6085,6,9),(6120,6,10),(5924,6,11),(5915,6,12),(0xccb50,6,34),(2626,7,7),(6066,7,8),(6124,7,9),(5786,7,10),(6658,7,11),(6661,7,12),(3079,8,8),(6139,8,9),(6034,8,10),(6089,8,11),(6161,8,12),(3055,9,9),(6047,9,10),(6038,9,11),(6077,9,12),(3022,10,10),(6288,10,11),(6113,10,12),(0x50a845,10,36),(2830,11,11),(5567,11,12),(2805,12,12),(0x3e536,12,40),(0x2180d,15,55),(0x18a48,18,52),(0x740c1,22,53),(2902,23,29),(0x229fd,23,46),(62726,25,29),(0x1d67b,25,34),(0x8f1a9,25,35),(0x25a9d,25,51),(0x3caf1,27,53),(56202,27,55),(7086,28,36),(0x370c4,28,53),(0x176213,29,34),(0x16eb80,29,36),(0x26760,29,40),(3358,29,42),(19259,29,43),(0x9770e,29,45),(0x21b91,29,55),(85429,31,55),(92826,32,53),(0x29bd7,33,53),(0xb8998,34,36),(0x136d0c,34,40),(0x19f35,34,44),(0x5663d,34,46),(0xfcbe3,34,47),(0x49e8dc,34,52),(46367,34,54),(0x1677bf,35,36),(0x2363b8,35,40),(0x2a38d6,35,47),(77200,35,51),(0x17d6d2,35,52),(0x18de05,35,54),(0x74284,36,44),(0x1335e2,36,46),(0x3b868,36,47),(0x2344bb,36,50),(0x274e89,36,52),(34424,36,55),(0x1c5eed,37,40),(56713,37,42),(94218,37,43),(0x5bb6f,37,54),(28082,39,52),(0xe5bbb,40,53),(1395,41,55),(7052,42,46),(0x1d79f,42,55),(2619,43,43),(15553,43,44),(57074,43,46),(25661,43,51),(0x22734,44,49),(0x72989,44,50),(0x1ccff,44,52),(0x10be8b,45,46),(0x9a1e7,45,51),(29844,46,50),(0x16c73a,46,52),(0x202f6,47,53),(0x2e7c0,47,55),(0x8f53b,48,55),(3646,49,55),(0x1d0b1,50,53),(0x5c5d8,51,53),(0x41061,51,55),(0x17cd74,52,53),(0x3d775,53,53),(0x83554,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1ba7f,![3,1,1,-3,-4,2,1,-1,2,1,-2,-4,-1]),(567,![22,-11,-40,10,16,20,-8,32,2,-1,9,-23,-24]),(454,![30,19,19,-30,10,12,-17,-25,-33,-30,27,14,-40])]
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
theorem conclusion : AffineWireTree.Solves t1105 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1105

namespace W113Vega13.C04.N1106
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1106.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xd0c3f52ef1fee568081d7b8,0x100100111200,[.raw 2 0x37df57f 8 0x13202012f020604]⟩,⟨2,0x271311e0e013326669e76d88,0x1000100121100,[.raw 2 0x1fdf75f 30 0x12c02143714366e342d30142f412d012b341d0a1c0a1b12191c0d019b19]⟩,⟨2,0x158cbbf321d34d1d3e1e9c6,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013602]⟩,⟨2,0x31ec352afbd6a050f4646172,0x1010010201110,[.raw 2 0x1df7f57 12 0x1350223020c060137020004]⟩,⟨2,0x12c9b8628d599c87596ba87c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1370133012e06013602]⟩,⟨2,0x172d0c61f7937fe603a2f390,0x1000200111100,[.raw 2 0x1fff55f 12 0x12c020137012f012d022408]⟩,⟨2,0x1c4e2b84a279a5d12380c534,0x1012010000111,[.raw 2 0x1df7fd5 10 0x12f0201370130012e06]⟩,⟨2,0x1fd818b5d496a488416ebc44,0x1010110201100,[.raw 2 0x1dd7f5f 12 0x1330201370136012e022208]⟩,⟨2,0x14a615c599303c1507b54b2e,0x110012000111,[.raw 2 0x35f7fd5 10 0x1360201370133012e06]⟩,⟨2,0x1ba4eb9b8ccfa7c36b7c7b7e,0x1011010000211,[.raw 2 0x1d77ff5 23 0x12f02193719340532012b0c200c1f02190a1202113c13]⟩,⟨2,0x5e74c8d829a2ab89b0a2e24,0x1010210001110,[.raw 2 0x1df7f57 10 0x135020c040137020004]⟩,⟨2,0xc7c69f2ca7cd9da0219bba2,0x102101111000,[.raw 2 0x37dd57f 10 0x1370130012e06012f02]⟩,⟨2,0x73f28b7fa9776831d39dd0a,0x100101111200,[.raw 2 0x37dd57f 23 0x193719340532012b0c200c1f02190a1202113c13012f02]⟩,⟨2,0x1ea93ffb21b966ea12fd070a,0x110210101100,[.raw 2 0x35f775f 12 0x130020137012f012e022408]⟩,⟨2,0xbc6296a3ebc6e3a6e5d6c0a,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x137012f012e022402230a013002]⟩,⟨2,0x15ff0c9fb729b68672e223c6,0x10010101120,[.raw 2 0x3df775f 16 0x1350223040137012f012e0224020b0a]⟩,⟨2,0x6f061e8604a6f94b40a4278,0x10110001120,[.raw 2 0x3dd7f5f 27 0x13502072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x926a2fafc031ba74dd422d6,0x1101001110021,[.raw 2 0x177d5fd 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15013502]⟩,⟨2,0x53d413acfe56356e4dfde98,0x101001010211,[.raw 2 0x377ddf5 14 0x13701360132012f012e0a013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1106.length) := [(0x1179193662a5f582f848fcc6,0,41),(0x41147cbaf81afc678c616468,12,43),(0x11e85f0e2bfed7d3d37ae9bc,13,13),(0xb397dbe4e13c97872474c08,13,33),(0x43e565a490eaa00989a9da1c,13,46),(0x7409cdd82f54f8903b4b05c,14,14),(0x2374f3d7eb72b64bf8ca6f7c,14,45),(0xc74312e7fd3ae0e0877540,15,33),(0x28a37f6504e6f1f5e72e5fb6,15,45),(0x2054c3de7042a0ce342de7c8,15,52),(0x130deaac376dc3d916dd2f38,15,54),(0x44f82f038de52d893bfe569e,16,46),(0xa0c798be2066838dd0526d90,16,52),(0x6b77aba34fb6e00c9d80f878,18,18),(0x4722c15048ad07f3c624882,18,43),(0x12b57c5d1fd1747884627d62,18,52),(0x3991f72009b5420e30abdf2,18,55),(0x2e7846fe90ba15e604a56ee6,19,52),(0x1bd8a689c25aa99c1a95c6b6,20,53),(0xf236257e66ae0d80541add8,22,22),(0x81462f6590b93b21cb88d348,22,47),(0x7440112ec2769172b6a343ea,22,52),(0x8a39180383b0115896316c40,22,53),(0xee4165fe0e73af8d92fb60f4,23,35),(0x1b9e8c5a057e435e2059c564,23,40),(0x15bada68337eb5e50fc5d568,25,25),(0x2de54fb841584a929c0917e8,25,40),(0x149b1bb83ad08268cc17052,25,43),(0x33a1af5ee5e9384e4995aec,27,53),(0x7e3a55e2a1c88fa88b50518,28,31),(0xff1563bdb5fe5e18f12940c,28,36),(0x3846f672d67f4af1a49e0e2,28,51),(0xc8d0fdb25f4c6e17d0f6acc4,28,53),(0x94f664d122f205a9af300cc,29,29),(0x14adc9bb5e1d15f0908e05cc,29,31),(0x204eb581d0d290775ab983ee,30,53),(0xe1ee210703eec4f0676d30,31,32),(0x41f76f9c42428d9622460ec8,31,47),(0x946c4f2519077ba3df2c7b0,31,48),(0x1b5afc3fafcab75898995bc2,31,51),(0x5d088121bf9d7e373e129702,31,53),(0x3bdb40f62789731111a9fc9c,31,54),(0x15e2210064739a6cf1a0976,32,50),(0x6a3542664726debd866d35b6,32,53),(0x151e0699a3c303baa7bb888,33,33),(0x198ddb05f7bd03e7b09af384,33,36),(0x7a1f2c1fe18bc18f8d39e6e,33,49),(0x50e652cd2fc91034550364d6,33,52),(0x630f3d74f468ff3bcfc8a82,33,53),(0x1e577e4da8b7d4bab62ffc0,33,54),(0x71b7c16c1f2ca011ee6279e,34,41),(0x20e1ccb8821d7c5f6d7fd94,35,38),(0xfaf9f68783e35c97c9b6178,36,38),(0x11528d190b3869f003b1feb8,36,43),(0x6d83e1886e251fe30c7067c,38,45),(0x27acd04b12c8e4e278329f5,38,50),(0xf740c9764e3c369868faa34,38,52),(0x6d29590de5e8b1af9360fd,39,43),(0xd030b6256a663636f798,39,50),(0x80b2b2104edc05dc9675334,41,45),(0xb90b7673ca471d30de7c6e,41,46),(0x1edbdc2ce665f945a9805ba,41,47),(0x5a973497fe644bce7f98bce,41,50),(0x274433b2d31dc55dfebfac7,41,52),(0xeaedf11f2b17536c535bd2b,41,53),(0x3adb0fa06dca0c311871ca,42,43),(0xf4d446fe05832f5c741896,42,45),(0x5bc7e9a2879b44fcdb23c45,42,47),(0x25d3407524976ba103ab33b,42,52),(0xbb72ed2b97474ec17c7a1e0,42,55),(0x83201e9c819e8df197effb,43,43),(0x37e0c0ff5c9198e6c5be9e5,43,55),(0x125660f0d29de9570f36c3ea,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1106 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1106

namespace W113Vega13.C04.N1108
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1108.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x882a0d99465a04e21e6,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13602012802]⟩,⟨2,0x390b8c93a82282f229a,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02143405300a2d0a230a1d041b0219040d1911]⟩,⟨2,0x244aeb3cdcc327bbd38,0x100100111200,[.raw 2 0x37df57f 8 0x13202012f020604]⟩,⟨2,0x17cd8811ba55f2d5580,0x1110010001120,[.raw 2 0x15f7f5f 11 0x13602012b012919281907]⟩,⟨2,0x5c01e57bcae04e2734,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f020132020604]⟩,⟨2,0x9f88556de24a5f4e94,0x1001001012011,[.raw 2 0x1f7ddf5 6 0x12e02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1108.length) := [(0xe78b12362adbb925bfe,10,45),(0x23ad58d4a99f23dfee9e,10,49),(0x5d7283fb1c1b4e85078,13,34),(0x4acc1fcf66f4557bd84,13,35),(0x1f20f68cdafe3734214,13,36),(0x8eeada8db006f46698,13,43),(0xf9bdc76180288c4c7a,13,45),(0x1ee20f6c82f81689cd4,14,36),(0xf4405e5a14257590,14,39),(0x18047d5c747ec5b1ba80,14,40),(0x4b39b5e00bcc51ee91e,14,46),(0x8c448d804d4423b5d4,15,34),(0x156976e56193d7a8d2,16,47),(0x64655ee5e06586caa82,18,46),(0x22faf93c64d60251d2,19,43),(0x83788a8f9f7aa7df8fe,20,52),(0x677c4aeec0234da66fa,22,48),(0x7c6d350e95c24aafee,23,46),(0x52b583fbfe6337ec92,23,47),(0xc262746252e06b5a4c,24,36),(0x1b53a34c2d6f8cba1b2,24,40),(0x358fc9a515f29eeb3e,24,43),(0x2b026684850842f086,24,46),(0x869854fa12bffe4713c,24,51),(0x23a67b6072f34414370,25,25),(0x6e0dc0be9d887a47bd0,25,29),(0x3ba74bf6bde8237cdb4,25,36),(0x17a76cd0327ddf5d60c,25,46),(0x163ddee6a2c3ca7e43bc,25,51),(0x9212770630934f1f830,25,52),(0x1e8b70a3075c2179fe4,25,54),(0x1ae18012d32529d653c,26,36),(0x799445b390819b1b26,26,51),(0x35871ac6c395aff4f50,27,40),(0x65b1eda8fe07918dc58,27,46),(0x74a46b0fd44ad334306,27,51),(0xd1d924f847314e0688,28,48),(0x699aecac08834cf792a,28,50),(0x3d5c933a48a93eb4004,29,29),(0x1b535394601bfb816b4,29,30),(0x36e4df5d0d354b0920,29,41),(0x3b6a7e08a19ed9e952,29,43),(0x1f5d88f82464fa490da,29,45),(0xc81579a8e1f018bc7c4,29,48),(0x7cd4fcf614ea8c2a4f6,29,49),(0x7177b9ac7bc56460b4a,29,52),(0x4c616951d9a623a544,30,35),(0x2e4142342737262cf50,30,52),(0xd9b06bb7004ccac062e,31,51),(0x3674cdfd11ea042ac08,32,34),(0x50dd3b3a1cd7a08f95c,32,35),(0x794f37fa8d94114bdce,32,40),(0x7efaf5803ddccd596,32,45),(0x9627c4434e4c2a729c2,32,48),(0x9a0be9e28cca2246,34,38),(0x1797a1be886977de60fc,34,47),(0x13a4c856fb5ee84492,35,41),(0x5c9bf165ad6d18497a,36,38),(0x1abba259d513e07125a,36,43),(0x10ae25df568d27b2a7cc,36,52),(0x3806181e27a82b1c74,37,39),(0x244ea54875c89224,37,43),(0x2b35e72c482602617,38,43),(0x44d0a4073b406b1a7,38,45),(0x56f264d6c9d7867b4b,39,47),(0x6d3a971c3e163da6af8,40,44),(0x1342d88caaffe2ad1a81,40,47),(0xdc50dccabb6629a1d1d,40,50),(0x22f3fd84ca837aa6a1b,40,52),(0x323a89f383d9e18f1,41,43),(0xcf50c7cb040ef5977f,41,45),(0x3ba048d8480d79e47,42,42),(0x1b3819244c02b4a0cf,42,43),(0x2a834b1dc119a95155,42,47),(0x7fe5657ebe0321522,43,43),(0x70952e9be618d48257,43,50),(0xde30d3a969fed7d995,43,53),(0x411ee5a6a06ce0fb4a3,43,54),(0x1418053f56dc9a10b9e8,44,50),(0x10b83df7753089134647,45,54),(0x12c2fd4bf62992cd298d,46,52),(0x33f64e7ca151ae7c97,46,53),(0x46784a608a90802c8d5,49,52),(0x94d2f4c658d153f5f5f,51,52),(0x6cf67aa48c7bd16ab5b,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1108 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1108

namespace W113Vega13.C04.N1109
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1109.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x5164e,0x1110010201110,[.raw 2 0x15f7f57 10 0x1310223020c06013602]⟩,⟨2,0x243f2,0x100100111200,[.raw 2 0x37df57f 8 0x13202012f020604]⟩,⟨2,0x27fbb,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c0214361e341430192d012b0a230a1d021c061b140e3c15]⟩,⟨2,961,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c0214361e341930192d012b0c1d021c021b0219140d3715]⟩,⟨2,27795,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12f020604013202]⟩,⟨2,81422,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f020132020604]⟩,⟨2,30415,0x111011000211,[.raw 2 0x3575ff5 25 0x14361e341430192d012b0a230a1d021c061b140e3c15012c02]⟩,⟨2,12062,0x100101111200,[.raw 2 0x37dd57f 8 0x132020604012f02]⟩,⟨2,60145,0x110110201100,[.raw 2 0x35d7f5f 19 0x13002193619351933322e022b022932234b0f]⟩,⟨2,34769,0x1001201110001,[.raw 2 0x1f7d5fd 19 0x2360135012f012e012c01250224030f013102]⟩,⟨2,12194,0x1001001210011,[.raw 2 0x1f7ddf5 19 0x193619351933322e022b022932234b0f013002]⟩,⟨2,94611,0x1110210001110,[.raw 2 0x15f7f57 8 0x131020c04013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1109.length) := [(4605,0,0),(9531,0,1),(9951,0,2),(9770,0,3),(9677,0,4),(9596,0,5),(9570,0,6),(8977,0,7),(9397,0,8),(9464,0,9),(9355,0,10),(9732,0,11),(8985,0,12),(4729,1,1),(7944,1,2),(9901,1,3),(9722,1,4),(9199,1,5),(10151,1,6),(10422,1,7),(10002,1,8),(9369,1,9),(9800,1,10),(10083,1,11),(10028,1,12),(4605,2,2),(9701,2,3),(9664,2,4),(10252,2,5),(9472,2,6),(9222,2,7),(9410,2,8),(10223,2,9),(9984,2,10),(9973,2,11),(9906,2,12),(5383,3,3),(9285,3,4),(8363,3,5),(9699,3,6),(9251,3,7),(9759,3,8),(9810,3,9),(9903,3,10),(10014,3,11),(8731,3,12),(4782,4,4),(9393,4,5),(9469,4,6),(9534,4,7),(9620,4,8),(9553,4,9),(9380,4,10),(9119,4,11),(9312,4,12),(5233,5,5),(8981,5,6),(9465,5,7),(9188,5,8),(9658,5,9),(9227,5,10),(8654,5,11),(9981,5,12),(4766,6,6),(9827,6,7),(9744,6,8),(9300,6,9),(9523,6,10),(9160,6,11),(9235,6,12),(5047,7,7),(9830,7,8),(8957,7,9),(9136,7,10),(9095,7,11),(9240,7,12),(0x145d91,7,46),(0x115e63,7,51),(4913,8,8),(9269,8,9),(9340,8,10),(9089,8,11),(8828,8,12),(4827,9,9),(9429,9,10),(9468,9,11),(9067,9,12),(4733,10,10),(9985,10,11),(9360,10,12),(0x364902,10,36),(0x3346ea,10,45),(0x3f3c66,10,49),(5337,11,11),(10423,11,12),(49283,11,49),(5473,12,12),(0x35417,12,43),(0x18c1df,12,45),(0x6c5ad3,12,49),(0x3d917,13,34),(19621,13,43),(0x41cef,13,52),(0xd8348,14,35),(11052,14,43),(0x35027,14,45),(0x7d0f4,14,46),(59499,14,49),(0x409a0,14,51),(15159,16,43),(97865,23,46),(0x268a9,23,51),(0x5bb7f,24,46),(7081,25,43),(0x584df,25,51),(0xaffb6,29,34),(696,29,39),(0x10d121,29,52),(0x2bcbd,32,48),(0x86aa1,32,49),(56638,32,50),(11799,34,38),(5158,34,39),(25454,34,43),(0x20c848,34,47),(0x308afa,34,52),(11900,35,39),(0x31c0d,35,45),(0x431dd6,35,49),(0x18603c,35,52),(31178,36,38),(61268,36,43),(0x1c9a8f,36,46),(0x2cb340,36,47),(0x52e8c,36,51),(98506,36,52),(23330,37,43),(0x5a11b,37,46),(0x81859,37,51),(1535,39,45),(62422,39,47),(1268,39,48),(907,41,52),(12737,42,46),(15782,42,51),(923,43,43),(25274,43,47),(10114,43,52),(0x9cb20,44,49),(0x39792,44,50),(0x7627d,44,52),(0x44429,44,54),(0x17d7cf,45,47),(0x75749,45,51),(0x20110a,46,52),(0x1a28b0,46,53),(0x39d26,46,54),(0x28e60d,49,49),(0x419f5a,51,52),(0x16de99,51,53),(0x18bac1,51,54),(0xb1cce,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(71022,![2,-2,2,-2,-3,-1,1,3,1,4,-3,-4,-1]),(468,![24,-20,22,-23,-33,-13,13,26,14,35,-27,-40,-13]),(69015,![1,-2,0,1,-1,2,4,-3,1,-1,2,-1,-3]),(42631,![0,0,1,1,-1,0,-1,-2,-2,0,1,4,3]),(1090,![2,-5,14,6,-6,-2,-12,-23,-19,3,13,40,31]),(561,![16,-33,29,28,0,-1,-7,-26,-1,27,6,-10,-40]),(1460,![40,6,2,-7,-16,-24,-24,16,5,16,24,-27,23]),(1289,![1,22,-17,38,-2,-40,13,6,13,-4,12,21,-15])]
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
theorem conclusion : AffineWireTree.Solves t1109 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1109

namespace W113Vega13.C04.N1112
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1112.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x454f05751e44fd0946a,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020704]⟩,⟨2,0x71e1f667ad66f3aaf6e,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13502012802]⟩,⟨2,0x72e0f4b78caa59a304e,0x100100111200,[.raw 2 0x37df57f 8 0x13202012f020604]⟩,⟨2,0x27fcb75c70c33896d80,0x2110010000111,[.raw 2 0x35f7fd5 8 0x135020136020604]⟩,⟨2,0xd10944c7e6c6ed50,0x110211000111,[.raw 2 0x35f5fd5 17 0x5350a240220021f041b02190f0d013602]⟩,⟨2,0x5770c85e7afdca9dda,0x1000210111100,[.raw 2 0x1ff755f 8 0x12c020704013402]⟩,⟨2,0x1a700d9e9231f1bc3f4,0x1001200111000,[.raw 2 0x1f7f57f 17 0x1360205350a240220021f041b02190f0d]⟩,⟨2,0x9a99550b1995409028,0x2001100111000,[.raw 2 0x3f5f57f 8 0x136020135020604]⟩,⟨2,0x620c40bb967f2e28a42,0x1001001210011,[.raw 2 0x1f7ddf5 19 0xa34052e0f2c1423021d0619020e140f013002]⟩,⟨2,0x12b825ea40b29c12d94,0x1001001110021,[.raw 2 0x1f7d5fd 19 0xa34052e0f2c1423021d0619020e140f013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1112.length) := [(0x48568f2313ff14298b0,0,13),(0xe5185a66fa0d743eea,6,43),(0x26bf761bde3b554f4e8,13,34),(0x7e1f5405aa0d9573728,13,35),(0x101b542a87b883968f80,13,50),(0xd6dc68106d54481622,13,53),(0xe3a074f2dd2ebed9ec,14,14),(0x25297286b158df28f2,14,43),(0x1f6eda4cf6ca9f632f2,14,52),(0x7600418283d1a8dde22,15,54),(0xa33752b69208bc2cc46,16,47),(0x98e61741671cd298fe,18,43),(0x135b188e5c523ca121ec,18,46),(0x86e5fc914d5c6539486,18,54),(0x701d9a07877aca77b2c,21,35),(0x2b51eae4cb1b8974a92,22,45),(0x3a2d0cfa4ac6c0fcc7a,22,46),(0x20b3af0e5c076175a70,22,54),(0x1e51cea1e3625a8bf8,23,35),(0x5827b96668fe4f5f658,23,45),(0x697d07f1ca3e14a7894,23,51),(0x23399d1f61710de0148,24,45),(0x46c0d31ed8d71ae55f6,24,51),(0x1f0cddf4b9167223f1a,24,52),(0x3cdcfb2676b42b6a040,25,25),(0x5601d5de700eae9f2d4,25,29),(0x560eac086e36ea02014,25,36),(0x148b9e421e0139021268,25,46),(0x16bff551c7386bb87a6c,25,51),(0x607055a9c81bb0d4cec,26,54),(0x169183537a72a88ceb0,27,35),(0x4d7d432f2c61d6da88,28,29),(0x3129515b39f9dd6364c,28,53),(0x2ba6ab8c53304cc3364,29,29),(0xea2e8f5004202ae6c3e,29,45),(0x32cdeaa9be864d79dd4,29,48),(0x3af203798151e9134fa,29,50),(0x5c6626e0ba507c198d8,29,53),(0x1d9c9af5336bf8346e,31,43),(0x32be28428bf1c76c0de,31,45),(0xaeeff08c0da4e33924a,31,46),(0x416cd136649a6670f38,32,34),(0x1d5224a4fd65b3143d0,32,36),(0xcdf1c24b06af87fccbe,32,45),(0x3b4d7dcddfb29f63438,32,48),(0xc1b927f5eef4992254,32,49),(0xc3d3e5250c1d975df76,32,50),(0x386a019238ca3629f12,32,54),(0x735240c1aad4266a3ac,33,35),(0xe84367246f9c1bf722c,33,36),(0x269e1c569492d7c07e8,33,54),(0x11fdf9d8f23c63f112,35,41),(0xe245e9cbd4968358bc,35,43),(0x13560bd550a55f6b5004,35,47),(0x1512b11de772e6d62fe,36,43),(0x3ad751934e3b3f1b75,38,48),(0x704628449f05ca45c3,39,40),(0x13aec35559e11c6ebe,39,43),(0x14b399a17e33094b849,39,47),(0x33a4bcfea0df8c9a8e9,40,41),(0x70948b514dc499de881,40,45),(0xb6b3cf17082963680ac,40,46),(0xd41e271649a20846b85,40,51),(0xace159a9edb715e61,42,43),(0x24e07b8b676c25abc2,42,47),(0x1921e20397c34730,43,43),(0x132f5922c9ee0691de4,43,46),(0x155dc7d71e0db1ac1fb3,44,53),(0x1274fcafacdfef12cee7,44,54),(0x40f1a2c70e875741a58,45,45),(0x9adfbb2c2d58fbdf4d8,45,47),(0x2c8ffb368d73971cf58,45,51),(0x2437f7001373fae4131,46,46),(0x10b0b475073014c14225,46,53),(0x3f84f2abe4e1182e978,47,52),(0x1cdff06e2893456e6548,47,53),(0xad8210ff9269a1e3115,48,51),(0x9385363c7df413bf52a,49,51),(0x1b206c2f9d48268f14ce,50,53),(0x19af60ae2610f343f457,50,54),(0x8952ff66c7889186cdf,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1112 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1112

namespace W113Vega13.C04.N1114
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1114.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1bdbe5c41e43cbbacce816a,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13702072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x251f719bcf84ca84e1999f4,0x100100111200,[.raw 2 0x37df57f 8 0x13202012f020604]⟩,⟨2,0x8907fd4230c9ea8e4436d2a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,0x898b9cdac520339a686aff6,0x100100121100,[.raw 2 0x37df75f 21 0x132020a37052f052e052c021d0219060d0a060f11]⟩,⟨2,0x22989d253e4a7d69e2dc332,0x111211000011,[.raw 2 0x3575ff5 8 0x134020704012c02]⟩,⟨2,0x4888226a05568c6b3b4a236,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020704]⟩,⟨2,0x6ae1c50378fdd98a937adae,0x100100211100,[.raw 2 0x37dfd5f 25 0x132020a3705350f340a330a2e0525142306190215020d1915]⟩,⟨2,0x48e2e688434d614e4de2306,0x1000100211100,[.raw 2 0x1fdfd5f 19 0x12c020f340f30052d1e23021b0619020d190f]⟩,⟨2,0x8963ba9e96ecee33a12246,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13502012b192801261907]⟩,⟨2,0x118c58b9c0fd5f82b69f9e88,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13502012802]⟩,⟨2,0x43c787095bac40662a8cae,0x1011011200011,[.raw 2 0x1d75ff5 25 0xa3705350f340a330a2e0525142306190215020d1915013202]⟩,⟨2,0x74f184f9fdece770322166,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f020132020604]⟩,⟨2,0xe939223a118130e822d693c,0x10110102100,[.raw 2 0x3dd77df 8 0x13702012e020b04]⟩,⟨2,0x5ae46371fec00435d51a206,0x110110001120,[.raw 2 0x35d7f5f 19 0x131020a34052e0f2c1423021d0619020e140f]⟩,⟨2,0x344f1508457ca727cc189e,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15013702]⟩,⟨2,0x5a6b37f90a9eac776aa00f4,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013502]⟩,⟨2,0x71e427f218cfab61176e0c4,0x1101001012011,[.raw 2 0x177ddf5 8 0x12e020b04013702]⟩,⟨2,0x5c19af21a917bd5072c1098,0x1001001210011,[.raw 2 0x1f7ddf5 19 0xa34052e0f2c1423021d0619020e140f013002]⟩,⟨2,0x75e482ba2d1961576d39cc,0x1101001011021,[.raw 2 0x177dd7d 13 0x12e020b041937012b01291907]⟩,⟨2,0xd3ed084124fa395ecd6b1e,0x1001001110021,[.raw 2 0x1f7d5fd 19 0xa34052e0f2c1423021d0619020e140f013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1114.length) := [(0x6aab1f2b556f03fd3e8ea8,11,43),(0x65bd24bf3ce82d23811216c,13,18),(0x61b90eb84f69cc8d2c4d82,13,45),(0x64ed8d42fef15261b921fa4,14,14),(0x95af0044b5d15429f3036d8,14,45),(0x87741ad4724b271e5f8ef4c,15,50),(0x98551505ea2f4e71ed26154,15,53),(0x9cf436846524b50b9e8f52c,16,24),(0xa02fdaa508f05be8271b94,16,29),(0xc06b064d2d8635bbc81828,17,18),(0x1107778ac8fd00420c3190a0,18,18),(0x13de7b21de055b88902fb9e4,18,28),(0x33e64884ec31e2e8abcc70,18,29),(0x30ef67157783b99e29db63c,18,32),(0x52d0ba4eeba9aee354196ce,18,43),(0x806cebbc0fcceef50038e4,19,29),(0x40d5591d4cdf1bdd4055824,21,25),(0x6c3dcd091a3232175c92bcc,22,23),(0x273834acbb817e8f5f9caa0,22,24),(0x189a040d7bc3e1a159587d4,22,31),(0x9a92d4740936a670654b1ea,22,45),(0x1a6a5b665cce9b3dbf95560,22,49),(0x3edc20d3dd0c44364a3b700,23,32),(0xcaa3ab3f2eeca642771ded2,23,46),(0x178b58a8745da5c1673abb34,24,35),(0xc5ba11ea0f9d61148130fa,24,39),(0xedf8b75a7a671eca8da57f2,24,51),(0x8475b0982e629b8412b1de0,25,25),(0x45998fc45156574dc8766e0,25,28),(0x82fa2e682a8ceb8328449a,25,39),(0x206f2b8d57866020f912048,25,46),(0x21d3862aaf89d1a94bf73c30,26,46),(0xb2c072d5fc9fe63fd438218,26,53),(0x2344d7f9325e873e17da568c,27,35),(0x1705acf66b16c92f86ecc4f6,27,52),(0x1d44e98844bbbb30646e7a2,28,45),(0x2b458c52e19f78bf32c83864,28,49),(0xe7f602173089fe11f141c4,29,30),(0x46d945f32422965d8b5011c,29,31),(0x53a86a6dd5fc43e1b2c480,29,39),(0x14986bb1c34046cae85acf4,29,41),(0xba4e12e05fb2f478c4bdcfa,31,46),(0x12983b230ab511d0af06ee42,32,49),(0xc7c636b5b7be1060c64b5aa,32,50),(0xb01d6ff73dab162095f87fc,33,45),(0x10f59e8e9726a3536d5008fc,33,46),(0x8633525d4d87b4d7cba526c,33,49),(0x52fcb8e3a389c82bc490958,33,53),(0x9d2554d10929ca29a96528,34,38),(0x9a3838131d446922a46e3c,34,41),(0x38113589856d6808f1cee20,35,41),(0x21c19fcc9fe4a9b9cfd5406,35,43),(0x175a815d82a1ff315eae976,38,52),(0x2562ecd8f93e5dc0ec3e842,39,40),(0x4d2cfa3b91a6ca8dfbb808,39,43),(0x54f2d726928c292e4090aa,39,45),(0x1ecc86aaa8674115dce6aaf,39,46),(0x50436d87f8646d4c2ed232,39,47),(0x22e66ddb2e13c3bdf79b70a,39,54),(0x1a8bfb8a08b45ad17c20945,39,55),(0x5c7abbab885b34f1567d84f,40,41),(0x650c608a1a33855a497e3a1,41,46),(0x21bb205d050e2fdff0b7e36,41,55),(0x12f80377360c0dc44c174e,42,43),(0xbc59a3761fcbf4f4e167ca,42,50),(0x295df5f88c15a55177e4a3b,42,53),(0x1d1b5c9374985f8f25f5d6,43,43),(0x1324b1d767c534603840ca3,43,50),(0x31d458b9d5f0a4be64e1e1e,43,52),(0x5d7380c5011bdda2f504895,43,53),(0x44339c6e5b21c38c88a938,43,54),(0x1ac8090313ffd74bc733d23,45,45)]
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
theorem conclusion : AffineWireTree.Solves t1114 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1114

namespace W113Vega13.C04.N1115
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1115.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x35ec7abd84ac91a3675a,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13502012802]⟩,⟨2,0x10b8378d29c79e6718a4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,0x17a9f2b28f5209c49086,0x100100111200,[.raw 2 0x37df57f 8 0x13202012f020604]⟩,⟨2,0x10a28e38416b72b34c4e,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020704]⟩,⟨2,0x17d81c479444d88e59e,0x110110001120,[.raw 2 0x35d7f5f 21 0x1310205370a34052e0f2c1423021d061902151911]⟩,⟨2,0xfdd8b7bb403324187e,0x110011000211,[.raw 2 0x35f5ff5 8 0x13602012c020904]⟩,⟨2,0x5f20e23342a6aed6646,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013702]⟩,⟨2,0x134b9eae89e51b8a9d92,0x2101001010011,[.raw 2 0x377ddf5 6 0x13702013302]⟩,⟨2,0xefb53dc380d3258abd6,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13702013002]⟩,⟨2,0x71b4d2bc0453b4fb088,0x1001001210011,[.raw 2 0x1f7ddf5 21 0x5370a34052e0f2c1423021d061902151911013002]⟩,⟨2,0x35465bab7820b94da6a,0x1001001110021,[.raw 2 0x1f7d5fd 21 0x5370a34052e0f2c1423021d061902151911013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1115.length) := [(0x1997a9dd3136bf6bbac,10,49),(0x32f825eb09e9c0df10c,13,54),(0x273236b3e6cced5b2522,14,52),(0x20d7cfe3875c00f1a02e,14,53),(0x1d97ffde919df852e3a4,15,34),(0x459c22e737791e35cf2c,16,40),(0x2922fd8cd61055c8e96,18,43),(0x51b2d6f5d46061f361f2,18,46),(0xac0f316505a8f7ba2b4,19,35),(0x1f1ac9e7e217eef74cc4,21,45),(0x4f0648a90b02e195ab6,22,46),(0x5e3454d6778f1b48f0,22,47),(0xae5d911f8da16f316cc,22,53),(0x13215fb6c3b8393e9ab8,23,35),(0x7648bbf2eb984454cc,23,43),(0x223811db30f00d18f4f0,23,46),(0x1fd0e402d6cd9ada78,23,47),(0x14ca038e9d3712f5e2d4,24,35),(0x2aab9862fc7d61f65e62,24,46),(0x2a9f57e0a669f6bbf572,24,51),(0x2a611800ae4bfbd0f7c,24,53),(0x346e8b72473a7b2a038,25,25),(0x509c197cacc431647c4,25,29),(0x107fec405dc47e470be,25,43),(0xd55786aae6e2184a200,25,45),(0xf66b5e98b85463901fe,25,47),(0x737b86c7c9bc7ffe22dc,25,51),(0x1d3d43a4373742a74ca,25,54),(0x1220090ed5365390989c,26,46),(0x19e7f728de8f508c50ac,26,51),(0x47e662b407e8eb1ce6c2,28,45),(0x1c2d8e0a6589b63a78c,29,29),(0x2edc48860de1473211c,29,34),(0x8a2e43477f8d69ff244,29,36),(0xe2e8bfe42c0c4fdac76,29,45),(0x294fd42e2a2bfaa83920,29,48),(0x20ff7018a8e326213882,29,49),(0x22a93575d126acc190e2,29,50),(0x367e8a906ad5c7ff9c72,31,45),(0x50e74024b7912f1648,32,36),(0x5bbdd43c6cad4f6d4a0,32,45),(0x5b9e4c3f50a9e1ecfca,32,48),(0x268d4823d022f60593e,32,49),(0x3f03e8419bf85c6af95c,32,50),(0x1780f4e581219345c1dc,33,34),(0x19a11792c1ee809e210,35,39),(0x271fe78c4907a8b1d1a,35,41),(0xbc8f85218391f42b73a,36,40),(0xd695c5e82b20b50c64,37,43),(0x13ef4714c009c3288a7,39,40),(0xab7e1708b5e4b57586,39,43),(0x2efc4ded055054042ee,39,47),(0x297fca3942b3d730dc5,39,54),(0x1396b5a7bd720ee62504,40,41),(0x29c2d706ccef88317be9,40,45),(0x30c6f90a4475435cc68,40,46),(0x17f12f98daa0d6c68a7c,40,49),(0x70a9a7ddca28ea303851,40,51),(0x1fdb8c677ae060c24d04,40,52),(0x3b698681bb2f834874,42,43),(0x1ed9592a52cc0e49b12,42,47),(0x5d35ab8f34e8b4f60cd,43,45),(0x52e20acf29e1cd47873,43,46),(0x2baa94bbd7ad007750,43,47),(0x1c4a74711880187a24,43,51),(0x16f4dc5e7040ff568d7,43,52),(0xd7c5f77f023a7acfbf4,43,53),(0x3ee7fa23bed607d889c6,44,50),(0x942789370c2911adc7ef,44,53),(0xce9ea1c33228bf5d367,46,50),(0x97af6f2774adcbc0d7e1,47,51),(0x1d9cec259e62165bb16,47,53),(0x13ed8a167fdfc684361e,48,49),(0x675eb2de53b4e9b8875d,48,51),(0xc06bfb8f50261a9aaeb4,49,51),(0x5a5117810b60c6edb6da,50,53),(0x13edb3eb92442a918b9b,51,51),(0x245b6831dd7d62d36b7b,52,55),(0x2b66497ef81b42bcded2,53,53),(0x2875a3333ffc1c1b5248,54,54),(0x44a8999e9c92fc2e17cd,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1115 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1115

namespace W113Vega13.C04.N1117
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1117.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3c3ba,0x100100111200,[.raw 2 0x37df57f 8 0x13202012f020604]⟩,⟨2,0x2df7b,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020704]⟩,⟨2,16768,0x110110201100,[.raw 2 0x35d7f5f 19 0x130020a34052e0f2c1423021d0619020e140f]⟩,⟨2,0x1f1da,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020135020b04]⟩,⟨2,96270,0x1001001210011,[.raw 2 0x1f7ddf5 19 0xa34052e0f2c1423021d0619020e140f013002]⟩,⟨2,0x1bcf0,0x110110001120,[.raw 2 0x35d7f5f 19 0x131020a34052e0f2c1423021d0619020e140f]⟩,⟨2,75425,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12f0224020b06013502]⟩,⟨2,26788,0x1001001110021,[.raw 2 0x1f7d5fd 19 0xa34052e0f2c1423021d0619020e140f013102]⟩,⟨2,0x1a76f,0x2101111000,[.raw 2 0x3fdd57f 8 0x13502012f020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1117.length) := [(5566,0,0),(10736,0,1),(10353,0,2),(10196,0,3),(11384,0,4),(11014,0,5),(11045,0,6),(10300,0,7),(10728,0,8),(10800,0,9),(10321,0,10),(10585,0,11),(11185,0,12),(0xa5cf9,0,13),(0xf747c,0,35),(0x519c6a,0,36),(0x32776,0,49),(0x1d1f9,0,51),(0x1b3ef7,0,54),(5319,1,1),(10666,1,2),(10995,1,3),(10688,1,4),(10723,1,5),(11057,1,6),(10616,1,7),(10997,1,8),(10788,1,9),(10667,1,10),(10809,1,11),(10637,1,12),(5306,2,2),(10969,2,3),(10932,2,4),(11039,2,5),(10075,2,6),(11626,2,7),(10854,2,8),(10807,2,9),(11787,2,10),(10489,2,11),(9933,2,12),(5650,3,3),(9317,3,4),(10556,3,5),(11254,3,6),(11661,3,7),(11514,3,8),(10989,3,9),(11916,3,10),(10924,3,11),(8962,3,12),(5292,4,4),(11259,4,5),(11921,4,6),(9086,4,7),(10846,4,8),(11213,4,9),(9103,4,10),(10207,4,11),(11913,4,12),(0x562f76,4,36),(0x19cef8,4,45),(0xb5c08,4,54),(5429,5,5),(10408,5,6),(10442,5,7),(10328,5,8),(10711,5,9),(10260,5,10),(10796,5,11),(11824,5,12),(5358,6,6),(10837,6,7),(10604,6,8),(10267,6,9),(10760,6,10),(11156,6,11),(10870,6,12),(5751,7,7),(11080,7,8),(11038,7,9),(11443,7,10),(11311,7,11),(10277,7,12),(0x2bb1b9,7,35),(0x53402,7,51),(0x25667,7,52),(0x2294e3,7,54),(5349,8,8),(10481,8,9),(10985,8,10),(11266,8,11),(10739,8,12),(5305,9,9),(10926,9,10),(10957,9,11),(11090,9,12),(5643,10,10),(11534,10,11),(10546,10,12),(0x2d8394,10,34),(0x603bf,10,50),(5389,11,11),(9654,11,12),(0x4e331,11,53),(5414,12,12),(0x4ff8b,13,50),(0x468a8,14,36),(29636,14,43),(0xb73cc,14,47),(3290,18,43),(10592,18,47),(0x197a3,22,36),(96002,23,51),(0x8e936,25,35),(0x2adaa,25,46),(55316,26,36),(61227,27,36),(0x38860,29,34),(0x25c79,29,45),(2287,31,39),(0x1fc0d,31,51),(60545,32,36),(0x225ca,32,45),(38105,32,48),(81262,32,54),(9793,33,45),(0x102c07,34,46),(0xa2f6b,35,35),(0x1c44b6,35,36),(0x38233,35,44),(0xac8e1,35,46),(0x45da25,35,47),(0x21d55c,35,50),(70746,36,43),(0x22119,36,45),(0x41caa5,36,47),(0xf1ba8,36,48),(97837,36,50),(0x6fd83,40,45),(0x657a7,40,49),(67029,40,52),(64374,40,54),(287,42,43),(39052,42,46),(16335,42,47),(906,43,43),(40183,43,51),(3738,43,52),(28417,43,54),(0x62a53,44,51),(0x12a1a8,44,54),(13714,45,46),(0x23495f,45,47),(0x3750a,45,53),(21473,46,48),(0x4a636,46,54),(98206,47,47),(0x36694,47,51),(42572,47,52),(0xbd759,47,54),(0x378b9,48,51),(0x9cc1c,49,50),(0xc0294,50,52),(0xfae56,50,54),(0x3722e,51,51),(0x1b1ee,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(646,![1,-8,23,0,-40,-3,22,-19,7,11,-22,6,17]),(1421,![3,5,16,38,17,-24,-23,0,-21,-19,-14,28,40]),(13153,![1,4,0,1,-1,1,-1,0,-1,-2,-1,-3,0]),(1016,![20,-1,-16,-39,40,16,6,-35,-10,0,-35,-19,34]),(2237,![11,13,-31,21,11,-21,40,-14,16,-13,-12,16,-18])]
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
theorem conclusion : AffineWireTree.Solves t1117 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1117

namespace W113Vega13.C04.N1119
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1119.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2e6048531f301d3686dcce6,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c020a3605350532052f052d0a23021d021b0218040e1415]⟩,⟨2,0x209d4f50218c824d28e76e6,0x100100111200,[.raw 2 0x37df57f 8 0x13202012f020604]⟩,⟨2,0xf99127ea31baeab7cd4f20,0x1110012000111,[.raw 2 0x15f7fd5 8 0x136020c04013502]⟩,⟨2,0x306c7e4a0401f5523ddbd4,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12f0224020b06013502]⟩,⟨2,0x39dab229f62620034528116,0x110012000111,[.raw 2 0x35f7fd5 13 0x136020135012e012c01250209]⟩,⟨2,0x2e30a758192b5387813d15e,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020704]⟩,⟨2,0x356423615bb9342f958678c,0x110110001120,[.raw 2 0x35d7f5f 19 0x131020a34052e0f2c1423021d0619020e140f]⟩,⟨2,0x7f6fdd220f34c56eaac0f6,0x1000210111100,[.raw 2 0x1ff755f 8 0x12c020704013402]⟩,⟨2,0x13036954c95c032bbe2d244,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020135020b04]⟩,⟨2,0x4f989c6f19891cae8f6064e,0x110100201100,[.raw 2 0x35dff5f 24 0x1370203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x12fd01c1149c8c629964260,0x1100111200,[.raw 2 0x3f5f57f 12 0x1350132012f060136020c04]⟩,⟨2,0x493ebf866289933149006c8,0x110100102100,[.raw 2 0x35df7df 8 0x13702012e020704]⟩,⟨2,0xc94969e2149b2e114cbad2,0x1001102111000,[.raw 2 0x1f5f57f 13 0x135012e012c01250209013602]⟩,⟨2,0x20147cda54a8c8048704182,0x1001011012011,[.raw 2 0x1f75df5 8 0x12e020704013702]⟩,⟨2,0x26c85cb091b64d16820274,0x1001011010211,[.raw 2 0x1f75df5 19 0xa36052e052c021d02190418020e0a0f013702]⟩,⟨2,0x55a5751f9cf77a39a68ca4,0x1102111000,[.raw 2 0x3f5f57f 8 0x135020136020c04]⟩,⟨2,0x76c6387a8d7774c6ffe1a2,0x2101111000,[.raw 2 0x3fdd57f 8 0x13502012f020b04]⟩,⟨2,0xc50f08772c4091595c0e9e,0x1001001110021,[.raw 2 0x1f7d5fd 19 0xa34052e0f2c1423021d0619020e140f013102]⟩,⟨2,0x1a6996c4280cf1f4955a4f8,0x111201000011,[.raw 2 0x357dff5 8 0x13402012c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1119.length) := [(0x179e7658de81565383f08b8,0,41),(0x1ea572ba9fc4a7dbfacdc84,13,18),(0x4906f1a0bebf2ed0e639ee,13,44),(0x4f12824a8545b4b7424f856,13,46),(0x6600a76cefdef049fe17fe8,13,47),(0x34d82caa2672d1e7e10806c,14,14),(0x103b42329b674195dbd8a002,15,44),(0x1d5002808371c3644e0541e,15,46),(0x1178ce65950568326b30dfa,16,44),(0x312f44fd15d70cb20a2c094,16,46),(0x394d6d9558c7c2327f65590,17,46),(0x7a6e58ef9676b24873935ba,17,55),(0x27ea49a91826ca5072145c,18,18),(0xbf22585eb3bafbe14fef90,18,29),(0x40ed2c3a33be23dc0351b6,18,43),(0xeb35b04dabdb1871fddecfa,18,46),(0x58d473258306003e250e86e,18,50),(0x319c77a64c4c00efa06acd8,18,55),(0x405769edb382c0a615ac8e0,19,46),(0x46983b7af1e99b304ece7cc,20,45),(0x266481a220f1f654f0c19c4,22,23),(0x1a5e7fa3b8fd99ef73cc110,22,31),(0xa762079f7912edede6814e4,23,25),(0xa7d20db13756907d774b90,23,28),(0xc1f51b72d97a92b3254326,23,45),(0x37ad06e4a8ddd7307a87fd6,23,48),(0x1eb27ffe983fbdd1e38a792,23,54),(0x3c93f1a228ba5421f5fc3de,24,45),(0x1f02e5fb93fe503a8255da,24,48),(0x1908304878f3681aa165d86,24,49),(0x7a99cbfea7c80f5bd41b1be,24,55),(0x64fd4ab54fa632b362cfbc,25,25),(0x1324a37dd010f9d34f3a8b2,25,43),(0xbadfd323bb0a3b279d2d4e0,25,53),(0x43a47c1870be16287aded14,26,36),(0x4832185aabdd37661978866,26,46),(0xac38b4dc49e439bb95068fe,26,47),(0x2b715bfe8a6e2b2e604d2d4,26,51),(0x50e932ff6f7b78c3ebdbf4,27,29),(0x34699f62223bf82eebacac0,27,52),(0x3655a165f2b2551d14a54ec,27,53),(0x35d95756165510258a4f7f8,28,29),(0x823ec32f81597258580b19c,28,36),(0x41f185ae19928807d2ef78e,28,49),(0x16608bedfbda6afadf09e,29,41),(0x2945ed65093b032bceab90c,29,45),(0x28baddac25d463d51a510e4,29,50),(0x5c7a5115b5d4f0517db6ab2,30,47),(0x2a8f024caaf9baa9c67e054,31,31),(0x1da6fc223850f7c8bf46050,31,45),(0x45b827733cae4a7cc62020e,31,48),(0xe43e3f8aeac80462d8f0de,31,49),(0x394380abd00373c1d61ee78,31,51),(0x111738c95cd05b8aacaebe8,32,36),(0xb8623faac613f635342b00e,32,46),(0xe2c8d3f2d515305c8990e5c,33,49),(0x11c4a05641e5afee2f82b7e,33,55),(0xffa1aaf65861b6820e0372,36,38),(0x2727b847fb03eddd7351f4,38,47),(0x4962c59cb91aaa405905bb,38,49),(0xc6707ad13c39d3179cd4f5,38,55),(0x4c1d9c33f5f4e47cbae7f,39,43),(0xc5ec2813b0a941ae36f24e,39,47),(0xc015f82cf8f7c18f42b214,39,50),(0x6ba843d371f4201859465f,40,41),(0xb6aab64ddb2760e5e3358d,41,44),(0x4fc2932d1d586c646837f6,41,55),(0xb0f60ad7825126a8d0e7d,42,43),(0x45a8fa00a8c6ddb18ae03e,42,53),(0x906658faea6a995bd042a8,42,54),(0x3e0e172301d9feb5e0640,43,43),(0x1dd40c3c44d292098ddc12,43,52),(0xd0e7d7c89d39ea694016a8e,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1119 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1119

namespace W113Vega13.C04.N1120
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1120.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,72749,0x100100111200,[.raw 2 0x37df57f 25 0x1320205370a360a350a330a2f052e052c021d0215060e1915]⟩,⟨2,0x1be27,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c020a3605350532052f052d0a23021d021b0218040e1415]⟩,⟨2,0x32644,0x100100121100,[.raw 2 0x37df75f 8 0x132020137020a04]⟩,⟨2,0x18974,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020135020b04]⟩,⟨2,11797,0x110100121100,[.raw 2 0x35df75f 8 0x132020a04013702]⟩,⟨2,58097,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1360222020c06013502]⟩,⟨2,12175,0x110012000111,[.raw 2 0x35f7fd5 13 0x136020135012e012c01250209]⟩,⟨2,89841,0x110110001120,[.raw 2 0x35d7f5f 19 0x131020a34052e0f2c1423021d0619020e140f]⟩,⟨2,5385,0x1110012000111,[.raw 2 0x15f7fd5 8 0x136020c04013502]⟩,⟨2,46227,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12f0224020b06013502]⟩,⟨2,35215,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13702013002]⟩,⟨2,0x1e008,0x1001102111000,[.raw 2 0x1f5f57f 13 0x135012e012c01250209013602]⟩,⟨2,81749,0x101201010011,[.raw 2 0x377ddf5 10 0x1370134013206013302]⟩,⟨2,1491,0x1102111000,[.raw 2 0x3f5f57f 8 0x135020136020c04]⟩,⟨2,41042,0x2101111000,[.raw 2 0x3fdd57f 8 0x13502012f020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1120.length) := [(10806,0,0),(21578,0,1),(21671,0,2),(21152,0,3),(21314,0,4),(21444,0,5),(21455,0,6),(21552,0,7),(21507,0,8),(21605,0,9),(21620,0,10),(21718,0,11),(21598,0,12),(31750,0,16),(0x1f0519,0,34),(0x12abe3,0,36),(1458,0,37),(0x25f7d3,0,49),(0x92844,0,52),(10565,1,1),(20779,1,2),(21574,1,3),(22252,1,4),(21402,1,5),(21389,1,6),(21756,1,7),(21414,1,8),(21586,1,9),(21358,1,10),(21244,1,11),(21288,1,12),(10601,2,2),(22205,2,3),(22425,2,4),(20907,2,5),(21158,2,6),(21013,2,7),(21228,2,8),(21522,2,9),(21613,2,10),(22343,2,11),(21729,2,12),(11405,3,3),(21406,3,4),(21510,3,5),(21633,3,6),(20560,3,7),(21491,3,8),(21219,3,9),(21382,3,10),(21808,3,11),(21696,3,12),(0xdf788,3,49),(10748,4,4),(21098,4,5),(21127,4,6),(21186,4,7),(21285,4,8),(21219,4,9),(21692,4,10),(21624,4,11),(21368,4,12),(0x27f233,4,36),(11131,5,5),(22071,5,6),(22058,5,7),(21874,5,8),(21592,5,9),(21299,5,10),(20712,5,11),(21375,5,12),(10961,6,6),(21786,6,7),(21812,6,8),(21586,6,9),(21352,6,10),(21055,6,11),(21488,6,12),(11245,7,7),(21721,7,8),(21620,7,9),(21450,7,10),(20564,7,11),(21196,7,12),(0x1e859,7,35),(0x3a766,7,46),(10850,8,8),(21601,8,9),(21460,8,10),(21242,8,11),(21532,8,12),(10799,9,9),(21538,9,10),(21530,9,11),(21548,9,12),(10936,10,10),(21976,10,11),(21702,10,12),(0x191028,10,34),(0x2f4bc4,10,36),(85160,10,45),(11574,11,11),(22116,11,12),(11354,11,43),(0x22eb52,11,46),(0x527e1,11,47),(10901,12,12),(0x1ba596,12,46),(45255,12,47),(0x2e1cd0,12,50),(0x76d8b,13,34),(25391,13,36),(0x358d7,13,45),(0x2d4e9,13,46),(22715,16,47),(4900,18,43),(26021,21,34),(0x681dc,24,35),(0x9852a,25,34),(0x47fe4,25,35),(0xad3fb,28,34),(0x398f7,29,34),(38008,29,36),(0x38bb0,29,45),(0x1a5a7,32,48),(0xfa54a,34,36),(0x264785,34,46),(0x120978,34,51),(28468,34,52),(5845,34,54),(17314,35,36),(0x1da2c,35,40),(0x13ccbd,35,44),(0x252ecc,35,47),(0x47382,35,51),(73719,35,55),(0x1de9d,36,36),(0x64026,36,40),(0x9a974,36,45),(0x4acb1,36,46),(0x16df9a,36,55),(1361,39,43),(21726,39,47),(257,42,43),(986,43,43),(36634,43,48),(17059,43,52),(93884,44,45),(0xc3ca3,44,49),(0xd1527,44,50),(28652,45,46),(0x28f66,45,47),(0x325b2,45,54),(0x27405,46,46),(0xd2531,46,55),(0x11f1af,48,49),(58513,48,52),(0x22c79,49,50),(0x72551,50,50),(0x4b203,50,52),(0xb38ff,51,51),(0xd1866,51,55),(0xbe468,52,54),(0xe625e,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(511,![2,4,15,-1,-40,8,12,-14,2,8,-26,8,8]),(331,![3,-10,18,20,10,-21,-12,-28,-7,-2,11,40,14]),(3021,![7,19,15,-40,-4,-17,-15,7,-9,2,5,8,-3])]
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
theorem conclusion : AffineWireTree.Solves t1120 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1120

namespace W113Vega13.C04.N1122
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1122.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x46ab7b107c4956c77ccc,0x1110010000112,[.raw 2 0x15f7fd7 8 0x134020c04012802]⟩,⟨2,0xfbc2ef6b972916454c,0x110010000112,[.raw 2 0x35f7fd7 25 0x13402052f0a2e0a2c0a2805250a24021c0217021504121e15]⟩,⟨2,0x2f61bedfb32a18d04c2c,0x210010000111,[.raw 2 0x3df7fd5 10 0x134020132012e012506]⟩,⟨2,0x15119569219029c4df24,0x1211011000011,[.raw 2 0x1d75ff5 10 0x134012e012506013202]⟩,⟨2,0x52c85fbb2388dfeb0f02,0x100100111200,[.raw 2 0x37df57f 8 0x13202012f020604]⟩,⟨2,0xcca3e216d2684a64b10,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020534052d0220021d02190218020d0a0f]⟩,⟨2,0x73dcb91f4a9896f01d4,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c020134012e012506]⟩,⟨2,0x15a047d388fe7e7c6272,0x111001020011,[.raw 2 0x357dff5 10 0x133020a04012c020704]⟩,⟨2,0x513c62b3940427b67fc,0x100101111200,[.raw 2 0x37dd57f 8 0x132020604012f02]⟩,⟨2,0x2f8d1036f8fa1e413d94,0x101001020011,[.raw 2 0x377dff5 10 0x13302012c020a020706]⟩,⟨2,0x207e95a7f1b2af0a70d2,0x201001010011,[.raw 2 0x3f7ddf5 8 0x133020130020c04]⟩,⟨2,0xf3247eddf3cd3cd5fc6,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x133020c04013002]⟩,⟨2,0x1316f6c250e4cfb7e5a2,0x1201101111000,[.raw 2 0x1f5d57f 10 0x132012e012506013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1122.length) := [(0x663503c4e3981cbfa79c,10,18),(0x100a170b98dd077844a48,10,23),(0x80e49f2d09c9e525d448,10,28),(0x13eb8417d88bcba56ac,10,31),(0x15f47f59c21b5e201b14,12,43),(0xee9f43a6a978265f2b0,13,40),(0x257fcfd7e4ba17bc09c8,13,52),(0x139910cdaed0f5f2fee,14,39),(0x49bd68f40c1f25b07944,15,36),(0x55fc8ad0ed4449eda69c,16,36),(0xe2779630c3d2b7f33f8,16,46),(0x73bdeed5f59bd9280ba2,16,52),(0x9babae530192e6914894,18,36),(0x12b69b10bf8e07736b2,18,43),(0xe612a1003b1f32a718dc,18,46),(0x297df64c80917bae2ef6,19,44),(0x2b0b6e01d35465fffe3c,19,46),(0x8a0e4a51159b0142132e,20,40),(0x4f20784d1d0e25956d40,20,45),(0x378646dce7bbfa6736c4,20,52),(0x6f7a26dfe16473dcb46,21,39),(0x8d9cc80f2d6cfbeebfa,21,47),(0x4c0394886223d3f3d34,22,22),(0x1eeb5dd2da96309349ec,22,25),(0x7278f36d238358f97f4,23,23),(0x375cb4778979e564e4c2,23,47),(0x345a8e8b68018d160018,23,48),(0x4e0505c8b99e9910189c,25,40),(0x230d4ea864d0f79f9328,25,45),(0x21eda0cdc6909210e048,25,47),(0x1f271e931ccb1d9c7cc6,25,48),(0x6969405a03f2afc0f0b8,26,36),(0x1e283dd1fccc1d7595e0,26,46),(0xb7776759e1e090db5874,27,36),(0x1ff3a7d449b584f8ebe4,28,29),(0xbbcc49a3a029f79fc2c,28,32),(0xdfd92cb5018c435c6c34,28,35),(0xd5e691b5559702f2a358,28,36),(0x6fcb2bd7337dfc0ba7fc,28,46),(0x6ce33155658438665c6c,28,49),(0x8b476983f8445d80e44,29,32),(0x955a53299f662add9ce8,29,35),(0x85241ab7c2204dd39f4,29,39),(0x17daf76b6afb40a65ab2,29,48),(0x92c2de0a2ec8b635598,29,50),(0xd1151e4df071fe354d56,29,51),(0x196c2eab4fda675ba9dc,31,36),(0x554abff14ac0a5424f8a,31,45),(0x8702e8f96b4f414424c,31,49),(0x940475263bce0cab49c,32,32),(0x575c57bb2ee22dbcc0,32,38),(0xaaf2ea5f69ae2fd68678,32,48),(0x1e81931c5a4fb962fdd8,32,49),(0x384ce2352960dc86ff30,32,50),(0x24459b691efca53c080a,32,51),(0x8a430152d446d550de00,33,52),(0x15c130de16da671e0ee,35,39),(0xa7561c79d0c9ccdc87a,36,41),(0x68984d78c9c249c4751,37,43),(0x4ac4396d7bec215b083,38,44),(0x7610d808a554a622e6,39,42),(0x1087ee12eb106c81651,39,43),(0xeb31e1a2e4c77482af1,39,44),(0x129c7b37ccbf9d82b5af,39,46),(0x61f65d587699ef69cb3,39,47),(0xaa07b98b1ec5181908,39,51),(0x17600a79efb87cdaee9d,40,41),(0x5525415b00dff57602e,41,44),(0x12da7cfa9abd5d68316,41,48),(0x341635144c56731b7e8,41,52),(0x190382f10ee6c5f19a5,42,46),(0xa167d9ff6caaaea0fa2,43,46),(0xec5206f86a0820a364e,43,52),(0x184c98c6b6fd0a8f21e91,44,50),(0x132c4f618af8c15aae80,44,51),(0x11cf7c25f6d58d4d19639,46,50),(0x1daae942f639814bf041,46,51),(0x4bf05f6e770f1dc7050d,47,47),(0x1fc09054a53ff36c2008,47,52)]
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
theorem conclusion : AffineWireTree.Solves t1122 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1122

namespace W113Vega13.C04.N1124
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1124.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xf80a42d23525bdede7e,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020133020a020706]⟩,⟨2,0x5769f0e9491ea1effca,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c0201330130012f020608]⟩,⟨2,0x1d93e43a5f4a5ad65f14,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13502012802]⟩,⟨2,0xc78922cf17785c4890c,0x100100111200,[.raw 2 0x37df57f 8 0x13202012f020604]⟩,⟨2,0x68fd873b2bc2d31148c,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1350201340133013006]⟩,⟨2,0xc12a4575d1f3577c934,0x101001010021,[.raw 2 0x377ddfd 14 0x1330201340131012f022402230a]⟩,⟨2,0x360d983fadcdb8454f8,0x100101111200,[.raw 2 0x37dd57f 8 0x132020604012f02]⟩,⟨2,0x30e35a61dfd696ecd48,0x111001020011,[.raw 2 0x357dff5 10 0x133020a04012c020704]⟩,⟨2,0xc0fb84e18d34fab3c38,0x1201001010011,[.raw 2 0x1f7ddf5 15 0x1350233012e012c0125020b013002]⟩,⟨2,0xa6927ba34378bb5418,0x1001001110021,[.raw 2 0x1f7d5fd 14 0x1340133012f022402230a013102]⟩,⟨2,0x3ecb2821e0520a58f80,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x1340133012f022402230a013002]⟩,⟨2,0x52f5bc43c05a0468e90,0x1001201111000,[.raw 2 0x1f7d57f 12 0x1340201330130012f022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1124.length) := [(0x110a7eb35d9696aeccc0,10,23),(0xbae97a76938894ea3774,10,40),(0x3f3474911005f2171ef8,10,45),(0xeb8b2308683c5b7ab0f0,10,48),(0xc5c06a9e3ccaf755ee3c,10,51),(0xce7a8e46da74b10ba8,15,35),(0x20a8a510618542bd601c,16,40),(0xbef3041d50287dadd58,18,35),(0x13dd9d7be475ace0f54,18,43),(0x3889d13964d4d910ddf0,18,46),(0xf981834a5971e24a370,20,35),(0x32ef9f4e867182ad7c,20,40),(0x7acae1feb0687636c8,21,39),(0x57b14ad962a219dbd30,21,52),(0x4f60f5ff0562b328300,22,22),(0x3687fbd791e1e22f5c0,22,25),(0x2af797eb6d691bc37980,22,36),(0xde4b490bd90bb3f1dbc,22,45),(0xc2158dfcdcd277d0ba4,22,46),(0x1b25bbafcceac5794e8c,22,47),(0x1cbf151c44393f51350,23,23),(0x2f684331648e48b34d8,23,25),(0xeaa84ca7058bca6c114,23,47),(0x119a133ab031c0fe5510,24,35),(0x11b5c8cd94a5da1b2de0,24,44),(0x1b26090be80fea068294,24,46),(0x20d9d871e555d97d2338,25,36),(0x69303d7f6629e249ca0,25,46),(0xe322126cb2a7c30b070,25,47),(0x1927cae33395fb08e428,26,36),(0x1f654fd71044096f52f8,27,36),(0x93a26eab504ece628,28,29),(0x1ce1482c744e00a3fea0,28,34),(0x2e90af1d555976d396a8,28,35),(0x212e2bcdbd5d38be5744,28,49),(0x25ed89fcd6fe9f17eb84,28,51),(0x1d5e7597dcfa6b62ef0,29,29),(0x4914820df7375419990,29,35),(0xdcbf13c7034ea7c5c68,29,36),(0x166695678b3679065860,29,51),(0x85d79a0e7f446b683f0,31,36),(0x51b9af6d740874eb78,31,39),(0x4f424d61c95018c4744,31,49),(0x2e354047207ccdd3310,32,32),(0x18a2ad6a48981db37ce0,32,48),(0xbb3155e2f6c131cc420,32,49),(0xa22fc8faf3617098c0,32,50),(0x13014d3628291e6e8ec4,32,51),(0x492ab086ca1a2397128,32,53),(0x11114ad8f5b7555567a0,34,40),(0x206a0940f0c0002d160,35,41),(0x1a5a2f4048327d2fa298,35,46),(0x635fa3164daa3ae4ba98,36,40),(0x26d8d83af7fb0ebc598,36,41),(0xab6869798dfb356774,36,43),(0xb6cfc3288fde4b5158e8,36,45),(0xa92332d69ff08bc1ba78,36,48),(0x5507718bfe11a6663a4,36,49),(0x20d9e3991416633741b4,37,47),(0x15d05e70cbc88a4db79,38,44),(0x13469f245cab64c4048,39,40),(0x32864f23e0ebb6b2c,39,42),(0x80025c977c17700570,39,43),(0x4305a1b52459a8463e6,39,47),(0x5dd280eed25580fba84,40,41),(0x32efff3e89ddcbfbfdf4,40,49),(0x3702b0292bdb3c83de9c,40,52),(0xe2ad448e1561b70e42,41,45),(0x9719daaecb1fd45420,42,46),(0xb02c304ae69ddb95da,43,46),(0x9542add3786da04dff0,43,53),(0x18eb8cbdedd1c311e582,44,44),(0x3c69e1b36660b79a2ef5,44,50),(0x32b0b03bb9fa4a961e5f,44,51),(0x71443706ce590cf0ef39,44,53),(0x24ee0700733d51b3a440,45,45),(0x3b371c2c28c1bf5ef0ec,46,51),(0x1664e3ae88f793111b30,46,53),(0x175d9807926c3001eef4,50,53),(0x4a4ef86005290b994de8,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1124 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1124

namespace W113Vega13.C04.N1125
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1125.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x29686,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020133020a020706]⟩,⟨2,0x1edbc,0x100100111200,[.raw 2 0x37df57f 8 0x13202012f020604]⟩,⟨2,17265,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040133020a04]⟩,⟨2,5711,0x210110101100,[.raw 2 0x3dd775f 8 0x130020133020c04]⟩,⟨2,82205,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12f020b04013502]⟩,⟨2,18810,0x111001020011,[.raw 2 0x357dff5 10 0x133020a04012c020704]⟩,⟨2,19715,0x110110001120,[.raw 2 0x35d7f5f 14 0x1310201340133012f022402230a]⟩,⟨2,0x1952c,0x101001010021,[.raw 2 0x377ddfd 14 0x1330201340131012f022402230a]⟩,⟨2,0x190cc,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x133020c04013002]⟩,⟨2,78872,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12f0224020b06013502]⟩,⟨2,41567,0x110210000111,[.raw 2 0x35f7fd5 12 0x1330130012f022408013402]⟩,⟨2,63391,0x1012010000111,[.raw 2 0x1df7fd5 17 0x12f020135013401330232012d0125030d]⟩,⟨2,57045,0x1001201111000,[.raw 2 0x1f7d57f 12 0x1340201330130012f022408]⟩,⟨2,59702,0x2101111000,[.raw 2 0x3fdd57f 8 0x13502012f020b04]⟩,⟨2,21144,0x100101111200,[.raw 2 0x37dd57f 8 0x132020604012f02]⟩,⟨2,32243,0x102101111000,[.raw 2 0x37dd57f 17 0x135013401330232012d0125030d012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1125.length) := [(4766,0,0),(9511,0,1),(10476,0,2),(10929,0,3),(10910,0,4),(11805,0,5),(10093,0,6),(10093,0,7),(10903,0,8),(10877,0,9),(0x6a231,0,10),(10103,0,11),(10089,0,12),(0xd17eb,0,13),(0x44e8de,0,34),(0x1586ef,0,36),(0x22f3c,0,37),(0x2dccca,0,49),(4815,1,1),(10886,1,2),(10987,1,3),(11213,1,4),(11379,1,5),(10100,1,6),(9860,1,7),(10492,1,8),(10479,1,9),(9660,1,10),(10688,1,11),(10334,1,12),(5636,2,2),(10705,2,3),(10865,2,4),(9556,2,5),(10601,2,6),(10360,2,7),(9612,2,8),(9661,2,9),(10268,2,10),(11556,2,11),(11174,2,12),(0x41bd2e,2,36),(5234,3,3),(10364,3,4),(9647,3,5),(10740,3,6),(10817,3,7),(10043,3,8),(10048,3,9),(10723,3,10),(10897,3,11),(11029,3,12),(5126,4,4),(9565,4,5),(10734,4,6),(10683,4,7),(10057,4,8),(10022,4,9),(10767,4,10),(10947,4,11),(10865,4,12),(4952,5,5),(10836,5,6),(11225,5,7),(10987,5,8),(10992,5,9),(11721,5,10),(9822,5,11),(10205,5,12),(5197,6,6),(10392,6,7),(10512,6,8),(10481,6,9),(10172,6,10),(10475,6,11),(10546,6,12),(93572,6,47),(5330,7,7),(10713,7,8),(10720,7,9),(10154,7,10),(10086,7,11),(10562,7,12),(57377,7,36),(5631,8,8),(11267,8,9),(11058,8,10),(9596,8,11),(9878,8,12),(5618,9,9),(11067,9,10),(9655,9,11),(9845,9,12),(5027,10,10),(9960,10,11),(9970,10,12),(0x9cd33,10,34),(0x3158b0,10,48),(0x2bc2a3,10,51),(5798,11,11),(11126,11,12),(5611,12,12),(53162,12,43),(0x42745,12,46),(0x2e4fc,12,47),(0x162066,12,51),(31308,13,28),(0x27526,13,34),(48811,13,45),(0x74daa,18,35),(0x335ea,18,44),(0x6528a,18,46),(0x20f8a,21,36),(17109,21,47),(0x38958,22,47),(19275,23,47),(29032,23,53),(35465,24,46),(396,25,45),(6218,28,36),(19142,29,51),(0x3ac4e,31,36),(3251,31,39),(52363,32,34),(72890,33,36),(0x2b79d5,34,35),(0x4b12ea,34,36),(0x6adce,34,45),(0x16280d,34,46),(0x8557e,34,50),(0x89186,34,51),(0xdc898,35,36),(0x1bcf3,35,37),(0x13e24e,35,45),(0x30f547,35,47),(0x1400c0,35,48),(0x8e5cf,35,49),(0x2560b,36,40),(0x1b778d,36,45),(0x2c38da,36,48),(0xfac0a,36,51),(2363,37,43),(0x21e5c,37,44),(61259,37,46),(2036,39,43),(45156,39,47),(18661,43,48),(0x41e4c,44,48),(0x84292,44,49),(0x3aae3,45,47),(0x9f8fb,45,49),(0x27ec1,46,47),(0x28c61,46,48),(0x2fc4c,47,52),(0x4789e,48,49),(0x6943b,48,53),(0x45974,49,50),(0x49020,51,51),(0x7f290,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(18299,![0,0,2,-1,-4,0,2,-2,1,1,-3,0,0]),(452,![12,-4,-38,-21,-17,30,-4,0,38,38,21,-40,-37]),(32357,![1,-1,-2,1,4,0,-3,2,-2,-2,1,3,2]),(829,![9,-19,-27,7,-9,19,9,40,14,14,4,-35,14]),(0x3a14d,![0,0,4,-1,-1,1,-3,1,-1,-1,0,-3,4]),(1994,![39,36,-8,-20,-21,-40,13,19,-6,-6,30,3,7])]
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
theorem conclusion : AffineWireTree.Solves t1125 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1125

namespace W113Vega13.C04.N1128
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1128.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x39fa23a0476e0d7f29d26,0x1010010000112,[.raw 2 0x1df7fd7 8 0x134020128020b04]⟩,⟨2,0x315224f8f75bb1f4a7950,0x1110010000112,[.raw 2 0x15f7fd7 8 0x134020b04012802]⟩,⟨2,0x4cc39f5ef6433a1a9d282,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020132020b04]⟩,⟨2,0xa1043f104b89b38669c4,0x2100100111100,[.raw 2 0x37df55f 8 0x12c020b04013202]⟩,⟨2,0x1b1fdc31410757bb447de,0x110110201100,[.raw 2 0x35d7f5f 25 0x130021932052e1e2c012b3c230c1d0c19021502130a124115]⟩,⟨2,0x4488d3806e869757756c,0x111011002011,[.raw 2 0x3575ff5 6 0x12d02012c02]⟩,⟨2,0x322007187f8db8a2ee00,0x110110102100,[.raw 2 0x35d77df 6 0x13002012e02]⟩,⟨2,0x975f4d293ae27aa27902,0x10110001120,[.raw 2 0x3dd7f5f 27 0x13302072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x2f79c2f9da797b6da0c56,0x1001001210011,[.raw 2 0x1f7ddf5 25 0x1932052e1e2c012b3c230c1d0c19021502130a124115013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1128.length) := [(0x1c16ab7ebdc01828a7236,0,39),(0x9e3b089d100708b6f258,7,38),(0xfa4b6f7e3e254b24ea54,7,39),(0x2195570278ccc28c547d3e,7,50),(0x4573c4d50c4c77fb18e4c,11,16),(0x41332ee06f4c2fa63ca18,11,20),(0x1e9d3ddfdebd976c9c184,11,22),(0x60f9fd7490d173a462510,11,29),(0xb5d8aeda0ded9059de10,11,43),(0xadebe577d7961f763de,12,43),(0xa45ebb577efc51d6eefc,13,13),(0x3234dbd7de8b0535d3054,13,35),(0x2a49dfb2f15507f2cfa2,13,45),(0x164ee885b30521c5846da,13,52),(0x6d39ad0d1aa332305a4c,14,35),(0x2eeaa31521bef25de090,14,43),(0x303082f6de7a0626fb176,14,52),(0x59e9903386e264f3bdb00,15,34),(0x11293dfb60ec49064988,15,48),(0x274a373bb2a65e415ef74,18,18),(0xef4d761d9d4f95556a9c,18,24),(0x359026be57b3f5e310cb8,18,34),(0x1ac822080a81f1ebb3bfc,18,40),(0xb197b481f320e78ca53e,18,43),(0x181bb5a5e22c609697902,18,44),(0x74a0ce41f398e0f102452,18,46),(0x3e3809381f49168228d76,22,45),(0x63c56c2ab4dc05999d18,23,44),(0x38efd74545960a5702ad0,24,34),(0x56f5cf5ac1db80ebae12,24,39),(0x25e565993aa770c32632,24,41),(0xa9c0438ef63608606b9f0,24,44),(0x208a1b58b7d367f31bb02,24,50),(0x3638e6484eefe7af180ec,24,51),(0x5d491e446991799651e14,24,52),(0x1232f7ad81ad7a8d19534,25,25),(0x7a629c7db8b452c3b160,25,29),(0xb6adc4c461f1b02d6580,25,32),(0x9672b898cc808de949f74,25,35),(0xd6f554b1894692d8b4268,25,46),(0x9885b7a1dc8caf1762,25,50),(0x5816ec25ba3ed632cd5a0,25,52),(0x16011c337dd019818ec20,26,34),(0x3aaba183a1b62bb51b8c0,26,51),(0x58376c2d12d7fc1e2dca2,26,52),(0x48e3a08206a6f79e2318,27,32),(0xbba4fe39d61d79a3a608c,27,35),(0x2915adb3face67f2280a,27,38),(0x28cea63fbbc68553595a,27,44),(0x23b500fbc0d414af68ea6,27,46),(0x4b5754bc21ad436651f78,27,52),(0x52bacae5eacc81c376e66,28,45),(0xde0e669ffce5a1f81ac,29,29),(0x189d9c8e984707e84cc4c,29,31),(0x13ad4714ef609cb202a74,29,36),(0x38b17172561e8830a4e2,29,43),(0x56b199db1953d0883c86e,29,49),(0x1b2ddae4d52ddc5e0feec,31,35),(0x4ed769b0b8e54621d8a0e,31,44),(0x7f1802e93fe4e84187c86,31,46),(0x648990535eeee3951b8a8,31,52),(0x2be88bc5f2845a90147a4,32,37),(0x661d2ece89d17687acefc,32,51),(0x4ef0f378c36623d8916f0,33,34),(0xc340a4048af491eb9110,33,51),(0x7583146d1082ebb56866,35,39),(0xe0e3dc7d352c6fb08e80,36,43),(0x10e2f876d229fd662064e,38,45),(0x12c04c60a4718d3b97a5,38,48),(0x17c050eb81ac360185a3,39,43),(0x44b7a84e59fddd2d654,39,52),(0x1201e65af1d0a9e4c5882,40,40),(0x2711cd3a2cfce03d4626c,40,41),(0x9253462760795a91273f3,40,46),(0x28d799c64e6d3cabc39b6,40,50),(0x17d0f8e675686b12cf6638,40,51),(0x44a44a64979c17dc25e,43,43),(0x1bc46aaa9981bf0bdc98,43,46),(0x12ac0050000c1a9fc4d95,43,50),(0xfc6de8d23b51ef02873d,43,52),(0x2a9d604ba65d8dedec7f0,45,45),(0x5fa4d60a25fd667cf1433,45,46),(0x421baeb6120594276fece,48,51)]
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
theorem conclusion : AffineWireTree.Solves t1128 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1128

namespace W113Vega13.C04.N1130
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1130.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5d8252111d8f8aaa8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020132020b04]⟩,⟨2,0x1a842378202267440,0x2111011000011,[.raw 2 0x3575ff5 8 0x132020b04012c02]⟩,⟨2,0x20c5e45de56445084,0x10110201100,[.raw 2 0x3dd7f5f 29 0x135020704072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x6fc9082ae23dcbe4,0x110110201100,[.raw 2 0x35d7f5f 27 0x130025f350a2e0a2c042b0a23041c2a19041506132412280d7d17]⟩,⟨2,0x1064aeb28d2d08f80,0x1121011010011,[.raw 2 0x1775df5 26 0x429012703261e210a1f1e1a0a160a120a0e7e0d02d415013502]⟩,⟨2,0x8c1c404b4fdb8c78,0x110100201100,[.raw 2 0x35dff5f 26 0x135020b0403290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x30e8655760e160f0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013402]⟩,⟨2,0x2bdcec8b3ea8f778,0x1101011210011,[.raw 2 0x1775df5 31 0x1b430072b0220041e021b061a4a1904134a12020f020e4c0d01c319013502]⟩,⟨2,0xa2b28306e3b0bfb8,0x1121001010011,[.raw 2 0x177ddf5 34 0x1aa35052e0a2c072b0620061d0616021348120210040e01940d01c8190135020704]⟩,⟨2,0x4975fd8df055a100,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404013402]⟩,⟨2,0x1cb47fe39f4396688,0x110110001120,[.raw 2 0x35d7f5f 27 0x131025f350a2e0a2c042b0a23041c2a19041506132412280d7d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1130.length) := [(0xb51c56c4541342028,0,16),(0x1accf2244461219398,0,18),(0xffc2678ab3b5282f8,0,23),(0xacb48cf7c772d410,0,25),(0x14401b43f8326ef04,0,41),(0x1309c9e9ff132e80,0,42),(0xd0c3b998de148940c,0,49),(0x219dd07550d6f625f8,0,50),(0x2179e44d23ab644718,4,51),(0x680e0e3009d4e7260,7,26),(0x143b7779ef2a144240,7,35),(0xe0ce9bccd9db0f7f8,7,45),(0xb3fe0837afbfcfee8,7,53),(0x5f6b6b56759f0f400,11,15),(0x250589d5c81501358,11,16),(0xa1960715694c8d838,11,18),(0x902879866404b1ac8,11,26),(0xd791f55ad446d0398,11,31),(0x26fe5f626fda13c0,13,45),(0x142e66b8e4a7a8050,14,14),(0x182995f524b393a90,14,35),(0x38ac7099d5081320,14,43),(0x9be59f757f38050e8,14,45),(0x4952c57a1e31d69b8,15,45),(0x4192fea4a06866a28,18,24),(0x411f4226cdb6ead10,18,32),(0xd6f9161d04f1abaa,18,43),(0x4bbee77f964c48068,18,46),(0x18303f2906d046c30,18,52),(0x1ea6b89c1e0f90028,23,24),(0x67155f02baecc74e,23,43),(0x203ae1d547968ba98,23,45),(0x17839faea64a315e0,24,24),(0x341ac335c3bb182b0,24,34),(0xac70df95d19cdd300,24,36),(0x2d64c36ccb9224c0,24,43),(0x1068c72124f0e46f8,24,47),(0x943359a1222d9364,24,48),(0x6d4b366dbce44260,24,49),(0xde780623d712bcb50,24,50),(0x6ba8747d107cab224,24,53),(0x20ff16b1d1c118440,25,35),(0x3637212234c4cfb8,25,43),(0x5ccdc42e4e8211808,25,45),(0x2977eb34c5db2c148,27,46),(0x5df3d474bf8d86230,27,53),(0x1293989b034338610,29,31),(0x71b9863a42f25df4,29,40),(0xfcc563d1397d1834,29,52),(0x338b4bc07c2ac9600,31,45),(0x56c73dfebbf54fb30,31,47),(0xd8178ad2a1aed9d08,31,53),(0x36dec12c9229e65a0,32,34),(0xc65facde8ea18b100,32,36),(0x2eaffc7a430861d0,32,42),(0x6c6feaf08a251d5f8,32,45),(0x32d3cbc95117e1d30,32,50),(0x1ac34a0ae52a2144d0,34,44),(0x2a892bd0eda17910,35,42),(0x112347c467a0209020,35,45),(0x58f5de8ebcc979a30,35,47),(0x2256c5b8682ca99af8,35,50),(0x668fc8296ddf728,36,46),(0x19f3770a37e4071c,38,53),(0x3974a7a7c956ce1e0,40,52),(0x9bbb397bb6cb7a4,42,43),(0xe43fcfd6bb57570,43,43),(0xe227e56c5b892355,43,48),(0x4922fcf265ebfdeb,43,53),(0xa1df558c14a57a7c,44,49),(0x18c7f4b5ef973bfbc,46,47),(0x12a98bae5dad807d10,46,49),(0x9b33a835c25706f24,46,50),(0x41c5dc3bd0f289200,46,51),(0xe6af4bd3c7dbe41c,48,48),(0x11c5fdf1cd071210d8,48,53),(0xa0380c17e605fb120,49,49),(0x52186af6021aee498,49,53),(0x66a79ee7e5307ec84,51,53),(0x7dfa9f8e9a7745b88,52,52),(0x8f296a91446b2544,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1130 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1130

namespace W113Vega13.C04.N1133
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1133.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xe8ffbea6e0631accf499c,0x1000210101100,[.raw 2 0x1ff775f 24 0x137020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x1585e72a1a0d2c667127e2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020132020b04]⟩,⟨2,0x942416ff6f56643a599e2,0x1012010000110,[.raw 2 0x1df7fd7 8 0x136020128020b04]⟩,⟨2,0x2933fc4bfa4b1db050e34,0x1112010000110,[.raw 2 0x15f7fd7 8 0x136020b04012802]⟩,⟨2,0x219174436e1db790629ba,0x2111011000011,[.raw 2 0x3575ff5 8 0x132020b04012c02]⟩,⟨2,0x656a59977df70bc921330,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13702482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x2bb19e76ab71b1592368,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13602240223060128020b04]⟩,⟨2,0x3c7da0c034712ecc77e0a,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1360224020b06012802]⟩,⟨2,0x6a869807e447290f96cc2,0x1001001210011,[.raw 2 0x1f7ddf5 25 0x1932052e1e2c012b3c230c1d0c19021502130a124115013002]⟩,⟨2,0x676ffa77ababfbbb35d7e,0x1001201010011,[.raw 2 0x1f7ddf5 17 0xa37052e052c061d0219020e0a0d013002]⟩,⟨2,0x36add8eebbed86867bae0,0x111211000011,[.raw 2 0x3575ff5 21 0xa3705320530052d061d021b02190a0b0f11012c02]⟩,⟨2,0x39a8b15bab713ba9b662a,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1133.length) := [(0x10f07351ca8a09bf96236c,0,16),(0x14f319b83bf355af3cb500,0,21),(0x129727e138bb27cccdb8ac,0,22),(0x43e93a5d107ff9f3f7516,0,39),(0xed67fc5e532e01867ada,0,41),(0x27b0e670630f07288a54a,0,42),(0x1802a655818c11cf8fefe4,11,18),(0x3417b6762d82966cc3799c,13,35),(0x1fc3a1079f361ced11d706,13,45),(0x22fa49cac2dacc436f7bcc,13,47),(0x3aa4347c42faa92226014,14,14),(0x22869651fbc12f910f21c,14,32),(0x43398967b74f700c98da,14,43),(0x9572f3a6c0fe88b469808,14,46),(0x483fb0312e7f182db99a4,15,48),(0xb253078102ebb0da5570,16,43),(0x895823527310206c0d9f0,16,44),(0xf46c457432b51cbd3930,18,18),(0x22989bf549f0b72d6f9d0,18,43),(0x702a746bad21f89c33e62,18,44),(0x134892463d5a4e6b9b9440,18,46),(0xd5d0cde19ab76b1010eae,18,53),(0xde3f738be1057e80320b6,19,46),(0xb0e03c31a2b8a1d20b5b2,21,45),(0x33a0e147465ac1885112,22,43),(0x7c860c2010f3ed7668cf8,22,45),(0xa49ab61df00b432f5e7e6,22,46),(0xc42532922791f4af606c4,23,35),(0x89c03fb36e7d1dcdd340,24,28),(0x60b079eb765a3588cfbd4,24,29),(0x19122d778992a1e1fc2a,24,42),(0x1486f10361a322c3ee96b4,24,50),(0x2787e65c5b46603af9feba,24,55),(0x145ed356c05b83b968a722,25,46),(0xae18af25ba3e938e0d51e,25,47),(0x2034e03a5ad3e0771426ac,26,35),(0xff6aa77d65b3dab999c68,26,46),(0x16089ec191555d2b1c6644,26,55),(0x794e59974f57885b1dc52,27,40),(0xcb29ca431299ceaad147a,27,51),(0x88024b87e1a3ec464f798,28,29),(0x6c0ee7059bed2fafffd0,28,43),(0x150e4747becf55ea6f326,28,51),(0x14eb278bb281e3233e380,29,29),(0x145b342e22ca7e3bdf868,29,32),(0x22b0923136c4bbff35edbc,29,40),(0x1d353a79b0d78f54f722a,29,43),(0x10bf163c3258c616ce9ee0,29,52),(0x175b087e9938dceaf17b0,31,31),(0x3b4976a5563c349679dee0,31,35),(0x344b12e735e35a92c31c,31,43),(0x109c048eec76605e066826,31,46),(0x706dc838e58f023eca0a,32,42),(0x394a10ebad9ca6477a186,32,49),(0x113f4aa7ea17501ca753ae,32,51),(0x404cc4c1855f26224336a,32,54),(0x7d060e992dd70d475f58,33,45),(0x6e77415a8dec364e409c2,35,38),(0x40d50bb14428af1b0aea6,35,39),(0x5f887b9280ff2ee49cda4,35,41),(0x2a7c9fceb4672032357e0,35,42),(0x11404a8483286a5660b44,38,45),(0x10a157a764a747a85d807,38,50),(0x9849ceca2d404374733c,38,51),(0x99fe2883ae93531cc288,38,54),(0x4540b23a151c18b676e4f,38,55),(0x2e7dd6fbc0583b3cde5f,39,43),(0xc60b804c6b5ebee6a93e,39,45),(0x3532c000f5b9a22f425f14,40,40),(0xf0931753dd585e95fe47,40,42),(0x1eac92bf366ac648989a,42,43),(0xc12ea7c61861607d211,42,46),(0x15f0b6947c71c4f56f8e,43,43),(0x38e212452761e73d1c59b,43,47),(0x3bf6ae586dac28f56adfd,43,50),(0x4a810b59b48208dd818c4,45,45),(0x58ff3618bcf321142e838,45,46),(0xec6f6cc8fca7a9942c7d,47,47),(0x12a985acf407d6fe42f765,51,51),(0x1ce4d45264fd61dd03e43f,52,52)]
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
theorem conclusion : AffineWireTree.Solves t1133 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1133

namespace W113Vega13.C04.N1134
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1134.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,47208,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013402]⟩,⟨2,0x48ee7,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020704]⟩,⟨2,708,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013702]⟩,⟨2,52339,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020132020b04]⟩,⟨2,85723,0x2111011000011,[.raw 2 0x3575ff5 8 0x132020b04012c02]⟩,⟨2,36914,0x110110201100,[.raw 2 0x35d7f5f 25 0x130021932052e1e2c012b3c230c1d0c19021502130a124115]⟩,⟨2,73285,0x120110101100,[.raw 2 0x37d775f 10 0x1300201370132012c06]⟩,⟨2,75828,0x1112010000110,[.raw 2 0x15f7fd7 8 0x136020b04012802]⟩,⟨2,23900,0x1021011000011,[.raw 2 0x1f75ff5 10 0x1320201370130012c06]⟩,⟨2,0x1bc87,0x1001001210011,[.raw 2 0x1f7ddf5 25 0x1932052e1e2c012b3c230c1d0c19021502130a124115013002]⟩,⟨2,65917,0x102101111000,[.raw 2 0x37dd57f 6 0x13402012f02]⟩,⟨2,0x1ead2,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1360224020b06012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1134.length) := [(2363,0,0),(3586,0,1),(3555,0,2),(4423,0,3),(3082,0,4),(3397,0,5),(4984,0,6),(2746,0,7),(3290,0,8),(3755,0,9),(2817,0,10),(4892,0,11),(3201,0,12),(0x7cacb,0,18),(2823,0,29),(0x272dd4,0,34),(627,0,39),(0x304f70,0,44),(0x3f93f7,0,50),(0x156684,0,51),(0xd6702,0,52),(0x94f8f,0,54),(2496,1,1),(3291,1,2),(3666,1,3),(3426,1,4),(2456,1,5),(4261,1,6),(2999,1,7),(2762,1,8),(4185,1,9),(3085,1,10),(3507,1,11),(2962,1,12),(2471,2,2),(3914,2,3),(3394,2,4),(4074,2,5),(3192,2,6),(3010,2,7),(3677,2,8),(2761,2,9),(2902,2,10),(2873,2,11),(3468,2,12),(2091,3,3),(2844,3,4),(3236,3,5),(5329,3,6),(3139,3,7),(2765,3,8),(3909,3,9),(2763,3,10),(3210,3,11),(3966,3,12),(1905,4,4),(3818,4,5),(2599,4,6),(3695,4,7),(3649,4,8),(3461,4,9),(3773,4,10),(3554,4,11),(3728,4,12),(2570,5,5),(2432,5,6),(3447,5,7),(4316,5,8),(2651,5,9),(3197,5,10),(3018,5,11),(3606,5,12),(3096,6,6),(2954,6,7),(2723,6,8),(3819,6,9),(2876,6,10),(5740,6,11),(3259,6,12),(2069,7,7),(4038,7,8),(3789,7,9),(4259,7,10),(2692,7,11),(3280,7,12),(58821,7,28),(0x498b43,7,34),(0x1db71f,7,35),(0x29665d,7,44),(0x5f4cff,7,50),(0x2c272e,7,51),(1674,8,8),(3079,8,9),(3742,8,10),(3217,8,11),(4686,8,12),(1682,9,9),(3951,9,10),(5326,9,11),(3648,9,12),(2239,10,10),(2604,10,11),(3679,10,12),(796,11,11),(3228,11,12),(0x23b696,11,45),(0x45d51,11,51),(1179,12,12),(0x1c87c,12,43),(19369,14,43),(0x2bf17,14,51),(12423,16,43),(0x2abf3,18,24),(22469,18,43),(2972,22,43),(0x3b31f,23,44),(67621,24,34),(71691,24,35),(0x27ba1,24,36),(0x27e8b,24,44),(0x2832f,24,50),(0x485c4,24,51),(0x45049,25,46),(7416,29,43),(0xc0615,29,45),(0x87cd4,32,34),(0x1881f,32,36),(84802,32,45),(0x33085,34,35),(0x27d33,34,53),(35247,35,42),(0x23055c,35,45),(0x169977,35,47),(0x6018d,35,48),(0x51975,35,50),(0xcf50f,35,51),(0xc6919,35,53),(0xb9e0e,35,54),(73442,36,43),(0x141e13,36,45),(0x3f6994,36,55),(992,42,43),(275,43,43),(0x2057d,43,44),(37990,43,50),(13818,43,51),(55939,43,54),(0xb7830,44,45),(0x10c06b,44,48),(0x9fa08,45,46),(0xf242b,45,54),(0x51f14,45,55),(92951,46,50),(53085,48,48),(0xcbfc8,48,51),(0x1d794,50,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(43494,![1,0,1,3,0,0,-1,1,-2,-2,0,1,4]),(544,![6,2,8,29,-4,-4,-6,8,-21,-16,-2,5,40]),(690,![40,-10,26,29,-18,13,35,-29,14,-12,-24,34,-25]),(1380,![2,9,-14,11,6,23,8,-17,19,-2,-25,-3,-40]),(413,![6,-8,-1,-23,34,12,-7,-28,-3,7,-39,-34,40]),(412,![1,23,-18,-9,19,-15,-29,19,-20,-36,16,40,33]),(231,![0,3,2,24,8,20,-10,-22,14,-11,-18,40,-30]),(283,![21,28,-18,14,2,-23,40,-20,-34,29,-22,18,9]),(21040,![1,0,-1,0,1,0,1,-2,3,1,-1,-4,-4]),(670,![6,2,-13,0,13,4,12,-16,25,12,-15,-40,-39]),(14,![1,21,-29,-40,23,-12,-30,-1,3,6,16,17,-12]),(156,![18,-22,16,-40,-3,-8,-2,21,21,-29,20,-40,23]),(1037,![2,16,-12,4,-19,-40,33,17,-4,9,20,-2,-8]),(398,![6,8,-12,-16,16,-3,13,-12,-39,31,-21,-28,40])]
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
theorem conclusion : AffineWireTree.Solves t1134 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1134

namespace W113Vega13.C04.N1135
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1135
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1135.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,54130,0x2111011000011,[.raw 2 0x3575ff5 8 0x132020b04012c02]⟩,⟨2,69266,0x2011011000011,[.raw 2 0x3d75ff5 8 0x13202012c020b04]⟩,⟨2,0x66b81,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020132020b04]⟩,⟨2,1862,0x111011002011,[.raw 2 0x3575ff5 6 0x12d02012c02]⟩,⟨2,0x19457,0x110110201100,[.raw 2 0x35d7f5f 25 0x130021932052e1e2c012b3c230c1d0c19021502130a124115]⟩,⟨2,0x2c0d3,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013402]⟩,⟨2,52596,0x102101111000,[.raw 2 0x37dd57f 6 0x13402012f02]⟩,⟨2,32964,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404013402]⟩,⟨2,84498,0x110110001120,[.raw 2 0x35d7f5f 25 0x131021932052e1e2c012b3c230c1d0c19021502130a124115]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1135.length) := [(329,0,0),(3026,0,1),(3675,0,2),(3463,0,3),(4034,0,4),(2338,0,5),(2796,0,6),(2470,0,7),(4318,0,8),(3866,0,9),(1606,0,10),(2232,0,11),(3885,0,12),(0x48bc8f,0,35),(0x527ab5,0,50),(1198,1,1),(4151,1,2),(3097,1,3),(2944,1,4),(2749,1,5),(3162,1,6),(2544,1,7),(3581,1,8),(3730,1,9),(2592,1,10),(2772,1,11),(3505,1,12),(1320,2,2),(1146,2,3),(4065,2,4),(3474,2,5),(1367,2,6),(3679,2,7),(2515,2,8),(1972,2,9),(3723,2,10),(3839,2,11),(3190,2,12),(1806,3,3),(3631,3,4),(3444,3,5),(3659,3,6),(3885,3,7),(3067,3,8),(3072,3,9),(3443,3,10),(2859,3,11),(2606,3,12),(0x2af77,3,48),(836,4,4),(3620,4,5),(4159,4,6),(2772,4,7),(2572,4,8),(3581,4,9),(3290,4,10),(2680,4,11),(2285,4,12),(0x38d3e7,4,34),(0x1d00b4,4,50),(1515,5,5),(1813,5,6),(2581,5,7),(3889,5,8),(3558,5,9),(2791,5,10),(3665,5,11),(4130,5,12),(1915,6,6),(4140,6,7),(3481,6,8),(2064,6,9),(3536,6,10),(4038,6,11),(3893,6,12),(1364,7,7),(3568,7,8),(3663,7,9),(2542,7,10),(2740,7,11),(3367,7,12),(0x24dc87,7,44),(0x23375,7,46),(60408,7,51),(1137,8,8),(2765,8,9),(3867,8,10),(3131,8,11),(2135,8,12),(1190,9,9),(3980,9,10),(3898,9,11),(2962,9,12),(19052,9,43),(1027,10,10),(2378,10,11),(3545,10,12),(919,11,11),(2483,11,12),(0x463148,11,35),(0x2330bb,11,45),(0x1b1e69,11,47),(886,12,12),(0x3b0c3,15,51),(0x3d01e,15,54),(0x7446f,16,54),(0x63d72,18,24),(17744,18,43),(0x843a9,18,54),(0x4b6bc,23,51),(0x1722da,24,34),(3937,24,36),(30434,24,44),(0xe9c83,24,50),(0x1b5af,25,51),(0x966aa,26,51),(0x33df8,27,51),(2899,28,43),(0x2cd9c,28,54),(23378,29,45),(0x5f5b7,29,51),(0xbb361,29,54),(0xcf384,32,34),(0x485a0,32,36),(955,32,42),(0x545ff,32,48),(0x5b520,32,49),(0x12a681,32,50),(0x48e12,32,51),(0x18aa0,32,53),(58674,33,51),(30790,34,43),(0xbd337,34,44),(10507,34,46),(0xc4eb5,34,47),(0x128725,34,54),(1307,35,42),(0x158096,35,45),(0x14134f,35,47),(0x1e49d,35,48),(0x511bc2,35,50),(0x283673,35,53),(0x65a34,36,45),(0xc9315,36,46),(0x37ad1c,36,47),(0x8fc3c,36,54),(17979,37,43),(0x3bf97,37,54),(1930,39,43),(5436,39,47),(12578,40,43),(1572,42,43),(12359,42,46),(0x1ea09,43,44),(750,43,47),(9773,43,48),(0x1841c0,44,48),(0x1c76ef,44,54),(0xb38a4,45,49),(0x5b3ca,45,50),(0xc2830,46,53),(0x1801e1,47,49),(0x1f2d5e,47,50),(0x9c84f,48,48),(81129,51,51),(0xb10f2,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(928,![29,-1,17,18,-15,-16,-15,-10,0,-7,15,40,25]),(668,![2,-26,40,15,-32,5,27,-19,3,25,-10,-17,-7]),(174,![7,4,0,8,2,24,-40,-14,5,20,-4,-7,-6]),(1002,![40,18,-2,-14,-24,25,10,9,-32,-12,21,-4,-34]),(11,![30,-1,-23,0,8,-1,-20,24,-8,-33,37,40,6]),(34211,![1,1,-3,-1,2,3,-3,0,0,0,0,-4,-1]),(831,![1,-3,-40,33,11,-19,31,13,10,3,-3,-12,-5])]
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
theorem conclusion : AffineWireTree.Solves t1135 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1135

namespace W113Vega13.C04.N1138
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1138.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x78f2f75e5eedf6d9c452,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020132020b04]⟩,⟨2,0x809efbacfb402b08d3fe,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13502012802]⟩,⟨2,0x18cb62bf0e2961049bc6,0x1000200111100,[.raw 2 0x1fff55f 21 0x12c020535143405300f2d05250c1d041b04191e11]⟩,⟨2,0xc3fe5138f926ad0b86e,0x2011011000011,[.raw 2 0x3d75ff5 8 0x13202012c020b04]⟩,⟨2,0x61c2d0633f4ad8ede404,0x1000210101100,[.raw 2 0x1ff775f 24 0x134020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x82c51d80c7c796f78c6,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x134021933292b152907b6230a200a1e039a1c0a1a0a1601d20d088115]⟩,⟨2,0x29ce7661d3b37d3c602,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13502012b192801261907]⟩,⟨2,0x1a150116519b02d96220,0x111211000011,[.raw 2 0x3575ff5 21 0x535143405300f2d05250c1d041b04191e11012c02]⟩,⟨2,0x4bcd9e4bdb15c8b72dd6,0x1001001210011,[.raw 2 0x1f7ddf5 27 0xa331e320a2e1e2c012b05283223061d041c0a1908134617013002]⟩,⟨2,0x363789dddd320a8b7b82,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013402]⟩,⟨2,0x20c44bf0c521bad5f3a,0x1001201010011,[.raw 2 0x1f7ddf5 25 0x37340f3319320f2e192c022b201d0a1704120a0d4115013002]⟩,⟨2,0x37631ab4e34ef299320,0x1001001011021,[.raw 2 0x1f7dd7d 11 0x12e021930012b01291907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1138.length) := [(0x1f179466e8b7f7851b4,13,43),(0x608faa5ae8c591091c1e,13,45),(0x5156bd4e0dfb2126e930,13,51),(0xd9859c23db55be920d6,14,43),(0x1edb1d1b434818d6a8a,14,47),(0x650bf818bb0235d0308,14,51),(0x2a07d2cf34aa8354c7a8,14,53),(0x133e0625c46232eb8c84a,15,52),(0x27fefec1be8e50d17ffc,15,53),(0x444c0ed3fb9dd6fe2bd4,16,35),(0x39c8faf47d0c82e91b84,16,40),(0x212af895524a6c51472,16,43),(0x1bdc1ffc1d2f1116d8b8,17,35),(0x4c15a2c5e1e6340d1d00,18,28),(0x1300fc3b6ae5ffc78bac,18,43),(0x5da45455bdb0531574e0,18,44),(0xce92847675e2a9673cda,18,46),(0x5c6fa83efea3780579f4,18,51),(0x33e8a6745b93efd7c56,19,43),(0x5b36d53818ebd203884e,19,53),(0x3d44c72a6568ef2e1130,20,40),(0x4db2521768c34c761d8,20,43),(0x80e04ceab3e2925547d8,21,45),(0xe843eba2821b7fcdf96,21,53),(0x17484d01407614535fc0,22,31),(0x616487d2eb88dc9fa30,22,43),(0x54244ca1e8aa5310251e,22,45),(0x26ac29c518b4ae7f1c0e,22,46),(0x1f302edd30c761f1dfce,22,51),(0x42f6d83126300327abb8,22,52),(0xbb98c255bf37e8246d40,22,53),(0x2cec767aea76b47e13e4,23,40),(0x49fce4117518c0a1955c,23,46),(0x2cc4c2f0154db2ab76d8,24,28),(0x2fcf98e2bd8d517ac710,24,29),(0x85c7e1390bd7f7279a,24,39),(0x8046c015f17086f01b8c,24,50),(0xfaf8a9e05bf90be02098,24,52),(0xd3c620cb95818f5bbec2,25,46),(0xc5fefbc5715bf3013046,25,47),(0x8de2507206d7e7409270,25,50),(0x275a51c8239570d57e14,25,52),(0x1038a4574927a1fbb0e8,26,28),(0x706cb25488ea6a79c450,26,35),(0x57aa51ed9da7fc83b4c6,26,45),(0x6f1190224cbda03faba,26,46),(0x7c5556f9c5bacebbfd48,28,29),(0x2b902d3cddd2bd110aec,28,33),(0x122c46b2b8bc88c34085a,28,45),(0x1f633239096442ec190c,29,29),(0x11c2c41d9a8b671cc882,29,43),(0x16ed00aec61091a5ebf8,29,45),(0xb3177483d2445c07020c,29,48),(0x17484d01407614535fc0,31,32),(0x6c2c1bd0e94cc18ad8c,31,43),(0x8007362515c5f6c95a0e,31,46),(0xa160c3793b3a1e5500aa,31,50),(0x12e616c138325bfbf90,32,41),(0x361a6a3261bef116fe0,32,42),(0x1bba31662d6e258a28b0,32,52),(0x21b82ce5ab447a7f5610,32,53),(0xa3e01e3d300540e9735c,33,35),(0x1266b91b8e6fa32b50ea,33,40),(0x27bda0a243f1c5f1e514,35,38),(0xbdc2fc31f262cacf5f2,35,39),(0x2ebf7aa6b992b78b127c,35,41),(0xfa02b8e23c2604a9516,35,42),(0xd170b770fa7786815bb,38,45),(0xe14ce71c02def0d05b7,38,47),(0x2df6b8e0ea5b9e5b061,38,48),(0x16eea73bc9ca1f716a92,38,52),(0xfb49387128989158188,39,40),(0x1006aacea06519177cb,39,43),(0x3b018b4d7caa98bda716,40,41),(0x70220b590bea785886,42,43),(0x81fefa5f8738504614b,42,53),(0x2fe0f64aa0407281ba1,43,45),(0xa2035a9a99adf2e9f64,43,46),(0x34f96191e2f28b35b187,44,52),(0x5d7ecb4849ed592e51,51,53)]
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
theorem conclusion : AffineWireTree.Solves t1138 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1138

namespace W113Vega13.C04.N1139
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1139.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x15e45878c7dbd169386d24,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020132020b04]⟩,⟨2,0x123fb0aad1edcdde3bc1a8,0x1000210101100,[.raw 2 0x1ff775f 24 0x134020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x14859112b02bdd7f16ec4,0x2111011000011,[.raw 2 0x3575ff5 8 0x132020b04012c02]⟩,⟨2,0x3b525f92b6051acb328e0,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12f020b04013502]⟩,⟨2,0x5b25b6120648d2fd79c80,0x111211000011,[.raw 2 0x3575ff5 28 0x7d341933193232304b2d012b01293c1d141b0a190a0d019617012c02]⟩,⟨2,0x6368f4bdc3c8184e84870,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x134021933292b152907b6230a200a1e039a1c0a1a0a1601d20d088115]⟩,⟨2,0x956cbc1bda8154f32a3cc,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020135020b04]⟩,⟨2,0x36206e746c271cd1c96fc,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013402]⟩,⟨2,0x7ae1b0b4f70d91ef6b81c,0x1001001210011,[.raw 2 0x1f7ddf5 27 0xa331e320a2e1e2c012b05283223061d041c0a1908134617013002]⟩,⟨2,0x81334c3f344b2aba9ac64,0x1001201010011,[.raw 2 0x1f7ddf5 25 0x37340f3319320f2e192c022b201d0a1704120a0d4115013002]⟩,⟨2,0x3c3fd0dfbedccb6e36914,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12f0224020b06013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1139.length) := [(0x6d3daa7232bf6007e3dc0,0,21),(0x45c604b55bc2a9aaac2ed8,0,22),(0x2f2a822e0bb8f4394852f0,0,33),(0x679dd83027f268cc72300,0,39),(0xcfd49bdb20dc58edb0644,0,41),(0x4f3291bc76fefca1a33c,0,42),(0x50e9de77b2da79341880,7,22),(0x25be13c47da77b7619a4d8,11,18),(0x32e1da50c5348c66e854,13,43),(0x17815efc39040cb9f2104c,13,45),(0x216b24d9c41144974f2568,13,47),(0x46d04b67ec46623b4a2a0,13,51),(0x76654fedeb0dd263d4948,14,35),(0x8e4d5eae99de5314b612,14,43),(0x13ae77da3926cf8e196b54,14,45),(0x58bba5cbc660af4c59440,14,46),(0xac7e813472ea953196154,14,47),(0x90426cde688e8c517150,15,52),(0x10c7dba7ef48a96af7f9c,16,43),(0x8e1f57c6c1c32900ac9d4,16,44),(0xe3415ab796b390fafdae,18,43),(0x5564a78c1ee2706b7b438,18,44),(0x30390dec9ff7a35d13a3fc,18,46),(0x38524c269fdb860b8b9fc,18,51),(0xbcfa9da0bea7cbbee612c,19,51),(0xb9490354b25b867a99688,21,35),(0x10041df36ef94b9e4bc4,21,45),(0x7ed6d8aea89fb8cfc1d38,22,31),(0xd8161f653ce886e14f988,22,46),(0x11ddb4585dc1a674c236a8,23,35),(0x5b4f6abb063bca164ff40,24,29),(0x10c2c66932af91752ac1c8,24,50),(0x4001c18ec999c8204db4c0,24,52),(0x2b570ff04494b3cd4ea20,24,53),(0x1a5727c948c34024a2760,25,28),(0x11bb882b5e43a84e66a7b0,25,45),(0x2005b257781adb0175bc20,25,46),(0xfd8a2140d555d33f1d808,25,47),(0xf48bfabcbe57b34a544b0,25,52),(0x1bf6807e0807495abe758,26,28),(0x1fcf5d92bc35ba6dc4a998,26,35),(0x95030724937c6483885ac,26,45),(0xf9453bacc0cc839d52a3c,26,46),(0xba7674cf1dfa861473244,26,50),(0x7b0a3fe39857302798590,26,52),(0x139595b4ac3a1f55905e40,27,53),(0xd71eb32f46cf562d88bb8,28,29),(0x166a056bbad15a1ec4e960,28,49),(0x1cbe644914d9ff728818f8,29,40),(0x2cb2feae0cf5280ea48de,29,43),(0x5664e96b55d205255fffc,29,51),(0x26c47afe027346fb1df5f8,29,53),(0x5597c871049e0100005f8,30,45),(0x9c4a4079e4f02eeee9be0,31,32),(0x122c0d5607a55da2a1f718,31,35),(0x3e280897c2f96c01c24e,31,43),(0x5c817322fbf18d1c1358c,31,46),(0x95487b53f76b4521b3c9c,31,50),(0x11182a81c0f90a2927820c,32,47),(0x7282e37d8df75e34b7728,32,50),(0x3cdb647afbdc077f2c35c,32,52),(0x2cb3ca20b1958f008adbc,33,52),(0x97fe777f1822687c206f0,35,38),(0x308793f4d37707b766298,35,39),(0x7f49980356fafacb1d6b0,35,41),(0x106e1ce5c85481b88fd40,35,42),(0x5f26bddb7836fd2d738e,38,45),(0x663a67b03b194d7fe0b8,38,47),(0x3eec0456388a89e81981a,38,52),(0x3061987088576f8c9acf,39,43),(0xee88b0b640e327f8f352,39,45),(0xd6dc0388829dc0b2592e,40,42),(0x3b136335b5d8c8b166ff,42,43),(0xfaa4e0a8bc422dab99ec,42,46),(0x3f74453b7cd2c855fd218,43,46),(0x22c9e37d121a292b45dcb,43,47),(0x1a509c49ea1534432aae,43,50),(0xf0b55e767467e27e279d,43,52),(0xffaaf6a8e5ad5b14e5ae,45,45),(0x1f3b55b8fedf2b42b72d84,47,47),(0x3e4a6edd52f3736e2525fe,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1139 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1139

namespace W113Vega13.C04.N1143
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1143.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x23e05,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x1de39,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020132020b04]⟩,⟨2,34984,0x111011020011,[.raw 2 0x3575ff5 8 0x134020704012c02]⟩,⟨2,41475,0x110110201100,[.raw 2 0x35d7f5f 33 0x13002193732367d32192e7d2c062b012701fa231420321d64190a133c1202f71b]⟩,⟨2,0x506db,0x110110001120,[.raw 2 0x35d7f5f 33 0x13102193732367d32192e7d2c062b012701fa231420321d64190a133c1202f71b]⟩,⟨2,0x19a37,0x2111011000011,[.raw 2 0x3575ff5 8 0x132020b04012c02]⟩,⟨2,46,0x1020110101100,[.raw 2 0x1fd775f 10 0x1320130012c06013402]⟩,⟨2,54870,0x2011011000011,[.raw 2 0x3d75ff5 8 0x13202012c020b04]⟩,⟨2,97055,0x1021011000011,[.raw 2 0x1f75ff5 11 0x132021937012b01261907]⟩,⟨2,67747,0x1001001210011,[.raw 2 0x1f7ddf5 33 0x193732367d32192e7d2c062b012701fa231420321d64190a133c1202f71b013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1143.length) := [(2233,0,0),(3687,0,1),(3791,0,2),(4264,0,3),(4726,0,4),(5005,0,5),(5570,0,6),(4092,0,7),(5157,0,8),(5262,0,9),(5245,0,10),(4978,0,11),(4266,0,12),(0x199f4c,0,46),(3265,1,1),(6434,1,2),(4301,1,3),(3641,1,4),(4280,1,5),(4187,1,6),(4449,1,7),(4288,1,8),(4381,1,9),(4348,1,10),(4201,1,11),(4333,1,12),(3219,2,2),(4217,2,3),(3671,2,4),(4279,2,5),(4244,2,6),(4297,2,7),(4270,2,8),(4303,2,9),(4280,2,10),(4445,2,11),(4401,2,12),(2427,3,3),(4668,3,4),(4933,3,5),(4687,3,6),(4656,3,7),(4986,3,8),(5198,3,9),(4985,3,10),(4188,3,11),(4268,3,12),(14018,3,43),(0xf517f,3,45),(0x4177a7,3,48),(12416,3,53),(2479,4,4),(4919,4,5),(5245,4,6),(4702,4,7),(4998,4,8),(4976,4,9),(5185,4,10),(4630,4,11),(4532,4,12),(2354,5,5),(4487,5,6),(4851,5,7),(4666,5,8),(4649,5,9),(4517,5,10),(4762,5,11),(4882,5,12),(2351,6,6),(4852,6,7),(4398,6,8),(4122,6,9),(4432,6,10),(5067,6,11),(5176,6,12),(2381,7,7),(4923,7,8),(5084,7,9),(5293,7,10),(3692,7,11),(4002,7,12),(0x8e3342,7,35),(86754,7,40),(0x3769f,7,46),(0x3033f2,7,54),(2292,8,8),(4553,8,9),(4436,8,10),(4821,8,11),(4978,8,12),(2296,9,9),(4221,9,10),(4862,9,11),(5162,9,12),(2318,10,10),(4369,10,11),(4987,10,12),(2978,11,11),(4740,11,12),(93608,11,46),(0x17b00b,11,54),(0x1633d0,11,55),(2063,12,12),(0xaed40,13,45),(17820,13,54),(77142,14,40),(0x64cb8,14,54),(5724,16,43),(93542,16,54),(16027,18,43),(6365,19,43),(0x2076a,19,54),(0x96326,24,36),(0x1e8a7,24,40),(66823,24,45),(48939,24,50),(38620,24,54),(41516,25,54),(86420,26,54),(0xad777,27,35),(0x31ab0,27,40),(0x3dd3e,29,45),(0x21ab2,30,45),(0x5f726,31,54),(97125,32,34),(16798,32,43),(0x5d2e6,32,45),(0x324e3,32,51),(0x2e7c9,32,55),(2188,33,43),(17619,33,54),(0x1fb422,34,44),(0x19f30,35,43),(0x6d66a,35,48),(0x442d68,35,50),(0x37f744,35,51),(0xf2059,35,52),(5365,36,43),(0x1fc160,36,48),(0x529adb,36,52),(0x20f03c,36,53),(0x65efa,36,54),(21649,38,45),(2001,39,43),(37290,39,53),(15347,39,55),(12658,40,43),(0x6f5fb,40,48),(35196,40,51),(0xd6bf8,40,52),(0x75d7d,40,53),(565,43,43),(7107,43,46),(18048,43,55),(0xce840,44,53),(36585,45,45),(82382,45,46),(0x68cd2,45,49),(0xe9068,46,51),(21729,46,53),(94477,48,48),(0xc28c0,48,55),(0x9baad,49,53),(0x110dc4,50,52),(0x64d35,50,53),(0x9f1a1,51,55),(0x67745,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(278,![30,4,-1,31,16,-9,-35,40,-16,-22,-21,-7,31]),(82452,![1,0,0,-2,0,1,0,3,0,0,1,-4,-2]),(76843,![0,2,-4,-4,3,2,-1,-1,-3,-4,3,2,0]),(2304,![1,-5,4,-29,-8,1,26,-39,4,4,-2,40,-5]),(199,![2,-5,-3,-30,19,-12,40,7,-11,-33,35,-33,-14])]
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
theorem conclusion : AffineWireTree.Solves t1143 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1143

namespace W113Vega13.C04.N1144
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1144.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x18717,0x111011000211,[.raw 2 0x3575ff5 29 0x14371435233414331930142f0a2d012b05281423081b1e074619012c02]⟩,⟨2,31770,0x110110201100,[.raw 2 0x35d7f5f 29 0x130020a361e320a2e1e2c012b0528462304200a1d1219081308125a19]⟩,⟨2,52422,0x2011011000011,[.raw 2 0x3d75ff5 8 0x13202012c020b04]⟩,⟨2,46900,0x1021011000011,[.raw 2 0x1f75ff5 10 0x1320201340130012c06]⟩,⟨2,57646,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x2fffb,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020132020b04]⟩,⟨2,51114,0x1001001210011,[.raw 2 0x1f7ddf5 29 0xa361e320a2e1e2c012b0528462304200a1d1219081308125a19013002]⟩,⟨2,0x3a521,0x110110001120,[.raw 2 0x35d7f5f 29 0x131020a361e320a2e1e2c012b0528462304200a1d1219081308125a19]⟩,⟨2,0x36d20,0x1001010100120,[.raw 2 0x1f777df 14 0x13702220401340130012e022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1144.length) := [(13891,0,0),(26555,0,1),(26462,0,2),(27359,0,3),(27761,0,4),(26862,0,5),(26204,0,6),(27987,0,7),(26922,0,8),(26903,0,9),(26954,0,10),(27018,0,11),(27496,0,12),(28512,0,32),(0x3e7b0,0,44),(0x76cf8,0,48),(0x547b5,0,50),(14117,1,1),(28233,1,2),(26622,1,3),(26530,1,4),(26633,1,5),(26703,1,6),(26538,1,7),(26697,1,8),(26612,1,9),(26625,1,10),(26653,1,11),(26537,1,12),(14163,2,2),(26675,2,3),(26361,2,4),(26659,2,5),(26746,2,6),(26381,2,7),(26757,2,8),(26781,2,9),(26394,2,10),(26736,2,11),(26472,2,12),(13629,3,3),(27204,3,4),(27004,3,5),(26691,3,6),(27324,3,7),(27060,3,8),(27136,3,9),(26743,3,10),(27119,3,11),(27223,3,12),(0x240357,3,48),(0x315c8f,3,53),(14005,4,4),(26837,4,5),(26163,4,6),(28186,4,7),(26738,4,8),(26593,4,9),(27369,4,10),(26825,4,11),(27487,4,12),(13563,5,5),(27356,5,6),(26724,5,7),(27130,5,8),(27166,5,9),(27056,5,10),(27118,5,11),(26939,5,12),(14149,6,6),(25799,6,7),(27278,6,8),(27421,6,9),(27202,6,10),(27170,6,11),(26564,6,12),(14253,7,7),(26765,7,8),(26553,7,9),(27239,7,10),(26867,7,11),(27623,7,12),(0x519b8c,7,35),(0x11d58b,7,44),(0x939bb,7,46),(13571,8,8),(27299,8,9),(26804,8,10),(27166,8,11),(26992,8,12),(13726,9,9),(26691,9,10),(27309,9,11),(26942,9,12),(13865,10,10),(26756,10,11),(27076,10,12),(13584,11,11),(27034,11,12),(0xf3323,11,44),(67848,11,46),(0x32b0bd,11,54),(13658,12,12),(0x1b4b9,12,53),(0xe87fc,13,35),(0x4418d,13,36),(61906,13,45),(20587,13,46),(63747,13,54),(72095,16,53),(28113,18,43),(0x3feaa,18,48),(0x7d272,18,51),(11065,18,53),(0xb14c6,24,34),(0xafe75,24,36),(0x8dc3e,24,45),(0x1b6cb,24,46),(0xb7513,24,50),(0x26c0c,25,54),(55395,29,35),(0x26798,29,45),(0x23540,29,54),(0x7cee4,31,54),(0x1f18d,32,53),(0x2896af,34,44),(0x2aa1e1,34,48),(0x580d8,34,55),(0x15c943,35,36),(0x377c0,35,43),(0x82598,35,47),(0xa15c6,35,48),(0x6506de,35,50),(0x3d66bc,35,51),(89436,35,55),(55679,36,43),(0x241d07,36,49),(0x9880d,36,51),(0x4c7db3,36,52),(0x34bc43,36,53),(0x1a4bd8,36,54),(0x19c4fa,36,55),(0x250ce,37,53),(1287,38,45),(1823,39,53),(0x60c95,40,51),(0x7cd21,40,55),(127,43,43),(90828,43,48),(28244,43,51),(27243,43,54),(49289,43,55),(0x91a2d,44,44),(0x1cd69,44,49),(0x944fd,45,45),(0xc5f84,45,51),(0x17dae6,45,52),(0x40d2b,45,53),(0x20a2e,45,54),(0x53692,45,55),(0x5c3c5,46,47),(0x1cf364,46,49),(0xbfffc,47,50),(0x1d3a5f,48,48),(0x6c773,48,55),(0x43d0c,50,52),(0x9b7cd,50,53),(0x68316,50,54),(0x65384,51,54),(0x4c5cb,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(485,![26,-3,-8,8,31,-9,-34,40,-9,-14,5,-6,15]),(78517,![2,0,1,-2,-1,2,0,2,1,1,-1,-4,-4]),(59,![14,2,13,19,-11,-2,-16,-1,11,20,-40,15,4])]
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
theorem conclusion : AffineWireTree.Solves t1144 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1144

namespace W113Vega13.C04.N1148
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1148
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1148.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x8a658,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201360134012f06]⟩,⟨2,40360,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020139020904]⟩,⟨2,10464,0x111011000211,[.raw 2 0x3575ff5 8 0x139020904012c02]⟩,⟨2,0x3129c,0x110011000211,[.raw 2 0x35f5ff5 8 0x13902012c020904]⟩,⟨2,92614,0x1020110101100,[.raw 2 0x1fd775f 10 0x1320130012c06013402]⟩,⟨2,88317,0x110110001120,[.raw 2 0x35d7f5f 28 0x1310255383c33192e322c032b0a282c1d061c541914151e1202a717]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1148.length) := [(996,0,0),(2173,0,1),(2237,0,2),(2227,0,3),(1733,0,4),(1739,0,5),(1582,0,6),(2136,0,7),(2422,0,8),(1902,0,9),(1616,0,10),(1617,0,11),(1834,0,12),(0xaaaff,0,40),(0xe3f33,0,45),(907,1,1),(1916,1,2),(1704,1,3),(1670,1,4),(2184,1,5),(2213,1,6),(2533,1,7),(1515,1,8),(1635,1,9),(1941,1,10),(1548,1,11),(2197,1,12),(1147,2,2),(1622,2,3),(1612,2,4),(1702,2,5),(1959,2,6),(1151,2,7),(1957,2,8),(2413,2,9),(2125,2,10),(2388,2,11),(1905,2,12),(0x16bae8,2,56),(765,3,3),(2156,3,4),(2126,3,5),(2195,3,6),(1413,3,7),(1707,3,8),(1871,3,9),(2459,3,10),(2220,3,11),(2025,3,12),(0x2f169e,3,50),(1073,4,4),(2274,4,5),(2085,4,6),(2723,4,7),(1693,4,8),(1617,4,9),(1793,4,10),(1594,4,11),(2115,4,12),(877,5,5),(1764,5,6),(1903,5,7),(2240,5,8),(1889,5,9),(1941,5,10),(1968,5,11),(1669,5,12),(843,6,6),(1882,6,7),(2245,6,8),(1958,6,9),(1802,6,10),(1987,6,11),(1738,6,12),(714,7,7),(2196,7,8),(1176,7,9),(2890,7,10),(1875,7,11),(1590,7,12),(0x1f52dc,7,34),(823,8,8),(1838,8,9),(1892,8,10),(1729,8,11),(2242,8,12),(1279,9,9),(1896,9,10),(2515,9,11),(2084,9,12),(646,10,10),(1457,10,11),(2000,10,12),(1142,11,11),(2113,11,12),(0x14e464,11,56),(859,12,12),(0x36c5e,13,45),(52283,13,56),(0x36202,15,45),(36639,17,40),(0x18f468,18,35),(14228,18,43),(94684,18,45),(0x337fc,23,45),(0x1a2954,24,34),(0xab9f6,24,40),(0xc26cc,24,44),(0x2b8bc,24,45),(66761,24,48),(0xe7829,24,56),(0x18bf9,26,56),(8422,28,43),(63342,28,45),(0x28ac3,28,54),(0xaee92,28,55),(0xb1dba,29,35),(0xa6d20,29,40),(4506,29,43),(0x118a12,29,46),(0x16bed5,29,48),(43567,31,45),(0x6fe56,32,40),(0x27de5,32,55),(0x5d756,32,56),(0x42972,34,34),(0x395219,34,35),(0xe8511,34,45),(0x74f43,34,49),(0x11c977,34,50),(0xce9c3,34,52),(0x131b05,34,54),(0x8349ae,35,36),(0x303a31,35,50),(0x1ca97c,35,55),(0x464e92,35,56),(36348,36,43),(0x25e958,36,52),(0x17973c,36,53),(4028,39,44),(8360,39,48),(5268,40,43),(0x6418f,40,48),(0xe64ef,40,49),(0x7bbae,40,52),(0x8b210,40,53),(0x17def8,40,57),(32567,41,45),(36491,43,50),(0x256bc,43,55),(81329,43,56),(0x71537,44,49),(0x27ac33,44,55),(0x764ec,45,46),(57893,45,50),(0x89051,46,48),(0x91fef,46,54),(0xc6975,46,56),(0x83607,47,54),(0x9bf9e,47,56),(0x171efb,48,49),(0x15de59,48,50),(0x140f0f,48,55),(0x84756,51,56),(0x145c2c,52,55),(0x8253e,52,56),(0x19e81c,53,55),(0x231898,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23807,![0,1,-4,0,3,0,-1,4,0,-4,2,-4,0]),(105,![5,13,-37,-1,32,5,-7,40,4,-38,24,-36,-4]),(0x3f6e1,![1,-3,-1,2,1,1,0,2,-2,0,-1,1,4]),(785,![4,-18,29,3,-18,-10,-9,-28,0,40,-3,20,8]),(317,![32,-36,-8,-36,-10,32,33,-6,-40,-9,22,2,28]),(1675,![40,12,14,-11,-22,-8,-6,2,20,-9,-3,-22,-1]),(3369,![6,17,-13,-19,18,-7,-5,-40,11,-7,31,14,-12]),(0x1afcc,![0,4,0,1,-1,-3,0,0,-4,0,1,0,3])]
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
theorem conclusion : AffineWireTree.Solves t1148 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1148

namespace W113Vega13.C04.N1149
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1149.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x75b9cb9c8ea580e58c5570da,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201360134012f06]⟩,⟨2,0x7e26ff13e5a6fd6f3ab7e4d6,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201330132013106]⟩,⟨2,0x35574fa77396100e94e6f33a,0x120100111100,[.raw 2 0x37df55f 10 0x1340130012c06013202]⟩,⟨2,0x2e4e6b2c3f855dd1458fa00a,0x110110201100,[.raw 2 0x35d7f5f 28 0x1300255383c33192e322c032b0a282c1d061c541914151e1202a717]⟩,⟨2,0x2d6a3863611a64442605c3b4,0x1020110101100,[.raw 2 0x1fd775f 10 0x1320130012c06013402]⟩,⟨2,0x6b8d70e9b29dc9b9f65872bc,0x1001010101120,[.raw 2 0x1f7775f 38 0x29339323802933701af3202c52d162b022703c22328190182181416140e058a190134022404]⟩,⟨2,0x5f6bac7b3d861864ca9171a4,0x110211000111,[.raw 2 0x35f5fd5 11 0x1935012b01291907013902]⟩,⟨2,0x194d35790add271f1a3a888,0x1001200111000,[.raw 2 0x1f7f57f 11 0x139021935012b01291907]⟩,⟨2,0xac4c3fa007ec16c67efd052,0x121001010011,[.raw 2 0x377ddf5 10 0x1340201320130012c06]⟩,⟨2,0x21f0830b309b1b0bf46bbdfe,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x55383c33192e322c032b0a282c1d061c541914151e1202a717013002]⟩,⟨2,0x11a49aa98630a06816beb570,0x1021001010011,[.raw 2 0x1f7ddf5 10 0x1340132012c06013002]⟩,⟨2,0x1c1f2867f3aa7ec8e371d9c0,0x1001001012011,[.raw 2 0x1f7ddf5 6 0x12e02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1149.length) := [(0x85ef557721b668e105a18ed4,0,15),(0x40864a8fc474bb8f1a1f5600,0,16),(0x8e1ecb57b4928fc963583ef4,0,26),(0x10e9ab4a8e8d42eab76c2992,0,41),(0x13b49c4a8b45989341ec3fb22,13,45),(0x2c941aebd91ba9574065cdde,13,46),(0x194109104c3f04ef1b96241e,14,45),(0x5946522d340e50e68c8c035a,14,51),(0x97124012c5389f1276608f66,14,56),(0x4eb7cda5c0361ad5d78dbe58,16,35),(0xc2545d3082241cbf0643cf2e,16,53),(0x62659aeff76e216df0d663d8,17,56),(0x2a9674504d99244ec658bfba,17,57),(0x78534e7f57bcb14212762b0,18,43),(0x7a4bcd7daf7a3dd71b59982,18,44),(0xe647de1c22a3cb298525c2e,18,46),(0x7ca70ff6d9cf7049dd535bf4,18,51),(0x150e5ecee69e8d3f428b580a,18,56),(0xee0d994e68884c2ff9adda50,20,35),(0x57ddc8b5d57cdd6f4d4d459a,21,45),(0x14e02c7c7f3732c5b2f75040,21,50),(0x93d5e487c9bdffc67b847a16,22,53),(0x9b612d12b681cac6a50f0144,22,55),(0x45cbc95bfa963022c0186a16,22,56),(0x596b5469e32781749f627bb8,23,40),(0x1fbea174a8422b28153718d48,24,34),(0x49a6b819f3633df4f71b30a8,24,36),(0x14e1c6558122ae2993c82db6,24,56),(0x44284a313fcb5c816f2aafa4,25,25),(0x4d8799de40c5ad12c9608c0e,25,45),(0x9815ed171743d8d299725216,25,47),(0x4353697bc9400064c4b01ce8,25,53),(0x10b08b78d7405af2c8f173e94,26,35),(0x2370b8d8f364ab4013a22d9dc,26,36),(0x7e71ee6feb44cb774a715f5a,26,45),(0x486fc685d42046e8e0458a54,26,46),(0x68f6f379c35cfc1ebcafa608,26,55),(0xafc2d8ebb8c5b879dd48999e,26,56),(0xaa2db6d06b36702fbafa72,27,45),(0xd19c41e2951848be4c74230c,28,36),(0x1522d3100613bf488d36a19a,28,55),(0x2a0cae269b7414df93362c6e,28,57),(0x60403ae65a2dc4c36d324134,29,29),(0x213973c54022ceaf1c6c918,29,43),(0x313141ed96aa0e396ef8e99e,30,40),(0x70d5a2cb82e7dfd8599fa534,31,53),(0xda98f342da01b7c491fabc50,32,36),(0xc6e6ff80cd4238d79ffdba0e,32,55),(0x4724f7929ec6547dbd3ea842,33,55),(0xe364788c541db2dbd226cb2,34,38),(0xdde2f73e00dcd5908e869de,35,38),(0x36007963e1cb789a27074c16,35,39),(0xccfac0d64baac7949466328,35,41),(0x1dad322725fec42d068ed8e4,36,38),(0x4724d3cb9d40a30cce3f0b1c,36,43),(0x5a362993afb0242ca6d71eb,38,45),(0x3224061ad2bdb532c6e73a0f,38,57),(0x11cbacf6ddc87b9d8cecea6,39,43),(0x1c9c038926eb02222c1bebf1,39,53),(0x1df2c3b69f31e72002f263c1,39,57),(0x1e450eb320d91c07c217c74b8,40,40),(0x74c29956ba839808c98dcc8,40,42),(0x1561d87e9f98696c78627aba,40,43),(0x22c7a0122cf0a00e2d16590,41,47),(0x664dbea2cdb9530eb2ac971,41,53),(0x1b23232184086c2fd1a0ef5,42,43),(0x2464a77705b1daea1fe5e28,42,47),(0x3727c06cb019aa5beb5aa6d,42,53),(0xcf045383a0b268c6aab65e4,42,57),(0x132159d394e5bad92e8d176,43,43),(0xd7c750b4c1acec9b2cc5df6,43,45),(0x15ed5748d85dec1345025454,43,50),(0x1c695b6c7a93eefa5da006c,43,54),(0x150ffdf66a02a36926cf0518,43,55),(0x1c3589c2a21c8d13ad34881b,43,57),(0xa88e9da28d33926589ad7cdf,46,46),(0xd0eed64aaaeba8dfb9211600,46,51),(0xd64bbfbe264b0ed24af83e8b,47,55),(0x16b111243c8a72e761f1a5fb1,51,55),(0x466619083cb1c617d432843f,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1149 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1149

namespace W113Vega13.C04.N1152
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1152.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x9056e57f18b60d2f54d9dc98,0x1110010000112,[.raw 2 0x15f7fd7 8 0x13a020b04012802]⟩,⟨2,0x68fc0a5702e763894129f3a4,0x1010010000112,[.raw 2 0x1df7fd7 30 0x13a021939323832362830322d062b32281422381c061a0613501202bb19]⟩,⟨2,0x466c23f29a62f8a759cb39cc,0x1010020000111,[.raw 2 0x1dfffd5 8 0x13a020136020904]⟩,⟨2,0xc9d8033a6ab4c7da188ee72,0x1021011000011,[.raw 2 0x1f75ff5 10 0x1320201340130012c06]⟩,⟨2,0x3204aad192fb650107d8ca94,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c0205390531052d0220021d0219040d0f0f]⟩,⟨2,0x4b82e535acb25ace1c542c4c,0x1000100111200,[.raw 2 0x1fdf57f 26 0x12c0228390f34282d012b0820081e021c101b200e020d018c15]⟩,⟨2,0x32a3750a00a79cede032b9d8,0x1000200111100,[.raw 2 0x1fff55f 37 0x12c0201c8387d37643603a9320293314b3001962d032b0d2a01962801c82201aa1d06a019]⟩,⟨2,0x1b1c9deedaa5d1bd53533424,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020132020b04]⟩,⟨2,0x42357962f8edd033c06b86a0,0x100102111100,[.raw 2 0x37df55f 32 0xf390a38143755361e3519330a2e0f2c062b0a28342018120c1101e61b013202]⟩,⟨2,0x350564c6d23bb489fddfc5b4,0x2100100111100,[.raw 2 0x37df55f 8 0x12c020b04013202]⟩,⟨2,0x11ec545cbef126f1a5fa676c,0x111211000011,[.raw 2 0x3575ff5 37 0x1c8387d37643603a9320293314b3001962d032b0d2a01962801c82201aa1d06a019012c02]⟩,⟨2,0xfc676c169e4b3a7c799a4ec,0x1020110101100,[.raw 2 0x1fd775f 10 0x1320130012c06013402]⟩,⟨2,0x43513be94532d8f48ff46d0,0x1000110121100,[.raw 2 0x1fd775f 19 0x143a1436142c012b08180a170a0f410f013402]⟩,⟨2,0x47d902c49bb41fdb75f4ae40,0x121001010011,[.raw 2 0x377ddf5 10 0x1340201320130012c06]⟩,⟨2,0x6a10f2d7eaeed37334085b2,0x1000110101120,[.raw 2 0x1fd775f 39 0x2ac3701c83603db32019631642e01fa2c112b7d28022701c82403f4220a180a14048d1b013402]⟩,⟨2,0x773fee25b28578e8c03bedf2,0x1001001210011,[.raw 2 0x1f7ddf5 27 0xa331e320a2e1e2c012b05283223061d041c0a1908134617013002]⟩,⟨2,0x390ccf833ae9a10b5053a1d8,0x1001001011021,[.raw 2 0x1f7dd7d 11 0x12e021930012b01291907]⟩,⟨2,0x22189a79ebb1a20220844d0,0x110110102100,[.raw 2 0x35d77df 6 0x13002012e02]⟩,⟨2,0x3957caf111cf52e70a63a066,0x210110001110,[.raw 2 0x3dd7f57 6 0x13102013302]⟩,⟨2,0x11b71318e8137e7f39ed0996,0x2010110001110,[.raw 2 0x3dd7f57 10 0x1320131012c06013302]⟩,⟨2,0x5e300711df9d311c3836cdc,0x110120001110,[.raw 2 0x35dff57 15 0x131020139013601330232012c020b]⟩,⟨2,0x18c060b1aa03122d199beb00,0x111001020011,[.raw 2 0x357dff5 19 0x13402143a1436142c012b08180a170a0f410f]⟩,⟨2,0x611293e2c2d101e8a5779e4,0x1010020101110,[.raw 2 0x1dff757 12 0x1320131012c022308013802]⟩,⟨2,0x2fb8ee0a41f1b07fde39864,0x111011001021,[.raw 2 0x3575f7d 11 0x12d02192c012b01291907]⟩,⟨2,0x1873644486d2b33e3b191c7e,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13402013702]⟩,⟨2,0x1a221509959363068ce04718,0x1101001110002,[.raw 2 0x177d5ff 10 0x13302013a0131012806]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1152.length) := [(0x73a63c7cced3d0c400fd376a,13,51),(0xd60b1a5bf0030e8e4b3b866,14,43),(0x116b9ebf53dfa89866bdbdc04,15,55),(0x1804151fd5bbeae458a45664,16,18),(0x1bc9d00825b79a9f1bfbfc26,16,51),(0x4703cf77c2f5aeb9ac87744a,16,55),(0xcc89f5d0f038b7634b46420c,18,18),(0x138e854b09be08ba5180716a,18,43),(0x338592401090289c47ef9e98,18,44),(0x1600f0c07e53d877b4d815c8,18,46),(0x31c1778d34151549f8a52ba,19,43),(0x2ca67c2c2f96a65499dc6ed4,19,46),(0x78a11d0789255635ec18fbae,20,40),(0xae42544781fc24e390bb9614,20,48),(0x4ed06a2413e81e72c5b4968c,20,54),(0x88dad9a1071fcd1a616fccde,20,57),(0x102967d40b00e48322349dc8,21,45),(0x494058b6134017b158674884,21,54),(0x246319cb69cc6550fa069750,22,45),(0x599cc518dd995260713b99c,22,54),(0x15006785ef100c48d56d9e04,23,40),(0xea86490e16a0fd2763f348c,24,32),(0xcc6f4f49746cca3fa43797cc,25,46),(0x13b9c2e97c939f3cdf6131c6c,25,50),(0x1b2272a44aab7bbaa4c92d4a8,26,46),(0xd7df1e9df5031af9c8ad6b84,26,58),(0x146ad33a846e8106292d83b0a,27,50),(0x19a861df313c12ab25bc5b58,28,28),(0x6b86cfddd20dc17803c50e74,28,30),(0x195805451d6e853c0cbd339a,28,54),(0x637851273741692f14a17b14,29,29),(0x7a6cb4f986430e53e7cdbd8,29,32),(0xbf9a9dc2bcebaf18c9873c6,29,43),(0xf09dc8f975eb87434fd8ec4a,29,45),(0x45546010bab546940f3dec76,29,54),(0xbe1f8208946e31ff323132a,32,43),(0x23d0de53785677e2f5458d42,32,57),(0xa3b29fbc9384592bcfaf5d1a,33,45),(0x14053692468185ef883c13ea,33,54),(0x19585c7028cf59747e83810,34,38),(0x3239094156d73e7ab0ad2f1c,34,42),(0x385d29ecab1b7e7ef877c8c,35,38),(0x1ac1c9f83931f5fe81e0b9e0,35,41),(0x11dd696c51e9cd4691e5f240,38,40),(0x88e13432a1965e3e4d9d579,38,45),(0x6d1aadee5bbb972d9cf44e7,38,48),(0x122b67714baadfd060c3d4ef,38,55),(0x6e3f0042b5069cd37b265b0,39,40),(0xbb8f1d4b6f720a853682d,39,42),(0x3ddc5dd7074b445056115ef,39,43),(0x6f9f67538ebf7fbda94e751,39,45),(0x251d90b7de3206fa608cd258,39,50),(0x10a748b5636839cc707ab46f,39,57),(0x462e89e244d06704717caea7,40,41),(0x15343bf697ab748e815cfc,41,43),(0xc79c03a26c8196448cbc48f,41,51),(0xddbcd684c102c4eea643f94,41,57),(0x3d0d8a1972c8e7a7b37e33,41,58),(0x28b63cdf2325c89b00b1d7d,42,43),(0xb96152d97686a64ea0f173c,42,49),(0x1592087b581aab126d487a65,42,58),(0x1a3ffa97e4b9b293654c2fdf,43,44),(0x167553065ed8309455b0ec27,43,51),(0x24dded968f470ca7ce137a06,43,55),(0x1d8017cfa5ef7322117403ea,43,58)]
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
theorem conclusion : AffineWireTree.Solves t1152 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1152

namespace W113Vega13.C04.N1153
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1153
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1153.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,65588,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c0205390531052d0220021d0219040d0f0f]⟩,⟨2,0x2bf44,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020132020b04]⟩,⟨2,62158,0x1000100111200,[.raw 2 0x1fdf57f 26 0x12c0228390f34282d012b0820081e021c101b200e020d018c15]⟩,⟨2,0x2f5cd,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013a02]⟩,⟨2,10094,0x1020110101100,[.raw 2 0x1fd775f 10 0x1320130012c06013402]⟩,⟨2,43924,0x121001010011,[.raw 2 0x377ddf5 10 0x1340201320130012c06]⟩,⟨2,0x18ea2,0x102101111000,[.raw 2 0x37dd57f 6 0x13a02012f02]⟩,⟨2,47701,0x1010010200111,[.raw 2 0x1df7fd5 10 0x12f0224022306013a02]⟩,⟨2,11715,0x1021001010011,[.raw 2 0x1f7ddf5 10 0x1340132012c06013002]⟩,⟨2,0x22484,0x1001001210011,[.raw 2 0x1f7ddf5 27 0xa331e320a2e1e2c012b05283223061d041c0a1908134617013002]⟩,⟨2,0x22bed,0x110120001110,[.raw 2 0x35dff57 15 0x131020139013601330232012c020b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1153.length) := [(7308,0,0),(15632,0,1),(15334,0,2),(15146,0,3),(15529,0,4),(15477,0,5),(15599,0,6),(15649,0,7),(15162,0,8),(15606,0,9),(14752,0,10),(14690,0,11),(14727,0,12),(0x2b977,0,44),(0x1fe2e6,0,49),(27878,0,50),(6855,1,1),(14004,1,2),(15374,1,3),(16493,1,4),(15565,1,5),(15795,1,6),(16137,1,7),(15243,1,8),(15751,1,9),(15808,1,10),(15526,1,11),(15429,1,12),(6605,2,2),(16116,2,3),(16257,2,4),(15728,2,5),(15761,2,6),(16321,2,7),(15830,2,8),(16141,2,9),(15588,2,10),(15434,2,11),(15267,2,12),(7267,3,3),(15233,3,4),(15248,3,5),(15259,3,6),(15203,3,7),(15273,3,8),(15254,3,9),(15306,3,10),(14966,3,11),(14999,3,12),(0x2bf9c0,3,44),(6738,4,4),(15402,4,5),(15210,4,6),(14082,4,7),(16057,4,8),(15211,4,9),(15125,4,10),(15443,4,11),(15492,4,12),(7435,5,5),(14559,5,6),(15502,5,7),(15633,5,8),(15122,5,9),(15799,5,10),(15278,5,11),(15324,5,12),(6954,6,6),(15626,6,7),(16358,6,8),(15203,6,9),(16213,6,10),(15122,6,11),(15168,6,12),(7032,7,7),(15116,7,8),(14924,7,9),(14971,7,10),(15753,7,11),(15810,7,12),(6693,8,8),(14813,8,9),(14542,8,10),(15668,8,11),(15732,8,12),(7408,9,9),(15354,9,10),(15644,9,11),(15708,9,12),(7161,10,10),(15166,10,11),(15165,10,12),(7305,11,11),(14601,11,12),(0x150a8b,11,34),(0xd4a53,11,55),(7305,12,12),(0x29687,12,43),(0x1e8bf,13,35),(95186,13,50),(4246,14,43),(38684,18,49),(0x3544a,25,46),(0x1a31f,28,36),(6405,28,43),(20302,28,49),(0x2c130,28,57),(0xf8ba2,29,36),(6859,29,43),(0x2f196,29,45),(92959,29,55),(4234,32,43),(0x2ac0a1,34,35),(0x149294,34,44),(0x18c2a,34,45),(60752,34,48),(0x205d67,34,52),(0x8bd0b,34,53),(0xb5073,34,57),(0x49e67f,35,36),(0x2899b7,35,47),(23256,35,49),(0x584000,35,50),(0x12fc16,35,55),(0xf1f51,35,57),(0x11d542,36,40),(0x4a63d1,36,44),(0x1073ec,36,46),(0x3da797,36,50),(0xef610,36,51),(0xb0ffa,36,52),(0xab91f,36,57),(0x2aa87,40,46),(0x1b7b6,40,49),(50803,40,57),(2295,43,43),(26206,43,47),(1603,43,48),(5446,43,49),(23735,43,50),(3833,43,53),(6004,43,55),(0xed417,44,45),(0x1ce015,44,47),(0x6c28f,44,48),(0x33373,44,50),(0x112b69,44,57),(0x1135b6,45,52),(0x1bd85b,46,50),(0x1db649,46,51),(0x2252f,46,55),(63315,46,56),(0x1f915,46,57),(0xfb1f8,46,58),(0x285acb,47,50),(0x1bf88,47,53),(0x11d759,49,50),(0xa7086,49,53),(0x972a9,49,55),(0xde540,50,52),(0x1699c8,50,53),(0x20379c,50,57),(46754,54,54),(47014,54,55),(0x56055,55,55),(0x6c936,55,58),(0x977c9,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(518,![34,-18,15,5,40,-25,-25,10,-31,-31,34,30,32]),(203,![19,19,23,1,-40,2,2,-38,4,-12,0,19,20]),(1480,![1,14,-28,40,-1,1,-2,5,3,2,-5,12,12]),(827,![6,5,-1,-1,-10,-15,-34,8,40,5,24,-7,-7])]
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
theorem conclusion : AffineWireTree.Solves t1153 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1153

namespace W113Vega13.C04.N1155
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1155.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xe7ab47d79f9021666d2f647a6,0x1110010000112,[.raw 2 0x15f7fd7 8 0x13a020b04012802]⟩,⟨2,0x9d4d5fc6cb18b9d4b6b814044,0x2010010000111,[.raw 2 0x3df7fd5 23 0x13a023239193619343233012b01270a1c1e180a126413]⟩,⟨2,0x45a50283688be846f6934103c,0x1010020000111,[.raw 2 0x1dfffd5 8 0x13a020136020904]⟩,⟨2,0x87edd34000f129224e252a82a,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c02143805340a300a2f0f2d012b0a230420021c0415080e2d17]⟩,⟨2,0x5fa629cd1f04978a461e983b8,0x1000200111100,[.raw 2 0x1fff55f 38 0x12c027d3904d83801af3606873205bc31643002c52d042b222a02c52804d82202841d0def19]⟩,⟨2,0x943c9be998e50fd225d4820fe,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020132020b04]⟩,⟨2,0x2014b24ba73fb739f77db51a6,0x1021011000011,[.raw 2 0x1f75ff5 10 0x1320201340130012c06]⟩,⟨2,0x5ab3a9056b806b2cf8b8eece,0x111211000011,[.raw 2 0x3575ff5 38 0x7d3904d83801af3606873205bc31643002c52d042b222a02c52804d82202841d0def19012c02]⟩,⟨2,0x3c06e221ad0210f5b3cda9e52,0x1010010101120,[.raw 2 0x1df775f 38 0x1320131012c0223085a3902a2380f3623312d2e0f2d102b0f2801d222761d20195812048d19]⟩,⟨2,0x3cf0638c56322a7979dcd66ce,0x111001020011,[.raw 2 0x357dff5 19 0x13402143a1436142c012b08180a170a0f410f]⟩,⟨2,0x259289f6337f7828ee8c8e916,0x100102111100,[.raw 2 0x37df55f 27 0x5380a3723360f351433052e032b05281a2006180c126417013202]⟩,⟨2,0x6ef68d698df72a350bd95859a,0x121001010011,[.raw 2 0x377ddf5 10 0x1340201320130012c06]⟩,⟨2,0x28f13b48674f9d360b825fbf8,0x110210101100,[.raw 2 0x35f775f 32 0x13002233a2d393c385a32052e5a2c042b14281422241d10190e181a1201911b]⟩,⟨2,0x2ad179bc40f0fa03c125b43a0,0x101201010011,[.raw 2 0x377ddf5 36 0x5a3902a2380f3623312d2e0f2d102b0f2801d222761d20195812048d1901320130012c06]⟩,⟨2,0x144320fc38ff6bf56985ef798,0x110120001110,[.raw 2 0x35dff57 12 0x1310201380132012c022308]⟩,⟨2,0x100c04d03e70dc2678a6b1672,0x100101211100,[.raw 2 0x37ddd5f 29 0x5380a3723360f351433052e032b05281a2006180c1264170132022204]⟩,⟨2,0x17dd8464f64c977b460c0425a,0x110110001120,[.raw 2 0x35d7f5f 27 0x1310214392d332332052e2d2c032b1422061d141c221904167317]⟩,⟨2,0x25231ec9e49084bf160f38afe,0x100110121100,[.raw 2 0x37d775f 16 0x1380131012c02230801340132012c06]⟩,⟨2,0x9fa4cc7adfac42093ebfb8c7a,0x1001001210011,[.raw 2 0x1f7ddf5 27 0x14392d332332052e2d2c032b1422061d141c221904167317013002]⟩,⟨2,0x31ae93cfe10ae0dab2336993a,0x1001001011021,[.raw 2 0x1f7dd7d 11 0x12e021930012b01291907]⟩,⟨2,0x2593c243ff6222a37e17edc20,0x210110001110,[.raw 2 0x3dd7f57 6 0x13102013302]⟩,⟨2,0x3c1eb78f7ead3df72f2d69b4,0x1010020101110,[.raw 2 0x1dff757 12 0x1320131012c022308013802]⟩,⟨2,0x1c6af1bbee93ec7f6f1009bd0,0x1101001110002,[.raw 2 0x177d5ff 10 0x13302013a0131012806]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1155.length) := [(0x34e1488400ca7301fc409b834,13,46),(0x12cd626791cbfbf95faf78583c,13,51),(0x83984d9616393a6a4c297a4e,14,43),(0x141b89085b49f4c1f53a1709c,14,57),(0x15a0c484dca0293a9a14afbb6a,15,55),(0x5e67242e8476ef26109812e4,16,43),(0x1bbc08849f83d064d9df48adc,17,43),(0x14728adcbb24f214daae410498,18,18),(0x258770243770c54eb6722c65c,18,43),(0xf8e3e403e359a9e9568c13ee8,18,57),(0x1215ed01a3daf10108dc261a8,19,46),(0x29c5828b8c07b5488d9442332,20,40),(0x11b0f0587b27cfd3ccd3380878,20,48),(0x1835f4de5ba541ebb93d8445a4,21,45),(0x138a1b6260c40aa8b3d97a8d4,22,22),(0x46154b32263419e247b7e276,22,43),(0xb3b234cb6539ddc1fac23c796,22,45),(0x3676557519776e6332cafce28,23,23),(0x68f7d1f5d4cfb5b4e23fb75a8,23,24),(0xafe1e1865e3626ee58f1f760,23,25),(0xad086e3829cd4c570c55a7dc,24,42),(0x177356d86d5aa072bb461f09a0,25,46),(0xea2cc9d1d4ac116b6ce1617c,25,50),(0x1fc4626fe42d4376da96801c3e,26,46),(0x17486bf32cb6e834d23dfd862,26,57),(0xd5410a30afa79efd2d2e6d74a,27,50),(0x1681f77f9dd1e3098dcedea2c,28,28),(0x7541d9148ef6ffdd191c74a8,28,30),(0x2b917640b58ade84c1ade99b8,28,31),(0xf4b7ab3456a5dccf163f5af52,28,54),(0xbe9ca368d186685370d587de0,29,29),(0xf8ecfd33d768219545f69c0,29,43),(0xebe260cc5171aeffbcb14af34,29,45),(0x27b5a1059a360e5fa44b31b62,29,54),(0xa0c3ed312566cd3b92b6bbc04,29,56),(0x2c078421ade1a736f7f859f88,30,58),(0x15de196c2e0070ec918cb4104,31,32),(0x4cd03f23497a5dac97a34a1fe,32,49),(0x17e6a5ecb79f3ad102a3670af4,33,45),(0x6db20f0540de52b2b0e317d8,34,38),(0x1345557547ab603e5d8cab45c,34,42),(0x12f782d302f3237ea54c91cf0,35,38),(0x39e349d37383dda0256b38d84,35,39),(0x41fded1a89c8d5d01b2ae1a98,35,41),(0x4270e09fac8da1b5eeeec95a2,35,42),(0x172c02fb12511affee5f251ef,38,40),(0x56f638b3a8a4b9d8feb8442,38,43),(0xdf08a37bb161d0e0fe7fb0cd,38,48),(0xd4c3da3608405efd2b64ec21,38,54),(0x605ddcad7d28c6f730354b11,38,55),(0x266d6c12119f8c84980b4525,38,56),(0x105dad61d818e9d105650d9a1,39,40),(0x2118ab1f2746bdd06edcc8ad,39,43),(0xd969df0390d6131c8a3b771,39,45),(0x2a5c858793c0a62b2b2f56f40,39,50),(0x3fac0d7f881a04ac5f362a353,39,56),(0x8f702ab4bb9443c81b501b106,40,41),(0x1744dda5648444409f921e6a,41,43),(0x1dcf16c24fc07103a31b5b41f,41,51),(0x90e729e999b1147f05944250,41,56),(0x53f0e1a5141ddf4f2b340af33,41,58),(0x572279c29d4462c4c773714b,42,43),(0xd426d16ba5dc514375153fa0,42,49),(0x163b87656c6d54292d60b68,42,50),(0x1223cbad13443bfbb6e5a427,42,54),(0x197fbbaaba3c137b4df1274c,42,57),(0x82259e9a903d325668f86af2,42,58),(0x25436390221b39d796d683613,43,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1155 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1155

namespace W113Vega13.C04.N1156
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1156
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1156.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x622cb626ce88a5fd8,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c02143805340a300a2f0f2d012b0a230420021c0415080e2d17]⟩,⟨2,0x6ad266438b7ef6c84,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0xcb4cd08cd8311708c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020132020b04]⟩,⟨2,0x45f52559bbd42cb74,0x121001010011,[.raw 2 0x377ddf5 10 0x1340201320130012c06]⟩,⟨2,0xd11fd8c0747a8f150,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013a02]⟩,⟨2,0xb814bc687a099a3b0,0x110120001110,[.raw 2 0x35dff57 12 0x1310201380132012c022308]⟩,⟨2,0x4184d352889d8f964,0x1001001210011,[.raw 2 0x1f7ddf5 27 0x14392d332332052e2d2c032b1422061d141c221904167317013002]⟩,⟨2,0x2b280a0b52e8cb360,0x101101010021,[.raw 2 0x375ddfd 38 0x5a3902a2380f3623312d2e0f2d102b0f2801d222761d20195812048d1901320131012c022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1156.length) := [(0x3821d7084586d4be8,0,32),(0x1025cabe62a2edc88,0,33),(0x8d7a9180b3359335d4,0,44),(0x7fd5cf7430d88d21cc,0,49),(0x85cb67d116763063f0,0,52),(0x425112d800e2990500,0,57),(0x3e9df8d03cfb23a5b8,13,35),(0x16acfc5583a5b8a568,13,46),(0x375818556a02c5d0,14,35),(0x1e3f1760270b452c0,14,46),(0x155c26285cfb27eff8,15,34),(0x1becea942e49bb090,15,45),(0x75acfe31195d2ff30,16,35),(0x1ae0f86c34465abc90,18,45),(0xd332e919ee517a348,18,55),(0x39c2abb495a023f630,22,35),(0x8d2130c79ea8533e8,22,44),(0xd661f3f324b16e0a0,22,48),(0x1447f368042f00f218,23,44),(0x2e42c62c115b1a160,24,36),(0xf3b80b71880e14144,24,45),(0x2d3f2c3d860ffeb58,25,35),(0x89da18f1e6db958e0,25,44),(0x6cc3a88220f2b7868,28,34),(0x43b6a3e7e1295ba64,28,55),(0x5ae7ec8de12ddc8f4,29,45),(0x5e9974d2414d8fbcb8,31,35),(0x180c51625ccbe18548,32,36),(0x137a35d55ea61dddf8,34,34),(0x2c1bd9997dad8f7164,34,48),(0x778497a0b5972fb9b8,34,52),(0x12cfc72cdea45b5050,35,35),(0x16dcf8c421e066db894,35,50),(0x3f00e0d5888a0f7e64,35,51),(0x42db856f5d2672586c,35,55),(0x2f0ed7ca56effa8900,35,57),(0x2f9691a372fe9496cc,36,40),(0x45b2d42f8178f7b124,36,47),(0x562144d783828fc214,36,52),(0x92438a2c23ca917510,36,56),(0x6d0f77235a6c64cc,38,45),(0x15cc90d7e199a449,39,43),(0x2f1dfef99fad5bb700,40,40),(0x32dc8a77fcd919536,40,43),(0x218f9f2089e19c588e,40,50),(0x833163fab3dc310,42,43),(0x1944d7ef8ad92ddb,43,43),(0x4861591e3293e4e76,43,47),(0x2d7aa3073c9fbd334,43,48),(0xe133541bd67a94bd,43,50),(0x27542da12193ef1ba,43,51),(0xaf9ff12262cb1685,43,53),(0x30318cfc070e55f05,43,55),(0x2e2f9706bcfebd8a1,43,57),(0xe1cf7d23cea2a136,43,58),(0x6b403aafcf3edb206,44,47),(0x333b0a8401a6981b52,44,53),(0x4788d0066e4a8ae8d2,44,55),(0x785efb1fec6d6d96a,45,55),(0x5fcdf9541eaba33064,45,56),(0x33e6f7ede7aeed6318,46,50),(0x34252d4029bf3a903a,46,51),(0x64f8f5fe1f5e01962,46,56),(0x20aca0c34e364da9e4,47,47),(0x268612a7b87670e5a,47,48),(0x16410b824d00483924,47,49),(0x5475f2db7c3b6df0ec,47,50),(0x5cca35ce111dd579c0,47,53),(0x5c7ae3bb47fce1fa4,48,48),(0x4592fd500cf81a7716,48,53),(0x12eb4cf2d8d4c0fb9e,48,55),(0x293ec8e9295b63c98e,48,56),(0xfe742e10f3a1cfe94,49,50),(0x2a42a63cf284b35d0,49,53),(0x62a350159c37a1ba46,49,57),(0x4b27beadc244d86e6e,50,53),(0x2876902575f980d9a,50,54),(0x11a9e1ff0b6d86dcaa,50,56),(0x216fa44ce61e67ffa8,51,55),(0xf9d31db0fef67b476,51,57),(0xb106db7c4f65d2ed2,52,57),(0x25a43a491a663760e,53,53),(0x3d4bffc917b05cde00,53,57),(0x7be41b89c7e6dcd8,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1156 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1156

namespace W113Vega13.C04.N1159
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1159.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xe65b2b747e10390b32,0x111011000211,[.raw 2 0x3575ff5 29 0x1e381437053414331430192d012b0a23021c0c1b0c180c0e5519012c02]⟩,⟨2,0x33514dcf3a36c3ed8fc,0x1020110101100,[.raw 2 0x1fd775f 10 0x1320130012c06013402]⟩,⟨2,0x213b2da1c0faa3b9746,0x1100100121100,[.raw 2 0x17df75f 14 0x1330131012c0601370136012f06]⟩,⟨2,0x37e6db64caf75d9bdba,0x111011020011,[.raw 2 0x3575ff5 23 0xa38053705360534052d0a22021d0418040d1413012c02]⟩,⟨2,0x122cb94ae1f6d1f9ab4,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201330132013106]⟩,⟨2,0x2ba85ffe7abfb917e32,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020a38053705360534052d0a22021d0418040d1413]⟩,⟨2,0x16ca143d558b3d4db84,0x120110101100,[.raw 2 0x37d775f 10 0x1300201340132012c06]⟩,⟨2,0x3e5f13eb904307e5b38,0x1011010000211,[.raw 2 0x1d77ff5 21 0x12f0205390f3605350533012b0820041806122311]⟩,⟨2,0x603ac24ef987f2f8c94,0x110110001120,[.raw 2 0x35d7f5f 37 0x131023239029337193301af32192e02932c072b022703902301821914166e13501206a01b]⟩,⟨2,0xf5e222adfafcc6f0f2,0x210110001110,[.raw 2 0x3dd7f57 6 0x13102013302]⟩,⟨2,0x34b34a47870d22b8b8e,0x110011000211,[.raw 2 0x35f5ff5 8 0x13802012c020904]⟩,⟨2,0x1db3f4df1c0445e12c0,0x121001010011,[.raw 2 0x377ddf5 10 0x1340201320130012c06]⟩,⟨2,0x3881a3bcfb23112bb7a,0x1001001210011,[.raw 2 0x1f7ddf5 37 0x3239029337193301af32192e02932c072b022703902301821914166e13501206a01b013002]⟩,⟨2,0x3d2f0b00a59369510e4,0x110002000111,[.raw 2 0x35fffd5 37 0x1390201af3702f73601af3201c82e01af2c012b08290e270926018c1801a0170a1407b619]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1159.length) := [(0x4f8561b2666e0a137dde,0,55),(0x1e1725b3522600919a7a,3,49),(0x1f422329a733024f4108,3,53),(0x143e65832b543da4892,9,43),(0x13904f88d7b566485d4,13,13),(0x105df6bd8cba66de527c,13,35),(0xc7ac377963b7092258,13,45),(0xb4277ddccb78d0df2e6,13,46),(0x1a32aff56c4216f75650,14,34),(0x15dda31db799dd049b32,14,46),(0x75cdd1cec26b9245458,15,34),(0x48854dec875353f8d28,15,36),(0x28bfc612f0be99c4784,15,45),(0xc8fbc3f2cc5a7ba61d0,15,48),(0x7db8616cd13abf4d6a,15,54),(0x17fe5385aaf23d3119c8,15,57),(0xedccd2f5d5307b4e89a,16,44),(0x1a9650fac53c9814730,18,18),(0x5a81013c764f07245a,18,39),(0x12db1cc926ae758044e,18,44),(0x3604bcb267c6e697cb6,18,46),(0x648aaad848776e9c5a4,18,57),(0xcd76c9645940fe43c3c,19,57),(0x2d0403d01814c1b1650,21,34),(0x220ed8c4306742e145cc,23,34),(0x3ac13a708ca88b7f4c4,24,34),(0x3607b27a007329d8a34,24,50),(0x1b42d6dde2d1ff20988a,25,50),(0x3d763dd058e2317fb1a,25,55),(0x368a1edff34a6fefd8c,25,57),(0x183e3b20518edd383d84,26,34),(0x8637aba74a724b7616,26,44),(0x52c204dd6d8f3ce3eb0,26,46),(0x13de6679758c266c68e,26,50),(0x91078419e2094854c8,28,36),(0xe2039fc4507528f9fc8,28,49),(0x371074824e3817565a0,29,29),(0x50c9655ca0ea5e94870,29,40),(0x1045b5816c977f7c26c,29,55),(0x41c050b33a150a4f4c0,31,34),(0x11369f57837ce3df4d7e,31,45),(0x2a6363e51569edc6a8c,31,48),(0x479c040ef7a354a1e74,31,57),(0x5ebc9d14bf21c5efbfa,32,57),(0x42cab6040522c58c14,33,57),(0x1ee3c046e12ece5ca2a,34,42),(0x1bc23f3d5247fe9c1bb4,35,35),(0x199b9f4ffa3e906d2096,35,50),(0x263458e73e48c9a31520,35,54),(0xbdd8ee8ea61e50f5914,36,51),(0x2eb6d1e512a5a522b,39,39),(0xa38620d1da1da99f25,39,40),(0x14c93baf089c7aeb6b,39,43),(0x122501e89517bea8ac,40,43),(0x1a7bb717921362bdad5,41,45),(0x178d0848492a4ecb8cf,42,57),(0x41dded438f99d1e73,43,43),(0xd4b56dcfdaaa84f13c,43,57),(0xc2352077a8c6339a83f,44,49),(0x22cf073eb4755d238ce1,44,51),(0x14d608340b4c9d474d45,44,53),(0x21a9628ac11a85b57a6b,44,54),(0x440c39a3aa382884c3c,44,56),(0x61edbdf4eb30f95dc0b,45,50),(0x21f9b4cfcf1f46f9f22,45,55),(0xa3d4c7903f28802c08e,46,53),(0xb4bb8409e9963228c5c,47,47),(0x14c884e7cef459bd2e9e,47,49),(0x13e3f06714cfc9d032f,47,50),(0xbebfe0802eaeb71311d,48,49),(0x3cb5cdb48f95e2926bf8,48,50),(0xf7cf77bec1a669dfe83,48,54),(0x328ee9b4802b1c63c0f,49,53),(0x1c6d0c154ba6be707dca,50,53),(0x14a8f90453322efa0663,50,55),(0x14a24155457c11876246,50,56),(0x2b95a7ed58243a2192da,54,55),(0x1633f1377c9b80768b20,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1159 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1159

namespace W113Vega13.C04.N1161
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1161.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x2436348172ec04015002c,0x111011000211,[.raw 2 0x3575ff5 29 0x1e381437053414331430192d012b0a23021c0c1b0c180c0e5519012c02]⟩,⟨2,0x6826e6d015b0459c8ab7c,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c021e381437053414331430192d012b0a23021c0c1b0c180c0e5519]⟩,⟨2,0x8ee9618a1211e9f9199f4,0x1010020000111,[.raw 2 0x1dfffd5 8 0x13a020136020904]⟩,⟨2,0x13e34efda9955951640b4,0x1010010000211,[.raw 2 0x1df7ff5 36 0x13a0201af364b3501e1337d3001962d1d2b7d280926321d781c0a1b641801821105d51b]⟩,⟨2,0x5ea0c0073d5d222b58350,0x1010010000112,[.raw 2 0x1df7fd7 8 0x13a020128020b04]⟩,⟨2,0x6b38591e115e498b07f30,0x1110010000112,[.raw 2 0x15f7fd7 8 0x13a020b04012802]⟩,⟨2,0x3417dfd5d4dfb4c1c45b4,0x1100100121100,[.raw 2 0x17df75f 25 0x12c020b040a3a19370a360530052d021b02190418020d1913]⟩,⟨2,0x9bd5532f7aa5f67d0232c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020132020b04]⟩,⟨2,0xa4c69bc20da4162b1394,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x12c0219371936193319321930192d012b012a32223213]⟩,⟨2,0x4993fc4c08c9fedcfa7c,0x2011011000011,[.raw 2 0x3d75ff5 8 0x13202012c020b04]⟩,⟨2,0xf71c7cadf67434a9c4a4,0x120100111100,[.raw 2 0x37df55f 10 0x1340130012c06013202]⟩,⟨2,0x27cb65a7160c40e551c,0x110011000211,[.raw 2 0x35f5ff5 8 0x13802012c020904]⟩,⟨2,0xa72a83fd58cd5949f4e4,0x111001020011,[.raw 2 0x357dff5 19 0x13402143a1436142c012b08180a170a0f410f]⟩,⟨2,0x5e5c40bdfd0af959e31c,0x110110201100,[.raw 2 0x35d7f5f 25 0x130021e371932052e1e2c012b3c230c1902150e130a125f15]⟩,⟨2,0x2df7a435ccf853bc7090c,0x10110201110,[.raw 2 0x3dd7f57 25 0x193a1939193719311930012b19280127322432233215013302]⟩,⟨2,0xcce4f98e0277ab272cac,0x110110001120,[.raw 2 0x35d7f5f 25 0x131021e371932052e1e2c012b3c230c1902150e130a125f15]⟩,⟨2,0x40df0331c00ad6070a238,0x210110001110,[.raw 2 0x3dd7f57 6 0x13102013302]⟩,⟨2,0x712e85309d6864198a470,0x1001001210011,[.raw 2 0x1f7ddf5 25 0x1e371932052e1e2c012b3c230c1902150e130a125f15013002]⟩,⟨2,0x21fce07cb797b5bc64310,0x1021001010011,[.raw 2 0x1f7ddf5 17 0x13a01370134012e012c0125020d013002]⟩,⟨2,0x4d3803cbdf59a7835b230,0x121001010011,[.raw 2 0x377ddf5 10 0x1340201320130012c06]⟩,⟨2,0x27ff9c2f2c5b01360dac8,0x1100110101120,[.raw 2 0x17d775f 38 0x3db3a01c83902c5367d311930192d162b012a0b2701fa2201c8121e1002de0b048d1b013702]⟩,⟨2,0x59b6f8e28786875d2858,0x1100110121100,[.raw 2 0x17d775f 33 0x1a53a01af360531072b021b041a4218021348124c0f040e02b60b02de19013702]⟩,⟨2,0x23c26e5646b59e2e7c8e4,0x1001001011021,[.raw 2 0x1f7dd7d 11 0x12e021930012b01291907]⟩,⟨2,0x1c0374987026dfed94cb0,0x1101001110002,[.raw 2 0x177d5ff 10 0x13302013a0131012806]⟩,⟨2,0x18112bbeed434c8c084b8,0x110001020111,[.raw 2 0x35fdfd5 25 0x3c3a19360f3541342333052c022b08210e2004185515013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1161.length) := [(0x8c0e629770b85c2260680,13,45),(0x51b232136cccd83d2d364,13,46),(0x84bbe163562fe620cac80,13,51),(0x2e20b2ba792bac53dd594,14,45),(0x958ecbe09f37aa1aca00,15,43),(0xdd1e3ed020b85d3406584,16,48),(0xcafa5132065a9f4a2eae8,18,18),(0x10226578115aea01020f0,18,43),(0x715ddba2f38d57b3de88,20,24),(0x109426931719db02dc80f4,20,40),(0x12bfdb7ddc13ab04727494,20,48),(0xfe9d57184c49cbe63399c,20,54),(0x10a0d8ac072daaa7548820,21,45),(0x1107accab12c4af5350a4,22,45),(0x2be5412a2bf2b0f8138,24,38),(0x6910b0986728473b35c8,24,39),(0x667257fb418c30832ac8,24,41),(0xb14695b53d7e1bf81fa00,24,44),(0x13c8da1da3f08e5795682c,25,46),(0x1e047437e8a65ae432090,25,50),(0x32b35823ec74e47f49be8,25,55),(0x1d28a6d33a65d377232eb8,26,46),(0x19e1d5fc61cf550aac8754,26,58),(0x7e7553b6bbd4269d8622,27,39),(0x119ccdf522a28f0c279850,27,55),(0x1b2449d0a54f606e10b18,28,28),(0x3109d479b5e2ebb0808c8,28,33),(0x51a38862a09cb5400f2b8,29,29),(0x1927159951f8352fed664,29,43),(0x5c16e422e22216f1bec40,30,55),(0x25c6df96106803ca45e68,31,32),(0x619c5ec8e8e793d2ab764,32,54),(0xa7d3401640cafc235a8f0,33,45),(0x2da0180307be562a3936c,33,54),(0x2b809dcbe4379c8ec450c,35,38),(0x4aa8df0495d7ae42e94dc,35,41),(0x1dbe8dc0aa67528b5f874,35,42),(0xd94c0c74599ac404fd8,37,43),(0xdb377287f43bc8c242,38,43),(0x170cb4151b78401bddb86,38,57),(0x1eed65925be3ed2633e58,39,40),(0x77d319f3b422404c2bbf,39,43),(0x14ba2c46ed19bcacf1abb,39,45),(0x216ad759470c642de238c,39,47),(0x111e10a3ef1308cbe77c,39,48),(0x4b138cdc8898121d1406,39,50),(0x2a420f1914eac3bc2e6c6,39,51),(0xa9547239736dbd410f03,39,53),(0x531d6a7c19cc8aedff68,39,55),(0xd4002195620a44ff99f7,39,56),(0x7cfadcfcb256c692a8c6,39,58),(0x588fede6106bbb026395c,40,41),(0xc232ced915df172d62,41,43),(0x1a4024df8a85f5a39ccb8,41,51),(0x2d0a7cd45788074b8790,41,55),(0x204eb124f5446ecea8a00,41,58),(0x208dbdc855e7aadd9e86,42,43),(0xb40f062190ec4cab64f4,42,48),(0x66d2caf5b848f57f8e10,42,54),(0x15fe64ba81f34eca4855a,42,57),(0x292b14d286706a529e39c,42,58),(0x357aabe4659b85b2ec8fa,43,44),(0x47244f98cf1e732fb5e76,43,51),(0x4feee5147e0ee0abf261a,43,58),(0x20dfdd73d0469084c0a26,45,46),(0x1258c58c07596f316d9ee,45,50),(0x2180afb8a5fcfe93e4662,45,55)]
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
theorem conclusion : AffineWireTree.Solves t1161 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1161

namespace W113Vega13.C04.N1162
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1162
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1162.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,3626,0x1020110101100,[.raw 2 0x1fd775f 10 0x1320130012c06013402]⟩,⟨2,31438,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c021e381437053414331430192d012b0a23021c0c1b0c180c0e5519]⟩,⟨2,55936,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020132020b04]⟩,⟨2,0x3c7bf,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020a38053705360534052d0a22021d0418040d1413]⟩,⟨2,0x1bb5a,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a0132012c06013802]⟩,⟨2,0x1a366,0x110012000111,[.raw 2 0x35f7fd5 10 0x13802013a0132012c06]⟩,⟨2,9621,0x1021001010011,[.raw 2 0x1f7ddf5 10 0x1340132012c06013002]⟩,⟨2,46430,0x121001010011,[.raw 2 0x377ddf5 10 0x1340201320130012c06]⟩,⟨2,0x2ed56,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013a02]⟩,⟨2,80486,0x1001001210011,[.raw 2 0x1f7ddf5 25 0x1e371932052e1e2c012b3c230c1902150e130a125f15013002]⟩,⟨2,6104,0x1010010200111,[.raw 2 0x1df7fd5 10 0x12f0224022306013a02]⟩,⟨2,18286,0x210110001110,[.raw 2 0x3dd7f57 6 0x13102013302]⟩,⟨2,87636,0x110110001120,[.raw 2 0x35d7f5f 25 0x131021e371932052e1e2c012b3c230c1902150e130a125f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1162.length) := [(5116,0,0),(11787,0,1),(12204,0,2),(11258,0,3),(10152,0,4),(10615,0,5),(10706,0,6),(10913,0,7),(10175,0,8),(11115,0,9),(11215,0,10),(10223,0,11),(11039,0,12),(0x1b3444,0,44),(0x255cc5,0,49),(0x3e0631,0,50),(0xc8373,0,55),(5072,1,1),(9941,1,2),(10863,1,3),(11773,1,4),(11001,1,5),(10978,1,6),(10952,1,7),(11084,1,8),(10832,1,9),(10754,1,10),(11076,1,11),(10950,1,12),(4839,2,2),(9996,2,3),(12162,2,4),(11139,2,5),(11038,2,6),(10709,2,7),(11717,2,8),(10467,2,9),(10315,2,10),(11585,2,11),(10665,2,12),(5237,3,3),(11350,3,4),(11176,3,5),(11141,3,6),(10789,3,7),(11893,3,8),(10599,3,9),(10387,3,10),(11781,3,11),(10573,3,12),(0x684c68,3,36),(0x389f1b,3,44),(5030,4,4),(10663,4,5),(10736,4,6),(10929,4,7),(10193,4,8),(11185,4,9),(11215,4,10),(10243,4,11),(10987,4,12),(5456,5,5),(10924,5,6),(11037,5,7),(10792,5,8),(11024,5,9),(11111,5,10),(10836,5,11),(11033,5,12),(5483,6,6),(11042,6,7),(10791,6,8),(11085,6,9),(11128,6,10),(10854,6,11),(11038,6,12),(5418,7,7),(11228,7,8),(10866,7,9),(10766,7,10),(11210,7,11),(10844,7,12),(0x481cc,7,44),(0x90b45,7,55),(4972,8,8),(11474,8,9),(11682,8,10),(10117,8,11),(11386,8,12),(5380,9,9),(10674,9,10),(11422,9,11),(10808,9,12),(5265,10,10),(11568,10,11),(10686,10,12),(5122,11,11),(11270,11,12),(0x66eacf,11,35),(3532,11,43),(5413,12,12),(92444,13,35),(39160,13,55),(0x328a0,14,46),(0x1bcb6,19,34),(78825,23,34),(63796,24,34),(0x3eea4,24,36),(88766,24,46),(0x66616,24,50),(0x3250c,25,34),(0x23d47,25,46),(70127,26,50),(0x95153,29,34),(4562,29,43),(43425,29,46),(15779,34,38),(0x112dda,34,40),(65457,34,41),(0x13c5af,34,51),(0x1b6f94,34,53),(0xa0b31,34,55),(0x29b521,35,35),(17960,35,38),(45502,35,39),(21661,35,43),(0x23cb8d,35,44),(0x5a079c,35,47),(79963,35,49),(0x1589dc,35,57),(0x46c35,36,40),(0x24f3c,36,43),(0x3553d1,36,48),(0x2d1d3c,36,51),(0x20d0be,36,54),(0x39b75f,36,55),(1702,39,43),(16413,40,58),(17134,41,46),(6599,42,46),(486,43,43),(36516,43,44),(2366,43,46),(5158,43,49),(24107,43,58),(0x97d72,44,44),(0x1bdb96,44,47),(0x3d03a,44,48),(0x9325e,44,49),(0x5fdca,44,50),(0x3baf8,45,54),(0xb0c4b,45,55),(0x9bf7f,45,58),(0x19900f,46,51),(38085,46,56),(0x2fd607,47,49),(0xa79d0,47,50),(0x45cac,48,54),(0x95a43,49,53),(0x3c6e3,49,56),(0xfeda7,50,55),(0x1c6a60,50,56),(0x21f62,54,55),(0x4d207,55,55),(0x19b3b,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(361,![12,-11,-3,3,40,-19,-19,25,-18,-21,22,7,14]),(67618,![1,1,1,1,-1,-1,-1,-2,-1,0,0,4,3]),(4004,![6,-9,33,-40,-7,-4,-4,-3,-4,-7,3,-5,2]),(236,![25,-9,-34,-34,26,7,7,-10,40,-19,-26,34,-15])]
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
theorem conclusion : AffineWireTree.Solves t1162 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1162

namespace W113Vega13.C04.N1163
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1163.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xf789877e67caebbf6e7e8,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201360134012f06]⟩,⟨2,0x264b1e8bf89685fab6378c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020132020b04]⟩,⟨2,0x43b49c8ce0c15f3090378,0x120110101100,[.raw 2 0x37d775f 8 0x130020137020c04]⟩,⟨2,0xb86081ddfa3dd8505b23c,0x1020110101100,[.raw 2 0x1fd775f 10 0x1320130012c06013402]⟩,⟨2,0x11f6fd74ff0a991d2aed5c,0x1001200111000,[.raw 2 0x1f7f57f 11 0x138021935012b01291907]⟩,⟨2,0xd773253c2a7b0686ccb8,0x2011011000011,[.raw 2 0x3d75ff5 8 0x13202012c020b04]⟩,⟨2,0x7b6acafb3c49339d92448,0x1001100211000,[.raw 2 0x1f5fd7f 13 0x138021935012b012932231909]⟩,⟨2,0x69a5ebd205fa663003e30,0x110011200111,[.raw 2 0x35f5fd5 13 0x1935012b012932231909013802]⟩,⟨2,0x6f6138f4c7758e963e444,0x110211000111,[.raw 2 0x35f5fd5 11 0x1935012b01291907013802]⟩,⟨2,0xc28a66645cda508a63a54,0x1001001210011,[.raw 2 0x1f7ddf5 25 0x1e371932052e1e2c012b3c230c1902150e130a125f15013002]⟩,⟨2,0x7349dfd358cab02990c78,0x1001001012011,[.raw 2 0x1f7ddf5 6 0x12e02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1163.length) := [(0x5dfe6eba077f9b1e4cfcf0,0,16),(0x43a2b130a1f468f137628,0,22),(0x3b647864d6744a14df630,0,26),(0x74d52ee3eb097aba223e0,0,41),(0xce762124079aa5d0b62f90,13,35),(0x4144ccc9aa8ee05a8eb328,13,45),(0x5bdc6e8d3729bf03e92f8,13,46),(0x3730860acc86697304e70,14,35),(0x178492e5880d4783877c50,14,46),(0x1d78e671091c8fe6c1ca8,15,35),(0x13f364cf719680d1e54bac,15,45),(0xb21e71a52e720338a4434,15,56),(0x2c520bff54574ada8d6b98,16,35),(0x32c2210cce6237cbd33d5c,16,44),(0x2103ce1373517234fe36b8,16,53),(0x14afe05d9ff12f6c220360,17,56),(0x168f2ee3c1b66f6222220,18,34),(0x28e403c87b35d432a009c,18,43),(0x3613e49f50e9edc2ab30d4,18,48),(0x28f2c1020b2d3b1db83da4,18,51),(0x9ae9a950b6f6c9544c370,20,35),(0x1f8c88d5eca9c41191c3ac,22,44),(0x22a860a5e07fa3022e4ce0,22,46),(0x1379b8550e7f4d8e5b2f1c,22,53),(0x693aa45f6f909160832e0,23,34),(0x51a2d909bd6d5e3d2cd9c0,24,34),(0x2a0a25de69835c1510720,25,45),(0x9e3b645f272f123ebf4c,25,55),(0x2495190fa3a150c276748,26,34),(0x5e1fa3759364935ad57858,26,35),(0x61b9257568ffed1e030dc0,26,36),(0x60023117265d771cc3854,26,45),(0x20e2334588e103f2d86ea0,26,50),(0x32afe8f71411463db84c08,28,36),(0x3fc3ec443c4675a7d8a80,28,48),(0xe33d19f833760d7b5590,29,43),(0x56b23766bc1959be3d498,29,54),(0x198aa8692e2ab23080361c,29,55),(0x98c384e963861feec1990,29,56),(0x3e3cbd0aa66cdfbb607cf0,31,35),(0x2ae009cce51758dd8c7e4,31,53),(0x1bc3fef262c082e64b1524,31,54),(0x2aea367e7f1f08bbf51bb8,31,55),(0x10662bb458b4ae5a39208,32,48),(0xc7bf4ed8f11949eafc2f4,32,53),(0x5f8ce6c439f4772d18a0c8,33,36),(0x23ca5b172c6588a5aa49dc,33,45),(0xf25b82292612b2c911158,33,51),(0x105c6d1082cdcd2da7b90,34,38),(0xd6a796ab025663a585418,35,39),(0xc6d86f8efa12b066f5a48,35,42),(0x1e1dee059915c339b0220c,36,40),(0xe08c2e88ab30b4095a07e,36,43),(0x1248d0656c3a4fc90d47a24,36,54),(0x663360bcf057999c5f0a20,36,55),(0x6e56f07291461cae9cca,38,45),(0x8f496eb765768283695e2,38,56),(0x279b2ba04dceff38f722,39,43),(0x16fb7fd164c677fdcd1e6,39,48),(0x4e1aad9b1fe59b7c90be,39,53),(0x84b0746b2de4904ce1c590,40,40),(0x2b6c44c279b4b1269ec1f,40,43),(0x163f73aaa3cc8e33134e8a,40,54),(0x199cec3246e34c76b0010,41,45),(0x1d993f8173ed2c592642c,41,55),(0x4e60c3acb52a601eebe7e,41,56),(0x72ae2d6a1af58a220849,42,43),(0x3b92e13c4ba12c7b9d550,42,53),(0x3681dc1f02493d884a6b8,42,55),(0x53e628e3f7b46ca5f172,43,43),(0x6a31c3a9d6b238d92b166,43,45),(0x117c89b57bd459208f633,43,48),(0x40dd7d2094ad05db5f693,43,53),(0x880fa67394718d3f52b0,43,54),(0xae536f3779fe0d9a05c9e,43,56),(0x6238e16bbde63f5be997d4,46,46),(0x5e685e4a20a7cdb59a7d00,46,51),(0x17f03e38f51a1f2c25d670,48,48),(0x2f7cedc94fa59169f5a70a,50,54),(0x46662799bec5137282178,50,55),(0x30c337e3f824d1c5ea158c,54,55)]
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
theorem conclusion : AffineWireTree.Solves t1163 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1163

namespace W113Vega13.C04.N1165
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1165.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x29021bf,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,0xcb7f9af,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x4691e90,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201330132013106]⟩,⟨2,0xf105b,0x1000100211100,[.raw 2 0x1fdfd5f 31 0x12c02019636019635193319320196307d2d042a012932281e1c1e1901fa17]⟩,⟨2,0x7bb4a2b,0x1010010200110,[.raw 2 0x1df7fd7 18 0x136013501320130012c0a01330131012806]⟩,⟨2,0x6421327,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13601350130020c08012802]⟩,⟨2,0x8339550,0x110011000211,[.raw 2 0x35f5ff5 8 0x13602012c020904]⟩,⟨2,0x13e7189,0x1021001010011,[.raw 2 0x1f7ddf5 10 0x1340132012c06013002]⟩,⟨2,0xd5e0e5,0x1001001210011,[.raw 2 0x1f7ddf5 25 0x1e351933192e012b322402210a1c0c190c1502125515013002]⟩,⟨2,0x787169c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013602]⟩,⟨2,0x6571f2c,0x121001010011,[.raw 2 0x377ddf5 10 0x1340201320130012c06]⟩,⟨2,0xd84edc,0x210110001110,[.raw 2 0x3dd7f57 6 0x13102013302]⟩,⟨2,0xdcbe69,0x1101211001,[.raw 2 0x3f5dd7d 12 0x12802013601350130020c08]⟩,⟨2,0x1f78b,0x1201001110001,[.raw 2 0x1f7d5fd 6 0x13302013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1165.length) := [(0x76de3,0,0),(0xeda44,0,1),(0xedd1c,0,2),(0xedad5,0,3),(0xed926,0,4),(0xedf5b,0,5),(0xed950,0,6),(0x16a01c491,0,7),(0xed6f6,0,8),(0xedff4,0,9),(0xed863,0,10),(0x1a2ff64a,0,11),(0xedb42,0,12),(0x1a05225c,0,36),(0x77e933,0,38),(0x76c35,1,1),(0xed3d2,1,2),(0xedc03,1,3),(0xedf72,1,4),(0xedbe4,1,5),(0xedbd8,1,6),(0xedc4f,1,7),(0xedd57,1,8),(0xedb46,1,9),(0xedd63,1,10),(0xedc0a,1,11),(0xeda4a,1,12),(0x769dd,2,2),(0xedbe3,2,3),(0xedd72,2,4),(0xedf7b,2,5),(0xedbbc,2,6),(0xedf5f,2,7),(0xedd4a,2,8),(0xedfc4,2,9),(0xeda4b,2,10),(0xeda94,2,11),(0xedaf6,2,12),(0x76d85,3,3),(0xedb33,3,4),(0xedb0b,3,5),(0xedae7,3,6),(0xedada,3,7),(0xedb12,3,8),(0xedafd,3,9),(0xedaea,3,10),(0xedb3f,3,11),(0xedadd,3,12),(0x13e5cfb,3,43),(0x8c42eab1,3,49),(0x76caf,4,4),(0xed86c,4,5),(0xed944,4,6),(0xedbf7,4,7),(0xeda5d,4,8),(0xed8e6,4,9),(0xedea7,4,10),(0xed86c,4,11),(0xedf38,4,12),(0x4442e8f,4,53),(0x76ab2,5,5),(0xedf2f,5,6),(0xedbec,5,7),(0xee0f5,5,8),(0xed5ec,5,9),(0xedb2b,5,10),(0xed899,5,11),(0xedc40,5,12),(0x76bb3,6,6),(0xedc91,6,7),(0xed5e2,6,8),(0xedfc8,6,9),(0xedb27,6,10),(0xeda1c,6,11),(0xedd58,6,12),(0x76ab7,7,7),(0xed8f5,7,8),(0xedaa1,7,9),(0xed7a4,7,10),(0xee067,7,11),(0xed67b,7,12),(0x1ae8fb22,7,28),(0x6680c84b,7,44),(0x7c26888e,7,46),(0x93d7ea88,7,48),(0x11268ae82,7,53),(0x768e4,8,8),(0xee0a9,8,9),(0xedaa4,8,10),(0xeddbe,8,11),(0xedc09,8,12),(0x76b21,9,9),(0xed9fb,9,10),(0xeda20,9,11),(0xedb2e,9,12),(0x76d5a,10,10),(0xede7d,10,11),(0xed725,10,12),(0x6dd48649,10,53),(0x76ab9,11,11),(0xee092,11,12),(0x1351ead,11,43),(0x76a40,12,12),(0x2f33ec7,12,43),(0xee3548c,13,46),(0x7744ae3,13,53),(0x10e340d8,14,46),(0x266c07af,15,48),(0x73c5c289,18,35),(0x3ec840c,18,54),(0xeedb508,22,44),(0x16c4de66,23,44),(0xa5fadd,24,35),(0x90578c6,24,36),(0x71def4b,24,45),(0x1594b250,24,50),(0x8037217,25,44),(0x1b763a4,26,44),(0x717e788,27,45),(0x4b4131d,28,49),(0x746e40f,28,54),(0xf33ddc,29,45),(0x1d5caf,29,46),(0x5f53ac8,30,44),(0x168be075,31,44),(0xfa3df36,32,48),(0x145be7ed,32,53),(0x20e206b2,34,49),(0x39423eda,34,54),(0x1f3002e,35,40),(0x2924ef14,35,49),(0x133358404,35,50),(0xfbcdc46,36,40),(0x11b4d9a,36,43),(0x3c898986,36,45),(0x21249e57,36,46),(0x3e1f55d4,36,49),(0x14573302,36,52),(0x136c82732,36,54),(0x2e4e26,38,45),(0xa8c40,39,43),(0xf00e286,40,50),(0x2d5641,43,43),(0x260ee52,43,44),(0x85adc14,43,48),(0x5011738,43,51),(0x107108d,43,54),(0xb796fed,45,47),(0x52067b96,45,54),(0x103db9c3,46,50),(0x10d199bc,47,48),(0x40f43df2,47,53),(0x17674218,48,48),(0xabc4d8fd,48,54),(0x86a95230,49,50),(0x51f83b03,49,53),(0x119b1763,50,53),(0x1110564b9,50,54),(0x2a6017bf,53,53),(0x1ed13c60,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x115be0,![5,-28,-29,7,29,10,3,-12,8,16,-11,40,-12]),(0x19aaf0,![3,-13,-19,-3,-7,2,3,13,40,30,-9,-36,-27]),(0x12e12f,![0,21,40,0,-17,-8,-1,-24,-25,-12,2,13,7]),(0x451f9,![40,-34,25,0,-28,18,13,11,1,24,-33,-3,3]),(0xac461,![15,-8,2,0,22,-16,31,-29,29,-23,-20,31,-40]),(23292,![20,7,13,0,-20,-40,18,21,38,-35,17,-34,23])]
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
theorem conclusion : AffineWireTree.Solves t1165 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1165

namespace W113Vega13.C04.N1167
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1167.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x8c619,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020132020b04]⟩,⟨2,0x397d1,0x2111011000011,[.raw 2 0x3575ff5 8 0x132020b04012c02]⟩,⟨2,58657,0x1021011000011,[.raw 2 0x1f75ff5 10 0x1320201340130012c06]⟩,⟨2,11630,0x1001001210011,[.raw 2 0x1f7ddf5 25 0x1e351933192e012b322402210a1c0c190c1502125515013002]⟩,⟨2,63549,0x1001001110021,[.raw 2 0x1f7d5fd 25 0x1e351933192e012b322402210a1c0c190c1502125515013102]⟩,⟨2,55689,0x110011200111,[.raw 2 0x35f5fd5 29 0x14372d330f30192f012b282428230a20141f0619020d14073219013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1167.length) := [(9850,0,0),(19540,0,1),(19527,0,2),(19717,0,3),(19699,0,4),(19682,0,5),(19707,0,6),(0x2b3abb,0,7),(19695,0,8),(19683,0,9),(19642,0,10),(0x5da30,0,11),(19668,0,12),(0x5cc03,0,16),(0x12a498,0,23),(0x1911c8,0,25),(0x2339d,0,36),(0x52063,0,37),(42476,0,41),(26940,0,42),(0x20c212,0,45),(0x26c994,0,48),(0x31861,0,49),(0x7f2a4,0,55),(9770,1,1),(20699,1,2),(19449,1,3),(18948,1,4),(19374,1,5),(20169,1,6),(19506,1,7),(19438,1,8),(20142,1,9),(19721,1,10),(19139,1,11),(19761,1,12),(9513,2,2),(19576,2,3),(20353,2,4),(19686,2,5),(18754,2,6),(19580,2,7),(19578,2,8),(18713,2,9),(19444,2,10),(20241,2,11),(19326,2,12),(9838,3,3),(19638,3,4),(19665,3,5),(19801,3,6),(19679,3,7),(19720,3,8),(19765,3,9),(19693,3,10),(19680,3,11),(19680,3,12),(0xd6359,3,40),(0x889c6,3,55),(9541,4,4),(19696,4,5),(20151,4,6),(19641,4,7),(19610,4,8),(20366,4,9),(19803,4,10),(18986,4,11),(19902,4,12),(0x8214c3,4,36),(0x10eb54,4,46),(10001,5,5),(19393,5,6),(19624,5,7),(19662,5,8),(19857,5,9),(19639,5,10),(19153,5,11),(19751,5,12),(9780,6,6),(19817,6,7),(19790,6,8),(18948,6,9),(19589,6,10),(20713,6,11),(19471,6,12),(9834,7,7),(19759,7,8),(19734,7,9),(19654,7,10),(19695,7,11),(19609,7,12),(0x543e83,7,54),(0x8ec1d1,7,55),(9804,8,8),(19730,8,9),(19754,8,10),(19740,8,11),(19806,8,12),(9486,9,9),(19537,9,10),(20180,9,11),(19487,9,12),(9796,10,10),(19830,10,11),(19582,10,12),(0x89918,10,45),(9880,11,11),(19745,11,12),(0xfd680d,11,35),(0x13d290,11,46),(9737,12,12),(0x85d68,13,45),(0x3c5bd,13,46),(0x28a89,14,31),(29996,14,51),(0x376ed,18,24),(73267,18,40),(52245,18,43),(0x219a3,21,45),(6573,23,32),(1306,23,43),(0x68b3b,23,44),(0x46f81,24,31),(28777,24,54),(0x23278,24,55),(0x41e0f,25,46),(0x63cbb,28,45),(0xc2c33,29,35),(0x5a84d,31,31),(0x6a4a5,31,32),(4153,31,43),(0x81629,31,48),(0x69de5,31,51),(0xa4ef8,32,36),(0x2da01,32,40),(0x844c6,32,45),(0x3fb7d,32,46),(0x17b120,32,51),(0x1788f5,32,55),(0x2a04f,33,45),(91262,35,43),(22572,35,45),(0x14c552,35,47),(0x5b32f7,35,50),(0xa0c7f,35,51),(0x6561f,35,52),(0x124a24,35,54),(0x19e92,35,55),(0x48e38e,36,44),(0x3bf4d,36,45),(0x27c568,36,48),(0x5ca387,36,52),(79716,40,43),(0x117c2b,40,44),(0x6bb70,40,48),(0xd1f1c,40,50),(0x63d95,40,51),(0x1c638d,40,54),(6380,43,43),(4677,43,44),(0x27b2d,43,48),(0x27563,43,50),(78760,43,54),(0x87dc7,44,44),(0x29a8a4,44,48),(0xd262e,44,55),(0xb32d1,45,50),(0x9bc07,45,51),(0xbbb68,46,49),(0x2322f,46,55),(0x2561f,47,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(324,![0,29,-40,3,32,5,-31,2,3,-34,-7,28,-10]),(1705,![0,1,7,12,-8,3,-11,25,-39,-12,16,10,40]),(126,![0,6,-2,3,-11,-31,35,5,4,-6,5,40,-5])]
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
theorem conclusion : AffineWireTree.Solves t1167 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1167

namespace W113Vega13.C04.N1170
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1170.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x52e4ddd6f98ae8f6f4b6efd2,0x2010010000111,[.raw 2 0x3df7fd5 12 0x13902013601330131020608]⟩,⟨2,0x4be1100521fcb09994a6cc98,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1390133013106012802]⟩,⟨2,0x3e93d91558bc2ca195fdba22,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0xb556124a9958cf6771438c00,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201330132013106]⟩,⟨2,0xbbcb51cc55507d9f6388790,0x2100100111100,[.raw 2 0x37df55f 10 0x1330131012c06013202]⟩,⟨2,0x6a6475aee533f2e51e105a1a,0x110211000111,[.raw 2 0x35f5fd5 35 0x196390196337d30062b012904a6243c2001821f01b41b3c190a0f320d05ee19013602]⟩,⟨2,0x364cff3ff0cd7ac88593bab8,0x120100111100,[.raw 2 0x37df55f 10 0x1340130012c06013202]⟩,⟨2,0xe7ef920d0a050db5c190cb2,0x1001010121100,[.raw 2 0x1f7775f 8 0x138020134022404]⟩,⟨2,0x3785cd525deea5365a968106,0x1021001010011,[.raw 2 0x1f7ddf5 29 0x2d39143505331432232e052c012608200e1d061c021902154119013002]⟩,⟨2,0x6a699b1d983c1086396661d4,0x1001001210011,[.raw 2 0x1f7ddf5 27 0xf390f350a32052e012b0620061c0c19021502130a123217013002]⟩,⟨2,0x1917727185217a182a74cda0,0x1001200111000,[.raw 2 0x1f7f57f 35 0x136020196390196337d30062b012904a6243c2001821f01b41b3c190a0f320d05ee19]⟩,⟨2,0x2bd960a75b41136176e45072,0x110110102100,[.raw 2 0x35d77df 6 0x13002012e02]⟩,⟨2,0x3ab710d149c28c9ee86b9c72,0x1010010000121,[.raw 2 0x1df7fdd 14 0x13902013501330231012802060a]⟩,⟨2,0x3822a87495ecce21fe8adee4,0x1010010200110,[.raw 2 0x1df7fd7 25 0x1939193519321930012b012632243223321101330131012806]⟩,⟨2,0x23d661fcf96859d86023b926,0x210110001110,[.raw 2 0x3dd7f57 6 0x13102013302]⟩,⟨2,0x1280192c8dc87bf400ff94c2,0x1001100211000,[.raw 2 0x1f5fd7f 25 0x136021939193419333230012b012a32230a20141f14194b15]⟩,⟨2,0x140ede2f02246170b9fce2fc,0x121001010011,[.raw 2 0x377ddf5 10 0x1340201320130012c06]⟩,⟨2,0xa505187f47485725f573dae,0x111001020011,[.raw 2 0x357dff5 8 0x134020138022404]⟩,⟨2,0x1f14993fac6d80eb80f3aee,0x1001000210011,[.raw 2 0x1f7fdf5 10 0x1350200040130020604]⟩,⟨2,0x1cd21342c8865611c9893dce,0x1101001110002,[.raw 2 0x177d5ff 10 0x1330201390131012806]⟩,⟨2,0x61eeaeaa1d08e52891682f4a,0x1001000210010,[.raw 2 0x1f7fdf7 29 0x1350237396e3301a530012a1e2820204c1f0a1c0a1a2017161501f517]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1170.length) := [(0x7430c1de4ec6813338ec490,13,13),(0x37aa0585b9fc895623804e74,13,14),(0x1656febe43e08832d8a32c80,13,25),(0x93370c8ce8f378973c21250,13,26),(0x10586d770272e584d0cf4e2b0,13,45),(0x12280ade82169f1b389ef1836,13,46),(0x8c2a2bd75a60793e8d06dcc2,13,51),(0x136d372e86e8582e8d3f318,14,39),(0x1d0b7b69a33a577a33a7c98,14,43),(0x96bb6fe38b2df27223a5fea6,15,48),(0x78cef0bbc5d3f40b10e4492,16,51),(0x3309282b8d752943795476ee,16,55),(0x4ab144423d9c4e6a8ad113bc,16,56),(0xc3e547564966c35e42cbf9c,16,57),(0xb976233de2ba525b75e8403a,17,53),(0x12d8876d0a9997de5d2f4ac8c,18,18),(0x1852fd3f97afa17ea1d76d14,18,43),(0x94ec7f12bcc97830d64fc72,18,46),(0x6d6b364fdb6065bfbffbfb92,19,53),(0x1384f010fb476938e8476a24,20,24),(0x1afacfbc0f7630d8ecf5347c,21,25),(0x102f36c1be8aaaad60582c470,21,45),(0x119c50f09baeb7b0b873882c,22,24),(0x11808cf8a136551569e995cc,22,31),(0x199b79e73163bbec760baa80,22,45),(0x17ef8f6b7d261694b2acebc8,23,23),(0x6c40003637d32c48db3d188,23,38),(0xef096d5d42d520703f4d7636,23,40),(0x37d0bf70ad1f3758e0d30f2,24,38),(0x16a6b96da0ecc88c3535f56,24,42),(0x67713a9a845d7a6d826945c,25,25),(0x2ca403df2c61a9b14ab20d90,25,46),(0xce310f8d53b6f9a14ff48f8,25,50),(0x46a0151f4799daf03e097a8,26,26),(0x9d50beab899bc74e1f035446,26,46),(0x185e9f7c5425ae8e19c870988,26,57),(0x6c6e48664918daa565f34c94,27,32),(0x27f32da4737f3f3057db5aa,27,39),(0xe3e42f937c8f745a509d7cc,27,50),(0xecdf0ea704420b0e82c7cf4,29,29),(0x3a951ac0a405053ce647320,30,32),(0x5c2558ac415b89edf9434326,30,40),(0x167adddc15c93a594bd333f4,31,31),(0x664d6bf1f587552c8192b5ee,33,45),(0x10ff27ac198b227e529b6b82,35,41),(0x1fc665c7c3df4eba5b1b9c5,37,43),(0x8a8a2c1e96bf2957c88b3,38,42),(0x297d00441c801d8205aace2d,38,48),(0x1024ee3e1be5998118f245a0,38,51),(0x3ae1c2dbc0f3ee4750dcb4aa,38,54),(0x1ddde863075819e7a9f7fdb3,39,40),(0x4bb7416fc07f4a9271e6be9,39,43),(0x1954a244571e5d1d9ef9fc21,39,45),(0x1a59b0a2e32aea73b9f2d784,39,51),(0x921cb6c3a5a76cd3fa49046,39,56),(0x2809fbefa28759f64e97262f,39,57),(0x361c2c72d9df8f8d4a5af8d1,40,41),(0x7e32fb2d3eae8f7ac54acb,41,43),(0xe24e4536db0b67e340deb47,41,52),(0x1575f124ff3a2389cefd920,41,53),(0x282d5b0f5cbbc213de065202,41,57),(0x157f74b93366fae1154a05c,42,43),(0x853bc52258b4d174e7e9e4c,42,48),(0xe74538ac611b0f8d708e53a,42,49),(0xe3b1b52add79a6332cb394d,42,53),(0xe993b2e1f1d0511e09d75ad,42,56),(0x130bdf7873154d484aa1476f,42,57),(0xfc41799ee423b946d010f9d,43,50),(0xeb5f9a780ec4cd462b81702,43,53),(0x26bb4c14dfc74d5810c3286a,43,54),(0x1d272d19e0f20fba652ad900,43,55)]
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
theorem conclusion : AffineWireTree.Solves t1170 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1170

namespace W113Vega13.C04.N1171
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1171
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1171.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x446a7,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x58f73,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201330132013106]⟩,⟨2,0x25f6a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02013902]⟩,⟨2,11487,0x1001010121100,[.raw 2 0x1f7775f 8 0x138020134022404]⟩,⟨2,38775,0x1001001110021,[.raw 2 0x1f7d5fd 25 0x1e351933192e012b322402210a1c0c190c1502125515013102]⟩,⟨2,672,0x102101111000,[.raw 2 0x37dd57f 6 0x13902012f02]⟩,⟨2,3432,0x1001001210010,[.raw 2 0x1f7ddf7 10 0x1350206040130020004]⟩,⟨2,0x2385e,0x110110001120,[.raw 2 0x35d7f5f 25 0x131021e351933192e012b322402210a1c0c190c1502125515]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1171.length) := [(2862,0,0),(6792,0,1),(6809,0,2),(5843,0,3),(5720,0,4),(6209,0,5),(6265,0,6),(5981,0,7),(6224,0,8),(6293,0,9),(6137,0,10),(5803,0,11),(5649,0,12),(0x551c0,0,14),(0x28c32,0,20),(0x655db,0,22),(0x2d096,0,28),(12374,0,39),(26530,0,45),(0x22ee26,0,50),(0x197df2,0,52),(0x16ee32,0,54),(3025,1,1),(5953,1,2),(6595,1,3),(7025,1,4),(5939,1,5),(6118,1,6),(6093,1,7),(6027,1,8),(5767,1,9),(5773,1,10),(5820,1,11),(6349,1,12),(3206,2,2),(6974,2,3),(6864,2,4),(5718,2,5),(6311,2,6),(6032,2,7),(5802,2,8),(5724,2,9),(5716,2,10),(5875,2,11),(6768,2,12),(2691,3,3),(5626,3,4),(5780,3,5),(5733,3,6),(5998,3,7),(5802,3,8),(6306,3,9),(7008,3,10),(6591,3,11),(6328,3,12),(0x28bce,3,43),(0x1df23a,3,50),(0x171f02,3,51),(0x707f3,3,55),(2932,4,4),(6044,4,5),(5819,4,6),(5834,4,7),(5996,4,8),(6198,4,9),(6294,4,10),(6235,4,11),(5834,4,12),(3275,5,5),(6207,5,6),(6440,5,7),(6482,5,8),(6444,5,9),(6244,5,10),(6386,5,11),(5912,5,12),(3067,6,6),(6469,6,7),(6209,6,8),(6281,6,9),(6357,6,10),(6406,6,11),(6209,6,12),(0x32cd6,6,48),(3216,7,7),(6446,7,8),(6396,7,9),(6530,7,10),(5771,7,11),(5876,7,12),(3223,8,8),(6380,8,9),(6246,8,10),(6382,8,11),(5942,8,12),(3165,9,9),(6050,9,10),(6591,9,11),(6304,9,12),(3230,10,10),(6213,10,11),(6860,10,12),(3309,11,11),(6117,11,12),(0xc5e7d,11,35),(3217,12,12),(0x224324,13,35),(0x3bbaa,13,45),(14834,14,35),(25167,14,43),(14925,17,43),(5377,17,48),(22988,22,43),(0xedcad,22,48),(0x535e0,23,35),(39937,23,44),(28803,23,46),(0x2e70c,23,55),(63732,24,48),(0x6a600,25,35),(0x666ac,26,35),(0x60512,27,35),(0x1c23e,27,45),(0x427b3,31,45),(0x77019,31,54),(81785,31,56),(0x85818,32,34),(1025,32,43),(0x5a7a3,32,45),(0x316b6,32,48),(0x234cd,32,53),(21164,35,38),(77743,35,42),(0x82843,35,51),(0x2ab83,35,56),(0x5a8c9c,36,40),(0x16fce8,36,44),(0x1395a9,36,46),(0x55b374,36,49),(0x51b079,36,52),(0x42345a,36,56),(386,39,43),(32618,39,48),(34777,40,43),(0x147db2,40,48),(0x188a5b,40,54),(284,43,43),(0x1aec2,43,44),(11063,43,48),(28916,43,54),(4927,43,55),(0x283900,44,48),(0x1ca450,44,50),(0x23619b,44,51),(0x7ed46,44,55),(0xc12a6,45,45),(0x18871d,45,52),(0x24de1b,45,56),(0x12998b,46,51),(0x1aedf4,48,55),(0x212b6,49,50),(0xd8fa5,49,54),(0x144cac,50,52),(0x52bf4,50,55),(0x18ff73,50,56),(0x2a2182,52,54),(0x41739f,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(276,![13,-4,-6,22,14,-12,-16,11,-13,-19,-2,23,40]),(1918,![2,12,40,-2,-25,-18,7,18,-14,-14,21,-32,18]),(22190,![0,3,-4,-1,2,0,-3,3,0,-3,3,-4,0]),(444,![0,30,-40,-5,22,5,-28,33,5,-32,30,-36,0]),(967,![0,2,8,25,11,-19,-16,-4,-19,-15,9,21,40]),(25437,![0,1,-3,-1,2,1,-3,-3,1,1,0,4,-2]),(446,![0,21,28,-40,-16,-13,-18,-1,-13,-1,15,6,-4])]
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
theorem conclusion : AffineWireTree.Solves t1171 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1171

namespace W113Vega13.C04.N1172
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1172.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xb2c2b300c87b1564f195064,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x6c94aec9af1142b6486327c2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020132020b04]⟩,⟨2,0x5844a63929854412bfd6376,0x1000200111100,[.raw 2 0x1fff55f 29 0x12c0241380535053305320f302d2d0129021d121b04191818040d5f19]⟩,⟨2,0x8c3559fd263cc2ceaa9e4,0x1000100211100,[.raw 2 0x1fdfd5f 31 0x12c020f380f350a330a325530462d022a019623161d021c0a1b1e19019b19]⟩,⟨2,0x1e3998e355988b4f4169d4fc,0x110211000111,[.raw 2 0x35f5fd5 29 0x2d3819371e30192f012b0a240a20021f0c1b0c19020d50075019013602]⟩,⟨2,0x22ddfecdffc816d9917d7d2,0x2011011000011,[.raw 2 0x3d75ff5 10 0x1320201370135013006]⟩,⟨2,0x1454c26b11c00732f1166668,0x1021011000011,[.raw 2 0x1f75ff5 10 0x1320201340130012c06]⟩,⟨2,0x363ffa12f3f34816f02c15a,0x120100111100,[.raw 2 0x37df55f 10 0x1340130012c06013202]⟩,⟨2,0x7c1f3f74685358af9c0e178,0x111001020011,[.raw 2 0x357dff5 8 0x13402012c020704]⟩,⟨2,0x9f7e7b5174d8918e77b715e,0x1001010111120,[.raw 2 0x1f7755f 26 0x64354b31322e022b07261e1e641a0a190a180a0d02ac15013802]⟩,⟨2,0x31b43aec15005da1d2b2732c,0x110201000110,[.raw 2 0x35fdfd7 15 0x1938012b0126190701360207020006]⟩,⟨2,0xf0ec1994f5bef58b98648ca,0x1001010110120,[.raw 2 0x1f775df 38 0x196354b344b3301e1304b2f172b05290826321a781978181e0f3c0d058a1b0138012d012c06]⟩,⟨2,0xfa0a20d1a07c68cbfdf105e,0x1001010110021,[.raw 2 0x1f775fd 19 0x13502070200061938192d192c012b0126190b]⟩,⟨2,0x29872f35d8355fbfe7d854d0,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x193837351933192e192c012b0c210a1c201916150c1201a017013002]⟩,⟨2,0x846340e4134d8abcfac3f0,0x1020110101100,[.raw 2 0x1fd775f 10 0x1320130012c06013402]⟩,⟨2,0x14f4b5cd037d69f74d2eb59c,0x121001010011,[.raw 2 0x377ddf5 10 0x1340201320130012c06]⟩,⟨2,0x77858f44e52fee00572ced0,0x1001210111001,[.raw 2 0x1f7757d 15 0x13602070200061938012b01261907]⟩,⟨2,0x251bbd8a4cae8ad837fa1ea,0x1001200111000,[.raw 2 0x1f7f57f 29 0x136022d3819371e30192f012b0a240a20021f0c1b0c19020d50075019]⟩,⟨2,0x9f8ebd8237df8240ac1a15e,0x110101001021,[.raw 2 0x35ddf7d 38 0x138012d012c060196354b344b3301e1304b2f172b05290826321a781978181e0f3c0d058a1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1172.length) := [(0x21e671151a24ef5da751e8a4,13,13),(0xc3fc80dfd36665e7ca5384c8,13,35),(0x2413e5552acb3381d2e029ec,13,45),(0x6e85d5e07a41f0be5fd30bce,13,46),(0x5bbc5103a382c9faaf9c0f0c,13,51),(0x14e025c8b774dab9c5021110,14,22),(0x44f2fe5051f2840cdcd44e72,14,45),(0x7d6ecacc69acd73d89d2964a,15,48),(0x15f877dfd4e4cc2d0d6eb9e8,15,51),(0x60cb50a43165869eab47d33e,16,47),(0x37d0a560c8bbd6155d8970f2,16,55),(0x15b55c74f7dc355ae39143c4,18,32),(0x222d382c606bdb6e324a5c1c,18,44),(0x31035130332c69e313b185ee,18,55),(0x1b9b09d4722ef2dd07e1652e,19,51),(0x5d04a93b251e4950cf2f6fa,19,56),(0x2854693fa633805df933e1b4,21,45),(0xfeeda2aeae5f3f9692ce98c,22,26),(0x3ede3d954a1093e4007ce634,22,35),(0x41b8fb64456cd59c1e1bb402,22,55),(0xe377b18d9bd0d97e22d08b4,23,28),(0x6cbbd8277305ddf6847ec80,23,32),(0x3f33d8a1abcb5a0e8874935c,23,40),(0x39c8c8b17052ce8da8a7122,23,43),(0xf00603762a076b738795c24,23,54),(0xe49ba1628dc84a597e2beba,23,56),(0x2213da1d6d70fa5a80e44ff4,24,24),(0x3c59e288ba43d5ebda79f0e,24,42),(0x14b62b7eaf52a13ab955d3ac,25,28),(0xb5816688d9ef3ceecda580,25,46),(0x20efe5e34c0bc39afb29be5a,25,47),(0x7dd0cc107962f094014583e,25,50),(0xc864a3a6ea685e4fdca4f42,25,52),(0x9e2970567d576ab066999b4,26,32),(0x521c2ef283eec974c2135300,26,35),(0x163b14e7bff5c11c2455c274,26,47),(0x3d8201b3915cd9f6c38cb6d4,26,51),(0x4f224bd69a1164bab138e018,29,40),(0x1635fc5766c7bdeb41aa3fb2,31,45),(0x23f871fd614adccae173051c,31,48),(0x1a4ce0882f3172a35b6fdbae,32,45),(0x3cf0d552bec60cb94812ae6,32,53),(0x3441bb66458eae4747110988,32,54),(0x16388dd97604fcf30e0a0a6c,33,35),(0x3c33073c9c36c159af432178,33,45),(0xf08d846dd5be466e8abe4ee,33,48),(0x3406c9d62c949a2bafb30bf8,33,53),(0x2e903f87e87ececbf05357dc,33,54),(0x92c7d76f72576727e8f7adf4,33,56),(0x2e6498d16bc6cccdafeb95a,35,38),(0x227535933f1fe8046bfcf8de,35,39),(0x233946ad16294798e4a132fa,35,41),(0x85c486d5305f2dd7fcefa82,35,43),(0x1fca1a3caf056670f4890c4,38,45),(0x11f07d5e0269a36edd265609,38,48),(0xd57d758d4aa43c65d338cc4,38,53),(0x1491dcebe538bc64626a6c69,38,54),(0x1b0a7012df7401e130874d49,38,56),(0x437474f8b2516bba7c2e731,39,40),(0x1136b8c359f156d60730119,39,43),(0x6ef482b7e498bf74b15e145,39,45),(0x6ba78c4328755a4fca72a57,39,46),(0x3f03e90285382b36dbff23e,39,56),(0x4037869cd2bf45b55f9597a,40,41),(0x1e78279797e77a69f4539a0,41,54),(0x8a65128012b40cbe062d040,41,56),(0x40068915d372885e263a1a5,42,47),(0xa21919a4e4c6e2d452552c,43,43),(0x6610d62e8c33bf5dc1828e2,43,48),(0xa16bc6865fa1028097d8322,43,51),(0x8656380fd3a9bfeda493bea,43,54),(0x2286eeda8e915ec630fe7bd9,43,56),(0x3552413bdfaab7cb28d34b6f,46,46)]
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
theorem conclusion : AffineWireTree.Solves t1172 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1172

namespace W113Vega13.C04.N1175
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1175.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x100fa72480eb1d94c728c,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c021e3314311430192d012b0a230a1d021c021b180e3c15]⟩,⟨2,0xe72c3b2877d6c9b54c50,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c020a33052d0a23041d020e040d0f0d]⟩,⟨2,0xb1ed4111bac8813e4de6,0x1002100111000,[.raw 2 0x1fdf57f 25 0x132021e3314311430192d012b0a230a1d021c021b180e3c15]⟩,⟨2,0x81dcfa9b3b656bae0a32,0x1001200111000,[.raw 2 0x1f7f57f 25 0x13202193319311930012b012a3224141f0a1d0a0e0a0d4b15]⟩,⟨2,0xcd6fd3eaf409761c4d8,0x110110102100,[.raw 2 0x35d77df 6 0x13002012e02]⟩,⟨2,0xf6275707628492cfd852,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x2933101962e0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,0x8e1b746d45eeaa334590,0x1001001010211,[.raw 2 0x1f7ddf5 27 0xa3319310f2e0f2c012b0221021f061d04180c0e020d2817013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1175.length) := [(0x156650bdcec0fc4d9d68,0,22),(0x9ccd0ffb8f01a08153e8,11,14),(0x1d3cea69080888979f2f8,11,15),(0x2920a50acc0960f0eafe0,13,46),(0xe147682fbedc498f502,13,47),(0x2bf7904f249e2537313cc,14,34),(0x3933eeb92a2ec77370d98,14,35),(0x5919b05caee14e6778a8,14,47),(0x86596cb6ba741cc9bf50,15,34),(0x326b8b73440923b9b2374,15,44),(0xf1392d8313177c71a1e2,15,47),(0x48679004cd0eb974b74a0,16,34),(0x6678f8658c420cf55858,16,35),(0x335f5e5abe3e0ced11c0,16,45),(0x186dffd0c064b747350e6,16,46),(0x2019791cb6217a746c1c,16,47),(0x447a9bf8fc03275ec48,18,33),(0x156650bdcec0fc4d9d68,18,34),(0x156650bdcec0fc4d9d68,18,35),(0x6442c49b73dfa59bbefa,18,44),(0x1968f389cb8d19c72f5a6,18,46),(0x17475d0746e18a9b4d6fa,19,49),(0x3614e24148d4672264e,20,45),(0x357fc9da84e276c20984,20,51),(0x189dc21323cd9a6027462,21,49),(0x4038bf67ff7839e4d0c6,22,44),(0x19de112d78ba4d4279e0c,22,46),(0xce7c3549ee48995ab00,23,29),(0x5e082214d14828a8a0a,23,43),(0x2d790aba4227db313bd30,23,45),(0x39fbad2945801799c2038,23,49),(0x13d393ae5d91bb1542584,23,51),(0x142db22d20b2135c1e54c,24,34),(0x402017de943494c65f1c,25,29),(0x24c06fce27803b092be08,25,36),(0x824678c2b5bc671cbe42,25,46),(0x8b36be1fb0f468d3a7cc,26,36),(0x96cbb92798ac49e481c2,26,44),(0x832fe18a9cab4e1c4340,26,46),(0x2c4c842527c94fc19332c,26,49),(0x192787cc6bcda358817bc,26,50),(0x15e72654188f7f566a32,27,43),(0x5a2009ae1baadd89ffeb0,28,36),(0x230beeb8b88acccf5f310,28,50),(0x233b1a80f438700522790,29,36),(0x1004477647355403aff6e,29,37),(0x22360a319755bd24a9eea,29,40),(0x65d8641fcfdce80f058,29,42),(0xe98be585ca563212869c,29,49),(0x7ca596e5d95ce56e0c3e,29,51),(0xc1c4bc005a80f213914,31,31),(0x7d4a20075e7dcab4ccc,31,32),(0x2a118e36040de05cabec,31,33),(0x4fe742960641f9ef7fc6,31,43),(0xb2fcd3fc038aac3e4080,31,51),(0x3b824ddadc98afe6b49a,32,45),(0x9d5b28283b5ccf040a3c,33,35),(0xeeb70ee28c3f9ef418aa,33,45),(0x1f8574b45da3a410b8e24,33,46),(0x25d19b197e6c67745c64e,33,49),(0x223d4dfc7e0193af624,34,38),(0x28e4d41f80d891de2272,34,42),(0xb74a71142fc48a414be,35,39),(0xe2298b8d03ccdc2db2b2,35,46),(0x3ccd1316b77a99061202,36,43),(0xf40f346a9e78cea3e9b5c,36,51),(0x2d90971a904c67c2a868,38,48),(0x500bd74c5cd5af516187,38,49),(0x336306d01b4539f78bd9,38,50),(0x2b9f9a925538f83f8fb,39,43),(0x2a1df320b2addf2dceb3,39,45),(0x29c500e158e3c91c6502,39,51),(0xe96d878d9d6c1645b93d,40,51),(0x41f77f14dd64c6e94d02,41,45),(0x9c4bd03d94adbf0f8e1,41,49),(0xc8a540008de3aed975,41,50),(0x19376da415bb28f2004,42,43),(0x37d3c0de49181adb0d91,42,45),(0xd065479f25675b864d4,42,49),(0x20dfc5bf5b98c659d54,43,43),(0xc59ba30805faff9e8b0a,43,49),(0xa4701fcdb92d3380c953,43,50),(0x2edb222322d75f33f09bb,44,45),(0x15c600ecf1b44255599d2,50,51)]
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
theorem conclusion : AffineWireTree.Solves t1175 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1175

namespace W113Vega13.C04.N1176
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1176.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x1593e78e8e8fa7660,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020704]⟩,⟨2,0x93f326ae334cee8,0x2111011000011,[.raw 2 0x3575ff5 8 0x133020704012c02]⟩,⟨2,0x301784f70e45f958,0x110211000111,[.raw 2 0x35f5fd5 26 0x196317d30062b012901fa24461f3c1b0a0f320d02ac13013202]⟩,⟨2,0x604f5c6937696584,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x2933101962e0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,0x17b379110fbfed84,0x1001001012011,[.raw 2 0x1f7ddf5 6 0x12e02013002]⟩,⟨2,0x6e1945cbdd9ac88,0x111012001011,[.raw 2 0x3577f75 13 0x12d021931012b012632241909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1176.length) := [(0x1c87587d595faf00,0,18),(0x2703283390a91d9b0,0,23),(0xdf347e0316a5dbf0,0,31),(0x5310b5c88a73ba218,0,51),(0x24c84951c8165a50d0,4,36),(0xa06275d6d4b84010,4,51),(0x4a7ae6b2b5aa5f00,7,32),(0x19a3902864a64468,7,40),(0xa0e82c4f812034430,7,46),(0xb3101d23aa8f3988,7,47),(0x1c87587d595faf00,11,32),(0x3e54dfd6634343180,11,35),(0x2c937a43dba581700,11,51),(0xaec8b685c383dac0,13,34),(0x19c51c9f1857367b8,13,45),(0x305acccd3b5fcca0,13,49),(0xc775ff7ad73da380,14,34),(0x65ad74b8abf03854,14,45),(0x80610e34122e9380,14,47),(0x1a23e63b93d739b00,15,34),(0xfab1f5956046d488,17,45),(0x2d0d8efe2c939ee8,17,49),(0xdbbc08af99827c8,18,43),(0xe43ac3eacafd780,18,50),(0x53537f35e59af498,19,49),(0x807153eb48504c8,20,43),(0xfab1f5956046d488,21,45),(0xb7501d9abeccc58,23,43),(0x5c9ee67a0d290748,23,49),(0x4f04aec6cbb93db0,24,36),(0x1f27cf3351aaf3fe4,24,48),(0x21ce6dd94124b07f6,24,50),(0x1ddf0adbc7a3484b0,25,35),(0x50f273ff118650ac,25,45),(0x80610e34122e9380,25,47),(0xcb79615154d9e620,25,49),(0x1de7d0eda40862d2,25,50),(0x7446a55e777af838,26,45),(0xb8ac389e54382d28,26,49),(0x102f6be96d8f0fafa,26,50),(0x4c020efbc046af0,27,43),(0x2733ceda516f1df0,27,48),(0x12b80f5cf8c2cf200,27,49),(0x30f0d3c6ec3255fc,27,50),(0xebaeff7fb8012b88,28,45),(0x722bcb4220dac20,29,29),(0x93dbaaeffc267260,29,37),(0xba4aea3870cd710,29,43),(0x10300f4bd797de710,29,49),(0xefa4967056d678a,29,50),(0x1d9ec12f3ec0dcb8,31,43),(0x165e70068f26acae4,31,48),(0x1ab399997ba4930,32,42),(0x183d2186894fbebba,32,50),(0x1e73c518071b898,33,43),(0x19d438f2135bf8e44,33,45),(0xb7c4a206d84c937c,33,48),(0x1456b34e172bded38,33,49),(0x174892c5ef063785e,33,50),(0x13669b9705b30130,33,51),(0x1f2a6feb31a1a18c0,35,47),(0x3cea36c9ee3c458d8,35,51),(0x8ccba6fea7f4ef408,36,40),(0x1feebc2f74e44bd90,36,44),(0xf7d32a56e6aa7c0,38,45),(0x80d21120863ad44,38,48),(0x1b1bf76dedc87718,38,49),(0x26a36002358828,39,43),(0x3cbd6df09b157a4,39,48),(0x174325b1d267f6ac,39,49),(0xed18bc5477acbaa0,40,40),(0xc5908d0a0680e78,40,43),(0x1cb6e4a5d12009f2f,40,50),(0x18c1b9d34ec052a0,41,45),(0x23142634787e208,42,43),(0x2ac0267bb2aa505c,42,44),(0x245257934cd088da,42,48),(0xef38fdedcd74a8,43,43),(0x1c97b8dee22097d8,43,46),(0x840ea4760d53bc3,43,50),(0x5c47d6b66fc1fc604,44,51),(0x2866839531b3feb3c,46,51)]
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
theorem conclusion : AffineWireTree.Solves t1176 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1176

namespace W113Vega13.C04.N1183
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1183.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xe69532d46d86ff395f4,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13802012802]⟩,⟨2,0x6abbafd1ee974f24d6,0x111011000211,[.raw 2 0x3575ff5 34 0x48d3604bf3204a62d172b012a022601e61c01e61b141a01dc0e0a0d0da417012c02]⟩,⟨2,0x1052663728503e8b124c,0x1000100111200,[.raw 2 0x1fdf57f 34 0x12c02048d3604bf3204a62d172b012a022601e61c01e61b141a01dc0e0a0d0da417]⟩,⟨2,0x49a40ab01a6a38dc914,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13402013002]⟩,⟨2,0x7f022276ad07b012e1a,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x2933101962e0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,0x5ea6d29c240372bb7c,0x2010110001110,[.raw 2 0x3dd7f57 8 0x133020131020b04]⟩,⟨2,0x17cb659e713d0e13d0a,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1183.length) := [(0x11484e034ac905cde4c,0,39),(0xbf88f5ea4619809a3cc,11,18),(0x46a3e8a3c4d80761ace,13,44),(0x5131a2ad4689f3616d4,13,49),(0x10f96f0b5d72ac2998a6,14,49),(0x17ad30c341876efeacf0,15,34),(0x1161c4d7ed688af1260c,15,44),(0x728f972f2f15f79150a,15,55),(0xbdea40d47919a20e18,16,29),(0xccda81e09ed46d8d0a,16,54),(0x7d139663cb8c3f15528,17,34),(0x4f76dcad0e40134fa2c,17,49),(0x48ac9e3234564afb78,18,18),(0x17d88c99d8dc45179a88,18,34),(0xcd0a3a48716631a038,18,43),(0xd00b472775d05194c82,18,45),(0x9bd0320c9fb7c857bb4,18,49),(0xe3822ec237ce039c8,19,43),(0x380fc788989f9373326,19,45),(0x6e9725d822679fcf134,19,49),(0x94b274c68b87bae92,20,29),(0x5df16f6bc499ded3b8c,20,45),(0x6cc5e9357977fe29450,22,45),(0x4e782b806f683544a,23,29),(0x103e0b7c49c8961af968,23,45),(0xa563efe1b9fdcf1a6,24,29),(0x24ee0dc4904674dcc,24,35),(0xc7a87dcc16f0308bc8,24,36),(0x84dd2c9341f9e6a7be,24,39),(0x2e23cb9d9d6e6ac8f9c,24,51),(0x2673ad277e65ea08740,25,25),(0x26d4646d9881aa14438,25,40),(0x546f1249261b87162,25,43),(0x27be20f55da3882f2f8,25,46),(0x2d9766c05745c915d180,25,49),(0x1e5bb67bf7d7a5a01c90,25,51),(0x46c811ea8d5316c24a0,25,55),(0x514b0a3be136475b838,26,34),(0x26f34e0b8ce93e0532a,26,46),(0x63e13cb623c8477218,27,34),(0x6d2d70cbf8b0f0e1de,28,29),(0x4a10dd56bb3fcda768c,28,34),(0x296d127ac5495fe6faa,28,56),(0x4fddce9dbd1b1880afe,29,30),(0x72e0818ce71636c9dc,29,31),(0x3c0fb7321acda2283b,29,39),(0x3055d6cf8ee169cd8fb,29,40),(0x5b5796211a24a98a0,29,41),(0x5839b8a107fe60ec16,29,42),(0x4b357116a240c74850f,29,48),(0x6ecea43e2572efad7f3,29,53),(0xf02f73cf93c6ac48c0,30,55),(0x823d18ad4de0a1ad386,31,49),(0x46f82c576c7f25b72e0,31,51),(0x387a3f2d74f6e2a7bc6,31,55),(0x2e1a90ef6f6c4ce4318,33,34),(0x173773446085f757b6ae,33,46),(0x2fecda7af4bcfc2090c,36,43),(0x38c6db9738e36a9475c,36,54),(0x41f2e92baeb1251b49,39,43),(0x2e5ffb007e53dfbfab4,39,45),(0x2823bccf07d01bbc393,39,48),(0x8176667bf822ac3768,39,49),(0xe007ef2606d864ace4,39,54),(0x18a9202671314f7bbc0,39,56),(0x42b0205300d26f62545,40,41),(0x3b02e215ba373067fa4b,40,51),(0x4b34ba6245b8fe6fd,41,43),(0x2007ed95b5c2e393ad,42,43),(0x2773ea00eb2cf443b79,42,45),(0x2c5d5ff3f247ab60a0,43,45),(0x1b5dc0b0c53f6c764a7,43,46),(0x2139825a66d3fd06774,43,49),(0x467c532a42802edde01,43,56),(0x1b7e0411afea1ff06c17,44,53),(0x1709e74f503a8143c1e2,44,54),(0x1863be76dc8e416ca590,46,46),(0x211e11152e3a73bd9557,47,48),(0x360a72ec096aaa406a5b,47,56),(0x1478a9d71cce99c2c800,48,51),(0x2a436b579fca3aaf4f2c,49,53),(0x21712e01cf4ba752006a,51,52),(0x2a8332535d0dfe52c636,51,54),(0xc1dc4ca677eee4688df,53,55),(0x3c26dd73f1f96830027,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1183 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1183

namespace W113Vega13.C04.N1184
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1184.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x21abd038d4bad80bcbfcc,0x1100100111200,[.raw 2 0x17df57f 12 0x12c020b0401380132012f06]⟩,⟨2,0xa6b149c0c8fe662e04768,0x1000100111200,[.raw 2 0x1fdf57f 34 0x12c02048d3604bf3204a62d172b012a022601e61c01e61b141a01dc0e0a0d0da417]⟩,⟨2,0xa962af94440f65086ef8,0x111011000211,[.raw 2 0x3575ff5 34 0x48d3604bf3204a62d172b012a022601e61c01e61b141a01dc0e0a0d0da417012c02]⟩,⟨2,0x2aaab706f5b4e0736a626,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020138020b04]⟩,⟨2,0x141f540ac6ad1da3e7d58,0x1000100211100,[.raw 2 0x1fdfd5f 15 0x12c0219311930192d012b0129190b]⟩,⟨2,0xe5587955fce62d0e3a8a,0x110120101100,[.raw 2 0x35df75f 6 0x13002013402]⟩,⟨2,0xa341ee23051d0bb17960,0x110110201100,[.raw 2 0x35d7f5f 28 0x1300202933101962e0b2b06290a20321c3c190a160a13321003c215]⟩,⟨2,0x1f7e2b4b7eaf4829c2bce,0x1010010001121,[.raw 2 0x1df7f5d 13 0x137021938012b0129320b1909]⟩,⟨2,0x11d04ba3510bed1d6a2ec,0x1110010002111,[.raw 2 0x15f7fd5 8 0x137020b04013802]⟩,⟨2,0x4c3fd38ea1198453fa5a2,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x2933101962e0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,0x44de2c0e49292a709c2ba,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13402013002]⟩,⟨2,0x17829ba04d8ebb02278c,0x10110201110,[.raw 2 0x3dd7f57 17 0x193819371930012b0129190b0131020b04]⟩,⟨2,0x2fa85f46fa26e433a3fd2,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013802]⟩,⟨2,0x57e4ea7eb241b954e4320,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013102]⟩,⟨2,0x1055baf63338c83d55694,0x101101110020,[.raw 2 0x375d5ff 13 0x1938012b0129320b1909013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1184.length) := [(0x4403f77f65a7645610eec,0,39),(0x1b95cc789c989f963808f4,11,18),(0x19df073ecbf457e8d4ab4,11,43),(0x1d2c34470d7b02c0ecada,12,43),(0x5f0b46cbb6a95249f1ca2,13,44),(0xb31cc29aa78df03371fd0,13,46),(0xc8a1458237691fc8e1fe,13,54),(0xa9c3e4a194c1b07d5af6e,13,55),(0xd3357f0022be8cd8e762,14,55),(0x4e9200304c3e35bd95dc4,15,34),(0xa9296a25f44062121bc22,15,44),(0xc4b05b3a7220e15b9263c,15,53),(0x3722e97649cfeb17c9132,16,54),(0xb2a6719c0d07485b5cf34,18,34),(0x2eabe87b7eda6fcd7182,18,43),(0x394a6392941612c30c1a8,19,29),(0xc9ac7fe682680770a4530,19,49),(0x98513640116519bacb746,20,48),(0x1901a71a67a8f3b4909f4,21,36),(0x4ea331fa93a36497bd898,22,36),(0x191428b046ed23f91c3fc,23,35),(0xf13213738da8fa146d41c,23,56),(0x40d004a79eb5aff3781e0,24,29),(0x5ad5f70ddcba99bb3e040,24,34),(0x670c03468e9b02b410ed0,24,35),(0xf80c3525adc8f139c19c,25,25),(0x504d13fd6a40d87d87208,25,36),(0x38e4d079ffcd8b000b700,25,49),(0x321fafc9d4005f30ca844,25,52),(0x198df21758a96876d0cef6,26,55),(0x393656bbd747fc2ceb52c,27,34),(0x1d5d19bf1b451fa2ff0a8,28,29),(0x3bd6f7aa7bd3d7086631c,29,30),(0x2fc16b36f1715498306a0,29,31),(0xefd6a78bb6128589c8d8,29,33),(0x43a6c260a68d036f3e7ca,29,40),(0x6127cc331da454981f22,29,41),(0x5942761bb93a80f8a2a4,29,43),(0xa9a97b3d813a9b882cb8c,29,48),(0x1fa274769e75a66469386,29,53),(0x49ef032af4be97ac2c9b2,31,45),(0x822a2f6a79c4908751b3e,31,55),(0x37940ed117b1179fc6630,32,46),(0x6196289a48b9a91c03d4,32,53),(0x1293e5cb98847c9781d0c,34,41),(0x1ca44ebbda2250d07c0e,34,42),(0x5c46944c54fd24460574,36,41),(0x407fe6974b1bdbf87854a,36,43),(0xfcf1b4baa6a6189a7a2c,37,43),(0xb3b2c016f9bcf8e677a5,38,55),(0x71ca80ffcce9a27c8bdc,38,56),(0x2b21c1d5af95fb002ed5,39,43),(0x2445fbd7d2e63c444e3c8,39,45),(0x90f76ed9a950af234ffe,39,48),(0x1bdee5011b48324a2c52c,39,54),(0xa38a869ad881b794fb42d,40,51),(0x3ea8167c5c83320e8406e,41,49),(0x7f4736aefa3ad2aacfa9,41,50),(0x1feb12999d4aa1554a39,41,54),(0x119084ea3b18a89e12c68,41,55),(0xc4113cddd9c5f4282150,41,56),(0x806dc1109f39656ce88,42,43),(0x2c40032d90bfe5e3fb084,42,45),(0xd37bd4ae7e125ebb05b4,42,47),(0x320b8092ee87ed35bf15,42,48),(0x2192be10038b27389bf3,42,50),(0x17297db9efa27528b9c8,43,43),(0x3701fd2702e3e8aa4791f,43,49),(0x320ca334922f086967a9,43,52),(0xdff17116eda16ff8cab1,43,53),(0x32c669fb6a7fda0b585c4,44,53),(0x25a05f9d5030ff0d6ad24,45,51),(0x199a8ab840a54fedd1a1db,46,46),(0x16e200bf0a2f4d708c8f11,48,51),(0x1e4cd45ccde390a41afa81,50,51),(0x149d730bbe37d6e673c80d,51,54),(0x99aa562047535e9863046,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1184 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1184

namespace W113Vega13.C04.N1185
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1185
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1185.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4be1e,0x1000100111200,[.raw 2 0x1fdf57f 34 0x12c02048d3604bf3204a62d172b012a022601e61c01e61b141a01dc0e0a0d0da417]⟩,⟨2,37069,0x1000200111100,[.raw 2 0x1fff55f 12 0x12c020137012f012d022408]⟩,⟨2,9532,0x111011000211,[.raw 2 0x3575ff5 34 0x48d3604bf3204a62d172b012a022601e61c01e61b141a01dc0e0a0d0da417012c02]⟩,⟨2,3441,0x110120101100,[.raw 2 0x35df75f 6 0x13002013402]⟩,⟨2,99062,0x1012010000111,[.raw 2 0x1df7fd5 10 0x12f0201370130012e06]⟩,⟨2,69119,0x110012000111,[.raw 2 0x35f7fd5 14 0x132020137013301310130012e0a]⟩,⟨2,48004,0x110012001111,[.raw 2 0x35f7f55 14 0x1320130012e0601370133013106]⟩,⟨2,77610,0x1010010201110,[.raw 2 0x1df7f57 10 0x1330223040137020004]⟩,⟨2,0x316fe,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13402013002]⟩,⟨2,21028,0x1001201010011,[.raw 2 0x1f7ddf5 12 0x137012f012e022408013002]⟩,⟨2,51041,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013102]⟩,⟨2,52114,0x1001102111000,[.raw 2 0x1f5f57f 14 0x137013301310130012e0a013202]⟩,⟨2,18674,0x101101210001,[.raw 2 0x375ddfd 10 0x1370200040133022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1185.length) := [(2214,0,0),(8412,0,1),(8010,0,2),(8819,0,3),(6444,0,4),(6546,0,5),(6560,0,6),(6816,0,7),(7291,0,8),(7939,0,9),(7066,0,10),(5996,0,11),(6089,0,12),(0x189d2,0,25),(0xdfa04,0,49),(0x9ce69,0,55),(3329,1,1),(7010,1,2),(5821,1,3),(7296,1,4),(6742,1,5),(6702,1,6),(7454,1,7),(7837,1,8),(7039,1,9),(7042,1,10),(7666,1,11),(7405,1,12),(3079,2,2),(6233,2,3),(7628,2,4),(7692,2,5),(7642,2,6),(6532,2,7),(7714,2,8),(7772,2,9),(6038,2,10),(6666,2,11),(6347,2,12),(2545,3,3),(7009,3,4),(7291,3,5),(7365,3,6),(8699,3,7),(7813,3,8),(6897,3,9),(7473,3,10),(7119,3,11),(7218,3,12),(3236,4,4),(6797,4,5),(6797,4,6),(7832,4,7),(7101,4,8),(6921,4,9),(7542,4,10),(6700,4,11),(6999,4,12),(2873,5,5),(5785,5,6),(8058,5,7),(8165,5,8),(7226,5,9),(7968,5,10),(7731,5,11),(7504,5,12),(2900,6,6),(8062,6,7),(8166,6,8),(7293,6,9),(7994,6,10),(7741,6,11),(7534,6,12),(2471,7,7),(5434,7,8),(6888,7,9),(6336,7,10),(7288,7,11),(7219,7,12),(1944,8,8),(5180,8,9),(6981,8,10),(7589,8,11),(8125,8,12),(2644,9,9),(7715,9,10),(8125,9,11),(8549,9,12),(3145,10,10),(6416,10,11),(6321,10,12),(0x9b15c,10,46),(9391,11,11),(5427,11,12),(20461,11,43),(0x1a783f,11,49),(2702,12,12),(0x4bfd09,12,34),(94,13,44),(0xa9f1c,13,46),(0x49ec6,15,34),(0x40a82,16,34),(95234,18,35),(0x3e879,18,45),(0x34d29,22,34),(0x673fe,23,34),(71584,23,45),(0x5178d,27,45),(0x1c2b6,28,34),(0xa74cb,29,36),(0xa28f1,29,49),(0x5b519,29,51),(79294,29,53),(0x3c726,32,34),(49216,33,51),(21679,34,38),(16650,34,41),(0x2c510,34,44),(67863,34,48),(0xa0142,34,49),(0x3c01d,34,53),(0x8b7fa,35,46),(0x1c9e8a,35,47),(0x1ff21b,35,51),(0x23cee9,36,40),(14334,36,43),(45182,36,45),(0x8d37a,36,50),(0x159579,36,54),(3215,37,43),(0xda998,40,45),(0x71a3f,40,51),(3719,42,43),(53271,42,45),(148,43,43),(46203,43,45),(25734,43,49),(34351,43,55),(0x1ed241,44,46),(0x39fd8,44,51),(0x4895c,44,53),(0xb63c7,45,45),(37536,45,47),(0x11a9c8,45,49),(0x2e6aa,45,55),(0x3a4ef,46,46),(0x5086a,46,49),(0x112e55,46,51),(0x982b9,46,54),(0x661c0,47,47),(0x11e8cd,47,48),(0x93497,47,50),(0xae7c6,47,51),(0x55870,48,53),(0xee115,49,49),(0x6a92c,49,50),(0x7e747,49,52),(0x146055,49,54),(0x185f74,49,55),(0x1772b2,50,51),(0x118cc6,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(347,![17,-6,12,12,8,-6,-6,-18,-32,-32,13,40,39]),(2037,![2,2,2,0,-3,2,2,0,-2,-4,0,-4,-1]),(0x1f3a1,![0,0,1,0,-1,0,0,-1,-1,1,-2,4,1]),(49985,![0,1,1,-4,-2,0,0,-2,1,3,0,0,-4]),(112,![16,12,26,-36,-23,12,12,21,-38,-40,12,-9,11]),(213,![40,-37,-16,-39,5,-16,-16,39,40,4,15,20,13]),(588,![38,-15,-40,-12,22,37,37,-25,-18,0,-24,-2,-3])]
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
theorem conclusion : AffineWireTree.Solves t1185 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1185

namespace W113Vega13.C04.N1186
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1186
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1186.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x6cacd,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c021e3214311430192d012b0a230a1d021c021b0c180c0e3c17]⟩,⟨2,0x1e3b0,0x111011000211,[.raw 2 0x3575ff5 27 0x1e3214311430192d012b0a230a1d021c021b0c180c0e3c17012c02]⟩,⟨2,38960,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x2933101962e0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,0x36ce1,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13402013002]⟩,⟨2,87555,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩,⟨2,10104,0x1001010110120,[.raw 2 0x1f775df 23 0xd2b0129072602ac220a1a3c193c183c0d02c511013602]⟩,⟨2,26188,0x110110201100,[.raw 2 0x35d7f5f 28 0x1300202933101962e0b2b06290a20321c3c190a160a13321003c215]⟩,⟨2,43756,0x110102001110,[.raw 2 0x35dff57 15 0x1936012b0126190701340131013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1186.length) := [(11461,0,0),(23381,0,1),(23513,0,2),(22834,0,3),(22976,0,4),(23005,0,5),(23195,0,6),(23308,0,7),(23258,0,8),(23209,0,9),(23383,0,10),(23204,0,11),(23200,0,12),(32843,0,39),(0x5bc56,0,51),(10805,1,1),(23232,1,2),(22335,1,3),(24485,1,4),(21866,1,5),(23094,1,6),(24087,1,7),(23335,1,8),(23640,1,9),(23766,1,10),(23039,1,11),(23463,1,12),(11367,2,2),(24109,2,3),(24101,2,4),(23311,2,5),(22825,2,6),(22685,2,7),(22780,2,8),(22565,2,9),(22754,2,10),(22741,2,11),(22813,2,12),(10727,3,3),(23078,3,4),(21858,3,5),(23428,3,6),(24336,3,7),(23613,3,8),(24102,3,9),(24121,3,10),(23448,3,11),(23708,3,12),(11190,4,4),(23300,4,5),(22998,4,6),(22540,4,7),(22972,4,8),(23013,4,9),(22563,4,10),(23128,4,11),(22782,4,12),(0xc295e,4,51),(0x34d842,4,54),(11132,5,5),(23553,5,6),(24393,5,7),(23740,5,8),(24067,5,9),(24204,5,10),(23509,5,11),(23838,5,12),(11647,6,6),(23147,6,7),(23271,6,8),(23180,6,9),(23172,6,10),(23303,6,11),(23268,6,12),(11131,7,7),(22985,7,8),(22712,7,9),(22409,7,10),(23236,7,11),(22848,7,12),(0x32fb39,7,34),(11588,8,8),(23007,8,9),(23113,8,10),(23234,8,11),(23159,8,12),(11350,9,9),(22926,9,10),(23111,9,11),(23078,9,12),(11242,10,10),(23371,10,11),(22933,10,12),(11638,11,11),(23312,11,12),(0xbd8d6,11,34),(0xf5ebc,11,47),(0x1348da,11,49),(0x1f2c2b,11,54),(11582,12,12),(0x1c0bfe,12,34),(0xad6cd,13,44),(0x4c1ca,13,46),(0x880a8,14,34),(0xa0ea4,15,34),(0x40106,16,49),(0x3c794,24,29),(0x83ca3,24,34),(0x9a8e3,24,40),(2547,24,43),(0xa4f9d,24,45),(0x3a330,24,50),(0x1b550,25,29),(0x330c8,25,46),(0x36a76,25,47),(0x29ea6,25,49),(14190,27,43),(0x77979,27,49),(3432,28,54),(22756,29,29),(0x732e9,29,36),(9888,29,39),(44776,29,40),(9666,29,43),(0x16262a,29,49),(31541,29,52),(0x4d2f9,29,53),(0x103c42,29,54),(0x57edb,30,49),(0x3dbc2,31,49),(98231,32,53),(73167,32,54),(0x317833,34,36),(0x20801a,34,44),(0xe81bb,34,47),(0x235eba,34,48),(0x263c0f,35,46),(0x4c11f9,35,49),(0x1a8237,35,53),(0x1116ec,36,49),(23870,37,43),(10082,37,45),(82153,37,47),(0x131905,37,48),(2162,39,43),(7974,39,48),(38165,40,53),(0x71faa,40,54),(2437,42,43),(0x2851b,42,45),(16247,42,47),(38633,42,49),(2688,43,43),(0x1fb01,43,48),(38238,43,49),(18839,43,53),(0x1c830,43,54),(0xc7f2b,44,44),(0xabf9b,44,46),(0x96194,45,45),(0x9c23e,45,47),(0x29a87a,45,54),(0xad690,46,46),(0x732d5,46,51),(0xec6f5,47,48),(0xa7c71,47,50),(0x82bb4,48,53),(0x38483f,48,54),(0x11b67b,49,50),(0x1573f5,49,54),(0x1e38b9,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(84367,![1,1,-1,-2,-1,1,1,3,3,0,-1,-4,-4]),(284,![10,-1,27,-17,-40,-1,0,-17,15,33,-37,25,-6]),(339,![5,34,-12,40,-10,34,-6,-33,-12,-22,-27,-5,-15])]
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
theorem conclusion : AffineWireTree.Solves t1186 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1186

namespace W113Vega13.C04.N1187
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1187.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1e7a672d89193e9ac,0x111011000211,[.raw 2 0x3575ff5 27 0x1e3214311430192d012b0a230a1d021c021b0c180c0e3c17012c02]⟩,⟨2,0x1984808024a8d2fa8,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c021e3214311430192d012b0a230a1d021c021b0c180c0e3c17]⟩,⟨2,0x9cda060d846ed700,0x110120101100,[.raw 2 0x35df75f 6 0x13002013402]⟩,⟨2,0xf46eee5a7e37a67e,0x110110102100,[.raw 2 0x35d77df 6 0x13002012e02]⟩,⟨2,0xe51fe15c6d8f0e20,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013102]⟩,⟨2,0x1b29b39cb25b77888,0x2010110001110,[.raw 2 0x3dd7f57 8 0x133020131020b04]⟩,⟨2,0xf421ce48f46f39b2,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩,⟨2,0x60afeef1ca319f5a,0x1100100111200,[.raw 2 0x17df57f 32 0x12c020b047d3519313230192f4b2d012b01260a1d141b141928180a0d019619]⟩,⟨2,0x1d1b3a3b9d809b4c6,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13402013002]⟩,⟨2,0x127905a7be7875296,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1187.length) := [(0x31a3efe216c62ccc0,0,51),(0x5732e6c20a0247be6,4,51),(0xd712123187e28d580,7,51),(0x2bddaa564bb75d2e30,11,11),(0x1e2638a31feb6a470,11,14),(0x12ed63e3d8bd862bc0,11,18),(0x1617317bb6eddbf14,13,13),(0x4f5c11d42629eca32,13,34),(0x7604aa0543f3284d6,13,46),(0x3e85f1dee445596b4,13,51),(0x60bc40ca055360b8c,13,53),(0x33adaf8bc545ad116,14,34),(0x1345d3962be749dce,14,45),(0x4c71ce0edba6de7c,14,53),(0x1f194dba841cace0,15,15),(0x21cb2b7aace4ac1f6,15,34),(0x5e358893e9092289c,15,44),(0x2d01c32571348fa72,15,46),(0x2824660bfb3b428fc,15,51),(0x27e95cb949496ac02,16,34),(0xde6a3282e6f1d6b6,18,29),(0xd6a4863fd8ca67a,18,38),(0x7b774a5ef6cb7a4,18,39),(0x14940de356c4e016,18,43),(0x1805aa7fbbfcae146,18,48),(0x447923b0e4b28f1be,18,53),(0x2cd2524ce4ef59a70,19,53),(0x1032033ee1d0acf72,20,24),(0x16179ae6232444548,21,45),(0x44e17af98b47e160,22,45),(0x24080169660242dfc,23,24),(0x915abdbcf6aae26,23,29),(0x29b44e11a620c1792,23,34),(0x7d705bb6ce11b82ec,23,45),(0xdf8b26f8278d04da,23,53),(0xe7540f2bea04ff36,24,25),(0x26e6d6c2a184f2a0e,24,29),(0x3c0b97350f254f4c8,24,34),(0x9b41cb9b224e34e9,24,37),(0x26bbe29b919d1c063,24,51),(0x2976b70620344a4f0,24,53),(0x44a1f3b4e0445ecfa,25,34),(0x12bb2a742caa3a2a8,25,46),(0x869b718f863dbe1c2,25,49),(0x28e0e05ea57f0ddaa,26,34),(0x1439de5678eeebb1a,26,45),(0x21d8230279f90b94,26,51),(0x1ff7b8187a56de7ca,27,53),(0x21c2189ab538dc6c0,28,36),(0xb277fb9ae1e48886,29,29),(0x4d0f39b484dd8341c,29,36),(0x3e11b4d76d9c627b,29,37),(0x142922dd89f27b70,29,38),(0x1f5420534fdfcbaf,29,39),(0x34d7ad742765d4642,29,40),(0x1c9815a54c79a255f,29,48),(0xc23a27e191100f8f,29,51),(0x103f9ac0469040bf88,31,34),(0x501b75786b2e47ef8,31,45),(0xd059bf0a01918cc90,31,53),(0x4e3fbd7c6396b97f0,32,36),(0x224ac48bde8d4c4fe,32,46),(0x1e0890ad7e77c2222,33,46),(0x46c8e7461fed21b7,34,38),(0xba282be4dbfc80a9,34,41),(0x3e1816c595e7684c,34,43),(0x62a4f423294e4d08,38,45),(0x94469de09dc43ec,39,43),(0x16e44a39a06bfceb,39,45),(0x3732f0a7027e177f,39,49),(0x4d7a6695387e1093,39,53),(0xb03dcfbd5e66c1fd,41,53),(0xb08c27e9e86acf20,42,45),(0x29282ebc34a3e39,43,43),(0x4ac5356bb860e38e,43,47),(0x9a2ade82f874bd6d,43,49),(0x26ca6ca27f9bc2653,46,46),(0x433dc387a127105b,47,47),(0x78c8986d169394a02,47,48),(0x1061a0e57ec49c2d2d,48,51),(0xd3542e57572afc0b,50,51),(0x408f98c295cdbae80,51,53)]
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
theorem conclusion : AffineWireTree.Solves t1187 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1187

namespace W113Vega13.C04.N1188
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1188
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1188.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xc19abd8885dea08c6a19c,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c021434463214312d2d012b3223121d021c0a1b1c18140e7817]⟩,⟨2,0x59e27e5e0d75054c06a80,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013102]⟩,⟨2,0xddc1df4c43efbc645f94,0x111011000211,[.raw 2 0x3575ff5 27 0x1434463214312d2d012b3223121d021c0a1b1c18140e7817012c02]⟩,⟨2,0x35dee60c3989e1e0f2724,0x110100201100,[.raw 2 0x35dff5f 24 0x1340203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x2af387173db69b0d6679d,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x12c020a3405320a2d05250a230a22021d021b06191413]⟩,⟨2,0x517abe633ad69c6d13d04,0x110011000211,[.raw 2 0x35f5ff5 32 0x1320264343231192f322e552c022b221d4a180e160a140a1218110a0d028e1b]⟩,⟨2,0x89acb92c1125b226833f8,0x110100102100,[.raw 2 0x35df7df 8 0x13402012e020704]⟩,⟨2,0x170e22edfb70ee8eeac17,0x1000102110100,[.raw 2 0x1fdf5df 13 0x1931012b012632241909012d02]⟩,⟨2,0x307f53e86057d0d4c208,0x111012001011,[.raw 2 0x3577f75 13 0x12d021931012b012632241909]⟩,⟨2,0x105c82e6f642767385ec8,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x2933101962e0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,0x1f948c68eb3791a03fc84,0x1001011010211,[.raw 2 0x1f75df5 23 0x5320f31012b0221041f08180417020e080d1913013402]⟩,⟨2,0x1b19317afe3407e49ca0,0x2010110001110,[.raw 2 0x3dd7f57 8 0x133020131020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1188.length) := [(0x10dca8d8c2244bc91128e8,11,14),(0x10efbeecdee084eee1e40,11,18),(0xc228fe39d11dbe534b108,11,33),(0x17d8a8df9c8dae5d68a48,11,38),(0xbc43ff9592a7ea9b3e20,13,18),(0x2090abf57d5670911e5e88,13,44),(0x29767169681fb8b3248aec,13,46),(0x2d6d4d211a3a764536ee8,13,51),(0x10386cbac8363807257d3c,13,52),(0x114b8a024b43b81e44d38,14,14),(0x50e721c430073a2a4dfa8,15,24),(0x529f43f939a36772e2b18,15,34),(0x754b4b4de12a0ffcda61c,15,46),(0xcec7be9cadec9ed4e678,15,47),(0x248c046c901223f0f6144,15,51),(0x59f6d8c6a980680cb94a4,16,47),(0x2c0464d6b4e39f9e50d01,17,45),(0x51a9947f4124a3fc0c4bc,17,46),(0x23db5c133e21a354e20480,17,52),(0x3a882b8c7bcb75b56b660,18,26),(0xd71fb171c08cdb1c5118,18,43),(0x391d910ecca7893fa1a9e,18,45),(0x22926e89ed917b28167f4,18,50),(0x1fc21c58744094877651c,19,46),(0x64b3808908adbf4fe88dc,19,49),(0x8f32d359c822905230608,20,24),(0x201980ed90809041c2d0,22,43),(0xf0914f0285fc7ec8f03ff,22,45),(0x16a2d8f1c6d4955d09e7c0,23,40),(0x2300af7c09ce6da0ac71c,23,43),(0x10126b6d94cc505795840,24,24),(0x12dd40772a6a30870c258,24,29),(0x5e6c9982796f3809c60,24,38),(0x77112ee80acd4f188b18,24,41),(0xc04f43596c41061f9ded4,24,48),(0x2fbb732c56c29445adc0,24,52),(0x4ee8bbfa2fb831dd0fd68,25,25),(0x2f8760334fb0fca70e08,25,43),(0x19980f0fe6d61b91bbb7c,25,49),(0x2e8157fa7a4a59ab74ba0,26,34),(0x17f20a8bbed91d8809ec18,26,36),(0x57bda5122238da7185ae8,26,46),(0xa3222d19abba19601cf98,26,51),(0x415876f9165917a9a63a8,27,29),(0xab421ccb33c7b06f1feaf,27,45),(0x21946f49e424984aab3fd8,28,36),(0x20d161a28e57e8fc70078,29,29),(0x890c37bddf5558e7f2d0,29,30),(0x60ee25ae0ba077cf8118,29,31),(0xd71f1c77d30935e738c,29,38),(0x6861f8d02e761fec9468,29,39),(0x8ef033e62c1776e4a2c,29,41),(0x1265d56574ffabee401d4,31,40),(0x14a2e06f847db304cb194b,31,45),(0x1e1e7dbb34ff17e32f590,31,47),(0x1753335075f274ac3e68,31,52),(0x2be51892506bd8a2d39c88,32,36),(0x9722fa48fe18f531ca3d8,32,46),(0x70c8609b47dcae17e1540,32,51),(0x11f0406f1adc0229fc8630,33,34),(0x4ca357ad56f9692356b4,34,43),(0x13089cb29e19f1dbaffa6,38,45),(0x134766583a53d6612c2e8,38,46),(0x11dae614343d1813e51a,39,43),(0x8b795a593087e0f9109,39,45),(0x25344661fb6eae22c3c8,39,47),(0x12c3a6931fd2f134caf12,39,49),(0x163f6d89117ec43b7842,41,47),(0x8e38371a227342244402,41,49),(0x2766e78541a9ab70ebc,42,43),(0x11cb44b1b354f37fa985a,42,45),(0x3bcf6c00dc775a208246,42,47),(0x130aeb406848c79e5a25c,42,49),(0x28f7241ddc92a3694f280,42,50),(0x31c02e9053ba6a44e37c,43,43),(0x92c6b0116ed0869cc59e,43,49),(0x734aa40292cc9ad1d02c,43,51),(0x2399dd250680686c3b914,43,52),(0x23b8db76f658f6911e4b5e,48,51),(0x38ce02fcc299d189cc3efa,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t1188 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1188

namespace W113Vega13.C04.N1192
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1192.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x13e0f1c0,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c024b336432322f4b2d042b04260a1c321b0a1a0a160a0e0a0d02ac19]⟩,⟨2,0x2e07761,0x1010110201100,[.raw 2 0x1dd7f5f 31 0x13602193401b9331e2e192d042b0a220a21021e161d081c1e19281001b919]⟩,⟨2,0x7e3f967,0x101001210011,[.raw 2 0x377ddf5 31 0x193401b9331e2e192d042b0a220a21021e161d081c1e19281001b919013602]⟩,⟨2,0xed9a3c,0x1001002110001,[.raw 2 0x1f7f5fd 13 0x13102192d012b012632241909]⟩,⟨2,0x7b86e9,0x110110201110,[.raw 2 0x35d7f57 27 0x19343730192d022b012932220a210c1e021d021a0c106e17013102]⟩,⟨2,0x81d2e67,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013102]⟩,⟨2,0x8ee6a45,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x2933101962e0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,0x9d317cb,0x1011010000112,[.raw 2 0x1d77fd7 12 0x12f0201330130012e022408]⟩,⟨2,0xad95db,0x1011010201110,[.raw 2 0x1d77f57 29 0x19361934192f192e192d022b0127012632233222320a4b170133022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1192.length) := [(0x9d1be,0,0),(0x13a651,0,1),(0x13a5cd,0,2),(0x13a5b9,0,3),(0x13a5b8,0,4),(0x13a444,0,5),(0x13a5c1,0,6),(0x13a568,0,7),(0x13a858,0,8),(0x13a84e,0,9),(0x13a40c,0,10),(0x13a352,0,11),(0x13a299,0,12),(0x9d357,1,1),(0x13a88e,1,2),(0x13a566,1,3),(0x13a3cb,1,4),(0x13a4c7,1,5),(0x13a4fa,1,6),(0x13a5b7,1,7),(0x13a59f,1,8),(0x13a5bf,1,9),(0x13a69d,1,10),(0x13a729,1,11),(0x13a6d4,1,12),(0x9d1c9,2,2),(0x139ef0,2,3),(0x13a2e1,2,4),(0x13a80d,2,5),(0x13a86c,2,6),(0x13a64b,2,7),(0x13a799,2,8),(0x13a7bf,2,9),(0x13a515,2,10),(0x13a34f,2,11),(0x13a2d8,2,12),(0x9d125,3,3),(0x13a6d5,3,4),(0x13aa26,3,5),(0x13a8cd,3,6),(0x13a635,3,7),(0x13a6d9,3,8),(0x13a659,3,9),(0x13a539,3,10),(0x13a26b,3,11),(0x13a254,3,12),(0xd30b7e4e,3,36),(0x23b90c9a,3,52),(0x9d399,4,4),(0x13a705,4,5),(0x13a62e,4,6),(0x13a648,4,7),(0x13a525,4,8),(0x13a523,4,9),(0x13a63e,4,10),(0x13a5fc,4,11),(0x13a613,4,12),(0x9d1e0,5,5),(0x13a38e,5,6),(0x13a54a,5,7),(0x13a49e,5,8),(0x13a4a9,5,9),(0x13a58a,5,10),(0x13a7ce,5,11),(0x13a6eb,5,12),(0x9d1be,6,6),(0x13a553,6,7),(0x13a39d,6,8),(0x13a408,6,9),(0x13a5b7,6,10),(0x13a8f5,6,11),(0x13a8e8,6,12),(0x9d2ca,7,7),(0x13a463,7,8),(0x13a495,7,9),(0x13a556,7,10),(0x13a5f8,7,11),(0x13a643,7,12),(0x9d2aa,8,8),(0x13a474,8,9),(0x13a687,8,10),(0x13a729,8,11),(0x13a7f4,8,12),(0x9d1f9,9,9),(0x13a681,9,10),(0x13a70f,9,11),(0x13a820,9,12),(0x9d1f1,10,10),(0x13a4c0,10,11),(0x13a3eb,10,12),(0x9cfa8,11,11),(0x13a007,11,12),(0x1c04cc3c,11,36),(0x11844b8f3,11,46),(0x2ad310e4,11,53),(0x9cff4,12,12),(0xb810e1,12,43),(0x2221128e,13,34),(0x78d679,13,44),(0x122ea9a2,13,53),(0xc77fe4b,13,54),(0x1b1ec11,14,34),(0x3ff2a2,14,43),(0x644faa,15,36),(0x1981333,15,44),(0x15ba03b,15,48),(0x7e9f4c,16,43),(0xb81367,18,43),(0x1e3e6,19,43),(0x19e7507,19,46),(0x7afe0bc,22,45),(0x347f8354,25,46),(0x1cd60ba,27,34),(0x1838c81b,27,45),(0x1405b776,28,36),(0x1ef85d3,28,52),(0x1ac3ab9e,29,34),(0x5bf1c9ef,29,36),(0x1a98801,29,40),(0x211957,29,43),(0x11acecfb,29,45),(0x17a08d43,29,46),(0x21105,29,47),(0x16c02370,29,49),(0x1bb82f3a,29,51),(0x199dcc4,29,52),(0x8d74d38,29,53),(0x3bde223,30,46),(0x2a4bd50,31,45),(0x106b61f5,31,46),(0x5cb29db,32,36),(0x21b1566,34,36),(0xe1dfc1b,34,47),(0x51dfcffc,34,49),(0x553f8e91,34,51),(0x54ee7ea0,34,53),(0x64c672e1,35,36),(0x3821bc7,36,38),(0x53095b9,36,43),(0x744568c8,36,47),(0x59084500,36,51),(0x11884d,39,43),(0x21a0f9d,39,45),(0x1090740,39,47),(0x4531a49,39,51),(0x3bfcf72,41,51),(0x3ca965,42,43),(0x1da5e09,42,45),(0x10645d,43,45),(0x228a0ce,43,47),(0x444254,43,52),(0x100358c,43,53),(0x21c50dec,44,52),(0x37d8dc2,45,45),(0x23f11131,45,47),(0x11d0d9e3,45,53),(0x2ae26b1c,46,46),(0x6b3f3e10,46,51),(0x9f79fb9,46,53),(0x3fb0f959,47,49),(0x1a2569a,47,54),(0x180e613f,48,48),(0x11d29226,48,52),(0x1578e071,49,51),(0x3d5c7f4c,51,53),(0x627cdf43,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x70b367f,![2,-4,-4,-2,2,2,3,-1,2,0,-1,3,-2]),(17650,![11,7,-1,-2,-2,1,-16,-3,-17,-17,-6,40,32]),(0x3360d,![19,10,-16,-40,-7,26,20,3,-19,-19,9,-18,2]),(0x3f948e6,![2,1,-1,-4,-3,1,1,2,-1,-1,-3,2,4]),(0x7543f,![17,-14,31,39,7,-12,-23,-4,-29,-29,19,32,40]),(0xaba0a,![9,1,-2,-17,-18,-14,3,-5,40,35,-6,-16,-18]),(0xb795b,![5,1,-8,-40,-12,6,24,13,-17,-4,-1,-8,10])]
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
theorem conclusion : AffineWireTree.Solves t1192 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1192

namespace W113Vega13.C04.N1193
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1193.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,17089,0x1000110121100,[.raw 2 0x1fd775f 12 0x1340132012c060136020a04]⟩,⟨2,38330,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c02013601340132020a08]⟩,⟨2,0x2cdc4,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c024b336432322f4b2d042b04260a1c321b0a1a0a160a0e0a0d02ac19]⟩,⟨2,21014,0x101001020011,[.raw 2 0x377dff5 12 0x1360201340132012c020a08]⟩,⟨2,0x37d33,0x101001010021,[.raw 2 0x377ddfd 23 0x1360219341930192f192e012b012764243223320a3213]⟩,⟨2,64483,0x1001002110001,[.raw 2 0x1f7f5fd 13 0x13102192d012b012632241909]⟩,⟨2,42648,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x136020c04013002]⟩,⟨2,75340,0x110110201110,[.raw 2 0x35d7f57 27 0x19343730192d022b012932220a210c1e021d021a0c106e17013102]⟩,⟨2,90885,0x1011010000211,[.raw 2 0x1d77ff5 28 0x12f025a3655350533042b4820021f021e261702120211040f01be17]⟩,⟨2,49547,0x1011010000112,[.raw 2 0x1d77fd7 12 0x12f0201330130012e022408]⟩,⟨2,80849,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013102]⟩,⟨2,32875,0x1011010201110,[.raw 2 0x1d77f57 23 0x19341930192f192e012b01273223320a32110133022404]⟩,⟨2,74532,0x100101111002,[.raw 2 0x37dd57f 12 0x1330130012e022408012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1193.length) := [(8484,0,0),(18747,0,1),(17822,0,2),(17393,0,3),(18619,0,4),(17898,0,5),(17914,0,6),(16919,0,7),(17841,0,8),(17731,0,9),(17817,0,10),(18399,0,11),(16601,0,12),(8671,1,1),(17135,1,2),(17600,1,3),(17906,1,4),(18335,1,5),(17899,1,6),(18086,1,7),(17872,1,8),(18044,1,9),(18064,1,10),(18080,1,11),(18172,1,12),(8230,2,2),(16925,2,3),(18891,2,4),(18370,2,5),(18222,2,6),(17915,2,7),(17866,2,8),(18134,2,9),(18399,2,10),(18553,2,11),(17087,2,12),(7593,3,3),(17408,3,4),(19043,3,5),(18125,3,6),(19112,3,7),(17490,3,8),(18008,3,9),(19104,3,10),(18816,3,11),(17110,3,12),(0x2739ef,3,36),(53656,3,38),(0xaf0fa,3,45),(0xda209,3,48),(0x1c723b,3,52),(8159,4,4),(17889,4,5),(17687,4,6),(19590,4,7),(17541,4,8),(17749,4,9),(18344,4,10),(17476,4,11),(19200,4,12),(8872,5,5),(17752,5,6),(17131,5,7),(18148,5,8),(17882,5,9),(17369,5,10),(17695,5,11),(18136,5,12),(8967,6,6),(18171,6,7),(17974,6,8),(17932,6,9),(17881,6,10),(17643,6,11),(18175,6,12),(8283,7,7),(18326,7,8),(17916,7,9),(17298,7,10),(17814,7,11),(16992,7,12),(8949,8,8),(17971,8,9),(18145,8,10),(17931,8,11),(17949,8,12),(8975,9,9),(17867,9,10),(17821,9,11),(17878,9,12),(8689,10,10),(17582,10,11),(18098,10,12),(31472,10,43),(0x19d4c0,10,45),(0x27e04f,10,48),(0x137c2c,10,49),(0xf89c4,10,51),(8825,11,11),(18746,11,12),(8101,12,12),(0x5fbc3,12,35),(93857,12,43),(0x82bf7,12,53),(0x3c503,13,46),(3347,14,43),(42680,14,46),(0x4ca94,15,46),(82501,16,45),(0x67aee,18,36),(79000,18,46),(3576,25,49),(0x5e076,28,36),(15866,28,46),(51372,28,52),(92194,29,36),(82207,29,45),(0x1c22d,29,46),(0x2620b,29,48),(0x2fee9,29,49),(0x1d983,29,51),(0x4464d,31,45),(0xee2ed,32,36),(0x265b1,32,44),(0x58771,32,48),(0x27f80,32,50),(0x5cad9,32,54),(0x27577,34,34),(0x91a9b,35,35),(0x10d7b0,35,53),(24351,36,38),(18178,36,39),(0x8b8d9,36,44),(0x1ef58e,36,47),(0x2fb0cd,36,48),(0x2c2e94,36,54),(0x24335,37,46),(12452,38,44),(10994,38,48),(1469,39,43),(15407,39,45),(11520,39,48),(19838,39,49),(6660,39,50),(50133,40,40),(0x7abff,40,47),(0x1a178,40,52),(58,43,43),(21768,43,45),(24037,43,47),(18651,43,48),(1322,43,49),(82861,44,52),(67469,45,45),(0xaa0c2,45,47),(0x50e6d,45,48),(0x1034db,46,51),(0x60f5c,47,47),(30893,47,52),(0x76415,48,52),(0x66bf1,49,49),(0x894c3,49,52),(0x63115,50,53),(0xb301a,51,52),(57882,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1216,![16,-8,0,2,27,-8,-16,-2,-24,-24,9,40,23]),(402,![17,35,-1,-4,-33,33,-20,-40,-4,-4,-12,19,-2]),(690,![25,0,27,40,-20,-14,-7,6,3,-1,-14,-22,39]),(904,![16,-9,-1,-36,-35,16,-2,40,-10,1,19,2,18])]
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
theorem conclusion : AffineWireTree.Solves t1193 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1193

namespace W113Vega13.C04.N1196
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1196.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x14dff61c614c6f5ee82bb4,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c021935143419331930052d012b0a1f021d02190218020f140d3719]⟩,⟨2,0x7f427ced795eb60fddaee,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013102]⟩,⟨2,0x1d696d3492350294e1092,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13702012b192801261907]⟩,⟨2,0x16854812f94e914e44d0c2,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13702012802]⟩,⟨2,0xaef598caec8a01d37c7e6,0x1000100211100,[.raw 2 0x1fdfd5f 38 0x12c0201af3501af3302933003a92d042b0d2a0a290127322402de23019622141e461905ee1b]⟩,⟨2,0x4353acd4787a2dcbab712,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13402013202]⟩,⟨2,0x268c39f89af49c33366d4,0x1001002110001,[.raw 2 0x1f7f5fd 13 0x13102192d012b012632241909]⟩,⟨2,0x1004f4d634bdd3eb43a67a,0x111001020011,[.raw 2 0x357dff5 29 0x1437143628351433142d012b0820081d021c0a0d551501340132012c06]⟩,⟨2,0x9eecc5b056b70f51e1bca,0x1110010000121,[.raw 2 0x15f7fdd 21 0x137021935193419331930192e012b012732241911]⟩,⟨2,0x272c9b30f6bf4f57db1a6,0x1100100121100,[.raw 2 0x17df75f 14 0x1360132012c0601350134013206]⟩,⟨2,0xc4f8a320c7362208c0ae,0x1011010000211,[.raw 2 0x1d77ff5 17 0x12f0219331930192e012b01263224190d]⟩,⟨2,0x23430f474c52480f0f2be,0x100101111200,[.raw 2 0x37dd57f 17 0x19331930192e012b01263224190d012f02]⟩,⟨2,0x1c8b0c3645cba511107fa,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013702]⟩,⟨2,0x17977e8309c169f8ffcd22,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x1310219343730192d022b012932220a210c1e021d021a0c106e17]⟩,⟨2,0x2fedc98dde434219f44e2,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x2933101962e0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,0xab26e4c99a57970a67fe8,0x1021001010011,[.raw 2 0x1f7ddf5 15 0x1370235012e012c0125020b013002]⟩,⟨2,0x5a41406fbec52bec31f14,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202013402]⟩,⟨2,0x33114cb5368e3412f5b3a,0x1010110200110,[.raw 2 0x1dd7fd7 25 0x19371935193419311930012b01273224191101330130012e06]⟩,⟨2,0x1c7c3b0c6eac9bed96774,0x1011010200110,[.raw 2 0x1d77fd7 25 0x19371935193419311930012b0127190f01330130012e022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1196.length) := [(0x56988dae1857ef8e8688,13,43),(0x3309d61ac1adaaf787a16,13,44),(0xab75572bbdbe36dc74fa8,13,46),(0x231229663a928f6d0b6542,14,46),(0x249b44280292c7fc315878,14,49),(0x12c79f96112bcf7ba9d0e,15,43),(0x70411dd8376744d9fde4e,15,48),(0xeaf896e8c4da9c4e74bd8,16,34),(0x279e0efcfb2125c7bb0668,16,48),(0x283208c4197329aa182fea,16,51),(0x23865257a06bcddf0c74a4,16,54),(0xb817284c251cf77d5dd4,18,43),(0x6eb57a7955bd9c62b1b3c,18,46),(0x344a0d7b2e805e42a8c87e,18,49),(0x13752688a5da51eace2310,18,54),(0xc45b2b1c6af212a11ba26,19,46),(0x8f56e65d867aeb5255d0c,19,49),(0x6b82247e1b1d39cf260,20,43),(0x1b9ea6b3d883237e2ab630,20,45),(0x2c4a6d1a518eeb2c50dcb4,20,52),(0x85159432c8f696f659764,21,52),(0x19577617d0b415185fea,22,43),(0xd295b93a46b0aa3734780,22,52),(0x398f6d8d912e5ad1b5c160,22,55),(0xf67f1d082d61bda73b8e,23,39),(0x3288036f95b94ed6275abe,23,52),(0x9ba4c67c6010111f383dc,25,46),(0x9ea58b402fef945391ab6,25,47),(0x10600eb44ebed1488b1d0c,25,49),(0x3cad060cbebd3bbc7cb8a,25,52),(0x10db5959d778eb8bb041a2,26,44),(0x130cb51af802a287a3c032,26,46),(0x188b314fa7ea15e1afefa8,26,53),(0x367028abd03d460c94f888,27,36),(0xb2f5810b9c03934d41874,28,29),(0x24ccc42f68dca3a24024f8,28,36),(0x165ac9847d9987e400cca0,28,53),(0x121369d474801467f634ec,28,54),(0xc4cc15721fa33fdc91cb0,29,34),(0x6a86426b8ad3840ae2348,29,35),(0x30847f0647c6da607db0c,29,43),(0x12bd8c1a3cc6b13f41e58c,29,51),(0x289c548031f852c93d8c74,30,53),(0x20104e44a854cc2339436,32,45),(0x11774037a0273cdb023a7a,32,48),(0x46ec568e9454660920e98,32,54),(0x358fba11821bc9e4c0a4ea,33,45),(0xf59e31013215b9bdfa372,33,54),(0x5497b806e4937d97639b0,34,41),(0x3a9d9fa011b56dc024b00,36,38),(0x21efafeaf33e61b7ef0d2,37,43),(0x1b2d58a3e47349c36f7ad,38,44),(0x6315faac96f34cee394f,38,47),(0xf708dc2df8f869bbcc78,39,43),(0x40a37b02169958de52e66,39,45),(0x2f694c47295d9fb8011a2,39,47),(0x91f759e412e796f18a06c,39,48),(0x2185d4547a17551d2dd15,39,50),(0x5f86cb0144e5b6dcdfcb7,39,51),(0x29ad5f121c9383089f5aa,39,52),(0x48878425757b86eb84206,39,53),(0x31116ddf94f8da05a24de,41,45),(0x8f15c305da67bc2609235,41,53),(0xc01357823cc7b297bcc40,43,44),(0x397186a74e357d1675c57,43,47),(0xf1340b86c513aad9a0d6,43,49),(0x32d02e5076d871750a9c6,43,54),(0x9076462d7fb729c241990,43,55),(0xe9ef43b44f8fe871ab95e,44,51),(0x388375c2311756688d3fc4,45,53),(0x21ed961915ab0511e33f1,46,51),(0xd81b1b9aa7425b56a29d7,54,54),(0x1dd351957458ec9bfa26e8,54,55)]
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
theorem conclusion : AffineWireTree.Solves t1196 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1196

namespace W113Vega13.C04.N1197
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1197
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1197.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4695d8f03afc62052d9eae,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c024b336432322f4b2d042b04260a1c321b0a1a0a160a0e0a0d02ac19]⟩,⟨2,0x265104256703bae84b592a,0x1001102111000,[.raw 2 0x1f5f57f 13 0x137012e012c01250209013202]⟩,⟨2,0x3f25b7f6e3c90ceeae2f20,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c021935143419331930052d012b0a1f021d02190218020f140d3719]⟩,⟨2,0x17e58441be94b11ada1e2a,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13402013202]⟩,⟨2,0x2a9a43b4e8afc6b2021358,0x111001020011,[.raw 2 0x357dff5 14 0x136013501320601340132012c06]⟩,⟨2,0x380569b8e083f6d36391b8,0x1102111000,[.raw 2 0x3f5f57f 8 0x137020132020c04]⟩,⟨2,0x8ff554246b8c8b3a71708,0x110110201100,[.raw 2 0x35d7f5f 28 0x1300202933101962e0b2b06290a20321c3c190a160a13321003c215]⟩,⟨2,0x5f7822b78e2e630d8d61a,0x1001002110001,[.raw 2 0x1f7f5fd 13 0x13102192d012b012632241909]⟩,⟨2,0x17504ff66213dfbc988522,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013702]⟩,⟨2,0x482dc496955d003eb29894,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x2933101962e0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,0x19f0142f5fe8862af76cdc,0x1021001010011,[.raw 2 0x1f7ddf5 8 0x135020c04013002]⟩,⟨2,0x81889d4ad118c010b6a92,0x1011010000211,[.raw 2 0x1d77ff5 12 0x12f02013701360232012c08]⟩,⟨2,0x173e4210442c19b79e56b8,0x1110210000111,[.raw 2 0x15f7fd5 12 0x1360132012f022408013702]⟩,⟨2,0xc595e888e07be0199f51a,0x110110201110,[.raw 2 0x35d7f57 27 0x19343730192d022b012932220a210c1e021d021a0c106e17013102]⟩,⟨2,0xbbf67af9f676acaf82dc0,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013102]⟩,⟨2,0xd427f199f6a05be9ef72c,0x1201111000,[.raw 2 0x3f7d57f 12 0x1370201360132012f022408]⟩,⟨2,0x3514b95c84539ddf8fcbe,0x1010010200111,[.raw 2 0x1df7fd5 14 0x12f022402230601370136013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1197.length) := [(0x837c2a9ad8940d20c7c3ec,13,46),(0x72a5710b7d35628203b03e,13,47),(0x6d65b92dbffdc4e73c83d0,13,49),(0x693b0ea0047a4930958e54,14,47),(0x9adfb0e741d1cbe1eedaa8,15,44),(0x18159feca86ecf38b1a804,15,47),(0x9be3995f06ef09e86ffc7e,15,54),(0x90292d65363e08d6c6054e,16,45),(0x803b4a1b358d0c7e124b02,16,47),(0x350918810967ee5d9b3b4e,16,54),(0xce053930ab211c678283bc,18,34),(0x3cdabaff45922d075f2ac,18,43),(0xbd6f1fb34af49225da420,18,44),(0xcd0752ee51946608b87df0,18,46),(0x42226a89cb84665dd938a4,19,49),(0x897c23f092c78d3186486c,20,34),(0x5aee40b869f71814ee97a4,20,45),(0x13826f1a55d093d513ecb0,20,48),(0x235c216645a54c8a425be4,22,34),(0xecbbb77cb10840155b1b2,22,46),(0x109679ece95a2155dcefb6,22,53),(0xa7b370d07ee230c3a129c,24,44),(0xea7d3f4074e58c153e6208,24,48),(0xe138d8bc300f05eb189130,24,49),(0xaee7ab1be8959b73c6c0b0,25,47),(0x27f86a0fe3060e8c34ca9c,25,49),(0x3df3655da0815cbdc7a850,25,52),(0x2993525007fdefe2c7b370,25,53),(0x15edea131a3b93238976d7c,26,36),(0x48f3ff847488a0e4227886,26,44),(0x997128a54463acb91fc9da,26,46),(0x8c257f63da199f6165f0d4,26,49),(0xc706c88b025e195bf99d1c,28,34),(0x8fad8c052f17bd47fb7920,28,36),(0x8f706d5456a926e38f77a,28,46),(0xc0a33f7af2eb749f0a6bd8,28,53),(0x3a7bea6c133c631e0abaa8,29,35),(0x19710d1822ff5384e1266ac,29,36),(0xa772821c828d39ace340,29,43),(0x9bf879417cc7cfa9aa2b4,29,45),(0x18615e672192c692b0fc10,29,46),(0x900850f8baf813a31166a,29,49),(0xa166530bfaf09e94a203ac,29,51),(0xc1554805ed867b3fffb854,30,36),(0xc8fa7bf5772019a1730,31,36),(0x4199e67be11de345a7235c,33,36),(0x2547fdb0c993f2f8dc3098,33,46),(0x13711dcebd92909fbbd00,34,38),(0x575405299b6666588184,34,39),(0xbced4977306ef64cbb86c,34,41),(0x5af1c327192486e4f51b46,35,47),(0x3664f01fa6923efc64f392a,35,54),(0xcb6d5b8936599add9d99c,36,41),(0x2c99d0f691d3071945b8a8,36,43),(0x4a1041904df4b6c61be9,38,47),(0x1a0d526ad988a4c1391e4,39,43),(0x1764e2af917e7ca1ff3d40,39,51),(0xfbd41ede262880cba6f50,39,53),(0xfb391af2d4e82009cfc,40,53),(0xcd71a904c617b0cba644a,41,45),(0x6d03a01326031a7e2bb52,41,46),(0x8cb0e5d7c021ee5ea9a9,41,53),(0xb4f3ef496b8e70bd66b93,42,51),(0xdba0bd9de11865f757ea,43,43),(0xc46711030b5821212e09b,43,45),(0x234cfd2fd3d85b862fb18a,43,47),(0x1713c41fa37fb0b71dbea3,43,49),(0x110d5c9c4f4e91cb55cf19,43,54),(0x7a32d9a57ca2c0322fd5d,43,55),(0x542301b2e7b5d861d4a9e7,44,44),(0x73a86362e2eb165b09ebe3,44,54),(0x4c07e799f1a6725c1fbddc,46,51),(0x754effa04f14fd294262e4,48,48),(0x5a2c71bf9fd7cf8a05d753,48,55),(0x19fb18baf5ba33203951bba,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1197 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1197

namespace W113Vega13.C04.N1199
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1199.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x5fb77e22b27e7a3d0332e8,0x111011000211,[.raw 2 0x3575ff5 30 0x4b336432322f4b2d042b04260a1c321b0a1a0a160a0e0a0d02ac19012c02]⟩,⟨2,0x76cfd7901ed69e60159bfc,0x1000110121100,[.raw 2 0x1fd775f 12 0x1340132012c060135020b04]⟩,⟨2,0xa11703560c14b87cd3bc30,0x1100100111200,[.raw 2 0x17df57f 10 0x12c020b040136020904]⟩,⟨2,0x419e35dbb668c4fb9d17c0,0x1100100121100,[.raw 2 0x17df75f 27 0x12c020b04323655354b3419331e30012b0c1f02190218160d6e15]⟩,⟨2,0x8929fbacee26b33b251f20,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c021935143419331930052d012b0a1f021d02190218020f140d3719]⟩,⟨2,0x6b8cef056983d3b75f59fa,0x111001020011,[.raw 2 0x357dff5 12 0x135020b0401340132012c06]⟩,⟨2,0xc93f7fbef697e5363ebf4c,0x1010010001112,[.raw 2 0x1df7f57 32 0x13702193405a3337d30012b062a7d2804a6246e1d321b641828133c12079d19]⟩,⟨2,0x2a9b09d12aa2dc595c9948,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩,⟨2,0x74eba704ab4278e74c0428,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13402013202]⟩,⟨2,0x623b8b051a692b1a52782,0x110110201100,[.raw 2 0x35d7f5f 28 0x1300202933101962e0b2b06290a20321c3c190a160a13321003c215]⟩,⟨2,0x247691080f901d41701a20,0x120110101100,[.raw 2 0x37d775f 8 0x130020135020c04]⟩,⟨2,0x3c86efdf3e045cdcf61fcc,0x10110201110,[.raw 2 0x3dd7f57 39 0x5a37373601b93501b93401e130282d092b3728062702fc247823018c22041e02ca1b0131020b04]⟩,⟨2,0xc360be87b6e1af673d5062,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013102]⟩,⟨2,0xa5f7c8e268c2f52795651e,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x2933101962e0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,0x827065f6e5fe743ad93edc,0x1021001010011,[.raw 2 0x1f7ddf5 8 0x135020c04013002]⟩,⟨2,0x1566fd7fdb9b63d6d08680,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x1310219343730192d022b012932220a210c1e021d021a0c106e17]⟩,⟨2,0x7c90c4470021911ae8462c,0x1010010001211,[.raw 2 0x1df7f75 33 0x1370205d533182b052a0527132603f4245a20641d5a1b01be182813321107b619]⟩,⟨2,0x1d4dda4d27c28f276dd5d4,0x1001010121001,[.raw 2 0x1f7777d 27 0x13701340133060d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0x73418499ce36a19272ace8,0x110101010021,[.raw 2 0x35dddfd 19 0x1350224020b06193719341933012b0127190b]⟩,⟨2,0x8333443b9dd55813b01f84,0x1100110101120,[.raw 2 0x17d775f 19 0x193719341933012b01273224320b190f013502]⟩,⟨2,0x4a98cc60e86c08dfff4266,0x1001002110001,[.raw 2 0x1f7f5fd 13 0x13102192d012b012632241909]⟩,⟨2,0x3b501529b39471ba2a21da,0x1011010000112,[.raw 2 0x1d77fd7 12 0x12f0201330130012e022408]⟩,⟨2,0x17568b44a37f222d8fcdb6,0x1001010101120,[.raw 2 0x1f7775f 19 0x193719341933012b0127190b01350224020b06]⟩,⟨2,0x1bab8b8f3e763ff8bd988a,0x21001010011,[.raw 2 0x3f7ddf5 15 0x1350201370130012c0125020b020b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1199.length) := [(0xca2fb844066ade99b71e18,3,38),(0x4553685e46a8ab98f1cbd2,11,38),(0x2cc66489bd4a9f67495634,12,43),(0x740d47b6314fa8caede68,13,43),(0x18b4de6b0ca73eae96d52d4,13,46),(0x1d3f9207fad59e940abc30,14,18),(0x48eb036458cb23a4ba414,14,43),(0x3b610c16377f92f1ffe728a,14,46),(0x22bb73a7e139d0df15af968,14,55),(0xd1e682faf6cd53f592c1c6,16,55),(0x14e6ddc0967290f3dea2dd6,17,44),(0x12cb63b84605a76c4699b5c,17,46),(0x78450d65043b4bbbb4034,18,18),(0x17000065d4a4cc6fabd98e,18,43),(0xd1932286674b926a568dd6,18,46),(0x7e764af3af98a22f579c0,20,39),(0x10ef1914574ad6ff9e110a0,20,54),(0x8ad430cd83c9959863fd20,22,55),(0x107e708fdb5d497043dc702,23,48),(0x312a6d5643c80b6ec918ce,23,52),(0x132e8d61e0dc4871376d824,23,53),(0x572346ff4d7dc8bee3b9f4,24,44),(0x1119a8ef331cd7f67f392a,24,51),(0x1d16637b0fa23604d4e7b30,24,52),(0x4f0af586a56e3b07401042,25,47),(0x2f2e80a33df4061b7bf3a0c,25,49),(0x11899a3e4af0ee03a59685c,25,52),(0x4ef14ec4773a4f3d70b714,26,49),(0x3104dec3093660a218c71e6,26,55),(0x101870cf28de425b599112,27,39),(0x12cb43abbe2db66a8578050,27,54),(0x7220780cd750179d142db60,28,36),(0x1366e46d52dbb786eef1438,29,29),(0x59999d10c69081a7274e0,29,32),(0x21ff8bcd086265eea7cf298,29,51),(0xa9b111e0b60136af84f8ec,30,52),(0x12a0f8824ed14b71a77852,30,54),(0x1ef07caca7111288a8b2730,30,55),(0x1364f73d8461530450d1800,31,48),(0x361a51a9f6533957897300,31,53),(0x53e88260c0818c415fe1e4,34,42),(0x1ede18a18c4e9ef345fe92,36,38),(0x5cbd639aded6bb822caa04,36,43),(0x9061a29acc460f85dfae4a,37,43),(0x2c192f60f63738ed3aa961,38,44),(0x50732bca870495db0fd5b4,38,48),(0xf21067060e2c71ec70360,38,51),(0xc765e696e3e0a223fbff,39,39),(0x29bf2f5385a9f78603d4b,39,42),(0x1c299c73f48aa2218905d,39,43),(0x28c5602ac2ff9ebcfd7465,39,45),(0x33ac04405db44f285f40fd,39,48),(0x88a2c7d113e4b1d69a6146,39,51),(0x45fea9608088f3f9ebc261,39,52),(0x530adf441931f02c7b9ba5,39,53),(0x2e9ddfe3adecd63f8745f2,39,54),(0x55388d35c8166b5d5e5243,41,49),(0x345ed9d5613b425f2a6671,41,51),(0x2d2f2bdb4232ca0d4e1222,41,53),(0x8f5fab4caf4996782654,42,47),(0x82c56120d600e8905657b,42,51),(0xd5294bde76e26365aa424,42,52),(0x5ffd94395dbc5060e9ad6,43,43),(0x3e271f99b1e07bb2f1b042,43,44),(0x35034fcae22e1da2058b4f7,45,54),(0x2b1f2e9e69a197fa6e8095d,46,51),(0x2e2e9421a24dee46018194c,47,51),(0x1a8169a15c944b5a71db31d,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1199 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1199

namespace W113Vega13.C04.N1200
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1200.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,3357,0x1100100111200,[.raw 2 0x17df57f 21 0x12c020b0419373236322f192d012b192801264b0f]⟩,⟨2,3400,0x111011020011,[.raw 2 0x3575ff5 29 0x1935143419331930052d012b0a1f021d02190218020f140d3719012c02]⟩,⟨2,0x1d673,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c024b336432322f4b2d042b04260a1c321b0a1a0a160a0e0a0d02ac19]⟩,⟨2,91781,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c021935143419331930052d012b0a1f021d02190218020f140d3719]⟩,⟨2,17306,0x111011000211,[.raw 2 0x3575ff5 30 0x4b336432322f4b2d042b04260a1c321b0a1a0a160a0e0a0d02ac19012c02]⟩,⟨2,0x20046,0x111001020011,[.raw 2 0x357dff5 12 0x135020b0401340132012c06]⟩,⟨2,40977,0x1120110101100,[.raw 2 0x17d775f 8 0x130020c04013502]⟩,⟨2,0x1c8b8,0x101101210000,[.raw 2 0x375ddff 14 0x137020130012f012e022402230a]⟩,⟨2,22359,0x101101211000,[.raw 2 0x375dd7f 14 0x1370130012e06012f0224022306]⟩,⟨2,79659,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013102]⟩,⟨2,0x19fdd,0x1021001010011,[.raw 2 0x1f7ddf5 8 0x135020c04013002]⟩,⟨2,10662,0x1010010201111,[.raw 2 0x1df7f55 14 0x130012f012e022402230a013702]⟩,⟨2,73808,0x1001002110001,[.raw 2 0x1f7f5fd 13 0x13102192d012b012632241909]⟩,⟨2,0x2096a,0x1012010000111,[.raw 2 0x1df7fd5 10 0x12f0201370130012e06]⟩,⟨2,44645,0x110110201110,[.raw 2 0x35d7f57 27 0x19343730192d022b012932220a210c1e021d021a0c106e17013102]⟩,⟨2,3605,0x1101001210001,[.raw 2 0x177ddfd 25 0x131020b041936193519343230192e012b0127322432223213]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1200.length) := [(2284,0,0),(4634,0,1),(5185,0,2),(6396,0,3),(5935,0,4),(4699,0,5),(5559,0,6),(5268,0,7),(5400,0,8),(5410,0,9),(5082,0,10),(5833,0,11),(4703,0,12),(2516,1,1),(4991,1,2),(4026,1,3),(4531,1,4),(5763,1,5),(6045,1,6),(5730,1,7),(5491,1,8),(5819,1,9),(4806,1,10),(5473,1,11),(5723,1,12),(2017,2,2),(5629,2,3),(3900,2,4),(6354,2,5),(5428,2,6),(6735,2,7),(5134,2,8),(6268,2,9),(5757,2,10),(5870,2,11),(6256,2,12),(2052,3,3),(5135,3,4),(5099,3,5),(5813,3,6),(5910,3,7),(4749,3,8),(5075,3,9),(5014,3,10),(4867,3,11),(6587,3,12),(0x577795,3,36),(75542,3,43),(0xfa9b2,3,45),(0x7fcdc,3,48),(0x1cc8b7,3,52),(2747,4,4),(5872,4,5),(5374,4,6),(5497,4,7),(5446,4,8),(5682,4,9),(5461,4,10),(5342,4,11),(5418,4,12),(2170,5,5),(5332,5,6),(4543,5,7),(5312,5,8),(4796,5,9),(4767,5,10),(5094,5,11),(4432,5,12),(2154,6,6),(4875,6,7),(5223,6,8),(4833,6,9),(5781,6,10),(4864,6,11),(4970,6,12),(2164,7,7),(4950,7,8),(4278,7,9),(5330,7,10),(5141,7,11),(5135,7,12),(2538,8,8),(5223,8,9),(5009,8,10),(5586,8,11),(5141,8,12),(2238,9,9),(5229,9,10),(4862,9,11),(4977,9,12),(2323,10,10),(5495,10,11),(5357,10,12),(32782,10,43),(1850,11,11),(5102,11,12),(0x225766,11,36),(0x1958cd,11,46),(2331,12,12),(0x101716,12,53),(0x2e992,13,46),(0x535bb,14,46),(0x669f4,16,47),(0x2c210,18,46),(2340,19,46),(77782,22,47),(0x61102,24,46),(0x223e5,28,36),(0x63c77,29,36),(27447,29,46),(41947,29,49),(52611,29,53),(0x2a1eb,29,54),(0xb8b4f,32,36),(0xe62fb,34,36),(3706,34,39),(0x76dc7,34,44),(0x1e3c7b,34,47),(0xf40f5,34,49),(0x46527,34,53),(0x29ea0,36,36),(48831,36,43),(0x12c3ee,36,45),(0x45b68,36,48),(0x1e4766,36,51),(0xe50d6,36,53),(7872,37,43),(2512,39,43),(22945,39,45),(12796,39,47),(56250,39,51),(9403,39,54),(3518,43,44),(3779,43,48),(11974,43,49),(32178,43,53),(0xa5ecc,44,47),(0xbf352,44,52),(0x7220a,44,54),(0x2cd24,45,45),(0xd7891,45,48),(0x1d0315,45,53),(0xb5099,46,47),(0x98609,46,51),(12827,47,47),(54878,47,52),(0x34cb2,47,53),(0x1c5408,47,54),(0x4ff94,48,48),(0xc04c7,48,54),(0x33e72,49,51),(0x10a043,49,52),(0x100f89,49,53),(80097,51,52),(0x436b9,51,53),(0x41462,52,52),(0xf8192,52,54),(0x53f01,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(18364,![0,0,1,0,-4,1,2,0,4,4,-4,-3,-4]),(139,![31,18,-24,18,-26,40,-24,-9,4,-2,26,-12,9]),(708,![1,11,40,21,5,-20,-16,-14,6,-23,14,-33,-7]),(602,![28,21,-12,-2,9,14,-40,-23,-20,-22,27,28,22]),(424,![12,-18,36,40,-8,-20,-7,16,-10,-15,19,-20,23]),(654,![1,6,-40,26,-7,15,-18,36,8,24,22,-12,-9]),(443,![33,-25,-10,-40,-4,11,7,16,0,1,1,-25,28]),(92367,![2,3,0,-2,-2,-4,2,1,1,-1,4,0,-3])]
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
theorem conclusion : AffineWireTree.Solves t1200 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1200

namespace W113Vega13.C04.N1203
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1203.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3b168c19ad899b438e81b8,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c024b336432322f4b2d042b04260a1c321b0a1a0a160a0e0a0d02ac19]⟩,⟨2,0x12b6e61fac76bf19733b9e,0x111011000211,[.raw 2 0x3575ff5 30 0x4b336432322f4b2d042b04260a1c321b0a1a0a160a0e0a0d02ac19012c02]⟩,⟨2,0x150d8bd9c2fead8e7d3bae,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013102]⟩,⟨2,0x187b4b4c48d9d0231668e0,0x1001001210011,[.raw 2 0x1f7ddf5 32 0x1c83603903102932e102b0b291e20501c1e1a01a0191e156e1308fe17013002]⟩,⟨2,0x3f1dc6a48fa76ed25bc1e,0x110001000211,[.raw 2 0x35fdff5 24 0x13402012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x85c7c097859a53911f64a,0x110110201110,[.raw 2 0x35d7f57 28 0x2330322d022b32246422181e0e1d041a0a180e100a0f019117013102]⟩,⟨2,0xb38770935b209099c79a8,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813013402]⟩,⟨2,0xab01d0b154dc5d8001e2,0x1001001010211,[.raw 2 0x1f7ddf5 27 0x53419310a2e0a2c012b0221041f041d0818060e040d2317013002]⟩,⟨2,0x1e3bd1e46fe95571e5caa6,0x1010010201110,[.raw 2 0x1df7f57 29 0x1360207044b3501e133322c032a02294b283224141f3c1d1e1802ac15]⟩,⟨2,0x36efbd1a6b8eacd17af1c,0x1011010000112,[.raw 2 0x1d77fd7 12 0x12f0201330130012e022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1203.length) := [(0xeca70d49cc436bf724051e,11,53),(0x130a29cf9afadc2259dfe0,13,13),(0xaf0d0bf0535d903ae6130,13,24),(0x6e1d5fbcc2b1265f9b8ac4,13,34),(0x6d16f4bb5ff25edd941bec,13,36),(0x35f0fe18b7a3b4a5170bfe,13,46),(0x4d1e8a37b7003cc4360070,13,54),(0x177ceaa6a5c4b3b9cfdd50,14,45),(0xdc53ceecdb4598e96abd4,15,24),(0x10526484ee34c8ae0afa38,15,34),(0x7f2da70836882c102c8c68,15,44),(0x50a18eb2b7ac6f661e7cb6,15,46),(0x1f0b07af90ce1c299ea46e,15,48),(0x110b03a0b00e17b31f06,15,53),(0x6a43b4e4daf4cfb1c93d9c,15,54),(0xc1be1fbf4fcff72d4958,16,24),(0x44486fb6ad615b296f13a,16,47),(0x3abed0f7eaf212bc6b670,18,52),(0xc68f2ce41a2ec9ac99892,18,53),(0xf93b48d00041a047029b4,20,48),(0x27ad6e9fe7fc0af786b7a2,21,45),(0xb13f30cfa938cbc1886c0,22,47),(0x149129fb552e4afdef6c9e,23,45),(0x14eff4970f5907ac8d8ef4,24,24),(0x26aa9f4824f6a09478b0b4,24,29),(0x7770782d7de60a670c270,24,34),(0x1eb9516ccbeec24fc2b17e,24,48),(0x277ee3b3d687f78ed63266,24,53),(0x10e6e21e0b3c0df3e94d4,25,25),(0x1b7cf9c8bb2146dcfc198a,25,47),(0xc45731bda9bec29128948,25,49),(0x8978addf1e46cb63caf80,25,54),(0x4900c94a1f50302a76f79c,26,36),(0xf1e2eca5f42c08ae5dedc,26,47),(0x73366b484bfa258dcdbe4,26,54),(0x551a7f28ca16705ea9f50,29,31),(0x1200f1cc7626cb1b5a6eb0,29,40),(0xf01372376467b83868ce4,29,49),(0x427051b0cd83fe1c463e32,29,51),(0x905c36890f8c238c665aba,29,52),(0x1d0d147c03e125a5b71a0a,29,53),(0x14f06b477be77f38ddc570,30,47),(0x6b987f0360404ae5f2bd48,31,45),(0x3105e91d40af28de2db0b6,31,47),(0x99ca1fe86115f771ddcc54,32,36),(0x25369c10b4f0d48306a9e,33,45),(0x10d24832c62f602d3533c,34,38),(0x19fd76f7536fd9db32183a,36,43),(0xb6af9aaaa71eda93da522,36,51),(0xbaefbe090cd9ca312891b,38,45),(0x50590b7b9cfda2561d132,38,48),(0xd5d870e0046852106de0,39,43),(0x19c23ba8fa665d2a1944c,39,49),(0x4056c30f8c97f1c3402bb,39,51),(0x38cf8080da3a48b7ff11cb,40,40),(0x7f46fe48c8e8d2ce55e5,40,43),(0xadd37ad33ef33e90f1c4,40,49),(0x33c558d52c8d639e89798d,40,52),(0x8e4c4521f46ac2eea46c1,42,45),(0x142da75aca8b2dbd52dfc,42,47),(0x72d69477a65fdd9f046a5,42,49),(0x19137d1033ff9ea7d572,43,43),(0x3b39ef28bd43c90fa1935,43,46),(0xcf158badfaeda2abfba2b,43,47),(0xf3bad7346f6334dc7fb3a,43,49),(0x1ad4078eb64ff960ddb0a,43,53),(0x7678b75cb695d94634c19,43,54),(0x6e74da63c1789091ba347a,44,45),(0x8b246cc881dfb33bbc3399,45,47),(0x9782946611ba3cb7f6de8c,45,54),(0x901512785771ba33d69a16,46,46),(0xf178a4920f4df5094f89a2,46,51),(0x42d9adaa02109a16e6c3c8,46,53),(0xe5f747e92c4ee12cd399,47,50),(0x17482b17ccf70350449c65,47,51),(0x88160e7be7db5f4886aee6,47,53),(0xbe90c8d12f6335b483ca3c,49,49),(0x4e8255e61ed364686ac081,50,54),(0x13ed9819268fc055e1cac1e,51,53),(0x3ab55a738f7fcf9606e2b6,52,52),(0x1576d44c857c0ad557de89c,52,53),(0x2964b25fc61123f59fb36c,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1203 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1203

namespace W113Vega13.C04.N1206
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1206.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x60a5cdb6e25aee5ed2cf8dc4,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x2933101962e0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,0x1f789a76faf307bdf3de724a,0x110110201100,[.raw 2 0x35d7f5f 28 0x1300202933101962e0b2b06290a20321c3c190a160a13321003c215]⟩,⟨2,0x11e45e2bb1cf6c72687e4616,0x1010110201100,[.raw 2 0x1dd7f5f 33 0x13802143703a433732e282d072b7822261e4c1d0e1a361908184410080f03b81b]⟩,⟨2,0x1a15582288c70bb1959bac8e,0x1010210101100,[.raw 2 0x1df775f 27 0x138020a361e350a330f2e052d012b05280a24161d041902183217]⟩,⟨2,0xe85fb1b5834561ca7031fc8a,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c024b336432322f4b2d042b04260a1c321b0a1a0a160a0e0a0d02ac19]⟩,⟨2,0xabed0726c640169e55fc6110,0x101201010011,[.raw 2 0x377ddf5 27 0xa361e350a330f2e052d012b05280a24161d041902183217013802]⟩,⟨2,0x79948ddf07e2c25ea253308,0x101001210011,[.raw 2 0x377ddf5 33 0x143703a433732e282d072b7822261e4c1d0e1a361908184410080f03b81b013802]⟩,⟨2,0x1dc629343306c8d616b07342,0x1000102110100,[.raw 2 0x1fdf5df 13 0x1931012b012632241909012d02]⟩,⟨2,0x54712cf99b7ab13c520e2cc4,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013102]⟩,⟨2,0xf948bfc0b0a9b1e83d33636,0x101001010211,[.raw 2 0x377ddf5 23 0x5371433052d012b0421021d0618040e020d1913013802]⟩,⟨2,0x23d6cffe2bc80aef6409e5f0,0x1011010000112,[.raw 2 0x1d77fd7 12 0x12f020133012d012c022408]⟩,⟨2,0x1dd1387805216ccc93ff5748,0x1011010001112,[.raw 2 0x1d77f57 12 0x12f012d012c060133022404]⟩,⟨2,0xbcc50594472af8874fa1600,0x110001000112,[.raw 2 0x35fdfd7 12 0x1340201380136012e022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1206.length) := [(0xdefacdff0283d2ca7a85c10,13,22),(0x43098cc1ed771d93d09f485a,13,45),(0x310ae3d2d5e3e0d2d4be6f52,13,46),(0x5e481f6f460c8fbcfc587052,13,51),(0x1b6f938021f392e16276563aa,13,55),(0x264905c6aefad392ab4a5b72,14,51),(0x2d9ee1c8080e46b564e20cf6,14,55),(0x77e35f554de380831ef84a4,15,15),(0xdd0be1f1cb1852283a06e334,15,34),(0x3c76ab10cc3e0819d088b380,15,35),(0x6ebd6b06cf0e09737d379068,15,44),(0xfdb287f96b32f0c29a18a89e,15,48),(0x89b9c112af5df115d73290d0,16,55),(0x188e55ded57791c33c679760,18,43),(0xbc3e9ad51dabc6c7e03edf5c,18,51),(0xaaeed029c17f2b93ae226734,18,55),(0xfb3bbb2d1ca671972892dde4,19,51),(0x5e081f49b5bdac8d63af30cc,19,55),(0x350d8edbd079428cb5f2122,20,43),(0x13bcd82de05eae712467a11a6,20,51),(0x27203523b69827b3357aa946,20,54),(0x43fbdc3580d355c47d9229c,22,43),(0xb6165a15cfccf57d6c675670,22,45),(0x3437cfdd01e7307587525fa6,22,51),(0x7911c8d64aa9c3ab028d3b2,22,53),(0xda83ccfe1a94ca7d72febecc,22,55),(0x65fec1fc8bcbf8ba4cf1cde8,23,40),(0x83c1cb1674a14a04a116cc4,24,32),(0x7d187eb777d36936db66340,25,39),(0x6772cbd1d7b7e5b84c811dc4,25,49),(0x1d007274692622378be3ca1e6,26,46),(0x21b19f90cd4c4d6d6fe18600,26,52),(0xfc94b3137e50a5d4f609d27c,27,45),(0x348021a8411d88c2a1cd2b74,28,54),(0x7dfa5f8a73d9a79296104d86,28,55),(0x3dd80ca4966a4aa8d798ac3c,29,29),(0x9afe1f31a7bba9b3f591e38,29,39),(0x1d81040bf5282eec550a5fd20,29,40),(0x8520efbca1c932e3e27f1a,29,42),(0x25f3a552c9cad3217fd7fc2,29,43),(0x2734aa0881ca529162ac2bf0,29,54),(0x35890c5e12f9e46603ddb5a2,31,45),(0xabab4c37695983ff665c1908,32,55),(0x7430d2e13f1017e781306dc,33,43),(0x16e53254a7cb6e711aa65618,33,45),(0x4aba2930013fc87b3581e3be,33,51),(0x89f6c9e659c5e53ed774148,33,53),(0x4b485c8b3322a166450834,34,38),(0x22f4ded70d1b7eaf259cac68,34,41),(0x1b680200a7b3eb488286a460,34,42),(0x6c4aa488c21d5643a5705e6,35,38),(0x1484f6c6be8ce420a434fa8a,36,39),(0xbec2a55fd0ad9ffbd90f1ed,38,44),(0x4b4cc574e0bebc9757619ad2,38,56),(0x181727da9fb929686802a,39,39),(0x10ad4df858cb8fef89a3396,39,40),(0x1081a2a5123c0d33a02a18e,39,43),(0x298521146595386ec4484f23,39,45),(0x599682d090c6c77435f085f,39,46),(0x88d95e846b22007b02fbfae,39,49),(0x827e341e393a397d320074f4,40,40),(0x10fb3633c6b3d25dbed771ce9,40,54),(0x8ae8604cb9805823ceed2b6,41,45),(0xdf27618fae34354c2804f27,41,47),(0x38eebac075a518a9a413f7d0,41,49),(0xacf9023607fd04066bdd974,41,52),(0xa60275317b91100be6ec794,41,53),(0x4fd303ad6fa7ab8c230d667,42,43),(0x2471d8e16c63fb1f916825d7,42,45),(0x374f8483ae958c452f1a940,42,47),(0xb64e18e757b4b96eaf2f05b,42,49),(0x6f6375c68c2573698abc7cd,42,51),(0x8955099ca3155313a08f68,42,52),(0x38b6568607b54c6940eac,43,43),(0xd79d69c222fc78fcce5147d,43,46),(0xfc6195eae07be53761cec39,43,47),(0xf8730ddf5987c14563f16185,46,51),(0x8c9995dbcb0c690fa677c57f,51,55),(0xfcd1042f81e1f2b686375533,52,55)]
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
theorem conclusion : AffineWireTree.Solves t1206 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1206

namespace W113Vega13.C04.N1207
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1207
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1207.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x13a793c31b6ca9e3ce90e76842,0x201001010011,[.raw 2 0x3f7ddf5 8 0x138020135020a04]⟩,⟨2,0x6f467147f281291a5e275fe82,0x101001020011,[.raw 2 0x377dff5 10 0x13802012c020a020706]⟩,⟨2,0x11222317d154b3e7274550a17c,0x111001020011,[.raw 2 0x357dff5 10 0x138020a04012c020704]⟩,⟨2,0x41e363e34385003eea101523e,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c024b336432322f4b2d042b04260a1c321b0a1a0a160a0e0a0d02ac19]⟩,⟨2,0x9d5fab7981c3cd26470657302,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020138020a020706]⟩,⟨2,0xeb958cee10a34febeb21740f6,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x2933101962e0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,0x2eee4d50d7b2acb7fc297a9a2,0x1200110101100,[.raw 2 0x1fd775f 8 0x135020138020a04]⟩,⟨2,0x8ab82b0d423fabd2213592f5a,0x100100111200,[.raw 2 0x37df57f 12 0x1380130012c06012f020604]⟩,⟨2,0x2e1e2e393e384a07ae1a8d07e,0x110110201110,[.raw 2 0x35d7f57 28 0x2330322d022b32246422181e0e1d041a0a180e100a0f019117013102]⟩,⟨2,0x1b20c10323b0be0244728fe80,0x211001010011,[.raw 2 0x3d7ddf5 8 0x138020a04013502]⟩,⟨2,0x31e11d6b37c39b3abd7c74f6c,0x100101111200,[.raw 2 0x37dd57f 30 0x73370a3605356e33052b3820301e041a02192c180412021101ff19012f02]⟩,⟨2,0x587b3149ca7519b92dc1681a,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,0xd6c50727a872b7d998f896100,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013102]⟩,⟨2,0x2bfee938af9a6439baaa848c,0x1001002110001,[.raw 2 0x1f7f5fd 13 0x13102192d012b012632241909]⟩,⟨2,0x885ee7d6672962ea6aa82e68,0x110110001112,[.raw 2 0x35d7f57 16 0x1380130012f012d012c02240c013102]⟩,⟨2,0xbac0b6f8062c5fffa3ffe5a32,0x110001000211,[.raw 2 0x35fdff5 24 0x13402012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x646e8fcfda630200015a0e4b6,0x100101111002,[.raw 2 0x37dd57f 17 0x13801370130012802240223020d012f02]⟩,⟨2,0x71371e8843b1e12fdd94b6518,0x1011010000112,[.raw 2 0x1d77fd7 17 0x12f02013801370130012802240223020d]⟩,⟨2,0x315d2aa9beaf3d6c7cd0a4b42,0x1011010000211,[.raw 2 0x1d77ff5 30 0x12f0273370a3605356e33052b3820301e041a02192c180412021101ff19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1207.length) := [(0x1203ab5a78c1eca5d1bd20b08,7,38),(0x6e9c8de87a5b962147785ea,10,38),(0x8e19bbb5ab2e3775146432ccc,13,45),(0x35429095129d70276c340cd70,13,47),(0x2e5324748a7a8af885802ca44,13,55),(0x30a99486274900a61eee4255fe,14,46),(0xe07bbe259470a35c642f39ac,15,44),(0x46a6c1d72a725e6b54067d7c96,15,48),(0x401535a1a5ce7932c0209ac842,15,55),(0x9431f9ba05bdd6dc07dd73ca0,16,22),(0x1dd82dfcd125ad19355e0c71e8,16,52),(0x1ccb2dc7edaff8903a1eced3f6,16,55),(0x702d4a1bc8e7447d9b249c8f8,18,29),(0x365b9f622731ae831b44e2fa40,18,36),(0x26b99bff8c7e33437aab9a21c6,18,46),(0x4372d52917e3bdbbb91d48648,18,55),(0x1ae8fbfe71c41c8033a9252b70,20,34),(0xc8e23803c036ac58f9778954,20,39),(0x4bbeb788b4e0b32527cc990,20,42),(0x1963f38160359f5abebe43ec08,20,45),(0x14a7195eb9dd698920750456c0,20,51),(0xc55348855d9460b8fc6959e4,21,45),(0x67cc0cd6cb40155ec8066d3fc,21,52),(0x6932b38102612455b8e132030,22,22),(0x7d62e99259389d743a42b1248,23,45),(0x113dc77d2c9dee65dd5056a858,24,24),(0x14a6b52b1ee45ba960cac0f5c,25,28),(0x126f90c54ab06e0c88b13d428,25,39),(0x1689707283bd7e1912c38657b4,26,55),(0x9add75482f05fff0f83334454,27,46),(0x353da4051c82b510fbaea45c10,28,36),(0xe4228692c801a9f0fb93d7a32,28,46),(0x3d956fe42b9a7b95aa4619c00,29,29),(0xda055b3f6c90fac7120eda02,29,39),(0x20beba3a0624c39e445ed0b35a,29,40),(0xe8b5cb17de0685cb9a26249a,29,43),(0xa054969fa7f18bc94f6e56d56,29,56),(0x22b69acce505ce48f9b8c81802,31,45),(0xd10e56f1c5aacc469b18d2b72,31,47),(0x2e0290d4eaa15a4696de455dc,31,52),(0x29a1362333cc68f02647367dc,32,32),(0xc50042bf69c4aabba43fff48e,33,45),(0x2c5437450070201c28684a6f7a,33,52),(0x6089ef9eeeb8cca09a904add6,34,41),(0x1dafdae099fdbd6393e85cdc4,34,43),(0x781f466b5ef1684a12767ed0e,36,38),(0x412f913cce1e9391f2f2437fc,36,39),(0x73793ff72e447c607643c4702,36,42),(0x4a5c9495eb5b08b5260f182,38,38),(0x467a76fd0101ee45de3b4a3eb,38,48),(0x39e28659fce2c42da032ef2,39,39),(0xb2bb1da8a656ee401316f99f,39,40),(0x5d9a84097b4dd95c53c5460b,39,43),(0x19a317c0a7bcd886d1deaa55b,39,45),(0x11beb7c5655c428e4159f076,39,49),(0x2b285ba395adac3ce03916aec,39,56),(0x2b73859ccb7da439fda6a722b3,40,40),(0x34a0734fbe03b3d23dd0a7a10,40,43),(0x47fc6d0f156f9ea618ee1fd47,41,45),(0xe3835293125ce9c6958b2dd1,41,47),(0x65b0074bc652617605d8091e1,41,49),(0x59babed436cae55a69c6f60ae,41,52),(0xbf5b00b621754534892101a4,42,46),(0x1009807fa75cdb37120c87f7a,42,47),(0x1a01cff360fca984d06589742,42,49),(0x190821c6c4a8cd839072c0dee,42,52),(0x72a051147cf46c0e4b72aa74f,43,47),(0xac587c8fb342de94a156ba50,43,49),(0x80c447d05200ea699190c9f1,43,52),(0x518ea941a24c5ad24c9239fb5,43,53),(0x27ffb4bd378d45d5d5404f5f3,43,55),(0x26b6951065f7800d18f1cc5a2f,44,51),(0x52d210fa1c9e21f66f54d261af,46,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1207 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1207

namespace W113Vega13.C04.N1209
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1209
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1209.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x135433689acd2e00d3e5a9ee,0x101201010011,[.raw 2 0x377ddf5 27 0xa361e350a330f2e052d012b05280a24161d041902183217013802]⟩,⟨2,0xae044293032fd1e86b88104,0x1010210101100,[.raw 2 0x1df775f 27 0x138020a361e350a330f2e052d012b05280a24161d041902183217]⟩,⟨2,0x1e85ccda154c88c34a344052,0x1000100111200,[.raw 2 0x1fdf57f 32 0x12c0219377d3301c832642f01962d072b07261e1c5a1b1e1a280e0a0d04d819]⟩,⟨2,0x9c6b54239e1a5cebeffe568,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x2933101962e0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,0x1feac839302fe50599675da,0x1001010201110,[.raw 2 0x1f77f57 14 0x1370135012e0601330224020a06]⟩,⟨2,0x4218e310fdbeb5399100830,0x110110201110,[.raw 2 0x35d7f57 28 0x2330322d022b32246422181e0e1d041a0a180e100a0f019117013102]⟩,⟨2,0x24992bdb474ab369652cbae,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩,⟨2,0xba36b24e60b2c6355692174,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013102]⟩,⟨2,0x4aba9e9354559dd44f8af3c,0x101001010211,[.raw 2 0x377ddf5 31 0x283619340187333c2e142d072b1621101d2018100f1e0e280b01c319013802]⟩,⟨2,0x47614c8f97d6017b6b1bf28,0x1000102110100,[.raw 2 0x1fdf5df 13 0x1931012b012632241909012d02]⟩,⟨2,0x56de619f725e124c53ccc96,0x1011010000112,[.raw 2 0x1d77fd7 12 0x12f020133012d012c022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1209.length) := [(0x8f1db9146d31831d5db574,13,13),(0x2f64b56a88be4bd7173d63d4,13,34),(0x793974fb205a808ae4a8538,13,35),(0x151a2fc64b58d45739d1a438,13,45),(0x2302478aaa652d6bd32ef464,13,46),(0x25e41211a370594b89794680,13,52),(0x3b1f7e0a21c07f4913038f4,14,45),(0x226b0edc8ca29e1a81f2508,15,15),(0x59604b8343371ce5775388a2,15,44),(0xaa68e52eaee420e952ec466,15,46),(0x669e140da0b21ca2b117d60,16,45),(0x29d5413d35be2101a372f4de,16,51),(0x25c4a8b3deb43ee47a928a52,16,52),(0x141a38336c0a30ffcff1de42,16,53),(0x2dbbf455518100cd962bfd30,18,46),(0x4672f71a45851d96c63f16b8,18,51),(0x13135c2e311c4a975cbf3ff6,18,52),(0xabf53c829fc62ba15a8b2a2,19,52),(0x372d8550c29feb33f7e6182,19,53),(0x1161845ced3eb3f94a07f478,20,45),(0x1c9c73096b03b5faf0e911ec,22,36),(0x8907445c58edba0a86237e,22,46),(0xef2e5814d03ecf4b84fc952,22,53),(0xe2c531ca69618eb1d64548,22,54),(0x1c96d0c1762111fec7c8fdca,23,51),(0x21e1f34cbb6b3991bfff8dc8,24,45),(0x2824824001d9640ce008662e,25,49),(0x999bf7e7186ed47fab32ec4,26,45),(0x174cebf802dff7bfa0cde83a,26,46),(0x87c71313a7edd65b0a18d98,26,53),(0xa10c2792313685d7d78198a,28,46),(0x1267c865ff0934b32c27f78a,28,53),(0x1b7f33765bbaad6ae100a722,28,54),(0xe749285bb1a7e49820654b8,29,29),(0x14190b1e11ddba031389f4e8,29,34),(0x477693d3aed23da512522952,29,40),(0x5605a022630aeba53c0263a,29,43),(0x2b56db4f7448d2dc6be690e,29,47),(0x2bcf0c26c6d7ecbf972332b8,29,51),(0xb665490d4a6666d61138a38,29,52),(0x23040eaf85873ea7eb3d9276,31,45),(0x40835f795d810e44e32c9a,31,46),(0x11c8a28ff93e40ba80cfc032,31,52),(0x98f0b6c61158b7eac709a3a,32,44),(0x6e200afd8df9328b5b13b8c,32,48),(0x15111ac25b35e7de5a222b94,33,45),(0x33384d1f7ede9a30ce815c8,33,46),(0x1214acdd4aae8fc0b0df101a,33,53),(0x25daaa54254e19caf664cb0,34,41),(0xfb7d57fd456f1ea23770c8,34,43),(0x5b71d7be798dd08ff839c56,36,38),(0x66a30c002c20fed47b700b0,36,43),(0x2428e0aa1d8fff54c17a38d0,36,51),(0x3c9a02ab9bd85c131e5acd1,38,56),(0xcbf06b9cf8fa2120d1133,39,40),(0x3094321aceb41966ecbf6f,39,43),(0x1ea7ab1150fa5ad771d2db3,39,45),(0xadb718a4a5ce98538e86d6,39,49),(0x33ab12df1bdc415dd6ca1,39,54),(0x16d55ca480c3f04c082f3ac,39,55),(0x24690b01ab6cc0efaf07b261,40,40),(0x7dd78757b7efa35d367fd79,40,43),(0x182d4b02de64ca7f0423a95,41,46),(0x51f3184061009a3187ce07,41,47),(0x196f85268ceb0e0bc89d3d,41,51),(0x4339a1eed12dbfa4a9df916,41,53),(0x2eaa9d26b0cab77ff01a5f5,42,45),(0x102b81f444f50116403bf77,42,46),(0x138174ece5a686331a8137a,42,49),(0x104d541e1c4980ed1df4897,42,51),(0x693ecacf5d8bdf1df717c6,43,43),(0x6840ff6d953d988a0947a4e,43,45),(0x70ece90fa66b0e783f600df,43,47),(0xeb4e0c03c602242aca31e81,43,49),(0x5cd7379f32ac503010723b,43,52),(0xf966a410c047d051c2eeaaf,43,53),(0x32c1f341121da2150c2bb526,47,51),(0x848107dbe732db72882eb92,51,56),(0x13e5a3a7265b5dd1c226e7e9,52,52),(0x561e5817c113b2a4504be758,54,56)]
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
theorem conclusion : AffineWireTree.Solves t1209 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1209

namespace W113Vega13.C04.N1210
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1210.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x7e50d04311b0892438adac2,0x111001020011,[.raw 2 0x357dff5 10 0x138020a04012c020704]⟩,⟨2,0x6092831020e0e9561948982,0x101001010021,[.raw 2 0x377ddfd 14 0x1380201370135012e0224020a0a]⟩,⟨2,0x168c5c9fd86805fb701e6d0,0x101001020011,[.raw 2 0x377dff5 10 0x13802012c020a020706]⟩,⟨2,0x19cf78aae080bddd9154b4c,0x111011000211,[.raw 2 0x3575ff5 32 0x19377d3301c832642f01962d072b07261e1c5a1b1e1a280e0a0d04d819012c02]⟩,⟨2,0x2063b09c72effa0489424c6,0x1200110101100,[.raw 2 0x1fd775f 8 0x135020138020a04]⟩,⟨2,0x2bb6515da7e8418a6fa3230,0x1000100211100,[.raw 2 0x1fdfd5f 39 0x12c0202ac3702ac3403903302ac3007842d112a21297d2803f42301fa225a1e781928160dbd1b]⟩,⟨2,0x5b15f0db20be69240646aa,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020138020a020706]⟩,⟨2,0x6f1f24e50504c27d1814f1a,0x1000100111200,[.raw 2 0x1fdf57f 32 0x12c0219377d3301c832642f01962d072b07261e1c5a1b1e1a280e0a0d04d819]⟩,⟨2,0x6f699b33a3b8552e67b7eb4,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013102]⟩,⟨2,0x452e846863fbcabc1a38ad4,0x201001010011,[.raw 2 0x3f7ddf5 8 0x138020135020a04]⟩,⟨2,0x2d03daeae428c93e08e1b78,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x2933101962e0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,0x1fff2200de769c33e6ad3c0,0x1001001010211,[.raw 2 0x1f7ddf5 32 0x19366431192f322e322c062b012614210a1d0a180a171e0e0a0d01af1b013002]⟩,⟨2,0x4e00f341e11ec0e0ddd7a16,0x110101010021,[.raw 2 0x35dddfd 14 0x1380224020a0601370135012e06]⟩,⟨2,0x5881bb291a0ea88d0760030,0x110110200110,[.raw 2 0x35d7fd7 15 0x1930012b012919070131012d012c06]⟩,⟨2,0x134a2480ddb397aa73d9406,0x110110201110,[.raw 2 0x35d7f57 28 0x2330322d022b32246422181e0e1d041a0a180e100a0f019117013102]⟩,⟨2,0x4efa1603c699b72bfe6ee8e,0x1001010101120,[.raw 2 0x1f7775f 14 0x1370135012e0601380224020a06]⟩,⟨2,0x2036b410446657894a8af16,0x1010110101120,[.raw 2 0x1dd775f 14 0x1370135012e0224020a0a013802]⟩,⟨2,0x19424e4d40ba0614d0fbe3c,0x210110101100,[.raw 2 0x3dd775f 8 0x130020138020c04]⟩,⟨2,0xd3446135cc1de2322fbd7e,0x1011010200110,[.raw 2 0x1d77fd7 14 0x137020c040133012d012c022408]⟩,⟨2,0x19cc5288fa9850549bd352e,0x1000102110100,[.raw 2 0x1fdf5df 13 0x1931012b012632241909012d02]⟩,⟨2,0xf9eaff6abba6a236e02b5a,0x1011010000211,[.raw 2 0x1d77ff5 30 0x12f025f3805366435042b02215220021e021a021926170212021101d219]⟩,⟨2,0x222bfba7557a222b5b32f3c,0x1011010000112,[.raw 2 0x1d77fd7 12 0x12f020133012d012c022408]⟩,⟨2,0x6f12252b27d42c72c2f0ce2,0x110001000211,[.raw 2 0x35fdff5 24 0x13402012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x298a142b67bce0ca7e998fe,0x100101111002,[.raw 2 0x37dd57f 12 0x133012d012c022408012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1210.length) := [(0x2fa696cb0991a66515330ba,3,38),(0x405cff6e10f5a80d94448a8,13,13),(0x126c5e6aa3074d3cc056a32e,13,46),(0x2738e01a9b2e7539491bc6c,13,52),(0x5bec212aac35b09b97a00f6,13,53),(0x1068093630f2cda6d486148c,14,36),(0x4be19551516662d6951ba36,14,46),(0xc3e523b4547244cb0d8c4be,14,52),(0x67cd6e7ebff6b11e56c3f74,15,15),(0x67afbd51c5c9a58486be68e,15,45),(0x388b204b606a2daf4e23378,16,45),(0x2f7aa776673143485f0f562c,16,52),(0x2f18ba51c0c779913acf2224,16,53),(0x4714a1def7f3738df4c0d10,17,46),(0x12501e7438c8b1c1067b5114,18,44),(0x874dd412b7001cf45236dc2,18,46),(0x798a365cc471c448e273c82,20,48),(0xd9fc94ac67a4289819eb52a,21,45),(0x10794d06db252a45f3ef1a0,21,52),(0x1a688c26b983bc4645f7afc,22,22),(0x7b0875fff0468daf60a0460,22,36),(0xcc7098e170bffc5c138b55c,22,45),(0x489d5162ab8644d0d2c7e3a,22,48),(0x305af8af557b31a80a5f84c,23,45),(0x4cb0e652e464ca34bf21a46,23,48),(0x567ef0905e2e82e5e3eac34,25,45),(0x7ffb3506c6e7e7bf7142b66,25,47),(0x80fc447ad2dff14d65239f4,25,49),(0x448225dd78127e21cf67af20,28,36),(0xe99408bd3f0cb057d89aae,28,44),(0xe672b5177ac31ec404d7bb8,29,29),(0xb3128b6fcc28adb73a451a,29,39),(0x28da0734ff2858b80b24d38,29,53),(0xd9b0311d1cc563b41d02fe,30,46),(0x14abcbf0c75dc941239b5512,31,45),(0x82bdaad735a3dea5da13baa,31,47),(0xf4febcf4d24936111fdaf84,32,53),(0xf3225e2b6818fdf455b03f2,32,54),(0x2f7b0b11f7fc6bfbcd03a390,33,52),(0xd4dcf276201701d91f5a86,33,53),(0xdf08ebddb25a2a7cb48bb4,34,39),(0x222a5f9ef343b672df3de8e,34,41),(0x7bc1ca2f60b56e431c80d84,36,38),(0x4d6be255a103c29ec036a8,36,42),(0x2d00ffb14877bd3751c2f80,36,43),(0x7d4c025ae4abb5526cf147,38,48),(0x53bd4ae73e0b2c525dc08,39,39),(0xeb3feeac348117395fb4b5,39,40),(0xc6f5d40bba1ce781b3c67,39,43),(0xa2995ba3dc4cb4857f23be,39,45),(0x15aa54f775c69654840bd49,39,46),(0x14f0a0c1b71971d127fd34d,39,52),(0x36350a680cbb47dec488690,39,55),(0x6487a8b3853e033c8d5429e,40,40),(0xb14340641e0d4f8e242b4,41,47),(0x3fe73e889b7f96849e7bfd0,41,52),(0x8851f7616d78e3e6b790ab,41,53),(0x26f80ef8be6de2b247e9cd,42,46),(0x35528fd9320aa0850f641ba,42,49),(0x243229db647ee4b0e3cd58e,43,47),(0x122963f7a427339b4a909d1,43,49),(0x2c1cc5c2932bcb06458e57,43,52),(0x1c7530f2b9686b654612ef6,43,53),(0xeee7fdeb46a3db3b6c738a1,44,51),(0xa70507c4adfe91e3fd387a,44,54),(0x2307144876d9448ac66fa862,46,51),(0x1c5cb5e260e9e1fe344388e1,46,53),(0xbc3b846ec6ef597a29d0ab3,49,51)]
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
theorem conclusion : AffineWireTree.Solves t1210 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1210

namespace W113Vega13.C04.N1211
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1211
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1211.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x481a3,0x111001020011,[.raw 2 0x357dff5 10 0x135020b04012c020704]⟩,⟨2,92960,0x111011000211,[.raw 2 0x3575ff5 30 0x4b336432322f4b2d042b04260a1c321b0a1a0a160a0e0a0d02ac19012c02]⟩,⟨2,26630,0x111011020011,[.raw 2 0x3575ff5 29 0x193519330530192d012b021f0a1d021902180a0f0c0d50074b19012c02]⟩,⟨2,40351,0x120110101100,[.raw 2 0x37d775f 8 0x130020135020c04]⟩,⟨2,8260,0x1120110101100,[.raw 2 0x17d775f 8 0x130020c04013502]⟩,⟨2,85480,0x1021001010011,[.raw 2 0x1f7ddf5 8 0x135020c04013002]⟩,⟨2,0x1e272,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,69098,0x110110201110,[.raw 2 0x35d7f57 28 0x2330322d022b32246422181e0e1d041a0a180e100a0f019117013102]⟩,⟨2,0x2d32d,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013102]⟩,⟨2,35436,0x1011010000211,[.raw 2 0x1d77ff5 15 0x12f021933012b012632243203190b]⟩,⟨2,32355,0x1011010000112,[.raw 2 0x1d77fd7 10 0x12f0201330224020306]⟩,⟨2,5459,0x100101111002,[.raw 2 0x37dd57f 10 0x1330224020306012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1211.length) := [(4723,0,0),(9066,0,1),(8622,0,2),(9016,0,3),(9621,0,4),(9352,0,5),(10228,0,6),(9282,0,7),(9126,0,8),(9385,0,9),(9293,0,10),(8679,0,11),(9369,0,12),(4458,1,1),(9244,1,2),(9430,1,3),(9355,1,4),(9430,1,5),(9412,1,6),(9460,1,7),(9374,1,8),(9399,1,9),(9495,1,10),(9424,1,11),(9373,1,12),(4882,2,2),(9420,2,3),(9073,2,4),(9435,2,5),(9123,2,6),(9652,2,7),(9384,2,8),(9267,2,9),(9563,2,10),(9438,2,11),(9001,2,12),(4689,3,3),(9135,3,4),(9381,3,5),(9267,3,6),(9456,3,7),(9318,3,8),(9229,3,9),(9335,3,10),(9200,3,11),(9013,3,12),(5354,3,43),(0x20f7f5,3,48),(4721,4,4),(9211,4,5),(9579,4,6),(9133,4,7),(9179,4,8),(9356,4,9),(9232,4,10),(9098,4,11),(9402,4,12),(4640,5,5),(9001,5,6),(9238,5,7),(9376,5,8),(9258,5,9),(9279,5,10),(9516,5,11),(9251,5,12),(4496,6,6),(8760,6,7),(9360,6,8),(9468,6,9),(8935,6,10),(9627,6,11),(9935,6,12),(4637,7,7),(9450,7,8),(9199,7,9),(9253,7,10),(9722,7,11),(9235,7,12),(39500,7,39),(4646,8,8),(9229,8,9),(9288,8,10),(9183,8,11),(9149,8,12),(4607,9,9),(9201,9,10),(9117,9,11),(9330,9,12),(4609,10,10),(9451,10,11),(9252,10,12),(0xfc959,10,36),(4432,11,11),(8813,11,12),(0x4b80b,11,16),(0x2babd9,11,36),(0x465095,11,44),(0x45be3e,11,46),(0x1f41dc,11,52),(4650,12,12),(0xa2ee1,13,34),(19690,13,46),(0x5f72a,13,52),(48920,14,46),(0x5261d,15,45),(60475,15,52),(0x2053d,16,47),(0x10dff0,16,52),(0x5f301,20,45),(2497,21,45),(0x34504,22,45),(65957,22,47),(25954,24,43),(0x41729,25,47),(41185,26,45),(42351,26,47),(0x4270c,28,36),(63829,29,29),(0x57704,29,46),(0x2e05c,29,49),(0x905a9,29,52),(0x24be7,29,53),(0x28815,30,45),(0x5945c,30,52),(91423,31,45),(72212,33,45),(0x56500,34,34),(0x3621e3,34,36),(0xb9cb8,34,37),(0x4680a,34,45),(0x3f69e,34,47),(0x2128f6,34,51),(0xbf9f4,34,52),(94941,36,38),(0x253b9a,36,44),(0xff9f5,36,45),(0x15384a,36,47),(0x3bcccf,36,48),(0xc5452,36,51),(0x2182ec,36,52),(0x16c504,36,53),(70,38,43),(1796,38,46),(1197,39,43),(15598,39,46),(50394,39,51),(11216,39,53),(0x45618,40,49),(13063,41,45),(11270,41,52),(18594,42,53),(31706,43,47),(18143,43,48),(34482,43,49),(9355,43,52),(37634,43,53),(0x16901f,45,50),(0x12bbbf,45,53),(0x33527,46,47),(47772,47,47),(0x1dffa,48,48),(0x37654,48,52),(98386,49,51),(0x8a79f,49,53),(0x661c9,51,53),(0xf9272,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(56672,![2,0,2,-1,-4,1,1,0,3,3,-4,-1,-2]),(72872,![3,-4,4,3,2,-3,0,2,-2,-1,-1,-2,-2]),(86,![31,2,7,11,3,-10,-40,-18,10,6,-10,36,23]),(1607,![40,-7,-34,-17,23,-13,39,-23,-9,13,-15,-21,29])]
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
theorem conclusion : AffineWireTree.Solves t1211 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1211

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve1211 : AffineWireTree.Solves t1211 goal := N1211.conclusion
theorem solve1210 : AffineWireTree.Solves t1210 goal := N1210.conclusion
theorem solve1209 : AffineWireTree.Solves t1209 goal := N1209.conclusion
theorem solve1208 : AffineWireTree.Solves t1208 goal := AffineWireTree.combine t1208 l1208 goal solve1209 solve1210
theorem solve1207 : AffineWireTree.Solves t1207 goal := N1207.conclusion
theorem solve1206 : AffineWireTree.Solves t1206 goal := N1206.conclusion
theorem solve1205 : AffineWireTree.Solves t1205 goal := AffineWireTree.combine t1205 l1205 goal solve1206 solve1207
theorem solve1204 : AffineWireTree.Solves t1204 goal := AffineWireTree.combine t1204 l1204 goal solve1205 solve1208
theorem solve1203 : AffineWireTree.Solves t1203 goal := N1203.conclusion
theorem solve1202 : AffineWireTree.Solves t1202 goal := AffineWireTree.combine t1202 l1202 goal solve1203 solve1204
theorem solve1201 : AffineWireTree.Solves t1201 goal := AffineWireTree.combine t1201 l1201 goal solve1202 solve1211
theorem solve1200 : AffineWireTree.Solves t1200 goal := N1200.conclusion
theorem solve1199 : AffineWireTree.Solves t1199 goal := N1199.conclusion
theorem solve1198 : AffineWireTree.Solves t1198 goal := AffineWireTree.combine t1198 l1198 goal solve1199 solve1200
theorem solve1197 : AffineWireTree.Solves t1197 goal := N1197.conclusion
theorem solve1196 : AffineWireTree.Solves t1196 goal := N1196.conclusion
theorem solve1195 : AffineWireTree.Solves t1195 goal := AffineWireTree.combine t1195 l1195 goal solve1196 solve1197
theorem solve1194 : AffineWireTree.Solves t1194 goal := AffineWireTree.combine t1194 l1194 goal solve1195 solve1198
theorem solve1193 : AffineWireTree.Solves t1193 goal := N1193.conclusion
theorem solve1192 : AffineWireTree.Solves t1192 goal := N1192.conclusion
theorem solve1191 : AffineWireTree.Solves t1191 goal := AffineWireTree.combine t1191 l1191 goal solve1192 solve1193
theorem solve1190 : AffineWireTree.Solves t1190 goal := AffineWireTree.combine t1190 l1190 goal solve1191 solve1194
theorem solve1189 : AffineWireTree.Solves t1189 goal := AffineWireTree.combine t1189 l1189 goal solve1190 solve1201
theorem solve1188 : AffineWireTree.Solves t1188 goal := N1188.conclusion
theorem solve1187 : AffineWireTree.Solves t1187 goal := N1187.conclusion
theorem solve1186 : AffineWireTree.Solves t1186 goal := N1186.conclusion
theorem solve1185 : AffineWireTree.Solves t1185 goal := N1185.conclusion
theorem solve1184 : AffineWireTree.Solves t1184 goal := N1184.conclusion
theorem solve1183 : AffineWireTree.Solves t1183 goal := N1183.conclusion
theorem solve1182 : AffineWireTree.Solves t1182 goal := AffineWireTree.combine t1182 l1182 goal solve1183 solve1184
theorem solve1181 : AffineWireTree.Solves t1181 goal := AffineWireTree.combine t1181 l1181 goal solve1182 solve1185
theorem solve1180 : AffineWireTree.Solves t1180 goal := AffineWireTree.combine t1180 l1180 goal solve1181 solve1186
theorem solve1179 : AffineWireTree.Solves t1179 goal := AffineWireTree.combine t1179 l1179 goal solve1180 solve1187
theorem solve1178 : AffineWireTree.Solves t1178 goal := AffineWireTree.combine t1178 l1178 goal solve1179 solve1188
theorem solve1177 : AffineWireTree.Solves t1177 goal := AffineWireTree.combine t1177 l1177 goal solve1178 solve1189
theorem solve1176 : AffineWireTree.Solves t1176 goal := N1176.conclusion
theorem solve1175 : AffineWireTree.Solves t1175 goal := N1175.conclusion
theorem solve1174 : AffineWireTree.Solves t1174 goal := AffineWireTree.combine t1174 l1174 goal solve1175 solve1176
theorem solve1173 : AffineWireTree.Solves t1173 goal := AffineWireTree.combine t1173 l1173 goal solve1174 solve1177
theorem solve1172 : AffineWireTree.Solves t1172 goal := N1172.conclusion
theorem solve1171 : AffineWireTree.Solves t1171 goal := N1171.conclusion
theorem solve1170 : AffineWireTree.Solves t1170 goal := N1170.conclusion
theorem solve1169 : AffineWireTree.Solves t1169 goal := AffineWireTree.combine t1169 l1169 goal solve1170 solve1171
theorem solve1168 : AffineWireTree.Solves t1168 goal := AffineWireTree.combine t1168 l1168 goal solve1169 solve1172
theorem solve1167 : AffineWireTree.Solves t1167 goal := N1167.conclusion
theorem solve1166 : AffineWireTree.Solves t1166 goal := AffineWireTree.combine t1166 l1166 goal solve1167 solve1168
theorem solve1165 : AffineWireTree.Solves t1165 goal := N1165.conclusion
theorem solve1164 : AffineWireTree.Solves t1164 goal := AffineWireTree.combine t1164 l1164 goal solve1165 solve1166
theorem solve1163 : AffineWireTree.Solves t1163 goal := N1163.conclusion
theorem solve1162 : AffineWireTree.Solves t1162 goal := N1162.conclusion
theorem solve1161 : AffineWireTree.Solves t1161 goal := N1161.conclusion
theorem solve1160 : AffineWireTree.Solves t1160 goal := AffineWireTree.combine t1160 l1160 goal solve1161 solve1162
theorem solve1159 : AffineWireTree.Solves t1159 goal := N1159.conclusion
theorem solve1158 : AffineWireTree.Solves t1158 goal := AffineWireTree.combine t1158 l1158 goal solve1159 solve1160
theorem solve1157 : AffineWireTree.Solves t1157 goal := AffineWireTree.combine t1157 l1157 goal solve1158 solve1163
theorem solve1156 : AffineWireTree.Solves t1156 goal := N1156.conclusion
theorem solve1155 : AffineWireTree.Solves t1155 goal := N1155.conclusion
theorem solve1154 : AffineWireTree.Solves t1154 goal := AffineWireTree.combine t1154 l1154 goal solve1155 solve1156
theorem solve1153 : AffineWireTree.Solves t1153 goal := N1153.conclusion
theorem solve1152 : AffineWireTree.Solves t1152 goal := N1152.conclusion
theorem solve1151 : AffineWireTree.Solves t1151 goal := AffineWireTree.combine t1151 l1151 goal solve1152 solve1153
theorem solve1150 : AffineWireTree.Solves t1150 goal := AffineWireTree.combine t1150 l1150 goal solve1151 solve1154
theorem solve1149 : AffineWireTree.Solves t1149 goal := N1149.conclusion
theorem solve1148 : AffineWireTree.Solves t1148 goal := N1148.conclusion
theorem solve1147 : AffineWireTree.Solves t1147 goal := AffineWireTree.combine t1147 l1147 goal solve1148 solve1149
theorem solve1146 : AffineWireTree.Solves t1146 goal := AffineWireTree.combine t1146 l1146 goal solve1147 solve1150
theorem solve1145 : AffineWireTree.Solves t1145 goal := AffineWireTree.combine t1145 l1145 goal solve1146 solve1157
theorem solve1144 : AffineWireTree.Solves t1144 goal := N1144.conclusion
theorem solve1143 : AffineWireTree.Solves t1143 goal := N1143.conclusion
theorem solve1142 : AffineWireTree.Solves t1142 goal := AffineWireTree.combine t1142 l1142 goal solve1143 solve1144
theorem solve1141 : AffineWireTree.Solves t1141 goal := AffineWireTree.combine t1141 l1141 goal solve1142 solve1145
theorem solve1140 : AffineWireTree.Solves t1140 goal := AffineWireTree.combine t1140 l1140 goal solve1141 solve1164
theorem solve1139 : AffineWireTree.Solves t1139 goal := N1139.conclusion
theorem solve1138 : AffineWireTree.Solves t1138 goal := N1138.conclusion
theorem solve1137 : AffineWireTree.Solves t1137 goal := AffineWireTree.combine t1137 l1137 goal solve1138 solve1139
theorem solve1136 : AffineWireTree.Solves t1136 goal := AffineWireTree.combine t1136 l1136 goal solve1137 solve1140
theorem solve1135 : AffineWireTree.Solves t1135 goal := N1135.conclusion
theorem solve1134 : AffineWireTree.Solves t1134 goal := N1134.conclusion
theorem solve1133 : AffineWireTree.Solves t1133 goal := N1133.conclusion
theorem solve1132 : AffineWireTree.Solves t1132 goal := AffineWireTree.combine t1132 l1132 goal solve1133 solve1134
theorem solve1131 : AffineWireTree.Solves t1131 goal := AffineWireTree.combine t1131 l1131 goal solve1132 solve1135
theorem solve1130 : AffineWireTree.Solves t1130 goal := N1130.conclusion
theorem solve1129 : AffineWireTree.Solves t1129 goal := AffineWireTree.combine t1129 l1129 goal solve1130 solve1131
theorem solve1128 : AffineWireTree.Solves t1128 goal := N1128.conclusion
theorem solve1127 : AffineWireTree.Solves t1127 goal := AffineWireTree.combine t1127 l1127 goal solve1128 solve1129
theorem solve1126 : AffineWireTree.Solves t1126 goal := AffineWireTree.combine t1126 l1126 goal solve1127 solve1136
theorem solve1125 : AffineWireTree.Solves t1125 goal := N1125.conclusion
theorem solve1124 : AffineWireTree.Solves t1124 goal := N1124.conclusion
theorem solve1123 : AffineWireTree.Solves t1123 goal := AffineWireTree.combine t1123 l1123 goal solve1124 solve1125
theorem solve1122 : AffineWireTree.Solves t1122 goal := N1122.conclusion
theorem solve1121 : AffineWireTree.Solves t1121 goal := AffineWireTree.combine t1121 l1121 goal solve1122 solve1123
theorem solve1120 : AffineWireTree.Solves t1120 goal := N1120.conclusion
theorem solve1119 : AffineWireTree.Solves t1119 goal := N1119.conclusion
theorem solve1118 : AffineWireTree.Solves t1118 goal := AffineWireTree.combine t1118 l1118 goal solve1119 solve1120
theorem solve1117 : AffineWireTree.Solves t1117 goal := N1117.conclusion
theorem solve1116 : AffineWireTree.Solves t1116 goal := AffineWireTree.combine t1116 l1116 goal solve1117 solve1118
theorem solve1115 : AffineWireTree.Solves t1115 goal := N1115.conclusion
theorem solve1114 : AffineWireTree.Solves t1114 goal := N1114.conclusion
theorem solve1113 : AffineWireTree.Solves t1113 goal := AffineWireTree.combine t1113 l1113 goal solve1114 solve1115
theorem solve1112 : AffineWireTree.Solves t1112 goal := N1112.conclusion
theorem solve1111 : AffineWireTree.Solves t1111 goal := AffineWireTree.combine t1111 l1111 goal solve1112 solve1113
theorem solve1110 : AffineWireTree.Solves t1110 goal := AffineWireTree.combine t1110 l1110 goal solve1111 solve1116
theorem solve1109 : AffineWireTree.Solves t1109 goal := N1109.conclusion
theorem solve1108 : AffineWireTree.Solves t1108 goal := N1108.conclusion
theorem solve1107 : AffineWireTree.Solves t1107 goal := AffineWireTree.combine t1107 l1107 goal solve1108 solve1109
theorem solve1106 : AffineWireTree.Solves t1106 goal := N1106.conclusion
theorem solve1105 : AffineWireTree.Solves t1105 goal := N1105.conclusion
theorem solve1104 : AffineWireTree.Solves t1104 goal := N1104.conclusion
theorem solve1103 : AffineWireTree.Solves t1103 goal := AffineWireTree.combine t1103 l1103 goal solve1104 solve1105
theorem solve1102 : AffineWireTree.Solves t1102 goal := AffineWireTree.combine t1102 l1102 goal solve1103 solve1106
theorem solve1101 : AffineWireTree.Solves t1101 goal := N1101.conclusion
theorem solve1100 : AffineWireTree.Solves t1100 goal := AffineWireTree.combine t1100 l1100 goal solve1101 solve1102
theorem solve1099 : AffineWireTree.Solves t1099 goal := AffineWireTree.combine t1099 l1099 goal solve1100 solve1107
theorem solve1098 : AffineWireTree.Solves t1098 goal := AffineWireTree.combine t1098 l1098 goal solve1099 solve1110
theorem solve1097 : AffineWireTree.Solves t1097 goal := AffineWireTree.combine t1097 l1097 goal solve1098 solve1121
theorem solve1096 : AffineWireTree.Solves t1096 goal := AffineWireTree.combine t1096 l1096 goal solve1097 solve1126
theorem solve1095 : AffineWireTree.Solves t1095 goal := AffineWireTree.combine t1095 l1095 goal solve1096 solve1173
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
    have v1095 : Valid t1095 x := by
      refine push_valid 38 t1041 ⟨negLinear l1041, true⟩ x v1041 ?_
      change 0 < evalLinear (negLinear l1041) x
      rw [evalLinear_neg, e1041]
      exact neg_pos.mpr (hneg 4691 (by decide))
    exact solve1095 x (fun j => hw.nonneg _) (weights_mass w hw) v1095
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := W113Vega13.PhysicalCase.solution
