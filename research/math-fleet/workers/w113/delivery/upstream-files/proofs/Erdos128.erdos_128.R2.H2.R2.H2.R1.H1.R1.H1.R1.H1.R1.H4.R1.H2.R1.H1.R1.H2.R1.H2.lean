import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t3089 := AffineClosure.negative t1 l1
def l3089 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t3090 := AffineClosure.positive t3089 l3089
def l3090 : Linear 13 := ![1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t3091 := AffineClosure.positive t3090 l3090
def l3091 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t3092 := AffineClosure.positive t3091 l3091
def l3092 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t3744 := AffineClosure.negative t3092 l3092
def l3744 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t3768 := AffineClosure.negative t3744 l3744
def l3768 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3769 := AffineClosure.positive t3768 l3768
def l3769 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3770 := AffineClosure.positive t3769 l3769
def l3770 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t3771 := AffineClosure.positive t3770 l3770
def l3771 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t3772 := AffineClosure.positive t3771 l3771
def l3772 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,1]
def t3773 := AffineClosure.positive t3772 l3772
def t3774 := AffineClosure.negative t3772 l3772
def t3775 := AffineClosure.negative t3771 l3771
def l3775 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3776 := AffineClosure.positive t3775 l3775
def l3776 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3777 := AffineClosure.positive t3776 l3776
def l3777 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,1]
def t3778 := AffineClosure.positive t3777 l3777
def l3778 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3779 := AffineClosure.positive t3778 l3778
def l3779 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t3780 := AffineClosure.positive t3779 l3779
def t3781 := AffineClosure.negative t3779 l3779
def t3782 := AffineClosure.negative t3778 l3778
def t3783 := AffineClosure.negative t3777 l3777
def t3784 := AffineClosure.negative t3776 l3776
def t3785 := AffineClosure.negative t3775 l3775
def t3786 := AffineClosure.negative t3770 l3770
def t3787 := AffineClosure.negative t3769 l3769
def l3787 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t3788 := AffineClosure.positive t3787 l3787
def l3788 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t3789 := AffineClosure.positive t3788 l3788
def t3790 := AffineClosure.negative t3788 l3788
def l3790 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3791 := AffineClosure.positive t3790 l3790
def t3792 := AffineClosure.negative t3790 l3790
def l3792 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3793 := AffineClosure.positive t3792 l3792
def t3794 := AffineClosure.negative t3792 l3792
def t3795 := AffineClosure.negative t3787 l3787
def l3795 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,1,-1,1]
def t3796 := AffineClosure.positive t3795 l3795
def t3797 := AffineClosure.negative t3795 l3795
def l3797 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t3798 := AffineClosure.positive t3797 l3797
def l3798 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t3799 := AffineClosure.positive t3798 l3798
def t3800 := AffineClosure.negative t3798 l3798
def l3800 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3801 := AffineClosure.positive t3800 l3800
def t3802 := AffineClosure.negative t3800 l3800
def t3803 := AffineClosure.negative t3797 l3797
end W113Vega13.C00

namespace W113Vega13.C00.N3773
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3773
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3773.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3c2a9,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020904]⟩,⟨2,0x22fbc,0x1011011000211,[.raw 2 0x1d75ff5 8 0x136020904012b02]⟩,⟨2,0x2a20b,0x110101010021,[.raw 2 0x35dddfd 10 0x1320224020a06012f02]⟩,⟨2,0x2321c,0x1211011000011,[.raw 2 0x1d75ff5 25 0x193619353234323219311930032802270a1d640c7d15012b02]⟩,⟨2,6920,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,39178,0x101001010021,[.raw 2 0x377ddfd 10 0x1320201310224020306]⟩,⟨2,0x1e0ac,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0201320224020a06]⟩,⟨2,0x1e6f7,0x1010110101120,[.raw 2 0x1dd775f 10 0x1310224020306013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3773.length) := [(15812,0,0),(31770,0,1),(31872,0,2),(31450,0,3),(31590,0,4),(31381,0,5),(31650,0,6),(31442,0,7),(31484,0,8),(31546,0,9),(31577,0,10),(31756,0,11),(31180,0,12),(14821,1,1),(30441,1,2),(33265,1,3),(33324,1,4),(31410,1,5),(31732,1,6),(30458,1,7),(33110,1,8),(31514,1,9),(31948,1,10),(31915,1,11),(31098,1,12),(15207,2,2),(32717,2,3),(32992,2,4),(31458,2,5),(31230,2,6),(31449,2,7),(32091,2,8),(31323,2,9),(31633,2,10),(31607,2,11),(31911,2,12),(14686,3,3),(28824,3,4),(32505,3,5),(32124,3,6),(32807,3,7),(30983,3,8),(32343,3,9),(31738,3,10),(31336,3,11),(32631,3,12),(14116,4,4),(32722,4,5),(32406,4,6),(32708,4,7),(31421,4,8),(32582,4,9),(31945,4,10),(31470,4,11),(32690,4,12),(15375,5,5),(31144,5,6),(31218,5,7),(31369,5,8),(31026,5,9),(31403,5,10),(32118,5,11),(30684,5,12),(15463,6,6),(31982,6,7),(30818,6,8),(31105,6,9),(31243,6,10),(31564,6,11),(31707,6,12),(15075,7,7),(32669,7,8),(31547,7,9),(31850,7,10),(31961,7,11),(30259,7,12),(14822,8,8),(31161,8,9),(30818,8,10),(30912,8,11),(32123,8,12),(15544,9,9),(31316,9,10),(31741,9,11),(31244,9,12),(15631,10,10),(31270,10,11),(31631,10,12),(0x5fec22,10,36),(0xa07d2,10,48),(15253,11,11),(32367,11,12),(14836,12,12),(0xb56f8,12,18),(0xf45e7,12,22),(0xb01eb,12,24),(1451,12,42),(0x64a57c,12,48),(0x67835,12,54),(0x68e81,13,46),(0xa4774,15,36),(0x29bd0,18,24),(47825,18,25),(16655,18,35),(0x6e46a,18,36),(0x2c29e,18,49),(0x76761,18,54),(0x3a4be,20,36),(7519,20,54),(34667,22,22),(0x704f3,22,35),(12930,22,39),(10065,22,40),(80876,22,52),(0x3f5a1,22,53),(0x75545,22,54),(48392,23,53),(0x15edcc,24,34),(0x3faa4,24,36),(17502,24,40),(0x2506b,24,45),(0x1b3f7,24,48),(0x4fa0a,24,50),(0x4993b,24,52),(0x9d8e1,24,53),(0x58901,26,36),(80369,29,29),(0xd83db,29,36),(7507,29,40),(0x82a6f,29,48),(0x3a470,29,54),(0xd3c62,32,36),(0x42c65,32,53),(56382,34,40),(0xd0a8f,34,43),(0x8c283,34,47),(0x134176,34,54),(0x17be58,35,43),(0x152089,35,46),(0x1c6214,35,53),(1028,36,38),(0x23f343,36,46),(0xc21b5,36,47),(0x735ba,36,49),(0x4778b,36,51),(154,39,42),(2317,40,47),(15525,40,48),(61631,40,50),(26465,40,53),(42,42,42),(78474,42,53),(13570,42,54),(0x3928c,43,43),(0xc0a1f,43,53),(0x2d00f,45,46),(0x2f425,45,54),(80178,46,48),(0x19651,46,50),(0x3bc30,46,51),(0x6b804,46,52),(0x4c5c1,46,53),(0xd1dcb,48,49),(0xb29bc,48,52),(0xccbc4,48,53),(0xb4c01,48,54),(0x118efd,50,50),(0x10b541,53,53),(0x29c55,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(717,![2,7,-23,20,31,-31,-40,31,-28,-30,-9,28,8]),(0x22586,![0,1,1,4,-2,0,0,-1,-1,0,-1,1,2]),(25688,![2,0,1,1,3,4,1,-2,-3,-4,-1,-2,-2]),(566,![15,-22,-29,7,5,20,-1,13,10,7,4,-17,40]),(1207,![1,39,15,-34,-29,11,-7,32,-40,3,-13,-23,27])]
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
theorem conclusion : AffineWireTree.Solves t3773 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3773

namespace W113Vega13.C00.N3774
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3774
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3774.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x56066,0x200100111100,[.raw 2 0x3fdf55f 15 0x12b020135013401320125020c020b]⟩,⟨2,61265,0x1211011000011,[.raw 2 0x1d75ff5 15 0x135013401320125020c020b012b02]⟩,⟨2,54014,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x29715,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0201320224020a06]⟩,⟨2,0x1e9b3,0x1210010000111,[.raw 2 0x1df7fd5 8 0x134020136020604]⟩,⟨2,66295,0x100101011021,[.raw 2 0x37ddd7d 10 0x1320224020306013102]⟩,⟨2,0x20720,0x110101010021,[.raw 2 0x35dddfd 10 0x1320224020a06012f02]⟩,⟨2,38058,0x1010110101120,[.raw 2 0x1dd775f 10 0x1310224020306013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3774.length) := [(7072,0,0),(13660,0,1),(13227,0,2),(14135,0,3),(14067,0,4),(14110,0,5),(13915,0,6),(13913,0,7),(14007,0,8),(13862,0,9),(13512,0,10),(13624,0,11),(14433,0,12),(6965,1,1),(14140,1,2),(13626,1,3),(13438,1,4),(14297,1,5),(13831,1,6),(14180,1,7),(13817,1,8),(13860,1,9),(13884,1,10),(13604,1,11),(13814,1,12),(7528,2,2),(13393,2,3),(13013,2,4),(14278,2,5),(13976,2,6),(14058,2,7),(13614,2,8),(13751,2,9),(14348,2,10),(13715,2,11),(13308,2,12),(7200,3,3),(14576,3,4),(13799,3,5),(13766,3,6),(13453,3,7),(13705,3,8),(13752,3,9),(13982,3,10),(13963,3,11),(13649,3,12),(0x2a8950,3,36),(7319,4,4),(13125,4,5),(13962,4,6),(13321,4,7),(14320,4,8),(14257,4,9),(13570,4,10),(14205,4,11),(14085,4,12),(0xa2c33a,4,36),(6348,5,5),(13627,5,6),(14690,5,7),(13641,5,8),(13660,5,9),(13219,5,10),(14344,5,11),(15377,5,12),(6533,6,6),(14090,6,7),(13754,6,8),(13741,6,9),(14061,6,10),(14179,6,11),(13062,6,12),(7124,7,7),(13631,7,8),(13586,7,9),(13620,7,10),(13235,7,11),(14514,7,12),(6960,8,8),(13964,8,9),(13990,8,10),(13950,8,11),(13466,8,12),(6958,9,9),(14033,9,10),(13983,9,11),(13457,9,12),(7000,10,10),(14330,10,11),(13750,10,12),(6937,11,11),(12830,11,12),(0xf7bda,12,12),(0x9def5,12,14),(0x30019,12,21),(0x19cbf5,12,24),(0x1714b5,12,48),(0x136126,12,50),(0x3cc974,12,52),(0x2ad38,12,53),(51872,13,50),(0x58b90,13,53),(0xd2ca7,14,36),(48319,14,52),(0x80519,14,53),(63387,18,24),(99896,18,47),(0x21031,18,49),(0x42e0e,18,51),(19237,19,36),(0x5412a,20,36),(0x491d4,21,35),(371,21,39),(1122,21,40),(0x3ba81,21,54),(0xd9398,22,35),(0x2727d,23,36),(0xdd41c,24,34),(0x155d14,24,35),(62803,24,36),(25586,24,40),(426,24,42),(0x634ae,24,45),(0x1b346,24,48),(43711,24,52),(0xa68a3,24,53),(0x286e5,25,48),(47844,25,52),(18255,25,54),(6428,26,48),(0x368be,27,36),(0xb9f3e,28,36),(0x57628,29,51),(90767,29,53),(0x662b6,32,35),(0x623b7,34,51),(0x22eec3,35,46),(3339,36,38),(33547,36,40),(0x126dcf,36,46),(98335,36,52),(37445,39,46),(20053,39,53),(29840,40,46),(99804,40,50),(5198,40,51),(23333,40,53),(6980,42,51),(0x535bd,43,45),(0xf4f22,46,48),(0x1f588,46,53),(0x1a2865,48,49),(0x3458f,48,50),(0x3d039,48,52),(0x23b2f,48,53),(0x1539cf,50,50),(55838,50,52),(0x1bcf9,50,54),(0xc4ce2,51,52),(0x602f7,51,53),(0x1f8f8,51,54),(0x4eb4c,52,52),(0xe3cdc,52,53),(0x73ddd,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(45,![18,1,-26,-13,36,40,-4,-10,-11,-11,10,-25,-22]),(3172,![1,0,-3,-40,8,-23,1,6,16,16,14,-3,3]),(412,![14,14,9,8,-1,-40,-22,10,-9,-9,-21,25,10]),(2024,![19,-12,-39,14,40,-4,-8,-11,5,5,-5,-4,3]),(180,![20,15,-15,-21,-9,24,0,26,-9,-9,-25,-24,40]),(72478,![2,0,-1,-2,2,-4,-2,2,0,0,1,1,1]),(962,![15,-3,-8,-18,20,-40,-25,16,-1,-1,10,14,10]),(936,![1,-12,-2,9,8,17,-34,6,-3,-3,10,-3,-40]),(492,![15,-13,1,11,-9,24,-18,32,-14,-14,4,-26,40])]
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
theorem conclusion : AffineWireTree.Solves t3774 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3774

namespace W113Vega13.C00.N3780
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3780
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3780.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2285c5b38746f1587542,0x110100001120,[.raw 2 0x35dff5f 22 0x13a02012a01290128012701261421141a461901af11]⟩,⟨2,0x85f7752e2bdbf15028e,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x1bf26abd387613bbd648,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b020f3805370a360a30052d052c01280a230619040e020d2317]⟩,⟨2,0x5495c18be245887a430,0x110101010021,[.raw 2 0x35dddfd 10 0x1320224020a06012f02]⟩,⟨2,0x28df2434aa1b040fcce,0x100101011021,[.raw 2 0x37ddd7d 10 0x1320224020306013102]⟩,⟨2,0x31c7a436525c9121b7e,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0201320224020a06]⟩,⟨2,0x1be3d04b9bb895eea62e,0x210100001110,[.raw 2 0x3ddff57 36 0x13a0201e1353234029330642e0e28062601c8233220321a01821914171412460e04a61b]⟩,⟨2,0x36e91e791c3d12b74f8,0x101001010021,[.raw 2 0x377ddfd 10 0x1320201310224020306]⟩,⟨2,0x1bba33586e18230d24c8,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0x4e8f581c9b73e2daaea,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x6859219918783ba4d9c,0x1211011000011,[.raw 2 0x1d75ff5 27 0xf3805370a360a30052d052c01280a230619040e020d2317012b02]⟩,⟨2,0x869a9408775ea3b0b08,0x210101011100,[.raw 2 0x3dddd5f 10 0x1330201300222020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3780.length) := [(0x1a0ccf4c6743b5aaaf8,13,13),(0x14b3648be61993b7929c,13,25),(0x9af5b1944ad1eb54a6,13,40),(0x1aef178ac7e306477b76,13,48),(0x26b635572fe813b0a90c,13,50),(0x73315d0b798633e1f06,13,52),(0xbee6ceeb3c74d8cc026,13,57),(0x205506e0e2b91c94b190,14,23),(0x2563578c84100b32897e,14,48),(0x3cfcca5d7bb0ee1f5d98,14,56),(0xf70c00925dce7ef53c0,16,32),(0x11bcebbcd66fc0c17cee,16,46),(0x14ce4aeb2041debc5e04,16,53),(0x2c722bc9d61cfc5274d8,17,56),(0x7de2d74e3a689890364,18,24),(0x3be809dd0525827f88e,18,52),(0x10ee99a5adbecc4d6bc0,18,54),(0xf9a1bd9213de8fcde5c,20,48),(0x1dcd7a867f50b9e79e54,20,57),(0xb2862ba1412dd15caa8,21,21),(0x99114c07bfb34484250,21,48),(0xa9ee5b78b91f56e8620,22,22),(0x81c33e475deaf65c7c4,22,24),(0x10bc1ae9f1726dd09a,22,40),(0x28d27b7276b0e147f404,22,57),(0x1336bf610b361f167d60,23,28),(0xb000ab3fa00c452550,23,40),(0x288db53840b8c6a9a4,23,42),(0x11cc50857d71ab38d2a6,23,49),(0xe3693b0b3b7324e8542,23,53),(0x105e45bce89614dc31e8,23,58),(0x8c83e1a75006cb1d80,24,39),(0x3b2f6a9c2eefcdf87ea,24,40),(0x852c5d6ac4cd890ac40,25,32),(0x558583aa96d3aa1964c8,25,35),(0x15b4ac39f388f4d6066,25,38),(0x36b39841c305d990032,25,40),(0x190790a2b8696858f24,25,41),(0x1912fbe1c8e995a03ec,25,49),(0x31bec6ce9f5bc7703d5a,25,53),(0x76ff284b261927e926e,25,57),(0xed1b8a8f3078ed0a58c,26,35),(0x1520077f31d56c073f4e,26,52),(0x19af9e8a008e191f2b8,26,54),(0x31494776d73d4fe6d722,27,54),(0x52a6e562fadca7fcf60,28,36),(0x287e31d29aa188ff34c,29,29),(0x1102d729b698a8bf0138,30,32),(0x21466c6c1cdd66174b4,31,40),(0xadb3bb897b81bb0c1c0,31,54),(0x13e56040e588c56e1e46,31,56),(0x1778a91f819c13b5f0a2,31,58),(0x1705fbe3026a90ad368c,32,32),(0x1f2e5c8980c7b7e7198,32,36),(0xcf9c52587a29d8f616,32,41),(0xf24394524568b41a94,33,40),(0x1194af04bc3d002a15f4,33,53),(0x43f652dfdb99a24a56ee,33,57),(0x3b6da068649ea78184c,35,38),(0xdd919304d898d83c5f4,36,38),(0x23e8536688fe272304,36,40),(0x3201f14b51a6bb9949d,38,47),(0x7b108db80ad8a127dde,38,48),(0x21e01913d681ba034e4,38,56),(0x24fbf12e1dcd5f232d7,38,58),(0x163bea006a50063c10c,39,46),(0xb4e8dc42e92c774dc7,39,53),(0x3c408c7744f5816130a,39,54),(0x448db23d2497efac81,40,40),(0x55bb0618b262019083b,40,46),(0x7071e56f10de1840090,40,51),(0x69f4c0677ae048c1050,40,54),(0x9dcc8f391fb139670ec,40,58),(0xf9986f92ec8acd0896,41,46),(0x14e2baa4eb1b7f2337f,41,51),(0x4150c583f11b020cb9a,41,57),(0x8ad180c043bc7b929f,42,54),(0x2b8956d82f46293935,42,55),(0x35507d336ce89e3cfb66,46,56),(0x1edd0b27ea5a5bcc99d4,48,54)]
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
theorem conclusion : AffineWireTree.Solves t3780 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3780

namespace W113Vega13.C00.N3781
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3781.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xbb9cc1b579d7225e8b708,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b020f3805370a360a30052d052c01280a230619040e020d2317]⟩,⟨2,0x1179e925f87d837ee42412,0x110102000110,[.raw 2 0x35dffd7 8 0x13702013a020304]⟩,⟨2,0x50d1d9d1c855963d0f54a,0x110102001110,[.raw 2 0x35dff57 6 0x12d02013a02]⟩,⟨2,0x1e26cb247f8c3fcdb6bd2,0x110101010021,[.raw 2 0x35dddfd 10 0x1320224020a06012f02]⟩,⟨2,0x4910708ba131a7d7af468,0x110101010201,[.raw 2 0x35dddfd 10 0x13a0137012e06012f02]⟩,⟨2,0x7858dc1a4c77ca1186300,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0201320224020a06]⟩,⟨2,0x66230d3a943dd2a14d014,0x1211011000011,[.raw 2 0x1d75ff5 27 0xf3805370a360a30052d052c01280a230619040e020d2317012b02]⟩,⟨2,0x220f02270bd0781e4142a,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x4da22681bb262a03768da,0x110100200110,[.raw 2 0x35dffd7 10 0x137022204013a020304]⟩,⟨2,0x3238d89c769b5386304b4,0x110100201110,[.raw 2 0x35dff57 8 0x12d022204013a02]⟩,⟨2,0x7b28d04a6be59b8273b8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x639bf5e2bb75d14f252ae,0x101001010021,[.raw 2 0x377ddfd 10 0x1320201310224020306]⟩,⟨2,0x16d6d873b81492535a8a2,0x100101011021,[.raw 2 0x37ddd7d 10 0x1320224020306013102]⟩,⟨2,0x2a5a8423586c539865810,0x1001010111201,[.raw 2 0x1f7757d 10 0x13a012f012e06013702]⟩,⟨2,0x956f2f70caec321107392,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3781.length) := [(0x3bc18b8eb1ad22d7f65c,3,38),(0x1b3ca4b7dc147c24982b6,3,40),(0xacebe112685ab61ec796,13,40),(0xcecc7d20cf33aaa3611d6,13,48),(0x27061662edb1951d328046,13,50),(0x101c5d6fb1eb29b7fb5db6,13,56),(0x1d3b3694b0b90e2794bebc,14,36),(0x10f93a6ac191db7efbf9bc,14,56),(0x307925f8d11a555127ff6,15,56),(0x2b3efe2f93d093e635a914,16,35),(0x1511cccffcdfef3ccfebb4,17,36),(0xc10e2bb2c6c55b0e9a1fc,17,56),(0x20e723039b455a417a5738,20,35),(0x1080fe6f3914d99062ef0,20,38),(0x3a5b0bf9b9159eb914b8,20,40),(0xdc0e8cf3f77caf247a428,20,48),(0x10fb0219b41cb15703b960,20,54),(0xaae39baf4984219a01c62,21,48),(0xe997d17bc7c3f2e85c04,22,22),(0x3707afd740ace6a4b848c,22,48),(0x6b744a2e129e06b2e1d5e,22,57),(0x30f0d1a70c764217765d6,23,40),(0x1d9a4b89ba19708d03788,23,55),(0x150602ab296b463965309c,24,35),(0x10c09eacb41f921f1e326,24,40),(0xa8fcb082511fb664151a,24,42),(0x29bfe9a9c6b0e54a9366,24,55),(0x13116f073af7dbe5f832a,25,40),(0xad6def5d8503acda0567c,25,50),(0x287474a8260ff69a53a40,25,53),(0x1934373ddc50a1292e2c64,25,58),(0xbc33628e61f9115dc7d80,26,35),(0x1869a034315cc9e68d6b54,26,56),(0x2ce1cf752ac15c24f54fa,26,57),(0x13680d05a18134ed8a24f6,27,54),(0x282429d1dc998d7d32a82,27,55),(0x5946b6006e225e67dcd78,28,55),(0xdda333b42eb166b3fd8,29,32),(0x3246bea508739ee38842,29,38),(0x2e937b9abaf12513cbda,29,40),(0x1f47e3bf7023b06047f0a,29,46),(0xcf3061cfd407c6baed704,29,51),(0x49bd9109104979ce64b7a,29,53),(0x3e91a5fe2efa7a59048a0,29,55),(0x1db54ab34b3261ba9eb550,29,58),(0x2982db98a78ff88d0c1d8,30,32),(0x12eb66975333a78c3f9178,30,35),(0x248b2d7856442437f6d2,31,40),(0x6066285235baf6deee49c,31,51),(0x182e0fd42ecf3f9725635a,31,56),(0x726adabfee825224ec086,31,57),(0xffff2fe68da243cd67c44,32,32),(0x1650727a53ec7616936898,33,36),(0x4d6a93755d6442e7cb870,33,56),(0x27d3cd9d03cf4cfca720a6,33,57),(0x58f98319377a0a02562a,34,38),(0xe082bf7c564de0c30a4a,35,39),(0x74b6348561462914e082,35,41),(0xac9b03f441e1e4e075412,36,38),(0xa84978baf6e4b4dcf658,36,40),(0x1eddf8c99be51a895b2dc,36,42),(0x4d7210f5ffe74c703ea5c,38,48),(0x2dfeef86ef03a05026b1b,38,56),(0x11dd21d68de016200d51c,40,46),(0x19e8ed94ee56b9d2c3572,40,51),(0x3374e8583a7ed2f4e9183,40,54),(0x22d68f6a81f31c95776ef,40,57),(0x23b3c47bd51b11031f457,41,46),(0x16eea897fa2275bcf38ab,41,51),(0x1cc5f117d99bdb95e3293,41,57),(0x283499a908d36d87f6dc7,42,54),(0x1ccf42ece433de3e93d4b,42,55),(0x113414c42a64565e569396,43,53),(0x1d7e2a628ade82e2a1472,48,54),(0x62b5d979aa4726f9e1f0a,53,53),(0x3cad14e917fa15bd2043c,56,56),(0x8758dd5fed38e363f0552,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3781 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3781

namespace W113Vega13.C00.N3782
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3782
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3782.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xb70f21f76656981b316,0x110102011100,[.raw 2 0x35dfd5f 14 0x13302013901360130022402230a]⟩,⟨2,0x5e6102ceba1301ebe4c,0x110101011200,[.raw 2 0x35ddd7f 16 0x13302013902360130012b022402230c]⟩,⟨2,0x2ed12b14eae73bbe6a2,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0xdcfcce27ff041db893e,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b020f3805370a360f30052d01280a2304190215020e040d2317]⟩,⟨2,0x103b7debfb83d116037c,0x110101010021,[.raw 2 0x35dddfd 10 0x1320224020a06012f02]⟩,⟨2,0x1a9c41b85051c23090c,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0201320224020a06]⟩,⟨2,0x264703dbff294f41f9a,0x1011011200011,[.raw 2 0x1d75ff5 14 0x1390136012c022402230a012b02]⟩,⟨2,0x2a9625340ff1906fe22,0x1211011000011,[.raw 2 0x1d75ff5 27 0xf3805370a360f30052d01280a2304190215020e040d2317012b02]⟩,⟨2,0x4043d848d5e7bcd1d70,0x1001011200011,[.raw 2 0x1f75ff5 16 0x13901360130022402230a0133022204]⟩,⟨2,0x1ac4e69e4901d1f453a,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1390136012b06012c02]⟩,⟨2,0x8082f56a0c00a8001b4,0x101001010021,[.raw 2 0x377ddfd 10 0x13202012f0224020a06]⟩,⟨2,0x2f7b2eab756f8c53534,0x1011010200110,[.raw 2 0x1d77fd7 14 0x1310201390130012e022402230a]⟩,⟨2,0x32c224b239b17ce3c0,0x1011011000211,[.raw 2 0x1d75ff5 8 0x136020604012b02]⟩,⟨2,0x3c7b3e600c67388fb40,0x1010210100110,[.raw 2 0x1df77d7 12 0x13102240401390130012e06]⟩,⟨2,0x51ad4d8f77bff944ec8,0x110012000111,[.raw 2 0x35f7fd5 14 0x13601330130022402230a013902]⟩,⟨2,0xb0b76c77eb0d5b798ec,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3782.length) := [(0x165a1d3b76a575e590d4,3,15),(0x2986f71d070ddf2be2fc,3,33),(0x2e85c229afe89fb0935c,10,31),(0x44fdf0102b4af77fdc48,13,36),(0x42478d87392023df32,13,40),(0x11a3659463a3a44049c6,13,46),(0x1d4ff379216f14d9d180,13,48),(0x2455fbfd4d30bfc909e0,13,50),(0x1bc9bbe66fca4ea59834,14,56),(0x729d369107abf007b18,15,35),(0x19fe598bc1e677332f8,15,46),(0x3c68f6bc0d64b4d53f8,15,48),(0x9966c1b267f24340a30,16,46),(0x772606a5faccfd66b48,17,56),(0x11d7f4d7ae992e4ab1b4,20,48),(0x1492a5f8a6a692deb30c,20,55),(0xfbeec384be8331ef6c2,21,55),(0x4130e1c929c9ba37058,22,22),(0x2c472838429772c28c68,22,35),(0xb91a364971f4b6cdd4,22,39),(0x45f1fa2b01efce74e8,22,40),(0x8045cd5852a61c42b48,22,48),(0x7f659e1420855cf188,23,29),(0x3388806ea48aeb3b25c,24,35),(0x213e855b265fad68f6,24,40),(0x2c957ca22f1737c3d6c,24,45),(0x711d48db5f288b00242,24,50),(0x5c10d9a6f65e777b494,25,25),(0x160ac7c42d8b592f62c,25,40),(0xedabbbbda7541f10c7e,25,48),(0x288f8fe473c2cda47b14,26,36),(0x1726d2e6be0e2c295da,26,40),(0x43a10925cbd17b40642,26,48),(0x16519f6181b91e74d2ce,26,56),(0x1b22e14662c4533d2c,28,40),(0x47ac303f516e9c7d6a80,29,36),(0xdbcd95d43fe3b2e06e,29,40),(0x10940eb293b1213df9c0,29,51),(0x154cd3e911091a2d30c2,29,57),(0x5bf0731786cc8d6bfe6,30,54),(0xd78bc830ba493321fa0,31,45),(0xa0e061a8dcd524ad40,31,51),(0x206f64c5c380a556650,32,32),(0x15a08d2a42e25684118,32,40),(0x138233b67f4c59e08f18,32,43),(0xa7c7a889a5564f650f8,32,46),(0x3ed57449580434ba4e3a,32,48),(0x251109633acf572f5eb4,32,55),(0x15dad2c08322cb8a8564,33,36),(0xf038245fe2961d9e398,33,48),(0x1880318901662641e7a,33,51),(0x5f2e142f76c23c8db8,35,38),(0xf7607bda9bddd95b5c,35,39),(0xd8091eca9ad73b5726,35,42),(0x2da1fec87e3506aaed08,35,43),(0xb080d4b6db4d7f258fe,35,53),(0x68a89839e0580add056,36,38),(0x99abfed9779cfc0a7ce,36,41),(0xa994bcf5c14c88816,38,45),(0x63762a6dfb21168a7b,38,48),(0x1e463f44582f51097c,38,55),(0xa06dee98dea64a51c6,38,56),(0x1a00a32948225b02196,39,54),(0x6f91c8bfaa467085fd,39,55),(0x2630818090e7e90a3ce,40,44),(0x193116fdf9cc6a23539,40,46),(0x21e26c63e05d0ce09a2,40,51),(0x1770b6aeaaabfe5d21d,40,54),(0x1bd090df12b440a8639,41,48),(0xd3ac3193914afe9eb36,43,43),(0x2ce8685e5135b79d9f99,43,46),(0xc414f77b48b2afef73e6,44,54),(0x5cf4a85f0718d70a6329,50,50),(0x940bbee6cfb56e9b8e6,52,52),(0x2c12874a1d7e761a3f9d,52,56),(0x2d31738e265df325cc90,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3782 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3782

namespace W113Vega13.C00.N3783
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3783
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3783.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x37100ea507628cedde,0x110101010021,[.raw 2 0x35dddfd 10 0x1320224020a06012f02]⟩,⟨2,0x1a2f9eaeb968b61b56,0x110101010201,[.raw 2 0x35dddfd 12 0x1380137012e020c08012f02]⟩,⟨2,0x675d641167aba36154,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7e786cd66ad58d4aa8,0x110102000110,[.raw 2 0x35dffd7 10 0x137020138020c020306]⟩,⟨2,0x22399e5eccb01fc2f4,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x4983db57ece0877c94,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0201320224020a06]⟩,⟨2,0xd8ee0aafa1b90db50,0x1001010101210,[.raw 2 0x1f77777 12 0x12f0201380137012e020c08]⟩,⟨2,0x2540193fc6bb53b600,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x15ae68bb43b92438fe,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x60725493f6c49a57a8,0x101001010021,[.raw 2 0x377ddfd 10 0x13202012f0224020a06]⟩,⟨2,0x311971569c8cf862e2,0x110100201110,[.raw 2 0x35dff57 10 0x12d0222040138020c04]⟩,⟨2,0x1a9cd5c0cb4ed92c00,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013602]⟩,⟨2,0x3d35c0df6f3a01eb82,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3783.length) := [(0x33c4bf117055652460,3,39),(0x54719bd66832c49c18,3,40),(0x602d91c4db536a5ec0e,3,52),(0x364ff90eaebe2dae16e,10,46),(0x1ba817e848a4d865746,10,48),(0x55907f0a4cae8b0076c,12,12),(0x2ab7b78a9cf3e01c08,12,18),(0x396856f9694959ad90,12,29),(0x35571057daa368870fc,12,50),(0x3b9eacd8eb8a067d24,12,53),(0x5907bba13b7acaf648,13,46),(0xc9cb22ffbbbe747bc4,13,48),(0x16b1f279ac5434b9d02,13,50),(0x2539c2d5e93477a10e,13,52),(0x29b04d2166026652e24,14,36),(0x487daa63c5a1dc2464,14,45),(0xbbdc04f8291da0917e,16,52),(0x1952a5f5b864c628b0,18,36),(0x71e286ddd6448bdc6,20,40),(0x6e9099d5da4ece3b36,20,48),(0x836ab508ff32ce2344,20,55),(0x289a7ee91a2167213e,21,55),(0x52a6631ad404c1fd64,22,22),(0x8c834ea2e2418b7d4,22,35),(0xa44d677b6ef0707e8c,22,47),(0x1214295eba80ef6904,23,55),(0x3c141b0aa1e135d2b8,24,34),(0xf4a8b1879a935a6e0,24,40),(0x1e86aa9f753b91a54c,24,52),(0x77ab5b703771f1aed6,24,55),(0x1465f93d3ba7fa2ec0,25,40),(0xcc72cd96be6d4040a,25,46),(0x199e724c01497723ae,25,48),(0x45d1d24e5436617ad4,27,36),(0x17f2e0a836e270b32,27,55),(0x5f50a41ac4a53075cc,29,36),(0x4c98422cb419ef8b18,29,46),(0x643e498348f9af030,29,51),(0x911057255102e3dbce,29,56),(0x14597d881166af6208,31,45),(0x1e2e35cb63a505b3a,31,48),(0x1242c4a07bacb383dd4,32,35),(0x353abd26543d468e6b8,32,36),(0x159b4da9d1e960cb412,32,45),(0x16d52333a9d23904054,33,36),(0x4c9a87343d90984390,33,52),(0x388e2177e38e2b01c28,34,51),(0xbdfabfc9180fe0d9f4,34,53),(0x2077dd4e8099853775e,34,56),(0x211f6febc0a076f64c8,35,43),(0x425ea22e7296a449ce,35,45),(0x86ebcfa5fed01d0102,35,47),(0x34946f79ecf5ecb3ee,36,38),(0x432245b1b611b0651a,36,40),(0x229b7ac1aaff9d8a506,36,46),(0x38d6113e02bb3553f2e,36,50),(0x1f31bd5ba3970bbb36e,36,53),(0xdef41bab55cba0ff0,38,45),(0x12138338422a934ca7,38,55),(0x2ec565daf22fc67de,39,45),(0x14eaa86a2e7b2791d,40,40),(0x420b4249e91f6c723,40,44),(0x2c053f8d82a3eb317,40,45),(0x328115029f5d385e2e,40,51),(0x3d24337d80a66fec91,40,54),(0xb3fcf2cc130fe7e4f,40,56),(0x13879bbcb11cd2c778,42,54),(0x440889fb504d1ece4,42,55),(0x4c833d96a7452583df,45,51),(0xd0e2ba91d1a62a8352,45,52),(0x131586bcac4b994a5a4,46,52),(0x48814940135cd45941,48,51),(0x1abfea73c42d2497e9d,48,54),(0x87d69a184b5c0d79f7,50,50),(0x459728e2c158321ad4f,50,51),(0x245bd7cba1dcaa8074,51,52),(0x23730b327fe3c61b78,53,53),(0xedcf5662b160803927,54,54),(0x43660bfa571f26b0c42,54,55)]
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
theorem conclusion : AffineWireTree.Solves t3783 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3783

namespace W113Vega13.C00.N3784
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3784
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3784.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1e491,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013702]⟩,⟨2,32020,0x110101001120,[.raw 2 0x35ddf5f 12 0x12d02013701320131022408]⟩,⟨2,0x1e7e2,0x110101010021,[.raw 2 0x35dddfd 10 0x1320224020a06012f02]⟩,⟨2,0x23045,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,3762,0x100101011021,[.raw 2 0x37ddd7d 10 0x1320224020306013102]⟩,⟨2,0x207db,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0201320224020a06]⟩,⟨2,88017,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,98297,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,33427,0x101001020011,[.raw 2 0x377dff5 12 0x13202013701330131022408]⟩,⟨2,55640,0x101001010021,[.raw 2 0x377ddfd 10 0x13202012f0224020a06]⟩,⟨2,15669,0x1011011000211,[.raw 2 0x1d75ff5 8 0x136020604012b02]⟩,⟨2,51066,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013602]⟩,⟨2,45182,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,51460,0x1010110121100,[.raw 2 0x1dd775f 12 0x13701330131022408013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3784.length) := [(991,0,0),(2838,0,1),(2591,0,2),(1856,0,3),(1948,0,4),(2662,0,5),(2758,0,6),(1984,0,7),(2609,0,8),(2507,0,9),(2096,0,10),(1829,0,11),(2532,0,12),(591,1,1),(1453,1,2),(2791,1,3),(2940,1,4),(2272,1,5),(2152,1,6),(2746,1,7),(2461,1,8),(2364,1,9),(2971,1,10),(2841,1,11),(2055,1,12),(804,2,2),(2506,2,3),(3087,2,4),(2023,2,5),(2317,2,6),(2507,2,7),(2433,2,8),(2384,2,9),(2662,2,10),(2878,2,11),(2530,2,12),(480,3,3),(3372,3,4),(1401,3,5),(2586,3,6),(1521,3,7),(2321,3,8),(2400,3,9),(2181,3,10),(2463,3,11),(3040,3,12),(7833,3,40),(0x3253d,3,52),(787,4,4),(2308,4,5),(2122,4,6),(2646,4,7),(1864,4,8),(1864,4,9),(1032,4,10),(2613,4,11),(3102,4,12),(1537,5,5),(2652,5,6),(1998,5,7),(2770,5,8),(2833,5,9),(3444,5,10),(1467,5,11),(1119,5,12),(1021,6,6),(2594,6,7),(2262,6,8),(2304,6,9),(2920,6,10),(2163,6,11),(1334,6,12),(0x1b5bd4,6,34),(0x27e7c3,6,45),(920,7,7),(2453,7,8),(2458,7,9),(2241,7,10),(2203,7,11),(2759,7,12),(1192,8,8),(2482,8,9),(2734,8,10),(1849,8,11),(1666,8,12),(1232,9,9),(2779,9,10),(1931,9,11),(1679,9,12),(1084,10,10),(1243,10,11),(2281,10,12),(88709,10,18),(0xb8fed,10,46),(0x11cbd9,10,48),(1485,11,11),(3477,11,12),(0xc986f,12,12),(0x4548a,12,34),(0x263177,12,45),(0x12124f,12,46),(0x2be1d9,12,48),(0x127163,12,50),(0xcafa3,12,52),(0x8e1df,12,54),(0x156fd9,12,55),(0x592d5,13,48),(72720,15,45),(20237,18,20),(0x219dc,18,49),(0xb4516,19,36),(46731,20,35),(0x250b9,20,48),(79216,21,36),(0x74dd8,22,35),(0x4f895,22,54),(3313,23,40),(0xb149a,24,35),(20883,24,40),(39301,25,40),(63648,25,46),(26294,25,48),(8979,25,53),(0x6c28a,27,36),(0x46fde,29,48),(0x72e71,29,51),(5740,30,36),(0x4de6f,32,36),(0x202755,34,51),(0x1021dc,34,54),(0x68a17,35,43),(0x16390c,35,45),(0xd4974,35,47),(0x1c5ae2,35,54),(14079,36,38),(17899,36,39),(59991,36,44),(0x1947b6,36,46),(0x2eb678,36,49),(0x18b65b,36,50),(0x34c342,36,51),(0x154895,36,52),(41069,38,45),(41689,39,54),(710,40,40),(66083,40,51),(30297,40,54),(24626,40,55),(3274,42,54),(93611,45,47),(0x44c07,45,48),(0xbdc7d,45,51),(0x7f278,45,55),(0x81cdb,46,55),(0x54570,48,51),(0x10b828,48,54),(0xe10cd,50,50),(0xd5ef7,51,52),(0x247e0,52,54),(0x4ee8a,52,55),(0x124249,53,55),(0x3b387,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(411,![10,-2,-10,-15,-23,40,16,-3,19,19,29,-36,-35]),(2692,![11,-7,4,40,-22,12,-16,23,-9,-9,-3,5,-14]),(44837,![2,-3,-2,-1,4,-2,-2,0,0,0,4,2,-3]),(178,![22,-28,-18,-6,38,-22,-21,5,-5,-5,40,19,-35]),(1649,![11,3,12,2,-26,-40,-13,18,22,22,29,-14,27])]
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
theorem conclusion : AffineWireTree.Solves t3784 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3784

namespace W113Vega13.C00.N3785
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3785
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3785.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,97238,0x100101211001,[.raw 2 0x37ddd7d 8 0x136020004013102]⟩,⟨2,0x3eb49,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x40870,0x110101010021,[.raw 2 0x35dddfd 10 0x1320224020a06012f02]⟩,⟨2,46638,0x1200100111100,[.raw 2 0x1fdf55f 8 0x135020304012c02]⟩,⟨2,0x1b484,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0201320224020a06]⟩,⟨2,37118,0x1011010200110,[.raw 2 0x1d77fd7 8 0x131020136020004]⟩,⟨2,8896,0x100101011021,[.raw 2 0x37ddd7d 10 0x1320224020306013102]⟩,⟨2,14896,0x100101211000,[.raw 2 0x37ddd7f 17 0x1360205340a22021d0218021604150f0d]⟩,⟨2,0x2222a,0x1210010000111,[.raw 2 0x1df7fd5 8 0x134020136020904]⟩,⟨2,8093,0x210101011100,[.raw 2 0x3dddd5f 10 0x1330201300222020c06]⟩,⟨2,14409,0x1010110101120,[.raw 2 0x1dd775f 10 0x1310224020306013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3785.length) := [(2496,0,0),(5602,0,1),(7160,0,2),(6687,0,3),(5788,0,4),(7375,0,5),(6509,0,6),(5830,0,7),(6384,0,8),(6329,0,9),(6402,0,10),(6012,0,11),(6709,0,12),(2817,1,1),(6891,1,2),(6650,1,3),(6040,1,4),(7382,1,5),(6351,1,6),(5834,1,7),(6068,1,8),(6295,1,9),(5909,1,10),(6183,1,11),(6799,1,12),(2062,2,2),(6128,2,3),(7514,2,4),(6569,2,5),(5887,2,6),(5707,2,7),(6290,2,8),(6726,2,9),(4958,2,10),(6425,2,11),(4555,2,12),(2731,3,3),(6783,3,4),(7125,3,5),(6062,3,6),(4432,3,7),(5583,3,8),(6191,3,9),(4052,3,10),(7495,3,11),(5472,3,12),(0x180688,3,35),(0x966f4,3,44),(0x6daa6,3,48),(0x1e3cee,3,52),(2567,4,4),(5316,4,5),(6363,4,6),(7682,4,7),(6640,4,8),(5954,4,9),(8178,4,10),(5746,4,11),(7099,4,12),(0x4b0151,4,36),(2509,5,5),(6000,5,6),(6590,5,7),(5108,5,8),(5626,5,9),(5738,5,10),(7396,5,11),(6767,5,12),(3039,6,6),(6789,6,7),(6590,6,8),(6331,6,9),(6847,6,10),(6029,6,11),(5653,6,12),(0x1c6d97,6,36),(2557,7,7),(7122,7,8),(6951,7,9),(5779,7,10),(6075,7,11),(5929,7,12),(3468,8,8),(6385,8,9),(7514,8,10),(5685,8,11),(6801,8,12),(3054,9,9),(7123,9,10),(5993,9,11),(6690,9,12),(3128,10,10),(5795,10,11),(6046,10,12),(3149,11,11),(6284,11,12),(1633,12,12),(0x72b46,12,24),(0x2a4c6,12,25),(0x31db7,12,26),(0x31069,12,46),(0x15ff2b,12,48),(0x3f823,12,49),(0x86d44,12,50),(37996,12,52),(0x3bcb7,13,36),(0x40167,13,46),(0x28800,13,48),(0x223c1,13,50),(24063,18,25),(0x5217a,18,51),(0x22d6e,19,36),(0x5574e,21,54),(0x2d640,22,51),(0xa077d,23,35),(0x19c78,23,36),(0x2caab,23,52),(0x62e23,23,54),(0xc67b7,24,35),(25440,24,40),(0x4ffed,24,45),(0x6ce50,24,54),(8840,25,40),(8126,25,45),(0x1f51f,25,46),(0x6fabe,25,48),(0x43994,29,48),(41886,29,50),(0xa0f35,29,51),(58179,32,54),(52436,34,51),(6009,35,45),(63783,35,46),(0xf8d0f,35,51),(38076,36,38),(11515,36,40),(76757,36,41),(46293,36,48),(0x83fa8,36,50),(0x3359d7,36,51),(0x101290,36,53),(0x2787c,36,54),(23265,38,45),(39960,40,46),(338,40,48),(65566,40,50),(9731,40,51),(13906,42,51),(0x1dc05,45,49),(0x3e747,45,51),(0x23cf2,45,52),(0xbd91a,45,54),(61788,46,49),(4385,46,52),(0x1d0131,46,54),(0x1bb09,48,50),(0x1747c1,48,51),(0x44745,50,50),(0x286d4,50,52),(0x449f5,50,53),(0x67ef1,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1317,![6,-8,-17,-40,27,-35,12,18,32,15,31,-19,7]),(12,![40,-16,-12,10,13,6,-3,2,-8,-16,8,-1,-10]),(2182,![13,5,32,1,-40,-21,-15,34,-5,-13,31,7,0]),(63103,![3,0,2,0,1,-1,1,1,-4,-4,-2,1,4]),(1300,![2,7,-16,9,-4,-40,9,18,13,13,13,2,23]),(274,![36,-23,-32,-20,40,5,0,-3,7,7,5,-12,-2]),(409,![10,20,12,-33,10,-40,0,-24,-4,-4,-5,37,-33]),(206,![17,17,-19,40,-13,-9,-15,30,-10,-10,19,-6,-27]),(1565,![26,10,0,-11,7,-40,7,14,-6,-6,2,4,33]),(791,![21,13,-40,-32,28,-7,-6,-8,12,12,-17,4,-37])]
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
theorem conclusion : AffineWireTree.Solves t3785 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3785

namespace W113Vega13.C00.N3786
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3786
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3786.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x160ef049,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb1be21,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xb65583c,0x110101010021,[.raw 2 0x35dddfd 10 0x1320224020a06012f02]⟩,⟨2,0x3a97ad3,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0201320224020a06]⟩,⟨2,0x6b12530,0x100101211001,[.raw 2 0x37ddd7d 16 0x1340130012e02240223020c0c013102]⟩,⟨2,0x59b0c46,0x101001010021,[.raw 2 0x377ddfd 10 0x1320201310224020306]⟩,⟨2,0x3b50ad2,0x1112010000111,[.raw 2 0x15f7fd5 12 0x1310130012e020c08013402]⟩,⟨2,0x1eda172,0x110210000111,[.raw 2 0x35f7fd5 14 0x1310130012e0224080134020c04]⟩,⟨2,0x27198ef,0x2101111000,[.raw 2 0x3fdd57f 12 0x1340201310130012e020c08]⟩,⟨2,0x16ad1de,0x1010110101120,[.raw 2 0x1dd775f 10 0x1310224020306013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3786.length) := [(0xc039f,0,0),(0x180a87,0,1),(0x180788,0,2),(0x180ac8,0,3),(0x180e07,0,4),(0x180c75,0,5),(0x180a63,0,6),(0x180b19,0,7),(0x180e9a,0,8),(0x180e78,0,9),(0x180be7,0,10),(0x180715,0,11),(0x180cb3,0,12),(0xc04b6,1,1),(0x180d29,1,2),(0x180a89,1,3),(0x180dbc,1,4),(0x180cb0,1,5),(0x180a24,1,6),(0x180846,1,7),(0x180bc6,1,8),(0x180bf4,1,9),(0x1807e8,1,10),(0x180b52,1,11),(0x180c16,1,12),(0xbffcb,2,2),(0x180c4a,2,3),(0x180fbf,2,4),(0x1804fe,2,5),(0x180729,2,6),(0x180e63,2,7),(0x181267,2,8),(0x18129c,2,9),(0x18135d,2,10),(0x180711,2,11),(0x180c05,2,12),(0x78c32a7,2,35),(0xc0428,3,3),(0x180b21,3,4),(0x180add,3,5),(0x180bb3,3,6),(0x180b31,3,7),(0x180c3b,3,8),(0x180c4d,3,9),(0x180c19,3,10),(0x180acf,3,11),(0x9cc68a3b,3,12),(0x1ff59efc,3,48),(0x31b16c5,3,50),(0xc0273,4,4),(0x180cb3,4,5),(0x180e16,4,6),(0x180de0,4,7),(0x1806a5,4,8),(0x1806ae,4,9),(0x180b7e,4,10),(0x180d22,4,11),(0x180bd2,4,12),(0x3ec9094c,4,48),(0xc018a,5,5),(0x180ac7,5,6),(0x180e7e,5,7),(0x180e76,5,8),(0x180e5d,5,9),(0x1812da,5,10),(0x180c39,5,11),(0x18080c,5,12),(0xc05e1,6,6),(0x180b18,6,7),(0x180d71,6,8),(0x180d48,6,9),(0x180cb8,6,10),(0x1809d4,6,11),(0x1807ac,6,12),(0xc039b,7,7),(0x180ac6,7,8),(0x180a9c,7,9),(0x180612,7,10),(0x180bd6,7,11),(0x1809fe,7,12),(0xc02ba,8,8),(0x180584,8,9),(0x1806e2,8,10),(0x180efe,8,11),(0x180c9f,8,12),(0xc02b2,9,9),(0x1806d8,9,10),(0x180ee5,9,11),(0x180c79,9,12),(0xc008e,10,10),(0x180d26,10,11),(0x180cdc,10,12),(0xc0360,11,11),(0x180d6a,11,12),(0xc0448,12,12),(0xc4fc570,12,13),(0x3315ca1b,12,46),(0x1bb2a628,12,47),(0x32dd1792,12,48),(0xba9b3c,12,50),(0x22ce758e,12,51),(0x400603e9,13,36),(0x144d191c,13,46),(0xbf86278,13,48),(0x8d283f1,13,50),(0x8edda51,14,45),(0x59f7a62,15,46),(0x6f51e76,15,52),(0x8072be7,16,46),(0x1aa37286,18,51),(0xf236331,19,36),(0x759bd05,22,35),(0xdbc398e,22,43),(0x8c3a82,22,45),(0xa8112fd,22,48),(0x37452d9,22,51),(0x147dada1,23,36),(0xffa8a94,24,35),(0xf603f2,24,40),(0x1a8646a0,24,45),(0x28d49f9,24,48),(0x24b2428,24,50),(0x5a62321,24,52),(0x1d10185,25,40),(0x3593082,25,48),(0x16628d5d,25,50),(0x1aeb6560,26,36),(0x9574d1,26,40),(0xe27865,26,48),(0x17c0c116,27,36),(0x1596950e,28,36),(0x216410ca,29,51),(0x30dda973,32,36),(0xeca0048,33,36),(0x4c69af33,34,52),(0xf50ea9,35,35),(0x75ff1415,35,43),(0xfb0fd9fb,35,46),(0xadb55f11,35,47),(0x62088711,35,52),(0x2aa1bd9,36,41),(0xffc866fb,36,43),(0x386ac779,36,50),(0x579e9181,36,51),(0x3da4d8f7,36,52),(0x29c9e5e,40,46),(0x26d50c6,40,50),(0x2dc7889,40,51),(0x349590,42,51),(0x11e883cd,43,52),(0x200cdab4,45,46),(0x1355b3a9,45,47),(0x97e8204,45,49),(0x2148c6bf,45,51),(0xcf6dd5d,46,48),(0x56c65ea8,48,51),(0xd8007d,49,52),(0x3dee969c,50,50),(0x12f84e90,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2237f12,![0,1,-4,2,1,-2,-1,1,1,1,2,-1,0]),(0x4a707,![4,-14,40,-21,-7,16,11,-14,-11,-11,-23,8,3]),(0xdd2a94,![2,1,-2,4,2,1,1,-1,-3,-3,-3,2,2]),(0x2586b94,![1,-2,-1,-3,4,-2,3,0,-1,-1,2,0,3]),(0x3fe4a,![1,-10,-15,-1,4,18,35,6,-7,-7,3,-13,-40]),(0x30a5963,![3,3,1,0,-4,-3,1,3,-2,-2,3,2,-1]),(0x9ca5f,![30,25,15,-4,-40,-28,12,27,-22,-22,30,25,-10]),(0x115187,![25,-15,3,4,28,-30,-17,-25,7,7,-6,35,-40]),(0x7bbd6,![15,-1,38,16,-16,31,9,-13,-34,-34,-40,17,5]),(0x26e690d,![0,1,1,-1,-1,2,0,-1,0,0,1,-2,-4]),(0x2ae59,![4,-6,-6,8,7,-23,5,6,-2,-2,-7,16,40]),(0x39280dd,![2,0,-2,-3,4,1,-1,-1,-1,-1,-2,0,0])]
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
theorem conclusion : AffineWireTree.Solves t3786 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3786

namespace W113Vega13.C00.N3789
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3789
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3789.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1c16d,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020133020a020606]⟩,⟨2,67061,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040133020604]⟩,⟨2,0x190dd,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350133012c06]⟩,⟨2,90551,0x110101010021,[.raw 2 0x35dddfd 10 0x1320224020a06012f02]⟩,⟨2,0x2bd65,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350133012c06012b02]⟩,⟨2,56132,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133012b06012c02]⟩,⟨2,0x22497,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0201320224020a06]⟩,⟨2,0x2729a,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020133020404]⟩,⟨2,25144,0x101001010021,[.raw 2 0x377ddfd 10 0x1320201310224020306]⟩,⟨2,17162,0x110101011120,[.raw 2 0x35ddd5f 8 0x12d020404013302]⟩,⟨2,1756,0x1001010110021,[.raw 2 0x1f775fd 8 0x133020404012d02]⟩,⟨2,5522,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013402]⟩,⟨2,38590,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13402012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3789.length) := [(9987,0,0),(19110,0,1),(20090,0,2),(19517,0,3),(19176,0,4),(20712,0,5),(18446,0,6),(21279,0,7),(19393,0,8),(19372,0,9),(21202,0,10),(18268,0,11),(19762,0,12),(9835,1,1),(19666,1,2),(19841,1,3),(19708,1,4),(20442,1,5),(19842,1,6),(19257,1,7),(19555,1,8),(19604,1,9),(19600,1,10),(19418,1,11),(19542,1,12),(9160,2,2),(19617,2,3),(21198,2,4),(20434,2,5),(19646,2,6),(18083,2,7),(19301,2,8),(19360,2,9),(18802,2,10),(20264,2,11),(18920,2,12),(9689,3,3),(19716,3,4),(18288,3,5),(20277,3,6),(19642,3,7),(20045,3,8),(20079,3,9),(19015,3,10),(20455,3,11),(20099,3,12),(0xb3b0f,3,14),(0x1275d7,3,53),(9169,4,4),(20318,4,5),(18924,4,6),(20739,4,7),(19502,4,8),(19521,4,9),(20400,4,10),(18532,4,11),(20196,4,12),(38181,4,40),(9052,5,5),(18460,5,6),(19183,5,7),(19635,5,8),(19524,5,9),(18408,5,10),(20516,5,11),(20370,5,12),(10654,6,6),(19865,6,7),(20239,6,8),(20242,6,9),(19538,6,10),(20258,6,11),(19914,6,12),(9541,7,7),(19730,7,8),(19687,7,9),(19713,7,10),(20229,7,11),(18749,7,12),(0x62bed,7,46),(0x9780f,7,51),(9885,8,8),(19792,8,9),(19842,8,10),(19717,8,11),(19468,8,12),(9874,9,9),(19863,9,10),(19752,9,11),(19427,9,12),(9854,10,10),(20164,10,11),(19440,10,12),(0x2d70a,10,31),(0xa60d9,10,46),(0x4baa2,10,47),(0x232809,10,48),(0x46deb,10,52),(9535,11,11),(19844,11,12),(9508,12,12),(0xb12a2,12,52),(0x43e2e,12,53),(50915,13,48),(71304,14,24),(0x1a8ac,14,36),(67662,14,52),(0x47715,15,46),(8090,16,46),(0x2ff89,17,36),(96561,21,45),(0x6679b,22,45),(0xa6554,24,35),(0x3dd91,24,36),(35051,24,40),(0xa0c28,24,45),(68752,24,50),(0xf0bf2,24,51),(97158,25,51),(6196,26,40),(0xcdc99,29,36),(0x9695a,29,48),(0x25aff,29,50),(96587,29,52),(0x512b6,29,53),(0x3f3bf,31,45),(0x267d3,31,46),(0x7bfc3,31,51),(61297,32,32),(0x7528b,32,36),(0x34db5,32,45),(42464,32,51),(0x583f2,33,36),(4136,33,40),(0x114003,35,46),(0x26d5f2,35,51),(29678,36,38),(21462,36,39),(0xed8c8,36,45),(0xf2d17,36,46),(0xc1956,36,49),(0x2f807,36,50),(0x38740,36,53),(58781,38,45),(13849,38,46),(13919,40,46),(589,40,47),(26990,40,52),(4433,40,53),(7,42,45),(8206,44,46),(0x1db88,44,48),(0x3a385,44,52),(0xcf766,45,46),(0x2b227,45,52),(0x566de,46,53),(0x3b9c7,48,53),(0x1ae710,51,52),(0x13db76,51,53),(0x2265f,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(34941,![1,-2,2,-2,-2,1,3,-2,3,3,1,-4,-3]),(552,![10,-15,-15,17,-13,-22,7,40,7,7,23,3,-4]),(1680,![6,5,33,33,-40,10,-11,0,-8,-8,-8,0,-8]),(1121,![9,12,29,-26,-9,-40,-7,6,9,9,-13,7,23]),(24546,![3,0,0,-2,1,2,-4,1,-1,-1,1,-2,0]),(592,![32,-5,4,-18,9,15,-40,14,-10,-10,15,-18,-1]),(1034,![3,9,1,0,-1,-40,-17,33,-1,-1,-5,20,13]),(1199,![9,-3,-26,-24,9,-23,32,12,18,18,40,-20,-4]),(483,![28,6,-30,-8,34,-19,7,-40,0,0,-29,31,-14])]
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
theorem conclusion : AffineWireTree.Solves t3789 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3789

namespace W113Vega13.C00.N3791
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3791
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3791.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xb126e6cfd6cc6686702,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13402012b02]⟩,⟨2,0x767b43678283a4d3346a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3a5b329c88aaacc5602c,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0201320224020a06]⟩,⟨2,0x31089ce0964e83813e1c,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040133020604]⟩,⟨2,0x3d168f0ad05d9a2d7da4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x64804c55843b40d8410,0x1001010110021,[.raw 2 0x1f775fd 8 0x133020404012d02]⟩,⟨2,0x16165d7fc452f3f8d23e,0x101001010021,[.raw 2 0x377ddfd 10 0x1320201310224020306]⟩,⟨2,0x8cc8fb5067600e7c6ba,0x110101010021,[.raw 2 0x35dddfd 10 0x1320224020a06012f02]⟩,⟨2,0x1bf2a5225fe256f46ab4,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0x509b35a1d36cfc4d76d2,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020133020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3791.length) := [(0x89804405fb4f86934700,3,15),(0x1f91a9a5e3360667b888,3,16),(0x4487cf928817852f05f0,3,31),(0x192a718018e0867c4304,3,39),(0x247d1889bd3bb49aae8e,3,40),(0x195200a43f370171a444,6,29),(0x417bf0b5795febee6b50,12,14),(0x6b0010a8b15124a07968,12,17),(0x90c2c442c74338bf52c8,12,24),(0x1de0af0583b11f5d2364,12,26),(0xb9f2b47950446a43a024,12,33),(0x244346dd7a7991308f8d6,12,48),(0x6d3234aa8368e999cd8a,12,50),(0x2f3f3a8bbdfef56ed0c0,13,13),(0x2bb2e44f9c06af2ba2,13,40),(0x1202e172d96f77205930,14,24),(0x2174af6ecb8632f259b2,14,46),(0x5571f29d2411eff9eef4,14,54),(0x7846044ed0cec84af80c,15,36),(0x6be6ff2c27c5e70277f6,16,46),(0x8b88c2400654f9e31ab4,17,36),(0x4e9ef99460c7de43c3c6,17,45),(0xe58225da3139d036a6c,18,24),(0x22e7ce57743f3215d324,20,32),(0x36d9133d2355ed489ad8,20,36),(0x13adbd518c448d800dd0,20,46),(0x4fbf6fa00d554b487da4,20,48),(0x3435163eedf01ae4c3b4,22,24),(0x1151d584613c03fd039c,22,36),(0x28ad65b660b5809f2ec2,22,46),(0x26b857ad1d3c05f2124a,23,45),(0x14ff3ae7a9fb2a9fb0e3c,24,35),(0x373b519988fc03fd460,24,39),(0xaa722c1c3b078562b5a,24,40),(0x23032935590d9fcc89a,24,42),(0xa5e7349c7ddfa7dacc68,24,45),(0x196461d8295ee633f759a,24,51),(0x7145549da65fbc46be8,25,35),(0x28fddced7f4926d41a8,25,40),(0x219fa7ab8e98a0b3b772,25,43),(0x19255c77801520913300,25,50),(0x437aa89c46e3595efad4,25,51),(0x777bbcd271d4f64ace36,25,53),(0x41f9a1a488e770a717c0,26,36),(0x29b6c5410d2243a21076,27,54),(0xad8d88701cdd76a545e8,28,36),(0x56c80f24b66b54538568,29,48),(0x10013ee5e728f398222,29,52),(0xb2e9374ba34f108f3956,31,45),(0x6710f8d06ed29421e8a2,31,46),(0x29568a186345d3d58e52,31,51),(0x90d77b3d30f316d7f180,31,54),(0x4a70e739b34881a63264,32,32),(0x7f5ea6c9faf6d6fe6d54,32,36),(0x65c864d143985ffc67c,32,40),(0x15b5b01ea3cb18b0a9bb0,32,53),(0x17bb468abcb04155e8b0,36,38),(0x124a0b43e237aebae3c0,36,41),(0x95c6720cc9520c75d66,36,42),(0x39c1b70dc43c29c8282,38,45),(0x31d63c8f8267e8ddc97,39,45),(0xa5e6aced4ab798b97,39,46),(0x1a37587bae9eb5d2384,39,54),(0xbcb27abd980ca0363b1,40,46),(0x7a8ae9b2db87b5cd8d3,40,48),(0xca7732fb39945b31936,40,50),(0x180d6835e830bb5103d2,40,52),(0xd57e42bb280fd4a8eae,40,54),(0x8b8731f5fdca07119db,42,45),(0x11573b6580352c97983,42,46),(0x9e666df8969f59e24cd,45,45),(0x2279fd2bc9eec7b36b203,45,52),(0xb33b375c87c5e2c6d3d,46,52),(0xdb573c15f2043f861be4,48,51),(0x54aa35e0b0d57690de0b,50,50),(0x479157a35f5e162cea8f7,51,52),(0xaba0d0334ecc07877338,52,53),(0x580675e305434504a39,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x15299d12a2b2a03b011c,![1,1,-1,-4,4,-2,0,-1,1,1,-2,0,1]),(0x1af13b96b12205f22f54,![0,1,-3,1,0,-1,-3,3,-1,-1,1,4,-1]),(0x6dae5aae3bb18ee098f4,![0,1,2,2,-2,4,-3,-1,-2,-2,-1,0,0])]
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
theorem conclusion : AffineWireTree.Solves t3791 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3791

namespace W113Vega13.C00.N3793
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3793
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3793.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x286af346c1491b62,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013601340133020a08]⟩,⟨2,0x16b8ad5da1b9cc4e,0x110100211100,[.raw 2 0x35dfd5f 12 0x12b020a0401360134013306]⟩,⟨2,0x19bba8af1a0a6cc4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1c79f1e69dc64e48,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0201320224020a06]⟩,⟨2,0x3530ef94d8f1ff00,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020133020404]⟩,⟨2,0x2782246cc63cfacc,0x101001010021,[.raw 2 0x377ddfd 10 0x13202012f0224020a06]⟩,⟨2,0x3063d5be475c215e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1aa054fb7871c6bc,0x1011010200110,[.raw 2 0x1d77fd7 8 0x131020136020004]⟩,⟨2,0x219dc66203659416,0x110101010021,[.raw 2 0x35dddfd 10 0x1320224020a06012f02]⟩,⟨2,0x3ca7666f8c93c7c2,0x210010000111,[.raw 2 0x3df7fd5 10 0x137020136020c020906]⟩,⟨2,0x18ce3d2c1a19d9c0,0x110101011102,[.raw 2 0x35ddd5f 10 0x1360134012e06013302]⟩,⟨2,0x8d3592d14c31bc8,0x1001010110021,[.raw 2 0x1f775fd 8 0x133020404012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3793.length) := [(0xb06469c08322e76,3,39),(0x1a3647408f076374,3,40),(0x2160fec72478251cc,3,46),(0x36f3d473eb8319492,3,51),(0x30f425bf3292b7d76,3,55),(0xf96579b069bb59c,10,40),(0x2a804f2573e577d4e,10,48),(0x14840027979ef1004,12,17),(0x9f68f6dfa48407b4,12,26),(0x41828c3fa8ddbda4,12,31),(0x3818a89f1a20eb2a8,12,43),(0x9686852e8eaa2760,12,46),(0x70864d5c91afe812,12,47),(0x108e5edd76fe206c,13,13),(0x11ceda56260cf9b8,13,29),(0x5d2dc733ce281b40,13,36),(0x436f1f841cc3d3a,13,48),(0x5bd9a66f8ab010a,13,50),(0x57ab084f4ec6bf4e,13,52),(0x56cf01d4a2a689c2,13,55),(0xb1759f1a21905db0,14,36),(0x2cd30a8b00d2b596,15,46),(0x2b5af435996d8988,17,45),(0x9f99d0e4dff463d8,20,52),(0x8f9ce42f437d956e,22,45),(0x45ae10055b41c5f8,22,55),(0x38d8e8d99420442e,23,45),(0x54c72cf3610f82bc,24,35),(0x95eb66825c25a32,24,40),(0x92130da09b5c7eb8,24,45),(0x3cf66f6e04f086a,24,48),(0x47dd7e961239e99a,24,50),(0x7e1c7aa6542e85f0,24,53),(0x93b5344bd0f37e26,24,55),(0x6949e0f8db98cba,25,40),(0x57da2d7a103ff68,25,48),(0x4ca279f64cd0ca4,25,55),(0x1428e0772c6d5c3e,26,55),(0x2612e695073fc94,29,29),(0x201fabd2c5c735610,29,36),(0x391960c95737914,29,38),(0x190c3a50c8d0f84,29,40),(0x3e31a184d88c4218,29,50),(0x349ff01f83bb5c4e,29,52),(0x11b709f0dffbaf3e,31,45),(0x437416b345434d30,32,32),(0x71a681d972b82168,32,36),(0x35d7ab0097437b8c,32,45),(0x98fa977ec96c9602,32,51),(0xed3e6402497df894,32,53),(0x418fd38549e3058,32,54),(0x13b952d92e5b826,33,40),(0xa1fdf0deee127290,35,51),(0x1c9cb5e07714b4c00,36,36),(0x12094d5f620f3898,36,38),(0x59591481e9f8ac,36,42),(0x128eb4a20c6774994,36,48),(0x158c3c11b6e8bc686,36,52),(0x1a87d0db55c25e39c,36,55),(0x1128952f1d99bd3d,38,45),(0xaf67ef6508c40e9,38,46),(0xabc82da4be9ed95,39,45),(0x167fd44dbcb52e7,39,52),(0xd2386e446e36516,40,46),(0x321fc2b59a63466,40,50),(0xdfc364a7be307a0,40,52),(0x3f4a75fb088e0f5f,43,43),(0x53c259279f9c899e,43,46),(0xe1c76819f811ca6e,43,54),(0x15a36919ae74e8bcb,45,45),(0x254a369ce5f032e6a,45,46),(0x807e50fe75866e8d,46,46),(0x16b3fc99d7e24ad9c,46,54),(0x6dcf6e20d145bf4e,47,51),(0x2d19adc2d11f8212,49,53),(0x1e9fd18164048f5b5,50,50),(0x434c7257beebcc75,51,55),(0x1157bff77bce33940,52,53),(0x1023ac1165fc77d0,53,53),(0x19d9c0098b1e52231,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3793 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3793

namespace W113Vega13.C00.N3794
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3794
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3794.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xcd82cc3314bd5f4c,0x110100211100,[.raw 2 0x35dfd5f 12 0x12b020a0401360134013306]⟩,⟨2,0xa459a69bf446689ae,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x14bcaa2ab6e5f3312,0x101001010021,[.raw 2 0x377ddfd 10 0x13202012f0224020a06]⟩,⟨2,0x1685d34fe2ad3788,0x1201011000011,[.raw 2 0x1f75ff5 10 0x130020c04012b020a04]⟩,⟨2,0x31cdf23baca203102,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x107b17cf7f6f3a,0x1001010110021,[.raw 2 0x1f775fd 8 0x133020404012d02]⟩,⟨2,0x21187c0f6ff6c7e86,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0201320224020a06]⟩,⟨2,0x1438d74ad7c3df49e,0x112010000111,[.raw 2 0x35f7fd5 10 0x1310130012e06013702]⟩,⟨2,0xa11c27afae2ef868,0x110101011120,[.raw 2 0x35ddd5f 8 0x12d020404013302]⟩,⟨2,0x29c080cae9024dbfe,0x110101010021,[.raw 2 0x35dddfd 10 0x1320224020a06012f02]⟩,⟨2,0x476889ca9193ff84c,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020133020404]⟩,⟨2,0x414d5c88b95d2eb0,0x1001011200011,[.raw 2 0x1f75ff5 12 0x1360134013306012b020a04]⟩,⟨2,0x10a506efbcf7cb6fa,0x1001010200111,[.raw 2 0x1f77fd5 12 0x1340133012b060136020a04]⟩,⟨2,0x1c56f009ef6e8032,0x1011010200111,[.raw 2 0x1d77fd5 22 0x23333c313c2e012a01290a1a0a161815019111013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3794.length) := [(0x76a0f9c9d07cf5d20,3,16),(0x20350791674309ebe,3,40),(0x92cf07ead88ef1f2,4,40),(0x6bdce59ae88b91428,10,31),(0x287fd212a6c7693c0,10,48),(0x13629359a3fa9cda0,12,14),(0x4afc6ff6c823870e8,12,24),(0xae4c52b453c65408,12,26),(0x1ef21f104a30924b8,12,31),(0x50456ddc5967f5258,12,33),(0x2dd58ddd31fe5458,12,38),(0x3e481b9ab8e8b38b6,12,50),(0x3bf85b381932a3b0c,13,13),(0xfb5b963afc02e48,13,46),(0x31d9a198c5dc4d868,13,48),(0xf32696c8233e42ec,13,50),(0x828f0a0b9ce2afad6,14,45),(0x86ee4debb5f8bae66,14,46),(0x470ab3b09e1c58a6e,15,46),(0x4e582d518a7876e1c,17,36),(0x3e2a8f8e818ffa45a,17,45),(0x20e1bb5bb97c682dc,20,52),(0xbc8a246fd2e133f6,21,46),(0x8acbdb50f17bc93c,22,24),(0x731c365acf0edfb8a,22,45),(0x48ec556866a3eea3c,22,46),(0x2c384589c80ac0c50,22,48),(0x2a0bb4288c9cb22ec,23,45),(0x31909f763bbfc8cf8,24,32),(0x10c79144512c8b95a4,24,35),(0x31426cd789c79532,24,39),(0xd33d2cf75314948a,24,40),(0xedfeadece20400ef6,24,45),(0x24ae4bd29e0cf36f4c,24,51),(0x67ba8f67a83a32e78,25,51),(0x5101ce536118eedb6,25,53),(0x136a28cb24daca7a4,25,54),(0x17cd601effb0398b4,26,36),(0x11f926c8550f52914,26,46),(0x5c2027333cdba7be,26,54),(0x1550a8e03662e112c,27,36),(0xf88ba4d3613e46aa4,29,36),(0x4fdd798e99274c41e,29,50),(0x93a1500d009124512,30,46),(0xb6335c503ba8a2542,31,45),(0x3943fd8e4f0847cce,31,46),(0x90e7afa3e331c3db2,31,51),(0x34f8e9fcf61d4fdf8,32,32),(0x1b93c2d4d4550c68e8,32,36),(0x68df4e3e658e4f5f6,32,43),(0x30301a71dd0e4ab64,32,46),(0x7d596df8543271f8e,32,49),(0x1e75ed8813cc1df0e4,32,53),(0x13390af8696d2c4a86,32,55),(0x9b8b395e517dd7c84,33,36),(0x449f31b6b9c33c476,33,46),(0x37352359848a567f0,33,51),(0x31feac1d66510a526,33,54),(0x2b5c941322e9b2076,36,38),(0x18f20ebd3bb7e9f4c,36,41),(0x3f50f85a03b1041d6,36,50),(0xbd52ea2df40c5798,38,45),(0x8a76282e8f0ac026,38,46),(0x91d829462c2286b5,39,45),(0xd59bb96759180a0b,39,52),(0x88f7e20d5e18a7e9,40,46),(0xd01b90727012432d,40,50),(0xcd0d9ecfb398ea61,40,52),(0x4826dea0b79507b8,42,52),(0x114be33c6a7ae28f86,48,49),(0x40e529e7f554f9c32,50,50),(0x9416deff57cf7eb2a,50,54),(0x75de38374c353956d,50,55),(0x237ad9e7ced1f8b777,51,52),(0x5a67313baf621edb7,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x812de34d63d87da34,![0,1,2,1,-2,4,-3,-1,-2,-2,-1,0,0]),(0x198cb8040f1a5dd64,![3,3,1,-1,-1,-3,-2,-1,1,1,-4,0,0])]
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
theorem conclusion : AffineWireTree.Solves t3794 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3794

namespace W113Vega13.C00.N3796
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3796
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3796.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7179f20cc0a,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020133020a020606]⟩,⟨2,0x8e1b6ba4cb8e,0x110100211100,[.raw 2 0x35dfd5f 23 0x5340531052e052b0420021d0216020f14110133020604]⟩,⟨2,0x9e48d8364330,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013302]⟩,⟨2,0x1b367aa79e7fa,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x11c9050cf4e8e,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d020a340f330a310a2e0a24021d041a08190218040d2315]⟩,⟨2,0x48f39255f310,0x101001010021,[.raw 2 0x377ddfd 10 0x1320201310224020306]⟩,⟨2,0xec6e4617c7c,0x1011011020111,[.raw 2 0x1d75fd5 8 0x135020204013402]⟩,⟨2,0x5a14891fed0,0x1011011200111,[.raw 2 0x1d75fd5 22 0x12a01290128012701261421141a461501af11013402]⟩,⟨2,0x2c910cb2d5da,0x1001010110021,[.raw 2 0x1f775fd 25 0xa340f330a310a2e0a24021d041a08190218040d2315012d02]⟩,⟨2,0x95fce034e0e0,0x110101010021,[.raw 2 0x35dddfd 10 0x1320224020a06012f02]⟩,⟨2,0x9922fa5817b6,0x1211010000111,[.raw 2 0x1d77fd5 23 0x5340a3305310a2e052d0218060e020d0f110134020604]⟩,⟨2,0x4ba7ecb165e,0x1011010200111,[.raw 2 0x1d77fd5 24 0x23333c313c2e012a01290a1a0a1618150191110134020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3796.length) := [(0x2acd69a289bee,3,46),(0x5f9d3bdb86e20,6,29),(0x2a3d470c9910,10,31),(0x1279833f2ce7c,10,48),(0x7a0bc66b0a23c,12,13),(0x1ec3c9d30c164,12,14),(0x152e1e40d7c98,12,24),(0xb7bf80a13784,12,26),(0x780585494eb0,12,33),(0x34392a4370c62,12,50),(0x2678ce3847bf8,13,46),(0x2d32a53f184ae,13,48),(0x163fa1643e0d4,14,24),(0x5d9c0686b94c,14,31),(0x264b61008bd26,14,45),(0x25037a749f44,14,46),(0x7e4b59aadfc0,14,47),(0x247403a6ca3cc,14,51),(0x3563fbcebac8,18,24),(0x102fd145b9e3c,18,36),(0x86d0012ad5f2,18,46),(0x13ca3c11492c,20,32),(0x52f0827cc3e0,21,24),(0x142badff8545c,21,32),(0xccb463211e40,22,46),(0x1bed6e7bd48e4,22,47),(0xb8756fd46708,23,36),(0x50a967c5658c,24,29),(0xa86131fcf68,24,32),(0x16264e84b7a2,24,39),(0x277af5a08f98,24,40),(0x7246e36a8cc,24,42),(0x28d2f52f76ba4,24,45),(0x3209b3ede2d10,24,52),(0x23e64707ddc40,25,36),(0x12854f09de356,25,52),(0x153a9346acd54,26,52),(0x5c8419cecdb4,28,32),(0x1cedf45f7c48,29,32),(0x76a890bd7720,29,36),(0x259ec9dd335c,29,48),(0x7246a6be90ce,29,50),(0x18491ae1c0ed8,29,53),(0xb351697f5e04,31,45),(0x11b54d4ca0c8e,31,46),(0x10ac57b503600,31,49),(0x36b79cb3953ec,32,36),(0x10401d79b900,32,40),(0x3f345f902b562,32,51),(0x58dc51384d8f0,32,52),(0x3abcd4eb9ded8,33,36),(0x234e35b5fba66,33,52),(0x63975469f13c,36,38),(0xf2b5c9e788e,36,40),(0x1fe9cbb26338,36,41),(0x10d73e167cc4,36,42),(0x2acd34a15bef,38,45),(0x99a6e97a470,39,45),(0x8dfb66cf1288,39,46),(0x71300c87ef71,40,45),(0x3b7ca5dc1baf,40,46),(0x1d45e6d2727b,40,48),(0x48a33b640f15,40,53),(0x28461623003f,42,45),(0xc19406ef23ad6,45,45),(0x3d03aa9913621,45,46),(0x891ef7be552b8,46,46),(0x123f23925e234,46,48),(0x13a5b7a1da220,46,52),(0x117d898ba26b3,48,49),(0xebc9e5405b5,48,51),(0x34ff470f67ec8,48,53),(0xba5e6d82f0b0,50,50),(0x69e8a88ab1e15,50,52),(0x1725e9fea8a55,50,53),(0xb8b626c2940e,52,52),(0xc91971ad2399,52,53),(0xb84ac0392b1e,53,53)]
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
theorem conclusion : AffineWireTree.Solves t3796 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3796

namespace W113Vega13.C00.N3799
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3799
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3799.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x44cc2b210eae125c,0x100101211100,[.raw 2 0x37ddd5f 25 0x537053505340221022002190211020e0a060f130133020a04]⟩,⟨2,0x308e563c080e669ac,0x110100211100,[.raw 2 0x35dfd5f 23 0x5340531052e052b0420021d0216020f14110133020604]⟩,⟨2,0x3986ec215a0723e08,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d020a340f330a310a2e0a24021d041a08190218040d2315]⟩,⟨2,0x261afa2f4f7edee34,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x15886ca32d0bcf86,0x100101211001,[.raw 2 0x37ddd7d 10 0x1340206020006013102]⟩,⟨2,0xfe935abef2f49150,0x110101010021,[.raw 2 0x35dddfd 10 0x1320224020a06012f02]⟩,⟨2,0x4dbb6be9c71624b6,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020c04012c02]⟩,⟨2,0xd9ac3c9c312696e8,0x120111100,[.raw 2 0x3fdf55f 8 0x13702012c020c04]⟩,⟨2,0x27cfe07e5e5279f6,0x110121100,[.raw 2 0x3fd775f 10 0x137020132020c020a06]⟩,⟨2,0x2c40449875627a88,0x201001010011,[.raw 2 0x3f7ddf5 12 0x132020135020c020a020708]⟩,⟨2,0x401dd68e1e604aac,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0201320224020a06]⟩,⟨2,0x4bc5eab1546446ac,0x110100011102,[.raw 2 0x35dfd5f 8 0x12e020133020604]⟩,⟨2,0x10e4045b2c2af2bf4,0x111001020011,[.raw 2 0x357dff5 10 0x132020a040137020c04]⟩,⟨2,0x29599916424d1a78,0x1111001020011,[.raw 2 0x157dff5 10 0x132020c020a06013702]⟩,⟨2,0x17284a4ac792126e,0x1011010200110,[.raw 2 0x1d77fd7 10 0x1310201340206020006]⟩,⟨2,0x990a4609a722f408,0x1001010110021,[.raw 2 0x1f775fd 25 0xa340f330a310a2e0a24021d041a08190218040d2315012d02]⟩,⟨2,0x26ff3a7a106fae3a,0x1011010200111,[.raw 2 0x1d77fd5 24 0x23333c313c2e012a01290a1a0a1618150191110134020604]⟩,⟨2,0x1e3360cbbe2d4f24,0x211010000111,[.raw 2 0x3d77fd5 14 0x1310130012e060134020c020606]⟩,⟨2,0x26f862cfaa56a180,0x1211010000111,[.raw 2 0x1d77fd5 29 0x5360a340f330a310530052f192e021802140c0e040d23170134020604]⟩,⟨2,0x10856bb7f982b899e,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137020c04]⟩,⟨2,0x6ff606a39fb17ee4,0x210100011101,[.raw 2 0x3ddfd5d 31 0x12e02643601af3432336430322f01280627032664234619280e0a0d029319]⟩,⟨2,0x20053f64d89b10,0x201010111001,[.raw 2 0x3f7757d 29 0x537193405321e30192e0f2c01283223061a0a180416020d3219013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3799.length) := [(0x8fbac73b73033c0c8,3,13),(0xa2f6613f5fa67e00,3,14),(0x3b545f269e26939e8,3,22),(0x5c49ac7b86e28020,6,20),(0xecbc62472947e0574,6,29),(0x1b5ef73c290eef13e,6,40),(0x4031a9231b1d66aa,6,41),(0x14401434f5ceaf26,10,40),(0x9e52a1b7e9c931530,12,13),(0x1f99012338142d824,12,26),(0xfc5f4069ecab9534,13,13),(0x29842dc45db1da314,13,46),(0x119a35548d5e51a06,13,48),(0x97a4e430387805e9a,13,52),(0xafb0fde6e059733c,14,16),(0x11c8d2523618f7210,14,22),(0x1c62100e1af9e61fc,14,31),(0x1d5366775343e4d7e,14,47),(0x4ef707bdd9f4e7214,16,46),(0x385f33b18cd9fff4,18,46),(0x1c1e06c71f71af224,18,54),(0x14dd5b2694f8ee958,20,32),(0x2f41930ae2cc08daa,20,45),(0xaf401bb8c5ea5be4,20,46),(0x8362f95704707548,21,21),(0x11cebe7f31a1b1b84,21,53),(0x11f8d361c60ab4134,22,22),(0x5de0492a81dc514,22,38),(0x2f275cbea782fb7a8,23,24),(0x5f1e0b2a190d1ce16,23,45),(0x385f33b18cd9fff4,23,54),(0xa18208f7216aa09c,24,29),(0x203a017ade38ada0,24,40),(0x67edcef055739b158,24,51),(0x18a1636d52cbace4c,24,52),(0x56b233e38b23653c8,24,53),(0x40cbd91cd8d069e70,25,25),(0x11bec343079b2f5ca,25,51),(0xe5afd036c5cf780,25,53),(0x3bb0ef53366235c4c,26,52),(0x723873873880d3f46,26,53),(0x2f6e6440287ececa,27,54),(0x13668657b91ef4790,29,33),(0x1a450b9722288c676,29,50),(0x35280017fb411598,31,45),(0x33c1a78247e22e88,31,54),(0xabefb34fb209e667c,32,36),(0x25de827d06c3f7b8,32,40),(0x81172f3049791171e,32,51),(0x9fd0987c09aa71b9a,32,52),(0x4bfa9c38ef274993a,32,53),(0x27e43e2aedfc0046a,33,45),(0x73a914b404b819a94,33,46),(0x27f64f1de682a1ab0,33,52),(0x3ab62ee7f63087158,33,53),(0x371103c7dc26aad1,38,45),(0x205ec6a3cb480411,38,54),(0xf7ea3c92fd233ebc,39,45),(0x9cc3e808c3a2d1b5,39,46),(0x18a2d072e381164a,39,54),(0x3d5b3430ab060acf,39,55),(0x271e86b9a9a57131,40,45),(0xe12e730f7b4c3883,40,46),(0x2414c49cbca97ff8,40,50),(0xe117542c7827335,40,54),(0x6208e6e4bcbc7793,40,55),(0x23405b608787461e,42,54),(0x1dd114e3d767445c,42,55),(0x151ed8b631f2e90a2,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t3799 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3799

namespace W113Vega13.C00.N3801
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3801
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3801.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x92dad7a0ba,0x110100211100,[.raw 2 0x35dfd5f 23 0x5340531052e052b0420021d0216020f14110133020604]⟩,⟨2,0x4af8f11b14,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013302]⟩,⟨2,0x10ecbd9e2ae,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b020137020704]⟩,⟨2,0xc55f330b1a,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d020a340f330a310a2e0a24021d041a08190218040d2315]⟩,⟨2,0x6dfedd0272,0x110101011002,[.raw 2 0x35ddd7f 8 0x138020133020204]⟩,⟨2,0x1990764798,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110135020a04]⟩,⟨2,0x62c7e17326,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013802]⟩,⟨2,0x60d11ee7b8,0x1201011000011,[.raw 2 0x1f75ff5 23 0x130020c0405340531052e052b0420021d0216020f1411]⟩,⟨2,0x9e26b365e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x137020704012b02]⟩,⟨2,0x646b6046c,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13302012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3801.length) := [(0xfc00e2c104a,2,51),(0x11fb49186edc,4,52),(0x4a8ec55382e,4,53),(0x69632fb3e88,6,29),(0x4662024cf04,6,49),(0xb77427d284,13,13),(0x7ecb06da70,13,24),(0x150ad0fa4ca,13,45),(0xe12a019080,13,46),(0x164332d63f4,13,47),(0xe139a0f634,13,48),(0x13670808f84,13,55),(0x1d716038a92,13,56),(0x474c9b2790,14,24),(0x3463d1c580,14,29),(0x98ca3bc3d4,14,31),(0x1e41d517a7c,14,36),(0xaf162a2ab8,14,46),(0x92d93f833a,14,51),(0x1535e259cea,14,54),(0x59105a1cfc,16,24),(0x1a6ad5d9904,16,45),(0x140479a56b8,16,46),(0x8ecc7f4b52,18,45),(0x773e4d3496,18,46),(0x5a170d2f48,19,24),(0x1db680200a4,20,45),(0xd842316c74,21,32),(0x1c3d9cfe9e8,22,46),(0x458cdac4c0,24,25),(0xb0e0b0106c,24,31),(0xa165c0540c,24,33),(0x1697fca0ac,24,39),(0x1d761f3364,24,40),(0x522e97852,24,41),(0x290bfadbe,24,54),(0x10102c751c4,24,55),(0xd8b9f7adf4,25,25),(0x2fd9d918a00,25,36),(0x6b61e1bf1e,25,49),(0x773e4d3496,25,54),(0x72b2a2485e,26,46),(0x1a31e8e2c0,29,32),(0x91d9e895a2,29,45),(0x82f98c6dc0,29,56),(0x4229a1e364,31,45),(0x316c180fd6,31,49),(0x1316c46f3a4,31,56),(0x1f035eec0d8,32,36),(0x37c83d906e,32,49),(0x335a75a15c4,32,53),(0x2a9b6fcca8,32,54),(0x284c7a0541c,32,56),(0x8d78c80414,33,46),(0xf460b26998,33,48),(0x11926671e8,33,50),(0x91b374b3a6,33,52),(0xc79aae2c36,33,53),(0xd25944ce52,33,54),(0x730284c4f0a,36,56),(0xb3cb30dbb,38,56),(0x9f28cb940,39,45),(0x1e3d1c8fcb,39,46),(0x1633824eae,40,45),(0xf65a30272,40,46),(0x2157bddb9df,54,56),(0x424024a5027,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3801 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3801

namespace W113Vega13.C00.N3802
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3802
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3802.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1bc638b10f2,0x110101011201,[.raw 2 0x35ddd7d 8 0x12e020604013802]⟩,⟨2,0x34d67989092,0x110100211100,[.raw 2 0x35dfd5f 23 0x5340531052e052b0420021d0216020f14110133020604]⟩,⟨2,0x281d9711b2,0x110101011021,[.raw 2 0x35ddd7d 12 0x1320224020a020308013802]⟩,⟨2,0x24ada761d4,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013302]⟩,⟨2,0x5e1544b358a,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d020a340f330a310a2e0a24021d041a08190218040d2315]⟩,⟨2,0x8409832f0c4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b020137020704]⟩,⟨2,0x105b61d0954,0x110100011201,[.raw 2 0x35dfd7d 8 0x12e020138020604]⟩,⟨2,0x8bdb8e97cc,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110135020a04]⟩,⟨2,0x24e5a575382,0x1001010100120,[.raw 2 0x1f777df 12 0x1380201320224020a020308]⟩,⟨2,0x9629c8642c,0x1201011000011,[.raw 2 0x1f75ff5 23 0x130020c0405340531052e052b0420021d0216020f1411]⟩,⟨2,0x31d47a101a,0x1201011000111,[.raw 2 0x1f75fd5 21 0x5350530022102190218040e0a0c0a0f0134020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3802.length) := [(0xee7a40de270,3,13),(0x1f0b632ddf60,4,52),(0xe03d25b06b0,6,21),(0x21b6e665ec58,6,29),(0x3a87d3e721c,6,36),(0x90cef65c16,6,40),(0x14a746286e8,10,14),(0x1406cbf68dcc,10,32),(0x42aa8301408,13,13),(0x1f240cbed1c,13,24),(0x66d592a884e,13,45),(0x773d206f138,13,48),(0x74638695da4,13,52),(0x946033795e0,13,55),(0x149229340ec,14,20),(0x2442667967c,14,31),(0x1dcf481bc4e0,14,36),(0x36164bb5062,14,46),(0x4c1476aa5e2,14,55),(0x2fb20cf93b0,16,24),(0x42147387194,16,46),(0x10614112090,18,24),(0x15db9b0fd20,18,46),(0xaddf9cee91a,20,45),(0x335fa900488,21,32),(0x85fa2de8078,22,46),(0xee7a40de270,22,56),(0x27e2957f4f0,23,32),(0x14f458d5b7c,24,25),(0x13423f2d048,24,30),(0x3055b56ccc4,24,31),(0xff41a92928,24,33),(0x9ca21454f0,24,39),(0x967b157960,24,40),(0x4c5014c1f8,24,41),(0x84ec7a417b2,24,52),(0x8e9a4a5898a,24,55),(0x1bf7a66ca660,25,36),(0x77119c7b44c,31,45),(0x55c14fa9ac2,31,46),(0xee7a40de270,32,36),(0x45251e162,32,40),(0xfc65e2fb064,32,51),(0x103d88e081d6,32,52),(0xcaac951b97e,32,53),(0xe918985254,32,55),(0x1d7a1af1e80,33,36),(0x95526a96c42,33,46),(0x12ccdd63d0fa,33,52),(0x2ef163a013a,33,53),(0x1d23130a4a8,33,55),(0x62ea058f46,39,45),(0x198a780107e,39,46),(0x23bbd1b27c2,40,45),(0x1669ee56603,40,46),(0x1aba62f7c885,45,45),(0x105402f674ec,45,54),(0x1443ce6a9449,46,46),(0x9fbe4380a15,46,55),(0x600d0e958fa,50,56),(0x28e872ccdb83,53,56),(0x246bd7ccdd2,55,56),(0x1f571e05d31,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3802 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3802

namespace W113Vega13.C00.N3803
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3803
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3803.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4369eee4c,0x110100211100,[.raw 2 0x35dfd5f 23 0x5340531052e052b0420021d0216020f14110133020604]⟩,⟨2,0x101cfc6ee,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013302]⟩,⟨2,0xa16ce548,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013302]⟩,⟨2,0x320f0d606,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d020a340f330a310a2e0a24021d041a08190218040d2315]⟩,⟨2,0x3bb82e114,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2f0b7b036,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020136020c04]⟩,⟨2,0x1b4b8bfe0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xaa47609e,0x1201011000011,[.raw 2 0x1f75ff5 23 0x130020c0405340531052e052b0420021d0216020f1411]⟩,⟨2,0x2f25c428,0x1201011000111,[.raw 2 0x1f75fd5 21 0x5350530022102190218040e0a0c0a0f0134020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3803.length) := [(0x1d779a990,2,22),(0x49cecb7a6a,2,51),(0x2e27401a0,2,52),(0x569e56dc,2,53),(0x5e11f8c2a2,4,52),(0x334f377378,6,29),(0x7c2dfe7104,6,36),(0x57806334e,6,49),(0x10237aa9f8,10,31),(0xfc9ee612c,10,32),(0x24d5813f4,10,54),(0x1723f8540,12,13),(0x5ec70b164,12,14),(0x4985f4438,13,13),(0x530e7c130,13,45),(0x6364c0c02,13,46),(0xb91fc2a0,13,48),(0x1828515a,13,52),(0x1422570a4,14,20),(0x54f8f6318,14,24),(0xebbcd4c8,14,36),(0x9dd83f0ae,14,45),(0x61bced6f2,14,46),(0x2f63858b2,14,48),(0x7e8feadea,14,51),(0x75de6a64,15,45),(0x99a86d14,16,24),(0x4507dc856,16,46),(0x11f256154,18,24),(0x364c0f38e,18,46),(0xea81c71c,20,24),(0x138513f2c,20,32),(0x694811c90,20,46),(0x4fac93ac,21,32),(0xebbcd4c8,21,36),(0x40dd9fd8,22,45),(0xb6a7a5c4,23,32),(0x2f25c428,24,29),(0xe3c87c90,24,31),(0x33bc23b6,24,39),(0x7785e594,24,40),(0x94683bea,24,48),(0xafdd3ebba,24,51),(0xebbcd4c8,25,36),(0x14d020802,25,53),(0x507112748,26,45),(0x75de6a64,29,46),(0x7e9648fc,32,32),(0xebbcd4c8,32,36),(0x3124c68d6,32,51),(0xcd0f2fd28,32,53),(0x67c02f2e2,33,45),(0xb03010d2,33,52),(0x8ba6c2178,33,53),(0xc454e220,38,45),(0x1995eb784,39,45),(0x19644c022,39,46),(0x17758f0,40,45),(0x4ebd6395,40,46),(0x92faeb5a,41,45),(0x29e34ac010,46,46),(0x87be260e3,46,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1713a00d0,![0,4,1,-1,0,2,-4,-2,-1,-2,-1,-1,-2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3803 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3803

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve3803 : AffineWireTree.Solves t3803 goal := N3803.conclusion
theorem solve3802 : AffineWireTree.Solves t3802 goal := N3802.conclusion
theorem solve3801 : AffineWireTree.Solves t3801 goal := N3801.conclusion
theorem solve3800 : AffineWireTree.Solves t3800 goal := AffineWireTree.combine t3800 l3800 goal solve3801 solve3802
theorem solve3799 : AffineWireTree.Solves t3799 goal := N3799.conclusion
theorem solve3798 : AffineWireTree.Solves t3798 goal := AffineWireTree.combine t3798 l3798 goal solve3799 solve3800
theorem solve3797 : AffineWireTree.Solves t3797 goal := AffineWireTree.combine t3797 l3797 goal solve3798 solve3803
theorem solve3796 : AffineWireTree.Solves t3796 goal := N3796.conclusion
theorem solve3795 : AffineWireTree.Solves t3795 goal := AffineWireTree.combine t3795 l3795 goal solve3796 solve3797
theorem solve3794 : AffineWireTree.Solves t3794 goal := N3794.conclusion
theorem solve3793 : AffineWireTree.Solves t3793 goal := N3793.conclusion
theorem solve3792 : AffineWireTree.Solves t3792 goal := AffineWireTree.combine t3792 l3792 goal solve3793 solve3794
theorem solve3791 : AffineWireTree.Solves t3791 goal := N3791.conclusion
theorem solve3790 : AffineWireTree.Solves t3790 goal := AffineWireTree.combine t3790 l3790 goal solve3791 solve3792
theorem solve3789 : AffineWireTree.Solves t3789 goal := N3789.conclusion
theorem solve3788 : AffineWireTree.Solves t3788 goal := AffineWireTree.combine t3788 l3788 goal solve3789 solve3790
theorem solve3787 : AffineWireTree.Solves t3787 goal := AffineWireTree.combine t3787 l3787 goal solve3788 solve3795
theorem solve3786 : AffineWireTree.Solves t3786 goal := N3786.conclusion
theorem solve3785 : AffineWireTree.Solves t3785 goal := N3785.conclusion
theorem solve3784 : AffineWireTree.Solves t3784 goal := N3784.conclusion
theorem solve3783 : AffineWireTree.Solves t3783 goal := N3783.conclusion
theorem solve3782 : AffineWireTree.Solves t3782 goal := N3782.conclusion
theorem solve3781 : AffineWireTree.Solves t3781 goal := N3781.conclusion
theorem solve3780 : AffineWireTree.Solves t3780 goal := N3780.conclusion
theorem solve3779 : AffineWireTree.Solves t3779 goal := AffineWireTree.combine t3779 l3779 goal solve3780 solve3781
theorem solve3778 : AffineWireTree.Solves t3778 goal := AffineWireTree.combine t3778 l3778 goal solve3779 solve3782
theorem solve3777 : AffineWireTree.Solves t3777 goal := AffineWireTree.combine t3777 l3777 goal solve3778 solve3783
theorem solve3776 : AffineWireTree.Solves t3776 goal := AffineWireTree.combine t3776 l3776 goal solve3777 solve3784
theorem solve3775 : AffineWireTree.Solves t3775 goal := AffineWireTree.combine t3775 l3775 goal solve3776 solve3785
theorem solve3774 : AffineWireTree.Solves t3774 goal := N3774.conclusion
theorem solve3773 : AffineWireTree.Solves t3773 goal := N3773.conclusion
theorem solve3772 : AffineWireTree.Solves t3772 goal := AffineWireTree.combine t3772 l3772 goal solve3773 solve3774
theorem solve3771 : AffineWireTree.Solves t3771 goal := AffineWireTree.combine t3771 l3771 goal solve3772 solve3775
theorem solve3770 : AffineWireTree.Solves t3770 goal := AffineWireTree.combine t3770 l3770 goal solve3771 solve3786
theorem solve3769 : AffineWireTree.Solves t3769 goal := AffineWireTree.combine t3769 l3769 goal solve3770 solve3787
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 2364 (by decide)
    have e1 : evalLinear l1 x = signedMass w 4412 := eval_mask w 4412 l1 (by decide +kernel)
    have v3089 : Valid t3089 x := by
      refine push_valid 38 t1 ⟨negLinear l1, true⟩ x v1 ?_
      change 0 < evalLinear (negLinear l1) x
      rw [evalLinear_neg, e1]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e3089 : evalLinear l3089 x = signedMass w 3406 := eval_mask w 3406 l3089 (by decide +kernel)
    have v3090 : Valid t3090 x := by
      refine push_valid 38 t3089 ⟨l3089, false⟩ x v3089 ?_
      change 0 ≤ evalLinear l3089 x
      rw [e3089]
      exact hpos 3406 (by decide)
    have e3090 : evalLinear l3090 x = signedMass w 3357 := eval_mask w 3357 l3090 (by decide +kernel)
    have v3091 : Valid t3091 x := by
      refine push_valid 38 t3090 ⟨l3090, false⟩ x v3090 ?_
      change 0 ≤ evalLinear l3090 x
      rw [e3090]
      exact hpos 3357 (by decide)
    have e3091 : evalLinear l3091 x = signedMass w 4782 := eval_mask w 4782 l3091 (by decide +kernel)
    have v3092 : Valid t3092 x := by
      refine push_valid 38 t3091 ⟨l3091, false⟩ x v3091 ?_
      change 0 ≤ evalLinear l3091 x
      rw [e3091]
      exact hpos 4782 (by decide)
    have e3092 : evalLinear l3092 x = signedMass w 5436 := eval_mask w 5436 l3092 (by decide +kernel)
    have v3744 : Valid t3744 x := by
      refine push_valid 38 t3092 ⟨negLinear l3092, true⟩ x v3092 ?_
      change 0 < evalLinear (negLinear l3092) x
      rw [evalLinear_neg, e3092]
      exact neg_pos.mpr (hneg 5436 (by decide))
    have e3744 : evalLinear l3744 x = signedMass w 2393 := eval_mask w 2393 l3744 (by decide +kernel)
    have v3768 : Valid t3768 x := by
      refine push_valid 38 t3744 ⟨negLinear l3744, true⟩ x v3744 ?_
      change 0 < evalLinear (negLinear l3744) x
      rw [evalLinear_neg, e3744]
      exact neg_pos.mpr (hneg 2393 (by decide))
    have e3768 : evalLinear l3768 x = signedMass w 2643 := eval_mask w 2643 l3768 (by decide +kernel)
    have v3769 : Valid t3769 x := by
      refine push_valid 38 t3768 ⟨l3768, false⟩ x v3768 ?_
      change 0 ≤ evalLinear l3768 x
      rw [e3768]
      exact hpos 2643 (by decide)
    exact solve3769 x (fun j => hw.nonneg _) (weights_mass w hw) v3769
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
