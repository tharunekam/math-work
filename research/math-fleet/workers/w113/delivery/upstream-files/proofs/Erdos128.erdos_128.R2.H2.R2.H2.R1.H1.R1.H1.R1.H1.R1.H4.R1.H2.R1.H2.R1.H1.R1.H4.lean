import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
def t4450 := AffineClosure.negative t3090 l3090
def l4450 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t4451 := AffineClosure.positive t4450 l4450
def l4451 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4452 := AffineClosure.positive t4451 l4451
def l4452 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t4800 := AffineClosure.negative t4452 l4452
def l4800 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,1,-1,1]
def t4992 := AffineClosure.negative t4800 l4800
def l4992 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t4993 := AffineClosure.positive t4992 l4992
def l4993 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t4994 := AffineClosure.positive t4993 l4993
def l4994 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4995 := AffineClosure.positive t4994 l4994
def l4995 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4996 := AffineClosure.positive t4995 l4995
def t4997 := AffineClosure.negative t4995 l4995
def l4997 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4998 := AffineClosure.positive t4997 l4997
def t4999 := AffineClosure.negative t4997 l4997
def t5000 := AffineClosure.negative t4994 l4994
def l5000 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5001 := AffineClosure.positive t5000 l5000
def t5002 := AffineClosure.negative t5000 l5000
def l5002 : Linear 13 := ![-1,-1,1,1,1,-1,1,1,1,-1,1,1,-1]
def t5003 := AffineClosure.positive t5002 l5002
def t5004 := AffineClosure.negative t5002 l5002
def t5005 := AffineClosure.negative t4993 l4993
def l5005 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5006 := AffineClosure.positive t5005 l5005
def t5007 := AffineClosure.negative t5005 l5005
def l5007 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t5008 := AffineClosure.positive t5007 l5007
def t5009 := AffineClosure.negative t5007 l5007
def l5009 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t5010 := AffineClosure.positive t5009 l5009
def l5010 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t5011 := AffineClosure.positive t5010 l5010
def t5012 := AffineClosure.negative t5010 l5010
def t5013 := AffineClosure.negative t5009 l5009
def l5013 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5014 := AffineClosure.positive t5013 l5013
def t5015 := AffineClosure.negative t5013 l5013
def t5016 := AffineClosure.negative t4992 l4992
def l5016 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t5017 := AffineClosure.positive t5016 l5016
def l5017 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t5018 := AffineClosure.positive t5017 l5017
def l5018 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,-1,1,1]
def t5019 := AffineClosure.positive t5018 l5018
def l5019 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t5020 := AffineClosure.positive t5019 l5019
def l5020 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5021 := AffineClosure.positive t5020 l5020
def t5022 := AffineClosure.negative t5020 l5020
def t5023 := AffineClosure.negative t5019 l5019
def l5023 : Linear 13 := ![-1,-1,1,-1,-1,-1,1,1,1,-1,1,1,-1]
def t5024 := AffineClosure.positive t5023 l5023
def l5024 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t5025 := AffineClosure.positive t5024 l5024
def l5025 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5026 := AffineClosure.positive t5025 l5025
def t5027 := AffineClosure.negative t5025 l5025
def l5027 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t5028 := AffineClosure.positive t5027 l5027
def t5029 := AffineClosure.negative t5027 l5027
def t5030 := AffineClosure.negative t5024 l5024
def l5030 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t5031 := AffineClosure.positive t5030 l5030
def t5032 := AffineClosure.negative t5030 l5030
def t5033 := AffineClosure.negative t5023 l5023
def l5033 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5034 := AffineClosure.positive t5033 l5033
def t5035 := AffineClosure.negative t5033 l5033
def t5036 := AffineClosure.negative t5018 l5018
def l5036 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t5037 := AffineClosure.positive t5036 l5036
def l5037 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,-1,1,1,1,1]
def t5038 := AffineClosure.positive t5037 l5037
def l5038 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t5039 := AffineClosure.positive t5038 l5038
def t5040 := AffineClosure.negative t5038 l5038
def t5041 := AffineClosure.negative t5037 l5037
def t5042 := AffineClosure.negative t5036 l5036
def l5042 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5043 := AffineClosure.positive t5042 l5042
def l5043 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t5044 := AffineClosure.positive t5043 l5043
def t5045 := AffineClosure.negative t5043 l5043
def t5046 := AffineClosure.negative t5042 l5042
def t5047 := AffineClosure.negative t5017 l5017
def l5047 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5048 := AffineClosure.positive t5047 l5047
def t5049 := AffineClosure.negative t5047 l5047
def t5050 := AffineClosure.negative t5016 l5016
def l5050 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t5051 := AffineClosure.positive t5050 l5050
def l5051 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,1]
def t5052 := AffineClosure.positive t5051 l5051
def l5052 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5053 := AffineClosure.positive t5052 l5052
def l5053 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t5054 := AffineClosure.positive t5053 l5053
def l5054 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t5055 := AffineClosure.positive t5054 l5054
def t5056 := AffineClosure.negative t5054 l5054
def t5057 := AffineClosure.negative t5053 l5053
def t5058 := AffineClosure.negative t5052 l5052
def l5058 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t5059 := AffineClosure.positive t5058 l5058
def l5059 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5060 := AffineClosure.positive t5059 l5059
def t5061 := AffineClosure.negative t5059 l5059
def t5062 := AffineClosure.negative t5058 l5058
def t5063 := AffineClosure.negative t5051 l5051
def l5063 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,1,1,-1]
def t5064 := AffineClosure.positive t5063 l5063
def l5064 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t5065 := AffineClosure.positive t5064 l5064
def t5066 := AffineClosure.negative t5064 l5064
def t5067 := AffineClosure.negative t5063 l5063
def l5067 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t5068 := AffineClosure.positive t5067 l5067
def t5069 := AffineClosure.negative t5067 l5067
def l5069 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,-1]
def t5070 := AffineClosure.positive t5069 l5069
def t5071 := AffineClosure.negative t5069 l5069
def l5071 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5072 := AffineClosure.positive t5071 l5071
def t5073 := AffineClosure.negative t5071 l5071
def t5074 := AffineClosure.negative t5050 l5050
def l5074 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5075 := AffineClosure.positive t5074 l5074
def t5076 := AffineClosure.negative t5074 l5074
def l5076 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t5077 := AffineClosure.positive t5076 l5076
def t5078 := AffineClosure.negative t5076 l5076
def l5078 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5079 := AffineClosure.positive t5078 l5078
def t5080 := AffineClosure.negative t5078 l5078
end W113Vega13.C00

namespace W113Vega13.C00.N4996
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4996
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4996.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1df86,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3ef22,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,55730,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b020135012e012c020a08]⟩,⟨2,17049,0x110101011021,[.raw 2 0x35ddd7d 12 0x1330224020a060131020c04]⟩,⟨2,0x1f01b,0x110101011201,[.raw 2 0x35ddd7d 12 0x1360135012c060131020c04]⟩,⟨2,0x2485a,0x110101010021,[.raw 2 0x35dddfd 14 0x1340224020a060131020c020306]⟩,⟨2,89575,0x101001020011,[.raw 2 0x377dff5 8 0x13402012f020704]⟩,⟨2,0x205cf,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c0401330224020a06]⟩,⟨2,47905,0x1001010101120,[.raw 2 0x1f7775f 14 0x131020c02030601340224020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4996.length) := [(24617,0,0),(47972,0,1),(47502,0,2),(47449,0,3),(47337,0,4),(47202,0,5),(48373,0,6),(48676,0,7),(47012,0,8),(47007,0,9),(47371,0,10),(47897,0,11),(47185,0,12),(24382,1,1),(46704,1,2),(47619,1,3),(48143,1,4),(46690,1,5),(47531,1,6),(47712,1,7),(48028,1,8),(48097,1,9),(47763,1,10),(47353,1,11),(47321,1,12),(24327,2,2),(47559,2,3),(47065,2,4),(48695,2,5),(48013,2,6),(47770,2,7),(47157,2,8),(47201,2,9),(47479,2,10),(47815,2,11),(47731,2,12),(24726,3,3),(47110,3,4),(48410,3,5),(46558,3,6),(48463,3,7),(48022,3,8),(47976,3,9),(47340,3,10),(46950,3,11),(0x182dc6,3,12),(0x112826,3,43),(24096,4,4),(46870,4,5),(47560,4,6),(46993,4,7),(48048,4,8),(48104,4,9),(48032,4,10),(47708,4,11),(47908,4,12),(0x48383,4,40),(24262,5,5),(47071,5,6),(47635,5,7),(47824,5,8),(47758,5,9),(47757,5,10),(47519,5,11),(48092,5,12),(24257,6,6),(47539,6,7),(47201,6,8),(47216,6,9),(47820,6,10),(48226,6,11),(47778,6,12),(24330,7,7),(47505,7,8),(47465,7,9),(47457,7,10),(47519,7,11),(47371,7,12),(48091,7,40),(23916,8,8),(47858,8,9),(47435,8,10),(47319,8,11),(47474,8,12),(23910,9,9),(47426,9,10),(47310,9,11),(47430,9,12),(23726,10,10),(47700,10,11),(47500,10,12),(24042,11,11),(47738,11,12),(23863,12,12),(0xedbc4,12,47),(73191,13,50),(0x1f348,14,22),(0x3b150,14,50),(0x4253e,15,36),(5642,15,40),(0x57f23,15,50),(0x1d11f,15,53),(0x1a287,16,53),(247,20,40),(0x47d02,20,50),(4532,21,40),(21593,21,48),(75218,21,50),(6641,22,40),(0x1aa22,22,50),(0xaee73,22,54),(28892,23,29),(40746,23,48),(0x250e8,23,52),(0x96ca1,24,35),(0x133422,24,36),(30275,24,40),(0x7ef32,24,50),(0x4e485,24,52),(0x4ae12,25,36),(0x80ebc,27,36),(13876,27,40),(4871,29,46),(12417,29,49),(843,31,40),(0x1d4dd,31,48),(28566,32,40),(0x2d244,32,50),(0x7c5c5,34,46),(0x1ba51d,34,49),(86293,34,53),(0x332dc,34,54),(0x507a9,35,43),(0x13e812,35,49),(0x1b0aa6,35,50),(0x43511b,35,53),(0x1e4e6,35,54),(0x1260e7,36,36),(38262,36,41),(78915,36,43),(0x12dbc8,36,48),(0x668e88,36,52),(0x21914e,36,53),(0x63b576,36,54),(17379,38,50),(0x1b7fc,40,47),(58854,40,49),(21589,40,54),(0x839db,44,54),(39049,46,46),(0x1d9ff,46,47),(43580,46,48),(0x5d64a,47,47),(0x29c29,47,48),(0x21c754,47,49),(0xbf966,47,50),(0x139033,47,53),(0xea2bb,48,49),(0x6781a,48,53),(0x142630,48,54),(0x125123,49,49),(0x7d649,49,50),(0x4ca18,49,53),(0xbe8e9,51,52),(0x11a484,52,52),(0x259f62,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(72216,![1,-1,0,-1,-1,1,3,-1,2,2,0,-4,-2]),(7604,![3,-4,4,-1,-3,2,3,2,-3,-3,0,2,0]),(442,![27,-36,40,-13,-29,20,26,16,-26,-26,-2,18,5]),(55,![22,-9,26,2,-32,-40,-17,-11,31,31,38,6,31]),(884,![40,22,-13,25,-13,-14,-3,37,-3,-3,-8,-8,-17]),(138,![21,14,-16,-40,18,-32,29,-9,-7,-7,6,16,-1])]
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
theorem conclusion : AffineWireTree.Solves t4996 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4996

namespace W113Vega13.C00.N4998
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4998
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4998.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x538816c9bb8abecbab8f6,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x250575b1d76756d4d7b2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xb030863c0ab021cc2b736,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x563d0eae28113aafef2e0,0x1001010100120,[.raw 2 0x1f777df 16 0x13701360130060133012f012c022408]⟩,⟨2,0x7b85717e3291aff90e20,0x1001010121100,[.raw 2 0x1f7775f 12 0x137020134012f012c022408]⟩,⟨2,0x3e4b01499436ddedd0880,0x110101010021,[.raw 2 0x35dddfd 16 0x134012f012c02240801370136012d06]⟩,⟨2,0xb43ffb461fccb5c329f4,0x101001020011,[.raw 2 0x377dff5 8 0x13402012f020704]⟩,⟨2,0x104ce1c5c77946b2f38ca,0x111001020011,[.raw 2 0x357dff5 12 0x134012f012c060137022404]⟩,⟨2,0x1c8037ef6a4e65499e23e,0x110101000120,[.raw 2 0x35ddfdf 10 0x1300201360204020306]⟩,⟨2,0x4bcd504380fa808c380c4,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020136020404]⟩,⟨2,0x5f6945eb37f8bff0e7f6,0x1001010110021,[.raw 2 0x1f775fd 8 0x136020404012d02]⟩,⟨2,0x39de5f998cbc546a57a6c,0x1001010111201,[.raw 2 0x1f7757d 10 0x1370135012c06013002]⟩,⟨2,0x2166031fdae9543b922e0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x194369623750701edca58,0x1011011200011,[.raw 2 0x1d75ff5 12 0x135012f012e022c08012b02]⟩,⟨2,0x1afa496f0d10ebbb5d506,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4998.length) := [(0x2bf85630195909965eae4,13,13),(0x12673048e5854d27b7094,13,40),(0xd72cbea4fb123b28322f2,13,51),(0x2d02b28dfd572bd5396f0,14,14),(0x373f567ec17cb7676cba8,14,22),(0x459a002d06003265ef308,14,31),(0x37bb6b58f1548289a48a,14,40),(0x9273212c96a7dd04c080,14,50),(0xca4a099fb17a8c6ad044a,14,54),(0x173beec979835db684028,15,15),(0x20c95959d49ed03046954,15,35),(0x35c552dec4fd182edeaa,15,47),(0xc54deaa04196e75799ec,16,55),(0x577c5c59e6dfe15183b2,18,49),(0x6eb4b0594f128b250354,19,53),(0x9bc22aa866368c0bbfa0,21,40),(0x37b5945a40b832674e2dc,21,48),(0x1840f16a783158c33beb4,21,50),(0xc73af49c12d0aac561bac,21,54),(0x5f52ddc0ad82614eaadb8,22,31),(0x1700c4897f078761af35a,22,50),(0xb86e21a61cb0b775270cc,22,55),(0x4b38869342b1e2a087784,23,29),(0x92f1a8ead5c173d675c0,23,40),(0x4348bee50e111cad52968,23,48),(0x7e68e0dc692a0afa5a3ec,23,49),(0x18e26082eca5fba7f4d6e,24,40),(0x382bca1d1f5b64289c192,24,53),(0xe3a6c47d3448e789e918c,24,54),(0x2e97c86d0f1d1aa7d359c,25,43),(0x149160b1a3308a97c84a12,25,47),(0xe7e4e2ff7e13c54d9a188,25,52),(0x212d4c8a6cb17160310f0,25,53),(0x43921a3920b1a416e8034,25,54),(0x14da3e8d131055792466,26,43),(0x7427c209bef7fa7f97ea8,26,47),(0x4d404acded9e5f87863f8,26,50),(0x43dfefc435de53ce7f248,26,53),(0x5199f85341fc8f20e0bb2,26,54),(0x90ab93992196b897b73ec,27,36),(0x687c2464fd9cb859ff8,27,40),(0x1d1425aa54794cf9a6026,27,50),(0x3418a51bb7f3272c67456,28,49),(0xfdb04513f5a5497525a74,29,36),(0x1de917b967627a493abd2,29,46),(0x26596aea4957a3938c698,30,47),(0x6b2649244a0eb1c4ab3ba,30,50),(0x401046e47a8d111f6000,31,31),(0x2867a0e2c76c93039758,31,40),(0xbf6d64a295a97507de54,32,32),(0x1cbe14619651df2607bae,32,40),(0xecc92c2d8f8649f66cb36,32,47),(0x2462ca3b394a965d59195c,32,49),(0xb0d753f00f64349b80d8,32,50),(0x69269770a445832ee760c,32,53),(0x14bfbc57024263c7a7a362,32,54),(0x13d7ae121698f4d264c12,33,40),(0x18f846ff7b7cf36edbef00,33,47),(0x143ed3d013b57232bfb206,33,50),(0x2821414c89eac28ba65d8,35,43),(0x1dd8970247209bf70d126,38,47),(0x33d146936525a49d8332d,38,50),(0x7560cb69a802786a957c,38,53),(0x86ed42396670259147c2,39,48),(0xf5a81da34b5d88f8d8bb,40,55),(0x4aff568f5bda29514dbd,41,47),(0x50be019cbc102f9c0ce,41,53),(0x1293af69270bd953834a,42,48),(0x886bc3d9bfb1df83da28,42,49),(0x75722e9bf7232a693f5b,42,53),(0x11f0f85f121c132709d658,43,43),(0x17a919f0094142fa09d99d,43,53),(0xcaa9b501258c6c4df4371,46,49),(0x6024a66b7f7ccf8dda198,49,49),(0x92df663c7bba776d74817,51,51),(0x263dfb946971f5da19fe7,52,54),(0x527afe41778270a9521f72,54,55)]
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
theorem conclusion : AffineWireTree.Solves t4998 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4998

namespace W113Vega13.C00.N4999
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4999
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4999.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x191297c0cbd26,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xd17c1561b88c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x19da34161eb2,0x110101010021,[.raw 2 0x35dddfd 12 0x1370204040131020c020306]⟩,⟨2,0x1643c310e10,0x1001010100120,[.raw 2 0x1f777df 14 0x131020c040133012f012c022408]⟩,⟨2,0x13fece87c536,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x5da7957cd694,0x110101011021,[.raw 2 0x35ddd7d 14 0x133012f012c0224080131020c04]⟩,⟨2,0xe361c27726b4,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020136020404]⟩,⟨2,0xcc12156e22a8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4999.length) := [(0x7bc0993b2cd10,3,13),(0x491a8993a8a40,3,15),(0x5b974d6c6ea44,3,32),(0x5833bb1a8b04,3,33),(0x2864f1628ff62,3,50),(0x34f7e79540c0,6,40),(0xa913e6c03ecd8,6,55),(0xd49ef9443f00,13,13),(0x1ae6223a1808,13,24),(0x12c1aa0dc6a8,13,40),(0x64398d2fe60,13,51),(0x1d469865167e,13,54),(0xcc7901d4b5f6,13,55),(0xc381ee88e65c,14,14),(0x10ee4a9f9c0ac,14,24),(0x308f5fcd35ec,14,31),(0xc263dbca20b8,14,46),(0x114d78d52c4,14,49),(0xac7cb4d7345c,14,50),(0x7d7f6cab1404,14,53),(0x18d4d5481d0c8,14,54),(0x61508e30c574,14,55),(0x119d0b4a1f7a8,15,47),(0x548c4ecd4040,15,49),(0x3405dbc24d76,16,49),(0x504d0bdce85a,18,47),(0x7132f714fa5a,18,49),(0x77f601ba7a88,22,24),(0x11e9cbb30ff08,22,31),(0x168d14b00cf22,23,47),(0x17797982f71a,24,39),(0x47f95e1e6156,24,40),(0x12d4403533304,24,46),(0x24b59eb61b7f4,24,50),(0x1928ab43f2cbc,24,55),(0x1e386f91c6c8,25,40),(0x3aee0e803fea0,25,47),(0x34dfa58bf060a,25,49),(0x30cc41b862420,25,52),(0x1133bd9b7c1a8,25,55),(0x117b5c66beac4,26,47),(0x68baeac4968c,26,49),(0x3addb7fb6312,30,47),(0x1faf82ff360,31,39),(0x11f2d14b656a,31,40),(0x5bc3a3337512,31,49),(0x3091fad32478,31,50),(0xa2507f0d8f64,31,54),(0xa2507f0d8f64,31,55),(0x96b4cc1f2f6c,32,35),(0x288c25907584,32,40),(0x136f23cf734f4,32,43),(0x24355aedac868,32,47),(0x4b315d481841c,32,49),(0x811662ef882e,32,50),(0x76ff2bf62330,32,54),(0x6b8eb1630d926,32,55),(0x270ac6569f12,33,40),(0x203045265579c,33,43),(0x19f7378c395ec,33,47),(0x2d19a5054ccc0,33,50),(0xa73578b3e5b6,33,54),(0x33e37e6d5c794,33,55),(0x178660a0208fc,35,35),(0x3fc5a6b26ad48,35,43),(0x36f24536ce050,35,49),(0x80119ff6cd06e,35,53),(0x4a248a8967ab6,36,52),(0x12f1d32194db,38,53),(0x2f822b615986,40,52),(0x3d1b016660d,43,47),(0x3095d986a0462,43,53),(0x256f7c71156e4,46,52),(0x1975ad5e8990,47,50),(0x16b1c592e08dd,47,51),(0x98f0c44eb03a,49,50),(0xe50e0893fd72,51,51),(0x16c164bb73fe9,51,52),(0x1c06394d80ce8,53,54)]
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
theorem conclusion : AffineWireTree.Solves t4999 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4999

namespace W113Vega13.C00.N5001
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5001.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1b18e,0x110101011021,[.raw 2 0x35ddd7d 12 0x1330224020a060131020c04]⟩,⟨2,0x28daa,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x259e7,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,78371,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x1895b,0x101001020011,[.raw 2 0x377dff5 8 0x13402012f020704]⟩,⟨2,0x33677,0x1001010101120,[.raw 2 0x1f7775f 14 0x131020c02030601340224020a06]⟩,⟨2,78346,0x110101011200,[.raw 2 0x35ddd7f 10 0x136020131020c020006]⟩,⟨2,99619,0x110101011201,[.raw 2 0x35ddd7d 10 0x1360200040131020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5001.length) := [(11174,0,0),(21838,0,1),(21997,0,2),(21854,0,3),(21546,0,4),(21487,0,5),(21964,0,6),(21923,0,7),(21591,0,8),(21564,0,9),(22333,0,10),(22030,0,11),(0x140a55,0,12),(0x2efe1,0,14),(0x34e9a,0,31),(0x37bd19,0,35),(0x239c18,0,36),(0x2bcda,0,46),(0x40acc,0,47),(0x143750,0,53),(0xf1edd,0,54),(11611,1,1),(20249,1,2),(22463,1,3),(22931,1,4),(21291,1,5),(21726,1,6),(21585,1,7),(21611,1,8),(21782,1,9),(21387,1,10),(20830,1,11),(21511,1,12),(11916,2,2),(21086,2,3),(20311,2,4),(22038,2,5),(22012,2,6),(22254,2,7),(21780,2,8),(21934,2,9),(22912,2,10),(22672,2,11),(22567,2,12),(0xd238d,2,36),(11869,3,3),(21765,3,4),(22432,3,5),(20810,3,6),(21466,3,7),(21807,3,8),(21741,3,9),(21346,3,10),(21020,3,11),(22101,3,12),(36213,3,40),(0x152ae2,3,43),(11618,4,4),(21193,4,5),(22144,4,6),(21581,4,7),(21733,4,8),(21647,4,9),(21284,4,10),(21044,4,11),(20800,4,12),(0x4fd16,4,36),(0x36773,4,40),(0xd649d,4,50),(11794,5,5),(20426,5,6),(21672,5,7),(21873,5,8),(21825,5,9),(20200,5,10),(22134,5,11),(21829,5,12),(11534,6,6),(21768,6,7),(21706,6,8),(21643,6,9),(22897,6,10),(22030,6,11),(22178,6,12),(10975,7,7),(21723,7,8),(21707,7,9),(21884,7,10),(22202,7,11),(21683,7,12),(11015,8,8),(21956,8,9),(21704,8,10),(21814,8,11),(21951,8,12),(10964,9,9),(21667,9,10),(21753,9,11),(21927,9,12),(11886,10,10),(22265,10,11),(23056,10,12),(98488,10,40),(11249,11,11),(21212,11,12),(10998,12,12),(0x2de25,12,24),(0x11a5c1,12,36),(0x19182f,12,47),(0x35506,12,52),(16762,13,40),(0x2cac1,13,50),(0xbf0d6,14,36),(0x6d36f,15,50),(34010,17,50),(36691,18,54),(0x2e1d9,20,50),(45285,22,22),(85239,22,24),(0x43462,22,43),(44785,22,50),(0x154924,23,36),(5334,23,40),(0x1d9f4,23,47),(93171,23,52),(0xf840e,24,34),(0x13ad06,24,35),(0x57d01,24,36),(39769,24,40),(0x1db6b,24,46),(0x25ebd,24,47),(72618,24,48),(0x447d6,24,52),(61390,25,47),(15500,26,40),(0x63d21,26,50),(1632,28,40),(0xb0d55,29,36),(73779,29,54),(18757,31,48),(77023,31,49),(1332,32,40),(36728,33,36),(0xc6ce8,35,43),(0x1f2720,35,47),(0x34eb2e,36,43),(0x2b9029,36,52),(0x3be132,36,54),(44440,38,50),(30827,40,49),(14377,40,51),(94120,40,54),(0x3cc55,43,47),(14171,43,49),(0xbb329,47,50),(25778,49,49),(0xb0fe4,49,50),(0x2b062,49,54),(0x615e9,50,53),(0xaa007,50,54),(0x1bc826,52,52),(0xe17d6,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(318,![0,21,-13,25,13,-33,-40,30,-5,-5,4,31,11]),(26927,![0,1,0,-1,-2,-2,-1,1,4,4,3,-2,-3]),(263,![0,9,-26,2,6,31,-23,3,2,2,-39,-1,-40]),(167,![1,-16,25,35,-40,32,-32,0,8,8,1,0,19]),(8,![2,-38,40,-36,-20,5,5,14,1,1,8,34,-4]),(1045,![2,-4,1,9,-20,40,0,-22,-13,-13,-11,1,18]),(334,![7,2,8,7,15,-22,-5,-2,-9,-9,-7,20,40]),(19105,![2,2,-1,4,3,-2,-2,0,-2,-2,-2,1,1]),(689,![20,17,-9,40,34,-16,-21,4,-21,-21,-16,12,14]),(684,![25,-27,34,10,-35,40,-5,4,-25,-25,-5,28,11]),(1307,![30,7,6,-6,-9,-33,19,7,-6,-6,40,10,0])]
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
theorem conclusion : AffineWireTree.Solves t5001 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5001

namespace W113Vega13.C00.N5003
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5003.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1ce47,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x32f61,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,64885,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b020136012f012c020608]⟩,⟨2,93215,0x110101000120,[.raw 2 0x35ddfdf 10 0x1300201360204020306]⟩,⟨2,65863,0x1001010111021,[.raw 2 0x1f7757d 10 0x1360204020306013002]⟩,⟨2,11928,0x110101011021,[.raw 2 0x35ddd7d 14 0x133012f012c0224080131020c04]⟩,⟨2,0x1e790,0x1001010100120,[.raw 2 0x1f777df 14 0x131020c040133012f012c022408]⟩,⟨2,73396,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020136020404]⟩,⟨2,62358,0x110101010021,[.raw 2 0x35dddfd 16 0x134012f012c0224080131020c020306]⟩,⟨2,45278,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013602]⟩,⟨2,20793,0x1001010110021,[.raw 2 0x1f775fd 8 0x136020404012d02]⟩,⟨2,0x1af33,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5003.length) := [(10820,0,0),(20128,0,1),(20866,0,2),(20976,0,3),(20251,0,4),(20989,0,5),(20113,0,6),(21286,0,7),(20966,0,8),(20260,0,9),(20663,0,10),(20671,0,11),(0x4922f2,0,12),(0x3482e,0,29),(0x860b3,0,36),(2937,0,40),(0xfd793,0,43),(0x3c81a,0,47),(0x1051b9,0,50),(0x7024d,0,53),(0xb23e8,0,54),(10640,1,1),(21457,1,2),(21043,1,3),(19821,1,4),(20482,1,5),(20281,1,6),(20353,1,7),(19617,1,8),(21307,1,9),(20717,1,10),(20333,1,11),(21399,1,12),(10405,2,2),(21542,2,3),(20463,2,4),(20408,2,5),(19971,2,6),(20737,2,7),(20046,2,8),(21008,2,9),(20802,2,10),(19778,2,11),(20536,2,12),(67748,2,40),(0x1f5812,3,3),(19655,3,4),(21000,3,5),(20096,3,6),(20672,3,7),(19630,3,8),(20870,3,9),(20499,3,10),(20319,3,11),(20899,3,12),(0x557b9,3,13),(0x6101f,3,26),(0xad3d0,3,55),(10426,4,4),(20386,4,5),(20860,4,6),(20471,4,7),(21357,4,8),(20437,4,9),(20702,4,10),(21272,4,11),(20424,4,12),(10609,5,5),(21038,5,6),(21075,5,7),(20257,5,8),(19305,5,9),(19773,5,10),(20529,5,11),(20718,5,12),(10663,6,6),(20137,6,7),(20408,6,8),(20130,6,9),(19996,6,10),(20866,6,11),(20925,6,12),(10288,7,7),(20664,7,8),(20688,7,9),(20546,7,10),(20632,7,11),(19895,7,12),(11060,8,8),(20694,8,9),(21112,8,10),(21124,8,11),(19385,8,12),(10899,9,9),(21678,9,10),(20178,9,11),(20873,9,12),(10787,10,10),(20520,10,11),(20138,10,12),(10314,11,11),(20182,11,12),(10739,12,12),(0x893f1,12,24),(0x23da7,14,47),(0x66acc,14,50),(0x83b90,14,54),(16148,15,47),(0x82876,18,47),(0x23e3f,22,55),(9579,23,29),(10763,23,40),(29309,23,47),(0x4252a,23,53),(0x646d2,23,54),(0x132360,24,35),(0x911bd,24,36),(22516,24,40),(0x2a3a5,24,43),(54957,24,45),(0x4cc98,24,47),(0x26973,24,48),(0x8ed5f,24,50),(0x354e0,24,52),(24804,24,53),(0xfd49f,24,54),(0x5dbd1,25,47),(80092,28,50),(0x2c947,29,50),(0x8ce13,29,55),(3453,31,31),(0x24994,32,36),(0x2e643,32,43),(2083,32,49),(0x3904a,32,50),(0x597e6,32,54),(0x10f586,35,43),(0x22451e,35,47),(0x1c25c9,35,54),(0x1afa6d,36,47),(0x5e93c,36,51),(0x152559,36,52),(59990,40,47),(7925,40,49),(11962,40,50),(0x1e199,40,52),(92639,40,55),(11621,42,47),(0xc90ab,43,47),(0x2600d,43,49),(0xcd635,43,50),(86096,43,55),(0x20187,47,54),(0xabffd,48,50),(97074,49,55),(0x5e182,50,55),(0x1572ab,52,52),(0x1b9122,52,54),(41580,53,55),(0x4ce8b,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(15948,![0,2,-1,1,4,-3,-4,4,-2,-4,-1,3,2]),(11870,![0,0,1,0,0,-4,-2,1,3,3,4,0,-1]),(519,![3,4,9,-1,4,-40,-20,13,28,31,40,-3,-12]),(296,![4,-33,-29,-33,29,3,12,0,40,-21,-4,19,-27]),(658,![40,-15,22,17,-20,21,-21,25,6,-14,-2,4,-24]),(0x1a94a,![0,1,0,3,2,-1,-1,0,-4,-1,-1,2,4]),(204,![6,-18,20,-13,-20,40,-4,-21,-18,2,-21,19,-5]),(1305,![4,-9,40,1,-31,-18,-9,28,11,0,17,15,10])]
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
theorem conclusion : AffineWireTree.Solves t5003 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5003

namespace W113Vega13.C00.N5004
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5004.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2d329530613c4,0x1002100111100,[.raw 2 0x1fdf55f 19 0x537053405320a2f021c0618020e0f0f012c02]⟩,⟨2,0x14bf6563dc340,0x200100111100,[.raw 2 0x3fdf55f 22 0x12b024b371935032802271e1f1e0e320d320c01e111]⟩,⟨2,0x4afd76dd0f98,0x110100211100,[.raw 2 0x35dfd5f 37 0x12f012c012b0602ac37193102932e042a0128322401fa230a206e1f6e196e17460e06b919]⟩,⟨2,0x28f6d5a084034,0x1001010110021,[.raw 2 0x1f775fd 8 0x136020404012d02]⟩,⟨2,0x1c9e2d3e6f654,0x112011000011,[.raw 2 0x35f5ff5 19 0x12c020537053405320a2f021c0618020e0f0f]⟩,⟨2,0x3caa946d301c,0x1001010200111,[.raw 2 0x1f77fd5 44 0x53705360531052b0a24021a02180215040e0a00141505370536143514330531142f012832240a230c202815]⟩,⟨2,0x1569b867b89fc,0x1211011000011,[.raw 2 0x1d75ff5 22 0x4b371935032802271e1f1e0e320d320c01e111012b02]⟩,⟨2,0x2ebd31da8d9bc,0x110101011120,[.raw 2 0x35ddd5f 27 0xf350f320f2f0a210420021d021a021904180210040d2317013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5004.length) := [(0x381c6fdca320,0,14),(0x309a201c08e88,0,26),(0xe391abbb0ea9c,2,55),(0x5bc7bcc168b90,3,14),(0x26d8c71153700,3,15),(0x3e3b53c88698,4,40),(0x14e386df63688,7,40),(0x36a87aca012c4,7,49),(0x2d0bcdb1658f8,12,14),(0x15e7c4fc93668,13,13),(0x4103501cdfe0,13,40),(0x2205beaef5dcc,13,53),(0x108b61f5ec510,14,14),(0x75dcf15c83e8,14,23),(0x299e329a14f20,14,31),(0x3f6dc7a57d324,14,50),(0xbc2e7085c11c0,14,55),(0x1c86a9df5ca70,15,26),(0x16ec033113920,15,35),(0x7e9a6e1bd54ba,15,47),(0x7e6ee3b86782,17,47),(0x57748320dd6c,18,47),(0x96edba134e5a,19,47),(0x3f690a90eb218,23,24),(0xff4cf4d64440e,23,47),(0x497251ec48c70,23,52),(0x116d8dd78d0a8,24,24),(0x763dfc88d238,24,27),(0x866610573520,24,28),(0x6535d36bf550,24,29),(0x221c5809d9238,24,31),(0x1613f186c01f0,24,32),(0x1e43386daf830,24,33),(0x1be8e4a5fa90,24,42),(0x9b397ce9e7ac8,24,50),(0x741dc9ac14bb0,24,55),(0x95faedba1f30,25,25),(0x62cb0140c570,25,29),(0x4f08acbe3b4d0,25,36),(0x53eedc49fc1c,25,40),(0x4609626f18d28,25,49),(0x4e85215388f34,25,52),(0x3d1bd5c481194,25,53),(0x918993b157f0c,25,55),(0x2de3de60b45c8,26,36),(0x10ba6fe845574,26,43),(0x16ff44aecf8f0,29,31),(0xc60ff3dfc210,29,32),(0x47c6f8ecf718,29,33),(0x216aa138b4750,31,31),(0x7b869ace55e4,31,40),(0x44f0d5cca5258,31,47),(0x1d0a44d5e07e0,31,53),(0x4d5f931afb20c,31,55),(0x1d27264d210,32,32),(0xc014c9fe6c758,32,36),(0x8bfe05e58534,32,40),(0x39d5aa9d6214,32,43),(0x81a7055af1abc,32,48),(0x33b60fc31ad08,32,49),(0xd12c40a8f30c,32,53),(0x945a6cf1271a8,32,55),(0x876ae8c15f9f0,33,36),(0x22f326a0eb852,33,47),(0x86d240f5e3d20,33,50),(0xb45b9fac8000,33,51),(0x4d8bc089d700,33,53),(0xb6b9824f557c0,35,43),(0x20d98d0d85e410,36,52),(0x14d564a8997fe,40,52),(0x3a2c4f4d76ec8,43,51),(0x8369f7224ef5,47,50),(0x1bcd200ab32717,47,51),(0x3cc0a8230b22a,50,51),(0x395cd5f8e173a,51,51),(0x13d33c7b5c0456,51,52),(0x108bb8232a9be,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5004 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5004

namespace W113Vega13.C00.N5006
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5006.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2ecf4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x19bed,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,89924,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02012f012e012c020008]⟩,⟨2,0x18a85,0x1010110201100,[.raw 2 0x1dd7f5f 29 0x134020f330a310a300a2c192b3c230a1d0a1904130412020e14003c19]⟩,⟨2,53978,0x110101011021,[.raw 2 0x35ddd7d 14 0x133012f012c0224080131020c04]⟩,⟨2,0x19048,0x110101011201,[.raw 2 0x35ddd7d 10 0x1350200040131020c04]⟩,⟨2,0x3be6b,0x1001010100120,[.raw 2 0x1f777df 14 0x131020c040133012f012c022408]⟩,⟨2,88436,0x110101011200,[.raw 2 0x35ddd7f 10 0x135020131020c020006]⟩,⟨2,10966,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,10686,0x101001012011,[.raw 2 0x377ddf5 6 0x13302013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5006.length) := [(1733,0,0),(1021,0,1),(1244,0,2),(0x94e29,0,3),(3356,0,4),(3681,0,5),(1199,0,6),(3609,0,7),(1328,0,8),(3473,0,9),(3763,0,10),(1220,0,11),(3741,0,12),(5179,0,13),(0xd7313,0,15),(0x171cb6,0,35),(0x33ae74,0,36),(80884,0,40),(0xf82b4,0,44),(0x34f87,0,51),(1674,1,1),(4077,1,2),(2874,1,3),(986,1,4),(1338,1,5),(3602,1,6),(1595,1,7),(3538,1,8),(1343,1,9),(1055,1,10),(3602,1,11),(541,1,12),(1594,2,2),(4075,2,3),(1829,2,4),(1054,2,5),(3473,2,6),(590,2,7),(3362,2,8),(1144,2,9),(1112,2,10),(3307,2,11),(1833,2,12),(998,3,3),(870,3,4),(1477,3,5),(3482,3,6),(2473,3,7),(3352,3,8),(1748,3,9),(1275,3,10),(3704,3,11),(200,3,12),(0x363d0,3,29),(1377,4,4),(3337,4,5),(1574,4,6),(4095,4,7),(1539,4,8),(3393,4,9),(3545,4,10),(1810,4,11),(2778,4,12),(1386,5,5),(1674,5,6),(3848,5,7),(1338,5,8),(3482,5,9),(4189,5,10),(1514,5,11),(3813,5,12),(1145,6,6),(1633,6,7),(3415,6,8),(1522,6,9),(921,6,10),(3572,6,11),(1143,6,12),(1013,7,7),(1227,7,8),(3083,7,9),(3354,7,10),(715,7,11),(4747,7,12),(1741,8,8),(1569,8,9),(1236,8,10),(3186,8,11),(1235,8,12),(1652,9,9),(3529,9,10),(1297,9,11),(3533,9,12),(0x304bc,9,52),(1720,10,10),(1109,10,11),(3446,10,12),(1459,11,11),(2115,11,12),(1230,12,12),(93213,12,24),(0x6ad19,12,43),(0x2a33ae,12,51),(43406,13,24),(34175,13,40),(91587,13,47),(0xb5f64,13,50),(1174,14,40),(0x3cfbd,14,50),(0x3d185,14,52),(66878,15,50),(0xf71eb,18,36),(13978,18,43),(0x3dd59,18,52),(1356,22,40),(0x62d7a,22,50),(57195,22,52),(23728,23,36),(0x1f55ee,24,34),(0xdbe9d,24,35),(0x69151,24,36),(48708,24,40),(0x5878c,24,46),(0x493ef,24,47),(0x44a2f,24,48),(0x83237,24,50),(0x72e11,24,51),(0x79321,25,36),(3316,25,40),(0x43172,29,36),(11465,29,40),(0x2b575,29,44),(17260,29,49),(0x5977e,29,50),(0x58086,29,51),(0x26d3b,29,53),(0x25e04,33,50),(0xc1a7a,34,52),(0x1d43fd,35,43),(0x7b8f9,36,47),(0x1283fb,36,49),(0x7e47b,36,51),(0x5a854b,36,53),(45384,40,47),(89507,40,49),(56593,40,51),(0x1fe88,40,53),(0x421ab,43,46),(0x18bf56,43,50),(27776,44,53),(0x1a7a9,46,53),(0x4734e,47,50),(0x620ab,48,49),(0x108302,48,52),(0x230d3,49,49),(0x104167,49,50),(0x29105,49,52),(0xcf226,50,53),(0x2702e,51,51),(0xbc9a5,51,53),(0xc11f9,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(808,![2,-21,11,-23,-6,28,40,-22,-5,-4,-13,-22,-4]),(20951,![0,1,0,0,-1,0,-1,0,2,3,1,-3,-4]),(923,![1,-6,5,2,6,1,7,4,-24,-26,-15,26,40]),(73800,![3,-1,4,1,-3,1,-1,-1,-2,1,1,2,-1]),(671,![4,-4,2,-16,-11,-40,39,23,-2,5,34,1,7]),(487,![40,1,-27,-23,13,3,2,7,-7,0,-10,18,-20]),(0x22e6d,![0,1,0,3,2,-4,-1,3,0,0,2,0,-1]),(79,![1,17,-22,35,22,-4,8,-38,-3,-8,1,-18,40]),(716,![34,12,-34,-23,27,-21,25,-2,2,20,-40,13,-17]),(107,![38,-38,-37,-31,30,35,-31,35,-33,31,40,-31,36])]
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
theorem conclusion : AffineWireTree.Solves t5006 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5006

namespace W113Vega13.C00.N5008
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5008
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5008.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x29a7ee08bafdeff332,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1c616c9278ebe1df30,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136020c04012c02]⟩,⟨2,0x8a75c86c800e56b8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1b81b1d7837cd7873e,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c0401330224020a06]⟩,⟨2,0x3d8aee1e35f271dfc,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020135020a020606]⟩,⟨2,0x4bd32248132cfdab6,0x110101011021,[.raw 2 0x35ddd7d 12 0x1330224020a060131020c04]⟩,⟨2,0x1ce28453ff9150d68e,0x110201000110,[.raw 2 0x35fdfd7 29 0x13002053619350f341433052f012814240221041d0e18020d28002d19]⟩,⟨2,0x17e48479a37a01cbc,0x1001010111021,[.raw 2 0x1f7757d 21 0xa360f350f330a2f021702160210040d1411013002]⟩,⟨2,0x7e4c66963449bb7ac,0x1001210111001,[.raw 2 0x1f7757d 29 0x53619350f341433052f012814240221041d0e18020d28002d19013002]⟩,⟨2,0x769c0ce26a8597ce2,0x1001010110021,[.raw 2 0x1f775fd 21 0x5360f35052f052b021d021a0219040d1411012d02]⟩,⟨2,0xb1958db285123164,0x1011011200011,[.raw 2 0x1d75ff5 10 0x135020a020606012b02]⟩,⟨2,0x68281a43bb8444f42,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x9efe2fe47de43bfb0,0x111021000011,[.raw 2 0x357dff5 8 0x12c020136020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5008.length) := [(0x23a7738366d7972048,0,18),(0x474ff17275595ba940,0,24),(0x431f98f6baa3fb734,0,27),(0x13cf4749e4ecbaf2d0,13,13),(0x3e25e24b5b5d4de0,13,40),(0x20c869bd2b60e290b4,13,50),(0x6123d5c2aa3f730418,13,51),(0x1147ebefd6c0cce69e,13,52),(0xc1e62c954e2df88dc,14,14),(0x1753c894c73a93eae4,14,22),(0x10e8cd52bd94b3fc98,14,31),(0x6e38d1cb9a1cc74ea,14,40),(0x1e21ac176eda9980e4,14,44),(0x184f697daa849f9fe8,14,50),(0x2a55babe578aa2a906,14,52),(0x9d6b635b86b03bb0d8,14,53),(0x2b15e683b0fbba660,15,47),(0xff898ea165474ad42,16,47),(0xff5aa6832e3e8a20a,16,51),(0x15a8baa2738884f9e2,20,51),(0x8699a265ec36f66e4,20,54),(0x43b48ef352ce770560,21,43),(0xcec271e8a1aa48afc,21,49),(0x1a6354f8fd53b4b3c6,21,53),(0xf83dd6838d44226c,22,22),(0x210f95527e81fe33c4,22,52),(0x17ba6f63bbd029295e,22,54),(0xdbb7b23af3499645c,23,28),(0x97a644902659fb56c,23,29),(0x16eaabd24c322a02a8,23,51),(0x2926e8c512a219a2dc,24,36),(0x3868eb6894432cd72,24,40),(0x436fe1a8c9bb56d34,24,43),(0xa7d43dede2a74e5e4e,24,53),(0x11a0927c56d02c7d32,24,54),(0x1f22c62efd6616934,25,40),(0x45c99437a1641dd7fc,25,47),(0xd7a04ec7ea2f9a724,25,51),(0x1aa2b70127b6593212,25,53),(0x195f21697d54c6c5f8,26,43),(0x39c2a48e3f94994140,26,47),(0x16f6d97490d1c9983a,26,50),(0x49770b1e68df2191c,26,52),(0x1433788aad0d58733e,26,53),(0x587c88354bddb0660,29,32),(0x8003a134c6781720,29,40),(0x1e67d65b6056d6f240,29,54),(0x196e4f22b4754abd2,31,52),(0x2b44cea1e8047b198,31,54),(0x28bca9e69ed11d516,32,40),(0xeba34dbaa50fd4dfe,32,47),(0xa5e1d4cd0bc1771ae,32,48),(0x5039134b2a6142f806,32,49),(0x7982f4a27805c34324,32,53),(0x461dbf6897af3da694,33,47),(0x7f61672411523ec63a,33,50),(0x40be9f3a84cf9b6982,33,52),(0x3d21b6ac7f26e144,38,40),(0xf28a1fe42d93ba9f9,38,47),(0xd27bd8034cd20829d,38,50),(0x3aeb96455e5dd3bcc,38,52),(0xd950fced81ca1e8,39,50),(0xc0d67f7f7b64d969,39,51),(0x15f13242376ee799,40,40),(0x382d8ad54623d1347,40,47),(0x645006d6c2dd83626,40,51),(0xd6b42baadcbef104d,40,54),(0x78c67dc71aeb1ebf1,41,47),(0x30a4b54881033cf3,42,43),(0x1600800111f31fcb0,42,49),(0xbf73179e4f065d05c8,43,43),(0xa83451fa99a8347e0,43,54),(0x2290a534d1a298e7d8,46,46),(0x6a03eb909857b9b74b,46,49),(0x7982dfb28df8c67cc,46,51),(0xc9b0502518467900b,48,48),(0x7941143573ec87eadd,49,50),(0x692dc542379fd80930,52,54),(0x8871b7638899e1b0f9,53,54)]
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
theorem conclusion : AffineWireTree.Solves t5008 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5008

namespace W113Vega13.C00.N5011
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5011
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5011.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4d962,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2d3e8,0x1211011000011,[.raw 2 0x1d75ff5 30 0x193732364b3519321930192c042801270a1f0a10280e320d02ac19012b02]⟩,⟨2,0x20b49,0x110101000120,[.raw 2 0x35ddfdf 12 0x1300201370135012b020408]⟩,⟨2,22556,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,19514,0x110101011021,[.raw 2 0x35ddd7d 12 0x1330224020a060131020c04]⟩,⟨2,0x29283,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c0401330224020a06]⟩,⟨2,19239,0x200110111100,[.raw 2 0x3fd755f 8 0x12b020704013602]⟩,⟨2,19412,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,44096,0x1001010111021,[.raw 2 0x1f7757d 12 0x1370135012b020408013002]⟩,⟨2,69530,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5011.length) := [(28429,0,0),(55892,0,1),(55990,0,2),(56404,0,3),(56001,0,4),(56212,0,5),(55848,0,6),(56209,0,7),(55867,0,8),(55840,0,9),(54810,0,10),(56387,0,11),(0x147e64,0,12),(0x68603,0,14),(0x1da8b9,0,43),(60769,0,49),(0x138179,0,50),(0x123994,0,52),(0x159fcb,0,53),(0x1ed745,0,54),(0x19ffd,0,56),(27942,1,1),(56004,1,2),(56009,1,3),(56212,1,4),(55375,1,5),(55374,1,6),(56399,1,7),(55952,1,8),(55896,1,9),(56192,1,10),(56385,1,11),(56606,1,12),(27408,2,2),(57266,2,3),(56798,2,4),(57228,2,5),(56208,2,6),(56190,2,7),(54910,2,8),(55541,2,9),(55565,2,10),(54970,2,11),(54361,2,12),(27718,3,3),(55568,3,4),(54292,3,5),(54767,3,6),(56464,3,7),(56708,3,8),(55939,3,9),(55694,3,10),(57675,3,11),(56955,3,12),(0x3f92b,3,24),(0x2a14f,3,51),(0x1ff116,3,56),(27981,4,4),(54329,4,5),(54788,4,6),(56543,4,7),(56235,4,8),(55883,4,9),(56318,4,10),(57289,4,11),(57202,4,12),(27875,5,5),(56651,5,6),(54888,5,7),(57501,5,8),(56596,5,9),(55294,5,10),(56185,5,11),(56661,5,12),(28620,6,6),(54691,6,7),(56907,6,8),(56493,6,9),(55644,6,10),(55171,6,11),(56078,6,12),(28453,7,7),(55528,7,8),(55577,7,9),(56032,7,10),(57097,7,11),(56101,7,12),(27599,8,8),(55765,8,9),(55577,8,10),(54584,8,11),(54283,8,12),(27990,9,9),(55897,9,10),(55322,9,11),(55450,9,12),(28802,10,10),(55661,10,11),(57455,10,12),(28085,11,11),(54466,11,12),(27780,12,12),(0x1def43,12,47),(0x197d8f,12,55),(0x2b8b1,13,55),(75876,14,52),(0x24679,14,53),(0x7724f,15,51),(97534,16,24),(0x3dc20,18,49),(53995,22,56),(52246,23,29),(8029,23,40),(0x55567,23,43),(30761,23,49),(0xbba9e,24,35),(0xada3a,24,36),(32549,24,40),(0x1c01c,24,45),(47709,24,46),(0x8be5e,24,47),(0x6dfbd,24,50),(0x6232d,24,52),(0x181c71,24,53),(0x7793b,24,54),(6321,25,29),(0x3b411,25,47),(0x2b5f0,25,51),(0x3e4be,25,53),(98682,26,51),(0x33a29,28,50),(89842,29,32),(0x44bac,29,36),(9900,29,40),(0x9cf2e,29,56),(0x60f8d,32,36),(14618,32,40),(0x1b775,32,43),(0x2cbee5,35,47),(0x1494c0,35,53),(0xee8b5,36,51),(0xae008,36,54),(93010,40,47),(29657,40,49),(15835,40,51),(16301,40,55),(0x1f1241,43,47),(12142,43,49),(0xc6451,43,50),(0x143506,43,56),(0x1c0137,47,47),(0x21b99e,47,50),(0xbec59,47,52),(0x2bb205,47,53),(0x79fca,48,50),(0x6b262,49,49),(0xd6e6d,49,50),(0x3cd71,50,52),(0xf6c19,50,54),(0x5383d,51,51),(0x3f020,51,53),(0xd3173,51,55),(0x39cdae,52,56),(0x169f91,53,56),(0x22839,54,56),(60990,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(451,![1,-16,2,-22,-28,32,40,-34,21,13,-16,-28,-12]),(0x2f536,![0,0,0,1,0,-3,0,2,4,2,3,-2,-4]),(52,![7,-8,38,-35,-27,-34,-10,-5,36,11,-4,32,40]),(49305,![2,-2,-2,-1,4,-1,1,0,1,1,0,0,1]),(295,![32,-4,11,12,-3,3,-7,10,6,-2,-40,22,-33])]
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
theorem conclusion : AffineWireTree.Solves t5011 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5011

namespace W113Vega13.C00.N5012
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5012
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5012.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x18fae0ca26c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x138020204012c02]⟩,⟨2,0x2811652118a,0x1211011000011,[.raw 2 0x1d75ff5 30 0x193732364b3519321930192c042801270a1f0a10280e320d02ac19012b02]⟩,⟨2,0x1f7599e0184c,0x200100111100,[.raw 2 0x3fdf55f 30 0x12b02193732364b3519321930192c042801270a1f0a10280e320d02ac19]⟩,⟨2,0x189d53cd0ce,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0xcd1218fc74,0x110101011021,[.raw 2 0x35ddd7d 12 0x1330224020a060131020c04]⟩,⟨2,0x1040e61a9aaa,0x1001210111000,[.raw 2 0x1f7757f 10 0x1380207040130020004]⟩,⟨2,0x28f33c0c56e,0x110101011120,[.raw 2 0x35ddd5f 29 0xa3805370a320f31052f0a2d0a240a2106200218020f0a0d2319013502]⟩,⟨2,0xa6aee1f64e6,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c0401330224020a06]⟩,⟨2,0x98463e40750,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020138020204]⟩,⟨2,0x565552e8fe6,0x1001010110021,[.raw 2 0x1f775fd 8 0x135020404012d02]⟩,⟨2,0x59334ea84f0,0x1001010100021,[.raw 2 0x1f777fd 29 0x135020a3805370a320f31052f0a2d0a240a2106200218020f0a0d2319]⟩,⟨2,0x7c25ec9a72a,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x2da590c932,0x1001011200011,[.raw 2 0x1f75ff5 10 0x135020604012b020a04]⟩,⟨2,0x35aaa666a22,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,0x732370bce88,0x1211001000011,[.raw 2 0x1d7dff5 8 0x13602012b020704]⟩,⟨2,0xab63e4b00ba,0x110201000111,[.raw 2 0x35fdfd5 10 0x1300200040138020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5012.length) := [(0x3dbdf862360,0,15),(0x5128069d80bc,0,25),(0x53083abb28e,0,55),(0x5d94a1b7ac80,2,49),(0x174cf5d5b1542,2,53),(0x134b5d9eb0e0,7,49),(0x6ea888c46676,12,51),(0x133d5de92408,13,13),(0x56a4b3b384,13,15),(0x1e98442042c,13,40),(0xee3f64998da,13,50),(0x6f988b80316,13,51),(0x7106610a810,13,53),(0x2897a979d51a,13,55),(0xe3771c0d634,13,56),(0xa282f54978,14,22),(0x16e08e96fd86,14,47),(0x22d7e3ebe122,14,50),(0x8bb70414aa4,14,54),(0x6383ff02f58,14,55),(0x140156bac582,14,56),(0x9f600ca7da8,15,26),(0x2c84e3fffca,15,47),(0xda0457fe2dc,15,52),(0x7659dab0d88,16,24),(0x1e92a0c8c5c,22,31),(0x121fa9814c66,23,47),(0x29b519557ba,23,51),(0xe43bd3edfa,23,55),(0x2a1431d4b2,24,39),(0x307b48196e6,24,40),(0x2a91d35f2898,24,44),(0x102a55274b26,24,46),(0x24fc48770a1a,24,50),(0x1395f1b39b7a,24,52),(0x44f1597c40e,24,53),(0x173eb4b35d44,24,54),(0x9d5fe4816b4,24,55),(0x49ac6a4485f8,24,56),(0xbd6be455268,25,35),(0x5123d22f5c,25,40),(0x308082d5605a,25,49),(0x36ea806b4b2,25,53),(0x5bf656fbd166,25,56),(0x17ba282f0a4,26,26),(0x19c7c602a4de,26,43),(0x1aad65e0f9c,26,47),(0x20f52ae91ffc,26,52),(0x6a711cf94c8,31,31),(0xf7d872df154,31,44),(0xb373bf39918,31,55),(0x14be6fdd31f4,32,32),(0x4ab278970534,32,36),(0x1b5928b7e8e,32,40),(0x790587b57ec,32,43),(0x2abb4f9f5bde,32,49),(0x1d3e940fb8b6,32,56),(0x6a01c73d378,33,33),(0x4713ad32aea8,33,36),(0xebef0338e76,33,51),(0x23686c83fe58,33,54),(0x1dfe530ef5a,33,55),(0x1bdacc8f6980,33,56),(0x3a9dc0662694,36,51),(0x36f4d692976f,47,50),(0xb57235d0789,50,51),(0x140a2880b349,51,51),(0x17938ab4dc9d,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5012 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5012

namespace W113Vega13.C00.N5014
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5014
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5014.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xe72106b305b616898c3b6,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404012c02]⟩,⟨2,0x13c9b5b29e2efabb0b868c,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b024b364b3519341932192c03280227141f1e0e3c0d02ac15]⟩,⟨2,0x105c52320a10c9fb20607c,0x1001010100120,[.raw 2 0x1f777df 14 0x138013501300601330224020a06]⟩,⟨2,0xbd944566857d0284fe560,0x1001010111200,[.raw 2 0x1f7757f 8 0x138020130020004]⟩,⟨2,0x6d9c5d13084ab878658da,0x110101000120,[.raw 2 0x35ddfdf 12 0x13002013501340133020408]⟩,⟨2,0x10d0fca2f21a3ebbb5c28c,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x8d21eab35af249daf2bd4,0x1001010111201,[.raw 2 0x1f7757d 8 0x138020004013002]⟩,⟨2,0x8373770bae773448a930,0x111021000011,[.raw 2 0x357dff5 8 0x12c020138022404]⟩,⟨2,0x3d55d1b1981a158f2d51a,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x35eb4e9f853a2bd29f246,0x1211011000011,[.raw 2 0x1d75ff5 26 0x4b364b3519341932192c03280227141f1e0e3c0d02ac15012b02]⟩,⟨2,0x3906e2d985e7e31f71c34,0x101201010011,[.raw 2 0x377ddf5 25 0xa370a3505330a320221081d02180417020e020d1915013402]⟩,⟨2,0x3a07c9ec0dd3c8f9b7156,0x1011011200011,[.raw 2 0x1d75ff5 29 0xf3605351934052e0a2c0420021f041d021c0c19041602152819012b02]⟩,⟨2,0x38ec81fb2d6be8ee72584,0x110101200011,[.raw 2 0x35ddff5 17 0x5360f350a240620021f021d0a0d013802]⟩,⟨2,0x2ad342b550cd9b978ecdc,0x101001210011,[.raw 2 0x377ddf5 35 0x18c370f3501fa332831052a01290386231021061e281d161c3819161303bd1b013402]⟩,⟨2,0x1fe098051a8ff02271d86,0x1010200110,[.raw 2 0x3f77fd7 34 0x13102018c36018c2f092802982402982340211a1f1e1904153c1204101e0f02ed19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5014.length) := [(0x3451b777c4d271135f638,13,13),(0x2ef5cb3586a9d9604c7bee,13,51),(0x34824194f68ae7f087785a,13,54),(0x601dd5b61c81c2755a9a8,14,31),(0x612b412e4f4c3922b1c3f6,14,53),(0x3c79ae50c795165e43f4,15,15),(0x233ad4056511f5aea4216,15,43),(0x1584e710010e2920f1240,15,51),(0x18cb69383a2afef3d30c0c,16,56),(0x10bdb0f9d3d2c7b98bba0,18,23),(0x75b15fe703a2446928c64,18,43),(0x158d27d80e20004235f544,18,55),(0x4743d6d4c4fcc382d2ee0,19,50),(0x371bcf14beb8777204a6,21,40),(0x11135c3987e521b45f09e,21,49),(0x2756c9ffeffdd7f1fcb95e,21,53),(0xa1e56f5773029026e1f8a,22,55),(0x6c28e70e25d2f255f2b0,23,24),(0xc3dd9b108c6c0c2d486f0,23,29),(0x82ba7b50aa0a13cb501a,23,40),(0x4f01764dd443c676f9c36,23,46),(0x582c2e9113aa1c2c3e16c,23,54),(0x74e5dc70978a76d0f0d0,24,25),(0x844a8b2828cf0020bf00,24,32),(0x12b43e8629ced951cc4d0,24,40),(0xa909cbc290ede111001e2,24,46),(0xf02dc89f0a814e72a1856,24,51),(0xfac2d049768f844360c4,25,40),(0x1d2f2def1374d76d67b91c,25,53),(0xd88e491b202c4ceac07ac,25,54),(0x1bb7afba908234fc06a28,25,56),(0x1553792221fd03f8a9ace4,26,43),(0x1e354fccb60c73c79bb8d4,26,47),(0xa8d460eee44027ac41d0a,26,51),(0x7b9728570ed7f4fd60a8e,26,53),(0x2424c0b8d32f74421d5166,26,56),(0xf208ba625fe0cb1b3966,27,40),(0x72e72c82948a80daa92e4,27,50),(0x4399f21a015eaddd6cff0,29,32),(0x183ed38f8424e7d40380,29,38),(0xf37049181487542ab190,29,40),(0x18070117b632ff18b45c16,29,46),(0x132cfc4d6fe3c890f5d2d8,31,31),(0xa14d9ef04a8d84e4d0736,31,50),(0x25268a425fecc9a7edeac4,31,52),(0x4283bbe2c7afda3e5d847e,31,54),(0x1354f6e6f72f2fa856ffc4,31,55),(0xf37e3de9df0b03d12974,32,40),(0x2d757a0e40a85158d434d4,32,46),(0x70f0f6d5446fc5d3e3b7c,32,47),(0x881efccc11e6045ee06e4,32,49),(0x193d20594288b9a12bd36,32,53),(0x13bf8a3d3813dcf4b9b9f2,32,55),(0x166960abc8a71992f89d4,33,40),(0x552e6adbc899edcf4b39a,33,47),(0xc0c8ac4bd8bcbea33cb8a,33,50),(0x273dd449c99d4e00cf6f42,33,52),(0x1f5b00264fd233e5a2ead2,33,54),(0x312c6272f72eb4b95f39a,36,38),(0x37945737810a07e592fe,38,46),(0x7c67e261dc78b39bf89e,38,47),(0x80a7f0dd37eb64cc95e84,38,52),(0x189fa6e389f0f3733ed9f,38,53),(0x50fffe7afdbc9f5deda18,38,54),(0x2468375e14cf5657943a0,39,50),(0x2770aa91be264fbd2b983,40,44),(0x115ef6c463486158db10b,40,49),(0x80ee75ba94b2408bfd216,40,56),(0x2cc8315f64f90515fad22,41,47),(0xcfba60011651a54a31cc,41,50),(0x2df5b5d4ec48d75ed9864,41,56),(0x1c7dd0df04a77f6e618ad,42,52),(0x2a3dfe412ccf50d7209ba,42,55),(0x14afc71a413da3352baef6,43,43),(0x552ea87afbb089c3d854a,46,46),(0x1b8c0414afb0a4fac7bd1f,46,49),(0x2e702cd2f7e7fc11e96575,49,49)]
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
theorem conclusion : AffineWireTree.Solves t5014 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5014

namespace W113Vega13.C00.N5015
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5015
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5015.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x155e9063200,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b024b364b3519341932192c03280227141f1e0e3c0d02ac15]⟩,⟨2,0xf4663170a8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0xe157566d6c,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x6094c7d57c,0x1001010100120,[.raw 2 0x1f777df 14 0x131020c04013801340133020408]⟩,⟨2,0x11302989c,0x110101011120,[.raw 2 0x35ddd5f 8 0x12d020404013502]⟩,⟨2,0x48797a8610,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x7e0850704,0x1001010110021,[.raw 2 0x1f775fd 8 0x135020404012d02]⟩,⟨2,0x765a2ebed8,0x1211011000011,[.raw 2 0x1d75ff5 26 0x4b364b3519341932192c03280227141f1e0e3c0d02ac15012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5015.length) := [(0x4a1d614d8,0,35),(0x8211e915b8,2,40),(0xce40b0d91ec,2,50),(0x1388d7111548,2,53),(0xdc8dfd7e7a8,2,55),(0x27a36ebc8d4,3,24),(0x1f9edea19fe,3,43),(0x8168bf2561c,4,47),(0x784b3906c0,6,49),(0x141e54d1c50,6,55),(0x62df84294c,7,47),(0x250eb0a6c,7,49),(0x880eb6a300,13,13),(0xe4e6dda880,13,24),(0x408be7f4,13,38),(0x2cce47204,13,40),(0x10e7869fa50,13,44),(0x203087b608,13,46),(0x167e39b108,13,49),(0x19cefc6d95e,13,51),(0x1bab7f98d50,13,54),(0x7938332118,14,14),(0x5e29b928,14,40),(0x1c468cb7842,14,51),(0x5c3866c60c0,14,52),(0x8894fff5b0,15,24),(0x28357478290,15,51),(0x230b7d4a398,15,52),(0xd331d711a8,22,31),(0x7882646112,23,51),(0x7bb29c2858,24,35),(0xd1bd7d764,24,38),(0x399ac8b490,24,40),(0x16c42852398,24,46),(0x2c2f02e9f7c,24,49),(0x157eeafa644,24,50),(0x3513a7fc37e,24,52),(0x39a7d0868b0,24,54),(0x19c06c91a0,25,25),(0x22dfa1dd60,25,29),(0x16c21d9e98,25,40),(0x13165d82e34,25,47),(0x220e5d91518,25,49),(0x14668318bc0,25,54),(0x1c99cae18e0,26,35),(0x18fce85f048,26,47),(0x20d3aa0084,26,52),(0x43b4a57ad8,26,55),(0x7695687c,31,51),(0x9265c2ed0c,31,52),(0x3f4fbaa598,31,54),(0xff4c90bcc0,32,36),(0x27fc4647a8,32,40),(0x353960ec8,32,43),(0x2dae15e67a8,32,47),(0x34376fc2440,32,49),(0x8c1cd57368,32,50),(0x20f818a51be,32,51),(0x1e9e195af5c,32,52),(0x8c1cd57368,32,53),(0x592f6a274f0,32,56),(0x1541c0ac3c,33,40),(0x1fa6f9a9924,33,50),(0x237e93813a,33,51),(0x1754e3706e4,33,52),(0x97c689bb20,33,54),(0xb9739405c0,33,56),(0x4fce7e05748,35,35),(0x283374db5b8,35,47),(0x54d1036f9b8,35,55),(0x9d1edd18c6,43,47),(0x18a27d58c45,43,52),(0xce8e9f2d6c,47,47),(0x128758536,47,50),(0x12e6e7077e3,50,51),(0x2b721884f2,51,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5015 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5015

namespace W113Vega13.C00.N5021
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5021.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x6dadc048d73c852569c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xe79a683b79fb246c7c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404012c02]⟩,⟨2,0x20d222b74db82c157d8,0x1200100111100,[.raw 2 0x1fdf55f 30 0x463614341432232f462b021a0619061802130211040f1c0d018719012c02]⟩,⟨2,0x4a262731eeb73834a38,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b020134012e012c020a08]⟩,⟨2,0x690ae894d532412f594,0x1001010111200,[.raw 2 0x1f7757f 10 0x1380201340130012c06]⟩,⟨2,0x1b5ed986cdbf4ad9aa0,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201380134012c06]⟩,⟨2,0xa54bf47b757c94e148,0x1001010111201,[.raw 2 0x1f7757d 10 0x1380134012c06013002]⟩,⟨2,0x741c6852970feb8fa44,0x110100001120,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,0xe352360290ccf57098,0x111021000011,[.raw 2 0x357dff5 8 0x12c020138022404]⟩,⟨2,0x94adc1844add9db0d4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1a052adce5c653e6c7c,0x1010200110,[.raw 2 0x3f77fd7 29 0x131021937143614340f300a2f052d03281e230c210e190415060d3219]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5021.length) := [(0x31963574ce6bf97632c,13,46),(0x2714fca31cd9b97e064,13,47),(0xa2272773d930451b90,13,55),(0xee2f3080823ad85fb90,13,56),(0x26b81acc138a24949ec,14,14),(0x32596c6769db251654,14,22),(0x27cd8174e9cbd7a5ef8,14,23),(0x41d545afa2b4eb4cf2,14,40),(0xcc0a05b729ae73fd528,14,44),(0x12a0d2cd54c75cbb0da2,14,50),(0x6f4ce67b0fc92900f76,14,51),(0x2fe1859ee09efa68060,15,55),(0x256693cd2ee58886f70,18,29),(0x21af57070909e648738,18,52),(0x1093cbda1ea6a464ff24,18,56),(0x64bd0aea74dc38101e4,21,51),(0x198a8452aa4d0ecd0ac,21,52),(0x435072b3155bddeb9a0,22,31),(0x19e1fbde79945d0ea0,22,33),(0x18a42185521d9fff358,22,44),(0xe819b58e1dd6caaf2b2,22,51),(0x1268b332f7d6de95c6a4,22,56),(0x1cb5e5f895a480bc3c8,23,32),(0x25c529407a543b41880,23,52),(0xd6ea73775b88ac1fd0,24,40),(0x7df49dd3e5b8a5bdcb8,24,49),(0xce9f3e920260d8435ec,24,55),(0xa59f2a6cab5bef9c500,25,29),(0x18781a4e13964257ef74,25,35),(0x7f49c88d785ac8a8434,25,47),(0x26edeb370e0d456fb78c,25,56),(0x16e82ac62bd81b104aa0,26,55),(0x416a0ce8b209f09340c,27,49),(0x20ea50cbea513f11aa8,28,31),(0xb6db26542d8820d868,28,32),(0x5da89d9cedb7808332c,28,51),(0x1e6f9eec000c36be4b4,28,52),(0x6b4dce6f8b5ba75d70,29,29),(0x62768406a9ad347ccc4,29,35),(0xe08d58cdb58d6d24a8,29,40),(0x1875976dca4f9061a84,29,46),(0x10c27fed7bdd2dbc5e64,29,55),(0xcbb51609740b40d5f4c,29,56),(0x4110bbd12fb30328158,30,52),(0xd27fee0d43a6a31d0c,31,49),(0x103bd49db1f23a5eb720,31,50),(0x1c747d70ca8a9f3505c,31,51),(0x61daa55eae1430eccd8,31,52),(0x15790fda4e9e5410d0c,32,40),(0xea7b0494ac540a049c0,32,46),(0x8c0dfe2a11f2aad4424,32,47),(0x115fa2d40c7de34c22f0,32,49),(0x8ebaa5773d21144ecb8,32,50),(0x965e4852ca3da727cd8,32,52),(0x2ea563740539332c4210,33,35),(0xfd0b3bb6eb4bf21f0c,33,40),(0x25a94df3fefb9658308,33,54),(0x1dd3025649c977b1573c,33,55),(0x14bf131e6b822b4dfb84,34,56),(0xc8ef14ce902c6e98fe6,35,43),(0x2f42a6ab2bdb860e7f4,38,55),(0x6c882e1141b76439a,40,40),(0x235699cad577b788b84,40,44),(0xe298b39e5543f96ad,40,51),(0x181ea741d014c3b1bb0,40,52),(0x2463f4060714a656dd0,40,53),(0x1a3f8483183ed85dca,40,55),(0x355c5f7caf03b8e6a40,40,56),(0x184e94cbbd8c270bd7a,42,52),(0x1dc7fa75188762ec9170,43,54),(0x14aa974916dee9dc4d5c,43,55),(0xd82c676cb12a7bd5e5a,44,50),(0x72ef32841a2f5705244,44,51),(0x5bc8f1cfa18fd5d897c,47,47),(0xc111d6405505decf864,47,56),(0x17a4e64c0454756de720,49,49),(0x23693d96149b4e7b3bd1,50,51),(0x5d0f4902d8e19ac5d2a,51,51),(0x42d45751a8d559e8020,52,52),(0x2103c398ed55e7a6d870,54,56),(0x1554374661be96edb730,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5021 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5021

namespace W113Vega13.C00.N5022
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5022
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5022.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x45f65a6eb2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x31fb51d02,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x21f511581c,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x1aff66016,0x110201001011,[.raw 2 0x35fdf75 19 0x1380203040533052b021d02190418020e0a0d]⟩,⟨2,0x63a3cc20c,0x1001010110120,[.raw 2 0x1f775df 25 0x5360f310a300a2f052b041a04190418080d19130138020304]⟩,⟨2,0x1d43f656d6,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c0401380204020306]⟩,⟨2,0x2310a6b72,0x1001010101120,[.raw 2 0x1f7775f 12 0x131020c0203060138020404]⟩,⟨2,0x550bf8874,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5022.length) := [(0x7526a30354,3,13),(0xa74497beb8,3,14),(0x13f7e656bc,3,24),(0x2447db93ac,3,25),(0x15ea683274,3,26),(0x1f855efdf4,3,32),(0x68bf3c6874,3,33),(0x254aabbe8,3,38),(0xc3557e496,3,49),(0x1230de76f8,13,13),(0x81264ad34,13,29),(0x4182a392,13,40),(0x1a93bdaa44,13,47),(0x10d1d8a0e,13,56),(0xc30696680,14,14),(0x71654b5f0,14,23),(0x9b51eaec8,14,31),(0x663e87240,14,35),(0x2f9832714,14,40),(0x6da070bc6a,14,50),(0x64c486d8fe,14,51),(0x30e488fe4,14,52),(0x10a88efa04,21,52),(0xaa17f10e8,22,31),(0x3e8ddb652,22,49),(0x766119738,23,32),(0x2001a5b2e0,23,49),(0x10a6b5f5a2,23,52),(0x32ab4bbcd8,24,35),(0x3d389ce2c4,24,36),(0xc74601ef4,24,40),(0x27c2755dd4,24,43),(0xa9f45f89a0,24,46),(0x1acd01c42a,24,47),(0x15d15d7d16,24,51),(0x7956004860,24,55),(0xaa17f10e8,25,29),(0xd49ded522,26,47),(0xd49ded522,26,50),(0x45f7dbf14,31,49),(0x126cce3f8c,31,52),(0x10ad3fe494,32,32),(0x52f2a37a88,32,35),(0x68db57dcf0,32,36),(0x569c62aac,32,40),(0x115c39e0,32,43),(0x41a166b600,32,46),(0x13b8d16c6e,32,47),(0x85e305d5a2,32,49),(0x665620a604,32,52),(0xacb8b4f22,32,54),(0x4067c1439e,32,55),(0x28ad4f4fa4,33,36),(0x576ef1e48,33,40),(0x25e8565884,33,46),(0x31ced80d7e,33,50),(0x20170446a6,33,51),(0x37a02a1f5c,33,55),(0x2d444bfe4e,33,56),(0x116369c3b4e,35,49),(0x132271056d0,35,52),(0x4d2d4705ca,49,49),(0x31e57f7f17,49,50),(0x782373767a,49,51),(0x6d711dc408,49,52),(0x39de5586a2,49,54),(0x2b61634f39,50,52),(0x55022a354e,51,52),(0x402311e77b,52,52),(0x3d20639e91,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5022 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5022

namespace W113Vega13.C00.N5026
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5026
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5026.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x67283f72e4e453c0218,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xd27fcbdde6fc9355108,0x1200100111100,[.raw 2 0x1fdf55f 30 0x463614341432232f462b021a0619061802130211040f1c0d018719012c02]⟩,⟨2,0xdc908117b283732b14,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02012f012e012c020008]⟩,⟨2,0x7b9dbd5c0d2a89b6fa8,0x110101011201,[.raw 2 0x35ddd7d 10 0x13a0200040131020c04]⟩,⟨2,0x9db56f6347cf3fa42e0,0x110102000110,[.raw 2 0x35dffd7 8 0x130020137020304]⟩,⟨2,0xc0b1e66d9bc84ff712c,0x1001010100210,[.raw 2 0x1f777f7 10 0x131020c04013a020004]⟩,⟨2,0x1b7885cb042476d398,0x110102001110,[.raw 2 0x35dff57 6 0x12d02013702]⟩,⟨2,0x3c38b7dd287df4f83c,0x1010110200100,[.raw 2 0x1dd7fdf 23 0x133020532052c052b1423041d021a0219021214030f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5026.length) := [(0x684d92a4576f4cc1bd58,3,13),(0x262db94c52223bbfe4e8,3,20),(0x1905659cb4f344732a78,3,22),(0x4d10030d2560c3120be0,3,26),(0x5245565da6f06a9894,3,38),(0x88cd9d1a77a622e793c,3,40),(0x771002db5c32153a134,4,40),(0x7d6fa08fb867f696a38,13,13),(0x257316ae900aa6ae9e0,13,47),(0x572c706ff59eb5520,13,57),(0x43df97427ee44f356d8,14,29),(0x901efd053842d935844,14,47),(0x11940d12a341393166a8,14,54),(0x133b019d289389c850a,17,47),(0x417695c2433b747b432,18,47),(0x1777ef4e0ad8af6ae604,20,49),(0x63014d46b4f60a1e0ac,21,54),(0x1f29f5b65b8c06011e8,22,22),(0x172789025d900eebc8,22,24),(0x401966c7d27dabcc3d8,22,29),(0x9e2ec7a78102922315c,22,47),(0x4a7bd0759320822cc8,22,51),(0x10386f8a82284462c178,22,54),(0x1de77d63dd320fcc71e4,22,56),(0x55552368308935423f8,24,29),(0x10381570d71953db0760,24,34),(0x557cd0c13f0a33b2918,24,44),(0x1a135871b336fc256128,24,46),(0xf6b5ae84af78cd325c,24,49),(0xf1e07dc88a91c390760,24,53),(0x11d6f2c647c0881e0208,24,54),(0x127e53f4cbdf974dd32,25,40),(0x1e607cf4c13461a18b4,25,43),(0x47c1ced4389977d1638,26,29),(0xb910c4bae9933dd14f8,26,53),(0x193995efed8493d68b0,28,29),(0x4afc7d73079a4e3cdc,28,52),(0x406f413f41c1fe273d0,28,56),(0x3568e881f99d77ab484,28,58),(0x4b20c409820113a4a88,29,31),(0x2c01d7a152cbd518b4,29,38),(0xbbf6342ae6fed92daa,29,40),(0xabdbfc7fa2772e2b3e4,29,49),(0x25ffcf31d0790660024,29,55),(0xe0da88e873bbf47584,29,56),(0x2a71133076e0c917e1c,29,58),(0x3ffd52ced4a332f7180,30,58),(0x44808dc5c12b558cfdc,31,44),(0xa09b1fe787f4bbd91cc,31,52),(0xd9ad7f840b3dc3d3198,32,52),(0x8fbf7ea10029125468c,33,43),(0x99ab73c6a71c506d324,35,47),(0x8632607b4ce35f0ecfd0,35,52),(0x476199687e6833bb89a,36,40),(0x9173c2b1cbe69a422f4,36,43),(0x71330cd386c3b58da610,36,52),(0x460dff09f5c06a0af474,36,55),(0xff0e1dcb5f524db7124,36,57),(0x1631b3263443f9fea5370,36,58),(0x2340622dc9cd91fd92d,38,47),(0x3302b42243b334ba4d2,38,54),(0x21d534c9eb095ed599,40,40),(0x1c0da9ddbdef9b472d5,40,43),(0x401adbf2d824b140321,40,49),(0x2f1603174ecaf42363c,40,52),(0x2af473ae1239965e92a,40,58),(0x1740bbd768d1a1eb9594,43,43),(0x2b1359a55a32f31d6ad8,43,50),(0x90a44a710b041ee4b38,44,53),(0x76b9b8d9cc1f7792a3a8,44,56),(0x33582540cb4fe871e69e,44,58),(0x2d4bd4c85605ec20762e,45,58),(0x2b92378b291a808bc614,46,58),(0x14fb205721aa79a07dd8,47,54),(0x13383f4b83d4c989b6d6,48,52),(0x623ab4c337a3c75b2e,49,50),(0x12d05398df21dff897e2,49,54),(0x142d8ea975602d7e3b74,49,56),(0x1dbae025fd022ea6052a,50,57),(0x1e8ea2555773b0733906,51,52),(0x16e58dfcf50b72347a84,52,57),(0x8de2011a9d58596394,54,55),(0xf7fe58b25f3f2b4ba5c,56,56),(0x8497c10a479c26357ea,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5026 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5026

namespace W113Vega13.C00.N5028
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5028
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5028.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xa8050f3b37aa66fc2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b020404012c02]⟩,⟨2,0x72b4299dc792f91a0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x75bdb01d6d962b4c6,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x76b14e6d91b1f3280,0x110101210100,[.raw 2 0x35ddddf 19 0x533052b0420021d0219020e0a0d013a020304]⟩,⟨2,0x3236db995b802338,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013a02]⟩,⟨2,0x5e807220f04bed9b2,0x110101000120,[.raw 2 0x35ddfdf 10 0x13002013a0204020306]⟩,⟨2,0x46c417837c9273fc6,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013a020404]⟩,⟨2,0x4acc3c97daef67f74,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x43d0289c27f04abe8,0x111021010011,[.raw 2 0x357ddf5 8 0x12c020404013b02]⟩,⟨2,0x3fe213ba9cc7ed4c6,0x1001010201011,[.raw 2 0x1f77f75 19 0x13a0203040533052b0420021d0219020e0a0d]⟩,⟨2,0x36cd5cc57a78f42e2,0x1001010101021,[.raw 2 0x1f7777d 10 0x13a0203040130020404]⟩,⟨2,0x1aecfca4d328d8d94,0x1011011200011,[.raw 2 0x1d75ff5 12 0x13a012f012c020608012b02]⟩,⟨2,0x11b4a543f6ac71e1e,0x111021000011,[.raw 2 0x357dff5 8 0x12c02013b020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5028.length) := [(0x23fcfc579f9dd0f9d8,3,31),(0x1664337f7af6f6328,3,40),(0x4c18f8dadf82f05e0,3,41),(0x52925af0b5a6c594,9,14),(0x1175557d29d119da1c,9,29),(0x5426a41e600ab8c14,13,13),(0x16d29bdecd89c1e174,13,35),(0x3378095f20771213c,14,14),(0x33eeb4e9882b5a7c0,14,22),(0x584f581c5cc1f102c,14,29),(0xc808015b708c8840,14,40),(0xb1ae1bf39f5266bd2,14,50),(0x144071b18d40b6953c,14,54),(0x13fcfe138138ff3efe,14,58),(0x2ea7799160f38356a,20,49),(0x1de7eb3961f9fe2ba,20,52),(0x33fe2399b577db33c,21,29),(0xbf2bfad7f3fdcd0c8,22,22),(0x7e66163dcfbe5730c,22,29),(0x1ab6d95879a7185b86,22,50),(0x1c2c0925a7e14555ec,22,52),(0x2e1e671eebe8d05de4,22,56),(0x7c8f5362549c5142a,23,47),(0x34a7bf676c8ccc1a4,23,49),(0x677e593e603132ec,24,24),(0x57c2dc708f347385e,24,50),(0x9c3d6320f2e6e12bc,24,52),(0x119f4daa991d3db17a,24,54),(0xbe29e4a7b278e32fc,24,58),(0xefc37057fd9f31614,24,59),(0x1f3c9710c9c19fc0c,25,43),(0xf7e95b8bb9b686a4,25,47),(0xe71aa61a3cd8fd3e0,28,49),(0x119cd8a4a9d436bba,28,50),(0x29118f7204fd7740a,28,56),(0xef82f80b328f26a04,29,29),(0xc9a36095fd0341520,29,32),(0x5957f62750b13ba3a,29,47),(0x48cefcf5980fdbc66,29,49),(0x2b31536bba75d76b9e,29,50),(0x29b6252a97ba3f380c,29,52),(0x1b154fa599f243e4a8,29,55),(0x28b35ea4f62d05beac,29,56),(0x804bf90bd0e993270,30,47),(0x7d1df923ed5a42810,32,32),(0x10bf878e190a032d6c,32,36),(0xe6eda594ade8a3f8,32,40),(0x795bb91c59299b06e,32,47),(0x5e151ae92af231436,32,48),(0x87c60414e3ceb6508,32,50),(0x111152452c365d9f50,32,54),(0x156dda4c37df65bd8a,32,58),(0x10ee798b0f567cc70,33,40),(0x1ac24cf966f6f671bc,33,54),(0x1e7a3ebe68d121c12,33,59),(0x340c8ccd384d2663,39,49),(0x143cb7cbb509a3eac,40,47),(0x4ed880e676671ad5,40,49),(0x42196c7c76435cc3,40,52),(0x2a4b3a9e84e071189,40,55),(0x4f70979f8ccfad77,41,47),(0x3f62a0ad7d71e01f,41,49),(0x11bff7a05a2e8eab8,42,49),(0x189f99d8301ae39913,43,43),(0xb7a8316965061636c,43,47),(0x2055d2fc48ddea8353,45,56),(0x317c0486690c5340,46,49),(0x23a268bc2bd9870c0e,49,58),(0x2b548100e41a690cd,51,52),(0xe21546cf6ee470448,51,56),(0x19a4a4e5a959b50527,52,53),(0x13521a1b7bede871b5,52,54),(0x2fdf56e17d15b2b919,52,58),(0xb5577c3b6b6170ffd,52,59),(0xcb31aa9daf807082b,54,55),(0x1e47acee55764f0674,54,56),(0x38a616a25b869a97fe,56,56),(0xdfe1dcd0f5b4dcef0,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5028 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5028

namespace W113Vega13.C00.N5029
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5029
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5029.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xd50588b0faa2a8df03c95b2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xd248f420f1925926f114e08,0x110101000120,[.raw 2 0x35ddfdf 10 0x13002013a0204020306]⟩,⟨2,0x5e7a29d25974f1c76a4486,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013a020404]⟩,⟨2,0x63638d41d432fd4dea7bf0c,0x1200100111100,[.raw 2 0x1fdf55f 30 0x463614341432232f462b021a0619061802130211040f1c0d018719012c02]⟩,⟨2,0x106d91b5a4ad3180cf094e6,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013a012f012c020608]⟩,⟨2,0x674ca317cbe9ecb9c57460e,0x1210010000111,[.raw 2 0x1df7fd5 23 0x139020f3b05340f320a31052f052e052b012802180f13]⟩,⟨2,0x32371554637c2c4fd7a1698,0x1000110101120,[.raw 2 0x1fd775f 27 0xa3a05350a330f32052f0a2e1e24061a021802101e032317013b02]⟩,⟨2,0x4cd89aaa7e28e724756107a,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c04013b0224020306]⟩,⟨2,0x647203b52c682c283bd0a76,0x1001010101120,[.raw 2 0x1f7775f 12 0x131020c020306013b022404]⟩,⟨2,0x315c7045463642750af1e7e,0x110101210100,[.raw 2 0x35ddddf 19 0x533052b0420021d0219020e0a0d013a020304]⟩,⟨2,0x5dfe223c8919559557cafb8,0x110101010021,[.raw 2 0x35dddfd 12 0x13b0224040131020c020306]⟩,⟨2,0x2a27dac1d9e4e5170305ecc,0x110101010201,[.raw 2 0x35dddfd 14 0x13b01380134060131020c020306]⟩,⟨2,0x2a0ce57bf8508a6891f900,0x1000110100120,[.raw 2 0x1fd77df 29 0x143a053619350a341433193205300a2f0e19041802103217013b020304]⟩,⟨2,0x4ac7c50dfe42f8120c627ea,0x1200110100100,[.raw 2 0x1fd77df 39 0x1af3a01963902c53802de361935193301af2b042901280a1d50193c180a0d03f41b013b020304]⟩,⟨2,0x26e83689b18935eaf39022c,0x111001010021,[.raw 2 0x357ddfd 27 0x13b020a3a05350a330f32052f0a2e1e24061a021802101e032317]⟩,⟨2,0x2cf67e41ee1541dfce0af1a,0x121001011011,[.raw 2 0x377dd75 8 0x13b020304013302]⟩,⟨2,0xd9873c50f65e6d842b0676,0x110102010101,[.raw 2 0x35dfddd 12 0x13b0138013406012e020304]⟩,⟨2,0x18f0d1f8d99436e6a0571de,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x239d69e589498c2b68d65d0,0x110100200110,[.raw 2 0x35dffd7 10 0x1300222040137020304]⟩,⟨2,0x65f53db7cca8e64e8676d0,0x111012000011,[.raw 2 0x3577ff5 10 0x12c0201370132012f06]⟩,⟨2,0xeed53b8ae7e7be3a787122,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13a02012a012901280127012614214620141a01af11]⟩,⟨2,0x2c911c1eed8c3dfc9f38580,0x1001010201011,[.raw 2 0x1f77f75 19 0x13a0203040533052b0420021d0219020e0a0d]⟩,⟨2,0x1cf75a3f4c005e833a8245e,0x1011010200011,[.raw 2 0x1d77ff5 23 0x13a012f012c06053705320a2b0420021f02190211140f]⟩,⟨2,0x48acf1d918d9cd9d434d6a,0x1011011200011,[.raw 2 0x1d75ff5 12 0x13a012f012c020608012b02]⟩,⟨2,0x180629bb07b72ba74752a4,0x111011200010,[.raw 2 0x3575ff7 25 0x143b05351431142e052d0f2c01280a23062006102815013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5029.length) := [(0x420cb0e46cfba8f9aeffc10,3,40),(0xa50e3f66e4dc39de7e6624,6,40),(0x1140a61b341db0935e702ef0,13,13),(0x937274c6b1ebdd9f4a7214,14,29),(0x7f610828c38bf635ec0ff36,14,53),(0x2f868810678b6b52e18ba52,15,43),(0x46eaff3541e9ccf6a7ab034,15,54),(0x6c522036017bf916f340ac0,15,57),(0x7dddc6d55b5b708d4d4b128,16,52),(0x78b4719af3016d56f32f9fa,17,54),(0xb6ddbf444e057b8614b55c,19,52),(0x256d7b66981a86182b63f24,20,22),(0x21f73ce07e067ad16331cd0,20,49),(0x18045f2a3c3d06ed5ccd4d0c,20,56),(0x1d7230a07e2a96161bf8d60,21,50),(0xe58b2c6b986e4a57f8d31ee,21,58),(0x2d0269e2ca4a3d2a6adcb88,22,22),(0x43eaf6512caa909f7e9f4b0,22,31),(0x658455092408ec162b4570,22,39),(0x73d51fe15361af3e29c8e4,22,49),(0x2fab56d55faadf11fa165e2,22,50),(0x4b24ec41d91aafee21ad90,23,40),(0x197f94dd46f0274f14cddf8,24,28),(0x4ee821f048587452625a268,24,32),(0x3432ee6d53a637f78c9f16e0,24,35),(0x16438ebbe8d6ab04b2fe4c8,24,40),(0x38f26f8e78a72413f26f216,24,59),(0x260eec3e56dc0f22057a60c,25,52),(0x113cd60d503e6e153a86f3f8,26,54),(0x9a4a421eab6e33bd0ed5a4e,26,57),(0xcef8898b434c1464511e952,26,58),(0x15848d8618815ec1f100432c,28,49),(0x144c22a5a511c7a1bbef0a98,29,29),(0x123c863b37493931e237ff90,29,50),(0x1ba8eeff02212c0c4ff70b04,29,56),(0x12df64c57a30b28cc2ba4e7e,31,56),(0x1176e4b67396a9bb8e2ab54a,31,57),(0x5838ba51a830939a2763a90,32,32),(0x80cb4c154970ff0564b8c2,32,40),(0x12c7f3c8e82c5aa757da3658,32,43),(0x7ee51c28ff2cf3757dead9c,32,47),(0x84659186f05c213ab9ea308,32,51),(0xfe09ef62438acc5b94b068,33,40),(0xb917bdcf9a7aa740843450a,33,50),(0x47bea49f44927c4fdc85b78,36,38),(0x489ec060107773be3d66dce,38,50),(0xb5e975cc2af0bbc8cd41f1,38,53),(0x5add7144c5a210439fd0e,38,54),(0x649b47237c57b3c5a88eb1,38,56),(0x3faaef327e6dd72015fd278,38,58),(0x13866064ef3c4dd8b12550f,39,47),(0xa85fc483538d80f2c294a4,39,49),(0x39b804c27b7c9152c5aba45,40,47),(0x3384d4b34f06bd5e17ea5e2,40,55),(0x3edc3c80d1f6eec4de857ea,40,56),(0x637bc1bc404c2617b397010,40,59),(0x33b1d795b1f745b29d0568b,41,49),(0x1bd9a323861ba2938de91b7,41,50),(0x466b58a2adad8b071446164,41,52),(0xe6be19daa448c60b26ad33,41,55),(0x237b7f15c3cdf2a875a31da,41,56),(0x3504ad91397ed16dcfd053b,42,47),(0x62d217363a2fe6d1a4cffa,42,50),(0x1cb9f5d85675e654d54f1ec,42,54),(0x1f7ed1ab586fbe04a07981f,42,56),(0xecc67d2d5110ff968bca6ac,49,49),(0x8c6743502e9b701a5fd6061,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5029 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5029

namespace W113Vega13.C00.N5031
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5031
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5031.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1ba76253e358fd9eab1da,0x1200100111100,[.raw 2 0x1fdf55f 30 0x463614341432232f462b021a0619061802130211040f1c0d018719012c02]⟩,⟨2,0x1a426c394751d5790b3f0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x274c83774dfeadfbca3c,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02012f012e012c020008]⟩,⟨2,0x97702011d913a5199536,0x110101010201,[.raw 2 0x35dddfd 12 0x13a0200040131020c020306]⟩,⟨2,0xd0422157e835894874b2,0x110101010200,[.raw 2 0x35dddff 21 0x13a02053605320531021a02170416020d0a000f11]⟩,⟨2,0xfc1c950089d774a227b8,0x110102000110,[.raw 2 0x35dffd7 8 0x130020137020304]⟩,⟨2,0x1530dc33a8bf4529bd4e,0x1001010100210,[.raw 2 0x1f777f7 12 0x131020c04013a0203020006]⟩,⟨2,0x1cfacb2d90003c739d73a,0x1001010101210,[.raw 2 0x1f77777 12 0x131020c020306013a020004]⟩,⟨2,0x1e98ea6ce890f3038f8e,0x1010110200100,[.raw 2 0x1dd7fdf 23 0x133020532052c052b1423041d021a0219021214030f13]⟩,⟨2,0x5278fcc2c811071ff5b2,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x13302030405320531052b1423041d02190212020d0a000f13]⟩,⟨2,0x8d5a96b84cbe03f0d8f2,0x1110010200111,[.raw 2 0x15f7fd5 35 0x46360182353c34053305300129782402c02302191a16160e2a0d01960001c31b013902]⟩,⟨2,0xdc3a5fd1e761d27349a,0x101001210011,[.raw 2 0x377ddf5 25 0x5320531052b1423041d02190212020d0a000f130133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5031.length) := [(0x1b05c1e5c1ea8d07be4c,3,13),(0x21052802e2a67c730ff18,3,14),(0x240a990ce5a2d3b5ca2ac,3,27),(0x5907d8de092659935712,3,38),(0xadcf25a119ffee39616c,3,40),(0x621fc81dee0e4161f044,3,41),(0xc2d9c0a122c6e76b4566,4,40),(0x1215541804709aca7f3c8,13,13),(0xf524b5291699adbbc8dc,14,29),(0x1bef79669f9f744c15730,14,53),(0x310df25caf7996648c0bc,14,54),(0x1d5c83fe2a23559830552,16,52),(0x1aa18bd2468c401d3b14c,17,54),(0x1ae5e3b7059df56feca18,22,22),(0xa25ee62ec30da6be8918,22,24),(0x56430b84572d245750f8,22,29),(0xe086b81482fd101af40e,22,51),(0x1542417a19016748a5758,22,53),(0x442d00c76154b960bba18,22,54),(0x5c0a3f2fb89cc59c912f8,22,56),(0x9e868c418ecb9fe88f54,22,57),(0xfc313360c3225ff21da0,24,29),(0x2bf81c73bccbbe4b7a5a8,24,34),(0x5b75d35d2a1e3390fac18,24,46),(0xaad68a1ff880c0010666,24,47),(0x2653896137cd38ae77ba0,24,53),(0x11a81816ac5b07cf60e7a,24,54),(0xc3d0eee3bd8a58b16a5c,26,29),(0x2bf24984064e4a134b328,26,36),(0x18554a3a2aac078ab482a,26,53),(0x2599a8d847cc1729ff8e0,26,54),(0x1796e6a2960902222e978,28,52),(0x5be8bc534fca4faf46f6,28,53),(0x13e673172c9d48182dd6c,28,56),(0x57dd72ebb21718eac290,29,29),(0x10f0357368b2b336df68e,29,44),(0x3b58199854b099082080a,29,49),(0x79cae7f8619c8b09c3f2,29,52),(0x1268884f89be211cc9ac2,30,58),(0x152cd1d9f934717b18526,31,44),(0xe87256025256d47f397a,31,52),(0x33f71f4f5a64e04d4ef8,31,53),(0x117ce53bd5bc7e8a9c654,31,56),(0x9ba7ff271213297a087e,32,43),(0x45c406c3473572216af84,33,36),(0x4354080a3a054094fb4,33,40),(0x18f76506f7dd67a9872a,35,40),(0x12be24b7f50f352a84ffe2,35,52),(0x434ef56aed7a2c2f5c430,35,58),(0xc3d7739071f5a6b6d296,36,40),(0x373d9ed22b5826edb52fc,36,43),(0xdaba28965f3e9295696b2,36,52),(0x2509b3c4b87982eea6037a,36,58),(0x1dacd64667d362cf586,40,40),(0x35abac05d25a558ed139,40,43),(0x144b04748b2e30974359,40,49),(0x40a93ca492aa48182c08,40,52),(0xc1dd58f6a546808be3d,40,55),(0x822341bb77ea191e3449,40,57),(0x6b2bea7efb59f6c68026,40,58),(0x19b1224fcbcaf7723b47,41,43),(0x22464d6974acbdfd210a,41,52),(0x2ce5cf60825322d13c36e,43,43),(0x4e00861212dde172a298d,43,53),(0xbaaf8ac9949c89b8c857d,44,53),(0x375d7859b0a8e0cd397c4,44,56),(0x62030de81f82143df5d40,46,58),(0x3b587df9ae0e548cca541,47,54),(0xd9accbd1d00156ce7907,48,52),(0xb918978fb976a24c2a4ff,48,58),(0x4ca8d45761fb231483b52,49,51),(0x83ffb7415188dc61281b0,49,54),(0x9200ebf7429903ab23ced,49,57),(0x1aabdd007224fbc6a8ee7,50,54),(0x160cddb71a07347279a4d,51,57),(0xfd03a3e60ff5b62625fe,51,58),(0x170165821d5feea12b5e5,52,54),(0x123c37029bb266bd00ac4,54,54),(0x5b4d23c9130ba5ce8abab,54,58),(0x2c5e16f4bdc6d377ce50d,57,58)]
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
theorem conclusion : AffineWireTree.Solves t5031 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5031

namespace W113Vega13.C00.N5032
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5032.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xdb15b80b3d1976c,0x1200100111100,[.raw 2 0x1fdf55f 30 0x463614341432232f462b021a0619061802130211040f1c0d018719012c02]⟩,⟨2,0x7fa1f7e293f722e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1a58ba0c7e212be,0x110101010120,[.raw 2 0x35ddddf 8 0x130020404013a02]⟩,⟨2,0x3130dccbc522e50,0x110101210100,[.raw 2 0x35ddddf 17 0x533052b0420021d0219020e0a0d013a02]⟩,⟨2,0x105f9a8f5bf65ea8,0x110101000120,[.raw 2 0x35ddfdf 8 0x13002013a020404]⟩,⟨2,0x1b495f19e413a0e,0x1001010111021,[.raw 2 0x1f7757d 8 0x13a020404013002]⟩,⟨2,0x3980523bd56df0a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2cbd05b82d51866,0x1110010200111,[.raw 2 0x15f7fd5 32 0x3c3a3c3678353c343c330530012902ac231621160e260d01820001b419013902]⟩,⟨2,0x3282f9f6604ceb6,0x1001010101021,[.raw 2 0x1f7777d 8 0x13a020130020404]⟩,⟨2,0x340a89c9c91ecac,0x1011011200011,[.raw 2 0x1d75ff5 12 0x12f012e012c020008012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5032.length) := [(0xd4c80136af05b48,3,13),(0x1057e7d3566b1a10,3,14),(0xdadc3828640d94,3,21),(0x3c6614ad4f6bbe4,3,31),(0xe188c002d991684,3,32),(0x1b378f8ff90a7efc,3,35),(0x166b10134e0f220,3,40),(0x13ec4079d5de19e,3,41),(0x8568ac028a47d7aa,3,44),(0x1e7b01a00ba016b2,3,48),(0x642bb9d68fa876e,4,40),(0x27a5e316eebb206e,10,52),(0x73873497827db5c,13,13),(0x57523f982083b7a,13,43),(0x1fea02b409fe86c4,13,58),(0x128f8ab1b57f51b8,14,29),(0x4bbb2138fec936a,14,50),(0x19a264c730c98962,14,53),(0x2d3020df146fc1e4,14,54),(0x14c3d8b27b0164ca,14,58),(0x24c61e5b88b4216,16,47),(0x927f00efc9444e8,22,22),(0x8b9ffecb297cb54,22,24),(0x71063f9bf397a36,22,52),(0x2e37987bcd4f62c0,22,56),(0x2a221630a3d0fac,24,29),(0x680337c3a774532,24,44),(0x9af8134f37cf09e,24,49),(0x55870e5c9d95828,24,51),(0x106d024f6ebef748,24,54),(0x1e8afb1168196856,25,47),(0x63cbc6b8c92eae,25,57),(0xa210c28bce78350,29,29),(0x1144d774141f46d0,29,33),(0x2a53c6983c59f286,29,49),(0x141b55efbdfb73ae,29,52),(0xa7f7bc513a0cde,29,55),(0x60d2cfc402a0c50c,29,56),(0x843707f9de6dee8,29,57),(0x30003c5ced16434,30,47),(0x50de5c95219ab5e,31,47),(0xc1ffa1995f9a752,32,47),(0x1f3ffa2120a16298,32,53),(0x10d79b939fad58c,32,58),(0x6f5f88a9b7f074,33,40),(0x1ef8d13e1b7b9818,33,47),(0x372f130f9a4fd26,33,53),(0x44b17996359ef12,33,54),(0x3f05453b6babc036,33,58),(0x2876521cc0fc6c28,35,43),(0x36303dd747b9173a,35,57),(0x2a4dab6a55c3cd5e,36,43),(0xb7c40e7847ec1a4,36,47),(0x3b8486f249a366aa,36,57),(0x4650d3995e4161,38,52),(0x3663a062217590,40,49),(0x3663a062217590,40,52),(0x1aca80fe8ec19dd,40,57),(0x1814ae7c72baa85,41,47),(0x18688d0c0ba1160f,43,43),(0x24974d4e027f766,43,46),(0x24bbe3e22b2007b1,43,53),(0x2047fca0ddd6a0a0,43,54),(0x17060e3291862c72,43,58),(0x5b5cf1c70c858ccf,44,52),(0x5f21350593ed410,46,57),(0x3da780a1668f71a,47,48),(0x4941ea64eef656f3,47,54),(0x12b80febd5a0ca12,49,51),(0x1dc8947d406c6479,49,54),(0x5bd7240ee922001b,49,58),(0x226c6661cd38f517,50,56),(0x223ff0e44ed3d1ac,51,52),(0x1cece63ebbe7975,51,56),(0x68b84371b1841615,52,54),(0xa2940df09475b65,52,56),(0x9439386c04cd854,53,56),(0x3fdd9fa41b94698a,54,57),(0x875cc5748f799304,56,56),(0x537327b65bf6170b,56,58),(0x296afe464876992e,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5032 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5032

namespace W113Vega13.C00.N5034
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5034
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5034.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xb1056153b9b3821ba50e,0x1200100111100,[.raw 2 0x1fdf55f 30 0x463614341432232f462b021a0619061802130211040f1c0d018719012c02]⟩,⟨2,0x449de0c26712f398d646,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xafda83b9edd271590f34,0x110101000120,[.raw 2 0x35ddfdf 8 0x130020138020704]⟩,⟨2,0x2a8db54ce53bf4ef5dda,0x110101011201,[.raw 2 0x35ddd7d 8 0x139020131020c04]⟩,⟨2,0x6746e99aaea83634768,0x1001010100210,[.raw 2 0x1f777f7 8 0x131020c04013902]⟩,⟨2,0x1beafa51a8dede06b1d0,0x1001010110021,[.raw 2 0x1f775fd 10 0x1380137013506012d02]⟩,⟨2,0x14e99907f65a47927fe6,0x101201011011,[.raw 2 0x377dd75 25 0x53805340a320a2c052b041d02180217020d0a030f15013302]⟩,⟨2,0x717bcdad97a5e7a0e1c,0x1011011200011,[.raw 2 0x1d75ff5 12 0x1380133012c020608012b02]⟩,⟨2,0x38f819141e3838a72a9a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5034.length) := [(0x122dd7c477750b1058898,3,13),(0xf6142e831864a72a5874,3,15),(0xb44ab5a0b564b4b0f058,3,22),(0x7bb8f313f6dda7f2b18,3,26),(0x1d67da18c96301acaff8,3,38),(0x154cec2e8d34760a765c,4,40),(0xd2c6cab30d2252d8670,13,13),(0xafaeb6dbadbe5284544,13,40),(0x4008915a3ad51b196b94,13,53),(0x19ab3dee6193915d1d4a0,13,56),(0x7d8c17d9f1c872b9318,14,22),(0x4632379f5d943c1f1e54,14,50),(0x6556907421b3e1f42bb8,14,51),(0x877fd396c7a775ce049a,14,53),(0xed245ef7f9fe93c32720,14,54),(0x91afc041ef0b3c2507f4,20,49),(0x1a9650a537af2b4e3348,22,22),(0x2c62721a0cfc858e3222,22,50),(0x18755317b334211103dc4,22,57),(0x147fd3d8868b9ca75188,23,29),(0x19d49f4aa8374187b79c,24,28),(0x2cf74f72635643960cc0,24,35),(0x133341e24199b84a62e,24,40),(0x18316b6cb65b4601bb92a,24,44),(0x3f428b428400aca0f610,24,45),(0x2dabd44ff7129d98572,24,48),(0x43770eec75d975a6faf2,24,50),(0x146cd0c04c80a20b9a2f4,24,51),(0x96aefdedf1717f5ca2d8,24,54),(0x2ffd59508d6af89214be,25,43),(0x61806eac9ad9a5251d1a,25,47),(0x3250f2b2f5e951e8785e,25,56),(0x4e5664ffbab63fa9ca18,26,54),(0xed5b93719976138ee966,26,56),(0x321f67fdb3618aa70e6c,28,47),(0x145e2f971a699649c8306,28,49),(0x15de0eaa40c03f29ed2b8,28,50),(0x31e2dbad697ad04bc14c,29,29),(0xfd02f6c97cb26bfdf0c,29,40),(0x64b97bdde220f919c232,29,48),(0x10b13c22f0d1dc9bfd2fe,29,49),(0x1233d18b492a499418daa,29,50),(0xcf7e644d151969ca520a,29,51),(0x4fbfd5bf245cc527567e,29,55),(0x23f0ab9d74a19e6dc1ce4,29,57),(0x8ad82e75d61043381112,31,53),(0x1b6ae9942179fbff68f2,31,57),(0x47cb61b9bf50167515ae4,32,36),(0xef715bdfc53a6d92518,32,40),(0xcf581ab27c0cf69d8248,32,47),(0x636e6f33001b70c50210,32,51),(0x586c28da2adde97ccf7c,32,52),(0x1279f7c9a823f0b2118de,32,56),(0x2bbed1d3690cf780832d4,35,43),(0x1c3c2c9a992f0de44838,35,52),(0x8eec1852d23d7885eda,38,50),(0x988987b3ab457d4f30f,38,56),(0x107c8759420a882de83f,40,47),(0x67107699b37b0e4db51,40,49),(0x1c5d39816070c85a7f35,40,55),(0x2892894f80ebd7bb7ecf,40,57),(0xabb292b394a0416ff42,41,47),(0x142cf0d942823093821bb,43,43),(0x2b1d96843405daada98a6,44,57),(0xa2f830f455e8f57fe929,46,47),(0x658473f7164d90ed807f,47,49),(0x625b476b23d3f04f9671,47,51),(0x3c06772dcc6eda8d483ed,47,54),(0x1e40b6cb906588e9c56cc,47,56),(0x1066b8c4f2fcb9d3fd09f,49,51),(0xd8149f4c40117aa3513e,49,54),(0x8b4ddc8608001edc9594,50,50),(0x13f87d854643b2a3560a6,50,54),(0x71dac6eb31a5826b42b8,51,51),(0xeb263eb5fe405d3280a0,51,57),(0xb3d8182ae093d3adf77a,52,52),(0x227920c5c0285ebef3db8,52,54),(0x284f3c060c6aa920132a,52,55),(0x40b7c9fa343f3e0f2c15,53,57),(0x722cf59b281dfed53d82,54,55),(0x16a42b168b6a404b74c7,54,57),(0x105c895c17de06afd1639,55,56),(0x762db96a01a46d02654,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5034 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5034

namespace W113Vega13.C00.N5035
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5035
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5035.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x7c72284c50a9b94e76d01c8a0920d28,0x1200100111100,[.raw 2 0x1fdf55f 30 0x463614341432232f462b021a0619061802130211040f1c0d018719012c02]⟩,⟨2,0x6aee5a2d5599604f8650fbb3be2546,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013902]⟩,⟨2,0x2523ee2fde7d7d42cac80c240a56518,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0201380137013506]⟩,⟨2,0x2c9fa2984ac354c1b5e3a429d579de6,0x110101010121,[.raw 2 0x35ddddd 19 0x533052b0421021d0219020e0a0d0139020304]⟩,⟨2,0x1873f3b18f3f314b369e17e5df53150,0x1001010111021,[.raw 2 0x1f7757d 8 0x138020704013002]⟩,⟨2,0x5128f59441dae12c6cf03e6e16250e,0x1001010110021,[.raw 2 0x1f775fd 10 0x1380137013506012d02]⟩,⟨2,0x6fbfd695f7b9d28ccbf9183c54439e,0x1001010200011,[.raw 2 0x1f77ff5 26 0x1390134012c06012a012901280127012614214620141a01af11]⟩,⟨2,0x4bdb7a4336d9a9f383093725048821a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5035.length) := [(0xdd2ad23c3ea7c9c61ca804d559c279c,0,24),(0x51d9bb0b3eb7bc45786823350bab80,3,14),(0x43cddac29fd36dbb8a39255aca80440,3,16),(0x44f7a175197a85ea72c7caa0d3938fc,3,31),(0x218d1919ce016aa240aa6802057a598,3,38),(0x25b318849d57ecd7ab69438925060c,3,39),(0x5265b8fd0845a17a67d8d8ceea4342,13,40),(0x558bdf79c53f098632b2e37cf7b546c,13,52),(0x73cb577f035791993965d2b1ad0be98,13,56),(0xb51e8412a8ee1c170705aba045cda0,14,29),(0x607895aae580dfa207881c5d2faf34,14,31),(0x6dd8694df820ee38b02dd79e47edb74,14,50),(0x159564e22dd9f46c281cff3287ba290,14,53),(0xf60921af4b1d3aeb9452220fa3ffe7c,14,57),(0x3f56ad3eb2425a0d074ce20661721a2,17,52),(0x18d2bc82ce362c4a742dfeb76f4b074,22,33),(0x28251c4a9f32afcfc27b4e2f4820df4,24,29),(0x14fe3decb9a9d3d6e117d0bc2ebaae,24,40),(0x1de4a424a9bf6076b49bb9d741359688,24,44),(0x1b122528f899b056f59241c054bd8b0,24,48),(0x12ab1aceb50637a1fc2a898b0e6957a,24,50),(0x49793a4f2806b7f2362c0995379b48a,24,51),(0x446cfb8ca80d4ce9595c09497b0cd3e,24,54),(0x118fd8819dba1840eadaf110557d3aac,24,57),(0xaa658dd863d64621196bfd82c42d492,25,47),(0x4612c9d2404ce8da7cc962af9856244,26,47),(0x54852edf11ea32abbcdd5ea5165a99e,26,52),(0x180127bf46246f53394e886cc24440,28,49),(0x22f48568eff890fcc9a8aaa7142c2d4,29,31),(0x4b05490c8925bc7a597f169a369c034,29,32),(0x643ca59368ffa87070ceb3988866b2c,29,33),(0x53ff59469a2d729e4e4a6c490f73e14,29,49),(0x30f4af9c39429a82d425ee1e4d3ec2a,29,50),(0x8d1f22acc1c42e4ae1fbf86611b23ae,29,55),(0x2b3848df1f426992acf720c57bd6742,30,47),(0x828b6777d4c7e9c95debb7cba571de,31,47),(0x1eb576804ad86447bab3e3ab97086e0,31,49),(0x67afdb376cdc610bda6842e3a8dad8,32,40),(0x12c3d209f9e25dd8e755aefea1a53f6,32,43),(0x71ae86aef461e093702718b775b29a6,32,50),(0x9a6edcbe451296eaf74d48ee01bc5ac,32,51),(0x41d0e09ce7c3de7b2bd9999525a86bc,32,52),(0x272fa4b76e9d2aeb22d62e032a98b24,32,54),(0xc06a5cd2cf6c6d1d28a4ae9e4df43e8,32,57),(0x1ae920eaa0c460f4acefeb0217688d8,33,40),(0x47ba193d535aa408db2af9218c6afb2,33,50),(0x5e4dd7e1f04e8f8ab9039e00b9cc2a8,33,51),(0xc43bca97407bc40d33e57ef5954070,33,54),(0x3345449a657f21b861a2efb9680e61a,35,47),(0x3fc3e260193cbf04d2a230053775f62,35,52),(0xbeb4847588822e5232035cc996749b,38,52),(0x1a0c6cbb0a734cdfa2df2946c763060,40,49),(0x30565e8ce67c81fd6cd5002af09660,42,49),(0x1474ebf05ea72b1421fed6aba618595e,43,47),(0x1a396de6c2209c8795e0d302a906a1e0,43,50),(0x157262a02010e79d9c1cc1474baa5cab,43,52),(0xdaa4a38fd3bcee198b9699b5961edea,43,55),(0xb6846fd63e3c7ec307c5370df737f18,43,56),(0xa5e4e9f063f5d074ef35d1cdb726bb7,44,44),(0xc3f407c52ea5a299908fb83b0ff23d8,45,49),(0xf38baf2c199a705b19d5f25d6eac07,47,50),(0x1657435905c7122eae28b1900bbaa7b2,47,52),(0x185aad0de2ccd69cb17db991214989f5,47,54),(0xc060fd9243fa8066330f24f98078fa2,47,57),(0x3a57e5f1670715ea22e57fbc2f3aa25,48,49),(0x64c6654507a94b4c83d7db81d64e987,49,50),(0x6b24e5c9eaa465688a008f7c4cd7a08,49,51),(0x4fb298b92f3b146208e56e400dab309,49,54),(0x15b8afb66f7855f1a7656959626a15ea,50,56),(0x1158e857d64869f6fd17e571e667b949,52,57),(0x68569ae99f39215170f731b517f0c68,54,55),(0x22f99b73add61afc96a2d765293a3f20,55,56),(0x13b40438282d0a727ed15fe757879578,55,57),(0x103d0840acb2360d670df9dd892d3445,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c1cb58a7f3d26ab0739b6a4d1bf1ac,![0,3,4,2,-3,2,-1,-1,-2,-2,-2,0,-4]),(0x1263ee82b7705a6003a4d36ba8c7c,![26,-16,18,-40,7,3,-3,-12,15,-21,-22,7,4]),(0x71897c1f5656608bed0520cdb030,![31,31,-32,-37,-35,-30,30,40,-35,38,-40,31,-33]),(0x132e8e0a472fc628c32e6238e8fd05c,![0,1,-4,0,3,3,-3,0,-4,-2,0,3,0]),(0x3f8e0aa172f98b0a0d4e3773f5db430,![3,2,2,1,-3,-1,-2,2,-3,0,1,0,4]),(0x156ad8a10d070f5917ff23b65fbd30,![14,21,-15,-40,-7,-22,13,5,-10,8,1,18,-14]),(0x122c39dc314a43cdd921d0de0fa1c6c,![3,-1,0,0,1,0,-1,4,2,-1,3,-1,-4]),(0x11dc421567d8a9aa116676e45b66be0,![1,-2,4,-1,-4,-2,1,1,2,2,1,0,2]),(0x18a9ebbed41659a280f6c420ef4f5c,![1,-40,-27,-6,6,17,9,18,-2,14,-6,-4,27])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 147
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5035 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5035

namespace W113Vega13.C00.N5039
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5039
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5039.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x79eb8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,75982,0x100100121100,[.raw 2 0x37df75f 8 0x12b020136020c04]⟩,⟨2,0x20a4a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,34371,0x1011011200011,[.raw 2 0x1d75ff5 34 0x3c23701c8337d2e082a072901fa24058a23501d321c50193216461507b619012b02]⟩,⟨2,0x31999,0x1000010101120,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,53396,0x101001210011,[.raw 2 0x377ddf5 29 0x53405320531052c052b1423041d02190212020d0f1501370133012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5039.length) := [(1373,0,0),(482,0,1),(2544,0,2),(1781,0,3),(492,0,4),(1190,0,5),(1238,0,6),(2415,0,7),(1852,0,8),(1929,0,9),(1819,0,10),(1554,0,11),(401,0,12),(881,1,1),(1584,1,2),(203,1,3),(1574,1,4),(1408,1,5),(1794,1,6),(565,1,7),(1860,1,8),(1189,1,9),(2059,1,10),(1100,1,11),(2705,1,12),(1211,2,2),(2385,2,3),(1361,2,4),(1131,2,5),(486,2,6),(2345,2,7),(442,2,8),(996,2,9),(1865,2,10),(2046,2,11),(613,2,12),(309,3,3),(208,3,4),(1314,3,5),(1995,3,6),(1694,3,7),(2865,3,8),(2351,3,9),(1848,3,10),(993,3,11),(1326,3,12),(0x25a2c,3,40),(0x1ad8b,3,50),(0x63fa69,3,51),(0x247bc9,3,57),(788,4,4),(1516,4,5),(1964,4,6),(534,4,7),(2189,4,8),(1397,4,9),(1775,4,10),(998,4,11),(2592,4,12),(810,5,5),(1778,5,6),(1278,5,7),(1755,5,8),(1695,5,9),(1231,5,10),(1318,5,11),(1684,5,12),(862,6,6),(1403,6,7),(1272,6,8),(1621,6,9),(787,6,10),(1532,6,11),(1459,6,12),(0x5fd27,6,49),(1114,7,7),(1929,7,8),(1977,7,9),(1694,7,10),(1521,7,11),(560,7,12),(350,8,8),(1504,8,9),(545,8,10),(1906,8,11),(749,8,12),(994,9,9),(754,9,10),(1601,9,11),(721,9,12),(43149,9,50),(971,10,10),(1891,10,11),(1244,10,12),(666,11,11),(1537,11,12),(1204,12,12),(29561,13,52),(0x19688,14,47),(0x5491b,14,49),(0x9a271,14,55),(70461,17,52),(0x27988,18,24),(0x119516,18,57),(0x6a88f,19,52),(0x36c43,20,52),(5366,21,49),(0x4f5f8,21,52),(0x49d59,22,50),(81025,23,49),(0x346df,24,29),(0x99666,24,34),(0x82beb,24,35),(13559,24,40),(0x280df,24,44),(0x84f20,24,49),(0x3ea57,24,50),(0x6a964,24,57),(0x34f1c,25,47),(0xd1a4a,28,50),(0x2f957,28,51),(0x5df8b,28,52),(30655,29,40),(0x32ed0,29,43),(0x6d848,29,50),(42505,29,51),(0xe271f,29,54),(0x7afa1,29,56),(0x3ee39,31,49),(0x4167d,31,50),(0x502ba,33,50),(0x148edd,34,43),(0x47c789,34,54),(0x30d15,34,56),(0x2e0470,35,43),(0x2c091,35,47),(0x137ca8,35,52),(0xaf0f2,35,57),(0x3a185,37,52),(20508,39,52),(11580,40,43),(66480,40,47),(0x1e707,40,54),(77377,40,56),(0x25bd5,43,47),(0x5e556,43,50),(0xd7823,43,51),(0x1d6c07,43,55),(0x59eec,47,51),(0xce24d,47,52),(0x1e5c32,47,57),(0x196ddc,48,49),(0x26df5,49,50),(0x5c92e,49,51),(0x2e3ae,49,52),(0x8b989,49,54),(0x130bb1,49,55),(48701,49,56),(0x7d8af,50,53),(0x136c92,50,54),(0xdfc79,50,56),(0xcc311,51,51),(0x93ab8,51,54),(0xa98ea,52,56),(0x2f6da8,54,55),(0xf8071,55,56),(0x153cfa,55,57),(0x953f3,56,57),(0xd5f66,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(726,![40,-27,36,14,-29,-10,-13,32,4,10,12,6,-35]),(73016,![2,3,-3,1,3,-3,-2,4,2,-2,-2,0,-2]),(96,![3,-8,6,-39,5,-20,2,-11,40,-5,23,-6,0]),(50806,![4,0,2,1,-1,-3,-4,3,2,0,1,2,-2]),(0x1bc95,![0,0,1,1,-1,-1,0,0,-2,2,-2,2,4]),(141,![5,25,-25,40,27,7,-14,8,-39,-13,-20,16,-12]),(680,![8,-27,-34,21,-9,14,26,13,28,40,-39,-7,-21])]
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
theorem conclusion : AffineWireTree.Solves t5039 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5039

namespace W113Vega13.C00.N5040
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5040.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x557ff,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2d773,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,616,0x1010110201100,[.raw 2 0x1dd7f5f 29 0x1370133012b06053405320531052c052b1423041d02190212020d0f15]⟩,⟨2,0x3d0df,0x1001010200110,[.raw 2 0x1f77fd7 16 0x131020c0401390137012b022402230a]⟩,⟨2,82110,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,60849,0x1002010100110,[.raw 2 0x1ff77d7 12 0x131020c0401390137012b06]⟩,⟨2,10572,0x110210001110,[.raw 2 0x35f7f57 14 0x1370135012b0601390134012e06]⟩,⟨2,17770,0x112101011001,[.raw 2 0x35ddd7d 12 0x1390137012b060131020c04]⟩,⟨2,41569,0x101001210011,[.raw 2 0x377ddf5 29 0x53405320531052c052b1423041d02190212020d0f1501370133012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5040.length) := [(8475,0,0),(16432,0,1),(18054,0,2),(18558,0,3),(16759,0,4),(17934,0,5),(17009,0,6),(17491,0,7),(16628,0,8),(17188,0,9),(18902,0,10),(19217,0,11),(18870,0,12),(8871,1,1),(17778,1,2),(18012,1,3),(17591,1,4),(17680,1,5),(17251,1,6),(17131,1,7),(17036,1,8),(17136,1,9),(18002,1,10),(18077,1,11),(18422,1,12),(9084,2,2),(17170,2,3),(17214,2,4),(17221,2,5),(17311,2,6),(17736,2,7),(17691,2,8),(17664,2,9),(17003,2,10),(17372,2,11),(16827,2,12),(8402,3,3),(17838,3,4),(17038,3,5),(17568,3,6),(17900,3,7),(18291,3,8),(17952,3,9),(16497,3,10),(16790,3,11),(16525,3,12),(0x10c8ff,3,34),(0x1f665,3,40),(0x20a233,3,51),(8916,4,4),(17726,4,5),(17630,4,6),(17214,4,7),(17284,4,8),(17304,4,9),(17936,4,10),(17651,4,11),(18177,4,12),(8767,5,5),(18099,5,6),(17555,5,7),(17877,5,8),(17718,5,9),(17121,5,10),(16554,5,11),(16688,5,12),(9200,6,6),(17124,6,7),(17385,6,8),(17333,6,9),(17939,6,10),(16740,6,11),(17301,6,12),(8804,7,7),(17263,7,8),(17456,7,9),(17916,7,10),(18357,7,11),(18103,7,12),(0x2481b,7,53),(8432,8,8),(17134,8,9),(18531,8,10),(18424,8,11),(18640,8,12),(8682,9,9),(18101,9,10),(18172,9,11),(18169,9,12),(8111,10,10),(16221,10,11),(15999,10,12),(8840,11,11),(16774,11,12),(8257,12,12),(0x1d7fb,12,43),(0x33ba5,13,55),(0x9fc4a,15,50),(0x3fb20,16,52),(0x5a173,18,43),(0x580f4,18,52),(0x31bd5,20,50),(0x222a4,22,43),(0x1a194,22,49),(43912,22,55),(0x3b8a5,23,50),(0x44f29,24,25),(66662,24,29),(0x200a52,24,34),(0x5854d,24,35),(0x707b3,24,36),(5654,24,40),(0x2cc0b,24,50),(0xa7021,24,55),(0x6a0d4,26,55),(0x1cfc2,27,50),(0x42c98,27,55),(0x43649,28,50),(13075,29,35),(0x2e29d,29,50),(38752,29,54),(0x243e5,30,50),(76894,31,50),(4735,32,40),(0x21ab3,32,49),(0x46622,33,49),(0x2a7698,34,43),(4304,34,47),(0x141f35,34,51),(0xbc5d1,34,52),(0x4aa6fa,34,54),(0xfd031,35,43),(0x3efbe1,35,52),(0x105972,36,52),(0x112d36,36,53),(0x182473,36,54),(0x3302f2,36,56),(430,40,40),(98752,40,43),(40478,40,47),(46284,40,51),(29950,40,52),(0x1f689,40,54),(70959,40,57),(14618,43,47),(0xf99b4,43,51),(0x5168d,43,57),(0x51b44,45,52),(0x49a2f,46,47),(0x29383,47,49),(0x6ca7e,47,52),(0x23036,48,49),(0x129d72,48,52),(94132,49,49),(0x1453fe,49,50),(0xc8b91,49,51),(0x53c7f,49,57),(541,50,51),(0xb74e5,50,52),(0x4485a,50,54),(0xd50fa,51,51),(0xca9a1,51,52),(0x5bd22,52,52),(0x3f55f,53,53),(0x91f2c,53,54),(0x6b772,53,55),(0x23a8a,54,55),(0xc2660,55,56),(0x7e884,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(764,![27,-40,30,0,-37,15,17,7,-7,2,15,-6,-33]),(8750,![3,0,1,0,-1,-2,-4,2,0,1,-1,4,1]),(828,![26,0,12,2,-12,-20,-36,19,3,8,-9,40,11]),(866,![37,20,-11,-29,12,-17,3,13,28,16,-40,-31,-39])]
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
theorem conclusion : AffineWireTree.Solves t5040 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5040

namespace W113Vega13.C00.N5041
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5041.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x58180,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,50333,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b0201af3803c23719334b2f032a0e29032804a623281d01d215281207cf17]⟩,⟨2,0x2b5ce,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,81316,0x100100121100,[.raw 2 0x37df75f 8 0x12b020136020c04]⟩,⟨2,0x3918c,0x1001010200110,[.raw 2 0x1f77fd7 38 0x131020c0403903802f73402de30012a01293f280c8e2303ea21142001961c0a160a120cc019]⟩,⟨2,16541,0x1011011200011,[.raw 2 0x1d75ff5 32 0x1af3803c23719334b2f032a0e29032804a623281d01d215281207cf17012b02]⟩,⟨2,16122,0x1011011020011,[.raw 2 0x1d75ff5 8 0x136020c04012b02]⟩,⟨2,63374,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5041.length) := [(50001,0,0),(99457,0,1),(0x18905,0,2),(0x186cc,0,3),(99558,0,4),(0x18782,0,5),(0x187f1,0,6),(0x18793,0,7),(0x1875d,0,8),(99866,0,9),(0x189e6,0,10),(99695,0,11),(99793,0,12),(50464,1,1),(99330,1,2),(0x186bd,1,3),(0x1898d,1,4),(0x186dd,1,5),(99904,1,6),(99632,1,7),(99406,1,8),(99801,1,9),(99429,1,10),(0x18700,1,11),(0x1896a,1,12),(50091,2,2),(0x186b1,2,3),(99676,2,4),(0x1873d,2,5),(0x18870,2,6),(0x18721,2,7),(0x18805,2,8),(0x188b1,2,9),(99887,2,10),(0x186c7,2,11),(99430,2,12),(50022,3,3),(0x186b0,3,4),(0x186bc,3,5),(0x186c5,3,6),(99988,3,7),(0x186d1,3,8),(0x186a9,3,9),(0x186bc,3,10),(0x186d4,3,11),(0x186a9,3,12),(20316,3,40),(0x940a7,3,53),(50245,4,4),(99938,4,5),(99805,4,6),(99794,4,7),(99636,4,8),(99758,4,9),(99740,4,10),(0x18714,4,11),(0x188ad,4,12),(49910,5,5),(99759,5,6),(0x18772,5,7),(0x1878d,5,8),(0x186eb,5,9),(0x18732,5,10),(0x18760,5,11),(99955,5,12),(49786,6,6),(0x18830,6,7),(0x1885c,6,8),(0x186b3,6,9),(0x1888b,6,10),(0x18726,6,11),(99856,6,12),(50028,7,7),(0x186ef,7,8),(0x1878b,7,9),(0x186f3,7,10),(99885,7,11),(99805,7,12),(50115,8,8),(0x1872e,8,9),(0x187e7,8,10),(99845,8,11),(99674,8,12),(49853,9,9),(0x189d4,9,10),(99752,9,11),(0x186bc,9,12),(0x1cd433,9,56),(49679,10,10),(0x18781,10,11),(99421,10,12),(49934,11,11),(0x1877b,11,12),(50247,12,12),(0x2ed66,13,24),(4549,13,29),(61017,13,49),(0x952f8,13,55),(41435,14,29),(0x54eb9,14,49),(84215,14,53),(0x42363,14,55),(0x30039,14,56),(49321,16,24),(38989,16,49),(0x89803,16,52),(44400,17,52),(0x1ef29,18,24),(0x68200,18,47),(0x39d22,18,52),(0x265f6,18,54),(0x20b44,19,24),(0x3c576,20,50),(34853,20,54),(0x26d16,21,47),(0x297b0,21,50),(0x678e6,21,52),(0x4a579,22,47),(0x1e842,22,50),(0x882ec,22,54),(54326,23,43),(0x42d99,23,47),(0x1f6af,23,50),(11050,24,32),(20032,24,33),(0x12f2a4,24,34),(0x9b722,24,35),(0x583e5,24,47),(0x7e46c,24,55),(0x640f3,24,56),(15968,25,49),(90450,26,49),(0x56620,26,50),(0x6dc1b,26,55),(0xa703c,27,43),(0x30a07,27,50),(0x98ec9,27,55),(0x38074,28,50),(37905,28,55),(31184,29,35),(77126,29,43),(0xa46d2,29,54),(8399,30,47),(0x31561,32,47),(0x3d542,32,50),(0x357da,32,56),(54193,34,54),(0x2bc0ed,35,47),(0xb8c18,35,49),(0x1e0447,35,52),(8305,38,43),(38290,38,55),(3273,39,47),(0x1921a,40,43),(0x1fd20,40,54),(15934,41,43),(62287,44,54),(98139,47,50),(70001,47,52),(0xc779c,47,56),(0xb4f01,49,50),(0x23972,49,51),(0xd4da8,49,56),(0x58753,50,56),(81778,51,52),(0x23aa6,52,52),(0xc2330,52,56),(0x80801,53,53),(0x23131,53,54),(8824,54,55),(0x1faced,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1758,![24,-40,26,0,-29,4,14,14,22,13,21,-6,-29]),(496,![20,15,6,0,1,-26,-40,19,19,5,1,19,-1]),(1446,![22,-5,-20,0,4,2,11,-6,1,27,-40,11,-11])]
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
theorem conclusion : AffineWireTree.Solves t5041 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5041

namespace W113Vega13.C00.N5044
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5044
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5044.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x57408fe63fff754e5530,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5a8e353de628fb5cb762,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x79c210632d4dc32660e,0x1000120101100,[.raw 2 0x1fdf75f 21 0x1390214360f2c142b021e021c021b021a0c0d2d11]⟩,⟨2,0x56680e67bdee6252484,0x100100121100,[.raw 2 0x37df75f 8 0x12b020136020c04]⟩,⟨2,0x1eba9c4d68323cf6600,0x1000120110100,[.raw 2 0x1fdf5df 14 0x13901370136020c08012c020304]⟩,⟨2,0x7ea340b44240a927158,0x110101011201,[.raw 2 0x35ddd7d 12 0x1380134012c060131020c04]⟩,⟨2,0x106abdbc247b29bb9c44,0x110101011200,[.raw 2 0x35ddd7f 12 0x1380201340131012c020c08]⟩,⟨2,0x12865357080db2d4b3f8,0x1001010100210,[.raw 2 0x1f777f7 12 0x131020c0401380134012c06]⟩,⟨2,0xd2473386247034632bc,0x1001010100211,[.raw 2 0x1f777f5 12 0x1340131012c020c08013802]⟩,⟨2,0x13fbb7a1cacf7c38339c,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5044.length) := [(0x2a81ea36ec4d6df70ed0,3,16),(0x195c79fcae2900e6705bc,3,26),(0xd1b73ba44f5239fda7c,3,40),(0x2e3b5b2ad67fea4e9fdc,3,41),(0x87adb8ef5e766a33c3c,13,40),(0x114d630dad2114805230,14,14),(0x311c6da5d2111b251a70,14,22),(0x3c5f238f4a47ea7692e,14,40),(0xc7db4af6ab18c1f8c7c,14,44),(0xd8574b7bb1f9399ebc,14,55),(0x5457197aec86d749d98e,15,57),(0x3c2887205bc56077f168,16,56),(0x42b83b2357935ef50d0,18,18),(0xae1e42212defa431aa0,18,24),(0x3ad8896f3897e07d5e8,19,49),(0x36054ab7bf2a9bed0f7c,20,49),(0x17e8f030975f2680c1e8,21,57),(0x2a4a2414e715e416d2b0,22,22),(0x69252644d92bddd0030,22,29),(0x2049ad91f63d82c2178,22,40),(0x708a2d0a43b3dcc9c7b8,22,50),(0x139ba30dde4203467ea8,22,55),(0x56b32fdf836b2d26360a,22,56),(0x3540fcb9f8f3237f4e82,22,57),(0xe8b5b36727a6e1e017a8,24,35),(0x455e61b03b076173ed36,24,57),(0x33bbc9805207ff6d0da,26,40),(0x20fbd3b2aa648f5bdb32,26,43),(0x3d51050371c00b6a1f66,26,57),(0x3c8e4d7ddd24a2f584f0,27,50),(0xdebae693d33df8953f8,28,28),(0x9e13404b613a52d96400,28,29),(0x9864ac2f24d5c802850,28,32),(0x5312571bbb642e93d138,28,47),(0x93ec50b3764b7dbfba94,28,49),(0x632cff50d773c51c564c,28,52),(0x131e756d3f5a21d4c410,28,54),(0x8f9b942cd682fddbc5c,29,50),(0xd5eb6f7659b32b9be3a,29,56),(0x598327999e31afba56a4,30,52),(0xb6063b900387db8fe0a,30,57),(0x5073d0ccbfdd00a66180,31,35),(0x16e051b1faea28f98f0,31,43),(0x257abf2574ed1b9f97a8,31,44),(0x12eff25641dcf7eb8d66,31,55),(0x24cef080ce0d80de3fa8,31,56),(0x9058831bc85d17bbca,31,57),(0xe8b5b36727a6e1e017a8,32,35),(0x1f30926805b89c199c,32,52),(0x16b688698dea89717a1c,32,54),(0x6bbdbd2e13ef38f58af2,32,57),(0xb9c881c62a2320b9719c,33,35),(0x823d033d49613d63698c,33,50),(0x3d2aa4325e03cd8ca56,35,38),(0x3044b1e04bb7f206979c,35,40),(0xef11812d3d89ab89edf2,35,55),(0x1a4e4d88632b0a6d25e1a,36,56),(0x144edbc927bb8f5356b8,38,50),(0x6b5f3ff5d74008d0,40,40),(0x122a8e2bf0bd1c02afb,40,44),(0x60b04210883f8141bf7,40,54),(0x1d9d265fbf3e2aa7430c,40,56),(0x2ca4f249feb83229c079,40,57),(0x9ffb626a4fcf90ce1a4,41,49),(0x48e9abd23cd256e55a4,41,52),(0x21a102a361761e81aa7,41,56),(0x484db46428c36db3242,42,49),(0x7c1888d5e6d3ad4feec,42,52),(0x51c16040c69b931d034,42,57),(0x3e56b5e97ca1eb2b8c50,45,56),(0x310517a2aba508303ca4,46,47),(0x523a7dff60b59d79f08c,46,49),(0x93c14c5b4a42a194e59b,46,56),(0x3456d9b45dbdb7fa8f8e,48,56),(0x37fb6efb8e3661652ade,49,49),(0x69dd491c46e3fc2fe26,49,51),(0x1e1c6fd6bf726245965,49,55),(0xcabd8827829d6150d2a,49,57),(0x27ff2f9fe2684d825210,51,51),(0x393b74866b973ad99048,52,52),(0x13974b3c2ac3930e8554,52,55)]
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
theorem conclusion : AffineWireTree.Solves t5044 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5044

namespace W113Vega13.C00.N5045
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5045
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5045.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2021db70d28aedc1a2e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x19df37e8be60aec46a8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x7911ef1d8498f8aeee,0x1020110101100,[.raw 2 0x1fd775f 8 0x133020304013902]⟩,⟨2,0xd3f875819b4d885d7c,0x110101010021,[.raw 2 0x35dddfd 12 0x1390224040131020c020306]⟩,⟨2,0x12d998e0b8df93d53e0,0x110101011200,[.raw 2 0x35ddd7f 12 0x1380201340131012c020c08]⟩,⟨2,0x27afe9e6f6a53aa69e,0x110101011021,[.raw 2 0x35ddd7d 12 0x13902240203060131020c04]⟩,⟨2,0x5c734f3b1b3afc699e,0x110101011201,[.raw 2 0x35ddd7d 12 0x1380134012c060131020c04]⟩,⟨2,0x10844cccf6146b80010,0x100100121100,[.raw 2 0x37df75f 8 0x12b020136020c04]⟩,⟨2,0x23a20b6e810017317e,0x100100120100,[.raw 2 0x37df7df 10 0x137020136020c020306]⟩,⟨2,0x21db81c57716feb6852,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c0401390224020306]⟩,⟨2,0x11bc735748a99dda7aa,0x121001010011,[.raw 2 0x377ddf5 8 0x139020133020304]⟩,⟨2,0x56cf61d1d6ef57b28a,0x1001010101120,[.raw 2 0x1f7775f 12 0x131020c0203060139022404]⟩,⟨2,0x77cacc2336c218b66,0x110110001120,[.raw 2 0x35d7f5f 12 0x13502030401390134012e06]⟩,⟨2,0x168ac9ea39bca83d92,0x101001210011,[.raw 2 0x377ddf5 33 0x1e3905370a340f320a31142c0f2b1e230a22021c0a1904130412371b0133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5045.length) := [(0xb2096a9fe43c0ad8b94,3,13),(0x45c1bf5d337c710bb68,3,26),(0x1480f92e40103fc2258,13,13),(0x2998151e21ee2ddb574,13,36),(0x2ce80f816bc0ccdafe,13,40),(0x4c00220a41d5f66be,14,40),(0xa243ef39280e52356,14,51),(0xb5af642626b7de2c54,14,53),(0x1f318d74f80556d6a0,15,50),(0x30208140bf4417948ea,16,52),(0x14e6648255ebd5a665a,18,52),(0x15b8d74ec0a22d376b6,19,52),(0xbda73329f2e00753e2,20,50),(0x21aa13ef9e7a57fe58,21,40),(0x14887a33729f1e62fe6,21,50),(0x15667cebaa5f7bd21fe,21,51),(0x1e3a541dad8b17c0700,22,22),(0x290751f8d320ff32,22,40),(0x717b3adf6bcc7bdac4,22,49),(0x6be6970afcf620e3dac,22,50),(0x37cea78a59acfff010c,22,51),(0x8e767935fd8759748,22,55),(0xf212ecbbb7fd88136,23,40),(0x75387c8cb42e8dea84,24,29),(0xb88973977829d72e86c,24,34),(0x29ff2b6531dac1495fc,24,35),(0xe0b1388e3a8eb59eae8,24,36),(0x23fdd97bd3d5abcb4a,24,40),(0x7161fb1d44f49a2f2,24,44),(0x1b698661f74d022220a,24,46),(0xc88b3a14a0d2a7306c,24,57),(0x6826b86230deb9da58,25,25),(0x1084379356f64f0dbfa,25,54),(0x228b8829ae1da7bcd72,25,55),(0x3a31832ad327881efe,26,40),(0xd6eb932ccc90143c48,27,50),(0x5e70fc977cf427870d6,28,49),(0x13f10d20de52be64a7e,28,51),(0xedd1c99022c9779b8c,29,29),(0x48b050adb461d77e42,29,40),(0x1cdccbed6f67df5ba7c,29,47),(0xe1992dc18b7dbbe4a,29,50),(0x4f0a82afb3794976dd4,29,54),(0x152e823526560cf3592,29,56),(0xaa08bf07b683d519e4,31,31),(0x1cdb48c16d6f7c280b8,31,44),(0xa0cf91181a49c0af12,31,52),(0x23bea40ce42f71b7558,31,55),(0xd03c2da29af98b7e66,32,49),(0x4c75fefe22b78f7cd2,32,50),(0x3fe9db449a6461b36d8,32,52),(0x4708a2e92aa9cc0998,33,40),(0x56f51312a6a24d88d44,33,50),(0x1b7107c6cc3c51f37e6,33,52),(0xf88c70048928607fce,34,56),(0xeeeeecfece228d88f2,35,38),(0x165b4d0d402ef04c48f4,35,51),(0x1671de5ea21374f47114,35,52),(0x17ce91670c8e92660eac,36,56),(0x9af6d12b29ad1dc41,38,40),(0x12ab7e82f80b466eb05,38,50),(0x42de4b96d79f92c3f,40,40),(0xbba0f38d010c2a9dcf,40,47),(0x983bb3865b8d74ba98,40,54),(0xbfd0f4a1d6a79495a8,41,50),(0x159054d0f949c54f82,42,51),(0x439e0da3fd6643596c,42,52),(0x6b6c7ad77b1a6e12a1,44,51),(0x5e2887052cf9c7efb13,44,53),(0x648fb5ba44fc502f65c,46,47),(0x778c1ce22f7073cfb00,46,49),(0x54f1fe4ba6a5dba457,46,56),(0x3aeebaa60feed7842a0,47,50),(0x263c3a416291abb07ac,48,51),(0x4dd430516c9acd9a83,49,49),(0x45ea5bdd33d8997a454,50,54),(0x703ce539e734df2fc0c,51,51),(0x46329717ecb5d1c706,54,54)]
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
theorem conclusion : AffineWireTree.Solves t5045 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5045

namespace W113Vega13.C00.N5046
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5046
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5046.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1c498,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4dfc5,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,45148,0x1200100110100,[.raw 2 0x1fdf5df 10 0x137020c04012c020304]⟩,⟨2,10424,0x100100210100,[.raw 2 0x37dfddf 27 0x1370205380a360a3405320a2e142d01280a2302190816020d1917]⟩,⟨2,53214,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,95248,0x100100120100,[.raw 2 0x37df7df 10 0x137020136020c020306]⟩,⟨2,46053,0x1010210100100,[.raw 2 0x1df77df 27 0x133020538053605340a32052c052b041d02180212020d14030f17]⟩,⟨2,0x30101,0x110201000110,[.raw 2 0x35fdfd7 27 0x130020f38053605350a34053201280221021d021a06180a031917]⟩,⟨2,32850,0x101201011011,[.raw 2 0x377dd75 27 0x538053605340a32052c052b041d02180212020d14030f17013302]⟩,⟨2,21463,0x1011011200011,[.raw 2 0x1d75ff5 29 0x3238143605340a300f2f052e282d0228142304191015040d4b19012b02]⟩,⟨2,62481,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13802012a012901280127012614214620141a01af11]⟩,⟨2,961,0x1001010201011,[.raw 2 0x1f77f75 30 0x1380203043c372333012a01260a2134200e1d0e190a15040e0a0d019b17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5046.length) := [(3749,0,0),(8175,0,1),(7446,0,2),(7878,0,3),(8237,0,4),(8277,0,5),(8163,0,6),(7649,0,7),(7552,0,8),(7450,0,9),(7620,0,10),(7655,0,11),(7844,0,12),(3723,1,1),(8333,1,2),(7829,1,3),(7400,1,4),(8056,1,5),(8042,1,6),(7712,1,7),(8189,1,8),(8581,1,9),(8003,1,10),(7852,1,11),(7375,1,12),(3591,2,2),(7842,2,3),(8353,2,4),(8317,2,5),(8443,2,6),(7505,2,7),(7346,2,8),(7410,2,9),(7598,2,10),(7755,2,11),(8050,2,12),(3961,3,3),(7925,3,4),(7941,3,5),(7915,3,6),(7919,3,7),(7928,3,8),(7924,3,9),(7890,3,10),(7909,3,11),(7932,3,12),(0x1608aa,3,33),(49033,3,38),(38054,3,41),(0x45b453,3,54),(3695,4,4),(7913,4,5),(7798,4,6),(7968,4,7),(8314,4,8),(8595,4,9),(8053,4,10),(7888,4,11),(7549,4,12),(3572,5,5),(7220,5,6),(8730,5,7),(8054,5,8),(7152,5,9),(8503,5,10),(8108,5,11),(8071,5,12),(3660,6,6),(8484,6,7),(8049,6,8),(7419,6,9),(8327,6,10),(8066,6,11),(7927,6,12),(3782,7,7),(7737,7,8),(7865,7,9),(7707,7,10),(7448,7,11),(7301,7,12),(3792,8,8),(7573,8,9),(7614,8,10),(7867,8,11),(8236,8,12),(3716,9,9),(7496,9,10),(8461,9,11),(9344,9,12),(0xfb9d2,9,50),(0x1990a6,9,56),(3898,10,10),(7453,10,11),(7330,10,12),(3941,11,11),(8087,11,12),(4140,12,12),(0x277847,12,47),(534,14,40),(75020,14,47),(0x5ca6f,14,56),(0x5200b,17,47),(0x52e09,17,56),(0x1b8f6,18,55),(0x1a6a2,20,50),(0x46814,21,47),(0x7c848,21,50),(36682,22,47),(91520,22,53),(79137,23,43),(46248,24,28),(0xb5de5,24,35),(36911,24,40),(0x23959,24,43),(0x4405d,24,50),(0x6d62c,24,56),(0x2f2f5,27,43),(0x1b47e,27,50),(0x6e117,28,50),(0x1aee5,28,52),(0x6d0b8,28,54),(0x3265d,28,55),(83248,29,32),(0x656eb,29,35),(0x49236,29,43),(0x3e4a1,29,50),(0x138c90,29,54),(0x19688,29,55),(0x2422a,31,43),(39206,32,40),(89183,32,43),(0x71bc2,32,47),(0x5d828,32,50),(0x19d25,32,51),(31310,32,52),(0xac7f5,32,56),(0x326d7,33,50),(0x18c7f,33,51),(0xc90f4,35,47),(0x14f505,35,49),(0x1a5efa,35,52),(0xeef9d,36,49),(62371,36,52),(76244,40,52),(60185,40,54),(0x1a8039,43,47),(0xa4ab3,43,51),(0x52a75,43,52),(0x87ae4,46,47),(0x8df91,47,49),(0x41bdd,47,51),(0x149715,47,52),(0x1036c7,48,52),(0x498ab,49,49),(0x1010db,49,50),(0x74b1a,49,51),(0x8d50e,49,54),(72674,49,56),(0x69d96,50,52),(0xc6e6e,50,55),(0x54a34,51,51),(0x308ef,51,52),(0x24bb1a,51,54),(0x32c8a8,52,56),(0x3b6af,53,53),(0x17637f,54,56),(0x19fbd,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1359,![28,-27,40,0,-33,-14,-16,14,28,35,19,5,-19]),(200,![7,-1,2,0,-1,15,9,17,-4,-36,23,-19,-40]),(114,![8,19,10,0,9,-40,-29,28,-1,-33,17,16,25])]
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
theorem conclusion : AffineWireTree.Solves t5046 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5046

namespace W113Vega13.C00.N5048
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5048.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x32416,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1b925,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1e811,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404012c02]⟩,⟨2,97423,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201360134012c06]⟩,⟨2,0x3225b,0x1001010200110,[.raw 2 0x1f77fd7 16 0x131020c040135012c012b0224020a0a]⟩,⟨2,47886,0x110102000110,[.raw 2 0x35dffd7 8 0x130020135020704]⟩,⟨2,81613,0x1010110201100,[.raw 2 0x1dd7f5f 29 0x13302030405350534053205310a2c0a2b1423041d02190213020d1417]⟩,⟨2,43277,0x1001010111201,[.raw 2 0x1f7757d 10 0x1360134012c06013002]⟩,⟨2,30907,0x110101211001,[.raw 2 0x35ddd7d 16 0x135012c012b0224020a0a0131020c04]⟩,⟨2,49767,0x101001211011,[.raw 2 0x377dd75 29 0xf3541320f2c0f2b0228782314221a1d161a0419020d1e035019013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5048.length) := [(17136,0,0),(34714,0,1),(34050,0,2),(33874,0,3),(34119,0,4),(33263,0,5),(33694,0,6),(33567,0,7),(33355,0,8),(33364,0,9),(33983,0,10),(33625,0,11),(34760,0,12),(0xbcd3d,0,44),(0x6f27a,0,52),(16913,1,1),(34338,1,2),(33498,1,3),(33395,1,4),(33803,1,5),(33906,1,6),(32819,1,7),(33881,1,8),(33696,1,9),(34479,1,10),(33135,1,11),(34014,1,12),(16986,2,2),(33556,2,3),(34061,2,4),(33723,2,5),(33748,2,6),(33269,2,7),(33442,2,8),(33405,2,9),(34001,2,10),(33543,2,11),(34491,2,12),(0xc6ea3,2,50),(17553,3,3),(33819,3,4),(32961,3,5),(33569,3,6),(35069,3,7),(33730,3,8),(34147,3,9),(33658,3,10),(34362,3,11),(34097,3,12),(0xe3a79,3,13),(0xc4e51,3,24),(0xc3fa3,3,29),(0x15162b,3,32),(0x64351,3,44),(0x15405f,3,49),(0x87864,3,51),(0x8cf91,3,54),(16707,4,4),(33929,4,5),(33881,4,6),(33725,4,7),(33785,4,8),(33839,4,9),(33888,4,10),(33862,4,11),(33376,4,12),(17293,5,5),(33911,5,6),(33479,5,7),(33439,5,8),(33356,5,9),(33422,5,10),(34131,5,11),(33302,5,12),(16913,6,6),(33667,6,7),(33759,6,8),(33706,6,9),(33701,6,10),(33783,6,11),(33748,6,12),(17693,7,7),(33590,7,8),(34200,7,9),(33380,7,10),(34891,7,11),(33548,7,12),(17541,8,8),(34607,8,9),(33916,8,10),(32698,8,11),(33596,8,12),(17263,9,9),(33659,9,10),(33322,9,11),(33684,9,12),(17020,10,10),(33208,10,11),(34299,10,12),(17729,11,11),(33482,11,12),(17058,12,12),(0x215fb,12,13),(38879,12,33),(0x1648c7,12,43),(0xafd49,12,53),(0x6e5c1,12,54),(63221,13,13),(0x6fbb8,13,53),(0x2e43f,14,36),(0x3dd48,14,50),(78033,15,50),(24405,22,33),(3010,22,43),(0xaa624,24,36),(5775,24,40),(0x8333a,24,53),(0x3f85c,26,50),(54581,29,29),(0xef1f1,29,36),(15814,29,40),(0x8d866,29,43),(0x8b297,29,49),(0x1ff3c,29,51),(0x5cfa8,29,53),(19064,31,40),(0x38119,31,51),(17423,32,40),(0x610d5,32,51),(0xc790b,33,34),(16273,33,40),(0x70609,33,50),(0x12dac0,34,49),(0x1c5a42,34,52),(0x6d4a1d,34,54),(0x2cbcd5,35,50),(0x18e5c2,35,52),(0x2e1706,36,43),(98116,36,47),(0x10fe32,36,48),(0xe79c7,36,49),(0x4f43d,36,50),(0x12db43,36,52),(0x2b1f36,36,53),(0x17a146,36,54),(53648,40,43),(16377,40,49),(1003,40,53),(0x50dfd,43,52),(0x1033d8,43,53),(0xafd1e,44,52),(0xd374f,46,54),(0x2f118,47,50),(0xc5a4b,47,51),(0x527d3,47,53),(0xa29d7,48,50),(0x317b2,49,49),(0xfb99c,49,50),(0x8c152,49,51),(0x8fbaa,50,50),(0x94fdc,50,52),(0x7e51e,50,54),(28022,51,51),(0x74ed9,51,52),(35625,51,53),(0xc6f09,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(613,![36,-40,22,6,-38,9,8,-7,4,10,20,0,-31]),(35897,![1,0,1,-2,0,2,0,-1,-4,-3,0,3,0]),(24,![12,5,13,-15,2,20,3,-10,-40,-33,-2,27,4]),(59902,![3,2,2,4,0,-4,-1,2,-1,0,1,0,4]),(469,![35,17,19,40,-4,-40,-9,17,-15,-3,14,2,35]),(325,![14,26,16,-25,-2,-2,2,-40,11,-5,17,-37,12])]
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
theorem conclusion : AffineWireTree.Solves t5048 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5048

namespace W113Vega13.C00.N5049
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5049.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x202afa44d4dfa4711b732,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8d622ada7ad3e481bb3e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xce366e101d43a4cfb78,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b0219360f2e012804200a190a160a150414040d0a0a4115]⟩,⟨2,0x369290e9433d09cb8b2,0x110101010021,[.raw 2 0x35dddfd 12 0x1360204040131020c020306]⟩,⟨2,0x4d43ba9309c6270c8030,0x110101011021,[.raw 2 0x35ddd7d 12 0x13602040203060131020c04]⟩,⟨2,0x9900aea2c307d1e061be,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x5e4158639b8bc0615494,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x187be07a0fed7f58af80a,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0xd5703b3b136e3bad8660,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c0401360204020306]⟩,⟨2,0x54ceadbb1f1c93df38c,0x1011011200011,[.raw 2 0x1d75ff5 25 0x19360f2e012804200a190a160a150414040d0a0a4115012b02]⟩,⟨2,0x269b6e4273dc78a2ea4,0x1001012111001,[.raw 2 0x1f7757d 8 0x135020704013002]⟩,⟨2,0x91d7f3ea8baa6838868,0x101201010011,[.raw 2 0x377ddf5 27 0xa360535053405320531052c052b021d0418040d0a150133020304]⟩,⟨2,0x24c26877f2b6d7b8320e,0x1001001210011,[.raw 2 0x1f7ddf5 29 0xa360f35053405320f310a2f02190213060d14130133012c012b020308]⟩,⟨2,0x2eb505e8bfb83ea1e8ca,0x1001011200011,[.raw 2 0x1f75ff5 12 0x134012e012c06012b020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5049.length) := [(0xa412f957a8bf945eb5690,3,13),(0xdd8c133ec8656b7cbd70,3,32),(0xa3f9b7bf244cd85a66d74,3,33),(0x9d89dee383a61f17e0e8,3,38),(0x10c1fe471f399aee81f8c,13,13),(0x23356e608f4cb1c54fa8,13,20),(0x560574cc28d523ada09c,13,22),(0x8d58aa4466125870cbd8,13,29),(0x1a44d0c9c8f694ab0f56,13,40),(0x47bf6fb1a8109eedb776,13,50),(0x99b11f5c54d43d919900,14,14),(0x8d07e46f60420c0cc1a4,14,31),(0x6dfb600b7c44654c610,14,40),(0x2656a2e8768bbe3c015cc,14,50),(0xef0db38d733aff6cccb2,14,51),(0xb30ef78cc3c90ed5b970,14,52),(0x12327c1b68515c8452f0,14,54),(0x247b05cb38e84c890869e,15,47),(0x318e3608e7c5c440cac,15,50),(0xab25fa1a918c94111686,16,43),(0xc6e539782b59c3368034,17,50),(0xbf1a55a49c6dd81c6a5e,17,51),(0x82fa96a28407be0d6,18,43),(0xb2990e80c9c7620ee344,19,53),(0xd8d1266388582f67361e,20,53),(0x80f69f4600aee4026d36,21,49),(0x163eeca3a666ff9988244,21,53),(0xb5539bcc1b6d7cd9b844,22,31),(0xb94a82e199faeb8be,22,49),(0xd41dfe76848e0ec18896,22,51),(0x9a221586635d3001356,24,39),(0x5f9f8a5689782a58ba62,24,40),(0x12c62f4e98ad195f7e918,24,45),(0xfd28e5cd462d2b42cab6,24,46),(0x12519e32fe7290c9e35da,24,47),(0x1208b96a7edaa9b354868,24,54),(0xc4474b9e3dea20d338f0,25,29),(0x389a536d0dd07b35637a,25,43),(0xb22752e7c92491676f22,25,47),(0xe9916aa884e01d00b6b0,26,35),(0xf118394d482da6d62160,26,47),(0x2c98efdcb41e514150aae,26,50),(0xabf61f6db096afc799aa,27,51),(0x8b5706966223817149a0,28,49),(0x3a14c35d1e4bb69f3122,28,53),(0x6063b8f84d4e0c4cce0,29,40),(0x1073867aa202431fc509a,29,50),(0x185639d6fa59876ff7656,30,49),(0x1ed938e5b97aa9f569fc,31,47),(0x581e77426d655dbbb2d0,32,32),(0x2073ef7cf130bed759f98,32,36),(0x22469624674567d10e9c,32,40),(0x17d58717b62e4ec884134,32,43),(0x176d77f9a24efe176cd52,32,47),(0x45bbb85da0efbef36f324,32,49),(0xbde925c92e2d47bb812a,32,50),(0x1807154dbf16148cc4de0,32,53),(0x29faaeabbf96a61f0d18e,32,54),(0x34c111682e2c31dfa252,33,40),(0xe82f843daa4c42b12340,33,46),(0x940d060e4d763108313a,33,50),(0x6b2acd896b7e5b8d9e38,33,51),(0x8c29c1acd7f174a0c4db2,33,54),(0x145eac2d6f336be5fa180c,35,52),(0x1e43e7d6515931f3c8e2,38,50),(0x9d3dfb7db7fe0eec2a9,38,51),(0xf79b86430e0a3ac6f32,39,49),(0x183ea55ff82887aa550b,40,43),(0x1a2a6b0983e68baa766c,40,44),(0x4c97af9bdf527add81d,40,49),(0x1467ac599f207866b483,42,51),(0x74bd05aeb7967459b5c,42,53),(0x5e7ec72bb429958c75f6,43,43),(0x1140b2bf95a134a6ed406,44,44),(0x1a0fd7655a713fb1e8869,47,50),(0x283e5cd0b370cbbf49dd4,50,52),(0x4f1e2c8363ae1598f7ad,51,52),(0x94674c16de8868287976,52,52)]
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
theorem conclusion : AffineWireTree.Solves t5049 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5049

namespace W113Vega13.C00.N5055
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5055
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5055.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x18011a7770141f6787eda2,0x110101011200,[.raw 2 0x35ddd7f 10 0x137020131020c020006]⟩,⟨2,0x1c7d5386029e43e90cbcb4,0x110101011201,[.raw 2 0x35ddd7d 10 0x1370200040131020c04]⟩,⟨2,0x14a4f705b9ed9bce2255de,0x100100211100,[.raw 2 0x37dfd5f 37 0x12b0201c8394b36643302de30322e4b2c012a132864240196233c1d02a21901f01605bc1b]⟩,⟨2,0x8a491a5511ebf1ab96626,0x110100201100,[.raw 2 0x35dff5f 24 0x139022204012a01290128012701261421141a461901af11]⟩,⟨2,0x174214bcaa5e8f00da4f36,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2c6def2b9899cc4282c33c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1a2c0aa2ed79019083e8ac,0x110101001200,[.raw 2 0x35ddf7f 17 0x139020533052b021d041a0219020e0a0d]⟩,⟨2,0x1d4011da574a3a02f9dbbc,0x110102001100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩,⟨2,0xa072f7a59a40fe473ea86,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x13302030405320531052b1423041d02190212020d0a000f13]⟩,⟨2,0x37f1d7d409f777bd1e800,0x1200100111101,[.raw 2 0x1fdf55d 10 0x12b020c020006013402]⟩,⟨2,0x14fc5f621f05d2a72a5b4,0x110101010200,[.raw 2 0x35dddff 12 0x138020131020c0203020008]⟩,⟨2,0x4c5756c51a49124eb21afa,0x1001010200110,[.raw 2 0x1f77fd7 31 0x131020c040a390531052f052b01281e2428230421061d0219140314001e19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5055.length) := [(0x9570e7c78825fe35ec63a4,0,15),(0x15d2278a4905ece6907444,0,27),(0x7a3b25acd728d6a1901640,0,31),(0x2c018886ce7845930b16,0,42),(0x70847e3e859e773a1f74f8,3,13),(0x1f7fda1ec77d38c96911100,3,24),(0x141f7203859b6bf814d90c,13,13),(0x2a7c88c08346cc2ce3de8,13,31),(0x315a2f0e70dbb019a7a70,13,40),(0x215f9a908bbd850135b97c,13,44),(0x78f3f7ad55791b16130ca6,13,50),(0x14d551a427fae01c0355b2,13,52),(0x596223f2b5234f1bebc14c,13,54),(0x606ed3e6f95c233566caa,14,54),(0x2e3260c38d80eb223285d4,16,24),(0x3e60d4e9acd729273fe1c,16,29),(0x365dfa0ad883526e6ca88,16,49),(0x162793db723d070696708,18,18),(0x4500bad813c40c17250d4,18,34),(0xb939c41ec2d62d11af868,18,47),(0x165aa7aa14e82f433f4cba,18,51),(0x3bc1c6fe9c40d3ea16a1a8,19,43),(0xc6c96d419b1b0ebaeac2c,20,29),(0x25f780c9b1b29a663eb9f4,20,49),(0x2c922d4e9a59d5c6e992c2,20,54),(0x514412178eef2eb4ef0374,21,36),(0xa47051018f0ce7b0a8d22,21,51),(0xd3385efae0cdae30b0f70,22,22),(0x2b32f14d411542fdbad53c,22,49),(0x31701823c36730f22291d0,22,51),(0x4ed37a5af2a5c4e55deb5e,22,57),(0x49061d27de7da1789ddd5c,23,29),(0x73e7c1fb3aea47fefb728,23,34),(0x2a7be24f906194436a0580,23,51),(0x5a9c262535faca660ae0a8,24,25),(0x14fcc6be54324f4ce716670,24,34),(0x3b325296ab4aa6cc5e8ac,24,35),(0x397cc37c8c3f994b97878,24,40),(0x19b008590e21ed60d0361e,24,44),(0x4c7dfbd026bc598fd82bbc,24,50),(0xa62d7f8a7068024e0bbb1e,24,52),(0xaeffd2a6a6c0b8f9dabdc,24,54),(0x2f7b1c72a7e3de5abff6f0,25,25),(0x130696babd8dd03bf77e68,25,29),(0x1e6258e6c8fbc215fb9be,25,40),(0x49a0dac1fcb9baf837541a,25,51),(0xca172ff1769aba33b8c5c,26,29),(0x150779c8a994b1642affd8,26,40),(0x653b82e8e6011e8e925a18,26,43),(0x5d10f23f37fe3dcf408b74,26,44),(0xd6c0d647f9f6ebf18062ac,26,54),(0x1bbc1846fc115024363fa4,27,54),(0x9063ed1644c87258f8384,29,29),(0x7800d8b9448c2e0a9263a,29,40),(0x13cdb86f5f03d36fa4f52,29,50),(0x7f98a5b41309f82b6095f2,29,52),(0x1638dd5cebfdc37912f782,29,54),(0x1ec7d4edb3456effb2bfe6,30,43),(0xc26b04824969c9226e2e6,30,49),(0x26e651d2153944a946574,31,31),(0x5185ec10435337c46f46e8,31,44),(0x2245621c30be595db427c,32,43),(0x8c986bfd2937c12952764e,32,57),(0xd188bb0816683cf9805840,33,36),(0x23f592c4fb6c1386561e46,33,43),(0x981b131e90e951e1cdcde,34,42),(0x1eb40118b2fb7ffdeca3ac,35,40),(0x381332274cfa1a417c55be,36,38),(0x5170f26299cc830f10044,36,42),(0x5a0b9e6c7705595118401,38,57),(0x9ac1476af0b179c1aaa0f,39,54),(0x29513781e3acdca67fb92,39,57),(0x11ddd9c790671e5c8bedd,40,40),(0x28be6a4e2cf38008c4f75,40,47),(0x16ce82197e2dfb0b8b833b,40,56),(0x1ebf345bd7213490cd9869,40,57),(0xaff2cd7f08de4c26d2e30,42,57),(0x4e63d5b511649047768bc8,43,43),(0x549ed58e6f3e8baa63df3b,50,56),(0x74cb354bd46e59fd033daf,52,52)]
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
theorem conclusion : AffineWireTree.Solves t5055 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5055

namespace W113Vega13.C00.N5056
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5056
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5056.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x172b6cf9e194048296,0x110101000120,[.raw 2 0x35ddfdf 8 0x130020139020304]⟩,⟨2,0x193996b32bef4d5e6,0x110101001120,[.raw 2 0x35ddf5f 6 0x12d02013902]⟩,⟨2,0x41fce70a1301bc1b2,0x110101011201,[.raw 2 0x35ddd7d 10 0x1370200040131020c04]⟩,⟨2,0x6d23bce53a15afb86,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb1d2278d55da4ae5c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5213cff9dc89d035a,0x110101010201,[.raw 2 0x35dddfd 12 0x1380200040131020c020306]⟩,⟨2,0xc541d01954ebd1e3a,0x1001010100210,[.raw 2 0x1f777f7 10 0x131020c040137020004]⟩,⟨2,0x3f7a7b6be09d854c,0x1010200110,[.raw 2 0x3f77fd7 29 0x131020f3605330a300a2f0228142432230c2106190612140c14003219]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5056.length) := [(0x2337da784128c25828,0,15),(0x224915995e36358b90,0,22),(0x1c23b09be7b9f1cf98,0,31),(0x6468a92e9834fde334,0,43),(0xa2ec16eaf1ce1723b0,0,44),(0xe69937a84a060ee45c,0,51),(0x32feb11cddd71297ce,0,56),(0xff40ce162f5c04a14,3,13),(0xbc3f11510594a85f0,3,33),(0x10e93dfc04a41a50d6,3,43),(0x4df0d297fc5ec5cf0c,3,52),(0xc7612f2b4fe8e95712,3,53),(0x34c0ec12a498ca62ec,12,43),(0x93fb4920dab45c4bc,13,13),(0xa11018e59343491d4,13,36),(0x30b6ff81795a0828c,14,29),(0xfd89fb7f1bdd53b5a,14,43),(0x19222eda36df3cd87c,14,54),(0x186d4c374ebcbde5c,18,24),(0x1caffa42c7d925d50,18,36),(0xf98845a2e195e79b4,18,43),(0x15dad67aa83c6d5490,18,47),(0x7d6eed53b1b3c9d78,18,51),(0x566d9107855140c8,21,40),(0x578512760dd6a41d4,22,29),(0x15349aacdabbcf7ea8,22,49),(0x1962af8b68a12f61ae,22,54),(0x75c20617be425b0c,23,40),(0x250ec1ae04e0e33540,24,35),(0x352023d8ab5d2f130,24,40),(0x111d67fe7e4b21a940,24,44),(0x2b179a940946b0adfe,24,49),(0xba09d084cf9900e42,24,50),(0x1209027e49c712f848,24,52),(0x2ab413fc34140042e0,24,54),(0x9a5ea6b2cea5ff76e,24,56),(0x16dfe071623c57556,25,40),(0x1bbdabc3f79f527120,26,43),(0x11d3299ce6eaf5c48,27,40),(0x41441a29a75113e7c,27,54),(0x265fc95378ae90870,29,29),(0x6f0b4e3930d2915a,29,40),(0x109950cd22c09c3664,29,44),(0x12b5fba87cb79c89fc,29,49),(0x41a7df9c546dfab348,29,50),(0xfbe865ef072dba6b2,29,51),(0x1c58048219b1b2924,29,52),(0x27ab4e17eecdbd3824,29,56),(0x1c9e4a7bc8d7e58aa,31,54),(0x2f73eaf794f26d088,32,40),(0xfb88b65d48374e134,32,54),(0x59dcd7802b883b82,33,40),(0xa238f1ec88b587530,33,43),(0x58f90ca8a56907d1d4,34,55),(0x4da8277ff6a8ec7390,35,36),(0x4da7798e710e079064,35,43),(0xb5dbbb1ae5a7654ce,35,47),(0x33fd39c3403b7c3658,36,50),(0x13d45825917bbab839e,36,55),(0xd901cb0d4dd11ea488,36,56),(0x34a6913e702492d8a,38,54),(0x5f47d70749cbe81,40,42),(0x3d916abaa3afb4793,40,48),(0x2b2097210f41fae1b,40,49),(0x88acab4d534fa73c,40,51),(0x1059adb7261a0b2c5,40,56),(0x17ec957f81ca9a6996,43,50),(0x1fee8f66ac72e49df,43,55),(0x1df1f098731298f724,44,44),(0x3357a836a6a9d6ed18,44,55),(0x25ea92e7ecc24764ec,47,47),(0x102482cabc03227833,47,57),(0x51ca541e2c326a35be,49,49),(0x3aee2f8082c86653f4,49,50),(0x62e5472b7cb9bb22f4,49,51),(0x32b26130ec056a67d9,49,54),(0x88681eb3e1451436f8,49,56),(0x1b2083e30bdc4a465d,50,50),(0x63ee83cf3ea972925e,50,51),(0x231165b9ac66a02cf4,50,54),(0x2e35f9eb095c032a51,51,51),(0x22848f3e1bddb05299,51,54),(0x22fbfa0a25420a7a3c,51,56)]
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
theorem conclusion : AffineWireTree.Solves t5056 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5056

namespace W113Vega13.C00.N5057
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5057
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5057.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xcc9264e5cd69417a4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1b4ba3f3d7d724fed4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x312a3debd4d20d245c,0x110101000120,[.raw 2 0x35ddfdf 8 0x130020138020404]⟩,⟨2,0xf0e3fc2b073622288,0x110101011201,[.raw 2 0x35ddd7d 10 0x1370200040131020c04]⟩,⟨2,0x12fafcce1ff39ab064,0x1001010100210,[.raw 2 0x1f777f7 10 0x131020c040137020004]⟩,⟨2,0x399310fe336bd97e0,0x1010200110,[.raw 2 0x3f77fd7 29 0x131020f360a300f2f02281e2432230a2106190612020e0a0c14003219]⟩,⟨2,0x168946c27e02cc424,0x1011011200011,[.raw 2 0x1d75ff5 10 0x12e020a020006012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5057.length) := [(0x38e3be67b9e6a60418,0,22),(0x1c2ce4e54a4bc4ed40,0,27),(0x21bb77606f145c92d8,0,31),(0xfadccae45012be398c,0,43),(0x19ba115bda61dac545c,0,44),(0xc115bed9e10abe0914,0,49),(0x1e715138b3d36dd3906,0,51),(0x560cc8b22b18b36bd8,3,52),(0x4af83c1c16c7bc20f4,3,56),(0x73479e3e72803426ca,12,43),(0x105c53fc32d0db82a0,13,13),(0x827d4afecdb138f90,13,36),(0x6cdf6affa81deded84,13,56),(0x2b51d35c3f9117368,14,24),(0x7ee15e1c34e283bac,14,29),(0x24c17daf6dc8a2259e,14,43),(0x22335fd81e492d2d6,14,51),(0x40e8cd9b658098dbea,14,54),(0x646d826d52c586004,14,56),(0x1574732de908e7a966,15,43),(0x61c5ba0e88713c4490,15,55),(0xf809856df104c164,17,40),(0x313f6c27a37bf1ba8,17,54),(0x3af9c04d24a270fa4a,18,43),(0x367973eda04df288d0,18,47),(0x111df8828359c7622,21,40),(0x374034098fbad7858,22,49),(0x32e14c1f4d8c09c212,22,54),(0x12fe555f1aaf24fb2,23,40),(0x9e0d8af9bb71ce088,23,54),(0xc3f46213b507b3de0,24,28),(0x433c448352c956f5c8,24,35),(0x147f1cddfc5437a3c,24,40),(0xff5b8c2e43b743894,24,49),(0xab7649f962216c690,24,50),(0x3a2a15b9e6db759f7c,24,51),(0x3c1eb6329456745d00,24,52),(0x4ea5648d2e4e25dbba,24,54),(0x2073c7c92c4a43722,25,40),(0x488b46185f0eaf42a,25,43),(0x205c4d783f29b55220,26,43),(0x11d1b7ae53459e1f88,26,56),(0x1f13e01bc42243b66,27,40),(0x5ad71109fbdd32fe8,28,51),(0x124fed555d802c84f4,29,29),(0xcd419fb621584e83e,29,44),(0xbec58214d3236f16e,29,49),(0x73d720a74551a83758,29,50),(0x69c54ba02db2ae7fe0,29,51),(0xeb30621d5e6b40852,29,52),(0xabed0f97fd6e0f9afe,29,55),(0xb155684c01ab4c08c,31,43),(0x186e80529f94e7808c,31,55),(0x2706718546ebc617a,32,40),(0xc4f2d652e851bc514,33,43),(0x154f79dd1494e7ded40,35,36),(0x1199366b9dbe880c284,35,47),(0x8efa5b6e2d2d1b7dd2,35,54),(0x9572ded7ce56c3d6b8,35,56),(0x19d5db45945c822d324,36,55),(0x7bca699b94a18909,38,54),(0x58a0fe06416815e80,40,48),(0x97c161a6a22ba2812,40,49),(0x18c93cb3afa4c9b64,40,50),(0x3232c9bc0c897299,40,51),(0xbb849939d5efbd19,40,53),(0x39b93689e548f8d0,40,55),(0x8ad713ec67074968,41,55),(0xcf24029d505d9aa56,43,47),(0x4cfb5b66cb904eb158,44,44),(0x40494554cb725632c,47,47),(0x121a0e9e0e5467e2390,49,49),(0x4dddeb7b4626a49774,49,50),(0x2e24329463607c5b91,49,51),(0xad50e2ed35dadfe1e6,49,54),(0x66bb79e28660bb89b4,50,50),(0xfb9e9a194fab41c2f8,50,51),(0x455167124fa581fcd6,50,54),(0x85787926854513098,50,56),(0xa42b4c6479382df87f,51,51),(0x5b6510b058baa0c1c2,51,54),(0x35d2e2c1d5cbfdd763,51,55),(0x4b3d0c6bd45212f4e,52,55),(0xcea0beae483815f240,53,55),(0x1a5617afa9c17fc4e9c,55,56)]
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
theorem conclusion : AffineWireTree.Solves t5057 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5057

namespace W113Vega13.C00.N5060
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5060
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5060.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x582b0fcdb9d4cf1945e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404012c02]⟩,⟨2,0x207a72812e20c6d82e4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x25247ac9e40c3165568,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x5272e0c630c32a30d4c,0x110101000120,[.raw 2 0x35ddfdf 10 0x1300201370204020306]⟩,⟨2,0x25feaf5a40b0d25d77e,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b020137012f012c020608]⟩,⟨2,0x8e1fa9d067ee8f7e610,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x96144ad29eef47e6da2,0x1001010111200,[.raw 2 0x1f7757f 8 0x139020130020004]⟩,⟨2,0x2e08c95fa53a7e5cc08,0x1001010111201,[.raw 2 0x1f7757d 8 0x139020004013002]⟩,⟨2,0x7d8c7c5307981ecfa80,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020137020404]⟩,⟨2,0x2d1179a47776320e18,0x110101000210,[.raw 2 0x35ddff7 8 0x130020139020004]⟩,⟨2,0x21a007db195795f368c,0x110101010120,[.raw 2 0x35ddddf 25 0x5350a30052f052b0221021d02190218020d0f130137020304]⟩,⟨2,0x1804b4b5c63abd9a070,0x1001010100021,[.raw 2 0x1f777fd 17 0x137020536053404210220021902180a0d]⟩,⟨2,0x4f28d7f18bea89b04b0,0x1010010200110,[.raw 2 0x1df7fd7 23 0x1370135012f060531052c052b0221021c021704120f0f]⟩,⟨2,0x1ba9fd0e3e3684f15d0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x65f777edb014e8ee018,0x111021000011,[.raw 2 0x357dff5 8 0x12c020139022404]⟩,⟨2,0x136f7809c1a1fc0a45a,0x1011011200011,[.raw 2 0x1d75ff5 12 0x137012f012c020608012b02]⟩,⟨2,0x4bbbfbdbbf5869b9a0e,0x1010200110,[.raw 2 0x3f77fd7 31 0x131020f380a370a360a320f301e2f0328142432231021081902150a12411b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5060.length) := [(0xf9573b961e346b8b908,0,14),(0xc14c23f59521baec994,0,27),(0x83df51622b1c74ff76c,0,28),(0x534f596e2c3c5a6bcf6,0,40),(0x30bc41e6cd3f685cda98,0,43),(0x78ab8811cee3844cb69e,0,51),(0x4cf8ad571afe2adea228,3,32),(0x315d8fe719af41462688,3,47),(0x2dbe9fb18fcb192d78,14,29),(0x12c71af6a0caafb0c66,14,40),(0x42db0c9b604a28beb8e,14,50),(0x19a63171320112f596bc,14,55),(0x755e934d521e7fcc6ce,14,56),(0x7e9f650b117db445f20,15,47),(0x2a294e7d4eb2f2dfa38,18,18),(0x4c5f305653b9a5e5df0,18,43),(0x324e88bae93cf7be226,21,49),(0x16da382cb0a3e3ce6e0,22,24),(0xcd8cd95679ab82d6ab4,22,31),(0x36bf9fb49fb3fbdcaf2,22,43),(0x10a3464af4d2aa78d28,22,50),(0x65b8efbd2584460e874,22,51),(0x49aaad2a9f2acb3e5a6,22,53),(0xb69d9ddff7c1d791f4c,22,56),(0x43575d3bdac966809a,23,40),(0x10935fd6d5f59ac5674c,23,52),(0x3f479df0d5df4ad58ac,24,24),(0x2da3bb7f80aa22a2404,24,28),(0xa35da10e05e19ec3592,24,47),(0x8281bdb048200f9a6fc,24,50),(0x90c7766495b7e8470a4,24,54),(0x17ab26a3f8e55b3d02a4,25,35),(0x2474085680c4c34d008a,25,47),(0x9abd782af0a9bdb3120,25,52),(0x99217307e3cde3fc4d4,25,55),(0xb13d44f3c0276b0664c,26,47),(0x1fe1fc1c9c7c62cff90,27,49),(0xc48b30b32dd225b70bc,27,50),(0x29f0d29ecbee39827088,28,51),(0x17443ed1626c78421e6,29,40),(0x1513ea235ebd989123c4,29,46),(0x25ba24686defb0afc1a,29,51),(0x15e7e643dbcb1962b406,29,57),(0xb7e216d80c7c5bea660,31,50),(0xe4ff468e158215c182,31,51),(0x94b2ccc236d8a17f6,32,40),(0x156d45f120dcdc2894e6,32,43),(0x417c408b1f69465e328,32,55),(0x14e318a68e88ca46654,33,40),(0x173cc1bab328dc2b1b2c,33,54),(0xb37da3be310746655d8,33,55),(0x181526d4ecf49adb1f,40,40),(0x29171179d027b60b8a7,40,50),(0x21a9b8268002cce6fb1,40,53),(0x5d9ee624ab9bdcd1003,40,57),(0x23326aaf9308a04f2c9,42,50),(0x16fcfad7ec778e35a362,43,43),(0x55dbc866b432c8c604c,43,47),(0x3aa984e08ec6892ec66,43,57),(0x1e9f09b7920925248058,47,47),(0x42f71ad66f5e4a41ac01,47,52),(0xc8268c2b4e03f7ede4b,47,54),(0xfdf85b8e8ff5c58db22,49,49),(0x42b747ae43a57b06fc53,50,51),(0xcbaebd0c9ffed1d095d,50,54),(0x2b5e657f43ae80cd1c8,50,56),(0x5c0a8363f90d574bcff2,51,51),(0x56521d518ea9a0d409f,52,52),(0x3c4e73a8f3b690756bf6,52,53),(0x7db676b8bb33aecc36b,52,57),(0x35d13b734c535c3430fd,53,54),(0x15e113ee3559230b68aa,54,56),(0x41709886699b87204ae2,54,57),(0xc3d933ad8f3c12513d24,55,57),(0x3f67d1c8eb02859e110a,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5060 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5060

namespace W113Vega13.C00.N5061
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5061
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5061.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x5c3dffa50c8,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x13d0f8dd8afa,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b02373937370f360f3437320f2e052801271616320e3c0d02a217]⟩,⟨2,0xd7ba29e616,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020137020404]⟩,⟨2,0x6d0c87a4528,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x224fc851c39,0x1001010101120,[.raw 2 0x1f7775f 12 0x131020c0203060139020404]⟩,⟨2,0xb48f54f8d99,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c0401390204020306]⟩,⟨2,0xf1ecfd21c70,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x1940b0cc112,0x110101010120,[.raw 2 0x35ddddf 25 0x5350a30052f052b0221021d02190218020d0f130137020304]⟩,⟨2,0x1c0c56a83f2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xa11d8742e16,0x1211011000011,[.raw 2 0x1d75ff5 28 0x373937370f360f3437320f2e052801271616320e3c0d02a217012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5061.length) := [(0x1c66f5ec3420,0,22),(0x12a476dc43544,0,35),(0x68d68314c5fe,0,49),(0x8031ce5e053a,0,51),(0x2c82a6981c,2,40),(0x1019b7765432e,2,50),(0x726d1579bc98,2,51),(0x3412910d63bc,2,55),(0x2ae5321c2338,3,13),(0x98192d54f18,3,14),(0xe6f39b1c996,3,21),(0xab766e29d66,3,22),(0x1dbd8e5b750c,3,26),(0x58e3233b3f08,3,33),(0x6f3ec734628,3,38),(0x2f042b1bd7f4,3,47),(0x1a9b55698cd6,3,53),(0x943d3c1039f3,3,56),(0x4f7ae70df5c8,9,23),(0x148ad2921528,9,50),(0xb5cf3b97494,12,14),(0x485032b472cc,12,24),(0x2dc6029b53c,12,29),(0x8f4795e1cd0,13,13),(0x508a5393bb4,13,29),(0x4635d79df44,14,14),(0xfbfc6f4308,14,40),(0x7c757524a6,14,50),(0xe83cbf97d44,14,51),(0x9f5a355ebee,14,52),(0x5f5ed3971b2,14,54),(0xe410a408112,14,56),(0x11c1809c197e,14,57),(0x12e8ad02fcbc,18,35),(0x154e47ad228,22,22),(0xff1cf83eb42,22,51),(0x12df56d18d1c,22,53),(0xa1b7bbcf962,23,52),(0x51e88c369482,24,35),(0x44c2aa17ed3,24,40),(0xb8a28b5d7ff,24,46),(0x2339d322e0e,24,47),(0xa8ab49199a4,24,50),(0x208930cc83e4,24,51),(0x22dd3f02bccf,24,52),(0xc80f54f0718,24,53),(0x15a5a472d161,24,54),(0x43e4f7f2b04,25,29),(0x11db5b070114,25,47),(0xef26b8e8872,26,50),(0x9fe2023c26a,29,50),(0x9886f494574,32,32),(0x1b13b822c3b0,32,35),(0x2591d6e608,32,40),(0xa1b7bbcf962,32,43),(0xbcc092db74e,32,49),(0x18355f978cd4,32,51),(0x21e3b0df4584,32,57),(0x2f842637c8c,33,40),(0x10d8bffb2f72,33,54),(0x3de827fb57a,33,56),(0x314c9388a44e,33,57),(0x6e027b6f8718,35,35),(0x4723e2f00954,35,50),(0x584eb3672,40,47),(0x39a38e835962,43,47),(0x1944b5586f75,43,49),(0xcff2af1d6b0,46,47),(0x97473b9ebc3,47,47),(0x1aa78f394396,47,49),(0x22ffbf7be6c5,47,52),(0x3937834228b,47,53),(0xf4438d533a2,47,55),(0x187b202a7f84,49,49),(0x3534d6b852f0,52,52),(0x26d431d69328,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5061 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5061

namespace W113Vega13.C00.N5062
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5062
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5062.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x16a291e91d276dbc672ba35f18df2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5e12a9ce856fe32a4b0dd1650423,0x110101011120,[.raw 2 0x35ddd5f 17 0x536053404210220021902180a0d013702]⟩,⟨2,0xc814d1ea6cc9c20e85e2e12c082,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4d852de2a95ad42b7a1614374e40,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020137020a020606]⟩,⟨2,0xf3d2223507f256075f8b3a03783f,0x110101000120,[.raw 2 0x35ddfdf 10 0x1300201370204020306]⟩,⟨2,0x2700f0ac42a1baad08bfa7074843,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020137020404]⟩,⟨2,0x3cb86c73b796d0eb2eaeb47d4d54,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x8e2cd424ea0f291b4b711967b485,0x110101010120,[.raw 2 0x35ddddf 25 0x5350a30052f052b0221021d02190218020d0f130137020304]⟩,⟨2,0x5bea84d1470996b8712c54308338,0x1110012000111,[.raw 2 0x15f7fd5 10 0x135020c020006013802]⟩,⟨2,0xbaab786f3faad06e417f6edefed2,0x1001010111021,[.raw 2 0x1f7757d 10 0x1370204020306013002]⟩,⟨2,0x3fe0b90287fbc1b2e807e7a4c3fa,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x9b5f8c39e7b467b88227ddfe89fa,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3cb60f840c921417204ca0b26ae8,0x1011011200011,[.raw 2 0x1d75ff5 10 0x137020a020606012b02]⟩,⟨2,0x578c51ba59fd65f05b33cf0a3048,0x1110010200110,[.raw 2 0x15f7fd7 29 0x37371e3637350533192f1e2b01293c230a0f0a0e020d55170138020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5062.length) := [(0x24682dca384aa899bf5213a0b8498,0,15),(0x2b25dd1b28894456101d1b5d896f8,0,26),(0x942b0aaaa82f2082200eabff7f058,0,29),(0x109f71fe90c91d0879bbb0b5df008,2,43),(0x1707ac09fe651965a93c3d46b16096,2,54),(0x65daf8bec084d79750109d27359f4,3,13),(0x28435faab05bf390cd34e28ea87e0,3,14),(0x5d23465819be8033189387ec90dc4,3,33),(0x11836d136bb6b4232da721275dbc,3,40),(0x66d1f272bd9dea76b7526d43e2c92,3,53),(0x2d1ec874637a4dcba9b7efaa54c7e,4,55),(0xc2746c8148d695725dfc3283334,13,40),(0xad722da717da0f3854d295ee2970,13,55),(0x579fc836d91fb32426b920ca6b9e,13,56),(0xadd393eb4fadb4b432897b2a5cb0,14,29),(0x12df32e5c6b8a1951dd1d654fa0fc,14,36),(0x746ddf2272d46995a933039370952,14,55),(0xc3cd18707ff994eb771fb52c592e,16,47),(0x4463fc787faf3df13797ba708654,17,43),(0x16e3da7bc5783ab124853dacf89b8,18,43),(0x1eafbb1dd18ad4670d7592d6c44fc,18,47),(0x93e36ba2dd12c503cf05e0bf8140,22,24),(0x4a94976a40cb344dc5127ed58a4,22,40),(0x1dc35fffe9fcd496c20616063bb38,22,53),(0x10b390d8613e0a3f276c5027bba14,23,47),(0x38eae0d5982c27aac2b3094bcdac,24,29),(0x82100bff825b8e3e09ce14e35994,24,33),(0xa1715712461ff31b79b348b717c,24,34),(0x3a1fb29bf4111f10b0a69a2cc2268,24,35),(0x158701b804032393e94eaba4d63c,24,40),(0x111601f99bee7c280de1bcaed4570,24,44),(0x1eeabc68dd65b9a9ab9aceb405066,24,52),(0x10442ef6d272ef739052df529ffa6,24,54),(0xf6280ae8e5097db66fe37484de7c,24,55),(0x10a819303b17c454cc86180b8f5fa,25,47),(0x31de6f9704ce2c2bbb9712bba8e,25,56),(0x39dd51624a84b9dec18b169a35e,26,40),(0x316db08376128205a54dc724c6b8,29,29),(0xc3e89a749d35997ae5521ed2f884,29,33),(0x76d685aa66f0a32b17f8dcbc3078,29,43),(0xd5b7053834e8f70375f2a96f6a68,29,50),(0x68cc301b7a8bc0cc3d4975bed1a3c,29,53),(0x200ed199b1915cc516caa29113cfe,29,56),(0x118023247d7c31d6b8c091d3b914,31,53),(0xdafd77d75b486953a4255d18df80,32,54),(0x2d6219c6fe83e0bf7b3a87d928de,33,40),(0xe0985b997ef61c15bd83fa9a6676,33,44),(0x22844b4146a236cacbf5a9beaeb0e,33,51),(0x1a6d8cd9da9b82ef49a751c2ac66c,33,52),(0x1780614a7d8862606ed7252e8a1ba,33,54),(0x30b97d9b96c79fd2a892810688b26,36,47),(0x4177b7b87c096fb3c1048bd51ca0e,36,49),(0x359809e9f7c73eb9df319df4ea44,40,47),(0x6b539d6167a3bf0394f8a81c77a,40,52),(0x318831033837547e753d46a5774b,40,53),(0x1f3d70aa9692bb44a20fc93d4728,40,56),(0x38e56aa66b9d98f81423e3695dfb8,43,43),(0x37ef1e379e6e36ceb7e6d63fee9ba,43,47),(0x345a372629787171af78dbf634f42,43,48),(0x21ab001ef1a94c5ed12fce92982d6,43,56),(0x4e833e356fa98771f5ecf779e96a,46,47),(0x5e4fb3f0c2096e24d3cb279763b28,47,47),(0x45c2fe5c2c28b8769ef92f2961256,47,50),(0xcf6eab84cc1d4a6a7dd4f0908035,47,51),(0xada2d750c62c8df82c8ebcdb8f305,47,55),(0x542d860ea90639eb43c23f2999ee5,51,53),(0x2499de3a115f586a09911b04e307b,52,53),(0x50bea420c804ab205cb722a4b86cc,53,54),(0x959c41a0ca51a5b69cd8664cdf025,55,56),(0x26db5083a68dc362aa8065588c988,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xc678586087d8174e99a0c7cedd70,![0,2,-3,3,3,3,0,-1,-4,-2,0,-1,0]),(0x294eeac158a1d016f539a8470e0,![0,16,-26,1,40,2,-20,-7,-26,2,-25,9,34]),(0x2a5e9383a7cdee3fc2d4e252fb8,![4,19,38,33,-39,23,-36,27,-40,-8,-10,-8,13]),(0x5eaec16cb15af86b99f23940300,![1,-4,-3,4,0,3,1,1,0,1,2,-2,2]),(0x11e9d8c9fe3da47f30472748fc0,![3,-5,7,1,-14,-5,-28,36,24,8,40,2,-38]),(0x3742a8cb4621dd994b5e93fde51c,![1,-1,-1,1,1,3,0,4,-3,-2,-1,-1,-1]),(0x6ba62ac0da85201db7968e15684c,![1,1,4,-2,-1,0,-4,1,-1,-1,-1,0,3])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5062 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5062

namespace W113Vega13.C00.N5065
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5065
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5065.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x260dc,0x1000120101100,[.raw 2 0x1fdf75f 21 0x1380205360534052c0221021d021a020f020d0f11]⟩,⟨2,0x4dc27,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,62022,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,98286,0x1001010200110,[.raw 2 0x1f77fd7 14 0x131020c04013702240223020308]⟩,⟨2,0x19415,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138020404012c02]⟩,⟨2,46299,0x110102001110,[.raw 2 0x35dff57 8 0x12d020136020c04]⟩,⟨2,78817,0x110101210001,[.raw 2 0x35dddfd 14 0x13702240223060131020c020306]⟩,⟨2,66913,0x110101211001,[.raw 2 0x35ddd7d 14 0x137022402230203080131020c04]⟩,⟨2,69848,0x111021010011,[.raw 2 0x357ddf5 21 0x5360534052c0221021d021a020f020d0f11013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5065.length) := [(0x64db9b,0,0),(24527,0,1),(24019,0,2),(24420,0,3),(24899,0,4),(24039,0,5),(24453,0,6),(24304,0,7),(24683,0,8),(24539,0,9),(23947,0,10),(24355,0,11),(0x1e586e,0,12),(63005,0,40),(0xafbde,0,47),(0x104685,0,50),(0x376cc4,0,53),(0x39f183,0,55),(12004,1,1),(24782,1,2),(24402,1,3),(23962,1,4),(24880,1,5),(24512,1,6),(24713,1,7),(23776,1,8),(23858,1,9),(25050,1,10),(24772,1,11),(24055,1,12),(12184,2,2),(24360,2,3),(24900,2,4),(24653,2,5),(24350,2,6),(24325,2,7),(23679,2,8),(24304,2,9),(23706,2,10),(24556,2,11),(24947,2,12),(12198,3,3),(24424,3,4),(24382,3,5),(24421,3,6),(24427,3,7),(24408,3,8),(24413,3,9),(24410,3,10),(24409,3,11),(24408,3,12),(0x30792,3,13),(0x10093a,3,15),(0x651a3,3,18),(0x3780a,3,19),(0x44e90,3,23),(0xd5109,3,24),(0xd4370,3,26),(0x1f75d,3,29),(0x7642f,3,36),(0xa91dd,3,55),(11660,4,4),(24851,4,5),(24284,4,6),(24363,4,7),(24691,4,8),(24678,4,9),(25498,4,10),(24204,4,11),(23185,4,12),(12340,5,5),(24472,5,6),(24377,5,7),(23305,5,8),(23866,5,9),(23912,5,10),(24784,5,11),(24951,5,12),(12105,6,6),(24063,6,7),(24784,6,8),(25014,6,9),(24294,6,10),(24058,6,11),(24145,6,12),(12001,7,7),(24919,7,8),(25213,7,9),(23975,7,10),(23849,7,11),(24286,7,12),(12832,8,8),(24128,8,9),(24716,8,10),(24464,8,11),(24735,8,12),(11488,9,9),(24946,9,10),(25206,9,11),(24903,9,12),(11520,10,10),(24146,10,11),(25453,10,12),(11978,11,11),(24027,11,12),(11520,12,12),(52946,14,50),(0x27e18,16,50),(74881,18,43),(0x2ada3,18,47),(0x3ec27,18,54),(0x4136d,20,50),(0x23d68,24,29),(0x127a87,24,35),(0x5af26,24,36),(0x54d3f,25,43),(47944,25,54),(0x44a30,26,29),(0x26662,26,34),(0x104e51,26,56),(0x3eea2,27,50),(0x803e3,28,47),(92213,28,53),(0x11f39e,29,43),(0xce557,29,47),(0x65a50,29,49),(0x6524d,29,50),(99406,29,53),(0x9c010,29,54),(0x295f3,31,50),(0x7f30e,32,56),(0x20c0ed,33,35),(12497,33,40),(0x53afa,33,50),(0x2e838,34,47),(0x132e11,34,54),(0x27eb17,35,43),(0x89faa,35,54),(6461,35,56),(0x3f136,36,43),(0x230784,36,47),(0x530ca,36,50),(0xa50ff,36,54),(0x1d4164,36,55),(0x29856,36,56),(22516,40,43),(35268,40,53),(4044,40,54),(88507,40,55),(2046,41,47),(39114,42,47),(0x5f57a,43,43),(0x1f2afa,43,56),(0x43860,44,47),(83065,46,47),(0xe2fce,46,54),(0x25a3a,47,49),(0x1bae6b,47,56),(0x54f90,48,50),(38410,49,49),(0x1fe6ab,49,56),(74797,50,51),(0x1845a0,50,55),(0x796d7,50,56),(0x531f2,53,55),(80030,53,56),(0x49f7d,54,56),(0x139884,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1217,![16,-16,17,0,-37,16,-3,2,5,5,38,-4,-40]),(1109,![5,-17,0,0,4,-9,17,23,-13,-40,19,24,10]),(1425,![8,-14,-18,0,2,-26,4,8,40,6,6,-7,2])]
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
theorem conclusion : AffineWireTree.Solves t5065 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5065

namespace W113Vega13.C00.N5066
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5066
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5066.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x35dc7,0x110101011021,[.raw 2 0x35ddd7d 12 0x13802240203060131020c04]⟩,⟨2,93461,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x350e0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,64858,0x1020110101100,[.raw 2 0x1fd775f 8 0x133020304013802]⟩,⟨2,0x203c2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,19071,0x110102000110,[.raw 2 0x35dffd7 10 0x130020136020c020306]⟩,⟨2,34083,0x110102001110,[.raw 2 0x35dff57 8 0x12d020136020c04]⟩,⟨2,0x2d60e,0x1001010101120,[.raw 2 0x1f7775f 12 0x131020c0203060138022404]⟩,⟨2,32697,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5066.length) := [(5617,0,0),(11254,0,1),(11330,0,2),(11258,0,3),(11112,0,4),(11137,0,5),(11178,0,6),(11198,0,7),(11208,0,8),(11262,0,9),(11373,0,10),(11320,0,11),(0x18cbaf,0,12),(0xcec7d,0,14),(0x47ce4a,0,35),(0x88964,0,43),(0x10aea8,0,47),(0x362cb,0,48),(0x1ebad,0,49),(0x13ba52,0,53),(0x62d3e,0,54),(0x3760f,0,56),(5622,1,1),(11064,1,2),(11101,1,3),(11333,1,4),(11048,1,5),(11198,1,6),(11478,1,7),(11177,1,8),(11284,1,9),(11211,1,10),(11288,1,11),(11355,1,12),(5645,2,2),(11137,2,3),(10871,2,4),(11254,2,5),(11174,2,6),(11268,2,7),(11086,2,8),(11641,2,9),(11493,2,10),(11378,2,11),(11297,2,12),(0x92244,2,50),(0x930de8,3,3),(11396,3,4),(11415,3,5),(11143,3,6),(11117,3,7),(11243,3,8),(11104,3,9),(11202,3,10),(11303,3,11),(0x17ec06,3,12),(0x3efd2e,3,34),(0x3d18b2,3,35),(0x71cd1a,3,36),(41107,3,40),(0x6e787,3,52),(0x275027,3,56),(5999,4,4),(11351,4,5),(11287,4,6),(11219,4,7),(11433,4,8),(10588,4,9),(10674,4,10),(10929,4,11),(11436,4,12),(6034,5,5),(11316,5,6),(10648,5,7),(11163,5,8),(11012,5,9),(10379,5,10),(11062,5,11),(11793,5,12),(5742,6,6),(11072,6,7),(11385,6,8),(11166,6,9),(11131,6,10),(10802,6,11),(11015,6,12),(5832,7,7),(11247,7,8),(11182,7,9),(11609,7,10),(11406,7,11),(10939,7,12),(5720,8,8),(11106,8,9),(11342,8,10),(10877,8,11),(10948,8,12),(5823,9,9),(11793,9,10),(11322,9,11),(10799,9,12),(6342,10,10),(11319,10,11),(10182,10,12),(6086,11,11),(11587,11,12),(6051,12,12),(0x1998f1,12,47),(0x17236f,12,51),(17322,13,40),(86182,14,22),(2744,14,40),(0x2247b,14,50),(0x9c07e,15,50),(46451,17,50),(82391,18,47),(27727,18,53),(0x2e9f1,18,54),(0x6ec35,21,50),(0x2a152,22,24),(0x391eb,22,43),(10389,22,50),(0x99790,22,51),(51207,22,53),(0x2e3c2,24,29),(0x16e706,24,35),(0x155aa7,24,36),(76352,24,40),(73756,24,46),(0x485ad,24,50),(0x24b26,24,51),(77057,27,50),(0x1d145,29,53),(0x26b76,29,54),(0x46c26,29,55),(0x21f8b,32,50),(0x10be01,33,36),(31817,33,40),(0x1c0cd0,34,43),(0x2be361,34,47),(0x24e219,34,54),(1538,35,43),(0x61157,35,47),(0x3648a1,35,51),(0xfbd62,35,54),(0x90ee4,36,47),(0xb7314,36,53),(0x72d99,36,54),(0x474bff,36,55),(36734,40,43),(37644,40,47),(30278,40,53),(15405,40,55),(0x37124,43,47),(0x146834,43,50),(0x60dcf,46,47),(0x2f88e,46,53),(0x33295,46,54),(0xf73d8,47,50),(0x18d09,47,51),(0xee395,49,50),(0xc45f6,50,51),(0xb3e4b,51,51),(0xa0338,51,54),(0x7c7e8,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(678,![3,-20,18,-2,-35,38,19,-40,-3,29,0,-25,-8]),(20514,![0,0,1,0,-2,0,-2,0,-2,1,0,4,2]),(805,![4,-1,11,2,-21,4,-17,0,-19,11,-2,40,22]),(2101,![4,0,7,-4,-18,-24,-2,13,2,18,40,3,-27]),(563,![6,-8,4,40,18,9,-18,-18,2,-7,20,4,-6])]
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
theorem conclusion : AffineWireTree.Solves t5066 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5066

namespace W113Vega13.C00.N5068
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5068
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5068.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x32684,0x1210010001110,[.raw 2 0x1df7f57 27 0x1380219360f330a310a300a2c192b0a1d02131012020e14003717]⟩,⟨2,42383,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1922f,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x42536,0x1000120111100,[.raw 2 0x1fdf55f 23 0xa3805370f36052f052b1e2402210818140c1e13012c02]⟩,⟨2,0x1eee1,0x110102000110,[.raw 2 0x35dffd7 10 0x130020136020c020306]⟩,⟨2,0x19da5,0x1000010101120,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,47480,0x1000120111101,[.raw 2 0x1fdf55d 25 0xa3805370f36052f052b1e2402210818140c3c001e15013402]⟩,⟨2,96457,0x111101010021,[.raw 2 0x355ddfd 22 0x12a01290128012701261421461d141a01af11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5068.length) := [(30068,0,0),(60105,0,1),(60056,0,2),(60093,0,3),(60093,0,4),(60114,0,5),(60121,0,6),(60113,0,7),(60098,0,8),(60116,0,9),(60093,0,10),(60120,0,11),(60105,0,12),(0xa5936,0,14),(0x2a71f,0,22),(0xf9fc9,0,28),(84047,0,32),(0x157821,0,35),(0x25a27,0,48),(0x4934a,0,49),(0x1b1bee,0,51),(0xb77ee,0,52),(0x69116,0,56),(29994,1,1),(60010,1,2),(60104,1,3),(60167,1,4),(60226,1,5),(60020,1,6),(60030,1,7),(60168,1,8),(60182,1,9),(59987,1,10),(60181,1,11),(60032,1,12),(30054,2,2),(60172,2,3),(60147,2,4),(60180,2,5),(60010,2,6),(60042,2,7),(60150,2,8),(60138,2,9),(60009,2,10),(60113,2,11),(60070,2,12),(29662,3,3),(60403,3,4),(59954,3,5),(60046,3,6),(59818,3,7),(60364,3,8),(59858,3,9),(60465,3,10),(60335,3,11),(0x65b14c,3,12),(99624,3,24),(3531,3,26),(0x24d2f4,3,43),(0xf1b68,3,55),(29972,4,4),(60071,4,5),(60174,4,6),(60245,4,7),(59944,4,8),(60143,4,9),(60031,4,10),(59961,4,11),(60241,4,12),(29934,5,5),(60301,5,6),(60192,5,7),(60027,5,8),(59900,5,9),(60418,5,10),(59998,5,11),(60158,5,12),(29915,6,6),(59932,6,7),(60240,6,8),(60321,6,9),(59764,6,10),(60319,6,11),(59943,6,12),(29954,7,7),(60268,7,8),(60172,7,9),(60005,7,10),(60315,7,11),(59918,7,12),(0xfb934,7,50),(29967,8,8),(60077,8,9),(60140,8,10),(59927,8,11),(60273,8,12),(0x11572a,8,47),(29931,9,9),(60468,9,10),(60026,9,11),(60134,9,12),(29765,10,10),(60225,10,11),(60058,10,12),(29945,11,11),(60300,11,12),(29962,12,12),(0x814aa,12,56),(33160,14,22),(1076,14,29),(35554,14,49),(43407,14,51),(0x8c14f,14,55),(0x1a1aa,15,50),(9937,16,47),(7185,18,26),(0x2e3b4,18,43),(0x20612,18,49),(0x1de39,18,54),(0x25745,18,56),(0x206df,22,43),(0x538c8,22,50),(0x73b54,22,54),(0x80185,22,56),(0xbf422,23,47),(28045,24,24),(79969,24,43),(0x30a1b,24,47),(0x43619,24,50),(0x1f6db,24,54),(0x1e918,24,55),(3749,26,40),(0x2b6e1,26,55),(0x5d53e,27,50),(0x9175c,29,43),(0x15cf49,29,54),(0xb5eec,29,56),(54991,30,47),(0x4c168,32,47),(0x6cb7a,32,50),(0x478cb,33,51),(0x2813c,34,43),(0x3cde0b,34,47),(0x96b84,34,50),(0x2ad401,34,54),(0x1e38a7,35,49),(0x1f5474,35,50),(0x1235c4,35,56),(0x2480ee,36,43),(0x2ec8b,36,47),(0x1fd1f,37,50),(1675,38,50),(43893,40,47),(38366,40,50),(0x3b2dd,40,54),(0x26fba,40,56),(73385,41,47),(0x4eee2,43,47),(0xbef57,43,55),(0x787a3,47,51),(0x2d973,48,49),(0x1276e3,49,51),(0x8183d,50,51),(0x9fdfd,50,54),(0xd29e2,51,54),(0x1a3610,51,56),(0x34e0c0,54,55),(0x1ab18b,55,56),(0xaa014,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1efec,![0,3,-2,0,4,-1,0,-1,-1,-3,-4,0,4]),(56732,![0,1,-1,0,1,-3,-2,4,4,0,-1,-3,-2]),(196,![0,5,6,-40,12,-17,12,-5,6,-23,34,3,-8]),(389,![0,16,9,37,-24,-23,40,35,-31,-20,30,-39,33])]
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
theorem conclusion : AffineWireTree.Solves t5068 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5068

namespace W113Vega13.C00.N5070
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5070
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5070.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5169ba8b53b59edf16d4,0x1000120111100,[.raw 2 0x1fdf55f 25 0xa3905370536052f052b0a2402210418040d140c1415012c02]⟩,⟨2,0x17a559e66221d168ddb34,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3013b7dc5c35bec7da9e,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02012f012e012c020008]⟩,⟨2,0x87bdbdf2ec62e1a7a0b8,0x1000210101100,[.raw 2 0x1ff775f 24 0x139020c04012a01290128012701261421461d141a01af11]⟩,⟨2,0x38492694abcbdf33cd20,0x1001010200110,[.raw 2 0x1f77fd7 27 0x131020c0405390532052f0128142428230621041d021c0a001e15]⟩,⟨2,0xfb659c815c9ea0019832,0x120101100,[.raw 2 0x3fdf75f 22 0x13902012a01290128012701261421141a460d01af11]⟩,⟨2,0xcb0458be13e1dd66418,0x1001102110001,[.raw 2 0x1f5f5fd 10 0x138020c040135020304]⟩,⟨2,0x42480df8f56e2cbdd992,0x1000010101121,[.raw 2 0x1ff775d 27 0x13702000419370a3405320a2f052e052b01261c1d0218020d2d15]⟩,⟨2,0x3e56c6f47f0bcf6d9930,0x110101211001,[.raw 2 0x35ddd7d 27 0x5390532052f0128142428230621041d021c0a001e150131020c04]⟩,⟨2,0x1264d6424da5087680ec,0x110201100,[.raw 2 0x3fd7f5f 23 0x139020530052f14230220021d041604130212060d1413]⟩,⟨2,0x1b4187292d6c934be0a8,0x110012001110,[.raw 2 0x35f7f57 10 0x1350203040138020c04]⟩,⟨2,0x4a5723f990e8fef19190,0x111101010021,[.raw 2 0x355ddfd 22 0x12a01290128012701261421461d141a01af11013702]⟩,⟨2,0x367064d5381e225e3b12,0x111101210000,[.raw 2 0x355ddff 32 0x193432333231192f192e192b0428012664231420461d141101af190137020004]⟩,⟨2,0xa5e00e68c70081e2da6,0x1011011200011,[.raw 2 0x1d75ff5 12 0x12f012e012c020008012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5070.length) := [(0x305f093b99b3321ade40,0,14),(0x601388e3a49e28ef8148,3,24),(0x986ac8b75c50c26e0f3a,3,38),(0x186e0d0ad48827e57bae,3,40),(0x5867be7b2b90245b0c32,3,41),(0xacbbb1523ed0a3756bf0,13,13),(0x21300b3b915dcc27d6e,13,40),(0x14005e9a68f8fc665f88,13,52),(0xa517635048297a1021e0,14,14),(0x241f384332db2a573e8c,14,18),(0x5ec121c9e11f6847e4dc,14,22),(0x1aa0dcaa9a0fe844f538,14,40),(0x39731de160efc611896,14,42),(0x14433499eb35d8b78259c,14,44),(0x33ed70c1ad83c84d83be,15,43),(0x17d2ed4029239cd15dab6,15,57),(0x844e91e4bb888204de76,16,43),(0x556420483710391e9a7c,18,24),(0x1c126ee6503dfca1f7d0,18,26),(0x598aa76da4cdbe141660,18,33),(0x14ac18d317509aa2a7ce6,18,43),(0x915e0062979b5a57b86a,19,54),(0xda014dcc799a74eccba,20,47),(0xfb80db72ebe02348be2,20,54),(0x3edf97c229f6b5510ec,21,33),(0xa851ba3d7776d58d7376,21,50),(0x243381ddd2142b349612,21,57),(0x2e76ae65826cf5d42144,22,22),(0xe67000f3421baae27e0,22,26),(0x62084a76e7c13074964,22,33),(0x57ee803087bec7f08bba,22,54),(0x101812fbe181f337bafbc,22,57),(0x1177cd47d90f9363f87d2,23,47),(0x64d0723f30274702175c,24,28),(0x700539d030fcf28b9c60,24,29),(0x2e961b9968e509b6e5fba,24,55),(0x4a2fd4ed8919f2fce7c6,24,56),(0x56b34a8ec311e7f9daa4,26,28),(0x3e296ffca16dc65f272,26,40),(0x72930603f92878c64946,26,50),(0x31c5550a8d81b6a6af786,26,55),(0x166bb2ca9da2fb759d78c,27,50),(0x899140017ca3436e5fc2,27,57),(0x15d362deb6a10ca5b3c5c,28,33),(0xfc1c93d854e1b57618fa,28,47),(0x1b72dd7bbad1cdf841f2,28,54),(0x2e942617b0a23358d3d4,29,29),(0x6c7bd8c2605d347530da,29,56),(0x1c9e6978b289a28efb2c,30,57),(0x3a7e3db9408d8278e588,31,33),(0x2f88554fa9996f8ecc22,31,57),(0x994954d449b19a6a3154,32,43),(0x94cbb95a4f756c67c622,32,47),(0x9f519482040781153ed6,32,57),(0xda2e95553df84ff8934,33,33),(0xaa03699935df4c5a4b5c,33,35),(0x26bdf323b4b41ee8de984,33,55),(0x1775e1010755d788c5c7,38,50),(0x170539a67c67c7c6659f,38,55),(0xf6f3f36dc14f1edc0ac,39,47),(0x74a35e0bc328e14875c,39,54),(0xf98ab01aaf822c47907,40,43),(0x11dacf39ffee9a5a6427,40,47),(0x50b3689ce2c971d6628b,40,54),(0x343c618a65bd42fd5a45,41,43),(0x3cdacc6a4aa58162b695,41,47),(0x1b01729d16f6e5c0037c,41,50),(0x24cf14243729fbb29cff,41,54),(0x29586e5c0030132443e,42,43),(0x6b51b970ec46e3dd6294,42,47),(0x2a1e450d3651e43aff7d,42,50),(0x189e8707192961215a0f,42,54),(0x1c1724344956d6ba0219,42,57),(0x1486d82d5146a322946c1,49,49),(0x37aeb639138f2a510741,49,50),(0x449b38090a13954c313f1,49,56),(0x3dd5e6059860c7652448,53,55),(0x10df77ee455797c6d71d0,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5070 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5070

namespace W113Vega13.C00.N5072
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5072.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x27c9c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3ebff,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,60527,0x110101011201,[.raw 2 0x35ddd7d 10 0x13a0200040131020c04]⟩,⟨2,0x3d93d,0x110102000110,[.raw 2 0x35dffd7 10 0x130020136020c020306]⟩,⟨2,38081,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x133020304053905320531052c0a2b1423041d041902120a001415]⟩,⟨2,96849,0x1000010201110,[.raw 2 0x1ff7f57 24 0x13702233937360f33142f232b032a161d241c080f019113]⟩,⟨2,28060,0x1010101120,[.raw 2 0x3f7775f 10 0x1310203040139022404]⟩,⟨2,60339,0x111101010021,[.raw 2 0x355ddfd 22 0x12a01290128012701261421461d141a01af11013702]⟩,⟨2,11325,0x111101210001,[.raw 2 0x355ddfd 24 0x233937360f33142f232b032a161d241c080f019113013702]⟩,⟨2,5849,0x1110012001110,[.raw 2 0x15f7f57 10 0x135020c020306013802]⟩,⟨2,3828,0x1110010201110,[.raw 2 0x15f7f57 12 0x137012f012c020b08013802]⟩,⟨2,13282,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,9646,0x1011011200011,[.raw 2 0x1d75ff5 12 0x12f012e012c020008012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5072.length) := [(1415,0,0),(2745,0,1),(2872,0,2),(2676,0,3),(2816,0,4),(2614,0,5),(2717,0,6),(2878,0,7),(2708,0,8),(2763,0,9),(2910,0,10),(3032,0,11),(2867,0,12),(0xffa4b,0,22),(0x1807de,0,34),(4795,0,35),(0x2ac55,0,40),(0x31a552,0,43),(0x9573c,0,47),(0x43869a,0,48),(0x487cb,0,51),(0x4e21b,0,52),(0xe1dbc,0,57),(1376,1,1),(2927,1,2),(2467,1,3),(2668,1,4),(2756,1,5),(2781,1,6),(2751,1,7),(2905,1,8),(2688,1,9),(2833,1,10),(2748,1,11),(2652,1,12),(1643,2,2),(2768,2,3),(3007,2,4),(2149,2,5),(2075,2,6),(2814,2,7),(2639,2,8),(3235,2,9),(3248,2,10),(3601,2,11),(2785,2,12),(989,3,3),(2621,3,4),(3161,3,5),(2871,3,6),(2640,3,7),(3149,3,8),(2619,3,9),(2458,3,10),(2415,3,11),(2955,3,12),(0x1b9e68,3,13),(73986,3,40),(0x1c9d71,3,54),(0x4a585d,3,58),(1169,4,4),(2998,4,5),(2872,4,6),(2609,4,7),(2946,4,8),(3008,4,9),(2477,4,10),(2526,4,11),(2698,4,12),(1358,5,5),(3456,5,6),(3293,5,7),(2604,5,8),(1686,5,9),(2865,5,10),(2850,5,11),(2740,5,12),(1771,6,6),(2345,6,7),(2915,6,8),(2426,6,9),(2134,6,10),(1795,6,11),(2980,6,12),(1165,7,7),(2975,7,8),(3817,7,9),(2530,7,10),(2111,7,11),(2515,7,12),(1283,8,8),(2490,8,9),(2892,8,10),(2919,8,11),(2724,8,12),(982,9,9),(3813,9,10),(4370,9,11),(2820,9,12),(1350,10,10),(2649,10,11),(2473,10,12),(1370,11,11),(3026,11,12),(1753,12,12),(0x9a86d,12,58),(78536,14,47),(0x617cb,14,50),(0x2fd3b,14,51),(0x71bbf,18,43),(0x96ec3,18,47),(87725,18,55),(0x701f0,22,36),(0x2137e,22,47),(0x5b538,22,50),(0x72913,22,55),(31402,24,29),(0x12c0f5,24,34),(0x510ab,24,35),(34140,24,40),(66197,24,48),(0x6d7e4,24,50),(0x1e21e,24,52),(0x25c76,28,55),(3671,29,40),(0xc070f,29,43),(36050,29,51),(0x74025,29,54),(0x11c7d0,29,58),(7969,33,40),(0x172a9f,34,55),(0x3e6b4a,34,58),(0x129466,35,43),(0x11e135,35,47),(22662,36,40),(0x4c21c,36,52),(0x1b0c37,36,54),(57109,36,58),(31956,40,43),(33122,40,47),(80361,40,54),(205,40,56),(32572,40,58),(7824,43,46),(0xc114e,43,48),(0x94642,43,50),(0xa950b,43,51),(0x2c5ace,43,55),(0xb4129,43,56),(0x11669e,47,51),(78929,47,54),(0xf69ce,47,55),(37203,48,51),(0x916ce,49,51),(0x58002,50,51),(73331,50,53),(0x8ac23,50,54),(0xbcee2,50,55),(0x2b80d9,50,58),(0x298ab6,51,58),(0x6fc44,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(37382,![0,2,-3,0,4,-1,-2,2,0,-2,1,0,-1]),(890,![1,-4,1,0,8,-9,7,-9,-4,-9,-11,21,40]),(275,![6,0,35,-5,-5,-29,-35,14,-5,21,30,40,-7]),(598,![0,14,-4,40,-13,-9,12,7,-17,7,-18,15,-11]),(1315,![6,-5,39,1,-40,-4,-17,12,7,21,27,0,-40]),(905,![2,0,-5,-5,-9,29,-3,-27,10,35,-25,-40,-4]),(255,![4,16,-8,40,16,-5,-8,-4,-16,14,13,-6,-8]),(0x26825,![4,-1,-1,-1,1,-1,1,-1,1,1,0,2,-2])]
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
theorem conclusion : AffineWireTree.Solves t5072 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5072

namespace W113Vega13.C00.N5073
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5073
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5073.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5ff56,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,46345,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02012f012e012c020008]⟩,⟨2,79774,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,57317,0x1001010111021,[.raw 2 0x1f7757d 27 0x193a0a370a360a2f0a2b0a24061d041a0218080d46032317013002]⟩,⟨2,18397,0x1001010110021,[.raw 2 0x1f775fd 25 0x193a0a370a360a2f0a2b0a24061d041a0218080d2315012d02]⟩,⟨2,0x20d3b,0x110101000120,[.raw 2 0x35ddfdf 27 0x13002193a0a370a360a2f0a2b0a24061d041a0218080d46032317]⟩,⟨2,0x1db13,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d02193a0a370a360a2f0a2b0a24061d041a0218080d2315]⟩,⟨2,22212,0x101201010011,[.raw 2 0x377ddf5 23 0x53a05380a32052b041d0218040d0a000f110133020304]⟩,⟨2,31263,0x1011011200011,[.raw 2 0x1d75ff5 12 0x12f012e012c020008012b02]⟩,⟨2,16084,0x1000010201110,[.raw 2 0x1ff7f57 24 0x13702233937360f33142f232b032a161d241c080f019113]⟩,⟨2,16807,0x1000010101120,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,41098,0x1110012001110,[.raw 2 0x15f7f57 10 0x135020c020306013802]⟩,⟨2,21579,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5073.length) := [(0x121a30,0,0),(10375,0,1),(10575,0,2),(10741,0,3),(10766,0,4),(10732,0,5),(10954,0,6),(11404,0,7),(11046,0,8),(10444,0,9),(11432,0,10),(10221,0,11),(9475,0,12),(0x10e2e4,0,22),(0x294b77,0,50),(5572,1,1),(10026,1,2),(10736,1,3),(11577,1,4),(10903,1,5),(11227,1,6),(9993,1,7),(10235,1,8),(10537,1,9),(9781,1,10),(10516,1,11),(11450,1,12),(5315,2,2),(10737,2,3),(10645,2,4),(10537,2,5),(11055,2,6),(12015,2,7),(11667,2,8),(10469,2,9),(12313,2,10),(9858,2,11),(8260,2,12),(0x4f917e,3,3),(10703,3,4),(10621,3,5),(10651,3,6),(10682,3,7),(10762,3,8),(10766,3,9),(10641,3,10),(10820,3,11),(10885,3,12),(0x1e2223,3,13),(0xdfe89,3,33),(0x231e07,3,53),(0xea941,3,55),(0x18ef02,3,57),(5606,4,4),(10840,4,5),(10642,4,6),(9332,4,7),(9560,4,8),(10612,4,9),(8932,4,10),(11453,4,11),(13195,4,12),(5226,5,5),(10572,5,6),(10094,5,7),(10859,5,8),(11189,5,9),(9938,5,10),(11201,5,11),(11989,5,12),(5086,6,6),(9618,6,7),(10202,6,8),(11138,6,9),(9338,6,10),(11755,6,11),(13105,6,12),(5946,7,7),(11754,7,8),(11176,7,9),(11998,7,10),(11383,7,11),(10175,7,12),(5511,8,8),(10749,8,9),(12270,8,10),(10471,8,11),(8915,8,12),(5303,9,9),(11576,9,10),(9773,9,11),(8945,9,12),(6163,10,10),(11455,10,11),(9867,10,12),(4741,11,11),(8712,11,12),(4753,12,12),(61612,13,58),(1803,14,51),(0x58619,14,58),(0x41cc4,15,47),(0x2afef,16,43),(0x4b1fe,18,43),(0xd7ffe,18,47),(58733,18,50),(0x37a5a,22,24),(0x5118b,22,47),(0x6818f,22,50),(25460,22,55),(0x52f87,23,43),(0x49316,23,47),(0xb9354,24,35),(40663,24,40),(27832,24,47),(0x69c02,24,48),(0x847d6,24,50),(0x4bc0b,24,52),(0x69a3a,24,58),(0x7c9a7,25,47),(0x47212,26,43),(0x3f7f7,26,58),(11204,28,33),(63687,28,43),(0x6f8b0,28,50),(0x22334,29,29),(0x274f4,29,33),(0x2c9d6,29,43),(0x3242b,29,53),(0x947fb,29,54),(0x1f164,31,50),(22806,33,40),(0x77bdd,33,51),(0x53641,33,52),(0x4cd86,34,43),(0x19dca6,34,47),(0x13bc91,35,36),(0x17bdb4,35,47),(0x5651a,35,55),(41960,36,49),(0xb2c11,36,52),(3705,40,50),(0x18ffb,40,54),(6589,40,57),(0x5f5c3,43,43),(98997,43,50),(0x91f73,43,55),(0xa6931,47,47),(0x11a5ef,47,51),(0x94848,47,54),(0x192691,47,58),(0x2f946,49,50),(0xa2c42,50,50),(0x19143e,50,51),(0xff1c4,50,56),(0x812af,50,58),(0x24d13,51,53),(6589,52,54),(0x1def9,53,56),(0xaffdc,53,58),(0x33931d,54,58),(94437,55,58),(0xf8426,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1724,![4,-14,17,-1,-29,-3,-13,18,27,20,35,-6,-40]),(177,![10,-6,13,-4,-11,-25,-21,-2,27,21,-10,29,40]),(613,![16,-23,27,0,-23,-21,-21,40,29,-2,35,15,-20]),(742,![15,8,28,0,-22,0,-25,-14,-14,10,-13,27,40])]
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
theorem conclusion : AffineWireTree.Solves t5073 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5073

namespace W113Vega13.C00.N5075
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5075
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5075.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x660c539b81ad281be2c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x459b23456eb8f847930,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13601350131020c08012c02]⟩,⟨2,0xa522b1f3ed8bd55120,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x48acbde55ff51b3652,0x1001210111001,[.raw 2 0x1f7757d 8 0x135020704013002]⟩,⟨2,0xaae2c04c3f3656d5d4,0x1001010200110,[.raw 2 0x1f77fd7 16 0x131020c0401360135012c022402230a]⟩,⟨2,0xb5c3460160ffdcf0e2,0x110101011200,[.raw 2 0x35ddd7f 10 0x136020131020c020006]⟩,⟨2,0xfe96c68b271a3870da,0x110101011201,[.raw 2 0x35ddd7d 10 0x1360200040131020c04]⟩,⟨2,0x518476a1481e07d33a4,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020135020704]⟩,⟨2,0x41ffc6df2e41dd560ae,0x1001010100210,[.raw 2 0x1f777f7 10 0x131020c040136020004]⟩,⟨2,0x74ec69991e5cb006fc,0x112101011001,[.raw 2 0x35ddd7d 12 0x1360135012c060131020c04]⟩,⟨2,0x18d4bf186bf8ab59fb2,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x151278bed3364900ef8,0x101201011011,[.raw 2 0x377dd75 25 0xa3505340a32052c052b0221021d021a0217020d0f15013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5075.length) := [(0x2fc16ba9d27f9f6e940,0,31),(0x2d80bdb185872eb3706,0,40),(0xa424a9b45cdf2bbb51a,0,51),(0x250004b8bc866beed1cc,3,13),(0x15a785a6b12bb56a9c0,3,15),(0xff2edb6760acb905a7c,3,24),(0x10b691e15a667b55868,3,38),(0x54927c70021653acd84,12,13),(0x97928e6927e0872284c,12,14),(0x7fddb92287246ea70,12,26),(0x2f1c10687b9ef709d58,13,13),(0xbc66f006b7a82e4012,13,50),(0x2544ef193c21f7e572c,14,22),(0x79366193e90586801a0,14,34),(0xc4ff1327268f1708a36,14,50),(0x449c1b21ba33d15dc3c,14,51),(0x46add1b673534f3178,15,43),(0x8ec13563f941be4468c,16,54),(0x61e3633c47555037056,18,43),(0x3b041e89e9e529d789a,21,53),(0x1489d4047442257e888,22,22),(0x507a5a9d90de16ce476,22,43),(0x3397f8e4f524132e358,22,47),(0xa94bd2d1e342a24e04,22,54),(0x39dfabc5739b7ce52d4,23,36),(0x211417b48cf85c2fa66,23,53),(0x6b21564b524c4fe74e8,24,34),(0x7a3f96bd0ca8c28ad24,24,35),(0x14546a4dc7cb022e0a,24,40),(0x18c85a13b6de9603f8c,24,50),(0x672bc34ad4848027acc,24,51),(0xb3c17e6a4739d5c7358,24,52),(0x10063a6e2e3a63a64a02,24,53),(0x1fccc27f3f8c7d4ae6c,25,29),(0x7d79d67132532399ae,25,40),(0x7b5b5ce707a2a4759d6,25,52),(0x3be1ce4115187bce718,25,53),(0xb705652ee26b4bf3414,26,34),(0x6b0515bea5e12df7fb4,26,36),(0xa1324681781d2791b9c,26,50),(0x43c967ccbc1ce67dc66,26,51),(0x44a27feb84c087a4b5e,26,53),(0x256b9e452651bd671de,28,49),(0x120670389581b1f73a4,29,29),(0x42d25300241145fa48,29,33),(0x2db7e016ff7f9eef8cc,29,35),(0x661a6111aff4e95bfb4,29,50),(0x5f10d5347c11777a412,29,52),(0x6b745cf6dbc15ff690c,31,43),(0xc8d0b0db3e77dcf786,31,51),(0x12a2062d9e898055842c,32,35),(0x1ae622e347dc7349ba30,32,36),(0x56e7fe4b91d1dd489c6,32,47),(0x2f98fb1130590efdcb6,32,49),(0xe936d86d17fd3c4b598,32,53),(0x140773b2fb0060676072,33,36),(0x343c29b1630ef44e712,33,53),(0x241694ae4e226d0140a4,35,54),(0x1754a2d8f8512edb7ff,36,38),(0xd3a49e82963fd9f1e6,36,40),(0x3221cc2ae0900cd6c357,36,54),(0xb6810d1b4ffc095eb9,38,53),(0x77e13ed2bc5a768f,40,40),(0x48ee0817003bae73f6,40,43),(0xa14a08a2bb1b8a0e4a,40,49),(0x9a9f1799319fe634ec,40,51),(0x208067cf82c9dc5e9d3,40,54),(0x75f7f2420f903a47a64,43,43),(0x207b6cc846250b26204,43,51),(0x7210994d6dfbb0eea5b,45,47),(0x5f77134fbdde90cee6c,46,49),(0x8c779623c88b51c37cc,46,54),(0x29b34fd9bd3b03b9cf4c,47,50),(0x86546dc9f42c0409c77,49,49),(0x183981eb3035ea1fe64f,49,50),(0x12bd6850dd43549acc09,49,51),(0x1227d95f6303f6396c12,50,50),(0x775e0c4d67f93dbbd8c,51,51),(0xb00ee6e7517859dafba,52,52),(0x168ad4f679fb5a7ef9b9,52,54)]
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
theorem conclusion : AffineWireTree.Solves t5075 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5075

namespace W113Vega13.C00.N5077
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5077
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5077.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x522ed98,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13702012c020404]⟩,⟨2,0x159c3144,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020404012c02]⟩,⟨2,0x807d2662,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x443dfa7e,0x1001010100021,[.raw 2 0x1f777fd 27 0x136020f340f320f2f0a210420021d021a021904180210040d2317]⟩,⟨2,0x48b301c4,0x1001210111000,[.raw 2 0x1f7757f 14 0x137013501340204080130020004]⟩,⟨2,0x3e60238a,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13602012a012901280127012614214620141a01af11]⟩,⟨2,0x49b8ab2,0x110101010120,[.raw 2 0x35ddddf 10 0x1300204040136020304]⟩,⟨2,0xf935cbc,0x110101011120,[.raw 2 0x35ddd5f 27 0xf340f320f2f0a210420021d021a021904180210040d2317013602]⟩,⟨2,0xc126744,0x110101000120,[.raw 2 0x35ddfdf 10 0x1300201360204020306]⟩,⟨2,0x3541d544,0x110201000111,[.raw 2 0x35fdfd5 14 0x130020004013701350134020408]⟩,⟨2,0x9e20406,0x111021010011,[.raw 2 0x357ddf5 8 0x12c020404013702]⟩,⟨2,0xd928066,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3e0e9f8a,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5077.length) := [(0x87b903fc,0,22),(0x22ec23c8,2,29),(0x2170fcb2,2,50),(0xaf00a474,2,53),(0x22e1c3b0a,2,54),(0x4041dc6dc,3,13),(0x40f052e0,3,15),(0x6bc67b98,3,31),(0xe836dc4,3,40),(0x9a9a7eec,4,47),(0x5ad14c78,6,29),(0x261e81cba,6,52),(0x86e94ef0,12,24),(0xaaa3e0e4,12,26),(0x59e3e5b4,13,13),(0x48cbf0,13,24),(0xc4e55370,13,47),(0x77aa02d6,13,55),(0x230de5fc,14,14),(0x1a4b4b0,14,22),(0x22036578,14,26),(0x1f9d29ec,14,49),(0x4148132c,14,50),(0x119f3a394,14,52),(0xe0ad6ed0,14,53),(0x11c3cab0,22,26),(0x55288150,22,33),(0x1ab8fb3ce,22,55),(0x43dc81fe,23,52),(0x13c5f508,24,24),(0x312bc14,24,40),(0x2d35b970,24,43),(0x5a9e5fac,24,46),(0x71123b6e,24,47),(0x1a5de6cea,24,52),(0x1a1293504,24,53),(0x1338ea2e,24,54),(0x13825c90a,24,55),(0x5ad14c78,25,35),(0xc04f52a2,25,52),(0x17e270d92,25,53),(0x2d68a63c,26,43),(0x36ff0fd8,26,47),(0x35ffe454,26,50),(0xa8f086f8,26,52),(0x966c1236,26,53),(0x1fb2c4e6,26,54),(0x13679e04,29,33),(0x435adbe4,32,32),(0x55ee846e,32,43),(0x2885de32,32,46),(0x99cb066c,32,47),(0x7b35a4,32,49),(0x1399d5f28,32,52),(0x1941552da,32,53),(0x12b11e6e0,32,55),(0xc250e49e,33,50),(0x31482354,33,51),(0x6bf52902,33,53),(0x22ca4be,33,55),(0x185da76dc,35,35),(0x1538e84ac,35,49),(0xa9a744fb,47,49),(0xa9a744fb,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t5077 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5077

namespace W113Vega13.C00.N5079
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5079
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5079.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xca418c7879facaa57e766,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404012c02]⟩,⟨2,0xc266099de0b5ffb475510,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1f49391156fcea5e819bf2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x22c1c2a1e6a4335ca993a,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020136020a020606]⟩,⟨2,0x1b60e1cc6affd45f6647c,0x1001010121100,[.raw 2 0x1f7775f 8 0x138020137022404]⟩,⟨2,0xbfead91673e119eb92014,0x1001010111200,[.raw 2 0x1f7757f 8 0x138020130020004]⟩,⟨2,0x7a0cc1c238000e23a2994,0x1001010111201,[.raw 2 0x1f7757d 8 0x138020004013002]⟩,⟨2,0xcf793c6bd872dbe7cf36e,0x1001010100120,[.raw 2 0x1f777df 14 0x138013601300601370224020306]⟩,⟨2,0x13a2941d895d6e5ce8aac6,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020135020704]⟩,⟨2,0x236a5df5d49d816759a92,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020136020404]⟩,⟨2,0x720a868f4599c2b944802,0x1001010101120,[.raw 2 0x1f7775f 23 0x3c383c361e343c321e2f01270a1a0c1673110137022404]⟩,⟨2,0x3aac74d31da777a854c2c,0x110201000111,[.raw 2 0x35fdfd5 14 0x130020004013801350134022408]⟩,⟨2,0x13b2b570e9756bfb45f76,0x1001210111000,[.raw 2 0x1f7757f 14 0x138013501340224080130020004]⟩,⟨2,0x99c90876f53e17d757fd0,0x110101011021,[.raw 2 0x35ddd7d 14 0x137022402030601380136013006]⟩,⟨2,0x126800c8325201c193a398,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13602012a012901280127012614214620141a01af11]⟩,⟨2,0x3ed8ffe006ca6b83bba14,0x112001010011,[.raw 2 0x35fddf5 14 0x137020138013501330132012c0a]⟩,⟨2,0xd82dfc7dad22d813a9ba,0x1001011200011,[.raw 2 0x1f75ff5 10 0x136020604012b020a04]⟩,⟨2,0x4c1ba4d8da80b18f9a264,0x1011011200011,[.raw 2 0x1d75ff5 10 0x136020a020606012b02]⟩,⟨2,0xa9384a70cc13bc67be2ee,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x9041d50eb22cff99058f6,0x110101010021,[.raw 2 0x35dddfd 23 0x1370224043c383c361e343c321e2f01270a1a0c167311]⟩,⟨2,0x29c972efd35ef28acd1ae,0x110100210100,[.raw 2 0x35dfddf 14 0x1370133012b0601360206020306]⟩,⟨2,0xc8a8640de02fdd5cfdca,0x110101210100,[.raw 2 0x35ddddf 19 0x533052b0420021d0219020e0a0d0136020304]⟩,⟨2,0xcc2483dfd93354e4746e,0x1010210100100,[.raw 2 0x1df77df 25 0x1330205370a3505340a32052b021f021d021a0217020d0f15]⟩,⟨2,0x30e8fda6ee597ec0f9430,0x101001210011,[.raw 2 0x377ddf5 33 0x553719361e320a31052c412b012a3223021f061c1a1908120a00731b0133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5079.length) := [(0x55d8a2316de833ab7dadc,0,15),(0x837348bf0cae7a978faa4,0,40),(0x156d5b1b628c49bc10e544,3,13),(0x2dbfd288b76f2c97ee6d5c,12,33),(0x2375f55b343a7be0bceb48,13,13),(0x19bd987049f90c8ee58d74,13,50),(0x94d68c73c10b6caa445d0,14,14),(0xd2a9c0e7bee2d88ae63dc,14,22),(0x8f9ac8762dec528b6e030,14,31),(0x101f2ef79601ac9603456,14,40),(0x31db85469724ce6160062a,14,50),(0x7bcb284dbacd2a7cf1ff54,14,54),(0x2eaacf1a7035963e2d5cc,15,22),(0x900d6ee7f36ff020e7848,15,47),(0x46ad5e155814a83da33a4,16,33),(0x162a9bb4c9d6d9381da40a,16,47),(0x26c66bbaeb7e949e805506,16,56),(0x297582f075b0159c0acc9e,18,43),(0x3e0d848d742f4440f5d9d2,18,56),(0x1851f1c0c84424fe299e14,20,50),(0x129280d45815e7c6caaf60,21,54),(0xc6e36806592fda0f08d14,22,31),(0xfde64f308c298234acc44,22,56),(0x3f9cd3793e141c3d59c0f2,23,52),(0x8a35b9f2cb3a3ac3df1a4,24,40),(0x171185890a04fb2928cc1e,24,51),(0x1748c0360fc8221063898,24,53),(0x258dee335bfd630a216cb8,24,54),(0x13229bc4e95f530555b2a2,25,46),(0xb623e5fac6141afef966,25,47),(0x89a172ea189c1dce069cca,25,53),(0x100ac0912fb0e741710348,26,47),(0x299601290723deb00355c2,26,54),(0x959e58ae4bee5d8fbd9e,27,40),(0x2c8e520c488f111e79052,27,50),(0x293f08202f1f28c5cac322,28,51),(0x9add97ed317be0b69bd4c,29,29),(0x5b9ebb5e55d884ebe0d46,30,47),(0x52cdf93ced83c1a87367c,30,51),(0x658195aacb7074946fd6c,31,31),(0x26281285ac2b8e3815f0c,32,32),(0x122283a7ea5968d8baff4c,32,35),(0x12a8ea12aaace4b9a6dc,32,40),(0x543d5c554fdc13e9516be,32,43),(0x44bee4d7f144b679a3eb68,32,46),(0x130362bcd4c150707f2bf0,32,49),(0xd7d13fb8fa79cf90bbd52,32,51),(0x5ebe6fe1da9f45a9cce74,33,40),(0x4658256f235fc65d8a87f0,33,50),(0x1f5645dda2ac32e4e5386a,33,53),(0x2c42c576eb1d24ed9d07e,35,38),(0x357045ca92efef9eeb7e6,38,47),(0x3023e9dbe060435977325,38,50),(0x20935cdbf74143544f774,38,53),(0x2f035f6ad74acf213fccd,38,54),(0x136d854d64be02d4ea6ee,39,50),(0x196c074fed414b803d591,39,56),(0x4757fb9ac161246b8e09,40,40),(0xdd3163e28c1e593f8d16,40,43),(0x2fa560a1fe998d181317c,40,51),(0xaaad3db2fa2377d149f48,40,55),(0x3a51a327f9561ee460eb,40,56),(0x6cd082f5f9d19539f0c21,41,50),(0x410af31ba180425c9ffef,42,51),(0x51fa140b1f8ce454a4b136,43,43),(0x5408267b8686395a44ec3,46,49),(0x3f434a0afcd788f8179607,49,49),(0x3f469c4860a88e07c3828d,52,52)]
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
theorem conclusion : AffineWireTree.Solves t5079 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5079

namespace W113Vega13.C00.N5080
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5080
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5080.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x8853d45f02cf,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b023238323619343232042801271416280e320d320c01fa15]⟩,⟨2,0xfb2c8c656fd,0x110101011120,[.raw 2 0x35ddd5f 27 0xf340f320f2f0a210420021d021a021904180210040d2317013602]⟩,⟨2,0x3be5e118e95a,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020136020404]⟩,⟨2,0x4254d360fb84,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x2954a433a302,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x10dc1ec72af3,0x110101011021,[.raw 2 0x35ddd7d 12 0x13802040203060131020c04]⟩,⟨2,0x94d2ae6dfb3,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c0401380204020306]⟩,⟨2,0xf4a7ba5a5e4,0x1001011200011,[.raw 2 0x1f75ff5 25 0x5380a360532052e0a23021904170215020e1913012b020a04]⟩,⟨2,0x351288d1dcb3,0x1211011000011,[.raw 2 0x1d75ff5 26 0x3238323619343232042801271416280e320d320c01fa15012b02]⟩,⟨2,0x7d280e1fc35,0x1001010110021,[.raw 2 0x1f775fd 8 0x136020404012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5080.length) := [(0x126ab4c644474,0,14),(0x1d89ed57d3a68,2,50),(0x1bd4177662f2,2,51),(0x412ede87cf9ba,2,54),(0x1ec888015ada0,3,13),(0x8bae5c5fe95c,3,14),(0x18b25fd1274ec,3,32),(0x12e1d7e959dc,3,33),(0x3a1d5e5ae7864,3,43),(0x27940e35c3925,3,51),(0x4f5ed96ba44,6,40),(0x21f33b5e7b62,6,50),(0x44f08acc84157,6,52),(0x1d4217ded856d,6,53),(0x1173161f93c74,12,24),(0x3790e8399a08,13,13),(0x1b6ad5a25fc,13,23),(0x1a87153edf8,13,40),(0x2476e6cc06e2,13,47),(0x7842b33dcb8d,13,52),(0x58f86a77be9f,13,53),(0x2ddbbd44afae,14,14),(0x3ccde76787d8,14,24),(0x1dd9b80b86a,14,40),(0x89f34025d14b,14,50),(0xa79798e38956,14,51),(0x267f951451ff,14,53),(0x25451d944cf1,14,54),(0x2c08a4a64978,22,24),(0x64bec01064d4,22,31),(0x8c6d405ed154,24,35),(0x84560b49b8,24,38),(0x15f4e07caf01,24,40),(0x2cf6d4b1a268,24,46),(0xce6a6070834,24,47),(0x1363be279dc86,24,50),(0xeb1e00adbc81,24,51),(0x12fd18b3f9e44,24,52),(0xdb11fabe3aa1,24,53),(0x2d680da27e64,25,35),(0x204c865948f2,25,47),(0x198247466378,25,50),(0x8679ebc69800,25,53),(0x998246ed2f3a,25,55),(0x63235d2a28e2,26,35),(0x7f73acdfb26e,26,43),(0xcd018d05aaf3,26,47),(0x81bd45dbd7e,31,47),(0x563f79295ef,31,51),(0xd7fcbf0536d,31,55),(0x105972bb8092,32,32),(0x5b49ff4f525,32,40),(0xe62c2f836642,32,43),(0x8b8b36df20d0,32,47),(0xe6b8824a7f96,32,49),(0xaef917dd2371,32,51),(0xc50c87dec381,32,53),(0x163b951d53de6,32,56),(0x163decda639f,33,40),(0x9944d1fe6bbd,33,47),(0x1762f4ac1fd27,33,50),(0x36c2c84e1c6,33,51),(0x48e5321188d8,33,52),(0x346a10f614f,33,54),(0xe63a879aa346,33,56),(0x5b305e6b9b5a,35,43)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2fa7536d6a6c,![0,0,0,4,0,-4,-2,1,0,2,2,2,2]),(0x216ef83bfc8,![2,2,1,-2,2,0,-2,-1,-4,3,-1,-1,3])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5080 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5080

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve5080 : AffineWireTree.Solves t5080 goal := N5080.conclusion
theorem solve5079 : AffineWireTree.Solves t5079 goal := N5079.conclusion
theorem solve5078 : AffineWireTree.Solves t5078 goal := AffineWireTree.combine t5078 l5078 goal solve5079 solve5080
theorem solve5077 : AffineWireTree.Solves t5077 goal := N5077.conclusion
theorem solve5076 : AffineWireTree.Solves t5076 goal := AffineWireTree.combine t5076 l5076 goal solve5077 solve5078
theorem solve5075 : AffineWireTree.Solves t5075 goal := N5075.conclusion
theorem solve5074 : AffineWireTree.Solves t5074 goal := AffineWireTree.combine t5074 l5074 goal solve5075 solve5076
theorem solve5073 : AffineWireTree.Solves t5073 goal := N5073.conclusion
theorem solve5072 : AffineWireTree.Solves t5072 goal := N5072.conclusion
theorem solve5071 : AffineWireTree.Solves t5071 goal := AffineWireTree.combine t5071 l5071 goal solve5072 solve5073
theorem solve5070 : AffineWireTree.Solves t5070 goal := N5070.conclusion
theorem solve5069 : AffineWireTree.Solves t5069 goal := AffineWireTree.combine t5069 l5069 goal solve5070 solve5071
theorem solve5068 : AffineWireTree.Solves t5068 goal := N5068.conclusion
theorem solve5067 : AffineWireTree.Solves t5067 goal := AffineWireTree.combine t5067 l5067 goal solve5068 solve5069
theorem solve5066 : AffineWireTree.Solves t5066 goal := N5066.conclusion
theorem solve5065 : AffineWireTree.Solves t5065 goal := N5065.conclusion
theorem solve5064 : AffineWireTree.Solves t5064 goal := AffineWireTree.combine t5064 l5064 goal solve5065 solve5066
theorem solve5063 : AffineWireTree.Solves t5063 goal := AffineWireTree.combine t5063 l5063 goal solve5064 solve5067
theorem solve5062 : AffineWireTree.Solves t5062 goal := N5062.conclusion
theorem solve5061 : AffineWireTree.Solves t5061 goal := N5061.conclusion
theorem solve5060 : AffineWireTree.Solves t5060 goal := N5060.conclusion
theorem solve5059 : AffineWireTree.Solves t5059 goal := AffineWireTree.combine t5059 l5059 goal solve5060 solve5061
theorem solve5058 : AffineWireTree.Solves t5058 goal := AffineWireTree.combine t5058 l5058 goal solve5059 solve5062
theorem solve5057 : AffineWireTree.Solves t5057 goal := N5057.conclusion
theorem solve5056 : AffineWireTree.Solves t5056 goal := N5056.conclusion
theorem solve5055 : AffineWireTree.Solves t5055 goal := N5055.conclusion
theorem solve5054 : AffineWireTree.Solves t5054 goal := AffineWireTree.combine t5054 l5054 goal solve5055 solve5056
theorem solve5053 : AffineWireTree.Solves t5053 goal := AffineWireTree.combine t5053 l5053 goal solve5054 solve5057
theorem solve5052 : AffineWireTree.Solves t5052 goal := AffineWireTree.combine t5052 l5052 goal solve5053 solve5058
theorem solve5051 : AffineWireTree.Solves t5051 goal := AffineWireTree.combine t5051 l5051 goal solve5052 solve5063
theorem solve5050 : AffineWireTree.Solves t5050 goal := AffineWireTree.combine t5050 l5050 goal solve5051 solve5074
theorem solve5049 : AffineWireTree.Solves t5049 goal := N5049.conclusion
theorem solve5048 : AffineWireTree.Solves t5048 goal := N5048.conclusion
theorem solve5047 : AffineWireTree.Solves t5047 goal := AffineWireTree.combine t5047 l5047 goal solve5048 solve5049
theorem solve5046 : AffineWireTree.Solves t5046 goal := N5046.conclusion
theorem solve5045 : AffineWireTree.Solves t5045 goal := N5045.conclusion
theorem solve5044 : AffineWireTree.Solves t5044 goal := N5044.conclusion
theorem solve5043 : AffineWireTree.Solves t5043 goal := AffineWireTree.combine t5043 l5043 goal solve5044 solve5045
theorem solve5042 : AffineWireTree.Solves t5042 goal := AffineWireTree.combine t5042 l5042 goal solve5043 solve5046
theorem solve5041 : AffineWireTree.Solves t5041 goal := N5041.conclusion
theorem solve5040 : AffineWireTree.Solves t5040 goal := N5040.conclusion
theorem solve5039 : AffineWireTree.Solves t5039 goal := N5039.conclusion
theorem solve5038 : AffineWireTree.Solves t5038 goal := AffineWireTree.combine t5038 l5038 goal solve5039 solve5040
theorem solve5037 : AffineWireTree.Solves t5037 goal := AffineWireTree.combine t5037 l5037 goal solve5038 solve5041
theorem solve5036 : AffineWireTree.Solves t5036 goal := AffineWireTree.combine t5036 l5036 goal solve5037 solve5042
theorem solve5035 : AffineWireTree.Solves t5035 goal := N5035.conclusion
theorem solve5034 : AffineWireTree.Solves t5034 goal := N5034.conclusion
theorem solve5033 : AffineWireTree.Solves t5033 goal := AffineWireTree.combine t5033 l5033 goal solve5034 solve5035
theorem solve5032 : AffineWireTree.Solves t5032 goal := N5032.conclusion
theorem solve5031 : AffineWireTree.Solves t5031 goal := N5031.conclusion
theorem solve5030 : AffineWireTree.Solves t5030 goal := AffineWireTree.combine t5030 l5030 goal solve5031 solve5032
theorem solve5029 : AffineWireTree.Solves t5029 goal := N5029.conclusion
theorem solve5028 : AffineWireTree.Solves t5028 goal := N5028.conclusion
theorem solve5027 : AffineWireTree.Solves t5027 goal := AffineWireTree.combine t5027 l5027 goal solve5028 solve5029
theorem solve5026 : AffineWireTree.Solves t5026 goal := N5026.conclusion
theorem solve5025 : AffineWireTree.Solves t5025 goal := AffineWireTree.combine t5025 l5025 goal solve5026 solve5027
theorem solve5024 : AffineWireTree.Solves t5024 goal := AffineWireTree.combine t5024 l5024 goal solve5025 solve5030
theorem solve5023 : AffineWireTree.Solves t5023 goal := AffineWireTree.combine t5023 l5023 goal solve5024 solve5033
theorem solve5022 : AffineWireTree.Solves t5022 goal := N5022.conclusion
theorem solve5021 : AffineWireTree.Solves t5021 goal := N5021.conclusion
theorem solve5020 : AffineWireTree.Solves t5020 goal := AffineWireTree.combine t5020 l5020 goal solve5021 solve5022
theorem solve5019 : AffineWireTree.Solves t5019 goal := AffineWireTree.combine t5019 l5019 goal solve5020 solve5023
theorem solve5018 : AffineWireTree.Solves t5018 goal := AffineWireTree.combine t5018 l5018 goal solve5019 solve5036
theorem solve5017 : AffineWireTree.Solves t5017 goal := AffineWireTree.combine t5017 l5017 goal solve5018 solve5047
theorem solve5016 : AffineWireTree.Solves t5016 goal := AffineWireTree.combine t5016 l5016 goal solve5017 solve5050
theorem solve5015 : AffineWireTree.Solves t5015 goal := N5015.conclusion
theorem solve5014 : AffineWireTree.Solves t5014 goal := N5014.conclusion
theorem solve5013 : AffineWireTree.Solves t5013 goal := AffineWireTree.combine t5013 l5013 goal solve5014 solve5015
theorem solve5012 : AffineWireTree.Solves t5012 goal := N5012.conclusion
theorem solve5011 : AffineWireTree.Solves t5011 goal := N5011.conclusion
theorem solve5010 : AffineWireTree.Solves t5010 goal := AffineWireTree.combine t5010 l5010 goal solve5011 solve5012
theorem solve5009 : AffineWireTree.Solves t5009 goal := AffineWireTree.combine t5009 l5009 goal solve5010 solve5013
theorem solve5008 : AffineWireTree.Solves t5008 goal := N5008.conclusion
theorem solve5007 : AffineWireTree.Solves t5007 goal := AffineWireTree.combine t5007 l5007 goal solve5008 solve5009
theorem solve5006 : AffineWireTree.Solves t5006 goal := N5006.conclusion
theorem solve5005 : AffineWireTree.Solves t5005 goal := AffineWireTree.combine t5005 l5005 goal solve5006 solve5007
theorem solve5004 : AffineWireTree.Solves t5004 goal := N5004.conclusion
theorem solve5003 : AffineWireTree.Solves t5003 goal := N5003.conclusion
theorem solve5002 : AffineWireTree.Solves t5002 goal := AffineWireTree.combine t5002 l5002 goal solve5003 solve5004
theorem solve5001 : AffineWireTree.Solves t5001 goal := N5001.conclusion
theorem solve5000 : AffineWireTree.Solves t5000 goal := AffineWireTree.combine t5000 l5000 goal solve5001 solve5002
theorem solve4999 : AffineWireTree.Solves t4999 goal := N4999.conclusion
theorem solve4998 : AffineWireTree.Solves t4998 goal := N4998.conclusion
theorem solve4997 : AffineWireTree.Solves t4997 goal := AffineWireTree.combine t4997 l4997 goal solve4998 solve4999
theorem solve4996 : AffineWireTree.Solves t4996 goal := N4996.conclusion
theorem solve4995 : AffineWireTree.Solves t4995 goal := AffineWireTree.combine t4995 l4995 goal solve4996 solve4997
theorem solve4994 : AffineWireTree.Solves t4994 goal := AffineWireTree.combine t4994 l4994 goal solve4995 solve5000
theorem solve4993 : AffineWireTree.Solves t4993 goal := AffineWireTree.combine t4993 l4993 goal solve4994 solve5005
theorem solve4992 : AffineWireTree.Solves t4992 goal := AffineWireTree.combine t4992 l4992 goal solve4993 solve5016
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
    have v4450 : Valid t4450 x := by
      refine push_valid 38 t3090 ⟨negLinear l3090, true⟩ x v3090 ?_
      change 0 < evalLinear (negLinear l3090) x
      rw [evalLinear_neg, e3090]
      exact neg_pos.mpr (hneg 3357 (by decide))
    have e4450 : evalLinear l4450 x = signedMass w 5436 := eval_mask w 5436 l4450 (by decide +kernel)
    have v4451 : Valid t4451 x := by
      refine push_valid 38 t4450 ⟨l4450, false⟩ x v4450 ?_
      change 0 ≤ evalLinear l4450 x
      rw [e4450]
      exact hpos 5436 (by decide)
    have e4451 : evalLinear l4451 x = signedMass w 3398 := eval_mask w 3398 l4451 (by decide +kernel)
    have v4452 : Valid t4452 x := by
      refine push_valid 38 t4451 ⟨l4451, false⟩ x v4451 ?_
      change 0 ≤ evalLinear l4451 x
      rw [e4451]
      exact hpos 3398 (by decide)
    have e4452 : evalLinear l4452 x = signedMass w 7513 := eval_mask w 7513 l4452 (by decide +kernel)
    have v4800 : Valid t4800 x := by
      refine push_valid 38 t4452 ⟨negLinear l4452, true⟩ x v4452 ?_
      change 0 < evalLinear (negLinear l4452) x
      rw [evalLinear_neg, e4452]
      exact neg_pos.mpr (hneg 7513 (by decide))
    have e4800 : evalLinear l4800 x = signedMass w 5809 := eval_mask w 5809 l4800 (by decide +kernel)
    have v4992 : Valid t4992 x := by
      refine push_valid 38 t4800 ⟨negLinear l4800, true⟩ x v4800 ?_
      change 0 < evalLinear (negLinear l4800) x
      rw [evalLinear_neg, e4800]
      exact neg_pos.mpr (hneg 5809 (by decide))
    exact solve4992 x (fun j => hw.nonneg _) (weights_mass w hw) v4992
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H4 := W113Vega13.PhysicalCase.solution
